module

/- Source paper attribution (adapted work):
   Adapted from: Pelin G. Geredeli, Carson Givens, and Ahmed Zytoon, "Numerical Approximations
   for the Null Controllers of Structurally Damped Plate Dynamics", arXiv:2209.08486 (v1),
   https://arxiv.org/abs/2209.08486.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2209_08486.PlateSemigroup
public import Papers.arxiv_2209_08486.TriggianiSteering
public import TauCeti.Analysis.PDE.Spectrum.Sequence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Structurally Damped Plate Null Controllability and `T^{-3/2}` Blow-Up Rate

This module formalizes the inhomogeneous Duhamel mild solution, exact null controllability
**(NC)**, constructive Triggiani null controller, and optimal `T^{-3/2}` minimal-energy blow-up
rate ( / `\eqref{blup}`) of `main.tex`
(`arXiv:2209.08486v1`), both in an abstract real separable Hilbert space `H` equipped with a
`HilbertBasis ℕ ℝ H` and positive eigenvalues `0 < λ₀ ≤ λₖ` and concretely on `L²(Ω)` for any
nonempty bounded open domain `Ω ⊂ ℝ²`:

1. **Inhomogeneous mild solution, null controllability **(NC)**, and minimal energy**:
   `plateMildSolution`, mode-by-mode reduction `plateMildSolution_mode_eq` to
   `Matrix.linearVariationOfConstants`, `IsPlateNullControl`, `plateControlL2Norm`,
   `plateMinSteeringNorm`, and `plateMinimalEnergy`.
2. **Constructive Triggiani null controller and optimal `T^{-3/2}` blow-up rate**:
   `plateConstructiveNullControl`, continuity on `[0, T]` and exact null steering
   `isPlateNullControl_plateConstructiveNullControl`, uniform `O(T^{-3/2})` upper bound
   `exists_plateMinimalEnergy_le_blowup` for all `T > 0` (via single-horizon Triggiani control
   for `0 < T ≤ 1` and exponential decay plus unit-horizon steering for `T ≥ 1`), matching
   `Ω(T^{-3/2})` lower bound `exists_plateMinimalEnergy_ge_blowup` on `(0, 1]`, and the
   concrete Dirichlet Laplacian instantiation `theorem_blowuprate_dirichlet_plate`.

## Main declarations

- Mild solution & minimal energy: `Papers.arxiv_2209_08486.plateMildSolution`,
  `plateMildSolution_def`, `plateMildSolution_mode_eq`, `IsPlateNullControl`,
  `isPlateNullControl_iff`, `plateControlL2Norm`, `plateControlL2Norm_def`,
  `plateMinSteeringNorm`, `plateMinSteeringNorm_def`, `plateMinimalEnergy`,
  `plateMinimalEnergy_def`.
- Constructive controller & blow-up rate: `Papers.arxiv_2209_08486.plateConstructiveNullControl`,
  `plateConstructiveNullControl_def`, `repr_plateConstructiveNullControl`,
  `continuousOn_plateConstructiveNullControl`, `isPlateNullControl_plateConstructiveNullControl`,
  `plateControlL2Norm_plateConstructiveNullControl_le`, `exists_plateMinimalEnergy_le_blowup`,
  `exists_plateMinimalEnergy_ge_blowup`, `theorem_blowuprate_dirichlet_plate`,
  `exists_concrete_domain_plate_blowuprate`.

## Formalization Notes

- For large `T ≥ 1`, the single-horizon `k = 1` Triggiani control scales as `T^{-1/2} + T^{-3/2}`
  rather than `T^{-3/2}` directly; the global `T^{-3/2}` upper bound on `plateMinimalEnergy`
  for all `T > 0` holds by waiting with zero control on `[0, T - 1]` (using uniform exponential
  decay of `plateSemigroup`) and steering on `[T - 1, T]` over horizon `1`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory NormedSpace
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2209_08486

/-! ### 1. Inhomogeneous Mild Solution, Null Controllability (NC), and Minimal Energy -/

section MildSolutionDefs

/-- `L²(0, T; H)` norm of a control `u : ℝ → H`. -/
def plateControlL2Norm {H : Type*} [NormedAddCommGroup H] (T : ℝ) (u : ℝ → H) : ℝ :=
  Real.sqrt (∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2)

/-- Defining formula for `plateControlL2Norm`. -/
theorem plateControlL2Norm_def {H : Type*} [NormedAddCommGroup H] (T : ℝ) (u : ℝ → H) :
    plateControlL2Norm T u = Real.sqrt (∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2) := rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Duhamel mild solution for the structurally damped plate control system `\eqref{2ndODE}`. -/
def plateMildSolution (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (rho : ℝ)
    (x₀ : WithLp 2 (H × H)) (u : ℝ → H) (t : ℝ) : WithLp 2 (H × H) :=
  plateSemigroup basis lam rho t x₀ +
    ∫ s in (0 : ℝ)..t, plateSemigroup basis lam rho (t - s) (WithLp.toLp 2 (0, u s))

/-- Defining Duhamel formula for `plateMildSolution`. -/
theorem plateMildSolution_def (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (rho : ℝ)
    (x₀ : WithLp 2 (H × H)) (u : ℝ → H) (t : ℝ) :
    plateMildSolution basis lam rho x₀ u t =
      plateSemigroup basis lam rho t x₀ +
        ∫ s in (0 : ℝ)..t, plateSemigroup basis lam rho (t - s) (WithLp.toLp 2 (0, u s)) := rfl

/-- Null controllability predicate **(NC)**: `u ∈ L²(0, T; H)` steers `x₀` to `0` at time
`T`. -/
def IsPlateNullControl (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (rho T : ℝ)
    (x₀ : WithLp 2 (H × H)) (u : ℝ → H) : Prop :=
  MemLp u 2 (volume.restrict (Set.Ioc 0 T)) ∧ plateMildSolution basis lam rho x₀ u T = 0

/-- Unfolding equivalence for `IsPlateNullControl`. -/
@[simp, grind =]
theorem isPlateNullControl_iff (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (rho T : ℝ)
    (x₀ : WithLp 2 (H × H)) (u : ℝ → H) :
    IsPlateNullControl basis lam rho T x₀ u ↔
      MemLp u 2 (volume.restrict (Set.Ioc 0 T)) ∧ plateMildSolution basis lam rho x₀ u T = 0 :=
  Iff.rfl

/-- Minimal `L²(0, T; H)` steering norm for initial state `x₀`. -/
def plateMinSteeringNorm (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (rho T : ℝ)
    (x₀ : WithLp 2 (H × H)) : ℝ :=
  sInf { r : ℝ | ∃ u, IsPlateNullControl basis lam rho T x₀ u ∧ r = plateControlL2Norm T u }

/-- Defining `sInf` formula for `plateMinSteeringNorm`. -/
theorem plateMinSteeringNorm_def (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (rho T : ℝ)
    (x₀ : WithLp 2 (H × H)) :
    plateMinSteeringNorm basis lam rho T x₀ =
      sInf { r : ℝ | ∃ u, IsPlateNullControl basis lam rho T x₀ u ∧
        r = plateControlL2Norm T u } := rfl

/-- Minimal energy function `\eqref{minnorm}` at horizon `T`. -/
def plateMinimalEnergy (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (rho T : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ x₀ : WithLp 2 (H × H), ‖x₀‖ = 1 ∧
    r = plateMinSteeringNorm basis lam rho T x₀ }

/-- Defining `sSup` formula for `plateMinimalEnergy`. -/
theorem plateMinimalEnergy_def (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (rho T : ℝ) :
    plateMinimalEnergy basis lam rho T =
      sSup { r : ℝ | ∃ x₀ : WithLp 2 (H × H), ‖x₀‖ = 1 ∧
        r = plateMinSteeringNorm basis lam rho T x₀ } := rfl

end MildSolutionDefs

section MildSolutionLemmas

private lemma summable_sq_lp (c : lp (fun _ : ℕ ↦ ℝ) 2) : Summable fun k : ℕ ↦ c k ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp c).summable (by norm_num)

private lemma prodLp_ext {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (basis : HilbertBasis ℕ ℝ H) {x y : WithLp 2 (H × H)}
    (h1 : ∀ k, basis.repr x.fst k = basis.repr y.fst k)
    (h2 : ∀ k, basis.repr x.snd k = basis.repr y.snd k) : x = y :=
  WithLp.ofLp_injective 2 <| Prod.ext
    (basis.repr.injective (lp.ext (funext h1))) (basis.repr.injective (lp.ext (funext h2)))

private lemma continuous_exp_smul_modal (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • M) := by
  have han : AnalyticOnNhd ℝ (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ NormedSpace.exp A) Set.univ :=
    fun A _ ↦ NormedSpace.exp_analytic A
  exact (han.contDiff.comp (contDiff_id.smul contDiff_const :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ t • M))).continuous

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def plateInputCLM : H →L[ℝ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ H H)

private def plateModeProjCLM (basis : HilbertBasis ℕ ℝ H) (k : ℕ) :
    WithLp 2 (H × H) →L[ℝ] (Fin 2 → ℝ) where
  toFun x := ![innerSL ℝ (basis k) x.fst, innerSL ℝ (basis k) x.snd]
  map_add' x y := by
    ext i; fin_cases i
    · exact inner_add_right (basis k) x.fst y.fst
    · exact inner_add_right (basis k) x.snd y.snd
  map_smul' r x := by
    ext i; fin_cases i
    · exact inner_smul_right (basis k) x.fst r
    · exact inner_smul_right (basis k) x.snd r
  cont := continuous_pi fun i ↦ by
    fin_cases i
    · exact (innerSL ℝ (basis k)).continuous.comp (WithLp.fstL 2 ℝ H H).continuous
    · exact (innerSL ℝ (basis k)).continuous.comp (WithLp.sndL 2 ℝ H H).continuous

private lemma plateModeProjCLM_apply (basis : HilbertBasis ℕ ℝ H) (k : ℕ)
    (x : WithLp 2 (H × H)) :
    plateModeProjCLM basis k x = ![basis.repr x.fst k, basis.repr x.snd k] := by
  ext i; fin_cases i <;> simp [plateModeProjCLM, basis.repr_apply_apply]

private lemma intervalIntegrable_plateSemigroup_control (basis : HilbertBasis ℕ ℝ H)
    (lam : ℕ → ℝ) (rho : ℝ) {T t : ℝ} (ht : t ∈ Set.Icc 0 T) {u : ℝ → H}
    (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T))) :
    IntervalIntegrable
      (fun s ↦ plateSemigroup basis lam rho (t - s) (WithLp.toLp 2 (0, u s))) volume 0 t := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hu_int_t : Integrable u (volume.restrict (Set.Ioc 0 t)) :=
    (hu.integrable one_le_two).mono_measure
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)
  let term : ℕ → ℝ → WithLp 2 (H × H) := fun k s ↦
    let v := (if 0 ≤ lam k ∧ 0 ≤ rho then
      NormedSpace.exp ((t - s) • modalPlateMatrix (lam k) rho) else 0) *ᵥ ![0, ⟪basis k, u s⟫_ℝ]
    v 0 • WithLp.toLp 2 (basis k, (0 : H)) + v 1 • WithLp.toLp 2 ((0 : H), basis k)
  have hterm_meas : ∀ k, AEStronglyMeasurable (term k) (volume.restrict (Set.Ioc 0 t)) := fun k ↦ by
    have hcMat := (continuous_guarded_exp_modal lam rho k).comp
      (continuous_const.sub continuous_id : Continuous fun s : ℝ ↦ t - s)
    have hv_meas : ∀ i : Fin 2, AEStronglyMeasurable (fun s ↦
        ((if 0 ≤ lam k ∧ 0 ≤ rho then NormedSpace.exp ((t - s) • modalPlateMatrix (lam k) rho)
          else 0) *ᵥ ![0, ⟪basis k, u s⟫_ℝ]) i) (volume.restrict (Set.Ioc 0 t)) := fun i ↦
      (((continuous_apply 1).comp ((continuous_apply i).comp hcMat)).aestronglyMeasurable.mul
        ((innerSL ℝ (basis k)).continuous.comp_aestronglyMeasurable
          hu_int_t.aestronglyMeasurable)).congr (Filter.Eventually.of_forall fun s ↦ by
        change (if 0 ≤ lam k ∧ 0 ≤ rho then
            NormedSpace.exp ((t - s) • modalPlateMatrix (lam k) rho) else 0) i 1 *
          ⟪basis k, u s⟫_ℝ = _
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    exact ((hv_meas 0).smul aestronglyMeasurable_const).add
      ((hv_meas 1).smul aestronglyMeasurable_const)
  have hsum_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)),
      Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, term k s) Filter.atTop
        (nhds (plateSemigroup basis lam rho (t - s) (WithLp.toLp 2 (0, u s)))) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      let y := plateSemigroup basis lam rho (t - s) (WithLp.toLp 2 (0, u s))
      let inlL : H →L[ℝ] WithLp 2 (H × H) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ H H)
      have hadd := (inlL.hasSum (basis.hasSum_repr y.fst)).add
        ((plateInputCLM : H →L[ℝ] WithLp 2 (H × H)).hasSum (basis.hasSum_repr y.snd))
      rw [show inlL y.fst + plateInputCLM y.snd = y from
        WithLp.ofLp_injective 2 (by ext1 <;> simp [inlL, plateInputCLM])] at hadd
      refine (hadd.congr_fun fun k ↦ ?_).tendsto_sum_nat
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hvec : ![basis.repr (WithLp.toLp 2 ((0 : H), u s)).fst k,
          basis.repr (WithLp.toLp 2 ((0 : H), u s)).snd k] = ![0, ⟪basis k, u s⟫_ℝ] := by
        ext i; fin_cases i <;> simp [basis.repr_apply_apply]
      have hf : basis.repr y.fst k = ((if 0 ≤ lam k ∧ 0 ≤ rho then
          NormedSpace.exp ((t - s) • modalPlateMatrix (lam k) rho) else 0) *ᵥ
          ![0, ⟪basis k, u s⟫_ℝ]) 0 := by
        dsimp only [y]; rw [plateSemigroup_repr_fst_raw, hvec]; simp [hts]
      have hs' : basis.repr y.snd k = ((if 0 ≤ lam k ∧ 0 ≤ rho then
          NormedSpace.exp ((t - s) • modalPlateMatrix (lam k) rho) else 0) *ᵥ
          ![0, ⟪basis k, u s⟫_ℝ]) 1 := by
        dsimp only [y]; rw [plateSemigroup_repr_snd_raw, hvec]; simp [hts]
      dsimp only [term]; rw [← hf, ← hs']
      exact WithLp.ofLp_injective 2 (by ext1 <;> simp [inlL, plateInputCLM])
  have hmeas := aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ hterm_meas k) hsum_ae
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    (hu_int_t.norm.mono' hmeas (Filter.Eventually.of_forall fun s ↦ ?_))
  have hnorm_in : ‖WithLp.toLp 2 ((0 : H), u s)‖ = ‖u s‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp)
  exact ((plateSemigroup basis lam rho (t - s)).le_opNorm _).trans
    (hnorm_in ▸ mul_le_of_le_one_left (norm_nonneg _) (norm_plateSemigroup_le_one _ _ _ _))

variable [CompleteSpace H]

/-- Mode-by-mode projection lemma: for `u ∈ L²(0, T; H)`, the `k`-th Fourier pair of
`plateMildSolution basis lam rho x₀ u t` equals `Matrix.linearVariationOfConstants` for
`modalPlateMatrix (lam k) rho`. -/
theorem plateMildSolution_mode_eq (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ} {rho T t : ℝ}
    {k : ℕ} (ht : t ∈ Set.Icc 0 T) (hlam : 0 ≤ lam k) (hrho : 0 ≤ rho)
    (x₀ : WithLp 2 (H × H)) {u : ℝ → H} (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T))) :
    ![basis.repr (plateMildSolution basis lam rho x₀ u t).fst k,
      basis.repr (plateMildSolution basis lam rho x₀ u t).snd k] =
      Matrix.linearVariationOfConstants (modalPlateMatrix (lam k) rho)
        (fun s ↦ ![0, basis.repr (u s) k]) 0 ![basis.repr x₀.fst k, basis.repr x₀.snd k] t := by
  have hint := intervalIntegrable_plateSemigroup_control basis lam rho ht hu
  rw [← plateModeProjCLM_apply, plateMildSolution_def, map_add,
    ← (plateModeProjCLM basis k).intervalIntegral_comp_comm hint,
    Matrix.linearVariationOfConstants_def, sub_zero]
  congr 1
  · ext i; rw [plateModeProjCLM_apply]; fin_cases i
    · exact plateSemigroup_repr_fst basis hlam hrho ht.1 x₀
    · exact plateSemigroup_repr_snd basis hlam hrho ht.1 x₀
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs; have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    ext i; rw [plateModeProjCLM_apply]; fin_cases i
    · rw [plateSemigroup_repr_fst basis hlam hrho hts]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [plateSemigroup_repr_snd basis hlam hrho hts]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end MildSolutionLemmas

/-! ### 2. Constructive Null Controller and `T^{-3/2}` Blow-Up Rate -/

section ConstructiveControlHelpers

private def modalInputB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

private def modalKalmanInv (lam rho : ℝ) : Matrix (Fin 2 × Fin 1) (Fin 2) ℝ :=
  Matrix.of fun jc r ↦
    if jc.1 = 0 then (if r = 0 then rho else 1) else (if r = 0 then lam⁻¹ else 0)

private lemma kalmanBlockMatrix_modalPlateMatrix_mul_inv {lam rho : ℝ} (hlam : lam ≠ 0) :
    kalmanBlockMatrix 1 (modalPlateMatrix lam rho) modalInputB * modalKalmanInv lam rho = 1 := by
  ext i j; rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
  fin_cases i <;> fin_cases j <;>
    simp [kalmanBlockMatrix_apply, modalInputB, modalKalmanInv, Matrix.mul_apply, hlam]

private lemma l2_opNorm_modalKalmanInv_le {lam rho lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hlow : lam₀ ≤ lam) :
    ‖modalKalmanInv lam rho‖ ≤ Real.sqrt (rho ^ 2 + 1 + lam₀⁻¹ ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
  change ‖WithLp.toLp 2 (modalKalmanInv lam rho *ᵥ x.ofLp)‖ ^ 2 ≤ _
  rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have hx0 : (modalKalmanInv lam rho *ᵥ x.ofLp) (0, 0) = rho * x.ofLp 0 + x.ofLp 1 := by
    simp [Matrix.mulVec, dotProduct, modalKalmanInv]
  have hx1 : (modalKalmanInv lam rho *ᵥ x.ofLp) (1, 0) = lam⁻¹ * x.ofLp 0 := by
    simp [Matrix.mulVec, dotProduct, modalKalmanInv]
  rw [hx0, hx1]
  have hinv_sq : (lam⁻¹) ^ 2 ≤ (lam₀⁻¹) ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (hlam₀.le.trans hlow)) (inv_anti₀ hlam₀ hlow) 2
  have h1 : (rho * x.ofLp 0 + x.ofLp 1) ^ 2 ≤ (rho ^ 2 + 1) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
    nlinarith [sq_nonneg (x.ofLp 0 - rho * x.ofLp 1)]
  have h2 : (lam⁻¹ * x.ofLp 0) ^ 2 ≤ lam₀⁻¹ ^ 2 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
    rw [mul_pow]; exact mul_le_mul hinv_sq (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
      (sq_nonneg _)
  linarith

private def modalTriggianiCtrl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (rho T : ℝ)
    (x₀ : WithLp 2 (H × H)) (t : ℝ) (k : ℕ) : ℝ :=
  triggianiControl 1 (modalPlateMatrix (lam k) rho) (modalKalmanInv (lam k) rho)
    ![basis.repr x₀.fst k, basis.repr x₀.snd k] T t 0

private lemma abs_modalTriggianiCtrl_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ} {rho lam₀ : ℝ} (hrho : 0 < rho)
    (hlam₀ : 0 < lam₀) (hlow : ∀ k, lam₀ ≤ lam k) (T : ℝ) (x₀ : WithLp 2 (H × H))
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    |modalTriggianiCtrl basis lam rho T x₀ t k| ≤
      (|triggianiWeight 1 T t| * (rho + 2) + |deriv (triggianiWeight 1 T) t| * lam₀⁻¹) *
        Real.sqrt (basis.repr x₀.fst k ^ 2 + basis.repr x₀.snd k ^ 2) := by
  let A := modalPlateMatrix (lam k) rho; let Kinv := modalKalmanInv (lam k) rho
  let Y₀ : Fin 2 → ℝ := ![basis.repr x₀.fst k, basis.repr x₀.snd k]
  let v := NormedSpace.exp (t • A) *ᵥ Y₀
  have hlamk : 0 < lam k := lt_of_lt_of_le hlam₀ (hlow k)
  have hexp_le : ‖NormedSpace.exp (t • A)‖ ≤ 1 :=
    Matrix.isDissipative_iff_forall_nonneg_l2_opNorm_exp_le_one.mp
      (isDissipative_modalPlateMatrix hlamk.le hrho.le) t ht
  have hnorm_v : v 0 ^ 2 + v 1 ^ 2 ≤ Y₀ 0 ^ 2 + Y₀ 1 ^ 2 :=
    (mulVec_finTwo_norm_sq_le _ Y₀).trans (mul_le_of_le_one_left (by positivity)
      (by simpa [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hexp_le 2))
  let N₀ := Real.sqrt (basis.repr x₀.fst k ^ 2 + basis.repr x₀.snd k ^ 2)
  have hv0_abs : |v 0| ≤ N₀ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((le_add_of_nonneg_right (sq_nonneg _)).trans hnorm_v)
  have hexp_ctrl : modalTriggianiCtrl basis lam rho T x₀ t k =
      -(triggianiWeight 1 T t * (rho * v 0 + 2 * v 1) +
        deriv (triggianiWeight 1 T) t * ((lam k)⁻¹ * v 0)) := by
    dsimp only [modalTriggianiCtrl]
    rw [triggianiControl_leibniz, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Fin.isValue, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Fin.val_zero,
      Fin.succ_zero_eq_one, Fin.val_one, zero_add, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self, Nat.choose_self, Nat.choose_zero_right,
      Nat.cast_one, one_smul, pow_zero, Matrix.one_mul, pow_one, iteratedDeriv_zero,
      iteratedDeriv_one, smul_eq_mul]
    have hK0 : (Kinv *ᵥ (NormedSpace.exp (t • A) *ᵥ Y₀)) (0, 0) = rho * v 0 + v 1 := by
      simp [Kinv, modalKalmanInv, Matrix.mulVec, dotProduct, v]
    have hK1 : (Kinv *ᵥ (NormedSpace.exp (t • A) *ᵥ Y₀)) (1, 0) = (lam k)⁻¹ * v 0 := by
      simp [Kinv, modalKalmanInv, Matrix.mulVec, dotProduct, v]
    have hKAv : (Kinv *ᵥ ((A * NormedSpace.exp (t • A)) *ᵥ Y₀)) (1, 0) = v 1 := by
      rw [← Matrix.mulVec_mulVec (M := A) (N := NormedSpace.exp (t • A)),
        show NormedSpace.exp (t • A) *ᵥ Y₀ = v from rfl]
      simp [Kinv, A, modalKalmanInv, Matrix.mulVec, dotProduct, hlamk.ne']
    rw [hK0, hK1, hKAv]; ring
  rw [hexp_ctrl, abs_neg]
  have hinv_le : |(lam k)⁻¹| ≤ lam₀⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr hlamk)]; exact inv_anti₀ hlam₀ (hlow k)
  have hv1_abs : |v 1| ≤ N₀ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((le_add_of_nonneg_left (sq_nonneg _)).trans hnorm_v)
  calc |triggianiWeight 1 T t * (rho * v 0 + 2 * v 1) +
          deriv (triggianiWeight 1 T) t * ((lam k)⁻¹ * v 0)|
      ≤ |triggianiWeight 1 T t| * |rho * v 0 + 2 * v 1| +
          |deriv (triggianiWeight 1 T) t| * (|(lam k)⁻¹| * |v 0|) := by
        simpa [abs_mul] using abs_add_le (triggianiWeight 1 T t * (rho * v 0 + 2 * v 1))
          (deriv (triggianiWeight 1 T) t * ((lam k)⁻¹ * v 0))
    _ ≤ |triggianiWeight 1 T t| * (rho * N₀ + 2 * N₀) +
          |deriv (triggianiWeight 1 T) t| * (lam₀⁻¹ * N₀) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hinv_le hv0_abs (abs_nonneg _) (inv_nonneg.mpr hlam₀.le)) (abs_nonneg _))
        calc |rho * v 0 + 2 * v 1| ≤ rho * |v 0| + 2 * |v 1| := by
              simpa [abs_mul, abs_of_pos hrho, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] using
                abs_add_le (rho * v 0) (2 * v 1)
          _ ≤ rho * N₀ + 2 * N₀ := by gcongr
    _ = _ := by ring

private lemma summable_sq_modalTriggianiCtrl {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ} {rho lam₀ : ℝ}
    (hrho : 0 < rho) (hlam₀ : 0 < lam₀) (hlow : ∀ k, lam₀ ≤ lam k) (T : ℝ)
    (x₀ : WithLp 2 (H × H)) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun k : ℕ ↦ modalTriggianiCtrl basis lam rho T x₀ t k ^ 2 := by
  let C : ℝ := |triggianiWeight 1 T t| * (rho + 2) + |deriv (triggianiWeight 1 T) t| * lam₀⁻¹
  have ha := (summable_sq_lp (basis.repr x₀.fst)).add (summable_sq_lp (basis.repr x₀.snd))
  refine (ha.mul_left (C ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
  have hsq := pow_le_pow_left₀ (abs_nonneg _)
    (abs_modalTriggianiCtrl_le basis hrho hlam₀ hlow T x₀ ht k) 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at hsq

private lemma memLp_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 T)) :
    MemLp f 2 (volume.restrict (Set.Ioc 0 T)) := by
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 T)) :=
    (hf.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr
    ((hf.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

end ConstructiveControlHelpers

section ConstructiveControlSingle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Constructive mode-by-mode Triggiani null-steering controller for `plateMildSolution`. -/
def plateConstructiveNullControl (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (rho T : ℝ)
    (x₀ : WithLp 2 (H × H)) (t : ℝ) : H :=
  ∑' k : ℕ, triggianiControl 1 (modalPlateMatrix (lam k) rho)
    (Matrix.of (fun (jc : Fin 2 × Fin 1) (r : Fin 2) ↦
      if jc.1 = 0 then (if r = 0 then rho else 1) else (if r = 0 then (lam k)⁻¹ else 0)) :
      Matrix (Fin 2 × Fin 1) (Fin 2) ℝ)
    (![basis.repr x₀.fst k, basis.repr x₀.snd k] : Fin 2 → ℝ) T t 0 • basis k

/-- Defining orthogonal series formula for `plateConstructiveNullControl`. -/
theorem plateConstructiveNullControl_def (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ)
    (rho T : ℝ) (x₀ : WithLp 2 (H × H)) (t : ℝ) :
    plateConstructiveNullControl basis lam rho T x₀ t =
      ∑' k : ℕ, triggianiControl 1 (modalPlateMatrix (lam k) rho)
        (Matrix.of (fun (jc : Fin 2 × Fin 1) (r : Fin 2) ↦
          if jc.1 = 0 then (if r = 0 then rho else 1) else (if r = 0 then (lam k)⁻¹ else 0)) :
          Matrix (Fin 2 × Fin 1) (Fin 2) ℝ)
        (![basis.repr x₀.fst k, basis.repr x₀.snd k] : Fin 2 → ℝ) T t 0 • basis k := rfl

/-- Exact Fourier coefficient evaluation of `plateConstructiveNullControl` for `0 ≤ t`. -/
theorem repr_plateConstructiveNullControl (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    {rho lam₀ : ℝ} (hrho : 0 < rho) (hlam₀ : 0 < lam₀) (hlow : ∀ k, lam₀ ≤ lam k)
    (T : ℝ) (x₀ : WithLp 2 (H × H)) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    basis.repr (plateConstructiveNullControl basis lam rho T x₀ t) k =
      triggianiControl 1 (modalPlateMatrix (lam k) rho)
        (Matrix.of (fun (jc : Fin 2 × Fin 1) (r : Fin 2) ↦
          if jc.1 = 0 then (if r = 0 then rho else 1) else (if r = 0 then (lam k)⁻¹ else 0)) :
          Matrix (Fin 2 × Fin 1) (Fin 2) ℝ)
        (![basis.repr x₀.fst k, basis.repr x₀.snd k] : Fin 2 → ℝ) T t 0 := by
  change basis.repr (∑' j : ℕ, modalTriggianiCtrl basis lam rho T x₀ t j • basis j) k =
    modalTriggianiCtrl basis lam rho T x₀ t k
  let f : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨modalTriggianiCtrl basis lam rho T x₀ t,
    memℓp_gen (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      summable_sq_modalTriggianiCtrl basis hrho hlam₀ hlow T x₀ ht)⟩
  have hhas : HasSum (fun j : ℕ ↦ modalTriggianiCtrl basis lam rho T x₀ t j • basis j)
      (basis.repr.symm f) := (basis.hasSum_repr_symm f).congr_fun fun _ ↦ rfl
  rw [hhas.tsum_eq, basis.repr.apply_symm_apply]

/-- Continuity of `plateConstructiveNullControl` on `[0, T]`. -/
theorem continuousOn_plateConstructiveNullControl (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    {rho lam₀ T : ℝ} (hrho : 0 < rho) (hlam₀ : 0 < lam₀) (hlow : ∀ k, lam₀ ≤ lam k)
    (x₀ : WithLp 2 (H × H)) :
    ContinuousOn (plateConstructiveNullControl basis lam rho T x₀) (Set.Icc 0 T) := by
  let w0 : ℝ → ℝ := fun t ↦ |triggianiWeight 1 T t| * (rho + 2) +
    |deriv (triggianiWeight 1 T) t| * lam₀⁻¹
  have hw0_cont : Continuous w0 :=
    ((contDiff_triggianiWeight 1 T).continuous.abs.mul continuous_const).add
      (((contDiff_triggianiWeight 1 T).continuous_deriv (by simp)).abs.mul continuous_const)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hw0_cont.continuousOn
  let M : ℝ := max M₀ 0
  have hc : ∀ k : ℕ, ContinuousOn (fun t ↦ modalTriggianiCtrl basis lam rho T x₀ t k)
      (Set.Icc 0 T) := fun k ↦ ((continuous_apply 0).comp
    (contDiff_triggianiControl 1 (modalPlateMatrix (lam k) rho) (modalKalmanInv (lam k) rho)
      ![basis.repr x₀.fst k, basis.repr x₀.snd k] T).continuous).continuousOn
  have ha := (summable_sq_lp (basis.repr x₀.fst)).add (summable_sq_lp (basis.repr x₀.snd))
  refine (continuousOn_hilbertBasis_tsum basis hc ha (M ^ 2) fun k t ht ↦ ?_).congr
    fun t _ ↦ rfl
  have hw_le : w0 t ≤ M := by
    have h1 := hM₀ t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1; exact h1.trans (le_max_left _ _)
  have habs := (abs_modalTriggianiCtrl_le basis hrho hlam₀ hlow T x₀ ht.1 k).trans
    (mul_le_mul_of_nonneg_right hw_le (Real.sqrt_nonneg _))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hsq

/-- Exact null-steering theorem for `plateConstructiveNullControl`: for `T > 0`, `rho > 0`,
and `0 < lam₀ ≤ lam k`, `plateConstructiveNullControl` lies in `L²(0, T; H)` and steers `x₀`
exactly to `0` at time `T`. -/
theorem isPlateNullControl_plateConstructiveNullControl [CompleteSpace H]
    (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ} {rho lam₀ T : ℝ} (hT : 0 < T) (hrho : 0 < rho)
    (hlam₀ : 0 < lam₀) (hlow : ∀ k, lam₀ ≤ lam k) (x₀ : WithLp 2 (H × H)) :
    IsPlateNullControl basis lam rho T x₀ (plateConstructiveNullControl basis lam rho T x₀) := by
  have hmem : MemLp (plateConstructiveNullControl basis lam rho T x₀) 2
      (volume.restrict (Set.Ioc 0 T)) :=
    memLp_of_continuousOn_Icc (continuousOn_plateConstructiveNullControl basis hrho hlam₀ hlow x₀)
  have hmode_zero : ∀ k : ℕ,
      ![basis.repr (plateMildSolution basis lam rho x₀
          (plateConstructiveNullControl basis lam rho T x₀) T).fst k,
        basis.repr (plateMildSolution basis lam rho x₀
          (plateConstructiveNullControl basis lam rho T x₀) T).snd k] = 0 := fun k ↦ by
    have hlamk : lam k ≠ 0 := (lt_of_lt_of_le hlam₀ (hlow k)).ne'
    have hmode := plateMildSolution_mode_eq basis ⟨hT.le, le_rfl⟩ (hlam₀.le.trans (hlow k))
      hrho.le x₀ hmem (k := k)
    have hctrl_eq : (fun s ↦ ![0, basis.repr (plateConstructiveNullControl basis lam rho T x₀ s) k])
        =ᵐ[volume.restrict (Set.Ioc 0 T)] (fun s ↦ modalInputB *ᵥ triggianiControl 1
          (modalPlateMatrix (lam k) rho) (modalKalmanInv (lam k) rho)
          ![basis.repr x₀.fst k, basis.repr x₀.snd k] T s) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        ext i; fin_cases i
        · simp [modalInputB, Matrix.mulVec, dotProduct]
        · simp [modalInputB, Matrix.mulVec, dotProduct,
            repr_plateConstructiveNullControl basis hrho hlam₀ hlow T x₀ hs.1.le k]; rfl
    have hcongr : Matrix.linearVariationOfConstants (modalPlateMatrix (lam k) rho)
        (fun s ↦ ![0, basis.repr (plateConstructiveNullControl basis lam rho T x₀ s) k]) 0
        ![basis.repr x₀.fst k, basis.repr x₀.snd k] T =
        Matrix.linearVariationOfConstants (modalPlateMatrix (lam k) rho) (fun s ↦ modalInputB *ᵥ
          triggianiControl 1 (modalPlateMatrix (lam k) rho) (modalKalmanInv (lam k) rho)
            ![basis.repr x₀.fst k, basis.repr x₀.snd k] T s) 0
        ![basis.repr x₀.fst k, basis.repr x₀.snd k] T := by
      simp only [Matrix.linearVariationOfConstants_def]; congr 1
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      exact integral_congr_ae (hctrl_eq.mono fun s hs ↦ congrArg
        (fun v ↦ NormedSpace.exp ((T - s) • modalPlateMatrix (lam k) rho) *ᵥ v) hs)
    exact hmode.trans (hcongr.trans (linearVariationOfConstants_triggianiControl_eq_zero
      ![basis.repr x₀.fst k, basis.repr x₀.snd k]
      (kalmanBlockMatrix_modalPlateMatrix_mul_inv hlamk (rho := rho)) hT))
  refine ⟨hmem, prodLp_ext basis (fun k ↦ by simpa using congrFun (hmode_zero k) 0)
    (fun k ↦ by simpa using congrFun (hmode_zero k) 1)⟩

end ConstructiveControlSingle

section ConstructiveControlUniform

/-- Multi-scale `L²(0, T; H)` energy bound for `plateConstructiveNullControl` with constant
depending only on `rho` and `lam₀`. -/
theorem plateControlL2Norm_plateConstructiveNullControl_le {rho lam₀ : ℝ} (hrho : 0 < rho)
    (hlam₀ : 0 < lam₀) :
    ∃ K > 0, ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ), (∀ k, lam₀ ≤ lam k) →
      ∀ {T : ℝ}, 0 < T → ∀ (x₀ : WithLp 2 (H × H)),
        plateControlL2Norm T (plateConstructiveNullControl basis lam rho T x₀) ≤
          K * (T ^ (-(1 / 2 : ℝ)) + T ^ (-(3 / 2 : ℝ))) * ‖x₀‖ := by
  obtain ⟨M, _, hms⟩ := exists_triggianiControl_l2_bound_multiscale 1
  let C1 : ℝ := Real.sqrt (rho ^ 2 + 1 + lam₀⁻¹ ^ 2)
  let E1 : ℝ := max (modalAnalyticConst rho 0) (modalAnalyticConst rho 1)
  have hC1 : 0 ≤ C1 := Real.sqrt_nonneg _
  have hE1 : 0 ≤ E1 := le_trans (modalAnalyticConst_pos hrho 0).le (le_max_left _ _)
  refine ⟨M * C1 * E1 + 1, by positivity, ?_⟩
  intro H _ _ _ basis lam hlow T hT x₀
  let u := plateConstructiveNullControl basis lam rho T x₀
  let S_T : ℝ := T ^ (-(1 / 2 : ℝ)) + T ^ (-(3 / 2 : ℝ))
  have hS_nn : 0 ≤ S_T := add_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hT.le _)
  have hmode_l2 : ∀ k : ℕ, ∫ t in (0 : ℝ)..T, modalTriggianiCtrl basis lam rho T x₀ t k ^ 2 ≤
      (M * C1 * E1 * S_T) ^ 2 * (basis.repr x₀.fst k ^ 2 + basis.repr x₀.snd k ^ 2) := fun k ↦ by
    have hlamk : 0 < lam k := lt_of_lt_of_le hlam₀ (hlow k)
    have hbound := hms (modalPlateMatrix (lam k) rho) (modalKalmanInv (lam k) rho) C1 E1 hC1 hE1
      (l2_opNorm_modalKalmanInv_le hlam₀ (hlow k)) (fun j s hs ↦
        (l2_opNorm_pow_mul_exp_modalPlateMatrix_le hlamk hrho hs j.1).trans
          (div_le_div_of_nonneg_right (by fin_cases j <;> simp [E1]) (pow_nonneg hs.le _)))
      hT ![basis.repr x₀.fst k, basis.repr x₀.snd k]
    simp_rw [show ∀ t : ℝ, ‖WithLp.toLp 2 (triggianiControl 1 (modalPlateMatrix (lam k) rho)
        (modalKalmanInv (lam k) rho) ![basis.repr x₀.fst k, basis.repr x₀.snd k] T t)‖ ^ 2 =
        modalTriggianiCtrl basis lam rho T x₀ t k ^ 2 from fun t ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [modalTriggianiCtrl]] at hbound
    rw [show (∑ j : Fin 2, T ^ (-(j.1 + 1 / 2 : ℝ))) = S_T by
      rw [Fin.sum_univ_two]; norm_num [S_T]] at hbound
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbound 2
    rw [Real.sq_sqrt (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _), mul_pow,
      mul_pow, show ‖WithLp.toLp 2 ![basis.repr x₀.fst k, basis.repr x₀.snd k]‖ ^ 2 =
        basis.repr x₀.fst k ^ 2 + basis.repr x₀.snd k ^ 2 by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp] at hsq
    exact hsq.trans_eq (by ring)
  let μ := volume.restrict (Set.Ioc 0 T)
  let F : ℕ → ℝ → ℝ := fun k t ↦ modalTriggianiCtrl basis lam rho T x₀ t k ^ 2
  have hx_sum := (summable_sq_lp (basis.repr x₀.fst)).add (summable_sq_lp (basis.repr x₀.snd))
  have hF_sum : Summable fun k : ℕ ↦ ∫ t, ‖F k t‖ ∂μ :=
    (hx_sum.mul_left ((M * C1 * E1 * S_T) ^ 2)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ by
      have h_eq : ∫ t, ‖F k t‖ ∂μ = ∫ t, F k t ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by simp [F, Real.norm_eq_abs])
      rw [h_eq, ← intervalIntegral.integral_of_le hT.le]
      exact hmode_l2 k
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦
    ((((continuous_apply 0).comp (contDiff_triggianiControl 1 (modalPlateMatrix (lam k) rho)
      (modalKalmanInv (lam k) rho) ![basis.repr x₀.fst k, basis.repr x₀.snd k] T).continuous).pow
      2).continuousOn.integrableOn_Icc (a := 0) (b := T)).mono_set Set.Ioc_subset_Icc_self
  have hparseval : (fun t ↦ ∑' k : ℕ, F k t) =ᵐ[μ] fun t ↦ ‖u t‖ ^ 2 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
      dsimp only [F]; rw [← basis.tsum_norm_sq_inner (u t)]; refine tsum_congr fun k ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, ← basis.repr_apply_apply]
      dsimp only [u]; rw [repr_plateConstructiveNullControl basis hrho hlam₀ hlow T x₀ ht.1.le k]
      rfl
  have hint_eq : (∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2) = ∑' k : ℕ, ∫ t in (0 : ℝ)..T, F k t := by
    rw [intervalIntegral.integral_of_le hT.le, ← integral_congr_ae hparseval,
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    exact tsum_congr fun k ↦ (intervalIntegral.integral_of_le hT.le).symm
  have htotal : ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 ≤ (M * C1 * E1 * S_T) ^ 2 * ‖x₀‖ ^ 2 := by
    rw [hint_eq, norm_sq_prodLp_eq_tsum basis x₀, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hmode_l2 ((hx_sum.mul_left _).of_nonneg_of_le
      (fun k ↦ intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _) hmode_l2)
      (hx_sum.mul_left _)
  rw [plateControlL2Norm_def]
  have hsqrt := (Real.sqrt_le_sqrt htotal).trans_eq (by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)])
  refine hsqrt.trans ?_
  calc M * C1 * E1 * S_T * ‖x₀‖ ≤ (M * C1 * E1 + 1) * (S_T * ‖x₀‖) := by
        rw [mul_assoc (M * C1 * E1)]; exact mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) (mul_nonneg hS_nn (norm_nonneg _))
    _ = _ := by ring

private lemma wait_then_steer_nullControl {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    {rho lam₀ T K₁ : ℝ} (hrho : 0 < rho) (hlam₀ : 0 < lam₀) (hlow : ∀ k, lam₀ ≤ lam k)
    (hT1 : 1 ≤ T) (hK1_nn : 0 ≤ K₁) (hK1 : ∀ y₀ : WithLp 2 (H × H),
      plateControlL2Norm 1 (plateConstructiveNullControl basis lam rho 1 y₀) ≤ K₁ * ‖y₀‖)
    (x₀ : WithLp 2 (H × H)) : ∃ u, IsPlateNullControl basis lam rho T x₀ u ∧
      plateControlL2Norm T u ≤
        K₁ * modalDecayConst rho * Real.exp (-modalDecayRate rho * lam₀ * (T - 1)) * ‖x₀‖ := by
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  let τ : ℝ := T - 1; have hτ : 0 ≤ τ := sub_nonneg.mpr hT1
  let y₀ := plateSemigroup basis lam rho τ x₀
  let u₁ := plateConstructiveNullControl basis lam rho 1 y₀
  let u : ℝ → H := Set.indicator (Set.Ioc τ T) (fun t ↦ u₁ (t - τ))
  have hshift_cont : ContinuousOn (fun t ↦ u₁ (t - τ)) (Set.Icc τ T) :=
    (continuousOn_plateConstructiveNullControl basis hrho hlam₀ hlow y₀).comp
      (continuous_id.sub continuous_const).continuousOn fun t ht ↦
      ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  have hu_mem : MemLp u 2 (volume.restrict (Set.Ioc 0 T)) :=
    (memLp_two_iff_integrable_sq_norm (((aestronglyMeasurable_indicator_iff
      measurableSet_Ioc).mpr ((hshift_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))).restrict)).mpr <| by
      rw [show (fun t ↦ ‖u t‖ ^ 2) = Set.indicator (Set.Ioc τ T) (fun t ↦ ‖u₁ (t - τ)‖ ^ 2) from
        funext fun t ↦ by by_cases ht : t ∈ Set.Ioc τ T <;> simp [u, ht]]
      exact ((integrable_indicator_iff measurableSet_Ioc).mpr
        ((hshift_cont.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).restrict
  have hu_steer : plateMildSolution basis lam rho x₀ u T = 0 := by
    have hint := intervalIntegrable_plateSemigroup_control basis lam rho ⟨hT_pos.le, le_rfl⟩ hu_mem
    have hzero : (∫ s in (0 : ℝ)..τ,
        plateSemigroup basis lam rho (T - s) (WithLp.toLp 2 (0, u s))) = 0 := by
      rw [intervalIntegral.integral_of_le hτ]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        rw [show u s = 0 by simp [u, Set.indicator_of_notMem
          (fun h : s ∈ Set.Ioc τ T ↦ absurd h.1 hs.2.not_gt)]]
        exact (plateSemigroup _ _ _ _).map_zero
    have hcongr_set : (∫ s in Set.Ioc τ T,
          plateSemigroup basis lam rho (T - s) (WithLp.toLp 2 (0, u s))) =
        ∫ s in Set.Ioc τ T,
          plateSemigroup basis lam rho (1 - (s - τ)) (WithLp.toLp 2 (0, u₁ (s - τ))) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp only [u, Set.indicator_of_mem hs, show T - s = 1 - (s - τ) by dsimp [τ]; ring]
    have hshift : (∫ s in τ..T, plateSemigroup basis lam rho (T - s) (WithLp.toLp 2 (0, u s))) =
        ∫ r in (0 : ℝ)..1, plateSemigroup basis lam rho (1 - r) (WithLp.toLp 2 (0, u₁ r)) := by
      rw [intervalIntegral.integral_of_le (by linarith : τ ≤ T), hcongr_set,
        ← intervalIntegral.integral_of_le (by linarith : τ ≤ T)]
      simpa only [sub_self, show T - τ = 1 by dsimp [τ]; ring] using
        intervalIntegral.integral_comp_sub_right
          (fun r ↦ plateSemigroup basis lam rho (1 - r) (WithLp.toLp 2 (0, u₁ r))) τ (a := τ)
          (b := T)
    rw [plateMildSolution_def, show plateSemigroup basis lam rho T x₀ =
      plateSemigroup basis lam rho 1 y₀ from by rw [show T = 1 + τ by dsimp [τ]; ring,
        plateSemigroup_add basis (fun k ↦ hlam₀.le.trans (hlow k)) hrho.le zero_le_one hτ]; rfl,
      ← intervalIntegral.integral_add_adjacent_intervals (hint.mono_set (by
        rw [Set.uIcc_of_le hτ, Set.uIcc_of_le hT_pos.le]; exact Set.Icc_subset_Icc_right
          (by linarith))) (hint.mono_set (by
        rw [Set.uIcc_of_le (by linarith : τ ≤ T), Set.uIcc_of_le hT_pos.le]
        exact Set.Icc_subset_Icc_left hτ)), hzero, zero_add, hshift]
    exact (isPlateNullControl_plateConstructiveNullControl basis zero_lt_one hrho hlam₀ hlow y₀).2
  have hnorm_eq : plateControlL2Norm T u = plateControlL2Norm 1 u₁ := by
    rw [plateControlL2Norm_def, plateControlL2Norm_def]; congr 1
    rw [intervalIntegral.integral_of_le hT_pos.le,
      show (fun t ↦ ‖u t‖ ^ 2) = Set.indicator (Set.Ioc τ T) (fun t ↦ ‖u₁ (t - τ)‖ ^ 2) from
        funext fun t ↦ by by_cases ht : t ∈ Set.Ioc τ T <;> simp [u, ht],
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_left hτ),
      ← intervalIntegral.integral_of_le (by linarith : τ ≤ T)]
    simpa only [sub_self, show T - τ = 1 by dsimp [τ]; ring] using
      intervalIntegral.integral_comp_sub_right (fun r ↦ ‖u₁ r‖ ^ 2) τ (a := τ) (b := T)
  refine ⟨u, ⟨hu_mem, hu_steer⟩, ?_⟩; rw [hnorm_eq]
  exact (hK1 y₀).trans ((mul_le_mul_of_nonneg_left (((plateSemigroup basis lam rho τ).le_opNorm
    x₀).trans (mul_le_mul_of_nonneg_right
      (norm_plateSemigroup_le_exp_decay basis hlam₀.le hlow hrho hτ) (norm_nonneg _)))
    hK1_nn).trans_eq (by ring))

/-- **Uniform `O(T^{-3/2})` upper bound on the minimal energy `\eqref{minnorm}`**:
there exists `C > 0` depending only on `rho` and `lam₀` such that for every separable Hilbert
space `H` with Hilbert basis `basis`, every eigenvalue sequence `lam k ≥ lam₀ > 0`, and every
horizon `T > 0`, `plateMinimalEnergy basis lam rho T ≤ C * T ^ (-(3 / 2 : ℝ))`. -/
theorem exists_plateMinimalEnergy_le_blowup {rho lam₀ : ℝ} (hrho : 0 < rho) (hlam₀ : 0 < lam₀) :
    ∃ C > 0, ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ), (∀ k, lam₀ ≤ lam k) →
      ∀ {T : ℝ}, 0 < T → plateMinimalEnergy basis lam rho T ≤ C * T ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨K, hK, hms⟩ := plateControlL2Norm_plateConstructiveNullControl_le hrho hlam₀
  let α := modalDecayRate rho * lam₀; have hα : 0 < α := mul_pos (modalDecayRate_pos hrho) hlam₀
  let C_small := 2 * K; let C_large := 2 * K * modalDecayConst rho * Real.exp α * (2 / α ^ 2)
  refine ⟨max C_small C_large, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro H _ _ _ basis lam hlow T hT
  have hS_ne : { r : ℝ | ∃ x₀ : WithLp 2 (H × H), ‖x₀‖ = 1 ∧
      r = plateMinSteeringNorm basis lam rho T x₀ }.Nonempty :=
    ⟨_, WithLp.toLp 2 (basis 0, (0 : H)), by
      have hsq : ‖WithLp.toLp 2 (basis 0, (0 : H))‖ ^ 2 = 1 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [basis.orthonormal.1 0]
      nlinarith [norm_nonneg (WithLp.toLp 2 (basis 0, (0 : H)))], rfl⟩
  rw [plateMinimalEnergy_def]; refine csSup_le hS_ne ?_; rintro r ⟨x₀, hx₀, rfl⟩
  have hBdd : BddBelow { q : ℝ | ∃ u, IsPlateNullControl basis lam rho T x₀ u ∧
      q = plateControlL2Norm T u } := ⟨0, fun q ⟨u, _, hq⟩ ↦ hq ▸ Real.sqrt_nonneg _⟩
  by_cases hT1 : T ≤ 1
  · have hnorm_le := hms basis lam hlow hT x₀; rw [hx₀, mul_one] at hnorm_le
    have hpow_le : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(3 / 2 : ℝ)) := by
      rw [show T ^ (-(1 / 2 : ℝ)) = T * T ^ (-(3 / 2 : ℝ)) from by
        calc T ^ (-(1 / 2 : ℝ)) = T ^ ((1 : ℝ) + (-(3 / 2 : ℝ))) := by norm_num
          _ = T * T ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_add hT, Real.rpow_one]]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hT.le _) hT1
    have h2 : K * (T ^ (-(1 / 2 : ℝ)) + T ^ (-(3 / 2 : ℝ))) ≤ C_small * T ^ (-(3 / 2 : ℝ)) := by
      dsimp only [C_small]; linarith [mul_le_mul_of_nonneg_left hpow_le hK.le]
    exact (csInf_le hBdd ⟨_, isPlateNullControl_plateConstructiveNullControl basis hT hrho hlam₀
      hlow x₀, rfl⟩).trans (hnorm_le.trans (h2.trans (mul_le_mul_of_nonneg_right
        (le_max_left C_small C_large) (Real.rpow_nonneg hT.le _))))
  · push Not at hT1
    obtain ⟨u, hu_null, hu_norm⟩ := wait_then_steer_nullControl basis (K₁ := 2 * K) hrho hlam₀
      hlow hT1.le (by positivity) (fun y₀ ↦ by
        have h1 := hms basis lam hlow (T := 1) zero_lt_one y₀; norm_num at h1; linarith) x₀
    rw [hx₀, mul_one] at hu_norm
    have hexp_poly : Real.exp (-α * (T - 1)) ≤ Real.exp α * (2 / α ^ 2) * T ^ (-(3 / 2 : ℝ)) := by
      have hT32_le := Real.rpow_le_rpow_of_exponent_le hT1.le (by norm_num : (3 / 2 : ℝ) ≤ 2)
      have hfac := Real.pow_div_factorial_le_exp (x := α * T) (by positivity) 2
      have hfac2 : T ^ 2 * Real.exp (-α * T) ≤ 2 / α ^ 2 := by
        rw [Nat.factorial_two, Nat.cast_ofNat, mul_pow, div_le_iff₀ zero_lt_two] at hfac
        rw [show -α * T = -(α * T) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hα)]
        simpa [Real.exp_eq_exp_ℝ, mul_comm, mul_assoc] using hfac
      have hsplit : Real.exp (-α * (T - 1)) = Real.exp α * Real.exp (-α * T) := by
        rw [← Real.exp_add]; congr 1; ring
      have hcancel : T ^ (3 / 2 : ℝ) * T ^ (-(3 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hT, add_neg_cancel, Real.rpow_zero]
      calc Real.exp (-α * (T - 1))
          = Real.exp α * Real.exp (-α * T) := hsplit
        _ = Real.exp α * (T ^ (3 / 2 : ℝ) * Real.exp (-α * T)) * T ^ (-(3 / 2 : ℝ)) := by
            rw [← mul_one (Real.exp α * Real.exp (-α * T)), ← hcancel]; ring
        _ ≤ Real.exp α * (T ^ 2 * Real.exp (-α * T)) * T ^ (-(3 / 2 : ℝ)) := by
            gcongr; simpa using hT32_le
        _ ≤ Real.exp α * (2 / α ^ 2) * T ^ (-(3 / 2 : ℝ)) := by gcongr
    have hfinal : 2 * K * modalDecayConst rho * Real.exp (-modalDecayRate rho * lam₀ * (T - 1)) ≤
        C_large * T ^ (-(3 / 2 : ℝ)) := by
      rw [show -modalDecayRate rho * lam₀ * (T - 1) = -α * (T - 1) by dsimp [α]; ring]
      exact (mul_le_mul_of_nonneg_left hexp_poly
        (mul_nonneg (mul_nonneg zero_le_two hK.le) (modalDecayConst_pos hrho).le)).trans_eq
        (by dsimp [C_large]; ring)
    exact (csInf_le hBdd ⟨u, hu_null, rfl⟩).trans (hu_norm.trans (hfinal.trans
      (mul_le_mul_of_nonneg_right (le_max_right C_small C_large) (Real.rpow_nonneg hT.le _))))

/-- **Sharp matching `Ω(T^{-3/2})` lower bound for small horizons `T ∈ (0, T₁]`**:
testing on the ground mode `x₀ = WithLp.toLp 2 (basis 0, 0)`, every null controller for `x₀`
has `L²(0, T; H)` norm at least `c * T ^ (-(3 / 2 : ℝ))`. -/
theorem exists_plateMinimalEnergy_ge_blowup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    {rho lam₀ : ℝ} (hrho : 0 < rho) (hlam₀ : 0 < lam₀) (hlow : ∀ k, lam₀ ≤ lam k) :
    ∃ c > 0, ∃ T₁ > 0, ∀ {T : ℝ}, T ∈ Set.Ioc 0 T₁ →
      c * T ^ (-(3 / 2 : ℝ)) ≤ plateMinimalEnergy basis lam rho T := by
  let M₀ := modalPlateMatrix (lam 0) rho
  let K : ℝ := ‖M₀‖ * Real.exp ‖M₀‖ + 1; have hK : 0 < K := by positivity
  let c : ℝ := Real.sqrt 3 / K
  refine ⟨c, div_pos (Real.sqrt_pos.mpr zero_lt_three) hK, 1, zero_lt_one, fun {T} hT ↦ ?_⟩
  have hT_pos : 0 < T := hT.1; have hT_le1 : T ≤ 1 := hT.2
  let x₀ : WithLp 2 (H × H) := WithLp.toLp 2 (basis 0, (0 : H))
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [x₀, basis.orthonormal.1 0]
    nlinarith [norm_nonneg x₀]
  have hS_bdd : BddAbove { r : ℝ | ∃ y₀ : WithLp 2 (H × H), ‖y₀‖ = 1 ∧
      r = plateMinSteeringNorm basis lam rho T y₀ } := by
    obtain ⟨K_ms, _, hms⟩ := plateControlL2Norm_plateConstructiveNullControl_le hrho hlam₀
    refine ⟨K_ms * (T ^ (-(1 / 2 : ℝ)) + T ^ (-(3 / 2 : ℝ))), fun r ⟨y₀, hy₀, hr⟩ ↦ hr ▸ ?_⟩
    have hBdd_y : BddBelow { q : ℝ | ∃ u, IsPlateNullControl basis lam rho T y₀ u ∧
        q = plateControlL2Norm T u } := ⟨0, fun q ⟨u, _, hq⟩ ↦ hq ▸ Real.sqrt_nonneg _⟩
    have hnorm_y := hms basis lam hlow hT_pos y₀; rw [hy₀, mul_one] at hnorm_y
    exact (csInf_le hBdd_y ⟨_, isPlateNullControl_plateConstructiveNullControl basis hT_pos hrho
      hlam₀ hlow y₀, rfl⟩).trans hnorm_y
  calc c * T ^ (-(3 / 2 : ℝ))
      ≤ plateMinSteeringNorm basis lam rho T x₀ := ?_
    _ ≤ plateMinimalEnergy basis lam rho T := le_csSup hS_bdd ⟨x₀, hx₀_norm, rfl⟩
  rw [plateMinSteeringNorm_def]
  refine le_csInf ⟨_, _, isPlateNullControl_plateConstructiveNullControl basis hT_pos hrho hlam₀
    hlow x₀, rfl⟩ ?_
  rintro r ⟨u, ⟨hu_mem, hu_steer⟩, rfl⟩
  have hmode0 := plateMildSolution_mode_eq basis ⟨hT_pos.le, le_rfl⟩
    (hlam₀.le.trans (hlow 0)) hrho.le x₀ hu_mem (k := 0)
  rw [show ![basis.repr x₀.fst 0, basis.repr x₀.snd 0] = ![1, 0] from by
      ext i; fin_cases i <;> simp [x₀, basis.repr_apply_apply, basis.orthonormal.1 0],
    show ![basis.repr (plateMildSolution basis lam rho x₀ u T).fst 0,
      basis.repr (plateMildSolution basis lam rho x₀ u T).snd 0] = 0 from by
      rw [hu_steer]; ext i; fin_cases i <;> simp] at hmode0
  let u₀ : ℝ → ℝ := fun s ↦ basis.repr (u s) 0
  have hu0_mem : MemLp u₀ 2 (volume.restrict (Set.Ioc 0 T)) := by
    rw [show u₀ = fun s ↦ innerSL ℝ (basis 0) (u s) from
      funext fun s ↦ by simp [u₀, basis.repr_apply_apply]]
    exact (innerSL ℝ (basis 0)).comp_memLp' hu_mem
  have hu0_int : IntervalIntegrable u₀ volume 0 T := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 T)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mpr
      (hu0_mem.integrable one_le_two)
  have hforce_int : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((T - s) • M₀) *ᵥ ![0, u₀ s]) volume 0 T := by
    have hcontM := (continuous_exp_smul_modal M₀).comp
      (continuous_const.sub continuous_id : Continuous fun s : ℝ ↦ T - s)
    have hcomp : ∀ i : Fin 2, IntegrableOn
        (fun s ↦ NormedSpace.exp ((T - s) • M₀) i 1 * u₀ s) (Set.Ioc 0 T) volume := fun i ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mp
        (hu0_int.continuousOn_smul ((continuous_apply 1).comp
          ((continuous_apply i).comp hcontM)).continuousOn)
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mpr ?_
    have hsum : IntegrableOn
        (fun s ↦ (NormedSpace.exp ((T - s) • M₀) 0 1 * u₀ s) • Pi.single (0 : Fin 2) 1 +
          (NormedSpace.exp ((T - s) • M₀) 1 1 * u₀ s) • Pi.single (1 : Fin 2) 1)
        (Set.Ioc 0 T) volume :=
      ((hcomp 0).smul_const _).add ((hcomp 1).smul_const _)
    exact hsum.congr_fun
      (fun s _ ↦ by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      measurableSet_Ioc
  let L_inv := (NormedSpace.exp ((-T) • M₀)).mulVecLin.toContinuousLinearMap
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  have h_eq0 := congrArg (p₀.comp L_inv) hmode0.symm
  change (p₀.comp L_inv)
      (Matrix.linearVariationOfConstants M₀ (fun s ↦ ![0, u₀ s]) 0 ![1, 0] T) =
    (p₀.comp L_inv) 0 at h_eq0
  rw [map_zero, Matrix.linearVariationOfConstants_def, sub_zero, map_add,
    ← (p₀.comp L_inv).intervalIntegral_comp_comm hforce_int] at h_eq0
  let g₀ : ℝ → ℝ := fun s ↦ (NormedSpace.exp ((-s) • M₀) *ᵥ ![0, 1]) 0
  have hint_eq0 :
      ∫ s in (0 : ℝ)..T, (p₀.comp L_inv) (NormedSpace.exp ((T - s) • M₀) *ᵥ ![0, u₀ s]) =
        ∫ s in (0 : ℝ)..T, g₀ s * u₀ s := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change (NormedSpace.exp ((-T) • M₀) *ᵥ (NormedSpace.exp ((T - s) • M₀) *ᵥ ![0, u₀ s])) 0 = _
    rw [Matrix.mulVec_mulVec, ← Matrix.exp_add_of_commute ((-T) • M₀) ((T - s) • M₀)
      (((Commute.refl M₀).smul_left (-T)).smul_right (T - s)), ← add_smul,
      show -T + (T - s) = -s by ring]
    simp only [g₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_add, mul_one]
  have hhom_id : (p₀.comp L_inv) (NormedSpace.exp (T • M₀) *ᵥ ![1, 0]) = 1 := by
    change (NormedSpace.exp ((-T) • M₀) *ᵥ (NormedSpace.exp (T • M₀) *ᵥ ![1, 0])) 0 = 1
    rw [Matrix.mulVec_mulVec, ← Matrix.exp_add_of_commute ((-T) • M₀) (T • M₀)
      (((Commute.refl M₀).smul_left (-T)).smul_right T), ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero, Matrix.one_mulVec]
    rfl
  rw [hhom_id, hint_eq0] at h_eq0
  have habs_int : 1 ≤ ∫ s in (0 : ℝ)..T, |g₀ s| * |u₀ s| := by
    rw [show (1 : ℝ) = |∫ s in (0 : ℝ)..T, g₀ s * u₀ s| by
      rw [show ∫ s in (0 : ℝ)..T, g₀ s * u₀ s = -1 by linarith]; norm_num]
    exact (intervalIntegral.abs_integral_le_integral_abs hT_pos.le).trans_eq
      (intervalIntegral.integral_congr fun s _ ↦ abs_mul _ _)
  have hg₀_bound : ∀ s ∈ Set.Icc (0 : ℝ) T, |g₀ s| ≤ K * s := fun s hs ↦ by
    have hg_eq : g₀ s = (NormedSpace.exp (s • (-M₀)) - 1) 0 1 := by
      dsimp only [g₀]; rw [Matrix.sub_apply, show (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 by rfl,
        sub_zero, smul_neg, ← neg_smul]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have htaylor := Matrix.norm_toEuclideanCLM_exp_smul_sub_one_le (-M₀) hs.1
    rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM, norm_neg] at htaylor
    have hexp_le := Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg M₀) (hs.2.trans hT_le1))
    calc |g₀ s| ≤ ‖NormedSpace.exp (s • (-M₀)) - 1‖ :=
          hg_eq ▸ Matrix.norm_apply_le_l2_opNorm (NormedSpace.exp (s • (-M₀)) - 1) 0 1
      _ ≤ s * ‖M₀‖ * Real.exp (s * ‖M₀‖) := htaylor
      _ ≤ (‖M₀‖ * Real.exp ‖M₀‖) * s := by nlinarith [mul_nonneg hs.1 (norm_nonneg M₀)]
      _ ≤ K * s := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs.1
  have hg₀_cont : Continuous g₀ := ((continuous_apply 1).comp ((continuous_apply 0).comp
    ((continuous_exp_smul_modal M₀).comp continuous_neg))).congr fun s ↦ by
    change NormedSpace.exp ((-s) • M₀) 0 1 = (NormedSpace.exp ((-s) • M₀) *ᵥ ![0, 1]) 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]
        exact memLp_of_continuousOn_Icc (T := T) hg₀_cont.abs.continuousOn)
    (by rw [ENNReal.ofReal_ofNat]; exact hu0_mem.norm)
  simp only [Real.rpow_two, one_div] at hcs
  rw [← intervalIntegral.integral_of_le hT_pos.le, ← intervalIntegral.integral_of_le hT_pos.le,
    ← intervalIntegral.integral_of_le hT_pos.le] at hcs
  have hg_sq_le : ∫ s in (0 : ℝ)..T, |g₀ s| ^ 2 ≤ K ^ 2 * T ^ 3 / 3 := by
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ (K * s) ^ 2) volume 0 T :=
      (continuous_const.mul continuous_id |>.pow 2).intervalIntegrable 0 T
    exact (intervalIntegral.integral_mono_on hT_pos.le
      ((hg₀_cont.abs.pow 2).intervalIntegrable 0 T) hint2 fun s hs ↦
      pow_le_pow_left₀ (abs_nonneg _) (hg₀_bound s hs) 2).trans_eq (by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
        (((hasDerivAt_pow 3 s).const_mul (K ^ 2)).div_const 3).congr_deriv (by ring)) hint2)
  have hu₀_sq_le : ∫ s in (0 : ℝ)..T, |u₀ s| ^ 2 ≤ ∫ s in (0 : ℝ)..T, ‖u s‖ ^ 2 :=
    intervalIntegral.integral_mono_on hT_pos.le
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mpr
        ((memLp_two_iff_integrable_sq hu0_mem.norm.aestronglyMeasurable).mp hu0_mem.norm))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mpr
        ((memLp_two_iff_integrable_sq_norm hu_mem.aestronglyMeasurable).mp hu_mem))
      fun s _ ↦ pow_le_pow_left₀ (abs_nonneg _) (by
        simpa [u₀, basis.repr_apply_apply, basis.orthonormal.1 0] using
          norm_inner_le_norm (𝕜 := ℝ) (basis 0) (u s)) 2
  have hg_rpow : (∫ s in (0 : ℝ)..T, |g₀ s| ^ 2) ^ (2 : ℝ)⁻¹ ≤
      (K / Real.sqrt 3) * T ^ (3 / 2 : ℝ) := by
    rw [← one_div, ← Real.sqrt_eq_rpow]; refine (Real.sqrt_le_sqrt hg_sq_le).trans_eq ?_
    rw [show K ^ 2 * T ^ 3 / 3 = (K ^ 2 / 3) * T ^ 3 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_div (sq_nonneg K), Real.sqrt_sq hK.le, show Real.sqrt (T ^ 3) = T ^ (3 / 2 : ℝ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num]
  have hu_rpow : (∫ s in (0 : ℝ)..T, |u₀ s| ^ 2) ^ (2 : ℝ)⁻¹ ≤ plateControlL2Norm T u := by
    rw [← one_div, ← Real.sqrt_eq_rpow, plateControlL2Norm_def]
    exact Real.sqrt_le_sqrt hu₀_sq_le
  have hdiv : 1 / ((K / Real.sqrt 3) * T ^ (3 / 2 : ℝ)) ≤ plateControlL2Norm T u := by
    rw [div_le_iff₀ (mul_pos (div_pos hK (Real.sqrt_pos.mpr zero_lt_three))
      (Real.rpow_pos_of_pos hT_pos _)), mul_comm]
    exact habs_int.trans (hcs.trans (mul_le_mul hg_rpow hu_rpow
      (Real.rpow_nonneg (intervalIntegral.integral_nonneg hT_pos.le fun _ _ ↦ sq_nonneg _) _)
      (by positivity)))
  refine le_trans ?_ hdiv
  rw [one_div, mul_inv, Real.rpow_neg hT_pos.le,
    show (K / Real.sqrt 3)⁻¹ = c by dsimp [c]; rw [inv_div]]

/-- **Concrete Dirichlet plate null controllability and `T^{-3/2}` blow-up rate** on any
nonempty bounded open domain `Omega ⊂ ℝ²`: using the canonical Dirichlet Laplacian eigenbasis
`0 < λ₀ ≤ λ₁ ≤ ⋯ → ∞` on `L²(Omega)`, **(NC)** is solvable for every `T > 0` and every
`(v₀, w₀) ∈ L²(Omega) × L²(Omega)`, and `plateMinimalEnergy` satisfies the uniform `O(T^{-3/2})`
upper bound for all `T > 0` and matching `Ω(T^{-3/2})` lower bound on `(0, T₁]`. -/
theorem theorem_blowuprate_dirichlet_plate
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {rho : ℝ} (hrho : 0 < rho) :
    ∃ (basis : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))))
      (lam : ℕ → ℝ) (φ : ℕ → TauCeti.W1p0 volume Omega 2),
      0 < lam 0 ∧ Monotone lam ∧ Filter.Tendsto lam Filter.atTop Filter.atTop ∧
      (∀ k, TauCeti.W1p.value (φ k : TauCeti.W1p volume Omega 2) = basis k) ∧
      (∀ (k : ℕ) (v : TauCeti.W1p0 volume Omega 2),
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (φ k : TauCeti.W1p volume Omega 2)
          (v : TauCeti.W1p volume Omega 2) =
          lam k * ⟪TauCeti.W1p.value (φ k : TauCeti.W1p volume Omega 2),
            TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2)⟫_ℝ) ∧
      (∀ (T : ℝ), 0 < T →
        ∀ x₀ : WithLp 2
          (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) ×
            Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))),
          ∃ u, IsPlateNullControl basis lam rho T x₀ u) ∧
      (∃ C > 0, ∀ {T : ℝ}, 0 < T →
        plateMinimalEnergy basis lam rho T ≤ C * T ^ (-(3 / 2 : ℝ))) ∧
      (∃ c > 0, ∃ T₁ > 0, ∀ {T : ℝ}, T ∈ Set.Ioc 0 T₁ →
        c * T ^ (-(3 / 2 : ℝ)) ≤ plateMinimalEnergy basis lam rho T) := by
  refine (TauCeti.PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone
    hOmega_bdd hOmega_nonempty).elim fun basis h ↦ h.elim fun lam h ↦ h.elim fun φ h ↦ ?_
  have hlow : ∀ k : ℕ, lam 0 ≤ lam k := fun k ↦ h.2.1 (Nat.zero_le k)
  obtain ⟨C, hC, hup⟩ := exists_plateMinimalEnergy_le_blowup hrho h.1
  obtain ⟨c, hc, T₁, hT₁, hlo⟩ := exists_plateMinimalEnergy_ge_blowup basis hrho h.1 hlow
  exact ⟨basis, lam, φ, h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    fun T hT x₀ ↦ ⟨plateConstructiveNullControl basis lam rho T x₀,
      isPlateNullControl_plateConstructiveNullControl basis hT hrho h.1 hlow x₀⟩,
    ⟨C, hC, fun {T} hT ↦ hup basis lam hlow hT⟩, ⟨c, hc, T₁, hT₁, hlo⟩⟩

/-- Non-vacuity check: on the open unit ball in `ℝ²`, the hypotheses of
`theorem_blowuprate_dirichlet_plate` are satisfied. -/
theorem exists_concrete_domain_plate_blowuprate {rho : ℝ} (hrho : 0 < rho) :
    ∃ (Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
      (basis : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))))
      (lam : ℕ → ℝ),
      0 < lam 0 ∧ Monotone lam ∧
      (∃ C > 0, ∀ {T : ℝ}, 0 < T →
        plateMinimalEnergy basis lam rho T ≤ C * T ^ (-(3 / 2 : ℝ))) ∧
      (∃ c > 0, ∃ T₁ > 0, ∀ {T : ℝ}, T ∈ Set.Ioc 0 T₁ →
        c * T ^ (-(3 / 2 : ℝ)) ≤ plateMinimalEnergy basis lam rho T) := by
  let Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨0, Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨basis, lam, _, hlam0, hmono, _, _, _, _, hup, hlo⟩ :=
    theorem_blowuprate_dirichlet_plate (Metric.isBounded_ball : Bornology.IsBounded
      (Omega : Set (EuclideanSpace ℝ (Fin 2)))) hOmega_ne hrho
  exact ⟨Omega, basis, lam, hlam0, hmono, hup, hlo⟩

end ConstructiveControlUniform

end Papers.arxiv_2209_08486
