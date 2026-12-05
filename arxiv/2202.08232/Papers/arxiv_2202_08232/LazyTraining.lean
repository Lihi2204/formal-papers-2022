module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfan Abedi, Salman Beigi, Leila Taghavi,
   "Quantum Lazy Training", arXiv:2202.08232, https://arxiv.org/abs/2202.08232, DOI:
   https://doi.org/10.22331/q-2023-04-27-989. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2202_08232.LightCone
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.FlowExistence

/-!
# Quantum Lazy Training and Exponential Convergence of the Linearized Model

This module formalizes Theorem 2 (`thm:lazy`, parts (i)–(iv), Equation `eq:bound-Delta`), global
existence of both quantum and linearized gradient flows via `TauCeti.negativeGradientFlow`, and
Remark 3 (`rem:exp-training`) of Abedi, Beigi, and Taghavi, *Quantum Lazy Training*
(`arXiv:2202.08232`):

* `GeometricallyLocalPQC.theorem_lazy_param_deriv_bound` (Theorem 2(i)):
  `|∂_t θ_j^{(t)}| ≤ lazyParamCoeff · √(L(Θ^{(0)}) / m)`.
* `GeometricallyLocalPQC.theorem_lazy_kernel_deriv_bound` (Theorem 2(ii)):
  `|∂_t K_{Θ^{(t)}}(x, x')| ≤ lazyKernelCoeff · √(L(Θ^{(0)}) / m)`.
* `GeometricallyLocalPQC.theorem_lazy_discrepancy_bound` (Theorem 2(iii), `eq:bound-Delta`):
  `Δ(t) ≤ lazyDiscrepancyCoeff · L(Θ^{(0)}) t² / √m`.
* `GeometricallyLocalPQC.theorem_lazy_loss_diff_bound` (Theorem 2(iv)):
  `|L(Θ^{(t)}) - L̄(Θ̄^{(t)})| ≤ lazyKernelCoeff · L(Θ^{(0)})^{3/2} t² / √m`.
* `GeometricallyLocalPQC.exists_gradientFlow` and `exists_linearizedGradientFlow`: global
  existence of both gradient-flow trajectories for every initialization `Θ₀`.
* `remark_linearized_evolution_exp` and `remark_linearized_exponential_decay` (Remark 3,
  `rem:exp-training`): exact matrix-exponential solution `F̄(t) - Y = exp(-(t/n) K₀) (F̄(0) - Y)`
  and exponential loss decay under a strictly positive lower eigenvalue bound on `K₀`.
-/

public section

namespace Papers.arxiv_2202_08232

open Matrix Finset
open scoped NNReal RealInnerProductSpace

/-! ### Auxiliary inequalities and calculus helpers -/

/-- Cauchy–Schwarz average inequality: `(1/n) ∑ |a_i| ≤ √((1/n) ∑ a_i²)`. -/
private theorem mean_abs_le_sqrt_mean_sq {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    (1 / (n : ℝ)) * ∑ i : Fin n, |a i| ≤ Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, a i ^ 2) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcs : (∑ i : Fin n, (1 : ℝ) * |a i|) ^ 2 ≤
      (∑ _i : Fin n, (1 : ℝ) ^ 2) * (∑ i : Fin n, |a i| ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => |a i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs] at hcs
  apply Real.le_sqrt_of_sq_le
  have hsq : ((1 / (n : ℝ)) * ∑ i : Fin n, |a i|) ^ 2 =
      ((∑ i : Fin n, |a i|) ^ 2) / ((n : ℝ) ^ 2) := by ring
  rw [hsq, div_le_iff₀ (sq_pos_of_pos hnR)]
  calc
    (∑ i : Fin n, |a i|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, a i ^ 2 := hcs
    _ = 1 / (n : ℝ) * (∑ i : Fin n, a i ^ 2) * (n : ℝ) ^ 2 := by field_simp

/-- Differential inequality helper avoiding division by `Δ(t)` at `Δ(t) = 0`:
if `Δ : ℝ → ℝ` is nonnegative with `Δ 0 = 0`, `t ↦ (1/2) Δ(t)²` is differentiable on `ℝ` with
derivative `≤ α t Δ(t)` for all `t ≥ 0` (where `0 ≤ α`), then `Δ(t) ≤ (α / 2) t²` for `t ≥ 0`. -/
private theorem le_half_mul_sq_of_half_sq_deriv_le {Δ : ℝ → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hnn : ∀ t, 0 ≤ Δ t) (h0 : Δ 0 = 0)
    (hderiv : ∀ t : ℝ, ∃ d : ℝ, HasDerivAt (fun s => (1 / 2 : ℝ) * Δ s ^ 2) d t ∧
      (0 ≤ t → d ≤ α * t * Δ t))
    {t : ℝ} (ht : 0 ≤ t) :
    Δ t ≤ (α / 2) * t ^ 2 := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  let g : ℝ → ℝ := fun s => Real.sqrt (Δ s ^ 2 + δ ^ 2) - (α / 2) * s ^ 2
  have hpos (s : ℝ) : 0 < Δ s ^ 2 + δ ^ 2 := by positivity
  have hdiff (s : ℝ) : ∃ d : ℝ, HasDerivAt g d s ∧ (0 ≤ s → d ≤ 0) := by
    obtain ⟨d, hd, hle⟩ := hderiv s
    have hsq : HasDerivAt (fun u => Δ u ^ 2 + δ ^ 2) (2 * d) s := by
      have h2 := hd.const_mul 2
      have hadd := h2.add_const (δ ^ 2)
      convert hadd using 1
      ext u
      ring
    have hsqrt : HasDerivAt (fun u => Real.sqrt (Δ u ^ 2 + δ ^ 2))
        ((2 * d) / (2 * Real.sqrt (Δ s ^ 2 + δ ^ 2))) s :=
      hsq.sqrt (ne_of_gt (hpos s))
    have hquad : HasDerivAt (fun u => (α / 2) * u ^ 2) (α * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul (α / 2) using 1
      ring
    refine ⟨(2 * d) / (2 * Real.sqrt (Δ s ^ 2 + δ ^ 2)) - α * s, hsqrt.sub hquad, fun hs => ?_⟩
    have hrad : 0 < Real.sqrt (Δ s ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (hpos s)
    have hΔle : Δ s ≤ Real.sqrt (Δ s ^ 2 + δ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq (hnn s)]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
    have hsimp : (2 * d) / (2 * Real.sqrt (Δ s ^ 2 + δ ^ 2)) =
        d / Real.sqrt (Δ s ^ 2 + δ ^ 2) := by
      field_simp
    rw [hsimp, sub_nonpos, div_le_iff₀ hrad]
    calc
      d ≤ α * s * Δ s := hle hs
      _ ≤ α * s * Real.sqrt (Δ s ^ 2 + δ ^ 2) :=
        mul_le_mul_of_nonneg_left hΔle (mul_nonneg hα hs)
  have hanti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (fun s _ => (hdiff s).choose_spec.1.continuousAt.continuousWithinAt)
    · exact fun s _ => (hdiff s).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
      obtain ⟨d, hd, hdle⟩ := hdiff s
      rw [hd.deriv]
      exact hdle hs0
  have hgt : g t ≤ g 0 := hanti (Set.mem_Ici.mpr le_rfl) ht ht
  have hg0 : g 0 = δ := by
    simp only [g, h0, zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_zero, sub_zero,
      Real.sqrt_sq (le_of_lt hδ)]
  have hΔt : Δ t ≤ Real.sqrt (Δ t ^ 2 + δ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (hnn t)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
  simp only [g, hg0] at hgt
  linarith

/-! ### Theorem 2: Lazy Training Bounds (`thm:lazy`) -/

namespace GeometricallyLocalPQC

variable {m p : ℕ} {X : Type*} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
variable (C : GeometricallyLocalPQC m p X G)

/-- Explicit geometric constant for Theorem 2(i): `2 √2 · c · (maxDeg + 1)^coneRadius`. -/
noncomputable def lazyParamCoeff : ℝ :=
  2 * Real.sqrt 2 * C.derivBound * ((C.maxDeg + 1) ^ C.coneRadius : ℝ)

/-- Explicit geometric constant for Theorem 2(ii) and 2(iv):
`32 √2 · c³ (1 + c) · maxParamsPerSite² · (maxDeg + 1)^(4 · coneRadius)`. -/
noncomputable def lazyKernelCoeff : ℝ :=
  32 * Real.sqrt 2 * C.derivBound ^ 3 * (1 + C.derivBound) *
    (C.maxParamsPerSite : ℝ) ^ 2 * ((C.maxDeg + 1) ^ (4 * C.coneRadius) : ℝ)

/-- Explicit geometric constant for Theorem 2(iii) (`eq:bound-Delta`):
`(√2 / 2) · lazyKernelCoeff = 32 · c³ (1 + c) · maxParamsPerSite² · (maxDeg + 1)^(4·coneRadius)`.
-/
noncomputable def lazyDiscrepancyCoeff : ℝ :=
  (Real.sqrt 2 / 2) * C.lazyKernelCoeff

theorem lazyParamCoeff_nonneg : 0 ≤ C.lazyParamCoeff := by
  unfold lazyParamCoeff
  have := le_of_lt C.derivBound_pos
  positivity

theorem lazyKernelCoeff_nonneg : 0 ≤ C.lazyKernelCoeff := by
  unfold lazyKernelCoeff
  have := le_of_lt C.derivBound_pos
  positivity

theorem lazyDiscrepancyCoeff_nonneg : 0 ≤ C.lazyDiscrepancyCoeff := by
  unfold lazyDiscrepancyCoeff
  have := C.lazyKernelCoeff_nonneg
  positivity

/-- Uniform bound on each partial derivative of the full model function `f(Θ, x)`:
`|∂_j f(Θ, x)| ≤ 2 c · (maxDeg + 1)^coneRadius / √m`. -/
theorem abs_partialDeriv_modelFn_le (j : Fin p) (Θ : EuclideanSpace ℝ (Fin p)) (x : X) :
    |partialDeriv j (fun θ => C.modelFn θ x) Θ| ≤
      2 * C.derivBound * ((C.maxDeg + 1) ^ C.coneRadius : ℝ) / Real.sqrt m := by
  rw [C.partialDeriv_modelFn_eq_sum_revLightCone j Θ x, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt m)]
  have hc0 : 0 ≤ C.derivBound := le_of_lt C.derivBound_pos
  have hcard : ((C.revLightCone j).card : ℝ) ≤ ((C.maxDeg + 1) ^ C.coneRadius : ℝ) := by
    exact_mod_cast C.card_revLightCone_le j
  calc
    (1 / Real.sqrt m) * |∑ k ∈ C.revLightCone j, partialDeriv j (fun θ => C.localModelFn k θ x) Θ|
      ≤ (1 / Real.sqrt m) *
          ∑ k ∈ C.revLightCone j, |partialDeriv j (fun θ => C.localModelFn k θ x) Θ| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / Real.sqrt m) * ∑ _k ∈ C.revLightCone j, (2 * C.derivBound) := by
        gcongr with k _
        exact C.abs_partialDeriv_localModelFn_le k j Θ x
    _ = (1 / Real.sqrt m) * (((C.revLightCone j).card : ℝ) * (2 * C.derivBound)) := by
        simp [Finset.sum_const]
    _ ≤ (1 / Real.sqrt m) * (((C.maxDeg + 1) ^ C.coneRadius : ℝ) * (2 * C.derivBound)) := by
        gcongr
    _ = 2 * C.derivBound * ((C.maxDeg + 1) ^ C.coneRadius : ℝ) / Real.sqrt m := by ring

/-- Uniform bound on each mixed second partial derivative of `f(Θ, x)`. -/
theorem abs_partialDeriv₂_modelFn_le (i j : Fin p) (Θ : EuclideanSpace ℝ (Fin p)) (x : X) :
    |partialDeriv₂ i j (fun θ => C.modelFn θ x) Θ| ≤
      2 * C.derivBound * (1 + C.derivBound) * ((C.maxDeg + 1) ^ C.coneRadius : ℝ) /
        Real.sqrt m := by
  rw [partialDeriv₂_eq]
  have heq : partialDeriv j (fun θ => C.modelFn θ x) =
      fun θ => (1 / Real.sqrt m) • ∑ k ∈ C.revLightCone j,
        partialDeriv j (fun φ => C.localModelFn k φ x) θ :=
    funext fun θ => by
      simpa only [smul_eq_mul] using C.partialDeriv_modelFn_eq_sum_revLightCone j θ x
  have hdiff (k : Fin m) : DifferentiableAt ℝ
      (fun θ => partialDeriv j (fun φ => C.localModelFn k φ x) θ) Θ :=
    ((contDiff_partialDeriv (C.contDiff_localModelFn k x) (m := 1) (by decide) j).differentiable
      (by decide)) Θ
  rw [heq, partialDeriv_const_smul _ (DifferentiableAt.fun_sum fun k _ => hdiff k),
    partialDeriv_sum _ _ (fun k _ => hdiff k), smul_eq_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt m)]
  have hc0 : 0 ≤ C.derivBound := le_of_lt C.derivBound_pos
  have hcard : ((C.revLightCone j).card : ℝ) ≤ ((C.maxDeg + 1) ^ C.coneRadius : ℝ) := by
    exact_mod_cast C.card_revLightCone_le j
  calc
    (1 / Real.sqrt m) *
        |∑ k ∈ C.revLightCone j,
            partialDeriv i (fun θ => partialDeriv j (fun φ => C.localModelFn k φ x) θ) Θ|
      ≤ (1 / Real.sqrt m) *
          ∑ k ∈ C.revLightCone j,
            |partialDeriv₂ i j (fun φ => C.localModelFn k φ x) Θ| := by
        gcongr
        simpa only [partialDeriv₂_eq] using Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / Real.sqrt m) * ∑ _k ∈ C.revLightCone j, (2 * C.derivBound * (1 + C.derivBound)) := by
        gcongr with k _
        exact C.abs_partialDeriv₂_localModelFn_le k i j Θ x
    _ = (1 / Real.sqrt m) *
          (((C.revLightCone j).card : ℝ) * (2 * C.derivBound * (1 + C.derivBound))) := by
        simp [Finset.sum_const]
    _ ≤ (1 / Real.sqrt m) *
          (((C.maxDeg + 1) ^ C.coneRadius : ℝ) * (2 * C.derivBound * (1 + C.derivBound))) := by
        gcongr
    _ = 2 * C.derivBound * (1 + C.derivBound) * ((C.maxDeg + 1) ^ C.coneRadius : ℝ) /
          Real.sqrt m := by ring

/-- Uniform value bound `|f(Θ, x)| ≤ √m`. -/
theorem abs_modelFn_le_sqrt (Θ : EuclideanSpace ℝ (Fin p)) (x : X) :
    |C.modelFn Θ x| ≤ Real.sqrt m := by
  rw [C.modelFn_eq_sum_localModelFn, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt m)]
  calc
    (1 / Real.sqrt m) * |∑ k : Fin m, C.localModelFn k Θ x|
      ≤ (1 / Real.sqrt m) * ∑ k : Fin m, |C.localModelFn k Θ x| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / Real.sqrt m) * ∑ _k : Fin m, (1 : ℝ) := by
        gcongr with k _
        exact C.abs_localModelFn_le_one k Θ x
    _ = (m : ℝ) / Real.sqrt m := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        ring
    _ ≤ Real.sqrt m := by
        by_cases hm : m = 0
        · subst hm; simp
        · have hm0 : (0 : ℝ) < Real.sqrt m :=
            Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
          rw [div_le_iff₀ hm0, Real.mul_self_sqrt (Nat.cast_nonneg m)]

/-- Coordinate derivative `∂_t θ_j^{(t)}` along a gradient flow equals `-∂_j L(Θ^{(t)})`. -/
theorem hasDerivAt_coord_along_gradientFlow {n : ℕ} {D : Fin n → X × ℝ}
    {Θ : ℝ → EuclideanSpace ℝ (Fin p)} (hflow : IsGradientFlow (mseLoss C.modelFn D) Θ)
    (t : ℝ) (j : Fin p) :
    HasDerivAt (fun s => (Θ s).ofLp j) (-(gradient (mseLoss C.modelFn D) (Θ t)).ofLp j) t := by
  let proj : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hΘ := (isGradientFlow_iff.mp hflow) t
  have hcomp := proj.hasFDerivAt.comp_hasDerivAt t hΘ
  simpa only [proj, Function.comp_def, EuclideanSpace.coe_proj, PiLp.neg_apply] using hcomp

/-- **Theorem 2(i) (`thm:lazy`)**: Along the gradient flow `∂_t Θ^{(t)} = -∇ L(Θ^{(t)})`, every
parameter coordinate satisfies
`|∂_t θ_j^{(t)}| ≤ lazyParamCoeff · √(L(Θ^{(0)}) / m)` for all `t ≥ 0`. -/
theorem theorem_lazy_param_deriv_bound {n : ℕ} (hn : 0 < n) (D : Fin n → X × ℝ)
    {Θ : ℝ → EuclideanSpace ℝ (Fin p)} (hflow : IsGradientFlow (mseLoss C.modelFn D) Θ)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin p) :
    |deriv (fun s => (Θ s).ofLp j) t| ≤
      C.lazyParamCoeff * Real.sqrt (mseLoss C.modelFn D (Θ 0) / (m : ℝ)) := by
  have hd := C.hasDerivAt_coord_along_gradientFlow hflow t j
  rw [hd.deriv, abs_neg]
  have hfdiff (s : ℝ) (i : Fin n) : DifferentiableAt ℝ (fun θ => C.modelFn θ (D i).1) (Θ s) :=
    ((C.contDiff_modelFn (D i).1).differentiable (by decide)) (Θ s)
  rw [gradient_mseLoss D (hfdiff t)]
  have hcoord :
      (((1 / (n : ℝ)) • ∑ i : Fin n,
          (C.modelFn (Θ t) (D i).1 - (D i).2) •
            gradient (fun θ => C.modelFn θ (D i).1) (Θ t)).ofLp j) =
        (1 / (n : ℝ)) * ∑ i : Fin n,
          (C.modelFn (Θ t) (D i).1 - (D i).2) *
            partialDeriv j (fun θ => C.modelFn θ (D i).1) (Θ t) := by
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gradient_ofLp_eq_partialDeriv (hfdiff t i) j]
  rw [hcoord, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
  let B : ℝ := 2 * C.derivBound * ((C.maxDeg + 1) ^ C.coneRadius : ℝ) / Real.sqrt m
  have hB0 : 0 ≤ B := by
    have := le_of_lt C.derivBound_pos
    positivity
  have hLmono : mseLoss C.modelFn D (Θ t) ≤ mseLoss C.modelFn D (Θ 0) :=
    mseLoss_antitone_along_gradientFlow hflow hfdiff ht
  have hLsq : (1 / (n : ℝ)) * ∑ i : Fin n, (C.modelFn (Θ t) (D i).1 - (D i).2) ^ 2 =
      2 * mseLoss C.modelFn D (Θ t) := by
    rw [mseLoss_eq, ← Finset.mul_sum]
    ring
  calc
    (1 / (n : ℝ)) *
        |∑ i : Fin n,
          (C.modelFn (Θ t) (D i).1 - (D i).2) *
            partialDeriv j (fun θ => C.modelFn θ (D i).1) (Θ t)|
      ≤ (1 / (n : ℝ)) *
          ∑ i : Fin n,
            |(C.modelFn (Θ t) (D i).1 - (D i).2) *
              partialDeriv j (fun θ => C.modelFn θ (D i).1) (Θ t)| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / (n : ℝ)) *
          ∑ i : Fin n, |C.modelFn (Θ t) (D i).1 - (D i).2| * B := by
        gcongr with i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (C.abs_partialDeriv_modelFn_le j (Θ t) (D i).1)
          (abs_nonneg _)
    _ = ((1 / (n : ℝ)) * ∑ i : Fin n, |C.modelFn (Θ t) (D i).1 - (D i).2|) * B := by
        rw [← Finset.sum_mul, mul_assoc]
    _ ≤ Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, (C.modelFn (Θ t) (D i).1 - (D i).2) ^ 2) * B :=
        mul_le_mul_of_nonneg_right (mean_abs_le_sqrt_mean_sq hn _) hB0
    _ = Real.sqrt (2 * mseLoss C.modelFn D (Θ t)) * B := by rw [hLsq]
    _ ≤ Real.sqrt (2 * mseLoss C.modelFn D (Θ 0)) * B := by
        gcongr
    _ = C.lazyParamCoeff * Real.sqrt (mseLoss C.modelFn D (Θ 0) / (m : ℝ)) := by
        unfold lazyParamCoeff
        simp only [B]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.sqrt_div (mseLoss_nonneg C.modelFn D (Θ 0))]
        ring

/-- Time derivative of the quantum tangent kernel `K_{Θ(t)}(x, x')` along any differentiable curve
`Θ : ℝ → ℝ^p`, restricted to `activeTriples` and `lightCone k ∪ lightCone k'`. -/
theorem hasDerivAt_tangentKernel_along_curve {Θ : ℝ → EuclideanSpace ℝ (Fin p)}
    {v : EuclideanSpace ℝ (Fin p)} {t : ℝ} (hΘ : HasDerivAt Θ v t) (x x' : X) :
    HasDerivAt (fun s => tangentKernel C.modelFn (Θ s) x x')
      ((1 / (m : ℝ)) * ∑ tr ∈ C.activeTriples,
        ∑ i ∈ C.lightCone tr.1 ∪ C.lightCone tr.2.1,
          v.ofLp i *
            (partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t) *
                partialDeriv tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t) +
              partialDeriv tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t) *
                partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t))) t := by
  have heq : (fun s => tangentKernel C.modelFn (Θ s) x x') =
      fun s => (1 / (m : ℝ)) * ∑ tr ∈ C.activeTriples,
        partialDeriv tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ s) *
          partialDeriv tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ s) :=
    funext fun s => C.tangentKernel_eq_sum_activeTriples (Θ s) x x'
  rw [heq]
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro tr _
  have hd1 : DifferentiableAt ℝ
      (fun θ => partialDeriv tr.2.2 (fun φ => C.localModelFn tr.1 φ x) θ) (Θ t) :=
    ((contDiff_partialDeriv (C.contDiff_localModelFn tr.1 x) (m := 1) (by decide)
      tr.2.2).differentiable (by decide)) (Θ t)
  have hd2 : DifferentiableAt ℝ
      (fun θ => partialDeriv tr.2.2 (fun φ => C.localModelFn tr.2.1 φ x') θ) (Θ t) :=
    ((contDiff_partialDeriv (C.contDiff_localModelFn tr.2.1 x') (m := 1) (by decide)
      tr.2.2).differentiable (by decide)) (Θ t)
  have hprod := hasDerivAt_comp_curve (hd1.mul hd2) hΘ
  convert hprod using 1
  symm
  calc
    ∑ i : Fin p, v.ofLp i •
        partialDeriv i (fun θ =>
          partialDeriv tr.2.2 (fun φ => C.localModelFn tr.1 φ x) θ *
            partialDeriv tr.2.2 (fun φ => C.localModelFn tr.2.1 φ x') θ) (Θ t)
      = ∑ i : Fin p, v.ofLp i *
          (partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t) *
              partialDeriv tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t) +
            partialDeriv tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t) *
              partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_eq_mul, partialDeriv_mul hd1 hd2 i, partialDeriv₂_eq, partialDeriv₂_eq]
    _ = ∑ i ∈ C.lightCone tr.1 ∪ C.lightCone tr.2.1, v.ofLp i *
          (partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t) *
              partialDeriv tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t) +
            partialDeriv tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t) *
              partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        rw [Finset.mem_union, not_or] at hi
        rw [C.partialDeriv₂_localModelFn_eq_zero_of_notMem_lightCone hi.1,
          C.partialDeriv₂_localModelFn_eq_zero_of_notMem_lightCone hi.2]
        ring

/-- **Theorem 2(ii) (`thm:lazy`)**: Along the gradient flow, the time derivative of the quantum
tangent kernel satisfies
`|∂_t K_{Θ^{(t)}}(x, x')| ≤ lazyKernelCoeff · √(L(Θ^{(0)}) / m)` for all `t ≥ 0`. -/
theorem theorem_lazy_kernel_deriv_bound {n : ℕ} (hn : 0 < n) (D : Fin n → X × ℝ)
    {Θ : ℝ → EuclideanSpace ℝ (Fin p)} (hflow : IsGradientFlow (mseLoss C.modelFn D) Θ)
    {t : ℝ} (ht : 0 ≤ t) (x x' : X) :
    |deriv (fun s => tangentKernel C.modelFn (Θ s) x x') t| ≤
      C.lazyKernelCoeff * Real.sqrt (mseLoss C.modelFn D (Θ 0) / (m : ℝ)) := by
  have hΘ := (isGradientFlow_iff.mp hflow) t
  have hK := C.hasDerivAt_tangentKernel_along_curve hΘ x x'
  rw [hK.deriv, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))]
  let V : ℝ := C.lazyParamCoeff * Real.sqrt (mseLoss C.modelFn D (Θ 0) / (m : ℝ))
  have hV0 : 0 ≤ V := mul_nonneg C.lazyParamCoeff_nonneg (Real.sqrt_nonneg _)
  have hc0 : 0 ≤ C.derivBound := le_of_lt C.derivBound_pos
  have hv_le (i : Fin p) : |(-gradient (mseLoss C.modelFn D) (Θ t)).ofLp i| ≤ V := by
    have hd := C.hasDerivAt_coord_along_gradientFlow hflow t i
    have hbd := C.theorem_lazy_param_deriv_bound hn D hflow ht i
    rw [hd.deriv] at hbd
    simpa only [PiLp.neg_apply] using hbd
  have hterm_le (tr : Fin m × Fin m × Fin p) (i : Fin p) :
      |(-gradient (mseLoss C.modelFn D) (Θ t)).ofLp i *
          (partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t) *
              partialDeriv tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t) +
            partialDeriv tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t) *
              partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t))| ≤
        V * (8 * C.derivBound ^ 2 * (1 + C.derivBound)) := by
    rw [abs_mul]
    apply mul_le_mul (hv_le i) _ (abs_nonneg _) hV0
    have h1 := C.abs_partialDeriv₂_localModelFn_le tr.1 i tr.2.2 (Θ t) x
    have h2 := C.abs_partialDeriv_localModelFn_le tr.2.1 tr.2.2 (Θ t) x'
    have h3 := C.abs_partialDeriv_localModelFn_le tr.1 tr.2.2 (Θ t) x
    have h4 := C.abs_partialDeriv₂_localModelFn_le tr.2.1 i tr.2.2 (Θ t) x'
    have hp1 :
        |partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t) *
            partialDeriv tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t)| ≤
          4 * C.derivBound ^ 2 * (1 + C.derivBound) := by
      rw [abs_mul]
      calc
        |partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t)| *
            |partialDeriv tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t)|
          ≤ (2 * C.derivBound * (1 + C.derivBound)) * (2 * C.derivBound) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 4 * C.derivBound ^ 2 * (1 + C.derivBound) := by ring
    have hp2 :
        |partialDeriv tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t) *
            partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t)| ≤
          4 * C.derivBound ^ 2 * (1 + C.derivBound) := by
      rw [abs_mul]
      calc
        |partialDeriv tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t)| *
            |partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t)|
          ≤ (2 * C.derivBound) * (2 * C.derivBound * (1 + C.derivBound)) :=
            mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
        _ = 4 * C.derivBound ^ 2 * (1 + C.derivBound) := by ring
    calc
      |partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t) *
            partialDeriv tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t) +
          partialDeriv tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t) *
            partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t)|
        ≤ |partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t) *
              partialDeriv tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t)| +
            |partialDeriv tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t) *
              partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t)| :=
          abs_add_le _ _
      _ ≤ 4 * C.derivBound ^ 2 * (1 + C.derivBound) +
            4 * C.derivBound ^ 2 * (1 + C.derivBound) := add_le_add hp1 hp2
      _ = 8 * C.derivBound ^ 2 * (1 + C.derivBound) := by ring
  have hunion (tr : Fin m × Fin m × Fin p) :
      ((C.lightCone tr.1 ∪ C.lightCone tr.2.1).card : ℝ) ≤
        2 * (C.maxParamsPerSite : ℝ) * ((C.maxDeg + 1) ^ C.coneRadius : ℝ) := by
    have hnat : (C.lightCone tr.1 ∪ C.lightCone tr.2.1).card ≤
        2 * C.maxParamsPerSite * (C.maxDeg + 1) ^ C.coneRadius := by
      calc
        (C.lightCone tr.1 ∪ C.lightCone tr.2.1).card
          ≤ (C.lightCone tr.1).card + (C.lightCone tr.2.1).card := Finset.card_union_le _ _
        _ ≤ C.maxParamsPerSite * (C.maxDeg + 1) ^ C.coneRadius +
              C.maxParamsPerSite * (C.maxDeg + 1) ^ C.coneRadius :=
            Nat.add_le_add (C.card_lightCone_le tr.1) (C.card_lightCone_le tr.2.1)
        _ = 2 * C.maxParamsPerSite * (C.maxDeg + 1) ^ C.coneRadius := by ring
    exact_mod_cast hnat
  have hGamma : (C.activeTriples.card : ℝ) ≤
      (m : ℝ) * (C.maxParamsPerSite : ℝ) * ((C.maxDeg + 1) ^ (2 * C.coneRadius) : ℝ) := by
    exact_mod_cast C.card_activeTriples_le
  by_cases hm : m = 0
  · subst hm
    simp
  · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    calc
      (1 / (m : ℝ)) *
          |∑ tr ∈ C.activeTriples,
            ∑ i ∈ C.lightCone tr.1 ∪ C.lightCone tr.2.1,
              (-gradient (mseLoss C.modelFn D) (Θ t)).ofLp i *
                (partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t) *
                    partialDeriv tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t) +
                  partialDeriv tr.2.2 (fun θ => C.localModelFn tr.1 θ x) (Θ t) *
                    partialDeriv₂ i tr.2.2 (fun θ => C.localModelFn tr.2.1 θ x') (Θ t))|
        ≤ (1 / (m : ℝ)) *
            ∑ tr ∈ C.activeTriples,
              ∑ i ∈ C.lightCone tr.1 ∪ C.lightCone tr.2.1,
                (V * (8 * C.derivBound ^ 2 * (1 + C.derivBound))) := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          gcongr with tr _
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          gcongr with i _
          exact hterm_le tr i
      _ = (1 / (m : ℝ)) *
            ∑ tr ∈ C.activeTriples,
              ((C.lightCone tr.1 ∪ C.lightCone tr.2.1).card : ℝ) *
                (V * (8 * C.derivBound ^ 2 * (1 + C.derivBound))) := by
          simp [Finset.sum_const]
      _ ≤ (1 / (m : ℝ)) *
            ∑ _tr ∈ C.activeTriples,
              (2 * (C.maxParamsPerSite : ℝ) * ((C.maxDeg + 1) ^ C.coneRadius : ℝ)) *
                (V * (8 * C.derivBound ^ 2 * (1 + C.derivBound))) := by
          gcongr with tr _
          exact hunion tr
      _ = (1 / (m : ℝ)) * ((C.activeTriples.card : ℝ) *
            ((2 * (C.maxParamsPerSite : ℝ) * ((C.maxDeg + 1) ^ C.coneRadius : ℝ)) *
              (V * (8 * C.derivBound ^ 2 * (1 + C.derivBound))))) := by
          simp [Finset.sum_const]
      _ ≤ (1 / (m : ℝ)) *
            (((m : ℝ) * (C.maxParamsPerSite : ℝ) * ((C.maxDeg + 1) ^ (2 * C.coneRadius) : ℝ)) *
              ((2 * (C.maxParamsPerSite : ℝ) * ((C.maxDeg + 1) ^ C.coneRadius : ℝ)) *
                (V * (8 * C.derivBound ^ 2 * (1 + C.derivBound))))) := by
          gcongr
      _ = C.lazyKernelCoeff * Real.sqrt (mseLoss C.modelFn D (Θ 0) / (m : ℝ)) := by
          unfold lazyKernelCoeff
          simp only [V, lazyParamCoeff]
          have h4 : (4 * C.coneRadius : ℕ) = 2 * C.coneRadius + C.coneRadius + C.coneRadius := by
            ring
          rw [h4, pow_add, pow_add]
          field_simp
          ring

/-- Integrated kernel-drift bound from Theorem 2(ii):
`|K_{Θ^{(t)}}(x, x') - K_{Θ^{(0)}}(x, x')| ≤ lazyKernelCoeff · √(L(Θ^{(0)}) / m) · t`
for all `t ≥ 0`. -/
theorem abs_tangentKernel_sub_init_le {n : ℕ} (hn : 0 < n) (D : Fin n → X × ℝ)
    {Θ : ℝ → EuclideanSpace ℝ (Fin p)} (hflow : IsGradientFlow (mseLoss C.modelFn D) Θ)
    {t : ℝ} (ht : 0 ≤ t) (x x' : X) :
    |tangentKernel C.modelFn (Θ t) x x' - tangentKernel C.modelFn (Θ 0) x x'| ≤
      C.lazyKernelCoeff * Real.sqrt (mseLoss C.modelFn D (Θ 0) / (m : ℝ)) * t := by
  let g : ℝ → ℝ := fun s => tangentKernel C.modelFn (Θ s) x x'
  let M : ℝ := C.lazyKernelCoeff * Real.sqrt (mseLoss C.modelFn D (Θ 0) / (m : ℝ))
  have hdiff (s : ℝ) : DifferentiableAt ℝ g s :=
    (C.hasDerivAt_tangentKernel_along_curve ((isGradientFlow_iff.mp hflow) s) x x').differentiableAt
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖deriv g s‖ ≤ M := by
    intro s hs
    rw [Real.norm_eq_abs]
    exact C.theorem_lazy_kernel_deriv_bound hn D hflow hs.1 x x'
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Set.Icc 0 t)
    (fun s _ => hdiff s) hbound (convex_Icc 0 t)
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] using hmvt

/-- **Theorem 2(iii) (`thm:lazy`, `eq:bound-Delta`)**: Under gradient flow of the quantum model and
its linear approximation starting at `Θ̄^{(0)} = Θ^{(0)}`, the root-mean-square discrepancy
satisfies `Δ(t) ≤ lazyDiscrepancyCoeff · L(Θ^{(0)}) t² / √m` for all `t ≥ 0`. -/
theorem theorem_lazy_discrepancy_bound {n : ℕ} (hn : 0 < n) (D : Fin n → X × ℝ)
    {Θ Θbar : ℝ → EuclideanSpace ℝ (Fin p)}
    (hflow : IsGradientFlow (mseLoss C.modelFn D) Θ)
    (hflowBar : IsGradientFlow (mseLoss (linearizedModel C.modelFn (Θ 0)) D) Θbar)
    (hinit : Θbar 0 = Θ 0) {t : ℝ} (ht : 0 ≤ t) :
    trainingDiscrepancy C.modelFn Θ Θbar D t ≤
      C.lazyDiscrepancyCoeff * (mseLoss C.modelFn D (Θ 0) * t ^ 2 / Real.sqrt m) := by
  let Δ := trainingDiscrepancy C.modelFn Θ Θbar D
  let α : ℝ := Real.sqrt 2 * C.lazyKernelCoeff * (mseLoss C.modelFn D (Θ 0) / Real.sqrt m)
  have hα0 : 0 ≤ α := by
    have := C.lazyKernelCoeff_nonneg
    have := mseLoss_nonneg C.modelFn D (Θ 0)
    positivity
  have hderiv : ∀ s : ℝ, ∃ d : ℝ, HasDerivAt (fun u => (1 / 2 : ℝ) * Δ u ^ 2) d s ∧
      (0 ≤ s → d ≤ α * s * Δ s) := by
    intro s
    have hfdiff (u : ℝ) (i : Fin n) : DifferentiableAt ℝ (fun θ => C.modelFn θ (D i).1) (Θ u) :=
      ((C.contDiff_modelFn (D i).1).differentiable (by decide)) (Θ u)
    let f_val (u : ℝ) (i : Fin n) := C.modelFn (Θ u) (D i).1
    let fbar_val (u : ℝ) (i : Fin n) := linearizedModel C.modelFn (Θ 0) (Θbar u) (D i).1
    let d_vec (u : ℝ) (i : Fin n) := f_val u i - fbar_val u i
    let r_vec (u : ℝ) (i : Fin n) := f_val u i - (D i).2
    let rbar_vec (u : ℝ) (i : Fin n) := fbar_val u i - (D i).2
    have hterm (i : Fin n) :
        HasDerivAt (fun u => (1 / 2 : ℝ) * (d_vec u i) ^ 2)
          (d_vec s i *
            (-(1 / (n : ℝ)) * ∑ j : Fin n,
                r_vec s j * tangentKernel C.modelFn (Θ s) (D j).1 (D i).1 -
              (-(1 / (n : ℝ)) * ∑ j : Fin n,
                rbar_vec s j * tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1))) s := by
      have h1 := hasDerivAt_model_along_gradientFlow hflow s (D i).1 (hfdiff s i) (hfdiff s)
      have h2 := hasDerivAt_linearizedModel_along_gradientFlow hflowBar s (D i).1
      have hsub := h1.sub h2
      have hd := (hsub.pow 2).const_mul (1 / 2 : ℝ)
      have hval : (1 / 2 : ℝ) * (↑(2 : ℕ) * (f_val s i - fbar_val s i) ^ (2 - 1) *
          (-(1 / (n : ℝ)) * ∑ j : Fin n,
              r_vec s j * tangentKernel C.modelFn (Θ s) (D j).1 (D i).1 -
            (-(1 / (n : ℝ)) * ∑ j : Fin n,
              rbar_vec s j * tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1))) =
          d_vec s i *
            (-(1 / (n : ℝ)) * ∑ j : Fin n,
                r_vec s j * tangentKernel C.modelFn (Θ s) (D j).1 (D i).1 -
              (-(1 / (n : ℝ)) * ∑ j : Fin n,
                rbar_vec s j * tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1)) := by
        simp only [d_vec, Nat.cast_ofNat, Nat.reduceSub, pow_one]
        ring
      exact hval ▸ hd
    have hsum := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i).const_mul (1 / (n : ℝ))
    have hfeq : (fun u => (1 / 2 : ℝ) * Δ u ^ 2) =
        fun u => (1 / (n : ℝ)) * ∑ i : Fin n, (1 / 2 : ℝ) * (d_vec u i) ^ 2 := by
      ext u
      simp only [Δ, trainingDiscrepancy_sq, d_vec, f_val, fbar_val, ← Finset.mul_sum]
      ring
    refine ⟨(1 / (n : ℝ)) * ∑ i : Fin n, d_vec s i *
        (-(1 / (n : ℝ)) * ∑ j : Fin n,
            r_vec s j * tangentKernel C.modelFn (Θ s) (D j).1 (D i).1 -
          (-(1 / (n : ℝ)) * ∑ j : Fin n,
            rbar_vec s j * tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1)),
      by rw [hfeq]; exact hsum, fun hs => ?_⟩
    -- Rewrite via `rbar = r - d` and drop the nonnegative PSD quadratic form `dᵀ K₀ d`.
    have hsplit :
        (1 / (n : ℝ)) * ∑ i : Fin n, d_vec s i *
            (-(1 / (n : ℝ)) * ∑ j : Fin n,
                r_vec s j * tangentKernel C.modelFn (Θ s) (D j).1 (D i).1 -
              (-(1 / (n : ℝ)) * ∑ j : Fin n,
                rbar_vec s j * tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1)) =
          -(1 / (n : ℝ) ^ 2) * ∑ j : Fin n, ∑ i : Fin n,
              r_vec s j *
                (tangentKernel C.modelFn (Θ s) (D j).1 (D i).1 -
                  tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1) * d_vec s i -
            (1 / (n : ℝ) ^ 2) * ∑ j : Fin n, ∑ i : Fin n,
              d_vec s j * tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1 * d_vec s i := by
      have hrb (j : Fin n) : rbar_vec s j = r_vec s j - d_vec s j := by
        simp only [rbar_vec, r_vec, d_vec]
        ring
      simp_rw [hrb]
      have hinner (i : Fin n) :
          d_vec s i *
            (-(1 / (n : ℝ)) * ∑ j : Fin n,
                r_vec s j * tangentKernel C.modelFn (Θ s) (D j).1 (D i).1 -
              (-(1 / (n : ℝ)) * ∑ j : Fin n,
                (r_vec s j - d_vec s j) * tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1)) =
            -(1 / (n : ℝ)) * ∑ j : Fin n,
                r_vec s j *
                  (tangentKernel C.modelFn (Θ s) (D j).1 (D i).1 -
                    tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1) * d_vec s i -
              (1 / (n : ℝ)) * ∑ j : Fin n,
                d_vec s j * tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1 * d_vec s i := by
        rw [mul_sub, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [hinner]
      rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc,
        ← mul_assoc]
      have hcomm1 :
          ∑ i : Fin n, ∑ j : Fin n,
              r_vec s j *
                (tangentKernel C.modelFn (Θ s) (D j).1 (D i).1 -
                  tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1) * d_vec s i =
            ∑ j : Fin n, ∑ i : Fin n,
              r_vec s j *
                (tangentKernel C.modelFn (Θ s) (D j).1 (D i).1 -
                  tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1) * d_vec s i :=
        Finset.sum_comm
      have hcomm2 :
          ∑ i : Fin n, ∑ j : Fin n,
              d_vec s j * tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1 * d_vec s i =
            ∑ j : Fin n, ∑ i : Fin n,
              d_vec s j * tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1 * d_vec s i :=
        Finset.sum_comm
      rw [hcomm1, hcomm2]
      ring
    rw [hsplit]
    have hpsd : 0 ≤ ∑ j : Fin n, ∑ i : Fin n,
        d_vec s j * tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1 * d_vec s i :=
      tangentKernel_psd C.modelFn (Θ 0) (fun j => (D j).1) (d_vec s)
    have hpsd_nonneg : 0 ≤ (1 / (n : ℝ) ^ 2) * ∑ j : Fin n, ∑ i : Fin n,
        d_vec s j * tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1 * d_vec s i :=
      mul_nonneg (by positivity) hpsd
    let M : ℝ := C.lazyKernelCoeff * Real.sqrt (mseLoss C.modelFn D (Θ 0) / (m : ℝ)) * s
    have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg C.lazyKernelCoeff_nonneg (Real.sqrt_nonneg _)) hs
    have hMbound (j i : Fin n) :
        |tangentKernel C.modelFn (Θ s) (D j).1 (D i).1 -
          tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1| ≤ M :=
      C.abs_tangentKernel_sub_init_le hn D hflow hs (D j).1 (D i).1
    have hbilin :
        -(1 / (n : ℝ) ^ 2) * ∑ j : Fin n, ∑ i : Fin n,
            r_vec s j *
              (tangentKernel C.modelFn (Θ s) (D j).1 (D i).1 -
                tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1) * d_vec s i ≤
          M * Real.sqrt (2 * mseLoss C.modelFn D (Θ s)) * Δ s := by
      have h1 :
          -(1 / (n : ℝ) ^ 2) * ∑ j : Fin n, ∑ i : Fin n,
              r_vec s j *
                (tangentKernel C.modelFn (Θ s) (D j).1 (D i).1 -
                  tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1) * d_vec s i ≤
            (1 / (n : ℝ) ^ 2) * ∑ j : Fin n, ∑ i : Fin n,
              |r_vec s j| * M * |d_vec s i| := by
        have habs := le_abs_self (-(1 / (n : ℝ) ^ 2) * ∑ j : Fin n, ∑ i : Fin n,
          r_vec s j *
            (tangentKernel C.modelFn (Θ s) (D j).1 (D i).1 -
              tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1) * d_vec s i)
        refine habs.trans ?_
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2)]
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        gcongr with j _
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        gcongr with i _
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hMbound j i) (abs_nonneg _)) (abs_nonneg _)
      have hfactor :
          (1 / (n : ℝ) ^ 2) * ∑ j : Fin n, ∑ i : Fin n, |r_vec s j| * M * |d_vec s i| =
            M * ((1 / (n : ℝ)) * ∑ j : Fin n, |r_vec s j|) *
              ((1 / (n : ℝ)) * ∑ i : Fin n, |d_vec s i|) := by
        have hsum_f :
            ∑ j : Fin n, ∑ i : Fin n, |r_vec s j| * M * |d_vec s i| =
              M * (∑ j : Fin n, |r_vec s j|) * (∑ i : Fin n, |d_vec s i|) := by
          calc
            ∑ j : Fin n, ∑ i : Fin n, |r_vec s j| * M * |d_vec s i|
              = ∑ j : Fin n, (|r_vec s j| * M) * ∑ i : Fin n, |d_vec s i| :=
                Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
            _ = (∑ j : Fin n, |r_vec s j| * M) * ∑ i : Fin n, |d_vec s i| :=
                (Finset.sum_mul _ _ _).symm
            _ = M * (∑ j : Fin n, |r_vec s j|) * ∑ i : Fin n, |d_vec s i| := by
                rw [← Finset.sum_mul]
                ring
        rw [hsum_f]
        ring
      have hr : (1 / (n : ℝ)) * ∑ j : Fin n, |r_vec s j| ≤
          Real.sqrt (2 * mseLoss C.modelFn D (Θ s)) := by
        have hsq : (1 / (n : ℝ)) * ∑ j : Fin n, r_vec s j ^ 2 =
            2 * mseLoss C.modelFn D (Θ s) := by
          rw [mseLoss_eq, ← Finset.mul_sum]
          simp only [r_vec, f_val]
          ring
        rw [← hsq]
        exact mean_abs_le_sqrt_mean_sq hn (r_vec s)
      have hd : (1 / (n : ℝ)) * ∑ i : Fin n, |d_vec s i| ≤ Δ s := by
        rw [show Δ s = Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, d_vec s i ^ 2) from
          trainingDiscrepancy_eq C.modelFn Θ Θbar D s]
        exact mean_abs_le_sqrt_mean_sq hn (d_vec s)
      calc
        -(1 / (n : ℝ) ^ 2) * ∑ j : Fin n, ∑ i : Fin n,
            r_vec s j *
              (tangentKernel C.modelFn (Θ s) (D j).1 (D i).1 -
                tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1) * d_vec s i
          ≤ M * ((1 / (n : ℝ)) * ∑ j : Fin n, |r_vec s j|) *
              ((1 / (n : ℝ)) * ∑ i : Fin n, |d_vec s i|) := h1.trans_eq hfactor
        _ ≤ M * Real.sqrt (2 * mseLoss C.modelFn D (Θ s)) * Δ s := by
            have h0 : 0 ≤ (1 / (n : ℝ)) * ∑ j : Fin n, |r_vec s j| := by positivity
            have h0' : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |d_vec s i| := by positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left hr hM0) hd h0' (by positivity)
    have hLmono : mseLoss C.modelFn D (Θ s) ≤ mseLoss C.modelFn D (Θ 0) :=
      mseLoss_antitone_along_gradientFlow hflow hfdiff hs
    have hMprod : M * Real.sqrt (2 * mseLoss C.modelFn D (Θ 0)) = α * s := by
      simp only [M, α]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_div (mseLoss_nonneg C.modelFn D (Θ 0))]
      have hsq : Real.sqrt (mseLoss C.modelFn D (Θ 0)) * Real.sqrt (mseLoss C.modelFn D (Θ 0)) =
          mseLoss C.modelFn D (Θ 0) := Real.mul_self_sqrt (mseLoss_nonneg C.modelFn D (Θ 0))
      calc
        C.lazyKernelCoeff * (Real.sqrt (mseLoss C.modelFn D (Θ 0)) / Real.sqrt m) * s *
            (Real.sqrt 2 * Real.sqrt (mseLoss C.modelFn D (Θ 0)))
          = Real.sqrt 2 * C.lazyKernelCoeff *
              ((Real.sqrt (mseLoss C.modelFn D (Θ 0)) * Real.sqrt (mseLoss C.modelFn D (Θ 0))) /
                Real.sqrt m) * s := by ring
        _ = Real.sqrt 2 * C.lazyKernelCoeff * (mseLoss C.modelFn D (Θ 0) / Real.sqrt m) * s := by
            rw [hsq]
    calc
      -(1 / (n : ℝ) ^ 2) * ∑ j : Fin n, ∑ i : Fin n,
            r_vec s j *
              (tangentKernel C.modelFn (Θ s) (D j).1 (D i).1 -
                tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1) * d_vec s i -
          (1 / (n : ℝ) ^ 2) * ∑ j : Fin n, ∑ i : Fin n,
            d_vec s j * tangentKernel C.modelFn (Θ 0) (D j).1 (D i).1 * d_vec s i
        ≤ M * Real.sqrt (2 * mseLoss C.modelFn D (Θ s)) * Δ s := by linarith
      _ ≤ M * Real.sqrt (2 * mseLoss C.modelFn D (Θ 0)) * Δ s := by
          have := trainingDiscrepancy_nonneg C.modelFn Θ Θbar D s
          gcongr
      _ = α * s * Δ s := by rw [hMprod]
  have hmain := le_half_mul_sq_of_half_sq_deriv_le hα0
    (trainingDiscrepancy_nonneg C.modelFn Θ Θbar D)
    (trainingDiscrepancy_zero hinit) hderiv ht
  calc
    Δ t ≤ (α / 2) * t ^ 2 := hmain
    _ = C.lazyDiscrepancyCoeff * (mseLoss C.modelFn D (Θ 0) * t ^ 2 / Real.sqrt m) := by
        unfold lazyDiscrepancyCoeff
        simp only [α]
        ring

/-- **Theorem 2(iv) (`thm:lazy`)**: The difference between the quantum loss `L(Θ^{(t)})` and the
linearized loss `L̄(Θ̄^{(t)})` satisfies
`|L(Θ^{(t)}) - L̄(Θ̄^{(t)})| ≤ lazyKernelCoeff · L(Θ^{(0)})^{3/2} t² / √m` for all `t ≥ 0`. -/
theorem theorem_lazy_loss_diff_bound {n : ℕ} (hn : 0 < n) (D : Fin n → X × ℝ)
    {Θ Θbar : ℝ → EuclideanSpace ℝ (Fin p)}
    (hflow : IsGradientFlow (mseLoss C.modelFn D) Θ)
    (hflowBar : IsGradientFlow (mseLoss (linearizedModel C.modelFn (Θ 0)) D) Θbar)
    (hinit : Θbar 0 = Θ 0) {t : ℝ} (ht : 0 ≤ t) :
    |mseLoss C.modelFn D (Θ t) - mseLoss (linearizedModel C.modelFn (Θ 0)) D (Θbar t)| ≤
      C.lazyKernelCoeff * (mseLoss C.modelFn D (Θ 0) ^ (3 / 2 : ℝ) * t ^ 2 / Real.sqrt m) := by
  let L_t := mseLoss C.modelFn D (Θ t)
  let Lbar_t := mseLoss (linearizedModel C.modelFn (Θ 0)) D (Θbar t)
  let L_0 := mseLoss C.modelFn D (Θ 0)
  have hLt0 : 0 ≤ L_t := mseLoss_nonneg _ _ _
  have hLbart0 : 0 ≤ Lbar_t := mseLoss_nonneg _ _ _
  have hL0 : 0 ≤ L_0 := mseLoss_nonneg _ _ _
  have hfdiff (s : ℝ) (i : Fin n) : DifferentiableAt ℝ (fun θ => C.modelFn θ (D i).1) (Θ s) :=
    ((C.contDiff_modelFn (D i).1).differentiable (by decide)) (Θ s)
  have hL_le : L_t ≤ L_0 := mseLoss_antitone_along_gradientFlow hflow hfdiff ht
  have hLbar_le : Lbar_t ≤ L_0 := by
    have h1 := mseLoss_antitone_along_gradientFlow hflowBar
      (fun s i => (hasGradientAt_linearizedModel C.modelFn (Θ 0) (Θbar s) (D i).1).differentiableAt)
      ht
    have h0eq : mseLoss (linearizedModel C.modelFn (Θ 0)) D (Θbar 0) = L_0 := by
      simp [L_0, mseLoss_eq, hinit]
    exact h1.trans_eq h0eq
  -- Express `√L_t` and `√Lbar_t` as Euclidean norms in `ℝ^n` to apply the reverse triangle ineq.
  let u : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i => (1 / Real.sqrt (2 * (n : ℝ))) * (C.modelFn (Θ t) (D i).1 - (D i).2)
  let v : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i =>
      (1 / Real.sqrt (2 * (n : ℝ))) * (linearizedModel C.modelFn (Θ 0) (Θbar t) (D i).1 - (D i).2)
  have hnu : ‖u‖ = Real.sqrt L_t := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [u, Real.norm_eq_abs, sq_abs, mul_pow, one_div, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)), ← Finset.mul_sum, L_t, mseLoss_eq]
    rw [mul_inv]
    ring
  have hnv : ‖v‖ = Real.sqrt Lbar_t := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [v, Real.norm_eq_abs, sq_abs, mul_pow, one_div, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)), ← Finset.mul_sum, Lbar_t, mseLoss_eq]
    rw [mul_inv]
    ring
  have hnuv : ‖u - v‖ = (1 / Real.sqrt 2) * trainingDiscrepancy C.modelFn Θ Θbar D t := by
    have hsqrt2 : (1 / Real.sqrt 2 : ℝ) = Real.sqrt (1 / 2) := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    rw [EuclideanSpace.norm_eq, trainingDiscrepancy_eq, hsqrt2,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    simp only [u, v, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hsub (i : Fin n) :
        ((1 / Real.sqrt (2 * (n : ℝ))) * (C.modelFn (Θ t) (D i).1 - (D i).2) -
          (1 / Real.sqrt (2 * (n : ℝ))) *
            (linearizedModel C.modelFn (Θ 0) (Θbar t) (D i).1 - (D i).2)) ^ 2 =
          (1 / (2 * (n : ℝ))) *
            (C.modelFn (Θ t) (D i).1 - linearizedModel C.modelFn (Θ 0) (Θbar t) (D i).1) ^ 2 := by
      have hfactor :
          (1 / Real.sqrt (2 * (n : ℝ))) * (C.modelFn (Θ t) (D i).1 - (D i).2) -
            (1 / Real.sqrt (2 * (n : ℝ))) *
              (linearizedModel C.modelFn (Θ 0) (Θbar t) (D i).1 - (D i).2) =
            (1 / Real.sqrt (2 * (n : ℝ))) *
              (C.modelFn (Θ t) (D i).1 - linearizedModel C.modelFn (Θ 0) (Θbar t) (D i).1) := by
        ring
      rw [hfactor, mul_pow, one_div, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)),
        one_div]
    simp_rw [hsub]
    rw [← Finset.mul_sum]
    ring
  have hrev : |Real.sqrt L_t - Real.sqrt Lbar_t| ≤
      (1 / Real.sqrt 2) * trainingDiscrepancy C.modelFn Θ Θbar D t := by
    rw [← hnu, ← hnv, ← hnuv]
    exact abs_norm_sub_norm_le u v
  have hdiff_eq : L_t - Lbar_t = (Real.sqrt L_t + Real.sqrt Lbar_t) *
      (Real.sqrt L_t - Real.sqrt Lbar_t) := by
    have h1 := Real.sq_sqrt hLt0
    have h2 := Real.sq_sqrt hLbart0
    nlinarith
  have hΔ := C.theorem_lazy_discrepancy_bound hn D hflow hflowBar hinit ht
  have hrpow : Real.sqrt L_0 * L_0 = L_0 ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; rw [← Real.rpow_one L_0]
    rw [← Real.rpow_add' hL0 (by norm_num)]
    norm_num
  calc
    |L_t - Lbar_t|
      = (Real.sqrt L_t + Real.sqrt Lbar_t) * |Real.sqrt L_t - Real.sqrt Lbar_t| := by
        rw [hdiff_eq, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    _ ≤ (Real.sqrt L_0 + Real.sqrt L_0) *
          ((1 / Real.sqrt 2) * trainingDiscrepancy C.modelFn Θ Θbar D t) := by
        gcongr
    _ = Real.sqrt 2 * Real.sqrt L_0 * trainingDiscrepancy C.modelFn Θ Θbar D t := by
        have h2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
          rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))),
            Real.mul_self_sqrt (by norm_num)]
        calc
          (Real.sqrt L_0 + Real.sqrt L_0) *
              ((1 / Real.sqrt 2) * trainingDiscrepancy C.modelFn Θ Θbar D t)
            = (2 / Real.sqrt 2) * Real.sqrt L_0 * trainingDiscrepancy C.modelFn Θ Θbar D t := by
              ring
          _ = Real.sqrt 2 * Real.sqrt L_0 * trainingDiscrepancy C.modelFn Θ Θbar D t := by
              rw [h2]
    _ ≤ Real.sqrt 2 * Real.sqrt L_0 *
          (C.lazyDiscrepancyCoeff * (L_0 * t ^ 2 / Real.sqrt m)) := by
        gcongr
    _ = C.lazyKernelCoeff * (L_0 ^ (3 / 2 : ℝ) * t ^ 2 / Real.sqrt m) := by
        unfold lazyDiscrepancyCoeff
        rw [← hrpow]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc
          Real.sqrt 2 * Real.sqrt L_0 *
              (Real.sqrt 2 / 2 * C.lazyKernelCoeff * (L_0 * t ^ 2 / Real.sqrt m))
            = ((Real.sqrt 2 * Real.sqrt 2) / 2) * C.lazyKernelCoeff *
                ((Real.sqrt L_0 * L_0) * t ^ 2 / Real.sqrt m) := by ring
          _ = C.lazyKernelCoeff * ((Real.sqrt L_0 * L_0) * t ^ 2 / Real.sqrt m) := by
              rw [hsq2]; ring

/-! ### Global gradient-flow existence via `TauCeti.negativeGradientFlow` -/

/-- The gradient of `mseLoss C.modelFn D` is globally Lipschitz on `ℝ^p`. -/
theorem exists_lipschitzWith_gradient_mseLoss {n : ℕ} (D : Fin n → X × ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (gradient (mseLoss C.modelFn D)) := by
  have hLdiff : ContDiff ℝ 2 (mseLoss C.modelFn D) := by
    have heq : mseLoss C.modelFn D =
        fun Θ => (1 / (n : ℝ)) * ∑ i : Fin n, (1 / 2 : ℝ) * (C.modelFn Θ (D i).1 - (D i).2) ^ 2 :=
      funext fun Θ => mseLoss_eq C.modelFn D Θ
    rw [heq]
    refine contDiff_const.mul (ContDiff.sum fun i _ => ?_)
    exact contDiff_const.mul (((C.contDiff_modelFn (D i).1).sub contDiff_const).pow 2)
  have hgdiff : Differentiable ℝ (gradient (mseLoss C.modelFn D)) :=
    (hLdiff.gradient_right (m := 1) (by decide)).differentiable (by decide)
  let B₁ : ℝ := 2 * C.derivBound * ((C.maxDeg + 1) ^ C.coneRadius : ℝ) / Real.sqrt m
  let B₂ : ℝ := 2 * C.derivBound * (1 + C.derivBound) * ((C.maxDeg + 1) ^ C.coneRadius : ℝ) /
    Real.sqrt m
  let Ymax : ℝ := ∑ r : Fin n, |(D r).2|
  let B₀ : ℝ := B₁ ^ 2 + (Real.sqrt m + Ymax) * B₂
  have hc0 : 0 ≤ C.derivBound := le_of_lt C.derivBound_pos
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hB₂0 : 0 ≤ B₂ := by positivity
  have hYmax0 : 0 ≤ Ymax := Finset.sum_nonneg fun r _ => abs_nonneg _
  have hB₀0 : 0 ≤ B₀ := by positivity
  let Kval : ℝ := (p : ℝ) * Real.sqrt p * B₀
  have hK0 : 0 ≤ Kval := by positivity
  let K : ℝ≥0 := ⟨Kval, hK0⟩
  refine ⟨K, lipschitzWith_of_nnNorm_fderiv_le hgdiff fun Θ => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  change ‖fderiv ℝ (gradient (mseLoss C.modelFn D)) Θ‖ ≤ Kval
  apply ContinuousLinearMap.opNorm_le_bound _ hK0
  intro v
  rw [fderiv_apply_eq_sum_partialDeriv (hgdiff Θ) v]
  have hcoord_bound (i j : Fin p) :
      |(partialDeriv i (gradient (mseLoss C.modelFn D)) Θ).ofLp j| ≤ B₀ := by
    let proj : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hproj : partialDeriv i (fun θ => (gradient (mseLoss C.modelFn D) θ).ofLp j) Θ =
        (partialDeriv i (gradient (mseLoss C.modelFn D)) Θ).ofLp j :=
      partialDeriv_eq_of_hasDerivAt
        (proj.hasFDerivAt.comp_hasDerivAt (Θ.ofLp i)
          (hasDerivAt_updateCoord_partialDeriv (hgdiff Θ) i))
    rw [← hproj]
    have hfeq : (fun θ => (gradient (mseLoss C.modelFn D) θ).ofLp j) =
        fun θ => (1 / (n : ℝ)) • ∑ r : Fin n,
          (C.modelFn θ (D r).1 - (D r).2) * partialDeriv j (fun φ => C.modelFn φ (D r).1) θ := by
      ext θ
      have hfθ (r : Fin n) := ((C.contDiff_modelFn (D r).1).differentiable (by decide)) θ
      rw [gradient_mseLoss D hfθ]
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [gradient_ofLp_eq_partialDeriv (hfθ r) j]
    rw [hfeq]
    have hf1 (r : Fin n) : DifferentiableAt ℝ (fun θ => C.modelFn θ (D r).1 - (D r).2) Θ :=
      (((C.contDiff_modelFn (D r).1).differentiable (by decide)) Θ).sub_const _
    have hf2 (r : Fin n) : DifferentiableAt ℝ
        (fun θ => partialDeriv j (fun φ => C.modelFn φ (D r).1) θ) Θ :=
      ((contDiff_partialDeriv (C.contDiff_modelFn (D r).1) (m := 1) (by decide) j).differentiable
        (by decide)) Θ
    rw [partialDeriv_const_smul _ (DifferentiableAt.fun_sum fun r _ => (hf1 r).fun_mul (hf2 r)),
      partialDeriv_sum _ _ (fun r _ => (hf1 r).fun_mul (hf2 r)), smul_eq_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    by_cases hn : n = 0
    · subst hn; simp [hB₀0]
    · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      calc
        (1 / (n : ℝ)) *
            |∑ r : Fin n, partialDeriv i (fun θ =>
              (C.modelFn θ (D r).1 - (D r).2) *
                partialDeriv j (fun φ => C.modelFn φ (D r).1) θ) Θ|
          ≤ (1 / (n : ℝ)) * ∑ r : Fin n, B₀ := by
            gcongr
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            gcongr with r _
            rw [partialDeriv_mul (hf1 r) (hf2 r) i]
            have hsub_d : partialDeriv i (fun θ => C.modelFn θ (D r).1 - (D r).2) Θ =
                partialDeriv i (fun θ => C.modelFn θ (D r).1) Θ := by
              apply partialDeriv_eq_of_hasDerivAt
              exact (hasDerivAt_updateCoord_partialDeriv
                (((C.contDiff_modelFn (D r).1).differentiable (by decide)) Θ) i).sub_const _
            rw [hsub_d]
            have hr_val : |C.modelFn Θ (D r).1 - (D r).2| ≤ Real.sqrt m + Ymax := by
              calc
                |C.modelFn Θ (D r).1 - (D r).2|
                  ≤ |C.modelFn Θ (D r).1| + |(D r).2| := abs_sub _ _
                _ ≤ Real.sqrt m + Ymax := add_le_add (C.abs_modelFn_le_sqrt Θ (D r).1)
                    (Finset.single_le_sum (fun k _ => abs_nonneg (D k).2) (Finset.mem_univ r))
            calc
              |partialDeriv i (fun θ => C.modelFn θ (D r).1) Θ *
                    partialDeriv j (fun φ => C.modelFn φ (D r).1) Θ +
                  (C.modelFn Θ (D r).1 - (D r).2) *
                    partialDeriv i (fun θ => partialDeriv j (fun φ => C.modelFn φ (D r).1) θ) Θ|
                ≤ |partialDeriv i (fun θ => C.modelFn θ (D r).1) Θ| *
                      |partialDeriv j (fun φ => C.modelFn φ (D r).1) Θ| +
                    |C.modelFn Θ (D r).1 - (D r).2| *
                      |partialDeriv₂ i j (fun φ => C.modelFn φ (D r).1) Θ| := by
                  rw [partialDeriv₂_eq]
                  exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
              _ ≤ B₁ * B₁ + (Real.sqrt m + Ymax) * B₂ := add_le_add
                  (mul_le_mul (C.abs_partialDeriv_modelFn_le i Θ (D r).1)
                    (C.abs_partialDeriv_modelFn_le j Θ (D r).1) (abs_nonneg _) hB₁0)
                  (mul_le_mul hr_val (C.abs_partialDeriv₂_modelFn_le i j Θ (D r).1)
                    (abs_nonneg _) (by positivity))
              _ = B₀ := by simp only [B₀]; ring
        _ = B₀ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
  have hpi_norm (i : Fin p) : ‖partialDeriv i (gradient (mseLoss C.modelFn D)) Θ‖ ≤
      Real.sqrt p * B₀ := by
    rw [EuclideanSpace.norm_eq]
    calc
      Real.sqrt (∑ j : Fin p, ‖(partialDeriv i (gradient (mseLoss C.modelFn D)) Θ).ofLp j‖ ^ 2)
        ≤ Real.sqrt (∑ _j : Fin p, B₀ ^ 2) := by
          apply Real.sqrt_le_sqrt
          gcongr with j _
          rw [Real.norm_eq_abs]
          exact hcoord_bound i j
      _ = Real.sqrt ((p : ℝ) * B₀ ^ 2) := by simp [Finset.sum_const]
      _ = Real.sqrt p * B₀ := by rw [Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_sq hB₀0]
  calc
    ‖∑ i : Fin p, v.ofLp i • partialDeriv i (gradient (mseLoss C.modelFn D)) Θ‖
      ≤ ∑ i : Fin p, ‖v.ofLp i • partialDeriv i (gradient (mseLoss C.modelFn D)) Θ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin p, ‖v‖ * (Real.sqrt p * B₀) := by
        gcongr with i _
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le v i) (hpi_norm i) (norm_nonneg _) (norm_nonneg _)
    _ = Kval * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Kval]
        ring

/-- Global existence of the quantum gradient-flow trajectory `Θ^{(t)}` starting at any `Θ₀`. -/
theorem exists_gradientFlow {n : ℕ} (D : Fin n → X × ℝ) (Θ₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ Θ : ℝ → EuclideanSpace ℝ (Fin p),
      Θ 0 = Θ₀ ∧ IsGradientFlow (mseLoss C.modelFn D) Θ := by
  obtain ⟨K, hK⟩ := C.exists_lipschitzWith_gradient_mseLoss D
  let φ := TauCeti.negativeGradientFlow (mseLoss C.modelFn D) hK
  refine ⟨fun t => φ t Θ₀, congrFun (Flow.map_zero φ) Θ₀, ?_⟩
  exact isGradientFlow_of_isIntegralCurve
    ((TauCeti.isNegativeGradient_negativeGradientFlow (mseLoss C.modelFn D) hK).isIntegralCurve
      Θ₀)

/-- Global existence of the linearized gradient-flow trajectory `Θ̄^{(t)}` starting at any `Θ₀`. -/
theorem exists_linearizedGradientFlow {n : ℕ} (f : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (D : Fin n → X × ℝ) (Θ₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ Θbar : ℝ → EuclideanSpace ℝ (Fin p),
      Θbar 0 = Θ₀ ∧ IsGradientFlow (mseLoss (linearizedModel f Θ₀) D) Θbar := by
  let Lbar := mseLoss (linearizedModel f Θ₀) D
  let Kval : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, ‖gradient (fun θ => f θ (D i).1) Θ₀‖ ^ 2
  have hK0 : 0 ≤ Kval := by positivity
  let K : ℝ≥0 := ⟨Kval, hK0⟩
  have hlip : LipschitzWith K (gradient Lbar) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro θ₁ θ₂
    have h1 := gradient_mseLoss (f := linearizedModel f Θ₀) D (Θ := θ₁)
      (fun i => (hasGradientAt_linearizedModel f Θ₀ θ₁ (D i).1).differentiableAt)
    have h2 := gradient_mseLoss (f := linearizedModel f Θ₀) D (Θ := θ₂)
      (fun i => (hasGradientAt_linearizedModel f Θ₀ θ₂ (D i).1).differentiableAt)
    simp only [gradient_linearizedModel] at h1 h2
    have hdiff : gradient Lbar θ₁ - gradient Lbar θ₂ =
        (1 / (n : ℝ)) • ∑ i : Fin n,
          ⟪gradient (fun θ => f θ (D i).1) Θ₀, θ₁ - θ₂⟫ •
            gradient (fun θ => f θ (D i).1) Θ₀ := by
      rw [h1, h2, ← smul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul]
      congr 1
      rw [linearizedModel_eq, linearizedModel_eq, inner_sub_right, inner_sub_right, inner_sub_right]
      ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    change (1 / (n : ℝ)) * _ ≤ Kval * ‖θ₁ - θ₂‖
    calc
      (1 / (n : ℝ)) *
          ‖∑ i : Fin n,
            ⟪gradient (fun θ => f θ (D i).1) Θ₀, θ₁ - θ₂⟫ •
              gradient (fun θ => f θ (D i).1) Θ₀‖
        ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
            ‖⟪gradient (fun θ => f θ (D i).1) Θ₀, θ₁ - θ₂⟫ •
              gradient (fun θ => f θ (D i).1) Θ₀‖ := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
            ‖gradient (fun θ => f θ (D i).1) Θ₀‖ ^ 2 * ‖θ₁ - θ₂‖ := by
          gcongr with i _
          rw [norm_smul, Real.norm_eq_abs]
          have hcs := abs_real_inner_le_norm (gradient (fun θ => f θ (D i).1) Θ₀) (θ₁ - θ₂)
          calc
            |⟪gradient (fun θ => f θ (D i).1) Θ₀, θ₁ - θ₂⟫| *
                ‖gradient (fun θ => f θ (D i).1) Θ₀‖
              ≤ (‖gradient (fun θ => f θ (D i).1) Θ₀‖ * ‖θ₁ - θ₂‖) *
                  ‖gradient (fun θ => f θ (D i).1) Θ₀‖ :=
                mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
            _ = ‖gradient (fun θ => f θ (D i).1) Θ₀‖ ^ 2 * ‖θ₁ - θ₂‖ := by ring
      _ = Kval * ‖θ₁ - θ₂‖ := by
          rw [← Finset.sum_mul, mul_assoc]
  let φ := TauCeti.negativeGradientFlow Lbar hlip
  refine ⟨fun t => φ t Θ₀, congrFun (Flow.map_zero φ) Θ₀, ?_⟩
  exact isGradientFlow_of_isIntegralCurve
    ((TauCeti.isNegativeGradient_negativeGradientFlow Lbar hlip).isIntegralCurve Θ₀)

end GeometricallyLocalPQC

/-! ### Remark 3: Matrix-exponential solution and exponential decay (`rem:exp-training`) -/

section ExponentialTraining

variable {p n : ℕ} {X : Type*}

/-- Empirical Gram matrix `(K_{Θ₀})_{i, j} = K_{Θ₀}(x^{(i)}, x^{(j)})` on dataset `D`. -/
noncomputable def kernelMatrix (f : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (Θ₀ : EuclideanSpace ℝ (Fin p)) (D : Fin n → X × ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => tangentKernel f Θ₀ (D i).1 (D j).1

theorem kernelMatrix_isSymm (f : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (Θ₀ : EuclideanSpace ℝ (Fin p)) (D : Fin n → X × ℝ) :
    (kernelMatrix f Θ₀ D).IsSymm := by
  ext i j
  exact tangentKernel_symm f Θ₀ (D j).1 (D i).1

/-- **Remark 3 (`rem:exp-training`), exact matrix-exponential evolution**:
Along the linearized gradient flow, the prediction residual vector
`F̄(t) - Y` satisfies `F̄(t) - Y = exp(-(t / n) K_{Θ₀}) (F̄(0) - Y)` (and identically in row-vector
form `F̄(t) = (F̄(0) - Y) exp(-(t / n) K_{Θ₀}) + Y` by symmetry of `K_{Θ₀}`). -/
theorem remark_linearized_evolution_exp {f : EuclideanSpace ℝ (Fin p) → X → ℝ}
    {D : Fin n → X × ℝ} {Θ₀ : EuclideanSpace ℝ (Fin p)}
    {Θbar : ℝ → EuclideanSpace ℝ (Fin p)}
    (hflow : IsGradientFlow (mseLoss (linearizedModel f Θ₀) D) Θbar) (t : ℝ) :
    let K₀ := kernelMatrix f Θ₀ D
    let Fbar := fun s (i : Fin n) => linearizedModel f Θ₀ (Θbar s) (D i).1
    let Y := fun i : Fin n => (D i).2
    Fbar t - Y = NormedSpace.exp (-(t / (n : ℝ)) • K₀) *ᵥ (Fbar 0 - Y) := by
  open scoped Matrix.Norms.Operator in
  intro K₀ Fbar Y
  let B : Matrix (Fin n) (Fin n) ℝ := (1 / (n : ℝ)) • K₀
  let r : ℝ → (Fin n → ℝ) := fun s => Fbar s - Y
  have hr_deriv (s : ℝ) (i : Fin n) :
      HasDerivAt (fun u => r u i) (-(B *ᵥ r s) i) s := by
    have h1 := hasDerivAt_linearizedModel_along_gradientFlow hflow s (D i).1
    have h2 := h1.sub_const (D i).2
    convert h2 using 1
    simp only [B, r, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
      K₀, kernelMatrix, Matrix.of_apply, Pi.sub_apply, Fbar, Y]
    have hsum_eq :
        ∑ x : Fin n, (1 / (n : ℝ)) * tangentKernel f Θ₀ (D i).1 (D x).1 *
            (linearizedModel f Θ₀ (Θbar s) (D x).1 - (D x).2) =
          (1 / (n : ℝ)) * ∑ x : Fin n,
            (linearizedModel f Θ₀ (Θbar s) (D x).1 - (D x).2) *
              tangentKernel f Θ₀ (D x).1 (D i).1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tangentKernel_symm]
      ring
    rw [hsum_eq, neg_mul]
  let E : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => NormedSpace.exp (s • B)
  have hE_deriv (s : ℝ) : HasDerivAt E (E s * B) s :=
    hasDerivAt_exp_smul_const B s
  have hE_entry (s : ℝ) (i j : Fin n) : HasDerivAt (fun u => E u i j) ((E s * B) i j) s := by
    let evL : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact evL.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hE_deriv s)
  let w : ℝ → (Fin n → ℝ) := fun s => E s *ᵥ r s
  have hw_deriv (s : ℝ) (i : Fin n) : HasDerivAt (fun u => w u i) 0 s := by
    have hterm (j : Fin n) :
        HasDerivAt (fun u => E u i j * r u j)
          ((E s * B) i j * r s j + E s i j * -(B *ᵥ r s) j) s :=
      (hE_entry s i j).fun_mul (hr_deriv s j)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
    have hweq : (fun u => w u i) = fun u => ∑ j : Fin n, E u i j * r u j :=
      funext fun _ => rfl
    rw [hweq]
    convert hsum using 1
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j : Fin n, (E s * B) i j * r s j = (E s *ᵥ (B *ᵥ r s)) i := by
      rw [Matrix.mulVec_mulVec]
      rfl
    have h2 : ∑ j : Fin n, E s i j * -(B *ᵥ r s) j = -(E s *ᵥ (B *ᵥ r s)) i := by
      simp only [mul_neg, Finset.sum_neg_distrib]
      rfl
    rw [h1, h2, add_neg_cancel]
  have hw_const (i : Fin n) : w t i = w 0 i :=
    is_const_of_deriv_eq_zero (fun s => (hw_deriv s i).differentiableAt)
      (fun s => (hw_deriv s i).deriv) t 0
  have hw_eq : w t = r 0 := by
    ext i
    rw [hw_const i]
    simp [w, E, NormedSpace.exp_zero]
  have hcomm : Commute ((-t) • B) (t • B) := (Commute.refl B).smul_left (-t) |>.smul_right t
  have hinv : NormedSpace.exp ((-t) • B) * NormedSpace.exp (t • B) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  have hsmul : (-t) • B = -(t / (n : ℝ)) • K₀ := by
    simp only [B, smul_smul]
    congr 1
    ring
  calc
    Fbar t - Y = r t := rfl
    _ = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ r t := (Matrix.one_mulVec _).symm
    _ = (NormedSpace.exp ((-t) • B) * E t) *ᵥ r t := by rw [← hinv]
    _ = NormedSpace.exp ((-t) • B) *ᵥ w t := (Matrix.mulVec_mulVec _ _ _).symm
    _ = NormedSpace.exp (-(t / (n : ℝ)) • K₀) *ᵥ (Fbar 0 - Y) := by rw [hw_eq, hsmul]

/-- **Remark 3 (`rem:exp-training`), exponential training convergence**:
If the empirical tangent kernel matrix `K_{Θ₀}` is strictly positive definite with minimum
eigenvalue at least `λ > 0`, then the linearized MSE loss decays exponentially fast:
`L̄(Θ̄^{(t)}) ≤ exp(-(2 λ / n) t) L(Θ^{(0)})` for all `t ≥ 0`. -/
theorem remark_linearized_exponential_decay {f : EuclideanSpace ℝ (Fin p) → X → ℝ}
    {D : Fin n → X × ℝ} (hn : 0 < n) {Θ₀ : EuclideanSpace ℝ (Fin p)}
    {Θbar : ℝ → EuclideanSpace ℝ (Fin p)}
    (hflow : IsGradientFlow (mseLoss (linearizedModel f Θ₀) D) Θbar)
    (hinit : Θbar 0 = Θ₀) {lam : ℝ}
    (hlam : ∀ v : EuclideanSpace ℝ (Fin n),
      lam * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (kernelMatrix f Θ₀ D) v⟫)
    {t : ℝ} (ht : 0 ≤ t) :
    mseLoss (linearizedModel f Θ₀) D (Θbar t) ≤
      Real.exp (-(2 * lam / (n : ℝ)) * t) * mseLoss f D Θ₀ := by
  let Lbar (s : ℝ) := mseLoss (linearizedModel f Θ₀) D (Θbar s)
  let r (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i => linearizedModel f Θ₀ (Θbar s) (D i).1 - (D i).2
  have hLbar_eq (s : ℝ) : Lbar s = (1 / (2 * (n : ℝ))) * ‖r s‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Lbar, mseLoss_eq, r, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
    ring
  have hLbar_deriv (s : ℝ) :
      HasDerivAt Lbar
        (-(1 / (n : ℝ) ^ 2) *
          ⟪r s, Matrix.toEuclideanCLM (𝕜 := ℝ) (kernelMatrix f Θ₀ D) (r s)⟫) s := by
    have hterm (i : Fin n) :
        HasDerivAt (fun u => (1 / 2 : ℝ) * (linearizedModel f Θ₀ (Θbar u) (D i).1 - (D i).2) ^ 2)
          ((linearizedModel f Θ₀ (Θbar s) (D i).1 - (D i).2) *
            (-(1 / (n : ℝ)) * ∑ j : Fin n,
              (linearizedModel f Θ₀ (Θbar s) (D j).1 - (D j).2) *
                tangentKernel f Θ₀ (D j).1 (D i).1)) s := by
      have h1 := (hasDerivAt_linearizedModel_along_gradientFlow hflow s (D i).1).sub_const (D i).2
      convert (h1.pow 2).const_mul (1 / 2 : ℝ) using 1
      ring
    have hsum := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i).const_mul (1 / (n : ℝ))
    have hLbar_fun : Lbar = fun y =>
        (1 / (n : ℝ)) * ∑ i : Fin n,
          (1 / 2 : ℝ) * (linearizedModel f Θ₀ (Θbar y) (D i).1 - (D i).2) ^ 2 :=
      funext fun y => mseLoss_eq (linearizedModel f Θ₀) D (Θbar y)
    rw [hLbar_fun]
    convert hsum using 1
    rw [Matrix.inner_toEuclideanCLM]
    simp only [r, dotProduct, Matrix.mulVec, kernelMatrix, Matrix.of_apply]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tangentKernel_symm]
    ring
  let g (s : ℝ) : ℝ := Real.exp ((2 * lam / (n : ℝ)) * s) * Lbar s
  have hg_deriv (s : ℝ) :
      HasDerivAt g
        (Real.exp ((2 * lam / (n : ℝ)) * s) *
          ((2 * lam / (n : ℝ)) * Lbar s -
            (1 / (n : ℝ) ^ 2) *
              ⟪r s, Matrix.toEuclideanCLM (𝕜 := ℝ) (kernelMatrix f Θ₀ D) (r s)⟫)) s := by
    have hexp : HasDerivAt (fun u => Real.exp ((2 * lam / (n : ℝ)) * u))
        (Real.exp ((2 * lam / (n : ℝ)) * s) * (2 * lam / (n : ℝ))) s := by
      have hlin : HasDerivAt (fun u => (2 * lam / (n : ℝ)) * u) (2 * lam / (n : ℝ)) s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul (2 * lam / (n : ℝ))
      exact hlin.exp
    convert hexp.fun_mul (hLbar_deriv s) using 1
    ring
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt) ?_
    intro s _
    rw [(hg_deriv s).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
    rw [sub_nonpos, hLbar_eq s]
    have hquad := hlam (r s)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsimp : (2 * lam / (n : ℝ)) * ((1 / (2 * (n : ℝ))) * ‖r s‖ ^ 2) =
        (1 / (n : ℝ) ^ 2) * (lam * ‖r s‖ ^ 2) := by
      field_simp
    rw [hsimp]
    exact mul_le_mul_of_nonneg_left hquad (by positivity)
  have hgt : g t ≤ g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) ht ht
  have hg0 : g 0 = mseLoss f D Θ₀ := by
    simp [g, Lbar, mseLoss_eq, hinit]
  rw [hg0] at hgt
  have hmul := mul_le_mul_of_nonneg_left hgt (le_of_lt (Real.exp_pos (-(2 * lam / (n : ℝ)) * t)))
  have hcancel :
      Real.exp (-(2 * lam / (n : ℝ)) * t) * (Real.exp ((2 * lam / (n : ℝ)) * t) * Lbar t) =
        Lbar t := by
    rw [← mul_assoc, ← Real.exp_add]
    have h0 : -(2 * lam / (n : ℝ)) * t + 2 * lam / (n : ℝ) * t = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  simpa only [g, hcancel] using hmul

end ExponentialTraining

end Papers.arxiv_2202_08232
