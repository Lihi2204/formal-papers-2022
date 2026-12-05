module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koondanibha Mitra, Jack M. Hughes, Stefanie
   Sonner, Hermann J. Eberl, Jack D. Dockery, "Travelling waves in a PDE--ODE coupled system with
   nonlinear diffusion", arXiv:2202.07748, https://arxiv.org/abs/2202.07748. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07748.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Basic

/-!
# Two-Dimensional Linear $L^1$-Stability of Travelling Waves

Formalization of Section 4 of Mitra, Hughes, Sonner, Eberl, and Dockery,
*Travelling waves in a PDE--ODE coupled system with nonlinear diffusion* (`arXiv:2202.07748`):

1. **Definitions**: transverse Fourier mode `transverseMode` ($\Lambda_n = 2\pi n / L$),
   weighted $L^1$ perturbation energy `l1PerturbEnergy`, and linearized mode solution predicate
   `IsLinearizedModeSol` for `(4.9)`--`(4.10)`.
2. **Main theorem**: $L^1$-contraction inequality `(4.11)`
   (`l1PerturbEnergy_contraction`, `l1PerturbEnergy_contraction_on`), decay estimate `(4.12)`
   (`l1PerturbEnergy_decay_step`, `l1PerturbEnergy_integral_bound`,
   `l1PerturbEnergy_integrableOn_Ici`, `l1PerturbEnergy_antitoneOn`,
   `l1PerturbEnergy_strict_decrease_of_integral_pos`,
   `l1PerturbEnergy_strict_decrease_of_ne_zero`), and transverse-width stability remark
   (`transverseMode_sq_gt_of_lt`, `transverseMode_stability_of_width_lt`).
3. **Non-vacuity and sharpness**: `isLinearizedModeSol_zero` (sharpness of non-strict decrease)
   and `isLinearizedModeSol_exp_witness` (explicit non-zero decaying mode solution).

## Main declarations

* `Papers.arxiv_2202_07748.transverseMode`
* `Papers.arxiv_2202_07748.l1PerturbEnergy`
* `Papers.arxiv_2202_07748.IsLinearizedModeSol`
* `Papers.arxiv_2202_07748.l1PerturbEnergy_contraction`
* `Papers.arxiv_2202_07748.l1PerturbEnergy_decay_step`
* `Papers.arxiv_2202_07748.l1PerturbEnergy_integrableOn_Ici`
* `Papers.arxiv_2202_07748.l1PerturbEnergy_antitoneOn`
* `Papers.arxiv_2202_07748.l1PerturbEnergy_strict_decrease_of_ne_zero`
* `Papers.arxiv_2202_07748.transverseMode_sq_gt_of_lt`
* `Papers.arxiv_2202_07748.transverseMode_stability_of_width_lt`
* `Papers.arxiv_2202_07748.isLinearizedModeSol_zero`
* `Papers.arxiv_2202_07748.isLinearizedModeSol_exp_witness`

## Source correspondence

- `ms.tex`:
  - , : `transverseMode`.
  - , : `IsLinearizedModeSol`.
  - , , :
    `l1PerturbEnergy_contraction`, `l1PerturbEnergy_decay_step`,
    `l1PerturbEnergy_integral_bound`, `l1PerturbEnergy_integrableOn_Ici`,
    `l1PerturbEnergy_antitoneOn`, `l1PerturbEnergy_strict_decrease_of_ne_zero`.
  - Remark following : `transverseMode_sq_gt_of_lt`,
    `transverseMode_stability_of_width_lt`.

## Formalization Notes

None for `(4.11)`; for `(4.12)`, universal strict decrease fails on `(0, 0)`
(`isLinearizedModeSol_zero`), so we prove `AntitoneOn` universally together with strict decrease
whenever `M1` is nontrivial on `(t₁, t₂) × (-∞, 0)`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2202_07748

/-! ## 1. Linearized Mode Definitions -/

/-- Transverse Fourier mode eigenvalue $\Lambda_n = \frac{2\pi n}{L}$ on
$\mathbb{R} \times (0, L)$. -/
noncomputable def transverseMode (L : ℝ) (n : ℕ) : ℝ := 2 * Real.pi * n / L

/-- Defining equality for `transverseMode`. -/
theorem transverseMode_def (L : ℝ) (n : ℕ) : transverseMode L n = 2 * Real.pi * n / L := by rfl

@[simp]
theorem transverseMode_apply (L : ℝ) (n : ℕ) : transverseMode L n = 2 * Real.pi * n / L := by rfl

/-- Weighted $L^1(\mathbb{R}^-)$ perturbation energy
$\int_{-\infty}^0 \bigl(|M_1(\xi, t)| + \gamma^{-1} |S_1(\xi, t)|\bigr)\, d\xi$ at time `t`. -/
noncomputable def l1PerturbEnergy (γ : ℝ) (M1 S1 : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ξ in Iic (0 : ℝ), (|M1 ξ t| + γ⁻¹ * |S1 ξ t|)

/-- Defining equality for `l1PerturbEnergy`. -/
theorem l1PerturbEnergy_def (γ : ℝ) (M1 S1 : ℝ → ℝ → ℝ) :
    l1PerturbEnergy γ M1 S1 = fun t ↦ ∫ ξ in Iic (0 : ℝ), (|M1 ξ t| + γ⁻¹ * |S1 ξ t|) := by
  rfl

@[simp]
theorem l1PerturbEnergy_apply (γ : ℝ) (M1 S1 : ℝ → ℝ → ℝ) (t : ℝ) :
    l1PerturbEnergy γ M1 S1 t = ∫ ξ in Iic (0 : ℝ), (|M1 ξ t| + γ⁻¹ * |S1 ξ t|) := by rfl

/-- Nonnegativity of the weighted $L^1$ perturbation energy when `0 < γ`. -/
theorem l1PerturbEnergy_nonneg {γ : ℝ} (hγ : 0 < γ) (M1 S1 : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ l1PerturbEnergy γ M1 S1 t := by
  rw [l1PerturbEnergy_apply]; exact setIntegral_nonneg measurableSet_Iic fun _ _ ↦ by positivity

/-- A classical, locally uniformly $L^1(\mathbb{R}^-)$-dominated solution `(M1, S1)` of the
linearized mode PDE--ODE system `(4.9)` with homogeneous Dirichlet/decay boundary conditions
`(4.10)` and vanishing diffusive flux at `ξ = -∞` (with a finite left limit at `ξ = 0⁻`). -/
def IsLinearizedModeSol (D f : ℝ → ℝ) (lam γ v Λ : ℝ) (M0 S0 : ℝ → ℝ)
    (M1 S1 : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ ↦ M1 p.1 p.2) (Iic 0 ×ˢ Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ S1 p.1 p.2) (Iic 0 ×ˢ Ici 0) ∧
    (∀ ξ < 0, ∀ t > 0,
      DifferentiableAt ℝ (fun τ ↦ M1 ξ τ) t ∧ DifferentiableAt ℝ (fun x ↦ M1 x t) ξ ∧
      DifferentiableAt ℝ (fun τ ↦ S1 ξ τ) t ∧ DifferentiableAt ℝ (fun x ↦ S1 x t) ξ ∧
      DifferentiableAt ℝ (fun x ↦ D (M0 x) * M1 x t) ξ ∧
      DifferentiableAt ℝ (fun x ↦ deriv (fun y ↦ D (M0 y) * M1 y t) x) ξ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ M1 p.1 τ) p.2) (Iio 0 ×ˢ Ioi 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun x ↦ M1 x p.2) p.1) (Iio 0 ×ˢ Ioi 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ S1 p.1 τ) p.2) (Iio 0 ×ˢ Ioi 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun x ↦ S1 x p.2) p.1) (Iio 0 ×ˢ Ioi 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
      deriv (fun x ↦ deriv (fun y ↦ D (M0 y) * M1 y p.2) x) p.1) (Iio 0 ×ˢ Ioi 0) ∧
    (∀ ξ < 0, ∀ t > 0,
      deriv (fun τ ↦ M1 ξ τ) t - v * deriv (fun x ↦ M1 x t) ξ =
        deriv (fun x ↦ deriv (fun y ↦ D (M0 y) * M1 y t) x) ξ - Λ ^ 2 * M1 ξ t +
          (f (S0 ξ) - lam) * M1 ξ t + deriv f (S0 ξ) * M0 ξ * S1 ξ t ∧
      deriv (fun τ ↦ S1 ξ τ) t - v * deriv (fun x ↦ S1 x t) ξ =
        -γ * (f (S0 ξ) * M1 ξ t + deriv f (S0 ξ) * M0 ξ * S1 ξ t)) ∧
    (∀ t ≥ 0, M1 0 t = 0 ∧ S1 0 t = 0 ∧
      Tendsto (fun ξ ↦ M1 ξ t) atBot (𝓝 0) ∧ Tendsto (fun ξ ↦ S1 ξ t) atBot (𝓝 0)) ∧
    (∀ t > 0, Tendsto (fun ξ ↦ deriv (fun x ↦ D (M0 x) * M1 x t) ξ) atBot (𝓝 0) ∧
      ∃ l₀ : ℝ, Tendsto (fun ξ ↦ deriv (fun x ↦ D (M0 x) * M1 x t) ξ) (𝓝[<] 0) (𝓝 l₀)) ∧
    (∀ T > 0, ∃ env : ℝ → ℝ, IntegrableOn env (Iic (0 : ℝ)) ∧
      (∀ ξ ≤ 0, ∀ t ∈ Icc (0 : ℝ) T, |M1 ξ t| ≤ env ξ ∧ |S1 ξ t| ≤ env ξ) ∧
      (∀ ξ < 0, ∀ t ∈ Ioo (0 : ℝ) T,
        |deriv (fun τ ↦ M1 ξ τ) t| ≤ env ξ ∧ |deriv (fun x ↦ M1 x t) ξ| ≤ env ξ ∧
        |deriv (fun τ ↦ S1 ξ τ) t| ≤ env ξ ∧ |deriv (fun x ↦ S1 x t) ξ| ≤ env ξ ∧
        |deriv (fun x ↦ deriv (fun y ↦ D (M0 y) * M1 y t) x) ξ| ≤ env ξ ∧
        |deriv (fun x ↦ D (M0 x)) ξ * deriv (fun x ↦ M1 x t) ξ| ≤ env ξ))

/-- Defining equality for `IsLinearizedModeSol`. -/
theorem isLinearizedModeSol_def (D f : ℝ → ℝ) (lam γ v Λ : ℝ) (M0 S0 : ℝ → ℝ)
    (M1 S1 : ℝ → ℝ → ℝ) :
    IsLinearizedModeSol D f lam γ v Λ M0 S0 M1 S1 =
      (ContinuousOn (fun p : ℝ × ℝ ↦ M1 p.1 p.2) (Iic 0 ×ˢ Ici 0) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ S1 p.1 p.2) (Iic 0 ×ˢ Ici 0) ∧
        (∀ ξ < 0, ∀ t > 0,
          DifferentiableAt ℝ (fun τ ↦ M1 ξ τ) t ∧ DifferentiableAt ℝ (fun x ↦ M1 x t) ξ ∧
          DifferentiableAt ℝ (fun τ ↦ S1 ξ τ) t ∧ DifferentiableAt ℝ (fun x ↦ S1 x t) ξ ∧
          DifferentiableAt ℝ (fun x ↦ D (M0 x) * M1 x t) ξ ∧
          DifferentiableAt ℝ (fun x ↦ deriv (fun y ↦ D (M0 y) * M1 y t) x) ξ) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ M1 p.1 τ) p.2) (Iio 0 ×ˢ Ioi 0) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun x ↦ M1 x p.2) p.1) (Iio 0 ×ˢ Ioi 0) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ S1 p.1 τ) p.2) (Iio 0 ×ˢ Ioi 0) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun x ↦ S1 x p.2) p.1) (Iio 0 ×ˢ Ioi 0) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦
          deriv (fun x ↦ deriv (fun y ↦ D (M0 y) * M1 y p.2) x) p.1) (Iio 0 ×ˢ Ioi 0) ∧
        (∀ ξ < 0, ∀ t > 0,
          deriv (fun τ ↦ M1 ξ τ) t - v * deriv (fun x ↦ M1 x t) ξ =
            deriv (fun x ↦ deriv (fun y ↦ D (M0 y) * M1 y t) x) ξ - Λ ^ 2 * M1 ξ t +
              (f (S0 ξ) - lam) * M1 ξ t + deriv f (S0 ξ) * M0 ξ * S1 ξ t ∧
          deriv (fun τ ↦ S1 ξ τ) t - v * deriv (fun x ↦ S1 x t) ξ =
            -γ * (f (S0 ξ) * M1 ξ t + deriv f (S0 ξ) * M0 ξ * S1 ξ t)) ∧
        (∀ t ≥ 0, M1 0 t = 0 ∧ S1 0 t = 0 ∧
          Tendsto (fun ξ ↦ M1 ξ t) atBot (𝓝 0) ∧ Tendsto (fun ξ ↦ S1 ξ t) atBot (𝓝 0)) ∧
        (∀ t > 0, Tendsto (fun ξ ↦ deriv (fun x ↦ D (M0 x) * M1 x t) ξ) atBot (𝓝 0) ∧
          ∃ l₀ : ℝ, Tendsto (fun ξ ↦ deriv (fun x ↦ D (M0 x) * M1 x t) ξ) (𝓝[<] 0) (𝓝 l₀)) ∧
        (∀ T > 0, ∃ env : ℝ → ℝ, IntegrableOn env (Iic (0 : ℝ)) ∧
          (∀ ξ ≤ 0, ∀ t ∈ Icc (0 : ℝ) T, |M1 ξ t| ≤ env ξ ∧ |S1 ξ t| ≤ env ξ) ∧
          (∀ ξ < 0, ∀ t ∈ Ioo (0 : ℝ) T,
            |deriv (fun τ ↦ M1 ξ τ) t| ≤ env ξ ∧ |deriv (fun x ↦ M1 x t) ξ| ≤ env ξ ∧
            |deriv (fun τ ↦ S1 ξ τ) t| ≤ env ξ ∧ |deriv (fun x ↦ S1 x t) ξ| ≤ env ξ ∧
            |deriv (fun x ↦ deriv (fun y ↦ D (M0 y) * M1 y t) x) ξ| ≤ env ξ ∧
            |deriv (fun x ↦ D (M0 x)) ξ * deriv (fun x ↦ M1 x t) ξ| ≤ env ξ))) := by rfl

/-! ## 2. Smooth Regularized Sign Function -/

private noncomputable def regU (ε u : ℝ) : ℝ := Real.sqrt (u ^ 2 + ε ^ 2) - ε
private noncomputable def regSgn (ε u : ℝ) : ℝ := u / Real.sqrt (u ^ 2 + ε ^ 2)
private noncomputable def regSgnDeriv (ε u : ℝ) : ℝ := ε ^ 2 / (Real.sqrt (u ^ 2 + ε ^ 2)) ^ 3

private lemma sqrt_sq_add_sq_pos {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    0 < Real.sqrt (u ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
private lemma eps_le_sqrt_sq_add_sq {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    ε ≤ Real.sqrt (u ^ 2 + ε ^ 2) :=
  (Real.sqrt_sq hε.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg u]))
private lemma abs_le_sqrt_sq_add_sq (ε u : ℝ) : |u| ≤ Real.sqrt (u ^ 2 + ε ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs u]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
private lemma regU_zero {ε : ℝ} (hε : 0 < ε) : regU ε 0 = 0 := by simp [regU, Real.sqrt_sq hε.le]
private lemma regU_nonneg {ε : ℝ} (hε : 0 < ε) (u : ℝ) : 0 ≤ regU ε u :=
  sub_nonneg.mpr (eps_le_sqrt_sq_add_sq hε u)
private lemma regU_le_abs {ε : ℝ} (hε : 0 < ε) (u : ℝ) : regU ε u ≤ |u| :=
  sub_le_iff_le_add.mpr (Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [sq_abs u, abs_nonneg u, hε.le]⟩)
private lemma regSgn_zero (ε : ℝ) : regSgn ε 0 = 0 := by simp [regSgn]
private lemma abs_regSgn_le_one {ε : ℝ} (hε : 0 < ε) (u : ℝ) : |regSgn ε u| ≤ 1 := by
  have hs := sqrt_sq_add_sq_pos hε u
  rw [regSgn, abs_div, abs_of_pos hs, div_le_one hs]; exact abs_le_sqrt_sq_add_sq ε u
private lemma regSgnDeriv_pos {ε : ℝ} (hε : 0 < ε) (u : ℝ) : 0 < regSgnDeriv ε u := by
  have := sqrt_sq_add_sq_pos hε u; rw [regSgnDeriv]; positivity
private lemma regSgnDeriv_le_inv {ε : ℝ} (hε : 0 < ε) (u : ℝ) : regSgnDeriv ε u ≤ ε⁻¹ := by
  rw [regSgnDeriv]
  exact (div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) (pow_le_pow_left₀ hε.le
    (eps_le_sqrt_sq_add_sq hε u) 3)).trans_eq (by field_simp)
private lemma abs_mul_regSgnDeriv_le_one {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    |u * regSgnDeriv ε u| ≤ 1 := by
  have hs := sqrt_sq_add_sq_pos hε u
  have hsq : ε ^ 2 ≤ Real.sqrt (u ^ 2 + ε ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg u]
  rw [regSgnDeriv, abs_mul, abs_div, abs_of_nonneg (sq_nonneg ε), abs_of_pos (pow_pos hs 3),
    ← mul_div_assoc, div_le_one (pow_pos hs 3)]
  exact (mul_le_mul (abs_le_sqrt_sq_add_sq ε u) hsq (sq_nonneg ε) hs.le).trans_eq (by ring)

private lemma hasDerivAt_regU {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (regU ε) (regSgn ε u) u := by
  have hi : HasDerivAt (fun x : ℝ ↦ x ^ 2 + ε ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (ε ^ 2)
  refine ((hi.sqrt (by positivity)).sub_const ε).congr_deriv ?_
  rw [regSgn]; field_simp [(sqrt_sq_add_sq_pos hε u).ne']

private lemma hasDerivAt_regSgn {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (regSgn ε) (regSgnDeriv ε u) u := by
  have hs := sqrt_sq_add_sq_pos hε u
  have hi : HasDerivAt (fun x : ℝ ↦ x ^ 2 + ε ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (ε ^ 2)
  have hsqrt :
      HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + ε ^ 2)) (u / Real.sqrt (u ^ 2 + ε ^ 2)) u :=
    (hi.sqrt (by positivity)).congr_deriv (by field_simp [hs.ne'])
  refine ((hasDerivAt_id u).div hsqrt hs.ne').congr_deriv ?_
  have hsq : (Real.sqrt (u ^ 2 + ε ^ 2)) ^ 2 = u ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  rw [regSgnDeriv]; simp only [id_eq]; field_simp [hs.ne']; rw [hsq]; ring

private lemma continuous_regU {ε : ℝ} (hε : 0 < ε) : Continuous (regU ε) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_regU hε u).continuousAt
private lemma continuous_regSgn {ε : ℝ} (hε : 0 < ε) : Continuous (regSgn ε) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_regSgn hε u).continuousAt
private lemma continuous_regSgnDeriv {ε : ℝ} (hε : 0 < ε) : Continuous (regSgnDeriv ε) :=
  continuous_const.div (((continuous_pow 2 |>.add continuous_const).sqrt).pow 3)
    fun x ↦ (pow_pos (sqrt_sq_add_sq_pos hε x) 3).ne'
private lemma continuous_mul_regSgnDeriv {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun w : ℝ ↦ w * regSgnDeriv ε w) := continuous_id.mul (continuous_regSgnDeriv hε)

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_regU (u : ℝ) :
    Tendsto (fun k : ℕ ↦ regU ((k : ℝ) + 1)⁻¹ u) atTop (𝓝 |u|) := by
  have h1 := ((tendsto_const_nhds (x := u ^ 2)).add (tendsto_inv_nat_add_one.pow 2)).sqrt
  rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs] at h1
  simpa [regU] using h1.sub tendsto_inv_nat_add_one

private lemma tendsto_regSgn (u : ℝ) :
    Tendsto (fun k : ℕ ↦ regSgn ((k : ℝ) + 1)⁻¹ u) atTop (𝓝 (Real.sign u)) := by
  have hsqrt0 := ((tendsto_const_nhds (x := u ^ 2)).add (tendsto_inv_nat_add_one.pow 2)).sqrt
  rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs] at hsqrt0
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hd := (tendsto_const_nhds (x := u)).div (abs_of_neg hu ▸ hsqrt0)
      (neg_ne_zero.mpr hu.ne)
    rw [Pi.div_def] at hd; simpa [regSgn, Real.sign_of_neg hu, div_self hu.ne, div_neg] using hd
  · simp [regSgn, Real.sign_zero]
  · have hd := (tendsto_const_nhds (x := u)).div (abs_of_pos hu ▸ hsqrt0) hu.ne'
    rw [Pi.div_def] at hd; simpa [regSgn, Real.sign_of_pos hu, div_self hu.ne'] using hd

private lemma tendsto_mul_regSgnDeriv (u : ℝ) :
    Tendsto (fun k : ℕ ↦ u * regSgnDeriv ((k : ℝ) + 1)⁻¹ u) atTop (𝓝 (0 : ℝ)) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [regSgnDeriv]
  · have hsqrt :=
      (((tendsto_const_nhds (x := u ^ 2)).add (tendsto_inv_nat_add_one.pow 2)).sqrt).pow 3
    have hdiv := ((tendsto_const_nhds (x := u)).mul (tendsto_inv_nat_add_one.pow 2)).div hsqrt
      (by simp [Real.sqrt_sq_eq_abs, hu])
    rw [show (u * 0 ^ 2) / (Real.sqrt (u ^ 2 + 0 ^ 2)) ^ 3 = 0 by simp] at hdiv
    exact hdiv.congr fun k ↦ by simp [regSgnDeriv, mul_div_assoc]

private lemma real_sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h | rfl | h <;>
    simp [Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos, *]

private lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num

/-! ## 3. Integration by Parts, Differentiation Under the Integral, and Core Contraction -/

private lemma restrict_Iio_eq_Iic :
    (volume : Measure ℝ).restrict (Iio 0) = volume.restrict (Iic 0) :=
  Measure.restrict_congr_set Iio_ae_eq_Iic
private lemma restrict_Ioo_eq_Ioc (a b : ℝ) :
    (volume : Measure ℝ).restrict (Ioo a b) = volume.restrict (Ioc a b) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc
private lemma restrict_Ioo_eq_Icc (a b : ℝ) :
    (volume : Measure ℝ).restrict (Ioo a b) = volume.restrict (Icc a b) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc
private lemma integrableOn_Iic_iff_Iio {g : ℝ → ℝ} :
    IntegrableOn g (Iic 0) ↔ IntegrableOn g (Iio 0) := by
  simp only [IntegrableOn, restrict_Iio_eq_Iic]

private lemma sign_sub_mul_le {m s a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sign m - Real.sign s) * (a * m + b * s) ≤
      if m * s ≤ 0 then 2 * a * |m| - b * |s| else 0 := by
  rcases lt_trichotomy m 0 with hm | rfl | hm <;>
    rcases lt_trichotomy s 0 with hs | rfl | hs <;>
    simp only [Real.sign_of_neg, Real.sign_of_pos, Real.sign_zero, abs_of_neg, abs_of_pos,
      abs_zero, mul_zero, zero_mul, sub_zero, zero_sub, sub_self, le_refl, ↓reduceIte, *] <;>
    (try split_ifs) <;> nlinarith

private lemma exists_bound_on_Iio_of_tendsto {g : ℝ → ℝ} (hg : ContinuousOn g (Iio 0))
    (hbot : Tendsto g atBot (𝓝 0)) {l₀ : ℝ} (hzero : Tendsto g (𝓝[<] 0) (𝓝 l₀)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x < 0, |g x| ≤ C := by
  obtain ⟨R₁', hR₁'⟩ := eventually_atBot.mp ((Metric.tendsto_nhds.mp hbot) 1 zero_lt_one)
  let R₁ := min R₁' (-2)
  obtain ⟨δ, _, hδ⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hzero) 1 zero_lt_one
  let R₂ := max (-δ / 2) (R₁ / 2)
  have hR₂_neg : R₂ < 0 := max_lt (by linarith) (by linarith [min_le_right R₁' (-2 : ℝ)])
  obtain ⟨Cmid, hCmid⟩ := (isCompact_Icc (a := R₁) (b := R₂)).exists_bound_of_continuousOn
    (hg.mono fun _ ⟨_, hx2⟩ ↦ lt_of_le_of_lt hx2 hR₂_neg)
  refine ⟨max 1 (max (|l₀| + 1) Cmid), le_trans zero_le_one (le_max_left _ _), fun x hx ↦ ?_⟩
  rcases le_or_gt x R₁ with hx1 | hx1
  · exact le_trans (by simpa [Real.dist_eq] using (hR₁' x (hx1.trans (min_le_left _ _))).le)
      (le_max_left _ _)
  · rcases lt_or_ge x R₂ with hx2 | hx2
    · exact le_trans (by simpa [Real.norm_eq_abs] using hCmid x ⟨hx1.le, hx2.le⟩)
        ((le_max_right _ _).trans (le_max_right _ _))
    · have hgbd := hδ hx (by
        rw [Real.dist_eq, sub_zero, abs_of_neg hx]
        linarith [(le_max_left (-δ / 2) (R₁ / 2)).trans hx2])
      rw [Real.dist_eq] at hgbd
      exact le_trans (by linarith [abs_sub_abs_le_abs_sub (g x) l₀])
        ((le_max_left _ _).trans (le_max_right _ _))

private lemma aestronglyMeasurable_prod_of_continuousOn {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (Iio 0 ×ˢ Ioi 0)) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ G (p.2, p.1)) (volume.restrict (Ioo t₁ t₂ ×ˢ Iio 0)) :=
  (hG.comp continuous_swap.continuousOn fun _ (hp : _ ∈ Ioo t₁ t₂ ×ˢ Iio 0) ↦
    ⟨hp.2, lt_of_le_of_lt ht₁ hp.1.1⟩).aestronglyMeasurable
    (measurableSet_Ioo.prod measurableSet_Iio)
private lemma continuousOn_slice {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Iic 0 ×ˢ Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun ξ ↦ F ξ t) (Iic 0) :=
  hF.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hξ ↦ ⟨hξ, ht⟩
private lemma continuousOn_Iio_Ioi {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Iic 0 ×ˢ Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Iio 0 ×ˢ Ioi 0) :=
  hF.mono (Set.prod_mono Iio_subset_Iic_self Ioi_subset_Ici_self)
private lemma continuousOn_slice_Iio {G : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (Iio 0 ×ˢ Ioi 0)) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun ξ ↦ G (ξ, t)) (Iio 0) :=
  hG.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hξ ↦ ⟨hξ, ht⟩
private lemma continuousOn_swap_Ioo {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Iic 0 ×ˢ Ici 0)) {t₁ : ℝ} (t₂ : ℝ)
    (ht₁ : 0 ≤ t₁) : ContinuousOn (fun p : ℝ × ℝ ↦ F p.2 p.1) (Ioo t₁ t₂ ×ˢ Iio 0) :=
  hF.comp continuous_swap.continuousOn fun _ (hp : _ ∈ Ioo t₁ t₂ ×ˢ Iio 0) ↦
    ⟨hp.2.le, ht₁.trans hp.1.1.le⟩

private lemma diff_comp_M0_of_bg {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b)
    {M0 : ℝ → ℝ} (hbg : ∀ ξ < 0, M0 ξ ∈ Ioo (0 : ℝ) 1 ∧ DifferentiableAt ℝ M0 ξ)
    {ξ : ℝ} (hξ : ξ < 0) : DifferentiableAt ℝ (fun x ↦ D (M0 x)) ξ ∧ 0 ≤ D (M0 ξ) := by
  have hD' := diffusionAssump_iff.mp hD; have ⟨hm, hd⟩ := hbg ξ hξ
  exact ⟨(((hD'.2.2.2.2.1.differentiableOn one_ne_zero).mono Ioo_subset_Ico_self).differentiableAt
    (isOpen_Ioo.mem_nhds hm)).comp ξ hd, hD'.2.2.1 (M0 ξ) (Ioo_subset_Ico_self hm)⟩

private lemma source_bounds_of_bg {f : ℝ → ℝ} {κ lam : ℝ} (hf : SourceAssump f κ lam)
    {S0 : ℝ → ℝ} (hS0 : ∀ ξ < 0, S0 ξ ∈ Ioo (0 : ℝ) 1) :
    (∀ ξ < 0, 0 ≤ f (S0 ξ) ∧ f (S0 ξ) ≤ f 1 ∧ 0 ≤ deriv f (S0 ξ)) ∧ f 1 ≤ 1 ∧
      ∃ C_f : ℝ, 0 ≤ C_f ∧ ∀ ξ < 0, |deriv f (S0 ξ)| ≤ C_f := by
  have hfb := sourceBaseAssump_iff.mp (sourceAssump_iff.mp hf).1
  have hmono : MonotoneOn f (Icc 0 1) := hfb.2.2.2.1.monotoneOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hfb.2.2.2.2.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  have hd ξ (hξ : ξ < 0) :=
    derivWithin_of_mem_nhds (Icc_mem_nhds (hS0 ξ hξ).1 (hS0 ξ hξ).2) (f := f)
  refine ⟨fun ξ hξ ↦ ⟨(hfb.2.2.1 (S0 ξ) (Ioo_subset_Icc_self (hS0 ξ hξ))).1,
      hmono (Ioo_subset_Icc_self (hS0 ξ hξ)) ⟨zero_le_one, le_rfl⟩ (hS0 ξ hξ).2.le,
      hd ξ hξ ▸ hmono.derivWithin_nonneg⟩, (hfb.2.2.1 1 ⟨zero_le_one, le_rfl⟩).2,
    max C 0, le_max_right _ _, fun ξ hξ ↦ le_trans (by
      simpa [Real.norm_eq_abs, hd ξ hξ] using hC (S0 ξ) (Ioo_subset_Icc_self (hS0 ξ hξ)))
      (le_max_left _ _)⟩

private lemma integrableOn_Iic_regSgn_mul {ε : ℝ} (hε : 0 < ε) {env u g : ℝ → ℝ}
    (henv : IntegrableOn env (Iic (0 : ℝ))) (hu_cont : ContinuousOn u (Iic 0))
    (hg_cont : ContinuousOn g (Iio 0)) (hg_bd : ∀ ξ < 0, |g ξ| ≤ env ξ) :
    IntegrableOn (fun ξ ↦ regSgn ε (u ξ) * g ξ) (Iic (0 : ℝ)) :=
  integrableOn_Iic_iff_Iio.mpr <| ((henv.mono_set Iio_subset_Iic_self).const_mul 1).mono'
    ((((continuous_regSgn hε).comp_continuousOn
      (hu_cont.mono Iio_subset_Iic_self)).mul hg_cont).aestronglyMeasurable measurableSet_Iio)
    (ae_restrict_of_forall_mem measurableSet_Iio fun ξ hξ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_regSgn_le_one hε _) (hg_bd ξ hξ) (abs_nonneg _) zero_le_one)

private lemma integral_regSgn_mul_deriv_eq_zero {ε : ℝ} (hε : 0 < ε) {env f df : ℝ → ℝ}
    (henv : IntegrableOn env (Iic (0 : ℝ))) (hf_cont : ContinuousOn f (Iic 0))
    (hdf_cont : ContinuousOn df (Iio 0)) (hderiv : ∀ ξ ∈ Iio (0 : ℝ), HasDerivAt f (df ξ) ξ)
    (hdf_bd : ∀ ξ < 0, |df ξ| ≤ env ξ) (hf0 : f 0 = 0) (hfbot : Tendsto f atBot (𝓝 0)) :
    ∫ ξ in Iic (0 : ℝ), regSgn ε (f ξ) * df ξ = 0 := by
  have hbot : Tendsto (fun x ↦ regU ε (f x)) atBot (𝓝 0) := by
    have h := ((continuous_regU hε).tendsto 0).comp hfbot; rwa [regU_zero hε] at h
  simpa [hf0, regU_zero hε] using integral_Iic_of_hasDerivAt_of_tendsto
    (((continuous_regU hε).comp_continuousOn hf_cont).continuousWithinAt (mem_Iic.mpr le_rfl))
    (fun ξ hξ ↦ (hasDerivAt_regU hε (f ξ)).comp ξ (hderiv ξ hξ))
    (integrableOn_Iic_regSgn_mul hε henv hf_cont hdf_cont hdf_bd) hbot

private lemma norm_integral_Iic_le_mul {C : ℝ} {env g : ℝ → ℝ}
    (henv : IntegrableOn env (Iic (0 : ℝ))) (hg_bd : ∀ ξ < 0, |g ξ| ≤ C * env ξ) :
    ‖∫ ξ in Iic (0 : ℝ), g ξ‖ ≤ C * ∫ ξ in Iic (0 : ℝ), env ξ :=
  (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (henv.const_mul C)
    (restrict_Iio_eq_Iic ▸ ae_restrict_of_forall_mem measurableSet_Iio fun ξ hξ ↦
      hg_bd ξ hξ)).trans_eq (integral_const_mul _ _))

private lemma aestronglyMeasurable_integral_Iic {t₁ t₂ : ℝ} {g : ℝ → ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2 p.1)
      (volume.restrict (Ioo t₁ t₂ ×ˢ Iio 0))) :
    AEStronglyMeasurable (fun τ ↦ ∫ ξ in Iic (0 : ℝ), g ξ τ) (volume.restrict (Ioc t₁ t₂)) := by
  rw [← restrict_Ioo_eq_Ioc]
  refine AEStronglyMeasurable.integral_prod_right' (ν := volume.restrict (Iic (0 : ℝ)))
    (f := fun p : ℝ × ℝ ↦ g p.2 p.1) ?_
  rwa [← restrict_Iio_eq_Iic, Measure.prod_restrict, ← Measure.volume_eq_prod]

private lemma intervalIntegrable_Iic_bound {t₁ t₂ C : ℝ} (ht : t₁ < t₂)
    {env : ℝ → ℝ} (henv : IntegrableOn env (Iic (0 : ℝ))) {g : ℝ → ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2 p.1)
      (volume.restrict (Ioo t₁ t₂ ×ˢ Iio 0)))
    (hg_bd : ∀ τ ∈ Ioo t₁ t₂, ∀ ξ < 0, |g ξ τ| ≤ C * env ξ) :
    IntervalIntegrable (fun τ ↦ ∫ ξ in Iic (0 : ℝ), g ξ τ) volume t₁ t₂ :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr ((integrableOn_const (by simp)).mono'
    (aestronglyMeasurable_integral_Iic hg_meas) (restrict_Ioo_eq_Ioc t₁ t₂ ▸
      ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦
        norm_integral_Iic_le_mul henv (hg_bd τ hτ)))

private lemma tendsto_intervalIntegral_Iic_of_dominated {t₁ t₂ C : ℝ} (ht : t₁ < t₂)
    {env : ℝ → ℝ} (henv : IntegrableOn env (Iic (0 : ℝ))) {G : ℕ → ℝ → ℝ → ℝ} {G₀ : ℝ → ℝ → ℝ}
    (hG_meas : ∀ k, ∀ τ ∈ Ioo t₁ t₂,
      AEStronglyMeasurable (fun ξ ↦ G k ξ τ) (volume.restrict (Iic (0 : ℝ))))
    (hG_bd : ∀ k, ∀ τ ∈ Ioo t₁ t₂, ∀ ξ < 0, |G k ξ τ| ≤ C * env ξ)
    (hG_prod_meas : ∀ k, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ G k p.2 p.1)
      (volume.restrict (Ioo t₁ t₂ ×ˢ Iio 0)))
    (hG_lim : ∀ τ ∈ Ioo t₁ t₂, ∀ ξ < 0, Tendsto (fun k ↦ G k ξ τ) atTop (𝓝 (G₀ ξ τ))) :
    Tendsto (fun k ↦ ∫ τ in t₁..t₂, ∫ ξ in Iic (0 : ℝ), G k ξ τ) atTop
      (𝓝 (∫ τ in t₁..t₂, ∫ ξ in Iic (0 : ℝ), G₀ ξ τ)) := by
  simp_rw [intervalIntegral.integral_of_le ht.le]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C * ∫ ξ in Iic (0 : ℝ), env ξ)
    (fun k ↦ aestronglyMeasurable_integral_Iic (hG_prod_meas k)) (integrableOn_const (by simp))
    (fun k ↦ restrict_Ioo_eq_Ioc t₁ t₂ ▸ ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦
      norm_integral_Iic_le_mul henv (hG_bd k τ hτ))
    (restrict_Ioo_eq_Ioc t₁ t₂ ▸ ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦
      tendsto_integral_of_dominated_convergence (fun ξ ↦ C * env ξ) (fun k ↦ hG_meas k τ hτ)
        (henv.const_mul C) (fun k ↦ restrict_Iio_eq_Iic ▸ ae_restrict_of_forall_mem
          measurableSet_Iio (hG_bd k τ hτ))
        (restrict_Iio_eq_Iic ▸ ae_restrict_of_forall_mem measurableSet_Iio (hG_lim τ hτ)))

private noncomputable def srcTerm (f M0 S0 : ℝ → ℝ) (M1 S1 : ℝ → ℝ → ℝ) (ξ τ : ℝ) : ℝ :=
  f (S0 ξ) * M1 ξ τ + deriv f (S0 ξ) * M0 ξ * S1 ξ τ
private noncomputable def umTerm (D M0 : ℝ → ℝ) (M1 : ℝ → ℝ → ℝ) (ε ξ τ : ℝ) : ℝ :=
  |(M1 ξ τ * regSgnDeriv ε (M1 ξ τ)) * deriv (fun x ↦ D (M0 x)) ξ * deriv (fun x ↦ M1 x τ) ξ|
private noncomputable def gInd (f M0 S0 : ℝ → ℝ) (M1 S1 : ℝ → ℝ → ℝ) (ξ s : ℝ) : ℝ :=
  if M1 ξ s * S1 ξ s ≤ 0 then 2 * f (S0 ξ) * |M1 ξ s| - deriv f (S0 ξ) * M0 ξ * |S1 ξ s| else 0

private lemma srcTerm_bd {f M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ} {env : ℝ → ℝ} {C_f T : ℝ}
    (hCf_nn : 0 ≤ C_f) (hf1 : f 1 ≤ 1)
    (hf_bd : ∀ ξ < 0, 0 ≤ f (S0 ξ) ∧ f (S0 ξ) ≤ f 1 ∧ 0 ≤ deriv f (S0 ξ))
    (hCf : ∀ ξ < 0, |deriv f (S0 ξ)| ≤ C_f) (hM0 : ∀ ξ < 0, M0 ξ ∈ Ioo (0 : ℝ) 1)
    (henv_s : ∀ ξ ≤ 0, ∀ t ∈ Icc (0 : ℝ) T, |M1 ξ t| ≤ env ξ ∧ |S1 ξ t| ≤ env ξ)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) T) {ξ : ℝ} (hξ : ξ < 0) :
    |srcTerm f M0 S0 M1 S1 ξ τ| ≤ (1 + C_f) * env ξ := by
  have hfa : |f (S0 ξ)| ≤ 1 := (abs_of_nonneg (hf_bd ξ hξ).1).symm ▸ (hf_bd ξ hξ).2.1.trans hf1
  have hm0a : |M0 ξ| ≤ 1 := (abs_of_pos (hM0 ξ hξ).1).symm ▸ (hM0 ξ hξ).2.le
  have ⟨hm1, hs1⟩ := henv_s ξ hξ.le τ hτ; have hcf := hCf ξ hξ
  have h1 : |f (S0 ξ) * M1 ξ τ| ≤ 1 * env ξ := by rw [abs_mul]; gcongr
  have h2 : |deriv f (S0 ξ) * M0 ξ * S1 ξ τ| ≤ C_f * 1 * env ξ := by rw [abs_mul, abs_mul]; gcongr
  exact (abs_add_le _ _).trans (by linarith)

private lemma umTerm_bd {D M0 : ℝ → ℝ} {M1 : ℝ → ℝ → ℝ} {env : ℝ → ℝ} {ε ξ τ : ℝ} (hε : 0 < ε)
    (hbd : |deriv (fun x ↦ D (M0 x)) ξ * deriv (fun x ↦ M1 x τ) ξ| ≤ env ξ) :
    |umTerm D M0 M1 ε ξ τ| ≤ 1 * env ξ := by
  dsimp only [umTerm]; rw [abs_abs, mul_assoc, abs_mul, one_mul]
  simpa using mul_le_mul (abs_mul_regSgnDeriv_le_one hε _) hbd (abs_nonneg _) zero_le_one

private lemma umTerm_meas_x {D M0 : ℝ → ℝ} {M1 : ℝ → ℝ → ℝ} {ε τ : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hM1x : ContinuousOn (fun ξ ↦ M1 ξ τ) (Iic 0))
    (hdMx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun x ↦ M1 x p.2) p.1) (Iio 0 ×ˢ Ioi 0)) :
    AEStronglyMeasurable (fun ξ ↦ umTerm D M0 M1 ε ξ τ) (volume.restrict (Iic 0)) :=
  restrict_Iio_eq_Iic ▸ (((((continuous_mul_regSgnDeriv hε).comp_continuousOn
    (hM1x.mono Iio_subset_Iic_self)).aestronglyMeasurable measurableSet_Iio).mul
    (measurable_deriv (fun x ↦ D (M0 x))).aestronglyMeasurable).mul
    ((continuousOn_slice_Iio hdMx hτ).aestronglyMeasurable measurableSet_Iio)).norm

private lemma umTerm_meas_prod {D M0 : ℝ → ℝ} {M1 : ℝ → ℝ → ℝ} {ε t₁ t₂ : ℝ} (hε : 0 < ε)
    (ht₁ : 0 ≤ t₁) (hM1o : ContinuousOn (fun p : ℝ × ℝ ↦ M1 p.2 p.1) (Ioo t₁ t₂ ×ˢ Iio 0))
    (hdMx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun x ↦ M1 x p.2) p.1) (Iio 0 ×ˢ Ioi 0)) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ umTerm D M0 M1 ε p.2 p.1)
      (volume.restrict (Ioo t₁ t₂ ×ˢ Iio 0)) :=
  (((((continuous_mul_regSgnDeriv hε).comp_continuousOn hM1o).aestronglyMeasurable
    (measurableSet_Ioo.prod measurableSet_Iio)).mul
    ((measurable_deriv (fun x ↦ D (M0 x))).comp measurable_snd).aestronglyMeasurable).mul
    (aestronglyMeasurable_prod_of_continuousOn ht₁ hdMx)).norm

private lemma sub_mul_src_bd {f M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ} {env : ℝ → ℝ}
    {C_f u w ξ τ : ℝ} (hu : |u| ≤ 1) (hw : |w| ≤ 1)
    (hsrc : |srcTerm f M0 S0 M1 S1 ξ τ| ≤ (1 + C_f) * env ξ) :
    |(u - w) * srcTerm f M0 S0 M1 S1 ξ τ| ≤ 2 * (1 + C_f) * env ξ := by
  rw [abs_mul]; simpa [mul_assoc] using mul_le_mul ((abs_sub _ _).trans (by linarith)) hsrc
    (abs_nonneg _) zero_le_two

private lemma measurable_deriv_f_mul_M0 {f M0 S0 : ℝ → ℝ}
    (hS0 : Continuous S0) (hM0 : Continuous M0) :
    Measurable (fun ξ ↦ deriv f (S0 ξ) * M0 ξ) :=
  ((measurable_deriv f).comp hS0.measurable).mul hM0.measurable

private lemma regSgn_sub_src_meas_x {f M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ} {ε τ : ℝ}
    (hε : 0 < ε) (hfS0 : ContinuousOn (fun ξ ↦ f (S0 ξ)) (Iio 0))
    (hS0 : Continuous S0) (hM0 : Continuous M0)
    (hM1x : ContinuousOn (fun ξ ↦ M1 ξ τ) (Iic 0))
    (hS1x : ContinuousOn (fun ξ ↦ S1 ξ τ) (Iic 0)) :
    AEStronglyMeasurable (fun ξ ↦ (regSgn ε (M1 ξ τ) - regSgn ε (S1 ξ τ)) *
      srcTerm f M0 S0 M1 S1 ξ τ) (volume.restrict (Iio 0)) := by
  let m := hM1x.mono Iio_subset_Iic_self; let s := hS1x.mono Iio_subset_Iic_self
  let am {g : ℝ → ℝ} (hg : ContinuousOn g (Iio 0)) :=
    hg.aestronglyMeasurable (μ := volume) measurableSet_Iio
  exact (am (((continuous_regSgn hε).comp_continuousOn m).sub
    ((continuous_regSgn hε).comp_continuousOn s))).mul
    ((am (hfS0.mul m)).add ((measurable_deriv_f_mul_M0 hS0 hM0).aestronglyMeasurable.mul (am s)))

private lemma regSgn_sub_src_meas_prod {f M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ} {ε t₁ t₂ : ℝ}
    (hε : 0 < ε) (hfS0 : ContinuousOn (fun ξ ↦ f (S0 ξ)) (Iio 0))
    (hS0 : Continuous S0) (hM0 : Continuous M0)
    (hM1o : ContinuousOn (fun p : ℝ × ℝ ↦ M1 p.2 p.1) (Ioo t₁ t₂ ×ˢ Iio 0))
    (hS1o : ContinuousOn (fun p : ℝ × ℝ ↦ S1 p.2 p.1) (Ioo t₁ t₂ ×ˢ Iio 0)) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (regSgn ε (M1 p.2 p.1) - regSgn ε (S1 p.2 p.1)) *
      srcTerm f M0 S0 M1 S1 p.2 p.1) (volume.restrict (Ioo t₁ t₂ ×ˢ Iio 0)) := by
  let am {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (Ioo t₁ t₂ ×ˢ Iio 0)) :=
    hg.aestronglyMeasurable (μ := volume) (measurableSet_Ioo.prod measurableSet_Iio)
  exact (am (((continuous_regSgn hε).comp_continuousOn hM1o).sub
    ((continuous_regSgn hε).comp_continuousOn hS1o))).mul
    ((am ((hfS0.comp continuous_snd.continuousOn fun _ (hp : _ ∈ Ioo t₁ t₂ ×ˢ Iio 0) ↦
      hp.2).mul hM1o)).add
      (((measurable_deriv_f_mul_M0 hS0 hM0).comp measurable_snd).aestronglyMeasurable.mul
        (am hS1o)))

private lemma regU_energy_meas {M1 S1 : ℝ → ℝ → ℝ} {γ ε τ : ℝ} (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hM1 : ContinuousOn (fun p : ℝ × ℝ ↦ M1 p.1 p.2) (Iic 0 ×ˢ Ici 0))
    (hS1 : ContinuousOn (fun p : ℝ × ℝ ↦ S1 p.1 p.2) (Iic 0 ×ˢ Ici 0)) :
    AEStronglyMeasurable (fun ξ ↦ regU ε (M1 ξ τ) + γ⁻¹ * regU ε (S1 ξ τ))
      (volume.restrict (Iic (0 : ℝ))) :=
  (((continuous_regU hε).comp_continuousOn (continuousOn_slice hM1 hτ)).add
    (continuousOn_const.mul ((continuous_regU hε).comp_continuousOn
      (continuousOn_slice hS1 hτ)))).aestronglyMeasurable measurableSet_Iic

private lemma regU_energy_bd {M1 S1 : ℝ → ℝ → ℝ} {env : ℝ → ℝ} {γ T ε t : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (ht : t ∈ Icc (0 : ℝ) T)
    (hbd : ∀ ξ ≤ 0, ∀ s ∈ Icc (0 : ℝ) T, |M1 ξ s| ≤ env ξ ∧ |S1 ξ s| ≤ env ξ) :
    ∀ᵐ ξ ∂(volume.restrict (Iic (0 : ℝ))),
      ‖regU ε (M1 ξ t) + γ⁻¹ * regU ε (S1 ξ t)‖ ≤ (1 + γ⁻¹) * env ξ :=
  ae_restrict_of_forall_mem measurableSet_Iic fun ξ hξ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (regU_nonneg hε _)
      (mul_nonneg (inv_nonneg.mpr hγ.le) (regU_nonneg hε _)))]
    linarith [(regU_le_abs hε (M1 ξ t)).trans (hbd ξ hξ t ht).1,
      mul_le_mul_of_nonneg_left ((regU_le_abs hε (S1 ξ t)).trans (hbd ξ hξ t ht).2)
        (inv_nonneg.mpr hγ.le)]

private lemma ibp_diffusion_ineq {D M0 : ℝ → ℝ} {M1 : ℝ → ℝ → ℝ} {env : ℝ → ℝ} {ε τ : ℝ}
    (hε : 0 < ε) (henv_int : IntegrableOn env (Iic (0 : ℝ)))
    (hM0diff : ∀ ξ < 0, DifferentiableAt ℝ (fun x ↦ D (M0 x)) ξ ∧ 0 ≤ D (M0 ξ))
    (hM1_cont : ContinuousOn (fun ξ ↦ M1 ξ τ) (Iic 0))
    (hM1_diff : ∀ ξ < 0, DifferentiableAt ℝ (fun x ↦ M1 x τ) ξ)
    (hdMx_cont : ContinuousOn (fun ξ ↦ deriv (fun x ↦ M1 x τ) ξ) (Iio 0))
    (hdMx_bd : ∀ ξ < 0, |deriv (fun x ↦ M1 x τ) ξ| ≤ env ξ)
    (hFlux_diff : ∀ ξ < 0, DifferentiableAt ℝ (fun x ↦ deriv (fun y ↦ D (M0 y) * M1 y τ) x) ξ)
    (hd2F_cont : ContinuousOn
      (fun ξ ↦ deriv (fun x ↦ deriv (fun y ↦ D (M0 y) * M1 y τ) x) ξ) (Iio 0))
    (hd2F_bd : ∀ ξ < 0, |deriv (fun x ↦ deriv (fun y ↦ D (M0 y) * M1 y τ) x) ξ| ≤ env ξ)
    (hDMx_bd : ∀ ξ < 0, |deriv (fun x ↦ D (M0 x)) ξ * deriv (fun x ↦ M1 x τ) ξ| ≤ env ξ)
    (hM10 : M1 0 τ = 0) (hM1bot : Tendsto (fun ξ ↦ M1 ξ τ) atBot (𝓝 0))
    (hFlux_bot : Tendsto (fun ξ ↦ deriv (fun y ↦ D (M0 y) * M1 y τ) ξ) atBot (𝓝 0)) {l₀ : ℝ}
    (hFlux_zero : Tendsto (fun ξ ↦ deriv (fun y ↦ D (M0 y) * M1 y τ) ξ) (𝓝[<] 0) (𝓝 l₀)) :
    ∫ ξ in Iic (0 : ℝ),
        regSgn ε (M1 ξ τ) * deriv (fun x ↦ deriv (fun y ↦ D (M0 y) * M1 y τ) x) ξ ≤
      ∫ ξ in Iic (0 : ℝ), umTerm D M0 M1 ε ξ τ := by
  let dFlux x := deriv (fun y ↦ D (M0 y) * M1 y τ) x
  have hdFlux_cont : ContinuousOn dFlux (Iio 0) :=
    fun ξ hξ ↦ (hFlux_diff ξ hξ).continuousAt.continuousWithinAt
  obtain ⟨C_flux, _, hCflux⟩ := exists_bound_on_Iio_of_tendsto hdFlux_cont hFlux_bot hFlux_zero
  let u x := regSgn ε (M1 x τ); let u' x := regSgnDeriv ε (M1 x τ) * deriv (fun y ↦ M1 y τ) x
  have hu : ∀ x ∈ Iio (0 : ℝ), HasDerivAt u (u' x) x := fun x hx ↦ by
    dsimp only [u, u']
    exact (hasDerivAt_regSgn hε (M1 x τ)).comp x (hM1_diff x hx).hasDerivAt
  have hu'v : IntegrableOn (u' * dFlux) (Iic 0) := integrableOn_Iic_iff_Iio.mpr <|
    ((henv_int.mono_set Iio_subset_Iic_self).const_mul (ε⁻¹ * C_flux)).mono'
      (((((continuous_regSgnDeriv hε).comp_continuousOn
        (hM1_cont.mono Iio_subset_Iic_self)).mul hdMx_cont).mul
        hdFlux_cont).aestronglyMeasurable measurableSet_Iio)
      (ae_restrict_of_forall_mem measurableSet_Iio fun ξ hξ ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 : |regSgnDeriv ε (M1 ξ τ)| ≤ ε⁻¹ :=
          (abs_of_pos (regSgnDeriv_pos hε _)).symm ▸ regSgnDeriv_le_inv hε _
        have h2 := hdMx_bd ξ hξ; have : 0 ≤ env ξ := (abs_nonneg _).trans h2
        exact (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (inv_pos.mpr hε).le)
          (hCflux ξ hξ) (abs_nonneg _) (by positivity)).trans_eq (by ring))
  have h_zero : Tendsto (u * dFlux) (𝓝[<] 0) (𝓝 0) := by
    have hu0 : Tendsto u (𝓝[<] 0) (𝓝 0) := by
      have hM0 : Tendsto (fun ξ ↦ M1 ξ τ) (𝓝[<] 0) (𝓝 0) := by
        simpa [hM10] using (hM1_cont.continuousWithinAt (mem_Iic.mpr le_rfl)).mono_left
          (nhdsWithin_mono 0 Iio_subset_Iic_self)
      simpa [u, regSgn_zero, Function.comp_def] using ((continuous_regSgn hε).tendsto 0).comp hM0
    change Tendsto (fun x ↦ u x * dFlux x) (𝓝[<] 0) (𝓝 0); simpa using hu0.mul hFlux_zero
  have h_bot : Tendsto (u * dFlux) atBot (𝓝 0) := by
    have hu_bot : Tendsto u atBot (𝓝 0) := by
      simpa [u, regSgn_zero, Function.comp_def] using
        ((continuous_regSgn hε).tendsto 0).comp hM1bot
    change Tendsto (fun x ↦ u x * dFlux x) atBot (𝓝 0); simpa using hu_bot.mul hFlux_bot
  have h_ibp := integral_Iic_mul_deriv_eq_deriv_mul hu (fun x hx ↦ (hFlux_diff x hx).hasDerivAt)
    (integrableOn_Iic_regSgn_mul hε henv_int hM1_cont hd2F_cont hd2F_bd) hu'v h_zero h_bot
  rw [sub_zero, zero_sub] at h_ibp
  let A ξ := regSgnDeriv ε (M1 ξ τ) * D (M0 ξ) * (deriv (fun x ↦ M1 x τ) ξ) ^ 2
  let B ξ :=
    (M1 ξ τ * regSgnDeriv ε (M1 ξ τ)) * deriv (fun x ↦ D (M0 x)) ξ * deriv (fun x ↦ M1 x τ) ξ
  have hB_int : IntegrableOn B (Iic 0) := by
    rw [integrableOn_Iic_iff_Iio]
    have hc1 := (continuous_mul_regSgnDeriv hε).comp_continuousOn
      (hM1_cont.mono Iio_subset_Iic_self)
    have hm2 := ((measurable_deriv (fun x ↦ D (M0 x))).aestronglyMeasurable
      (μ := volume.restrict (Iio 0))).mul (hdMx_cont.aestronglyMeasurable measurableSet_Iio)
    exact (henv_int.mono_set Iio_subset_Iic_self).mono'
      (((hc1.aestronglyMeasurable measurableSet_Iio).mul hm2).congr
        (Eventually.of_forall fun ξ ↦ by simp [B, mul_assoc]))
      (ae_restrict_of_forall_mem measurableSet_Iio fun ξ hξ ↦ by
        rw [Real.norm_eq_abs]; simpa [B, umTerm] using umTerm_bd hε (hDMx_bd ξ hξ))
  have h_ae_eq : (u' * dFlux) =ᵐ[volume.restrict (Iic (0 : ℝ))] (A + B) :=
    restrict_Iio_eq_Iic ▸ ae_restrict_of_forall_mem measurableSet_Iio fun ξ hξ ↦ by
      have hd_prod : dFlux ξ = deriv (fun x ↦ D (M0 x)) ξ * M1 ξ τ +
          D (M0 ξ) * deriv (fun x ↦ M1 x τ) ξ :=
        ((hM0diff ξ hξ).1.hasDerivAt.mul (hM1_diff ξ hξ).hasDerivAt).deriv
      simp only [Pi.mul_apply, Pi.add_apply, u', A, B, hd_prod]; ring
  have hA_int : IntegrableOn A (Iic 0) :=
    ((hu'v.congr_fun_ae h_ae_eq).sub hB_int).congr_fun (fun _ _ ↦ by simp) measurableSet_Iic
  have hA_nonneg : 0 ≤ ∫ ξ in Iic (0 : ℝ), A ξ := restrict_Iio_eq_Iic ▸ setIntegral_nonneg
    measurableSet_Iio fun ξ hξ ↦
      mul_nonneg (mul_nonneg (regSgnDeriv_pos hε _).le (hM0diff ξ hξ).2) (sq_nonneg _)
  have h_eq_int : ∫ ξ in Iic (0 : ℝ), u' ξ * dFlux ξ =
      (∫ ξ in Iic (0 : ℝ), A ξ) + ∫ ξ in Iic (0 : ℝ), B ξ :=
    (integral_congr_ae h_ae_eq).trans (integral_add hA_int hB_int)
  have hB_le : -∫ ξ in Iic (0 : ℝ), B ξ ≤ ∫ ξ in Iic (0 : ℝ), umTerm D M0 M1 ε ξ τ :=
    (integral_neg B).symm ▸ integral_mono hB_int.neg hB_int.abs fun _ ↦ neg_le_abs _
  change ∫ ξ in Iic (0 : ℝ), u ξ * deriv dFlux ξ ≤ _; linarith

private lemma g_ind_integrable_and_eq {D f : ℝ → ℝ} {κ lam γ v Λ : ℝ}
    {M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ}
    (hf : SourceAssump f κ lam) (hS0cont : Continuous S0) (hM0cont : Continuous M0)
    (hbg : ∀ ξ < 0, M0 ξ ∈ Ioo (0 : ℝ) 1 ∧ S0 ξ ∈ Ioo (0 : ℝ) 1)
    (hsol : IsLinearizedModeSol D f lam γ v Λ M0 S0 M1 S1) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (ht : t₁ < t₂) :
    IntervalIntegrable (fun s ↦ ∫ ξ in Iic (0 : ℝ), gInd f M0 S0 M1 S1 ξ s) volume t₁ t₂ ∧
      (∀ s ∈ Ioo t₁ t₂, IntegrableOn (fun ξ ↦ gInd f M0 S0 M1 S1 ξ s) (Iic (0 : ℝ))) ∧
      (∫ s in t₁..t₂, ∫ ξ in Iic (0 : ℝ), gInd f M0 S0 M1 S1 ξ s =
        ∫ s in t₁..t₂, ∫ ξ in (Iic (0 : ℝ) ∩ {ξ | M1 ξ s * S1 ξ s ≤ 0}),
          (2 * f (S0 ξ) * |M1 ξ s| - deriv f (S0 ξ) * M0 ξ * |S1 ξ s|)) := by
  rw [isLinearizedModeSol_def] at hsol
  rcases hsol with ⟨hM1cont, hS1cont, _, _, _, _, _, _, _, _, _, henv⟩
  obtain ⟨hf_bounds, hf1le, C_f, hCf_nn, hCf⟩ :=
    source_bounds_of_bg hf (fun ξ hξ ↦ (hbg ξ hξ).2)
  let T := t₂ + 1; obtain ⟨env, henv_int, henv_state, _⟩ := henv T (by linarith)
  have hIcc_sub : Icc t₁ t₂ ⊆ Icc (0 : ℝ) T := fun _ ⟨h1, h2⟩ ↦ ⟨ht₁.trans h1, by linarith⟩
  have hfS0_cont : ContinuousOn (fun ξ ↦ f (S0 ξ)) (Iio 0) :=
    ((sourceBaseAssump_iff.mp (sourceAssump_iff.mp hf).1).2.2.2.2.1.continuousOn).comp
      hS0cont.continuousOn fun ξ hξ ↦ Ioo_subset_Icc_self (hbg ξ hξ).2
  have hg_bd s (hs : s ∈ Icc (0 : ℝ) T) ξ (hξ : ξ < 0) :
      |gInd f M0 S0 M1 S1 ξ s| ≤ 2 * (1 + C_f) * env ξ := by
    have ⟨hm1, hs1⟩ := henv_state ξ hξ.le s hs
    have henv_nn : 0 ≤ env ξ := (abs_nonneg _).trans hm1
    by_cases hle : M1 ξ s * S1 ξ s ≤ 0
    · simp only [gInd, hle, ↓reduceIte]
      have hfa : |f (S0 ξ)| ≤ 1 :=
        (abs_of_nonneg (hf_bounds ξ hξ).1).symm ▸ (hf_bounds ξ hξ).2.1.trans hf1le
      have hm0a : |M0 ξ| ≤ 1 := (abs_of_pos (hbg ξ hξ).1.1).symm ▸ (hbg ξ hξ).1.2.le
      have hcf := hCf ξ hξ; have : 0 ≤ C_f * env ξ := mul_nonneg hCf_nn henv_nn
      calc abs (2 * f (S0 ξ) * |M1 ξ s| - deriv f (S0 ξ) * M0 ξ * |S1 ξ s|)
          ≤ 2 * |f (S0 ξ)| * |M1 ξ s| + |deriv f (S0 ξ)| * |M0 ξ| * |S1 ξ s| :=
            (abs_sub _ _).trans (by simp [abs_mul, abs_abs])
        _ ≤ 2 * 1 * env ξ + C_f * 1 * env ξ := by gcongr
        _ ≤ 2 * (1 + C_f) * env ξ := by linarith
    · simp only [gInd, hle, ↓reduceIte, abs_zero]; positivity
  let K : Set (ℝ × ℝ) := {p | p ∈ Icc t₁ t₂ ×ˢ Iic (0 : ℝ) ∧ M1 p.2 p.1 * S1 p.2 p.1 ≤ 0}
  have hK_closed : IsClosed K :=
    ((hM1cont.comp continuous_swap.continuousOn fun _ (hp : _ ∈ Icc t₁ t₂ ×ˢ Iic 0) ↦
      ⟨hp.2, ht₁.trans hp.1.1⟩).mul (hS1cont.comp continuous_swap.continuousOn fun _
        (hp : _ ∈ Icc t₁ t₂ ×ˢ Iic 0) ↦ ⟨hp.2, ht₁.trans hp.1.1⟩)).preimage_isClosed_of_isClosed
      (isClosed_Icc.prod isClosed_Iic) isClosed_Iic
  let Ks (s : ℝ) : Set ℝ := {ξ ∈ Iic (0 : ℝ) | M1 ξ s * S1 ξ s ≤ 0}
  have hKs_closed s (hs : s ∈ Ioo t₁ t₂) : IsClosed (Ks s) := by
    rw [show Ks s = Prod.mk s ⁻¹' K from by ext ξ; simp [Ks, K, hs.1.le, hs.2.le]]
    exact hK_closed.preimage (continuous_const.prodMk continuous_id)
  have hm_dM := measurable_deriv_f_mul_M0 (f := f) hS0cont hM0cont
  have mProd : MeasurableSet (Ioo t₁ t₂ ×ˢ Iio (0 : ℝ)) :=
    measurableSet_Ioo.prod measurableSet_Iio
  let am2 {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (Ioo t₁ t₂ ×ˢ Iio 0)) :=
    hg.aestronglyMeasurable (μ := volume) mProd
  have hint_ind : IntervalIntegrable
      (fun s ↦ ∫ ξ in Iic (0 : ℝ), gInd f M0 S0 M1 S1 ξ s) volume t₁ t₂ := by
    refine intervalIntegrable_Iic_bound ht henv_int (C := 2 * (1 + C_f)) ?_
      (fun s hs ξ hξ ↦ hg_bd s (hIcc_sub (Ioo_subset_Icc_self hs)) ξ hξ)
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ 2 * f (S0 p.2) * |M1 p.2 p.1|)
        (volume.restrict (Ioo t₁ t₂ ×ˢ Iio 0)) := am2 ((continuousOn_const.mul
      (hfS0_cont.comp continuous_snd.continuousOn fun _ (hp : _ ∈ Ioo t₁ t₂ ×ˢ Iio 0) ↦
        hp.2)).mul (continuous_abs.comp_continuousOn (continuousOn_swap_Ioo hM1cont t₂ ht₁)))
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv f (S0 p.2) * M0 p.2 * |S1 p.2 p.1|)
        (volume.restrict (Ioo t₁ t₂ ×ˢ Iio 0)) :=
      (hm_dM.comp measurable_snd).aestronglyMeasurable.mul
        (am2 (continuous_abs.comp_continuousOn (continuousOn_swap_Ioo hS1cont t₂ ht₁)))
    exact ((h1.sub h2).indicator hK_closed.measurableSet).congr
      (ae_restrict_of_forall_mem mProd fun p hp ↦ by
        by_cases hle : M1 p.2 p.1 * S1 p.2 p.1 ≤ 0 <;>
          simp [K, gInd, hle, hp.1.1.le, hp.1.2.le, hp.2.le])
  have hint_s : ∀ s ∈ Ioo t₁ t₂, IntegrableOn (fun ξ ↦ gInd f M0 S0 M1 S1 ξ s) (Iic (0 : ℝ)) := by
    intro s hs; have hscc := hIcc_sub (Ioo_subset_Icc_self hs); rw [integrableOn_Iic_iff_Iio]
    refine ((henv_int.mono_set Iio_subset_Iic_self).const_mul (2 * (1 + C_f))).mono' ?_
      (ae_restrict_of_forall_mem measurableSet_Iio fun ξ hξ ↦ by
        rw [Real.norm_eq_abs]; exact hg_bd s hscc ξ hξ)
    let am1 {g : ℝ → ℝ} (hg : ContinuousOn g (Iio 0)) :=
      hg.aestronglyMeasurable (μ := volume) measurableSet_Iio
    have h1 : AEStronglyMeasurable (fun ξ ↦ 2 * f (S0 ξ) * |M1 ξ s|) (volume.restrict (Iio 0)) :=
      am1 ((continuousOn_const.mul hfS0_cont).mul (continuous_abs.comp_continuousOn
        ((continuousOn_slice hM1cont hscc.1).mono Iio_subset_Iic_self)))
    have h2 : AEStronglyMeasurable (fun ξ ↦ deriv f (S0 ξ) * M0 ξ * |S1 ξ s|)
        (volume.restrict (Iio 0)) := hm_dM.aestronglyMeasurable.mul (am1
      (continuous_abs.comp_continuousOn ((continuousOn_slice hS1cont hscc.1).mono
        Iio_subset_Iic_self)))
    exact ((h1.sub h2).indicator (hKs_closed s hs).measurableSet).congr
      (ae_restrict_of_forall_mem measurableSet_Iio fun ξ hξ ↦ by
        by_cases hle : M1 ξ s * S1 ξ s ≤ 0 <;> simp [Ks, gInd, hle, hξ.le])
  refine ⟨hint_ind, hint_s, ?_⟩
  simp_rw [intervalIntegral.integral_of_le ht.le]; rw [← restrict_Ioo_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [show Iic (0 : ℝ) ∩ {ξ | M1 ξ s * S1 ξ s ≤ 0} = Iic (0 : ℝ) ∩ Ks s from by ext ξ; simp [Ks],
    ← setIntegral_indicator (hKs_closed s hs).measurableSet]
  exact setIntegral_congr_fun measurableSet_Iic fun ξ hξ ↦ by
    by_cases hle : M1 ξ s * S1 ξ s ≤ 0 <;> simp [Ks, gInd, hle, mem_Iic.mp hξ]

private lemma l1PerturbEnergy_contraction_core {D f : ℝ → ℝ} {a b κ lam γ v Λ : ℝ}
    {M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ)
    (hS0cont : Continuous S0) (hM0cont : Continuous M0)
    (hbg : ∀ ξ < 0, M0 ξ ∈ Ioo (0 : ℝ) 1 ∧ S0 ξ ∈ Ioo (0 : ℝ) 1 ∧ DifferentiableAt ℝ M0 ξ)
    (hsol : IsLinearizedModeSol D f lam γ v Λ M0 S0 M1 S1) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (ht : t₁ < t₂) :
    l1PerturbEnergy γ M1 S1 t₂ +
        (lam + Λ ^ 2) * ∫ s in t₁..t₂, ∫ ξ in Iic (0 : ℝ), |M1 ξ s| ≤
      l1PerturbEnergy γ M1 S1 t₁ + ∫ s in t₁..t₂,
        ∫ ξ in (Iic (0 : ℝ) ∩ {ξ | M1 ξ s * S1 ξ s ≤ 0}),
          (2 * f (S0 ξ) * |M1 ξ s| - deriv f (S0 ξ) * M0 ξ * |S1 ξ s|) := by
  have hsol_orig := hsol; rw [isLinearizedModeSol_def] at hsol
  rcases hsol with ⟨hM1cont, hS1cont, hdiff, hdMt_cont, hdMx_cont, hdSt_cont, hdSx_cont,
    hd2F_cont, hpde, hbc, hflux_lim, henv⟩
  obtain ⟨hf_bounds, hf1le, C_f, hCf_nn, hCf⟩ :=
    source_bounds_of_bg hf (fun ξ hξ ↦ (hbg ξ hξ).2.1)
  have hM0diff ξ (hξ : ξ < 0) :=
    diff_comp_M0_of_bg hD (fun x hx ↦ ⟨(hbg x hx).1, (hbg x hx).2.2⟩) hξ
  let T := t₂ + 1; obtain ⟨env, henv_int, henv_state, henv_deriv⟩ := henv T (by linarith)
  have hIoo_sub : Ioo t₁ t₂ ⊆ Ioo (0 : ℝ) T := fun _ ⟨h1, h2⟩ ↦ ⟨ht₁.trans_lt h1, by linarith⟩
  have hIcc_sub : Icc t₁ t₂ ⊆ Icc (0 : ℝ) T := fun _ ⟨h1, h2⟩ ↦ ⟨ht₁.trans h1, by linarith⟩
  have hM1o := continuousOn_swap_Ioo hM1cont t₂ ht₁
  have hS1o := continuousOn_swap_Ioo hS1cont t₂ ht₁
  have h_ae_Iic : ∀ᵐ ξ ∂(volume.restrict (Iic (0 : ℝ))), ξ < 0 :=
    restrict_Iio_eq_Iic ▸ ae_restrict_mem measurableSet_Iio
  have hfS0_cont : ContinuousOn (fun ξ ↦ f (S0 ξ)) (Iio 0) :=
    ((sourceBaseAssump_iff.mp (sourceAssump_iff.mp hf).1).2.2.2.2.1.continuousOn).comp
      hS0cont.continuousOn fun ξ hξ ↦ Ioo_subset_Icc_self (hbg ξ hξ).2.1
  have h_src_bd τ (hτ : τ ∈ Icc (0 : ℝ) T) ξ (hξ : ξ < 0) :=
    srcTerm_bd hCf_nn hf1le hf_bounds hCf (fun x hx ↦ (hbg x hx).1) henv_state hτ hξ
  let regSubSrc ε ξ τ := (regSgn ε (M1 ξ τ) - regSgn ε (S1 ξ τ)) * srcTerm f M0 S0 M1 S1 ξ τ
  let limSubSrc ξ τ := (Real.sign (M1 ξ τ) - Real.sign (S1 ξ τ)) * srcTerm f M0 S0 M1 S1 ξ τ
  have h_um_meas {ε} (hε : 0 < ε) := umTerm_meas_prod (D := D) (M0 := M0) hε ht₁ hM1o hdMx_cont
  have h_um_bd {ε} (hε : 0 < ε) τ (hτ : τ ∈ Ioo t₁ t₂) ξ (hξ : ξ < 0) :=
    umTerm_bd hε (henv_deriv ξ hξ τ (hIoo_sub hτ)).2.2.2.2.2
  have h_m1_meas {ε} (hε : 0 < ε) := aestronglyMeasurable_prod_of_continuousOn (t₂ := t₂) ht₁
    (((continuous_regSgn hε).comp_continuousOn (continuousOn_Iio_Ioi hM1cont)).mul
      (continuousOn_Iio_Ioi hM1cont))
  have h_m1_bd {ε} (hε : 0 < ε) τ (hτ : τ ∈ Ioo t₁ t₂) ξ (hξ : ξ < 0) :
      |regSgn ε (M1 ξ τ) * M1 ξ τ| ≤ 1 * env ξ := by
    rw [abs_mul, one_mul]; simpa using mul_le_mul (abs_regSgn_le_one hε _)
      (henv_state ξ hξ.le τ (hIcc_sub (Ioo_subset_Icc_self hτ))).1 (abs_nonneg _) zero_le_one
  have h_src_meas_prod {ε} (hε : 0 < ε) : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ regSubSrc ε p.2 p.1) (volume.restrict (Ioo t₁ t₂ ×ˢ Iio 0)) :=
    regSgn_sub_src_meas_prod hε hfS0_cont hS0cont hM0cont hM1o hS1o
  have h_src_meas_x {ε} (hε : 0 < ε) τ (hτ : τ ∈ Ioo t₁ t₂) :
      AEStronglyMeasurable (fun ξ ↦ regSubSrc ε ξ τ) (volume.restrict (Iio 0)) :=
    regSgn_sub_src_meas_x hε hfS0_cont hS0cont hM0cont
      (continuousOn_slice hM1cont (Ioo_subset_Icc_self (hIoo_sub hτ)).1)
      (continuousOn_slice hS1cont (Ioo_subset_Icc_self (hIoo_sub hτ)).1)
  have h_src_le {ε} (hε : 0 < ε) τ (hτ : τ ∈ Ioo t₁ t₂) ξ (hξ : ξ < 0) :
      |regSubSrc ε ξ τ| ≤ 2 * (1 + C_f) * env ξ := sub_mul_src_bd (abs_regSgn_le_one hε _)
    (abs_regSgn_le_one hε _) (h_src_bd τ (Ioo_subset_Icc_self (hIoo_sub hτ)) ξ hξ)
  have h_eps {ε : ℝ} (hε : 0 < ε) :
      (∫ ξ in Iic (0 : ℝ), (regU ε (M1 ξ t₂) + γ⁻¹ * regU ε (S1 ξ t₂))) -
        (∫ ξ in Iic (0 : ℝ), (regU ε (M1 ξ t₁) + γ⁻¹ * regU ε (S1 ξ t₁))) ≤
        (∫ τ in t₁..t₂, ∫ ξ in Iic (0 : ℝ), umTerm D M0 M1 ε ξ τ) -
          (lam + Λ ^ 2) * (∫ τ in t₁..t₂, ∫ ξ in Iic (0 : ℝ), regSgn ε (M1 ξ τ) * M1 ξ τ) +
          ∫ τ in t₁..t₂, ∫ ξ in Iic (0 : ℝ), regSubSrc ε ξ τ := by
    let F τ ξ := regU ε (M1 ξ τ) + γ⁻¹ * regU ε (S1 ξ τ)
    let F' τ ξ := regSgn ε (M1 ξ τ) * deriv (fun s ↦ M1 ξ s) τ +
      γ⁻¹ * (regSgn ε (S1 ξ τ) * deriv (fun s ↦ S1 ξ s) τ)
    let E τ := ∫ ξ in Iic (0 : ℝ), F τ ξ; let E' τ := ∫ ξ in Iic (0 : ℝ), F' τ ξ
    let sl (G : ℝ → ℝ → ℝ) (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Iic 0 ×ˢ Ici 0))
        (ξ : ℝ) (hξ : ξ ≤ 0) : ContinuousOn (fun τ ↦ G ξ τ) (Icc t₁ t₂) :=
      hG.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hτ ↦ ⟨hξ, ht₁.trans hτ.1⟩
    have hE_cont : ContinuousOn E (Icc t₁ t₂) := continuousOn_of_dominated
      (bound := fun ξ ↦ (1 + γ⁻¹) * env ξ)
      (fun τ hτ ↦ regU_energy_meas hε (hIcc_sub hτ).1 hM1cont hS1cont)
      (fun τ hτ ↦ regU_energy_bd hγ hε (hIcc_sub hτ) henv_state) (henv_int.const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Iic fun ξ hξ ↦
        ((continuous_regU hε).comp_continuousOn (sl M1 hM1cont ξ hξ)).add
          (continuousOn_const.mul ((continuous_regU hε).comp_continuousOn (sl S1 hS1cont ξ hξ))))
    have h_deriv_bd ξ (hξ : ξ < 0) τ (hτ : τ ∈ Ioo (0 : ℝ) T) : |F' τ ξ| ≤ (1 + γ⁻¹) * env ξ := by
      have hd := henv_deriv ξ hξ τ hτ
      have hb u d (hd' : |d| ≤ env ξ) : |regSgn ε u * d| ≤ env ξ := by
        rw [abs_mul]
        simpa using mul_le_mul (abs_regSgn_le_one hε u) hd' (abs_nonneg _) zero_le_one
      have hadd := abs_add_le (regSgn ε (M1 ξ τ) * deriv (fun s ↦ M1 ξ s) τ)
        (γ⁻¹ * (regSgn ε (S1 ξ τ) * deriv (fun s ↦ S1 ξ s) τ))
      rw [abs_mul (γ⁻¹), abs_of_pos (inv_pos.mpr hγ)] at hadd
      linarith [hb (M1 ξ τ) _ hd.1,
        mul_le_mul_of_nonneg_left (hb (S1 ξ τ) _ hd.2.2.1) (inv_pos.mpr hγ).le]
    have hE_deriv : ∀ τ ∈ Ioo t₁ t₂, HasDerivAt E (E' τ) τ := fun τ₀ hτ₀ ↦ by
      have hτ₀T := hIoo_sub hτ₀; have hτ₀cc := Ioo_subset_Icc_self hτ₀T
      let cTerm (G : ℝ → ℝ → ℝ) (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Iic 0 ×ˢ Ici 0))
          {dG : ℝ × ℝ → ℝ} (hdG : ContinuousOn dG (Iio 0 ×ˢ Ioi 0)) :=
        ((continuous_regSgn hε).comp_continuousOn ((continuousOn_slice hG hτ₀cc.1).mono
          Iio_subset_Iic_self)).mul (continuousOn_slice_Iio hdG hτ₀T.1)
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo 0 T)
        (μ := volume.restrict (Iic (0 : ℝ))) (F := F) (F' := F')
        (bound := fun ξ ↦ (1 + γ⁻¹) * env ξ) (isOpen_Ioo.mem_nhds hτ₀T)
        (by filter_upwards [isOpen_Ioo.mem_nhds hτ₀T] with τ hτ
            exact regU_energy_meas hε (Ioo_subset_Icc_self hτ).1 hM1cont hS1cont)
        ((henv_int.const_mul _).mono' (regU_energy_meas hε hτ₀cc.1 hM1cont hS1cont)
          (regU_energy_bd hγ hε hτ₀cc henv_state))
        (restrict_Iio_eq_Iic ▸ ((cTerm M1 hM1cont hdMt_cont).add
          (continuousOn_const.mul (cTerm S1 hS1cont hdSt_cont))).aestronglyMeasurable
          measurableSet_Iio)
        (by filter_upwards [h_ae_Iic] with ξ hξ τ hτ; exact h_deriv_bd ξ hξ τ hτ)
        (henv_int.const_mul _)
        (by filter_upwards [h_ae_Iic] with ξ hξ τ hτ; have hd := hdiff ξ hξ τ hτ.1
            exact ((hasDerivAt_regU hε (M1 ξ τ)).comp τ hd.1.hasDerivAt).add
              (((hasDerivAt_regU hε (S1 ξ τ)).comp τ hd.2.2.1.hasDerivAt).const_mul γ⁻¹))).2
    have hE'_int : IntervalIntegrable E' volume t₁ t₂ :=
      intervalIntegrable_Iic_bound ht henv_int (C := 1 + γ⁻¹)
        (aestronglyMeasurable_prod_of_continuousOn ht₁
          ((((continuous_regSgn hε).comp_continuousOn (continuousOn_Iio_Ioi hM1cont)).mul
            hdMt_cont).add (continuousOn_const.mul (((continuous_regSgn hε).comp_continuousOn
              (continuousOn_Iio_Ioi hS1cont)).mul hdSt_cont))))
        fun τ hτ ξ hξ ↦ h_deriv_bd ξ hξ τ (hIoo_sub hτ)
    have hFTC : E t₂ - E t₁ = ∫ τ in t₁..t₂, E' τ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hE_cont hE_deriv hE'_int).symm
    let T₁ τ := ∫ ξ in Iic (0 : ℝ), umTerm D M0 M1 ε ξ τ
    let T₂ τ := ∫ ξ in Iic (0 : ℝ), regSgn ε (M1 ξ τ) * M1 ξ τ
    let T₃ τ := ∫ ξ in Iic (0 : ℝ), regSubSrc ε ξ τ
    have hE'_le : ∀ τ ∈ Ioo t₁ t₂, E' τ ≤ T₁ τ - (lam + Λ ^ 2) * T₂ τ + T₃ τ := fun τ hτ ↦ by
      have hτT := hIoo_sub hτ; have hτpos := hτT.1; have hτcc := Ioo_subset_Icc_self hτT
      have hM1x := continuousOn_slice hM1cont hτcc.1
      have hS1x := continuousOn_slice hS1cont hτcc.1
      have hdMx : ContinuousOn (fun ξ ↦ deriv (fun x ↦ M1 x τ) ξ) (Iio 0) :=
        continuousOn_slice_Iio hdMx_cont hτpos
      have hdSx : ContinuousOn (fun ξ ↦ deriv (fun x ↦ S1 x τ) ξ) (Iio 0) :=
        continuousOn_slice_Iio hdSx_cont hτpos
      have hd2Fx : ContinuousOn
          (fun ξ ↦ deriv (fun x ↦ deriv (fun y ↦ D (M0 y) * M1 y τ) x) ξ) (Iio 0) :=
        continuousOn_slice_Iio hd2F_cont hτpos
      let hd ξ hξ := hdiff ξ hξ τ hτpos; let he ξ hξ := henv_deriv ξ hξ τ hτT
      let hb := hbc τ hτpos.le
      have h_tr_M := integral_regSgn_mul_deriv_eq_zero hε henv_int hM1x hdMx
        (fun ξ hξ ↦ (hd ξ hξ).2.1.hasDerivAt) (fun ξ hξ ↦ (he ξ hξ).2.1) hb.1 hb.2.2.1
      have h_tr_S := integral_regSgn_mul_deriv_eq_zero hε henv_int hS1x hdSx
        (fun ξ hξ ↦ (hd ξ hξ).2.2.2.1.hasDerivAt) (fun ξ hξ ↦ (he ξ hξ).2.2.2.1) hb.2.1 hb.2.2.2
      obtain ⟨l₀, hl₀⟩ := (hflux_lim τ hτpos).2
      have h_ibp := ibp_diffusion_ineq hε henv_int hM0diff hM1x (fun ξ hξ ↦ (hd ξ hξ).2.1) hdMx
        (fun ξ hξ ↦ (he ξ hξ).2.1) (fun ξ hξ ↦ (hd ξ hξ).2.2.2.2.2) hd2Fx
        (fun ξ hξ ↦ (he ξ hξ).2.2.2.2.1) (fun ξ hξ ↦ (he ξ hξ).2.2.2.2.2)
        hb.1 hb.2.2.1 (hflux_lim τ hτpos).1 hl₀
      let a₁ ξ := v * (regSgn ε (M1 ξ τ) * deriv (fun x ↦ M1 x τ) ξ)
      let a₂ ξ := (v * γ⁻¹) * (regSgn ε (S1 ξ τ) * deriv (fun x ↦ S1 x τ) ξ)
      let a₃ ξ := regSgn ε (M1 ξ τ) * deriv (fun x ↦ deriv (fun y ↦ D (M0 y) * M1 y τ) x) ξ
      let a₄ ξ := (lam + Λ ^ 2) * (regSgn ε (M1 ξ τ) * M1 ξ τ)
      have hi1 := (integrableOn_Iic_regSgn_mul hε henv_int hM1x hdMx
        fun ξ hξ ↦ (he ξ hξ).2.1).const_mul v
      have hi2 := (integrableOn_Iic_regSgn_mul hε henv_int hS1x hdSx
        fun ξ hξ ↦ (he ξ hξ).2.2.2.1).const_mul (v * γ⁻¹)
      have h_int_d2F := integrableOn_Iic_regSgn_mul hε henv_int hM1x hd2Fx
        fun ξ hξ ↦ (he ξ hξ).2.2.2.2.1
      have hi4 := (integrableOn_Iic_regSgn_mul hε henv_int hM1x (hM1x.mono Iio_subset_Iic_self)
        fun ξ hξ ↦ (henv_state ξ hξ.le τ hτcc).1).const_mul (lam + Λ ^ 2)
      have h_int_src : IntegrableOn (fun ξ ↦ regSubSrc ε ξ τ) (Iic 0) :=
        integrableOn_Iic_iff_Iio.mpr <| ((henv_int.mono_set Iio_subset_Iic_self).const_mul
          (2 * (1 + C_f))).mono' (h_src_meas_x hε τ hτ) (ae_restrict_of_forall_mem
            measurableSet_Iio fun ξ hξ ↦ by rw [Real.norm_eq_abs]; exact h_src_le hε τ hτ ξ hξ)
      have h_ae_sum : (fun ξ ↦ F' τ ξ) =ᵐ[volume.restrict (Iic (0 : ℝ))]
          (fun ξ ↦ a₁ ξ + a₂ ξ + a₃ ξ - a₄ ξ + regSubSrc ε ξ τ) := by
        filter_upwards [h_ae_Iic] with ξ hξ; have hp := hpde ξ hξ τ hτpos
        simp only [F', a₁, a₂, a₃, a₄, srcTerm, regSubSrc, show deriv (fun s ↦ M1 ξ s) τ = _ from
          eq_add_of_sub_eq hp.1, show deriv (fun s ↦ S1 ξ s) τ = _ from eq_add_of_sub_eq hp.2]
        field_simp [hγ.ne']; ring
      have hE'_eq : E' τ = (∫ ξ in Iic (0 : ℝ), a₃ ξ) - (lam + Λ ^ 2) * T₂ τ + T₃ τ := by
        have ha12 : IntegrableOn (fun ξ ↦ a₁ ξ + a₂ ξ) (Iic 0) := hi1.add hi2
        have ha123 : IntegrableOn (fun ξ ↦ a₁ ξ + a₂ ξ + a₃ ξ) (Iic 0) := ha12.add h_int_d2F
        have ha1234 : IntegrableOn (fun ξ ↦ a₁ ξ + a₂ ξ + a₃ ξ - a₄ ξ) (Iic 0) := ha123.sub hi4
        change ∫ ξ in Iic (0 : ℝ), F' τ ξ = _
        rw [integral_congr_ae h_ae_sum, integral_add ha1234 h_int_src, integral_sub ha123 hi4,
          integral_add ha12 h_int_d2F, integral_add hi1 hi2]
        simp only [integral_const_mul, h_tr_M, h_tr_S, mul_zero, zero_add]; rfl
      rw [hE'_eq]; linarith [h_ibp]
    have hT₁_int := intervalIntegrable_Iic_bound ht henv_int (C := 1) (h_um_meas hε) (h_um_bd hε)
    have hT₂_int := intervalIntegrable_Iic_bound ht henv_int (C := 1) (h_m1_meas hε) (h_m1_bd hε)
    have hT₃_int := intervalIntegrable_Iic_bound ht henv_int (C := 2 * (1 + C_f))
      (h_src_meas_prod hε) (h_src_le hε)
    have hmono := intervalIntegral.integral_mono_ae_restrict ht.le hE'_int
      ((hT₁_int.sub (hT₂_int.const_mul (lam + Λ ^ 2))).add hT₃_int)
      (restrict_Ioo_eq_Icc t₁ t₂ ▸ ae_restrict_of_forall_mem measurableSet_Ioo hE'_le)
    rw [intervalIntegral.integral_add (hT₁_int.sub (hT₂_int.const_mul (lam + Λ ^ 2))) hT₃_int,
      intervalIntegral.integral_sub hT₁_int (hT₂_int.const_mul (lam + Λ ^ 2)),
      intervalIntegral.integral_const_mul] at hmono
    dsimp only [E, F] at hFTC; linarith [hFTC]
  let ε (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  have hε_pos (k : ℕ) : 0 < ε k := inv_pos.mpr (by positivity)
  have hLHS_lim {t} (ht' : t ∈ Icc (0 : ℝ) T) :
      Tendsto (fun k ↦ ∫ ξ in Iic (0 : ℝ), (regU (ε k) (M1 ξ t) + γ⁻¹ * regU (ε k) (S1 ξ t)))
        atTop (𝓝 (l1PerturbEnergy γ M1 S1 t)) :=
    l1PerturbEnergy_apply γ M1 S1 t ▸ tendsto_integral_of_dominated_convergence
      (fun ξ ↦ (1 + γ⁻¹) * env ξ) (fun k ↦ regU_energy_meas (hε_pos k) ht'.1 hM1cont hS1cont)
      (henv_int.const_mul _) (fun k ↦ regU_energy_bd hγ (hε_pos k) ht' henv_state)
      (ae_restrict_of_forall_mem measurableSet_Iic fun ξ _ ↦
        (tendsto_regU (M1 ξ t)).add (tendsto_const_nhds.mul (tendsto_regU (S1 ξ t))))
  have hT₁_lim : Tendsto (fun k ↦ ∫ τ in t₁..t₂, ∫ ξ in Iic (0 : ℝ), umTerm D M0 M1 (ε k) ξ τ)
      atTop (𝓝 0) := by
    simpa using tendsto_intervalIntegral_Iic_of_dominated ht henv_int (C := 1)
      (G := fun k ξ τ ↦ umTerm D M0 M1 (ε k) ξ τ) (G₀ := fun _ _ ↦ 0)
      (fun k τ hτ ↦ umTerm_meas_x (hε_pos k) (hIoo_sub hτ).1
        (continuousOn_slice hM1cont (Ioo_subset_Icc_self (hIoo_sub hτ)).1) hdMx_cont)
      (fun k ↦ h_um_bd (hε_pos k)) (fun k ↦ h_um_meas (hε_pos k)) fun τ _ ξ _ ↦ by
        simpa [umTerm, mul_assoc] using ((tendsto_mul_regSgnDeriv (M1 ξ τ)).mul_const
          (deriv (fun x ↦ D (M0 x)) ξ * deriv (fun x ↦ M1 x τ) ξ)).abs
  have hT₂_lim :
      Tendsto (fun k ↦ ∫ τ in t₁..t₂, ∫ ξ in Iic (0 : ℝ), regSgn (ε k) (M1 ξ τ) * M1 ξ τ)
        atTop (𝓝 (∫ τ in t₁..t₂, ∫ ξ in Iic (0 : ℝ), |M1 ξ τ|)) :=
    tendsto_intervalIntegral_Iic_of_dominated ht henv_int (C := 1)
      (G := fun k ξ τ ↦ regSgn (ε k) (M1 ξ τ) * M1 ξ τ) (G₀ := fun ξ τ ↦ |M1 ξ τ|)
      (fun k τ hτ ↦ let s := continuousOn_slice hM1cont (Ioo_subset_Icc_self (hIoo_sub hτ)).1
        (((continuous_regSgn (hε_pos k)).comp_continuousOn s).mul s).aestronglyMeasurable
          measurableSet_Iic) (fun k ↦ h_m1_bd (hε_pos k)) (fun k ↦ h_m1_meas (hε_pos k))
      fun τ _ ξ _ ↦ by
        simpa [real_sign_mul_self] using (tendsto_regSgn (M1 ξ τ)).mul_const (M1 ξ τ)
  have h_lim_pt τ ξ : Tendsto (fun k ↦ regSubSrc (ε k) ξ τ) atTop (𝓝 (limSubSrc ξ τ)) :=
    ((tendsto_regSgn (M1 ξ τ)).sub (tendsto_regSgn (S1 ξ τ))).mul tendsto_const_nhds
  have hT₃_lim : Tendsto (fun k ↦ ∫ τ in t₁..t₂, ∫ ξ in Iic (0 : ℝ), regSubSrc (ε k) ξ τ)
      atTop (𝓝 (∫ τ in t₁..t₂, ∫ ξ in Iic (0 : ℝ), limSubSrc ξ τ)) :=
    tendsto_intervalIntegral_Iic_of_dominated ht henv_int (C := 2 * (1 + C_f))
      (G := fun k ξ τ ↦ regSubSrc (ε k) ξ τ) (G₀ := limSubSrc)
      (fun k τ hτ ↦ restrict_Iio_eq_Iic ▸ h_src_meas_x (hε_pos k) τ hτ)
      (fun k ↦ h_src_le (hε_pos k)) (fun k ↦ h_src_meas_prod (hε_pos k))
      fun τ _ ξ _ ↦ h_lim_pt τ ξ
  have hlim_ineq := le_of_tendsto_of_tendsto'
    ((hLHS_lim (hIcc_sub ⟨ht.le, le_rfl⟩)).sub (hLHS_lim (hIcc_sub ⟨le_rfl, ht.le⟩)))
    ((hT₁_lim.sub (tendsto_const_nhds.mul hT₂_lim)).add hT₃_lim) fun k ↦ h_eps (hε_pos k)
  rw [zero_sub] at hlim_ineq
  obtain ⟨hint_R, hint_R_slice, h_eq_ind⟩ := g_ind_integrable_and_eq hf hS0cont hM0cont
    (fun ξ hξ ↦ ⟨(hbg ξ hξ).1, (hbg ξ hξ).2.1⟩) hsol_orig ht₁ ht
  have h_lim_bd τ (hτ : τ ∈ Icc (0 : ℝ) T) ξ (hξ : ξ < 0) := sub_mul_src_bd
    (abs_real_sign_le_one (M1 ξ τ)) (abs_real_sign_le_one (S1 ξ τ)) (h_src_bd τ hτ ξ hξ)
  have hint_L : IntervalIntegrable (fun τ ↦ ∫ ξ in Iic (0 : ℝ), limSubSrc ξ τ) volume t₁ t₂ :=
    intervalIntegrable_Iic_bound ht henv_int (C := 2 * (1 + C_f))
      (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ h_src_meas_prod (hε_pos k))
        (Eventually.of_forall fun p ↦ h_lim_pt p.1 p.2))
      (fun τ hτ ξ hξ ↦ h_lim_bd τ (hIcc_sub (Ioo_subset_Icc_self hτ)) ξ hξ)
  have hmono2 : ∫ τ in t₁..t₂, ∫ ξ in Iic (0 : ℝ), limSubSrc ξ τ ≤
      ∫ τ in t₁..t₂, ∫ ξ in Iic (0 : ℝ), gInd f M0 S0 M1 S1 ξ τ := by
    refine intervalIntegral.integral_mono_ae_restrict ht.le hint_L hint_R
      (restrict_Ioo_eq_Icc t₁ t₂ ▸ ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ ?_)
    have hint_Lτ : IntegrableOn (fun ξ ↦ limSubSrc ξ τ) (Iic 0) :=
      integrableOn_Iic_iff_Iio.mpr <| ((henv_int.mono_set Iio_subset_Iic_self).const_mul
        (2 * (1 + C_f))).mono' (aestronglyMeasurable_of_tendsto_ae atTop
          (fun k ↦ h_src_meas_x (hε_pos k) τ hτ) (Eventually.of_forall (h_lim_pt τ)))
        (ae_restrict_of_forall_mem measurableSet_Iio fun ξ hξ ↦ by
          rw [Real.norm_eq_abs]; exact h_lim_bd τ (hIcc_sub (Ioo_subset_Icc_self hτ)) ξ hξ)
    exact integral_mono_ae hint_Lτ (hint_R_slice τ hτ)
      (restrict_Iio_eq_Iic ▸ ae_restrict_of_forall_mem measurableSet_Iio fun ξ hξ ↦ by
        simpa [limSubSrc, gInd, srcTerm, mul_assoc] using sign_sub_mul_le (m := M1 ξ τ)
          (s := S1 ξ τ) (hf_bounds ξ hξ).1 (mul_nonneg (hf_bounds ξ hξ).2.2 (hbg ξ hξ).1.1.le))
  linarith

private lemma abs_M1_continuousOn_time {D f : ℝ → ℝ} {lam γ v Λ : ℝ}
    {M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ}
    (hsol : IsLinearizedModeSol D f lam γ v Λ M0 S0 M1 S1) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (ht : t₁ ≤ t₂) : ContinuousOn (fun t ↦ ∫ ξ in Iic (0 : ℝ), |M1 ξ t|) (Icc t₁ t₂) := by
  rw [isLinearizedModeSol_def] at hsol
  rcases hsol with ⟨hM1cont, -, -, -, -, -, -, -, -, -, -, henv⟩
  obtain ⟨env, henv_int, henv_state, _⟩ := henv (t₂ + 1) (by linarith)
  refine continuousOn_of_dominated (bound := env) (fun t ht' ↦ (continuous_abs.comp_continuousOn
      (continuousOn_slice hM1cont (ht₁.trans ht'.1))).aestronglyMeasurable measurableSet_Iic)
    (fun t ht' ↦ ae_restrict_of_forall_mem measurableSet_Iic fun ξ hξ ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact (henv_state ξ hξ t ⟨ht₁.trans ht'.1, ht'.2.trans (by linarith)⟩).1) henv_int
    (ae_restrict_of_forall_mem measurableSet_Iic fun ξ hξ ↦ continuous_abs.comp_continuousOn
      (hM1cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t (ht' : _ ∈ Icc t₁ t₂) ↦ ⟨hξ, ht₁.trans ht'.1⟩))

private lemma abs_M1_integrableOn_Iic {D f : ℝ → ℝ} {lam γ v Λ : ℝ}
    {M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ}
    (hsol : IsLinearizedModeSol D f lam γ v Λ M0 S0 M1 S1) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun ξ ↦ |M1 ξ t|) (Iic (0 : ℝ)) := by
  rw [isLinearizedModeSol_def] at hsol
  rcases hsol with ⟨hM1cont, -, -, -, -, -, -, -, -, -, -, henv⟩
  obtain ⟨env, henv_int, henv_state, _⟩ := henv (t + 1) (by linarith)
  exact henv_int.mono' ((continuous_abs.comp_continuousOn
    (continuousOn_slice hM1cont ht)).aestronglyMeasurable measurableSet_Iic)
    (ae_restrict_of_forall_mem measurableSet_Iic fun ξ hξ ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact (henv_state ξ hξ t ⟨ht, by linarith⟩).1)

private lemma contraction_rhs_decay_bound {D f : ℝ → ℝ} {κ lam γ v Λ : ℝ}
    {M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ}
    (hf : SourceAssump f κ lam) (hS0cont : Continuous S0) (hM0cont : Continuous M0)
    (hbg : ∀ ξ < 0, M0 ξ ∈ Ioo (0 : ℝ) 1 ∧ S0 ξ ∈ Ioo (0 : ℝ) 1)
    (hsol : IsLinearizedModeSol D f lam γ v Λ M0 S0 M1 S1)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) :
    ∫ s in t₁..t₂, ∫ ξ in (Iic (0 : ℝ) ∩ {ξ | M1 ξ s * S1 ξ s ≤ 0}),
        (2 * f (S0 ξ) * |M1 ξ s| - deriv f (S0 ξ) * M0 ξ * |S1 ξ s|) ≤
      (2 * f 1) * ∫ s in t₁..t₂, ∫ ξ in Iic (0 : ℝ), |M1 ξ s| := by
  obtain ⟨hint_ind, hint_s, h_eq_int⟩ :=
    g_ind_integrable_and_eq hf hS0cont hM0cont hbg hsol ht₁ ht
  obtain ⟨hf_bounds, _, _, _, _⟩ := source_bounds_of_bg hf (fun ξ hξ ↦ (hbg ξ hξ).2)
  have hint_M1 : IntervalIntegrable (fun s ↦ (2 * f 1) * ∫ ξ in Iic (0 : ℝ), |M1 ξ s|)
      volume t₁ t₂ :=
    ((abs_M1_continuousOn_time hsol ht₁ ht.le).intervalIntegrable_of_Icc ht.le).const_mul _
  rw [← h_eq_int, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_ae_restrict ht.le hint_ind hint_M1
    (restrict_Ioo_eq_Icc t₁ t₂ ▸ ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
  dsimp only; rw [← integral_const_mul]
  refine integral_mono_ae (hint_s s hs)
    ((abs_M1_integrableOn_Iic hsol (ht₁.trans hs.1.le)).const_mul (2 * f 1))
    (restrict_Iio_eq_Iic ▸ ae_restrict_of_forall_mem measurableSet_Iio fun ξ hξ ↦ ?_)
  by_cases hle : M1 ξ s * S1 ξ s ≤ 0
  · simp only [gInd, hle, ↓reduceIte]
    exact sub_le_self _ (mul_nonneg (mul_nonneg (hf_bounds ξ hξ).2.2 (hbg ξ hξ).1.1.le)
      (abs_nonneg _)) |>.trans' (sub_le_sub_right (by gcongr; exact (hf_bounds ξ hξ).2.1) _)
  · have h1 :=
      ((sourceBaseAssump_iff.mp (sourceAssump_iff.mp hf).1).2.2.1 1 ⟨zero_le_one, le_rfl⟩).1
    simp only [gInd, hle, ↓reduceIte]; positivity

/-! ## 4. Main Stability Theorem and Transverse-Width Remark -/

private lemma exists_pos_vol_Ioo {g : ℝ → ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hs_nhds : s ∈ 𝓝 x₀) (hg_cont : ContinuousAt g x₀) (hpos : 0 < g x₀) :
    ∃ a b : ℝ, 0 < volume (Ioo a b) ∧ Ioo a b ⊆ Function.support g ∩ s := by
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (Filter.inter_mem (hg_cont.preimage_mem_nhds (Ioi_mem_nhds hpos)) hs_nhds)
  exact ⟨a, b, by rw [Real.volume_Ioo]; simp [hab.1.trans hab.2],
    fun _ h ↦ ⟨(hsub h).1.ne', (hsub h).2⟩⟩

private lemma pos_setIntegral_Iic_of_pos {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Iio 0))
    (hg_nn : ∀ ξ < 0, 0 ≤ g ξ) (hg_int : IntegrableOn g (Iic 0)) {ξ₀ : ℝ} (hξ₀ : ξ₀ < 0)
    (hpos : 0 < g ξ₀) : 0 < ∫ ξ in Iic (0 : ℝ), g ξ := by
  obtain ⟨_, _, hvol, hsub⟩ := exists_pos_vol_Ioo (isOpen_Iio.mem_nhds hξ₀)
    (hg_cont.continuousAt (isOpen_Iio.mem_nhds hξ₀)) hpos
  rw [IntegrableOn, ← restrict_Iio_eq_Iic] at hg_int; rw [← restrict_Iio_eq_Iic]
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Iio hg_nn) hg_int).mpr
    (hvol.trans_le (measure_mono hsub))

private lemma pos_intervalIntegral_of_pos {g : ℝ → ℝ} {t₁ t₂ s₀ : ℝ} (ht : t₁ < t₂)
    (hs₀ : s₀ ∈ Ioo t₁ t₂) (hg_cont : ContinuousOn g (Icc t₁ t₂)) (hg_nn : ∀ s, 0 ≤ g s)
    (hpos : 0 < g s₀) : 0 < ∫ s in t₁..t₂, g s := by
  obtain ⟨_, _, hvol, hsub⟩ := exists_pos_vol_Ioo (isOpen_Ioo.mem_nhds hs₀)
    (hg_cont.continuousAt (Icc_mem_nhds hs₀.1 hs₀.2)) hpos
  exact (intervalIntegral.integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hg_nn)
    (hg_cont.intervalIntegrable_of_Icc ht.le)).mpr
    ⟨ht, hvol.trans_le (measure_mono fun _ h ↦ ⟨(hsub h).1, Ioo_subset_Ioc_self (hsub h).2⟩)⟩

/-- The $L^1$-contraction inequality `(4.11)` on `[t₁, t₂]` (`0 ≤ t₁ ≤ t₂`) for a travelling-wave
background `(M0, S0)` solving `(2.11)`--`(2.12)` and linearized mode perturbation `(M1, S1)`. -/
theorem l1PerturbEnergy_contraction_on {D f : ℝ → ℝ} {a b κ lam γ v sInf Λ : ℝ}
    {M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ) (hsInf : 0 ≤ sInf)
    (hTW : IsReducedTW D f lam γ v sInf M0 S0)
    (hsol : IsLinearizedModeSol D f lam γ v Λ M0 S0 M1 S1)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    l1PerturbEnergy γ M1 S1 t₂ +
        (lam + Λ ^ 2) * ∫ s in t₁..t₂, ∫ ξ in Iic (0 : ℝ), |M1 ξ s| ≤
      l1PerturbEnergy γ M1 S1 t₁ + ∫ s in t₁..t₂,
        ∫ ξ in (Iic (0 : ℝ) ∩ {ξ | M1 ξ s * S1 ξ s ≤ 0}),
          (2 * f (S0 ξ) * |M1 ξ s| - deriv f (S0 ξ) * M0 ξ * |S1 ξ s|) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · rw [isReducedTW_def] at hTW
    exact l1PerturbEnergy_contraction_core hD hf hγ hTW.2.2.2.2.1.continuous hTW.2.2.1
      (fun ξ hξ ↦ let h := hTW.2.2.2.2.2.1 ξ hξ
        ⟨h.1, ⟨lt_of_le_of_lt hsInf h.2.1.1, h.2.1.2⟩, h.2.2.differentiableAt⟩) hsol ht₁ hlt

/-- The $L^1$-contraction inequality `(4.11)`: for
any `t > 0`, the weighted $L^1$ energy plus longitudinal dissipation over `[0, t]` is bounded by
the initial weighted $L^1$ energy plus the opposite-sign reaction term. -/
theorem l1PerturbEnergy_contraction {D f : ℝ → ℝ} {a b κ lam γ v sInf Λ : ℝ}
    {M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ) (hsInf : 0 ≤ sInf)
    (hTW : IsReducedTW D f lam γ v sInf M0 S0)
    (hsol : IsLinearizedModeSol D f lam γ v Λ M0 S0 M1 S1)
    {t : ℝ} (ht : 0 < t) :
    l1PerturbEnergy γ M1 S1 t +
        (lam + Λ ^ 2) * ∫ s in (0 : ℝ)..t, ∫ ξ in Iic (0 : ℝ), |M1 ξ s| ≤
      l1PerturbEnergy γ M1 S1 0 + ∫ s in (0 : ℝ)..t,
        ∫ ξ in (Iic (0 : ℝ) ∩ {ξ | M1 ξ s * S1 ξ s ≤ 0}),
          (2 * f (S0 ξ) * |M1 ξ s| - deriv f (S0 ξ) * M0 ξ * |S1 ξ s|) :=
  l1PerturbEnergy_contraction_on hD hf hγ hsInf hTW hsol le_rfl ht.le

/-- Quantitative decay step for `(4.12)`: on any interval `[t₁, t₂]` (`0 ≤ t₁ ≤ t₂`),
`E(t₂) + (lam + Λ^2 - 2 * f 1) * ∫_{t₁}^{t₂} ∫_{-∞}^0 |M1| ≤ E(t₁)`. -/
theorem l1PerturbEnergy_decay_step {D f : ℝ → ℝ} {a b κ lam γ v sInf Λ : ℝ}
    {M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ) (hsInf : 0 ≤ sInf)
    (hTW : IsReducedTW D f lam γ v sInf M0 S0)
    (hsol : IsLinearizedModeSol D f lam γ v Λ M0 S0 M1 S1)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    l1PerturbEnergy γ M1 S1 t₂ +
        (lam + Λ ^ 2 - 2 * f 1) * ∫ s in t₁..t₂, ∫ ξ in Iic (0 : ℝ), |M1 ξ s| ≤
      l1PerturbEnergy γ M1 S1 t₁ := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · have hcon := l1PerturbEnergy_contraction_on hD hf hγ hsInf hTW hsol ht₁ ht
    rw [isReducedTW_def] at hTW
    linarith [contraction_rhs_decay_bound hf hTW.2.2.2.2.1.continuous hTW.2.2.1 (fun ξ hξ ↦
      let h := hTW.2.2.2.2.2.1 ξ hξ; ⟨h.1, ⟨lt_of_le_of_lt hsInf h.2.1.1, h.2.1.2⟩⟩) hsol ht₁ hlt]

/-- Uniform-in-time $L^1([0, t] \times \mathbb{R}^-)$ bound for `M1` when
`2 * f 1 - lam < Λ ^ 2`. -/
theorem l1PerturbEnergy_integral_bound {D f : ℝ → ℝ} {a b κ lam γ v sInf Λ : ℝ}
    {M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ) (hsInf : 0 ≤ sInf)
    (hTW : IsReducedTW D f lam γ v sInf M0 S0)
    (hsol : IsLinearizedModeSol D f lam γ v Λ M0 S0 M1 S1)
    (hΛ : 2 * f 1 - lam < Λ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, ∫ ξ in Iic (0 : ℝ), |M1 ξ s| ≤
      l1PerturbEnergy γ M1 S1 0 / (lam + Λ ^ 2 - 2 * f 1) := by
  have hstep := l1PerturbEnergy_decay_step hD hf hγ hsInf hTW hsol le_rfl ht
  have hEnn := l1PerturbEnergy_nonneg hγ M1 S1 t; rw [le_div_iff₀ (by linarith)]; linarith

/-- Global spacetime integrability
$\int_0^\infty \int_{-\infty}^0 |M_1(\xi, s)|\, d\xi\, ds < \infty$
under `2 * f 1 - lam < Λ ^ 2`. -/
theorem l1PerturbEnergy_integrableOn_Ici {D f : ℝ → ℝ} {a b κ lam γ v sInf Λ : ℝ}
    {M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ) (hsInf : 0 ≤ sInf)
    (hTW : IsReducedTW D f lam γ v sInf M0 S0)
    (hsol : IsLinearizedModeSol D f lam γ v Λ M0 S0 M1 S1)
    (hΛ : 2 * f 1 - lam < Λ ^ 2) :
    IntegrableOn (fun s ↦ ∫ ξ in Iic (0 : ℝ), |M1 ξ s|) (Ici (0 : ℝ)) := by
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
    (l1PerturbEnergy γ M1 S1 0 / (lam + Λ ^ 2 - 2 * f 1)) 0 (b := fun n : ℕ ↦ (n : ℝ))
    (fun n ↦ (abs_M1_continuousOn_time hsol le_rfl (Nat.cast_nonneg n)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self) tendsto_natCast_atTop_atTop (Eventually.of_forall fun n ↦ ?_)
  refine (intervalIntegral.integral_congr fun x _ ↦ ?_).le.trans
    (l1PerturbEnergy_integral_bound hD hf hγ hsInf hTW hsol hΛ (Nat.cast_nonneg n))
  rw [Real.norm_eq_abs,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ abs_nonneg _)]

/-- The weighted $L^1$ energy `l1PerturbEnergy γ M1 S1` is monotone non-increasing on `[0, ∞)`
whenever `2 * f 1 - lam < Λ ^ 2`. -/
theorem l1PerturbEnergy_antitoneOn {D f : ℝ → ℝ} {a b κ lam γ v sInf Λ : ℝ}
    {M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ) (hsInf : 0 ≤ sInf)
    (hTW : IsReducedTW D f lam γ v sInf M0 S0)
    (hsol : IsLinearizedModeSol D f lam γ v Λ M0 S0 M1 S1)
    (hΛ : 2 * f 1 - lam < Λ ^ 2) :
    AntitoneOn (l1PerturbEnergy γ M1 S1) (Ici 0) := fun _ ht₁ _ _ ht ↦ by
  have hstep := l1PerturbEnergy_decay_step hD hf hγ hsInf hTW hsol ht₁ ht
  have hint_nn : 0 ≤ ∫ s in _.._, ∫ ξ in Iic (0 : ℝ), |M1 ξ s| := intervalIntegral.integral_nonneg
    ht fun _ _ ↦ setIntegral_nonneg measurableSet_Iic fun _ _ ↦ abs_nonneg _
  nlinarith

/-- Strict decrease of the weighted $L^1$ energy on `[t₁, t₂]` whenever `2 * f 1 - lam < Λ ^ 2`
and the $L^1$ mass of `M1` over `(t₁, t₂) × (-∞, 0)` is strictly positive. -/
theorem l1PerturbEnergy_strict_decrease_of_integral_pos {D f : ℝ → ℝ} {a b κ lam γ v sInf Λ : ℝ}
    {M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ) (hsInf : 0 ≤ sInf)
    (hTW : IsReducedTW D f lam γ v sInf M0 S0)
    (hsol : IsLinearizedModeSol D f lam γ v Λ M0 S0 M1 S1)
    (hΛ : 2 * f 1 - lam < Λ ^ 2) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂)
    (hpos : 0 < ∫ s in t₁..t₂, ∫ ξ in Iic (0 : ℝ), |M1 ξ s|) :
    l1PerturbEnergy γ M1 S1 t₂ < l1PerturbEnergy γ M1 S1 t₁ := by
  have hstep := l1PerturbEnergy_decay_step hD hf hγ hsInf hTW hsol ht₁ ht.le; nlinarith

/-- Strict decrease of `l1PerturbEnergy γ M1 S1` across `[t₁, t₂]` (`0 ≤ t₁ < t₂`) whenever `M1`
is non-zero at some interior point `(ξ₀, s₀) ∈ (-∞, 0) × (t₁, t₂)`. -/
theorem l1PerturbEnergy_strict_decrease_of_ne_zero {D f : ℝ → ℝ} {a b κ lam γ v sInf Λ : ℝ}
    {M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ) (hsInf : 0 ≤ sInf)
    (hTW : IsReducedTW D f lam γ v sInf M0 S0)
    (hsol : IsLinearizedModeSol D f lam γ v Λ M0 S0 M1 S1)
    (hΛ : 2 * f 1 - lam < Λ ^ 2) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂)
    {ξ₀ s₀ : ℝ} (hξ₀ : ξ₀ < 0) (hs₀ : s₀ ∈ Ioo t₁ t₂) (hne : M1 ξ₀ s₀ ≠ 0) :
    l1PerturbEnergy γ M1 S1 t₂ < l1PerturbEnergy γ M1 S1 t₁ := by
  have hsol' := hsol; rw [isLinearizedModeSol_def] at hsol'
  have hs₀nn : 0 ≤ s₀ := ht₁.trans hs₀.1.le
  have hs₀_pos := pos_setIntegral_Iic_of_pos (continuous_abs.comp_continuousOn (hsol'.1.comp
    (continuous_id.prodMk continuous_const).continuousOn fun _ hξ ↦ ⟨hξ.le, hs₀nn⟩))
    (fun _ _ ↦ abs_nonneg _) (abs_M1_integrableOn_Iic hsol hs₀nn) hξ₀ (abs_pos.mpr hne)
  exact l1PerturbEnergy_strict_decrease_of_integral_pos hD hf hγ hsInf hTW hsol hΛ ht₁ ht
    (pos_intervalIntegral_of_pos ht hs₀ (abs_M1_continuousOn_time hsol ht₁ ht.le)
      (fun _ ↦ setIntegral_nonneg measurableSet_Iic fun _ _ ↦ abs_nonneg _) hs₀_pos)

/-- Critical cylinder width criterion: if `0 < 2 * f 1 - lam` and
`0 < L < 2 * π / √(2 * f 1 - lam)`, then every positive transverse Fourier mode `n ≥ 1`
satisfies `2 * f 1 - lam < (transverseMode L n) ^ 2`. -/
theorem transverseMode_sq_gt_of_lt {f : ℝ → ℝ} {lam L : ℝ}
    (h_pos : 0 < 2 * f 1 - lam) (hL_pos : 0 < L)
    (hL_lt : L < 2 * Real.pi / Real.sqrt (2 * f 1 - lam)) {n : ℕ} (hn : 1 ≤ n) :
    2 * f 1 - lam < (transverseMode L n) ^ 2 := by
  have h1 : Real.sqrt (2 * f 1 - lam) < 2 * Real.pi / L := (lt_div_iff₀ hL_pos).mpr
    (by simpa [mul_comm] using (lt_div_iff₀ (Real.sqrt_pos.mpr h_pos)).mp hL_lt)
  have hn_real : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h2 : 2 * Real.pi / L ≤ transverseMode L n := by
    rw [transverseMode_apply]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hL_pos.le
  have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * f 1 - lam)]) (h1.trans_le h2)
  rwa [Real.sq_sqrt h_pos.le] at hsq

/-- Combined transverse-mode stability: if `0 < 2 * f 1 - lam` and
`0 < L < 2 * π / √(2 * f 1 - lam)`, then every nonzero mode `n ≥ 1` has globally integrable `M1`,
monotone non-increasing energy, and strict energy decrease whenever `M1` is nontrivial. -/
theorem transverseMode_stability_of_width_lt {D f : ℝ → ℝ} {a b κ lam γ v sInf L : ℝ}
    {M0 S0 : ℝ → ℝ} {M1 S1 : ℝ → ℝ → ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hγ : 0 < γ) (hsInf : 0 ≤ sInf)
    (hTW : IsReducedTW D f lam γ v sInf M0 S0)
    (h_pos : 0 < 2 * f 1 - lam) (hL_pos : 0 < L)
    (hL_lt : L < 2 * Real.pi / Real.sqrt (2 * f 1 - lam)) {n : ℕ} (hn : 1 ≤ n)
    (hsol : IsLinearizedModeSol D f lam γ v (transverseMode L n) M0 S0 M1 S1) :
    IntegrableOn (fun s ↦ ∫ ξ in Iic (0 : ℝ), |M1 ξ s|) (Ici (0 : ℝ)) ∧
      AntitoneOn (l1PerturbEnergy γ M1 S1) (Ici 0) ∧
      (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → (∃ ξ₀ < 0, ∃ s₀ ∈ Ioo t₁ t₂, M1 ξ₀ s₀ ≠ 0) →
        l1PerturbEnergy γ M1 S1 t₂ < l1PerturbEnergy γ M1 S1 t₁) := by
  have hΛ := transverseMode_sq_gt_of_lt h_pos hL_pos hL_lt hn
  exact ⟨l1PerturbEnergy_integrableOn_Ici hD hf hγ hsInf hTW hsol hΛ,
    l1PerturbEnergy_antitoneOn hD hf hγ hsInf hTW hsol hΛ,
    fun _ _ ht₁ ht ⟨_, hξ₀, _, hs₀, hne⟩ ↦
      l1PerturbEnergy_strict_decrease_of_ne_zero hD hf hγ hsInf hTW hsol hΛ ht₁ ht hξ₀ hs₀ hne⟩

/-! ## 5. Non-Vacuity and Sharpness Witnesses -/

/-- The identically zero perturbation `(0, 0)` solves `(4.9)`--`(4.10)` for any background
`(M0, S0)`, showing that `IsLinearizedModeSol` is satisfiable on any travelling-wave background
and that strict decrease in `(4.12)` requires a nontriviality hypothesis on `(M1, S1)`. -/
theorem isLinearizedModeSol_zero (D f : ℝ → ℝ) (lam γ v Λ : ℝ) (M0 S0 : ℝ → ℝ) :
    IsLinearizedModeSol D f lam γ v Λ M0 S0 0 0 ∧
      ¬ StrictAntiOn (l1PerturbEnergy γ 0 0) (Ioi 0) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [isLinearizedModeSol_def]
    exact ⟨continuousOn_const, continuousOn_const, fun _ _ _ _ ↦
      ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
        differentiableAt_const _, by simp, by simp⟩,
      by simp [continuousOn_const], by simp [continuousOn_const], by simp [continuousOn_const],
      by simp [continuousOn_const], by simp [continuousOn_const], by simp, by simp,
      fun _ _ ↦ ⟨by simp, 0, by simp⟩, fun _ _ ↦ ⟨0, integrableOn_zero, by simp, by simp⟩⟩
  · have hlt := h (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num : (2 : ℝ) ∈ Ioi 0) (by norm_num)
    simp [l1PerturbEnergy_apply] at hlt

private noncomputable def expMode (a b c ξ t : ℝ) : ℝ :=
  Real.exp (-233 * t) * (a * Real.exp ξ + b * Real.exp (2 * ξ) + c * Real.exp (3 * ξ))

private lemma expMode_continuous (a b c : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ expMode a b c p.1 p.2) := by
  change Continuous (fun p : ℝ × ℝ ↦ Real.exp (-233 * p.2) *
    (a * Real.exp p.1 + b * Real.exp (2 * p.1) + c * Real.exp (3 * p.1)))
  fun_prop

private lemma expMode_tendsto_atBot (a b c t : ℝ) :
    Tendsto (fun ξ ↦ expMode a b c ξ t) atBot (𝓝 0) := by
  have h (k : ℝ) (hk : 0 < k) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hk)
  simpa [expMode] using tendsto_const_nhds.mul ((((h 1 zero_lt_one).const_mul a).add
    ((h 2 (by norm_num)).const_mul b)).add ((h 3 (by norm_num)).const_mul c))

private lemma expMode_hasDerivAt_t (a b c ξ t : ℝ) :
    HasDerivAt (fun τ ↦ expMode a b c ξ τ) (-233 * expMode a b c ξ t) t := by
  have ht_der : HasDerivAt (fun τ : ℝ ↦ -233 * τ) (-233) t := by
    simpa using (hasDerivAt_id t).const_mul (-233 : ℝ)
  exact (((Real.hasDerivAt_exp (-233 * t)).comp t ht_der).mul_const _).congr_deriv
    (by rw [expMode]; ring)

private lemma expMode_hasDerivAt_x (a b c b' c' : ℝ) (hb : b' = 2 * b) (hc : c' = 3 * c)
    (ξ t : ℝ) : HasDerivAt (fun x ↦ expMode a b c x t) (expMode a b' c' ξ t) ξ := by
  have hd (k : ℝ) := ((Real.hasDerivAt_exp (k * ξ)).comp ξ
    (by simpa using (hasDerivAt_id ξ).const_mul k)).congr_deriv (mul_comm _ _)
  exact (((((Real.hasDerivAt_exp ξ).const_mul a).add ((hd 2).const_mul b)).add
    ((hd 3).const_mul c)).const_mul (Real.exp (-233 * t))).congr_deriv
    (by simp only [expMode, hb, hc]; ring)

private lemma expMode_bd {k : ℝ} (a b c : ℝ) {t ξ : ℝ} (hk : 0 ≤ k)
    (hkC : k * (|a| + |b| + |c|) ≤ 20000) (ht : 0 ≤ t) (hξ : ξ ≤ 0) :
    k * |expMode a b c ξ t| ≤ 20000 * Real.exp ξ := by
  have h2 : Real.exp (2 * ξ) ≤ Real.exp ξ := Real.exp_le_exp.mpr (by linarith)
  have h3 : Real.exp (3 * ξ) ≤ Real.exp ξ := Real.exp_le_exp.mpr (by linarith)
  have hpoly : |a * Real.exp ξ + b * Real.exp (2 * ξ) + c * Real.exp (3 * ξ)| ≤
      (|a| + |b| + |c|) * Real.exp ξ := by
    have hle : |a * Real.exp ξ + b * Real.exp (2 * ξ) + c * Real.exp (3 * ξ)| ≤
        |a * Real.exp ξ| + |b * Real.exp (2 * ξ)| + |c * Real.exp (3 * ξ)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    simp only [abs_mul, abs_of_pos (Real.exp_pos _)] at hle
    nlinarith [abs_nonneg b, abs_nonneg c]
  rw [expMode, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := mul_le_mul (Real.exp_le_one_iff.mpr (show -233 * t ≤ 0 by linarith))
    hpoly (abs_nonneg _) zero_le_one
  linarith [mul_le_mul_of_nonneg_left h1 hk, mul_le_mul_of_nonneg_right hkC (Real.exp_pos ξ).le]

private lemma expMode_bd1 (a b c : ℝ) {t ξ : ℝ} (hC : |a| + |b| + |c| ≤ 20000)
    (ht : 0 ≤ t) (hξ : ξ ≤ 0) : |expMode a b c ξ t| ≤ 20000 * Real.exp ξ :=
  (one_mul |expMode a b c ξ t|) ▸ expMode_bd a b c zero_le_one (by simpa) ht hξ

private noncomputable def expWitnessD (m : ℝ) : ℝ := (169 / 144 : ℝ) * m ^ 2 / (1 - m) ^ 2
private noncomputable def expWitnessF (s : ℝ) : ℝ := s / (1 / 4000 + s)
private noncomputable def expWitnessM1 (ξ t : ℝ) : ℝ := expMode (-24) 40 (-16) ξ t
private noncomputable def expWitnessS1 (ξ t : ℝ) : ℝ := expMode 1 (-2) 1 ξ t

private lemma expWitnessD_assump : DiffusionAssump expWitnessD 2 2 := by
  rw [diffusionAssump_iff]; refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm; have : 0 < 1 - m := sub_pos.mpr hm.2; rw [expWitnessD]; positivity
  · intro m₁ hm₁ m₂ hm₂ hle; rw [expWitnessD, expWitnessD]
    have h1 : 0 < 1 - m₁ := sub_pos.mpr hm₁.2; have h2 : 0 < 1 - m₂ := sub_pos.mpr hm₂.2
    have hfrac : m₁ / (1 - m₁) ≤ m₂ / (1 - m₂) := by rw [div_le_div_iff₀ h1 h2]; nlinarith [hm₁.1]
    have hsq := sq_le_sq' (by have : 0 ≤ m₁ / (1 - m₁) := div_nonneg hm₁.1 h1.le; linarith) hfrac
    simpa [mul_div_assoc, div_pow] using
      mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 169 / 144)
  · exact ((contDiff_const.mul (contDiff_id.pow 2)).contDiffOn).div
      (((contDiff_const.sub contDiff_id).pow 2).contDiffOn)
      fun m hm ↦ pow_ne_zero 2 (sub_ne_zero.mpr hm.2.ne')
  · refine ⟨169 / 144, by norm_num, ?_⟩
    have hc : ContinuousAt (fun m : ℝ ↦ (169 / 144 : ℝ) / (1 - m) ^ 2) 0 :=
      continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2) (by norm_num)
    have h_lim : Tendsto (fun m : ℝ ↦ (169 / 144 : ℝ) / (1 - m) ^ 2) (𝓝[>] 0)
        (𝓝 (169 / 144)) := by simpa using hc.continuousWithinAt.tendsto
    refine h_lim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with m hm
    simp [expWitnessD, div_eq_mul_inv, mul_comm, mul_left_comm, hm.ne']
  · refine ⟨169 / 144, by norm_num, ?_⟩
    have hc : ContinuousAt (fun m : ℝ ↦ (169 / 144 : ℝ) * m ^ 2) 1 :=
      continuousAt_const.mul (continuousAt_id.pow 2)
    have h_lim : Tendsto (fun m : ℝ ↦ (169 / 144 : ℝ) * m ^ 2) (𝓝[<] 1) (𝓝 (169 / 144)) := by
      simpa using hc.continuousWithinAt.tendsto
    refine h_lim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with m hm
    rw [Real.rpow_two, expWitnessD, mul_comm ((1 - m) ^ 2),
      div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt hm)))]

private lemma expWitnessF_hasDerivAt (s : ℝ) (hs : -(1 / 4000 : ℝ) < s) :
    HasDerivAt expWitnessF ((1 / 4000 : ℝ) / (1 / 4000 + s) ^ 2) s := by
  have hden : 1 / 4000 + s ≠ 0 := by linarith
  refine ((hasDerivAt_id s).div ((hasDerivAt_id s).const_add (1 / 4000 : ℝ)) hden).congr_deriv ?_
  simp only [id_eq]; field_simp [hden]; ring

private lemma expWitnessF_assump : SourceAssump expWitnessF (1 / 4000) (1 / 4) := by
  rw [sourceAssump_iff, sourceBaseAssump_iff]
  refine ⟨⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩, by norm_num, ?_⟩
  · intro s hs; have hpos : 0 < 1 / 4000 + s := by linarith [hs.1]
    exact ⟨div_nonneg hs.1 hpos.le, (div_le_one hpos).mpr (by linarith)⟩
  · intro s₁ hs₁ s₂ hs₂ _
    rw [expWitnessF, expWitnessF, div_lt_div_iff₀ (by linarith [hs₁.1]) (by linarith [hs₂.1])]
    nlinarith
  · exact (contDiff_id.contDiffOn).div ((contDiff_const.add contDiff_id).contDiffOn)
      fun s hs ↦ by linarith [hs.1]
  · simp [expWitnessF]
  · convert (expWitnessF_hasDerivAt 0 (by norm_num)).hasDerivWithinAt using 1; norm_num
  · rw [expWitnessF]; norm_num

private lemma expWitness_energy0_pos :
    0 < l1PerturbEnergy (1 / 2) expWitnessM1 expWitnessS1 0 := by
  have hM1_neg : expWitnessM1 (-1) 0 < 0 := by
    simp only [expWitnessM1, expMode, mul_zero, Real.exp_zero, one_mul]
    have := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0); have := Real.exp_pos (-1)
    rw [show Real.exp (2 * -1) = Real.exp (-1) ^ 2 by simpa using Real.exp_nat_mul (-1) 2,
      show Real.exp (3 * -1) = Real.exp (-1) ^ 3 by simpa using Real.exp_nat_mul (-1) 3]
    nlinarith [sq_nonneg (1 - Real.exp (-1))]
  have hg_cont : Continuous (fun ξ ↦ |expWitnessM1 ξ 0| + (1 / 2 : ℝ)⁻¹ * |expWitnessS1 ξ 0|) :=
    ((expMode_continuous (-24) 40 (-16)).comp (continuous_id.prodMk continuous_const)).abs.add
      (continuous_const.mul ((expMode_continuous 1 (-2) 1).comp
        (continuous_id.prodMk continuous_const)).abs)
  have h_int : IntegrableOn
      (fun ξ ↦ |expWitnessM1 ξ 0| + (1 / 2 : ℝ)⁻¹ * |expWitnessS1 ξ 0|) (Iic 0) :=
    ((integrableOn_exp_Iic 0).const_mul 40000).mono' hg_cont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iic fun ξ hξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        change |expMode (-24) 40 (-16) ξ 0| + (1 / 2 : ℝ)⁻¹ * |expMode 1 (-2) 1 ξ 0| ≤ _
        linarith [expMode_bd1 (-24) 40 (-16) (by norm_num) le_rfl (mem_Iic.mp hξ),
          expMode_bd (k := (1 / 2 : ℝ)⁻¹) 1 (-2) 1 (by norm_num) (by norm_num) le_rfl
            (mem_Iic.mp hξ)])
  rw [l1PerturbEnergy_apply]
  exact pos_setIntegral_Iic_of_pos hg_cont.continuousOn (fun _ _ ↦ by positivity) h_int
    (by norm_num : (-1 : ℝ) < 0)
    (add_pos_of_pos_of_nonneg (abs_pos.mpr hM1_neg.ne) (by positivity))

/-- Non-vacuity witness: an explicit nonzero exponentially decaying solution of `(4.9)`--`(4.10)`
with `(D, f)` satisfying `(P1)`--`(P2)`, `2 * f 1 - lam < Λ ^ 2`, strictly positive energy, and
strictly decreasing `l1PerturbEnergy` on `[0, ∞)`. -/
theorem isLinearizedModeSol_exp_witness :
    ∃ D f : ℝ → ℝ, ∃ lam γ v Λ : ℝ, ∃ M0 S0 : ℝ → ℝ, ∃ M1 S1 : ℝ → ℝ → ℝ,
      DiffusionAssump D 2 2 ∧ SourceAssump f (1 / 4000) lam ∧
      0 < γ ∧ 0 < v ∧ 0 < 2 * f 1 - lam ∧ 2 * f 1 - lam < Λ ^ 2 ∧
      Continuous M0 ∧ Continuous S0 ∧
      (∀ ξ < 0, M0 ξ ∈ Ioo (0 : ℝ) 1 ∧ S0 ξ ∈ Ioo (0 : ℝ) 1 ∧ DifferentiableAt ℝ M0 ξ) ∧
      IsLinearizedModeSol D f lam γ v Λ M0 S0 M1 S1 ∧
      0 < l1PerturbEnergy γ M1 S1 0 ∧
      StrictAntiOn (l1PerturbEnergy γ M1 S1) (Ici 0) := by
  let D := expWitnessD; let f := expWitnessF; let M1 := expWitnessM1; let S1 := expWitnessS1
  let lam : ℝ := 1 / 4; let γ : ℝ := 1 / 2; let v : ℝ := 1; let Λ := Real.sqrt (861 / 4)
  let M0 : ℝ → ℝ := fun _ ↦ 12 / 25; let S0 : ℝ → ℝ := fun _ ↦ 1 / 4000
  have hD0 : D (12 / 25) = 1 := by simp [D, expWitnessD]; norm_num
  have hf0 : f (1 / 4000) = 1 / 2 := by simp [f, expWitnessF]; norm_num
  have hdf0 : deriv f (1 / 4000) = 1000 := by
    convert (expWitnessF_hasDerivAt (1 / 4000) (by norm_num)).deriv using 1; norm_num
  have hΛsq : Λ ^ 2 = 861 / 4 := Real.sq_sqrt (by norm_num)
  have hf1_val : f 1 = 4000 / 4001 := by simp [f, expWitnessF]; norm_num
  refine ⟨D, f, lam, γ, v, Λ, M0, S0, M1, S1, expWitnessD_assump, expWitnessF_assump,
    by norm_num, by norm_num, by rw [hf1_val]; norm_num, by rw [hf1_val, hΛsq]; norm_num,
    continuous_const, continuous_const,
    fun _ _ ↦ ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, differentiableAt_const _⟩,
    ?_, expWitness_energy0_pos, ?_⟩
  · have hMt := expMode_hasDerivAt_t (-24) 40 (-16)
    have hSt := expMode_hasDerivAt_t 1 (-2) 1
    have hMx := expMode_hasDerivAt_x (-24) 40 (-16) 80 (-48) (by norm_num) (by norm_num)
    have hSx := expMode_hasDerivAt_x 1 (-2) 1 (-4) 3 (by norm_num) (by norm_num)
    have hM1 : M1 = expMode (-24) 40 (-16) := rfl; have hS1 : S1 = expMode 1 (-2) 1 := rfl
    have hFlux_eq (t : ℝ) : (fun y ↦ D (M0 y) * M1 y t) = fun y ↦ M1 y t :=
      funext fun y ↦ by simp [M0, hD0]
    have hFlux_d (t : ℝ) : (fun x ↦ deriv (fun y ↦ D (M0 y) * M1 y t) x) =
        fun x ↦ expMode (-24) 80 (-48) x t :=
      funext fun x ↦ by rw [hFlux_eq t, hM1, (hMx x t).deriv]
    have hMx2 (ξ t) : HasDerivAt (fun x ↦ deriv (fun y ↦ D (M0 y) * M1 y t) x)
        (expMode (-24) 160 (-144) ξ t) ξ := by
      rw [hFlux_d t]
      exact expMode_hasDerivAt_x (-24) 80 (-48) 160 (-144) (by norm_num) (by norm_num) ξ t
    let mCont (a b c : ℝ) {s : Set (ℝ × ℝ)} := (expMode_continuous a b c).continuousOn (s := s)
    rw [isLinearizedModeSol_def]
    refine ⟨mCont (-24) 40 (-16), mCont 1 (-2) 1, fun ξ _ t _ ↦ ⟨(hMt ξ t).differentiableAt,
        (hMx ξ t).differentiableAt, (hSt ξ t).differentiableAt, (hSx ξ t).differentiableAt,
        by rw [hFlux_eq t]; exact (hMx ξ t).differentiableAt, (hMx2 ξ t).differentiableAt⟩,
      (continuousOn_const.mul (mCont (-24) 40 (-16))).congr fun p _ ↦ (hMt p.1 p.2).deriv,
      (mCont (-24) 80 (-48)).congr fun p _ ↦ (hMx p.1 p.2).deriv,
      (continuousOn_const.mul (mCont 1 (-2) 1)).congr fun p _ ↦ (hSt p.1 p.2).deriv,
      (mCont 1 (-4) 3).congr fun p _ ↦ (hSx p.1 p.2).deriv,
      (mCont (-24) 160 (-144)).congr fun p _ ↦ (hMx2 p.1 p.2).deriv,
      fun ξ _ t _ ↦ ?_,
      fun t _ ↦ ⟨by simp [M1, expWitnessM1, expMode]; norm_num,
        by simp [S1, expWitnessS1, expMode]; norm_num,
        expMode_tendsto_atBot (-24) 40 (-16) t, expMode_tendsto_atBot 1 (-2) 1 t⟩,
      fun t _ ↦ by rw [hFlux_d t]; exact ⟨expMode_tendsto_atBot (-24) 80 (-48) t, _,
        ((expMode_continuous (-24) 80 (-48)).comp
          (continuous_id.prodMk continuous_const)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds⟩,
      fun T _ ↦ ⟨fun ξ ↦ 20000 * Real.exp ξ, (integrableOn_exp_Iic 0).const_mul _,
        fun ξ hξ t ht ↦ ⟨expMode_bd1 (-24) 40 (-16) (by norm_num) ht.1 hξ,
          expMode_bd1 1 (-2) 1 (by norm_num) ht.1 hξ⟩,
        fun ξ hξ t ht ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
    · rw [(hMx2 ξ t).deriv, hM1, hS1, (hMt ξ t).deriv, (hMx ξ t).deriv, (hSt ξ t).deriv,
        (hSx ξ t).deriv, hΛsq]
      simp only [M0, S0, hf0, hdf0, lam, γ, v, expMode]; constructor <;> ring
    · rw [hM1, (hMt ξ t).deriv, abs_mul, show |(-233 : ℝ)| = 233 by norm_num]
      exact expMode_bd (-24) 40 (-16) (by norm_num) (by norm_num) ht.1.le hξ.le
    · rw [hM1, (hMx ξ t).deriv]; exact expMode_bd1 (-24) 80 (-48) (by norm_num) ht.1.le hξ.le
    · rw [hS1, (hSt ξ t).deriv, abs_mul, show |(-233 : ℝ)| = 233 by norm_num]
      exact expMode_bd 1 (-2) 1 (by norm_num) (by norm_num) ht.1.le hξ.le
    · rw [hS1, (hSx ξ t).deriv]; exact expMode_bd1 1 (-4) 3 (by norm_num) ht.1.le hξ.le
    · rw [(hMx2 ξ t).deriv]; exact expMode_bd1 (-24) 160 (-144) (by norm_num) ht.1.le hξ.le
    · simp only [M0, deriv_const', zero_mul, abs_zero]; positivity
  · intro t₁ _ t₂ _ ht
    have hscale (t : ℝ) : l1PerturbEnergy γ M1 S1 t =
        Real.exp (-233 * t) * l1PerturbEnergy γ M1 S1 0 := by
      simp only [l1PerturbEnergy_apply, M1, S1, expWitnessM1, expWitnessS1, expMode, mul_zero,
        Real.exp_zero, one_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Iic fun ξ _ ↦ by ring
    rw [hscale t₂, hscale t₁]
    exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by linarith)) expWitness_energy0_pos

end Papers.arxiv_2202_07748
