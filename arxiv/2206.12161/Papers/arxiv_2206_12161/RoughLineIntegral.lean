module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Xi Geng, "On the lack
   of Gaussian tail for rough line integrals along fractional Brownian paths", arXiv:2206.12161,
   https://arxiv.org/abs/2206.12161, DOI: https://doi.org/10.1007/s00440-023-01242-4. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.StochasticProcess.FbmSmallBall
public import PaperLib.Probability.StochasticProcess.FbmSobolevApproximation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2206_12161.HolderEmbedding
public import Papers.arxiv_2206_12161.SobolevFunctional

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Covariance

/-!
# Dyadic Rough Line Integral Approximants and Conditional Gaussian Engine

Formalizes the dyadic piecewise-linear Riemann–Stieltjes approximants to the rough line integral
$\int_0^1 \phi(X_t)\,dY_t$ along a two-dimensional fractional Brownian motion $(X, Y)$ with Hurst
parameter $H \in (1/4, 1/2)$ (`main.tex` lines 320–331), deterministic fractional Sobolev
convergence bounds for cell averages and piecewise-linear approximations, and the conditional
Gaussianity and all-order $L^p$ moment engine for finite dyadic step sums of $Y$ with
$X$-measurable coefficients.

## Main declarations

* `dyadicBilinearIntegral`, `dyadicRoughLineIntegral`, `semiDiscreteRoughIntegral`,
  `roughLineIntegral`, `continuousOn_dyadicPLI_Icc`, `dyadicRoughLineIntegral_eq_intervalIntegral`:
  dyadic Riemann–Stieltjes approximants and the rough line integral limit.
* `contDiff_two_lip`, `abs_sub_dyadicPLI_le`, `norm_sq_ofHolder_eq_sobolevVarFunctional`,
  `integrable_sobolevVarFunctional_kernel_ofHolder`,
  `norm_dyadicStep_cellAvg_sub_ofHolder_pli_le`, `norm_ofHolder_pli_sub_ofHolder_le`:
  deterministic fractional Sobolev norm identities and convergence rates.
* `condExp_comp_dyadicStepSum`, `integral_comp_dyadicStepSum`, `condExp_charFun_dyadicStepSum`,
  `lintegral_abs_rpow_dyadicStepSum`, `lintegral_abs_rpow_dyadicStepSum_sub`,
  `integral_abs_rpow_dyadicStepSum`, `integral_abs_rpow_dyadicStepSum_sub`,
  `condExp_dyadicStepSum_eq_zero`, `condExp_sq_dyadicStepSum`: conditional Gaussianity and
  all-order $L^p$ moment identities for finite dyadic step sums and their differences.

## Source correspondence (`main.tex`)

* Section 2 (lines 320–331): `dyadicBilinearIntegral`, `dyadicRoughLineIntegral`,
  `dyadicRoughLineIntegral_eq_intervalIntegral`, `semiDiscreteRoughIntegral`, `roughLineIntegral`.
* Section `\label{subsec:FracRepCV}` (supporting deterministic bounds and finite-level
  conditional Gaussianity for `\label{lem:CVviaPLA}` and `\label{prop:fSobRepCV}`):
  `norm_sq_ofHolder_eq_sobolevVarFunctional`, `norm_dyadicStep_cellAvg_sub_ofHolder_pli_le`,
  `norm_ofHolder_pli_sub_ofHolder_le`, `condExp_charFun_dyadicStepSum`,
  `condExp_sq_dyadicStepSum`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_12161

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped Topology NNReal ENNReal RealInnerProductSpace

/-! ### Section 1: Dyadic piecewise-linear Riemann–Stieltjes approximants -/

section DyadicIntegrals

variable {Ω : Type*}

private noncomputable def dyadicPt (n k : ℕ) : ℝ≥0 :=
  ⟨(k : ℝ) / (2 : ℝ) ^ n, by positivity⟩

private lemma dyadicPt_le_one {n k : ℕ} (hk : k ≤ 2 ^ n) : dyadicPt n k ≤ 1 := by
  change (k : ℝ) / (2 : ℝ) ^ n ≤ 1
  rw [div_le_one (by positivity)]
  exact_mod_cast hk

private lemma dyadicPt_mono {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : dyadicPt n k₁ ≤ dyadicPt n k₂ := by
  change (k₁ : ℝ) / (2 : ℝ) ^ n ≤ (k₂ : ℝ) / (2 : ℝ) ^ n
  gcongr

/-- Bilinear dyadic Riemann–Stieltjes approximant
`∫_0^1 φ(X_t^{(m)}) dY_t^{(n)}` at dyadic resolutions `m` (for `X`) and `n` (for `Y`). -/
noncomputable def dyadicBilinearIntegral (φ : ℝ → ℝ) (X Y : ℝ≥0 → Ω → ℝ) (m n : ℕ) (ω : Ω) : ℝ :=
  ∑ j : Fin (2 ^ n),
    FbmSobolevSpace.dyadicCellAvg (fun t ↦ φ (dyadicPLI m (fun s ↦ X s.toNNReal ω) t)) n j *
      (Y ⟨((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
        Y ⟨(j.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω)

/-- Definitional expansion of `dyadicBilinearIntegral`. -/
theorem dyadicBilinearIntegral_def (φ : ℝ → ℝ) (X Y : ℝ≥0 → Ω → ℝ) (m n : ℕ) (ω : Ω) :
    dyadicBilinearIntegral φ X Y m n ω =
      ∑ j : Fin (2 ^ n),
        FbmSobolevSpace.dyadicCellAvg (fun t ↦ φ (dyadicPLI m (fun s ↦ X s.toNNReal ω) t)) n j *
          (Y ⟨((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
            Y ⟨(j.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω) := by
  rfl

/-- Diagonal `m`-th dyadic Riemann–Stieltjes approximant `∫_0^1 φ(X_t^{(m)}) dY_t^{(m)}`. -/
noncomputable def dyadicRoughLineIntegral (φ : ℝ → ℝ) (X Y : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  dyadicBilinearIntegral φ X Y m m ω

/-- Definitional expansion of `dyadicRoughLineIntegral`. -/
theorem dyadicRoughLineIntegral_def (φ : ℝ → ℝ) (X Y : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    dyadicRoughLineIntegral φ X Y m ω = dyadicBilinearIntegral φ X Y m m ω := by
  rfl

/-- Semi-discretized rough line integral `∫_0^1 φ(X_t^{(m)}) dY_t` obtained as the limit as
`n → ∞` of `dyadicBilinearIntegral φ X Y m n`. -/
noncomputable def semiDiscreteRoughIntegral (φ : ℝ → ℝ) (X Y : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  limUnder atTop (fun n ↦ dyadicBilinearIntegral φ X Y m n ω)

/-- Definitional expansion of `semiDiscreteRoughIntegral`. -/
theorem semiDiscreteRoughIntegral_def (φ : ℝ → ℝ) (X Y : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    semiDiscreteRoughIntegral φ X Y m ω =
      limUnder atTop (fun n ↦ dyadicBilinearIntegral φ X Y m n ω) := by
  rfl

/-- Rough line integral `∫_0^1 φ(X_t) dY_t` defined as the limit as `m → ∞` of the dyadic
piecewise-linear Riemann–Stieltjes approximants `dyadicRoughLineIntegral φ X Y m`. -/
noncomputable def roughLineIntegral (φ : ℝ → ℝ) (X Y : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  limUnder atTop (fun m ↦ dyadicRoughLineIntegral φ X Y m ω)

/-- Definitional expansion of `roughLineIntegral`. -/
theorem roughLineIntegral_def (φ : ℝ → ℝ) (X Y : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    roughLineIntegral φ X Y ω = limUnder atTop (fun m ↦ dyadicRoughLineIntegral φ X Y m ω) := by
  rfl

/-- The `m`-th dyadic piecewise linear interpolation `dyadicPLI m x` is continuous on `[0, 1]`. -/
theorem continuousOn_dyadicPLI_Icc (m : ℕ) (x : ℝ → ℝ) :
    ContinuousOn (dyadicPLI m x) (Icc (0 : ℝ) 1) := by
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hh_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hh_inv : (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ m = 1 := by
    rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_mul_cancel₀ h2m_pos.ne']
  have hpiece : ∀ k : ℕ, k < 2 ^ m →
      ContinuousOn (dyadicPLI m x)
        (Icc ((k : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)))) := by
    intro k hk
    have hcont : Continuous (fun t : ℝ ↦
        x ((k : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) +
          (t - (k : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / (2 : ℝ) ^ (-(m : ℝ)) *
            (x (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) -
              x ((k : ℝ) * (2 : ℝ) ^ (-(m : ℝ))))) := by fun_prop
    exact hcont.continuousOn.congr fun t ht ↦ dyadicPLI_eq_linear_on hk x ht.1 ht.2
  have hcover : ∀ n : ℕ, n ≤ 2 ^ m →
      ContinuousOn (dyadicPLI m x) (Icc (0 : ℝ) ((n : ℝ) * (2 : ℝ) ^ (-(m : ℝ)))) := by
    intro n hn
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, Icc_self]
      exact continuousOn_singleton _ _
    | succ n ih =>
      have hle : (0 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by positivity
      have hle' : (n : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by
        gcongr; exact_mod_cast Nat.le_succ n
      have hunion : Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) =
          Icc (0 : ℝ) ((n : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ∪
            Icc ((n : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) :=
        (Set.Icc_union_Icc_eq_Icc hle hle').symm
      rw [hunion]
      exact (ih (Nat.le_of_succ_le hn)).union_of_isClosed (hpiece n hn) isClosed_Icc isClosed_Icc
  have h1 : ((2 ^ m : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm, hh_inv]
  simpa [h1] using hcover (2 ^ m) le_rfl

/-- The diagonal dyadic approximant `dyadicRoughLineIntegral φ X Y m ω` equals the literal
Riemann–Stieltjes integral `∫_0^1 φ(X_t^{(m)}) dY_t^{(m)}`. -/
theorem dyadicRoughLineIntegral_eq_intervalIntegral {φ : ℝ → ℝ} (hφ : Continuous φ)
    (X Y : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    dyadicRoughLineIntegral φ X Y m ω =
      ∫ t in (0 : ℝ)..1,
        φ (dyadicPLI m (fun s ↦ X s.toNNReal ω) t) *
          (∑ k : Fin (2 ^ m),
            Set.indicator (Set.Ioc ((k.1 : ℝ) / (2 : ℝ) ^ m) (((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m))
              (fun _ ↦ (2 : ℝ) ^ m *
                (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m, by positivity⟩ ω -
                  Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ m, by positivity⟩ ω)) t) := by
  let g : ℝ → ℝ := fun t ↦ φ (dyadicPLI m (fun s ↦ X s.toNNReal ω) t)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    hφ.comp_continuousOn (continuousOn_dyadicPLI_Icc m _)
  let dY : Fin (2 ^ m) → ℝ := fun k ↦
    Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m, by positivity⟩ ω -
      Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ m, by positivity⟩ ω
  let cell : Fin (2 ^ m) → Set ℝ := fun k ↦
    Set.Ioc ((k.1 : ℝ) / (2 : ℝ) ^ m) (((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
  have hsub : ∀ k : Fin (2 ^ m), cell k ⊆ Set.Ioc (0 : ℝ) 1 := fun k t ht ↦
    ⟨lt_of_le_of_lt (by positivity) ht.1,
      ht.2.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast k.isLt))⟩
  have hint_k : ∀ k : Fin (2 ^ m),
      IntegrableOn (Set.indicator (cell k) (fun t ↦ g t * ((2 : ℝ) ^ m * dY k)))
        (Set.Ioc (0 : ℝ) 1) volume := fun k ↦ by
    have hcont_k : ContinuousOn (fun t ↦ g t * ((2 : ℝ) ^ m * dY k)) (Icc (0 : ℝ) 1) :=
      hg_cont.mul continuousOn_const
    exact (hcont_k.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ioc
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hmul : ∀ t : ℝ,
      g t * (∑ k : Fin (2 ^ m), Set.indicator (cell k) (fun _ ↦ (2 : ℝ) ^ m * dY k) t) =
        ∑ k : Fin (2 ^ m), Set.indicator (cell k) (fun s ↦ g s * ((2 : ℝ) ^ m * dY k)) t := by
    intro t; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases ht : t ∈ cell k <;> simp [ht]
  change dyadicRoughLineIntegral φ X Y m ω =
    ∫ t in Set.Ioc (0 : ℝ) 1,
      g t * (∑ k : Fin (2 ^ m), Set.indicator (cell k) (fun _ ↦ (2 : ℝ) ^ m * dY k) t)
  simp_rw [hmul]
  rw [integral_finsetSum _ fun k _ ↦ hint_k k, dyadicRoughLineIntegral_def,
    dyadicBilinearIntegral_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (hsub k),
    integral_mul_const, FbmSobolevSpace.dyadicCellAvg_def]
  ring

end DyadicIntegrals

/-! ### Section 2: Deterministic fractional Sobolev convergence bounds -/

section DeterministicSobolev

/-- Lipschitz bound `|φ b - φ a| ≤ M₁ * |b - a|` for `φ ∈ C²` with `|φ'| ≤ M₁`. -/
theorem contDiff_two_lip {φ : ℝ → ℝ} {M₁ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₁ : ∀ y, |deriv φ y| ≤ M₁) (a b : ℝ) : |φ b - φ a| ≤ M₁ * |b - a| := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ hdiff y)
      (fun y _ ↦ by simpa only [Real.norm_eq_abs] using hM₁ y) (mem_univ a) (mem_univ b)

private lemma contDiff_two_deriv_lip {φ : ℝ → ℝ} {M₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂) (a b : ℝ) :
    |deriv φ b - deriv φ a| ≤ M₂ * |b - a| := by
  have hφ1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv (n := 1)).mp hφ |>.2.2
  have hdiff : Differentiable ℝ (deriv φ) := hφ1.differentiable (by norm_num)
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ hdiff y)
      (fun y _ ↦ by simpa only [Real.norm_eq_abs] using hM₂ y) (mem_univ a) (mem_univ b)

/-- Second-order difference estimate for `φ ∈ C²`:
`|(φ b' - φ b) - (φ a' - φ a)| ≤`
`M₁ |(b' - b) - (a' - a)| + M₂ (|b - a| + |(b' - b) - (a' - a)|) |a' - a|`. -/
private lemma contDiff_two_double_diff_le {φ : ℝ → ℝ} {M₁ M₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₁ : ∀ y, |deriv φ y| ≤ M₁) (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂)
    (a b a' b' : ℝ) :
    |(φ b' - φ b) - (φ a' - φ a)| ≤
      M₁ * |(b' - b) - (a' - a)| + M₂ * (|b - a| + |(b' - b) - (a' - a)|) * |a' - a| := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  let f : ℝ → ℝ := fun u ↦ φ (b + u * (b' - b)) - φ (a + u * (a' - a))
  have hf_deriv : ∀ u : ℝ, HasDerivAt f
      (deriv φ (b + u * (b' - b)) * (b' - b) - deriv φ (a + u * (a' - a)) * (a' - a)) u := by
    intro u
    have h1 : HasDerivAt (fun v : ℝ ↦ b + v * (b' - b)) (b' - b) u := by
      simpa using ((hasDerivAt_id u).mul_const (b' - b)).const_add b
    have h2 : HasDerivAt (fun v : ℝ ↦ a + v * (a' - a)) (a' - a) u := by
      simpa using ((hasDerivAt_id u).mul_const (a' - a)).const_add a
    exact ((hdiff (b + u * (b' - b))).hasDerivAt.comp u h1).sub
      ((hdiff (a + u * (a' - a))).hasDerivAt.comp u h2)
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    (Differentiable.continuous fun u ↦ (hf_deriv u).differentiableAt).continuousOn
  obtain ⟨u, hu, hslope⟩ := exists_hasDerivAt_eq_slope f _ zero_lt_one hf_cont
    (fun v _ ↦ hf_deriv v)
  have hf10 : (φ b' - φ b) - (φ a' - φ a) =
      deriv φ (b + u * (b' - b)) * ((b' - b) - (a' - a)) +
        (deriv φ (b + u * (b' - b)) - deriv φ (a + u * (a' - a))) * (a' - a) := by
    have hfeq : f 1 - f 0 = (φ b' - φ b) - (φ a' - φ a) := by simp [f]; ring
    rw [sub_zero, div_one, hfeq] at hslope
    linarith
  rw [hf10]
  have h1 : |deriv φ (b + u * (b' - b)) * ((b' - b) - (a' - a))| ≤
      M₁ * |(b' - b) - (a' - a)| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM₁ _) (abs_nonneg _)
  have harg : |(b + u * (b' - b)) - (a + u * (a' - a))| ≤ |b - a| + |(b' - b) - (a' - a)| := by
    rw [show (b + u * (b' - b)) - (a + u * (a' - a)) = (b - a) + u * ((b' - b) - (a' - a)) by ring]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_pos hu.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hu.2.le
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have h2 : |(deriv φ (b + u * (b' - b)) - deriv φ (a + u * (a' - a))) * (a' - a)| ≤
      M₂ * (|b - a| + |(b' - b) - (a' - a)|) * |a' - a| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((contDiff_two_deriv_lip hφ hM₂ _ _).trans (mul_le_mul_of_nonneg_left harg hM₂_nn))
      (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- For `0 < γ`, the `m`-th dyadic piecewise linear interpolation preserves `γ`-Hölder
regularity up to a universal factor of `3`: `|x^(m)(t) - x^(m)(s)| ≤ 3 * ‖x‖_γ * |t - s|^γ`. -/
theorem abs_sub_dyadicPLI_le {γ : ℝ} (hγ0 : 0 < γ) (m : ℕ) {x : ℝ → ℝ}
    (hx : HasFiniteHolder01 γ x) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |dyadicPLI m x t - dyadicPLI m x s| ≤ 3 * holderSeminorm01 γ x * |t - s| ^ γ := by
  set N : ℝ := holderSeminorm01 γ x
  have hN0 : 0 ≤ N := holderSeminorm01_nonneg γ x
  set h : ℝ := (2 : ℝ) ^ (-(m : ℝ))
  have hh_pos : 0 < h := Real.rpow_pos_of_pos two_pos _
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hh_inv : h * (2 : ℝ) ^ m = 1 := by
    dsimp only [h]; rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_mul_cancel₀ h2m_pos.ne']
  have hpt_mem : ∀ k : ℕ, k ≤ 2 ^ m → (k : ℝ) * h ∈ Icc (0 : ℝ) 1 := fun k hk ↦ by
    refine ⟨by positivity, ?_⟩
    have hk' : (k : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hk
    calc (k : ℝ) * h ≤ (2 : ℝ) ^ m * h := mul_le_mul_of_nonneg_right hk' hh_pos.le
      _ = 1 := by rw [mul_comm, hh_inv]
  have hcell_exists : ∀ u ∈ Icc (0 : ℝ) 1, ∃ k : ℕ, k < 2 ^ m ∧
      (k : ℝ) * h ≤ u ∧ u ≤ ((k + 1 : ℕ) : ℝ) * h := fun u hu ↦ by
    rcases hu.2.eq_or_lt with rfl | hu1
    · refine ⟨2 ^ m - 1, Nat.sub_lt (by positivity) one_pos, ?_, ?_⟩
      · have hle : ((2 ^ m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.sub_le (2 ^ m) 1
        exact (mul_le_mul_of_nonneg_right hle hh_pos.le).trans_eq (by rw [mul_comm, hh_inv])
      · rw [show 2 ^ m - 1 + 1 = 2 ^ m from Nat.sub_add_cancel Nat.one_le_two_pow]
        push_cast; rw [mul_comm, hh_inv]
    · set k : ℕ := ⌊u * (2 : ℝ) ^ m⌋₊
      have hk_lt : k < 2 ^ m :=
        (Nat.floor_lt (mul_nonneg hu.1 h2m_pos.le)).mpr
          (by exact_mod_cast (mul_lt_of_lt_one_left h2m_pos hu1))
      refine ⟨k, hk_lt, ?_, ?_⟩
      · calc
          (k : ℝ) * h ≤ (u * (2 : ℝ) ^ m) * h :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hu.1 h2m_pos.le)) hh_pos.le
          _ = u := by rw [mul_assoc, mul_comm ((2 : ℝ) ^ m) h, hh_inv, mul_one]
      · calc
          u = (u * (2 : ℝ) ^ m) * h := by
            rw [mul_assoc, mul_comm ((2 : ℝ) ^ m) h, hh_inv, mul_one]
          _ ≤ ((k : ℝ) + 1) * h :=
            mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le hh_pos.le
          _ = ((k + 1 : ℕ) : ℝ) * h := by push_cast; rfl
  by_cases hγ1 : 1 < γ
  · have hconst : ∀ u ∈ Icc (0 : ℝ) 1, dyadicPLI m x u = x 0 := fun u hu ↦ by
      obtain ⟨k, hk_lt, hk0, hk1⟩ := hcell_exists u hu
      rw [dyadicPLI_eq_linear_on hk_lt x hk0 hk1,
        hx.const_of_one_lt hγ1 ⟨le_rfl, zero_le_one⟩ (hpt_mem k hk_lt.le),
        hx.const_of_one_lt hγ1 ⟨le_rfl, zero_le_one⟩ (hpt_mem (k + 1) hk_lt)]
      ring
    rw [hconst t ht, hconst s hs, sub_self, abs_zero]
    positivity
  push Not at hγ1
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm (dyadicPLI m x t), abs_sub_comm t s]
    exact this ht hs (le_of_not_ge hst)
  have hsame : ∀ {k : ℕ} (hk : k < 2 ^ m) {a b : ℝ},
      (k : ℝ) * h ≤ a → a ≤ b → b ≤ ((k + 1 : ℕ) : ℝ) * h →
      |dyadicPLI m x b - dyadicPLI m x a| ≤ N * (b - a) ^ γ := by
    intro k hk a b ha hab hb
    rcases hab.eq_or_lt with rfl | hab_lt
    · simp [Real.zero_rpow hγ0.ne']
    have ha_lin := dyadicPLI_eq_linear_on hk x ha (hab.trans hb)
    have hb_lin := dyadicPLI_eq_linear_on hk x (ha.trans hab) hb
    have hdiff : dyadicPLI m x b - dyadicPLI m x a =
        (b - a) / h * (x (((k + 1 : ℕ) : ℝ) * h) - x ((k : ℝ) * h)) := by
      rw [hb_lin, ha_lin]; dsimp only [h]; ring
    have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
    have hba_le : b - a ≤ h := by
      have : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by push_cast; ring
      linarith
    have hinc : |x (((k + 1 : ℕ) : ℝ) * h) - x ((k : ℝ) * h)| ≤ N * h ^ γ := by
      have hsub := hx.abs_sub_le (hpt_mem k hk.le) (hpt_mem (k + 1) hk)
      have hd : |((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h| = h := by
        rw [show ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h by push_cast; ring, abs_of_pos hh_pos]
      rwa [hd] at hsub
    have hrat : (b - a) / h ≤ ((b - a) / h) ^ γ := by
      have h1 := Real.rpow_le_rpow_of_exponent_ge (div_pos hba_pos hh_pos)
        ((div_le_one hh_pos).mpr hba_le) hγ1
      rwa [Real.rpow_one] at h1
    rw [hdiff, abs_mul, abs_of_pos (div_pos hba_pos hh_pos)]
    calc (b - a) / h * |x (((k + 1 : ℕ) : ℝ) * h) - x ((k : ℝ) * h)|
        ≤ (b - a) / h * (N * h ^ γ) := mul_le_mul_of_nonneg_left hinc (by positivity)
      _ ≤ ((b - a) / h) ^ γ * (N * h ^ γ) := mul_le_mul_of_nonneg_right hrat (by positivity)
      _ = N * ((b - a) ^ γ / h ^ γ * h ^ γ) := by rw [Real.div_rpow hba_pos.le hh_pos.le]; ring
      _ = N * (b - a) ^ γ := by rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hh_pos _).ne']
  rcases hst.eq_or_lt with rfl | hst_lt
  · simp [Real.zero_rpow hγ0.ne']
  rw [abs_of_pos (sub_pos.mpr hst_lt)]
  obtain ⟨ks, hks_lt, hks0, hks1⟩ := hcell_exists s hs
  obtain ⟨kt, hkt_lt, hkt0, hkt1⟩ := hcell_exists t ht
  by_cases hkk : ks = kt
  · subst hkk
    exact (hsame hks_lt hks0 hst hkt1).trans
      (by nlinarith [Real.rpow_nonneg (sub_pos.mpr hst_lt).le γ])
  · have hks_lt_kt : ks < kt := by
      by_contra hge; push Not at hge
      have hk1 : ((kt + 1 : ℕ) : ℝ) ≤ (ks : ℝ) := by
        exact_mod_cast lt_of_le_of_ne hge (Ne.symm hkk)
      have : t ≤ s := hkt1.trans ((mul_le_mul_of_nonneg_right hk1 hh_pos.le).trans hks0)
      linarith
    set tk : ℝ := ((ks + 1 : ℕ) : ℝ) * h
    set tl : ℝ := (kt : ℝ) * h
    have htk_le_tl : tk ≤ tl :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hks_lt_kt) hh_pos.le
    have h1' : |dyadicPLI m x t - dyadicPLI m x tl| ≤ N * (t - s) ^ γ :=
      (hsame hkt_lt le_rfl hkt0 hkt1).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_nonneg.mpr hkt0) (by linarith) hγ0.le) hN0)
    have h2' : |dyadicPLI m x tl - dyadicPLI m x tk| ≤ N * (t - s) ^ γ := by
      rw [dyadicPLI_dyadic_pt hkt_lt.le x, dyadicPLI_dyadic_pt hks_lt x]
      refine (hx.abs_sub_le (hpt_mem (ks + 1) hks_lt) (hpt_mem kt hkt_lt.le)).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr htk_le_tl)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr htk_le_tl) (by linarith) hγ0.le) hN0
    have h3' : |dyadicPLI m x tk - dyadicPLI m x s| ≤ N * (t - s) ^ γ :=
      (hsame hks_lt hks0 hks1 le_rfl).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_nonneg.mpr hks1) (by linarith) hγ0.le) hN0)
    have hdecomp : dyadicPLI m x t - dyadicPLI m x s =
        (dyadicPLI m x t - dyadicPLI m x tl) +
          ((dyadicPLI m x tl - dyadicPLI m x tk) + (dyadicPLI m x tk - dyadicPLI m x s)) := by ring
    rw [hdecomp]
    have ht1 := abs_add_le (dyadicPLI m x t - dyadicPLI m x tl)
      ((dyadicPLI m x tl - dyadicPLI m x tk) + (dyadicPLI m x tk - dyadicPLI m x s))
    have ht2 := abs_add_le (dyadicPLI m x tl - dyadicPLI m x tk)
      (dyadicPLI m x tk - dyadicPLI m x s)
    linarith

private lemma hasFiniteHolder01_of_le {β γ : ℝ} (hβ0 : 0 < β) (hβγ : β ≤ γ) {x : ℝ → ℝ}
    (hx : HasFiniteHolder01 γ x) : HasFiniteHolder01 β x := by
  refine ⟨holderSeminorm01 γ x, holderSeminorm01_nonneg γ x, fun s hs t ht ↦ ?_⟩
  refine (hx.abs_sub_le hs ht).trans (mul_le_mul_of_nonneg_left ?_ (holderSeminorm01_nonneg γ x))
  rcases eq_or_ne s t with rfl | hne
  · simp [Real.zero_rpow (by linarith : γ ≠ 0), Real.zero_rpow hβ0.ne']
  · have h1 : |t - s| ≤ 1 := by
      rw [abs_sub_le_iff]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) h1 hβγ

/-- The squared `FbmSobolevSpace` norm of `ofHolder (φ ∘ x)` equals `sobolevVarFunctional H φ x`. -/
theorem norm_sq_ofHolder_eq_sobolevVarFunctional {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {γ M₀ L : ℝ} (hγ : 1 / 2 - H < γ) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L) {φ x : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable (φ ∘ x) (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(φ ∘ x) t| ≤ M₀)
    (hg_hol : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(φ ∘ x) t - (φ ∘ x) s| ≤ L * |t - s| ^ γ) :
    ‖FbmSobolevSpace.ofHolder hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol‖ ^ 2 =
      sobolevVarFunctional H φ x := by
  rw [FbmSobolevSpace.norm_sq_eq_double_integral, sobolevVarFunctional_def]
  congr 1
  have hae := FbmSobolevSpace.ofHolder_toLp_ae hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)),
      (FbmSobolevSpace.ofHolder hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol).toLp p.1 =
        Set.indicator (Icc (0 : ℝ) 1) (φ ∘ x) p.1 :=
    Measure.volume_eq_prod ℝ ℝ ▸ Measure.quasiMeasurePreserving_fst.ae hae
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)),
      (FbmSobolevSpace.ofHolder hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol).toLp p.2 =
        Set.indicator (Icc (0 : ℝ) 1) (φ ∘ x) p.2 :=
    Measure.volume_eq_prod ℝ ℝ ▸ Measure.quasiMeasurePreserving_snd.ae hae
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with p hp1 hp2
  rw [hp1, hp2]

/-- Integrability of the Gagliardo double-integral kernel of `φ ∘ x` when `φ ∘ x` embeds via
`ofHolder`. -/
theorem integrable_sobolevVarFunctional_kernel_ofHolder {H : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1 / 2) {γ M₀ L : ℝ} (hγ : 1 / 2 - H < γ) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L)
    {φ x : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable (φ ∘ x) (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(φ ∘ x) t| ≤ M₀)
    (hg_hol : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(φ ∘ x) t - (φ ∘ x) s| ≤ L * |t - s| ^ γ) :
    Integrable
      (fun p : ℝ × ℝ ↦
        (Set.indicator (Set.Icc (0 : ℝ) 1) (fun t ↦ φ (x t)) p.1 -
          Set.indicator (Set.Icc (0 : ℝ) 1) (fun t ↦ φ (x t)) p.2) ^ 2 /
          |p.1 - p.2| ^ (2 - 2 * H))
      (volume : Measure (ℝ × ℝ)) := by
  let u := FbmSobolevSpace.ofHolder hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol
  have hae := FbmSobolevSpace.ofHolder_toLp_ae hH0 hH1 hγ hM₀ hL hg_meas hg_bdd hg_hol
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)),
      u.toLp p.1 = Set.indicator (Icc (0 : ℝ) 1) (φ ∘ x) p.1 :=
    Measure.volume_eq_prod ℝ ℝ ▸ Measure.quasiMeasurePreserving_fst.ae hae
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)),
      u.toLp p.2 = Set.indicator (Icc (0 : ℝ) 1) (φ ∘ x) p.2 :=
    Measure.volume_eq_prod ℝ ℝ ▸ Measure.quasiMeasurePreserving_snd.ae hae
  refine (FbmSobolevSpace.integrable_gagliardo_kernel u).congr ?_
  filter_upwards [h1, h2] with p hp1 hp2
  rw [hp1, hp2]; rfl

/-- Deterministic Sobolev-norm rate for dyadic cell averages of `φ ∘ dyadicPLI m x`:
`‖dyadicStep n (dyadicCellAvg (φ ∘ x^(m)) n) - ofHolder (φ ∘ x^(m))‖ ≤ C * ‖x‖_γ * 2^(-n(γ+H-1/2))`.
-/
theorem norm_dyadicStep_cellAvg_sub_ofHolder_pli_le {H γ M₀ M₁ : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1 / 2) (hγ : 1 / 2 - H < γ) {φ : ℝ → ℝ}
    (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (m n : ℕ) {x : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable (φ ∘ dyadicPLI m x) (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hbdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(φ ∘ dyadicPLI m x) t| ≤ M₀)
    (hhol : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(φ ∘ dyadicPLI m x) t - (φ ∘ dyadicPLI m x) s| ≤
        (3 * M₁ * holderSeminorm01 γ x) * |t - s| ^ γ) :
    ‖FbmSobolevSpace.dyadicStep hH0 hH1 n
        (FbmSobolevSpace.dyadicCellAvg (φ ∘ dyadicPLI m x) n) -
      FbmSobolevSpace.ofHolder hH0 hH1 hγ ((abs_nonneg _).trans (hM₀ 0))
        (mul_nonneg (mul_nonneg (by positivity) ((abs_nonneg _).trans (hM₁ 0)))
          (holderSeminorm01_nonneg γ x))
        hmeas hbdd hhol‖ ≤
      (3 * M₁ * Real.sqrt (3 * FbmSobolevSpace.dyadicApproxConst H γ)) *
        holderSeminorm01 γ x * (2 : ℝ) ^ (-(n : ℝ) * (γ + H - 1 / 2)) := by
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  have hN_nn : 0 ≤ holderSeminorm01 γ x := holderSeminorm01_nonneg γ x
  have hC_pos : 0 < FbmSobolevSpace.dyadicApproxConst H γ :=
    FbmSobolevSpace.dyadicApproxConst_pos hH0 hH1 hγ
  have hsq := FbmSobolevSpace.norm_sq_dyadicCellAvg_sub_ofHolder_le hH0 hH1 hγ
    ((abs_nonneg _).trans (hM₀ 0)) (by positivity) hmeas hbdd hhol n
  have hrhs_nn : 0 ≤ (3 * M₁ * Real.sqrt (3 * FbmSobolevSpace.dyadicApproxConst H γ)) *
      holderSeminorm01 γ x * (2 : ℝ) ^ (-(n : ℝ) * (γ + H - 1 / 2)) := by positivity
  refine le_of_sq_le_sq (hsq.trans_eq ?_) hrhs_nn
  simp_rw [mul_pow]
  rw [Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ _) 2,
    ← Real.rpow_mul zero_le_two, Nat.cast_ofNat,
    show -(n : ℝ) * (γ + H - 1 / 2) * 2 = -(n : ℝ) * (2 * γ + 2 * H - 1) by ring]
  ring

/-- Deterministic Sobolev-norm rate for piecewise-linear approximation `φ ∘ x^(m) → φ ∘ x`:
`‖ofHolder (φ ∘ x^(m)) - ofHolder (φ ∘ x)‖ ≤ C * (1 + ‖x‖_γ^2) * 2^(-m(γ - β))`. -/
theorem norm_ofHolder_pli_sub_ofHolder_le {H β γ M₀ M₁ M₂ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hβ : 1 / 2 - H < β) (hβγ : β < γ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂) (m : ℕ) {x : ℝ → ℝ} (hx : HasFiniteHolder01 γ x)
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hm₁ : AEStronglyMeasurable (φ ∘ dyadicPLI m x) (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hm₂ : AEStronglyMeasurable (φ ∘ x) (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hb₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(φ ∘ dyadicPLI m x) t| ≤ M₀)
    (hb₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(φ ∘ x) t| ≤ M₀)
    (hh₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(φ ∘ dyadicPLI m x) t - (φ ∘ dyadicPLI m x) s| ≤ L₁ * |t - s| ^ β)
    (hh₂ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(φ ∘ x) t - (φ ∘ x) s| ≤ L₂ * |t - s| ^ β) :
    ‖FbmSobolevSpace.ofHolder hH0 hH1 hβ ((abs_nonneg _).trans (hM₀ 0)) hL₁ hm₁ hb₁ hh₁ -
      FbmSobolevSpace.ofHolder hH0 hH1 hβ ((abs_nonneg _).trans (hM₀ 0)) hL₂ hm₂ hb₂ hh₂‖ ≤
      Real.sqrt (1 + H * (1 - 2 * H) / ((2 * β + 2 * H - 1) * (2 * β + 2 * H))) *
        (4 * M₁ + 20 * M₂) * (1 + holderSeminorm01 γ x ^ 2) *
        (2 : ℝ) ^ (-(m : ℝ) * (γ - β)) := by
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have hβ0 : 0 < β := by linarith
  have hγ0 : 0 < γ := hβ0.trans hβγ
  set N : ℝ := holderSeminorm01 γ x
  have hN_nn : 0 ≤ N := holderSeminorm01_nonneg γ x
  set r : ℝ := (2 : ℝ) ^ (-(m : ℝ) * (γ - β))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_eq : ((2 : ℝ) ^ (-(m : ℝ))) ^ (γ - β) = r := by
    dsimp only [r]; rw [← Real.rpow_mul zero_le_two]
  have hr_le1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) (sub_nonneg.mpr hβγ.le))
  have hpli := dyadicPLI_holder_sub_bound hβ0.le hβγ m hx
  rw [hr_eq] at hpli
  have hpli_fin_γ : HasFiniteHolder01 γ (dyadicPLI m x) :=
    ⟨3 * N, by positivity, fun s hs t ht ↦ abs_sub_dyadicPLI_le hγ0 m hx hs ht⟩
  have hfin_diff : HasFiniteHolder01 β (fun t ↦ dyadicPLI m x t - x t) :=
    hasFiniteHolder01_sub (hasFiniteHolder01_of_le hβ0 hβγ.le hpli_fin_γ)
      (hasFiniteHolder01_of_le hβ0 hβγ.le hx)
  have hdiff_inc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |(dyadicPLI m x t - x t) - (dyadicPLI m x s - x s)| ≤ 4 * r * N * |t - s| ^ β :=
    fun s hs t ht ↦ (hfin_diff.abs_sub_le hs ht).trans
      (mul_le_mul_of_nonneg_right hpli (Real.rpow_nonneg (abs_nonneg _) _))
  have hdiff_pt : ∀ s ∈ Icc (0 : ℝ) 1, |dyadicPLI m x s - x s| ≤ 4 * r * N := fun s hs ↦ by
    have h0 := hdiff_inc 0 ⟨le_rfl, zero_le_one⟩ s hs
    rw [dyadicPLI_zero, sub_self, sub_zero, sub_zero, abs_of_nonneg hs.1] at h0
    exact h0.trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one hs.1 hs.2 hβ0.le))
  have hx_β : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |x t - x s| ≤ N * |t - s| ^ β :=
    fun s hs t ht ↦ by
      refine (hx.abs_sub_le hs ht).trans (mul_le_mul_of_nonneg_left ?_ hN_nn)
      rcases eq_or_ne s t with rfl | hne
      · simp [Real.zero_rpow hγ0.ne', Real.zero_rpow hβ0.ne']
      · have h1 : |t - s| ≤ 1 := by
          rw [abs_sub_le_iff]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
        exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) h1 hβγ.le
  set g : ℝ → ℝ := fun t ↦ (φ ∘ dyadicPLI m x) t - (φ ∘ x) t
  set L : ℝ := (4 * M₁ + 20 * M₂) * (1 + N ^ 2) * r
  have hL_nn : 0 ≤ L := by positivity
  have hg_hol : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |g t - g s| ≤ L * |t - s| ^ β := by
    intro s hs t ht
    have hdd := contDiff_two_double_diff_le hφ hM₁ hM₂ (x s) (x t) (dyadicPLI m x s)
      (dyadicPLI m x t)
    have h1 := hdiff_inc s hs t ht
    have h2 := hx_β s hs t ht
    have h3 := hdiff_pt s hs
    have hN_le : N ≤ 1 + N ^ 2 := by nlinarith [sq_nonneg (N - 1)]
    have hN2_le : N ^ 2 ≤ 1 + N ^ 2 := by linarith
    have hpow_nn : 0 ≤ |t - s| ^ β := Real.rpow_nonneg (abs_nonneg _) _
    have hterm1 : M₁ * |(dyadicPLI m x t - x t) - (dyadicPLI m x s - x s)| ≤
        4 * M₁ * (1 + N ^ 2) * r * |t - s| ^ β := by
      have := mul_le_mul_of_nonneg_left h1 hM₁_nn
      calc M₁ * |(dyadicPLI m x t - x t) - (dyadicPLI m x s - x s)|
          ≤ M₁ * (4 * r * N * |t - s| ^ β) := this
        _ = (4 * M₁ * r * |t - s| ^ β) * N := by ring
        _ ≤ (4 * M₁ * r * |t - s| ^ β) * (1 + N ^ 2) :=
            mul_le_mul_of_nonneg_left hN_le (by positivity)
        _ = 4 * M₁ * (1 + N ^ 2) * r * |t - s| ^ β := by ring
    have hsum_le : |x t - x s| + |(dyadicPLI m x t - x t) - (dyadicPLI m x s - x s)| ≤
        5 * N * |t - s| ^ β := by
      have : 4 * r * N * |t - s| ^ β ≤ 4 * N * |t - s| ^ β := by
        have := mul_le_mul_of_nonneg_right hr_le1 (show 0 ≤ 4 * N * |t - s| ^ β by positivity)
        linarith
      linarith
    have hterm2 : M₂ * (|x t - x s| + |(dyadicPLI m x t - x t) - (dyadicPLI m x s - x s)|) *
        |dyadicPLI m x s - x s| ≤ 20 * M₂ * (1 + N ^ 2) * r * |t - s| ^ β := by
      calc M₂ * (|x t - x s| + |(dyadicPLI m x t - x t) - (dyadicPLI m x s - x s)|) *
            |dyadicPLI m x s - x s|
          ≤ M₂ * (5 * N * |t - s| ^ β) * (4 * r * N) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsum_le hM₂_nn) h3 (abs_nonneg _) (by positivity)
        _ = (20 * M₂ * r * |t - s| ^ β) * N ^ 2 := by ring
        _ ≤ (20 * M₂ * r * |t - s| ^ β) * (1 + N ^ 2) :=
            mul_le_mul_of_nonneg_left hN2_le (by positivity)
        _ = 20 * M₂ * (1 + N ^ 2) * r * |t - s| ^ β := by ring
    change |(φ (dyadicPLI m x t) - φ (x t)) - (φ (dyadicPLI m x s) - φ (x s))| ≤ L * |t - s| ^ β
    dsimp only [L]
    linarith
  have hg_bdd : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ 2 * M₀ := fun t ht ↦ by
    exact (abs_sub _ _).trans (by linarith [hb₁ t ht, hb₂ t ht])
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)) := hm₁.sub hm₂
  have hg0 : g 0 = 0 := by simp [g]
  have hsub_eq :
      FbmSobolevSpace.ofHolder hH0 hH1 hβ hM₀_nn hL₁ hm₁ hb₁ hh₁ -
        FbmSobolevSpace.ofHolder hH0 hH1 hβ hM₀_nn hL₂ hm₂ hb₂ hh₂ =
      FbmSobolevSpace.ofHolder hH0 hH1 hβ (by positivity : 0 ≤ 2 * M₀) hL_nn
        hg_meas hg_bdd hg_hol := by
    refine FbmSobolevSpace.ext_toLp (Lp.ext ?_)
    filter_upwards [Lp.coeFn_sub
        (FbmSobolevSpace.ofHolder hH0 hH1 hβ hM₀_nn hL₁ hm₁ hb₁ hh₁).toLp
        (FbmSobolevSpace.ofHolder hH0 hH1 hβ hM₀_nn hL₂ hm₂ hb₂ hh₂).toLp,
      FbmSobolevSpace.ofHolder_toLp_ae hH0 hH1 hβ hM₀_nn hL₁ hm₁ hb₁ hh₁,
      FbmSobolevSpace.ofHolder_toLp_ae hH0 hH1 hβ hM₀_nn hL₂ hm₂ hb₂ hh₂,
      FbmSobolevSpace.ofHolder_toLp_ae hH0 hH1 hβ (by positivity : 0 ≤ 2 * M₀) hL_nn
        hg_meas hg_bdd hg_hol] with t hsub h1 h2 h12
    rw [FbmSobolevSpace.toLp_sub, hsub, Pi.sub_apply, h1, h2, h12]
    by_cases ht : t ∈ Icc (0 : ℝ) 1 <;> simp [g, ht]
  rw [hsub_eq]
  have hsq := FbmSobolevSpace.norm_sq_ofHolder_le_of_zero hH0 hH1 hβ (by positivity : 0 ≤ 2 * M₀)
    hL_nn hg_meas hg_bdd hg_hol hg0
  have hd1 : 0 < 2 * β + 2 * H - 1 := by linarith
  have hd2 : 0 < 2 * β + 2 * H := by linarith
  have hfac_nn : 0 ≤ 1 + H * (1 - 2 * H) / ((2 * β + 2 * H - 1) * (2 * β + 2 * H)) := by
    have : 0 < 1 - 2 * H := by linarith
    positivity
  have hrhs_nn : 0 ≤ Real.sqrt (1 + H * (1 - 2 * H) / ((2 * β + 2 * H - 1) * (2 * β + 2 * H))) *
      (4 * M₁ + 20 * M₂) * (1 + N ^ 2) * r := by positivity
  refine le_of_sq_le_sq (hsq.trans_eq ?_) hrhs_nn
  dsimp only [L]
  simp_rw [mul_pow]
  rw [Real.sq_sqrt hfac_nn]
  ring

end DeterministicSobolev

/-! ### Section 3: Dyadic refinement, Gaussian step-sum law, and conditional Gaussianity engine -/

section ConditionalGaussianEngine

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private def refineOne (n : ℕ) (c : Fin (2 ^ n) → ℝ) : Fin (2 ^ (n + 1)) → ℝ :=
  fun j ↦ c ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using j.isLt)⟩

private def refineAdd (n : ℕ) : (d : ℕ) → (Fin (2 ^ n) → ℝ) → Fin (2 ^ (n + d)) → ℝ
  | 0, c => c
  | d + 1, c => refineOne (n + d) (refineAdd n d c)

private def refineCoeff {n N : ℕ} (h : n ≤ N) (c : Fin (2 ^ n) → ℝ) : Fin (2 ^ N) → ℝ :=
  fun j ↦ refineAdd n (N - n) c (j.cast (by rw [Nat.add_sub_cancel' h]))

private lemma measurable_refineOne (n : ℕ) : Measurable (refineOne n) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

private lemma measurable_refineAdd (n d : ℕ) : Measurable (refineAdd n d) := by
  induction d with
  | zero => exact measurable_id
  | succ d ih => exact (measurable_refineOne (n + d)).comp ih

private lemma measurable_refineCoeff {n N : ℕ} (h : n ≤ N) :
    Measurable (refineCoeff h) :=
  Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp (measurable_refineAdd n (N - n))

private lemma dyadicStep_sub {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (n : ℕ)
    (c₁ c₂ : Fin (2 ^ n) → ℝ) :
    FbmSobolevSpace.dyadicStep hH0 hH1 n (c₁ - c₂) =
      FbmSobolevSpace.dyadicStep hH0 hH1 n c₁ - FbmSobolevSpace.dyadicStep hH0 hH1 n c₂ := by
  simp only [FbmSobolevSpace.dyadicStep_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private def finTwoPowEquiv (n : ℕ) : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by
    have h1 := p.1.isLt; have h2 := p.2.isLt; rw [pow_succ']; omega⟩
  invFun j := (⟨j.1 / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using j.isLt)⟩,
    ⟨j.1 % 2, Nat.mod_lt _ two_pos⟩)
  left_inv p := by ext <;> dsimp <;> have := p.2.isLt <;> omega
  right_inv j := by ext; dsimp; omega

private lemma dyadicStep_refineOne {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (n : ℕ)
    (c : Fin (2 ^ n) → ℝ) :
    FbmSobolevSpace.dyadicStep hH0 hH1 (n + 1) (refineOne n c) =
      FbmSobolevSpace.dyadicStep hH0 hH1 n c := by
  have hind_eq : ∀ {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ 1)
      (ha₂ : 0 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ 1),
      a₁ = a₂ → b₁ = b₂ →
      FbmSobolevSpace.indicatorIoc hH0 hH1 ha₁ hab₁ hb₁ =
        FbmSobolevSpace.indicatorIoc hH0 hH1 ha₂ hab₂ hb₂ := by
    rintro a b _ _ _ _ _ _ _ _ rfl rfl; rfl
  rw [FbmSobolevSpace.dyadicStep_def, FbmSobolevSpace.dyadicStep_def,
    ← Equiv.sum_comp (finTwoPowEquiv n), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_two]
  have h0 : refineOne n c (finTwoPowEquiv n (k, 0)) = c k := by
    simp [refineOne, finTwoPowEquiv]
  have h1 : refineOne n c (finTwoPowEquiv n (k, 1)) = c k := by
    simp only [refineOne, finTwoPowEquiv]
    congr 1; ext; dsimp; omega
  rw [h0, h1, ← smul_add]
  congr 1
  have hpt0 : ((2 * k.1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (k.1 : ℝ) / (2 : ℝ) ^ n := by
    push_cast; rw [pow_succ']; ring
  have hpt2 : ((2 * k.1 + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) =
      ((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    push_cast; rw [pow_succ']; ring
  set s : ℝ≥0 := dyadicPt n k.1
  set m : ℝ≥0 := dyadicPt (n + 1) (2 * k.1 + 1)
  set t : ℝ≥0 := dyadicPt n (k.1 + 1)
  have hs1 : s ≤ 1 := dyadicPt_le_one k.isLt.le
  have ht1 : t ≤ 1 := dyadicPt_le_one k.isLt
  have hm1 : m ≤ 1 := dyadicPt_le_one (by have := k.isLt; rw [pow_succ']; omega)
  have hsm : s ≤ m := by
    change (k.1 : ℝ) / (2 : ℝ) ^ n ≤ ((2 * k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
    rw [← hpt0]; gcongr; exact_mod_cast Nat.le_succ (2 * k.1)
  have hmt : m ≤ t := by
    change ((2 * k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) ≤ ((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    rw [← hpt2]; gcongr; norm_num
  have hst : s ≤ t := hsm.trans hmt
  have hI1 : FbmSobolevSpace.indicatorIoc hH0 hH1
      (a := (((finTwoPowEquiv n (k, 0)).1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))
      (b := (((finTwoPowEquiv n (k, 0)).1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))
      (by positivity) (by gcongr; exact_mod_cast Nat.le_succ _)
      (by rw [div_le_one (by positivity)]; exact_mod_cast (finTwoPowEquiv n (k, 0)).isLt) =
      FbmSobolevSpace.indicator hH0 hH1 m hm1 - FbmSobolevSpace.indicator hH0 hH1 s hs1 := by
    rw [FbmSobolevSpace.indicator_sub_eq_indicatorIoc hH0 hH1 hs1 hm1 hsm]
    refine hind_eq _ _ _ _ _ _ ?_ ?_
    · change ((2 * k.1 + 0 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (k.1 : ℝ) / (2 : ℝ) ^ n
      simpa only [add_zero] using hpt0
    · change ((2 * k.1 + 0 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) =
        ((2 * k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
      simp only [add_zero]
  have hI2 : FbmSobolevSpace.indicatorIoc hH0 hH1
      (a := (((finTwoPowEquiv n (k, 1)).1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))
      (b := (((finTwoPowEquiv n (k, 1)).1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))
      (by positivity) (by gcongr; exact_mod_cast Nat.le_succ _)
      (by rw [div_le_one (by positivity)]; exact_mod_cast (finTwoPowEquiv n (k, 1)).isLt) =
      FbmSobolevSpace.indicator hH0 hH1 t ht1 - FbmSobolevSpace.indicator hH0 hH1 m hm1 := by
    rw [FbmSobolevSpace.indicator_sub_eq_indicatorIoc hH0 hH1 hm1 ht1 hmt]
    refine hind_eq _ _ _ _ _ _ rfl ?_
    exact hpt2
  have hI3 : FbmSobolevSpace.indicatorIoc hH0 hH1
      (a := (k.1 : ℝ) / (2 : ℝ) ^ n) (b := ((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)
      (by positivity) (by gcongr; exact_mod_cast Nat.le_succ _)
      (by rw [div_le_one (by positivity)]; exact_mod_cast k.isLt) =
      FbmSobolevSpace.indicator hH0 hH1 t ht1 - FbmSobolevSpace.indicator hH0 hH1 s hs1 := by
    rw [FbmSobolevSpace.indicator_sub_eq_indicatorIoc hH0 hH1 hs1 ht1 hst]
    rfl
  rw [hI1, hI2, hI3]; abel

private lemma dyadicStep_refineCoeff {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) {n N : ℕ}
    (h : n ≤ N) (c : Fin (2 ^ n) → ℝ) :
    FbmSobolevSpace.dyadicStep hH0 hH1 N (refineCoeff h c) =
      FbmSobolevSpace.dyadicStep hH0 hH1 n c := by
  have hadd : ∀ (d : ℕ), FbmSobolevSpace.dyadicStep hH0 hH1 (n + d) (refineAdd n d c) =
      FbmSobolevSpace.dyadicStep hH0 hH1 n c := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => exact (dyadicStep_refineOne hH0 hH1 (n + d) (refineAdd n d c)).trans ih
  have hEq : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (f : Fin (2 ^ m₁) → ℝ),
      FbmSobolevSpace.dyadicStep hH0 hH1 m₂ (fun j ↦ f (j.cast (by rw [hm]))) =
        FbmSobolevSpace.dyadicStep hH0 hH1 m₁ f := by
    rintro m₁ _ rfl f; rfl
  exact (hEq (Nat.add_sub_cancel' h) (refineAdd n (N - n) c)).trans (hadd (N - n))

private lemma dyadicStepSum_refineOne (n : ℕ) (c : Fin (2 ^ n) → ℝ) (y : ℝ≥0 → ℝ) :
    (∑ j : Fin (2 ^ (n + 1)),
      refineOne n c j * (y (dyadicPt (n + 1) (j.1 + 1)) - y (dyadicPt (n + 1) j.1))) =
      ∑ k : Fin (2 ^ n), c k * (y (dyadicPt n (k.1 + 1)) - y (dyadicPt n k.1)) := by
  rw [← Equiv.sum_comp (finTwoPowEquiv n), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_two]
  have h0 : refineOne n c (finTwoPowEquiv n (k, 0)) = c k := by
    simp [refineOne, finTwoPowEquiv]
  have h1 : refineOne n c (finTwoPowEquiv n (k, 1)) = c k := by
    simp only [refineOne, finTwoPowEquiv]
    congr 1; ext; dsimp; omega
  have hpt0 : dyadicPt (n + 1) (2 * k.1) = dyadicPt n k.1 := by
    apply NNReal.eq
    change ((2 * k.1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (k.1 : ℝ) / (2 : ℝ) ^ n
    push_cast; rw [pow_succ']; ring
  have hpt2 : dyadicPt (n + 1) (2 * k.1 + 1 + 1) = dyadicPt n (k.1 + 1) := by
    apply NNReal.eq
    change ((2 * k.1 + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = ((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    push_cast; rw [pow_succ']; ring
  rw [h0, h1]
  simp only [finTwoPowEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, add_zero, hpt0, hpt2]
  ring

private lemma dyadicStepSum_refineCoeff {n N : ℕ} (h : n ≤ N) (c : Fin (2 ^ n) → ℝ)
    (y : ℝ≥0 → ℝ) :
    (∑ j : Fin (2 ^ N),
      refineCoeff h c j * (y (dyadicPt N (j.1 + 1)) - y (dyadicPt N j.1))) =
      ∑ k : Fin (2 ^ n), c k * (y (dyadicPt n (k.1 + 1)) - y (dyadicPt n k.1)) := by
  have hadd : ∀ (d : ℕ),
      (∑ j : Fin (2 ^ (n + d)),
        refineAdd n d c j * (y (dyadicPt (n + d) (j.1 + 1)) - y (dyadicPt (n + d) j.1))) =
        ∑ k : Fin (2 ^ n), c k * (y (dyadicPt n (k.1 + 1)) - y (dyadicPt n k.1)) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => exact (dyadicStepSum_refineOne (n + d) (refineAdd n d c) y).trans ih
  have hEq : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (f : Fin (2 ^ m₁) → ℝ),
      (∑ j : Fin (2 ^ m₂),
        f (j.cast (by rw [hm])) * (y (dyadicPt m₂ (j.1 + 1)) - y (dyadicPt m₂ j.1))) =
        ∑ j : Fin (2 ^ m₁), f j * (y (dyadicPt m₁ (j.1 + 1)) - y (dyadicPt m₁ j.1)) := by
    rintro m₁ _ rfl f; rfl
  exact (hEq (Nat.add_sub_cancel' h) (refineAdd n (N - n) c)).trans (hadd (N - n))

/-- Exact Gaussian law of any deterministic dyadic step sum of a fractional Brownian motion `Y`:
`∑ k, c k * (Y t_{k+1} - Y t_k) ∼ N(0, ‖dyadicStep n c‖_H^2)`. -/
private lemma hasLaw_dyadicStepSum {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsFractionalBrownianMotion H Y P) (n : ℕ) (c : Fin (2 ^ n) → ℝ) :
    HasLaw
      (fun ω ↦ ∑ k : Fin (2 ^ n),
        c k * (Y (dyadicPt n (k.1 + 1)) ω - Y (dyadicPt n k.1) ω))
      (gaussianReal 0 (‖FbmSobolevSpace.dyadicStep hH0 hH1 n c‖ ^ 2).toNNReal) P := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let t : Fin (2 ^ n + 1) → ℝ≥0 := fun k ↦ dyadicPt n k.1
  have hinc : HasGaussianLaw
      (fun ω (k : Fin (2 ^ n)) ↦ Y (t k.succ) ω - Y (t k.castSucc) ω) P :=
    hY.isGaussianProcess.hasGaussianLaw_increments
  let L : (Fin (2 ^ n) → ℝ) →L[ℝ] ℝ :=
    ∑ k : Fin (2 ^ n), c k • ContinuousLinearMap.proj (R := ℝ) k
  have hgauss : HasGaussianLaw
      (fun ω ↦ ∑ k : Fin (2 ^ n),
        c k * (Y (dyadicPt n (k.1 + 1)) ω - Y (dyadicPt n k.1) ω)) P := by
    simpa [L, t, sum_apply, smul_eq_mul] using hinc.map_fun L
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal]
  have hmean : ∫ ω, (∑ k : Fin (2 ^ n),
      c k * (Y (dyadicPt n (k.1 + 1)) ω - Y (dyadicPt n k.1) ω)) ∂P = 0 := by
    rw [integral_finsetSum (f := fun k ω ↦ c k * (Y (dyadicPt n (k.1 + 1)) ω -
        Y (dyadicPt n k.1) ω)) _ fun k _ ↦
      ((hY.integrable_eval _).sub (hY.integrable_eval _)).const_mul _]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_const_mul, integral_sub (hY.integrable_eval _) (hY.integrable_eval _),
      hY.integral_eval, hY.integral_eval, sub_self, mul_zero]
  have hcov_int : ∀ s r : ℝ≥0, ∫ ω, Y s ω * Y r ω ∂P = fbmCov H s r := fun s r ↦ by
    have hc := hY.covariance_eval s r
    rw [covariance, hY.integral_eval s, hY.integral_eval r] at hc
    simpa only [sub_zero] using hc
  have hint_prod : ∀ s r : ℝ≥0, Integrable (fun ω ↦ Y s ω * Y r ω) P := fun s r ↦
    (hY.isGaussianProcess.hasGaussianLaw_eval s).memLp_two.integrable_mul
      (hY.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  have hvar : Var[fun ω ↦ ∑ k : Fin (2 ^ n),
      c k * (Y (dyadicPt n (k.1 + 1)) ω - Y (dyadicPt n k.1) ω); P] =
      ‖FbmSobolevSpace.dyadicStep hH0 hH1 n c‖ ^ 2 := by
    rw [variance_eq_sub hgauss.memLp_two, hmean, zero_pow two_ne_zero, sub_zero]
    have hsq_sum : ∀ ω : Ω,
        (∑ k : Fin (2 ^ n), c k * (Y (dyadicPt n (k.1 + 1)) ω - Y (dyadicPt n k.1) ω)) ^ 2 =
          ∑ j : Fin (2 ^ n), ∑ k : Fin (2 ^ n),
            (c j * c k) *
              (Y (dyadicPt n (j.1 + 1)) ω * Y (dyadicPt n (k.1 + 1)) ω -
                Y (dyadicPt n (j.1 + 1)) ω * Y (dyadicPt n k.1) ω -
                Y (dyadicPt n j.1) ω * Y (dyadicPt n (k.1 + 1)) ω +
                Y (dyadicPt n j.1) ω * Y (dyadicPt n k.1) ω) := fun ω ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [Pi.pow_apply, hsq_sum]
    have hint_jk : ∀ j k : Fin (2 ^ n), Integrable (fun ω ↦ (c j * c k) *
        (Y (dyadicPt n (j.1 + 1)) ω * Y (dyadicPt n (k.1 + 1)) ω -
          Y (dyadicPt n (j.1 + 1)) ω * Y (dyadicPt n k.1) ω -
          Y (dyadicPt n j.1) ω * Y (dyadicPt n (k.1 + 1)) ω +
          Y (dyadicPt n j.1) ω * Y (dyadicPt n k.1) ω)) P := fun j k ↦
      (((hint_prod _ _).sub (hint_prod _ _)).sub (hint_prod _ _)).add (hint_prod _ _) |>.const_mul _
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k]
    have hlhs : (∑ j : Fin (2 ^ n), ∫ ω, ∑ k : Fin (2 ^ n), (c j * c k) *
        (Y (dyadicPt n (j.1 + 1)) ω * Y (dyadicPt n (k.1 + 1)) ω -
          Y (dyadicPt n (j.1 + 1)) ω * Y (dyadicPt n k.1) ω -
          Y (dyadicPt n j.1) ω * Y (dyadicPt n (k.1 + 1)) ω +
          Y (dyadicPt n j.1) ω * Y (dyadicPt n k.1) ω) ∂P) =
        ∑ j : Fin (2 ^ n), ∑ k : Fin (2 ^ n), (c j * c k) *
          (fbmCov H (dyadicPt n (j.1 + 1)) (dyadicPt n (k.1 + 1)) -
            fbmCov H (dyadicPt n (j.1 + 1)) (dyadicPt n k.1) -
            fbmCov H (dyadicPt n j.1) (dyadicPt n (k.1 + 1)) +
            fbmCov H (dyadicPt n j.1) (dyadicPt n k.1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ hint_jk j k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      have h12 : Integrable (fun ω ↦ Y (dyadicPt n (j.1 + 1)) ω * Y (dyadicPt n (k.1 + 1)) ω -
          Y (dyadicPt n (j.1 + 1)) ω * Y (dyadicPt n k.1) ω) P :=
        (hint_prod _ _).sub (hint_prod _ _)
      have h123 : Integrable (fun ω ↦ Y (dyadicPt n (j.1 + 1)) ω * Y (dyadicPt n (k.1 + 1)) ω -
          Y (dyadicPt n (j.1 + 1)) ω * Y (dyadicPt n k.1) ω -
          Y (dyadicPt n j.1) ω * Y (dyadicPt n (k.1 + 1)) ω) P := h12.sub (hint_prod _ _)
      rw [integral_add h123 (hint_prod _ _), integral_sub h12 (hint_prod _ _),
        integral_sub (hint_prod _ _) (hint_prod _ _), hcov_int, hcov_int, hcov_int, hcov_int]
    rw [hlhs]
    have hstep_eq : FbmSobolevSpace.dyadicStep hH0 hH1 n c =
        ∑ k : Fin (2 ^ n), c k •
          (FbmSobolevSpace.indicator hH0 hH1 (dyadicPt n (k.1 + 1)) (dyadicPt_le_one k.isLt) -
            FbmSobolevSpace.indicator hH0 hH1 (dyadicPt n k.1) (dyadicPt_le_one k.isLt.le)) := by
      rw [FbmSobolevSpace.dyadicStep_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [FbmSobolevSpace.indicator_sub_eq_indicatorIoc hH0 hH1
        (dyadicPt_le_one k.isLt.le) (dyadicPt_le_one k.isLt) (dyadicPt_mono (Nat.le_succ k.1))]
      rfl
    rw [← real_inner_self_eq_norm_sq, hstep_eq, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, FbmSobolevSpace.inner_indicator_indicator,
      FbmSobolevSpace.inner_indicator_indicator, FbmSobolevSpace.inner_indicator_indicator,
      FbmSobolevSpace.inner_indicator_indicator]
    ring
  rw [hmean, hvar]

/-- Squared norm `‖dyadicStep hH0 hH1 n c‖ ^ 2` is continuous (hence measurable) in `c`. -/
private lemma measurable_norm_sq_dyadicStep {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (n : ℕ) :
    Measurable (fun c : Fin (2 ^ n) → ℝ ↦ ‖FbmSobolevSpace.dyadicStep hH0 hH1 n c‖ ^ 2) := by
  have hcont : Continuous (fun c : Fin (2 ^ n) → ℝ ↦
      FbmSobolevSpace.dyadicStep hH0 hH1 n c) := by
    simp only [FbmSobolevSpace.dyadicStep_def]
    fun_prop
  exact (hcont.norm.pow 2).measurable

private lemma measurable_dyadicStepSum_prod (n : ℕ) {c : (ℝ≥0 → ℝ) → Fin (2 ^ n) → ℝ}
    (hc : Measurable c) :
    Measurable (fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦
      ∑ k : Fin (2 ^ n), c q.1 k * (q.2 (dyadicPt n (k.1 + 1)) - q.2 (dyadicPt n k.1))) :=
  Finset.measurable_sum _ fun k _ ↦
    ((measurable_pi_apply k).comp (hc.comp measurable_fst)).mul
      (((measurable_pi_apply (dyadicPt n (k.1 + 1))).comp measurable_snd).sub
        ((measurable_pi_apply (dyadicPt n k.1)).comp measurable_snd))

/-- Fubini / conditional-expectation master identity for an independent pair `(ΦX, ΦY)`:
for any Banach space `E` and strongly measurable `G` with `G (ΦX ·, ΦY ·) ∈ L¹(P)`,
`P[G (ΦX ·, ΦY ·) | comap ΦX] =ᵐ[P] fun ω ↦ ∫ ω', G (ΦX ω, ΦY ω') ∂P`. -/
private lemma condExp_indepFun_prod {E α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure P]
    {ΦX : Ω → α} {ΦY : Ω → β} (hΦX : Measurable ΦX) (hΦY : Measurable ΦY)
    (hXY : IndepFun ΦX ΦY P) {G : α × β → E} (hG : StronglyMeasurable G)
    (hG_int : Integrable (fun ω ↦ G (ΦX ω, ΦY ω)) P) :
    P[fun ω ↦ G (ΦX ω, ΦY ω) | MeasurableSpace.comap ΦX inferInstance] =ᵐ[P]
      fun ω ↦ ∫ ω', G (ΦX ω, ΦY ω') ∂P := by
  let PX : Measure α := P.map ΦX
  let PY : Measure β := P.map ΦY
  have : IsProbabilityMeasure PX := (Measure.isProbabilityMeasure_map_iff hΦX.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure PY := (Measure.isProbabilityMeasure_map_iff hΦY.aemeasurable).mpr ‹_›
  have hmap : P.map (fun ω ↦ (ΦX ω, ΦY ω)) = PX.prod PY :=
    (indepFun_iff_map_prod_eq_prod_map_map hΦX.aemeasurable hΦY.aemeasurable).mp hXY
  have hG_prod : Integrable G (PX.prod PY) := by
    rw [← hmap]
    exact (integrable_map_measure hG.aestronglyMeasurable (hΦX.prodMk hΦY).aemeasurable).mpr hG_int
  let g : α → E := fun x ↦ ∫ y, G (x, y) ∂PY
  have hg_sm : StronglyMeasurable g := hG.integral_prod_right'
  have hg_eq : ∀ x : α, g x = ∫ ω', G (x, ΦY ω') ∂P := fun x ↦
    integral_map hΦY.aemeasurable
      (hG.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hg_int_PX : Integrable g PX := hG_prod.integral_prod_left
  have hg_int_P : Integrable (fun ω ↦ g (ΦX ω)) P :=
    (integrable_map_measure hg_sm.aestronglyMeasurable hΦX.aemeasurable).mp hg_int_PX
  have hcond : (fun ω ↦ g (ΦX ω)) =ᵐ[P]
      P[fun ω ↦ G (ΦX ω, ΦY ω) | MeasurableSpace.comap ΦX inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hΦX.comap_le hG_int
      (fun s _ _ ↦ hg_int_P.integrableOn) (fun s hs _ ↦ ?_)
      (hg_sm.comp_measurable (comap_measurable ΦX)).aestronglyMeasurable
    rcases hs with ⟨A, hA, rfl⟩
    have hL : ∫ ω in ΦX ⁻¹' A, g (ΦX ω) ∂P = ∫ x in A, g x ∂PX :=
      (setIntegral_map hA hg_sm.aestronglyMeasurable hΦX.aemeasurable).symm
    have hR : ∫ ω in ΦX ⁻¹' A, G (ΦX ω, ΦY ω) ∂P = ∫ x in A, g x ∂PX := by
      have hind_eq : ∀ ω : Ω, (ΦX ⁻¹' A).indicator (fun ω' ↦ G (ΦX ω', ΦY ω')) ω =
          (A ×ˢ (univ : Set β)).indicator G (ΦX ω, ΦY ω) := fun ω ↦ by
        by_cases hω : ΦX ω ∈ A <;> simp [hω]
      rw [← integral_indicator (hΦX hA), funext hind_eq,
        ← integral_map (hΦX.prodMk hΦY).aemeasurable
          (hG.indicator (hA.prod MeasurableSet.univ)).aestronglyMeasurable,
        hmap, integral_prod _ (hG_prod.indicator (hA.prod MeasurableSet.univ)),
        ← integral_indicator hA]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ A
      · simp [g, hx]
      · simp [hx]
    rw [hL, hR]
  filter_upwards [hcond] with ω hω
  rw [← hω, hg_eq (ΦX ω)]

/-- Master conditional Gaussian expectation formula for any Banach-valued strongly measurable
functional `f` of a finite dyadic step sum of `Y` with `X`-measurable coefficients. -/
theorem condExp_comp_dyadicStepSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    (n : ℕ) {c : (ℝ≥0 → ℝ) → Fin (2 ^ n) → ℝ} (hc : Measurable c)
    {f : ℝ → E} (hf : StronglyMeasurable f)
    (hint : Integrable (fun ω ↦ f (∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
      (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
        Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω))) P) :
    P[fun ω ↦ f (∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
        (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
          Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω)) |
        MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance] =ᵐ[P]
      fun ω ↦ ∫ z : ℝ, f z ∂gaussianReal 0
        (‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (fun t ↦ X t ω))‖ ^ 2).toNNReal := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hΦX : Measurable (fun ω (t : ℝ≥0) ↦ X t ω) := Measurable.of_eval hXm
  have hΦY : Measurable (fun ω (t : ℝ≥0) ↦ Y t ω) := Measurable.of_eval hYm
  let G : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → E := fun q ↦
    f (∑ k : Fin (2 ^ n), c q.1 k * (q.2 (dyadicPt n (k.1 + 1)) - q.2 (dyadicPt n k.1)))
  have hG : StronglyMeasurable G := hf.comp_measurable (measurable_dyadicStepSum_prod n hc)
  refine (condExp_indepFun_prod hΦX hΦY hXY hG hint).trans (.of_forall fun ω ↦ ?_)
  dsimp only
  have hlaw := hasLaw_dyadicStepSum hH0 hH1 hY n (c (fun t ↦ X t ω))
  exact hlaw.integral_comp hf.aestronglyMeasurable

/-- Unconditional Fubini-Gaussian expectation formula for a functional `f` of a finite dyadic step
sum of `Y` with `X`-measurable coefficients. -/
theorem integral_comp_dyadicStepSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    (n : ℕ) {c : (ℝ≥0 → ℝ) → Fin (2 ^ n) → ℝ} (hc : Measurable c)
    {f : ℝ → E} (hf : StronglyMeasurable f)
    (hint : Integrable (fun ω ↦ f (∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
      (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
        Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω))) P) :
    ∫ ω, f (∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
        (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
          Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω)) ∂P =
      ∫ ω, (∫ z : ℝ, f z ∂gaussianReal 0
        (‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (fun t ↦ X t ω))‖ ^ 2).toNNReal) ∂P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [← integral_condExp (Measurable.of_eval hXm).comap_le]
  exact integral_congr_ae (condExp_comp_dyadicStepSum hH0 hH1 hX hY hXm hYm hXY n hc hf hint)

/-- Conditional characteristic function of a finite dyadic step sum of `Y` with `X`-measurable
coefficients. -/
theorem condExp_charFun_dyadicStepSum {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    (n : ℕ) {c : (ℝ≥0 → ℝ) → Fin (2 ^ n) → ℝ} (hc : Measurable c) (θ : ℝ) :
    P[fun ω ↦ Complex.exp (Complex.I * (θ : ℂ) *
        ((∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
          (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
            Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω) : ℝ) : ℂ)) |
        MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance] =ᵐ[P]
      fun ω ↦ Complex.exp (-(θ ^ 2 / 2 : ℂ) *
        (‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (fun t ↦ X t ω))‖ ^ 2 : ℂ)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let f : ℝ → ℂ := fun z ↦ Complex.exp (Complex.I * (θ : ℂ) * (z : ℂ))
  have hf : Continuous f := by fun_prop
  have hsum_m : Measurable (fun ω ↦ ∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
      (Y (dyadicPt n (k.1 + 1)) ω - Y (dyadicPt n k.1) ω)) :=
    (measurable_dyadicStepSum_prod n hc).comp
      ((Measurable.of_eval hXm).prodMk (Measurable.of_eval hYm))
  have hint : Integrable (fun ω ↦ f (∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
      (Y (dyadicPt n (k.1 + 1)) ω - Y (dyadicPt n k.1) ω))) P :=
    (integrable_const (1 : ℝ)).mono' (hf.measurable.comp hsum_m).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        dsimp only [f]
        rw [show Complex.I * (θ : ℂ) * _ = (((θ * (∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
            (Y (dyadicPt n (k.1 + 1)) ω - Y (dyadicPt n k.1) ω)) : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  refine (condExp_comp_dyadicStepSum hH0 hH1 hX hY hXm hYm hXY n hc
      hf.stronglyMeasurable hint).trans (.of_forall fun ω ↦ ?_)
  dsimp only
  have hchar : ∫ z : ℝ, f z ∂gaussianReal 0
        (‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (fun t ↦ X t ω))‖ ^ 2).toNNReal =
      charFun (gaussianReal 0
        (‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (fun t ↦ X t ω))‖ ^ 2).toNNReal) θ := by
    rw [charFun_apply_real]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only [f]; congr 1; ring)
  rw [hchar, charFun_gaussianReal]
  have hcoe : (((‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (fun t ↦ X t ω))‖ ^ 2).toNNReal :
      ℝ≥0) : ℝ) = ‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (fun t ↦ X t ω))‖ ^ 2 :=
    Real.coe_toNNReal _ (sq_nonneg _)
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, hcoe]
  congr 1; push_cast; ring

/-- Exact `L^p` `lintegral` moment identity for a finite dyadic step sum of `Y` with `X`-measurable
coefficients (valid for all `0 < p` without prior integrability assumptions). -/
theorem lintegral_abs_rpow_dyadicStepSum {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    (n : ℕ) {c : (ℝ≥0 → ℝ) → Fin (2 ^ n) → ℝ} (hc : Measurable c) {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, ENNReal.ofReal (|∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
        (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
          Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω)| ^ p) ∂P) =
      ENNReal.ofReal (∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1) *
        ∫⁻ ω, ENNReal.ofReal
          (‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (fun t ↦ X t ω))‖ ^ p) ∂P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let ΦX : Ω → (ℝ≥0 → ℝ) := fun ω t ↦ X t ω
  let ΦY : Ω → (ℝ≥0 → ℝ) := fun ω t ↦ Y t ω
  have hΦX : Measurable ΦX := Measurable.of_eval hXm
  have hΦY : Measurable ΦY := Measurable.of_eval hYm
  let PX : Measure (ℝ≥0 → ℝ) := P.map ΦX
  let PY : Measure (ℝ≥0 → ℝ) := P.map ΦY
  have : IsProbabilityMeasure PX := (Measure.isProbabilityMeasure_map_iff hΦX.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure PY := (Measure.isProbabilityMeasure_map_iff hΦY.aemeasurable).mpr ‹_›
  have hmap : P.map (fun ω ↦ (ΦX ω, ΦY ω)) = PX.prod PY :=
    (indepFun_iff_map_prod_eq_prod_map_map hΦX.aemeasurable hΦY.aemeasurable).mp hXY
  let F : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (|∑ k : Fin (2 ^ n), c q.1 k *
      (q.2 (dyadicPt n (k.1 + 1)) - q.2 (dyadicPt n k.1))| ^ p)
  have hF_m : Measurable F :=
    ((continuous_abs.measurable.comp
      (measurable_dyadicStepSum_prod n hc)).pow_const p).ennreal_ofReal
  have hinner : ∀ x : ℝ≥0 → ℝ, ∫⁻ y, F (x, y) ∂PY =
      ENNReal.ofReal (stdGaussianAbsMoment p) *
        ENNReal.ofReal (‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c x)‖ ^ p) := fun x ↦ by
    have hlaw := hasLaw_dyadicStepSum hH0 hH1 hY n (c x)
    set σ : ℝ := ‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c x)‖
    have hσ_nn : 0 ≤ σ := norm_nonneg _
    have h1 : ∫⁻ y, F (x, y) ∂PY = ∫⁻ ω', F (x, ΦY ω') ∂P :=
      lintegral_map (hF_m.comp (measurable_const.prodMk measurable_id)) hΦY
    have h2 : ∫⁻ ω', F (x, ΦY ω') ∂P =
        ∫⁻ z, ENNReal.ofReal (|z| ^ p) ∂gaussianReal 0 (σ ^ 2).toNNReal := by
      have hm : Measurable (fun ω ↦ ∑ k : Fin (2 ^ n), c x k *
          (Y (dyadicPt n (k.1 + 1)) ω - Y (dyadicPt n k.1) ω)) :=
        Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ((hYm _).sub (hYm _))
      rw [← hlaw.map_eq, lintegral_map (by fun_prop) hm]
    rw [h1, h2]
    rcases hσ_nn.eq_or_lt with hσ0 | hσ_pos
    · rw [← hσ0, zero_pow two_ne_zero, Real.toNNReal_zero, gaussianReal_zero_var,
        lintegral_dirac' _ (by fun_prop), abs_zero, Real.zero_rpow hp.ne',
        ENNReal.ofReal_zero, mul_zero]
    · have hmap_g : gaussianReal 0 (σ ^ 2).toNNReal =
          (gaussianReal 0 1).map (fun z : ℝ ↦ σ * z) := by
        rw [gaussianReal_map_const_mul]; congr 1
        · ring
        · ext; simp [Real.coe_toNNReal _ (sq_nonneg σ)]
      rw [hmap_g, lintegral_map (by fun_prop) (by fun_prop),
        show (fun z : ℝ ↦ ENNReal.ofReal (|σ * z| ^ p)) =
          fun z : ℝ ↦ ENNReal.ofReal (σ ^ p) * ENNReal.ofReal (|z| ^ p) from funext fun z ↦ by
          rw [abs_mul, abs_of_pos hσ_pos, Real.mul_rpow hσ_pos.le (abs_nonneg z),
            ENNReal.ofReal_mul (Real.rpow_nonneg hσ_pos.le p)],
        lintegral_const_mul _ (by fun_prop),
        ← ofReal_integral_eq_lintegral_ofReal (integrable_abs_rpow_gaussianReal 1 hp.le)
          (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
        ← stdGaussianAbsMoment_def, mul_comm]
  have hnorm_m : Measurable (fun x : ℝ≥0 → ℝ ↦
      ENNReal.ofReal (‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c x)‖ ^ p)) := by
    have hsq := (measurable_norm_sq_dyadicStep hH0 hH1 n).comp hc
    have hnorm : Measurable (fun x : ℝ≥0 → ℝ ↦ ‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c x)‖) := by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        Real.continuous_sqrt.measurable.comp hsq
    exact (hnorm.pow_const p).ennreal_ofReal
  rw [← stdGaussianAbsMoment_def]
  calc ∫⁻ ω, ENNReal.ofReal (|∑ k : Fin (2 ^ n), c (ΦX ω) k *
        (Y (dyadicPt n (k.1 + 1)) ω - Y (dyadicPt n k.1) ω)| ^ p) ∂P
      = ∫⁻ q, F q ∂(P.map (fun ω ↦ (ΦX ω, ΦY ω))) :=
        (lintegral_map hF_m (hΦX.prodMk hΦY)).symm
    _ = ∫⁻ x, ∫⁻ y, F (x, y) ∂PY ∂PX := by rw [hmap, lintegral_prod _ hF_m.aemeasurable]
    _ = ∫⁻ x, ENNReal.ofReal (stdGaussianAbsMoment p) *
          ENNReal.ofReal (‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c x)‖ ^ p) ∂PX :=
        lintegral_congr hinner
    _ = ENNReal.ofReal (stdGaussianAbsMoment p) *
          ∫⁻ x, ENNReal.ofReal (‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c x)‖ ^ p) ∂PX :=
        lintegral_const_mul _ hnorm_m
    _ = ENNReal.ofReal (stdGaussianAbsMoment p) *
          ∫⁻ ω, ENNReal.ofReal (‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (ΦX ω))‖ ^ p) ∂P := by
        rw [lintegral_map hnorm_m hΦX]

/-- Exact `L^p` `lintegral` moment identity for the difference of two finite dyadic step sums of
`Y` at arbitrary dyadic resolutions `n₁` and `n₂` with `X`-measurable coefficients. -/
theorem lintegral_abs_rpow_dyadicStepSum_sub {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    (n₁ n₂ : ℕ) {c₁ : (ℝ≥0 → ℝ) → Fin (2 ^ n₁) → ℝ} {c₂ : (ℝ≥0 → ℝ) → Fin (2 ^ n₂) → ℝ}
    (hc₁ : Measurable c₁) (hc₂ : Measurable c₂) {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, ENNReal.ofReal (|(∑ k : Fin (2 ^ n₁), c₁ (fun t ↦ X t ω) k *
        (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n₁, by positivity⟩ ω -
          Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n₁, by positivity⟩ ω)) -
        (∑ k : Fin (2 ^ n₂), c₂ (fun t ↦ X t ω) k *
        (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n₂, by positivity⟩ ω -
          Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n₂, by positivity⟩ ω))| ^ p) ∂P) =
      ENNReal.ofReal (∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1) *
        ∫⁻ ω, ENNReal.ofReal (‖FbmSobolevSpace.dyadicStep hH0 hH1 n₁ (c₁ (fun t ↦ X t ω)) -
          FbmSobolevSpace.dyadicStep hH0 hH1 n₂ (c₂ (fun t ↦ X t ω))‖ ^ p) ∂P := by
  let N : ℕ := max n₁ n₂
  let c : (ℝ≥0 → ℝ) → Fin (2 ^ N) → ℝ :=
    fun x ↦ refineCoeff (le_max_left n₁ n₂) (c₁ x) - refineCoeff (le_max_right n₁ n₂) (c₂ x)
  have hc : Measurable c :=
    ((measurable_refineCoeff _).comp hc₁).sub ((measurable_refineCoeff _).comp hc₂)
  have hstep : ∀ x : ℝ≥0 → ℝ, FbmSobolevSpace.dyadicStep hH0 hH1 N (c x) =
      FbmSobolevSpace.dyadicStep hH0 hH1 n₁ (c₁ x) -
        FbmSobolevSpace.dyadicStep hH0 hH1 n₂ (c₂ x) := fun x ↦ by
    dsimp only [c]; rw [dyadicStep_sub, dyadicStep_refineCoeff, dyadicStep_refineCoeff]
  have hlint := lintegral_abs_rpow_dyadicStepSum hH0 hH1 hX hY hXm hYm hXY N hc hp
  simp only [hstep] at hlint
  refine Eq.trans ?_ hlint
  refine lintegral_congr fun ω ↦ ?_
  have hω : (∑ j : Fin (2 ^ N), c (fun t ↦ X t ω) j *
        (Y (dyadicPt N (j.1 + 1)) ω - Y (dyadicPt N j.1) ω)) =
      (∑ k : Fin (2 ^ n₁), c₁ (fun t ↦ X t ω) k *
        (Y (dyadicPt n₁ (k.1 + 1)) ω - Y (dyadicPt n₁ k.1) ω)) -
      (∑ k : Fin (2 ^ n₂), c₂ (fun t ↦ X t ω) k *
        (Y (dyadicPt n₂ (k.1 + 1)) ω - Y (dyadicPt n₂ k.1) ω)) := by
    simp only [c, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      dyadicStepSum_refineCoeff (y := fun t ↦ Y t ω)]
  dsimp only [dyadicPt] at hω; rw [hω]

/-- Exact `L^p` moment identity (`0 < p`) for a finite dyadic step sum of `Y` with `X`-measurable
coefficients whenever `‖dyadicStep n (c X)‖ ^ p` is integrable. -/
theorem integral_abs_rpow_dyadicStepSum {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    (n : ℕ) {c : (ℝ≥0 → ℝ) → Fin (2 ^ n) → ℝ} (hc : Measurable c) {p : ℝ} (hp : 0 < p)
    (hint : Integrable
      (fun ω ↦ ‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (fun t ↦ X t ω))‖ ^ p) P) :
    Integrable (fun ω ↦ |∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
        (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
          Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω)| ^ p) P ∧
      ∫ ω, |∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
        (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
          Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω)| ^ p ∂P =
        (∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1) *
          ∫ ω, ‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (fun t ↦ X t ω))‖ ^ p ∂P := by
  have hsum_m : Measurable (fun ω ↦ ∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
      (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
        Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω)) :=
    (measurable_dyadicStepSum_prod n hc).comp
      ((Measurable.of_eval hXm).prodMk (Measurable.of_eval hYm))
  have hlint := lintegral_abs_rpow_dyadicStepSum hH0 hH1 hX hY hXm hYm hXY n hc hp
  rw [← stdGaussianAbsMoment_def] at hlint
  have hrhs_eq :
      ENNReal.ofReal (stdGaussianAbsMoment p) *
          ∫⁻ ω, ENNReal.ofReal (‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (fun t ↦ X t ω))‖ ^ p) ∂P =
        ENNReal.ofReal (stdGaussianAbsMoment p *
          ∫ ω, ‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (fun t ↦ X t ω))‖ ^ p ∂P) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
      ENNReal.ofReal_mul (stdGaussianAbsMoment_nonneg p)]
  have hint_lhs : Integrable (fun ω ↦ |∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
      (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
        Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω)| ^ p) P := by
    refine ⟨((continuous_abs.measurable.comp hsum_m).pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
      hlint, hrhs_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_lhs, ?_⟩
  have hof : ENNReal.ofReal (∫ ω, |∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
      (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
        Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω)| ^ p ∂P) =
      ENNReal.ofReal (stdGaussianAbsMoment p *
        ∫ ω, ‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (fun t ↦ X t ω))‖ ^ p ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p), hlint, hrhs_eq]
  rw [← stdGaussianAbsMoment_def]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (mul_nonneg (stdGaussianAbsMoment_nonneg p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))).mp hof

/-- Exact `L^p` moment identity (`0 < p`) for the difference of two finite dyadic step sums of `Y`
at resolutions `n₁` and `n₂` with `X`-measurable coefficients. -/
theorem integral_abs_rpow_dyadicStepSum_sub {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    (n₁ n₂ : ℕ) {c₁ : (ℝ≥0 → ℝ) → Fin (2 ^ n₁) → ℝ} {c₂ : (ℝ≥0 → ℝ) → Fin (2 ^ n₂) → ℝ}
    (hc₁ : Measurable c₁) (hc₂ : Measurable c₂) {p : ℝ} (hp : 0 < p)
    (hint : Integrable
      (fun ω ↦ ‖FbmSobolevSpace.dyadicStep hH0 hH1 n₁ (c₁ (fun t ↦ X t ω)) -
        FbmSobolevSpace.dyadicStep hH0 hH1 n₂ (c₂ (fun t ↦ X t ω))‖ ^ p) P) :
    Integrable (fun ω ↦ |(∑ k : Fin (2 ^ n₁), c₁ (fun t ↦ X t ω) k *
        (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n₁, by positivity⟩ ω -
          Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n₁, by positivity⟩ ω)) -
        (∑ k : Fin (2 ^ n₂), c₂ (fun t ↦ X t ω) k *
        (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n₂, by positivity⟩ ω -
          Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n₂, by positivity⟩ ω))| ^ p) P ∧
      ∫ ω, |(∑ k : Fin (2 ^ n₁), c₁ (fun t ↦ X t ω) k *
        (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n₁, by positivity⟩ ω -
          Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n₁, by positivity⟩ ω)) -
        (∑ k : Fin (2 ^ n₂), c₂ (fun t ↦ X t ω) k *
        (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n₂, by positivity⟩ ω -
          Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n₂, by positivity⟩ ω))| ^ p ∂P =
        (∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1) *
          ∫ ω, ‖FbmSobolevSpace.dyadicStep hH0 hH1 n₁ (c₁ (fun t ↦ X t ω)) -
            FbmSobolevSpace.dyadicStep hH0 hH1 n₂ (c₂ (fun t ↦ X t ω))‖ ^ p ∂P := by
  let N : ℕ := max n₁ n₂
  let c : (ℝ≥0 → ℝ) → Fin (2 ^ N) → ℝ :=
    fun x ↦ refineCoeff (le_max_left n₁ n₂) (c₁ x) - refineCoeff (le_max_right n₁ n₂) (c₂ x)
  have hc : Measurable c :=
    ((measurable_refineCoeff _).comp hc₁).sub ((measurable_refineCoeff _).comp hc₂)
  have hstep : ∀ x : ℝ≥0 → ℝ, FbmSobolevSpace.dyadicStep hH0 hH1 N (c x) =
      FbmSobolevSpace.dyadicStep hH0 hH1 n₁ (c₁ x) -
        FbmSobolevSpace.dyadicStep hH0 hH1 n₂ (c₂ x) := fun x ↦ by
    dsimp only [c]; rw [dyadicStep_sub, dyadicStep_refineCoeff, dyadicStep_refineCoeff]
  have hsum : ∀ ω : Ω,
      (∑ j : Fin (2 ^ N), c (fun t ↦ X t ω) j *
          (Y ⟨((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N, by positivity⟩ ω -
            Y ⟨(j.1 : ℝ) / (2 : ℝ) ^ N, by positivity⟩ ω)) =
        (∑ k : Fin (2 ^ n₁), c₁ (fun t ↦ X t ω) k *
          (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n₁, by positivity⟩ ω -
            Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n₁, by positivity⟩ ω)) -
        (∑ k : Fin (2 ^ n₂), c₂ (fun t ↦ X t ω) k *
          (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n₂, by positivity⟩ ω -
            Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n₂, by positivity⟩ ω)) := fun ω ↦ by
    exact (show (∑ j : Fin (2 ^ N), c (fun t ↦ X t ω) j *
          (Y (dyadicPt N (j.1 + 1)) ω - Y (dyadicPt N j.1) ω)) =
        (∑ k : Fin (2 ^ n₁), c₁ (fun t ↦ X t ω) k *
          (Y (dyadicPt n₁ (k.1 + 1)) ω - Y (dyadicPt n₁ k.1) ω)) -
        (∑ k : Fin (2 ^ n₂), c₂ (fun t ↦ X t ω) k *
          (Y (dyadicPt n₂ (k.1 + 1)) ω - Y (dyadicPt n₂ k.1) ω)) by
      simp only [c, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
        dyadicStepSum_refineCoeff (y := fun t ↦ Y t ω)])
  simpa only [hsum, hstep] using
    integral_abs_rpow_dyadicStepSum hH0 hH1 hX hY hXm hYm hXY N hc hp
      (by simpa only [hstep] using hint)

/-- Conditional mean zero of a finite dyadic step sum of `Y` with `X`-measurable coefficients. -/
theorem condExp_dyadicStepSum_eq_zero {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    (n : ℕ) {c : (ℝ≥0 → ℝ) → Fin (2 ^ n) → ℝ} (hc : Measurable c)
    (hint : Integrable
      (fun ω ↦ ‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (fun t ↦ X t ω))‖) P) :
    P[fun ω ↦ ∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
        (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
          Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω) |
        MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance] =ᵐ[P] 0 := by
  have hsum_m : Measurable (fun ω ↦ ∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
      (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
        Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω)) :=
    (measurable_dyadicStepSum_prod n hc).comp
      ((Measurable.of_eval hXm).prodMk (Measurable.of_eval hYm))
  have h1 := (integral_abs_rpow_dyadicStepSum hH0 hH1 hX hY hXm hYm hXY n hc zero_lt_one
    (by simpa only [Real.rpow_one] using hint)).1
  have hG_int : Integrable (fun ω ↦ ∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
      (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
        Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω)) P :=
    h1.mono' hsum_m.aestronglyMeasurable
      (.of_forall fun ω ↦ by simp only [Real.rpow_one, Real.norm_eq_abs]; exact le_rfl)
  refine (condExp_comp_dyadicStepSum hH0 hH1 hX hY hXm hYm hXY n hc
    stronglyMeasurable_id hG_int).trans (.of_forall fun ω ↦ ?_)
  simpa only [Pi.zero_apply, id_eq] using integral_id_gaussianReal

/-- Conditional second moment of a finite dyadic step sum of `Y` with `X`-measurable coefficients:
`E[S^2 | X] = ‖dyadicStep n (c X)‖_H^2` almost surely. -/
theorem condExp_sq_dyadicStepSum {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    (n : ℕ) {c : (ℝ≥0 → ℝ) → Fin (2 ^ n) → ℝ} (hc : Measurable c)
    (hint : Integrable
      (fun ω ↦ ‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (fun t ↦ X t ω))‖ ^ 2) P) :
    P[fun ω ↦ (∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
        (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
          Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω)) ^ 2 |
        MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance] =ᵐ[P]
      fun ω ↦ ‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (fun t ↦ X t ω))‖ ^ 2 := by
  have h2 := (integral_abs_rpow_dyadicStepSum hH0 hH1 hX hY hXm hYm hXY n hc two_pos
    (by simpa only [Real.rpow_two] using hint)).1
  have hG_int : Integrable (fun ω ↦ (∑ k : Fin (2 ^ n), c (fun t ↦ X t ω) k *
      (Y ⟨((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
        Y ⟨(k.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω)) ^ 2) P := by
    simpa only [Real.rpow_two, sq_abs] using h2
  refine (condExp_comp_dyadicStepSum hH0 hH1 hX hY hXm hYm hXY n hc
    (by fun_prop : Continuous fun z : ℝ ↦ z ^ 2).stronglyMeasurable hG_int).trans
    (.of_forall fun ω ↦ ?_)
  have hvar := variance_id_gaussianReal (μ := 0)
    (v := (‖FbmSobolevSpace.dyadicStep hH0 hH1 n (c (fun t ↦ X t ω))‖ ^ 2).toNNReal)
  rw [variance_eq_sub (memLp_id_gaussianReal' 2 (by simp))] at hvar
  simp only [id_eq, Pi.pow_apply, integral_id_gaussianReal, zero_pow two_ne_zero, sub_zero,
    Real.coe_toNNReal _ (sq_nonneg _)] at hvar
  exact hvar

end ConditionalGaussianEngine

end Papers.arxiv_2206_12161
