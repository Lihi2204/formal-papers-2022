module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2201_04526.BorelResummation
public import Papers.arxiv_2201_04526.CharacteristicFlow
public import Papers.arxiv_2201_04526.FormalPerturbation
public import Papers.arxiv_2201_04526.LocalGevreyEstimate
import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Example 4: Mixed Characteristic Growth

Formalizes Example 4 (, `project.tex:996-1092`) of `arXiv:2201.04526v4`:

- The normalised `N = 2` system `ℏ ∂_x g_1 = g_1 + ℏ b(x) g_2`, `i ℏ ∂_x g_2 = g_2 + i ℏ a(x)` on
  `ℂ` with `a(x) = exp (-x^4)`, `b(x) = exp (c x^4)` (`c = (-37 + 55 i) / 8`), and characteristic
  eigenvalues `λ_1 = 1`, `λ_2 = -i` (`V_1 = ∂_x`, `V_2 = i ∂_x`).
- Decay and uniform boundedness of `a`, `b`, and `G` along both individual characteristic flows
  `x₀ + t` and `x₀ + i t` for `x₀` in any compact `K ⊂ ℂ` and `t ≥ 0`.
- Exponential blow-up `a((1 + i)t) = exp(4 t^4)` along the mixed ray `(1 + i) t`, proving that no
  common forward-invariant domain containing `0` keeps `G_2` bounded.
- Explicit entire Borel transform continuation `(φ_1, φ_2)`, verification of the Borel-plane PDE
  `(V_2 - ∂_t) φ_2 = 0`, `(V_1 - ∂_t) φ_1 = b φ_2` and formal Borel series expansion.
- The quartic real-part inequality, saddle-point Gaussian asymptotic, and failure of uniform
  (and locally uniform) Borel summability along
  `ℝ₊` on any domain containing `0`.
-/

public section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped BigOperators Complex Interval

namespace Papers.arxiv_2201_04526

open Finset (range)

section Definitions

/-- The coefficient `a(x) = exp (-x ^ 4)` in Example 4 (`project.tex:1000`). -/
@[expose] noncomputable def ex4CoeffA (x : ℂ) : ℂ :=
  Complex.exp (-x ^ 4)

/-- The constant `c = (-37 + 55 i) / 8` in Example 4 (`project.tex:1004`). -/
@[expose] noncomputable def ex4ConstC : ℂ :=
  (-37 + 55 * Complex.I) / 8

/-- The coefficient `b(x) = exp (((-37 + 55 i) / 8) * x ^ 4)` in Example 4 (`project.tex:1002`). -/
@[expose] noncomputable def ex4CoeffB (x : ℂ) : ℂ :=
  Complex.exp (((-37 + 55 * Complex.I) / 8 : ℂ) * x ^ 4)

/-- Characteristic eigenvalues `λ = ![1, -i]` in Example 4 (`project.tex:1010-1015`), so that
`V_1 = ∂_x` and `V_2 = i ∂_x`. -/
@[expose] noncomputable def ex4Lam : Fin 2 → ℂ → ℂ :=
  ![fun _ ↦ (1 : ℂ), fun _ ↦ -Complex.I]

/-- Formal `ℏ`-power-series right-hand side `G_ser` for Example 4: `G_0(x, y) = ![b(x) y_2, i a(x)]`
and `G_{k+1} = 0`. -/
@[expose] noncomputable def ex4GSer : ℕ → ℂ × (Fin 2 → ℂ) → (Fin 2 → ℂ)
  | 0 => fun p ↦ ![ex4CoeffB p.1 * p.2 1, Complex.I * ex4CoeffA p.1]
  | _ + 1 => fun _ ↦ 0

/-- Analytic right-hand side `G_an(x, ℏ, y) = ![b(x) y_2, i a(x)]` for Example 4. -/
@[expose] noncomputable def ex4GAn : ℂ × ℂ × (Fin 2 → ℂ) → (Fin 2 → ℂ) :=
  fun p ↦ ![ex4CoeffB p.1 * p.2.2 1, Complex.I * ex4CoeffA p.1]

/-- Unique formal perturbative solution of the Example 4 normalised system on `ℂ`. -/
noncomputable def ex4FormalSol : ℕ → ℂ → (Fin 2 → ℂ) :=
  normalisedFormalCoeff ex4GSer ex4Lam

/-- Explicit entire Borel continuation `φ_2(x, t) = -i a(x + i t)`. -/
@[expose] noncomputable def ex4Phi2 (x t : ℂ) : ℂ :=
  -Complex.I * ex4CoeffA (x + Complex.I * t)

/-- Explicit entire Borel continuation `φ_1(x, t)`, parametrized on
`[0, 1]` via `u = s t` as `i t ∫_0^1 b(x + (1 - s) t) a(x + (1 - s) t + i s t) ds`. -/
@[expose] noncomputable def ex4Phi1 (x t : ℂ) : ℂ :=
  Complex.I * t *
    ∫ s in (0 : ℝ)..1,
      ex4CoeffB (x + ((1 - s : ℝ) : ℂ) * t) *
        ex4CoeffA (x + ((1 - s : ℝ) : ℂ) * t + Complex.I * (s : ℂ) * t)

/-- Combined vector-valued entire Borel continuation `(φ_1, φ_2)`. -/
@[expose] noncomputable def ex4Phi (p : ℂ × ℂ) : Fin 2 → ℂ :=
  ![ex4Phi1 p.1 p.2, ex4Phi2 p.1 p.2]

/-- Saddle-point phase polynomial `E(s) = c (1 - s)^4 - (1 - s + i s)^4` (`project.tex:1050`). -/
@[expose] noncomputable def ex4E (s : ℂ) : ℂ :=
  ((-37 + 55 * Complex.I) / 8 : ℂ) * (1 - s) ^ 4 - (1 - s + Complex.I * s) ^ 4

@[simp, grind =]
theorem ex4CoeffA_apply (x : ℂ) : ex4CoeffA x = Complex.exp (-x ^ 4) := rfl

@[simp, grind =]
theorem ex4ConstC_eq : ex4ConstC = ((-37 + 55 * Complex.I) / 8 : ℂ) := rfl

@[simp, grind =]
theorem ex4CoeffB_apply (x : ℂ) :
    ex4CoeffB x = Complex.exp (((-37 + 55 * Complex.I) / 8 : ℂ) * x ^ 4) := rfl

@[simp, grind =]
theorem ex4Lam_zero (x : ℂ) : ex4Lam 0 x = 1 := rfl

@[simp, grind =]
theorem ex4Lam_one (x : ℂ) : ex4Lam 1 x = -Complex.I := rfl

@[simp, grind =]
theorem ex4GSer_zero (p : ℂ × (Fin 2 → ℂ)) :
    ex4GSer 0 p = ![ex4CoeffB p.1 * p.2 1, Complex.I * ex4CoeffA p.1] := rfl

@[simp, grind =]
theorem ex4GSer_succ (k : ℕ) (p : ℂ × (Fin 2 → ℂ)) : ex4GSer (k + 1) p = 0 := rfl

@[simp, grind =]
theorem ex4GAn_apply (p : ℂ × ℂ × (Fin 2 → ℂ)) :
    ex4GAn p = ![ex4CoeffB p.1 * p.2.2 1, Complex.I * ex4CoeffA p.1] := rfl

@[simp, grind =]
theorem ex4Phi2_apply (x t : ℂ) : ex4Phi2 x t = -Complex.I * ex4CoeffA (x + Complex.I * t) := rfl

@[simp, grind =]
theorem ex4Phi1_apply (x t : ℂ) :
    ex4Phi1 x t =
      Complex.I * t *
        ∫ s in (0 : ℝ)..1,
          ex4CoeffB (x + ((1 - s : ℝ) : ℂ) * t) *
            ex4CoeffA (x + ((1 - s : ℝ) : ℂ) * t + Complex.I * (s : ℂ) * t) := rfl

@[simp, grind =]
theorem ex4Phi_apply (p : ℂ × ℂ) : ex4Phi p = ![ex4Phi1 p.1 p.2, ex4Phi2 p.1 p.2] := rfl

@[simp, grind =]
theorem ex4E_apply (s : ℂ) :
    ex4E s = ((-37 + 55 * Complex.I) / 8 : ℂ) * (1 - s) ^ 4 - (1 - s + Complex.I * s) ^ 4 := rfl

private lemma ex4CoeffA_differentiable : Differentiable ℂ ex4CoeffA := by
  unfold ex4CoeffA
  fun_prop

private lemma ex4CoeffB_differentiable : Differentiable ℂ ex4CoeffB := by
  unfold ex4CoeffB
  fun_prop

private lemma ex4GSer0_differentiable : Differentiable ℂ (ex4GSer 0) := by
  refine differentiable_pi.mpr fun i ↦ ?_
  fin_cases i
  · have hB : Differentiable ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ ex4CoeffB p.1) :=
      ex4CoeffB_differentiable.comp differentiable_fst
    have hy1 : Differentiable ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ p.2 1) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).differentiable.comp
        differentiable_snd
    exact hB.mul hy1
  · exact (ex4CoeffA_differentiable.comp differentiable_fst).const_mul Complex.I

private lemma hasDerivAt_ex4CoeffA (x : ℂ) :
    HasDerivAt ex4CoeffA (-4 * x ^ 3 * ex4CoeffA x) x := by
  have h1 : HasDerivAt (fun z : ℂ ↦ -z ^ 4) (-4 * x ^ 3) x := by
    have h := (hasDerivAt_pow 4 x).neg
    exact h.congr_deriv (by push_cast; ring)
  exact h1.cexp.congr_deriv (by rw [ex4CoeffA_apply]; ring)

private lemma hasDerivAt_ex4CoeffB (x : ℂ) :
    HasDerivAt ex4CoeffB (4 * ex4ConstC * x ^ 3 * ex4CoeffB x) x := by
  have h1 : HasDerivAt (fun z : ℂ ↦ ex4ConstC * z ^ 4) (4 * ex4ConstC * x ^ 3) x :=
    ((hasDerivAt_pow 4 x).const_mul ex4ConstC).congr_deriv (by push_cast; ring)
  exact h1.cexp.congr_deriv (by rw [ex4CoeffB_apply, ex4ConstC_eq]; ring)

/-- `ex4FormalSol` is the unique formal perturbative solution of the Example 4 normalised system
on `ℂ` (`project.tex:1008-1015`). -/
theorem ex4_unique_formal_solution :
    (∀ k, DifferentiableOn ℂ (ex4GSer k) (Set.univ ×ˢ Set.univ)) ∧
    IsFormalSolution Set.univ (Metric.ball (0 : Fin 2 → ℂ) 1)
      (normalisedFormalSystem ex4GSer ex4Lam) ex4FormalSol ∧
    ∀ g_ser : ℕ → ℂ → (Fin 2 → ℂ),
      IsFormalSolution Set.univ (Metric.ball (0 : Fin 2 → ℂ) 1)
        (normalisedFormalSystem ex4GSer ex4Lam) g_ser →
        ∀ n, Set.EqOn (g_ser n) (ex4FormalSol n) Set.univ := by
  have hlam_diff : ∀ i : Fin 2, DifferentiableOn ℂ (ex4Lam i) Set.univ := fun i ↦ by
    fin_cases i <;> exact differentiableOn_const _
  have hlam_ne : ∀ i : Fin 2, ∀ x ∈ (Set.univ : Set ℂ), ex4Lam i x ≠ 0 := fun i _ _ ↦ by
    fin_cases i
    · exact one_ne_zero
    · exact neg_ne_zero.mpr Complex.I_ne_zero
  have hGser_diff : ∀ k : ℕ, DifferentiableOn ℂ (ex4GSer k) (Set.univ ×ˢ Set.univ) := fun k ↦ by
    cases k with
    | zero => exact ex4GSer0_differentiable.differentiableOn
    | succ k => exact differentiableOn_const 0
  have hGser_ball : ∀ k : ℕ,
      DifferentiableOn ℂ (ex4GSer k) (Set.univ ×ˢ Metric.ball (0 : Fin 2 → ℂ) 1) :=
    fun k ↦ (hGser_diff k).mono (Set.prod_mono Subset.rfl (subset_univ _))
  exact ⟨hGser_diff,
    isFormalSolution_normalisedFormalCoeff isOpen_univ one_pos hlam_diff hlam_ne hGser_ball,
    fun g_ser hg n ↦ eqOn_normalisedFormalCoeff_of_isFormalSolution
      isOpen_univ one_pos hGser_ball hlam_ne hg n⟩

end Definitions

section SeparateTrajectories

/-- Algebraic bound on `Re(γ (x₀ + η t)^4)` for `η ∈ {1, i}` (`project.tex:1019-1020`):
since `η^4 = 1`, `Re(γ (x₀ + η t)^4) = (Re γ) t^4 + O_K(t^3)` uniformly on any compact `K ⊂ ℂ`. -/
theorem ex4_quartic_re_bound {K : Set ℂ} (hK : IsCompact K)
    {η : ℂ} (hη : η = 1 ∨ η = Complex.I) {γ : ℂ} :
    ∃ C_K > (0 : ℝ), ∀ x₀ ∈ K, ∀ t : ℝ, 0 ≤ t →
      |(γ * (x₀ + η * (t : ℂ)) ^ 4).re - γ.re * t ^ 4| ≤ C_K * (t ^ 3 + 1) ∧
      (1 ≤ t → |(γ * (x₀ + η * (t : ℂ)) ^ 4).re - γ.re * t ^ 4| ≤ C_K * t ^ 3) := by
  have hK_bd : ∃ M > (0 : ℝ), ∀ x₀ ∈ K, ‖x₀‖ ≤ M := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun _ hx ↦ False.elim hx⟩
    · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuous_norm.continuousOn
      refine ⟨max M 1, by positivity, fun x hx ↦ ?_⟩
      simpa using (hM x hx).trans (le_max_left M 1)
  obtain ⟨M, hM, hKM⟩ := hK_bd
  have hη4 : η ^ 4 = 1 := by
    rcases hη with rfl | rfl
    · ring
    · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; ring
  have hη_norm : ‖η‖ = 1 := by rcases hη with rfl | rfl <;> simp
  let C_K : ℝ := ‖γ‖ * (4 * M + 6 * M ^ 2 + 4 * M ^ 3 + M ^ 4) + 1
  refine ⟨C_K, by positivity, fun x₀ hx₀ t ht ↦ ?_⟩
  have hpow : (x₀ + η * (t : ℂ)) ^ 4 =
      (t : ℂ) ^ 4 + 4 * η ^ 3 * x₀ * (t : ℂ) ^ 3 + 6 * η ^ 2 * x₀ ^ 2 * (t : ℂ) ^ 2 +
        4 * η * x₀ ^ 3 * (t : ℂ) + x₀ ^ 4 := by
    calc _ = η ^ 4 * (t : ℂ) ^ 4 + 4 * η ^ 3 * x₀ * (t : ℂ) ^ 3 +
          6 * η ^ 2 * x₀ ^ 2 * (t : ℂ) ^ 2 + 4 * η * x₀ ^ 3 * (t : ℂ) + x₀ ^ 4 := by ring
      _ = _ := by rw [hη4, one_mul]
  let rem : ℂ := γ * (4 * η ^ 3 * x₀ * (t : ℂ) ^ 3 + 6 * η ^ 2 * x₀ ^ 2 * (t : ℂ) ^ 2 +
    4 * η * x₀ ^ 3 * (t : ℂ) + x₀ ^ 4)
  have hre_sub : (γ * (x₀ + η * (t : ℂ)) ^ 4).re - γ.re * t ^ 4 = rem.re := by
    have hmul : γ * (x₀ + η * (t : ℂ)) ^ 4 = γ * (t : ℂ) ^ 4 + rem := by
      rw [hpow]; dsimp [rem]; ring
    have hgt : (γ * (t : ℂ) ^ 4).re = γ.re * t ^ 4 := by
      rw [← Complex.ofReal_pow, mul_comm, Complex.re_ofReal_mul, mul_comm]
    rw [hmul, Complex.add_re, hgt, add_sub_cancel_left]
  have hx₀_le : ‖x₀‖ ≤ M := hKM x₀ hx₀
  have hrem_norm : ‖rem‖ ≤
      ‖γ‖ * (4 * M * t ^ 3 + 6 * M ^ 2 * t ^ 2 + 4 * M ^ 3 * t + M ^ 4) := by
    dsimp [rem]; rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg γ)
    calc ‖4 * η ^ 3 * x₀ * (t : ℂ) ^ 3 + 6 * η ^ 2 * x₀ ^ 2 * (t : ℂ) ^ 2 +
            4 * η * x₀ ^ 3 * (t : ℂ) + x₀ ^ 4‖
        ≤ ‖4 * η ^ 3 * x₀ * (t : ℂ) ^ 3‖ + ‖6 * η ^ 2 * x₀ ^ 2 * (t : ℂ) ^ 2‖ +
            ‖4 * η * x₀ ^ 3 * (t : ℂ)‖ + ‖x₀ ^ 4‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
            (norm_add_le _ _) le_rfl)) le_rfl)
      _ = 4 * ‖x₀‖ * t ^ 3 + 6 * ‖x₀‖ ^ 2 * t ^ 2 + 4 * ‖x₀‖ ^ 3 * t + ‖x₀‖ ^ 4 := by
          simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg ht, hη_norm, one_pow, mul_one]
      _ ≤ 4 * M * t ^ 3 + 6 * M ^ 2 * t ^ 2 + 4 * M ^ 3 * t + M ^ 4 := by gcongr
  have h1 : |rem.re| ≤ C_K * (t ^ 3 + 1) := by
    have ht2 : t ^ 2 ≤ t ^ 3 + 1 := by nlinarith [sq_nonneg (t - 1)]
    have ht1 : t ≤ t ^ 3 + 1 := by nlinarith [sq_nonneg (t - 1)]
    have h1_le : 1 ≤ t ^ 3 + 1 := by linarith [pow_nonneg ht 3]
    calc |rem.re| ≤ ‖rem‖ := Complex.abs_re_le_norm rem
      _ ≤ ‖γ‖ * (4 * M * t ^ 3 + 6 * M ^ 2 * t ^ 2 + 4 * M ^ 3 * t + M ^ 4 * 1) := by
          simpa only [mul_one] using hrem_norm
      _ ≤ ‖γ‖ * (4 * M * (t ^ 3 + 1) + 6 * M ^ 2 * (t ^ 3 + 1) +
            4 * M ^ 3 * (t ^ 3 + 1) + M ^ 4 * (t ^ 3 + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg γ)
          have ht3_le : t ^ 3 ≤ t ^ 3 + 1 := by linarith
          gcongr
      _ ≤ C_K * (t ^ 3 + 1) := by dsimp [C_K]; nlinarith [pow_nonneg ht 3]
  refine ⟨hre_sub ▸ h1, fun ht1 ↦ ?_⟩
  rw [hre_sub]
  have ht2 : t ^ 2 ≤ t ^ 3 := by nlinarith
  have ht_le : t ≤ t ^ 3 := by nlinarith
  have h1_le : 1 ≤ t ^ 3 := one_le_pow₀ ht1
  calc |rem.re| ≤ ‖rem‖ := Complex.abs_re_le_norm rem
    _ ≤ ‖γ‖ * (4 * M * t ^ 3 + 6 * M ^ 2 * t ^ 2 + 4 * M ^ 3 * t + M ^ 4 * 1) := by
        simpa only [mul_one] using hrem_norm
    _ ≤ ‖γ‖ * (4 * M * t ^ 3 + 6 * M ^ 2 * t ^ 3 + 4 * M ^ 3 * t ^ 3 + M ^ 4 * t ^ 3) := by
        exact mul_le_mul_of_nonneg_left (by gcongr) (norm_nonneg γ)
    _ ≤ C_K * t ^ 3 := by dsimp [C_K]; nlinarith

private lemma exp_quartic_uniform_bound_and_decay {K : Set ℂ} (hK : IsCompact K)
    {η : ℂ} (hη : η = 1 ∨ η = Complex.I) {γ : ℂ} (hγ : γ.re < 0) :
    (∃ B > (0 : ℝ), ∀ x₀ ∈ K, ∀ t : ℝ, 0 ≤ t →
      ‖Complex.exp (γ * (x₀ + η * (t : ℂ)) ^ 4)‖ ≤ B) ∧
    (∀ ε > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ x₀ ∈ K, ∀ t : ℝ, T ≤ t →
      ‖Complex.exp (γ * (x₀ + η * (t : ℂ)) ^ 4)‖ < ε) := by
  obtain ⟨C_K, _, hbd⟩ := ex4_quartic_re_bound hK hη (γ := γ)
  let T₀ : ℝ := max (2 * C_K / (-γ.re)) 1
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hre_neg : ∀ x₀ ∈ K, ∀ t : ℝ, T₀ ≤ t →
      (γ * (x₀ + η * (t : ℂ)) ^ 4).re ≤ (γ.re / 2) * t ^ 4 := by
    intro x₀ hx₀ t ht
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
    have ht_nonneg : 0 ≤ t := zero_le_one.trans ht1
    have hre_le : (γ * (x₀ + η * (t : ℂ)) ^ 4).re ≤ γ.re * t ^ 4 + C_K * t ^ 3 := by
      linarith [(abs_le.mp ((hbd x₀ hx₀ t ht_nonneg).2 ht1)).2]
    have hCK_le : C_K ≤ (-γ.re / 2) * t := by
      have hdiv : 2 * C_K / (-γ.re) ≤ t := (le_max_left _ _).trans ht
      rw [div_le_iff₀ (neg_pos.mpr hγ)] at hdiv
      linarith
    have hmul : C_K * t ^ 3 ≤ (-γ.re / 2) * t ^ 4 := by
      have := mul_le_mul_of_nonneg_right hCK_le (pow_nonneg ht_nonneg 3)
      linarith [show ((-γ.re / 2) * t) * t ^ 3 = (-γ.re / 2) * t ^ 4 by ring]
    linarith
  have hB_small : ∃ B₁ > (0 : ℝ), ∀ x₀ ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ T₀ →
      ‖Complex.exp (γ * (x₀ + η * (t : ℂ)) ^ 4)‖ ≤ B₁ := by
    refine ⟨Real.exp (C_K * (T₀ ^ 3 + 1)), Real.exp_pos _, fun x₀ hx₀ t ht htT ↦ ?_⟩
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre_le : (γ * (x₀ + η * (t : ℂ)) ^ 4).re ≤ γ.re * t ^ 4 + C_K * (t ^ 3 + 1) := by
      linarith [(abs_le.mp ((hbd x₀ hx₀ t ht).1)).2]
    have hneg_t4 : γ.re * t ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hγ.le (pow_nonneg ht 4)
    have ht3 : t ^ 3 ≤ T₀ ^ 3 := pow_le_pow_left₀ ht htT 3
    nlinarith
  obtain ⟨B₁, _, hB₁_le⟩ := hB_small
  refine ⟨⟨max B₁ 1, by positivity, fun x₀ hx₀ t ht ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · by_cases htT : t ≤ T₀
    · exact (hB₁_le x₀ hx₀ t ht htT).trans (le_max_left _ _)
    · rw [Complex.norm_exp]
      have hexp : Real.exp ((γ * (x₀ + η * (t : ℂ)) ^ 4).re) ≤ 1 :=
        Real.exp_le_one_iff.mpr ((hre_neg x₀ hx₀ t (le_of_not_ge htT)).trans
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg ht 4)))
      exact hexp.trans (le_max_right _ _)
  · have hlim : Tendsto (fun t : ℝ ↦ Real.exp ((γ.re / 2) * t ^ 4)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).const_mul_atTop_of_neg (by linarith))
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max T₀ T₁, le_trans hT₀_pos.le (le_max_left _ _), fun x₀ hx₀ t ht ↦ ?_⟩
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr (hre_neg x₀ hx₀ t ((le_max_left T₀ T₁).trans ht))).trans_lt
      (hT₁ t ((le_max_right T₀ T₁).trans ht))

/-- Both `a` and `b` decay uniformly to `0` and are uniformly bounded along both characteristic
families `x₀ + t` and `x₀ + i t` for `x₀` in any compact `K ⊂ ℂ` (`project.tex:1025`). -/
theorem ex4Coeff_decay_along_trajectories {K : Set ℂ} (hK : IsCompact K)
    {η : ℂ} (hη : η = 1 ∨ η = Complex.I) :
    (∃ B > (0 : ℝ), ∀ x₀ ∈ K, ∀ t : ℝ, 0 ≤ t →
      ‖ex4CoeffA (x₀ + η * (t : ℂ))‖ ≤ B ∧ ‖ex4CoeffB (x₀ + η * (t : ℂ))‖ ≤ B) ∧
    (∀ ε > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ x₀ ∈ K, ∀ t : ℝ, T ≤ t →
      ‖ex4CoeffA (x₀ + η * (t : ℂ))‖ < ε ∧ ‖ex4CoeffB (x₀ + η * (t : ℂ))‖ < ε) := by
  have hγA : ((-1 : ℂ)).re < 0 := by norm_num
  have hγB : (((-37 + 55 * Complex.I) / 8 : ℂ)).re < 0 := by
    have hre : (((-37 + 55 * Complex.I) / 8 : ℂ)).re = -37 / 8 := by
      simp [Complex.div_ofNat_re]
    linarith
  obtain ⟨⟨B_A, hBA, hA_bd⟩, hA_dec⟩ := exp_quartic_uniform_bound_and_decay hK hη hγA
  obtain ⟨⟨B_B, hBB, hB_bd⟩, hB_dec⟩ := exp_quartic_uniform_bound_and_decay hK hη hγB
  have hA_eq : ∀ z : ℂ, ex4CoeffA z = Complex.exp (-1 * z ^ 4) := fun z ↦ by
    rw [ex4CoeffA_apply]; congr 1; ring
  refine ⟨⟨max B_A B_B, lt_of_lt_of_le hBA (le_max_left _ _), fun x₀ hx₀ t ht ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · refine ⟨?_, (hB_bd x₀ hx₀ t ht).trans (le_max_right _ _)⟩
    rw [hA_eq]
    exact (hA_bd x₀ hx₀ t ht).trans (le_max_left _ _)
  · obtain ⟨T_A, hTA, hA⟩ := hA_dec ε hε
    obtain ⟨T_B, hTB, hB⟩ := hB_dec ε hε
    refine ⟨max T_A T_B, le_trans hTA (le_max_left _ _), fun x₀ hx₀ t ht ↦ ?_⟩
    refine ⟨?_, hB x₀ hx₀ t ((le_max_right T_A T_B).trans ht)⟩
    rw [hA_eq]
    exact hA x₀ hx₀ t ((le_max_left T_A T_B).trans ht)

/-- Each individual characteristic field `ex4Lam i` has `Set.univ` as a forward-invariant domain,
with explicit forward flow `x₀ + t` (`i = 0`) and `x₀ + i t` (`i = 1`). -/
theorem ex4_individual_forwardFlow (i : Fin 2) :
    IsForwardInvariantDomain Set.univ (ex4Lam i) Set.univ ∧
      ∀ x₀ : ℂ, ∀ t : ℝ, 0 ≤ t →
        forwardFlow Set.univ (ex4Lam i) Set.univ t x₀ = x₀ + (t : ℂ) * (ex4Lam i x₀)⁻¹ := by
  have hconst : ∃ c : ℂ, ex4Lam i = fun _ ↦ c := by
    fin_cases i
    · exact ⟨1, rfl⟩
    · exact ⟨-Complex.I, rfl⟩
  obtain ⟨c, hc⟩ := hconst
  have hinv : IsForwardInvariantDomain Set.univ (ex4Lam i) Set.univ := by
    rw [hc, isForwardInvariantDomain_const_iff isOpen_univ Subset.rfl]
    intro _ _ _ _; trivial
  refine ⟨hinv, fun x₀ t ht ↦ ?_⟩
  rw [hc]
  exact forwardFlow_const (hc ▸ hinv) trivial ht

/-- Consequently, `ex4GAn` is uniformly bounded along both characteristic trajectories from any
compact `K ⊂ ℂ` for `y` in any fixed bounded polydisc `Metric.ball 0 R` (`project.tex:1026`). -/
theorem ex4GAn_uniform_bound_along_trajectories {K : Set ℂ} (hK : IsCompact K) {R : ℝ}
    (hR : 0 < R) (i : Fin 2) :
    ∃ M > (0 : ℝ), ∀ x₀ ∈ K, ∀ t : ℝ, 0 ≤ t →
      ∀ ℏ : ℂ, ∀ y ∈ Metric.ball (0 : Fin 2 → ℂ) R,
        ‖ex4GAn (forwardFlow Set.univ (ex4Lam i) Set.univ t x₀, ℏ, y)‖ ≤ M := by
  have hη : (ex4Lam i 0)⁻¹ = 1 ∨ (ex4Lam i 0)⁻¹ = Complex.I := by
    fin_cases i
    · left; simp
    · right; simp [inv_neg, Complex.inv_I]
  obtain ⟨B, hB, hbd⟩ := (ex4Coeff_decay_along_trajectories hK hη).1
  refine ⟨max (B * R) B, by positivity, fun x₀ hx₀ t ht ℏ y hy ↦ ?_⟩
  have hflow : forwardFlow Set.univ (ex4Lam i) Set.univ t x₀ =
      x₀ + (ex4Lam i 0)⁻¹ * (t : ℂ) := by
    have h := (ex4_individual_forwardFlow i).2 x₀ t ht
    have hlam : ex4Lam i x₀ = ex4Lam i 0 := by fin_cases i <;> rfl
    rw [h, hlam, mul_comm]
  rw [hflow, ex4GAn_apply, pi_norm_le_iff_of_nonneg (by positivity)]
  have hy_lt : ‖y 1‖ < R :=
    (norm_le_pi_norm y 1).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
  have hAB := hbd x₀ hx₀ t ht
  intro j
  fin_cases j
  · change ‖ex4CoeffB (x₀ + (ex4Lam i 0)⁻¹ * (t : ℂ)) * y 1‖ ≤ max (B * R) B
    rw [norm_mul]
    exact (mul_le_mul hAB.2 hy_lt.le (norm_nonneg _) hB.le).trans (le_max_left _ _)
  · change ‖Complex.I * ex4CoeffA (x₀ + (ex4Lam i 0)⁻¹ * (t : ℂ))‖ ≤ max (B * R) B
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hAB.1.trans (le_max_right _ _)

end SeparateTrajectories

section MixedTrajectoryUnbounded

/-- Along the mixed diagonal ray `(1 + i) t`, `a((1 + i) t) = exp (4 t^4)` (`project.tex:1029`). -/
theorem ex4CoeffA_diag (t : ℝ) :
    ex4CoeffA ((1 + Complex.I) * (t : ℂ)) = Complex.exp (4 * (t : ℂ) ^ 4) ∧
      ‖ex4CoeffA ((1 + Complex.I) * (t : ℂ))‖ = Real.exp (4 * t ^ 4) := by
  have hpow : -((1 + Complex.I) * (t : ℂ)) ^ 4 = 4 * (t : ℂ) ^ 4 := by
    have h1I4 : (1 + Complex.I) ^ 4 = -4 := by
      calc (1 + Complex.I) ^ 4 = ((1 + Complex.I) ^ 2) ^ 2 := by ring
        _ = (2 * Complex.I) ^ 2 := by
            congr 1; calc (1 + Complex.I) ^ 2 = 1 + 2 * Complex.I + Complex.I ^ 2 := by ring
              _ = 2 * Complex.I := by rw [Complex.I_sq]; ring
        _ = 4 * Complex.I ^ 2 := by ring
        _ = -4 := by rw [Complex.I_sq]; ring
    rw [mul_pow, h1I4]; ring
  refine ⟨by rw [ex4CoeffA_apply, hpow], ?_⟩
  rw [ex4CoeffA_apply, hpow, Complex.norm_exp]
  congr 1
  rw [← Complex.ofReal_pow, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- `‖a((1 + i) t)‖ → +∞` as `t → +∞`. -/
theorem ex4CoeffA_diag_tendsto :
    Tendsto (fun t : ℝ ↦ ‖ex4CoeffA ((1 + Complex.I) * (t : ℂ))‖) atTop atTop := by
  simp_rw [fun t ↦ (ex4CoeffA_diag t).2]
  exact Real.tendsto_exp_atTop.comp
    ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).const_mul_atTop (by norm_num))

/-- Any common forward-invariant domain `U` for `ex4Lam` containing `0` contains `(s + i t)` for
all `s, t ≥ 0`, and in particular `(1 + i) t` for all `t ≥ 0` (`project.tex:1028`). -/
theorem ex4_commonForwardInvariant_contains_diag {U : Set ℂ} (h0 : (0 : ℂ) ∈ U)
    (hU : IsCommonForwardInvariantDomain Set.univ ex4Lam U) :
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (s : ℂ) + Complex.I * (t : ℂ) ∈ U) ∧
      (∀ t : ℝ, 0 ≤ t → (1 + Complex.I) * (t : ℂ) ∈ U) := by
  have hinv0 : IsForwardInvariantDomain Set.univ (fun _ ↦ (1 : ℂ)) U := hU.2.2 0
  have hinv1 : IsForwardInvariantDomain Set.univ (fun _ ↦ -Complex.I) U := hU.2.2 1
  rw [isForwardInvariantDomain_const_iff hU.1 hU.2.1] at hinv0 hinv1
  have hmain : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (s : ℂ) + Complex.I * (t : ℂ) ∈ U := by
    intro s t hs ht
    have hs_mem : (s : ℂ) ∈ U := by
      simpa using hinv0 0 h0 s hs
    have hinvI : (-Complex.I)⁻¹ = Complex.I := by rw [inv_neg, Complex.inv_I, neg_neg]
    have hst_mem := hinv1 (s : ℂ) hs_mem t ht
    rw [hinvI, mul_comm (t : ℂ) Complex.I] at hst_mem
    exact hst_mem
  refine ⟨hmain, fun t ht ↦ ?_⟩
  simpa [add_mul, mul_comm Complex.I (t : ℂ)] using hmain t t ht ht

/-- Consequently, `G_2` (and hence `ex4GAn`) is unbounded on every common forward-invariant domain
`U` containing `0` (`project.tex:1029`). -/
theorem ex4_G2_unbounded_on_common_domain {U : Set ℂ} (h0 : (0 : ℂ) ∈ U)
    (hU : IsCommonForwardInvariantDomain Set.univ ex4Lam U) (ℏ : ℂ) (y : Fin 2 → ℂ) :
    ∀ M : ℝ, ∃ x ∈ U, M < ‖ex4GAn (x, ℏ, y) 1‖ := by
  intro M
  obtain ⟨t, ht0, htM⟩ : ∃ t ≥ (0 : ℝ), M < ‖ex4CoeffA ((1 + Complex.I) * (t : ℂ))‖ := by
    obtain ⟨T, hT⟩ :=
      eventually_atTop.mp (ex4CoeffA_diag_tendsto.eventually (eventually_gt_atTop M))
    exact ⟨max T 0, le_max_right _ _, hT (max T 0) (le_max_left _ _)⟩
  refine ⟨(1 + Complex.I) * (t : ℂ),
    (ex4_commonForwardInvariant_contains_diag h0 hU).2 t ht0, ?_⟩
  change M < ‖Complex.I * ex4CoeffA ((1 + Complex.I) * (t : ℂ))‖
  rwa [norm_mul, Complex.norm_I, one_mul]

end MixedTrajectoryUnbounded

section ExplicitBorelContinuation

/-- For real `t : ℝ`, `ex4Phi1 x t` agrees with the unrescaled integral
`i ∫_0^t b(x + t - u) a(x + t - u + i u) du`. -/
theorem ex4Phi1_eq_intervalIntegral_real (x : ℂ) (t : ℝ) :
    ex4Phi1 x (t : ℂ) =
      Complex.I * ∫ u in (0 : ℝ)..t,
        ex4CoeffB (x + ((t - u : ℝ) : ℂ)) *
          ex4CoeffA (x + ((t - u : ℝ) : ℂ) + Complex.I * (u : ℂ)) := by
  let g : ℝ → ℂ := fun u ↦
    ex4CoeffB (x + ((t - u : ℝ) : ℂ)) * ex4CoeffA (x + ((t - u : ℝ) : ℂ) + Complex.I * (u : ℂ))
  have hsub : (t : ℝ) • ∫ s in (0 : ℝ)..1, g (s * t) = ∫ u in (0 : ℝ)..t, g u := by
    have h := intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1) g t
    rwa [zero_mul, one_mul] at h
  have hcongr : (∫ s in (0 : ℝ)..1,
      ex4CoeffB (x + ((1 - s : ℝ) : ℂ) * (t : ℂ)) *
        ex4CoeffA (x + ((1 - s : ℝ) : ℂ) * (t : ℂ) + Complex.I * (s : ℂ) * (t : ℂ))) =
      ∫ s in (0 : ℝ)..1, g (s * t) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [g]
    have h1 : ((t - s * t : ℝ) : ℂ) = ((1 - s : ℝ) : ℂ) * (t : ℂ) := by push_cast; ring
    have h2 : ((s * t : ℝ) : ℂ) = (s : ℂ) * (t : ℂ) := by push_cast; ring
    rw [h1, h2, mul_assoc Complex.I]
  rw [ex4Phi1_apply, hcongr, mul_assoc, ← Complex.real_smul, hsub]

private noncomputable def ex4Kernel (p : ℂ × ℂ) (s : ℝ) : ℂ :=
  ex4CoeffB (p.1 + ((1 - s : ℝ) : ℂ) * p.2) *
    ex4CoeffA (p.1 + ((1 - s : ℝ) : ℂ) * p.2 + Complex.I * (s : ℂ) * p.2)

private noncomputable def ex4KernelX (p : ℂ × ℂ) (s : ℝ) : ℂ :=
  4 * ex4ConstC * (p.1 + ((1 - s : ℝ) : ℂ) * p.2) ^ 3 * ex4Kernel p s +
    (-4) * (p.1 + ((1 - s : ℝ) : ℂ) * p.2 + Complex.I * (s : ℂ) * p.2) ^ 3 * ex4Kernel p s

private noncomputable def ex4KernelT (p : ℂ × ℂ) (s : ℝ) : ℂ :=
  ((1 - s : ℝ) : ℂ) *
      (4 * ex4ConstC * (p.1 + ((1 - s : ℝ) : ℂ) * p.2) ^ 3 * ex4Kernel p s) +
    (((1 - s : ℝ) : ℂ) + Complex.I * (s : ℂ)) *
      ((-4) * (p.1 + ((1 - s : ℝ) : ℂ) * p.2 + Complex.I * (s : ℂ) * p.2) ^ 3 * ex4Kernel p s)

private noncomputable def ex4KernelS (p : ℂ × ℂ) (s : ℝ) : ℂ :=
  (-p.2) * (4 * ex4ConstC * (p.1 + ((1 - s : ℝ) : ℂ) * p.2) ^ 3 * ex4Kernel p s) +
    ((-1 + Complex.I) * p.2) *
      ((-4) * (p.1 + ((1 - s : ℝ) : ℂ) * p.2 + Complex.I * (s : ℂ) * p.2) ^ 3 * ex4Kernel p s)

private lemma hasFDerivAt_ex4Kernel (p : ℂ × ℂ) (s : ℝ) :
    HasFDerivAt (fun q : ℂ × ℂ ↦ ex4Kernel q s)
      (ex4KernelX p s • ContinuousLinearMap.fst ℂ ℂ ℂ +
        ex4KernelT p s • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
  let w₁ : ℂ × ℂ → ℂ := fun q ↦ q.1 + ((1 - s : ℝ) : ℂ) * q.2
  let w₂ : ℂ × ℂ → ℂ := fun q ↦ q.1 + ((1 - s : ℝ) : ℂ) * q.2 + Complex.I * (s : ℂ) * q.2
  have hw₁ : HasFDerivAt w₁
      (ContinuousLinearMap.fst ℂ ℂ ℂ + ((1 - s : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) p :=
    (hasFDerivAt_fst (𝕜 := ℂ)).add ((hasFDerivAt_snd (𝕜 := ℂ)).const_smul ((1 - s : ℝ) : ℂ))
  have hw₂ : HasFDerivAt w₂
      (ContinuousLinearMap.fst ℂ ℂ ℂ +
        (((1 - s : ℝ) : ℂ) + Complex.I * (s : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
    have h3 : HasFDerivAt (fun q : ℂ × ℂ ↦ Complex.I * (s : ℂ) * q.2)
        ((Complex.I * (s : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ) p :=
      (hasFDerivAt_snd (𝕜 := ℂ)).const_smul (Complex.I * (s : ℂ))
    refine (hw₁.add h3).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dt⟩ ↦ ?_)
    simp; ring
  let hB := (hasDerivAt_ex4CoeffB (w₁ p)).hasFDerivAt.comp p hw₁
  let hA := (hasDerivAt_ex4CoeffA (w₂ p)).hasFDerivAt.comp p hw₂
  refine (hB.mul hA).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dt⟩ ↦ ?_)
  simp [ex4KernelX, ex4KernelT, ex4Kernel, w₁, w₂]; ring

private lemma continuous_ex4KernelW1 :
    Continuous (fun q : (ℂ × ℂ) × ℝ ↦ q.1.1 + ((1 - q.2 : ℝ) : ℂ) * q.1.2) :=
  (continuous_fst.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).mul
      (continuous_snd.comp continuous_fst))

private lemma continuous_ex4KernelW2 :
    Continuous (fun q : (ℂ × ℂ) × ℝ ↦
      q.1.1 + ((1 - q.2 : ℝ) : ℂ) * q.1.2 + Complex.I * (q.2 : ℂ) * q.1.2) :=
  continuous_ex4KernelW1.add
    ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
      (continuous_snd.comp continuous_fst))

private lemma continuous_ex4Kernel : Continuous (fun q : (ℂ × ℂ) × ℝ ↦ ex4Kernel q.1 q.2) :=
  (ex4CoeffB_differentiable.continuous.comp continuous_ex4KernelW1).mul
    (ex4CoeffA_differentiable.continuous.comp continuous_ex4KernelW2)

private lemma continuous_ex4KernelX : Continuous (fun q : (ℂ × ℂ) × ℝ ↦ ex4KernelX q.1 q.2) :=
  ((continuous_const.mul (continuous_ex4KernelW1.pow 3)).mul continuous_ex4Kernel).add
    ((continuous_const.mul (continuous_ex4KernelW2.pow 3)).mul continuous_ex4Kernel)

private lemma continuous_ex4KernelT : Continuous (fun q : (ℂ × ℂ) × ℝ ↦ ex4KernelT q.1 q.2) := by
  have hs1 : Continuous (fun q : (ℂ × ℂ) × ℝ ↦ ((1 - q.2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)
  have hs2 : Continuous (fun q : (ℂ × ℂ) × ℝ ↦ ((1 - q.2 : ℝ) : ℂ) + Complex.I * (q.2 : ℂ)) :=
    hs1.add (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  have h1 := hs1.mul
    (((continuous_const (y := 4 * ex4ConstC)).mul (continuous_ex4KernelW1.pow 3)).mul
      continuous_ex4Kernel)
  have h2 := hs2.mul
    (((continuous_const (y := (-4 : ℂ))).mul (continuous_ex4KernelW2.pow 3)).mul
      continuous_ex4Kernel)
  exact h1.add h2

private lemma hasFDerivAt_ex4Int (p₀ : ℂ × ℂ) :
    HasFDerivAt (fun p : ℂ × ℂ ↦ ∫ s in (0 : ℝ)..1, ex4Kernel p s)
      ((∫ s in (0 : ℝ)..1, ex4KernelX p₀ s) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (∫ s in (0 : ℝ)..1, ex4KernelT p₀ s) • ContinuousLinearMap.snd ℂ ℂ ℂ) p₀ := by
  have hF₁ : ContinuousOn (fun q : (ℂ × ℂ) × ℝ ↦ ex4Kernel q.1 q.2)
      (ball p₀ 1 ×ˢ [[(0 : ℝ), 1]]) := continuous_ex4Kernel.continuousOn
  have hF₂ : ∀ s ∈ [[(0 : ℝ), 1]],
      DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ ex4Kernel q s) (ball p₀ 1) :=
    fun s _ q _ ↦ (hasFDerivAt_ex4Kernel q s).differentiableAt.differentiableWithinAt
  have hclm_cont : Continuous (fun c : ℂ × ℂ ↦
      c.1 • ContinuousLinearMap.fst ℂ ℂ ℂ + c.2 • ContinuousLinearMap.snd ℂ ℂ ℂ) :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hF₃ : ContinuousOn (fun q : (ℂ × ℂ) × ℝ ↦ fderiv ℂ (fun r ↦ ex4Kernel r q.2) q.1)
      (ball p₀ 1 ×ˢ [[(0 : ℝ), 1]]) :=
    (hclm_cont.continuousOn.comp (continuous_ex4KernelX.prodMk continuous_ex4KernelT).continuousOn
      (mapsTo_univ _ _)).congr fun q _ ↦ (hasFDerivAt_ex4Kernel q.1 q.2).fderiv
  have hfd := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℂ) (μ := volume) (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hF₁ hF₂ hF₃
  have hint_fd : IntervalIntegrable (fun s : ℝ ↦ fderiv ℂ (fun r ↦ ex4Kernel r s) p₀)
      volume 0 1 :=
    (hF₃.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs ↦ ⟨mem_ball_self one_pos, hs⟩)).intervalIntegrable
  have hval : (∫ s in (0 : ℝ)..1, fderiv ℂ (fun r ↦ ex4Kernel r s) p₀) =
      (∫ s in (0 : ℝ)..1, ex4KernelX p₀ s) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (∫ s in (0 : ℝ)..1, ex4KernelT p₀ s) • ContinuousLinearMap.snd ℂ ℂ ℂ := by
    refine ContinuousLinearMap.ext fun ⟨dx, dt⟩ ↦ ?_
    have h1 := (ContinuousLinearMap.apply ℂ ℂ (dx, dt)).intervalIntegral_comp_comm hint_fd
    change ContinuousLinearMap.apply ℂ ℂ (dx, dt)
        (∫ s in (0 : ℝ)..1, fderiv ℂ (fun r ↦ ex4Kernel r s) p₀) = _
    rw [← h1]
    have hcongr : (∫ s in (0 : ℝ)..1, ContinuousLinearMap.apply ℂ ℂ (dx, dt)
        (fderiv ℂ (fun r ↦ ex4Kernel r s) p₀)) =
        ∫ s in (0 : ℝ)..1, (ex4KernelX p₀ s * dx + ex4KernelT p₀ s * dt) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [(hasFDerivAt_ex4Kernel p₀ s).fderiv]
      simp [smul_eq_mul]
    have hint_X : IntervalIntegrable (fun s : ℝ ↦ ex4KernelX p₀ s) volume 0 1 :=
      (continuous_ex4KernelX.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    have hint_T : IntervalIntegrable (fun s : ℝ ↦ ex4KernelT p₀ s) volume 0 1 :=
      (continuous_ex4KernelT.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    rw [hcongr, intervalIntegral.integral_add (hint_X.mul_const dx) (hint_T.mul_const dt),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    simp [smul_eq_mul]
  rwa [← hval]

private lemma hasDerivAt_s_ex4Kernel (p : ℂ × ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ex4Kernel p u) (ex4KernelS p s) s := by
  let w₁ : ℝ → ℂ := fun u ↦ p.1 + ((1 - u : ℝ) : ℂ) * p.2
  let w₂ : ℝ → ℂ := fun u ↦ p.1 + ((1 - u : ℝ) : ℂ) * p.2 + Complex.I * (u : ℂ) * p.2
  have hw₁ : HasDerivAt w₁ (-p.2) s := by
    have h0 : HasDerivAt (fun u : ℝ ↦ ((1 - u : ℝ) : ℂ)) (-1 : ℂ) s := by
      simpa using ((hasDerivAt_id s).const_sub 1).ofReal_comp
    exact ((h0.mul_const p.2).const_add p.1).congr_deriv (by ring)
  have hw₂ : HasDerivAt w₂ ((-1 + Complex.I) * p.2) s := by
    have h0 : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ) * p.2) (Complex.I * p.2) s :=
      (((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).mul_const p.2).congr_deriv
        (by simp)
    exact (hw₁.add h0).congr_deriv (by ring)
  have hB : HasDerivAt (fun u : ℝ ↦ ex4CoeffB (w₁ u))
      ((4 * ex4ConstC * w₁ s ^ 3 * ex4CoeffB (w₁ s)) * (-p.2)) s := by
    have hc := ((hasDerivAt_ex4CoeffB (w₁ s)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hw₁
    exact hc.congr_deriv (by simp [smul_eq_mul, mul_comm])
  have hA : HasDerivAt (fun u : ℝ ↦ ex4CoeffA (w₂ u))
      ((-4 * w₂ s ^ 3 * ex4CoeffA (w₂ s)) * ((-1 + Complex.I) * p.2)) s := by
    have hc := ((hasDerivAt_ex4CoeffA (w₂ s)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hw₂
    exact hc.congr_deriv (by simp [smul_eq_mul, mul_comm])
  exact (hB.mul hA).congr_deriv (by dsimp [ex4KernelS, ex4Kernel, w₁, w₂]; ring)

/-- `φ_2` is entire on `ℂ × ℂ`. -/
theorem ex4Phi2_differentiable : Differentiable ℂ (Function.uncurry ex4Phi2) := by
  have hfun : Function.uncurry ex4Phi2 =
      fun p : ℂ × ℂ ↦ -Complex.I * ex4CoeffA (p.1 + Complex.I * p.2) := rfl
  rw [hfun]
  exact (ex4CoeffA_differentiable.comp
    (differentiable_fst.add (differentiable_snd.const_mul Complex.I))).const_mul (-Complex.I)

/-- `φ_1` is entire on `ℂ × ℂ`. -/
theorem ex4Phi1_differentiable : Differentiable ℂ (Function.uncurry ex4Phi1) := fun p₀ ↦
  (differentiableAt_snd.const_mul Complex.I).mul (hasFDerivAt_ex4Int p₀).differentiableAt

/-- `(φ_1, φ_2)` is entire on `ℂ × ℂ`. -/
theorem ex4Phi_differentiable : Differentiable ℂ ex4Phi :=
  differentiable_pi.mpr fun i ↦ by
    fin_cases i
    · exact ex4Phi1_differentiable
    · exact ex4Phi2_differentiable

/-- Explicit Borel-plane PDE and initial conditions (`project.tex:1044`):
`(V_2 - ∂_t) φ_2 = 0`, `(V_1 - ∂_t) φ_1 = b φ_2`, `φ_2(x, 0) = -i a(x)`, `φ_1(x, 0) = 0`. -/
theorem ex4Phi_pde_and_init (x t : ℂ) :
    ex4Phi2 x 0 = -Complex.I * ex4CoeffA x ∧
    ex4Phi1 x 0 = 0 ∧
    (ex4Lam 1 x)⁻¹ * deriv (fun u ↦ ex4Phi2 u t) x - deriv (fun w ↦ ex4Phi2 x w) t = 0 ∧
    (ex4Lam 0 x)⁻¹ * deriv (fun u ↦ ex4Phi1 u t) x - deriv (fun w ↦ ex4Phi1 x w) t =
      ex4CoeffB x * ex4Phi2 x t := by
  have hinit2 : ex4Phi2 x 0 = -Complex.I * ex4CoeffA x := by simp
  have hinit1 : ex4Phi1 x 0 = 0 := by simp
  have hderiv_phi2_x :
      HasDerivAt (fun u ↦ ex4Phi2 u t) (-Complex.I * (-4 * (x + Complex.I * t) ^ 3 *
        ex4CoeffA (x + Complex.I * t))) x := by
    have hcomp := (hasDerivAt_ex4CoeffA (x + Complex.I * t)).comp x
      ((hasDerivAt_id x).add_const (Complex.I * t))
    exact (hcomp.const_mul (-Complex.I)).congr_deriv (by ring)
  have hderiv_phi2_t :
      HasDerivAt (fun w ↦ ex4Phi2 x w)
        (-Complex.I * (Complex.I * (-4 * (x + Complex.I * t) ^ 3 *
          ex4CoeffA (x + Complex.I * t)))) t := by
    have hadd : HasDerivAt (fun w : ℂ ↦ x + Complex.I * w) Complex.I t := by
      simpa using ((hasDerivAt_id t).const_mul Complex.I).const_add x
    have hcomp := (hasDerivAt_ex4CoeffA (x + Complex.I * t)).comp t hadd
    exact (hcomp.const_mul (-Complex.I)).congr_deriv (by ring)
  have hpde2 :
      (ex4Lam 1 x)⁻¹ * deriv (fun u ↦ ex4Phi2 u t) x - deriv (fun w ↦ ex4Phi2 x w) t = 0 := by
    rw [ex4Lam_one, inv_neg, Complex.inv_I, neg_neg, hderiv_phi2_x.deriv, hderiv_phi2_t.deriv]
    ring
  let p : ℂ × ℂ := (x, t)
  have hfd_phi1 : HasFDerivAt (Function.uncurry ex4Phi1)
      ((Complex.I * t * (∫ s in (0 : ℝ)..1, ex4KernelX p s)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (Complex.I * (∫ s in (0 : ℝ)..1, ex4Kernel p s) +
          Complex.I * t * (∫ s in (0 : ℝ)..1, ex4KernelT p s)) •
          ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
    have hI : HasFDerivAt (fun q : ℂ × ℂ ↦ Complex.I * q.2)
        (Complex.I • ContinuousLinearMap.snd ℂ ℂ ℂ) p :=
      (hasFDerivAt_snd (𝕜 := ℂ)).const_smul Complex.I
    refine (hI.mul (hasFDerivAt_ex4Int p)).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dt⟩ ↦ ?_)
    simp [p]; ring
  have hderiv_phi1_x :
      HasDerivAt (fun u ↦ ex4Phi1 u t) (Complex.I * t * ∫ s in (0 : ℝ)..1, ex4KernelX p s) x := by
    have hinl : HasFDerivAt (fun u : ℂ ↦ (u, t)) (ContinuousLinearMap.inl ℂ ℂ ℂ) x :=
      hasFDerivAt_prodMk_left x t
    refine (hfd_phi1.comp x hinl).hasDerivAt.congr_deriv ?_
    simp
  have hderiv_phi1_t :
      HasDerivAt (fun w ↦ ex4Phi1 x w)
        (Complex.I * (∫ s in (0 : ℝ)..1, ex4Kernel p s) +
          Complex.I * t * (∫ s in (0 : ℝ)..1, ex4KernelT p s)) t := by
    have hinr : HasFDerivAt (fun w : ℂ ↦ (x, w)) (ContinuousLinearMap.inr ℂ ℂ ℂ) t :=
      hasFDerivAt_prodMk_right x t
    refine (hfd_phi1.comp t hinr).hasDerivAt.congr_deriv ?_
    simp
  have hker_rel : ∀ s : ℝ,
      t * (ex4KernelX p s - ex4KernelT p s) - ex4Kernel p s =
        -(ex4Kernel p s + (s : ℂ) * ex4KernelS p s) := fun s ↦ by
    dsimp [ex4KernelX, ex4KernelT, ex4KernelS, p]; push_cast; ring
  have hint_K : IntervalIntegrable (fun s : ℝ ↦ ex4Kernel p s) volume 0 1 :=
    (continuous_ex4Kernel.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hint_KX : IntervalIntegrable (fun s : ℝ ↦ ex4KernelX p s) volume 0 1 :=
    (continuous_ex4KernelX.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hint_KT : IntervalIntegrable (fun s : ℝ ↦ ex4KernelT p s) volume 0 1 :=
    (continuous_ex4KernelT.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hint_KS : IntervalIntegrable (fun s : ℝ ↦ ex4Kernel p s + (s : ℂ) * ex4KernelS p s)
      volume 0 1 := by
    have heq : (fun s : ℝ ↦ ex4Kernel p s + (s : ℂ) * ex4KernelS p s) =
        fun s : ℝ ↦ ex4Kernel p s - t * (ex4KernelX p s - ex4KernelT p s) := by
      ext s; dsimp [ex4KernelX, ex4KernelT, ex4KernelS, p]; push_cast; ring
    rw [heq]
    exact hint_K.sub ((hint_KX.sub hint_KT).const_mul t)
  have hFTC :
      ∫ s in (0 : ℝ)..1, (ex4Kernel p s + (s : ℂ) * ex4KernelS p s) =
        ex4CoeffB x * ex4CoeffA (x + Complex.I * t) := by
    have hderiv_prod : ∀ s ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun u : ℝ ↦ (u : ℂ) * ex4Kernel p u)
          (ex4Kernel p s + (s : ℂ) * ex4KernelS p s) s := fun s _ ↦
      ((Complex.ofRealCLM.hasDerivAt (x := s)).mul (hasDerivAt_s_ex4Kernel p s)).congr_deriv
        (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod hint_KS]
    simp [ex4Kernel, p]
  have hpde1 :
      (ex4Lam 0 x)⁻¹ * deriv (fun u ↦ ex4Phi1 u t) x - deriv (fun w ↦ ex4Phi1 x w) t =
        ex4CoeffB x * ex4Phi2 x t := by
    rw [ex4Lam_zero, inv_one, one_mul, hderiv_phi1_x.deriv, hderiv_phi1_t.deriv]
    have hsub : (Complex.I * t * (∫ s in (0 : ℝ)..1, ex4KernelX p s)) -
          (Complex.I * (∫ s in (0 : ℝ)..1, ex4Kernel p s) +
            Complex.I * t * (∫ s in (0 : ℝ)..1, ex4KernelT p s)) =
          Complex.I * (t * ((∫ s in (0 : ℝ)..1, ex4KernelX p s) -
            (∫ s in (0 : ℝ)..1, ex4KernelT p s)) - (∫ s in (0 : ℝ)..1, ex4Kernel p s)) := by
      ring
    rw [hsub, ← intervalIntegral.integral_sub hint_KX hint_KT,
      ← intervalIntegral.integral_const_mul t, ← intervalIntegral.integral_sub
        ((hint_KX.sub hint_KT).const_mul t) hint_K]
    have hneg : ∫ s in (0 : ℝ)..1, (t * (ex4KernelX p s - ex4KernelT p s) - ex4Kernel p s) =
        -(∫ s in (0 : ℝ)..1, (ex4Kernel p s + (s : ℂ) * ex4KernelS p s)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ ↦ hker_rel s
    rw [hneg, hFTC, ex4Phi2_apply]
    ring
  exact ⟨hinit2, hinit1, hpde2, hpde1⟩

private lemma partial_x_eq_fderiv {ψ : ℂ × ℂ → ℂ} (hψ : Differentiable ℂ ψ) (x t : ℂ) :
    deriv (fun u ↦ ψ (u, t)) x = fderiv ℂ ψ (x, t) (1, (0 : ℂ)) := by
  have hinl : HasFDerivAt (fun u : ℂ ↦ (u, t)) (ContinuousLinearMap.inl ℂ ℂ ℂ) x :=
    hasFDerivAt_prodMk_left x t
  simpa [Function.comp_def] using ((hψ (x, t)).hasFDerivAt.comp x hinl).hasDerivAt.deriv

private lemma partial_t_eq_fderiv {ψ : ℂ × ℂ → ℂ} (hψ : Differentiable ℂ ψ) (x t : ℂ) :
    deriv (fun w ↦ ψ (x, w)) t = fderiv ℂ ψ (x, t) ((0 : ℂ), 1) := by
  have hinr : HasFDerivAt (fun w : ℂ ↦ (x, w)) (ContinuousLinearMap.inr ℂ ℂ ℂ) t :=
    hasFDerivAt_prodMk_right x t
  simpa [Function.comp_def] using ((hψ (x, t)).hasFDerivAt.comp t hinr).hasDerivAt.deriv

private lemma differentiable_fderiv_eval {ψ : ℂ × ℂ → ℂ} (hψ : Differentiable ℂ ψ) (v : ℂ × ℂ) :
    Differentiable ℂ (fun p : ℂ × ℂ ↦ fderiv ℂ ψ p v) :=
  (ContinuousLinearMap.apply ℂ ℂ v).differentiable.comp fun p ↦
    (hψ.differentiableOn.analyticAt_of_finiteDimensional (z := p)
      (isOpen_univ.mem_nhds trivial)).fderiv.differentiableAt

private lemma differentiable_partial_x {ψ : ℂ × ℂ → ℂ} (hψ : Differentiable ℂ ψ) :
    Differentiable ℂ (fun p : ℂ × ℂ ↦ deriv (fun u ↦ ψ (u, p.2)) p.1) := by
  simpa only [partial_x_eq_fderiv hψ] using differentiable_fderiv_eval hψ (1, (0 : ℂ))

private lemma differentiable_partial_t {ψ : ℂ × ℂ → ℂ} (hψ : Differentiable ℂ ψ) :
    Differentiable ℂ (fun p : ℂ × ℂ ↦ deriv (fun w ↦ ψ (p.1, w)) p.2) := by
  simpa only [partial_t_eq_fderiv hψ] using differentiable_fderiv_eval hψ ((0 : ℂ), 1)

private lemma deriv_partial_comm {ψ : ℂ × ℂ → ℂ} (hψ : Differentiable ℂ ψ) (x t : ℂ) :
    deriv (fun w ↦ deriv (fun u ↦ ψ (u, w)) x) t =
      deriv (fun u ↦ deriv (fun w ↦ ψ (u, w)) t) x := by
  have hψ_an : AnalyticAt ℂ ψ (x, t) :=
    hψ.differentiableOn.analyticAt_of_finiteDimensional (isOpen_univ.mem_nhds trivial)
  have hfd_diff : DifferentiableAt ℂ (fderiv ℂ ψ) (x, t) := hψ_an.fderiv.differentiableAt
  have hinr : HasFDerivAt (fun w : ℂ ↦ (x, w)) (ContinuousLinearMap.inr ℂ ℂ ℂ) t :=
    hasFDerivAt_prodMk_right x t
  have hinl : HasFDerivAt (fun u : ℂ ↦ (u, t)) (ContinuousLinearMap.inl ℂ ℂ ℂ) x :=
    hasFDerivAt_prodMk_left x t
  have hL : deriv (fun w ↦ deriv (fun u ↦ ψ (u, w)) x) t =
      fderiv ℂ (fderiv ℂ ψ) (x, t) ((0 : ℂ), 1) (1, (0 : ℂ)) := by
    simp_rw [partial_x_eq_fderiv hψ]
    have h1 := ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), 0)).hasFDerivAt.comp (x, t)
      hfd_diff.hasFDerivAt).comp t hinr
    simpa [Function.comp_def] using h1.hasDerivAt.deriv
  have hR : deriv (fun u ↦ deriv (fun w ↦ ψ (u, w)) t) x =
      fderiv ℂ (fderiv ℂ ψ) (x, t) (1, (0 : ℂ)) ((0 : ℂ), 1) := by
    simp_rw [partial_t_eq_fderiv hψ]
    have h1 := ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), 1)).hasFDerivAt.comp (x, t)
      hfd_diff.hasFDerivAt).comp x hinl
    simpa [Function.comp_def] using h1.hasDerivAt.deriv
  rw [hL, hR]
  exact hψ_an.contDiffAt.isSymmSndFDerivAt_of_omega ((0 : ℂ), 1) (1, (0 : ℂ))

private lemma iteratedDeriv_partial_x_comm (n : ℕ) :
    ∀ ψ : ℂ × ℂ → ℂ, Differentiable ℂ ψ → ∀ x t : ℂ,
      iteratedDeriv n (fun w ↦ deriv (fun u ↦ ψ (u, w)) x) t =
        deriv (fun u ↦ iteratedDeriv n (fun w ↦ ψ (u, w)) t) x := by
  induction n with
  | zero => intro ψ _ x t; simp
  | succ n ih =>
    intro ψ hψ x t
    let ψ_t : ℂ × ℂ → ℂ := fun p ↦ deriv (fun w ↦ ψ (p.1, w)) p.2
    have hlhs :
        iteratedDeriv (n + 1) (fun w ↦ deriv (fun u ↦ ψ (u, w)) x) t =
          iteratedDeriv n (fun w ↦ deriv (fun u ↦ ψ_t (u, w)) x) t := by
      rw [iteratedDeriv_succ']
      congr 1; ext w; exact deriv_partial_comm hψ x w
    have hrhs :
        deriv (fun u ↦ iteratedDeriv (n + 1) (fun w ↦ ψ (u, w)) t) x =
          deriv (fun u ↦ iteratedDeriv n (fun w ↦ ψ_t (u, w)) t) x := by
      congr 1; ext u; rw [iteratedDeriv_succ']
    rw [hlhs, hrhs]
    exact ih ψ_t (differentiable_partial_t hψ) x t

private lemma formalComposeCoeff_ex4GSer (n : ℕ) (x : ℂ) :
    formalComposeCoeff ex4GSer ex4FormalSol n x 1 = (if n = 0 then Complex.I * ex4CoeffA x else 0) ∧
      formalComposeCoeff ex4GSer ex4FormalSol n x 0 = ex4CoeffB x * ex4FormalSol n x 1 := by
  have htail :
      (∑ k ∈ range n, ((n - (k + 1)).factorial : ℂ)⁻¹ •
        iteratedDeriv (n - (k + 1))
          (fun h : ℂ ↦ ex4GSer (k + 1)
            (x, ∑ j ∈ range (n - (k + 1) + 1), h ^ j • ex4FormalSol j x)) 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      have hz : (fun h : ℂ ↦ ex4GSer (k + 1)
          (x, ∑ j ∈ range (n - (k + 1) + 1), h ^ j • ex4FormalSol j x)) =
          fun _ ↦ (0 : Fin 2 → ℂ) := by
        ext h i; simp
      rw [hz, iteratedDeriv_const, ite_self, smul_zero]
  have hcd : ContDiffAt ℂ n (fun h : ℂ ↦ ex4GSer 0
      (x, ∑ j ∈ range (n + 1), h ^ j • ex4FormalSol j x)) 0 := by
    have hsum_an : AnalyticAt ℂ
        (fun h : ℂ ↦ ∑ j ∈ range (n + 1), h ^ j • ex4FormalSol j x) 0 :=
      Finset.analyticAt_fun_sum _ fun j _ ↦ (analyticAt_id.pow j).smul analyticAt_const
    have hG0_an : AnalyticAt ℂ (ex4GSer 0)
        (x, ∑ j ∈ range (n + 1), (0 : ℂ) ^ j • ex4FormalSol j x) :=
      ex4GSer0_differentiable.differentiableOn.analyticAt_of_finiteDimensional
        (isOpen_univ.mem_nhds trivial)
    exact (hG0_an.comp_of_eq (analyticAt_const.prod hsum_an) rfl).contDiffAt.of_le le_top
  have h1 : formalComposeCoeff ex4GSer ex4FormalSol n x 1 =
      if n = 0 then Complex.I * ex4CoeffA x else 0 := by
    rw [formalComposeCoeff_def, Finset.sum_range_succ', htail, zero_add, Nat.sub_zero,
      Pi.smul_apply, smul_eq_mul]
    have hproj := continuousLinearMap_iteratedDeriv_comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1) hcd
    rw [← ContinuousLinearMap.proj_apply (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1
      (iteratedDeriv n _ 0), ← hproj]
    have hcomp : ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1 ∘
        (fun h : ℂ ↦ ex4GSer 0 (x, ∑ j ∈ range (n + 1), h ^ j • ex4FormalSol j x)) =
        fun _ ↦ Complex.I * ex4CoeffA x := by
      ext h; simp
    rw [hcomp, iteratedDeriv_const]
    cases n <;> simp
  have h0 : formalComposeCoeff ex4GSer ex4FormalSol n x 0 = ex4CoeffB x * ex4FormalSol n x 1 := by
    rw [formalComposeCoeff_def, Finset.sum_range_succ', htail, zero_add, Nat.sub_zero,
      Pi.smul_apply, smul_eq_mul]
    have hproj := continuousLinearMap_iteratedDeriv_comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0) hcd
    rw [← ContinuousLinearMap.proj_apply (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0
      (iteratedDeriv n _ 0), ← hproj]
    let p0 : ℂ → ℂ := fun h ↦ ∑ j ∈ range (n + 1), h ^ j * (ex4CoeffB x * ex4FormalSol j x 1)
    have hcomp : ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 ∘
        (fun h : ℂ ↦ ex4GSer 0 (x, ∑ j ∈ range (n + 1), h ^ j • ex4FormalSol j x)) = p0 := by
      ext h
      simp only [Function.comp_apply, ContinuousLinearMap.proj_apply, ex4GSer_zero,
        Matrix.cons_val_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, p0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hcomp]
    have hp0_deriv : iteratedDeriv n p0 0 =
        (n.factorial : ℂ) * (ex4CoeffB x * ex4FormalSol n x 1) := by
      have hcdj : ∀ j ∈ range (n + 1),
          ContDiffAt ℂ n (fun h : ℂ ↦ h ^ j * (ex4CoeffB x * ex4FormalSol j x 1)) 0 := fun j _ ↦
        ((analyticAt_id.pow j).mul analyticAt_const).contDiffAt.of_le le_top
      rw [show iteratedDeriv n p0 0 =
          ∑ j ∈ range (n + 1), iteratedDeriv n
            (fun h : ℂ ↦ h ^ j * (ex4CoeffB x * ex4FormalSol j x 1)) 0 from
        iteratedDeriv_fun_sum hcdj]
      have hterm : ∀ j ∈ range (n + 1),
          iteratedDeriv n (fun h : ℂ ↦ h ^ j * (ex4CoeffB x * ex4FormalSol j x 1)) 0 =
            if n = j then (n.factorial : ℂ) * (ex4CoeffB x * ex4FormalSol n x 1) else 0 := by
        intro j _
        rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
        split_ifs with hnj
        · subst hnj; rfl
        · simp
      rw [Finset.sum_congr rfl hterm]
      simp_rw [eq_comm (a := n)]
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_range]
    rw [hp0_deriv]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hfac]
  exact ⟨h1, h0⟩

/-- At `t = 0`, the `n`-th `t`-derivative of `ex4Phi` equals `ex4FormalSol (n + 1)`. -/
theorem ex4Phi_iteratedDeriv_eq_formalSol (n : ℕ) (x : ℂ) :
    iteratedDeriv n (fun t ↦ ex4Phi2 x t) 0 = ex4FormalSol (n + 1) x 1 ∧
      iteratedDeriv n (fun t ↦ ex4Phi1 x t) 0 = ex4FormalSol (n + 1) x 0 := by
  induction n generalizing x with
  | zero =>
    have h2 : ex4FormalSol 1 x 1 = -Complex.I * ex4CoeffA x := by
      dsimp [ex4FormalSol]
      rw [normalisedFormalCoeff_succ]
      simp only [normalisedFormalCoeff_zero]
      have hfc := (formalComposeCoeff_ex4GSer 0 x).1
      dsimp [ex4FormalSol] at hfc
      rw [hfc, deriv_const, mul_zero, zero_sub]
      simp
    have h1 : ex4FormalSol 1 x 0 = 0 := by
      dsimp [ex4FormalSol]
      rw [normalisedFormalCoeff_succ]
      simp only [normalisedFormalCoeff_zero]
      have hfc := (formalComposeCoeff_ex4GSer 0 x).2
      dsimp [ex4FormalSol] at hfc
      rw [hfc, normalisedFormalCoeff_zero]
      simp
    simp [h2, h1]
  | succ n ih =>
    have h2_pde : deriv (fun w ↦ ex4Phi2 x w) =
        fun t ↦ Complex.I * deriv (fun u ↦ ex4Phi2 u t) x := by
      ext t
      have hpde := (ex4Phi_pde_and_init x t).2.2.1
      rw [ex4Lam_one, inv_neg, Complex.inv_I, neg_neg] at hpde
      exact (sub_eq_zero.mp hpde).symm
    have h2_step : iteratedDeriv (n + 1) (fun t ↦ ex4Phi2 x t) 0 =
        Complex.I * deriv (fun u ↦ iteratedDeriv n (fun t ↦ ex4Phi2 u t) 0) x := by
      rw [iteratedDeriv_succ', h2_pde, iteratedDeriv_const_mul_field]
      congr 1
      exact iteratedDeriv_partial_x_comm n (Function.uncurry ex4Phi2) ex4Phi2_differentiable x 0
    have h2_eq : iteratedDeriv (n + 1) (fun t ↦ ex4Phi2 x t) 0 = ex4FormalSol (n + 2) x 1 := by
      rw [h2_step]
      have hcongr : deriv (fun u ↦ iteratedDeriv n (fun t ↦ ex4Phi2 u t) 0) x =
          deriv (fun u ↦ ex4FormalSol (n + 1) u 1) x := by
        congr 1; ext u; exact (ih u).1
      rw [hcongr]
      change Complex.I * deriv (fun u ↦ normalisedFormalCoeff ex4GSer ex4Lam (n + 1) u 1) x =
        normalisedFormalCoeff ex4GSer ex4Lam (n + 2) x 1
      rw [normalisedFormalCoeff_succ (n := n + 1)]
      have hfc : formalComposeCoeff ex4GSer (normalisedFormalCoeff ex4GSer ex4Lam) (n + 1) x 1 =
          0 := (formalComposeCoeff_ex4GSer (n + 1) x).1
      rw [hfc]
      simp [inv_neg, Complex.inv_I]
    have h1_pde : deriv (fun w ↦ ex4Phi1 x w) =
        (fun t ↦ deriv (fun u ↦ ex4Phi1 u t) x) - (fun t ↦ ex4CoeffB x * ex4Phi2 x t) := by
      ext t
      have hpde := (ex4Phi_pde_and_init x t).2.2.2
      rw [ex4Lam_zero, inv_one, one_mul] at hpde
      change deriv (fun w ↦ ex4Phi1 x w) t =
        deriv (fun u ↦ ex4Phi1 u t) x - ex4CoeffB x * ex4Phi2 x t
      calc deriv (fun w ↦ ex4Phi1 x w) t
          = deriv (fun u ↦ ex4Phi1 u t) x -
              (deriv (fun u ↦ ex4Phi1 u t) x - deriv (fun w ↦ ex4Phi1 x w) t) := by ring
        _ = deriv (fun u ↦ ex4Phi1 u t) x - ex4CoeffB x * ex4Phi2 x t := by rw [hpde]
    have h1_cdA : ContDiffAt ℂ n (fun t ↦ deriv (fun u ↦ ex4Phi1 u t) x) 0 := by
      have h1d : Differentiable ℂ (fun t ↦ deriv (fun u ↦ ex4Phi1 u t) x) :=
        (differentiable_partial_x ex4Phi1_differentiable).comp
          (differentiable_const x |>.prodMk differentiable_id)
      exact (h1d.differentiableOn.analyticAt_of_finiteDimensional
        (isOpen_univ.mem_nhds trivial)).contDiffAt.of_le le_top
    have h1_cdB : ContDiffAt ℂ n (fun t ↦ ex4CoeffB x * ex4Phi2 x t) 0 := by
      have h2d : Differentiable ℂ (fun t ↦ ex4CoeffB x * ex4Phi2 x t) :=
        (ex4Phi2_differentiable.comp
          (differentiable_const x |>.prodMk differentiable_id)).const_mul _
      exact (h2d.differentiableOn.analyticAt_of_finiteDimensional
        (isOpen_univ.mem_nhds trivial)).contDiffAt.of_le le_top
    have h1_step : iteratedDeriv (n + 1) (fun t ↦ ex4Phi1 x t) 0 =
        deriv (fun u ↦ iteratedDeriv n (fun t ↦ ex4Phi1 u t) 0) x -
          ex4CoeffB x * iteratedDeriv n (fun t ↦ ex4Phi2 x t) 0 := by
      rw [iteratedDeriv_succ', h1_pde, iteratedDeriv_sub h1_cdA h1_cdB,
        iteratedDeriv_const_mul_field]
      congr 1
      exact iteratedDeriv_partial_x_comm n (Function.uncurry ex4Phi1) ex4Phi1_differentiable x 0
    have h1_eq : iteratedDeriv (n + 1) (fun t ↦ ex4Phi1 x t) 0 = ex4FormalSol (n + 2) x 0 := by
      rw [h1_step]
      have hcongr : deriv (fun u ↦ iteratedDeriv n (fun t ↦ ex4Phi1 u t) 0) x =
          deriv (fun u ↦ ex4FormalSol (n + 1) u 0) x := by
        congr 1; ext u; exact (ih u).2
      rw [hcongr, (ih x).1]
      change deriv (fun u ↦ normalisedFormalCoeff ex4GSer ex4Lam (n + 1) u 0) x -
          ex4CoeffB x * normalisedFormalCoeff ex4GSer ex4Lam (n + 1) x 1 =
        normalisedFormalCoeff ex4GSer ex4Lam (n + 2) x 0
      rw [normalisedFormalCoeff_succ (n := n + 1)]
      have hfc : formalComposeCoeff ex4GSer (normalisedFormalCoeff ex4GSer ex4Lam) (n + 1) x 0 =
          ex4CoeffB x * normalisedFormalCoeff ex4GSer ex4Lam (n + 1) x 1 :=
        (formalComposeCoeff_ex4GSer (n + 1) x).2
      rw [hfc, ex4Lam_zero, inv_one, one_mul]
    exact ⟨h2_eq, h1_eq⟩

private lemma ex4Phi1_hasSum_borelSeries (x t : ℂ) :
    HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) * ex4FormalSol (n + 1) x 0)
      (ex4Phi1 x t) := by
  have hdiff1 : Differentiable ℂ (fun z : ℂ ↦ ex4Phi1 x z) :=
    ex4Phi1_differentiable.comp ((differentiable_const x).prodMk differentiable_id)
  refine (Complex.hasSum_taylorSeries_of_entire hdiff1 0 t).congr_fun fun n ↦ ?_
  rw [(ex4Phi_iteratedDeriv_eq_formalSol n x).2, sub_zero]
  generalize ex4FormalSol (n + 1) x 0 = a
  simp only [smul_eq_mul, div_eq_inv_mul]; ring

private lemma ex4Phi2_hasSum_borelSeries (x t : ℂ) :
    HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) * ex4FormalSol (n + 1) x 1)
      (ex4Phi2 x t) := by
  have hdiff2 : Differentiable ℂ (fun z : ℂ ↦ ex4Phi2 x z) := by
    change Differentiable ℂ (fun z : ℂ ↦ -Complex.I * ex4CoeffA (x + Complex.I * z))
    exact (ex4CoeffA_differentiable.comp
      ((differentiable_id.const_mul Complex.I).const_add x)).const_mul (-Complex.I)
  refine (Complex.hasSum_taylorSeries_of_entire hdiff2 0 t).congr_fun fun n ↦ ?_
  rw [(ex4Phi_iteratedDeriv_eq_formalSol n x).1, sub_zero]
  generalize ex4FormalSol (n + 1) x 1 = a
  simp only [smul_eq_mul, div_eq_inv_mul]; ring

/-- The formal Borel transform series `∑ n, (t ^ n / n!) • ex4FormalSol (n + 1) x` converges
everywhere on `ℂ × ℂ` to `ex4Phi (x, t)` (`project.tex:1032-1046`). -/
theorem ex4Phi_hasSum_borelSeries (x t : ℂ) :
    HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) * ex4FormalSol (n + 1) x 0)
      (ex4Phi1 x t) ∧
    HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) * ex4FormalSol (n + 1) x 1)
      (ex4Phi2 x t) ∧
    HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) • ex4FormalSol (n + 1) x)
      (ex4Phi (x, t)) := by
  refine ⟨ex4Phi1_hasSum_borelSeries x t, ex4Phi2_hasSum_borelSeries x t,
    Pi.hasSum.mpr fun i ↦ ?_⟩
  rw [ex4Phi_apply]
  fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul]; exact ex4Phi1_hasSum_borelSeries x t
  · simp only [Pi.smul_apply, smul_eq_mul]; exact ex4Phi2_hasSum_borelSeries x t

end ExplicitBorelContinuation

section PolynomialInequality

/-- For real `R : ℝ`, `φ_1(0, R) = i R ∫_0^1 exp (R^4 E(s)) ds` (`project.tex:1055`). -/
theorem ex4Phi1_zero_real (R : ℝ) :
    ex4Phi1 0 (R : ℂ) =
      Complex.I * (R : ℂ) * ∫ s in (0 : ℝ)..1, Complex.exp ((R : ℂ) ^ 4 * ex4E (s : ℂ)) := by
  rw [ex4Phi1_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [ex4CoeffB_apply, ex4CoeffA_apply, ← Complex.exp_add, ex4E_apply]
  congr 1
  simp only [zero_add, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- Value, first derivative, and second derivative of `E(s)` at `s_0 = 3/5`
(`project.tex:1060-1065`). -/
theorem ex4E_at_three_fifths :
    ex4E (3 / 5 : ℂ) = (9 + 46 * Complex.I) / 125 ∧
    deriv ex4E (3 / 5 : ℂ) = 0 ∧
    deriv (deriv ex4E) (3 / 5 : ℂ) = (-102 + 42 * Complex.I) / 5 := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := by calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hI2]; norm_num
  have hval : ex4E (3 / 5 : ℂ) = (9 + 46 * Complex.I) / 125 := by
    rw [ex4E_apply]; ring_nf; simp only [hI2, hI3, hI4]; ring
  have hd1_fn : ∀ s : ℂ, HasDerivAt ex4E
      (-4 * ((-37 + 55 * Complex.I) / 8 : ℂ) * (1 - s) ^ 3 -
        4 * (-1 + Complex.I) * (1 - s + Complex.I * s) ^ 3) s := by
    intro s
    have h1 : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1 : ℂ) s :=
      ((hasDerivAt_id s).const_sub 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun z : ℂ ↦ 1 - z + Complex.I * z) (-1 + Complex.I) s :=
      (h1.add ((hasDerivAt_id s).const_mul Complex.I)).congr_deriv (by ring)
    exact ((h1.pow 4).const_mul ((-37 + 55 * Complex.I) / 8 : ℂ) |>.sub (h2.pow 4)).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)
  have hd1_eq : deriv ex4E = fun s : ℂ ↦
      -4 * ((-37 + 55 * Complex.I) / 8 : ℂ) * (1 - s) ^ 3 -
        4 * (-1 + Complex.I) * (1 - s + Complex.I * s) ^ 3 :=
    funext fun s ↦ (hd1_fn s).deriv
  have hd1_val : deriv ex4E (3 / 5 : ℂ) = 0 := by
    rw [hd1_eq]; ring_nf; simp only [hI2, hI3, hI4]; ring
  have hd2_fn : ∀ s : ℂ, HasDerivAt (deriv ex4E)
      (12 * ((-37 + 55 * Complex.I) / 8 : ℂ) * (1 - s) ^ 2 -
        12 * (-1 + Complex.I) ^ 2 * (1 - s + Complex.I * s) ^ 2) s := by
    intro s
    rw [hd1_eq]
    have h1 : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1 : ℂ) s :=
      ((hasDerivAt_id s).const_sub 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun z : ℂ ↦ 1 - z + Complex.I * z) (-1 + Complex.I) s :=
      (h1.add ((hasDerivAt_id s).const_mul Complex.I)).congr_deriv (by ring)
    exact (((h1.pow 3).const_mul (-4 * ((-37 + 55 * Complex.I) / 8 : ℂ))).sub
      ((h2.pow 3).const_mul (4 * (-1 + Complex.I)))).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)
  have hd2_val : deriv (deriv ex4E) (3 / 5 : ℂ) = (-102 + 42 * Complex.I) / 5 := by
    rw [(hd2_fn (3 / 5 : ℂ)).deriv]; ring_nf; simp only [hI2, hI3, hI4]; ring
  exact ⟨hval, hd1_val, hd2_val⟩

/-- Exact real-part identity and lower bound  (`project.tex:1069-1074`):
for `s ∈ [0, 1]`,
`Re E(3/5) - Re E(s) = (s - 3/5)^2 (25 s^2 - 390 s + 633) / 40 ≥ (67 / 10) (s - 3/5)^2`. -/
theorem ex4E_re_sub_ineq :
    (∀ s : ℝ,
      (ex4E (3 / 5 : ℂ)).re - (ex4E (s : ℂ)).re =
        (s - 3 / 5) ^ 2 * (25 * s ^ 2 - 390 * s + 633) / 40) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      (67 / 10 : ℝ) * (s - 3 / 5) ^ 2 ≤ (ex4E (3 / 5 : ℂ)).re - (ex4E (s : ℂ)).re) := by
  have hid : ∀ s : ℝ,
      (ex4E (3 / 5 : ℂ)).re - (ex4E (s : ℂ)).re =
        (s - 3 / 5) ^ 2 * (25 * s ^ 2 - 390 * s + 633) / 40 := by
    intro s
    rw [ex4E_at_three_fifths.1, ex4E_apply]
    have hE_re : ((((9 + 46 * Complex.I) / 125 : ℂ)).re) = 9 / 125 := by
      simp [Complex.div_ofNat_re]
    have h1 : (((-37 + 55 * Complex.I) / 8 : ℂ) * (1 - (s : ℂ)) ^ 4).re =
        (-37 / 8 : ℝ) * (1 - s) ^ 4 := by
      have hc : (((-37 + 55 * Complex.I) / 8 : ℂ) * ((1 - s : ℝ) : ℂ) ^ 4).re =
          (((-37 + 55 * Complex.I) / 8 : ℂ)).re * (1 - s) ^ 4 := by
        rw [← Complex.ofReal_pow, mul_comm, Complex.re_ofReal_mul, mul_comm]
      have hcr : (((-37 + 55 * Complex.I) / 8 : ℂ)).re = -37 / 8 := by
        simp [Complex.div_ofNat_re]
      simpa [Complex.ofReal_sub, Complex.ofReal_one, hcr] using hc
    have h2 : ((1 - (s : ℂ) + Complex.I * (s : ℂ)) ^ 4).re =
        (1 - s) ^ 4 - 6 * (1 - s) ^ 2 * s ^ 2 + s ^ 4 := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
      have hI4 : Complex.I ^ 4 = 1 := by calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hI2]; norm_num
      have hexp : (1 - (s : ℂ) + Complex.I * (s : ℂ)) ^ 4 =
          (((1 - s) ^ 4 - 6 * (1 - s) ^ 2 * s ^ 2 + s ^ 4 : ℝ) : ℂ) +
            (((4 * (1 - s) ^ 3 * s - 4 * (1 - s) * s ^ 3 : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring_nf; simp only [hI2, hI3, hI4]; ring
      rw [hexp, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
        add_zero]
    rw [hE_re, Complex.sub_re, h1, h2]
    ring
  refine ⟨hid, fun s hs ↦ ?_⟩
  rw [hid s]
  have hpoly : (67 / 10 : ℝ) ≤ (25 * s ^ 2 - 390 * s + 633) / 40 := by
    have hnonneg : 0 ≤ (1 - s) * (73 - 5 * s) :=
      mul_nonneg (by linarith [hs.2]) (by linarith [hs.2])
    linarith
  exact le_trans (mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)) (le_of_eq (by ring))

end PolynomialInequality

section SaddlePointAndFailureOfBorelSummability

private lemma ex4E_taylor_around_three_fifths (h : ℂ) :
    ex4E (3 / 5 + h) - ex4E (3 / 5) =
      ((-51 + 21 * Complex.I) / 5 : ℂ) * h ^ 2 +
        (9 - 19 * Complex.I) * h ^ 3 +
        ((-5 + 55 * Complex.I) / 8 : ℂ) * h ^ 4 := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := by calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hI2]; norm_num
  simp only [ex4E_apply]; ring_nf; simp only [hI2, hI3, hI4]; ring

private noncomputable def ex4SaddleRescaled (R v : ℝ) : ℂ :=
  Set.indicator (Set.Icc (-3 / 5 * R ^ 2) (2 / 5 * R ^ 2))
    (fun w : ℝ ↦
      Complex.exp ((R : ℂ) ^ 4 * (ex4E (3 / 5 + (w : ℂ) / (R : ℂ) ^ 2) - ex4E (3 / 5)))) v

private lemma ex4Phi1_rescaled_eq {R : ℝ} (hR : 0 < R) :
    (R : ℂ) * Complex.exp (-((R : ℂ) ^ 4 * ((9 + 46 * Complex.I) / 125))) *
        (-Complex.I * ex4Phi1 0 (R : ℂ)) =
      ∫ v : ℝ, ex4SaddleRescaled R v := by
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  rw [ex4Phi1_zero_real R]
  have hconst : (R : ℂ) * Complex.exp (-((R : ℂ) ^ 4 * ((9 + 46 * Complex.I) / 125))) *
      (-Complex.I * (Complex.I * (R : ℂ))) =
      (R : ℂ) ^ 2 * Complex.exp (-((R : ℂ) ^ 4 * ex4E (3 / 5))) := by
    rw [ex4E_at_three_fifths.1]
    calc _ = (R : ℂ) ^ 2 * (-(Complex.I ^ 2)) *
        Complex.exp (-((R : ℂ) ^ 4 * ((9 + 46 * Complex.I) / 125))) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hleft :
      (R : ℂ) * Complex.exp (-((R : ℂ) ^ 4 * ((9 + 46 * Complex.I) / 125))) *
          (-Complex.I * (Complex.I * (R : ℂ) *
            ∫ s in (0 : ℝ)..1, Complex.exp ((R : ℂ) ^ 4 * ex4E (s : ℂ)))) =
        (R : ℂ) ^ 2 *
          ∫ s in (0 : ℝ)..1, Complex.exp ((R : ℂ) ^ 4 * (ex4E (s : ℂ) - ex4E (3 / 5))) := by
    rw [show (R : ℂ) * Complex.exp (-((R : ℂ) ^ 4 * ((9 + 46 * Complex.I) / 125))) *
        (-Complex.I * (Complex.I * (R : ℂ) *
          ∫ s in (0 : ℝ)..1, Complex.exp ((R : ℂ) ^ 4 * ex4E (s : ℂ)))) =
        ((R : ℂ) * Complex.exp (-((R : ℂ) ^ 4 * ((9 + 46 * Complex.I) / 125))) *
          (-Complex.I * (Complex.I * (R : ℂ)))) *
          ∫ s in (0 : ℝ)..1, Complex.exp ((R : ℂ) ^ 4 * ex4E (s : ℂ)) by ring,
      hconst, mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← Complex.exp_add]; congr 1; ring
  rw [hleft]
  have hsub := intervalIntegral.integral_comp_div_add
    (f := fun s : ℝ ↦ Complex.exp ((R : ℂ) ^ 4 * (ex4E (s : ℂ) - ex4E (3 / 5))))
    (a := -3 / 5 * R ^ 2) (b := 2 / 5 * R ^ 2) hR2 (3 / 5 : ℝ)
  have ha_eq : (-3 / 5 * R ^ 2) / R ^ 2 + 3 / 5 = 0 := by field_simp [hR2]; ring
  have hb_eq : (2 / 5 * R ^ 2) / R ^ 2 + 3 / 5 = 1 := by field_simp [hR2]; ring
  rw [ha_eq, hb_eq] at hsub
  have hsmul : (R : ℂ) ^ 2 *
      ∫ s in (0 : ℝ)..1, Complex.exp ((R : ℂ) ^ 4 * (ex4E (s : ℂ) - ex4E (3 / 5))) =
      ∫ v in (-3 / 5 * R ^ 2)..(2 / 5 * R ^ 2),
        Complex.exp ((R : ℂ) ^ 4 * (ex4E (3 / 5 + (v : ℂ) / (R : ℂ) ^ 2) - ex4E (3 / 5))) := by
    rw [← Complex.ofReal_pow, ← Complex.real_smul, ← hsub]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [add_comm (3 / 5 : ℂ) ((v : ℂ) / (R : ℂ) ^ 2)]
  rw [hsmul, intervalIntegral.integral_of_le (by nlinarith [sq_nonneg R] :
    -3 / 5 * R ^ 2 ≤ 2 / 5 * R ^ 2)]
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
    ← MeasureTheory.integral_indicator measurableSet_Icc]
  rfl

/-- Saddle-point Gaussian asymptotic (, `project.tex:1080-1084`):
`R exp (-((9 + 46 i) / 125) R^4) (-i φ_1(0, R)) → √(5 π / (51 - 21 i))` as `R → +∞`. -/
theorem ex4_saddle_asymptotic :
    Tendsto
      (fun R : ℝ ↦
        (R : ℂ) * Complex.exp (-((R : ℂ) ^ 4 * ((9 + 46 * Complex.I) / 125))) *
          (-Complex.I * ex4Phi1 0 (R : ℂ)))
      atTop (𝓝 ((5 * Real.pi / (51 - 21 * Complex.I)) ^ (1 / 2 : ℂ))) := by
  let b : ℂ := (51 - 21 * Complex.I) / 5
  have hb_re : 0 < b.re := by
    have hre : b.re = 51 / 5 := by simp [b, Complex.div_ofNat_re]
    linarith
  have hgauss : ∫ v : ℝ, Complex.exp (-b * (v : ℂ) ^ 2) =
      (5 * Real.pi / (51 - 21 * Complex.I)) ^ (1 / 2 : ℂ) := by
    rw [integral_gaussian_complex hb_re]; congr 1; dsimp [b]; field_simp
  let bound : ℝ → ℝ := fun v ↦ Real.exp (-(67 / 10 : ℝ) * v ^ 2)
  have hF_meas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (ex4SaddleRescaled R) volume := by
    refine eventually_atTop.mpr ⟨1, fun R _ ↦ ?_⟩
    have hcont : Continuous (fun w : ℝ ↦
        Complex.exp ((R : ℂ) ^ 4 * (ex4E (3 / 5 + (w : ℂ) / (R : ℂ) ^ 2) - ex4E (3 / 5)))) := by
      unfold ex4E; fun_prop
    exact hcont.aestronglyMeasurable.indicator measurableSet_Icc
  have h_bound : ∀ᶠ R : ℝ in atTop, ∀ᵐ v : ℝ, ‖ex4SaddleRescaled R v‖ ≤ bound v := by
    refine eventually_atTop.mpr ⟨1, fun R hR1 ↦ Eventually.of_forall fun v ↦ ?_⟩
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    dsimp only [ex4SaddleRescaled, bound]
    by_cases hv : v ∈ Set.Icc (-3 / 5 * R ^ 2) (2 / 5 * R ^ 2)
    · rw [Set.indicator_of_mem hv, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      let s : ℝ := 3 / 5 + v / R ^ 2
      have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR0
      have hs0 : 0 ≤ s := by
        have := (div_le_div_iff_of_pos_right hR2).mpr hv.1
        rw [mul_div_cancel_right₀ _ hR2.ne'] at this; dsimp [s]; linarith
      have hs1 : s ≤ 1 := by
        have := (div_le_div_iff_of_pos_right hR2).mpr hv.2
        rw [mul_div_cancel_right₀ _ hR2.ne'] at this; dsimp [s]; linarith
      have hineq := ex4E_re_sub_ineq.2 s ⟨hs0, hs1⟩
      have hs_eq : (s : ℂ) = 3 / 5 + (v : ℂ) / (R : ℂ) ^ 2 := by dsimp [s]; push_cast; ring
      have hre_eq :
          ((R : ℂ) ^ 4 * (ex4E (3 / 5 + (v : ℂ) / (R : ℂ) ^ 2) - ex4E (3 / 5))).re =
            -(R ^ 4 * ((ex4E (3 / 5 : ℂ)).re - (ex4E (s : ℂ)).re)) := by
        rw [← hs_eq, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.sub_re]; ring
      have hsimp : R ^ 4 * ((67 / 10 : ℝ) * (s - 3 / 5) ^ 2) = (67 / 10 : ℝ) * v ^ 2 := by
        dsimp [s]; field_simp [hR0.ne']; ring
      have hmul := mul_le_mul_of_nonneg_left hineq (pow_nonneg hR0.le 4)
      rw [hre_eq]; linarith
    · rw [Set.indicator_of_notMem hv, norm_zero]; exact (Real.exp_pos _).le
  have h_lim : ∀ᵐ v : ℝ,
      Tendsto (fun R : ℝ ↦ ex4SaddleRescaled R v) atTop
        (𝓝 (Complex.exp (-b * (v : ℂ) ^ 2))) := by
    refine Eventually.of_forall fun v ↦ ?_
    have hpow2 : Tendsto (fun R : ℝ ↦ R ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hev_mem : ∀ᶠ R : ℝ in atTop, v ∈ Set.Icc (-3 / 5 * R ^ 2) (2 / 5 * R ^ 2) := by
      filter_upwards [hpow2.eventually_ge_atTop (-5 / 3 * v),
        hpow2.eventually_ge_atTop (5 / 2 * v)] with R hr1 hr2
      exact ⟨by linarith, by linarith⟩
    let c3 : ℂ := 9 - 19 * Complex.I
    let c4 : ℂ := (-5 + 55 * Complex.I) / 8
    have hpoly : ∀ᶠ R : ℝ in atTop,
        (R : ℂ) ^ 4 * (ex4E (3 / 5 + (v : ℂ) / (R : ℂ) ^ 2) - ex4E (3 / 5)) =
          -b * (v : ℂ) ^ 2 + c3 * (v : ℂ) ^ 3 / (R : ℂ) ^ 2 +
            c4 * (v : ℂ) ^ 4 / (R : ℂ) ^ 4 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
      have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      rw [ex4E_taylor_around_three_fifths ((v : ℂ) / (R : ℂ) ^ 2)]
      have hb_eq : ((-51 + 21 * Complex.I) / 5 : ℂ) = -b := by dsimp [b]; ring
      rw [hb_eq]; dsimp [c3, c4]; field_simp [hR0]
    have h4 : ∀ R : ℝ, |R| ^ 4 = R ^ 4 := fun R ↦ by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    have ht_R2 : Tendsto (fun R : ℝ ↦ ((R : ℂ) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa [Function.comp_def, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          sq_abs] using tendsto_inv_atTop_zero.comp hpow2)
    have ht_R4 : Tendsto (fun R : ℝ ↦ ((R : ℂ) ^ 4)⁻¹) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa [Function.comp_def, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          h4] using tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 4 ≠ 0)))
    have ht_arg : Tendsto
        (fun R : ℝ ↦ -b * (v : ℂ) ^ 2 + c3 * (v : ℂ) ^ 3 / (R : ℂ) ^ 2 +
          c4 * (v : ℂ) ^ 4 / (R : ℂ) ^ 4)
        atTop (𝓝 (-b * (v : ℂ) ^ 2)) := by
      have h1 : Tendsto (fun R : ℝ ↦ c3 * (v : ℂ) ^ 3 / (R : ℂ) ^ 2) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul ht_R2)
      have h2 : Tendsto (fun R : ℝ ↦ c4 * (v : ℂ) ^ 4 / (R : ℂ) ^ 4) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul ht_R4)
      simpa using (tendsto_const_nhds.add h1).add h2
    have hcexp : Tendsto (fun R : ℝ ↦
        Complex.exp ((R : ℂ) ^ 4 * (ex4E (3 / 5 + (v : ℂ) / (R : ℂ) ^ 2) - ex4E (3 / 5))))
        atTop (𝓝 (Complex.exp (-b * (v : ℂ) ^ 2))) :=
      (Complex.continuous_exp.continuousAt.tendsto.comp ht_arg).congr'
        (hpoly.mono fun R hR ↦ by dsimp only [Function.comp_def]; rw [hR])
    exact hcexp.congr' (hev_mem.mono fun R hR ↦ by
      simp only [ex4SaddleRescaled, Set.indicator_of_mem hR])
  have hint_lim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas
    h_bound (integrable_exp_neg_mul_sq (by norm_num)) h_lim
  rw [hgauss] at hint_lim
  exact hint_lim.congr' (eventually_atTop.mpr ⟨1, fun R hR1 ↦
    (ex4Phi1_rescaled_eq (zero_lt_one.trans_le hR1)).symm⟩)

/-- Saddle-point superexponential lower bound (`project.tex:1086`):
`∃ c₀ > 0, ∃ R₀ > 0, ∀ R ≥ R₀, c₀ * R⁻¹ * exp ((9 / 125) R^4) ≤ ‖φ_1(0, R)‖`. -/
theorem ex4Phi1_saddle_lower_bound :
    ∃ c₀ > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R : ℝ, R₀ ≤ R →
      c₀ * R⁻¹ * Real.exp ((9 / 125 : ℝ) * R ^ 4) ≤ ‖ex4Phi1 0 (R : ℂ)‖ := by
  let b : ℂ := (51 - 21 * Complex.I) / 5
  let L : ℂ := (5 * Real.pi / (51 - 21 * Complex.I)) ^ (1 / 2 : ℂ)
  have hb_re : 0 < b.re := by
    have hre : b.re = 51 / 5 := by simp [b, Complex.div_ofNat_re]
    linarith
  have hL_sq : L ^ 2 = 5 * Real.pi / (51 - 21 * Complex.I) := by
    have h1 := integral_gaussian_sq_complex hb_re
    rw [integral_gaussian_complex hb_re] at h1
    have hpi : (Real.pi / b : ℂ) = 5 * Real.pi / (51 - 21 * Complex.I) := by
      dsimp [b]; field_simp
    rwa [hpi] at h1
  have hL_ne : L ≠ 0 := by
    intro h0
    have hsq0 : L ^ 2 = 0 := by simp [h0]
    rw [hL_sq] at hsq0
    have hden : (51 - 21 * Complex.I : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; norm_num at this
    exact div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      hden hsq0
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL_ne
  let c₀ : ℝ := ‖L‖ / 2
  have hc₀ : 0 < c₀ := half_pos hL_pos
  have hnorm_lim : Tendsto
      (fun R : ℝ ↦ ‖(R : ℂ) * Complex.exp (-((R : ℂ) ^ 4 * ((9 + 46 * Complex.I) / 125))) *
        (-Complex.I * ex4Phi1 0 (R : ℂ))‖)
      atTop (𝓝 ‖L‖) :=
    continuous_norm.continuousAt.tendsto.comp ex4_saddle_asymptotic
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hnorm_lim.eventually (lt_mem_nhds (half_lt_self hL_pos)))
  let R₀ : ℝ := max R₁ 1
  refine ⟨c₀, hc₀, R₀, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).trans_le hR
  have hc₀_le := (hR₁ R ((le_max_left R₁ 1).trans hR)).le
  have hnorm_eq :
      ‖(R : ℂ) * Complex.exp (-((R : ℂ) ^ 4 * ((9 + 46 * Complex.I) / 125))) *
          (-Complex.I * ex4Phi1 0 (R : ℂ))‖ =
        R * Real.exp (-((9 / 125 : ℝ) * R ^ 4)) * ‖ex4Phi1 0 (R : ℂ)‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      norm_neg, Complex.norm_I, one_mul, Complex.norm_exp]
    congr 2
    have h1 : (-((R : ℂ) ^ 4 * ((9 + 46 * Complex.I) / 125))) =
        ((R ^ 4 : ℝ) : ℂ) * (-((9 + 46 * Complex.I) / 125 : ℂ)) := by push_cast; ring
    have h2 : (-((9 + 46 * Complex.I) / 125 : ℂ)).re = -(9 / 125 : ℝ) := by
      simp [Complex.neg_re, Complex.div_ofNat_re]
    rw [h1, Complex.re_ofReal_mul, h2]; ring
  rw [hnorm_eq] at hc₀_le
  have hpos_factor : 0 < R * Real.exp (-((9 / 125 : ℝ) * R ^ 4)) := by positivity
  have hdiv : c₀ / (R * Real.exp (-((9 / 125 : ℝ) * R ^ 4))) ≤ ‖ex4Phi1 0 (R : ℂ)‖ :=
    (div_le_iff₀' hpos_factor).mpr hc₀_le
  have heq_lhs : c₀ / (R * Real.exp (-((9 / 125 : ℝ) * R ^ 4))) =
      c₀ * R⁻¹ * Real.exp ((9 / 125 : ℝ) * R ^ 4) := by
    rw [Real.exp_neg]; field_simp [hR_pos.ne']
  rwa [← heq_lhs]

/-- Failure of uniform Borel summability along `ℝ₊` on any set `U` containing `0`
(`project.tex:1031, 1087`): neither the first coordinate nor the vector formal solution
`ex4FormalSol` is uniformly Borel summable on `U`. -/
theorem ex4_not_uniformlyBorelSummable_of_zero_mem {U : Set ℂ} (h0 : (0 : ℂ) ∈ U) :
    ¬ IsUniformlyBorelSummable U (fun n x ↦ ex4FormalSol n x 0) ∧
      ¬ IsUniformlyBorelSummable U ex4FormalSol := by
  have hcoord : ¬ IsUniformlyBorelSummable U (fun n x ↦ ex4FormalSol n x 0) := by
    intro hsum
    rw [isUniformlyBorelSummable_iff, isUniformlyBorelSummableDir_iff] at hsum
    obtain ⟨ε, hε, D, _, K, _, φ, hφ_diff, hφ_exp, r, hr, _, hφ_lim⟩ := hsum
    have hphi1_diff : DifferentiableOn ℂ (Function.uncurry ex4Phi1) (U ×ˢ rayTube 0 1) :=
      ex4Phi1_differentiable.differentiableOn
    have hphi1_lim : ∀ x ∈ U, ∀ t ∈ ball (0 : ℂ) 1,
        Tendsto (fun N ↦ ∑ n ∈ range N, (t ^ n / (n.factorial : ℂ)) • ex4FormalSol (n + 1) x 0)
          atTop (𝓝 (Function.uncurry ex4Phi1 (x, t))) := fun x _ t _ ↦ by
      simpa [Function.uncurry, smul_eq_mul] using (ex4Phi_hasSum_borelSeries x t).1.tendsto_sum_nat
    have hφ_pt : ∀ x ∈ U, ∀ t ∈ ball (0 : ℂ) r,
        Tendsto (fun N ↦ ∑ n ∈ range N, (t ^ n / (n.factorial : ℂ)) • ex4FormalSol (n + 1) x 0)
          atTop (𝓝 (φ (x, t))) := fun x hx t ht ↦
      hφ_lim.tendsto_at ⟨hx, ht⟩
    have heq := borelAnalyticContinuation_eqOn_of_tendsto (θ := 0)
      (c := fun n x ↦ ex4FormalSol n x 0) hε one_pos hr one_pos hφ_diff hphi1_diff
      hφ_pt hphi1_lim
    obtain ⟨c₀, hc₀, R₀, _, hlow⟩ := ex4Phi1_saddle_lower_bound
    let R : ℝ := max (max R₀ 1) (max (14 * (|K| + 1)) (2 * (max (D / c₀) 0 + 1)))
    have hR1 : 1 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    have hR_mem : (R : ℂ) ∈ rayTube 0 (min ε 1) := by
      simpa using ray_mem_rayTube (θ := 0) (lt_min hε one_pos) hR_pos.le
    have hbd : c₀ * R⁻¹ * Real.exp ((9 / 125 : ℝ) * R ^ 4) ≤ D * Real.exp (K * R) := by
      have hup := hφ_exp 0 h0 (R : ℂ) (rayTube_mono (min_le_left _ _) hR_mem)
      rw [heq 0 h0 (R : ℂ) hR_mem, Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at hup
      exact (hlow R ((le_max_left R₀ 1).trans (le_max_left _ _))).trans hup
    have hK_le : 14 * (|K| + 1) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have hR3 : 14 * (|K| + 1) ≤ R ^ 3 := hK_le.trans (by nlinarith [sq_nonneg R, hR1])
    have hexp_arg : K * R + R ≤ (9 / 125 : ℝ) * R ^ 4 := by
      have hKR : K ≤ |K| := le_abs_self K
      have hK1 : K + 1 ≤ (9 / 125 : ℝ) * R ^ 3 := by linarith
      have hsub : (K + 1) * R ≤ ((9 / 125 : ℝ) * R ^ 3) * R :=
        mul_le_mul_of_nonneg_right hK1 hR_pos.le
      linarith [show ((9 / 125 : ℝ) * R ^ 3) * R = (9 / 125 : ℝ) * R ^ 4 by ring]
    have hexp_ge : R ^ 2 / 2 < Real.exp R := by
      have hsum3 := Real.sum_le_exp_of_nonneg hR_pos.le 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum3
      norm_num at hsum3; linarith
    have hD_le : 2 * (max (D / c₀) 0 + 1) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have hDR : D / c₀ * R < R ^ 2 / 2 := by
      have h1 : max (D / c₀) 0 + 1 ≤ R / 2 := by linarith
      nlinarith [le_max_left (D / c₀) 0]
    have hDR_exp : D / c₀ * R < Real.exp R := hDR.trans hexp_ge
    have h1 : D * R < c₀ * Real.exp R := by
      have hdiv : D * R / c₀ < Real.exp R := by
        linarith [show D * R / c₀ = D / c₀ * R by ring]
      simpa [mul_comm (Real.exp R) c₀] using (div_lt_iff₀ hc₀).mp hdiv
    have h3 : D * R * Real.exp (K * R) < c₀ * Real.exp R * Real.exp (K * R) :=
      mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
    have h4 : c₀ * Real.exp (R + K * R) ≤ c₀ * Real.exp ((9 / 125 : ℝ) * R ^ 4) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_comm R (K * R) ▸ hexp_arg)) hc₀.le
    rw [Real.exp_add] at h4
    have hlt : D * R * Real.exp (K * R) < c₀ * Real.exp ((9 / 125 : ℝ) * R ^ 4) := by linarith
    have hdiv_r := div_lt_div_of_pos_right hlt hR_pos
    have hl : D * R * Real.exp (K * R) / R = D * Real.exp (K * R) := by field_simp [hR_pos.ne']
    have hr' : c₀ * Real.exp ((9 / 125 : ℝ) * R ^ 4) / R =
        c₀ * R⁻¹ * Real.exp ((9 / 125 : ℝ) * R ^ 4) := by field_simp [hR_pos.ne']
    linarith
  exact ⟨hcoord, fun h ↦ hcoord (h.pi_coord 0)⟩

/-- On any open set `U ⊆ ℂ` containing `0`, `ex4FormalSol` is not locally uniformly Borel
summable along `ℝ₊`. -/
theorem ex4_not_locallyUniformlyBorelSummable_of_zero_mem {U : Set ℂ} (hU : IsOpen U)
    (h0 : (0 : ℂ) ∈ U) :
    ¬ IsLocallyUniformlyBorelSummable U ex4FormalSol := by
  intro hloc
  rw [isLocallyUniformlyBorelSummable_iff, isLocallyUniformlyBorelSummableDir_iff] at hloc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  have hcb_sub : Metric.closedBall (0 : ℂ) (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  let U₀ : Set ℂ := Metric.ball (0 : ℂ) (r / 2)
  have hU₀_cl : closure U₀ = Metric.closedBall (0 : ℂ) (r / 2) :=
    closure_ball 0 (half_pos hr).ne'
  have hsum := hloc U₀ Metric.isOpen_ball (by rw [hU₀_cl]; exact isCompact_closedBall 0 (r / 2))
    (by rw [hU₀_cl]; exact hcb_sub)
  rw [← isUniformlyBorelSummable_iff] at hsum
  exact (ex4_not_uniformlyBorelSummable_of_zero_mem (Metric.mem_ball_self (half_pos hr))).2 hsum

end SaddlePointAndFailureOfBorelSummability

end Papers.arxiv_2201_04526

