module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio I. López, Leandro P. R. Pimentel,
   "On the two-point function of the one-dimensional KPZ equation", arXiv:2208.14987 (v1),
   https://arxiv.org/abs/2208.14987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2208_14987.Defs

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Malliavin Calculus Rules and Malliavin Derivative of KPZ Height

Malliavin calculus differentiation rules, Gaussian integration by parts (`Eq. (2.2)`),
quenched polymer endpoint $L^2(\mathbb{R})$ representations, and the Malliavin derivative of the
Cole–Hopf KPZ height function (`Eq. (2.4)`) for `arXiv:2208.14987v1` (*On the two-point function
of the one-dimensional KPZ equation* by Sergio I. López and Leandro P. R. Pimentel).

## Main declarations

* `malliavinDeriv_isonormal`, `malliavinDeriv_twoSidedWiener`: Malliavin derivative of isonormal
  and two-sided Brownian observables (`Eq. (2.1)`, `\label{MalDer}`).
* `malliavinDeriv_const`, `malliavinDeriv_const_mul`, `malliavinDeriv_add`,
  `malliavinDeriv_neg`, `malliavinDeriv_sub`, `malliavinDeriv_comp_two`: linearity and smooth
  two-variable chain rule for `malliavinDeriv`.
* `integral_mul_isonormal_eq_integral_inner_malliavinDeriv`: Gaussian integration by parts
  formula (`Eq. (2.2)`, `\label{IP}`).
* `memLp_quenchedSignedIndicator`, `quenchedSignedIndicatorLp`, `coeFn_quenchedSignedIndicatorLp`,
  `inner_quenchedSignedIndicatorLp_eq`: $L^2(\mathbb{R})$ representation of
  $u \mapsto E_{x,t}[\mathbf{1}_Y(u)]$.
* `hasDerivAt_kpzHeight_shift`, `malliavinDeriv_kpzHeight`: directional shift derivative and
  Malliavin derivative $D(h_t(x))(u) = \sigma E_{x,t}[\mathbf{1}_Y(u)]$ (`Eq. (2.4)`,
  `\label{DerKPZ}`).

## Source correspondence

* `KPZEqTwoPtV2.tex` (`arXiv:2208.14987v1`):
  - Eq. `(2.1)` (`\label{MalDer}`): `malliavinDeriv_isonormal`, `malliavinDeriv_twoSidedWiener`.
  - Eq. `(2.2)` (`\label{IP}`): `integral_mul_isonormal_eq_integral_inner_malliavinDeriv`.
  - Eq. `(2.4)` (`\label{DerKPZ}`): `malliavinDeriv_kpzHeight`.
-/

public section

namespace Papers.arxiv_2208_14987

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Malliavin Derivative Rules and Gaussian Integration by Parts -/

section MalliavinRules

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Malliavin derivative of an isonormal Gaussian observable `I k` is `k` (Eq. `(2.1)`). -/
theorem malliavinDeriv_isonormal [MeasurableSpace Ω]
    {I : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} {τ : H → Ω → Ω}
    (hτ : IsCameronMartinShift I P τ) (k : H) (ω : Ω) : malliavinDeriv τ (I k) ω = k :=
  malliavinDeriv_eq_of_hasDerivAt fun h ↦ by
    rw [show (fun ε : ℝ ↦ I k (τ (ε • h) ω)) = fun ε : ℝ ↦ I k ω + inner ℝ k h * ε from
      funext fun ε ↦ by rw [hτ.shift_isonormal (ε • h) k ω, inner_smul_right, mul_comm]]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (inner ℝ k h)).const_add (I k ω)

/-- Malliavin derivative of `twoSidedWiener I y` is `signedIndicatorLp y`. -/
theorem malliavinDeriv_twoSidedWiener [MeasurableSpace Ω]
    {I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {τ : Lp ℝ 2 (volume : Measure ℝ) → Ω → Ω}
    (hτ : IsCameronMartinShift I P τ) (y : ℝ) (ω : Ω) :
    malliavinDeriv τ (twoSidedWiener I y) ω = signedIndicatorLp y :=
  malliavinDeriv_isonormal hτ (signedIndicatorLp y) ω

/-- Malliavin derivative of a constant random variable is zero. -/
theorem malliavinDeriv_const (τ : H → Ω → Ω) (c : ℝ) (ω : Ω) :
    malliavinDeriv τ (fun _ : Ω ↦ c) ω = 0 :=
  malliavinDeriv_eq_of_hasDerivAt fun _ ↦ by rw [inner_zero_left]; exact hasDerivAt_const 0 c

/-- Constant-multiple rule for `malliavinDeriv`. -/
theorem malliavinDeriv_const_mul {τ : H → Ω → Ω} {F : Ω → ℝ} {ω : Ω} {G : H} (c : ℝ)
    (hF : ∀ h : H, HasDerivAt (fun ε : ℝ ↦ F (τ (ε • h) ω)) (inner ℝ G h) 0) :
    malliavinDeriv τ (fun ω ↦ c * F ω) ω = c • G :=
  malliavinDeriv_eq_of_hasDerivAt fun h ↦ by rw [real_inner_smul_left]; exact (hF h).const_mul c

/-- Addition rule for `malliavinDeriv`. -/
theorem malliavinDeriv_add {τ : H → Ω → Ω} {F₁ F₂ : Ω → ℝ} {ω : Ω} {G₁ G₂ : H}
    (hF₁ : ∀ h : H, HasDerivAt (fun ε : ℝ ↦ F₁ (τ (ε • h) ω)) (inner ℝ G₁ h) 0)
    (hF₂ : ∀ h : H, HasDerivAt (fun ε : ℝ ↦ F₂ (τ (ε • h) ω)) (inner ℝ G₂ h) 0) :
    malliavinDeriv τ (fun ω ↦ F₁ ω + F₂ ω) ω = G₁ + G₂ :=
  malliavinDeriv_eq_of_hasDerivAt fun h ↦ by rw [inner_add_left]; exact (hF₁ h).add (hF₂ h)

/-- Negation rule for `malliavinDeriv`. -/
theorem malliavinDeriv_neg {τ : H → Ω → Ω} {F : Ω → ℝ} {ω : Ω} {G : H}
    (hF : ∀ h : H, HasDerivAt (fun ε : ℝ ↦ F (τ (ε • h) ω)) (inner ℝ G h) 0) :
    malliavinDeriv τ (fun ω ↦ -F ω) ω = -G :=
  malliavinDeriv_eq_of_hasDerivAt fun h ↦ by rw [inner_neg_left]; exact (hF h).neg

/-- Subtraction rule for `malliavinDeriv`. -/
theorem malliavinDeriv_sub {τ : H → Ω → Ω} {F₁ F₂ : Ω → ℝ} {ω : Ω} {G₁ G₂ : H}
    (hF₁ : ∀ h : H, HasDerivAt (fun ε : ℝ ↦ F₁ (τ (ε • h) ω)) (inner ℝ G₁ h) 0)
    (hF₂ : ∀ h : H, HasDerivAt (fun ε : ℝ ↦ F₂ (τ (ε • h) ω)) (inner ℝ G₂ h) 0) :
    malliavinDeriv τ (fun ω ↦ F₁ ω - F₂ ω) ω = G₁ - G₂ :=
  malliavinDeriv_eq_of_hasDerivAt fun h ↦ by rw [inner_sub_left]; exact (hF₁ h).sub (hF₂ h)

/-- Smooth two-variable chain rule for `malliavinDeriv`. -/
theorem malliavinDeriv_comp_two {τ : H → Ω → Ω} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) {X₁ X₂ : Ω → ℝ} {ω : Ω} {G₁ G₂ : H}
    (hτ0 : τ 0 ω = ω)
    (hX₁ : ∀ h : H, HasDerivAt (fun ε : ℝ ↦ X₁ (τ (ε • h) ω)) (inner ℝ G₁ h) 0)
    (hX₂ : ∀ h : H, HasDerivAt (fun ε : ℝ ↦ X₂ (τ (ε • h) ω)) (inner ℝ G₂ h) 0) :
    malliavinDeriv τ (fun ω ↦ f (X₁ ω) (X₂ ω)) ω = deriv (fun u : ℝ ↦ f u (X₂ ω)) (X₁ ω) • G₁ +
        deriv (fun v : ℝ ↦ f (X₁ ω) v) (X₂ ω) • G₂ := by
  refine malliavinDeriv_eq_of_hasDerivAt fun h ↦ ?_
  set x₁ : ℝ := X₁ ω; set x₂ : ℝ := X₂ ω
  have hfd := (hf.differentiable one_ne_zero (x₁, x₂)).hasFDerivAt
  have fd₁ :=
    ((hasDerivAt_id x₁).hasFDerivAt.prodMk (hasDerivAt_const x₁ x₂).hasFDerivAt).hasDerivAt
  have fd₂ :=
    ((hasDerivAt_const x₂ x₁).hasFDerivAt.prodMk (hasDerivAt_id x₂).hasFDerivAt).hasDerivAt
  have hd₁ := (hfd.comp_hasDerivAt x₁ fd₁).deriv; have hd₂ := (hfd.comp_hasDerivAt x₂ fd₂).deriv
  have h0 : (X₁ (τ ((0 : ℝ) • h) ω), X₂ (τ ((0 : ℝ) • h) ω)) = (x₁, x₂) := by simp [x₁, x₂, hτ0]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul] at hd₁ hd₂
  have hpair : (inner ℝ G₁ h, inner ℝ G₂ h) =
      inner ℝ G₁ h • ((1 : ℝ), (0 : ℝ)) + inner ℝ G₂ h • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hcomp := ((h0 ▸ hfd).comp (0 : ℝ) ((hX₁ h).prodMk (hX₂ h))).hasDerivAt
  refine hcomp.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [h0, hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hd₁, ← hd₂,
    inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [Function.comp_def, Function.uncurry, id_eq]; ring

omit [CompleteSpace H] in
/-- A `P`-`AEStronglyMeasurable` function composed with a Cameron–Martin shift `τ k` remains
`P`-`AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_shift_comp [MeasurableSpace Ω]
    {I : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} {τ : H → Ω → Ω}
    (hτ : IsCameronMartinShift I P τ) {X : Ω → ℝ} (hX : AEStronglyMeasurable X P) (k : H) :
    AEStronglyMeasurable (fun ω ↦ X (τ k ω)) P := by
  classical
  rcases hX with ⟨X₀, hX₀, hXeq⟩; let ind : Ω → ℝ := fun ω ↦ if X ω = X₀ ω then 0 else 1
  have hind_ae : ind =ᵐ[P] 0 := hXeq.mono fun _ hω ↦ by simp [ind, hω]
  have hind_int : Integrable (fun ω ↦ ind (τ k ω)) P := (hτ.integrable_shift_iff k).mpr
    ((integrable_zero Ω ℝ P).congr (hind_ae.mono fun _ hω ↦ by simp [hω]))
  refine (hX₀.measurable.comp (hτ.measurable_shift k)).aestronglyMeasurable.congr ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ by
    dsimp [ind]; split_ifs <;> norm_num) hind_int).mp ((hτ.integral_shift k hind_int).trans
      (integral_eq_zero_of_ae (hind_ae.mono fun _ hω ↦ by simp [hω])))] with ω hω
  dsimp [ind] at hω
  split_ifs at hω with heq
  · exact heq.symm
  · linarith

omit [CompleteSpace H] in
private lemma memLp_two_wick_shift_family [MeasurableSpace Ω]
    {I : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hI : IsIsonormalProcess I P) (h : H) (ε : ℝ) :
    MemLp (fun ω ↦ Real.exp (ε * I h ω - ε ^ 2 * ‖h‖ ^ 2 / 2)) 2 P := by
  have := hI.isProbabilityMeasure; have := hI.measurable h
  rw [memLp_two_iff_integrable_sq (by fun_prop),
    show (fun ω ↦ Real.exp (ε * I h ω - ε ^ 2 * ‖h‖ ^ 2 / 2) ^ 2) =
      fun ω ↦ Real.exp (-(ε ^ 2 * ‖h‖ ^ 2)) * Real.exp ((2 * ε) * I h ω) from
      funext fun ω ↦ by rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring]
  exact (hI.integrable_exp_mul (2 * ε) h).const_mul _

omit [CompleteSpace H] in
private lemma hasDerivAt_integral_mul_wick_shift [MeasurableSpace Ω]
    {I : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hI : IsIsonormalProcess I P)
    {X : Ω → ℝ} (hX_memLp : MemLp X 2 P) (h : H) :
    HasDerivAt (fun ε : ℝ ↦ ∫ ω, X ω * Real.exp (ε * I h ω - ε ^ 2 * ‖h‖ ^ 2 / 2) ∂P)
      (∫ ω, X ω * I h ω ∂P) 0 := by
  have := hI.isProbabilityMeasure; have := hI.measurable h
  let g' : ℝ → Ω → ℝ := fun ε ω ↦
    X ω * ((I h ω - ε * ‖h‖ ^ 2) * Real.exp (ε * I h ω - ε ^ 2 * ‖h‖ ^ 2 / 2))
  let Φ : Ω → ℝ := fun ω ↦ (Real.exp (I h ω) + Real.exp (-I h ω) + ‖h‖ ^ 2) *
    (Real.exp (I h ω) + Real.exp (-I h ω))
  have hΦ : MemLp Φ 2 P := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine ((((((hI.integrable_exp_mul 4 h).add (integrable_const 2)).add
      (hI.integrable_exp_mul (-4) h)).add ((hI.integrable_exp_mul 2 h).const_mul (‖h‖ ^ 4))).add
      ((hI.integrable_exp_mul (-2) h).const_mul (‖h‖ ^ 4))).const_mul 6).mono'
      (by fun_prop) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    set a := Real.exp (I h ω); set b := Real.exp (-I h ω); set c := ‖h‖ ^ 2
    have hab : a * b = 1 := by simp [a, b, ← Real.exp_add]
    have ha4 : a ^ 4 = Real.exp (4 * I h ω) := by rw [← Real.exp_nat_mul]; congr 1
    have hb4 : b ^ 4 = Real.exp (-4 * I h ω) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have ha2 : a ^ 2 = Real.exp (2 * I h ω) := by rw [← Real.exp_nat_mul]; congr 1
    have hb2 : b ^ 2 = Real.exp (-2 * I h ω) := by rw [← Real.exp_nat_mul]; congr 1; ring
    dsimp [Φ]; rw [← ha4, ← hb4, ← ha2, ← hb2]
    have h1 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    calc ((a + b + c) * (a + b)) ^ 2 = (a + b + c) ^ 2 * (a + b) ^ 2 := mul_pow _ _ 2
      _ ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2)) * (2 * (a ^ 2 + b ^ 2)) :=
          mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      _ = 6 * (a ^ 4 + 2 + b ^ 4 + ‖h‖ ^ 4 * a ^ 2 + ‖h‖ ^ 4 * b ^ 2) := by
          linear_combination 12 * (a * b + 1) * hab
  have hg'_0 : g' 0 = fun ω ↦ X ω * I h ω := funext fun ω ↦ by simp [g']
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := g')
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall fun ε ↦ hX_memLp.aestronglyMeasurable.mul
      (memLp_two_wick_shift_family hI h ε).aestronglyMeasurable)
    (hX_memLp.integrable_mul (memLp_two_wick_shift_family hI h 0))
    (by rw [hg'_0]; exact (hX_memLp.integrable_mul (hI.memLp (p := 2) h ENNReal.ofNat_ne_top)).1)
    (Eventually.of_forall fun ω ε hε ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
      have habs_exp : Real.exp |I h ω| ≤ Real.exp (I h ω) + Real.exp (-I h ω) := by
        rcases le_total 0 (I h ω) with hy | hy
        · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-I h ω)]
        · rw [abs_of_nonpos hy]; linarith [Real.exp_pos (I h ω)]
      have hexp_le : Real.exp (ε * I h ω - ε ^ 2 * ‖h‖ ^ 2 / 2) ≤
          Real.exp (I h ω) + Real.exp (-I h ω) := by
        have h1 : ε * I h ω ≤ |I h ω| := (le_abs_self _).trans (by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hε.le (abs_nonneg _)).trans_eq (one_mul
            _))
        have h2 : 0 ≤ ε ^ 2 * ‖h‖ ^ 2 / 2 := by positivity
        exact (Real.exp_le_exp.mpr (by linarith)).trans habs_exp
      have hlin_le : |I h ω - ε * ‖h‖ ^ 2| ≤ Real.exp (I h ω) + Real.exp (-I h ω) + ‖h‖ ^ 2 := by
        have h1 : |I h ω| ≤ Real.exp |I h ω| :=
          (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp |I h ω|)
        have h2 : |ε * ‖h‖ ^ 2| ≤ 1 * ‖h‖ ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖h‖)]; gcongr
        linarith [abs_sub (I h ω) (ε * ‖h‖ ^ 2)]
      change |g' ε ω| ≤ |X ω| * Φ ω; dsimp [g', Φ]
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le]; exact mul_le_mul_of_nonneg_left
        (mul_le_mul hlin_le hexp_le (Real.exp_pos _).le (by positivity)) (abs_nonneg (X ω)))
    (hX_memLp.norm.integrable_mul hΦ)
    (Eventually.of_forall fun ω ε _ ↦ by
      have hp : HasDerivAt (fun t : ℝ ↦ t * I h ω - t ^ 2 * ‖h‖ ^ 2 / 2)
          (I h ω - ε * ‖h‖ ^ 2) ε := by
        refine (((hasDerivAt_id ε).mul_const (I h ω)).sub
          (((hasDerivAt_pow 2 ε).mul_const (‖h‖ ^ 2)).div_const 2)).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
      exact (hp.exp.const_mul (X ω)).congr_deriv (by dsimp [g']; ring))).2
  rwa [hg'_0] at hmain

/-- Gaussian integration by parts formula $\mathbb{E}[X\,I(h)] = \mathbb{E}[\langle DX, h\rangle]$
(Eq. `(2.2)`). -/
theorem integral_mul_isonormal_eq_integral_inner_malliavinDeriv [MeasurableSpace Ω]
    {I : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} {τ : H → Ω → Ω}
    (hτ : IsCameronMartinShift I P τ) {X : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X P) (hX_memLp : MemLp X 2 P) (h : H)
    {s : Set ℝ} (hs : s ∈ 𝓝 (0 : ℝ)) {F' : ℝ → Ω → ℝ}
    (hF'_meas : AEStronglyMeasurable (F' 0) P) {bound : Ω → ℝ}
    (h_bound : ∀ᵐ ω ∂P, ∀ ε ∈ s, ‖F' ε ω‖ ≤ bound ω) (bound_int : Integrable bound P)
    (h_diff : ∀ᵐ ω ∂P, ∀ ε ∈ s, HasDerivAt (fun t : ℝ ↦ X (τ (t • h) ω)) (F' ε ω) ε)
    (h_eq : ∀ᵐ ω ∂P, inner ℝ (malliavinDeriv τ X ω) h = F' 0 ω) :
    (∫ ω, X ω * I h ω ∂P) = ∫ ω, inner ℝ (malliavinDeriv τ X ω) h ∂P := by
  have hshift_eq : (fun ε : ℝ ↦ ∫ ω, X (τ (ε • h) ω) ∂P) =
      fun ε : ℝ ↦ ∫ ω, X ω * Real.exp (ε * I h ω - ε ^ 2 * ‖h‖ ^ 2 / 2) ∂P := funext fun ε ↦ by
    have hwick : (fun ω ↦ X ω * Real.exp (I (ε • h) ω - ‖ε • h‖ ^ 2 / 2)) =
        fun ω ↦ X ω * Real.exp (ε * I h ω - ε ^ 2 * ‖h‖ ^ 2 / 2) := funext fun ω ↦ by
      rw [map_smul, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hτ.integral_shift (ε • h) ((hτ.integrable_shift_iff (ε • h)).mpr
      (hwick ▸ hX_memLp.integrable_mul (memLp_two_wick_shift_family hτ.isonormal h ε))), hwick]
  have hX_int0 : Integrable (fun ω ↦ X (τ ((0 : ℝ) • h) ω)) P :=
    (hτ.integrable_shift_iff ((0 : ℝ) • h)).mpr ((hX_memLp.integrable_mul
      (memLp_two_wick_shift_family hτ.isonormal h 0)).congr (Eventually.of_forall fun _ ↦ by simp))
  have hlhs_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall fun ε ↦ aestronglyMeasurable_shift_comp hτ hX_meas (ε • h))
    hX_int0 hF'_meas h_bound bound_int h_diff).2
  rw [hshift_eq] at hlhs_deriv; rw [integral_congr_ae h_eq,
    hlhs_deriv.unique (hasDerivAt_integral_mul_wick_shift hτ.isonormal hX_memLp h)]

end MalliavinRules

/-! ### 2. Malliavin Derivative of the Cole–Hopf KPZ Height Function -/

section KPZHeightMalliavin

variable {Ω : Type*} [MeasurableSpace Ω]
  {I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
  {τ : Lp ℝ 2 (volume : Measure ℝ) → Ω → Ω}
  {Z : ℝ → ℝ → ℝ → Ω → ℝ} {W : ℝ → Ω → ℝ} {σ : ℝ}

/-- Restriction of an `L²(ℝ)` function to a bounded half-open interval `(c, d]` is integrable. -/
theorem memLp_integrableOn_Ioc {f : ℝ → ℝ} (hf : MemLp f 2 volume) (c d : ℝ) :
    IntegrableOn f (Set.Ioc c d) volume := by
  have : Fact (volume (Set.Ioc c d) < ⊤) := ⟨measure_Ioc_lt_top⟩
  exact (hf.restrict (Set.Ioc c d)).integrable (by norm_num)

/-- Linear growth bound `|⟪signedIndicatorLp y, h⟫| ≤ (1 + |y|) * ‖h‖`. -/
theorem abs_inner_signedIndicatorLp_le (y : ℝ) (h : Lp ℝ 2 (volume : Measure ℝ)) :
    |inner ℝ (signedIndicatorLp y) h| ≤ (1 + |y|) * ‖h‖ := by
  have hsq : ‖signedIndicatorLp y‖ ^ 2 ≤ (1 + |y|) ^ 2 := by
    rw [norm_signedIndicatorLp_sq y]; nlinarith [abs_nonneg y]
  exact (abs_real_inner_le_norm (signedIndicatorLp y) h).trans (mul_le_mul_of_nonneg_right
    (by nlinarith [norm_nonneg (signedIndicatorLp y), abs_nonneg y]) (norm_nonneg h))

/-- Joint Borel measurability of `(u, y) ↦ signedIndicator y u` on `ℝ × ℝ`. -/
theorem measurable_uncurry_signedIndicator :
    Measurable (Function.uncurry fun u y : ℝ ↦ signedIndicator y u) := by
  rw [show (Function.uncurry fun u y : ℝ ↦ signedIndicator y u) =
      fun p : ℝ × ℝ ↦ if 0 < p.2 then ({q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ q.2}.indicator 1 p)
        else if p.2 < 0 then -({q : ℝ × ℝ | q.2 < q.1 ∧ q.1 ≤ 0}.indicator 1 p) else 0 from by
      ext ⟨u, y⟩
      rw [Function.uncurry_apply_pair, signedIndicator_def]
      simp [Set.indicator]]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (measurable_const.indicator ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)))
    (Measurable.ite (measurableSet_lt measurable_snd measurable_const)
      (measurable_const.indicator ((measurableSet_lt measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))).neg measurable_const)

/-- Left-continuity of `u ↦ signedIndicator y u`. -/
theorem tendsto_signedIndicator_nhdsLT (y u₀ : ℝ) :
    Tendsto (fun u : ℝ ↦ signedIndicator y u) (𝓝[<] u₀) (𝓝 (signedIndicator y u₀)) := by
  have hIoc : ∀ a b : ℝ, Tendsto (fun u : ℝ ↦ (Set.Ioc a b).indicator (1 : ℝ → ℝ) u)
      (𝓝[<] u₀) (𝓝 ((Set.Ioc a b).indicator (1 : ℝ → ℝ) u₀)) := fun a b ↦ by
    by_cases hu : u₀ ∈ Set.Ioc a b
    · exact tendsto_const_nhds.congr' (Filter.Eventually.mono (Ioo_mem_nhdsLT hu.1) fun u h ↦ by
        simp [h.1, h.2.le.trans hu.2, hu])
    · simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu; rcases hu with hle | hgt
      · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u (h : u < u₀) ↦ by
          simp [not_lt.mpr (h.le.trans hle), hle])
      · exact tendsto_const_nhds.congr' (Filter.Eventually.mono (Ioo_mem_nhdsLT hgt) fun u h ↦ by
          simp [not_le.mpr h.1, hgt])
  rw [show (fun u : ℝ ↦ signedIndicator y u) =
      fun u ↦ if 0 < y then (Set.Ioc 0 y).indicator 1 u
        else if y < 0 then -(Set.Ioc y 0).indicator 1 u else 0 from
      funext fun u ↦ signedIndicator_def y u, signedIndicator_def]
  split_ifs; exacts [hIoc 0 y, (hIoc y 0).neg, tendsto_const_nhds]

/-- Difference identity `signedIndicator u w - signedIndicator (u - δ) w = 1_{(u - δ, u]}(w)` for
`0 < δ`. -/
theorem signedIndicator_sub_sub {u δ : ℝ} (hδ : 0 < δ) (w : ℝ) :
    signedIndicator u w - signedIndicator (u - δ) w =
      (Set.Ioc (u - δ) u).indicator (1 : ℝ → ℝ) w := by
  have hform : ∀ x : ℝ, signedIndicator x w =
      (if 0 < w ∧ w ≤ x then (1 : ℝ) else 0) - (if x < w ∧ w ≤ 0 then 1 else 0) := fun x ↦ by
    rcases lt_trichotomy 0 x with hx | rfl | hx
    · rw [signedIndicator_of_pos hx]; simp only [Set.indicator_apply, Set.mem_Ioc, Pi.one_apply]
      split_ifs <;> linarith
    · rw [signedIndicator_zero]; split_ifs <;> linarith
    · rw [signedIndicator_of_neg hx]; simp only [Set.indicator_apply, Set.mem_Ioc, Pi.one_apply]
      split_ifs <;> linarith
  rw [hform u, hform (u - δ)]; simp only [Set.indicator_apply, Set.mem_Ioc, Pi.one_apply]
  rcases lt_or_ge 0 w with h1 | h1 <;> rcases le_or_gt w u with h2 | h2 <;>
    rcases le_or_gt w (u - δ) with h3 | h3 <;>
    simp [h1, h2, h3, not_lt.mpr, not_le.mpr] <;> linarith

/-- Exponentially weighted integrability of `y ↦ exp(M |y|) * (Z_t(x,y) exp(σ W(y)))`. -/
theorem integrable_kernel_exp_mul_wiener (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x M : ℝ) (ω : Ω) :
    Integrable (fun y : ℝ ↦ Real.exp (M * |y|) * (Z t x y ω * Real.exp (σ * W y ω))) volume := by
  rcases hZ.wiener_sublinear ω with ⟨C, hC⟩
  have := hZ.kernel_continuous ht x ω; have := hZ.wiener_continuous ω
  refine ((hZ.integrable_kernel_exp ht x (M + |σ|) ω).const_mul (Real.exp (|σ| * C))).mono'
    (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
  have hW : σ * W y ω ≤ |σ| * C + |σ| * |y| := (le_abs_self _).trans (by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hC y) (abs_nonneg _)).trans_eq (by ring))
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (hZ.kernel_pos ht x y ω).le (Real.exp_pos _).le)),
    show Real.exp (|σ| * C) * (Real.exp ((M + |σ|) * |y|) * Z t x y ω) =
      Real.exp (M * |y|) * (Z t x y ω * Real.exp (|σ| * C + |σ| * |y|)) from by
      rw [← mul_assoc, ← Real.exp_add, mul_comm (Z t x y ω), ← mul_assoc, ← Real.exp_add]
      congr 2; ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hW)
    (hZ.kernel_pos ht x y ω).le) (Real.exp_pos _).le

private lemma shePartition_pos_aux (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (ω : Ω) : 0 < shePartition Z W σ t x ω := by
  rw [shePartition_def, integral_pos_iff_support_of_nonneg
    (fun y ↦ mul_nonneg (hZ.kernel_pos ht x y ω).le (Real.exp_pos _).le)
    (by simpa using integrable_kernel_exp_mul_wiener hZ ht x 0 ω)]
  exact ((hZ.kernel_continuous ht x ω).mul (Real.continuous_exp.comp
    (continuous_const.mul (hZ.wiener_continuous ω)))).isOpen_support.measure_pos volume
      ⟨0, (mul_pos (hZ.kernel_pos ht x 0 ω) (Real.exp_pos _)).ne'⟩

private lemma quenchedDensity_nonneg_aux (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) (ω : Ω) : 0 ≤ quenchedDensity Z W σ x t y ω :=
  div_nonneg (mul_nonneg (hZ.kernel_pos ht x y ω).le (Real.exp_pos _).le)
    (shePartition_pos_aux hZ ht x ω).le

/-- Borel measurability of `y ↦ quenchedDensity Z W σ x t y ω`. -/
theorem measurable_quenchedDensity (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (ω : Ω) :
    Measurable (fun y : ℝ ↦ quenchedDensity Z W σ x t y ω) := by
  simp_rw [quenchedDensity_def]
  have := hZ.kernel_continuous ht x ω; have := hZ.wiener_continuous ω
  fun_prop

/-- Exponentially weighted integrability of `y ↦ exp(M |y|) * quenchedDensity Z W σ x t y ω`. -/
theorem integrable_exp_mul_quenchedDensity (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x M : ℝ) (ω : Ω) :
    Integrable (fun y : ℝ ↦ Real.exp (M * |y|) * quenchedDensity Z W σ x t y ω) volume := by
  rw [show (fun y : ℝ ↦ Real.exp (M * |y|) * quenchedDensity Z W σ x t y ω) =
      fun y ↦ (Real.exp (M * |y|) * (Z t x y ω * Real.exp (σ * W y ω))) /
        shePartition Z W σ t x ω from funext fun y ↦ by
          simp only [quenchedDensity_def, mul_div_assoc]]
  exact (integrable_kernel_exp_mul_wiener hZ ht x M ω).div_const _

private lemma integral_quenchedDensity_aux (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (ω : Ω) : (∫ y : ℝ, quenchedDensity Z W σ x t y ω) = 1 := by
  simp only [quenchedDensity_def, integral_div, ← shePartition_def]
  exact div_self (shePartition_pos_aux hZ ht x ω).ne'

/-- First absolute moment integrability `y ↦ |y| * quenchedDensity Z W σ x t y ω`. -/
theorem integrable_abs_mul_quenchedDensity (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (ω : Ω) :
    Integrable (fun y : ℝ ↦ |y| * quenchedDensity Z W σ x t y ω) volume := by
  refine (integrable_exp_mul_quenchedDensity hZ ht x 1 ω).mono'
    (measurable_norm.mul (measurable_quenchedDensity hZ ht x ω)).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg y) (quenchedDensity_nonneg_aux hZ ht x y ω)),
    one_mul]
  exact mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp |y|))
    (quenchedDensity_nonneg_aux hZ ht x y ω)

/-- Pointwise and moment-weighted decay bounds for `u ↦ E_{x,t}[signedIndicator Y u](ω)`. -/
theorem abs_quenchedExpectation_signedIndicator_le (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x u : ℝ) (ω : Ω) :
    |quenchedExpectation Z W σ x t (fun y ↦ signedIndicator y u) ω| ≤ 1 ∧
      |u| * |quenchedExpectation Z W σ x t (fun y ↦ signedIndicator y u) ω| ≤
        ∫ y : ℝ, |y| * quenchedDensity Z W σ x t y ω := by
  have hint_q : Integrable (fun y : ℝ ↦ quenchedDensity Z W σ x t y ω) volume := by
    simpa using integrable_exp_mul_quenchedDensity hZ ht x 0 ω
  have hint_sq : Integrable (fun y : ℝ ↦ signedIndicator y u * quenchedDensity Z W σ x t y ω)
      volume := hint_q.mono' ((measurable_uncurry_signedIndicator.comp
    (measurable_const.prodMk measurable_id)).mul
    (measurable_quenchedDensity hZ ht x ω)).aestronglyMeasurable (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (quenchedDensity_nonneg_aux hZ ht x y ω)]
      exact (mul_le_mul_of_nonneg_right (abs_signedIndicator_le_one y u)
        (quenchedDensity_nonneg_aux hZ ht x y ω)).trans_eq (one_mul _))
  refine ⟨abs_integral_le_integral_abs.trans ((integral_mono hint_sq.abs hint_q fun y ↦ by
      rw [abs_mul, abs_of_nonneg (quenchedDensity_nonneg_aux hZ ht x y ω)]
      exact (mul_le_mul_of_nonneg_right (abs_signedIndicator_le_one y u)
        (quenchedDensity_nonneg_aux hZ ht x y ω)).trans_eq (one_mul _)).trans
      (integral_quenchedDensity_aux hZ ht x ω).le), ?_⟩
  rw [quenchedExpectation_def, ← abs_of_nonneg (abs_nonneg u), ← abs_mul, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (hint_sq.const_mul |u|).abs
    (integrable_abs_mul_quenchedDensity hZ ht x ω) fun y ↦ ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (abs_nonneg u),
    abs_of_nonneg (quenchedDensity_nonneg_aux hZ ht x y ω)]
  by_cases hyu : |y| < |u|
  · simp [signedIndicator_eq_zero_of_abs_gt hyu,
      mul_nonneg (abs_nonneg y) (quenchedDensity_nonneg_aux hZ ht x y ω)]
  · push Not at hyu; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul hyu (abs_signedIndicator_le_one y u)
      (abs_nonneg _) (abs_nonneg y)).trans_eq (mul_one _))
      (quenchedDensity_nonneg_aux hZ ht x y ω)

/-- Any measurable function `f : ℝ → ℝ` with `|f u| ≤ C₀` and `|u| * |f u| ≤ C₁` belongs to
`L²(ℝ)`. -/
theorem memLp_two_of_bound_and_mul_bound {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hb₀ : ∀ u : ℝ, |f u| ≤ C₀) (hb₁ : ∀ u : ℝ, |u| * |f u| ≤ C₁) :
    MemLp f 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq hf_meas]
  let g : ℝ → ℝ := fun u ↦ if |u| ≤ 1 then C₀ ^ 2 else C₁ ^ 2 * (u ^ 2)⁻¹
  have hg_int : Integrable g (volume : Measure ℝ) := by
    have hpos : IntegrableOn (fun u : ℝ ↦ C₁ ^ 2 * (u ^ 2)⁻¹) (Set.Ioi 1) volume :=
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).congr_fun
        (fun u hu ↦ by have : (1 : ℝ) < u := hu; rw [Real.rpow_neg (by linarith), Real.rpow_two,
          inv_eq_one_div, one_div]) measurableSet_Ioi).const_mul _
    have hneg : IntegrableOn (fun u : ℝ ↦ C₁ ^ 2 * (u ^ 2)⁻¹) (Set.Iio (-1)) volume := by
      have hmap : Measure.map (fun u : ℝ ↦ -u) (volume.restrict (Set.Iio (-1 : ℝ))) =
          volume.restrict (Set.Ioi (1 : ℝ)) := by
        conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ),
          Measure.restrict_map measurable_neg measurableSet_Ioi]
        rw [show (fun u : ℝ ↦ -u) ⁻¹' Set.Ioi 1 = Set.Iio (-1) by
          ext u; constructor <;> intro h <;> simp at h ⊢ <;> linarith]
      rw [IntegrableOn, ← hmap,
        integrable_map_measure (by fun_prop) measurable_neg.aemeasurable] at hpos
      exact hpos.congr (Eventually.of_forall fun u ↦ by simp)
    rw [show g = (Set.Icc (-1 : ℝ) 1).piecewise (fun _ ↦ C₀ ^ 2) (fun u ↦ C₁ ^ 2 * (u ^ 2)⁻¹) from
      funext fun u ↦ by simp [g, Set.piecewise, abs_le],
      ← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
    exact ((integrableOn_const (μ := volume) (C := C₀ ^ 2)
      (hs := (measure_Icc_lt_top (μ := volume)).ne)).congr_fun
      (fun u hu ↦ (Set.piecewise_eq_of_mem (Set.Icc (-1 : ℝ) 1)
        (fun _ ↦ C₀ ^ 2) (fun u ↦ C₁ ^ 2 * (u ^ 2)⁻¹) hu).symm) measurableSet_Icc).union
      (((show (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1) ∪ Set.Ioi 1 by
          ext u; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
            not_and_or, not_le]) ▸ hneg.union hpos).congr_fun
        (fun u hu ↦ (Set.piecewise_eq_of_notMem (Set.Icc (-1 : ℝ) 1)
          (fun _ ↦ C₀ ^ 2) (fun u ↦ C₁ ^ 2 * (u ^ 2)⁻¹) hu).symm) measurableSet_Icc.compl)
  refine hg_int.mono' (hf_meas.pow 2) (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp [g]; split_ifs with hu
  · exact sq_le_sq.mpr (by rw [abs_of_nonneg hC₀]; exact hb₀ u)
  · push Not at hu; have hu_pos : 0 < |u| := zero_lt_one.trans hu
    calc f u ^ 2 = |f u| ^ 2 := (sq_abs (f u)).symm
      _ ≤ (C₁ / |u|) ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg (div_nonneg hC₁ hu_pos.le), abs_abs]
          exact (le_div_iff₀' hu_pos).mpr (hb₁ u))
      _ = C₁ ^ 2 * (u ^ 2)⁻¹ := by rw [div_pow, sq_abs, div_eq_mul_inv]

/-- Square-integrability of `u ↦ quenchedExpectation Z W σ x t (fun y ↦ signedIndicator y u) ω`
with respect to Lebesgue measure on $\mathbb{R}$. -/
theorem memLp_quenchedSignedIndicator (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (ω : Ω) :
    MemLp (fun u : ℝ ↦ quenchedExpectation Z W σ x t (fun y ↦ signedIndicator y u) ω)
      2 (volume : Measure ℝ) :=
  memLp_two_of_bound_and_mul_bound
    ((measurable_uncurry_signedIndicator.mul ((measurable_quenchedDensity hZ ht x ω).comp
      measurable_snd)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    zero_le_one
    (integral_nonneg fun y ↦ mul_nonneg (abs_nonneg y) (quenchedDensity_nonneg_aux hZ ht x y ω))
    (fun u ↦ (abs_quenchedExpectation_signedIndicator_le hZ ht x u ω).1)
    (fun u ↦ (abs_quenchedExpectation_signedIndicator_le hZ ht x u ω).2)

/-- $L^2(\mathbb{R})$ representative of
`u ↦ quenchedExpectation Z W σ x t (fun y ↦ signedIndicator y u) ω`. -/
noncomputable def quenchedSignedIndicatorLp (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (ω : Ω) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_quenchedSignedIndicator hZ ht x ω).toLp
    (fun u : ℝ ↦ quenchedExpectation Z W σ x t (fun y ↦ signedIndicator y u) ω)

/-- Almost-everywhere equality between `quenchedSignedIndicatorLp hZ ht x ω` and
`u ↦ quenchedExpectation Z W σ x t (fun y ↦ signedIndicator y u) ω`. -/
lemma coeFn_quenchedSignedIndicatorLp (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (ω : Ω) :
    ⇑(quenchedSignedIndicatorLp hZ ht x ω) =ᵐ[volume]
      fun u : ℝ ↦ quenchedExpectation Z W σ x t (fun y ↦ signedIndicator y u) ω :=
  (memLp_quenchedSignedIndicator hZ ht x ω).coeFn_toLp

/-- Integral formula `⟪signedIndicatorLp y, h⟫ = ∫ u, signedIndicator y u * h u`. -/
theorem inner_signedIndicatorLp_eq (y : ℝ) (h : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ (signedIndicatorLp y) h = ∫ u : ℝ, signedIndicator y u * h u := by
  rw [MeasureTheory.L2.inner_def]
  exact integral_congr_ae ((coeFn_signedIndicatorLp y).mono fun u hu ↦ by
    dsimp only at hu ⊢; rw [hu, RCLike.inner_apply, conj_trivial, mul_comm])

/-- Continuity of `y ↦ ⟪signedIndicatorLp y, h⟫` for any `h ∈ L²(ℝ)`. -/
theorem continuous_inner_signedIndicatorLp (h : Lp ℝ 2 (volume : Measure ℝ)) :
    Continuous (fun y : ℝ ↦ inner ℝ (signedIndicatorLp y) h) := by
  rw [show (fun y : ℝ ↦ inner ℝ (signedIndicatorLp y) h) = fun y ↦ ∫ u in (0 : ℝ)..y, h u from
    funext fun y ↦ by
      rw [inner_signedIndicatorLp_eq, ← integral_signedIndicator_mul_eq_intervalIntegral]
      exact integral_congr_ae (Eventually.of_forall fun u ↦ mul_comm _ _)]
  exact intervalIntegral.continuous_primitive (fun a b ↦
    ⟨memLp_integrableOn_Ioc (Lp.memLp h) a b, memLp_integrableOn_Ioc (Lp.memLp h) b a⟩) 0

/-- Fubini pairing
`⟪quenchedSignedIndicatorLp hZ ht x ω, h⟫ = E_{x,t}[⟪signedIndicatorLp Y, h⟫]`. -/
theorem inner_quenchedSignedIndicatorLp_eq (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (ω : Ω) (h : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ (quenchedSignedIndicatorLp hZ ht x ω) h =
      quenchedExpectation Z W σ x t (fun y ↦ inner ℝ (signedIndicatorLp y) h) ω := by
  rw [MeasureTheory.L2.inner_def,
    integral_congr_ae ((coeFn_quenchedSignedIndicatorLp hZ ht x ω).mono fun u hu ↦ by rw [hu])]
  have hprod_meas : AEStronglyMeasurable (Function.uncurry fun u y : ℝ ↦
      (signedIndicator y u * quenchedDensity Z W σ x t y ω) * h u) (volume.prod volume) :=
    (measurable_uncurry_signedIndicator.mul
      ((measurable_quenchedDensity hZ ht x ω).comp measurable_snd)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable h).comp_fst)
  have hint_prod : Integrable (Function.uncurry fun u y : ℝ ↦
      (signedIndicator y u * quenchedDensity Z W σ x t y ω) * h u) (volume.prod volume) := by
    rw [integrable_prod_iff hprod_meas]
    refine ⟨Eventually.of_forall fun u ↦ ?_, ?_⟩
    · have hint_q : Integrable (fun y : ℝ ↦ quenchedDensity Z W σ x t y ω) volume := by
        simpa using integrable_exp_mul_quenchedDensity hZ ht x 0 ω
      dsimp [Function.uncurry]
      exact (hint_q.mono' ((measurable_uncurry_signedIndicator.comp
        (measurable_const.prodMk measurable_id)).mul
        (measurable_quenchedDensity hZ ht x ω)).aestronglyMeasurable (Eventually.of_forall fun y
          ↦ by
          rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul,
            abs_of_nonneg (quenchedDensity_nonneg_aux hZ ht x y ω)]
          exact (mul_le_mul_of_nonneg_right (abs_signedIndicator_le_one y u)
            (quenchedDensity_nonneg_aux hZ ht x y ω)).trans_eq (one_mul _))).mul_const (h u)
    · refine ((Lp.memLp h).abs.integrable_mul
        (memLp_quenchedSignedIndicator hZ ht x ω).abs).mono'
        hprod_meas.norm.integral_prod_right' (Eventually.of_forall fun u ↦ ?_)
      dsimp [Function.uncurry, Pi.mul_apply, Pi.abs_apply]
      rw [abs_of_nonneg (integral_nonneg fun _ : ℝ ↦ abs_nonneg _), quenchedExpectation_def,
        show (fun y : ℝ ↦ |signedIndicator y u * quenchedDensity Z W σ x t y ω * h u|) =
          fun y ↦ |h u| * (|signedIndicator y u| * quenchedDensity Z W σ x t y ω) from
          funext fun y ↦ by
            rw [abs_mul, abs_mul, abs_of_nonneg (quenchedDensity_nonneg_aux hZ ht x y ω)]; ring,
        integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rcases le_or_gt u 0 with hu | hu
      · have hnp : ∀ y : ℝ, signedIndicator y u ≤ 0 := fun y ↦ by
          rw [signedIndicator_def]; split_ifs with h1 h2
          · simp [show u ∉ Set.Ioc 0 y from fun hm ↦ not_lt.mpr hu hm.1]
          · simp [Set.indicator_nonneg]
          · rfl
        rw [show (∫ y : ℝ, |signedIndicator y u| * quenchedDensity Z W σ x t y ω) =
            -(∫ y : ℝ, signedIndicator y u * quenchedDensity Z W σ x t y ω) from by
            rw [← integral_neg]; congr 1; funext y; rw [abs_of_nonpos (hnp y)]; ring,
          abs_of_nonpos (integral_nonpos fun y ↦
            mul_nonpos_of_nonpos_of_nonneg (hnp y) (quenchedDensity_nonneg_aux hZ ht x y ω))]
      · have hnn : ∀ y : ℝ, 0 ≤ signedIndicator y u := fun y ↦ by
          rw [signedIndicator_def]; split_ifs
          · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
          · simp [show u ∉ Set.Ioc y 0 from fun hm ↦ not_lt.mpr hm.2 hu]
          · rfl
        rw [show (∫ y : ℝ, |signedIndicator y u| * quenchedDensity Z W σ x t y ω) =
            ∫ y : ℝ, signedIndicator y u * quenchedDensity Z W σ x t y ω from by
            congr 1; funext y; rw [abs_of_nonneg (hnn y)],
          abs_of_nonneg (integral_nonneg fun y ↦
            mul_nonneg (hnn y) (quenchedDensity_nonneg_aux hZ ht x y ω))]
  rw [show (∫ a : ℝ, inner ℝ (quenchedExpectation Z W σ x t (fun y ↦
    signedIndicator y a) ω) (h a)) =
      ∫ a : ℝ, ∫ y : ℝ, (signedIndicator y a * quenchedDensity Z W σ x t y ω) * h a from
      integral_congr_ae (Eventually.of_forall fun a ↦ by
        dsimp only; rw [quenchedExpectation_def, RCLike.inner_apply, conj_trivial, mul_comm,
          ← integral_mul_const]),
    integral_integral_swap hint_prod, quenchedExpectation_def]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp_rw [show (fun u : ℝ ↦ (signedIndicator y u * quenchedDensity Z W σ x t y ω) * h u) =
      fun u ↦ (signedIndicator y u * h u) * quenchedDensity Z W σ x t y ω from funext fun u ↦ by
        ring,
    integral_mul_const, inner_signedIndicatorLp_eq]

/-- Differentiability of `ε ↦ kpzHeight Z W σ t x (τ (ε • h) ω)` at any `ε₀ : ℝ`. -/
theorem hasDerivAt_kpzHeight_shift (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (ω : Ω) (h : Lp ℝ 2 (volume : Measure ℝ)) (ε₀ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ kpzHeight Z W σ t x (τ (ε • h) ω))
      (σ * quenchedExpectation Z W σ x t (fun y ↦ inner ℝ (signedIndicatorLp y) h)
        (τ (ε₀ • h) ω)) ε₀ := by
  rw [show (fun ε : ℝ ↦ kpzHeight Z W σ t x (τ (ε • h) ω)) =
      fun ε : ℝ ↦ Real.log (shePartition Z W σ t x (τ (ε • h) ω)) from
      funext fun ε ↦ kpzHeight_of_pos Z W σ ht x (τ (ε • h) ω)]
  let c : ℝ → ℝ := fun y ↦ inner ℝ (signedIndicatorLp y) h
  let F : ℝ → ℝ → ℝ := fun ε y ↦ Z t x y ω * Real.exp (σ * (W y ω + ε * c y))
  let F' : ℝ → ℝ → ℝ := fun ε y ↦ Z t x y ω * (Real.exp (σ * (W y ω + ε * c y)) * (σ * c y))
  have hc_cont : Continuous c := continuous_inner_signedIndicatorLp h
  have hF_int : Integrable (F ε₀) volume := by
    rw [show F ε₀ = fun y : ℝ ↦ Z t x y (τ (ε₀ • h) ω) * Real.exp (σ * W y (τ (ε₀ • h) ω)) from
      funext fun y ↦ by dsimp [F, c]; rw [hZ.shift_invariant_kernel ht x y (ε₀ • h) ω,
        hZ.wiener_shift (ε₀ • h) y ω, inner_smul_right, mul_comm]]
    simpa using integrable_kernel_exp_mul_wiener hZ ht x 0 (τ (ε₀ • h) ω)
  have hF'_meas : AEStronglyMeasurable (F' ε₀) volume :=
    ((hZ.kernel_continuous ht x ω).mul ((Real.continuous_exp.comp (continuous_const.mul
      ((hZ.wiener_continuous ω).add (continuous_const.mul hc_cont)))).mul
      (continuous_const.mul hc_cont))).aestronglyMeasurable
  rcases hZ.wiener_sublinear ω with ⟨C, hC⟩
  let R : ℝ := |ε₀| + 1; let M : ℝ := |σ| * (1 + R * ‖h‖) + 1
  let K : ℝ := |σ| * ‖h‖ * Real.exp (|σ| * (C + R * ‖h‖))
  have hpart_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds ε₀ zero_lt_one)
    (Eventually.of_forall fun ε ↦ ((hZ.kernel_continuous ht x ω).mul
      (Real.continuous_exp.comp (continuous_const.mul
        ((hZ.wiener_continuous ω).add (continuous_const.mul hc_cont))))).aestronglyMeasurable)
    hF_int hF'_meas
    (Eventually.of_forall fun y ε hε ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hε
      have hε_abs : |ε| ≤ R := (abs_add_le (ε - ε₀) ε₀).trans' (by ring_nf; rfl) |>.trans
        (by dsimp [R]; linarith)
      have harg_le : σ * (W y ω + ε * c y) ≤ |σ| * (C + R * ‖h‖) + |σ| * (1 + R * ‖h‖) * |y| := by
        have h1 : |W y ω + ε * c y| ≤ (C + |y|) + R * ((1 + |y|) * ‖h‖) :=
          (abs_add_le _ _).trans (add_le_add (hC y) (by
            rw [abs_mul]; exact mul_le_mul hε_abs (abs_inner_signedIndicatorLp_le y h)
              (abs_nonneg _) (by positivity)))
        exact ((le_abs_self _).trans (abs_mul _ _).le).trans
          ((mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans (by ring_nf; rfl))
      have hder_le : |σ * c y| ≤ |σ| * ‖h‖ * Real.exp |y| := by
        rw [abs_mul, show |σ| * ‖h‖ * Real.exp |y| = |σ| * ((1 + |y|) * ‖h‖) +
          |σ| * ‖h‖ * (Real.exp |y| - (1 + |y|)) by ring]
        have hrem : 0 ≤ |σ| * ‖h‖ * (Real.exp |y| - (1 + |y|)) :=
          mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg h))
            (sub_nonneg.mpr ((add_comm (1 : ℝ) |y|).le.trans (Real.add_one_le_exp |y|)))
        linarith [mul_le_mul_of_nonneg_left (abs_inner_signedIndicatorLp_le y h) (abs_nonneg σ)]
      rw [Real.norm_eq_abs]; dsimp [F']
      rw [abs_mul, abs_mul, abs_of_nonneg (hZ.kernel_pos ht x y ω).le,
        abs_of_nonneg (Real.exp_pos _).le,
        show K * (Real.exp (M * |y|) * Z t x y ω) = Z t x y ω *
          (Real.exp (|σ| * (C + R * ‖h‖) + |σ| * (1 + R * ‖h‖) * |y|) *
            (|σ| * ‖h‖ * Real.exp |y|)) from by
          dsimp [K, M]
          rw [show |σ| * ‖h‖ * Real.exp (|σ| * (C + R * ‖h‖)) *
              (Real.exp ((|σ| * (1 + R * ‖h‖) + 1) * |y|) * Z t x y ω) =
              (|σ| * ‖h‖ * Z t x y ω) * (Real.exp (|σ| * (C + R * ‖h‖)) *
                Real.exp ((|σ| * (1 + R * ‖h‖) + 1) * |y|)) by ring,
            show Z t x y ω * (Real.exp (|σ| * (C + R * ‖h‖) + |σ| * (1 + R * ‖h‖) * |y|) *
              (|σ| * ‖h‖ * Real.exp |y|)) =
              (|σ| * ‖h‖ * Z t x y ω) *
                (Real.exp (|σ| * (C + R * ‖h‖) + |σ| * (1 + R * ‖h‖) * |y|) * Real.exp |y|) by ring,
            ← Real.exp_add, ← Real.exp_add]
          congr 2; ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr harg_le) hder_le
        (abs_nonneg _) (Real.exp_pos _).le) (hZ.kernel_pos ht x y ω).le)
    ((hZ.integrable_kernel_exp ht x M ω).const_mul K)
    (Eventually.of_forall fun y ε _ ↦ by
      have haff : HasDerivAt (fun r : ℝ ↦ σ * (W y ω + r * c y)) (σ * c y) ε := by
        simpa using (((hasDerivAt_id ε).mul_const (c y)).const_add (W y ω)).const_mul σ
      exact haff.exp.const_mul (Z t x y ω))).2
  have hpart_eq : (fun ε : ℝ ↦ ∫ y : ℝ, F ε y) =
      fun ε : ℝ ↦ shePartition Z W σ t x (τ (ε • h) ω) := by
    ext ε; rw [shePartition_def]; congr 1; funext y; dsimp [F, c]
    rw [hZ.shift_invariant_kernel ht x y (ε • h) ω, hZ.wiener_shift (ε • h) y ω,
      inner_smul_right, mul_comm]
  rw [hpart_eq] at hpart_deriv
  refine (hpart_deriv.log (shePartition_pos_aux hZ ht x (τ (ε₀ • h) ω)).ne').congr_deriv ?_
  rw [← integral_div, show (fun y : ℝ ↦ F' ε₀ y / shePartition Z W σ t x (τ (ε₀ • h) ω)) =
      fun y : ℝ ↦ σ * (c y * quenchedDensity Z W σ x t y (τ (ε₀ • h) ω)) from funext fun y ↦ by
        dsimp [F']; rw [quenchedDensity_def, hZ.shift_invariant_kernel ht x y (ε₀ • h) ω,
          hZ.wiener_shift (ε₀ • h) y ω, inner_smul_right, mul_comm ε₀]; ring,
    integral_const_mul, quenchedExpectation_def]

/-- Invariance of `kpzHeight Z W σ t x` under zero Cameron–Martin shift `τ 0`. -/
theorem kpzHeight_shift_zero (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (ω : Ω) :
    kpzHeight Z W σ t x (τ 0 ω) = kpzHeight Z W σ t x ω := by
  simp [kpzHeight_def, shePartition_def, hZ.shift_invariant_kernel ht, hZ.wiener_shift]

/-- Invariance of `quenchedExpectation Z W σ x t f` under zero Cameron–Martin shift `τ 0`. -/
theorem quenchedExpectation_shift_zero (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (f : ℝ → ℝ) (ω : Ω) :
    quenchedExpectation Z W σ x t f (τ 0 ω) = quenchedExpectation Z W σ x t f ω := by
  have hpart : shePartition Z W σ t x (τ 0 ω) = shePartition Z W σ t x ω := by
    simp [shePartition_def, hZ.shift_invariant_kernel ht, hZ.wiener_shift]
  simp [quenchedExpectation_def, quenchedDensity_def, hZ.shift_invariant_kernel ht,
    hZ.wiener_shift, hpart]

/-- Malliavin derivative of the Cole–Hopf KPZ height function $h_t(x) = \log Z_t(x)$ for $t > 0$
(Eq. `(2.4)`). -/
theorem malliavinDeriv_kpzHeight (hZ : IsSheGreenKernel I P τ Z W σ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (ω : Ω) :
    malliavinDeriv τ (kpzHeight Z W σ t x) ω = σ • quenchedSignedIndicatorLp hZ ht x ω := by
  refine malliavinDeriv_eq_of_hasDerivAt fun h ↦ ?_
  have hd := hasDerivAt_kpzHeight_shift hZ ht x ω h 0
  rw [zero_smul, quenchedExpectation_shift_zero hZ ht] at hd
  exact hd.congr_deriv (by rw [real_inner_smul_left, inner_quenchedSignedIndicatorLp_eq])

end KPZHeightMalliavin

end Papers.arxiv_2208_14987
