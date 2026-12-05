module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelu Paşa, "Unbounded eigenfunctions in the
   stability problem for a three-layer flow in porous media", arXiv:2211.03519,
   https://arxiv.org/abs/2211.03519. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff

/-!
# Linear Stability System for Three-Layer Hele-Shaw Flow

This module formalizes the normal-mode differential and algebraic stability system from Sections
1–3 of Gelu Paşa, *Unbounded eigenfunctions in the stability problem for a three-layer flow in
porous media* (`arXiv:2211.03519v1`), under standard Lean axioms.

For three constant-viscosity Stokes fluids with effective viscosities $\mu_L < \mu < \mu_R$
displaced at far-upstream velocity $U > 0$ across straight interfaces $x = a$ and $x = b$
($a < b \le 0$) with positive surface tensions $T_a, T_b > 0$, normal-mode velocity perturbations
lead to a boundary-value problem on $\mathbb{R}$ parameterized by the wavenumber $k \ge 0$ and
growth rate $\sigma(k)$:

1. Exponential decay in the outer semi-infinite layers $(-\infty, a]$ and $[b, \infty)$,
2. The second-order constant-coefficient ODE $f''(x) - k^2 f(x) = 0$ on $(a, b)$, and
3. Lateral derivative jump conditions at $x = a^+$ and $x = b^-$ governed by the interface
   wavenumber functions $E_a(k)$ and $E_b(k)$.

## Main declarations

- `edgeTermA`, `edgeTermB`: the interface wavenumber functions $E_a(k)$ and $E_b(k)$, together
  with parity, scaling, and high-wavenumber negativity/divergence properties.
- `IsOuterDecayProfile`: exponential far-field profile condition on $(-\infty, a]$ and
  $[b, \infty)$, implying decay at $\pm\infty$, global continuity, boundedness, and explicit
  outer lateral derivatives.
- `modalProfile`: global normal-mode profile built from amplitudes $(A, B)$ on $[a, b]$ extended
  continuously by outer exponential decay, with explicit interior lateral derivatives at $a^+$
  and $b^-$.
- `IsMiddleLayerODESolution`, `isMiddleLayerODESolution_iff_exists_exp`: characterization of
  solutions to $f''(x) - k^2 f(x) = 0$ on $(a, b)$ continuous on $[a, b]$ as linear combinations
  $A e^{k x} + B e^{-k x}$, together with uniqueness of $(A, B)$ and global classification via
  `modalProfile`.
- `IsInterfaceJumpSolution`: lateral derivative jump conditions at $x = a^+$ and $x = b^-$.
- `coeffC`, `coeffD`, `coeffG`, `coeffH`, `IsAmplitudeSolution`, `dispersionLHS`: the algebraic
  stability system for $(A(k), B(k))$ and its determinant-vanishing existence characterization
  `exists_nontrivial_isAmplitudeSolution_iff`.
- `isInterfaceJumpSolution_modalProfile_iff`: exact equivalence between the lateral interface
  jump conditions on `modalProfile` and the algebraic amplitude system with rescaled growth rate
  $\sigma / \mu$.
- `coeffD_eq_zero_iff_coeffH_eq_zero`, `coeffC_eq_zero_iff_coeffG_eq_zero`,
  `coeffs_ne_zero_of_nonresonant`: exact zero-coefficient resonance characterizations and sharp
  non-resonance non-vanishing theorem for $(c(k), d(k), g(k), h(k))$.
- `interfaceJump_not_unscaled_isAmplitudeSolution`, `resonanceGrowthRate`,
  `resonanceGrowthRateCG`: explicit standing-assumption-compliant counterexamples documenting the
  two Section 2–3 statement discrepancies.

## Source correspondence

- Viscosity ordering: standing inequalities $0 < \mu_L < \mu < \mu_R$ in Section 1.
- Outer exponential decay: `IsOuterDecayProfile` and its continuity, boundedness,
  and far-field limit theorems.
- Middle-layer ODE and general solution:
  `IsMiddleLayerODESolution`, `modalProfile`, `isMiddleLayerODESolution_iff_exists_exp`, and
  `isMiddleLayerODESolution_and_isOuterDecayProfile_iff`.
- Lateral interface jump relations and interface wavenumber functions:
  `IsInterfaceJumpSolution`, `edgeTermA`, and `edgeTermB`.
- Algebraic stability system, variable coefficients,
  and nontrivial existence condition: `IsAmplitudeSolution`, `coeffC`, `coeffD`,
  `coeffG`, `coeffH`, `dispersionLHS`, and `exists_nontrivial_isAmplitudeSolution_iff`.
- Non-vanishing coefficient claim and single-exponential elimination (
  in Section 3, Remark 1): `coeffD_eq_zero_iff_coeffH_eq_zero`, `resonance_of_coeffD_eq_zero`,
  `coeffC_eq_zero_iff_coeffG_eq_zero`, `resonance_of_coeffC_eq_zero`, and
  `coeffs_ne_zero_of_nonresonant`.

## Formalization Notes

1. **Normalization factor $\mu$ between – and –**:
   In `arXiv:2211.03519v1`,  defines $E_a(k)$ and $E_b(k)$ already divided by $\mu$,
   whereas – divide only the $\mu_L k$ and $\mu_R k$ terms by $\mu$ and
   not $k E_a(k) / \sigma(k)$ or $k E_b(k) / \sigma(k)$. Substituting  into
   – and multiplying by $\mu / k$ yields the algebraic system
   – with $\sigma(k)$ replaced by $\sigma(k) / \mu$
   (`isInterfaceJumpSolution_modalProfile_iff`). When $\mu \ne 1$, the unscaled equivalence fails
   under all standing physical hypotheses (`interfaceJump_not_unscaled_isAmplitudeSolution`).
2. **Resonance locus in Section 3, Remark 1 ( and )**:
   In `arXiv:2211.03519v1`, Remark 1 asserts $c(k), d(k), g(k), h(k) \ne 0$ for all $k > 0$ and
   writes $\mu_R + \mu$ instead of $\mu_R - \mu$ in the second relation of
    when eliminating $\sigma(m)$ for $d(m) = 0$. In fact, $d(k) = 0 \iff h(k) = 0$
   along $(\mu_R - \mu) E_a(k) = (\mu_L + \mu) E_b(k)$ (`resonance_of_coeffD_eq_zero`), and
   $c(k) = 0 \iff g(k) = 0$ along $(\mu_R + \mu) E_a(k) = (\mu_L - \mu) E_b(k)$
   (`resonance_of_coeffC_eq_zero`). On valid physical parameters satisfying all standing
   inequalities, `resonanceGrowthRate` satisfies the dispersion relation  for all
   $k > 0$ while $d(1) = h(1) = 0$ and $E_a(1) / (\mu_L + \mu) \ne E_b(1) / (\mu_R + \mu)$
   (`resonanceGrowthRate_counterexample`), and `resonanceGrowthRateCG` independently satisfies
    for all $k > 0$ while $c(1) = g(1) = 0$ and
   $(\mu_R - \mu) E_a(1) \ne (\mu_L + \mu) E_b(1)$ (`resonanceGrowthRateCG_counterexample`).
-/

public section

namespace Papers.arxiv_2211_03519

/-! ### 1. Interface Wavenumber Functions -/

/-- Interface wavenumber function $E_a(k) = ((\mu - \mu_L) U k - T_a k^3) / \mu$ at the upstream
interface $x = a$. -/
noncomputable def edgeTermA (μL μ U Ta k : ℝ) : ℝ :=
  ((μ - μL) * U * k - Ta * k ^ 3) / μ

/-- Interface wavenumber function $E_b(k) = ((\mu_R - \mu) U k - T_b k^3) / \mu$ at the downstream
interface $x = b$. -/
noncomputable def edgeTermB (μ μR U Tb k : ℝ) : ℝ :=
  ((μR - μ) * U * k - Tb * k ^ 3) / μ

/-- Definitional unfolding of `edgeTermA`. -/
theorem edgeTermA_def (μL μ U Ta k : ℝ) :
    edgeTermA μL μ U Ta k = ((μ - μL) * U * k - Ta * k ^ 3) / μ := by
  rfl

/-- Definitional unfolding of `edgeTermB`. -/
theorem edgeTermB_def (μ μR U Tb k : ℝ) :
    edgeTermB μ μR U Tb k = ((μR - μ) * U * k - Tb * k ^ 3) / μ := by
  rfl

@[simp, grind =]
theorem edgeTermA_zero (μL μ U Ta : ℝ) : edgeTermA μL μ U Ta 0 = 0 := by
  simp [edgeTermA]

@[simp, grind =]
theorem edgeTermB_zero (μ μR U Tb : ℝ) : edgeTermB μ μR U Tb 0 = 0 := by
  simp [edgeTermB]

@[simp, grind =]
theorem edgeTermA_neg (μL μ U Ta k : ℝ) :
    edgeTermA μL μ U Ta (-k) = -edgeTermA μL μ U Ta k := by
  simp only [edgeTermA]
  ring

@[simp, grind =]
theorem edgeTermB_neg (μ μR U Tb k : ℝ) :
    edgeTermB μ μR U Tb (-k) = -edgeTermB μ μR U Tb k := by
  simp only [edgeTermB]
  ring

/-- Clearing the viscosity denominator in `edgeTermA` when $\mu \ne 0$. -/
theorem mul_edgeTermA {μ : ℝ} (μL U Ta k : ℝ) (hμ : μ ≠ 0) :
    μ * edgeTermA μL μ U Ta k = (μ - μL) * U * k - Ta * k ^ 3 :=
  mul_div_cancel₀ _ hμ

/-- Clearing the viscosity denominator in `edgeTermB` when $\mu \ne 0$. -/
theorem mul_edgeTermB {μ : ℝ} (μR U Tb k : ℝ) (hμ : μ ≠ 0) :
    μ * edgeTermB μ μR U Tb k = (μR - μ) * U * k - Tb * k ^ 3 :=
  mul_div_cancel₀ _ hμ

/-- For positive middle viscosity $\mu > 0$ and positive surface tension $T_a > 0$, the cubic
capillary term dominates so that $E_a(k) \to -\infty$ as $k \to \infty$. -/
theorem tendsto_edgeTermA_atTop (μL : ℝ) {μ : ℝ} (U : ℝ) {Ta : ℝ} (hμ : 0 < μ) (hTa : 0 < Ta) :
    Filter.Tendsto (edgeTermA μL μ U Ta) Filter.atTop Filter.atBot := by
  rw [Filter.tendsto_atBot]
  intro M
  refine Filter.eventually_atTop.2 ⟨max 1 (|(μ - μL) * U| / Ta + 1 + |μ * M| / Ta), fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
  have hk_bound : |(μ - μL) * U| / Ta + 1 + |μ * M| / Ta ≤ k := le_trans (le_max_right _ _) hk
  have hM_nonneg : 0 ≤ |μ * M| / Ta := div_nonneg (abs_nonneg _) hTa.le
  have hk_lin : |(μ - μL) * U| / Ta + 1 ≤ k := by linarith
  have hk_sq : k ≤ k ^ 2 := by nlinarith
  have hTa_k : |(μ - μL) * U| + Ta ≤ Ta * k := by
    have h := mul_le_mul_of_nonneg_left hk_lin hTa.le
    field_simp [hTa.ne'] at h
    linarith
  have hTa_k2 : (μ - μL) * U + Ta ≤ Ta * k ^ 2 := by
    have habs : (μ - μL) * U ≤ |(μ - μL) * U| := le_abs_self _
    have hmul : Ta * k ≤ Ta * k ^ 2 := mul_le_mul_of_nonneg_left hk_sq hTa.le
    linarith
  have hTa_M : -μ * M ≤ Ta * k := by
    have h1 : |μ * M| / Ta ≤ k := by
      have h0 : 0 ≤ |(μ - μL) * U| / Ta + 1 := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hTa.le
    field_simp [hTa.ne'] at h2
    have h3 : -μ * M ≤ |μ * M| := by
      simpa [neg_mul] using neg_le_abs (μ * M)
    linarith
  have hnum : (μ - μL) * U * k - Ta * k ^ 3 ≤ μ * M := by
    have hmul := mul_le_mul_of_nonneg_right hTa_k2 hk_pos.le
    nlinarith
  rw [edgeTermA, div_le_iff₀ hμ]
  linarith

/-- For positive middle viscosity $\mu > 0$ and positive surface tension $T_b > 0$, the cubic
capillary term dominates so that $E_b(k) \to -\infty$ as $k \to \infty$. -/
theorem tendsto_edgeTermB_atTop {μ : ℝ} (μR U : ℝ) {Tb : ℝ} (hμ : 0 < μ) (hTb : 0 < Tb) :
    Filter.Tendsto (edgeTermB μ μR U Tb) Filter.atTop Filter.atBot := by
  have heq : edgeTermB μ μR U Tb = edgeTermA (2 * μ - μR) μ U Tb := by
    ext k
    simp only [edgeTermA, edgeTermB]
    ring
  rw [heq]
  exact tendsto_edgeTermA_atTop (2 * μ - μR) U hμ hTb

/-- For $\mu > 0$ and $T_a > 0$, $E_a(k) < 0$ for all sufficiently large wavenumbers $k$. -/
theorem eventually_edgeTermA_lt_zero (μL : ℝ) {μ : ℝ} (U : ℝ) {Ta : ℝ}
    (hμ : 0 < μ) (hTa : 0 < Ta) :
    ∀ᶠ k in Filter.atTop, edgeTermA μL μ U Ta k < 0 :=
  (tendsto_edgeTermA_atTop μL U hμ hTa).eventually (Filter.eventually_lt_atBot 0)

/-- For $\mu > 0$ and $T_b > 0$, $E_b(k) < 0$ for all sufficiently large wavenumbers $k$. -/
theorem eventually_edgeTermB_lt_zero {μ : ℝ} (μR U : ℝ) {Tb : ℝ}
    (hμ : 0 < μ) (hTb : 0 < Tb) :
    ∀ᶠ k in Filter.atTop, edgeTermB μ μR U Tb k < 0 :=
  (tendsto_edgeTermB_atTop μR U hμ hTb).eventually (Filter.eventually_lt_atBot 0)

/-! ### 2. Outer Exponential Decay, Middle-Layer ODE, and Modal Profiles -/

/-- A profile $f : \mathbb{R} \to \mathbb{R}$ satisfies the outer Saffman-Taylor exponential decay
relations relative to interfaces $a, b$ and wavenumber $k$ if $f(x) = f(a) e^{k(x - a)}$ for all
$x \le a$ and $f(x) = f(b) e^{-k(x - b)}$ for all $x \ge b$. -/
def IsOuterDecayProfile (a b k : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ≤ a, f x = f a * Real.exp (k * (x - a))) ∧
    (∀ x ≥ b, f x = f b * Real.exp (-k * (x - b)))

@[simp, grind =]
theorem isOuterDecayProfile_iff {a b k : ℝ} {f : ℝ → ℝ} :
    IsOuterDecayProfile a b k f ↔
      (∀ x ≤ a, f x = f a * Real.exp (k * (x - a))) ∧
        (∀ x ≥ b, f x = f b * Real.exp (-k * (x - b))) :=
  Iff.rfl

/-- For positive wavenumber $k > 0$, any outer-decay profile vanishes as $x \to -\infty$. -/
theorem IsOuterDecayProfile.tendsto_atBot {a b k : ℝ} {f : ℝ → ℝ}
    (hk : 0 < k) (hf : IsOuterDecayProfile a b k f) :
    Filter.Tendsto f Filter.atBot (nhds 0) := by
  have heq : (fun x ↦ f a * Real.exp (k * (x - a))) =ᶠ[Filter.atBot] f :=
    Filter.eventually_atBot.2 ⟨a, fun x hx ↦ (hf.1 x hx).symm⟩
  refine Filter.Tendsto.congr' heq ?_
  have hsub : Filter.Tendsto (fun x ↦ x - a) Filter.atBot Filter.atBot :=
    Filter.tendsto_id.atBot_add tendsto_const_nhds
  have hmul : Filter.Tendsto (fun x ↦ k * (x - a)) Filter.atBot Filter.atBot :=
    Filter.Tendsto.const_mul_atBot hk hsub
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hmul)

/-- For positive wavenumber $k > 0$, any outer-decay profile vanishes as $x \to +\infty$. -/
theorem IsOuterDecayProfile.tendsto_atTop {a b k : ℝ} {f : ℝ → ℝ}
    (hk : 0 < k) (hf : IsOuterDecayProfile a b k f) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have heq : (fun x ↦ f b * Real.exp (-k * (x - b))) =ᶠ[Filter.atTop] f :=
    Filter.eventually_atTop.2 ⟨b, fun x hx ↦ (hf.2 x hx).symm⟩
  refine Filter.Tendsto.congr' heq ?_
  have hsub : Filter.Tendsto (fun x ↦ x - b) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_add tendsto_const_nhds
  have hmul : Filter.Tendsto (fun x ↦ -k * (x - b)) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hk) hsub
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hmul)

private lemma univ_eq_Iic_union_Icc_union_Ici (a b : ℝ) :
    (Set.univ : Set ℝ) = Set.Iic a ∪ (Set.Icc a b ∪ Set.Ici b) := by
  ext x
  simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, true_iff]
  by_cases hxa : x ≤ a
  · exact Or.inl hxa
  · right
    by_cases hxb : x ≤ b
    · exact Or.inl ⟨le_of_not_ge hxa, hxb⟩
    · exact Or.inr (le_of_not_ge hxb)

/-- An outer-decay profile that is continuous on $[a, b]$ is continuous on all of $\mathbb{R}$. -/
theorem IsOuterDecayProfile.continuous {a b k : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hf : IsOuterDecayProfile a b k f) :
    Continuous f := by
  rw [← continuousOn_univ, univ_eq_Iic_union_Icc_union_Ici a b]
  have h_left : ContinuousOn f (Set.Iic a) := by
    refine (Continuous.continuousOn ?_).congr fun x hx ↦ hf.1 x hx
    fun_prop
  have h_right : ContinuousOn f (Set.Ici b) := by
    refine (Continuous.continuousOn ?_).congr fun x hx ↦ hf.2 x hx
    fun_prop
  exact (continuousOn_union_iff_of_isClosed isClosed_Iic
    (isClosed_Icc.union isClosed_Ici)).2 ⟨h_left,
      (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Ici).2 ⟨hf_cont, h_right⟩⟩

/-- For nonnegative wavenumber $k \ge 0$, any outer-decay profile that is continuous on $[a, b]$
has bounded range on $\mathbb{R}$. -/
theorem IsOuterDecayProfile.isBounded_range {a b k : ℝ} {f : ℝ → ℝ}
    (hk : 0 ≤ k) (hf_cont : ContinuousOn f (Set.Icc a b)) (hf : IsOuterDecayProfile a b k f) :
    Bornology.IsBounded (Set.range f) := by
  rw [← Set.image_univ, univ_eq_Iic_union_Icc_union_Ici a b, Set.image_union, Set.image_union]
  have hb_left : Bornology.IsBounded (f '' Set.Iic a) := by
    refine Metric.isBounded_Icc (-|f a|) |f a| |>.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_Icc, ← abs_le, hf.1 x hx, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (k * (x - a)) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.2 hx))
    exact mul_le_of_le_one_right (abs_nonneg _) hexp
  have hb_mid : Bornology.IsBounded (f '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hf_cont).isBounded
  have hb_right : Bornology.IsBounded (f '' Set.Ici b) := by
    refine Metric.isBounded_Icc (-|f b|) |f b| |>.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_Icc, ← abs_le, hf.2 x hx, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-k * (x - b)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hsub : 0 ≤ x - b := sub_nonneg.2 hx
      nlinarith
    exact mul_le_of_le_one_right (abs_nonneg _) hexp
  exact hb_left.union (hb_mid.union hb_right)

/-- Upstream outer lateral derivative $f_x^-(a) = k f(a)$ of an outer-decay profile. -/
theorem IsOuterDecayProfile.hasDerivWithinAt_Iio {a b k : ℝ} {f : ℝ → ℝ}
    (hf : IsOuterDecayProfile a b k f) :
    HasDerivWithinAt f (k * f a) (Set.Iio a) a := by
  have hg : HasDerivAt (fun x ↦ f a * Real.exp (k * (x - a))) (k * f a) a := by
    have hlin : HasDerivAt (fun x ↦ k * (x - a)) (k * 1) a :=
      ((hasDerivAt_id a).sub_const a).const_mul k
    have hexp : HasDerivAt (fun x ↦ Real.exp (k * (x - a)))
        (Real.exp (k * (a - a)) * (k * 1)) a := hlin.exp
    convert hexp.const_mul (f a) using 1
    simp [mul_comm]
  exact hg.hasDerivWithinAt.congr (fun x hx ↦ hf.1 x hx.le) (hf.1 a le_rfl)

/-- Upstream outer lateral `derivWithin` value `derivWithin f (Set.Iio a) a = k * f a`. -/
theorem IsOuterDecayProfile.derivWithin_Iio {a b k : ℝ} {f : ℝ → ℝ}
    (hf : IsOuterDecayProfile a b k f) :
    derivWithin f (Set.Iio a) a = k * f a :=
  hf.hasDerivWithinAt_Iio.derivWithin (uniqueDiffWithinAt_Iio a)

/-- Downstream outer lateral derivative $f_x^+(b) = -k f(b)$ of an outer-decay profile. -/
theorem IsOuterDecayProfile.hasDerivWithinAt_Ioi {a b k : ℝ} {f : ℝ → ℝ}
    (hf : IsOuterDecayProfile a b k f) :
    HasDerivWithinAt f (-k * f b) (Set.Ioi b) b := by
  have hg : HasDerivAt (fun x ↦ f b * Real.exp (-k * (x - b))) (-k * f b) b := by
    have hlin : HasDerivAt (fun x ↦ -k * (x - b)) (-k * 1) b :=
      ((hasDerivAt_id b).sub_const b).const_mul (-k)
    have hexp : HasDerivAt (fun x ↦ Real.exp (-k * (x - b)))
        (Real.exp (-k * (b - b)) * (-k * 1)) b := hlin.exp
    convert hexp.const_mul (f b) using 1
    simp [mul_comm]
  exact hg.hasDerivWithinAt.congr (fun x hx ↦ hf.2 x hx.le) (hf.2 b le_rfl)

/-- Downstream outer lateral `derivWithin` value `derivWithin f (Set.Ioi b) b = -k * f b`. -/
theorem IsOuterDecayProfile.derivWithin_Ioi {a b k : ℝ} {f : ℝ → ℝ}
    (hf : IsOuterDecayProfile a b k f) :
    derivWithin f (Set.Ioi b) b = -k * f b :=
  hf.hasDerivWithinAt_Ioi.derivWithin (uniqueDiffWithinAt_Ioi b)

/-- Global normal-mode amplitude profile matching $A e^{k x} + B e^{-k x}$ on $[a, b]$ and extended
continuously by Saffman-Taylor exponential decay on $(-\infty, a)$ and $(b, \infty)$. -/
noncomputable def modalProfile (a b k A B x : ℝ) : ℝ :=
  if x < a then
    (A * Real.exp (k * a) + B * Real.exp (-k * a)) * Real.exp (k * (x - a))
  else if b < x then
    (A * Real.exp (k * b) + B * Real.exp (-k * b)) * Real.exp (-k * (x - b))
  else
    A * Real.exp (k * x) + B * Real.exp (-k * x)

/-- Definitional unfolding of `modalProfile`. -/
theorem modalProfile_def (a b k A B x : ℝ) :
    modalProfile a b k A B x =
      if x < a then
        (A * Real.exp (k * a) + B * Real.exp (-k * a)) * Real.exp (k * (x - a))
      else if b < x then
        (A * Real.exp (k * b) + B * Real.exp (-k * b)) * Real.exp (-k * (x - b))
      else
        A * Real.exp (k * x) + B * Real.exp (-k * x) := by
  rfl

@[simp, grind =]
theorem modalProfile_of_mem_Icc {a b : ℝ} (k A B : ℝ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    modalProfile a b k A B x = A * Real.exp (k * x) + B * Real.exp (-k * x) := by
  have hna : ¬ x < a := not_lt.2 hx.1
  have hnb : ¬ b < x := not_lt.2 hx.2
  simp [modalProfile, hna, hnb]

/-- Value of `modalProfile` at the upstream interface $x = a$ when $a \le b$. -/
theorem modalProfile_apply_left {a b : ℝ} (hab : a ≤ b) (k A B : ℝ) :
    modalProfile a b k A B a = A * Real.exp (k * a) + B * Real.exp (-k * a) :=
  modalProfile_of_mem_Icc k A B ⟨le_rfl, hab⟩

/-- Value of `modalProfile` at the downstream interface $x = b$ when $a \le b$. -/
theorem modalProfile_apply_right {a b : ℝ} (hab : a ≤ b) (k A B : ℝ) :
    modalProfile a b k A B b = A * Real.exp (k * b) + B * Real.exp (-k * b) :=
  modalProfile_of_mem_Icc k A B ⟨hab, le_rfl⟩

/-- Evaluation of `modalProfile` on $(-\infty, a]$ when $a \le b$. -/
theorem modalProfile_of_le_left {a b : ℝ} (hab : a ≤ b) (k A B : ℝ) {x : ℝ} (hx : x ≤ a) :
    modalProfile a b k A B x =
      (A * Real.exp (k * a) + B * Real.exp (-k * a)) * Real.exp (k * (x - a)) := by
  rcases hx.lt_or_eq with hlt | rfl
  · simp [modalProfile, hlt]
  · simp [modalProfile_apply_left hab]

/-- Evaluation of `modalProfile` on $[b, \infty)$ when $a \le b$. -/
theorem modalProfile_of_ge_right {a b : ℝ} (hab : a ≤ b) (k A B : ℝ) {x : ℝ} (hx : b ≤ x) :
    modalProfile a b k A B x =
      (A * Real.exp (k * b) + B * Real.exp (-k * b)) * Real.exp (-k * (x - b)) := by
  rcases hx.lt_or_eq with hgt | rfl
  · have hna : ¬ x < a := not_lt.2 (hab.trans hgt.le)
    simp [modalProfile, hna, hgt]
  · simp [modalProfile_apply_right hab]

/-- Every `modalProfile` with $a \le b$ satisfies the outer exponential decay condition. -/
theorem isOuterDecayProfile_modalProfile {a b : ℝ} (hab : a ≤ b) (k A B : ℝ) :
    IsOuterDecayProfile a b k (modalProfile a b k A B) :=
  ⟨fun _ hx ↦ by rw [modalProfile_of_le_left hab k A B hx, modalProfile_apply_left hab],
    fun _ hx ↦ by rw [modalProfile_of_ge_right hab k A B hx, modalProfile_apply_right hab]⟩

/-- Every `modalProfile` is continuous on $[a, b]$. -/
theorem continuousOn_modalProfile_Icc (a b k A B : ℝ) :
    ContinuousOn (modalProfile a b k A B) (Set.Icc a b) := by
  refine (Continuous.continuousOn ?_).congr fun x hx ↦ modalProfile_of_mem_Icc k A B hx
  fun_prop

/-- Every `modalProfile` with $a \le b$ is globally continuous on $\mathbb{R}$. -/
theorem continuous_modalProfile {a b : ℝ} (hab : a ≤ b) (k A B : ℝ) :
    Continuous (modalProfile a b k A B) :=
  (isOuterDecayProfile_modalProfile hab k A B).continuous (continuousOn_modalProfile_Icc a b k A B)

/-- Every `modalProfile` with $a \le b$ and $k \ge 0$ is globally bounded on $\mathbb{R}$. -/
theorem isBounded_range_modalProfile {a b : ℝ} (hab : a ≤ b) {k : ℝ} (hk : 0 ≤ k) (A B : ℝ) :
    Bornology.IsBounded (Set.range (modalProfile a b k A B)) :=
  (isOuterDecayProfile_modalProfile hab k A B).isBounded_range hk
    (continuousOn_modalProfile_Icc a b k A B)

private lemma hasDerivAt_exp_combo (k A B x : ℝ) :
    HasDerivAt (fun y ↦ A * Real.exp (k * y) + B * Real.exp (-k * y))
      (k * (A * Real.exp (k * x) - B * Real.exp (-k * x))) x := by
  have h1 : HasDerivAt (fun y ↦ A * Real.exp (k * y)) (A * (Real.exp (k * x) * (k * 1))) x :=
    (((hasDerivAt_id x).const_mul k).exp).const_mul A
  have h2 : HasDerivAt (fun y ↦ B * Real.exp (-k * y)) (B * (Real.exp (-k * x) * (-k * 1))) x :=
    (((hasDerivAt_id x).const_mul (-k)).exp).const_mul B
  convert h1.add h2 using 1
  ring

private lemma hasDerivAt_exp_combo_deriv (k A B x : ℝ) :
    HasDerivAt (fun y ↦ k * (A * Real.exp (k * y) - B * Real.exp (-k * y)))
      (k ^ 2 * (A * Real.exp (k * x) + B * Real.exp (-k * x))) x := by
  have h := (hasDerivAt_exp_combo k A (-B) x).const_mul k
  convert h using 1
  · ext y; ring
  · ring

/-- Interior right-hand derivative of `modalProfile` at the upstream interface $x = a$ when
$a < b$. -/
theorem hasDerivWithinAt_modalProfile_Ioi {a b : ℝ} (hab : a < b) (k A B : ℝ) :
    HasDerivWithinAt (modalProfile a b k A B)
      (k * (A * Real.exp (k * a) - B * Real.exp (-k * a))) (Set.Ioi a) a := by
  have hg := (hasDerivAt_exp_combo k A B a).hasDerivWithinAt (s := Set.Ioi a)
  have hev : modalProfile a b k A B =ᶠ[nhdsWithin a (Set.Ioi a)]
      fun y ↦ A * Real.exp (k * y) + B * Real.exp (-k * y) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hab)] with y hy1 hy2
    exact modalProfile_of_mem_Icc k A B ⟨hy1.le, hy2.le⟩
  exact hg.congr_of_eventuallyEq hev (modalProfile_apply_left hab.le k A B)

/-- Interior right-hand `derivWithin` of `modalProfile` at $x = a$ when $a < b$. -/
theorem derivWithin_modalProfile_Ioi {a b : ℝ} (hab : a < b) (k A B : ℝ) :
    derivWithin (modalProfile a b k A B) (Set.Ioi a) a =
      k * (A * Real.exp (k * a) - B * Real.exp (-k * a)) :=
  (hasDerivWithinAt_modalProfile_Ioi hab k A B).derivWithin (uniqueDiffWithinAt_Ioi a)

/-- Interior left-hand derivative of `modalProfile` at the downstream interface $x = b$ when
$a < b$. -/
theorem hasDerivWithinAt_modalProfile_Iio {a b : ℝ} (hab : a < b) (k A B : ℝ) :
    HasDerivWithinAt (modalProfile a b k A B)
      (k * (A * Real.exp (k * b) - B * Real.exp (-k * b))) (Set.Iio b) b := by
  have hg := (hasDerivAt_exp_combo k A B b).hasDerivWithinAt (s := Set.Iio b)
  have hev : modalProfile a b k A B =ᶠ[nhdsWithin b (Set.Iio b)]
      fun y ↦ A * Real.exp (k * y) + B * Real.exp (-k * y) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab),
      self_mem_nhdsWithin] with y hy1 hy2
    exact modalProfile_of_mem_Icc k A B ⟨hy1.le, hy2.le⟩
  exact hg.congr_of_eventuallyEq hev (modalProfile_apply_right hab.le k A B)

/-- Interior left-hand `derivWithin` of `modalProfile` at $x = b$ when $a < b$. -/
theorem derivWithin_modalProfile_Iio {a b : ℝ} (hab : a < b) (k A B : ℝ) :
    derivWithin (modalProfile a b k A B) (Set.Iio b) b =
      k * (A * Real.exp (k * b) - B * Real.exp (-k * b)) :=
  (hasDerivWithinAt_modalProfile_Iio hab k A B).derivWithin (uniqueDiffWithinAt_Iio b)

/-- A profile $f : \mathbb{R} \to \mathbb{R}$ solves the middle-layer normal-mode differential
equation $f''(x) - k^2 f(x) = 0$ on $(a, b)$ if it is continuous on $[a, b]$ and twice
differentiable at every interior point $x \in (a, b)$ with $f''(x) - k^2 f(x) = 0$. -/
def IsMiddleLayerODESolution (a b k : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Icc a b) ∧
    ∀ x ∈ Set.Ioo a b,
      DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x ∧ deriv (deriv f) x - k ^ 2 * f x = 0

@[simp, grind =]
theorem isMiddleLayerODESolution_iff {a b k : ℝ} {f : ℝ → ℝ} :
    IsMiddleLayerODESolution a b k f ↔
      ContinuousOn f (Set.Icc a b) ∧
        ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x ∧
          deriv (deriv f) x - k ^ 2 * f x = 0 :=
  Iff.rfl

/-- Any function matching $A e^{k x} + B e^{-k x}$ on $[a, b]$ solves the middle-layer ODE. -/
theorem isMiddleLayerODESolution_of_eq_exp_combo {a b k A B : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, f x = A * Real.exp (k * x) + B * Real.exp (-k * x)) :
    IsMiddleLayerODESolution a b k f := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · refine (Continuous.continuousOn ?_).congr fun x hx ↦ hf x hx
    fun_prop
  · have hev_f : f =ᶠ[nhds x] fun y ↦ A * Real.exp (k * y) + B * Real.exp (-k * y) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact hf y ⟨hy.1.le, hy.2.le⟩
    have hdf_at : ∀ y ∈ Set.Ioo a b,
        HasDerivAt f (k * (A * Real.exp (k * y) - B * Real.exp (-k * y))) y := by
      intro y hy
      refine (hasDerivAt_exp_combo k A B y).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      exact hf z ⟨hz.1.le, hz.2.le⟩
    have hev_df : deriv f =ᶠ[nhds x]
        fun y ↦ k * (A * Real.exp (k * y) - B * Real.exp (-k * y)) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact (hdf_at y hy).deriv
    have hd2f : HasDerivAt (deriv f)
        (k ^ 2 * (A * Real.exp (k * x) + B * Real.exp (-k * x))) x :=
      (hasDerivAt_exp_combo_deriv k A B x).congr_of_eventuallyEq hev_df
    refine ⟨(hdf_at x hx).differentiableAt, hd2f.differentiableAt, ?_⟩
    rw [hd2f.deriv, hf x ⟨hx.1.le, hx.2.le⟩, sub_self]

/-- Every `modalProfile` solves the middle-layer ODE $f''(x) - k^2 f(x) = 0$ on $(a, b)$. -/
theorem isMiddleLayerODESolution_modalProfile (a b k A B : ℝ) :
    IsMiddleLayerODESolution a b k (modalProfile a b k A B) :=
  isMiddleLayerODESolution_of_eq_exp_combo fun _ hx ↦ modalProfile_of_mem_Icc k A B hx

/-- General solution classification for the middle-layer ODE: for $a < b$ and $k > 0$, a function
solves $f''(x) - k^2 f(x) = 0$ on $(a, b)$ with continuity on $[a, b]$ if and only if it is an
exponential linear combination $A e^{k x} + B e^{-k x}$ on $[a, b]$. -/
theorem isMiddleLayerODESolution_iff_exists_exp {a b k : ℝ} (hab : a < b) (hk : 0 < k)
    (f : ℝ → ℝ) :
    IsMiddleLayerODESolution a b k f ↔
      ∃ A B : ℝ, ∀ x ∈ Set.Icc a b, f x = A * Real.exp (k * x) + B * Real.exp (-k * x) := by
  constructor
  · intro hf
    let u : ℝ → ℝ := fun x ↦ Real.exp (-k * x) * (deriv f x + k * f x)
    let v : ℝ → ℝ := fun x ↦ Real.exp (k * x) * (deriv f x - k * f x)
    have hu_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt u 0 x := by
      intro x hx
      obtain ⟨hf1, hf2, hode⟩ := hf.2 x hx
      have hexp : HasDerivAt (fun y ↦ Real.exp (-k * y)) (Real.exp (-k * x) * (-k * 1)) x :=
        ((hasDerivAt_id x).const_mul (-k)).exp
      have hlin : HasDerivAt (fun y ↦ deriv f y + k * f y)
          (deriv (deriv f) x + k * deriv f x) x :=
        hf2.hasDerivAt.add (hf1.hasDerivAt.const_mul k)
      convert hexp.mul hlin using 1
      have hdd : deriv (deriv f) x = k ^ 2 * f x := sub_eq_zero.1 hode
      rw [hdd]
      ring
    have hv_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt v 0 x := by
      intro x hx
      obtain ⟨hf1, hf2, hode⟩ := hf.2 x hx
      have hexp : HasDerivAt (fun y ↦ Real.exp (k * y)) (Real.exp (k * x) * (k * 1)) x :=
        ((hasDerivAt_id x).const_mul k).exp
      have hlin : HasDerivAt (fun y ↦ deriv f y - k * f y)
          (deriv (deriv f) x - k * deriv f x) x :=
        hf2.hasDerivAt.sub (hf1.hasDerivAt.const_mul k)
      convert hexp.mul hlin using 1
      have hdd : deriv (deriv f) x = k ^ 2 * f x := sub_eq_zero.1 hode
      rw [hdd]
      ring
    have hm : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    have hu_const : ∀ x ∈ Set.Ioo a b, u x = u ((a + b) / 2) := fun x hx ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun y hy ↦ (hu_deriv y hy).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ (hu_deriv y hy).deriv) hx hm
    have hv_const : ∀ x ∈ Set.Ioo a b, v x = v ((a + b) / 2) := fun x hx ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun y hy ↦ (hv_deriv y hy).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ (hv_deriv y hy).deriv) hx hm
    refine ⟨u ((a + b) / 2) / (2 * k), -v ((a + b) / 2) / (2 * k), ?_⟩
    have heq_Ioo : Set.EqOn f
        (fun x ↦ (u ((a + b) / 2) / (2 * k)) * Real.exp (k * x) +
          (-v ((a + b) / 2) / (2 * k)) * Real.exp (-k * x)) (Set.Ioo a b) := by
      intro x hx
      have hu_eq : deriv f x + k * f x = u ((a + b) / 2) * Real.exp (k * x) := by
        rw [← hu_const x hx]
        simp only [u]
        calc
          deriv f x + k * f x =
              (Real.exp (-k * x) * Real.exp (k * x)) * (deriv f x + k * f x) := by
            rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
          _ = Real.exp (-k * x) * (deriv f x + k * f x) * Real.exp (k * x) := by ring
      have hv_eq : deriv f x - k * f x = v ((a + b) / 2) * Real.exp (-k * x) := by
        rw [← hv_const x hx]
        simp only [v]
        calc
          deriv f x - k * f x =
              (Real.exp (k * x) * Real.exp (-k * x)) * (deriv f x - k * f x) := by
            rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
          _ = Real.exp (k * x) * (deriv f x - k * f x) * Real.exp (-k * x) := by ring
      have hsub : 2 * k * f x =
          u ((a + b) / 2) * Real.exp (k * x) - v ((a + b) / 2) * Real.exp (-k * x) := by linarith
      have h2k : 2 * k ≠ 0 := by positivity
      dsimp only
      apply mul_left_cancel₀ h2k
      rw [hsub]
      calc
        u ((a + b) / 2) * Real.exp (k * x) - v ((a + b) / 2) * Real.exp (-k * x) =
            (2 * k * (u ((a + b) / 2) / (2 * k))) * Real.exp (k * x) +
              (2 * k * (-v ((a + b) / 2) / (2 * k))) * Real.exp (-k * x) := by
          rw [mul_div_cancel₀ _ h2k, mul_div_cancel₀ _ h2k]; ring
        _ = 2 * k * (u ((a + b) / 2) / (2 * k) * Real.exp (k * x) +
              -v ((a + b) / 2) / (2 * k) * Real.exp (-k * x)) := by ring
    have hg_cont : ContinuousOn
        (fun x ↦ (u ((a + b) / 2) / (2 * k)) * Real.exp (k * x) +
          (-v ((a + b) / 2) / (2 * k)) * Real.exp (-k * x)) (Set.Icc a b) := by
      refine Continuous.continuousOn ?_
      fun_prop
    exact heq_Ioo.of_subset_closure hf.1 hg_cont Set.Ioo_subset_Icc_self
      (by rw [closure_Ioo hab.ne])
  · rintro ⟨A, B, hAB⟩
    exact isMiddleLayerODESolution_of_eq_exp_combo hAB

/-- Uniqueness of the exponential amplitudes $(A, B)$ on $[a, b]$ when $a < b$ and $k > 0$. -/
theorem exp_combo_eq_on_Icc_iff {a b k : ℝ} (hab : a < b) (hk : 0 < k) {A₁ B₁ A₂ B₂ : ℝ} :
    (∀ x ∈ Set.Icc a b,
      A₁ * Real.exp (k * x) + B₁ * Real.exp (-k * x) =
        A₂ * Real.exp (k * x) + B₂ * Real.exp (-k * x)) ↔
      A₁ = A₂ ∧ B₁ = B₂ := by
  constructor
  · intro h
    have ha := h a ⟨le_rfl, hab.le⟩
    have hb := h b ⟨hab.le, le_rfl⟩
    have hdet : (A₁ - A₂) * (Real.exp (k * (a - b)) - Real.exp (k * (b - a))) = 0 := by
      have hexp1 : Real.exp (k * (a - b)) = Real.exp (k * a) * Real.exp (-k * b) := by
        rw [← Real.exp_add]; ring_nf
      have hexp2 : Real.exp (k * (b - a)) = Real.exp (k * b) * Real.exp (-k * a) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp1, hexp2]
      linear_combination Real.exp (-k * b) * ha - Real.exp (-k * a) * hb
    have hne : Real.exp (k * (a - b)) - Real.exp (k * (b - a)) ≠ 0 := by
      intro hzero
      have hinj := Real.exp_injective (sub_eq_zero.1 hzero)
      nlinarith
    have hA : A₁ = A₂ := sub_eq_zero.1 ((mul_eq_zero.1 hdet).resolve_right hne)
    subst hA
    have hB0 : (B₁ - B₂) * Real.exp (-k * a) = 0 := by linarith
    exact ⟨rfl, sub_eq_zero.1 ((mul_eq_zero.1 hB0).resolve_right (Real.exp_ne_zero _))⟩
  · rintro ⟨rfl, rfl⟩ _ _
    rfl

/-- Uniqueness of the amplitudes $(A, B)$ in `modalProfile` when $a < b$ and $k > 0$. -/
theorem modalProfile_eq_iff {a b k : ℝ} (hab : a < b) (hk : 0 < k) {A₁ B₁ A₂ B₂ : ℝ} :
    modalProfile a b k A₁ B₁ = modalProfile a b k A₂ B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ := by
  constructor
  · intro h
    refine (exp_combo_eq_on_Icc_iff hab hk).1 fun x hx ↦ ?_
    simpa [modalProfile_of_mem_Icc k _ _ hx] using congr_fun h x
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Global characterization of normal-mode profiles on $\mathbb{R}$: for $a < b$ and $k > 0$, a
function satisfies both the middle-layer ODE on $(a, b)$ (continuous on $[a, b]$) and outer
exponential decay if and only if it is `modalProfile a b k A B` for some $(A, B)$. -/
theorem isMiddleLayerODESolution_and_isOuterDecayProfile_iff {a b k : ℝ} (hab : a < b) (hk : 0 < k)
    (f : ℝ → ℝ) :
    IsMiddleLayerODESolution a b k f ∧ IsOuterDecayProfile a b k f ↔
      ∃ A B : ℝ, f = modalProfile a b k A B := by
  constructor
  · rintro ⟨hode, hout⟩
    obtain ⟨A, B, hAB⟩ := (isMiddleLayerODESolution_iff_exists_exp hab hk f).1 hode
    refine ⟨A, B, funext fun x ↦ ?_⟩
    by_cases hxa : x < a
    · rw [hout.1 x hxa.le, hAB a ⟨le_rfl, hab.le⟩, modalProfile_of_le_left hab.le k A B hxa.le]
    · by_cases hbx : b < x
      · rw [hout.2 x hbx.le, hAB b ⟨hab.le, le_rfl⟩, modalProfile_of_ge_right hab.le k A B hbx.le]
      · have hx : x ∈ Set.Icc a b := ⟨not_lt.1 hxa, not_lt.1 hbx⟩
        rw [hAB x hx, modalProfile_of_mem_Icc k A B hx]
  · rintro ⟨A, B, rfl⟩
    exact ⟨isMiddleLayerODESolution_modalProfile a b k A B,
      isOuterDecayProfile_modalProfile hab.le k A B⟩

/-! ### 3. Interface Jump Conditions, Algebraic Amplitude System, and First Discrepancy -/

/-- Lateral derivative jump conditions for a normal-mode profile $f$ at the interfaces $x = a^+$
and $x = b^-$ with wavenumber $k$ and growth rate value $\sigma_k = \sigma(k)$. -/
def IsInterfaceJumpSolution (μL μ μR U a b Ta Tb k σk : ℝ) (f : ℝ → ℝ) : Prop :=
  derivWithin f (Set.Ioi a) a = (-k * edgeTermA μL μ U Ta k / σk + μL * k / μ) * f a ∧
    derivWithin f (Set.Iio b) b = (k * edgeTermB μ μR U Tb k / σk - μR * k / μ) * f b

@[simp, grind =]
theorem isInterfaceJumpSolution_iff {μL μ μR U a b Ta Tb k σk : ℝ} {f : ℝ → ℝ} :
    IsInterfaceJumpSolution μL μ μR U a b Ta Tb k σk f ↔
      derivWithin f (Set.Ioi a) a = (-k * edgeTermA μL μ U Ta k / σk + μL * k / μ) * f a ∧
        derivWithin f (Set.Iio b) b = (k * edgeTermB μ μR U Tb k / σk - μR * k / μ) * f b :=
  Iff.rfl

/-- Variable coefficient $c(k) = \mu_L - \mu - E_a(k) / \sigma(k)$ of the algebraic stability
system at $x = a$. -/
noncomputable def coeffC (μL μ U Ta : ℝ) (σ : ℝ → ℝ) (k : ℝ) : ℝ :=
  μL - μ - edgeTermA μL μ U Ta k / σ k

/-- Variable coefficient $d(k) = \mu_L + \mu - E_a(k) / \sigma(k)$ of the algebraic stability
system at $x = a$. -/
noncomputable def coeffD (μL μ U Ta : ℝ) (σ : ℝ → ℝ) (k : ℝ) : ℝ :=
  μL + μ - edgeTermA μL μ U Ta k / σ k

/-- Variable coefficient $g(k) = \mu_R + \mu - E_b(k) / \sigma(k)$ of the algebraic stability
system at $x = b$. -/
noncomputable def coeffG (μ μR U Tb : ℝ) (σ : ℝ → ℝ) (k : ℝ) : ℝ :=
  μR + μ - edgeTermB μ μR U Tb k / σ k

/-- Variable coefficient $h(k) = \mu_R - \mu - E_b(k) / \sigma(k)$ of the algebraic stability
system at $x = b$. -/
noncomputable def coeffH (μ μR U Tb : ℝ) (σ : ℝ → ℝ) (k : ℝ) : ℝ :=
  μR - μ - edgeTermB μ μR U Tb k / σ k

/-- Definitional unfolding of `coeffC`. -/
theorem coeffC_def (μL μ U Ta : ℝ) (σ : ℝ → ℝ) (k : ℝ) :
    coeffC μL μ U Ta σ k = μL - μ - edgeTermA μL μ U Ta k / σ k := by
  rfl

/-- Definitional unfolding of `coeffD`. -/
theorem coeffD_def (μL μ U Ta : ℝ) (σ : ℝ → ℝ) (k : ℝ) :
    coeffD μL μ U Ta σ k = μL + μ - edgeTermA μL μ U Ta k / σ k := by
  rfl

/-- Definitional unfolding of `coeffG`. -/
theorem coeffG_def (μ μR U Tb : ℝ) (σ : ℝ → ℝ) (k : ℝ) :
    coeffG μ μR U Tb σ k = μR + μ - edgeTermB μ μR U Tb k / σ k := by
  rfl

/-- Definitional unfolding of `coeffH`. -/
theorem coeffH_def (μ μR U Tb : ℝ) (σ : ℝ → ℝ) (k : ℝ) :
    coeffH μ μR U Tb σ k = μR - μ - edgeTermB μ μR U Tb k / σ k := by
  rfl

@[simp, grind =]
theorem coeffC_sub_coeffD (μL μ U Ta : ℝ) (σ : ℝ → ℝ) (k : ℝ) :
    coeffC μL μ U Ta σ k - coeffD μL μ U Ta σ k = -2 * μ := by
  simp only [coeffC, coeffD]
  ring

@[simp, grind =]
theorem coeffD_sub_coeffC (μL μ U Ta : ℝ) (σ : ℝ → ℝ) (k : ℝ) :
    coeffD μL μ U Ta σ k - coeffC μL μ U Ta σ k = 2 * μ := by
  simp only [coeffC, coeffD]
  ring

@[simp, grind =]
theorem coeffG_sub_coeffH (μ μR U Tb : ℝ) (σ : ℝ → ℝ) (k : ℝ) :
    coeffG μ μR U Tb σ k - coeffH μ μR U Tb σ k = 2 * μ := by
  simp only [coeffG, coeffH]
  ring

@[simp, grind =]
theorem coeffH_sub_coeffG (μ μR U Tb : ℝ) (σ : ℝ → ℝ) (k : ℝ) :
    coeffH μ μR U Tb σ k - coeffG μ μR U Tb σ k = -2 * μ := by
  simp only [coeffG, coeffH]
  ring

@[simp, grind =]
theorem coeffC_zero (μL μ U Ta : ℝ) (σ : ℝ → ℝ) :
    coeffC μL μ U Ta σ 0 = μL - μ := by
  simp [coeffC]

@[simp, grind =]
theorem coeffD_zero (μL μ U Ta : ℝ) (σ : ℝ → ℝ) :
    coeffD μL μ U Ta σ 0 = μL + μ := by
  simp [coeffD]

@[simp, grind =]
theorem coeffG_zero (μ μR U Tb : ℝ) (σ : ℝ → ℝ) :
    coeffG μ μR U Tb σ 0 = μR + μ := by
  simp [coeffG]

@[simp, grind =]
theorem coeffH_zero (μ μR U Tb : ℝ) (σ : ℝ → ℝ) :
    coeffH μ μR U Tb σ 0 = μR - μ := by
  simp [coeffH]

/-- Constant-difference relation $c(k) = d(k) - 2 \mu$. -/
theorem coeffC_eq_coeffD_sub (μL μ U Ta : ℝ) (σ : ℝ → ℝ) (k : ℝ) :
    coeffC μL μ U Ta σ k = coeffD μL μ U Ta σ k - 2 * μ := by
  simp only [coeffC, coeffD]
  ring

/-- Constant-difference relation $h(k) = g(k) - 2 \mu$. -/
theorem coeffH_eq_coeffG_sub (μ μR U Tb : ℝ) (σ : ℝ → ℝ) (k : ℝ) :
    coeffH μ μR U Tb σ k = coeffG μ μR U Tb σ k - 2 * μ := by
  simp only [coeffG, coeffH]
  ring

/-- Homogeneous $2 \times 2$ algebraic stability system for the modal amplitudes $(A, B)$ at
wavenumber $k$:
$A e^{k a} c(k) + B e^{-k a} d(k) = 0$ and $A e^{k b} g(k) + B e^{-k b} h(k) = 0$. -/
def IsAmplitudeSolution (μL μ μR U a b Ta Tb : ℝ) (σ : ℝ → ℝ) (k A B : ℝ) : Prop :=
  A * Real.exp (k * a) * coeffC μL μ U Ta σ k +
      B * Real.exp (-k * a) * coeffD μL μ U Ta σ k = 0 ∧
    A * Real.exp (k * b) * coeffG μ μR U Tb σ k +
      B * Real.exp (-k * b) * coeffH μ μR U Tb σ k = 0

@[simp, grind =]
theorem isAmplitudeSolution_iff {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ} {k A B : ℝ} :
    IsAmplitudeSolution μL μ μR U a b Ta Tb σ k A B ↔
      A * Real.exp (k * a) * coeffC μL μ U Ta σ k +
          B * Real.exp (-k * a) * coeffD μL μ U Ta σ k = 0 ∧
        A * Real.exp (k * b) * coeffG μ μR U Tb σ k +
          B * Real.exp (-k * b) * coeffH μ μR U Tb σ k = 0 :=
  Iff.rfl

/-- Trivial zero-amplitude solution of the algebraic stability system. -/
theorem isAmplitudeSolution_zero (μL μ μR U a b Ta Tb : ℝ) (σ : ℝ → ℝ) (k : ℝ) :
    IsAmplitudeSolution μL μ μR U a b Ta Tb σ k 0 0 := by
  simp [IsAmplitudeSolution]

/-- Scalar homogeneity of the algebraic amplitude system. -/
theorem IsAmplitudeSolution.smul {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ} {k A B : ℝ}
    (s : ℝ) (h : IsAmplitudeSolution μL μ μR U a b Ta Tb σ k A B) :
    IsAmplitudeSolution μL μ μR U a b Ta Tb σ k (s * A) (s * B) := by
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · linear_combination s * h1
  · linear_combination s * h2

/-- Left-hand side $e^{2 k (a - b)} c(k) h(k) - g(k) d(k)$ of the dispersion relation for the
algebraic stability system. -/
noncomputable def dispersionLHS (μL μ μR U a b Ta Tb : ℝ) (σ : ℝ → ℝ) (k : ℝ) : ℝ :=
  Real.exp (2 * k * (a - b)) * coeffC μL μ U Ta σ k * coeffH μ μR U Tb σ k -
    coeffG μ μR U Tb σ k * coeffD μL μ U Ta σ k

/-- Definitional unfolding of `dispersionLHS`. -/
theorem dispersionLHS_def (μL μ μR U a b Ta Tb : ℝ) (σ : ℝ → ℝ) (k : ℝ) :
    dispersionLHS μL μ μR U a b Ta Tb σ k =
      Real.exp (2 * k * (a - b)) * coeffC μL μ U Ta σ k * coeffH μ μR U Tb σ k -
        coeffG μ μR U Tb σ k * coeffD μL μ U Ta σ k := by
  rfl

@[simp, grind =]
theorem dispersionLHS_zero (μL μ μR U a b Ta Tb : ℝ) (σ : ℝ → ℝ) :
    dispersionLHS μL μ μR U a b Ta Tb σ 0 = -2 * μ * (μL + μR) := by
  simp only [dispersionLHS, mul_zero, zero_mul, Real.exp_zero, coeffC_zero, coeffD_zero,
    coeffG_zero, coeffH_zero]
  ring

/-- For positive viscosities $\mu_L, \mu, \mu_R > 0$, `dispersionLHS` is strictly negative (hence
nonzero) at $k = 0$. -/
theorem dispersionLHS_zero_lt_zero {μL μ μR : ℝ} (U a b Ta Tb : ℝ) (σ : ℝ → ℝ)
    (hμL : 0 < μL) (hμ : 0 < μ) (hμR : 0 < μR) :
    dispersionLHS μL μ μR U a b Ta Tb σ 0 < 0 := by
  rw [dispersionLHS_zero]
  nlinarith

private lemma exists_nontrivial_linear2x2_iff (m₁₁ m₁₂ m₂₁ m₂₂ : ℝ) :
    (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ A * m₁₁ + B * m₁₂ = 0 ∧ A * m₂₁ + B * m₂₂ = 0) ↔
      m₁₁ * m₂₂ - m₂₁ * m₁₂ = 0 := by
  constructor
  · rintro ⟨A, B, hAB, h1, h2⟩
    have hdetA : (m₁₁ * m₂₂ - m₂₁ * m₁₂) * A = 0 := by
      linear_combination m₂₂ * h1 - m₁₂ * h2
    have hdetB : (m₁₁ * m₂₂ - m₂₁ * m₁₂) * B = 0 := by
      linear_combination m₁₁ * h2 - m₂₁ * h1
    rcases hAB with hA | hB
    · exact (mul_eq_zero.1 hdetA).resolve_right hA
    · exact (mul_eq_zero.1 hdetB).resolve_right hB
  · intro hdet
    by_cases h1 : m₁₁ ≠ 0 ∨ m₁₂ ≠ 0
    · refine ⟨m₁₂, -m₁₁, ?_, by ring, ?_⟩
      · rcases h1 with hm11 | hm12
        · exact Or.inr (neg_ne_zero.2 hm11)
        · exact Or.inl hm12
      · linear_combination -hdet
    · push Not at h1
      rcases h1 with ⟨rfl, rfl⟩
      by_cases h2 : m₂₁ ≠ 0 ∨ m₂₂ ≠ 0
      · refine ⟨m₂₂, -m₂₁, ?_, by ring, by ring⟩
        rcases h2 with hm21 | hm22
        · exact Or.inr (neg_ne_zero.2 hm21)
        · exact Or.inl hm22
      · push Not at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact ⟨1, 0, Or.inl one_ne_zero, by ring, by ring⟩

/-- Nontrivial amplitude existence theorem: at any wavenumber $k \in \mathbb{R}$, the algebraic
stability system admits a nonzero solution $(A, B) \ne (0, 0)$ if and only if
`dispersionLHS μL μ μR U a b Ta Tb σ k = 0`. -/
theorem exists_nontrivial_isAmplitudeSolution_iff
    (μL μ μR U a b Ta Tb : ℝ) (σ : ℝ → ℝ) (k : ℝ) :
    (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ IsAmplitudeSolution μL μ μR U a b Ta Tb σ k A B) ↔
      dispersionLHS μL μ μR U a b Ta Tb σ k = 0 := by
  have hsys :
      (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ IsAmplitudeSolution μL μ μR U a b Ta Tb σ k A B) ↔
        (Real.exp (k * a) * coeffC μL μ U Ta σ k) *
            (Real.exp (-k * b) * coeffH μ μR U Tb σ k) -
          (Real.exp (k * b) * coeffG μ μR U Tb σ k) *
            (Real.exp (-k * a) * coeffD μL μ U Ta σ k) = 0 := by
    simpa only [IsAmplitudeSolution, mul_assoc] using
      exists_nontrivial_linear2x2_iff
        (Real.exp (k * a) * coeffC μL μ U Ta σ k)
        (Real.exp (-k * a) * coeffD μL μ U Ta σ k)
        (Real.exp (k * b) * coeffG μ μR U Tb σ k)
        (Real.exp (-k * b) * coeffH μ μR U Tb σ k)
  rw [hsys]
  have hfactor :
      (Real.exp (k * a) * coeffC μL μ U Ta σ k) *
          (Real.exp (-k * b) * coeffH μ μR U Tb σ k) -
        (Real.exp (k * b) * coeffG μ μR U Tb σ k) *
          (Real.exp (-k * a) * coeffD μL μ U Ta σ k) =
        Real.exp (k * (b - a)) * dispersionLHS μL μ μR U a b Ta Tb σ k := by
    have he1 : Real.exp (k * a) * Real.exp (-k * b) =
        Real.exp (k * (b - a)) * Real.exp (2 * k * (a - b)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    have he2 : Real.exp (k * b) * Real.exp (-k * a) = Real.exp (k * (b - a)) := by
      rw [← Real.exp_add]
      ring_nf
    simp only [dispersionLHS]
    calc
      (Real.exp (k * a) * coeffC μL μ U Ta σ k) *
            (Real.exp (-k * b) * coeffH μ μR U Tb σ k) -
          (Real.exp (k * b) * coeffG μ μR U Tb σ k) *
            (Real.exp (-k * a) * coeffD μL μ U Ta σ k) =
          (Real.exp (k * a) * Real.exp (-k * b)) *
            (coeffC μL μ U Ta σ k * coeffH μ μR U Tb σ k) -
          (Real.exp (k * b) * Real.exp (-k * a)) *
            (coeffG μ μR U Tb σ k * coeffD μL μ U Ta σ k) := by ring
      _ = Real.exp (k * (b - a)) *
            (Real.exp (2 * k * (a - b)) * coeffC μL μ U Ta σ k * coeffH μ μR U Tb σ k -
              coeffG μ μR U Tb σ k * coeffD μL μ U Ta σ k) := by
        rw [he1, he2]; ring
  rw [hfactor, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (Real.exp_ne_zero _), fun h ↦ Or.inr h⟩

/-- Repaired bridge between the lateral interface jump conditions and the algebraic stability
system: for $a < b$, $k > 0$, $\mu \ne 0$, and $\sigma(k) \ne 0$, `modalProfile a b k A B`
satisfies `IsInterfaceJumpSolution` with growth rate $\sigma(k)$ if and only if $(A, B)$ satisfies
`IsAmplitudeSolution` for the viscosity-rescaled growth rate $q \mapsto \sigma(q) / \mu$. -/
theorem isInterfaceJumpSolution_modalProfile_iff
    {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ} {k A B : ℝ}
    (hab : a < b) (hk : 0 < k) (hμ : μ ≠ 0) (hσ : σ k ≠ 0) :
    IsInterfaceJumpSolution μL μ μR U a b Ta Tb k (σ k) (modalProfile a b k A B) ↔
      IsAmplitudeSolution μL μ μR U a b Ta Tb (fun q ↦ σ q / μ) k A B := by
  rw [isInterfaceJumpSolution_iff, isAmplitudeSolution_iff,
    derivWithin_modalProfile_Ioi hab, derivWithin_modalProfile_Iio hab,
    modalProfile_apply_left hab.le, modalProfile_apply_right hab.le]
  simp only [coeffC, coeffD, coeffG, coeffH]
  have hk_ne : k ≠ 0 := hk.ne'
  refine and_congr ?_ ?_
  · constructor <;> intro h
    · field_simp [hk_ne, hμ, hσ] at h ⊢
      linarith
    · field_simp [hk_ne, hμ, hσ] at h ⊢
      linarith
  · constructor <;> intro h
    · field_simp [hk_ne, hμ, hσ] at h ⊢
      linarith
    · field_simp [hk_ne, hμ, hσ] at h ⊢
      linarith

/-- At unit middle viscosity $\mu = 1$, the lateral interface jump conditions on `modalProfile`
coincide with the unscaled algebraic amplitude system. -/
theorem isInterfaceJumpSolution_modalProfile_iff_of_mu_eq_one
    {μL μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ} {k A B : ℝ}
    (hab : a < b) (hk : 0 < k) (hσ : σ k ≠ 0) :
    IsInterfaceJumpSolution μL 1 μR U a b Ta Tb k (σ k) (modalProfile a b k A B) ↔
      IsAmplitudeSolution μL 1 μR U a b Ta Tb σ k A B := by
  simpa [div_one] using isInterfaceJumpSolution_modalProfile_iff hab hk one_ne_zero hσ

/-- Counterexample under all standing physical assumptions ($0 < \mu_L < \mu < \mu_R$,
$a < b \le 0$, $U > 0$, $T_a > 0$, $T_b > 0$, $k > 0$) showing that when $\mu \ne 1$, a genuine
normal-mode solution satisfying the middle-layer ODE, outer exponential decay, and both lateral
interface jump conditions need not satisfy the unscaled algebraic system. -/
theorem interfaceJump_not_unscaled_isAmplitudeSolution :
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) < 3 ∧ (-2 : ℝ) < -1 ∧ (-1 : ℝ) ≤ 0 ∧
      (0 : ℝ) < 4 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 3 ∧ (0 : ℝ) < 1) ∧
    IsMiddleLayerODESolution (-2) (-1) 1 (modalProfile (-2) (-1) 1 0 1) ∧
    IsOuterDecayProfile (-2) (-1) 1 (modalProfile (-2) (-1) 1 0 1) ∧
    IsInterfaceJumpSolution 1 2 3 4 (-2) (-1) 1 3 1 1 (modalProfile (-2) (-1) 1 0 1) ∧
    ¬ IsAmplitudeSolution 1 2 3 4 (-2) (-1) 1 3 (fun _ ↦ 1) 1 0 1 := by
  refine ⟨by norm_num, isMiddleLayerODESolution_modalProfile (-2) (-1) 1 0 1,
    isOuterDecayProfile_modalProfile (by norm_num) 1 0 1, ?_, ?_⟩
  · have hab : (-2 : ℝ) < -1 := by norm_num
    rw [isInterfaceJumpSolution_iff, derivWithin_modalProfile_Ioi hab,
      derivWithin_modalProfile_Iio hab, modalProfile_apply_left hab.le,
      modalProfile_apply_right hab.le]
    simp only [edgeTermA, edgeTermB]
    constructor <;> ring
  · intro hamp
    have h1 := hamp.1
    simp only [coeffC, coeffD, edgeTermA] at h1
    norm_num at h1

/-! ### 4. Coefficient Vanishing, Resonance Identities, and Second Discrepancy -/

/-- For any nontrivial solution $(A, B) \ne (0, 0)$ of the algebraic amplitude system with
$\mu \ne 0$, the coefficient $d(k)$ vanishes if and only if $h(k)$ vanishes. -/
theorem coeffD_eq_zero_iff_coeffH_eq_zero
    {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ} {k A B : ℝ}
    (hamp : IsAmplitudeSolution μL μ μR U a b Ta Tb σ k A B)
    (hAB : A ≠ 0 ∨ B ≠ 0) (hμ : μ ≠ 0) :
    coeffD μL μ U Ta σ k = 0 ↔ coeffH μ μR U Tb σ k = 0 := by
  rcases hamp with ⟨h1, h2⟩
  constructor
  · intro hD
    have hC : coeffC μL μ U Ta σ k = -2 * μ := by
      have hsub := coeffC_sub_coeffD μL μ U Ta σ k
      linarith
    rw [hD, hC, mul_zero, add_zero] at h1
    have hA_mul : A * (Real.exp (k * a) * (-2 * μ)) = 0 := by linear_combination h1
    have hne : Real.exp (k * a) * (-2 * μ) ≠ 0 :=
      mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero (by norm_num) hμ)
    have hA : A = 0 := (mul_eq_zero.1 hA_mul).resolve_right hne
    have hB : B ≠ 0 := hAB.resolve_left (not_not.2 hA)
    rw [hA, zero_mul, zero_mul, zero_add] at h2
    exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero hB (Real.exp_ne_zero _))
  · intro hH
    have hG : coeffG μ μR U Tb σ k = 2 * μ := by
      have hsub := coeffG_sub_coeffH μ μR U Tb σ k
      linarith
    rw [hH, hG, mul_zero, add_zero] at h2
    have hA_mul : A * (Real.exp (k * b) * (2 * μ)) = 0 := by linear_combination h2
    have hne : Real.exp (k * b) * (2 * μ) ≠ 0 :=
      mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero two_ne_zero hμ)
    have hA : A = 0 := (mul_eq_zero.1 hA_mul).resolve_right hne
    have hB : B ≠ 0 := hAB.resolve_left (not_not.2 hA)
    rw [hA, zero_mul, zero_mul, zero_add] at h1
    exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero hB (Real.exp_ne_zero _))

/-- When $d(k) = 0$ for a nontrivial solution $(A, B)$ with $\mu \ne 0$ and $\sigma(k) \ne 0$,
the mode reduces to $A = 0$, $B \ne 0$, and the resonance identity
$(\mu_R - \mu) E_a(k) = (\mu_L + \mu) E_b(k)$ holds (with $\mu_R - \mu$ rather than
$\mu_R + \mu$). -/
theorem resonance_of_coeffD_eq_zero
    {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ} {k A B : ℝ}
    (hamp : IsAmplitudeSolution μL μ μR U a b Ta Tb σ k A B)
    (hAB : A ≠ 0 ∨ B ≠ 0) (hμ : μ ≠ 0) (hσ : σ k ≠ 0)
    (hD : coeffD μL μ U Ta σ k = 0) :
    A = 0 ∧ B ≠ 0 ∧
      (μR - μ) * edgeTermA μL μ U Ta k = (μL + μ) * edgeTermB μ μR U Tb k := by
  have hH : coeffH μ μR U Tb σ k = 0 :=
    (coeffD_eq_zero_iff_coeffH_eq_zero hamp hAB hμ).1 hD
  have h1 := hamp.1
  have hC : coeffC μL μ U Ta σ k = -2 * μ := by
    have hsub := coeffC_sub_coeffD μL μ U Ta σ k
    linarith
  rw [hD, hC, mul_zero, add_zero] at h1
  have hA_mul : A * (Real.exp (k * a) * (-2 * μ)) = 0 := by linear_combination h1
  have hne : Real.exp (k * a) * (-2 * μ) ≠ 0 :=
    mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero (by norm_num) hμ)
  have hA : A = 0 := (mul_eq_zero.1 hA_mul).resolve_right hne
  have hB : B ≠ 0 := hAB.resolve_left (not_not.2 hA)
  refine ⟨hA, hB, ?_⟩
  simp only [coeffD, coeffH] at hD hH
  have hEa : edgeTermA μL μ U Ta k = (μL + μ) * σ k := by
    field_simp [hσ] at hD
    linarith
  have hEb : edgeTermB μ μR U Tb k = (μR - μ) * σ k := by
    field_simp [hσ] at hH
    linarith
  rw [hEa, hEb]
  ring

/-- For any nontrivial solution $(A, B) \ne (0, 0)$ of the algebraic amplitude system with
$\mu \ne 0$, the coefficient $c(k)$ vanishes if and only if $g(k)$ vanishes. -/
theorem coeffC_eq_zero_iff_coeffG_eq_zero
    {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ} {k A B : ℝ}
    (hamp : IsAmplitudeSolution μL μ μR U a b Ta Tb σ k A B)
    (hAB : A ≠ 0 ∨ B ≠ 0) (hμ : μ ≠ 0) :
    coeffC μL μ U Ta σ k = 0 ↔ coeffG μ μR U Tb σ k = 0 := by
  rcases hamp with ⟨h1, h2⟩
  constructor
  · intro hC
    have hD : coeffD μL μ U Ta σ k = 2 * μ := by
      have hsub := coeffD_sub_coeffC μL μ U Ta σ k
      linarith
    rw [hC, hD, mul_zero, zero_add] at h1
    have hB_mul : B * (Real.exp (-k * a) * (2 * μ)) = 0 := by linear_combination h1
    have hne : Real.exp (-k * a) * (2 * μ) ≠ 0 :=
      mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero two_ne_zero hμ)
    have hB : B = 0 := (mul_eq_zero.1 hB_mul).resolve_right hne
    have hA : A ≠ 0 := hAB.resolve_right (not_not.2 hB)
    rw [hB, zero_mul, zero_mul, add_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero hA (Real.exp_ne_zero _))
  · intro hG
    have hH : coeffH μ μR U Tb σ k = -2 * μ := by
      have hsub := coeffH_sub_coeffG μ μR U Tb σ k
      linarith
    rw [hG, hH, mul_zero, zero_add] at h2
    have hB_mul : B * (Real.exp (-k * b) * (-2 * μ)) = 0 := by linear_combination h2
    have hne : Real.exp (-k * b) * (-2 * μ) ≠ 0 :=
      mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero (by norm_num) hμ)
    have hB : B = 0 := (mul_eq_zero.1 hB_mul).resolve_right hne
    have hA : A ≠ 0 := hAB.resolve_right (not_not.2 hB)
    rw [hB, zero_mul, zero_mul, add_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero hA (Real.exp_ne_zero _))

/-- When $c(k) = 0$ for a nontrivial solution $(A, B)$ with $\mu \ne 0$ and $\sigma(k) \ne 0$,
the mode reduces to $B = 0$, $A \ne 0$, and the resonance identity
$(\mu_R + \mu) E_a(k) = (\mu_L - \mu) E_b(k)$ holds. -/
theorem resonance_of_coeffC_eq_zero
    {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ} {k A B : ℝ}
    (hamp : IsAmplitudeSolution μL μ μR U a b Ta Tb σ k A B)
    (hAB : A ≠ 0 ∨ B ≠ 0) (hμ : μ ≠ 0) (hσ : σ k ≠ 0)
    (hC : coeffC μL μ U Ta σ k = 0) :
    B = 0 ∧ A ≠ 0 ∧
      (μR + μ) * edgeTermA μL μ U Ta k = (μL - μ) * edgeTermB μ μR U Tb k := by
  have hG : coeffG μ μR U Tb σ k = 0 :=
    (coeffC_eq_zero_iff_coeffG_eq_zero hamp hAB hμ).1 hC
  have h1 := hamp.1
  have hD : coeffD μL μ U Ta σ k = 2 * μ := by
    have hsub := coeffD_sub_coeffC μL μ U Ta σ k
    linarith
  rw [hC, hD, mul_zero, zero_add] at h1
  have hB_mul : B * (Real.exp (-k * a) * (2 * μ)) = 0 := by linear_combination h1
  have hne : Real.exp (-k * a) * (2 * μ) ≠ 0 :=
    mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero two_ne_zero hμ)
  have hB : B = 0 := (mul_eq_zero.1 hB_mul).resolve_right hne
  have hA : A ≠ 0 := hAB.resolve_right (not_not.2 hB)
  refine ⟨hB, hA, ?_⟩
  simp only [coeffC, coeffG] at hC hG
  have hEa : edgeTermA μL μ U Ta k = (μL - μ) * σ k := by
    field_simp [hσ] at hC
    linarith
  have hEb : edgeTermB μ μR U Tb k = (μR + μ) * σ k := by
    field_simp [hσ] at hG
    linarith
  rw [hEa, hEb]
  ring

/-- Sharp non-resonance non-vanishing theorem: for any nontrivial solution $(A, B) \ne (0, 0)$ of
the algebraic amplitude system with $\mu \ne 0$ and $\sigma(k) \ne 0$, if neither cross-interface
resonance relation holds at wavenumber $k$, then all four coefficients
$c(k), d(k), g(k), h(k)$ are nonzero. -/
theorem coeffs_ne_zero_of_nonresonant
    {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ} {k A B : ℝ}
    (hamp : IsAmplitudeSolution μL μ μR U a b Ta Tb σ k A B)
    (hAB : A ≠ 0 ∨ B ≠ 0) (hμ : μ ≠ 0) (hσ : σ k ≠ 0)
    (hresDH : (μR - μ) * edgeTermA μL μ U Ta k ≠ (μL + μ) * edgeTermB μ μR U Tb k)
    (hresCG : (μR + μ) * edgeTermA μL μ U Ta k ≠ (μL - μ) * edgeTermB μ μR U Tb k) :
    coeffC μL μ U Ta σ k ≠ 0 ∧ coeffD μL μ U Ta σ k ≠ 0 ∧
      coeffG μ μR U Tb σ k ≠ 0 ∧ coeffH μ μR U Tb σ k ≠ 0 := by
  have hC : coeffC μL μ U Ta σ k ≠ 0 := fun h0 ↦
    hresCG (resonance_of_coeffC_eq_zero hamp hAB hμ hσ h0).2.2
  have hD : coeffD μL μ U Ta σ k ≠ 0 := fun h0 ↦
    hresDH (resonance_of_coeffD_eq_zero hamp hAB hμ hσ h0).2.2
  have hG : coeffG μ μR U Tb σ k ≠ 0 := fun h0 ↦
    hC ((coeffC_eq_zero_iff_coeffG_eq_zero hamp hAB hμ).2 h0)
  have hH : coeffH μ μR U Tb σ k ≠ 0 := fun h0 ↦
    hD ((coeffD_eq_zero_iff_coeffH_eq_zero hamp hAB hμ).2 h0)
  exact ⟨hC, hD, hG, hH⟩

/-- Dispersion-level formulation of `coeffs_ne_zero_of_nonresonant` assuming
`dispersionLHS μL μ μR U a b Ta Tb σ k = 0`. -/
theorem coeffs_ne_zero_of_dispersionLHS_eq_zero
    {μL μ μR U a b Ta Tb : ℝ} {σ : ℝ → ℝ} {k : ℝ}
    (hdisp : dispersionLHS μL μ μR U a b Ta Tb σ k = 0)
    (hμ : μ ≠ 0) (hσ : σ k ≠ 0)
    (hresDH : (μR - μ) * edgeTermA μL μ U Ta k ≠ (μL + μ) * edgeTermB μ μR U Tb k)
    (hresCG : (μR + μ) * edgeTermA μL μ U Ta k ≠ (μL - μ) * edgeTermB μ μR U Tb k) :
    coeffC μL μ U Ta σ k ≠ 0 ∧ coeffD μL μ U Ta σ k ≠ 0 ∧
      coeffG μ μR U Tb σ k ≠ 0 ∧ coeffH μ μR U Tb σ k ≠ 0 := by
  obtain ⟨A, B, hAB, hamp⟩ :=
    (exists_nontrivial_isAmplitudeSolution_iff μL μ μR U a b Ta Tb σ k).2 hdisp
  exact coeffs_ne_zero_of_nonresonant hamp hAB hμ hσ hresDH hresCG

private noncomputable def resA2 (k : ℝ) : ℝ :=
  (1 - Real.exp (-2 * k)) * edgeTermA 1 2 4 1 k * edgeTermB 2 3 4 3 k

private noncomputable def resB1 (k : ℝ) : ℝ :=
  (3 * edgeTermB 2 3 4 3 k + 5 * edgeTermA 1 2 4 1 k) -
    Real.exp (-2 * k) * (-edgeTermB 2 3 4 3 k + edgeTermA 1 2 4 1 k)

private noncomputable def resC0 (k : ℝ) : ℝ :=
  15 + Real.exp (-2 * k)

private noncomputable def resonanceRecip (k : ℝ) : ℝ :=
  if resA2 k = 0 then
    resC0 k / resB1 k
  else
    (resB1 k - Real.sqrt (resB1 k ^ 2 - 4 * resA2 k * resC0 k)) / (2 * resA2 k)

/-- Explicit growth-rate branch $\sigma : \mathbb{R} \to \mathbb{R}$ solving the dispersion
relation for $(\mu_L, \mu, \mu_R, U, a, b, T_a, T_b) = (1, 2, 3, 4, -2, -1, 1, 3)$ across all
$k > 0$ and exhibiting the resonant vanishing $d(1) = h(1) = 0$ at $k = 1$. -/
noncomputable def resonanceGrowthRate (k : ℝ) : ℝ :=
  1 / resonanceRecip k

private lemma resQuad_root_eq_zero {α Ea Eb sgn X : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hE : Ea ≠ 0 ∨ Eb ≠ 0) (hsgn : sgn ^ 2 = 1)
    (hX : X = if (1 - α) * Ea * Eb = 0 then
        (15 + α) / ((3 * Eb + 5 * Ea) - α * (-Eb + Ea))
      else
        (((3 * Eb + 5 * Ea) - α * (-Eb + Ea)) +
          sgn * Real.sqrt (((3 * Eb + 5 * Ea) - α * (-Eb + Ea)) ^ 2 -
            4 * ((1 - α) * Ea * Eb) * (15 + α))) / (2 * ((1 - α) * Ea * Eb))) :
    -((1 - α) * Ea * Eb) * X ^ 2 +
      ((3 * Eb + 5 * Ea) - α * (-Eb + Ea)) * X - (15 + α) = 0 := by
  set A2 := (1 - α) * Ea * Eb
  set B1 := (3 * Eb + 5 * Ea) - α * (-Eb + Ea)
  set C0 := 15 + α
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  rw [hX]
  split_ifs with hA2
  · have hmul : (1 - α) * (Ea * Eb) = 0 := by linear_combination hA2
    have hEaEb : Ea * Eb = 0 := (mul_eq_zero.1 hmul).resolve_left h1α.ne'
    have hB1_ne : B1 ≠ 0 := by
      rcases mul_eq_zero.1 hEaEb with hEa | hEb
      · have hEb_ne : Eb ≠ 0 := hE.resolve_left (not_not.2 hEa)
        have hB1_eq : B1 = (3 + α) * Eb := by simp only [B1, hEa]; ring
        rw [hB1_eq]
        exact mul_ne_zero (by linarith) hEb_ne
      · have hEa_ne : Ea ≠ 0 := hE.resolve_right (not_not.2 hEb)
        have hB1_eq : B1 = (5 - α) * Ea := by simp only [B1, hEb]; ring
        rw [hB1_eq]
        exact mul_ne_zero (by linarith) hEa_ne
    rw [hA2]; field_simp [hB1_ne]; ring
  · have hΔ_nonneg : 0 ≤ B1 ^ 2 - 4 * A2 * C0 := by
      rcases le_total 0 (Ea * Eb) with hprod | hprod
      · have hid : B1 ^ 2 - 4 * A2 * C0 = ((5 - α) * Ea - (3 + α) * Eb) ^ 2 +
            64 * α * (Ea * Eb) := by simp only [A2, B1, C0]; ring
        rw [hid]; positivity
      · have hC0 : 0 < C0 := by simp only [C0]; linarith
        have hA2_le : A2 ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos h1α.le hprod
          simp only [A2]; linarith
        nlinarith [sq_nonneg B1]
    have hs : (sgn * Real.sqrt (B1 ^ 2 - 4 * A2 * C0)) ^ 2 = B1 ^ 2 - 4 * A2 * C0 := by
      rw [mul_pow, hsgn, one_mul, Real.sq_sqrt hΔ_nonneg]
    have hquad_alg : ∀ (a b c t : ℝ), a ≠ 0 → t ^ 2 = b ^ 2 - 4 * a * c →
        -a * ((b + t) / (2 * a)) ^ 2 + b * ((b + t) / (2 * a)) - c = 0 := by
      intro a b c t ha ht
      field_simp [ha]
      linear_combination -ht
    exact hquad_alg A2 B1 C0 (sgn * Real.sqrt (B1 ^ 2 - 4 * A2 * C0)) hA2 hs

private lemma resonanceRecip_quad_eq_zero {k : ℝ} (hk : 0 < k) :
    -resA2 k * resonanceRecip k ^ 2 + resB1 k * resonanceRecip k - resC0 k = 0 := by
  have hE : edgeTermA 1 2 4 1 k ≠ 0 ∨ edgeTermB 2 3 4 3 k ≠ 0 :=
    or_iff_not_imp_left.2 fun hEa ↦ by
      have hEa0 : edgeTermA 1 2 4 1 k = 0 := not_not.1 hEa
      have hlin : 3 * edgeTermA 1 2 4 1 k - edgeTermB 2 3 4 3 k = 4 * k := by
        simp only [edgeTermA, edgeTermB]; ring
      linarith
  have hsgn : (-1 : ℝ) ^ 2 = 1 := by norm_num
  refine resQuad_root_eq_zero (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by linarith)) hE hsgn ?_
  simp only [resonanceRecip, resA2, resB1, resC0]
  exact if_congr Iff.rfl rfl (by ring)

/-- For every wavenumber $k > 0$, `resonanceGrowthRate k` is nonzero and satisfies the dispersion
relation `dispersionLHS 1 2 3 4 (-2) (-1) 1 3 resonanceGrowthRate k = 0`. -/
theorem resonanceGrowthRate_ne_zero_and_dispersionLHS_eq_zero {k : ℝ} (hk : 0 < k) :
    resonanceGrowthRate k ≠ 0 ∧
      dispersionLHS 1 2 3 4 (-2) (-1) 1 3 resonanceGrowthRate k = 0 := by
  have hquad := resonanceRecip_quad_eq_zero hk
  have hC0_pos : 0 < resC0 k := by
    simp only [resC0]
    positivity
  have hX_ne : resonanceRecip k ≠ 0 := by
    intro h0
    rw [h0] at hquad
    linarith
  have hσ_ne : resonanceGrowthRate k ≠ 0 := one_div_ne_zero hX_ne
  refine ⟨hσ_ne, ?_⟩
  have hdiv : ∀ E : ℝ, E / resonanceGrowthRate k = E * resonanceRecip k := by
    intro E
    simp [resonanceGrowthRate]
  simp only [dispersionLHS, coeffC, coeffD, coeffG, coeffH, hdiv]
  have hexp : Real.exp (2 * k * (-2 - -1 : ℝ)) = Real.exp (-2 * k) := by ring_nf
  rw [hexp]
  simp only [resA2, resB1, resC0] at hquad
  linear_combination hquad

/-- At $k = 1$, `resonanceGrowthRate 1 = 1 / 2`. -/
theorem resonanceGrowthRate_one : resonanceGrowthRate 1 = 1 / 2 := by
  have hα_lt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have h1α : 1 - Real.exp (-2 : ℝ) ≠ 0 := sub_ne_zero.2 hα_lt.ne'
  have hexp : Real.exp (-2 * (1 : ℝ)) = Real.exp (-2 : ℝ) := by ring_nf
  have hEa : edgeTermA 1 2 4 1 1 = 3 / 2 := by simp only [edgeTermA]; norm_num
  have hEb : edgeTermB 2 3 4 3 1 = 1 / 2 := by simp only [edgeTermB]; norm_num
  have hA2_val : resA2 1 = 3 / 4 * (1 - Real.exp (-2 : ℝ)) := by
    simp only [resA2, hEa, hEb, hexp]; ring
  have hB1_val : resB1 1 = 9 - Real.exp (-2 : ℝ) := by
    simp only [resB1, hEa, hEb, hexp]; ring
  have hC0_val : resC0 1 = 15 + Real.exp (-2 : ℝ) := by
    simp only [resC0, hexp]
  have hA2_ne : resA2 1 ≠ 0 := by
    rw [hA2_val]
    exact mul_ne_zero (by norm_num) h1α
  have hX : resonanceRecip 1 = 2 := by
    rw [resonanceRecip]
    split_ifs with h0
    · exact absurd h0 hA2_ne
    · rw [hA2_val, hB1_val, hC0_val]
      have hΔ : (9 - Real.exp (-2 : ℝ)) ^ 2 -
          4 * (3 / 4 * (1 - Real.exp (-2 : ℝ))) * (15 + Real.exp (-2 : ℝ)) =
          (6 + 2 * Real.exp (-2 : ℝ)) ^ 2 := by ring
      rw [hΔ, Real.sqrt_sq (by positivity)]
      field_simp [h1α]
      ring
  simp [resonanceGrowthRate, hX]

/-- Standing-assumption-compliant counterexample to unconditional non-vanishing of the stability
coefficients: on physical parameters
$(\mu_L, \mu, \mu_R, U, a, b, T_a, T_b) = (1, 2, 3, 4, -2, -1, 1, 3)$, `resonanceGrowthRate`
solves the dispersion relation with $\sigma(k) \ne 0$ for every $k > 0$, yet at $k = 1$ we have
$\sigma(1) = 1 / 2$, $d(1) = h(1) = 0$, a nontrivial amplitude solution $(A, B) = (0, 1)$, and
$E_a(1) / (\mu_L + \mu) \ne E_b(1) / (\mu_R + \mu)$. -/
theorem resonanceGrowthRate_counterexample :
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) < 3 ∧ (-2 : ℝ) < -1 ∧ (-1 : ℝ) ≤ 0 ∧
      (0 : ℝ) < 4 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 3) ∧
    (∀ k > 0, resonanceGrowthRate k ≠ 0 ∧
      dispersionLHS 1 2 3 4 (-2) (-1) 1 3 resonanceGrowthRate k = 0) ∧
    resonanceGrowthRate 1 = 1 / 2 ∧
    coeffD 1 2 4 1 resonanceGrowthRate 1 = 0 ∧
    coeffH 2 3 4 3 resonanceGrowthRate 1 = 0 ∧
    IsAmplitudeSolution 1 2 3 4 (-2) (-1) 1 3 resonanceGrowthRate 1 0 1 ∧
    edgeTermA 1 2 4 1 1 / (1 + 2) ≠ edgeTermB 2 3 4 3 1 / (3 + 2) := by
  have hCD : coeffD 1 2 4 1 resonanceGrowthRate 1 = 0 := by
    simp only [coeffD, resonanceGrowthRate_one, edgeTermA]
    norm_num
  have hCH : coeffH 2 3 4 3 resonanceGrowthRate 1 = 0 := by
    simp only [coeffH, resonanceGrowthRate_one, edgeTermB]
    norm_num
  refine ⟨by norm_num, fun _ hk ↦ resonanceGrowthRate_ne_zero_and_dispersionLHS_eq_zero hk,
    resonanceGrowthRate_one, hCD, hCH, ?_, ?_⟩
  · simp [IsAmplitudeSolution, hCD, hCH]
  · simp only [edgeTermA, edgeTermB]
    norm_num

private noncomputable def resA2_CG (k : ℝ) : ℝ :=
  (1 - Real.exp (-2 * k)) * edgeTermA 1 2 4 1 k * edgeTermB 2 3 4 19 k

private noncomputable def resB1_CG (k : ℝ) : ℝ :=
  (3 * edgeTermB 2 3 4 19 k + 5 * edgeTermA 1 2 4 1 k) -
    Real.exp (-2 * k) * (-edgeTermB 2 3 4 19 k + edgeTermA 1 2 4 1 k)

private noncomputable def resC0_CG (k : ℝ) : ℝ :=
  15 + Real.exp (-2 * k)

private noncomputable def resonanceRecipCG (k : ℝ) : ℝ :=
  if resA2_CG k = 0 then
    resC0_CG k / resB1_CG k
  else
    (resB1_CG k + Real.sqrt (resB1_CG k ^ 2 - 4 * resA2_CG k * resC0_CG k)) / (2 * resA2_CG k)

/-- Explicit growth-rate branch $\sigma : \mathbb{R} \to \mathbb{R}$ solving the dispersion
relation for $(\mu_L, \mu, \mu_R, U, a, b, T_a, T_b) = (1, 2, 3, 4, -2, -1, 1, 19)$ across all
$k > 0$ and exhibiting the resonant vanishing $c(1) = g(1) = 0$ at $k = 1$. -/
noncomputable def resonanceGrowthRateCG (k : ℝ) : ℝ :=
  1 / resonanceRecipCG k

private lemma resonanceRecipCG_quad_eq_zero {k : ℝ} (hk : 0 < k) :
    -resA2_CG k * resonanceRecipCG k ^ 2 + resB1_CG k * resonanceRecipCG k - resC0_CG k = 0 := by
  have hE : edgeTermA 1 2 4 1 k ≠ 0 ∨ edgeTermB 2 3 4 19 k ≠ 0 :=
    or_iff_not_imp_left.2 fun hEa ↦ by
      have hEa0 : edgeTermA 1 2 4 1 k = 0 := not_not.1 hEa
      have hlin : 19 * edgeTermA 1 2 4 1 k - edgeTermB 2 3 4 19 k = 36 * k := by
        simp only [edgeTermA, edgeTermB]; ring
      linarith
  have hsgn : (1 : ℝ) ^ 2 = 1 := by norm_num
  refine resQuad_root_eq_zero (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by linarith)) hE hsgn ?_
  simp only [resonanceRecipCG, resA2_CG, resB1_CG, resC0_CG]
  exact if_congr Iff.rfl rfl (by ring)

/-- For every wavenumber $k > 0$, `resonanceGrowthRateCG k` is nonzero and satisfies the dispersion
relation `dispersionLHS 1 2 3 4 (-2) (-1) 1 19 resonanceGrowthRateCG k = 0`. -/
theorem resonanceGrowthRateCG_ne_zero_and_dispersionLHS_eq_zero {k : ℝ} (hk : 0 < k) :
    resonanceGrowthRateCG k ≠ 0 ∧
      dispersionLHS 1 2 3 4 (-2) (-1) 1 19 resonanceGrowthRateCG k = 0 := by
  have hquad := resonanceRecipCG_quad_eq_zero hk
  have hC0_pos : 0 < resC0_CG k := by simp only [resC0_CG]; positivity
  have hX_ne : resonanceRecipCG k ≠ 0 := by
    intro h0; rw [h0] at hquad; linarith
  refine ⟨one_div_ne_zero hX_ne, ?_⟩
  have hdiv : ∀ E : ℝ, E / resonanceGrowthRateCG k = E * resonanceRecipCG k := fun E ↦ by
    simp [resonanceGrowthRateCG]
  simp only [dispersionLHS, coeffC, coeffD, coeffG, coeffH, hdiv]
  have hexp : Real.exp (2 * k * (-2 - -1 : ℝ)) = Real.exp (-2 * k) := by ring_nf
  rw [hexp]
  simp only [resA2_CG, resB1_CG, resC0_CG] at hquad
  linear_combination hquad

/-- At $k = 1$, `resonanceGrowthRateCG 1 = -3 / 2`. -/
theorem resonanceGrowthRateCG_one : resonanceGrowthRateCG 1 = -3 / 2 := by
  have hα_lt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have h1α : 1 - Real.exp (-2 : ℝ) ≠ 0 := sub_ne_zero.2 hα_lt.ne'
  have hexp : Real.exp (-2 * (1 : ℝ)) = Real.exp (-2 : ℝ) := by ring_nf
  have hEa : edgeTermA 1 2 4 1 1 = 3 / 2 := by simp only [edgeTermA]; norm_num
  have hEb : edgeTermB 2 3 4 19 1 = -15 / 2 := by simp only [edgeTermB]; norm_num
  have hA2_val : resA2_CG 1 = -45 / 4 * (1 - Real.exp (-2 : ℝ)) := by
    simp only [resA2_CG, hEa, hEb, hexp]; ring
  have hB1_val : resB1_CG 1 = -15 - 9 * Real.exp (-2 : ℝ) := by
    simp only [resB1_CG, hEa, hEb, hexp]; ring
  have hC0_val : resC0_CG 1 = 15 + Real.exp (-2 : ℝ) := by
    simp only [resC0_CG, hexp]
  have hA2_ne : resA2_CG 1 ≠ 0 := by
    rw [hA2_val]
    exact mul_ne_zero (by norm_num) h1α
  have hX : resonanceRecipCG 1 = -2 / 3 := by
    rw [resonanceRecipCG]
    split_ifs with h0
    · exact absurd h0 hA2_ne
    · rw [hA2_val, hB1_val, hC0_val]
      have hΔ : (-15 - 9 * Real.exp (-2 : ℝ)) ^ 2 -
          4 * (-45 / 4 * (1 - Real.exp (-2 : ℝ))) * (15 + Real.exp (-2 : ℝ)) =
          (30 - 6 * Real.exp (-2 : ℝ)) ^ 2 := by ring
      rw [hΔ, Real.sqrt_sq (by linarith)]
      field_simp [h1α]
      ring
  rw [resonanceGrowthRateCG, hX]
  norm_num

/-- Standing-assumption-compliant counterexample for the $c(k) = g(k) = 0$ resonance locus: on
physical parameters $(\mu_L, \mu, \mu_R, U, a, b, T_a, T_b) = (1, 2, 3, 4, -2, -1, 1, 19)$,
`resonanceGrowthRateCG` solves the dispersion relation with $\sigma(k) \ne 0$ for every $k > 0$,
the $d = h = 0$ non-resonance hypothesis $(\mu_R - \mu) E_a(1) \ne (\mu_L + \mu) E_b(1)$ holds at
$k = 1$, yet $\sigma(1) = -3 / 2$, $c(1) = g(1) = 0$, and $(A, B) = (1, 0)$ is a nontrivial
amplitude solution. -/
theorem resonanceGrowthRateCG_counterexample :
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) < 3 ∧ (-2 : ℝ) < -1 ∧ (-1 : ℝ) ≤ 0 ∧
      (0 : ℝ) < 4 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 19) ∧
    (∀ k > 0, resonanceGrowthRateCG k ≠ 0 ∧
      dispersionLHS 1 2 3 4 (-2) (-1) 1 19 resonanceGrowthRateCG k = 0) ∧
    (3 - 2 : ℝ) * edgeTermA 1 2 4 1 1 ≠ (1 + 2) * edgeTermB 2 3 4 19 1 ∧
    resonanceGrowthRateCG 1 = -3 / 2 ∧
    coeffC 1 2 4 1 resonanceGrowthRateCG 1 = 0 ∧
    coeffG 2 3 4 19 resonanceGrowthRateCG 1 = 0 ∧
    IsAmplitudeSolution 1 2 3 4 (-2) (-1) 1 19 resonanceGrowthRateCG 1 1 0 := by
  have hCC : coeffC 1 2 4 1 resonanceGrowthRateCG 1 = 0 := by
    simp only [coeffC, resonanceGrowthRateCG_one, edgeTermA]
    norm_num
  have hCG : coeffG 2 3 4 19 resonanceGrowthRateCG 1 = 0 := by
    simp only [coeffG, resonanceGrowthRateCG_one, edgeTermB]
    norm_num
  refine ⟨by norm_num, fun _ hk ↦ resonanceGrowthRateCG_ne_zero_and_dispersionLHS_eq_zero hk,
    ?_, resonanceGrowthRateCG_one, hCC, hCG, ?_⟩
  · simp only [edgeTermA, edgeTermB]
    norm_num
  · simp [IsAmplitudeSolution, hCC, hCG]

end Papers.arxiv_2211_03519
