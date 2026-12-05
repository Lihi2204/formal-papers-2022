module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Wave1D.ConeLifespan
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2205_01055.Defs
public import TauCeti.Analysis.PDE.Wave.DAlembert
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.Sobolev.RealLineMultiplier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mild $W^{1,\infty} \times L^\infty$ Wave Solution Predicates and Cone Restrictions

Mild Duhamel solution predicates for the normalized $(1 + 1)$-dimensional wave equation
$$u_{tt} - u_{xx} = \alpha u_x^2$$
on backward-cone-closed space-time domains and for the rescaled cosmological wave equation
$$u_{tt} = \alpha u_x^2 + \beta u_{xx} \qquad (\beta > 0)$$
on finite slabs $[0, T) \times \mathbb{R}$, global forward time $[0, \infty) \times \mathbb{R}$, and
$(1/\sqrt{\beta})$-Lipschitz cone-lifespan domains `Wave1D.coneLifespanDomain T`
(`main.tex`, Section 1 lines 308–317 and Appendix B lines
743–766).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Set TauCeti TauCeti.PDE intervalIntegral
open scoped Topology

/-! ### 1. Mild $W^{1,\infty}(\mathbb{R}) \times L^\infty(\mathbb{R})$ Solution Predicates -/

section MildPredicates

/-- Mild Duhamel solution of $u_{tt} - u_{xx} = \alpha u_x^2$ on a backward-cone-closed
space-time domain $D \subseteq [0, \infty) \times \mathbb{R}$, with spatial derivative $v$
continuous on every closed backward cone in $D$ and matching $u$ via the spatial FTC. -/
@[expose] def IsNormalizedMildWaveSolOn (α : ℝ) (D : Set (ℝ × ℝ)) (f g : ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ) : Prop :=
  D ⊆ Ici 0 ×ˢ univ ∧
    (∀ p ∈ D, Wave1D.closedBackwardLightCone 1 p.1 p.2 ⊆ D) ∧
    (∀ p ∈ D, ContinuousOn (uncurry v) (Wave1D.closedBackwardLightCone 1 p.1 p.2)) ∧
    (∀ p ∈ D, u p.1 p.2 = dAlembert f g p.1 p.2 +
      (α / 2) * ∫ s in (0 : ℝ)..p.1,
        ∫ y in (p.2 - p.1 + s)..(p.2 + p.1 - s), (v s y) ^ 2) ∧
    ∀ t a b : ℝ, a ≤ b → ({t} ×ˢ Icc a b ⊆ D) → u t b - u t a = ∫ y in a..b, v t y

/-- Definitional unfolding of `IsNormalizedMildWaveSolOn`. -/
theorem isNormalizedMildWaveSolOn_def (α : ℝ) (D : Set (ℝ × ℝ)) (f g : ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ) :
    IsNormalizedMildWaveSolOn α D f g u v ↔
      D ⊆ Ici 0 ×ˢ univ ∧
        (∀ p ∈ D, Wave1D.closedBackwardLightCone 1 p.1 p.2 ⊆ D) ∧
        (∀ p ∈ D, ContinuousOn (uncurry v) (Wave1D.closedBackwardLightCone 1 p.1 p.2)) ∧
        (∀ p ∈ D, u p.1 p.2 = dAlembert f g p.1 p.2 +
          (α / 2) * ∫ s in (0 : ℝ)..p.1,
            ∫ y in (p.2 - p.1 + s)..(p.2 + p.1 - s), (v s y) ^ 2) ∧
        ∀ t a b : ℝ, a ≤ b → ({t} ×ˢ Icc a b ⊆ D) → u t b - u t a = ∫ y in a..b, v t y := by
  rfl

/-- Restricting a normalized mild solution `IsNormalizedMildWaveSolOn` to any backward-cone-closed
subdomain `D' ⊆ D`. -/
theorem IsNormalizedMildWaveSolOn.mono {α : ℝ} {D D' : Set (ℝ × ℝ)} {f g : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hsub : D' ⊆ D)
    (hcone : ∀ p ∈ D', Wave1D.closedBackwardLightCone 1 p.1 p.2 ⊆ D')
    (h : IsNormalizedMildWaveSolOn α D f g u v) :
    IsNormalizedMildWaveSolOn α D' f g u v :=
  ⟨hsub.trans h.1, hcone, fun p hp ↦ h.2.2.1 p (hsub hp), fun p hp ↦ h.2.2.2.1 p (hsub hp),
    fun t a b hab hs ↦ h.2.2.2.2 t a b hab (hs.trans hsub)⟩

/-- Mild $W^{1,\infty}(\mathbb{R}) \times L^\infty(\mathbb{R})$ forward-time slab solution of
$u_{tt} = \alpha u_x^2 + \beta u_{xx}$ ($\beta > 0$) on $[0, T) \times \mathbb{R}$. -/
@[expose] def IsMildCosmologicalWaveSolBefore (α β T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧ 0 < β ∧
    ∃ vx vt : ℝ → ℝ → ℝ,
      ContinuousOn (uncurry vx) (Ico 0 T ×ˢ univ) ∧
      ContinuousOn (uncurry vt) (Ico 0 T ×ˢ univ) ∧
      (∀ T' ∈ Ioo 0 T, ∃ M : ℝ, ∀ t ∈ Icc 0 T', ∀ y : ℝ,
        |u t y| ≤ M ∧ |vx t y| ≤ M ∧ |vt t y| ≤ M) ∧
      (∀ t ∈ Ico 0 T, ∃ U : TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤,
        (W1p.value U : ℝ → ℝ) =ᵐ[volume] u t ∧
          (W1p.gradient U : ℝ → ℝ) =ᵐ[volume] vx t) ∧
      (∀ t ∈ Ico 0 T, ∃ Ut : Lp ℝ ⊤ (volume : Measure ℝ),
        (Ut : ℝ → ℝ) =ᵐ[volume] vt t) ∧
      (∀ t ∈ Ico 0 T, ∀ y : ℝ,
        u t y = (1 / 2) * (f (y + Real.sqrt β * t) + f (y - Real.sqrt β * t)) +
          (1 / (2 * Real.sqrt β)) *
            (∫ z in (y - Real.sqrt β * t)..(y + Real.sqrt β * t), g z) +
          (α / (2 * Real.sqrt β)) * ∫ s in (0 : ℝ)..t,
            ∫ z in (y - Real.sqrt β * (t - s))..(y + Real.sqrt β * (t - s)), (vx s z) ^ 2) ∧
      (∀ t ∈ Ico 0 T, ∀ a b : ℝ, a ≤ b → u t b - u t a = ∫ y in a..b, vx t y) ∧
      (∀ t ∈ Ico 0 T, ∀ y : ℝ, u t y - u 0 y = ∫ s in (0 : ℝ)..t, vt s y)

/-- Mild $W^{1,\infty}(\mathbb{R}) \times L^\infty(\mathbb{R})$ global forward-time solution of
$u_{tt} = \alpha u_x^2 + \beta u_{xx}$ ($\beta > 0$) on $[0, \infty) \times \mathbb{R}$. -/
@[expose] def IsMildGlobalCosmologicalWaveSol (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  0 < β ∧
    ∃ vx vt : ℝ → ℝ → ℝ,
      ContinuousOn (uncurry vx) (Ici 0 ×ˢ univ) ∧
      ContinuousOn (uncurry vt) (Ici 0 ×ˢ univ) ∧
      (∀ T' > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T', ∀ y : ℝ,
        |u t y| ≤ M ∧ |vx t y| ≤ M ∧ |vt t y| ≤ M) ∧
      (∀ t ≥ 0, ∃ U : TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤,
        (W1p.value U : ℝ → ℝ) =ᵐ[volume] u t ∧
          (W1p.gradient U : ℝ → ℝ) =ᵐ[volume] vx t) ∧
      (∀ t ≥ 0, ∃ Ut : Lp ℝ ⊤ (volume : Measure ℝ),
        (Ut : ℝ → ℝ) =ᵐ[volume] vt t) ∧
      (∀ t ≥ 0, ∀ y : ℝ,
        u t y = (1 / 2) * (f (y + Real.sqrt β * t) + f (y - Real.sqrt β * t)) +
          (1 / (2 * Real.sqrt β)) *
            (∫ z in (y - Real.sqrt β * t)..(y + Real.sqrt β * t), g z) +
          (α / (2 * Real.sqrt β)) * ∫ s in (0 : ℝ)..t,
            ∫ z in (y - Real.sqrt β * (t - s))..(y + Real.sqrt β * (t - s)), (vx s z) ^ 2) ∧
      (∀ t ≥ 0, ∀ a b : ℝ, a ≤ b → u t b - u t a = ∫ y in a..b, vx t y) ∧
      (∀ t ≥ 0, ∀ y : ℝ, u t y - u 0 y = ∫ s in (0 : ℝ)..t, vt s y)

/-- Restricting a mild global solution to any positive finite horizon $T > 0$. -/
theorem IsMildGlobalCosmologicalWaveSol.toBefore {α β T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (h : IsMildGlobalCosmologicalWaveSol α β f g u) :
    IsMildCosmologicalWaveSolBefore α β T f g u := by
  rcases h with ⟨hβ, vx, vt, hvx, hvt, hbdd, hW1p, hLp, hduh, hftc_x, hftc_t⟩
  refine ⟨hT, hβ, vx, vt, hvx.mono (prod_mono Ico_subset_Ici_self Subset.rfl),
    hvt.mono (prod_mono Ico_subset_Ici_self Subset.rfl),
    fun T' hT' ↦ hbdd T' hT'.1, fun t ht ↦ hW1p t ht.1, fun t ht ↦ hLp t ht.1,
    fun t ht ↦ hduh t ht.1, fun t ht ↦ hftc_x t ht.1, fun t ht ↦ hftc_t t ht.1⟩

/-- Spatially homogeneous affine mild global solution `u(t, x) = c₀ + c₁ * t` of
$u_{tt} = \alpha u_x^2 + \beta u_{xx}$ for arbitrary $\alpha \in \mathbb{R}$, $\beta > 0$,
and constants $c_0, c_1 \in \mathbb{R}$. -/
theorem isMildGlobalCosmologicalWaveSol_affine (α : ℝ) {β : ℝ} (hβ : 0 < β) (c₀ c₁ : ℝ) :
    IsMildGlobalCosmologicalWaveSol α β (fun _ ↦ c₀) (fun _ ↦ c₁) (fun t _ ↦ c₀ + c₁ * t) := by
  have hs : Real.sqrt β ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
  refine ⟨hβ, fun _ _ ↦ (0 : ℝ), fun _ _ ↦ c₁, continuousOn_const, continuousOn_const,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T' hT'
    refine ⟨|c₀| + T' * |c₁| + |c₁|, fun t ht _ ↦ ⟨?_, ?_, ?_⟩⟩
    · calc |c₀ + c₁ * t| ≤ |c₀| + |c₁ * t| := abs_add_le _ _
        _ = |c₀| + t * |c₁| := by rw [abs_mul, abs_of_nonneg ht.1, mul_comm]
        _ ≤ |c₀| + T' * |c₁| := by gcongr; exact ht.2
        _ ≤ |c₀| + T' * |c₁| + |c₁| := le_add_of_nonneg_right (abs_nonneg _)
    · simp only [abs_zero]; positivity
    · linarith [abs_nonneg c₀, mul_nonneg hT'.le (abs_nonneg c₁)]
  · intro t _
    exact ⟨W1p.ofRealLineW1Infty continuous_const ⟨|c₀ + c₁ * t|, fun _ ↦ le_rfl⟩
      ⟨0, fun _ ↦ by simp⟩ aestronglyMeasurable_const (fun a b _ ↦ by simp),
      W1p.value_ofRealLineW1Infty_ae .., W1p.gradient_ofRealLineW1Infty_ae ..⟩
  · intro _ _
    have hmem : MemLp (fun _ : ℝ ↦ c₁) ⊤ volume :=
      memLp_top_of_bound aestronglyMeasurable_const |c₁|
        (.of_forall fun _ ↦ by rw [Real.norm_eq_abs])
    exact ⟨hmem.toLp _, hmem.coeFn_toLp⟩
  · intro t _ y
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero, mul_zero, add_zero, intervalIntegral.integral_const,
      smul_eq_mul]
    field_simp [hs]
    ring
  · intro _ _ _ _; simp
  · intro t _ _; simp [smul_eq_mul]; ring

/-- Standing-wave mild global solution `u(t, x) = cos(√β t) sin(x)` of the linear wave equation
$u_{tt} = \beta u_{xx}$ ($\alpha = 0$, $\beta > 0$) with initial data `(sin, 0)`. -/
theorem isMildGlobalCosmologicalWaveSol_zero_alpha_cos_sin {β : ℝ} (hβ : 0 < β) :
    IsMildGlobalCosmologicalWaveSol 0 β Real.sin 0
      (fun t x ↦ Real.cos (Real.sqrt β * t) * Real.sin x) := by
  let sβ : ℝ := Real.sqrt β
  have hsβ : 0 ≤ sβ := Real.sqrt_nonneg β
  let u : ℝ → ℝ → ℝ := fun t x ↦ Real.cos (sβ * t) * Real.sin x
  let vx : ℝ → ℝ → ℝ := fun t x ↦ Real.cos (sβ * t) * Real.cos x
  let vt : ℝ → ℝ → ℝ := fun t x ↦ -(sβ * Real.sin (sβ * t)) * Real.sin x
  have hftc_x : ∀ t a b : ℝ, a ≤ b → u t b - u t a = ∫ y in a..b, vx t y := fun t a b _ ↦ by
    have hderiv : ∀ y ∈ uIcc a b, HasDerivAt (u t) (vx t y) y := fun y _ ↦
      (Real.hasDerivAt_sin y).const_mul (Real.cos (sβ * t))
    have hint : IntervalIntegrable (vx t) volume a b :=
      (continuous_const.mul Real.continuous_cos).intervalIntegrable a b
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  refine ⟨hβ, vx, vt, ?_, ?_, ?_, ?_, ?_, ?_, fun t _ a b hab ↦ hftc_x t a b hab, ?_⟩
  · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).mul
      (Real.continuous_cos.comp continuous_snd)).continuousOn
  · exact (((continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_fst))).neg).mul
      (Real.continuous_sin.comp continuous_snd)).continuousOn
  · intro T' _
    refine ⟨max 1 sβ, fun t _ y ↦ ⟨?_, ?_, ?_⟩⟩
    · calc |u t y| = |Real.cos (sβ * t)| * |Real.sin y| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
            (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
        _ ≤ max 1 sβ := le_max_left _ _
    · calc |vx t y| = |Real.cos (sβ * t)| * |Real.cos y| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
            (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
        _ ≤ max 1 sβ := le_max_left _ _
    · calc |vt t y| = sβ * |Real.sin (sβ * t)| * |Real.sin y| := by
            simp only [vt, abs_mul, abs_neg, abs_of_nonneg hsβ]
        _ ≤ sβ * 1 * 1 := by
            have h1 : sβ * |Real.sin (sβ * t)| ≤ sβ * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hsβ
            exact mul_le_mul h1 (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
        _ = sβ := by ring
        _ ≤ max 1 sβ := le_max_right _ _
  · intro t _
    have hu_bdd : ∃ A : ℝ, ∀ x : ℝ, |u t x| ≤ A := ⟨1, fun x ↦ by
      rw [abs_mul]
      simpa using mul_le_mul (Real.abs_cos_le_one (sβ * t)) (Real.abs_sin_le_one x)
        (abs_nonneg _) zero_le_one⟩
    have hvx_bdd : ∃ B : ℝ, ∀ x : ℝ, |vx t x| ≤ B := ⟨1, fun x ↦ by
      rw [abs_mul]
      simpa using mul_le_mul (Real.abs_cos_le_one (sβ * t)) (Real.abs_cos_le_one x)
        (abs_nonneg _) zero_le_one⟩
    exact ⟨W1p.ofRealLineW1Infty (continuous_const.mul Real.continuous_sin) hu_bdd hvx_bdd
      (continuous_const.mul Real.continuous_cos).aestronglyMeasurable (hftc_x t),
      W1p.value_ofRealLineW1Infty_ae .., W1p.gradient_ofRealLineW1Infty_ae ..⟩
  · intro t _
    have hmem : MemLp (vt t) ⊤ volume := memLp_top_of_bound
      (continuous_const.mul Real.continuous_sin).aestronglyMeasurable sβ (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        calc |vt t y| = sβ * |Real.sin (sβ * t)| * |Real.sin y| := by
              simp only [vt, abs_mul, abs_neg, abs_of_nonneg hsβ]
          _ ≤ sβ * 1 * 1 := by
              have h1 : sβ * |Real.sin (sβ * t)| ≤ sβ * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hsβ
              exact mul_le_mul h1 (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
          _ = sβ := by ring)
    exact ⟨hmem.toLp _, hmem.coeFn_toLp⟩
  · intro t _ y
    simp only [Pi.zero_apply, intervalIntegral.integral_zero, mul_zero, zero_div, add_zero]
    rw [Real.sin_add, Real.sin_sub]
    ring
  · intro t _ y
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun r ↦ u r y) (vt s y) s := fun s _ ↦
      (((hasDerivAt_id s).const_mul sβ).cos.mul_const (Real.sin y)).congr_deriv (by
        dsimp [vt]; ring)
    have hint : IntervalIntegrable (fun s ↦ vt s y) volume 0 t :=
      (((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).neg).mul continuous_const).intervalIntegrable 0 t
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

/-- Mild cone-lifespan solution of $u_{tt} = \alpha u_x^2 + \beta u_{xx}$ ($\beta > 0$) on
`Wave1D.coneLifespanDomain T` with positive $(1/\sqrt{\beta})$-Lipschitz lifespan profile $T$. -/
@[expose] def IsMildConeLifespanWaveSol (α β : ℝ) (T : ℝ → ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ →
  ℝ) : Prop :=
  0 < β ∧ (∀ x, 0 < T x) ∧ (∀ x y, Real.sqrt β * |T x - T y| ≤ |x - y|) ∧
    ∃ v : ℝ → ℝ → ℝ,
      IsNormalizedMildWaveSolOn (α / β)
        (Wave1D.coneLifespanDomain fun x ↦ T (Real.sqrt β * x))
        (fun x ↦ f (Real.sqrt β * x)) (fun x ↦ g (Real.sqrt β * x))
        (fun t x ↦ u t (Real.sqrt β * x)) v

/-- Definitional unfolding of `IsMildCosmologicalWaveSolBefore`. -/
theorem isMildCosmologicalWaveSolBefore_def (α β T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsMildCosmologicalWaveSolBefore α β T f g u ↔
      0 < T ∧ 0 < β ∧ ∃ vx vt : ℝ → ℝ → ℝ,
        ContinuousOn (uncurry vx) (Ico 0 T ×ˢ univ) ∧
        ContinuousOn (uncurry vt) (Ico 0 T ×ˢ univ) ∧
        (∀ T' ∈ Ioo 0 T, ∃ M : ℝ, ∀ t ∈ Icc 0 T', ∀ y : ℝ,
          |u t y| ≤ M ∧ |vx t y| ≤ M ∧ |vt t y| ≤ M) ∧
        (∀ t ∈ Ico 0 T, ∃ U : TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤,
          (W1p.value U : ℝ → ℝ) =ᵐ[volume] u t ∧
            (W1p.gradient U : ℝ → ℝ) =ᵐ[volume] vx t) ∧
        (∀ t ∈ Ico 0 T, ∃ Ut : Lp ℝ ⊤ (volume : Measure ℝ), (Ut : ℝ → ℝ) =ᵐ[volume] vt t) ∧
        (∀ t ∈ Ico 0 T, ∀ y : ℝ,
          u t y = (1 / 2) * (f (y + Real.sqrt β * t) + f (y - Real.sqrt β * t)) +
            (1 / (2 * Real.sqrt β)) *
              (∫ z in (y - Real.sqrt β * t)..(y + Real.sqrt β * t), g z) +
            (α / (2 * Real.sqrt β)) * ∫ s in (0 : ℝ)..t,
              ∫ z in (y - Real.sqrt β * (t - s))..(y + Real.sqrt β * (t - s)), (vx s z) ^ 2) ∧
        (∀ t ∈ Ico 0 T, ∀ a b : ℝ, a ≤ b → u t b - u t a = ∫ y in a..b, vx t y) ∧
        (∀ t ∈ Ico 0 T, ∀ y : ℝ, u t y - u 0 y = ∫ s in (0 : ℝ)..t, vt s y) := by rfl

/-- Definitional unfolding of `IsMildGlobalCosmologicalWaveSol`. -/
theorem isMildGlobalCosmologicalWaveSol_def (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsMildGlobalCosmologicalWaveSol α β f g u ↔
      0 < β ∧ ∃ vx vt : ℝ → ℝ → ℝ,
        ContinuousOn (uncurry vx) (Ici 0 ×ˢ univ) ∧
        ContinuousOn (uncurry vt) (Ici 0 ×ˢ univ) ∧
        (∀ T' > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T', ∀ y : ℝ,
          |u t y| ≤ M ∧ |vx t y| ≤ M ∧ |vt t y| ≤ M) ∧
        (∀ t ≥ 0, ∃ U : TauCeti.W1p (volume : Measure ℝ) ⊤ ⊤,
          (W1p.value U : ℝ → ℝ) =ᵐ[volume] u t ∧
            (W1p.gradient U : ℝ → ℝ) =ᵐ[volume] vx t) ∧
        (∀ t ≥ 0, ∃ Ut : Lp ℝ ⊤ (volume : Measure ℝ), (Ut : ℝ → ℝ) =ᵐ[volume] vt t) ∧
        (∀ t ≥ 0, ∀ y : ℝ,
          u t y = (1 / 2) * (f (y + Real.sqrt β * t) + f (y - Real.sqrt β * t)) +
            (1 / (2 * Real.sqrt β)) *
              (∫ z in (y - Real.sqrt β * t)..(y + Real.sqrt β * t), g z) +
            (α / (2 * Real.sqrt β)) * ∫ s in (0 : ℝ)..t,
              ∫ z in (y - Real.sqrt β * (t - s))..(y + Real.sqrt β * (t - s)), (vx s z) ^ 2) ∧
        (∀ t ≥ 0, ∀ a b : ℝ, a ≤ b → u t b - u t a = ∫ y in a..b, vx t y) ∧
        (∀ t ≥ 0, ∀ y : ℝ, u t y - u 0 y = ∫ s in (0 : ℝ)..t, vt s y) := by rfl

/-- Definitional unfolding of `IsMildConeLifespanWaveSol`. -/
theorem isMildConeLifespanWaveSol_def (α β : ℝ) (T : ℝ → ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsMildConeLifespanWaveSol α β T f g u ↔
      0 < β ∧ (∀ x, 0 < T x) ∧ (∀ x y, Real.sqrt β * |T x - T y| ≤ |x - y|) ∧
        ∃ v : ℝ → ℝ → ℝ,
          IsNormalizedMildWaveSolOn (α / β)
            (Wave1D.coneLifespanDomain fun x ↦ T (Real.sqrt β * x))
            (fun x ↦ f (Real.sqrt β * x)) (fun x ↦ g (Real.sqrt β * x))
            (fun t x ↦ u t (Real.sqrt β * x)) v := by rfl

/-- Converting a finite-horizon mild slab solution `IsMildCosmologicalWaveSolBefore α β T`
into a spatially rescaled `IsNormalizedMildWaveSolOn (α / β)` on `[0, T) × ℝ`. -/
theorem isNormalizedMildWaveSolOn_of_isMildBefore {α β T : ℝ} {f g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (h : IsMildCosmologicalWaveSolBefore α β T f g u) :
    ∃ v : ℝ → ℝ → ℝ, IsNormalizedMildWaveSolOn (α / β) (Ico 0 T ×ˢ univ)
      (fun x ↦ f (Real.sqrt β * x)) (fun x ↦ g (Real.sqrt β * x))
      (fun t x ↦ u t (Real.sqrt β * x)) v := by
  rcases h with ⟨_, hβ, vx, _, hvx, _, _, _, _, hduh, hftc_x, _⟩
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hs : Real.sqrt β ≠ 0 := hs_pos.ne'
  refine ⟨fun t x ↦ Real.sqrt β * vx t (Real.sqrt β * x), prod_mono Ico_subset_Ici_self Subset.rfl,
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, _⟩ ⟨ht, _⟩ ⟨s, _⟩ ⟨hs0, hst, _⟩; exact ⟨⟨hs0, hst.trans_lt ht.2⟩, trivial⟩
  · rintro ⟨t, _⟩ ⟨ht, _⟩
    exact (continuousOn_const.mul (hvx.comp (continuousOn_fst.prodMk
      (continuousOn_const.mul continuousOn_snd))
      fun _ (hp : _ ∈ Ico 0 T ×ˢ univ) ↦ ⟨hp.1, trivial⟩)).mono
      fun _ ⟨hs0, hst, _⟩ ↦ ⟨⟨hs0, hst.trans_lt ht.2⟩, trivial⟩
  · rintro ⟨t, x⟩ ⟨ht, _⟩; dsimp only
    rw [hduh t ht (Real.sqrt β * x), dAlembert_def]
    simp only [smul_eq_mul, mul_add, mul_sub]
    have hg_ch : ∫ z in (Real.sqrt β * x - Real.sqrt β * t)..(Real.sqrt β * x + Real.sqrt β * t),
        g z = Real.sqrt β * ∫ z in (x - t)..(x + t), g (Real.sqrt β * z) := by
      have h1 := intervalIntegral.integral_comp_mul_left g hs (a := x - t) (b := x + t)
      rw [smul_eq_mul, show Real.sqrt β * (x - t) = Real.sqrt β * x - Real.sqrt β * t by ring,
        show Real.sqrt β * (x + t) = Real.sqrt β * x + Real.sqrt β * t by ring] at h1
      rw [h1]; field_simp
    have hnl_ch : ∀ s, (∫ z in (Real.sqrt β * x - (Real.sqrt β * t - Real.sqrt β * s))..
        (Real.sqrt β * x + (Real.sqrt β * t - Real.sqrt β * s)), (vx s z) ^ 2) =
        Real.sqrt β * ∫ z in (x - t + s)..(x + t - s), (vx s (Real.sqrt β * z)) ^ 2 := fun s ↦ by
      have h1 := intervalIntegral.integral_comp_mul_left (fun z ↦ (vx s z) ^ 2) hs
        (a := x - t + s) (b := x + t - s)
      rw [smul_eq_mul, show Real.sqrt β * (x - t + s) =
          Real.sqrt β * x - (Real.sqrt β * t - Real.sqrt β * s) by ring,
        show Real.sqrt β * (x + t - s) =
          Real.sqrt β * x + (Real.sqrt β * t - Real.sqrt β * s) by ring] at h1
      rw [h1]; field_simp
    have hsq_ch : (fun s ↦ ∫ z in (x - t + s)..(x + t - s),
        (Real.sqrt β * vx s (Real.sqrt β * z)) ^ 2) =
        fun s ↦ β * ∫ z in (x - t + s)..(x + t - s), (vx s (Real.sqrt β * z)) ^ 2 :=
      funext fun s ↦ by simp_rw [mul_pow, Real.sq_sqrt hβ.le, intervalIntegral.integral_const_mul]
    rw [hg_ch, hsq_ch, intervalIntegral.integral_const_mul]
    simp_rw [hnl_ch, intervalIntegral.integral_const_mul]
    have hβ_ne : β ≠ 0 := hβ.ne'; field_simp
  · intro t a b hab hsub
    have ht : t ∈ Ico 0 T := (@hsub (t, a) ⟨rfl, left_mem_Icc.2 hab⟩).1
    rw [hftc_x t ht _ _ (mul_le_mul_of_nonneg_left hab hs_pos.le)]
    have h1 := intervalIntegral.integral_comp_mul_left (vx t) hs (a := a) (b := b)
    rw [smul_eq_mul] at h1; dsimp only; rw [intervalIntegral.integral_const_mul, h1]; field_simp

/-- Converting a global mild solution `IsMildGlobalCosmologicalWaveSol α β`
into a spatially rescaled `IsNormalizedMildWaveSolOn (α / β)` on `[0, ∞) × ℝ`. -/
theorem isNormalizedMildWaveSolOn_of_isMildGlobal {α β : ℝ} {f g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (h : IsMildGlobalCosmologicalWaveSol α β f g u) :
    ∃ v : ℝ → ℝ → ℝ, IsNormalizedMildWaveSolOn (α / β) (Ici 0 ×ˢ univ)
      (fun x ↦ f (Real.sqrt β * x)) (fun x ↦ g (Real.sqrt β * x))
      (fun t x ↦ u t (Real.sqrt β * x)) v := by
  rcases h with ⟨hβ, vx, _, hvx, _, _, _, _, hduh, hftc_x, _⟩
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hs : Real.sqrt β ≠ 0 := hs_pos.ne'
  refine ⟨fun t x ↦ Real.sqrt β * vx t (Real.sqrt β * x), Subset.rfl, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, _⟩ _ ⟨s, _⟩ ⟨hs0, _, _⟩; exact ⟨hs0, trivial⟩
  · rintro ⟨t, _⟩ _
    exact (continuousOn_const.mul (hvx.comp (continuousOn_fst.prodMk
      (continuousOn_const.mul continuousOn_snd))
      fun _ (hp : _ ∈ Ici 0 ×ˢ univ) ↦ ⟨hp.1, trivial⟩)).mono
      fun _ ⟨hs0, _, _⟩ ↦ ⟨hs0, trivial⟩
  · rintro ⟨t, x⟩ ⟨ht, _⟩; dsimp only
    rw [hduh t ht (Real.sqrt β * x), dAlembert_def]
    simp only [smul_eq_mul, mul_add, mul_sub]
    have hg_ch : ∫ z in (Real.sqrt β * x - Real.sqrt β * t)..(Real.sqrt β * x + Real.sqrt β * t),
        g z = Real.sqrt β * ∫ z in (x - t)..(x + t), g (Real.sqrt β * z) := by
      have h1 := intervalIntegral.integral_comp_mul_left g hs (a := x - t) (b := x + t)
      rw [smul_eq_mul, show Real.sqrt β * (x - t) = Real.sqrt β * x - Real.sqrt β * t by ring,
        show Real.sqrt β * (x + t) = Real.sqrt β * x + Real.sqrt β * t by ring] at h1
      rw [h1]; field_simp
    have hnl_ch : ∀ s, (∫ z in (Real.sqrt β * x - (Real.sqrt β * t - Real.sqrt β * s))..
        (Real.sqrt β * x + (Real.sqrt β * t - Real.sqrt β * s)), (vx s z) ^ 2) =
        Real.sqrt β * ∫ z in (x - t + s)..(x + t - s), (vx s (Real.sqrt β * z)) ^ 2 := fun s ↦ by
      have h1 := intervalIntegral.integral_comp_mul_left (fun z ↦ (vx s z) ^ 2) hs
        (a := x - t + s) (b := x + t - s)
      rw [smul_eq_mul, show Real.sqrt β * (x - t + s) =
          Real.sqrt β * x - (Real.sqrt β * t - Real.sqrt β * s) by ring,
        show Real.sqrt β * (x + t - s) =
          Real.sqrt β * x + (Real.sqrt β * t - Real.sqrt β * s) by ring] at h1
      rw [h1]; field_simp
    have hsq_ch : (fun s ↦ ∫ z in (x - t + s)..(x + t - s),
        (Real.sqrt β * vx s (Real.sqrt β * z)) ^ 2) =
        fun s ↦ β * ∫ z in (x - t + s)..(x + t - s), (vx s (Real.sqrt β * z)) ^ 2 :=
      funext fun s ↦ by simp_rw [mul_pow, Real.sq_sqrt hβ.le, intervalIntegral.integral_const_mul]
    rw [hg_ch, hsq_ch, intervalIntegral.integral_const_mul]
    simp_rw [hnl_ch, intervalIntegral.integral_const_mul]
    have hβ_ne : β ≠ 0 := hβ.ne'; field_simp
  · intro t a b hab hsub
    have ht : 0 ≤ t := (@hsub (t, a) ⟨rfl, left_mem_Icc.2 hab⟩).1
    rw [hftc_x t ht _ _ (mul_le_mul_of_nonneg_left hab hs_pos.le)]
    have h1 := intervalIntegral.integral_comp_mul_left (vx t) hs (a := a) (b := b)
    rw [smul_eq_mul] at h1; dsimp only; rw [intervalIntegral.integral_const_mul, h1]; field_simp

/-- Restricting a mild cone-lifespan solution `IsMildConeLifespanWaveSol` to a uniform slab
`[0, T₀) × ℝ` whenever `∀ x, T₀ ≤ T x`. -/
theorem isNormalizedMildWaveSolOn_of_isMildCone {α β : ℝ} {T f g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {T₀ : ℝ} (hle : ∀ x, T₀ ≤ T x)
    (hcone : IsMildConeLifespanWaveSol α β T f g u) :
    ∃ v : ℝ → ℝ → ℝ, IsNormalizedMildWaveSolOn (α / β) (Ico 0 T₀ ×ˢ univ)
      (fun x ↦ f (Real.sqrt β * x)) (fun x ↦ g (Real.sqrt β * x))
      (fun t x ↦ u t (Real.sqrt β * x)) v := by
  rcases hcone with ⟨_, _, _, v, _, _, hcont, hduh, hftc⟩
  have hsub : Ico 0 T₀ ×ˢ (univ : Set ℝ) ⊆ Wave1D.coneLifespanDomain fun x ↦ T (Real.sqrt β * x) :=
    fun ⟨_, x⟩ ⟨ht, _⟩ ↦ ⟨ht.1, ht.2.trans_le (hle _)⟩
  refine ⟨v, prod_mono Ico_subset_Ici_self Subset.rfl, ?_, fun p hp ↦ hcont p (hsub hp),
    fun p hp ↦ hduh p (hsub hp), fun t a b hab hs ↦ hftc t a b hab (hs.trans hsub)⟩
  rintro ⟨t, _⟩ ⟨ht, _⟩ ⟨s, _⟩ ⟨hs0, hst, _⟩; exact ⟨⟨hs0, hst.trans_lt ht.2⟩, trivial⟩

end MildPredicates

end Papers.arxiv_2205_01055

end

end
