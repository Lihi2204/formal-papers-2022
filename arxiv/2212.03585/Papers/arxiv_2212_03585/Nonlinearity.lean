module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Dos Santos, C. A. Raposo, L. G. R.
   Miranda, B. Feng, "Exponential stability for a nonlinear porous-elastic system with delay",
   arXiv:2212.03585, https://arxiv.org/abs/2212.03585, DOI: https://doi.org/10.46298/cm.10439.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_03585.EnergySpace

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Nonlinear Forcing Term and Local Lipschitz Continuity (Lemma 3.2)

This module formalizes the polynomial-growth and potential-coercivity hypotheses `\eqref{2:1}` and
`\eqref{2:2}` on the nonlinear forcing `f : ℝ → ℝ`, constructs the `L²(0, 1)` Nemytskii composition
and the nonlinear operator `ℱ` from `\eqref{3:1a}`, and proves Lemma 3.2 (`\label{L:3:2}`):
`ℱ` is locally Lipschitz on the energy space `ℋ`.

## Main declarations

* `nonlinearityPotential`: primitive `\hat{f}(x) = ∫₀ˣ f(s) ds` from `\eqref{2:2}`.
* `NonlinearityGrowth`: polynomial Lipschitz growth hypothesis `\eqref{2:1}`.
* `NonlinearityPotential`: potential energy hypothesis `\eqref{2:2}`.
* `compH10L2`: `L²(0, 1)` composition `x ↦ f(φ(x))` for `φ ∈ H¹₀(0, 1)`.
* `porousElasticNonlinearity`: the nonlinear operator `ℱ(U)` in `\eqref{3:1a}`.
* `lipschitzOnWith_porousElasticNonlinearity`: Lemma 3.2 (`\label{L:3:2}`).

## Source correspondence

* `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex`:
  - Section 2: `\eqref{2:1}` (`NonlinearityGrowth`), `\eqref{2:2}` (`NonlinearityPotential`,
    `nonlinearityPotential`), `\eqref{3:1a}` (`porousElasticNonlinearity`).
  - Section 3: Lemma 3.2 `\label{L:3:2}` (`lipschitzOnWith_porousElasticNonlinearity`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2212_03585

/-! ### Section 1: Nonlinearity hypotheses `\eqref{2:1}` and `\eqref{2:2}` -/

/-- Primitive potential `\hat{f}(x) = ∫₀ˣ f(s) ds` defined in `\eqref{2:2}`. -/
def nonlinearityPotential (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, f s

theorem nonlinearityPotential_eq (f : ℝ → ℝ) (x : ℝ) :
    nonlinearityPotential f x = ∫ s in (0 : ℝ)..x, f s := by
  rw [nonlinearityPotential]

/-- **Polynomial growth hypothesis `\eqref{2:1}`**: there exist `k₀ > 0` and `θ > 0` such that
`|f(x) - f(y)| ≤ k₀ (|x|^θ + |y|^θ) |x - y|` for all `x, y ∈ ℝ`. -/
def NonlinearityGrowth (f : ℝ → ℝ) (k₀ θ : ℝ) : Prop :=
  0 < k₀ ∧ 0 < θ ∧ ∀ x y : ℝ, |f x - f y| ≤ k₀ * (|x| ^ θ + |y| ^ θ) * |x - y|

@[simp]
theorem nonlinearityGrowth_iff (f : ℝ → ℝ) (k₀ θ : ℝ) :
    NonlinearityGrowth f k₀ θ ↔
      0 < k₀ ∧ 0 < θ ∧ ∀ x y : ℝ, |f x - f y| ≤ k₀ * (|x| ^ θ + |y| ^ θ) * |x - y| :=
  Iff.rfl

/-- **Potential coercivity hypothesis `\eqref{2:2}`**: `0 ≤ \hat{f}(x) ≤ f(x) x` for all `x ∈ ℝ`. -/
def NonlinearityPotential (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ nonlinearityPotential f x ∧ nonlinearityPotential f x ≤ f x * x

@[simp]
theorem nonlinearityPotential_iff (f : ℝ → ℝ) :
    NonlinearityPotential f ↔
      ∀ x : ℝ, 0 ≤ nonlinearityPotential f x ∧ nonlinearityPotential f x ≤ f x * x :=
  Iff.rfl

/-- A function satisfying `\eqref{2:1}` is locally Lipschitz on every bounded interval `[-R, R]`. -/
theorem nonlinearityGrowth_lipschitzOnWith_Icc {f : ℝ → ℝ} {k₀ θ R : ℝ}
    (hf : NonlinearityGrowth f k₀ θ) (hR : 0 ≤ R) :
    LipschitzOnWith ⟨2 * k₀ * R ^ θ, by obtain ⟨hk₀, _, _⟩ := hf; positivity⟩
      f (Icc (-R) R) := by
  obtain ⟨hk₀, hθ, hlip⟩ := hf
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq]
  have hxR : |x| ≤ R := abs_le.mpr hx
  have hyR : |y| ≤ R := abs_le.mpr hy
  have hxp : |x| ^ θ ≤ R ^ θ := Real.rpow_le_rpow (abs_nonneg _) hxR hθ.le
  have hyp : |y| ^ θ ≤ R ^ θ := Real.rpow_le_rpow (abs_nonneg _) hyR hθ.le
  have hsum : |x| ^ θ + |y| ^ θ ≤ 2 * R ^ θ := by linarith
  calc |f x - f y| ≤ k₀ * (|x| ^ θ + |y| ^ θ) * |x - y| := hlip x y
    _ ≤ k₀ * (2 * R ^ θ) * |x - y| := by gcongr
    _ = 2 * k₀ * R ^ θ * |x - y| := by ring

/-- Every function satisfying `\eqref{2:1}` is continuous on `ℝ`. -/
theorem nonlinearityGrowth_continuous {f : ℝ → ℝ} {k₀ θ : ℝ}
    (hf : NonlinearityGrowth f k₀ θ) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set R : ℝ := |x₀| + 1
  have hR : 0 ≤ R := by positivity
  have hcontOn : ContinuousOn f (Icc (-R) R) :=
    (nonlinearityGrowth_lipschitzOnWith_Icc hf hR).continuousOn
  have hnhds : Icc (-R) R ∈ nhds x₀ := by
    refine Filter.mem_of_superset (Ioo_mem_nhds ?_ ?_) Ioo_subset_Icc_self
    · have : -|x₀| ≤ x₀ := neg_abs_le x₀
      linarith
    · have : x₀ ≤ |x₀| := le_abs_self x₀
      linarith
  exact hcontOn.continuousAt hnhds

/-! ### Section 2: `L²(0, 1)` Nemytskii composition and nonlinear operator `ℱ` -/

private instance instIsFiniteMeasureUnitIntervalN : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact Real.isFiniteMeasure_restrict_Ioo 0 1

/-- For continuous `f : ℝ → ℝ` and `φ ∈ H¹₀(0, 1)`, the composition `x ↦ f(φ(x))` lies in
`L²(0, 1)` because `φ ∈ H¹₀(0, 1) ↪ L^∞(0, 1)`. -/
theorem memLp_compH10 {f : ℝ → ℝ} (hf : Continuous f) (φ : H10Space) :
    MemLp (fun x => f (h10Val φ x)) 2 unitIntervalMeasure := by
  set R : ℝ := ‖h10Deriv φ‖
  have hR : 0 ≤ R := norm_nonneg _
  have hcomp : IsCompact (Icc (-R) R) := isCompact_Icc
  have hne : (Icc (-R) R).Nonempty := ⟨0, ⟨by linarith, hR⟩⟩
  obtain ⟨y₀, hy₀, hmax⟩ := hcomp.exists_isMaxOn hne hf.norm.continuousOn
  have hae : ∀ᵐ x ∂unitIntervalMeasure, ‖f (h10Val φ x)‖ ≤ ‖f y₀‖ := by
    filter_upwards [ae_abs_h10Val_le_norm_h10Deriv φ] with x hx
    exact hmax (abs_le.mp hx)
  exact MemLp.of_bound (hf.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (h10Val φ)))
    ‖f y₀‖ hae

/-- The `L²(0, 1)` class of `x ↦ f(φ(x))` for `φ ∈ H¹₀(0, 1)` (totalized to `0` if not in `L²`). -/
def compH10L2 (f : ℝ → ℝ) (φ : H10Space) : L2Space := by
  classical
  exact if h : MemLp (fun x => f (h10Val φ x)) 2 unitIntervalMeasure then
    h.toLp (fun x => f (h10Val φ x))
  else
    0

/-- Almost-everywhere evaluation of `compH10L2 f φ` for continuous `f`. -/
theorem compH10L2_ae_eq {f : ℝ → ℝ} (hf : Continuous f) (φ : H10Space) :
    compH10L2 f φ =ᵐ[unitIntervalMeasure] fun x => f (h10Val φ x) := by
  classical
  have h := memLp_compH10 hf φ
  simp only [compH10L2, h, ↓reduceDIte]
  exact h.coeFn_toLp

/-- **Nonlinear operator `ℱ` from `\eqref{3:1a}`**:
`ℱ(u, v, φ, ψ, z) = (0, 0, 0, -J⁻¹ f(φ), 0)`. -/
def porousElasticNonlinearity (ρ μ J δ ξ b η : ℝ) (f : ℝ → ℝ)
    (U : EnergySpace ρ μ J δ ξ b η) : EnergySpace ρ μ J δ ξ b η :=
  ⟨(0, 0, 0, (-J⁻¹) • compH10L2 f U.toState.2.2.1, 0)⟩

@[simp]
theorem porousElasticNonlinearity_toState (ρ μ J δ ξ b η : ℝ) (f : ℝ → ℝ)
    (U : EnergySpace ρ μ J δ ξ b η) :
    (porousElasticNonlinearity ρ μ J δ ξ b η f U).toState =
      (0, 0, 0, (-J⁻¹) • compH10L2 f U.toState.2.2.1, 0) := by
  rw [porousElasticNonlinearity]

/-- Difference of `porousElasticNonlinearity` at two states `U, V ∈ ℋ`. -/
theorem norm_sq_porousElasticNonlinearity_sub (ρ μ J δ ξ b η : ℝ) (f : ℝ → ℝ)
    (U V : EnergySpace ρ μ J δ ξ b η) :
    energyNormSq ρ μ J δ ξ b η
        (porousElasticNonlinearity ρ μ J δ ξ b η f U -
          porousElasticNonlinearity ρ μ J δ ξ b η f V).toState =
      J * J⁻¹ ^ 2 * ‖compH10L2 f U.toState.2.2.1 - compH10L2 f V.toState.2.2.1‖ ^ 2 := by
  rw [EnergySpace.toState_sub]
  simp only [porousElasticNonlinearity, Prod.mk_sub_mk, sub_self, energyNormSq_eq_norm,
    h10Deriv_zero, h10Val_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, inner_zero_left, add_zero, zero_add, ← smul_sub, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  ring

/-! ### Section 3: Local Lipschitz continuity of `ℱ` (Lemma 3.2 `\label{L:3:2}`) -/

/-- **Lemma 3.2 (`\label{L:3:2}`)**: under `\eqref{2:1}`, the nonlinear operator `ℱ` defined in
`\eqref{3:1a}` is locally Lipschitz on `ℋ` (Lipschitz on every closed ball `closedBall 0 M`). -/
theorem lipschitzOnWith_porousElasticNonlinearity {ρ μ J δ ξ b η k₀ θ M : ℝ}
    {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf : NonlinearityGrowth f k₀ θ) :
    ∃ L : ℝ≥0,
      LipschitzOnWith L (porousElasticNonlinearity ρ μ J δ ξ b η f)
        (Metric.closedBall (0 : EnergySpace ρ μ J δ ξ b η) M) := by
  have hρ : 0 < ρ := Fact.out
  have hμ : 0 < μ := Fact.out
  have hJ : 0 < J := Fact.out
  have hδ : 0 < δ := Fact.out
  have hξ : 0 < ξ := Fact.out
  have hη : 0 < η := Fact.out
  have hb : b ≠ 0 := Fact.out
  have hb_bound : b ^ 2 ≤ μ * ξ := Fact.out
  have hcont : Continuous f := nonlinearityGrowth_continuous hf
  obtain ⟨hk₀, hθ, hlip⟩ := hf
  obtain ⟨c₁, _, hc₁, _, hbnd⟩ := exists_energyNormSq_bounds hρ hμ hJ hδ hξ hη hb hb_bound
  set C_ball : ℝ := (M ^ 2 / c₁) ^ θ
  set L_sq : ℝ := 4 * J⁻¹ * k₀ ^ 2 * C_ball / c₁
  have hL_sq : 0 ≤ L_sq := by positivity
  refine ⟨⟨Real.sqrt L_sq, Real.sqrt_nonneg _⟩, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun U hU V hV => ?_
  rw [dist_eq_norm, dist_eq_norm]
  rw [Metric.mem_closedBall, dist_zero_right] at hU hV
  set φ₁ : H10Space := U.toState.2.2.1
  set φ₂ : H10Space := V.toState.2.2.1
  have hφ₁_norm : ‖h10Deriv φ₁‖ ^ 2 ≤ M ^ 2 / c₁ := by
    have h1 := (hbnd U.toState).1
    rw [← EnergySpace.norm_sq_eq] at h1
    have h2 : ‖h10Deriv φ₁‖ ^ 2 ≤ ‖φ₁‖ ^ 2 := by
      have h := h10_norm_sq_eq φ₁
      linarith [sq_nonneg ‖h10Val φ₁‖]
    have h3 : c₁ * ‖h10Deriv φ₁‖ ^ 2 ≤ ‖U‖ ^ 2 := by
      nlinarith [sq_nonneg ‖U.toState.1‖, sq_nonneg ‖U.toState.2.1‖,
        sq_nonneg ‖U.toState.2.2.2.1‖, sq_nonneg ‖U.toState.2.2.2.2‖]
    have h4 : ‖U‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hU 2
    exact (le_div_iff₀' hc₁).mpr (h3.trans h4)
  have hφ₂_norm : ‖h10Deriv φ₂‖ ^ 2 ≤ M ^ 2 / c₁ := by
    have h1 := (hbnd V.toState).1
    rw [← EnergySpace.norm_sq_eq] at h1
    have h2 : ‖h10Deriv φ₂‖ ^ 2 ≤ ‖φ₂‖ ^ 2 := by
      have h := h10_norm_sq_eq φ₂
      linarith [sq_nonneg ‖h10Val φ₂‖]
    have h3 : c₁ * ‖h10Deriv φ₂‖ ^ 2 ≤ ‖V‖ ^ 2 := by
      nlinarith [sq_nonneg ‖V.toState.1‖, sq_nonneg ‖V.toState.2.1‖,
        sq_nonneg ‖V.toState.2.2.2.1‖, sq_nonneg ‖V.toState.2.2.2.2‖]
    have h4 : ‖V‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hV 2
    exact (le_div_iff₀' hc₁).mpr (h3.trans h4)
  have hφ₁_pow : ‖h10Deriv φ₁‖ ^ (2 * θ) ≤ C_ball := by
    have hrew : ‖h10Deriv φ₁‖ ^ (2 * θ) = (‖h10Deriv φ₁‖ ^ 2) ^ θ := by
      rw [← Real.rpow_natCast ‖h10Deriv φ₁‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    rw [hrew]
    exact Real.rpow_le_rpow (sq_nonneg _) hφ₁_norm hθ.le
  have hφ₂_pow : ‖h10Deriv φ₂‖ ^ (2 * θ) ≤ C_ball := by
    have hrew : ‖h10Deriv φ₂‖ ^ (2 * θ) = (‖h10Deriv φ₂‖ ^ 2) ^ θ := by
      rw [← Real.rpow_natCast ‖h10Deriv φ₂‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    rw [hrew]
    exact Real.rpow_le_rpow (sq_nonneg _) hφ₂_norm hθ.le
  have hdiff_norm : ‖h10Deriv (φ₁ - φ₂)‖ ^ 2 ≤ ‖U - V‖ ^ 2 / c₁ := by
    have h1 := (hbnd (U - V).toState).1
    rw [← EnergySpace.norm_sq_eq] at h1
    have h2 : ‖h10Deriv (φ₁ - φ₂)‖ ^ 2 ≤ ‖φ₁ - φ₂‖ ^ 2 := by
      have h := h10_norm_sq_eq (φ₁ - φ₂)
      linarith [sq_nonneg ‖h10Val (φ₁ - φ₂)‖]
    have h3 : c₁ * ‖h10Deriv (φ₁ - φ₂)‖ ^ 2 ≤ ‖U - V‖ ^ 2 := by
      have hst : (U - V).toState.2.2.1 = φ₁ - φ₂ := by rw [EnergySpace.toState_sub]; rfl
      rw [hst] at h1
      nlinarith [sq_nonneg ‖(U - V).toState.1‖, sq_nonneg ‖(U - V).toState.2.1‖,
        sq_nonneg ‖(U - V).toState.2.2.2.1‖, sq_nonneg ‖(U - V).toState.2.2.2.2‖]
    exact (le_div_iff₀' hc₁).mpr h3
  have hint_diff :
      ‖compH10L2 f φ₁ - compH10L2 f φ₂‖ ^ 2 ≤
        k₀ ^ 2 * (2 * (‖h10Deriv φ₁‖ ^ (2 * θ) + ‖h10Deriv φ₂‖ ^ (2 * θ)) *
          ‖h10Deriv (φ₁ - φ₂)‖ ^ 2) := by
    rw [l2_norm_sq_eq_integral]
    have hae_sub : (fun x => ((compH10L2 f φ₁ - compH10L2 f φ₂) x) ^ 2) =ᵐ[unitIntervalMeasure]
        fun x => (f (h10Val φ₁ x) - f (h10Val φ₂ x)) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (compH10L2 f φ₁) (compH10L2 f φ₂),
        compH10L2_ae_eq hcont φ₁, compH10L2_ae_eq hcont φ₂] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    have hint1 : Integrable (fun x => ((compH10L2 f φ₁ - compH10L2 f φ₂) x) ^ 2)
        unitIntervalMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (compH10L2 f φ₁ - compH10L2 f φ₂)).norm.integrable_sq
    have hint2 : Integrable (fun x => (f (h10Val φ₁ x) - f (h10Val φ₂ x)) ^ 2)
        unitIntervalMeasure := hint1.congr hae_sub
    have hae_pt : ∀ᵐ x ∂unitIntervalMeasure,
        (f (h10Val φ₁ x) - f (h10Val φ₂ x)) ^ 2 ≤
          k₀ ^ 2 * ((|h10Val φ₁ x| ^ θ + |h10Val φ₂ x| ^ θ) ^ 2 * (h10Val (φ₁ - φ₂) x) ^ 2) := by
      filter_upwards [Lp.coeFn_sub (h10Val φ₁) (h10Val φ₂)] with x hsub
      have h0 : |f (h10Val φ₁ x) - f (h10Val φ₂ x)| ≤
          k₀ * (|h10Val φ₁ x| ^ θ + |h10Val φ₂ x| ^ θ) * |h10Val (φ₁ - φ₂) x| := by
        rw [h10Val_sub, hsub, Pi.sub_apply]
        exact hlip _ _
      have hsq : |f (h10Val φ₁ x) - f (h10Val φ₂ x)| ^ 2 ≤
          (k₀ * (|h10Val φ₁ x| ^ θ + |h10Val φ₂ x| ^ θ) * |h10Val (φ₁ - φ₂) x|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h0 2
      rw [sq_abs] at hsq
      calc (f (h10Val φ₁ x) - f (h10Val φ₂ x)) ^ 2
          ≤ (k₀ * (|h10Val φ₁ x| ^ θ + |h10Val φ₂ x| ^ θ) * |h10Val (φ₁ - φ₂) x|) ^ 2 := hsq
        _ = k₀ ^ 2 * ((|h10Val φ₁ x| ^ θ + |h10Val φ₂ x| ^ θ) ^ 2 *
              |h10Val (φ₁ - φ₂) x| ^ 2) := by ring
        _ = k₀ ^ 2 * ((|h10Val φ₁ x| ^ θ + |h10Val φ₂ x| ^ θ) ^ 2 *
              (h10Val (φ₁ - φ₂) x) ^ 2) := by rw [sq_abs]
    have hint_emb : Integrable
        (fun x => (|h10Val φ₁ x| ^ θ + |h10Val φ₂ x| ^ θ) ^ 2 * (h10Val (φ₁ - φ₂) x) ^ 2)
        unitIntervalMeasure := by
      set C : ℝ := 2 * (‖h10Deriv φ₁‖ ^ (2 * θ) + ‖h10Deriv φ₂‖ ^ (2 * θ))
      have hintw : Integrable (fun x => (h10Val (φ₁ - φ₂) x) ^ 2) unitIntervalMeasure := by
        simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Val (φ₁ - φ₂))).norm.integrable_sq
      have hmeas : AEStronglyMeasurable
          (fun x => (|h10Val φ₁ x| ^ θ + |h10Val φ₂ x| ^ θ) ^ 2 * (h10Val (φ₁ - φ₂) x) ^ 2)
          unitIntervalMeasure := by fun_prop
      refine (hintw.const_mul C).mono' hmeas ?_
      filter_upwards [ae_abs_h10Val_le_norm_h10Deriv φ₁,
        ae_abs_h10Val_le_norm_h10Deriv φ₂] with x h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1' : |h10Val φ₁ x| ^ θ ≤ ‖h10Deriv φ₁‖ ^ θ :=
        Real.rpow_le_rpow (abs_nonneg _) h1 hθ.le
      have h2' : |h10Val φ₂ x| ^ θ ≤ ‖h10Deriv φ₂‖ ^ θ :=
        Real.rpow_le_rpow (abs_nonneg _) h2 hθ.le
      have hs1 : (|h10Val φ₁ x| ^ θ + |h10Val φ₂ x| ^ θ) ^ 2 ≤
          2 * ((|h10Val φ₁ x| ^ θ) ^ 2 + (|h10Val φ₂ x| ^ θ) ^ 2) := by
        nlinarith [sq_nonneg (|h10Val φ₁ x| ^ θ - |h10Val φ₂ x| ^ θ)]
      have hs2 : (|h10Val φ₁ x| ^ θ) ^ 2 ≤ ‖h10Deriv φ₁‖ ^ (2 * θ) := by
        calc (|h10Val φ₁ x| ^ θ) ^ 2 ≤ (‖h10Deriv φ₁‖ ^ θ) ^ 2 :=
              pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) h1' 2
          _ = ‖h10Deriv φ₁‖ ^ (2 * θ) := by
              rw [← Real.rpow_natCast (‖h10Deriv φ₁‖ ^ θ) 2,
                ← Real.rpow_mul (norm_nonneg _), mul_comm]
              norm_num
      have hs3 : (|h10Val φ₂ x| ^ θ) ^ 2 ≤ ‖h10Deriv φ₂‖ ^ (2 * θ) := by
        calc (|h10Val φ₂ x| ^ θ) ^ 2 ≤ (‖h10Deriv φ₂‖ ^ θ) ^ 2 :=
              pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) h2' 2
          _ = ‖h10Deriv φ₂‖ ^ (2 * θ) := by
              rw [← Real.rpow_natCast (‖h10Deriv φ₂‖ ^ θ) 2,
                ← Real.rpow_mul (norm_nonneg _), mul_comm]
              norm_num
      have hsum : (|h10Val φ₁ x| ^ θ + |h10Val φ₂ x| ^ θ) ^ 2 ≤ C := by
        dsimp only [C]; linarith
      exact mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
    calc ∫ x in Ioo (0 : ℝ) 1, ((compH10L2 f φ₁ - compH10L2 f φ₂) x) ^ 2
        = ∫ x in Ioo (0 : ℝ) 1, (f (h10Val φ₁ x) - f (h10Val φ₂ x)) ^ 2 :=
          integral_congr_ae hae_sub
      _ ≤ ∫ x in Ioo (0 : ℝ) 1,
            k₀ ^ 2 * ((|h10Val φ₁ x| ^ θ + |h10Val φ₂ x| ^ θ) ^ 2 * (h10Val (φ₁ - φ₂) x) ^ 2) :=
          integral_mono_ae hint2 (hint_emb.const_mul _) hae_pt
      _ = k₀ ^ 2 * ∫ x in Ioo (0 : ℝ) 1,
            (|h10Val φ₁ x| ^ θ + |h10Val φ₂ x| ^ θ) ^ 2 * (h10Val (φ₁ - φ₂) x) ^ 2 :=
          integral_const_mul _ _
      _ ≤ k₀ ^ 2 * (2 * (‖h10Deriv φ₁‖ ^ (2 * θ) + ‖h10Deriv φ₂‖ ^ (2 * θ)) *
            ‖h10Deriv (φ₁ - φ₂)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (integral_rpow_abs_h10Val_mul_sq_le φ₁ φ₂ (φ₁ - φ₂) hθ)
            (sq_nonneg _)
  have hF_sq :
      ‖porousElasticNonlinearity ρ μ J δ ξ b η f U -
        porousElasticNonlinearity ρ μ J δ ξ b η f V‖ ^ 2 ≤ L_sq * ‖U - V‖ ^ 2 := by
    rw [EnergySpace.norm_sq_eq, norm_sq_porousElasticNonlinearity_sub]
    have hJsimp : J * J⁻¹ ^ 2 = J⁻¹ := by field_simp [hJ.ne']
    rw [hJsimp]
    calc J⁻¹ * ‖compH10L2 f φ₁ - compH10L2 f φ₂‖ ^ 2
        ≤ J⁻¹ * (k₀ ^ 2 * (2 * (‖h10Deriv φ₁‖ ^ (2 * θ) + ‖h10Deriv φ₂‖ ^ (2 * θ)) *
            ‖h10Deriv (φ₁ - φ₂)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hint_diff (by positivity)
      _ ≤ J⁻¹ * (k₀ ^ 2 * (2 * (C_ball + C_ball) * (‖U - V‖ ^ 2 / c₁))) := by
          gcongr
      _ = L_sq * ‖U - V‖ ^ 2 := by
          dsimp only [L_sq]
          ring
  have hsq_rhs : L_sq * ‖U - V‖ ^ 2 = (Real.sqrt L_sq * ‖U - V‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hL_sq]
  rw [hsq_rhs] at hF_sq
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity : 0 ≤ Real.sqrt L_sq * ‖U - V‖) hF_sq

end Papers.arxiv_2212_03585

end
