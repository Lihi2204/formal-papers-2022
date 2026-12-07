module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei N. Soklakov, "Information Geometry
   of Risks and Returns", arXiv:2206.08753 (v3), https://arxiv.org/abs/2206.08753. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Set.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Variational Core for Information Geometry of Risks and Returns

Develops in Lean 4 under standard Lean axioms the measure-theoretic variational calculus and
convex/concave integral optimality infrastructure underlying Andrei N. Soklakov,
*Information Geometry of Risks and Returns* (`arXiv:2206.08753v3`, 2022).

## Main declarations

- `Papers.arxiv_2206_08753.exists_lagrangeMultipliers_of_isLocalMin_integral`,
  `Papers.arxiv_2206_08753.exists_lagrangeMultiplier_of_isLocalMin_integral`,
  `Papers.arxiv_2206_08753.exists_lagrangeMultipliers_of_isLocalMax_integral`,
  `Papers.arxiv_2206_08753.exists_lagrangeMultiplier_of_isLocalMax_integral`,
  `Papers.arxiv_2206_08753.exists_lagrangeMultipliers_of_isLocalMin_integral_real`:
  measure-theoretic Euler–Lagrange multiplier necessity theorems for positive payoffs under
  relative perturbations on `(0, ∞)` and real-valued perturbations on `ℝ` subject to linear
  integral constraints.
- `Papers.arxiv_2206_08753.isMin_integral_of_eulerLagrange`,
  `Papers.arxiv_2206_08753.eq_ae_of_isMin_strictConvex_integral`,
  `Papers.arxiv_2206_08753.isMax_integral_of_eulerLagrange`,
  `Papers.arxiv_2206_08753.eq_ae_of_isMax_strictConcave_integral`: global optimality and
  `μ`-a.e. uniqueness for convex and concave integral functionals.

## Source correspondence

- `QS_Risk_and_Return_v18_SSRN.tex` (Appendix A.8):
  - Section A.8.1: `c`-projection Euler–Lagrange equation and
    convex integral optimality.
  - Section A.8.2: pure investment expected-utility
    maximization.
  - Section A.8.3: pure hedging
    `φ`-divergence minimization.
  - Section A.8.5: risk-constrained expected-utility
    optimization.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08753

open Filter MeasureTheory Set
open scoped Topology

/-! ### Linear-functional annihilator lemmas -/

private lemma exists_smul_of_ker_le_ker {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ℓ₀ Φ : V →ₗ[ℝ] ℝ} (hker : LinearMap.ker ℓ₀ ≤ LinearMap.ker Φ) :
    ∃ c₀ : ℝ, Φ = c₀ • ℓ₀ := by
  by_cases h0 : ∀ v : V, ℓ₀ v = 0
  · exact ⟨0, by ext v; have hv : Φ v = 0 := hker (LinearMap.mem_ker.mpr (h0 v)); simp [hv]⟩
  · push Not at h0
    obtain ⟨v₀, hv₀⟩ := h0
    refine ⟨Φ v₀ / ℓ₀ v₀, ?_⟩
    ext v
    have hmem : v - (ℓ₀ v / ℓ₀ v₀) • v₀ ∈ LinearMap.ker ℓ₀ := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀, sub_self]
    have hΦ : Φ (v - (ℓ₀ v / ℓ₀ v₀) • v₀) = 0 := LinearMap.mem_ker.mp (hker hmem)
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hΦ
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hΦ]; ring

private lemma exists_linear_comb_of_ker_inter_le_ker {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ℓ₀ ℓ₁ Φ : V →ₗ[ℝ] ℝ} (hker : LinearMap.ker ℓ₀ ⊓ LinearMap.ker ℓ₁ ≤ LinearMap.ker Φ) :
    ∃ c₀ c₁ : ℝ, Φ = c₀ • ℓ₀ + c₁ • ℓ₁ := by
  by_cases h1 : ∀ v ∈ LinearMap.ker ℓ₀, ℓ₁ v = 0
  · obtain ⟨c₀, hc₀⟩ := exists_smul_of_ker_le_ker
      (fun v hv ↦ hker ⟨hv, LinearMap.mem_ker.mpr (h1 v hv)⟩)
    exact ⟨c₀, 0, by simp [hc₀]⟩
  · push Not at h1
    obtain ⟨v₁, hv₁0, hv₁1⟩ := h1
    let u₁ : V := (ℓ₁ v₁)⁻¹ • v₁
    have hu₁0 : u₁ ∈ LinearMap.ker ℓ₀ := Submodule.smul_mem _ _ hv₁0
    have hu₁1 : ℓ₁ u₁ = 1 := by simp [u₁, inv_mul_cancel₀ hv₁1]
    have hkerΨ : LinearMap.ker ℓ₀ ≤ LinearMap.ker (Φ - Φ u₁ • ℓ₁) := by
      intro v hv0
      have hmem : v - ℓ₁ v • u₁ ∈ LinearMap.ker ℓ₀ ⊓ LinearMap.ker ℓ₁ := by
        refine ⟨Submodule.sub_mem _ hv0 (Submodule.smul_mem _ _ hu₁0), ?_⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hu₁1,
          mul_one, sub_self]
      have hΦ : Φ (v - ℓ₁ v • u₁) = 0 := LinearMap.mem_ker.mp (hker hmem)
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [map_sub, map_smul, smul_eq_mul] at hΦ; linarith
    obtain ⟨c₀, hc₀⟩ := exists_smul_of_ker_le_ker hkerΨ
    refine ⟨c₀, Φ u₁, ?_⟩
    rw [← hc₀]; abel

/-! ### Bounded measurable test-function submodule -/

private def BoundedMeasurable (Ω : Type*) [MeasurableSpace Ω] : Submodule ℝ (Ω → ℝ) where
  carrier := {h : Ω → ℝ | Measurable h ∧ ∃ M : ℝ, ∀ x, |h x| ≤ M}
  zero_mem' := ⟨measurable_const, 0, fun _ ↦ by simp⟩
  add_mem' := fun {f g} ⟨hf, Mf, hMf⟩ ⟨hg, Mg, hMg⟩ ↦
    ⟨hf.add hg, Mf + Mg, fun x ↦ (abs_add_le (f x) (g x)).trans (add_le_add (hMf x) (hMg x))⟩
  smul_mem' := fun c {f} ⟨hf, Mf, hMf⟩ ↦ ⟨measurable_const.mul hf, |c| * Mf, fun x ↦ by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hMf x) (abs_nonneg c)⟩

private lemma measurable_realSign : Measurable Real.sign := by
  have h : Real.sign = fun y : ℝ ↦ if y > 0 then (1 : ℝ) else if y < 0 then -1 else 0 := by
    ext y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp [Real.sign_of_neg hy, hy, not_lt.mpr hy.le]
    · simp
    · simp [Real.sign_of_pos hy, hy]
  rw [h]
  exact measurable_const.ite measurableSet_Ioi
    (measurable_const.ite measurableSet_Iio measurable_const)

private lemma abs_realSign_le_one (y : ℝ) : |Real.sign y| ≤ 1 := by
  rcases lt_trichotomy y 0 with hy | rfl | hy <;> simp [Real.sign_of_neg, Real.sign_of_pos, *]

private lemma realSign_mul_self (y : ℝ) : Real.sign y * y = |y| := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Real.sign_of_neg hy, abs_of_neg hy]; ring
  · simp
  · rw [Real.sign_of_pos hy, abs_of_pos hy, one_mul]

private lemma aestronglyMeasurable_sign_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ψ : Ω → ℝ} (hψ : AEStronglyMeasurable ψ μ) :
    ∃ h : BoundedMeasurable Ω, (h : Ω → ℝ) =ᵐ[μ] Real.sign ∘ ψ := by
  let ψ₀ : Ω → ℝ := hψ.aemeasurable.mk ψ
  exact ⟨⟨Real.sign ∘ ψ₀, measurable_realSign.comp hψ.aemeasurable.measurable_mk, 1,
    fun x ↦ abs_realSign_le_one (ψ₀ x)⟩, hψ.aemeasurable.ae_eq_mk.symm.fun_comp Real.sign⟩

/-! ### Measure-theoretic Euler–Lagrange necessity theorems -/

private lemma integrable_mul_boundedMeasurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w : Ω → ℝ} (hw : Integrable w μ) (h : BoundedMeasurable Ω) :
    Integrable (fun x ↦ w x * (h : Ω → ℝ) x) μ := by
  obtain ⟨M, hM⟩ := h.2.2
  exact (hw.bdd_mul h.2.1.aestronglyMeasurable
    (ae_of_all μ fun x ↦ by simpa [Real.norm_eq_abs] using hM x)).congr
    (ae_of_all μ fun x ↦ mul_comm _ _)

private lemma aestronglyMeasurable_caratheodory_comp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L : Ω → ℝ → ℝ} (hL_meas : ∀ y, AEStronglyMeasurable (fun x ↦ L x y) μ)
    {G : Ω → ℝ} (hG_meas : Measurable G) (hcont : ∀ᵐ x ∂μ, ContinuousAt (L x) (G x)) :
    AEStronglyMeasurable (fun x ↦ L x (G x)) μ := by
  let s : ℕ → SimpleFunc Ω ℝ := SimpleFunc.approxOn G hG_meas Set.univ 0 (Set.mem_univ 0)
  have hs_meas : ∀ n : ℕ, AEStronglyMeasurable (fun x ↦ L x (s n x)) μ := by
    intro n
    have hsum : (fun x ↦ L x (s n x)) =
        fun x ↦ ∑ c ∈ (s n).range, (s n ⁻¹' {c}).indicator (fun x ↦ L x c) x := by
      ext x; rw [Finset.sum_eq_single (s n x)]
      · simp
      · intro c _ hc; simp [hc.symm]
      · intro hmem; exact absurd (SimpleFunc.mem_range_self (s n) x) hmem
    rw [hsum]
    exact Finset.aestronglyMeasurable_fun_sum _ fun c _ ↦
      (hL_meas c).indicator ((s n).measurable (measurableSet_singleton c))
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hs_meas ?_
  filter_upwards [hcont] with x hx
  exact hx.tendsto.comp (SimpleFunc.tendsto_approxOn hG_meas (Set.mem_univ 0) (by simp))

private noncomputable def weightedIntegralFunctional {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {w : Ω → ℝ} (hw : Integrable w μ) : BoundedMeasurable Ω →ₗ[ℝ] ℝ where
  toFun h := ∫ x, w x * (h : Ω → ℝ) x ∂μ
  map_add' h₁ h₂ := by
    simp_rw [Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (integrable_mul_boundedMeasurable hw h₁)
      (integrable_mul_boundedMeasurable hw h₂)
  map_smul' c h := by
    simp_rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm (w _)]
    exact integral_const_mul c _

private lemma integral_mul_one_add_smul_eq_of_integral_mul_eq_zero {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {g F : Ω → ℝ}
    (hgF : Integrable (fun x ↦ g x * F x) μ) (h : BoundedMeasurable Ω)
    (hgh0 : ∫ x, (g x * F x) * (h : Ω → ℝ) x ∂μ = 0) (t : ℝ) :
    ∫ x, g x * (F x * (1 + t * (h : Ω → ℝ) x)) ∂μ = ∫ x, g x * F x ∂μ := by
  have hint_th : Integrable (fun x ↦ t * ((g x * F x) * (h : Ω → ℝ) x)) μ :=
    (integrable_mul_boundedMeasurable hgF h).const_mul t
  have hrew : (fun x ↦ g x * (F x * (1 + t * (h : Ω → ℝ) x))) =
      fun x ↦ g x * F x + t * ((g x * F x) * (h : Ω → ℝ) x) := by
    ext x; ring
  rw [hrew, integral_add hgF hint_th, integral_const_mul, hgh0, mul_zero, add_zero]

private lemma ae_eq_linearComb_of_weightedIntegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g₀ g₁ : Ω → ℝ} (hf : Integrable f μ) (hg₀ : Integrable g₀ μ)
    (hg₁ : Integrable g₁ μ) {c₀ c₁ : ℝ}
    (hcomb : weightedIntegralFunctional μ hf =
      c₀ • weightedIntegralFunctional μ hg₀ + c₁ • weightedIntegralFunctional μ hg₁) :
    ∀ᵐ x ∂μ, f x = c₀ * g₀ x + c₁ * g₁ x := by
  let w : Ω → ℝ := fun x ↦ c₀ * g₀ x + c₁ * g₁ x
  let ψ : Ω → ℝ := fun x ↦ f x - w x
  have hw_int : Integrable w μ := (hg₀.const_mul c₀).add (hg₁.const_mul c₁)
  have hψ_int : Integrable ψ μ := hf.sub hw_int
  obtain ⟨h, hh⟩ := aestronglyMeasurable_sign_bounded hψ_int.aestronglyMeasurable
  have hΦ_eq : ∫ x, f x * (h : Ω → ℝ) x ∂μ =
      c₀ * ∫ x, g₀ x * (h : Ω → ℝ) x ∂μ + c₁ * ∫ x, g₁ x * (h : Ω → ℝ) x ∂μ := by
    simpa [weightedIntegralFunctional, smul_eq_mul] using LinearMap.congr_fun hcomb h
  have hψh : ∫ x, ψ x * (h : Ω → ℝ) x ∂μ = 0 := by
    have hsub : (fun x ↦ ψ x * (h : Ω → ℝ) x) =
        fun x ↦ f x * (h : Ω → ℝ) x - w x * (h : Ω → ℝ) x := by ext x; simp [ψ, sub_mul]
    have hadd : (fun x ↦ w x * (h : Ω → ℝ) x) =
        fun x ↦ c₀ * (g₀ x * (h : Ω → ℝ) x) + c₁ * (g₁ x * (h : Ω → ℝ) x) := by
      ext x; simp [w]; ring
    have hlin : ∫ x, w x * (h : Ω → ℝ) x ∂μ =
        c₀ * ∫ x, g₀ x * (h : Ω → ℝ) x ∂μ + c₁ * ∫ x, g₁ x * (h : Ω → ℝ) x ∂μ := by
      rw [hadd, integral_add ((integrable_mul_boundedMeasurable hg₀ h).const_mul c₀)
        ((integrable_mul_boundedMeasurable hg₁ h).const_mul c₁),
        integral_const_mul, integral_const_mul]
    rw [hsub, integral_sub (integrable_mul_boundedMeasurable hf h)
      (integrable_mul_boundedMeasurable hw_int h), hlin, hΦ_eq, sub_self]
  have hae_abs : (fun x ↦ ψ x * (h : Ω → ℝ) x) =ᵐ[μ] fun x ↦ |ψ x| := hh.mono fun x hx ↦ by
    dsimp only; simp only [Function.comp_apply] at hx; rw [hx, mul_comm, realSign_mul_self]
  have hae_zero : (fun x ↦ |ψ x|) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun x ↦ abs_nonneg (ψ x)) hψ_int.abs).mp
      (by rw [← integral_congr_ae hae_abs, hψh])
  exact hae_zero.mono fun x hx ↦ by
    simp only [Pi.zero_apply, abs_eq_zero, ψ, w, sub_eq_zero] at hx; exact hx

/-- General measure-theoretic Euler–Lagrange necessity theorem for minimizing an integral
functional `∫ x, L x (F x) ∂μ` over `μ`-a.e. strictly positive payoffs under relative
perturbations `|F' x - F x| ≤ ε₀ * F x` (`0 < ε₀ < 1`) and two linear equality constraints. -/
theorem exists_lagrangeMultipliers_of_isLocalMin_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {L L' : Ω → ℝ → ℝ} {g₀ g₁ F : Ω → ℝ}
    {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1)
    (hF_meas : Measurable F) (hF_pos : ∀ᵐ x ∂μ, 0 < F x)
    (hg₀F : Integrable (fun x ↦ g₀ x * F x) μ)
    (hg₁F : Integrable (fun x ↦ g₁ x * F x) μ)
    (hL_int : Integrable (fun x ↦ L x (F x)) μ)
    (hL_meas : ∀ y, AEStronglyMeasurable (fun x ↦ L x y) μ)
    (hmin : ∀ F' : Ω → ℝ, Measurable F' → (∀ᵐ x ∂μ, 0 < F' x) →
      (∀ᵐ x ∂μ, |F' x - F x| ≤ ε₀ * F x) → Integrable (fun x ↦ L x (F' x)) μ →
      ∫ x, g₀ x * F' x ∂μ = ∫ x, g₀ x * F x ∂μ →
      ∫ x, g₁ x * F' x ∂μ = ∫ x, g₁ x * F x ∂μ →
      ∫ x, L x (F x) ∂μ ≤ ∫ x, L x (F' x) ∂μ)
    (hderiv : ∀ᵐ x ∂μ,
      ∀ y ∈ Set.Icc ((1 - ε₀) * F x) ((1 + ε₀) * F x), HasDerivAt (L x) (L' x y) y)
    (hL'_meas : AEStronglyMeasurable (fun x ↦ L' x (F x)) μ)
    {bound : Ω → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ x ∂μ,
      ∀ y ∈ Set.Icc ((1 - ε₀) * F x) ((1 + ε₀) * F x), |L' x y * F x| ≤ bound x) :
    ∃ c₀ c₁ : ℝ, ∀ᵐ x ∂μ, L' x (F x) = c₀ * g₀ x + c₁ * g₁ x := by
  have hF_mem_Icc : ∀ᵐ x ∂μ, F x ∈ Set.Icc ((1 - ε₀) * F x) ((1 + ε₀) * F x) :=
    hF_pos.mono fun x hx ↦ ⟨by nlinarith, by nlinarith⟩
  have hL'F_meas : AEStronglyMeasurable (fun x ↦ L' x (F x) * F x) μ :=
    hL'_meas.fun_mul hF_meas.aestronglyMeasurable
  have hL'F_int : Integrable (fun x ↦ L' x (F x) * F x) μ :=
    Integrable.mono' hbound_int hL'F_meas
      ((hbound.and hF_mem_Icc).mono fun x ⟨hbx, hmem⟩ ↦ by
        rw [Real.norm_eq_abs]; exact hbx (F x) hmem)
  let ℓ₀ := weightedIntegralFunctional μ hg₀F
  let ℓ₁ := weightedIntegralFunctional μ hg₁F
  let Φ := weightedIntegralFunctional μ hL'F_int
  have hker : LinearMap.ker ℓ₀ ⊓ LinearMap.ker ℓ₁ ≤ LinearMap.ker Φ := by
    rintro h ⟨hh0, hh1⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hh0 hh1 ⊢
    obtain ⟨M, hM⟩ := h.2.2
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hM'_ge : ∀ x, |(h : Ω → ℝ) x| ≤ M' := fun x ↦ (hM x).trans (le_max_left M 1)
    let t₀ : ℝ := ε₀ / M'
    have ht₀_pos : 0 < t₀ := div_pos hε₀_pos hM'_pos
    have hth_le : ∀ x, ∀ t ∈ Metric.ball (0 : ℝ) t₀, |t * (h : Ω → ℝ) x| ≤ ε₀ := by
      intro x t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hM'_ge x) (abs_nonneg t)).trans
        ((mul_le_mul_of_nonneg_right ht.le hM'_pos.le).trans_eq
          (div_mul_cancel₀ _ hM'_pos.ne'))
    have hmem_ball : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) t₀,
        F x * (1 + t * (h : Ω → ℝ) x) ∈ Set.Icc ((1 - ε₀) * F x) ((1 + ε₀) * F x) :=
      hF_pos.mono fun x hx t ht ↦ by
        have habs := abs_le.mp (hth_le x t ht)
        exact ⟨by nlinarith [habs.1], by nlinarith [habs.2]⟩
    have hadm : ∀ t ∈ Metric.ball (0 : ℝ) t₀,
        Integrable (fun x ↦ L x (F x * (1 + t * (h : Ω → ℝ) x))) μ ∧
        ∫ x, L x (F x) ∂μ ≤ ∫ x, L x (F x * (1 + t * (h : Ω → ℝ) x)) ∂μ := by
      intro t ht
      let F_t : Ω → ℝ := fun x ↦ F x * (1 + t * (h : Ω → ℝ) x)
      have hFt_meas : Measurable F_t :=
        hF_meas.mul (measurable_const.add (measurable_const.mul h.2.1))
      have hFt_pos : ∀ᵐ x ∂μ, 0 < F_t x := hF_pos.mono fun x hx ↦ by
        have habs := abs_le.mp (hth_le x t ht)
        exact mul_pos hx (by linarith [habs.1])
      have hFt_eps : ∀ᵐ x ∂μ, |F_t x - F x| ≤ ε₀ * F x := hF_pos.mono fun x hx ↦ by
        have hdiff : F_t x - F x = t * (h : Ω → ℝ) x * F x := by dsimp only [F_t]; ring
        rw [hdiff, abs_mul, abs_of_pos hx]
        exact mul_le_mul_of_nonneg_right (hth_le x t ht) hx.le
      have hFt_aem : AEStronglyMeasurable (fun x ↦ L x (F_t x)) μ :=
        aestronglyMeasurable_caratheodory_comp hL_meas hFt_meas
          ((hderiv.and hmem_ball).mono fun x ⟨hdx, hmb⟩ ↦ (hdx (F_t x) (hmb t ht)).continuousAt)
      have hFt_int : Integrable (fun x ↦ L x (F_t x)) μ := by
        refine Integrable.mono' (hL_int.norm.add (hbound_int.mul_const ε₀)) hFt_aem ?_
        filter_upwards [hF_pos, hF_mem_Icc, hmem_ball, hderiv, hbound] with x hx hmemF hmb hdx hbx
        have hmvt : ‖L x (F_t x) - L x (F x)‖ ≤ (bound x / F x) * ‖F_t x - F x‖ := by
          refine Convex.norm_image_sub_le_of_norm_deriv_le
            (fun y hy ↦ (hdx y hy).differentiableAt)
            (fun y hy ↦ by
              rw [(hdx y hy).deriv, Real.norm_eq_abs, le_div_iff₀ hx, ← abs_of_pos hx, ← abs_mul]
              exact hbx y hy)
            (convex_Icc _ _) hmemF (hmb t ht)
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
        have hdiff_le : (bound x / F x) * |F_t x - F x| ≤ bound x * ε₀ := by
          have hb_nn : 0 ≤ bound x := (abs_nonneg _).trans (hbx (F x) hmemF)
          have hdiff_eq : |F_t x - F x| = |t * (h : Ω → ℝ) x| * F x := by
            have h1 : F_t x - F x = t * (h : Ω → ℝ) x * F x := by dsimp only [F_t]; ring
            rw [h1, abs_mul, abs_of_pos hx]
          have h_eq : (bound x / F x) * (|t * (h : Ω → ℝ) x| * F x) =
              bound x * |t * (h : Ω → ℝ) x| := by
            field_simp [hx.ne']
          rw [hdiff_eq, h_eq]
          exact mul_le_mul_of_nonneg_left (hth_le x t ht) hb_nn
        have htri : |L x (F_t x)| ≤ |L x (F x)| + bound x * ε₀ := by
          linarith [abs_sub_abs_le_abs_sub (L x (F_t x)) (L x (F x)), hmvt.trans hdiff_le]
        rw [Real.norm_eq_abs]
        exact htri.trans_eq (by simp [Real.norm_eq_abs])
      exact ⟨hFt_int, hmin F_t hFt_meas hFt_pos hFt_eps hFt_int
        (integral_mul_one_add_smul_eq_of_integral_mul_eq_zero hg₀F h hh0 t)
        (integral_mul_one_add_smul_eq_of_integral_mul_eq_zero hg₁F h hh1 t)⟩
    have hderiv0 : HasDerivAt (fun t : ℝ ↦ ∫ x, L x (F x * (1 + t * (h : Ω → ℝ) x)) ∂μ)
        (∫ x, (L' x (F x) * F x) * (h : Ω → ℝ) x ∂μ) 0 := by
      have h_aem : ∀ᶠ t in 𝓝 (0 : ℝ),
          AEStronglyMeasurable (fun x ↦ L x (F x * (1 + t * (h : Ω → ℝ) x))) μ :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds 0 ht₀_pos) fun t ht ↦ (hadm t ht).1.1
      have h_aem' : AEStronglyMeasurable
          (fun x ↦ (L' x (F x * (1 + (0 : ℝ) * (h : Ω → ℝ) x)) * F x) * (h : Ω → ℝ) x) μ := by
        simpa using hL'F_meas.fun_mul h.2.1.aestronglyMeasurable
      have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) t₀,
          ‖(L' x (F x * (1 + t * (h : Ω → ℝ) x)) * F x) * (h : Ω → ℝ) x‖ ≤ bound x * M' :=
        (hbound.and hmem_ball).mono fun x ⟨hbx, hmb⟩ t ht ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hbx _ (hmb t ht)) (hM'_ge x) (abs_nonneg _)
            ((abs_nonneg _).trans (hbx _ (hmb t ht)))
      have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) t₀,
          HasDerivAt (fun t : ℝ ↦ L x (F x * (1 + t * (h : Ω → ℝ) x)))
            ((L' x (F x * (1 + t * (h : Ω → ℝ) x)) * F x) * (h : Ω → ℝ) x) t :=
        (hderiv.and hmem_ball).mono fun x ⟨hdx, hmb⟩ t ht ↦ by
          have hinner : HasDerivAt (fun t : ℝ ↦ F x * (1 + t * (h : Ω → ℝ) x))
              (F x * (h : Ω → ℝ) x) t := by
            have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t * (h : Ω → ℝ) x) ((h : Ω → ℝ) x) t := by
              simpa using ((hasDerivAt_id t).mul_const ((h : Ω → ℝ) x)).const_add 1
            simpa using h1.const_mul (F x)
          have hcomp := HasDerivAt.comp (x := t) (hdx _ (hmb t ht)) hinner
          rwa [← mul_assoc] at hcomp
      simpa using (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds 0 ht₀_pos) h_aem (by simpa using hL_int) h_aem' h_bound
        (hbound_int.mul_const M') h_diff).2
    have hloc : IsLocalMin (fun t : ℝ ↦ ∫ x, L x (F x * (1 + t * (h : Ω → ℝ) x)) ∂μ) 0 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 ht₀_pos) fun t ht ↦ by
        simpa using (hadm t ht).2
    exact IsLocalMin.hasDerivAt_eq_zero hloc hderiv0
  obtain ⟨c₀, c₁, hcomb⟩ := exists_linear_comb_of_ker_inter_le_ker hker
  have hae := ae_eq_linearComb_of_weightedIntegral hL'F_int hg₀F hg₁F hcomb
  refine ⟨c₀, c₁, ?_⟩
  filter_upwards [hae, hF_pos] with x hx hx_pos
  refine mul_right_cancel₀ hx_pos.ne' ?_
  calc L' x (F x) * F x = c₀ * (g₀ x * F x) + c₁ * (g₁ x * F x) := hx
    _ = (c₀ * g₀ x + c₁ * g₁ x) * F x := by ring

/-- Measure-theoretic Euler–Lagrange necessity theorem for minimizing an integral functional
`∫ x, L x (F x) ∂μ` over `μ`-a.e. strictly positive payoffs under relative perturbations
`|F' x - F x| ≤ ε₀ * F x` (`0 < ε₀ < 1`) and a single linear equality constraint. -/
theorem exists_lagrangeMultiplier_of_isLocalMin_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {L L' : Ω → ℝ → ℝ} {g₀ F : Ω → ℝ}
    {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1)
    (hF_meas : Measurable F) (hF_pos : ∀ᵐ x ∂μ, 0 < F x)
    (hg₀F : Integrable (fun x ↦ g₀ x * F x) μ)
    (hL_int : Integrable (fun x ↦ L x (F x)) μ)
    (hL_meas : ∀ y, AEStronglyMeasurable (fun x ↦ L x y) μ)
    (hmin : ∀ F' : Ω → ℝ, Measurable F' → (∀ᵐ x ∂μ, 0 < F' x) →
      (∀ᵐ x ∂μ, |F' x - F x| ≤ ε₀ * F x) → Integrable (fun x ↦ L x (F' x)) μ →
      ∫ x, g₀ x * F' x ∂μ = ∫ x, g₀ x * F x ∂μ → ∫ x, L x (F x) ∂μ ≤ ∫ x, L x (F' x) ∂μ)
    (hderiv : ∀ᵐ x ∂μ,
      ∀ y ∈ Set.Icc ((1 - ε₀) * F x) ((1 + ε₀) * F x), HasDerivAt (L x) (L' x y) y)
    (hL'_meas : AEStronglyMeasurable (fun x ↦ L' x (F x)) μ)
    {bound : Ω → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ x ∂μ,
      ∀ y ∈ Set.Icc ((1 - ε₀) * F x) ((1 + ε₀) * F x), |L' x y * F x| ≤ bound x) :
    ∃ c₀ : ℝ, ∀ᵐ x ∂μ, L' x (F x) = c₀ * g₀ x := by
  obtain ⟨c₀, _, h⟩ := exists_lagrangeMultipliers_of_isLocalMin_integral μ
    (g₁ := fun _ ↦ 0) hε₀_pos hε₀_lt hF_meas hF_pos hg₀F
    (by simp) hL_int hL_meas
    (fun F' h1 h2 h3 h4 h5 _ ↦ hmin F' h1 h2 h3 h4 h5)
    hderiv hL'_meas hbound_int hbound
  exact ⟨c₀, by simpa using h⟩

/-- Measure-theoretic Euler–Lagrange necessity theorem for maximizing an integral functional
`∫ x, L x (F x) ∂μ` over `μ`-a.e. strictly positive payoffs under relative perturbations
`|F' x - F x| ≤ ε₀ * F x` (`0 < ε₀ < 1`) and two linear equality constraints. -/
theorem exists_lagrangeMultipliers_of_isLocalMax_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {L L' : Ω → ℝ → ℝ} {g₀ g₁ F : Ω → ℝ}
    {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1)
    (hF_meas : Measurable F) (hF_pos : ∀ᵐ x ∂μ, 0 < F x)
    (hg₀F : Integrable (fun x ↦ g₀ x * F x) μ)
    (hg₁F : Integrable (fun x ↦ g₁ x * F x) μ)
    (hL_int : Integrable (fun x ↦ L x (F x)) μ)
    (hL_meas : ∀ y, AEStronglyMeasurable (fun x ↦ L x y) μ)
    (hmax : ∀ F' : Ω → ℝ, Measurable F' → (∀ᵐ x ∂μ, 0 < F' x) →
      (∀ᵐ x ∂μ, |F' x - F x| ≤ ε₀ * F x) → Integrable (fun x ↦ L x (F' x)) μ →
      ∫ x, g₀ x * F' x ∂μ = ∫ x, g₀ x * F x ∂μ →
      ∫ x, g₁ x * F' x ∂μ = ∫ x, g₁ x * F x ∂μ →
      ∫ x, L x (F' x) ∂μ ≤ ∫ x, L x (F x) ∂μ)
    (hderiv : ∀ᵐ x ∂μ,
      ∀ y ∈ Set.Icc ((1 - ε₀) * F x) ((1 + ε₀) * F x), HasDerivAt (L x) (L' x y) y)
    (hL'_meas : AEStronglyMeasurable (fun x ↦ L' x (F x)) μ)
    {bound : Ω → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ x ∂μ,
      ∀ y ∈ Set.Icc ((1 - ε₀) * F x) ((1 + ε₀) * F x), |L' x y * F x| ≤ bound x) :
    ∃ c₀ c₁ : ℝ, ∀ᵐ x ∂μ, L' x (F x) = c₀ * g₀ x + c₁ * g₁ x := by
  have hmin : ∀ F' : Ω → ℝ, Measurable F' → (∀ᵐ x ∂μ, 0 < F' x) →
      (∀ᵐ x ∂μ, |F' x - F x| ≤ ε₀ * F x) → Integrable (fun x ↦ -L x (F' x)) μ →
      ∫ x, g₀ x * F' x ∂μ = ∫ x, g₀ x * F x ∂μ →
      ∫ x, g₁ x * F' x ∂μ = ∫ x, g₁ x * F x ∂μ →
      ∫ x, -L x (F x) ∂μ ≤ ∫ x, -L x (F' x) ∂μ := fun F' h1 h2 h3 h4 h5 h6 ↦ by
    rw [integral_neg, integral_neg, neg_le_neg_iff]
    exact hmax F' h1 h2 h3 (by simpa using h4.neg) h5 h6
  obtain ⟨μ₀, μ₁, h⟩ := exists_lagrangeMultipliers_of_isLocalMin_integral μ
    (L := fun x y ↦ -L x y) (L' := fun x y ↦ -L' x y)
    hε₀_pos hε₀_lt hF_meas hF_pos hg₀F hg₁F hL_int.neg (fun y ↦ (hL_meas y).neg) hmin
    (hderiv.mono fun x hx y hy ↦ (hx y hy).neg) hL'_meas.neg hbound_int
    (hbound.mono fun x hx y hy ↦ by simpa [neg_mul, abs_neg] using hx y hy)
  exact ⟨-μ₀, -μ₁, h.mono fun x hx ↦ by linarith⟩

/-- Measure-theoretic Euler–Lagrange necessity theorem for maximizing an integral functional
`∫ x, L x (F x) ∂μ` over `μ`-a.e. strictly positive payoffs under relative perturbations
`|F' x - F x| ≤ ε₀ * F x` (`0 < ε₀ < 1`) and a single linear equality constraint. -/
theorem exists_lagrangeMultiplier_of_isLocalMax_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {L L' : Ω → ℝ → ℝ} {g₀ F : Ω → ℝ}
    {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1)
    (hF_meas : Measurable F) (hF_pos : ∀ᵐ x ∂μ, 0 < F x)
    (hg₀F : Integrable (fun x ↦ g₀ x * F x) μ)
    (hL_int : Integrable (fun x ↦ L x (F x)) μ)
    (hL_meas : ∀ y, AEStronglyMeasurable (fun x ↦ L x y) μ)
    (hmax : ∀ F' : Ω → ℝ, Measurable F' → (∀ᵐ x ∂μ, 0 < F' x) →
      (∀ᵐ x ∂μ, |F' x - F x| ≤ ε₀ * F x) → Integrable (fun x ↦ L x (F' x)) μ →
      ∫ x, g₀ x * F' x ∂μ = ∫ x, g₀ x * F x ∂μ → ∫ x, L x (F' x) ∂μ ≤ ∫ x, L x (F x) ∂μ)
    (hderiv : ∀ᵐ x ∂μ,
      ∀ y ∈ Set.Icc ((1 - ε₀) * F x) ((1 + ε₀) * F x), HasDerivAt (L x) (L' x y) y)
    (hL'_meas : AEStronglyMeasurable (fun x ↦ L' x (F x)) μ)
    {bound : Ω → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ x ∂μ,
      ∀ y ∈ Set.Icc ((1 - ε₀) * F x) ((1 + ε₀) * F x), |L' x y * F x| ≤ bound x) :
    ∃ c₀ : ℝ, ∀ᵐ x ∂μ, L' x (F x) = c₀ * g₀ x := by
  obtain ⟨c₀, _, h⟩ := exists_lagrangeMultipliers_of_isLocalMax_integral μ
    (g₁ := fun _ ↦ 0) hε₀_pos hε₀_lt hF_meas hF_pos hg₀F
    (by simp) hL_int hL_meas
    (fun F' h1 h2 h3 h4 h5 _ ↦ hmax F' h1 h2 h3 h4 h5)
    hderiv hL'_meas hbound_int hbound
  exact ⟨c₀, by simpa using h⟩

private lemma integral_mul_add_smul_eq_of_integral_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g F : Ω → ℝ} (hg : Integrable g μ) (hgF : Integrable (fun x ↦ g x * F x) μ)
    (h : BoundedMeasurable Ω) (hgh0 : ∫ x, g x * (h : Ω → ℝ) x ∂μ = 0) (t : ℝ) :
    ∫ x, g x * (F x + t * (h : Ω → ℝ) x) ∂μ = ∫ x, g x * F x ∂μ := by
  have hint_th : Integrable (fun x ↦ t * (g x * (h : Ω → ℝ) x)) μ :=
    (integrable_mul_boundedMeasurable hg h).const_mul t
  have hrew : (fun x ↦ g x * (F x + t * (h : Ω → ℝ) x)) =
      fun x ↦ g x * F x + t * (g x * (h : Ω → ℝ) x) := by ext x; ring
  rw [hrew, integral_add hgF hint_th, integral_const_mul, hgh0, mul_zero, add_zero]

/-- Measure-theoretic Euler–Lagrange necessity theorem for minimizing an integral functional
`∫ x, L x (F x) ∂μ` over real-valued measurable functions under additive perturbations
`|F' x - F x| ≤ ε₀` (`0 < ε₀`) and two linear equality constraints. -/
theorem exists_lagrangeMultipliers_of_isLocalMin_integral_real
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {L L' : Ω → ℝ → ℝ} {g₀ g₁ F : Ω → ℝ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hF_meas : Measurable F)
    (hg₀ : Integrable g₀ μ) (hg₁ : Integrable g₁ μ)
    (hg₀F : Integrable (fun x ↦ g₀ x * F x) μ)
    (hg₁F : Integrable (fun x ↦ g₁ x * F x) μ)
    (hL_int : Integrable (fun x ↦ L x (F x)) μ)
    (hL_meas : ∀ y, AEStronglyMeasurable (fun x ↦ L x y) μ)
    (hmin : ∀ F' : Ω → ℝ, Measurable F' → (∀ᵐ x ∂μ, |F' x - F x| ≤ ε₀) →
      Integrable (fun x ↦ L x (F' x)) μ →
      ∫ x, g₀ x * F' x ∂μ = ∫ x, g₀ x * F x ∂μ →
      ∫ x, g₁ x * F' x ∂μ = ∫ x, g₁ x * F x ∂μ →
      ∫ x, L x (F x) ∂μ ≤ ∫ x, L x (F' x) ∂μ)
    (hderiv : ∀ᵐ x ∂μ, ∀ y ∈ Set.Icc (F x - ε₀) (F x + ε₀), HasDerivAt (L x) (L' x y) y)
    (hL'_meas : AEStronglyMeasurable (fun x ↦ L' x (F x)) μ)
    {bound : Ω → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ x ∂μ, ∀ y ∈ Set.Icc (F x - ε₀) (F x + ε₀), |L' x y| ≤ bound x) :
    ∃ c₀ c₁ : ℝ, ∀ᵐ x ∂μ, L' x (F x) = c₀ * g₀ x + c₁ * g₁ x := by
  have hF_mem_Icc : ∀ x, F x ∈ Set.Icc (F x - ε₀) (F x + ε₀) := fun _ ↦ ⟨by linarith, by linarith⟩
  have hL'_int : Integrable (fun x ↦ L' x (F x)) μ :=
    Integrable.mono' hbound_int hL'_meas
      (hbound.mono fun x hbx ↦ by rw [Real.norm_eq_abs]; exact hbx (F x) (hF_mem_Icc x))
  let ℓ₀ := weightedIntegralFunctional μ hg₀
  let ℓ₁ := weightedIntegralFunctional μ hg₁
  let Φ := weightedIntegralFunctional μ hL'_int
  have hker : LinearMap.ker ℓ₀ ⊓ LinearMap.ker ℓ₁ ≤ LinearMap.ker Φ := by
    rintro h ⟨hh0, hh1⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hh0 hh1 ⊢
    obtain ⟨M, hM⟩ := h.2.2
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hM'_ge : ∀ x, |(h : Ω → ℝ) x| ≤ M' := fun x ↦ (hM x).trans (le_max_left M 1)
    let t₀ : ℝ := ε₀ / M'
    have ht₀_pos : 0 < t₀ := div_pos hε₀ hM'_pos
    have hth_le : ∀ x, ∀ t ∈ Metric.ball (0 : ℝ) t₀, |t * (h : Ω → ℝ) x| ≤ ε₀ := by
      intro x t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hM'_ge x) (abs_nonneg t)).trans
        ((mul_le_mul_of_nonneg_right ht.le hM'_pos.le).trans_eq (div_mul_cancel₀ _ hM'_pos.ne'))
    have hmem_ball : ∀ x, ∀ t ∈ Metric.ball (0 : ℝ) t₀,
        F x + t * (h : Ω → ℝ) x ∈ Set.Icc (F x - ε₀) (F x + ε₀) := fun x t ht ↦ by
      have habs := abs_le.mp (hth_le x t ht)
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    have hadm : ∀ t ∈ Metric.ball (0 : ℝ) t₀,
        Integrable (fun x ↦ L x (F x + t * (h : Ω → ℝ) x)) μ ∧
        ∫ x, L x (F x) ∂μ ≤ ∫ x, L x (F x + t * (h : Ω → ℝ) x) ∂μ := by
      intro t ht
      let F_t : Ω → ℝ := fun x ↦ F x + t * (h : Ω → ℝ) x
      have hFt_meas : Measurable F_t := hF_meas.add (measurable_const.mul h.2.1)
      have hFt_eps : ∀ᵐ x ∂μ, |F_t x - F x| ≤ ε₀ := ae_of_all μ fun x ↦ by
        simpa [F_t] using hth_le x t ht
      have hFt_aem : AEStronglyMeasurable (fun x ↦ L x (F_t x)) μ :=
        aestronglyMeasurable_caratheodory_comp hL_meas hFt_meas
          (hderiv.mono fun x hdx ↦ (hdx (F_t x) (hmem_ball x t ht)).continuousAt)
      have hFt_int : Integrable (fun x ↦ L x (F_t x)) μ := by
        refine Integrable.mono' (hL_int.norm.add (hbound_int.mul_const ε₀)) hFt_aem ?_
        filter_upwards [hderiv, hbound] with x hdx hbx
        have hmvt : ‖L x (F_t x) - L x (F x)‖ ≤ bound x * ‖F_t x - F x‖ :=
          Convex.norm_image_sub_le_of_norm_deriv_le (fun y hy ↦ (hdx y hy).differentiableAt)
            (fun y hy ↦ by rw [(hdx y hy).deriv, Real.norm_eq_abs]; exact hbx y hy)
            (convex_Icc _ _) (hF_mem_Icc x) (hmem_ball x t ht)
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
        have hb_nn : 0 ≤ bound x := (abs_nonneg _).trans (hbx (F x) (hF_mem_Icc x))
        have hdiff_le : bound x * |F_t x - F x| ≤ bound x * ε₀ :=
          mul_le_mul_of_nonneg_left (by simpa [F_t] using hth_le x t ht) hb_nn
        have htri : |L x (F_t x)| ≤ |L x (F x)| + bound x * ε₀ := by
          linarith [abs_sub_abs_le_abs_sub (L x (F_t x)) (L x (F x)), hmvt.trans hdiff_le]
        rw [Real.norm_eq_abs]; exact htri.trans_eq (by simp [Real.norm_eq_abs])
      exact ⟨hFt_int, hmin F_t hFt_meas hFt_eps hFt_int
        (integral_mul_add_smul_eq_of_integral_mul_eq_zero hg₀ hg₀F h hh0 t)
        (integral_mul_add_smul_eq_of_integral_mul_eq_zero hg₁ hg₁F h hh1 t)⟩
    have hderiv0 : HasDerivAt (fun t : ℝ ↦ ∫ x, L x (F x + t * (h : Ω → ℝ) x) ∂μ)
        (∫ x, L' x (F x) * (h : Ω → ℝ) x ∂μ) 0 := by
      have h_aem : ∀ᶠ t in 𝓝 (0 : ℝ),
          AEStronglyMeasurable (fun x ↦ L x (F x + t * (h : Ω → ℝ) x)) μ :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds 0 ht₀_pos) fun t ht ↦ (hadm t ht).1.1
      have h_aem' : AEStronglyMeasurable
          (fun x ↦ L' x (F x + (0 : ℝ) * (h : Ω → ℝ) x) * (h : Ω → ℝ) x) μ := by
        simpa using hL'_meas.fun_mul h.2.1.aestronglyMeasurable
      have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) t₀,
          ‖L' x (F x + t * (h : Ω → ℝ) x) * (h : Ω → ℝ) x‖ ≤ bound x * M' :=
        hbound.mono fun x hbx t ht ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hbx _ (hmem_ball x t ht)) (hM'_ge x) (abs_nonneg _)
            ((abs_nonneg _).trans (hbx _ (hmem_ball x t ht)))
      have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) t₀,
          HasDerivAt (fun t : ℝ ↦ L x (F x + t * (h : Ω → ℝ) x))
            (L' x (F x + t * (h : Ω → ℝ) x) * (h : Ω → ℝ) x) t :=
        hderiv.mono fun x hdx t ht ↦
          HasDerivAt.comp (x := t) (hdx _ (hmem_ball x t ht))
            (by simpa using ((hasDerivAt_id t).mul_const ((h : Ω → ℝ) x)).const_add (F x))
      simpa using (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds 0 ht₀_pos) h_aem (by simpa using hL_int) h_aem' h_bound
        (hbound_int.mul_const M') h_diff).2
    have hloc : IsLocalMin (fun t : ℝ ↦ ∫ x, L x (F x + t * (h : Ω → ℝ) x) ∂μ) 0 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 ht₀_pos) fun t ht ↦ by
        simpa using (hadm t ht).2
    exact IsLocalMin.hasDerivAt_eq_zero hloc hderiv0
  obtain ⟨c₀, c₁, hcomb⟩ := exists_linear_comb_of_ker_inter_le_ker hker
  exact ⟨c₀, c₁, ae_eq_linearComb_of_weightedIntegral hL'_int hg₀ hg₁ hcomb⟩

/-! ### Global optimality and uniqueness for convex/concave integral functionals -/

private lemma convexOn_tangent_le {f : ℝ → ℝ} {D : Set ℝ} (hf : ConvexOn ℝ D f)
    {u v f' : ℝ} (hu : u ∈ D) (hv : v ∈ D) (hd : HasDerivAt f f' u) :
    f u + f' * (v - u) ≤ f v := by
  rcases eq_or_ne v u with rfl | huv
  · simp
  · have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (u + t * (v - u)) - f u))
        (𝓝[>] (0 : ℝ)) (𝓝 (f' * (v - u))) := by
      have hlin : HasDerivAt (fun t : ℝ ↦ u + t * (v - u)) (v - u) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v - u)).const_add u
      have hd0 : HasDerivAt f f' (u + (0 : ℝ) * (v - u)) := by simpa using hd
      simpa using (HasDerivAt.comp (x := 0) hd0 hlin).tendsto_slope_zero_right
    have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (f (u + t * (v - u)) - f u) ≤ f v - f u := by
      refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
      have hconv := hf.2 hu hv (sub_pos.mpr ht.2).le ht.1.le (sub_add_cancel 1 t)
      have hcomb : (1 - t) • u + t • v = u + t * (v - u) := by simp only [smul_eq_mul]; ring
      have hrhs : (1 - t) • f u + t • f v = f u + t * (f v - f u) := by
        simp only [smul_eq_mul]; ring
      rw [hcomb, hrhs] at hconv
      calc t⁻¹ * (f (u + t * (v - u)) - f u) ≤ t⁻¹ * (t * (f v - f u)) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht.1.le)
        _ = f v - f u := by rw [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul]
    linarith [le_of_tendsto hslope hle]

private lemma strictConvexOn_tangent_lt {f : ℝ → ℝ} {D : Set ℝ} (hf : StrictConvexOn ℝ D f)
    {u v f' : ℝ} (hu : u ∈ D) (hv : v ∈ D) (hd : HasDerivAt f f' u) (huv : u ≠ v) :
    f u + f' * (v - u) < f v := by
  let w : ℝ := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  have hwD : w ∈ D := hf.1 hu hv (by norm_num) (by norm_num) (by norm_num)
  have hlt : f w < (1 / 2 : ℝ) • f u + (1 / 2 : ℝ) • f v :=
    hf.2 hu hv huv (by norm_num) (by norm_num) (by norm_num)
  have htan : f u + f' * (w - u) ≤ f w := convexOn_tangent_le hf.convexOn hu hwD hd
  have hwu : w - u = (1 / 2 : ℝ) * (v - u) := by simp only [w, smul_eq_mul]; ring
  rw [hwu] at htan; simp only [smul_eq_mul] at hlt; linarith

private lemma lagrange_correction_integrable_and_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g₀ g₁ F F' : Ω → ℝ} {c₀ c₁ : ℝ}
    (hg₀_eq : ∫ x, g₀ x * F' x ∂μ = ∫ x, g₀ x * F x ∂μ)
    (hg₁_eq : ∫ x, g₁ x * F' x ∂μ = ∫ x, g₁ x * F x ∂μ)
    (hg₀F_int : Integrable (fun x ↦ g₀ x * F x) μ) (hg₀F'_int : Integrable (fun x ↦ g₀ x * F' x) μ)
    (hg₁F_int : Integrable (fun x ↦ g₁ x * F x) μ)
    (hg₁F'_int : Integrable (fun x ↦ g₁ x * F' x) μ) :
    Integrable (fun x ↦ (c₀ * g₀ x + c₁ * g₁ x) * (F' x - F x)) μ ∧
    ∫ x, (c₀ * g₀ x + c₁ * g₁ x) * (F' x - F x) ∂μ = 0 := by
  have hi₀ : Integrable (fun x ↦ c₀ * (g₀ x * F' x - g₀ x * F x)) μ :=
    (hg₀F'_int.sub hg₀F_int).const_mul c₀
  have hi₁ : Integrable (fun x ↦ c₁ * (g₁ x * F' x - g₁ x * F x)) μ :=
    (hg₁F'_int.sub hg₁F_int).const_mul c₁
  have hrew : (fun x ↦ (c₀ * g₀ x + c₁ * g₁ x) * (F' x - F x)) =
      fun x ↦ c₀ * (g₀ x * F' x - g₀ x * F x) + c₁ * (g₁ x * F' x - g₁ x * F x) := by
    ext x; ring
  refine ⟨hrew ▸ hi₀.add hi₁, ?_⟩
  rw [hrew, integral_add hi₀ hi₁, integral_const_mul, integral_const_mul,
    integral_sub hg₀F'_int hg₀F_int, integral_sub hg₁F'_int hg₁F_int,
    hg₀_eq, hg₁_eq, sub_self, sub_self, mul_zero, mul_zero, add_zero]

/-- Global optimality of an Euler–Lagrange critical point for a convex integral functional
subject to two linear constraints. -/
theorem isMin_integral_of_eulerLagrange {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L L' : Ω → ℝ → ℝ} {g₀ g₁ : Ω → ℝ} {D : Set ℝ} {F F' : Ω → ℝ} {c₀ c₁ : ℝ}
    (hconv : ∀ᵐ x ∂μ, ConvexOn ℝ D (L x)) (hF_mem : ∀ᵐ x ∂μ, F x ∈ D)
    (hF'_mem : ∀ᵐ x ∂μ, F' x ∈ D) (hderiv : ∀ᵐ x ∂μ, HasDerivAt (L x) (L' x (F x)) (F x))
    (hEL : ∀ᵐ x ∂μ, L' x (F x) = c₀ * g₀ x + c₁ * g₁ x)
    (hg₀_eq : ∫ x, g₀ x * F' x ∂μ = ∫ x, g₀ x * F x ∂μ)
    (hg₁_eq : ∫ x, g₁ x * F' x ∂μ = ∫ x, g₁ x * F x ∂μ)
    (hLF_int : Integrable (fun x ↦ L x (F x)) μ) (hLF'_int : Integrable (fun x ↦ L x (F' x)) μ)
    (hg₀F_int : Integrable (fun x ↦ g₀ x * F x) μ) (hg₀F'_int : Integrable (fun x ↦ g₀ x * F' x) μ)
    (hg₁F_int : Integrable (fun x ↦ g₁ x * F x) μ)
    (hg₁F'_int : Integrable (fun x ↦ g₁ x * F' x) μ) :
    ∫ x, L x (F x) ∂μ ≤ ∫ x, L x (F' x) ∂μ := by
  obtain ⟨hΔ_int, hΔ_zero⟩ := lagrange_correction_integrable_and_zero
    hg₀_eq hg₁_eq hg₀F_int hg₀F'_int hg₁F_int hg₁F'_int
  let rhs : Ω → ℝ := fun x ↦ L x (F x) + (c₀ * g₀ x + c₁ * g₁ x) * (F' x - F x)
  have hrhs_int : Integrable rhs μ := hLF_int.add hΔ_int
  have hle_ae : rhs ≤ᵐ[μ] fun x ↦ L x (F' x) := by
    filter_upwards [hconv, hF_mem, hF'_mem, hderiv, hEL] with x hcx hxF hxF' hdx hxEL
    dsimp only [rhs]; rw [← hxEL]; exact convexOn_tangent_le hcx hxF hxF' hdx
  have hmono := integral_mono_ae hrhs_int hLF'_int hle_ae
  dsimp only [rhs] at hmono
  rwa [integral_add hLF_int hΔ_int, hΔ_zero, add_zero] at hmono

/-- `μ`-a.e. uniqueness of minimizers for a strictly convex integral functional subject to two
linear constraints. -/
theorem eq_ae_of_isMin_strictConvex_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L L' : Ω → ℝ → ℝ} {g₀ g₁ : Ω → ℝ} {D : Set ℝ} {F F' : Ω → ℝ} {c₀ c₁ : ℝ}
    (hsconv : ∀ᵐ x ∂μ, StrictConvexOn ℝ D (L x)) (hF_mem : ∀ᵐ x ∂μ, F x ∈ D)
    (hF'_mem : ∀ᵐ x ∂μ, F' x ∈ D) (hderiv : ∀ᵐ x ∂μ, HasDerivAt (L x) (L' x (F x)) (F x))
    (hEL : ∀ᵐ x ∂μ, L' x (F x) = c₀ * g₀ x + c₁ * g₁ x)
    (hg₀_eq : ∫ x, g₀ x * F' x ∂μ = ∫ x, g₀ x * F x ∂μ)
    (hg₁_eq : ∫ x, g₁ x * F' x ∂μ = ∫ x, g₁ x * F x ∂μ)
    (hLF_int : Integrable (fun x ↦ L x (F x)) μ) (hLF'_int : Integrable (fun x ↦ L x (F' x)) μ)
    (hg₀F_int : Integrable (fun x ↦ g₀ x * F x) μ) (hg₀F'_int : Integrable (fun x ↦ g₀ x * F' x) μ)
    (hg₁F_int : Integrable (fun x ↦ g₁ x * F x) μ)
    (hg₁F'_int : Integrable (fun x ↦ g₁ x * F' x) μ)
    (hle : ∫ x, L x (F' x) ∂μ ≤ ∫ x, L x (F x) ∂μ) :
    F' =ᵐ[μ] F := by
  obtain ⟨hΔ_int, hΔ_zero⟩ := lagrange_correction_integrable_and_zero
    hg₀_eq hg₁_eq hg₀F_int hg₀F'_int hg₁F_int hg₁F'_int
  let rhs : Ω → ℝ := fun x ↦ L x (F x) + (c₀ * g₀ x + c₁ * g₁ x) * (F' x - F x)
  let gap : Ω → ℝ := fun x ↦ L x (F' x) - rhs x
  have hrhs_int : Integrable rhs μ := hLF_int.add hΔ_int
  have hgap_int : Integrable gap μ := hLF'_int.sub hrhs_int
  have hgap_nn : ∀ᵐ x ∂μ, 0 ≤ gap x := by
    filter_upwards [hsconv, hF_mem, hF'_mem, hderiv, hEL] with x hcx hxF hxF' hdx hxEL
    simp only [gap, rhs, ← hxEL]; linarith [convexOn_tangent_le hcx.convexOn hxF hxF' hdx]
  have hgap_int_le : ∫ x, gap x ∂μ ≤ 0 := by
    dsimp only [gap]; rw [integral_sub hLF'_int hrhs_int]
    dsimp only [rhs]; rw [integral_add hLF_int hΔ_int, hΔ_zero, add_zero]; linarith
  have hgap_ae : gap =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hgap_nn hgap_int).mp
      (le_antisymm hgap_int_le (integral_nonneg_of_ae hgap_nn))
  filter_upwards [hsconv, hF_mem, hF'_mem, hderiv, hEL, hgap_ae] with x hcx hxF hxF' hdx hxEL hxg
  by_contra hne
  have hlt := strictConvexOn_tangent_lt hcx hxF hxF' hdx (Ne.symm hne)
  simp only [gap, rhs, Pi.zero_apply, ← hxEL] at hxg; linarith

/-- Global optimality of an Euler–Lagrange critical point for a concave integral functional
subject to two linear constraints. -/
theorem isMax_integral_of_eulerLagrange {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L L' : Ω → ℝ → ℝ} {g₀ g₁ : Ω → ℝ} {D : Set ℝ} {F F' : Ω → ℝ} {c₀ c₁ : ℝ}
    (hconc : ∀ᵐ x ∂μ, ConcaveOn ℝ D (L x)) (hF_mem : ∀ᵐ x ∂μ, F x ∈ D)
    (hF'_mem : ∀ᵐ x ∂μ, F' x ∈ D) (hderiv : ∀ᵐ x ∂μ, HasDerivAt (L x) (L' x (F x)) (F x))
    (hEL : ∀ᵐ x ∂μ, L' x (F x) = c₀ * g₀ x + c₁ * g₁ x)
    (hg₀_eq : ∫ x, g₀ x * F' x ∂μ = ∫ x, g₀ x * F x ∂μ)
    (hg₁_eq : ∫ x, g₁ x * F' x ∂μ = ∫ x, g₁ x * F x ∂μ)
    (hLF_int : Integrable (fun x ↦ L x (F x)) μ) (hLF'_int : Integrable (fun x ↦ L x (F' x)) μ)
    (hg₀F_int : Integrable (fun x ↦ g₀ x * F x) μ) (hg₀F'_int : Integrable (fun x ↦ g₀ x * F' x) μ)
    (hg₁F_int : Integrable (fun x ↦ g₁ x * F x) μ)
    (hg₁F'_int : Integrable (fun x ↦ g₁ x * F' x) μ) :
    ∫ x, L x (F' x) ∂μ ≤ ∫ x, L x (F x) ∂μ := by
  have hmin := isMin_integral_of_eulerLagrange (L := fun x y ↦ -L x y)
    (L' := fun x y ↦ -L' x y) (c₀ := -c₀) (c₁ := -c₁) (hconc.mono fun x hx ↦ hx.neg)
    hF_mem hF'_mem (hderiv.mono fun x hx ↦ hx.neg) (hEL.mono fun x hx ↦ by rw [hx]; ring)
    hg₀_eq hg₁_eq hLF_int.neg hLF'_int.neg hg₀F_int hg₀F'_int hg₁F_int hg₁F'_int
  rwa [integral_neg, integral_neg, neg_le_neg_iff] at hmin

/-- `μ`-a.e. uniqueness of maximizers for a strictly concave integral functional subject to two
linear constraints. -/
theorem eq_ae_of_isMax_strictConcave_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L L' : Ω → ℝ → ℝ} {g₀ g₁ : Ω → ℝ} {D : Set ℝ} {F F' : Ω → ℝ} {c₀ c₁ : ℝ}
    (hsconc : ∀ᵐ x ∂μ, StrictConcaveOn ℝ D (L x)) (hF_mem : ∀ᵐ x ∂μ, F x ∈ D)
    (hF'_mem : ∀ᵐ x ∂μ, F' x ∈ D) (hderiv : ∀ᵐ x ∂μ, HasDerivAt (L x) (L' x (F x)) (F x))
    (hEL : ∀ᵐ x ∂μ, L' x (F x) = c₀ * g₀ x + c₁ * g₁ x)
    (hg₀_eq : ∫ x, g₀ x * F' x ∂μ = ∫ x, g₀ x * F x ∂μ)
    (hg₁_eq : ∫ x, g₁ x * F' x ∂μ = ∫ x, g₁ x * F x ∂μ)
    (hLF_int : Integrable (fun x ↦ L x (F x)) μ) (hLF'_int : Integrable (fun x ↦ L x (F' x)) μ)
    (hg₀F_int : Integrable (fun x ↦ g₀ x * F x) μ) (hg₀F'_int : Integrable (fun x ↦ g₀ x * F' x) μ)
    (hg₁F_int : Integrable (fun x ↦ g₁ x * F x) μ)
    (hg₁F'_int : Integrable (fun x ↦ g₁ x * F' x) μ)
    (hle : ∫ x, L x (F x) ∂μ ≤ ∫ x, L x (F' x) ∂μ) :
    F' =ᵐ[μ] F := by
  have hle' : ∫ x, -L x (F' x) ∂μ ≤ ∫ x, -L x (F x) ∂μ := by
    rw [integral_neg, integral_neg, neg_le_neg_iff]; exact hle
  exact eq_ae_of_isMin_strictConvex_integral (L := fun x y ↦ -L x y)
    (L' := fun x y ↦ -L' x y) (c₀ := -c₀) (c₁ := -c₁) (hsconc.mono fun x hx ↦ hx.neg)
    hF_mem hF'_mem (hderiv.mono fun x hx ↦ hx.neg) (hEL.mono fun x hx ↦ by rw [hx]; ring)
    hg₀_eq hg₁_eq hLF_int.neg hLF'_int.neg hg₀F_int hg₀F'_int hg₁F_int hg₁F'_int hle'

end Papers.arxiv_2206_08753

end
