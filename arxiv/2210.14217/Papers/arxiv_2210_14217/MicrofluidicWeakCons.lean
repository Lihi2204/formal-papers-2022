module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobo Ayensa-Jiménez, Mohamed H. Doweidar,
   Manuel Doblaré, Eamonn A. Gaffney, "Cell dynamics in microfluidic devices under heterogeneous
   chemotaxis and growth conditions: a mathematical study", arXiv:2210.14217 (v1),
   https://arxiv.org/abs/2210.14217v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Monotone.Defs
public import Papers.arxiv_2210_14217.Characteristics
public import Papers.arxiv_2210_14217.FastTransient
public import Papers.arxiv_2210_14217.Model
public import Papers.arxiv_2210_14217.OuterVerification

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weak Consumption Limit and Nutrient Uptake Kinetics (Section 3.1.1–3.1.2)

Formalization in Lean with standard Lean axioms of Section 3.1.1 (`twcl`) and the consumption
kinetics and fast-transient PDE bridges of Section 3.1.2 (`ccoc`) of Ayensa-Jiménez, Doweidar,
Doblaré, and Gaffney (`arXiv:2210.14217v1`):
1. **Weak consumption limit** (`twcl`, Section 3.1.1): characteristic maps `weakConsF`,
   `weakConsG`, `weakConsFront`, growth kernel `weakConsK` via `outerLinearSol`, explicit profile
   `weakConsProfile` derived from `charDensitySol`, exact linear-growth integral without assuming
   `ψ₂ ≠ 0`, `O(u₀²)` asymptotic profile, and right-increasing monotonicity.
2. **Consumption kinetics** (`ccoc`, Section 3.1.2): `michaelisMenten` and `hillLangmuir`
   monotone/range/limit/asymptotic properties, plus PDE bridges from
   `IsDimensionlessMicrofluidicSol` to `IsTransientChemoPDESol` for `(μ, ζ) = (1, 0)` and `(1, 1)`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2210_14217

private lemma projIcc_val_eq {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Icc a b) :
    (projIcc a b hab x : ℝ) = x :=
  congrArg Subtype.val (projIcc_of_mem hab hx)

private lemma continuousOn_primitive_uIcc {f : ℝ → ℝ} {t : ℝ}
    (hf : ContinuousOn f (uIcc (0 : ℝ) t)) :
    ContinuousOn (fun η ↦ ∫ ξ in (0 : ℝ)..η, f ξ) (uIcc (0 : ℝ) t) := by
  let f' : ℝ → ℝ := fun ξ ↦ f (projIcc (min 0 t) (max 0 t) min_le_max ξ)
  have hf' : Continuous f' :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  have hc : ContinuousOn (fun η ↦ ∫ ξ in (0 : ℝ)..η, f' ξ) (uIcc (0 : ℝ) t) :=
    (intervalIntegral.continuous_primitive (fun u v ↦ hf'.intervalIntegrable u v) 0).continuousOn
  refine hc.congr fun η hη ↦ intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  dsimp only [f']
  rw [projIcc_val_eq min_le_max
    ((convex_uIcc (0 : ℝ) t).ordConnected.uIcc_subset left_mem_uIcc hη hξ)]

private lemma small_u0_approx_bound {u₀ E J : ℝ} (hsmall : |u₀ * J| ≤ 1 / 2) :
    |u₀ * E / (1 + u₀ * J) - u₀ * E| ≤ 2 * |E * J| * u₀ ^ 2 := by
  have hden : 0 < 1 + u₀ * J := by linarith [(abs_le.mp hsmall).1]
  have hdiff : u₀ * E / (1 + u₀ * J) - u₀ * E = -(E * J * u₀ ^ 2) / (1 + u₀ * J) := by
    field_simp [hden.ne']; ring
  rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_pos hden, abs_pow, sq_abs]
  calc |E * J| * u₀ ^ 2 / (1 + u₀ * J) ≤ |E * J| * u₀ ^ 2 / (1 / 2) := by
        gcongr; linarith [(abs_le.mp hsmall).1]
    _ = 2 * |E * J| * u₀ ^ 2 := by ring

private lemma small_u0_approx_isBigO (E J : ℝ) :
    (fun u₀ : ℝ ↦ u₀ * E / (1 + u₀ * J) - u₀ * E) =O[𝓝 (0 : ℝ)] (fun u₀ ↦ u₀ ^ 2) ∧
    (fun u₀ : ℝ ↦ u₀ * E / (1 + u₀ * J) - u₀ * E) =O[𝓝[>] (0 : ℝ)] (fun u₀ ↦ u₀ ^ 2) := by
  have hbound : ∀ᶠ u₀ in 𝓝 (0 : ℝ), ‖u₀ * E / (1 + u₀ * J) - u₀ * E‖ ≤
      (2 * |E * J|) * ‖u₀ ^ 2‖ := by
    have hlim : Tendsto (fun u₀ : ℝ ↦ |u₀ * J|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul
        (tendsto_const_nhds (x := J))).abs
    filter_upwards [hlim (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with u₀ hu₀
    simpa [Real.norm_eq_abs, abs_pow] using small_u0_approx_bound hu₀
  have hO := Asymptotics.IsBigO.of_bound (2 * |E * J|) hbound
  exact ⟨hO, hO.mono nhdsWithin_le_nhds⟩

/-! ### 1. Weak consumption limit (Section 3.1.1, `twcl`) -/

section WeakConsumption

/-- Characteristic map `F(t; s)` (`eq:ex1_1`) for the weak consumption limit. -/
noncomputable def weakConsF (k : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  s + k * ∫ η in (0 : ℝ)..t, (ψ₂ η - ψ₁ η)
theorem weakConsF_def (k : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    weakConsF k ψ₁ ψ₂ = fun t s ↦ s + k * ∫ η in (0 : ℝ)..t, (ψ₂ η - ψ₁ η) := by rfl
@[simp, grind =] theorem weakConsF_apply (k : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t s : ℝ) :
    weakConsF k ψ₁ ψ₂ t s = s + k * ∫ η in (0 : ℝ)..t, (ψ₂ η - ψ₁ η) := by rfl

/-- Spatial inverse `G(t; x)` (`eq:ex1_2`) for the weak consumption limit. -/
noncomputable def weakConsG (k : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  x - k * ∫ η in (0 : ℝ)..t, (ψ₂ η - ψ₁ η)
theorem weakConsG_def (k : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    weakConsG k ψ₁ ψ₂ = fun t x ↦ x - k * ∫ η in (0 : ℝ)..t, (ψ₂ η - ψ₁ η) := by rfl
@[simp, grind =] theorem weakConsG_apply (k : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ) :
    weakConsG k ψ₁ ψ₂ t x = x - k * ∫ η in (0 : ℝ)..t, (ψ₂ η - ψ₁ η) := by rfl

/-- Transition wavefront `x*(t)` (`eq:ex1_3`) for the weak consumption limit. -/
noncomputable def weakConsFront (k : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  k * ∫ η in (0 : ℝ)..t, (ψ₂ η - ψ₁ η)
theorem weakConsFront_def (k : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    weakConsFront k ψ₁ ψ₂ = fun t ↦ k * ∫ η in (0 : ℝ)..t, (ψ₂ η - ψ₁ η) := by rfl
@[simp, grind =] theorem weakConsFront_apply (k : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t : ℝ) :
    weakConsFront k ψ₁ ψ₂ t = k * ∫ η in (0 : ℝ)..t, (ψ₂ η - ψ₁ η) := by rfl

/-- Characteristic growth kernel `K(η, X) = m(outerLinearSol ψ₁ ψ₂ η X)` (`vout1`, L746). -/
noncomputable def weakConsK (m ψ₁ ψ₂ : ℝ → ℝ) (η X : ℝ) : ℝ := m (outerLinearSol ψ₁ ψ₂ η X)
theorem weakConsK_def (m ψ₁ ψ₂ : ℝ → ℝ) :
    weakConsK m ψ₁ ψ₂ = fun η X ↦ m (outerLinearSol ψ₁ ψ₂ η X) := by rfl
@[simp, grind =] theorem weakConsK_apply (m ψ₁ ψ₂ : ℝ → ℝ) (η X : ℝ) :
    weakConsK m ψ₁ ψ₂ η X = m (outerLinearSol ψ₁ ψ₂ η X) := by rfl

/-- Explicit polynomial-argument expansion of `weakConsK` via `outerLinearSol_apply`. -/
theorem weakConsK_eq (m ψ₁ ψ₂ : ℝ → ℝ) (η X : ℝ) :
    weakConsK m ψ₁ ψ₂ η X = m ((ψ₂ η - ψ₁ η) * X + ψ₁ η) := by
  simp [outerLinearSol_apply]

/-- Outer cell-density profile `u(x, t)` (`eq:ex1_4`) in the weak consumption limit. -/
noncomputable def weakConsProfile (k : ℝ) (m u₀ ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (u₀ (weakConsG k ψ₁ ψ₂ t x) *
    Real.exp (∫ η in (0 : ℝ)..t,
      weakConsK m ψ₁ ψ₂ η (weakConsF k ψ₁ ψ₂ η (weakConsG k ψ₁ ψ₂ t x)))) /
    (1 + u₀ (weakConsG k ψ₁ ψ₂ t x) *
      (Real.exp (∫ η in (0 : ℝ)..t,
        weakConsK m ψ₁ ψ₂ η (weakConsF k ψ₁ ψ₂ η (weakConsG k ψ₁ ψ₂ t x))) - 1))
theorem weakConsProfile_def (k : ℝ) (m u₀ ψ₁ ψ₂ : ℝ → ℝ) :
    weakConsProfile k m u₀ ψ₁ ψ₂ = fun t x ↦
      (u₀ (weakConsG k ψ₁ ψ₂ t x) *
        Real.exp (∫ η in (0 : ℝ)..t,
          weakConsK m ψ₁ ψ₂ η (weakConsF k ψ₁ ψ₂ η (weakConsG k ψ₁ ψ₂ t x)))) /
        (1 + u₀ (weakConsG k ψ₁ ψ₂ t x) *
          (Real.exp (∫ η in (0 : ℝ)..t,
            weakConsK m ψ₁ ψ₂ η (weakConsF k ψ₁ ψ₂ η (weakConsG k ψ₁ ψ₂ t x))) - 1)) := by rfl
@[simp, grind =] theorem weakConsProfile_apply (k : ℝ) (m u₀ ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ) :
    weakConsProfile k m u₀ ψ₁ ψ₂ t x =
      (u₀ (weakConsG k ψ₁ ψ₂ t x) *
        Real.exp (∫ η in (0 : ℝ)..t,
          weakConsK m ψ₁ ψ₂ η (weakConsF k ψ₁ ψ₂ η (weakConsG k ψ₁ ψ₂ t x)))) /
        (1 + u₀ (weakConsG k ψ₁ ψ₂ t x) *
          (Real.exp (∫ η in (0 : ℝ)..t,
            weakConsK m ψ₁ ψ₂ η (weakConsF k ψ₁ ψ₂ η (weakConsG k ψ₁ ψ₂ t x))) - 1)) := by rfl

theorem weakConsF_eq_linearCharMap (k : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t s : ℝ) :
    weakConsF k ψ₁ ψ₂ t s = linearCharMap (fun _ ↦ 0) (fun η ↦ k * (ψ₂ η - ψ₁ η)) t s := by
  simp [linearCharMap_apply, intervalIntegral.integral_const_mul]

theorem weakConsG_eq_linearCharInv (k : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ) :
    weakConsG k ψ₁ ψ₂ t x = linearCharInv (fun _ ↦ 0) (fun η ↦ k * (ψ₂ η - ψ₁ η)) t x := by
  simp [linearCharInv_apply, intervalIntegral.integral_const_mul]

theorem weakConsFront_eq_linearCharFront (k : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t : ℝ) :
    weakConsFront k ψ₁ ψ₂ t =
      linearCharFront (fun _ ↦ 0) (fun η ↦ k * (ψ₂ η - ψ₁ η)) t := by
  simp [linearCharFront_apply, linearCharMap_apply, intervalIntegral.integral_const_mul]

theorem weakConsFront_eq_weakConsF_zero (k : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t : ℝ) :
    weakConsFront k ψ₁ ψ₂ t = weakConsF k ψ₁ ψ₂ t 0 := by simp

theorem weakConsG_weakConsF (k : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t s : ℝ) :
    weakConsG k ψ₁ ψ₂ t (weakConsF k ψ₁ ψ₂ t s) = s := by simp

theorem weakConsF_weakConsG (k : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ) :
    weakConsF k ψ₁ ψ₂ t (weakConsG k ψ₁ ψ₂ t x) = x := by simp

theorem weakConsFront_eq_sub_weakConsG (k : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ) :
    weakConsFront k ψ₁ ψ₂ t = x - weakConsG k ψ₁ ψ₂ t x := by simp

theorem hasDerivAt_weakConsF_time (k : ℝ) {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : Continuous ψ₁)
    (hψ₂ : Continuous ψ₂) (t s : ℝ) :
    HasDerivAt (fun τ ↦ weakConsF k ψ₁ ψ₂ τ s) (k * (ψ₂ t - ψ₁ t)) t := by
  simpa [weakConsF_def] using (hasDerivAt_const t s).fun_add
    (((hψ₂.sub hψ₁).integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul k)

theorem hasDerivAt_weakConsFront (k : ℝ) {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : Continuous ψ₁)
    (hψ₂ : Continuous ψ₂) (t : ℝ) :
    HasDerivAt (weakConsFront k ψ₁ ψ₂) (k * (ψ₂ t - ψ₁ t)) t := by
  simpa [weakConsFront_def] using
    ((hψ₂.sub hψ₁).integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul k

/-- FTC identity `∫₀ᵗ q(η) exp(∫₀^η q) dη = exp(∫₀ᵗ q) - 1` for continuous `q` on `uIcc 0 t`. -/
theorem integral_mul_exp_integral_eq_exp_sub_one {q : ℝ → ℝ} {t : ℝ}
    (hq : ContinuousOn q (uIcc (0 : ℝ) t)) :
    ∫ η in (0 : ℝ)..t, q η * Real.exp (∫ ξ in (0 : ℝ)..η, q ξ) =
      Real.exp (∫ ξ in (0 : ℝ)..t, q ξ) - 1 := by
  let q' : ℝ → ℝ := fun ξ ↦ q (projIcc (min 0 t) (max 0 t) min_le_max ξ)
  have hq' : Continuous q' :=
    hq.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  have hder : ∀ η ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ Real.exp (∫ ξ in (0 : ℝ)..τ, q' ξ))
        (q' η * Real.exp (∫ ξ in (0 : ℝ)..η, q' ξ)) η := fun η _ ↦ by
    simpa [mul_comm] using (hq'.integral_hasStrictDerivAt 0 η).hasDerivAt.exp
  have hint : IntervalIntegrable (fun η ↦ q' η * Real.exp (∫ ξ in (0 : ℝ)..η, q' ξ))
      volume 0 t :=
    (hq'.mul (Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (fun x y ↦ hq'.intervalIntegrable x y)
        0))).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  simp only [intervalIntegral.integral_same, Real.exp_zero] at hftc
  have h_eq : ∀ η ∈ uIcc (0 : ℝ) t,
      q' η * Real.exp (∫ ξ in (0 : ℝ)..η, q' ξ) = q η * Real.exp (∫ ξ in (0 : ℝ)..η, q ξ) := by
    intro η hη
    have hqη : q' η = q η := by dsimp only [q']; rw [projIcc_val_eq min_le_max hη]
    have hi : ∫ ξ in (0 : ℝ)..η, q' ξ = ∫ ξ in (0 : ℝ)..η, q ξ :=
      intervalIntegral.integral_congr fun ξ hξ ↦ by
        dsimp only [q']
        rw [projIcc_val_eq min_le_max
          ((convex_uIcc (0 : ℝ) t).ordConnected.uIcc_subset left_mem_uIcc hη hξ)]
    rw [hqη, hi]
  have hi_t : ∫ ξ in (0 : ℝ)..t, q' ξ = ∫ ξ in (0 : ℝ)..t, q ξ :=
    intervalIntegral.integral_congr fun ξ hξ ↦ by dsimp only [q']; rw [projIcc_val_eq min_le_max hξ]
  rw [← intervalIntegral.integral_congr h_eq, hftc, hi_t]

/-- Derivation of `weakConsProfile` (`eq:ex1_4`) from `charDensitySol` (`eq:u_sol`). -/
theorem weakConsProfile_eq_charDensitySol (k : ℝ) (m u₀ ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ)
    (hq : ContinuousOn
      (fun η ↦ weakConsK m ψ₁ ψ₂ η (weakConsF k ψ₁ ψ₂ η (weakConsG k ψ₁ ψ₂ t x)))
      (uIcc (0 : ℝ) t)) :
    charDensitySol (u₀ (weakConsG k ψ₁ ψ₂ t x))
        (fun η ↦ weakConsK m ψ₁ ψ₂ η (weakConsF k ψ₁ ψ₂ η (weakConsG k ψ₁ ψ₂ t x)))
        (fun η ↦ weakConsK m ψ₁ ψ₂ η (weakConsF k ψ₁ ψ₂ η (weakConsG k ψ₁ ψ₂ t x))) t =
      weakConsProfile k m u₀ ψ₁ ψ₂ t x := by
  simp only [charDensitySol_apply, weakConsProfile_apply,
    integral_mul_exp_integral_eq_exp_sub_one hq]

/-- Exact linear-growth characteristic integral for `m(v) = m₀ v`, `ψ₁ = 0` (L752), proved via
FTC without assuming `ψ₂ ≠ 0`. -/
theorem weakCons_linearGrowth_integral {k m₀ : ℝ} (hk : k ≠ 0) {ψ₂ : ℝ → ℝ} {t x : ℝ}
    (hψ₂ : ContinuousOn ψ₂ (uIcc (0 : ℝ) t)) :
    ∫ η in (0 : ℝ)..t, m₀ * ψ₂ η * weakConsF k 0 ψ₂ η (weakConsG k 0 ψ₂ t x) =
      (m₀ / (2 * k)) * weakConsFront k 0 ψ₂ t * (2 * x - weakConsFront k 0 ψ₂ t) := by
  let ψ₂' : ℝ → ℝ := fun ξ ↦ ψ₂ (projIcc (min 0 t) (max 0 t) min_le_max ξ)
  have hψ₂' : Continuous ψ₂' :=
    hψ₂.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  let s : ℝ := weakConsG k 0 ψ₂ t x
  let F' : ℝ → ℝ := fun η ↦ s + k * ∫ ξ in (0 : ℝ)..η, ψ₂' ξ
  have hF'_der : ∀ η : ℝ, HasDerivAt F' (k * ψ₂' η) η := fun η ↦ by
    simpa [F'] using (hasDerivAt_const η s).fun_add
      ((hψ₂'.integral_hasStrictDerivAt 0 η).hasDerivAt.const_mul k)
  have hsq_der : ∀ η ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ (m₀ / (2 * k)) * (F' τ) ^ 2) (m₀ * ψ₂' η * F' η) η := fun η _ ↦ by
    refine (((HasDerivAt.pow (hF'_der η) 2).const_mul (m₀ / (2 * k))).congr_deriv ?_)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hk]
  have hint : IntervalIntegrable (fun η ↦ m₀ * ψ₂' η * F' η) volume 0 t :=
    ((continuous_const.mul hψ₂').mul (continuous_const.add (continuous_const.mul
      (intervalIntegral.continuous_primitive (fun u v ↦ hψ₂'.intervalIntegrable u v)
        0)))).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hsq_der hint
  have h_eq : ∀ η ∈ uIcc (0 : ℝ) t,
      m₀ * ψ₂' η * F' η = m₀ * ψ₂ η * weakConsF k 0 ψ₂ η s := fun η hη ↦ by
    have h1 : ψ₂' η = ψ₂ η := by dsimp only [ψ₂']; rw [projIcc_val_eq min_le_max hη]
    have h2 : F' η = weakConsF k 0 ψ₂ η s := by
      simp only [F', weakConsF_apply, Pi.zero_apply, sub_zero]
      congr 2
      exact intervalIntegral.integral_congr fun ξ hξ ↦ by
        dsimp only [ψ₂']
        rw [projIcc_val_eq min_le_max
          ((convex_uIcc (0 : ℝ) t).ordConnected.uIcc_subset left_mem_uIcc hη hξ)]
    rw [h1, h2]
  have hFt : F' t = x := by
    have ht_eq : ∫ ξ in (0 : ℝ)..t, ψ₂' ξ = ∫ ξ in (0 : ℝ)..t, ψ₂ ξ :=
      intervalIntegral.integral_congr fun ξ hξ ↦ by
        dsimp only [ψ₂']; rw [projIcc_val_eq min_le_max hξ]
    simp only [F', ht_eq, s, weakConsG_apply, Pi.zero_apply, sub_zero]; ring
  have hF0 : F' 0 = x - weakConsFront k 0 ψ₂ t := by
    simp only [F', intervalIntegral.integral_same, mul_zero, add_zero, s, weakConsG_apply,
      weakConsFront_apply, Pi.zero_apply, sub_zero]
  rw [← intervalIntegral.integral_congr h_eq, hftc, hFt, hF0]; ring

/-- `weakConsK` form of `weakCons_linearGrowth_integral`. -/
theorem weakCons_linearGrowth_K_integral {k m₀ : ℝ} (hk : k ≠ 0) {ψ₂ : ℝ → ℝ} {t x : ℝ}
    (hψ₂ : ContinuousOn ψ₂ (uIcc (0 : ℝ) t)) :
    ∫ η in (0 : ℝ)..t,
        weakConsK (fun v ↦ m₀ * v) 0 ψ₂ η (weakConsF k 0 ψ₂ η (weakConsG k 0 ψ₂ t x)) =
      (m₀ / k) * weakConsFront k 0 ψ₂ t * (x - weakConsFront k 0 ψ₂ t / 2) := by
  have heq : (fun η ↦
      weakConsK (fun v ↦ m₀ * v) 0 ψ₂ η (weakConsF k 0 ψ₂ η (weakConsG k 0 ψ₂ t x))) =
      fun η ↦ m₀ * ψ₂ η * weakConsF k 0 ψ₂ η (weakConsG k 0 ψ₂ t x) := by
    ext η; simp only [weakConsK_eq, Pi.zero_apply, sub_zero, add_zero]; ring
  rw [heq, weakCons_linearGrowth_integral hk hψ₂]; ring

/-- Closed-form profile for linear growth `m(v) = m₀ v`, `ψ₁ = 0`, and constant `u₀`. -/
theorem weakConsProfile_linearGrowth_eq {k m₀ u₀ : ℝ} (hk : k ≠ 0) {ψ₂ : ℝ → ℝ} {t x : ℝ}
    (hψ₂ : ContinuousOn ψ₂ (uIcc (0 : ℝ) t)) :
    weakConsProfile k (fun v ↦ m₀ * v) (fun _ ↦ u₀) 0 ψ₂ t x =
      (u₀ * Real.exp ((m₀ / k) * weakConsFront k 0 ψ₂ t * (x - weakConsFront k 0 ψ₂ t / 2))) /
        (1 + u₀ * (Real.exp ((m₀ / k) * weakConsFront k 0 ψ₂ t *
          (x - weakConsFront k 0 ψ₂ t / 2)) - 1)) := by
  simp only [weakConsProfile_apply, weakCons_linearGrowth_K_integral hk hψ₂]

/-- `O(u₀²)` asymptotic formula (`L755`) for `weakConsProfile` with linear growth and `ψ₁ = 0`. -/
theorem weakConsProfile_linearGrowth_small_u0_isBigO {k m₀ : ℝ} (hk : k ≠ 0) {ψ₂ : ℝ → ℝ}
    {t x : ℝ} (hψ₂ : ContinuousOn ψ₂ (uIcc (0 : ℝ) t)) :
    (fun u₀ : ℝ ↦
        weakConsProfile k (fun v ↦ m₀ * v) (fun _ ↦ u₀) 0 ψ₂ t x -
          u₀ * Real.exp ((m₀ / k) * weakConsFront k 0 ψ₂ t * (x - weakConsFront k 0 ψ₂ t / 2)))
      =O[𝓝 (0 : ℝ)] (fun u₀ ↦ u₀ ^ 2) ∧
    (fun u₀ : ℝ ↦
        weakConsProfile k (fun v ↦ m₀ * v) (fun _ ↦ u₀) 0 ψ₂ t x -
          u₀ * Real.exp ((m₀ / k) * weakConsFront k 0 ψ₂ t * (x - weakConsFront k 0 ψ₂ t / 2)))
      =O[𝓝[>] (0 : ℝ)] (fun u₀ ↦ u₀ ^ 2) := by
  let E := Real.exp ((m₀ / k) * weakConsFront k 0 ψ₂ t * (x - weakConsFront k 0 ψ₂ t / 2))
  simpa only [weakConsProfile_linearGrowth_eq hk hψ₂] using small_u0_approx_isBigO E (E - 1)

/-- The leading-order `O(u₀)` linear-growth profile is strictly increasing in `x` whenever
`0 < u₀`, `0 < m₀ / k`, and `0 < x*(t)` (L756). -/
theorem strictMono_weakCons_linearGrowth_leading {k m₀ u₀ : ℝ} (hu₀ : 0 < u₀)
    (hmk : 0 < m₀ / k) {ψ₂ : ℝ → ℝ} {t : ℝ} (hfront : 0 < weakConsFront k 0 ψ₂ t) :
    StrictMono (fun x ↦ u₀ * Real.exp ((m₀ / k) * weakConsFront k 0 ψ₂ t *
      (x - weakConsFront k 0 ψ₂ t / 2))) := fun _ _ hxy ↦
  mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) (mul_pos hmk hfront))) hu₀

/-- The exact linear-growth `weakConsProfile` is strictly increasing in `x` (in particular on
`[x*(t), ∞)`) when `0 < u₀ < 1`, `0 < m₀ / k`, and `0 < x*(t)` (L756). -/
theorem strictMono_weakConsProfile_linearGrowth {k m₀ u₀ : ℝ} (hk : k ≠ 0) (hu₀ : 0 < u₀)
    (hu₀1 : u₀ < 1) (hmk : 0 < m₀ / k) {ψ₂ : ℝ → ℝ} {t : ℝ}
    (hψ₂ : ContinuousOn ψ₂ (uIcc (0 : ℝ) t)) (hfront : 0 < weakConsFront k 0 ψ₂ t) :
    StrictMono (weakConsProfile k (fun v ↦ m₀ * v) (fun _ ↦ u₀) 0 ψ₂ t) := by
  intro x y hxy
  rw [weakConsProfile_linearGrowth_eq hk hψ₂, weakConsProfile_linearGrowth_eq hk hψ₂]
  set E₁ := Real.exp ((m₀ / k) * weakConsFront k 0 ψ₂ t * (x - weakConsFront k 0 ψ₂ t / 2))
  set E₂ := Real.exp ((m₀ / k) * weakConsFront k 0 ψ₂ t * (y - weakConsFront k 0 ψ₂ t / 2))
  have hE : E₁ < E₂ := Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) (mul_pos hmk hfront))
  have hden₁ : 0 < 1 + u₀ * (E₁ - 1) := by nlinarith [Real.exp_pos ((m₀ / k) *
    weakConsFront k 0 ψ₂ t * (x - weakConsFront k 0 ψ₂ t / 2))]
  have hden₂ : 0 < 1 + u₀ * (E₂ - 1) := by nlinarith [Real.exp_pos ((m₀ / k) *
    weakConsFront k 0 ψ₂ t * (y - weakConsFront k 0 ψ₂ t / 2))]
  have hpos : 0 < u₀ * (1 - u₀) * (E₂ - E₁) :=
    mul_pos (mul_pos hu₀ (sub_pos.mpr hu₀1)) (sub_pos.mpr hE)
  rw [div_lt_div_iff₀ hden₁ hden₂]; linarith

end WeakConsumption

/-! ### 2. Consumption kinetics and PDE bridges (Section 3.1.2, `ccoc`) -/

section ConsumptionKinetics

/-- Michaelis–Menten per-cell nutrient uptake `w_pc(v) = v / (v + k_m)` (L791). -/
noncomputable def michaelisMenten (k_m v : ℝ) : ℝ := v / (v + k_m)
theorem michaelisMenten_def (k_m : ℝ) : michaelisMenten k_m = fun v ↦ v / (v + k_m) := by rfl
@[simp, grind =] theorem michaelisMenten_apply (k_m v : ℝ) :
    michaelisMenten k_m v = v / (v + k_m) := by rfl

/-- Hill–Langmuir per-cell nutrient uptake `w_pc(v) = v ^ n / (v ^ n + k_H ^ n)` (L795). -/
noncomputable def hillLangmuir (k_H : ℝ) (n : ℕ) (v : ℝ) : ℝ := v ^ n / (v ^ n + k_H ^ n)
theorem hillLangmuir_def (k_H : ℝ) (n : ℕ) :
    hillLangmuir k_H n = fun v ↦ v ^ n / (v ^ n + k_H ^ n) := by rfl
@[simp, grind =] theorem hillLangmuir_apply (k_H : ℝ) (n : ℕ) (v : ℝ) :
    hillLangmuir k_H n v = v ^ n / (v ^ n + k_H ^ n) := by rfl

theorem hillLangmuir_one_eq_michaelisMenten (k v : ℝ) :
    hillLangmuir k 1 v = michaelisMenten k v := by simp
theorem michaelisMenten_zero {k_m : ℝ} (hk : k_m ≠ 0) : michaelisMenten k_m 0 = 0 := by
  rw [michaelisMenten_apply, zero_add, div_eq_iff hk, zero_mul]
theorem hillLangmuir_zero {k_H : ℝ} (hk : k_H ≠ 0) {n : ℕ} (hn : 0 < n) :
    hillLangmuir k_H n 0 = 0 := by
  rw [hillLangmuir_apply, zero_pow hn.ne', zero_add, div_eq_iff (pow_ne_zero n hk), zero_mul]

theorem michaelisMenten_nonneg_lt_one {k_m v : ℝ} (hk : 0 < k_m) (hv : 0 ≤ v) :
    0 ≤ michaelisMenten k_m v ∧ michaelisMenten k_m v < 1 := by
  have hden : 0 < v + k_m := by linarith
  exact ⟨div_nonneg hv hden.le, (div_lt_one hden).mpr (by linarith)⟩

theorem hillLangmuir_nonneg_lt_one {k_H v : ℝ} {n : ℕ} (hk : 0 < k_H) (hv : 0 ≤ v) :
    0 ≤ hillLangmuir k_H n v ∧ hillLangmuir k_H n v < 1 := by
  have hden : 0 < v ^ n + k_H ^ n := add_pos_of_nonneg_of_pos (pow_nonneg hv n) (pow_pos hk n)
  exact ⟨div_nonneg (pow_nonneg hv n) hden.le, (div_lt_one hden).mpr (by linarith [pow_pos hk n])⟩

theorem strictMonoOn_michaelisMenten {k_m : ℝ} (hk : 0 < k_m) :
    StrictMonoOn (michaelisMenten k_m) (Ici 0) := fun u hu v hv huv ↦ by
  have h1 : 0 < u + k_m := by linarith [mem_Ici.mp hu]
  have h2 : 0 < v + k_m := by linarith [mem_Ici.mp hv]
  simp only [michaelisMenten_apply]; rw [div_lt_div_iff₀ h1 h2]; nlinarith

theorem strictMonoOn_hillLangmuir {k_H : ℝ} {n : ℕ} (hk : 0 < k_H) (hn : 0 < n) :
    StrictMonoOn (hillLangmuir k_H n) (Ici 0) := fun u hu v hv huv ↦ by
  have h1 : 0 < u ^ n + k_H ^ n :=
    add_pos_of_nonneg_of_pos (pow_nonneg (mem_Ici.mp hu) n) (pow_pos hk n)
  have h2 : 0 < v ^ n + k_H ^ n :=
    add_pos_of_nonneg_of_pos (pow_nonneg (mem_Ici.mp hv) n) (pow_pos hk n)
  have hpow : u ^ n < v ^ n := pow_lt_pow_left₀ huv (mem_Ici.mp hu) hn.ne'
  simp only [hillLangmuir_apply]; rw [div_lt_div_iff₀ h1 h2]; nlinarith [pow_pos hk n]

theorem tendsto_michaelisMenten_zero {k_m : ℝ} (hk : 0 < k_m) :
    Tendsto (michaelisMenten k_m) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (michaelisMenten k_m) 0 := by
    simpa [michaelisMenten_def] using
      continuousAt_id.div₀ (continuousAt_id.add continuousAt_const) (by simp [hk.ne'])
  simpa [michaelisMenten_zero hk.ne'] using (hc.continuousWithinAt.tendsto (s := Ioi 0))

theorem tendsto_hillLangmuir_zero {k_H : ℝ} {n : ℕ} (hk : 0 < k_H) (hn : 0 < n) :
    Tendsto (hillLangmuir k_H n) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (hillLangmuir k_H n) 0 := by
    simpa [hillLangmuir_def] using (continuousAt_id.pow n).div₀
      ((continuousAt_id.pow n).add continuousAt_const) (by simp [zero_pow hn.ne', hk.ne'])
  have hc' : Tendsto (hillLangmuir k_H n) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow hn.ne'] using (hc.continuousWithinAt.tendsto (s := Ioi 0))
  exact hc'

theorem tendsto_michaelisMenten_atTop (k_m : ℝ) :
    Tendsto (michaelisMenten k_m) atTop (𝓝 1) := by
  have hratio : Tendsto (fun v : ℝ ↦ 1 / (1 + k_m / v)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun v : ℝ ↦ k_m / v) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).inv₀ (by norm_num)
  refine hratio.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-k_m))] with v hv
  have hv_pos : 0 < v := lt_of_le_of_lt (le_max_left _ _) hv
  have hvk : v + k_m ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right _ _) hv]
  simp only [michaelisMenten_apply]; field_simp [hv_pos.ne', hvk]

theorem tendsto_hillLangmuir_atTop (k_H : ℝ) {n : ℕ} (hn : 0 < n) :
    Tendsto (hillLangmuir k_H n) atTop (𝓝 1) := by
  have hpow : Tendsto (fun v : ℝ ↦ v ^ n) atTop atTop := tendsto_pow_atTop hn.ne'
  have hratio : Tendsto (fun v : ℝ ↦ 1 / (1 + k_H ^ n / v ^ n)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun v : ℝ ↦ k_H ^ n / v ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hpow
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).inv₀ (by norm_num)
  refine hratio.congr' ?_
  filter_upwards [hpow.eventually_gt_atTop (max 0 (-(k_H ^ n)))] with v hv
  have hv_pos : 0 < v ^ n := lt_of_le_of_lt (le_max_left _ _) hv
  have hvk : v ^ n + k_H ^ n ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right _ _) hv]
  simp only [hillLangmuir_apply]; field_simp [hv_pos.ne', hvk]

theorem michaelisMenten_small_isBigO {k_m : ℝ} (hk : k_m ≠ 0) :
    (fun v ↦ michaelisMenten k_m v - v / k_m) =O[𝓝 (0 : ℝ)] (fun v ↦ v ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (2 / k_m ^ 2) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos (abs_pos.mpr hk) two_pos)] with v hv
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hv
  have hvk : |k_m| / 2 ≤ |v + k_m| := by
    have := abs_sub_abs_le_abs_sub k_m (-v)
    rw [sub_neg_eq_add, add_comm, abs_neg] at this; linarith
  have hvk_pos : 0 < |v + k_m| := lt_of_lt_of_le (div_pos (abs_pos.mpr hk) two_pos) hvk
  have hvk_nz : v + k_m ≠ 0 := abs_pos.mp hvk_pos
  have hdiff : michaelisMenten k_m v - v / k_m = -(v ^ 2) / (k_m * (v + k_m)) := by
    simp only [michaelisMenten_apply]; field_simp [hk, hvk_nz]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_div, abs_neg, abs_mul, abs_pow, sq_abs]
  calc v ^ 2 / (|k_m| * |v + k_m|) ≤ v ^ 2 / (|k_m| * (|k_m| / 2)) := by gcongr
    _ = 2 / k_m ^ 2 * v ^ 2 := by rw [← sq_abs k_m]; field_simp [abs_ne_zero.mpr hk]

theorem michaelisMenten_large_isBigO (k_m : ℝ) :
    (fun v ↦ michaelisMenten k_m v - 1) =O[atTop] (fun v ↦ v⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (2 * |k_m|) ?_
  filter_upwards [eventually_ge_atTop (max 1 (2 * |k_m|))] with v hv
  have hv1 : 1 ≤ v := le_trans (le_max_left _ _) hv
  have hv_k : 2 * |k_m| ≤ v := le_trans (le_max_right _ _) hv
  have hvk : v / 2 ≤ v + k_m := by linarith [neg_abs_le k_m]
  have hvk_pos : 0 < v + k_m := by linarith
  have hdiff : michaelisMenten k_m v - 1 = -k_m / (v + k_m) := by
    simp only [michaelisMenten_apply]; field_simp [hvk_pos.ne']; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_div, abs_neg, abs_of_pos hvk_pos,
    abs_inv, abs_of_pos (by linarith : 0 < v)]
  calc |k_m| / (v + k_m) ≤ |k_m| / (v / 2) := by gcongr
    _ = 2 * |k_m| * v⁻¹ := by ring

private lemma deriv_const_mul_eq {pi3 : ℝ} (hpi : pi3 ≠ 0) {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ pi3 * f y) x) :
    DifferentiableAt ℝ f x ∧ deriv (fun y ↦ pi3 * f y) x = pi3 * deriv f x := by
  have hf' : DifferentiableAt ℝ f x := by simpa [inv_mul_cancel_left₀ hpi] using hf.const_mul pi3⁻¹
  exact ⟨hf', (hf'.hasDerivAt.const_mul pi3).deriv⟩

/-- Bridge from `IsDimensionlessMicrofluidicSol` with zero consumption `w ≡ 0` to
`IsTransientChemoPDESol` in regime `(μ, ζ) = (0, 0)`. -/
theorem isTransientChemoPDESol_of_zero_consumption {pi1 pi2 pi3 pi4 lam : ℝ} (hpi3 : pi3 ≠ 0)
    {m : ℝ → ℝ} {ψ₁ ψ₂ v₀ : ℝ → ℝ} {I Ω : Set ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsDimensionlessMicrofluidicSol pi1 pi2 pi3 pi4 m (fun _ _ ↦ 0) I Ω u v)
    (hbc : ∀ t ∈ I, v t 0 = ψ₁ t ∧ v t 1 = ψ₂ t) (hic : ∀ x ∈ Ω, v 0 x = v₀ x) :
    IsTransientChemoPDESol pi3 lam 0 0 ψ₁ ψ₂ v₀ I Ω v := by
  rw [isDimensionlessMicrofluidicSol_iff] at hsol; rw [isTransientChemoPDESol_iff]
  refine ⟨fun t ht x hx ↦ ?_, hbc, hic⟩
  rcases hsol t ht x hx with ⟨_, hvt, _, hvx, _, hpi_diff, _, hpde⟩
  obtain ⟨hdxx, hder⟩ := deriv_const_mul_eq hpi3 hpi_diff
  exact ⟨hvt, hvx, hdxx, by rw [hpde, hder]; simp⟩

/-- Bridge (`vint1`, L805–807): constant excess-cell consumption `w(v, u) = K` yields
`IsTransientChemoPDESol` in regime `(μ, ζ) = (1, 0)` with `λ = Π₄ K / Π₃`. -/
theorem isTransientChemoPDESol_of_const_consumption {pi1 pi2 pi3 pi4 K : ℝ} (hpi3 : pi3 ≠ 0)
    {m : ℝ → ℝ} {ψ₁ ψ₂ v₀ : ℝ → ℝ} {I Ω : Set ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsDimensionlessMicrofluidicSol pi1 pi2 pi3 pi4 m (fun _ _ ↦ K) I Ω u v)
    (hbc : ∀ t ∈ I, v t 0 = ψ₁ t ∧ v t 1 = ψ₂ t) (hic : ∀ x ∈ Ω, v 0 x = v₀ x) :
    IsTransientChemoPDESol pi3 (pi4 * K / pi3) 1 0 ψ₁ ψ₂ v₀ I Ω v := by
  rw [isDimensionlessMicrofluidicSol_iff] at hsol; rw [isTransientChemoPDESol_iff]
  refine ⟨fun t ht x hx ↦ ?_, hbc, hic⟩
  rcases hsol t ht x hx with ⟨_, hvt, _, hvx, _, hpi_diff, _, hpde⟩
  obtain ⟨hdxx, hder⟩ := deriv_const_mul_eq hpi3 hpi_diff
  exact ⟨hvt, hvx, hdxx, by rw [hpde, hder, Real.rpow_zero]; field_simp [hpi3]⟩

/-- Bridge (`vint2`, L815–817): linear low-O₂ consumption `w(v, u) = K v / k_m` yields
`IsTransientChemoPDESol` in regime `(μ, ζ) = (1, 1)` with `λ = Π₄ K / (k_m Π₃)`. -/
theorem isTransientChemoPDESol_of_linear_consumption {pi1 pi2 pi3 pi4 K k_m : ℝ} (hpi3 : pi3 ≠ 0)
    (hk_m : k_m ≠ 0) {m : ℝ → ℝ} {ψ₁ ψ₂ v₀ : ℝ → ℝ} {I Ω : Set ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsDimensionlessMicrofluidicSol pi1 pi2 pi3 pi4 m (fun v _ ↦ K * v / k_m) I Ω u v)
    (hbc : ∀ t ∈ I, v t 0 = ψ₁ t ∧ v t 1 = ψ₂ t) (hic : ∀ x ∈ Ω, v 0 x = v₀ x) :
    IsTransientChemoPDESol pi3 (pi4 * K / (k_m * pi3)) 1 1 ψ₁ ψ₂ v₀ I Ω v := by
  rw [isDimensionlessMicrofluidicSol_iff] at hsol; rw [isTransientChemoPDESol_iff]
  refine ⟨fun t ht x hx ↦ ?_, hbc, hic⟩
  rcases hsol t ht x hx with ⟨_, hvt, _, hvx, _, hpi_diff, _, hpde⟩
  obtain ⟨hdxx, hder⟩ := deriv_const_mul_eq hpi3 hpi_diff
  exact ⟨hvt, hvx, hdxx, by rw [hpde, hder, Real.rpow_one]; field_simp [hpi3, hk_m]⟩

end ConsumptionKinetics


end Papers.arxiv_2210_14217
