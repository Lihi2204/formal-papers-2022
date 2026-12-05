module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobo Ayensa-Jiménez, Mohamed H. Doweidar,
   Manuel Doblaré, Eamonn A. Gaffney, "Cell dynamics in microfluidic devices under heterogeneous
   chemotaxis and growth conditions: a mathematical study", arXiv:2210.14217,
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
public import Papers.arxiv_2210_14217.Characteristics
public import Papers.arxiv_2210_14217.Model
public import Papers.arxiv_2210_14217.OuterVerification
public import Papers.arxiv_2210_14217.MicrofluidicWeakCons

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# High-O₂ Excess-Cells Microfluidic Model and Wavespeed (Section 3.1.2 & Section 4)

Formalization in Lean with standard Lean axioms of Section 3.1.2 (high-O₂ excess-cells regime,
L842–894) and Section 4 (high-O₂ wavefront speed, L1019–1021) of Ayensa-Jiménez, Doweidar,
Doblaré, and Gaffney (`arXiv:2210.14217`):
1. **High-O₂ excess-cells regime** (Section 3.1.2): both the exact repaired characteristic model
   (`highO2CharF`, `highO2CharG`, `highO2Front`, `highO2GrowthK` via `outerQuadSol`,
   `highO2Profile`) and the printed formulas (`highO2CharFPaper`, `highO2CharGPaper`,
   `highO2FrontPaper`, `highO2GrowthKPaper`, `highO2ProfilePaper`), verifying exact quadratic
   decompositions, small-`λ` expansions (`O(λ² t²)` and `O(λ²)`), and failure of
   `highO2FrontPaper` to solve the characteristic ODE.
2. **High-O₂ wavefront speed** (Section 4): exact derivative `d/dt x* = k (ψ₂ - λ / 2) exp(k λ t)`
   for constant `Δψ = ψ₂`, its `λ`-derivative showing a sign flip at `k t (2 ψ₂ - λ) = 1`
   (refuting the unconditional slowing-down claim derived from `highO2FrontPaper`).

## Formalization notes

* `eq:ex2_1` (`highO2CharFPaper`) omits `exp(k * lam * t)` on the integral term; `eq:ex2_2`
  (`highO2CharGPaper`) inserts an extraneous `exp(-k * lam * t)` on the integral; `eq:ex2_3`
  (`highO2FrontPaper`) inherits the missing `exp(k * lam * t)` and fails the characteristic ODE;
  L875 (`highO2GrowthKPaper`) omits `lam` in the `X^2` term relative to `vout2`; and Section 4
  claims `λ` always slows the right-moving front based on `eq:ex2_3`, whereas the exact front speed
  increases with `λ` whenever `k * t * (2 * ψ₂ - lam) > 1`.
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


/-! ### 3. High-O₂ excess-cells model (Section 3.1.2, L842–894) -/

section HighO2Model

/-- Exact characteristic map `F(t; s)` for `α(t, x) = k λ x + k (Δψ(t) - λ / 2)`, repairing the
omitted `exp(k λ t)` factor in `eq:ex2_1`. -/
noncomputable def highO2CharF (k lam : ℝ) (Δψ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  s * Real.exp (k * lam * t) + (1 / 2) * (1 - Real.exp (k * lam * t)) +
    k * Real.exp (k * lam * t) * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η)
theorem highO2CharF_def (k lam : ℝ) (Δψ : ℝ → ℝ) :
    highO2CharF k lam Δψ = fun t s ↦ s * Real.exp (k * lam * t) +
      (1 / 2) * (1 - Real.exp (k * lam * t)) +
      k * Real.exp (k * lam * t) * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η) := by rfl
@[simp, grind =] theorem highO2CharF_apply (k lam : ℝ) (Δψ : ℝ → ℝ) (t s : ℝ) :
    highO2CharF k lam Δψ t s = s * Real.exp (k * lam * t) +
      (1 / 2) * (1 - Real.exp (k * lam * t)) +
      k * Real.exp (k * lam * t) * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η) := by rfl

/-- Exact spatial inverse `G(t; x)` of `highO2CharF`, repairing the extraneous `exp(-k λ t)`
factor in `eq:ex2_2`. -/
noncomputable def highO2CharG (k lam : ℝ) (Δψ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  x * Real.exp (-k * lam * t) - (1 / 2) * (Real.exp (-k * lam * t) - 1) -
    k * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η)
theorem highO2CharG_def (k lam : ℝ) (Δψ : ℝ → ℝ) :
    highO2CharG k lam Δψ = fun t x ↦ x * Real.exp (-k * lam * t) -
      (1 / 2) * (Real.exp (-k * lam * t) - 1) -
      k * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η) := by rfl
@[simp, grind =] theorem highO2CharG_apply (k lam : ℝ) (Δψ : ℝ → ℝ) (t x : ℝ) :
    highO2CharG k lam Δψ t x = x * Real.exp (-k * lam * t) -
      (1 / 2) * (Real.exp (-k * lam * t) - 1) -
      k * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η) := by rfl

/-- Exact transition wavefront `x*(t) = highO2CharF k lam Δψ t 0` repairing `eq:ex2_3`. -/
noncomputable def highO2Front (k lam : ℝ) (Δψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * (1 - Real.exp (k * lam * t)) +
    k * Real.exp (k * lam * t) * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η)
theorem highO2Front_def (k lam : ℝ) (Δψ : ℝ → ℝ) :
    highO2Front k lam Δψ = fun t ↦ (1 / 2) * (1 - Real.exp (k * lam * t)) +
      k * Real.exp (k * lam * t) * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η) := by rfl
@[simp, grind =] theorem highO2Front_apply (k lam : ℝ) (Δψ : ℝ → ℝ) (t : ℝ) :
    highO2Front k lam Δψ t = (1 / 2) * (1 - Real.exp (k * lam * t)) +
      k * Real.exp (k * lam * t) * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η) := by rfl

/-- Exact growth kernel `K(η, X) = m(outerQuadSol lam ψ₁ ψ₂ η X)` (`vout2`, L854/L875). -/
noncomputable def highO2GrowthK (m : ℝ → ℝ) (lam : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (η X : ℝ) : ℝ :=
  m (outerQuadSol lam ψ₁ ψ₂ η X)
theorem highO2GrowthK_def (m : ℝ → ℝ) (lam : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    highO2GrowthK m lam ψ₁ ψ₂ = fun η X ↦ m (outerQuadSol lam ψ₁ ψ₂ η X) := by rfl
@[simp, grind =] theorem highO2GrowthK_apply (m : ℝ → ℝ) (lam : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (η X : ℝ) :
    highO2GrowthK m lam ψ₁ ψ₂ η X = m (outerQuadSol lam ψ₁ ψ₂ η X) := by rfl

/-- Expanded polynomial form of the exact high-O₂ growth kernel `K(η, X)`. -/
theorem highO2GrowthK_eq (m : ℝ → ℝ) (lam : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (η X : ℝ) :
    highO2GrowthK m lam ψ₁ ψ₂ η X =
      m ((lam / 2) * X ^ 2 + (ψ₂ η - ψ₁ η - lam / 2) * X + ψ₁ η) := by
  simp [outerQuadSol_apply]

/-- Exact outer cell-density profile `u(x, t)` (L871). -/
noncomputable def highO2Profile (k lam : ℝ) (m u₀ ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (u₀ (highO2CharG k lam (fun η ↦ ψ₂ η - ψ₁ η) t x) * Real.exp (-k * lam * t) *
    Real.exp (∫ η in (0 : ℝ)..t, highO2GrowthK m lam ψ₁ ψ₂ η (highO2CharF k lam
      (fun η' ↦ ψ₂ η' - ψ₁ η') η (highO2CharG k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x)))) /
    (1 + u₀ (highO2CharG k lam (fun η ↦ ψ₂ η - ψ₁ η) t x) * ∫ η in (0 : ℝ)..t,
      highO2GrowthK m lam ψ₁ ψ₂ η (highO2CharF k lam (fun η' ↦ ψ₂ η' - ψ₁ η') η
        (highO2CharG k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x)) * Real.exp (-k * lam * η) *
        Real.exp (∫ ξ in (0 : ℝ)..η, highO2GrowthK m lam ψ₁ ψ₂ ξ (highO2CharF k lam
          (fun η' ↦ ψ₂ η' - ψ₁ η') ξ (highO2CharG k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x))))
theorem highO2Profile_def (k lam : ℝ) (m u₀ ψ₁ ψ₂ : ℝ → ℝ) :
    highO2Profile k lam m u₀ ψ₁ ψ₂ = fun t x ↦
      (u₀ (highO2CharG k lam (fun η ↦ ψ₂ η - ψ₁ η) t x) * Real.exp (-k * lam * t) *
        Real.exp (∫ η in (0 : ℝ)..t, highO2GrowthK m lam ψ₁ ψ₂ η (highO2CharF k lam
          (fun η' ↦ ψ₂ η' - ψ₁ η') η (highO2CharG k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x)))) /
        (1 + u₀ (highO2CharG k lam (fun η ↦ ψ₂ η - ψ₁ η) t x) * ∫ η in (0 : ℝ)..t,
          highO2GrowthK m lam ψ₁ ψ₂ η (highO2CharF k lam (fun η' ↦ ψ₂ η' - ψ₁ η') η
            (highO2CharG k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x)) * Real.exp (-k * lam * η) *
            Real.exp (∫ ξ in (0 : ℝ)..η, highO2GrowthK m lam ψ₁ ψ₂ ξ (highO2CharF k lam
              (fun η' ↦ ψ₂ η' - ψ₁ η') ξ (highO2CharG k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x)))) :=
  by rfl
@[simp, grind =] theorem highO2Profile_apply (k lam : ℝ) (m u₀ ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ) :
    highO2Profile k lam m u₀ ψ₁ ψ₂ t x =
      (u₀ (highO2CharG k lam (fun η ↦ ψ₂ η - ψ₁ η) t x) * Real.exp (-k * lam * t) *
        Real.exp (∫ η in (0 : ℝ)..t, highO2GrowthK m lam ψ₁ ψ₂ η (highO2CharF k lam
          (fun η' ↦ ψ₂ η' - ψ₁ η') η (highO2CharG k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x)))) /
        (1 + u₀ (highO2CharG k lam (fun η ↦ ψ₂ η - ψ₁ η) t x) * ∫ η in (0 : ℝ)..t,
          highO2GrowthK m lam ψ₁ ψ₂ η (highO2CharF k lam (fun η' ↦ ψ₂ η' - ψ₁ η') η
            (highO2CharG k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x)) * Real.exp (-k * lam * η) *
            Real.exp (∫ ξ in (0 : ℝ)..η, highO2GrowthK m lam ψ₁ ψ₂ ξ (highO2CharF k lam
              (fun η' ↦ ψ₂ η' - ψ₁ η') ξ (highO2CharG k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x)))) :=
  by rfl

/-- Source-printed characteristic map `F(t; s)` (`eq:ex2_1`, L862). -/
noncomputable def highO2CharFPaper (k lam : ℝ) (Δψ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  s * Real.exp (k * lam * t) + (1 / 2) * (1 - Real.exp (k * lam * t)) +
    k * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η)
theorem highO2CharFPaper_def (k lam : ℝ) (Δψ : ℝ → ℝ) :
    highO2CharFPaper k lam Δψ = fun t s ↦ s * Real.exp (k * lam * t) +
      (1 / 2) * (1 - Real.exp (k * lam * t)) +
      k * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η) := by rfl
@[simp, grind =] theorem highO2CharFPaper_apply (k lam : ℝ) (Δψ : ℝ → ℝ) (t s : ℝ) :
    highO2CharFPaper k lam Δψ t s = s * Real.exp (k * lam * t) +
      (1 / 2) * (1 - Real.exp (k * lam * t)) +
      k * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η) := by rfl

/-- Source-printed spatial inverse `G(t; x)` (`eq:ex2_2`, L863). -/
noncomputable def highO2CharGPaper (k lam : ℝ) (Δψ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  x * Real.exp (-k * lam * t) - (1 / 2) * (Real.exp (-k * lam * t) - 1) -
    k * Real.exp (-k * lam * t) * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η)
theorem highO2CharGPaper_def (k lam : ℝ) (Δψ : ℝ → ℝ) :
    highO2CharGPaper k lam Δψ = fun t x ↦ x * Real.exp (-k * lam * t) -
      (1 / 2) * (Real.exp (-k * lam * t) - 1) -
      k * Real.exp (-k * lam * t) * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η) := by rfl
@[simp, grind =] theorem highO2CharGPaper_apply (k lam : ℝ) (Δψ : ℝ → ℝ) (t x : ℝ) :
    highO2CharGPaper k lam Δψ t x = x * Real.exp (-k * lam * t) -
      (1 / 2) * (Real.exp (-k * lam * t) - 1) -
      k * Real.exp (-k * lam * t) * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η) := by rfl

/-- Source-printed transition wavefront `x*(t)` (`eq:ex2_3`, L864). -/
noncomputable def highO2FrontPaper (k lam : ℝ) (Δψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * (1 - Real.exp (k * lam * t)) + k * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η)
theorem highO2FrontPaper_def (k lam : ℝ) (Δψ : ℝ → ℝ) :
    highO2FrontPaper k lam Δψ = fun t ↦ (1 / 2) * (1 - Real.exp (k * lam * t)) +
      k * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η) := by rfl
@[simp, grind =] theorem highO2FrontPaper_apply (k lam : ℝ) (Δψ : ℝ → ℝ) (t : ℝ) :
    highO2FrontPaper k lam Δψ t = (1 / 2) * (1 - Real.exp (k * lam * t)) +
      k * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η) := by rfl

/-- Source-printed growth kernel `K(η, X)` (L875), omitting `lam` in `(1 / 2) * X ^ 2`. -/
noncomputable def highO2GrowthKPaper (m : ℝ → ℝ) (lam : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (η X : ℝ) : ℝ :=
  m ((1 / 2) * X ^ 2 + (ψ₂ η - ψ₁ η - lam / 2) * X + ψ₁ η)
theorem highO2GrowthKPaper_def (m : ℝ → ℝ) (lam : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    highO2GrowthKPaper m lam ψ₁ ψ₂ =
      fun η X ↦ m ((1 / 2) * X ^ 2 + (ψ₂ η - ψ₁ η - lam / 2) * X + ψ₁ η) := by rfl
@[simp, grind =] theorem highO2GrowthKPaper_apply (m : ℝ → ℝ) (lam : ℝ) (ψ₁ ψ₂ : ℝ → ℝ)
    (η X : ℝ) :
    highO2GrowthKPaper m lam ψ₁ ψ₂ η X =
      m ((1 / 2) * X ^ 2 + (ψ₂ η - ψ₁ η - lam / 2) * X + ψ₁ η) := by rfl

/-- Source-printed cell-density profile `u(x, t)` (L871) evaluated with the printed formulas. -/
noncomputable def highO2ProfilePaper (k lam : ℝ) (m u₀ ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (u₀ (highO2CharGPaper k lam (fun η ↦ ψ₂ η - ψ₁ η) t x) * Real.exp (-k * lam * t) *
    Real.exp (∫ η in (0 : ℝ)..t, highO2GrowthKPaper m lam ψ₁ ψ₂ η (highO2CharFPaper k lam
      (fun η' ↦ ψ₂ η' - ψ₁ η') η (highO2CharGPaper k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x)))) /
    (1 + u₀ (highO2CharGPaper k lam (fun η ↦ ψ₂ η - ψ₁ η) t x) * ∫ η in (0 : ℝ)..t,
      highO2GrowthKPaper m lam ψ₁ ψ₂ η (highO2CharFPaper k lam (fun η' ↦ ψ₂ η' - ψ₁ η') η
        (highO2CharGPaper k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x)) * Real.exp (-k * lam * η) *
        Real.exp (∫ ξ in (0 : ℝ)..η, highO2GrowthKPaper m lam ψ₁ ψ₂ ξ (highO2CharFPaper k lam
          (fun η' ↦ ψ₂ η' - ψ₁ η') ξ (highO2CharGPaper k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x))))
theorem highO2ProfilePaper_def (k lam : ℝ) (m u₀ ψ₁ ψ₂ : ℝ → ℝ) :
    highO2ProfilePaper k lam m u₀ ψ₁ ψ₂ = fun t x ↦
      (u₀ (highO2CharGPaper k lam (fun η ↦ ψ₂ η - ψ₁ η) t x) * Real.exp (-k * lam * t) *
        Real.exp (∫ η in (0 : ℝ)..t, highO2GrowthKPaper m lam ψ₁ ψ₂ η (highO2CharFPaper k lam
          (fun η' ↦ ψ₂ η' - ψ₁ η') η (highO2CharGPaper k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x)))) /
        (1 + u₀ (highO2CharGPaper k lam (fun η ↦ ψ₂ η - ψ₁ η) t x) * ∫ η in (0 : ℝ)..t,
          highO2GrowthKPaper m lam ψ₁ ψ₂ η (highO2CharFPaper k lam (fun η' ↦ ψ₂ η' - ψ₁ η') η
            (highO2CharGPaper k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x)) * Real.exp (-k * lam * η) *
            Real.exp (∫ ξ in (0 : ℝ)..η, highO2GrowthKPaper m lam ψ₁ ψ₂ ξ
              (highO2CharFPaper k lam (fun η' ↦ ψ₂ η' - ψ₁ η') ξ
                (highO2CharGPaper k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x)))) := by rfl
@[simp, grind =] theorem highO2ProfilePaper_apply (k lam : ℝ) (m u₀ ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ) :
    highO2ProfilePaper k lam m u₀ ψ₁ ψ₂ t x =
      (u₀ (highO2CharGPaper k lam (fun η ↦ ψ₂ η - ψ₁ η) t x) * Real.exp (-k * lam * t) *
        Real.exp (∫ η in (0 : ℝ)..t, highO2GrowthKPaper m lam ψ₁ ψ₂ η (highO2CharFPaper k lam
          (fun η' ↦ ψ₂ η' - ψ₁ η') η (highO2CharGPaper k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x)))) /
        (1 + u₀ (highO2CharGPaper k lam (fun η ↦ ψ₂ η - ψ₁ η) t x) * ∫ η in (0 : ℝ)..t,
          highO2GrowthKPaper m lam ψ₁ ψ₂ η (highO2CharFPaper k lam (fun η' ↦ ψ₂ η' - ψ₁ η') η
            (highO2CharGPaper k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x)) * Real.exp (-k * lam * η) *
            Real.exp (∫ ξ in (0 : ℝ)..η, highO2GrowthKPaper m lam ψ₁ ψ₂ ξ
              (highO2CharFPaper k lam (fun η' ↦ ψ₂ η' - ψ₁ η') ξ
                (highO2CharGPaper k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x)))) := by rfl

private lemma mul_integral_exp_neg_eq (a t : ℝ) :
    a * ∫ η in (0 : ℝ)..t, Real.exp (-a * η) = 1 - Real.exp (-a * t) := by
  have hder : ∀ η ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ -Real.exp (-a * τ)) (a * Real.exp (-a * η)) η := fun η _ ↦ by
    have hl : HasDerivAt (fun τ : ℝ ↦ -a * τ) (-a) η := by
      simpa using (hasDerivAt_id η).const_mul (-a)
    simpa [mul_comm] using (hl.exp.fun_neg).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun η ↦ a * Real.exp (-a * η)) volume 0 t :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have hr : -Real.exp (-a * t) - -Real.exp (-a * 0) = 1 - Real.exp (-a * t) := by
    rw [mul_zero, Real.exp_zero]; ring
  exact hftc.trans hr

/-- Equivalence of the exact high-O₂ characteristic map `highO2CharF` with `linearCharMap`. -/
theorem highO2CharF_eq_linearCharMap (k lam : ℝ) {Δψ : ℝ → ℝ} {t : ℝ}
    (hΔ : ContinuousOn Δψ (uIcc (0 : ℝ) t)) (s : ℝ) :
    highO2CharF k lam Δψ t s =
      linearCharMap (fun _ ↦ k * lam) (fun η ↦ k * (Δψ η - lam / 2)) t s := by
  have hsub : (fun η ↦ k * (Δψ η - lam / 2) * Real.exp (∫ ξ in η..t, k * lam)) =
      fun η ↦ k * Δψ η * Real.exp (k * lam * (t - η)) -
        (k * lam / 2) * Real.exp (k * lam * (t - η)) := by
    ext η; rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - η) (k * lam)]; ring
  have hint1 : IntervalIntegrable (fun η ↦ k * Δψ η * Real.exp (k * lam * (t - η))) volume 0 t :=
    ((continuousOn_const.mul hΔ).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).intervalIntegrable
  have hint2 : IntervalIntegrable (fun η ↦ (k * lam / 2) * Real.exp (k * lam * (t - η)))
      volume 0 t :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable 0 t
  have h1 : ∫ η in (0 : ℝ)..t, k * Δψ η * Real.exp (k * lam * (t - η)) =
      k * Real.exp (k * lam * t) * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    rw [show k * lam * (t - η) = k * lam * t + (-k * lam * η) by ring, Real.exp_add]; ring
  have h2 : ∫ η in (0 : ℝ)..t, (k * lam / 2) * Real.exp (k * lam * (t - η)) =
      (1 / 2) * (Real.exp (k * lam * t) - 1) := by
    have hsplit : ∫ η in (0 : ℝ)..t, (k * lam / 2) * Real.exp (k * lam * (t - η)) =
        (1 / 2) * Real.exp (k * lam * t) *
          ((k * lam) * ∫ η in (0 : ℝ)..t, Real.exp (-(k * lam) * η)) := by
      have hcongr : ∫ η in (0 : ℝ)..t, (k * lam / 2) * Real.exp (k * lam * (t - η)) =
          ∫ η in (0 : ℝ)..t,
            ((1 / 2) * Real.exp (k * lam * t) * (k * lam)) * Real.exp (-(k * lam) * η) := by
        refine intervalIntegral.integral_congr fun η _ ↦ ?_
        rw [show k * lam * (t - η) = k * lam * t + -(k * lam) * η by ring, Real.exp_add]; ring
      rw [hcongr, intervalIntegral.integral_const_mul]; ring
    have he : Real.exp (k * lam * t) * Real.exp (-(k * lam) * t) = 1 := by
      rw [← Real.exp_add, show k * lam * t + -(k * lam) * t = 0 by ring, Real.exp_zero]
    rw [hsplit, mul_integral_exp_neg_eq]; linear_combination -(1 / 2 : ℝ) * he
  rw [linearCharMap_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul, hsub,
    intervalIntegral.integral_sub hint1 hint2, h1, h2, highO2CharF_apply]
  ring

/-- Equivalence of the exact high-O₂ spatial inverse `highO2CharG` with `linearCharInv`. -/
theorem highO2CharG_eq_linearCharInv (k lam : ℝ) {Δψ : ℝ → ℝ} {t : ℝ}
    (hΔ : ContinuousOn Δψ (uIcc (0 : ℝ) t)) (x : ℝ) :
    highO2CharG k lam Δψ t x =
      linearCharInv (fun _ ↦ k * lam) (fun η ↦ k * (Δψ η - lam / 2)) t x := by
  have hF0 := (highO2CharF_eq_linearCharMap k lam hΔ 0).symm
  rw [linearCharMap_apply, zero_mul, zero_add] at hF0
  rw [linearCharInv_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    hF0, highO2CharF_apply, highO2CharG_apply, show -(t * (k * lam)) = -k * lam * t by ring]
  have he : Real.exp (k * lam * t) * Real.exp (-k * lam * t) = 1 := by
    rw [← Real.exp_add, show k * lam * t + -k * lam * t = 0 by ring, Real.exp_zero]
  calc x * Real.exp (-k * lam * t) - (1 / 2) * (Real.exp (-k * lam * t) - 1) -
        k * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η)
      = x * Real.exp (-k * lam * t) -
          (1 / 2) * (Real.exp (-k * lam * t) -
            Real.exp (k * lam * t) * Real.exp (-k * lam * t)) -
          k * (Real.exp (k * lam * t) * Real.exp (-k * lam * t)) *
            ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η) := by rw [he, mul_one]
    _ = (x - (0 * Real.exp (k * lam * t) + (1 / 2) * (1 - Real.exp (k * lam * t)) +
          k * Real.exp (k * lam * t) * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η))) *
          Real.exp (-k * lam * t) := by ring

/-- Equivalence of the exact high-O₂ wavefront `highO2Front` with `linearCharFront`. -/
theorem highO2Front_eq_linearCharFront (k lam : ℝ) {Δψ : ℝ → ℝ} {t : ℝ}
    (hΔ : ContinuousOn Δψ (uIcc (0 : ℝ) t)) :
    highO2Front k lam Δψ t =
      linearCharFront (fun _ ↦ k * lam) (fun η ↦ k * (Δψ η - lam / 2)) t := by
  rw [linearCharFront_apply, ← highO2CharF_eq_linearCharMap k lam hΔ 0]; simp

/-- The exact high-O₂ wavefront equals `highO2CharF` evaluated at `s = 0`. -/
theorem highO2Front_eq_highO2CharF_zero (k lam : ℝ) (Δψ : ℝ → ℝ) (t : ℝ) :
    highO2Front k lam Δψ t = highO2CharF k lam Δψ t 0 := by simp

/-- Left inverse identity `G(t; F(t; s)) = s` for exact high-O₂ characteristics. -/
theorem highO2CharG_highO2CharF (k lam : ℝ) (Δψ : ℝ → ℝ) (t s : ℝ) :
    highO2CharG k lam Δψ t (highO2CharF k lam Δψ t s) = s := by
  simp only [highO2CharG_apply, highO2CharF_apply]
  have he : Real.exp (k * lam * t) * Real.exp (-k * lam * t) = 1 := by
    rw [← Real.exp_add, show k * lam * t + -k * lam * t = 0 by ring, Real.exp_zero]
  linear_combination (s - 1 / 2 + k * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η)) * he

/-- Right inverse identity `F(t; G(t; x)) = x` for exact high-O₂ characteristics. -/
theorem highO2CharF_highO2CharG (k lam : ℝ) (Δψ : ℝ → ℝ) (t x : ℝ) :
    highO2CharF k lam Δψ t (highO2CharG k lam Δψ t x) = x := by
  simp only [highO2CharF_apply, highO2CharG_apply]
  have he : Real.exp (-k * lam * t) * Real.exp (k * lam * t) = 1 := by
    rw [← Real.exp_add, show -k * lam * t + k * lam * t = 0 by ring, Real.exp_zero]
  linear_combination (x - 1 / 2) * he

/-- Semigroup pullback `F(η; G(t; x))` expressed via `x - x*(t)` and `x*(η)`. -/
theorem highO2CharF_comp_highO2CharG (k lam : ℝ) (Δψ : ℝ → ℝ) (η t x : ℝ) :
    highO2CharF k lam Δψ η (highO2CharG k lam Δψ t x) =
      Real.exp (k * lam * (η - t)) * (x - highO2Front k lam Δψ t) + highO2Front k lam Δψ η := by
  simp only [highO2CharF_apply, highO2CharG_apply, highO2Front_apply]
  have hed : Real.exp (-k * lam * t) * Real.exp (k * lam * η) = Real.exp (k * lam * (η - t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hep : Real.exp (k * lam * (η - t)) * Real.exp (k * lam * t) = Real.exp (k * lam * η) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (x - 1 / 2) * hed +
    (-(1 / 2) + k * ∫ ξ in (0 : ℝ)..t, Δψ ξ * Real.exp (-k * lam * ξ)) * hep

/-- The source-printed high-O₂ wavefront equals `highO2CharFPaper` evaluated at `s = 0`. -/
theorem highO2FrontPaper_eq_highO2CharFPaper_zero (k lam : ℝ) (Δψ : ℝ → ℝ) (t : ℝ) :
    highO2FrontPaper k lam Δψ t = highO2CharFPaper k lam Δψ t 0 := by simp

/-- Left inverse identity `G_paper(t; F_paper(t; s)) = s` for source-printed formulas. -/
theorem highO2CharGPaper_highO2CharFPaper (k lam : ℝ) (Δψ : ℝ → ℝ) (t s : ℝ) :
    highO2CharGPaper k lam Δψ t (highO2CharFPaper k lam Δψ t s) = s := by
  simp only [highO2CharGPaper_apply, highO2CharFPaper_apply]
  have he : Real.exp (k * lam * t) * Real.exp (-k * lam * t) = 1 := by
    rw [← Real.exp_add, show k * lam * t + -k * lam * t = 0 by ring, Real.exp_zero]
  linear_combination (s - 1 / 2) * he

/-- Right inverse identity `F_paper(t; G_paper(t; x)) = x` for source-printed formulas. -/
theorem highO2CharFPaper_highO2CharGPaper (k lam : ℝ) (Δψ : ℝ → ℝ) (t x : ℝ) :
    highO2CharFPaper k lam Δψ t (highO2CharGPaper k lam Δψ t x) = x := by
  simp only [highO2CharFPaper_apply, highO2CharGPaper_apply]
  have he : Real.exp (-k * lam * t) * Real.exp (k * lam * t) = 1 := by
    rw [← Real.exp_add, show -k * lam * t + k * lam * t = 0 by ring, Real.exp_zero]
  linear_combination (x - 1 / 2 - k * ∫ η in (0 : ℝ)..t, Δψ η * Real.exp (-k * lam * η)) * he

/-- Pullback `F_paper(η; G_paper(t; x))` expressed via `x - x*_paper(t)` and `x*_paper(η)`. -/
theorem highO2CharFPaper_comp_highO2CharGPaper (k lam : ℝ) (Δψ : ℝ → ℝ) (η t x : ℝ) :
    highO2CharFPaper k lam Δψ η (highO2CharGPaper k lam Δψ t x) =
      Real.exp (k * lam * (η - t)) * (x - highO2FrontPaper k lam Δψ t) +
        highO2FrontPaper k lam Δψ η := by
  simp only [highO2CharFPaper_apply, highO2CharGPaper_apply, highO2FrontPaper_apply]
  have hed : Real.exp (-k * lam * t) * Real.exp (k * lam * η) = Real.exp (k * lam * (η - t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hep : Real.exp (k * lam * (η - t)) * Real.exp (k * lam * t) = Real.exp (k * lam * η) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (x - 1 / 2 - k * ∫ ξ in (0 : ℝ)..t, Δψ ξ * Real.exp (-k * lam * ξ)) * hed -
    (1 / 2) * hep

/-- Derivation of `highO2Profile` (L871) from `charDensitySol` (`eq:u_sol`). -/
theorem highO2Profile_eq_charDensitySol (k lam : ℝ) (m u₀ ψ₁ ψ₂ : ℝ → ℝ) (t x : ℝ)
    (hq : ContinuousOn (fun η ↦ highO2GrowthK m lam ψ₁ ψ₂ η
      (highO2CharF k lam (fun η' ↦ ψ₂ η' - ψ₁ η') η
        (highO2CharG k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x))) (uIcc (0 : ℝ) t)) :
    charDensitySol (u₀ (highO2CharG k lam (fun η ↦ ψ₂ η - ψ₁ η) t x))
        (fun η ↦ highO2GrowthK m lam ψ₁ ψ₂ η (highO2CharF k lam (fun η' ↦ ψ₂ η' - ψ₁ η') η
          (highO2CharG k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x)) - k * lam)
        (fun η ↦ highO2GrowthK m lam ψ₁ ψ₂ η (highO2CharF k lam (fun η' ↦ ψ₂ η' - ψ₁ η') η
          (highO2CharG k lam (fun η' ↦ ψ₂ η' - ψ₁ η') t x))) t =
      highO2Profile k lam m u₀ ψ₁ ψ₂ t x := by
  let Δψ := fun η ↦ ψ₂ η - ψ₁ η
  let s := highO2CharG k lam Δψ t x
  let q : ℝ → ℝ := fun η ↦ highO2GrowthK m lam ψ₁ ψ₂ η (highO2CharF k lam Δψ η s)
  have hint_eq : ∀ η ∈ uIcc (0 : ℝ) t,
      ∫ ξ in (0 : ℝ)..η, (q ξ - k * lam) = (∫ ξ in (0 : ℝ)..η, q ξ) - k * lam * η := by
    intro η hη
    have hi : IntervalIntegrable q volume 0 η :=
      (hq.mono ((convex_uIcc (0 : ℝ) t).ordConnected.uIcc_subset
        left_mem_uIcc hη)).intervalIntegrable
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hcongr : ∫ η in (0 : ℝ)..t, q η * Real.exp (∫ ξ in (0 : ℝ)..η, (q ξ - k * lam)) =
      ∫ η in (0 : ℝ)..t, q η * Real.exp (-k * lam * η) * Real.exp (∫ ξ in (0 : ℝ)..η, q ξ) := by
    refine intervalIntegral.integral_congr fun η hη ↦ ?_
    rw [hint_eq η hη, sub_eq_add_neg, Real.exp_add]; ring_nf
  simp only [charDensitySol_apply, highO2Profile_apply]
  change u₀ s * Real.exp (∫ ξ in (0 : ℝ)..t, (q ξ - k * lam)) /
      (1 + u₀ s * ∫ η in (0 : ℝ)..t, q η * Real.exp (∫ ξ in (0 : ℝ)..η, (q ξ - k * lam))) =
    u₀ s * Real.exp (-k * lam * t) * Real.exp (∫ η in (0 : ℝ)..t, q η) /
      (1 + u₀ s * ∫ η in (0 : ℝ)..t,
        q η * Real.exp (-k * lam * η) * Real.exp (∫ ξ in (0 : ℝ)..η, q ξ))
  rw [hint_eq t right_mem_uIcc, sub_eq_add_neg, Real.exp_add, hcongr,
    show -k * lam * t = -(k * lam * t) by ring]; ring

/-- Time derivative of the exact high-O₂ characteristic map `highO2CharF`. -/
theorem hasDerivAt_highO2CharF_time (k lam : ℝ) {Δψ : ℝ → ℝ} (hΔ : Continuous Δψ) (t s : ℝ) :
    HasDerivAt (fun τ ↦ highO2CharF k lam Δψ τ s)
      (k * lam * highO2CharF k lam Δψ t s + k * (Δψ t - lam / 2)) t := by
  let glin : ℝ → ℝ := fun η ↦ k * (Δψ η - lam / 2)
  have hfun : (fun τ ↦ highO2CharF k lam Δψ τ s) =
      fun τ ↦ linearCharMap (fun _ ↦ k * lam) glin τ s :=
    funext fun τ ↦ highO2CharF_eq_linearCharMap k lam hΔ.continuousOn s
  rw [hfun]
  have hg : Continuous glin := continuous_const.mul (hΔ.sub continuous_const)
  refine (hasDerivAt_linearCharMap_time continuous_const hg t s).congr_deriv ?_
  rw [← highO2CharF_eq_linearCharMap k lam hΔ.continuousOn s]

/-- Time derivative of the source-printed high-O₂ wavefront `highO2FrontPaper` (`eq:ex2_3`). -/
theorem hasDerivAt_highO2FrontPaper (k lam : ℝ) {Δψ : ℝ → ℝ} (hΔ : Continuous Δψ) (t : ℝ) :
    HasDerivAt (highO2FrontPaper k lam Δψ)
      (-1 / 2 * k * lam * Real.exp (k * lam * t) + k * Δψ t * Real.exp (-k * lam * t)) t := by
  have hE : HasDerivAt (fun τ ↦ Real.exp (k * lam * τ)) (k * lam * Real.exp (k * lam * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (k * lam)).exp
  have hI_cont : Continuous (fun η ↦ Δψ η * Real.exp (-k * lam * η)) :=
    hΔ.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hI : HasDerivAt (fun τ ↦ ∫ η in (0 : ℝ)..τ, Δψ η * Real.exp (-k * lam * η))
      (Δψ t * Real.exp (-k * lam * t)) t := (hI_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h1 : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (1 - Real.exp (k * lam * τ)))
      ((1 / 2 : ℝ) * (0 - k * lam * Real.exp (k * lam * t))) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub hE).const_mul (1 / 2 : ℝ)
  refine (h1.fun_add (hI.const_mul k)).congr_deriv ?_
  ring

/-- `highO2FrontPaper` (`eq:ex2_3`) fails the characteristic ODE `d/dt x* = k lam x* +
k (Δψ - lam / 2)` for `ψ₁ = 0`, `ψ₂ = 1`, `k = 1`, `lam > 0`, `t > 0`. -/
theorem highO2FrontPaper_fails_charODE {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    deriv (highO2FrontPaper 1 lam (fun _ ↦ 1)) t ≠
      1 * lam * highO2FrontPaper 1 lam (fun _ ↦ 1) t + 1 * (1 - lam / 2) := by
  have hder := (hasDerivAt_highO2FrontPaper 1 lam (Δψ := fun _ ↦ 1) continuous_const t).deriv
  have hlt : Real.exp (-lam * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hgt : 1 < Real.exp (lam * t) := Real.one_lt_exp_iff.mpr (by nlinarith)
  rw [hder]; intro heq
  simp only [highO2FrontPaper_apply, one_mul, mul_one] at heq
  have hneg : (-1 : ℝ) * lam = -lam := by ring
  rw [hneg] at heq
  have heq' : -1 / 2 * lam * Real.exp (lam * t) + Real.exp (-lam * t) =
      1 / 2 * lam * (1 - Real.exp (lam * t)) +
        (lam * ∫ η in (0 : ℝ)..t, Real.exp (-lam * η)) + (1 - lam / 2) := by
    linarith [heq]
  rw [mul_integral_exp_neg_eq lam t] at heq'
  have heq'' : Real.exp (-lam * t) = 1 - Real.exp (-lam * t) + 1 := by linarith
  linarith

/-! #### Quadratic decompositions and small-`λ` expansions (L882–891) -/

/-- Exact linear-term coefficient `c₁` for `k = 1, m = id, ψ₁ = 0`. -/
noncomputable def highO2ExactC1 (lam : ℝ) (ψ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ η in (0 : ℝ)..t, Real.exp (lam * (η - t)) * (lam * highO2Front 1 lam ψ₂ η + (ψ₂ η - lam / 2))
theorem highO2ExactC1_def (lam : ℝ) (ψ₂ : ℝ → ℝ) :
    highO2ExactC1 lam ψ₂ = fun t ↦ ∫ η in (0 : ℝ)..t,
      Real.exp (lam * (η - t)) * (lam * highO2Front 1 lam ψ₂ η + (ψ₂ η - lam / 2)) := by rfl
@[simp, grind =] theorem highO2ExactC1_apply (lam : ℝ) (ψ₂ : ℝ → ℝ) (t : ℝ) :
    highO2ExactC1 lam ψ₂ t = ∫ η in (0 : ℝ)..t,
      Real.exp (lam * (η - t)) * (lam * highO2Front 1 lam ψ₂ η + (ψ₂ η - lam / 2)) := by rfl

/-- Exact constant-term coefficient `c₀` for `k = 1, m = id, ψ₁ = 0`. -/
noncomputable def highO2ExactC0 (lam : ℝ) (ψ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ η in (0 : ℝ)..t,
    ((lam / 2) * (highO2Front 1 lam ψ₂ η) ^ 2 + (ψ₂ η - lam / 2) * highO2Front 1 lam ψ₂ η)
theorem highO2ExactC0_def (lam : ℝ) (ψ₂ : ℝ → ℝ) :
    highO2ExactC0 lam ψ₂ = fun t ↦ ∫ η in (0 : ℝ)..t,
      ((lam / 2) * (highO2Front 1 lam ψ₂ η) ^ 2 +
        (ψ₂ η - lam / 2) * highO2Front 1 lam ψ₂ η) := by rfl
@[simp, grind =] theorem highO2ExactC0_apply (lam : ℝ) (ψ₂ : ℝ → ℝ) (t : ℝ) :
    highO2ExactC0 lam ψ₂ t = ∫ η in (0 : ℝ)..t,
      ((lam / 2) * (highO2Front 1 lam ψ₂ η) ^ 2 +
        (ψ₂ η - lam / 2) * highO2Front 1 lam ψ₂ η) := by rfl

/-- Printed linear coefficient `h₁(t, λ)` (L882–887) for `k = 1, m = id, ψ₁ = 0`. -/
noncomputable def highO2PaperH1 (lam : ℝ) (ψ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  3 * ∫ η in (0 : ℝ)..t,
    Real.exp (lam * (η - t)) * (highO2FrontPaper 1 lam ψ₂ η + (ψ₂ η - lam / 2))
theorem highO2PaperH1_def (lam : ℝ) (ψ₂ : ℝ → ℝ) :
    highO2PaperH1 lam ψ₂ = fun t ↦ 3 * ∫ η in (0 : ℝ)..t,
      Real.exp (lam * (η - t)) * (highO2FrontPaper 1 lam ψ₂ η + (ψ₂ η - lam / 2)) := by rfl
@[simp, grind =] theorem highO2PaperH1_apply (lam : ℝ) (ψ₂ : ℝ → ℝ) (t : ℝ) :
    highO2PaperH1 lam ψ₂ t = 3 * ∫ η in (0 : ℝ)..t,
      Real.exp (lam * (η - t)) * (highO2FrontPaper 1 lam ψ₂ η + (ψ₂ η - lam / 2)) := by rfl

/-- Printed constant coefficient `h₂(t, λ)` (L882, L889–891) for `k = 1, m = id, ψ₁ = 0`. -/
noncomputable def highO2PaperH2 (lam : ℝ) (ψ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ η in (0 : ℝ)..t,
    ((1 / 2) * (highO2FrontPaper 1 lam ψ₂ η) ^ 2 + (ψ₂ η - lam / 2) * highO2FrontPaper 1 lam ψ₂ η)
theorem highO2PaperH2_def (lam : ℝ) (ψ₂ : ℝ → ℝ) :
    highO2PaperH2 lam ψ₂ = fun t ↦ ∫ η in (0 : ℝ)..t,
      ((1 / 2) * (highO2FrontPaper 1 lam ψ₂ η) ^ 2 +
        (ψ₂ η - lam / 2) * highO2FrontPaper 1 lam ψ₂ η) := by rfl
@[simp, grind =] theorem highO2PaperH2_apply (lam : ℝ) (ψ₂ : ℝ → ℝ) (t : ℝ) :
    highO2PaperH2 lam ψ₂ t = ∫ η in (0 : ℝ)..t,
      ((1 / 2) * (highO2FrontPaper 1 lam ψ₂ η) ^ 2 +
        (ψ₂ η - lam / 2) * highO2FrontPaper 1 lam ψ₂ η) := by rfl

private lemma continuousOn_highO2Front {lam : ℝ} {ψ₂ : ℝ → ℝ} {t : ℝ}
    (hψ₂ : ContinuousOn ψ₂ (uIcc (0 : ℝ) t)) :
    ContinuousOn (highO2Front 1 lam ψ₂) (uIcc (0 : ℝ) t) := by
  have hi : ContinuousOn (fun η ↦ ∫ ξ in (0 : ℝ)..η, ψ₂ ξ * Real.exp (-1 * lam * ξ))
      (uIcc (0 : ℝ) t) :=
    continuousOn_primitive_uIcc (hψ₂.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn)
  have hexp : ContinuousOn (fun η ↦ Real.exp (1 * lam * η)) (uIcc (0 : ℝ) t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  exact ((continuousOn_const.mul (continuousOn_const.sub hexp)).add
    ((continuousOn_const.mul hexp).mul hi)).congr fun η _ ↦ (highO2Front_apply 1 lam ψ₂ η).symm

private lemma continuousOn_highO2FrontPaper {lam : ℝ} {ψ₂ : ℝ → ℝ} {t : ℝ}
    (hψ₂ : ContinuousOn ψ₂ (uIcc (0 : ℝ) t)) :
    ContinuousOn (highO2FrontPaper 1 lam ψ₂) (uIcc (0 : ℝ) t) := by
  have hi : ContinuousOn (fun η ↦ ∫ ξ in (0 : ℝ)..η, ψ₂ ξ * Real.exp (-1 * lam * ξ))
      (uIcc (0 : ℝ) t) :=
    continuousOn_primitive_uIcc (hψ₂.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn)
  have hexp : ContinuousOn (fun η ↦ Real.exp (1 * lam * η)) (uIcc (0 : ℝ) t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  exact ((continuousOn_const.mul (continuousOn_const.sub hexp)).add
    (continuousOn_const.mul hi)).congr fun η _ ↦ (highO2FrontPaper_apply 1 lam ψ₂ η).symm

private lemma integral_exp_sub_end (a t : ℝ) :
    ∫ η in (0 : ℝ)..t, Real.exp (a * (η - t)) =
      Real.exp (-a * t) * ∫ η in (0 : ℝ)..t, Real.exp (a * η) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  rw [show a * (η - t) = -a * t + a * η by ring, Real.exp_add]

private lemma integral_half_exp_two_eq (lam t : ℝ) :
    (1 / 2) * Real.exp (-2 * lam * t) *
      (lam * ∫ η in (0 : ℝ)..t, Real.exp (2 * lam * η)) =
      (1 - Real.exp (-2 * lam * t)) / 4 := by
  have he : -2 * lam * ∫ η in (0 : ℝ)..t, Real.exp (2 * lam * η) =
      1 - Real.exp (2 * lam * t) := by
    have h := mul_integral_exp_neg_eq (-2 * lam) t
    rw [show -(-2 * lam) = 2 * lam by ring] at h
    exact h
  have he0 : Real.exp (-2 * lam * t) * Real.exp (2 * lam * t) = 1 := by
    rw [← Real.exp_add, show -2 * lam * t + 2 * lam * t = 0 by ring, Real.exp_zero]
  have hid : (1 / 2) * Real.exp (-2 * lam * t) * (lam * ∫ η in (0 : ℝ)..t, Real.exp (2 * lam * η)) =
      -(1 / 4) * Real.exp (-2 * lam * t) * (-2 * lam * ∫ η in (0 : ℝ)..t, Real.exp (2 * lam * η)) :=
    by ring
  rw [hid, he]; linear_combination (1 / 4 : ℝ) * he0

/-- Exact quadratic decomposition of `∫₀ᵗ K(η, F(η; G(t; x))) dη` in `x - x*(t)` for the
repaired high-O₂ model (`k = 1, m = id, ψ₁ = 0`). -/
theorem integral_highO2GrowthK_exact_eq (lam : ℝ) {ψ₂ : ℝ → ℝ} {t x : ℝ}
    (hψ₂ : ContinuousOn ψ₂ (uIcc (0 : ℝ) t)) :
    ∫ η in (0 : ℝ)..t, highO2GrowthK id lam 0 ψ₂ η
        (highO2CharF 1 lam ψ₂ η (highO2CharG 1 lam ψ₂ t x)) =
      ((1 - Real.exp (-2 * lam * t)) / 4) * (x - highO2Front 1 lam ψ₂ t) ^ 2 +
        highO2ExactC1 lam ψ₂ t * (x - highO2Front 1 lam ψ₂ t) + highO2ExactC0 lam ψ₂ t := by
  set Y := x - highO2Front 1 lam ψ₂ t
  have hfront := continuousOn_highO2Front (lam := lam) hψ₂
  have hcomp : ∀ η, highO2CharF 1 lam ψ₂ η (highO2CharG 1 lam ψ₂ t x) =
      Real.exp (lam * (η - t)) * Y + highO2Front 1 lam ψ₂ η := fun η ↦ by
    simpa [one_mul, Y] using highO2CharF_comp_highO2CharG 1 lam ψ₂ η t x
  have heq : (fun η ↦ highO2GrowthK id lam 0 ψ₂ η
      (highO2CharF 1 lam ψ₂ η (highO2CharG 1 lam ψ₂ t x))) =
      fun η ↦ ((lam / 2) * Real.exp (2 * lam * (η - t))) * Y ^ 2 +
        (Real.exp (lam * (η - t)) * (lam * highO2Front 1 lam ψ₂ η + (ψ₂ η - lam / 2))) * Y +
        ((lam / 2) * (highO2Front 1 lam ψ₂ η) ^ 2 + (ψ₂ η - lam / 2) * highO2Front 1 lam ψ₂ η) := by
    ext η; rw [highO2GrowthK_eq, hcomp η]
    have h2 : (Real.exp (lam * (η - t))) ^ 2 = Real.exp (2 * lam * (η - t)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    simp only [id, Pi.zero_apply, sub_zero, add_zero]
    linear_combination (lam / 2) * Y ^ 2 * h2
  have hi2 : IntervalIntegrable (fun η ↦ (lam / 2) * Real.exp (2 * lam * (η - t)) * Y ^ 2)
      volume 0 t :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).mul
      continuous_const).intervalIntegrable 0 t
  have hi1 : IntervalIntegrable (fun η ↦
      Real.exp (lam * (η - t)) * (lam * highO2Front 1 lam ψ₂ η + (ψ₂ η - lam / 2)) * Y)
      volume 0 t :=
    (((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
      ((continuousOn_const.mul hfront).add (hψ₂.sub continuousOn_const))).mul
      continuousOn_const).intervalIntegrable
  have hi0 : IntervalIntegrable (fun η ↦
      (lam / 2) * (highO2Front 1 lam ψ₂ η) ^ 2 + (ψ₂ η - lam / 2) * highO2Front 1 lam ψ₂ η)
      volume 0 t :=
    ((continuousOn_const.mul (hfront.pow 2)).add
      ((hψ₂.sub continuousOn_const).mul hfront)).intervalIntegrable
  rw [heq, intervalIntegral.integral_add (hi2.add hi1) hi0, intervalIntegral.integral_add hi2 hi1,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, integral_exp_sub_end (2 * lam) t,
    show -(2 * lam) * t = -2 * lam * t by ring,
    show (lam / 2) * (Real.exp (-2 * lam * t) * ∫ η in (0 : ℝ)..t, Real.exp (2 * lam * η)) =
      (1 / 2) * Real.exp (-2 * lam * t) * (lam * ∫ η in (0 : ℝ)..t, Real.exp (2 * lam * η)) by ring,
    integral_half_exp_two_eq]
  simp [highO2ExactC1_apply, highO2ExactC0_apply, Y]

/-- Exact quadratic decomposition of `∫₀ᵗ K_paper(η, F_paper(η; G_paper(t; x))) dη` in
`x - x*_paper(t)` (L882) for `lam ≠ 0`, `k = 1, m = id, ψ₁ = 0`. -/
theorem integral_highO2GrowthKPaper_eq {lam : ℝ} (hlam : lam ≠ 0) {ψ₂ : ℝ → ℝ} {t x : ℝ}
    (hψ₂ : ContinuousOn ψ₂ (uIcc (0 : ℝ) t)) :
    ∫ η in (0 : ℝ)..t, highO2GrowthKPaper id lam 0 ψ₂ η
        (highO2CharFPaper 1 lam ψ₂ η (highO2CharGPaper 1 lam ψ₂ t x)) =
      ((1 - Real.exp (-2 * lam * t)) / (4 * lam)) * (x - highO2FrontPaper 1 lam ψ₂ t) ^ 2 +
        (1 / 3) * highO2PaperH1 lam ψ₂ t * (x - highO2FrontPaper 1 lam ψ₂ t) +
        highO2PaperH2 lam ψ₂ t := by
  set Y := x - highO2FrontPaper 1 lam ψ₂ t
  have hfront := continuousOn_highO2FrontPaper (lam := lam) hψ₂
  have hcomp : ∀ η, highO2CharFPaper 1 lam ψ₂ η (highO2CharGPaper 1 lam ψ₂ t x) =
      Real.exp (lam * (η - t)) * Y + highO2FrontPaper 1 lam ψ₂ η := fun η ↦ by
    simpa [one_mul, Y] using highO2CharFPaper_comp_highO2CharGPaper 1 lam ψ₂ η t x
  have heq : (fun η ↦ highO2GrowthKPaper id lam 0 ψ₂ η
      (highO2CharFPaper 1 lam ψ₂ η (highO2CharGPaper 1 lam ψ₂ t x))) =
      fun η ↦ ((1 / 2) * Real.exp (2 * lam * (η - t))) * Y ^ 2 +
        (Real.exp (lam * (η - t)) * (highO2FrontPaper 1 lam ψ₂ η + (ψ₂ η - lam / 2))) * Y +
        ((1 / 2) * (highO2FrontPaper 1 lam ψ₂ η) ^ 2 +
          (ψ₂ η - lam / 2) * highO2FrontPaper 1 lam ψ₂ η) := by
    ext η; rw [highO2GrowthKPaper_apply, hcomp η]
    have h2 : (Real.exp (lam * (η - t))) ^ 2 = Real.exp (2 * lam * (η - t)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    simp only [id, Pi.zero_apply, sub_zero, add_zero]
    linear_combination (1 / 2) * Y ^ 2 * h2
  have hi2 : IntervalIntegrable (fun η ↦ (1 / 2) * Real.exp (2 * lam * (η - t)) * Y ^ 2)
      volume 0 t :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).mul
      continuous_const).intervalIntegrable 0 t
  have hi1 : IntervalIntegrable (fun η ↦
      Real.exp (lam * (η - t)) * (highO2FrontPaper 1 lam ψ₂ η + (ψ₂ η - lam / 2)) * Y)
      volume 0 t :=
    (((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
      (hfront.add (hψ₂.sub continuousOn_const))).mul continuousOn_const).intervalIntegrable
  have hi0 : IntervalIntegrable (fun η ↦
      (1 / 2) * (highO2FrontPaper 1 lam ψ₂ η) ^ 2 +
        (ψ₂ η - lam / 2) * highO2FrontPaper 1 lam ψ₂ η) volume 0 t :=
    ((continuousOn_const.mul (hfront.pow 2)).add
      ((hψ₂.sub continuousOn_const).mul hfront)).intervalIntegrable
  rw [heq, intervalIntegral.integral_add (hi2.add hi1) hi0, intervalIntegral.integral_add hi2 hi1,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, integral_exp_sub_end (2 * lam) t,
    show -(2 * lam) * t = -2 * lam * t by ring]
  have hc2 : (1 / 2) * (Real.exp (-2 * lam * t) * ∫ η in (0 : ℝ)..t, Real.exp (2 * lam * η)) =
      (1 - Real.exp (-2 * lam * t)) / (4 * lam) := by
    have hmul := integral_half_exp_two_eq lam t
    calc (1 / 2) * (Real.exp (-2 * lam * t) * ∫ η in (0 : ℝ)..t, Real.exp (2 * lam * η))
        = ((1 / 2) * Real.exp (-2 * lam * t) *
            (lam * ∫ η in (0 : ℝ)..t, Real.exp (2 * lam * η))) / lam := by field_simp [hlam]
      _ = (1 - Real.exp (-2 * lam * t)) / (4 * lam) := by rw [hmul]; field_simp [hlam]
  rw [hc2]; simp only [highO2PaperH1_apply, highO2PaperH2_apply, Y]; ring

/-- `O(u₀²)` asymptotic profile for the exact repaired high-O₂ model (`k = 1, m = id, ψ₁ = 0`). -/
theorem highO2Profile_small_u0_isBigO (lam : ℝ) {ψ₂ : ℝ → ℝ} {t x : ℝ}
    (hψ₂ : ContinuousOn ψ₂ (uIcc (0 : ℝ) t)) :
    (fun u₀ : ℝ ↦
        highO2Profile 1 lam id (fun _ ↦ u₀) 0 ψ₂ t x -
          u₀ * Real.exp (-lam * t) * Real.exp
            (((1 - Real.exp (-2 * lam * t)) / 4) * (x - highO2Front 1 lam ψ₂ t) ^ 2 +
              highO2ExactC1 lam ψ₂ t * (x - highO2Front 1 lam ψ₂ t) +
              highO2ExactC0 lam ψ₂ t)) =O[𝓝 (0 : ℝ)] (fun u₀ ↦ u₀ ^ 2) := by
  have hint := integral_highO2GrowthK_exact_eq lam hψ₂ (x := x)
  have hpi : (fun η ↦ ψ₂ η - (0 : ℝ → ℝ) η) = ψ₂ := by ext η; simp
  set E := Real.exp (-lam * t) * Real.exp
    (((1 - Real.exp (-2 * lam * t)) / 4) * (x - highO2Front 1 lam ψ₂ t) ^ 2 +
      highO2ExactC1 lam ψ₂ t * (x - highO2Front 1 lam ψ₂ t) + highO2ExactC0 lam ψ₂ t)
  set J := ∫ η in (0 : ℝ)..t, highO2GrowthK id lam 0 ψ₂ η
    (highO2CharF 1 lam ψ₂ η (highO2CharG 1 lam ψ₂ t x)) * Real.exp (-1 * lam * η) *
    Real.exp (∫ ξ in (0 : ℝ)..η, highO2GrowthK id lam 0 ψ₂ ξ
      (highO2CharF 1 lam ψ₂ ξ (highO2CharG 1 lam ψ₂ t x)))
  have hprof : ∀ u₀, highO2Profile 1 lam id (fun _ ↦ u₀) 0 ψ₂ t x = u₀ * E / (1 + u₀ * J) :=
    fun u₀ ↦ by
      simp only [highO2Profile_apply, hpi, neg_mul, one_mul, hint, E, J]
      rw [show -(lam * t) = -lam * t by ring]
      ring
  have hrew : (fun u₀ : ℝ ↦
      highO2Profile 1 lam id (fun _ ↦ u₀) 0 ψ₂ t x -
        u₀ * Real.exp (-lam * t) * Real.exp
          (((1 - Real.exp (-2 * lam * t)) / 4) * (x - highO2Front 1 lam ψ₂ t) ^ 2 +
            highO2ExactC1 lam ψ₂ t * (x - highO2Front 1 lam ψ₂ t) +
            highO2ExactC0 lam ψ₂ t)) =
      fun u₀ : ℝ ↦ u₀ * E / (1 + u₀ * J) - u₀ * E := by
    ext u₀; rw [hprof u₀]; dsimp [E]; ring
  rw [hrew]
  exact (small_u0_approx_isBigO E J).1

/-- `O(u₀²)` asymptotic profile (L882) for the printed high-O₂ model (`lam ≠ 0`). -/
theorem highO2ProfilePaper_small_u0_isBigO {lam : ℝ} (hlam : lam ≠ 0) {ψ₂ : ℝ → ℝ} {t x : ℝ}
    (hψ₂ : ContinuousOn ψ₂ (uIcc (0 : ℝ) t)) :
    (fun u₀ : ℝ ↦
        highO2ProfilePaper 1 lam id (fun _ ↦ u₀) 0 ψ₂ t x -
          u₀ * Real.exp (-lam * t) * Real.exp
            (((1 - Real.exp (-2 * lam * t)) / (4 * lam)) * (x - highO2FrontPaper 1 lam ψ₂ t) ^ 2 +
              (1 / 3) * highO2PaperH1 lam ψ₂ t * (x - highO2FrontPaper 1 lam ψ₂ t) +
              highO2PaperH2 lam ψ₂ t)) =O[𝓝 (0 : ℝ)] (fun u₀ ↦ u₀ ^ 2) := by
  have hint := integral_highO2GrowthKPaper_eq hlam hψ₂ (x := x)
  have hpi : (fun η ↦ ψ₂ η - (0 : ℝ → ℝ) η) = ψ₂ := by ext η; simp
  set E := Real.exp (-lam * t) * Real.exp
    (((1 - Real.exp (-2 * lam * t)) / (4 * lam)) * (x - highO2FrontPaper 1 lam ψ₂ t) ^ 2 +
      (1 / 3) * highO2PaperH1 lam ψ₂ t * (x - highO2FrontPaper 1 lam ψ₂ t) +
      highO2PaperH2 lam ψ₂ t)
  set J := ∫ η in (0 : ℝ)..t, highO2GrowthKPaper id lam 0 ψ₂ η
    (highO2CharFPaper 1 lam ψ₂ η (highO2CharGPaper 1 lam ψ₂ t x)) * Real.exp (-1 * lam * η) *
    Real.exp (∫ ξ in (0 : ℝ)..η, highO2GrowthKPaper id lam 0 ψ₂ ξ
      (highO2CharFPaper 1 lam ψ₂ ξ (highO2CharGPaper 1 lam ψ₂ t x)))
  have hprof : ∀ u₀, highO2ProfilePaper 1 lam id (fun _ ↦ u₀) 0 ψ₂ t x = u₀ * E / (1 + u₀ * J) :=
    fun u₀ ↦ by
      simp only [highO2ProfilePaper_apply, hpi, neg_mul, one_mul, hint, E, J]
      rw [show -(lam * t) = -lam * t by ring]
      ring
  have hrew : (fun u₀ : ℝ ↦
      highO2ProfilePaper 1 lam id (fun _ ↦ u₀) 0 ψ₂ t x -
        u₀ * Real.exp (-lam * t) * Real.exp
          (((1 - Real.exp (-2 * lam * t)) / (4 * lam)) * (x - highO2FrontPaper 1 lam ψ₂ t) ^ 2 +
            (1 / 3) * highO2PaperH1 lam ψ₂ t * (x - highO2FrontPaper 1 lam ψ₂ t) +
            highO2PaperH2 lam ψ₂ t)) =
      fun u₀ : ℝ ↦ u₀ * E / (1 + u₀ * J) - u₀ * E := by
    ext u₀; rw [hprof u₀]; dsimp [E]; ring
  rw [hrew]
  exact (small_u0_approx_isBigO E J).1


end HighO2Model

end Papers.arxiv_2210_14217
