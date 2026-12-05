module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, Chengxia Lei, "Prey-Predator
   models on graphs", arXiv:2210.04507, https://arxiv.org/abs/2210.04507. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lotka-Volterra Steady State, Volterra Energy, and Barbalat Convergence

This module formalizes under standard Lean axioms the algebraic equilibrium analysis, Volterra
Lyapunov energy estimates, reaction dissipation identity, and one-dimensional Barbalat-type
asymptotic vanishing theorem used in the global stability proof for diffusive Lotka-Volterra
prey-predator models on graphs.

## Main declarations

- `Papers.arxiv_2210_04507.eqPrey`, `Papers.arxiv_2210_04507.eqPred`: positive constant
  steady-state coordinates `(e, g)` under the coexistence regime `a₁ / c₁ > a₂ / c₂`.
- `Papers.arxiv_2210_04507.eqPrey_pos`, `Papers.arxiv_2210_04507.eqPred_pos`,
  `Papers.arxiv_2210_04507.eqPrey_eqPred_reaction_prey`,
  `Papers.arxiv_2210_04507.eqPrey_eqPred_reaction_pred`,
  `Papers.arxiv_2210_04507.eqPrey_eqPred_unique_of_pos`: positivity, steady-state reaction
  identities, and uniqueness of `(e, g)` among positive solutions of the algebraic Lotka-Volterra
  steady-state equations.
- `Papers.arxiv_2210_04507.volterraEnergy`, `Papers.arxiv_2210_04507.volterraEnergy_ge_eq`,
  `Papers.arxiv_2210_04507.hasDerivAt_volterraEnergy`: Volterra Lyapunov integrand, global
  minimum property at `(e, g)`, and time-derivative formula along positive differentiable curves.
- `Papers.arxiv_2210_04507.lotkaVolterra_reaction_dissipation`: exact quadratic reaction
  dissipation identity along the Volterra Lyapunov weights.
- `Papers.arxiv_2210_04507.tendsto_zero_of_lyapunov_dissipation`: Barbalat-type asymptotic
  vanishing of a nonnegative function whose derivative is bounded above and which is dominated by
  the negative derivative of a lower-bounded Lyapunov function.

## Source correspondence

- Yuanyang Hu and Chengxia Lei, *Prey-Predator models on graphs*, `arXiv:2210.04507`:
  - Introduction: positive constant equilibrium `(e, g)` under `a₁ / c₁ > a₂ / c₂`.
  - Energy method section: Volterra Lyapunov integrand `E(u₁, u₂)`, lower bound
    `E(u₁, u₂) ≥ E(e, g)`, reaction dissipation identity, and Barbalat-type convergence
    `F(t) → 0` as `t → +∞`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04507

/-! ### Positive constant steady state -/

/-- Positive constant prey steady-state coordinate for the Lotka-Volterra system. -/
noncomputable def eqPrey (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) : ℝ :=
  (a₁ * c₂ - c₁ * a₂) / (b₁ * c₂ + c₁ * b₂)

/-- Positive constant predator steady-state coordinate for the Lotka-Volterra system. -/
noncomputable def eqPred (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) : ℝ :=
  (b₁ * a₂ + a₁ * b₂) / (b₁ * c₂ + c₁ * b₂)

/-- Unfolding lemma for `eqPrey`. -/
theorem eqPrey_def (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) :
    eqPrey a₁ a₂ b₁ b₂ c₁ c₂ = (a₁ * c₂ - c₁ * a₂) / (b₁ * c₂ + c₁ * b₂) :=
  rfl

/-- Unfolding lemma for `eqPred`. -/
theorem eqPred_def (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) :
    eqPred a₁ a₂ b₁ b₂ c₁ c₂ = (b₁ * a₂ + a₁ * b₂) / (b₁ * c₂ + c₁ * b₂) :=
  rfl

/-- Positivity of the constant prey steady-state coordinate under `a₁ / c₁ > a₂ / c₂`. -/
theorem eqPrey_pos {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcoex : a₂ / c₂ < a₁ / c₁) :
    0 < eqPrey a₁ a₂ b₁ b₂ c₁ c₂ := by
  have hmul : a₂ * c₁ < a₁ * c₂ := (div_lt_div_iff₀ hc₂ hc₁).mp hcoex
  have hnum : 0 < a₁ * c₂ - c₁ * a₂ := by linarith
  have hden : 0 < b₁ * c₂ + c₁ * b₂ := by positivity
  exact div_pos hnum hden

/-- Positivity of the constant predator steady-state coordinate for positive parameters. -/
theorem eqPred_pos {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < eqPred a₁ a₂ b₁ b₂ c₁ c₂ := by
  rw [eqPred]
  positivity

/-- First algebraic steady-state reaction equation satisfied by `(eqPrey, eqPred)`. -/
theorem eqPrey_eqPred_reaction_prey {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    a₁ - b₁ * eqPrey a₁ a₂ b₁ b₂ c₁ c₂ - c₁ * eqPred a₁ a₂ b₁ b₂ c₁ c₂ = 0 := by
  have hden : b₁ * c₂ + c₁ * b₂ ≠ 0 := by positivity
  simp only [eqPrey, eqPred]
  field_simp
  ring

/-- Second algebraic steady-state reaction equation satisfied by `(eqPrey, eqPred)`. -/
theorem eqPrey_eqPred_reaction_pred {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    a₂ + b₂ * eqPrey a₁ a₂ b₁ b₂ c₁ c₂ - c₂ * eqPred a₁ a₂ b₁ b₂ c₁ c₂ = 0 := by
  have hden : b₁ * c₂ + c₁ * b₂ ≠ 0 := by positivity
  simp only [eqPrey, eqPred]
  field_simp
  ring

/-- Uniqueness of `(eqPrey, eqPred)` among positive solutions of the algebraic
Lotka-Volterra steady-state equations. -/
theorem eqPrey_eqPred_unique_of_pos {a₁ a₂ b₁ b₂ c₁ c₂ u v : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hu : 0 < u) (hv : 0 < v)
    (h₁ : u * (a₁ - b₁ * u - c₁ * v) = 0)
    (h₂ : v * (a₂ + b₂ * u - c₂ * v) = 0) :
    u = eqPrey a₁ a₂ b₁ b₂ c₁ c₂ ∧ v = eqPred a₁ a₂ b₁ b₂ c₁ c₂ := by
  have hu' : a₁ - b₁ * u - c₁ * v = 0 := (mul_eq_zero.mp h₁).resolve_left hu.ne'
  have hv' : a₂ + b₂ * u - c₂ * v = 0 := (mul_eq_zero.mp h₂).resolve_left hv.ne'
  have hden : b₁ * c₂ + c₁ * b₂ ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [eqPrey, eq_div_iff hden]
    calc
      u * (b₁ * c₂ + c₁ * b₂)
          = a₁ * c₂ - c₁ * a₂ - c₂ * (a₁ - b₁ * u - c₁ * v) +
              c₁ * (a₂ + b₂ * u - c₂ * v) := by ring
      _ = a₁ * c₂ - c₁ * a₂ := by rw [hu', hv']; ring
  · rw [eqPred, eq_div_iff hden]
    calc
      v * (b₁ * c₂ + c₁ * b₂)
          = b₁ * a₂ + a₁ * b₂ - b₂ * (a₁ - b₁ * u - c₁ * v) -
              b₁ * (a₂ + b₂ * u - c₂ * v) := by ring
      _ = b₁ * a₂ + a₁ * b₂ := by rw [hu', hv']; ring

/-! ### Volterra Lyapunov integrand and dissipation identity -/

/-- Volterra Lyapunov energy integrand for the two-species Lotka-Volterra system. -/
noncomputable def volterraEnergy (b₂ c₁ e g u₁ u₂ : ℝ) : ℝ :=
  b₂ * u₁ - b₂ * e * Real.log (u₁ / (b₂ * e)) + c₁ * u₂ - c₁ * g * Real.log (u₂ / (c₁ * g))

/-- Unfolding lemma for `volterraEnergy`. -/
theorem volterraEnergy_def (b₂ c₁ e g u₁ u₂ : ℝ) :
    volterraEnergy b₂ c₁ e g u₁ u₂ =
      b₂ * u₁ - b₂ * e * Real.log (u₁ / (b₂ * e)) +
        c₁ * u₂ - c₁ * g * Real.log (u₂ / (c₁ * g)) :=
  rfl

private lemma volterraTerm_ge_eq {α e u : ℝ} (hα : 0 < α) (he : 0 < e) (hu : 0 < u) :
    α * e - α * e * Real.log (e / (α * e)) ≤ α * u - α * e * Real.log (u / (α * e)) := by
  have hlog_le : Real.log (u / e) ≤ u / e - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hu he)
  have hdiv : u / (α * e) = (u / e) * (e / (α * e)) := by
    field_simp
  have hlog_eq : Real.log (u / (α * e)) = Real.log (u / e) + Real.log (e / (α * e)) := by
    rw [hdiv, Real.log_mul (div_pos hu he).ne' (div_pos he (mul_pos hα he)).ne']
  have hdiff :
      (α * u - α * e * Real.log (u / (α * e))) -
        (α * e - α * e * Real.log (e / (α * e))) =
        α * e * (u / e - 1 - Real.log (u / e)) := by
    rw [hlog_eq]
    field_simp
    ring
  have hnonneg : 0 ≤ α * e * (u / e - 1 - Real.log (u / e)) :=
    mul_nonneg (mul_pos hα he).le (sub_nonneg.mpr hlog_le)
  linarith

/-- Global minimum property of `volterraEnergy` at the positive steady state `(e, g)`. -/
theorem volterraEnergy_ge_eq {b₂ c₁ e g u₁ u₂ : ℝ}
    (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (he : 0 < e) (hg : 0 < g)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    volterraEnergy b₂ c₁ e g e g ≤ volterraEnergy b₂ c₁ e g u₁ u₂ := by
  have h1 := volterraTerm_ge_eq hb₂ he hu₁
  have h2 := volterraTerm_ge_eq hc₁ hg hu₂
  simp only [volterraEnergy]
  linarith

private lemma hasDerivAt_volterraTerm {u : ℝ → ℝ} {u' t α e : ℝ}
    (hu : HasDerivAt u u' t) (hu_pos : 0 < u t) (hα : 0 < α) (he : 0 < e) :
    HasDerivAt (fun s ↦ α * u s - α * e * Real.log (u s / (α * e)))
      (α * (1 - e / u t) * u') t := by
  have hne : u t / (α * e) ≠ 0 := (div_pos hu_pos (mul_pos hα he)).ne'
  have h1 : HasDerivAt (fun s ↦ α * u s) (α * u') t := hu.const_mul α
  have h2 : HasDerivAt (fun s ↦ α * e * Real.log (u s / (α * e)))
      (α * e * ((u' / (α * e)) / (u t / (α * e)))) t :=
    ((hu.div_const (α * e)).log hne).const_mul (α * e)
  have hval : α * u' - α * e * ((u' / (α * e)) / (u t / (α * e))) =
      α * (1 - e / u t) * u' := by
    field_simp
  rw [← hval]
  exact h1.sub h2

/-- Time-derivative formula for `volterraEnergy` along positive differentiable trajectories. -/
theorem hasDerivAt_volterraEnergy {u₁ u₂ : ℝ → ℝ} {u₁' u₂' t b₂ c₁ e g : ℝ}
    (hu₁ : HasDerivAt u₁ u₁' t) (hu₂ : HasDerivAt u₂ u₂' t)
    (hu₁_pos : 0 < u₁ t) (hu₂_pos : 0 < u₂ t)
    (hb₂ : 0 < b₂) (hc₁ : 0 < c₁) (he : 0 < e) (hg : 0 < g) :
    HasDerivAt (fun s ↦ volterraEnergy b₂ c₁ e g (u₁ s) (u₂ s))
      (b₂ * (1 - e / u₁ t) * u₁' + c₁ * (1 - g / u₂ t) * u₂') t := by
  have hsum := (hasDerivAt_volterraTerm hu₁ hu₁_pos hb₂ he).add
    (hasDerivAt_volterraTerm hu₂ hu₂_pos hc₁ hg)
  have hfun :
      ((fun s ↦ b₂ * u₁ s - b₂ * e * Real.log (u₁ s / (b₂ * e))) +
        fun s ↦ c₁ * u₂ s - c₁ * g * Real.log (u₂ s / (c₁ * g))) =
        (fun s ↦ volterraEnergy b₂ c₁ e g (u₁ s) (u₂ s)) := by
    ext s
    simp only [Pi.add_apply, volterraEnergy]
    ring
  rwa [hfun] at hsum

/-- Exact quadratic reaction dissipation identity for the Lotka-Volterra system around `(e, g)`. -/
theorem lotkaVolterra_reaction_dissipation {a₁ a₂ b₁ b₂ c₁ c₂ e g u₁ u₂ : ℝ}
    (he : a₁ - b₁ * e - c₁ * g = 0) (hg : a₂ + b₂ * e - c₂ * g = 0)
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) :
    b₂ * (1 - e / u₁) * (u₁ * (a₁ - b₁ * u₁ - c₁ * u₂)) +
      c₁ * (1 - g / u₂) * (u₂ * (a₂ + b₂ * u₁ - c₂ * u₂)) =
      -(b₁ * b₂ * (u₁ - e) ^ 2 + c₁ * c₂ * (u₂ - g) ^ 2) := by
  have ha₁ : a₁ = b₁ * e + c₁ * g := by linarith
  have ha₂ : a₂ = c₂ * g - b₂ * e := by linarith
  rw [ha₁, ha₂]
  field_simp
  ring

/-! ### Barbalat-type 1D asymptotic vanishing theorem -/

private lemma antitoneOn_of_lyapunov {t₀ : ℝ} {F L L' : ℝ → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hLc : ContinuousOn L (Set.Ici t₀))
    (hLd : ∀ t > t₀, HasDerivAt L (L' t) t) (hFnn : ∀ t ≥ t₀, 0 ≤ F t)
    (hLdiss : ∀ t > t₀, L' t ≤ -κ * F t) :
    AntitoneOn L (Set.Ici t₀) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hsub : Set.Icc x y ⊆ Set.Ici t₀ := fun z hz ↦ le_trans hx hz.1
    have hderiv : ∀ z ∈ Set.Ioo x y, HasDerivAt L (L' z) z :=
      fun z hz ↦ hLd z (lt_of_le_of_lt hx hz.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope L L' hlt (hLc.mono hsub) hderiv
    have hct : t₀ < c := lt_of_le_of_lt hx hc.1
    have hFc_nonneg : 0 ≤ F c := hFnn c hct.le
    have hLc_nonpos : L' c ≤ 0 := by
      have h1 : L' c ≤ -κ * F c := hLdiss c hct
      have h2 : 0 ≤ κ * F c := mul_nonneg hκ.le hFc_nonneg
      linarith
    have hyx : 0 < y - x := sub_pos.mpr hlt
    have hdiff : L y - L x = L' c * (y - x) := by
      rw [hslope]
      field_simp
    have hdiff_nonpos : L y - L x ≤ 0 := by
      rw [hdiff]
      exact mul_nonpos_of_nonpos_of_nonneg hLc_nonpos hyx.le
    exact sub_nonpos.mp hdiff_nonpos

private lemma lower_bound_on_interval_of_deriv_le {t₀ a b B ε : ℝ} {F F' : ℝ → ℝ}
    (ha : t₀ < a) (hB : 0 < B) (hε : 0 < ε) (hstep : b - a ≤ ε / (2 * B)) (hFb_gt : ε < F b)
    (hFc : ContinuousOn F (Set.Ici t₀)) (hFd : ∀ t > t₀, HasDerivAt F (F' t) t)
    (hFb : ∀ t > t₀, F' t ≤ B) :
    ∀ x ∈ Set.Icc a b, ε / 2 ≤ F x := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · linarith
  · have hsub : Set.Icc x b ⊆ Set.Ici t₀ := fun z hz ↦ le_trans (le_trans ha.le hx.1) hz.1
    have hderiv : ∀ z ∈ Set.Ioo x b, HasDerivAt F (F' z) z :=
      fun z hz ↦ hFd z (lt_of_lt_of_le ha (le_trans hx.1 hz.1.le))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hlt (hFc.mono hsub) hderiv
    have hct : t₀ < c := lt_of_lt_of_le ha (le_trans hx.1 hc.1.le)
    have hFc_le : F' c ≤ B := hFb c hct
    have hbx_pos : 0 < b - x := sub_pos.mpr hlt
    have hdiff_eq : F b - F x = F' c * (b - x) := by
      rw [hslope]
      field_simp
    have hbx_le : b - x ≤ ε / (2 * B) := by linarith [hx.1]
    have hBbx : B * (b - x) ≤ ε / 2 := by
      have h1 : B * (b - x) ≤ B * (ε / (2 * B)) :=
        mul_le_mul_of_nonneg_left hbx_le hB.le
      have h2 : B * (ε / (2 * B)) = ε / 2 := by
        field_simp
      linarith
    have hdiff_le : F b - F x ≤ ε / 2 := by
      rw [hdiff_eq]
      exact le_trans (mul_le_mul_of_nonneg_right hFc_le hbx_pos.le) hBbx
    linarith

private lemma lyapunov_step_drop {t₀ a b κ ε : ℝ} {F L L' : ℝ → ℝ}
    (ha : t₀ < a) (hab : a < b) (hκ : 0 < κ)
    (hLc : ContinuousOn L (Set.Ici t₀)) (hLd : ∀ t > t₀, HasDerivAt L (L' t) t)
    (hLdiss : ∀ t > t₀, L' t ≤ -κ * F t) (hF_lb : ∀ x ∈ Set.Icc a b, ε / 2 ≤ F x) :
    L b - L a ≤ -(κ * (ε / 2) * (b - a)) := by
  have hsub : Set.Icc a b ⊆ Set.Ici t₀ := fun z hz ↦ le_trans ha.le hz.1
  have hderiv : ∀ z ∈ Set.Ioo a b, HasDerivAt L (L' z) z :=
    fun z hz ↦ hLd z (lt_trans ha hz.1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope L L' hab (hLc.mono hsub) hderiv
  have hct : t₀ < c := lt_trans ha hc.1
  have hFc_lb : ε / 2 ≤ F c := hF_lb c ⟨hc.1.le, hc.2.le⟩
  have hLc_ub : L' c ≤ -(κ * (ε / 2)) := by
    have h1 : L' c ≤ -κ * F c := hLdiss c hct
    have h2 : κ * (ε / 2) ≤ κ * F c := mul_le_mul_of_nonneg_left hFc_lb hκ.le
    linarith
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hdiff : L b - L a = L' c * (b - a) := by
    rw [hslope]
    field_simp
  rw [hdiff]
  have hmul : L' c * (b - a) ≤ -(κ * (ε / 2)) * (b - a) :=
    mul_le_mul_of_nonneg_right hLc_ub hba_pos.le
  linarith

/-- Barbalat-type asymptotic vanishing theorem: if `F ≥ 0` on `[t₀, ∞)` is continuous on
`[t₀, ∞)`, differentiable on `(t₀, ∞)` with `F' ≤ B`, and `L` is continuous on `[t₀, ∞)`,
bounded below by `Lmin`, and differentiable on `(t₀, ∞)` with `L' ≤ -κ * F` (`κ > 0`), then
`F(t) → 0` as `t → +∞`. -/
theorem tendsto_zero_of_lyapunov_dissipation {t₀ : ℝ} {F F' L L' : ℝ → ℝ} {B κ Lmin : ℝ}
    (hB : 0 < B) (hκ : 0 < κ)
    (hFc : ContinuousOn F (Set.Ici t₀)) (hLc : ContinuousOn L (Set.Ici t₀))
    (hFd : ∀ t > t₀, HasDerivAt F (F' t) t) (hLd : ∀ t > t₀, HasDerivAt L (L' t) t)
    (hFnn : ∀ t ≥ t₀, 0 ≤ F t) (hFb : ∀ t > t₀, F' t ≤ B)
    (hLb : ∀ t ≥ t₀, Lmin ≤ L t) (hLdiss : ∀ t > t₀, L' t ≤ -κ * F t) :
    Filter.Tendsto F Filter.atTop (nhds 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hN⟩ := hnot
  obtain ⟨ε, hε, hseq⟩ : ∃ ε > 0, ∀ N : ℝ, ∃ t ≥ N, ε < F t := by
    refine ⟨ε₀ / 2, half_pos hε₀, ?_⟩
    intro N
    obtain ⟨t, htN, hdist⟩ := hN (max N t₀)
    have ht_ge_N : N ≤ t := le_trans (le_max_left N t₀) htN
    have ht_ge_t₀ : t₀ ≤ t := le_trans (le_max_right N t₀) htN
    have hFt_nonneg : 0 ≤ F t := hFnn t ht_ge_t₀
    have hdist_eq : dist (F t) 0 = F t := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hFt_nonneg]
    have hhalf : ε₀ / 2 < ε₀ := half_lt_self hε₀
    exact ⟨t, ht_ge_N, by linarith⟩
  choose next hnext_ge hnext_gt using hseq
  let t : ℕ → ℝ := Nat.rec (next (t₀ + 2)) (fun _ prev ↦ next (prev + 2))
  have ht_ge_base : ∀ n : ℕ, t₀ + 2 ≤ t n := by
    intro n
    induction n with
    | zero => exact hnext_ge (t₀ + 2)
    | succ n ih => exact le_trans ih (by linarith [hnext_ge (t n + 2)])
  have ht_step : ∀ n : ℕ, t n + 2 ≤ t (n + 1) := fun n ↦ hnext_ge (t n + 2)
  have ht_gt_eps : ∀ n : ℕ, ε < F (t n) := by
    intro n
    cases n with
    | zero => exact hnext_gt (t₀ + 2)
    | succ n => exact hnext_gt (t n + 2)
  set s : ℝ := min 1 (ε / (2 * B))
  have hs_pos : 0 < s := lt_min zero_lt_one (div_pos hε (by positivity))
  have hs_le_one : s ≤ 1 := min_le_left 1 (ε / (2 * B))
  have hs_le_div : s ≤ ε / (2 * B) := min_le_right 1 (ε / (2 * B))
  have hanti : AntitoneOn L (Set.Ici t₀) := antitoneOn_of_lyapunov hκ hLc hLd hFnn hLdiss
  set δ : ℝ := κ * (ε / 2) * s
  have hδ_eq : δ = κ * (ε / 2) * s := rfl
  have hδ_pos : 0 < δ := by positivity
  have hL_drop : ∀ n : ℕ, L (t n) ≤ L (t n - s) - δ := by
    intro n
    have ha : t₀ < t n - s := by linarith [ht_ge_base n]
    have hab : t n - s < t n := by linarith
    have hstep : t n - (t n - s) ≤ ε / (2 * B) := by linarith
    have hF_lb : ∀ x ∈ Set.Icc (t n - s) (t n), ε / 2 ≤ F x :=
      lower_bound_on_interval_of_deriv_le ha hB hε hstep (ht_gt_eps n) hFc hFd hFb
    have hdrop := lyapunov_step_drop ha hab hκ hLc hLd hLdiss hF_lb
    have hsub_eq : t n - (t n - s) = s := by ring
    rw [hsub_eq, ← hδ_eq] at hdrop
    linarith
  have hL_telescope : ∀ n : ℕ, L (t n) ≤ L t₀ - (n + 1 : ℝ) * δ := by
    intro n
    induction n with
    | zero =>
      have h0_mem : t 0 - s ∈ Set.Ici t₀ := Set.mem_Ici.mpr (by linarith [ht_ge_base 0])
      have hL0 : L (t 0 - s) ≤ L t₀ :=
        hanti Set.self_mem_Ici h0_mem (by linarith [ht_ge_base 0])
      have hd0 := hL_drop 0
      norm_num
      linarith
    | succ n ih =>
      have hn_mem : t n ∈ Set.Ici t₀ := Set.mem_Ici.mpr (by linarith [ht_ge_base n])
      have hn1_mem : t (n + 1) - s ∈ Set.Ici t₀ :=
        Set.mem_Ici.mpr (by linarith [ht_ge_base (n + 1)])
      have hle : t n ≤ t (n + 1) - s := by linarith [ht_step n]
      have hLn : L (t (n + 1) - s) ≤ L (t n) := hanti hn_mem hn1_mem hle
      have hdn := hL_drop (n + 1)
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((L t₀ - Lmin) / δ)
  have hL_ge : Lmin ≤ L (t n) := hLb (t n) (by linarith [ht_ge_base n])
  have hL_le : L (t n) ≤ L t₀ - (n + 1 : ℝ) * δ := hL_telescope n
  have hmul : L t₀ - Lmin < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn
  linarith

end Papers.arxiv_2210_04507
