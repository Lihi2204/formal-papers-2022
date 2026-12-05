module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Elias, Klemens Fellner, Peter Hofer,
   Monika Oberer, Renate Schreiber, Rudolf Zechner, "The potential roles of transacylation in
   intracellular lipolysis and related QSSA approximations", arXiv:2209.06667 (v1),
   https://arxiv.org/abs/2209.06667. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06667.LargeVQssa

import PaperLib.Analysis.ODE.GlobalRay
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Large-`κ` Asymptotic QSSA Expansions and Root Error Bounds

This module formalizes under standard Lean axioms the rescaled large-`κ` ODE system
(`ε = 1 / √κ`), first-order slow-manifold matching and sign-discrepancy analysis for `Q₁`, global
well-posedness of the reduced first-order large-`κ` ODE system in the invariant positive regime,
`O(ε²)` Taylor residuals, and `O(1 / (κ √κ))` algebraic QSSA root asymptotics in Section 5.3 of
Elias, Fellner, Hofer, Oberer, Schreiber, and Zechner (`arXiv:2209.06667v1`, lines 1532–1618).

## Main declarations

- `Papers.arxiv_2209_06667.rescaledM2LargeKappa`,
  `Papers.arxiv_2209_06667.IsRescaledLargeKappaSolution`,
  `Papers.arxiv_2209_06667.isLipolysisSolution_iff_rescaledLargeKappa`: large-`κ` rescaling
  `q = Q / √κ` (`ε = 1 / √κ`) and bidirectional equivalence with `IsLipolysisSolution`.
- `Papers.arxiv_2209_06667.largeKappaQ0`, `Papers.arxiv_2209_06667.largeKappaQ1`,
  `Papers.arxiv_2209_06667.largeKappaQ1_from_slowManifold_match`,
  `Papers.arxiv_2209_06667.largeKappaQ1_eq_of_s_deriv`,
  `Papers.arxiv_2209_06667.errata_largeKappa_Q1_sign`,
  `Papers.arxiv_2209_06667.largeKappaQApprox`,
  `Papers.arxiv_2209_06667.IsFirstOrderLargeKappaQSSASolution`,
  `Papers.arxiv_2209_06667.exists_firstOrderLargeKappaQSSASolution`,
  `Papers.arxiv_2209_06667.exists_firstOrderLargeKappaQSSASolution_of_large_kappa`,
  `Papers.arxiv_2209_06667.largeKappa_firstOrder_taylor_expansions`: first-order large-`κ`
  expansion, `Q₁` sign-typo counterexample, global `[0, ∞)` positive solution existence, and
  `O(ε²)` Taylor residuals.
- `Papers.arxiv_2209_06667.qssaRoot_largeKappa_approx`,
  `Papers.arxiv_2209_06667.tendsto_qssaRoot_largeKappa`,
  `Papers.arxiv_2209_06667.trajectory_q_largeKappa_bound`: `O(1 / (κ √κ))` asymptotic expansion
  of `qssaRoot`, `κ → ∞` limits, and trajectory `O(1 / √(2 κ V))` upper bound.

## Source correspondence

- `ArXiv.tex`, Section 5.3 (`\eqref{eq:fullkappa}`,
  `\eqref{eq:Qzeroonekappa}`, `\eqref{eq:approxkappa}`, `\eqref{eq:qkappa}`, lines 1532–1618).

## Formalization Notes

In `arXiv:2209.06667v1`, Section 5.3, display `\eqref{eq:Qzeroonekappa}` (line 1573), the final
equality writes `Q₁ = -1 / 4 - m₁'(s) / (16 L V)` with a minus sign instead of `+ m₁'(s) / (16 L V)`
(which is used consistently in `\eqref{eq:approxkappa}` and `\eqref{eq:qkappa}`). At
`K = 1, L = 1, V = 1` along `lipolysisSolS 1 1 1 1 0` at `t = 0`, `Q₁ = -15 / 64 ≠ -17 / 64`
(`errata_largeKappa_Q1_sign`; repaired in `largeKappaQ1`).
-/

@[expose] public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2209_06667

private lemma b_sub {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x - y| ≤ A + B :=
  (abs_sub_le x 0 y).trans (by simpa using add_le_add hx hy)

private lemma tendsto_of_abs_sub_le {f g : ℝ → ℝ} {a : ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (hle : ∀ᶠ x in atTop, |f x - a| ≤ g x) :
    Tendsto f atTop (𝓝 a) := by
  have hneg : Tendsto (fun x ↦ -g x) atTop (𝓝 0) := by simpa using hg.neg
  have h0 := tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hg
    (hle.mono fun _ h ↦ (abs_le.mp h).1) (hle.mono fun _ h ↦ (abs_le.mp h).2)
  simpa using h0.add_const a

private lemma tendsto_const_div_atTop (c : ℝ) : Tendsto (fun x : ℝ ↦ c / x) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul c

private lemma hasDerivWithinAt_integral_Ici_zero {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, g u) (g t) (Ici 0) t := by
  let T : ℝ := t + 1
  have ht_mem : t ∈ Icc 0 T := ⟨ht, by linarith⟩
  have : Fact (t ∈ Icc 0 T) := ⟨ht_mem⟩
  have hprim : HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, g u) (g t) (Icc 0 T) t :=
    integral_hasDerivWithinAt_right
      ((hg.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
      ((hg.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      ((hg.mono Icc_subset_Ici_self) t ht_mem)
  exact hprim.mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (show t < T by linarith)))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩)

/-! ## 1. Large-`κ` Rescaling (`ε = 1 / √κ`), `Q₁` Sign Discrepancy, and First-Order System -/

/-- Rescaled DG hydrolysis rate `M₂(Q) = (ε * Q) / (1 + ε * Q)` for `q = ε * Q` (`ε = 1 / √κ`). -/
def rescaledM2LargeKappa (ε Q : ℝ) : ℝ := (ε * Q) / (1 + ε * Q)

/-- Defining equality for `rescaledM2LargeKappa`. -/
theorem rescaledM2LargeKappa_def (ε Q : ℝ) :
    rescaledM2LargeKappa ε Q = (ε * Q) / (1 + ε * Q) := rfl

@[simp, grind =]
theorem rescaledM2LargeKappa_zero_right (ε : ℝ) : rescaledM2LargeKappa ε 0 = 0 := by
  rw [rescaledM2LargeKappa_def, mul_zero, zero_div]

@[simp, grind =]
theorem rescaledM2LargeKappa_zero_left (Q : ℝ) : rescaledM2LargeKappa 0 Q = 0 := by
  rw [rescaledM2LargeKappa_def, zero_mul, zero_div]

/-- Exact relation `rescaledM2LargeKappa ε Q = m2 (ε * Q)`. -/
theorem rescaledM2LargeKappa_eq_m2 (ε Q : ℝ) : rescaledM2LargeKappa ε Q = m2 (ε * Q) := by
  rw [rescaledM2LargeKappa_def, m2_def]

/-- First-order Taylor decomposition
`rescaledM2LargeKappa ε Q = ε * Q - ε ^ 2 * Q ^ 2 / (1 + ε * Q)` for `1 + ε * Q ≠ 0`. -/
theorem rescaledM2LargeKappa_taylor_one {ε Q : ℝ} (hden : 1 + ε * Q ≠ 0) :
    rescaledM2LargeKappa ε Q = ε * Q - ε ^ 2 * Q ^ 2 / (1 + ε * Q) := by
  rw [rescaledM2LargeKappa_def]; apply mul_right_cancel₀ hden
  rw [sub_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]; ring

/-- Quadratic remainder bound `|rescaledM2LargeKappa ε Q - ε * Q| ≤ ε ^ 2 * Q ^ 2` whenever
`1 ≤ 1 + ε * Q`. -/
theorem rescaledM2LargeKappa_taylor_one_bound {ε Q : ℝ} (hden : 1 ≤ 1 + ε * Q) :
    |rescaledM2LargeKappa ε Q - ε * Q| ≤ ε ^ 2 * Q ^ 2 := by
  have hpos : 0 < 1 + ε * Q := by linarith
  rw [show rescaledM2LargeKappa ε Q - ε * Q = -(ε ^ 2 * Q ^ 2 / (1 + ε * Q)) by
    rw [rescaledM2LargeKappa_taylor_one hpos.ne']; ring,
    abs_neg, abs_div, abs_of_nonneg (by positivity : 0 ≤ ε ^ 2 * Q ^ 2), abs_of_pos hpos]
  exact div_le_self (by positivity) hden

/-- Solution predicate on `[0, ∞)` for the rescaled large-`κ` four-species lipolysis ODE system
with `q = ε * Q` and `ε = 1 / √κ`. -/
def IsRescaledLargeKappaSolution (K L V ε : ℝ) (s Q p f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt s (-m1 K (s t) + V * Q t ^ 2) (Ici 0) t ∧
    HasDerivWithinAt (fun τ ↦ ε * Q τ)
      (L * (m1 K (s t) - V * (rescaledM2LargeKappa ε (Q t) + 2 * Q t ^ 2))) (Ici 0) t ∧
    HasDerivWithinAt p (V * (rescaledM2LargeKappa ε (Q t) + Q t ^ 2)) (Ici 0) t ∧
    HasDerivWithinAt f (m1 K (s t) + V * rescaledM2LargeKappa ε (Q t)) (Ici 0) t

@[simp, grind =]
theorem isRescaledLargeKappaSolution_iff {K L V ε : ℝ} {s Q p f : ℝ → ℝ} :
    IsRescaledLargeKappaSolution K L V ε s Q p f ↔
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt s (-m1 K (s t) + V * Q t ^ 2) (Ici 0) t ∧
        HasDerivWithinAt (fun τ ↦ ε * Q τ)
          (L * (m1 K (s t) - V * (rescaledM2LargeKappa ε (Q t) + 2 * Q t ^ 2))) (Ici 0) t ∧
        HasDerivWithinAt p (V * (rescaledM2LargeKappa ε (Q t) + Q t ^ 2)) (Ici 0) t ∧
        HasDerivWithinAt f (m1 K (s t) + V * rescaledM2LargeKappa ε (Q t)) (Ici 0) t := Iff.rfl

/-- Exact bidirectional equivalence between `IsLipolysisSolution K L V κ s q p f` and
`IsRescaledLargeKappaSolution K L V (1 / Real.sqrt κ) s (fun t ↦ Real.sqrt κ * q t) p f` for
`0 < κ`. -/
theorem isLipolysisSolution_iff_rescaledLargeKappa {K L V κ : ℝ} {s q p f : ℝ → ℝ}
    (hκ : 0 < κ) :
    IsLipolysisSolution K L V κ s q p f ↔
      IsRescaledLargeKappaSolution K L V (1 / Real.sqrt κ) s (fun t ↦ Real.sqrt κ * q t) p f := by
  have hsq_ne : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
  have hq_fn : (fun τ ↦ (1 / Real.sqrt κ) * (Real.sqrt κ * q τ)) = q := by
    ext τ; field_simp [hsq_ne]
  have hm2_id : ∀ t, rescaledM2LargeKappa (1 / Real.sqrt κ) (Real.sqrt κ * q t) = m2 (q t) :=
    fun t ↦ by rw [rescaledM2LargeKappa_eq_m2]; congr 1; field_simp [hsq_ne]
  have hQ2_id : ∀ t, (Real.sqrt κ * q t) ^ 2 = κ * q t ^ 2 := fun t ↦ by
    rw [mul_pow, Real.sq_sqrt hκ.le]
  rw [isLipolysisSolution_iff, isRescaledLargeKappaSolution_iff]
  constructor <;> intro h t ht <;> obtain ⟨hs, hq, hp, hf⟩ := h t ht
  · refine ⟨hs.congr_deriv (by rw [hQ2_id t]; ring), ?_,
      hp.congr_deriv (by rw [hm2_id t, hQ2_id t]), hf.congr_deriv (by rw [hm2_id t])⟩
    rw [hq_fn]; exact hq.congr_deriv (by rw [dgLoss_def, hm2_id t, hQ2_id t]; ring)
  · rw [hq_fn] at hq
    exact ⟨hs.congr_deriv (by rw [hQ2_id t]; ring),
      hq.congr_deriv (by rw [dgLoss_def, hm2_id t, hQ2_id t]; ring),
      hp.congr_deriv (by rw [hm2_id t, hQ2_id t]), hf.congr_deriv (by rw [hm2_id t])⟩

/-- Leading-order rescaled intermediate `Q₀(s) = √(m1 K s / (2 * V))` for large `κ`. -/
def largeKappaQ0 (K V s : ℝ) : ℝ := Real.sqrt (m1 K s / (2 * V))

/-- Defining equality for `largeKappaQ0`. -/
theorem largeKappaQ0_def (K V s : ℝ) : largeKappaQ0 K V s = Real.sqrt (m1 K s / (2 * V)) := rfl

/-- Zero-order algebraic balance `2 * V * (largeKappaQ0 K V s) ^ 2 = m1 K s` for `0 < K`, `0 < V`,
and `0 ≤ s`. -/
theorem two_V_mul_largeKappaQ0_sq {K V s : ℝ} (hK : 0 < K) (hV : 0 < V) (hs : 0 ≤ s) :
    2 * V * (largeKappaQ0 K V s) ^ 2 = m1 K s := by
  rw [largeKappaQ0_def, Real.sq_sqrt (div_nonneg (m1_nonneg hK hs) (by positivity))]
  field_simp [hV.ne']

/-- Exact derivative `(largeKappaQ0 K V)'(s) = m1Deriv K s / (4 * V * largeKappaQ0 K V s)` for
`0 < K`, `0 < V`, and `0 < s`. -/
theorem hasDerivAt_largeKappaQ0 {K V s : ℝ} (hK : 0 < K) (hV : 0 < V) (hs : 0 < s) :
    HasDerivAt (largeKappaQ0 K V) (m1Deriv K s / (4 * V * largeKappaQ0 K V s)) s := by
  rw [funext (largeKappaQ0_def K V)]
  have hinner : HasDerivAt (fun x ↦ m1 K x / (2 * V)) (m1Deriv K s / (2 * V)) s :=
    (hasDerivAt_m1_eq_m1Deriv (by linarith)).div_const (2 * V)
  have hpos : 0 < m1 K s / (2 * V) := div_pos (m1_pos hK hs) (by positivity)
  refine (hinner.sqrt hpos.ne').congr_deriv ?_
  dsimp only; field_simp [hV.ne', (Real.sqrt_pos.mpr hpos).ne']; ring

/-- Exact first-order slow-manifold matching in the large-`κ` regime: for `0 < K`, `0 < L`,
`0 < V`, `0 < s`, and any `sVel Q₁ : ℝ`, the order-`ε` equation
`(1 / L) * (deriv (largeKappaQ0 K V) s * sVel) =
-V * (largeKappaQ0 K V s + 4 * largeKappaQ0 K V s * Q₁)`
holds iff `Q₁ = -1 / 4 - (1 / (8 * L * V)) * (m1Deriv K s / m1 K s) * sVel`. -/
theorem largeKappaQ1_from_slowManifold_match {K L V s sVel Q₁ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hs : 0 < s) :
    (1 / L) * (deriv (largeKappaQ0 K V) s * sVel) =
        -V * (largeKappaQ0 K V s + 4 * largeKappaQ0 K V s * Q₁) ↔
      Q₁ = -1 / 4 - (1 / (8 * L * V)) * (m1Deriv K s / m1 K s) * sVel := by
  have hQ0_pos : 0 < largeKappaQ0 K V s := by
    rw [largeKappaQ0_def]; exact Real.sqrt_pos.mpr (div_pos (m1_pos hK hs) (by positivity))
  have hsq := two_V_mul_largeKappaQ0_sq hK hV hs.le
  rw [(hasDerivAt_largeKappaQ0 hK hV hs).deriv]
  set rhs := -1 / 4 - (1 / (8 * L * V)) * (m1Deriv K s / m1 K s) * sVel
  have hrew : (1 / L) * (m1Deriv K s / (4 * V * largeKappaQ0 K V s) * sVel) +
      V * (largeKappaQ0 K V s + 4 * largeKappaQ0 K V s * Q₁) =
      4 * V * largeKappaQ0 K V s * (Q₁ - rhs) := by
    dsimp only [rhs]; rw [← hsq]; field_simp [hL.ne', hV.ne', hQ0_pos.ne']; ring
  have hfac_ne : 4 * V * largeKappaQ0 K V s ≠ 0 := by positivity
  constructor <;> intro h
  · linarith [(mul_eq_zero.mp (by linarith :
      4 * V * largeKappaQ0 K V s * (Q₁ - rhs) = 0)).resolve_left hfac_ne]
  · have h0 : 4 * V * largeKappaQ0 K V s * (Q₁ - rhs) = 0 := by rw [h, sub_self, mul_zero]
    linarith

/-- Repaired first-order coefficient `Q₁(s) = -1 / 4 + m1Deriv K s / (16 * L * V)` of `Q` in the
large-`κ` expansion. -/
def largeKappaQ1 (K L V s : ℝ) : ℝ := -1 / 4 + m1Deriv K s / (16 * L * V)

/-- Defining equality for `largeKappaQ1`. -/
theorem largeKappaQ1_def (K L V s : ℝ) :
    largeKappaQ1 K L V s = -1 / 4 + m1Deriv K s / (16 * L * V) := rfl

/-- Exact substitution identity: substituting `sVel = -m1 K s + V * (Q₀ + ε * Q₁) ^ 2` into the
first-order slow-manifold formula yields `largeKappaQ1 K L V s + O(ε)` (with positive sign on
`m1Deriv K s / (16 * L * V)`). -/
theorem largeKappaQ1_eq_of_s_deriv {K L V ε s Q₁ : ℝ}
    (hK : 0 < K) (hL : L ≠ 0) (hV : 0 < V) (hs : 0 < s) :
    -1 / 4 - (1 / (8 * L * V)) * (m1Deriv K s / m1 K s) *
        (-m1 K s + V * (largeKappaQ0 K V s + ε * Q₁) ^ 2) =
      largeKappaQ1 K L V s -
        ε * (m1Deriv K s * Q₁ * (2 * largeKappaQ0 K V s + ε * Q₁) / (8 * L * m1 K s)) := by
  have hsq : V * (largeKappaQ0 K V s) ^ 2 = m1 K s / 2 := by
    linarith [two_V_mul_largeKappaQ0_sq hK hV hs.le]
  rw [largeKappaQ1_def, show -m1 K s + V * (largeKappaQ0 K V s + ε * Q₁) ^ 2 =
    -m1 K s / 2 + ε * V * Q₁ * (2 * largeKappaQ0 K V s + ε * Q₁) by
    linarith [show V * (largeKappaQ0 K V s + ε * Q₁) ^ 2 =
      V * (largeKappaQ0 K V s) ^ 2 + ε * V * Q₁ * (2 * largeKappaQ0 K V s + ε * Q₁) by ring]]
  field_simp [hL, hV.ne', (m1_pos hK hs).ne']; ring

/-- Real-carrier counterexample to the printed minus sign on `m1Deriv K s / (16 * L * V)` in the
large-`κ` `Q₁` substitution: at `K = 1, L = 1, V = 1` along `s := lipolysisSolS 1 1 1 1 0` at
`t = 0` (`s 0 = 1`), the leading-order substrate velocity `sVel₀ = -m1 1 (s 0) + 1 * Q₀ ^ 2`
equals `-1 / 4`, yielding `Q₁ = -15 / 64 ≠ -17 / 64`, and inserting the minus-sign expression into
`-m1(s) + V * (Q₀ + ε * Q₁) ^ 2` disagrees at order `ε` with the reduced `s'` velocity. -/
theorem errata_largeKappa_Q1_sign :
    let s := lipolysisSolS 1 1 1 1 0; let Q₀ := largeKappaQ0 1 1 (s 0)
    let sVel₀ := -m1 1 (s 0) + 1 * Q₀ ^ 2
    let Q₁_exact := -1 / 4 - (1 / (8 * 1 * 1)) * (m1Deriv 1 (s 0) / m1 1 (s 0)) * sVel₀
    let Q₁_printed := -1 / 4 - m1Deriv 1 (s 0) / (16 * 1 * 1)
    let epsCoeff_target :=
      -Real.sqrt (1 * m1 1 (s 0) / 8) +
        (m1Deriv 1 (s 0) / (8 * 1)) * Real.sqrt (m1 1 (s 0) / (2 * 1))
    s 0 = 1 ∧ sVel₀ = -1 / 4 ∧ Q₁_exact = largeKappaQ1 1 1 1 (s 0) ∧
    Q₁_exact = -15 / 64 ∧ Q₁_printed = -17 / 64 ∧ Q₁_exact ≠ Q₁_printed ∧
    2 * 1 * Q₀ * largeKappaQ1 1 1 1 (s 0) = epsCoeff_target ∧
    2 * 1 * Q₀ * Q₁_printed ≠ epsCoeff_target := by
  intro s Q₀ sVel₀ Q₁_exact Q₁_printed epsCoeff_target
  have hs0 : s 0 = 1 :=
    (isLipolysisSolution_lipolysisSol zero_lt_one zero_lt_one zero_lt_one zero_le_one le_rfl).2.1
  have hm1 : m1 1 (s 0) = 1 / 2 := by rw [hs0, m1_def]; norm_num
  have hd1 : m1Deriv 1 (s 0) = 1 / 4 := by rw [hs0, m1Deriv_def]; norm_num
  have hQ0 : Q₀ = 1 / 2 := by
    dsimp only [Q₀]; rw [largeKappaQ0_def, hm1,
      show (1 / 2 : ℝ) / (2 * 1) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsVel : sVel₀ = -1 / 4 := by dsimp only [sVel₀]; rw [hm1, hQ0]; norm_num
  have hQ1_rep : largeKappaQ1 1 1 1 (s 0) = -15 / 64 := by rw [largeKappaQ1_def, hd1]; norm_num
  have hQ1_ex : Q₁_exact = -15 / 64 := by dsimp only [Q₁_exact]; rw [hm1, hd1, hsVel]; norm_num
  have hQ1_pr : Q₁_printed = -17 / 64 := by dsimp only [Q₁_printed]; rw [hd1]; norm_num
  have htarget : epsCoeff_target = -15 / 64 := by
    dsimp only [epsCoeff_target]; rw [hm1, hd1,
      show 1 * (1 / 2 : ℝ) / 8 = (1 / 4) ^ 2 by norm_num,
      show (1 / 2 : ℝ) / (2 * 1) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨hs0, hsVel, hQ1_ex.trans hQ1_rep.symm, hQ1_ex, hQ1_pr,
    by rw [hQ1_ex, hQ1_pr]; norm_num, by rw [hQ0, hQ1_rep, htarget]; norm_num,
    by rw [hQ0, hQ1_pr, htarget]; norm_num⟩

/-- Second-order large-`κ` asymptotic approximation to `q`:
`(1 / √κ) * √(m1 K s / (2 * V)) + (1 / κ) * (m1Deriv K s / (16 * L * V) - 1 / 4)`. -/
def largeKappaQApprox (K L V κ s : ℝ) : ℝ :=
  (1 / Real.sqrt κ) * Real.sqrt (m1 K s / (2 * V)) +
    (1 / κ) * (m1Deriv K s / (16 * L * V) - 1 / 4)

/-- Defining equality for `largeKappaQApprox`. -/
theorem largeKappaQApprox_def (K L V κ s : ℝ) :
    largeKappaQApprox K L V κ s =
      (1 / Real.sqrt κ) * Real.sqrt (m1 K s / (2 * V)) +
        (1 / κ) * (m1Deriv K s / (16 * L * V) - 1 / 4) := rfl

/-- Rescaling identity `largeKappaQApprox K L V κ s = ε * (Q₀ + ε * Q₁)` for `ε = 1 / √κ` and
`0 < κ`. -/
theorem largeKappaQApprox_eq_rescaled {K L V κ s : ℝ} (hκ : 0 < κ) :
    largeKappaQApprox K L V κ s =
      (1 / Real.sqrt κ) * (largeKappaQ0 K V s + (1 / Real.sqrt κ) * largeKappaQ1 K L V s) := by
  rw [largeKappaQApprox_def, largeKappaQ0_def, largeKappaQ1_def]
  have hinv : (1 / Real.sqrt κ) * (1 / Real.sqrt κ) = 1 / κ := by
    rw [← sq, one_div_pow, Real.sq_sqrt hκ.le]
  rw [← hinv]; ring

/-- Solution predicate on `[0, ∞)` for the first-order large-`κ` reduced `(s, p, f)` QSSA ODE
system with `ε = 1 / √κ`. -/
def IsFirstOrderLargeKappaQSSASolution (K L V ε : ℝ) (s p f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt s
      (-m1 K (s t) / 2 - ε * Real.sqrt (V * m1 K (s t) / 8) +
        ε * (m1Deriv K (s t) / (8 * L)) * Real.sqrt (m1 K (s t) / (2 * V))) (Ici 0) t ∧
    HasDerivWithinAt p
      (m1 K (s t) / 2 + ε * Real.sqrt (V * m1 K (s t) / 8) +
        ε * (m1Deriv K (s t) / (8 * L)) * Real.sqrt (m1 K (s t) / (2 * V))) (Ici 0) t ∧
    HasDerivWithinAt f (m1 K (s t) + ε * Real.sqrt (V * m1 K (s t) / 2)) (Ici 0) t

@[simp, grind =]
theorem isFirstOrderLargeKappaQSSASolution_iff {K L V ε : ℝ} {s p f : ℝ → ℝ} :
    IsFirstOrderLargeKappaQSSASolution K L V ε s p f ↔
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt s
          (-m1 K (s t) / 2 - ε * Real.sqrt (V * m1 K (s t) / 8) +
            ε * (m1Deriv K (s t) / (8 * L)) * Real.sqrt (m1 K (s t) / (2 * V))) (Ici 0) t ∧
        HasDerivWithinAt p
          (m1 K (s t) / 2 + ε * Real.sqrt (V * m1 K (s t) / 8) +
            ε * (m1Deriv K (s t) / (8 * L)) * Real.sqrt (m1 K (s t) / (2 * V))) (Ici 0) t ∧
        HasDerivWithinAt f (m1 K (s t) + ε * Real.sqrt (V * m1 K (s t) / 2)) (Ici 0) t := Iff.rfl

private def largeKappaSVel (K L V ε s : ℝ) : ℝ :=
  -m1 K s / 2 - ε * Real.sqrt (V * m1 K s / 8) +
    ε * (m1Deriv K s / (8 * L)) * Real.sqrt (m1 K s / (2 * V))

private lemma largeKappaSVel_eq {K L V ε s : ℝ} (hK : 0 < K) (hV : 0 < V) (hs : 0 ≤ s) :
    largeKappaSVel K L V ε s =
      largeKappaQ0 K V s * (-V * largeKappaQ0 K V s + ε * (m1Deriv K s / (8 * L) - V / 2)) := by
  have hm_nn : 0 ≤ m1 K s := m1_nonneg hK hs
  have h1 : m1 K s / 2 = V * (largeKappaQ0 K V s) ^ 2 := by
    linarith [two_V_mul_largeKappaQ0_sq hK hV hs]
  have h2 : Real.sqrt (V * m1 K s / 8) = (V / 2) * largeKappaQ0 K V s := by
    calc Real.sqrt (V * m1 K s / 8)
      _ = Real.sqrt ((V / 2) ^ 2 * (m1 K s / (2 * V))) := by
          congr 1; field_simp [hV.ne']; ring
      _ = Real.sqrt ((V / 2) ^ 2) * Real.sqrt (m1 K s / (2 * V)) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = (V / 2) * largeKappaQ0 K V s := by rw [Real.sqrt_sq (by linarith), largeKappaQ0_def]
  dsimp only [largeKappaSVel]; rw [neg_div, h1, h2, ← largeKappaQ0_def K V s]; ring

private lemma exists_s_min_largeKappa {K L V ε : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hKLV : 4 * K * L * V < 1) (hε : 0 < ε) :
    ∃ s_min : ℝ, 0 < s_min ∧ s_min ≤ 1 ∧ 0 ≤ largeKappaSVel K L V ε s_min := by
  let g : ℝ → ℝ := fun x ↦ -V * largeKappaQ0 K V x + ε * (m1Deriv K x / (8 * L) - V / 2)
  have hQ0_c : ContinuousWithinAt (largeKappaQ0 K V) (Ici 0) 0 := by
    rw [funext (largeKappaQ0_def K V)]
    exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
      (((hasDerivAt_m1 (by linarith : K + 0 ≠ 0)).continuousAt.div_const (2 * V))
        |>.continuousWithinAt)
  have hg_c : ContinuousWithinAt g (Ici 0) 0 :=
    (continuousWithinAt_const.mul hQ0_c).add (continuousWithinAt_const.mul
      ((((hasDerivAt_m1Deriv (by linarith : K + 0 ≠ 0)).continuousAt.div_const (8 * L))
        |>.continuousWithinAt).sub continuousWithinAt_const))
  have hg0 : g 0 = ε * (1 - 4 * K * L * V) / (8 * K * L) := by
    dsimp only [g]; rw [largeKappaQ0_def, m1_zero, zero_div, Real.sqrt_zero, m1Deriv_def]
    field_simp [hK.ne', hL.ne']; ring
  have hg0_pos : 0 < g 0 := by
    rw [hg0]; exact div_pos (mul_pos hε (by linarith)) (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hg_c.eventually (Ioi_mem_nhds hg0_pos))
  let s_min : ℝ := min (δ / 2) (1 / 2)
  have hs_pos : 0 < s_min := lt_min (half_pos hδ_pos) (by norm_num)
  have hs_le : s_min ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hg_pos : 0 < g s_min := hδ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos), hs_pos.le⟩
  refine ⟨s_min, hs_pos, hs_le, ?_⟩
  rw [largeKappaSVel_eq hK hV hs_pos.le, largeKappaQ0_def]
  exact mul_nonneg (Real.sqrt_nonneg _) hg_pos.le

private lemma largeKappaSVel_projIcc_lipschitz {K L V ε s_min : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hs_pos : 0 < s_min) (hs_le : s_min ≤ 1) :
    ∃ Lip : ℝ, 0 ≤ Lip ∧ ∀ u v : ℝ,
      |largeKappaSVel K L V ε (Set.projIcc s_min 1 hs_le u) -
        largeKappaSVel K L V ε (Set.projIcc s_min 1 hs_le v)| ≤ Lip * |u - v| := by
  let g : ℝ → ℝ := fun x ↦ -V * largeKappaQ0 K V x + ε * (m1Deriv K x / (8 * L) - V / 2)
  let q0' : ℝ → ℝ := fun x ↦ m1Deriv K x / (4 * V * largeKappaQ0 K V x)
  let g' : ℝ → ℝ := fun x ↦ -V * q0' x + ε * (m1Deriv2 K x / (8 * L))
  let F' : ℝ → ℝ := fun x ↦ q0' x * g x + largeKappaQ0 K V x * g' x
  have hx_pos : ∀ x ∈ Icc s_min 1, 0 < x := fun _ hx ↦ hs_pos.trans_le hx.1
  have hQ0_pos : ∀ x ∈ Icc s_min 1, 0 < largeKappaQ0 K V x := fun x hx ↦ by
    rw [largeKappaQ0_def]; exact Real.sqrt_pos.mpr (div_pos (m1_pos hK (hx_pos x hx)) (by linarith))
  have hQ0_c : ContinuousOn (largeKappaQ0 K V) (Icc s_min 1) := fun x hx ↦
    (hasDerivAt_largeKappaQ0 hK hV (hx_pos x hx)).continuousAt.continuousWithinAt
  have hm1d_c : ContinuousOn (m1Deriv K) (Icc s_min 1) := fun x hx ↦
    (hasDerivAt_m1Deriv (by linarith [hx_pos x hx])).continuousAt.continuousWithinAt
  have hm1d2_c : ContinuousOn (m1Deriv2 K) (Icc s_min 1) := by
    rw [funext (m1Deriv2_def K)]
    exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 3)
      fun x hx ↦ pow_ne_zero 3 (by dsimp; linarith [hx_pos x hx])
  have hq0'_c : ContinuousOn q0' (Icc s_min 1) :=
    hm1d_c.div (continuousOn_const.mul hQ0_c) fun x hx ↦ (mul_pos (by linarith) (hQ0_pos x hx)).ne'
  have hg_c : ContinuousOn g (Icc s_min 1) := (continuousOn_const.mul hQ0_c).add
    (continuousOn_const.mul ((hm1d_c.div_const (8 * L)).sub continuousOn_const))
  have hg'_c : ContinuousOn g' (Icc s_min 1) := (continuousOn_const.mul hq0'_c).add
    (continuousOn_const.mul (hm1d2_c.div_const (8 * L)))
  have hF_c : ContinuousOn (largeKappaSVel K L V ε) (Icc s_min 1) :=
    (hQ0_c.mul hg_c).congr fun x hx ↦ largeKappaSVel_eq hK hV (hx_pos x hx).le
  have hF'_c : ContinuousOn F' (Icc s_min 1) := (hq0'_c.mul hg_c).add (hQ0_c.mul hg'_c)
  have hF_d : ∀ x ∈ Ico s_min 1, HasDerivWithinAt (largeKappaSVel K L V ε) (F' x) (Ici x) x :=
    fun x hx ↦ by
      have hxp : 0 < x := hs_pos.trans_le hx.1
      have hQ0_d := hasDerivAt_largeKappaQ0 hK hV hxp
      have hg_d : HasDerivAt g (g' x) x := (hQ0_d.const_mul (-V)).add
        ((((hasDerivAt_m1Deriv (by linarith)).div_const (8 * L)).sub_const (V / 2)).const_mul ε)
      exact ((hQ0_d.mul hg_d).hasDerivWithinAt).congr
        (fun y (hy : x ≤ y) ↦ largeKappaSVel_eq hK hV (hxp.le.trans hy))
        (largeKappaSVel_eq hK hV hxp.le)
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨s_min, le_rfl, hs_le⟩ (continuous_abs.comp_continuousOn hF'_c)
  let Lip : ℝ := |F' x₀|; have hLip_nn : 0 ≤ Lip := abs_nonneg _
  have hseg : ∀ x ∈ Icc s_min 1, ∀ y ∈ Icc s_min 1, x ≤ y →
      |largeKappaSVel K L V ε y - largeKappaSVel K L V ε x| ≤ Lip * (y - x) :=
    fun x hx y hy hxy ↦ by
      have hbd : ∀ z ∈ Ico x y, ‖F' z‖ ≤ Lip := fun z hz ↦ by
        simpa [Real.norm_eq_abs] using hx₀ ⟨hx.1.trans hz.1, hz.2.le.trans hy.2⟩
      simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_right_le_segment
        (hF_c.mono (Icc_subset_Icc hx.1 hy.2))
        (fun z hz ↦ hF_d z ⟨hx.1.trans hz.1, hz.2.trans_le hy.2⟩) hbd y ⟨hxy, le_rfl⟩
  refine ⟨Lip, hLip_nn, fun u v ↦ ?_⟩
  let su : ℝ := Set.projIcc s_min 1 hs_le u; let sv : ℝ := Set.projIcc s_min 1 hs_le v
  have hsu : su ∈ Icc s_min 1 := (Set.projIcc s_min 1 hs_le u).2
  have hsv : sv ∈ Icc s_min 1 := (Set.projIcc s_min 1 hs_le v).2
  have hproj : |su - sv| ≤ |u - v| := by
    simpa [Subtype.dist_eq, Real.dist_eq] using (LipschitzWith.projIcc hs_le).dist_le_mul u v
  have hpair : |largeKappaSVel K L V ε su - largeKappaSVel K L V ε sv| ≤ Lip * |su - sv| := by
    rcases le_total su sv with hle | hle
    · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact hseg su hsu sv hsv hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hseg sv hsv su hsu hle
  exact hpair.trans (mul_le_mul_of_nonneg_left hproj hLip_nn)

/-- Global existence on `[0, ∞)` of a strictly positive pure-TG solution `(s, p, f)` to
`IsFirstOrderLargeKappaQSSASolution K L V ε` (`s 0 = 1, p 0 = 0, f 0 = 0`, `s t ∈ [s_min, 1]` with
`0 < s_min`) whenever `0 < K`, `0 < L`, `0 < V`, `4 * K * L * V < 1`, `0 < ε`, and
`ε * m1Deriv K 1 ≤ 8 * L * V * largeKappaQ0 K V 1`. -/
theorem exists_firstOrderLargeKappaQSSASolution {K L V ε : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hKLV : 4 * K * L * V < 1)
    (hε : 0 < ε) (hsmall : ε * m1Deriv K 1 ≤ 8 * L * V * largeKappaQ0 K V 1) :
    ∃ s p f : ℝ → ℝ,
      IsFirstOrderLargeKappaQSSASolution K L V ε s p f ∧
      s 0 = 1 ∧ p 0 = 0 ∧ f 0 = 0 ∧
      ∃ s_min > 0, ∀ t ∈ Ici (0 : ℝ), s_min ≤ s t ∧ s t ≤ 1 := by
  obtain ⟨s_min, hs_pos, hs_le, hvel_smin⟩ := exists_s_min_largeKappa hK hL hV hKLV hε
  obtain ⟨Lip, hLip_nn, hLip⟩ := largeKappaSVel_projIcc_lipschitz (L := L) (ε := ε) hK hV hs_pos
    hs_le
  let F : ℝ → ℝ → ℝ := fun _ u ↦ largeKappaSVel K L V ε (Set.projIcc s_min 1 hs_le u)
  have hLip_norm : ∀ t ∈ Ici (0 : ℝ), ∀ u v : ℝ, ‖F t u - F t v‖ ≤ Lip * ‖u - v‖ :=
    fun _ _ u v ↦ by simpa [F, Real.norm_eq_abs] using hLip u v
  obtain ⟨s, hs_ode⟩ := ODE.exists_isGlobalODESolutionIci (f := F) (L := fun _ ↦ Lip)
    continuousOn_const (fun _ ↦ continuousOn_const) hLip_norm 1
  have hs0 : s 0 = 1 := hs_ode.apply_zero
  have hOneLip : ∀ τ, ∀ y₁ y₂ : ℝ, y₂ ≤ y₁ → F τ y₁ - F τ y₂ ≤ Lip * (y₁ - y₂) :=
    fun _ y₁ y₂ hy ↦ (le_abs_self _).trans <| by
      simpa [F, abs_of_nonneg (sub_nonneg.mpr hy)] using hLip y₁ y₂
  have hs_ge : ∀ t ∈ Ici (0 : ℝ), s_min ≤ s t := fun t ht ↦
    ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := Lip) (F := F)
      (φ₁ := fun _ ↦ s_min) (φ₂ := s) (φ₁' := fun _ ↦ 0) (φ₂' := fun τ ↦ F τ (s τ))
      hLip_nn continuousOn_const (hs_ode.continuousOn_Icc t)
      (fun τ _ ↦ hasDerivAt_const τ s_min) (fun τ hτ ↦ hs_ode.hasDerivAt hτ.1)
      (fun τ _ y₁ y₂ hy ↦ hOneLip τ y₁ y₂ hy)
      (fun _ _ ↦ by
        have hsc : (Set.projIcc s_min 1 hs_le s_min : ℝ) = s_min :=
          congrArg Subtype.val (Set.projIcc_of_mem hs_le ⟨le_rfl, hs_le⟩)
        dsimp only [F]; rw [hsc]; exact hvel_smin)
      (fun _ _ ↦ le_rfl) (by linarith [hs0]) t ⟨ht, le_rfl⟩
  have hvel_one : largeKappaSVel K L V ε 1 ≤ 0 := by
    rw [largeKappaSVel_eq hK hV zero_le_one]
    have hg1 : -V * largeKappaQ0 K V 1 + ε * (m1Deriv K 1 / (8 * L) - V / 2) ≤ 0 := by
      have h1 : ε * (m1Deriv K 1 / (8 * L)) ≤ V * largeKappaQ0 K V 1 := by
        rw [show ε * (m1Deriv K 1 / (8 * L)) = (ε * m1Deriv K 1) / (8 * L) by ring]
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith [mul_pos hε hV]
    exact mul_nonpos_of_nonneg_of_nonpos (by rw [largeKappaQ0_def]; exact Real.sqrt_nonneg _) hg1
  have hs_le_one : ∀ t ∈ Ici (0 : ℝ), s t ≤ 1 := fun t ht ↦
    ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := Lip) (F := F)
      (φ₁ := s) (φ₂ := fun _ ↦ 1) (φ₁' := fun τ ↦ F τ (s τ)) (φ₂' := fun _ ↦ 0)
      hLip_nn (hs_ode.continuousOn_Icc t) continuousOn_const
      (fun τ hτ ↦ hs_ode.hasDerivAt hτ.1) (fun τ _ ↦ hasDerivAt_const τ 1)
      (fun τ _ y₁ y₂ hy ↦ hOneLip τ y₁ y₂ hy) (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ by
        have hsc : (Set.projIcc s_min 1 hs_le 1 : ℝ) = 1 :=
          congrArg Subtype.val (Set.projIcc_of_mem hs_le ⟨hs_le, le_rfl⟩)
        dsimp only [F]; rw [hsc]; exact hvel_one)
      (by linarith [hs0]) t ⟨ht, le_rfl⟩
  have hs_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt s (largeKappaSVel K L V ε (s t)) (Ici 0) t :=
    fun t ht ↦ by
      have hsc : (Set.projIcc s_min 1 hs_le (s t) : ℝ) = s t :=
        congrArg Subtype.val (Set.projIcc_of_mem hs_le ⟨hs_ge t ht, hs_le_one t ht⟩)
      exact (hs_ode.hasDerivWithinAt ht).congr_deriv (by dsimp only [F]; rw [hsc])
  have hm1_c : ContinuousOn (fun τ ↦ m1 K (s τ)) (Ici 0) := fun τ hτ ↦
    (hasDerivAt_m1 (by linarith [hs_pos, hs_ge τ hτ])).continuousAt
      |>.comp_continuousWithinAt (hs_ode.continuousOn τ hτ)
  have hm1d_c : ContinuousOn (fun τ ↦ m1Deriv K (s τ)) (Ici 0) := fun τ hτ ↦
    (hasDerivAt_m1Deriv (by linarith [hs_pos, hs_ge τ hτ])).continuousAt
      |>.comp_continuousWithinAt (hs_ode.continuousOn τ hτ)
  let pVel : ℝ → ℝ := fun τ ↦ m1 K (s τ) / 2 + ε * Real.sqrt (V * m1 K (s τ) / 8) +
    ε * (m1Deriv K (s τ) / (8 * L)) * Real.sqrt (m1 K (s τ) / (2 * V))
  let fVel : ℝ → ℝ := fun τ ↦ m1 K (s τ) + ε * Real.sqrt (V * m1 K (s τ) / 2)
  have hp_c : ContinuousOn pVel (Ici 0) :=
    ((hm1_c.div_const 2).add (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      ((continuousOn_const.mul hm1_c).div_const 8)))).add
      ((continuousOn_const.mul (hm1d_c.div_const (8 * L))).mul
        (Real.continuous_sqrt.comp_continuousOn (hm1_c.div_const (2 * V))))
  have hf_c : ContinuousOn fVel (Ici 0) :=
    hm1_c.add (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      ((continuousOn_const.mul hm1_c).div_const 2)))
  exact ⟨s, fun t ↦ ∫ τ in (0 : ℝ)..t, pVel τ, fun t ↦ ∫ τ in (0 : ℝ)..t, fVel τ,
    fun t ht ↦ ⟨hs_sol t ht, hasDerivWithinAt_integral_Ici_zero hp_c ht,
      hasDerivWithinAt_integral_Ici_zero hf_c ht⟩,
    hs0, intervalIntegral.integral_same, intervalIntegral.integral_same,
    s_min, hs_pos, fun t ht ↦ ⟨hs_ge t ht, hs_le_one t ht⟩⟩

/-- Global existence on `[0, ∞)` of a strictly positive pure-TG solution `(s, p, f)` to
`IsFirstOrderLargeKappaQSSASolution K L V (1 / Real.sqrt κ)` whenever `0 < K`, `0 < L`, `0 < V`,
`4 * K * L * V < 1`, and `(m1Deriv K 1 / (8 * L * V * largeKappaQ0 K V 1)) ^ 2 ≤ κ`. -/
theorem exists_firstOrderLargeKappaQSSASolution_of_large_kappa {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hKLV : 4 * K * L * V < 1)
    (hκ : (m1Deriv K 1 / (8 * L * V * largeKappaQ0 K V 1)) ^ 2 ≤ κ) :
    0 < κ ∧ ∃ s p f : ℝ → ℝ,
      IsFirstOrderLargeKappaQSSASolution K L V (1 / Real.sqrt κ) s p f ∧
      s 0 = 1 ∧ p 0 = 0 ∧ f 0 = 0 ∧
      ∃ s_min > 0, ∀ t ∈ Ici (0 : ℝ), s_min ≤ s t ∧ s t ≤ 1 := by
  have hd1_pos : 0 < m1Deriv K 1 := by rw [m1Deriv_def]; positivity
  have hQ0_pos : 0 < largeKappaQ0 K V 1 := by
    rw [largeKappaQ0_def]; exact Real.sqrt_pos.mpr (div_pos (m1_pos hK zero_lt_one) (by linarith))
  have hden_pos : 0 < 8 * L * V * largeKappaQ0 K V 1 := by positivity
  have hκ_pos : 0 < κ := (sq_pos_of_pos (div_pos hd1_pos hden_pos)).trans_le hκ
  have hsq_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  refine ⟨hκ_pos, exists_firstOrderLargeKappaQSSASolution hK hL hV hKLV (one_div_pos.mpr hsq_pos)
    ?_⟩
  have hle_sqrt : m1Deriv K 1 / (8 * L * V * largeKappaQ0 K V 1) ≤ Real.sqrt κ := by
    simpa [Real.sqrt_sq (div_pos hd1_pos hden_pos).le] using Real.sqrt_le_sqrt hκ
  have hm := (div_le_iff₀ hden_pos).mp hle_sqrt
  rw [one_div_mul_eq_div]
  exact (div_le_iff₀ hsq_pos).mpr (by linarith)

/-- Exact `O(ε²)` Taylor expansions deriving the `s'`, `p'`, `f'`, and `ε * Q'` equations of the
first-order large-`κ` reduced system upon substituting `Q_approx(s) = Q₀(s) + ε * Q₁(s)` into
`IsRescaledLargeKappaSolution` (for `0 < K`, `0 < L`, `0 < V`, `0 < s`, and
`1 + ε * Q_approx ≠ 0`). -/
theorem largeKappa_firstOrder_taylor_expansions {K L V ε s : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hs : 0 < s)
    (hden : 1 + ε * (largeKappaQ0 K V s + ε * largeKappaQ1 K L V s) ≠ 0) :
    let Q₀ := largeKappaQ0 K V s; let Q₁ := largeKappaQ1 K L V s; let Q_approx := Q₀ + ε * Q₁
    let sVel := -m1 K s + V * Q_approx ^ 2
    ((-m1 K s + V * Q_approx ^ 2) -
        (-m1 K s / 2 - ε * Real.sqrt (V * m1 K s / 8) +
          ε * (m1Deriv K s / (8 * L)) * Real.sqrt (m1 K s / (2 * V))) =
      ε ^ 2 * (V * Q₁ ^ 2)) ∧
    ((V * (rescaledM2LargeKappa ε Q_approx + Q_approx ^ 2)) -
        (m1 K s / 2 + ε * Real.sqrt (V * m1 K s / 8) +
          ε * (m1Deriv K s / (8 * L)) * Real.sqrt (m1 K s / (2 * V))) =
      ε ^ 2 * (V * (Q₁ + Q₁ ^ 2 - Q_approx ^ 2 / (1 + ε * Q_approx)))) ∧
    ((m1 K s + V * rescaledM2LargeKappa ε Q_approx) -
        (m1 K s + ε * Real.sqrt (V * m1 K s / 2)) =
      ε ^ 2 * (V * (Q₁ - Q_approx ^ 2 / (1 + ε * Q_approx)))) ∧
    (ε * (deriv (fun x ↦ largeKappaQ0 K V x + ε * largeKappaQ1 K L V x) s * sVel) -
        L * (m1 K s - V * (rescaledM2LargeKappa ε Q_approx + 2 * Q_approx ^ 2)) =
      ε ^ 2 * ((m1Deriv K s / (4 * V * Q₀)) * (V * Q₁ * (2 * Q₀ + ε * Q₁)) +
        (m1Deriv2 K s / (16 * L * V)) * sVel +
        L * V * (Q₁ + 2 * Q₁ ^ 2 - Q_approx ^ 2 / (1 + ε * Q_approx)))) := by
  intro Q₀ Q₁ Q_approx sVel
  have hm1_nn : 0 ≤ m1 K s := (m1_pos hK hs).le
  have hQ0_pos : 0 < Q₀ := by
    dsimp only [Q₀]; rw [largeKappaQ0_def]
    exact Real.sqrt_pos.mpr (div_pos (m1_pos hK hs) (by positivity))
  have hsq : V * Q₀ ^ 2 = m1 K s / 2 := by linarith [two_V_mul_largeKappaQ0_sq hK hV hs.le]
  have hQsq : V * Q_approx ^ 2 = m1 K s / 2 + 2 * ε * V * Q₀ * Q₁ + ε ^ 2 * (V * Q₁ ^ 2) := by
    dsimp only [Q_approx]
    linarith [show V * (Q₀ + ε * Q₁) ^ 2 =
      V * Q₀ ^ 2 + 2 * ε * V * Q₀ * Q₁ + ε ^ 2 * (V * Q₁ ^ 2) by ring]
  have hVQ0 : V * Q₀ = Real.sqrt (V * m1 K s / 2) := by
    calc V * Q₀ = Real.sqrt (V ^ 2) * Real.sqrt (m1 K s / (2 * V)) := by
          rw [Real.sqrt_sq hV.le]; dsimp only [Q₀]; rw [largeKappaQ0_def]
      _ = Real.sqrt (V ^ 2 * (m1 K s / (2 * V))) := (Real.sqrt_mul (sq_nonneg V) _).symm
      _ = Real.sqrt (V * m1 K s / 2) := by congr 1; field_simp [hV.ne']
  have hVQ0_half : V * Q₀ / 2 = Real.sqrt (V * m1 K s / 8) := by
    calc V * Q₀ / 2 = Real.sqrt (V * m1 K s / 2) / Real.sqrt 4 := by
          rw [hVQ0, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt ((V * m1 K s / 2) / 4) := (Real.sqrt_div (by positivity) 4).symm
      _ = Real.sqrt (V * m1 K s / 8) := by congr 1; ring
  have htaylor := rescaledM2LargeKappa_taylor_one hden
  have hdQ1 : HasDerivAt (largeKappaQ1 K L V) (m1Deriv2 K s / (16 * L * V)) s := by
    rw [funext (largeKappaQ1_def K L V)]
    exact ((hasDerivAt_m1Deriv (by linarith)).div_const (16 * L * V)).const_add (-1 / 4)
  have hdQ : deriv (fun x ↦ largeKappaQ0 K V x + ε * largeKappaQ1 K L V x) s =
      m1Deriv K s / (4 * V * Q₀) + ε * (m1Deriv2 K s / (16 * L * V)) :=
    ((hasDerivAt_largeKappaQ0 hK hV hs).add (hdQ1.const_mul ε)).deriv
  refine ⟨?_, ?_, by rw [htaylor, ← hVQ0]; dsimp only [Q_approx]; ring, ?_⟩
  · rw [hQsq, ← hVQ0_half, ← largeKappaQ0_def K V s]
    dsimp only [Q₁]; rw [largeKappaQ1_def]; field_simp [hL.ne', hV.ne']; ring
  · rw [htaylor, mul_add, hQsq, ← hVQ0_half, ← largeKappaQ0_def K V s]
    have hexp : V * (ε * Q_approx - ε ^ 2 * Q_approx ^ 2 / (1 + ε * Q_approx)) =
        ε * V * Q₀ + ε ^ 2 * V * (Q₁ - Q_approx ^ 2 / (1 + ε * Q_approx)) := by
      conv_lhs => enter [2, 1, 2]; dsimp only [Q_approx]
      ring
    rw [hexp]; dsimp only [Q₁]; rw [largeKappaQ1_def]; field_simp [hL.ne', hV.ne']; ring
  · rw [hdQ, htaylor]
    have hsVel_eq : sVel = -m1 K s / 2 + ε * (V * Q₁ * (2 * Q₀ + ε * Q₁)) := by
      dsimp only [sVel]; rw [hQsq]; ring
    have hRHS_eq : m1 K s - V * (ε * Q_approx - ε ^ 2 * Q_approx ^ 2 / (1 + ε * Q_approx) +
          2 * Q_approx ^ 2) =
        -ε * V * Q₀ * (1 + 4 * Q₁) -
          ε ^ 2 * V * (Q₁ + 2 * Q₁ ^ 2 - Q_approx ^ 2 / (1 + ε * Q_approx)) := by
      have hexp : V * (ε * Q_approx - ε ^ 2 * Q_approx ^ 2 / (1 + ε * Q_approx) +
          2 * Q_approx ^ 2) =
          V * (ε * Q_approx - ε ^ 2 * Q_approx ^ 2 / (1 + ε * Q_approx)) +
            2 * (V * Q_approx ^ 2) := by
        ring
      rw [hexp, hQsq]
      conv_lhs => enter [2, 1, 2, 1, 2]; dsimp only [Q_approx]
      ring
    have hcancel :
        m1Deriv K s / (4 * V * Q₀) * (-m1 K s / 2) + L * (V * Q₀ * (1 + 4 * Q₁)) = 0 := by
      dsimp only [Q₁]; rw [largeKappaQ1_def, show m1 K s = 2 * V * Q₀ ^ 2 by linarith]
      field_simp [hL.ne', hV.ne', hQ0_pos.ne']; ring
    rw [hRHS_eq]
    calc ε * ((m1Deriv K s / (4 * V * Q₀) + ε * (m1Deriv2 K s / (16 * L * V))) * sVel) -
          L * (-ε * V * Q₀ * (1 + 4 * Q₁) -
            ε ^ 2 * V * (Q₁ + 2 * Q₁ ^ 2 - Q_approx ^ 2 / (1 + ε * Q_approx)))
      _ = ε * (m1Deriv K s / (4 * V * Q₀) * (-m1 K s / 2) + L * (V * Q₀ * (1 + 4 * Q₁))) +
          ε ^ 2 * ((m1Deriv K s / (4 * V * Q₀)) * (V * Q₁ * (2 * Q₀ + ε * Q₁)) +
            (m1Deriv2 K s / (16 * L * V)) * sVel +
            L * V * (Q₁ + 2 * Q₁ ^ 2 - Q_approx ^ 2 / (1 + ε * Q_approx))) := by
          rw [hsVel_eq]; ring
      _ = _ := by rw [hcancel, mul_zero, zero_add]

/-! ## 2. Large-`κ` Algebraic QSSA Root Asymptotics and Trajectory Bounds -/

/-- **Large-`κ` Asymptotic Expansion of `qssaRoot` (`O(1 / (κ * √κ))` Error)**: for `0 < K`,
`0 < V`, `0 < s`, and `V / (2 * m1 K s) ≤ κ`, the `L → ∞` limit of `largeKappaQApprox` satisfies
`Real.sqrt (m1 K s / (2 * V * κ)) - 1 / (4 * κ) < qssaRoot K V κ s` and approximates
`qssaRoot K V κ s` within
`((1 / 8 + m1 K s / (2 * V)) / (2 * Real.sqrt (m1 K s / (2 * V)))) / (κ * Real.sqrt κ)`. -/
theorem qssaRoot_largeKappa_approx {K V κ s : ℝ}
    (hK : 0 < K) (hV : 0 < V) (hs : 0 < s) (hκ_ge : V / (2 * m1 K s) ≤ κ) :
    let qA := Real.sqrt (m1 K s / (2 * V * κ)) - 1 / (4 * κ)
    0 < qA ∧ qA < qssaRoot K V κ s ∧
    |qssaRoot K V κ s - qA| ≤
      ((1 / 8 + m1 K s / (2 * V)) / (2 * Real.sqrt (m1 K s / (2 * V)))) / (κ * Real.sqrt κ) := by
  intro qA
  have hm_pos : 0 < m1 K s := m1_pos hK hs
  have hκ_pos : 0 < κ := (div_pos hV (by positivity)).trans_le hκ_ge
  have hsqκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  have hsqκ_sq : (Real.sqrt κ) ^ 2 = κ := Real.sq_sqrt hκ_pos.le
  set ε := 1 / Real.sqrt κ
  have hε_pos : 0 < ε := one_div_pos.mpr hsqκ_pos
  have hε_sq : ε ^ 2 = 1 / κ := by dsimp only [ε]; rw [one_div_pow, hsqκ_sq]
  set Q₀ := largeKappaQ0 K V s
  have hQ0_pos : 0 < Q₀ := by
    dsimp only [Q₀]; rw [largeKappaQ0_def]
    exact Real.sqrt_pos.mpr (div_pos hm_pos (by positivity))
  have hQ0_sq : Q₀ ^ 2 = m1 K s / (2 * V) := by
    dsimp only [Q₀]; rw [largeKappaQ0_def, Real.sq_sqrt (div_nonneg hm_pos.le (by positivity))]
  have h2VQ0 : 2 * V * Q₀ ^ 2 = m1 K s := two_V_mul_largeKappaQ0_sq hK hV hs.le
  have hε_le_2Q0 : ε ≤ 2 * Q₀ := by
    have h1 : 1 / κ ≤ 2 * m1 K s / V := by
      rw [div_le_div_iff₀ hκ_pos hV, one_mul]
      linarith [(div_le_iff₀ (show 0 < 2 * m1 K s by positivity)).mp hκ_ge]
    nlinarith [show ε ^ 2 ≤ (2 * Q₀) ^ 2 by
      rw [hε_sq, mul_pow, hQ0_sq]
      linarith [show (2 : ℝ) ^ 2 * (m1 K s / (2 * V)) = 2 * m1 K s / V by ring]]
  have hqA_eq : qA = ε * (Q₀ - ε / 4) := by
    dsimp only [qA, ε, Q₀]; rw [largeKappaQ0_def,
      show m1 K s / (2 * V * κ) = (m1 K s / (2 * V)) / κ by ring,
      Real.sqrt_div (div_nonneg hm_pos.le (by positivity)), ← one_div_mul_eq_div]
    have hinv : (1 / Real.sqrt κ) * (1 / Real.sqrt κ / 4) = 1 / (4 * κ) := by
      rw [show (1 / Real.sqrt κ) * (1 / Real.sqrt κ / 4) = (1 / Real.sqrt κ) ^ 2 / 4 by ring,
        one_div_pow, hsqκ_sq]; ring
    linarith [show (1 / Real.sqrt κ) * (Real.sqrt (m1 K s / (2 * V)) - 1 / Real.sqrt κ / 4) =
      (1 / Real.sqrt κ) * Real.sqrt (m1 K s / (2 * V)) -
        (1 / Real.sqrt κ) * (1 / Real.sqrt κ / 4) by ring]
  have hqA_lb : (1 / 2) * ε * Q₀ ≤ qA := by rw [hqA_eq]; nlinarith
  have hqA_pos : 0 < qA := (by positivity : 0 < (1 / 2) * ε * Q₀).trans_le hqA_lb
  have hqA_ub : qA ≤ ε * Q₀ := by rw [hqA_eq]; nlinarith [sq_nonneg ε]
  set qT := qssaRoot K V κ s
  have hqT_nn : 0 ≤ qT := qssaRoot_nonneg K V κ s
  have h1qA_pos : 0 < 1 + qA := by linarith
  have hres : m1 K s - V * dgLoss κ qA = V * (ε ^ 2 / 8 + qA ^ 2 / (1 + qA)) := by
    rw [dgLoss_def, m2_def]
    have h2κ : 2 * κ * qA ^ 2 = 2 * Q₀ ^ 2 - ε * Q₀ + ε ^ 2 / 8 := by
      calc 2 * κ * qA ^ 2 = 2 * (κ * ε ^ 2) * (Q₀ - ε / 4) ^ 2 := by rw [hqA_eq]; ring
        _ = 2 * (κ * (1 / κ)) * (Q₀ - ε / 4) ^ 2 := by rw [hε_sq]
        _ = 2 * 1 * (Q₀ - ε / 4) ^ 2 := by rw [mul_one_div_cancel hκ_pos.ne']
        _ = 2 * Q₀ ^ 2 - ε * Q₀ + ε ^ 2 / 8 := by ring
    have hm2 : qA / (1 + qA) = qA - qA ^ 2 / (1 + qA) := by field_simp [h1qA_pos.ne']; ring
    rw [hm2, h2κ, show qA - qA ^ 2 / (1 + qA) + (2 * Q₀ ^ 2 - ε * Q₀ + ε ^ 2 / 8) =
      2 * Q₀ ^ 2 - ε ^ 2 / 8 - qA ^ 2 / (1 + qA) by rw [hqA_eq]; ring, ← h2VQ0]; ring
  have hfac := m1_sub_V_dgLoss_eq_qpi hqT_nn (show 0 ≤ qT + (qA - qT) by linarith)
    (qssaRoot_spec hK hV hκ_pos.le hs.le (Or.inl hκ_pos))
  rw [show qT + (qA - qT) = qA by ring] at hfac
  have hbrack_pos := qpiBracket_pos hκ_pos.le hqT_nn (show 0 ≤ qT + (qA - qT) by linarith)
  have hres_pos : 0 < V * (ε ^ 2 / 8 + qA ^ 2 / (1 + qA)) :=
    mul_pos hV (add_pos (by positivity) (div_pos (sq_pos_of_pos hqA_pos) h1qA_pos))
  have hqA_lt_qT : qA < qT := by
    have hmul : (qT - qA) * (V * qpiBracket κ qT (qA - qT)) =
        V * (ε ^ 2 / 8 + qA ^ 2 / (1 + qA)) := by linarith
    nlinarith [mul_pos hV hbrack_pos]
  refine ⟨hqA_pos, hqA_lt_qT, ?_⟩
  rw [abs_of_pos (sub_pos.mpr hqA_lt_qT)]
  have hprod : (qT - qA) * qpiBracket κ qT (qA - qT) = ε ^ 2 / 8 + qA ^ 2 / (1 + qA) :=
    mul_left_cancel₀ hV.ne' (by linarith)
  have hbrack_lb : 2 * Real.sqrt κ * Q₀ ≤ qpiBracket κ qT (qA - qT) := by
    rw [qpiBracket_def]
    have hinv_nn : 0 ≤ 1 / ((1 + qT) * (1 + qT + (qA - qT))) :=
      div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    have hκ_eps : κ * ε = Real.sqrt κ := by
      dsimp only [ε]
      calc κ * (1 / Real.sqrt κ) = (Real.sqrt κ) ^ 2 / Real.sqrt κ := by rw [mul_one_div, hsqκ_sq]
        _ = Real.sqrt κ := by rw [sq, mul_div_cancel_right₀ _ hsqκ_pos.ne']
    have h4κ : 2 * Real.sqrt κ * Q₀ ≤ 2 * κ * (2 * qT + (qA - qT)) :=
      calc 2 * Real.sqrt κ * Q₀ = 4 * κ * ((1 / 2) * ε * Q₀) := by rw [← hκ_eps]; ring
        _ ≤ 4 * κ * qA := mul_le_mul_of_nonneg_left hqA_lb (by positivity)
        _ ≤ 2 * κ * (2 * qT + (qA - qT)) := by nlinarith [hκ_pos, hqA_lt_qT]
    linarith
  have hrhs_ub : ε ^ 2 / 8 + qA ^ 2 / (1 + qA) ≤ (1 / κ) * (1 / 8 + m1 K s / (2 * V)) := by
    have hqA2 : qA ^ 2 / (1 + qA) ≤ (1 / κ) * (m1 K s / (2 * V)) :=
      (div_le_self (sq_nonneg qA) (by linarith)).trans
        ((by nlinarith : qA ^ 2 ≤ (ε * Q₀) ^ 2).trans_eq (by rw [mul_pow, hε_sq, hQ0_sq]))
    rw [hε_sq]; linarith
  have hmul_le : (qT - qA) * (2 * Real.sqrt κ * Q₀) ≤ (1 / κ) * (1 / 8 + m1 K s / (2 * V)) :=
    (mul_le_mul_of_nonneg_left hbrack_lb (sub_pos.mpr hqA_lt_qT).le).trans (hprod ▸ hrhs_ub)
  refine ((le_div_iff₀ (show 0 < 2 * Real.sqrt κ * Q₀ by positivity)).mpr hmul_le).trans_eq ?_
  dsimp only [Q₀]; rw [largeKappaQ0_def]; field_simp [hκ_pos.ne', hsqκ_pos.ne', hQ0_pos.ne']

/-- Zero-order large-`κ` limit: for fixed `0 < K`, `0 < V`, and `0 ≤ s`, `qssaRoot K V κ s → 0`
and `Real.sqrt κ * qssaRoot K V κ s → largeKappaQ0 K V s` as `κ → ∞`. -/
theorem tendsto_qssaRoot_largeKappa {K V s : ℝ} (hK : 0 < K) (hV : 0 < V) (hs : 0 ≤ s) :
    Tendsto (fun κ ↦ qssaRoot K V κ s) atTop (𝓝 0) ∧
    Tendsto (fun κ ↦ Real.sqrt κ * qssaRoot K V κ s) atTop (𝓝 (largeKappaQ0 K V s)) := by
  have hsq_atTop : Tendsto Real.sqrt atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    exact ⟨(max b 0) ^ 2, fun x hx ↦
      (le_max_left b 0).trans (Real.sqrt_sq (le_max_right b 0) ▸ Real.sqrt_le_sqrt hx)⟩
  have hq0 : Tendsto (fun κ ↦ qssaRoot K V κ s) atTop (𝓝 0) := by
    have harg : Tendsto (fun κ : ℝ ↦ 2 * κ * V) atTop atTop :=
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 * V by positivity)).congr
        fun κ ↦ by dsimp only [id]; ring
    have hub : Tendsto (fun κ : ℝ ↦ 1 / Real.sqrt (2 * κ * V)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp (hsq_atTop.comp harg)).congr fun κ ↦ (one_div _).symm
    refine tendsto_of_abs_sub_le hub ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ
    rw [sub_zero, abs_of_nonneg (qssaRoot_nonneg K V κ s)]
    exact (qssaRoot_le_sqrt_div_two_kappa_V hK hV (by linarith) hs).1.trans
      (qssaRoot_le_sqrt_div_two_kappa_V hK hV (by linarith) hs).2
  refine ⟨hq0, ?_⟩
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [show largeKappaQ0 K V 0 = 0 by rw [largeKappaQ0_def, m1_zero, zero_div, Real.sqrt_zero]]
    exact tendsto_const_nhds.congr fun κ ↦ by simp [qssaRoot_zero]
  · let C := (1 / 8 + m1 K s / (2 * V)) / (2 * Real.sqrt (m1 K s / (2 * V)))
    have hm_pos : 0 < m1 K s := m1_pos hK hs_pos
    have hC_pos : 0 < C := div_pos (add_pos (by norm_num) (div_pos hm_pos (by positivity)))
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hm_pos (by positivity))))
    refine tendsto_of_abs_sub_le ((tendsto_const_div_atTop (1 / 4 + C)).comp hsq_atTop) ?_
    filter_upwards [eventually_ge_atTop (max 1 (V / (2 * m1 K s)))] with κ hκ
    have hκ1 : 1 ≤ κ := (le_max_left _ _).trans hκ
    have hκ_ge : V / (2 * m1 K s) ≤ κ := (le_max_right _ _).trans hκ
    have hκ_pos : 0 < κ := by linarith
    have hsq_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
    have hsq_ge1 : 1 ≤ Real.sqrt κ := Real.sqrt_one ▸ Real.sqrt_le_sqrt hκ1
    obtain ⟨_, _, happ⟩ := qssaRoot_largeKappa_approx hK hV hs_pos hκ_ge
    have hsqrt_id : Real.sqrt κ * Real.sqrt (m1 K s / (2 * V * κ)) = largeKappaQ0 K V s := by
      rw [largeKappaQ0_def, ← Real.sqrt_mul hκ_pos.le]; congr 1; field_simp [hκ_pos.ne', hV.ne']
    have h1 : Real.sqrt κ * (1 / (4 * κ)) = (1 / 4) / Real.sqrt κ := by
      rw [show Real.sqrt κ * (1 / (4 * κ)) = Real.sqrt κ / (4 * (Real.sqrt κ) ^ 2) by
        rw [Real.sq_sqrt hκ_pos.le]; ring]; field_simp [hsq_pos.ne']
    have hdiff : Real.sqrt κ * qssaRoot K V κ s - largeKappaQ0 K V s =
        Real.sqrt κ * (qssaRoot K V κ s - (Real.sqrt (m1 K s / (2 * V * κ)) - 1 / (4 * κ))) -
          (1 / 4) / Real.sqrt κ := by linarith [hsqrt_id]
    have hterm1 : |Real.sqrt κ *
        (qssaRoot K V κ s - (Real.sqrt (m1 K s / (2 * V * κ)) - 1 / (4 * κ)))| ≤
        C / Real.sqrt κ := by
      rw [abs_mul, abs_of_pos hsq_pos]
      calc Real.sqrt κ * _ ≤ Real.sqrt κ * (C / (κ * Real.sqrt κ)) :=
            mul_le_mul_of_nonneg_left happ hsq_pos.le
        _ = C / κ := by field_simp [hκ_pos.ne', hsq_pos.ne']
        _ ≤ C / Real.sqrt κ := div_le_div_of_nonneg_left hC_pos.le hsq_pos
            (by nlinarith [Real.sq_sqrt hκ_pos.le])
    rw [hdiff]
    exact (b_sub hterm1 (by rw [abs_of_pos (by positivity)])).trans_eq
      (by dsimp only [Function.comp_apply]; ring)

/-- Trajectory-level `O(1 / √(2 * κ * V))` upper bound on `q(t)` along pure-TG solutions for all
`0 < K`, `0 < L`, `0 < V`, `0 < κ`, and `t ≥ 0`. -/
theorem trajectory_q_largeKappa_bound {K L V κ : ℝ} {s q : ℝ → ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 < κ)
    (hsq : IsSQSubsystemSolution K L V κ s q) (hs0 : s 0 = 1) (hq0 : q 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    q t ≤ qssaRoot K V κ 1 ∧ qssaRoot K V κ 1 ≤ 1 / Real.sqrt (2 * κ * V) := by
  have hb := qssaRoot_le_sqrt_div_two_kappa_V hK hV hκ zero_le_one
  exact ⟨q_le_qssaRoot_indep_of_L hK hL hV hκ.le (Or.inl hκ) hsq hs0 hq0.symm.le
    (hq0.symm ▸ qssaRoot_nonneg K V κ 1) t ht, hb.1.trans hb.2⟩

end Papers.arxiv_2209_06667
end
