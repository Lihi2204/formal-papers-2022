module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Roberto Esposito, Michael Gastpar,
   "From Generalisation Error to Transportation-cost Inequalities and Back", arXiv:2202.03956
   (v1), https://arxiv.org/abs/2202.03956. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Analysis.Convex.Superlinear
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Convex Duality, Expectation Bounds, and Converse Inequalities

Formalization of the convex duality framework, abstract expectation bounds, sub-Gaussian
Kullback–Leibler corollaries, and converse inequalities from Amedeo Roberto Esposito and Michael
Gastpar, *From Generalisation Error to Transportation-cost Inequalities and Back*
(`arXiv:2202.03956v3`).

## Main declarations

* **Section II — Young conjugates and half-line generalized inverses**:
  `Papers.arxiv_2202_03956.youngConjugate`, `Papers.arxiv_2202_03956.youngConjugate_def`,
  `Papers.arxiv_2202_03956.mul_le_add_youngConjugate`,
  `Papers.arxiv_2202_03956.youngConjugate_nonneg`,
  `Papers.arxiv_2202_03956.monotone_youngConjugate`,
  `Papers.arxiv_2202_03956.convexOn_youngConjugate`,
  `Papers.arxiv_2202_03956.halfLineGenInv`, `Papers.arxiv_2202_03956.halfLineGenInv_def`,
  `Papers.arxiv_2202_03956.halfLineGenInv_nonneg`,
  `Papers.arxiv_2202_03956.monotone_halfLineGenInv`,
  `Papers.arxiv_2202_03956.halfLineGenInv_le_add_div`,
  `Papers.arxiv_2202_03956.le_apply_halfLineGenInv`,
  `Papers.arxiv_2202_03956.le_halfLineGenInv_youngConjugate`,
  `Papers.arxiv_2202_03956.youngConjugate_quadratic`,
  `Papers.arxiv_2202_03956.halfLineGenInv_quadratic`,
  `Papers.arxiv_2202_03956.youngConjugate_rpow`,
  `Papers.arxiv_2202_03956.halfLineGenInv_rpow`.
* **Section II — Compactly supported / signed-measure pairing**:
  `Papers.arxiv_2202_03956.ccSignedPairing`,
  `Papers.arxiv_2202_03956.ccSignedPairing_apply`,
  `Papers.arxiv_2202_03956.ccSignedPairing_toSignedMeasure`.
* **Section III — General expectation bounds (Theorem 1 & Remark 1)**:
  `Papers.arxiv_2202_03956.integral_le_add_div_of_dual_le`,
  `Papers.arxiv_2202_03956.integral_le_halfLineGenInv_youngConjugate`,
  `Papers.arxiv_2202_03956.ccSignedPairing_le_halfLineGenInv`,
  `Papers.arxiv_2202_03956.ccSignedPairing_le_halfLineGenInv_real`,
  `Papers.arxiv_2202_03956.integral_le_halfLineGenInv_of_strongConvexOn`,
  `Papers.arxiv_2202_03956.ccSignedPairing_le_halfLineGenInv_of_strongConvexOn`,
  `Papers.arxiv_2202_03956.ccSignedPairing_le_halfLineGenInv_real_of_strongConvexOn`,
  `Papers.arxiv_2202_03956.halfLineGenInv_rpow_unit_pos`,
  `Papers.arxiv_2202_03956.exists_theorem1_ccSignedPairing_witness`.
* **Section III — Sub-Gaussian KL expectation bounds (Corollary 1)**:
  `Papers.arxiv_2202_03956.integral_eq_zero_of_hasSubgaussianMGF`,
  `Papers.arxiv_2202_03956.integrable_of_klDiv_ne_top_of_hasSubgaussianMGF`,
  `Papers.arxiv_2202_03956.integral_le_sqrt_two_mul_klDiv`,
  `Papers.arxiv_2202_03956.ofReal_integral_le_sqrt_two_mul_klDiv`,
  `Papers.arxiv_2202_03956.integral_le_sqrt_two_mul_klDiv_of_ne_top`,
  `Papers.arxiv_2202_03956.integral_sub_integral_le_sqrt_two_mul_klDiv_of_ne_top`.
* **Section V — Converse inequalities (Theorem 2)**:
  `Papers.arxiv_2202_03956.fenchelConjugate_ccSignedPairing_smul_le`,
  `Papers.arxiv_2202_03956.measureDual_smul_le`.

## Source correspondence

* `conference_041818.tex`:
  - Section II: ,  (lines 124–130).
  - Section III: Theorem 1 (, lines 234–240),
    Remark 1 (lines 268–271), Corollary 1 (, lines 288–295).
  - Section V: Theorem 2 (, lines 402–417).

## Formalization Notes

* Theorem 1 (, line 235 of `arXiv:2202.03956v3`) prints
  the generalized inverse formula with `φ(s) ≥ t` in place of `φ⋆(s) ≥ t` on `s ≥ 0`.
* Corollary 1 (, lines 288–295 of `arXiv:2202.03956v3`) omits the
  hypothesis that `ν` is a probability measure (`IsProbabilityMeasure ν`); for unnormalized
  measures `ν ≪ μ` of large total mass, `∫ X dν` can exceed `√(2 * σ² * D(ν ‖ μ))`.
* Theorem 2 (, lines 402–417 of `arXiv:2202.03956v3`)
  requires `0 ≤ ψ ν` (and `0 ≤ φ lam` for `lam > 0`) so that `ψ ν` lies in the `[0, ∞)` domain
  of `(φ⋆)⁻¹`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace Papers.arxiv_2202_03956

/-! ### Section II: Young Conjugates and Half-Line Generalized Inverses -/

section ConvexDuality

/-- The Young complementary function of `φ : ℝ → ℝ` on `(0, ∞)`, defined as
`y ↦ sup_{x > 0} (x * y - φ x)`. -/
@[expose]
noncomputable def youngConjugate (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0)

/-- Definitional unfolding of `Papers.arxiv_2202_03956.youngConjugate`. -/
theorem youngConjugate_def (φ : ℝ → ℝ) (y : ℝ) :
    youngConjugate φ y = sSup ((fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0) :=
  rfl

/-- Young's inequality for `youngConjugate`: for `0 < x`, `x * y ≤ φ x + φ⋆(y)`
whenever `x' ↦ x' * y - φ x'` is bounded above on `(0, ∞)`. -/
theorem mul_le_add_youngConjugate {φ : ℝ → ℝ} {x y : ℝ} (hx : 0 < x)
    (hbdd : BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0)) :
    x * y ≤ φ x + youngConjugate φ y := by
  have hmem : x * y - φ x ∈ (fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0 := ⟨x, hx, rfl⟩
  have hle : x * y - φ x ≤ youngConjugate φ y := le_csSup hbdd hmem
  linarith

/-- Nonnegativity of `youngConjugate` when `φ x → 0` as `x → 0⁺` and the
defining supremum is bounded above. -/
theorem youngConjugate_nonneg {φ : ℝ → ℝ} {y : ℝ}
    (hφ : Filter.Tendsto φ (𝓝[>] 0) (𝓝 0))
    (hbdd : BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0)) :
    0 ≤ youngConjugate φ y := by
  have htend : Filter.Tendsto (fun x : ℝ ↦ x * y - φ x) (𝓝[>] 0) (𝓝 0) := by
    have hid : Filter.Tendsto (fun x : ℝ ↦ x * y) (𝓝[>] 0) (𝓝 (0 * y)) :=
      (continuous_id.mul continuous_const).continuousWithinAt.tendsto
    simpa [zero_mul, sub_zero] using hid.sub hφ
  refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- Monotonicity of `youngConjugate` when all defining suprema are bounded
above. -/
theorem monotone_youngConjugate {φ : ℝ → ℝ}
    (hbdd : ∀ y, BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0)) :
    Monotone (youngConjugate φ) := by
  intro y₁ y₂ hy
  have hne : ((fun x : ℝ ↦ x * y₁ - φ x) '' Set.Ioi 0).Nonempty :=
    ⟨1 * y₁ - φ 1, 1, zero_lt_one, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨x, hx : 0 < x, rfl⟩
  have hmul : x * y₁ - φ x ≤ x * y₂ - φ x := by gcongr
  exact hmul.trans (le_csSup (hbdd y₂) ⟨x, hx, rfl⟩)

/-- Convexity of `youngConjugate` on `ℝ` when all defining suprema are bounded
above. -/
theorem convexOn_youngConjugate {φ : ℝ → ℝ}
    (hbdd : ∀ y, BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0)) :
    ConvexOn ℝ Set.univ (youngConjugate φ) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have hne : ((fun x : ℝ ↦ x * (a • y₁ + b • y₂) - φ x) '' Set.Ioi 0).Nonempty :=
    ⟨1 * (a • y₁ + b • y₂) - φ 1, 1, zero_lt_one, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨x, hx : 0 < x, rfl⟩
  have h1 : x * y₁ - φ x ≤ youngConjugate φ y₁ := le_csSup (hbdd y₁) ⟨x, hx, rfl⟩
  have h2 : x * y₂ - φ x ≤ youngConjugate φ y₂ := le_csSup (hbdd y₂) ⟨x, hx, rfl⟩
  have hcomb : a * (x * y₁ - φ x) + b * (x * y₂ - φ x) ≤
      a * youngConjugate φ y₁ + b * youngConjugate φ y₂ := by gcongr
  have heq : x * (a * y₁ + b * y₂) - φ x = a * (x * y₁ - φ x) + b * (x * y₂ - φ x) := by
    calc x * (a * y₁ + b * y₂) - φ x
        = a * (x * y₁) + b * (x * y₂) - (a + b) * φ x := by rw [hab, one_mul]; ring
      _ = a * (x * y₁ - φ x) + b * (x * y₂ - φ x) := by ring
  simp only [smul_eq_mul]
  rw [heq]
  exact hcomb

/-- The generalized inverse of `g : ℝ → ℝ` on `[0, ∞)`, defined as
`t ↦ inf {s ≥ 0 | t ≤ g s}`. -/
@[expose]
noncomputable def halfLineGenInv (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ t ≤ g s}

/-- Definitional unfolding of `halfLineGenInv`. -/
theorem halfLineGenInv_def (g : ℝ → ℝ) (t : ℝ) :
    halfLineGenInv g t = sInf {s : ℝ | 0 ≤ s ∧ t ≤ g s} :=
  rfl

/-- Nonnegativity of `halfLineGenInv`. -/
theorem halfLineGenInv_nonneg (g : ℝ → ℝ) (t : ℝ) : 0 ≤ halfLineGenInv g t := by
  rw [halfLineGenInv_def]
  by_cases hne : ({s : ℝ | 0 ≤ s ∧ t ≤ g s}).Nonempty
  · exact le_csInf hne fun _ hs ↦ hs.1
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]

/-- Monotonicity of `halfLineGenInv` when every level set `{s ≥ 0 | t ≤ g s}`
is nonempty. -/
theorem monotone_halfLineGenInv {g : ℝ → ℝ} (hne : ∀ t, ∃ s, 0 ≤ s ∧ t ≤ g s) :
    Monotone (halfLineGenInv g) := by
  intro t₁ t₂ ht
  rw [halfLineGenInv_def, halfLineGenInv_def]
  exact csInf_le_csInf ⟨0, fun _ hs ↦ hs.1⟩ (hne t₂) fun _ hs ↦ ⟨hs.1, ht.trans hs.2⟩

/-- Upper bound on the half-line generalized inverse of `youngConjugate φ` in terms of
`(φ lam + c) / lam` for `0 < lam` with `0 ≤ φ lam + c`. -/
theorem halfLineGenInv_le_add_div {φ : ℝ → ℝ} {c lam : ℝ} (hlam : 0 < lam)
    (hc : 0 ≤ φ lam + c)
    (hbdd : ∀ y, BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0)) :
    halfLineGenInv (youngConjugate φ) c ≤ (φ lam + c) / lam := by
  rw [halfLineGenInv_def]
  refine csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ⟨div_nonneg hc hlam.le, ?_⟩
  have hy := mul_le_add_youngConjugate hlam (hbdd ((φ lam + c) / lam))
  rw [mul_div_cancel₀ _ hlam.ne'] at hy
  linarith

/-- Lower semicontinuity / attainment property of `halfLineGenInv`: if `g` is
continuous on `[0, ∞)` and tends to `+∞` at `+∞`, then `t ≤ g (halfLineGenInv g t)`. -/
theorem le_apply_halfLineGenInv {g : ℝ → ℝ} (hcont : ContinuousOn g (Set.Ici 0))
    (htend : Filter.Tendsto g Filter.atTop Filter.atTop) (t : ℝ) :
    t ≤ g (halfLineGenInv g t) := by
  have hne : ({s : ℝ | 0 ≤ s ∧ t ≤ g s}).Nonempty := by
    obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.1 htend t
    exact ⟨max M 0, le_max_right _ _, hM _ (le_max_left _ _)⟩
  have hbdd : BddBelow {s : ℝ | 0 ≤ s ∧ t ≤ g s} := ⟨0, fun _ hs ↦ hs.1⟩
  have hclosed : IsClosed {s : ℝ | 0 ≤ s ∧ t ≤ g s} :=
    hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  exact (hclosed.csInf_mem hne hbdd).2

/-- Boucheron–Lugosi–Massart duality step: if `φ(x) / x → 0` as `x → 0⁺`, all Young conjugate
suprema are bounded above, and `lam * a - φ lam ≤ c` for all `lam > 0`, then
`a ≤ halfLineGenInv (youngConjugate φ) c`. -/
theorem le_halfLineGenInv_youngConjugate {φ : ℝ → ℝ} {a c : ℝ}
    (hφ : Filter.Tendsto (fun x : ℝ ↦ φ x / x) (𝓝[>] 0) (𝓝 0))
    (hbdd : ∀ y, BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0))
    (hle : ∀ lam > 0, lam * a - φ lam ≤ c) :
    a ≤ halfLineGenInv (youngConjugate φ) c := by
  have hφ0 : Filter.Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have hmul : Filter.Tendsto (fun x : ℝ ↦ x * (φ x / x)) (𝓝[>] 0) (𝓝 (0 * 0)) :=
      (continuous_id.continuousWithinAt.tendsto).mul hφ
    rw [zero_mul] at hmul
    exact hmul.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ mul_div_cancel₀ _ hx.ne')
  have hne_set : ({s : ℝ | 0 ≤ s ∧ c ≤ youngConjugate φ s}).Nonempty := by
    refine ⟨max (c + φ 1) 0, le_max_right _ _, ?_⟩
    have h1 : 1 * max (c + φ 1) 0 - φ 1 ≤ youngConjugate φ (max (c + φ 1) 0) :=
      le_csSup (hbdd (max (c + φ 1) 0)) ⟨1, zero_lt_one, rfl⟩
    linarith [le_max_left (c + φ 1) 0]
  by_contra! hlt
  have ha_pos : 0 < a := (halfLineGenInv_nonneg (youngConjugate φ) c).trans_lt hlt
  obtain ⟨s, ⟨hs0, hcs⟩, hsa⟩ :=
    (csInf_lt_iff (s := {s : ℝ | 0 ≤ s ∧ c ≤ youngConjugate φ s})
      ⟨0, fun _ h ↦ h.1⟩ hne_set).1 hlt
  rcases hs0.eq_or_lt with rfl | hs_pos
  · have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), φ x / x < a ∧ x ∈ Set.Ioi 0 :=
      Filter.Eventually.and (hφ (Iio_mem_nhds ha_pos)) self_mem_nhdsWithin
    obtain ⟨lam, hlam_lt, hlam_pos⟩ := hev.exists
    have hpos_gap : 0 < lam * a - φ lam := by
      have hdiv := (div_lt_iff₀ hlam_pos).1 hlam_lt
      linarith
    rcases le_or_gt c 0 with hc0 | hc_pos
    · linarith [hle lam hlam_pos]
    · have htend0 : Filter.Tendsto (fun x : ℝ ↦ x * (0 : ℝ) - φ x) (𝓝[>] 0) (𝓝 0) := by
        simpa using hφ0.neg
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.1 htend0 (c / 2) (by positivity)
      set ε := min (c / 4) (δ * a / 2)
      have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
      have hne0 : ((fun x : ℝ ↦ x * (0 : ℝ) - φ x) '' Set.Ioi 0).Nonempty :=
        ⟨1 * 0 - φ 1, 1, zero_lt_one, rfl⟩
      obtain ⟨_, ⟨lam', hlam'_pos, rfl⟩, hlam'_gt⟩ :=
        exists_lt_of_lt_csSup hne0 (sub_lt_self (youngConjugate φ 0) hε_pos)
      have hlam'_ge : δ ≤ lam' := by
        by_contra! hlt_δ
        have hdist : dist lam' 0 < δ := by simpa [Real.dist_eq, abs_of_pos hlam'_pos] using hlt_δ
        have hsmall := hδ hlam'_pos hdist
        rw [Real.dist_eq, sub_zero, abs_lt] at hsmall
        have hε_le : ε ≤ c / 4 := min_le_left _ _
        linarith
      have hε_le2 : ε ≤ δ * a / 2 := min_le_right _ _
      have hgap : c < lam' * a - φ lam' := by
        have h1 : δ * a ≤ lam' * a := mul_le_mul_of_nonneg_right hlam'_ge ha_pos.le
        linarith
      linarith [hle lam' hlam'_pos]
  · have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), φ x / x < s ∧ x ∈ Set.Ioi 0 :=
      Filter.Eventually.and (hφ (Iio_mem_nhds hs_pos)) self_mem_nhdsWithin
    obtain ⟨lam₁, hlam₁_lt, hlam₁_pos⟩ := hev.exists
    have hpos_s : 0 < youngConjugate φ s := by
      have h1 : 0 < lam₁ * s - φ lam₁ := by
        have hdiv := (div_lt_iff₀ hlam₁_pos).1 hlam₁_lt
        linarith
      exact h1.trans_le (le_csSup (hbdd s) ⟨lam₁, hlam₁_pos, rfl⟩)
    set c' := youngConjugate φ s
    have htends : Filter.Tendsto (fun x : ℝ ↦ x * s - φ x) (𝓝[>] 0) (𝓝 0) := by
      have hid : Filter.Tendsto (fun x : ℝ ↦ x * s) (𝓝[>] 0) (𝓝 (0 * s)) :=
        (continuous_id.mul continuous_const).continuousWithinAt.tendsto
      simpa [zero_mul, sub_zero] using hid.sub hφ0
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.1 htends (c' / 2) (by positivity)
    set ε := min (c' / 4) (δ * (a - s) / 2)
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hnes : ((fun x : ℝ ↦ x * s - φ x) '' Set.Ioi 0).Nonempty :=
      ⟨1 * s - φ 1, 1, zero_lt_one, rfl⟩
    obtain ⟨_, ⟨lam, hlam_pos, rfl⟩, hlam_gt⟩ :=
      exists_lt_of_lt_csSup hnes (sub_lt_self c' hε_pos)
    have hlam_ge : δ ≤ lam := by
      by_contra! hlt_δ
      have hdist : dist lam 0 < δ := by simpa [Real.dist_eq, abs_of_pos hlam_pos] using hlt_δ
      have hsmall := hδ hlam_pos hdist
      rw [Real.dist_eq, sub_zero, abs_lt] at hsmall
      have hε_le : ε ≤ c' / 4 := min_le_left _ _
      linarith
    have hε_le2 : ε ≤ δ * (a - s) / 2 := min_le_right _ _
    have hgap : c < lam * a - φ lam := by
      have h1 : δ * (a - s) ≤ lam * (a - s) :=
        mul_le_mul_of_nonneg_right hlam_ge (sub_pos.2 hsa).le
      have h2 : lam * a - φ lam = (lam * s - φ lam) + lam * (a - s) := by ring
      linarith
    linarith [hle lam hlam_pos]

/-- Closed form of `youngConjugate` for the quadratic function
`x ↦ x ^ 2 * v / 2` with `0 < v` and `0 ≤ y`. -/
theorem youngConjugate_quadratic {v y : ℝ} (hv : 0 < v) (hy : 0 ≤ y) :
    youngConjugate (fun x ↦ x ^ 2 * v / 2) y = y ^ 2 / (2 * v) := by
  have hle_pt : ∀ x : ℝ, x * y - x ^ 2 * v / 2 ≤ y ^ 2 / (2 * v) := fun x ↦ by
    have hsq : 0 ≤ (x * v - y) ^ 2 / (2 * v) := by positivity
    have hdiff : y ^ 2 / (2 * v) - (x * y - x ^ 2 * v / 2) = (x * v - y) ^ 2 / (2 * v) := by
      field_simp
      ring
    linarith
  have hbdd : BddAbove ((fun x : ℝ ↦ x * y - x ^ 2 * v / 2) '' Set.Ioi 0) :=
    ⟨y ^ 2 / (2 * v), fun _ ⟨x, _, hx⟩ ↦ hx ▸ hle_pt x⟩
  refine le_antisymm (csSup_le ⟨1 * y - 1 ^ 2 * v / 2, 1, zero_lt_one, rfl⟩
    fun _ ⟨x, _, hx⟩ ↦ hx ▸ hle_pt x) ?_
  rcases hy.eq_or_lt with rfl | hy_pos
  · have htend : Filter.Tendsto (fun x : ℝ ↦ x ^ 2 * v / 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ ↦ x ^ 2 * v / 2) := by fun_prop
      have ht : Filter.Tendsto (fun x : ℝ ↦ x ^ 2 * v / 2) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ 2 * v / 2)) :=
        hc.continuousWithinAt
      simpa using ht
    simpa using youngConjugate_nonneg htend hbdd
  · have hx₀ : 0 < y / v := div_pos hy_pos hv
    have heq : (y / v) * y - (y / v) ^ 2 * v / 2 = y ^ 2 / (2 * v) := by
      field_simp
      ring
    exact le_csSup hbdd ⟨y / v, hx₀, heq⟩

/-- Closed form of `halfLineGenInv` for the dual quadratic function
`y ↦ y ^ 2 / (2 * v)` with `0 < v` and `0 ≤ t`. -/
theorem halfLineGenInv_quadratic {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t) :
    halfLineGenInv (fun y ↦ y ^ 2 / (2 * v)) t = √(2 * v * t) := by
  set s₀ := √(2 * v * t)
  have hs₀_nonneg : 0 ≤ s₀ := Real.sqrt_nonneg _
  have hs₀_mem : s₀ ∈ {s : ℝ | 0 ≤ s ∧ t ≤ s ^ 2 / (2 * v)} := by
    refine ⟨hs₀_nonneg, ?_⟩
    rw [Real.sq_sqrt (by positivity), mul_div_cancel_left₀ _ (by positivity)]
  refine le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ hs₀_mem)
    (le_csInf ⟨s₀, hs₀_mem⟩ fun s ⟨hs0, hts⟩ ↦ ?_)
  have hmul : 2 * v * t ≤ s ^ 2 := by
    have hdiv := (le_div_iff₀ (by positivity : 0 < 2 * v)).1 hts
    linarith
  simpa [s₀, Real.sqrt_sq hs0] using Real.sqrt_le_sqrt hmul

/-- Closed form of `youngConjugate` for the power function
`x ↦ |c * x| ^ β / β` with `0 < c`, `1 < β`, `α = β / (β - 1)`, and `0 ≤ y`. -/
theorem youngConjugate_rpow {c β α y : ℝ} (hc : 0 < c) (hβ : 1 < β)
    (hα : α = β / (β - 1)) (hy : 0 ≤ y) :
    youngConjugate (fun x ↦ |c * x| ^ β / β) y = |y / c| ^ α / α := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hβ1_pos : 0 < β - 1 := sub_pos.2 hβ
  have hα_pos : 0 < α := by rw [hα]; exact div_pos hβ_pos hβ1_pos
  have hpq : β.HolderConjugate α := by
    rw [Real.holderConjugate_iff]
    refine ⟨hβ, ?_⟩
    rw [hα]
    field_simp
    ring
  have hle_pt : ∀ x : ℝ, x * y - |c * x| ^ β / β ≤ |y / c| ^ α / α := fun x ↦ by
    have hyoung := Real.young_inequality (c * x) (y / c) hpq
    have hmul : (c * x) * (y / c) = x * y := by field_simp
    linarith
  have hbdd : BddAbove ((fun x : ℝ ↦ x * y - |c * x| ^ β / β) '' Set.Ioi 0) :=
    ⟨|y / c| ^ α / α, fun _ ⟨x, _, hx⟩ ↦ hx ▸ hle_pt x⟩
  refine le_antisymm (csSup_le ⟨1 * y - |c * 1| ^ β / β, 1, zero_lt_one, rfl⟩
    fun _ ⟨x, _, hx⟩ ↦ hx ▸ hle_pt x) ?_
  rcases hy.eq_or_lt with rfl | hy_pos
  · have htend : Filter.Tendsto (fun x : ℝ ↦ |c * x| ^ β / β) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun x : ℝ ↦ |c * x| ^ β / β) :=
        ((continuous_const.mul continuous_id).abs.rpow_const
          fun _ ↦ Or.inr hβ_pos.le).div_const β
      have hc0 : Filter.Tendsto (fun x : ℝ ↦ |c * x| ^ β / β) (𝓝 0) (𝓝 (|c * 0| ^ β / β)) :=
        hcont.continuousAt
      simpa [Real.zero_rpow hβ_pos.ne'] using hc0.mono_left nhdsWithin_le_nhds
    have hnonneg := youngConjugate_nonneg htend hbdd
    simpa [Real.zero_rpow hα_pos.ne'] using hnonneg
  · have hyc_pos : 0 < y / c := div_pos hy_pos hc
    set x₀ := (y / c) ^ (α - 1) / c
    have hx₀_pos : 0 < x₀ := div_pos (Real.rpow_pos_of_pos hyc_pos _) hc
    have hcx₀ : c * x₀ = (y / c) ^ (α - 1) := mul_div_cancel₀ _ hc.ne'
    have hpow_eq : (c * x₀) ^ β = (y / c) ^ α := by
      rw [hcx₀, ← Real.rpow_mul hyc_pos.le]
      congr 1
      rw [hα]
      field_simp
      ring
    have heq_young := (Real.young_inequality_eq_iff_of_nonneg
      (mul_nonneg hc.le hx₀_pos.le) hyc_pos.le hpq).2 hpow_eq
    have heq : x₀ * y - |c * x₀| ^ β / β = |y / c| ^ α / α := by
      have hmul : (c * x₀) * (y / c) = x₀ * y := by field_simp
      rw [abs_of_pos (mul_pos hc hx₀_pos), abs_of_pos hyc_pos]
      linarith
    exact le_csSup hbdd ⟨x₀, hx₀_pos, heq⟩

/-- Closed form of `halfLineGenInv` for the dual power function
`y ↦ |y / c| ^ α / α` with `0 < c`, `1 < α`, and `0 ≤ t`. -/
theorem halfLineGenInv_rpow {c α t : ℝ} (hc : 0 < c) (hα : 1 < α) (ht : 0 ≤ t) :
    halfLineGenInv (fun y ↦ |y / c| ^ α / α) t = (α * c ^ α * t) ^ (1 / α) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hcα_pos : 0 < c ^ α := Real.rpow_pos_of_pos hc α
  set s₀ := (α * c ^ α * t) ^ (1 / α)
  have hs₀_nonneg : 0 ≤ s₀ := Real.rpow_nonneg (by positivity) _
  have hs₀_pow : s₀ ^ α = α * c ^ α * t := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  have hs₀_mem : s₀ ∈ {s : ℝ | 0 ≤ s ∧ t ≤ |s / c| ^ α / α} := by
    refine ⟨hs₀_nonneg, ?_⟩
    rw [abs_of_nonneg (div_nonneg hs₀_nonneg hc.le), Real.div_rpow hs₀_nonneg hc.le, hs₀_pow]
    have hcalc : α * c ^ α * t / c ^ α / α = t := by field_simp
    rw [hcalc]
  refine le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ hs₀_mem)
    (le_csInf ⟨s₀, hs₀_mem⟩ fun s ⟨hs0, hts⟩ ↦ ?_)
  dsimp only at hts
  rw [abs_of_nonneg (div_nonneg hs0 hc.le), Real.div_rpow hs0 hc.le] at hts
  have hmul : α * c ^ α * t ≤ s ^ α := by
    have h1 : t * α ≤ s ^ α / c ^ α := (le_div_iff₀ hα_pos).1 hts
    have h2 : α * t * c ^ α ≤ s ^ α := (le_div_iff₀ hcα_pos).1 (by linarith)
    linarith
  calc s₀ = (α * c ^ α * t) ^ (1 / α) := rfl
    _ ≤ (s ^ α) ^ (1 / α) := Real.rpow_le_rpow (by positivity) hmul (by positivity)
    _ = s := by rw [← Real.rpow_mul hs0, mul_one_div_cancel hα_pos.ne', Real.rpow_one]

end ConvexDuality

/-! ### Section II: Compactly Supported / Signed-Measure Pairing -/

section Pairing

/-- Natural bilinear pairing between compactly supported continuous functions `C_c(X, ℝ)` and
signed measures `SignedMeasure X` via vector-measure integration. -/
@[expose]
noncomputable def ccSignedPairing {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] : C_c(X, ℝ) →ₗ[ℝ] SignedMeasure X →ₗ[ℝ] ℝ where
  toFun f :=
    { toFun := fun ν ↦ ∫ᵛ x, f x ∂•ν
      map_add' := fun ν₁ ν₂ ↦ by
        have h1 : IsFiniteMeasure ν₁.variation := by
          rw [← SignedMeasure.totalVariation_eq_variation]
          infer_instance
        have h2 : IsFiniteMeasure ν₂.variation := by
          rw [← SignedMeasure.totalVariation_eq_variation]
          infer_instance
        refine VectorMeasure.integral_add_vectorMeasure ?_ ?_
        · exact Integrable.of_bound f.continuous.measurable.aestronglyMeasurable
            ‖f.toBoundedContinuousFunction‖
            (ae_of_all _ fun x ↦ f.toBoundedContinuousFunction.norm_coe_le_norm x)
        · exact Integrable.of_bound f.continuous.measurable.aestronglyMeasurable
            ‖f.toBoundedContinuousFunction‖
            (ae_of_all _ fun x ↦ f.toBoundedContinuousFunction.norm_coe_le_norm x)
      map_smul' := fun r ν ↦ by
        simp }
  map_add' f₁ f₂ := by
    ext ν
    have hfin : IsFiniteMeasure ν.variation := by
      rw [← SignedMeasure.totalVariation_eq_variation]
      infer_instance
    refine VectorMeasure.integral_fun_add ?_ ?_
    · exact Integrable.of_bound f₁.continuous.measurable.aestronglyMeasurable
        ‖f₁.toBoundedContinuousFunction‖
        (ae_of_all _ fun x ↦ f₁.toBoundedContinuousFunction.norm_coe_le_norm x)
    · exact Integrable.of_bound f₂.continuous.measurable.aestronglyMeasurable
        ‖f₂.toBoundedContinuousFunction‖
        (ae_of_all _ fun x ↦ f₂.toBoundedContinuousFunction.norm_coe_le_norm x)
  map_smul' r f := by
    ext ν
    simpa [smul_eq_mul] using VectorMeasure.integral_fun_smul ν
      (ContinuousLinearMap.lsmul ℝ ℝ) r (f : X → ℝ)

/-- Evaluation of `ccSignedPairing` as a signed-measure integral. -/
@[simp, grind =]
theorem ccSignedPairing_apply {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (f : C_c(X, ℝ)) (ν : SignedMeasure X) :
    ccSignedPairing f ν = ∫ᵛ x, f x ∂•ν :=
  rfl

/-- On the signed measure `μ.toSignedMeasure` associated with a finite measure `μ`,
`ccSignedPairing f μ.toSignedMeasure` equals the Bochner integral
`∫ x, f x ∂μ`. -/
theorem ccSignedPairing_toSignedMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (f : C_c(X, ℝ)) (μ : Measure X) [IsFiniteMeasure μ] :
    ccSignedPairing f μ.toSignedMeasure = ∫ x, f x ∂μ := by
  rw [ccSignedPairing_apply]
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)) =
      (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip := by
    ext
    simp
  rw [hflip, VectorMeasure.integral_toSignedMeasure]

end Pairing

/-! ### Section III: General Expectation Bounds (Theorem 1) -/

section GeneralBounds

/-- Single-parameter variational upper bound on `∫ x, f x ∂ν` from a Fenchel–Young dual bound
and a `φ lam` growth bound for `0 < lam`. -/
theorem integral_le_add_div_of_dual_le {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {f : X → ℝ} {φ : ℝ → ℝ} {ψ : (X → ℝ) → ℝ} {ψ_star : Measure X → ℝ}
    (hdual : ∀ lam > 0, lam * (∫ x, f x ∂ν) - ψ (fun x ↦ lam * f x) ≤ ψ_star ν)
    (hbound : ∀ lam > 0, ψ (fun x ↦ lam * f x) ≤ φ lam)
    {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, f x ∂ν ≤ (φ lam + ψ_star ν) / lam := by
  rw [le_div_iff₀ hlam, mul_comm]
  linarith [hdual lam hlam, hbound lam hlam]

/-- Abstract expectation bound in terms of the half-line generalized inverse of
`youngConjugate φ`: if `lam * ∫ f dν - ψ(lam f) ≤ ψ_star ν` and `ψ(lam f) ≤ φ lam` for all
`lam > 0`, with `φ(x) / x → 0` as `x → 0⁺` and bounded Young conjugate suprema, then
`∫ x, f x ∂ν ≤ halfLineGenInv (youngConjugate φ) (ψ_star ν)`. -/
theorem integral_le_halfLineGenInv_youngConjugate {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {f : X → ℝ} {φ : ℝ → ℝ} {ψ : (X → ℝ) → ℝ} {ψ_star : Measure X → ℝ}
    (hdual : ∀ lam > 0, lam * (∫ x, f x ∂ν) - ψ (fun x ↦ lam * f x) ≤ ψ_star ν)
    (hbound : ∀ lam > 0, ψ (fun x ↦ lam * f x) ≤ φ lam)
    (hφ : Filter.Tendsto (fun x : ℝ ↦ φ x / x) (𝓝[>] 0) (𝓝 0))
    (hbdd : ∀ y, BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0)) :
    ∫ x, f x ∂ν ≤ halfLineGenInv (youngConjugate φ) (ψ_star ν) :=
  le_halfLineGenInv_youngConjugate hφ hbdd fun lam hlam ↦
    by linarith [hdual lam hlam, hbound lam hlam]

/-- Compactly supported / signed-measure pairing version of the general expectation bound using
`TauCeti.fenchelConjugate ccSignedPairing ψ ν`. -/
theorem ccSignedPairing_le_halfLineGenInv {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : SignedMeasure X} {f : C_c(X, ℝ)} {ψ : C_c(X, ℝ) → EReal}
    {φ : ℝ → ℝ}
    (hbound : ∀ lam : ℝ, 0 < lam → ψ (lam • f) ≤ (φ lam : EReal))
    (hφ : Filter.Tendsto (fun x : ℝ ↦ φ x / x) (𝓝[>] 0) (𝓝 0))
    (hbdd : ∀ y, BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0))
    (htop : TauCeti.fenchelConjugate ccSignedPairing ψ ν ≠ ⊤) :
    ccSignedPairing f ν ≤
      halfLineGenInv (youngConjugate φ) (TauCeti.fenchelConjugate ccSignedPairing ψ ν).toReal := by
  refine le_halfLineGenInv_youngConjugate hφ hbdd fun lam hlam ↦ ?_
  have hne_lam : ψ (lam • f) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (φ lam)) (hbound lam hlam)
  have hbot_lam : ψ (lam • f) ≠ ⊥ := fun hb ↦
    htop (TauCeti.fenchelConjugate_eq_top_of_eq_bot ccSignedPairing hb ν)
  have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate ccSignedPairing hne_lam htop
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hfy
  have hpsi : (ψ (lam • f)).toReal ≤ φ lam := by
    simpa using EReal.toReal_le_toReal (hbound lam hlam) hbot_lam (EReal.coe_ne_top (φ lam))
  linarith

/-- Real-valued functional version of `ccSignedPairing_le_halfLineGenInv`. -/
theorem ccSignedPairing_le_halfLineGenInv_real {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : SignedMeasure X} {f : C_c(X, ℝ)} {ψ : C_c(X, ℝ) → ℝ}
    {φ : ℝ → ℝ}
    (hbound : ∀ lam : ℝ, 0 < lam → ψ (lam • f) ≤ φ lam)
    (hφ : Filter.Tendsto (fun x : ℝ ↦ φ x / x) (𝓝[>] 0) (𝓝 0))
    (hbdd : ∀ y, BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0))
    (htop : TauCeti.fenchelConjugate ccSignedPairing (fun g ↦ (ψ g : EReal)) ν ≠ ⊤) :
    ccSignedPairing f ν ≤
      halfLineGenInv (youngConjugate φ)
        (TauCeti.fenchelConjugate ccSignedPairing (fun g ↦ (ψ g : EReal)) ν).toReal :=
  ccSignedPairing_le_halfLineGenInv (fun lam hlam ↦ EReal.coe_le_coe_iff.2 (hbound lam hlam))
    hφ hbdd htop

private lemma superlinear_of_strongConvexOn {φ : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hconv : StrongConvexOn Set.univ m φ) :
    Filter.Tendsto (fun x : ℝ ↦ φ x / ‖x‖) (Filter.cocompact ℝ) Filter.atTop := by
  let g : ℝ → ℝ := fun x ↦ φ x - m / 2 * x ^ 2
  have hg : ConvexOn ℝ Set.univ g := by
    simpa [g, Real.norm_eq_abs, sq_abs] using strongConvexOn_iff_convex.1 hconv
  let K : ℝ := max |g 1 - g 0| |g (-1) - g 0|
  have hquad : ∀ x : ℝ, 1 ≤ ‖x‖ → g 0 - K * ‖x‖ + m / 2 * ‖x‖ ^ 2 ≤ φ x := fun x hx ↦ by
    have hgx : g 0 - K * ‖x‖ ≤ g x := by
      rcases le_or_gt 1 x with hx1 | hx1
      · have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
        have ha : 0 ≤ (x - 1) / x := div_nonneg (sub_nonneg.2 hx1) hx0.le
        have hb : 0 ≤ 1 / x := div_nonneg zero_le_one hx0.le
        have hab : (x - 1) / x + 1 / x = 1 := by field_simp; ring
        have hcv := hg.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ x) ha hb hab
        simp only [smul_eq_mul, mul_zero, zero_add, one_div] at hcv
        have harg : x⁻¹ * x = 1 := inv_mul_cancel₀ hx0.ne'
        rw [harg] at hcv
        have hmul : x * g 1 ≤ (x - 1) * g 0 + g x := by
          have h := mul_le_mul_of_nonneg_left hcv hx0.le
          have heq : x * ((x - 1) / x * g 0 + x⁻¹ * g x) = (x - 1) * g 0 + g x := by
            field_simp
          linarith
        have hK1 : g 0 - g 1 ≤ K :=
          (neg_sub (g 1) (g 0) ▸ neg_le_abs _).trans (le_max_left _ _)
        have hKx : x * (g 0 - g 1) ≤ x * K := mul_le_mul_of_nonneg_left hK1 hx0.le
        have hnorm : ‖x‖ = x := Real.norm_of_nonneg hx0.le
        rw [hnorm]
        linarith
      · have hxneg : x < 0 := by
          by_contra! hx0
          rw [Real.norm_eq_abs, abs_of_nonneg hx0] at hx
          linarith
        have hnx : 1 ≤ -x := by
          rw [Real.norm_eq_abs, abs_of_neg hxneg] at hx
          exact hx
        have hnx0 : 0 < -x := lt_of_lt_of_le zero_lt_one hnx
        have ha : 0 ≤ (-x - 1) / (-x) := div_nonneg (sub_nonneg.2 hnx) hnx0.le
        have hb : 0 ≤ 1 / (-x) := div_nonneg zero_le_one hnx0.le
        have hab : (-x - 1) / (-x) + 1 / (-x) = 1 := by
          rw [← add_div, sub_add_cancel, div_self hnx0.ne']
        have hcv := hg.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ x) ha hb hab
        simp only [smul_eq_mul, mul_zero, zero_add, one_div] at hcv
        have harg : (-x)⁻¹ * x = -1 := by
          rw [inv_neg, neg_mul, inv_mul_cancel₀ hxneg.ne]
        rw [harg] at hcv
        have hmul : (-x) * g (-1) ≤ (-x - 1) * g 0 + g x := by
          have h := mul_le_mul_of_nonneg_left hcv hnx0.le
          have heq : (-x) * ((-x - 1) / (-x) * g 0 + (-x)⁻¹ * g x) = (-x - 1) * g 0 + g x := by
            rw [mul_add, ← mul_assoc (-x), mul_div_cancel₀ _ hnx0.ne',
              ← mul_assoc (-x), mul_inv_cancel₀ hnx0.ne', one_mul]
          linarith
        have hK2 : g 0 - g (-1) ≤ K :=
          (neg_sub (g (-1)) (g 0) ▸ neg_le_abs _).trans (le_max_right _ _)
        have hKx : (-x) * (g 0 - g (-1)) ≤ (-x) * K := mul_le_mul_of_nonneg_left hK2 hnx0.le
        have hnorm : ‖x‖ = -x := Real.norm_of_nonpos hxneg.le
        rw [hnorm]
        linarith
    dsimp [g] at hgx ⊢
    rw [sq_abs]
    linarith
  have hlow : Filter.Tendsto (fun x : ℝ ↦ g 0 * (‖x‖)⁻¹ - K + (m / 2) * ‖x‖)
      (Filter.cocompact ℝ) Filter.atTop := by
    have hinv : Filter.Tendsto (fun x : ℝ ↦ g 0 * (‖x‖)⁻¹ - K)
        (Filter.cocompact ℝ) (𝓝 (g 0 * 0 - K)) :=
      (tendsto_const_nhds.mul tendsto_norm_cocompact_atTop.inv_tendsto_atTop).sub_const _
    have hlin : Filter.Tendsto (fun x : ℝ ↦ (m / 2) * ‖x‖)
        (Filter.cocompact ℝ) Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_norm_cocompact_atTop
    exact hinv.add_atTop hlin
  refine tendsto_atTop_mono' (Filter.cocompact ℝ) ?_ hlow
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  rw [div_eq_mul_inv]
  have hqx := mul_le_mul_of_nonneg_right (hquad x hx) (inv_nonneg.2 hx0.le)
  have hcancel : (g 0 - K * ‖x‖ + m / 2 * ‖x‖ ^ 2) * (‖x‖)⁻¹ =
      g 0 * (‖x‖)⁻¹ - K + (m / 2) * ‖x‖ := by
    field_simp
  rw [hcancel] at hqx
  exact hqx

private lemma le_halfLineGenInv_of_strongConvexOn
    {val : ℝ} {φ : ℝ → ℝ} {ψ_lam : ℝ → ℝ} {m c : ℝ}
    (hdual : ∀ lam > 0, lam * val - ψ_lam lam ≤ c)
    (hbound : ∀ lam > 0, ψ_lam lam ≤ φ lam)
    (hm : 0 < m) (hconv : StrongConvexOn Set.univ m φ)
    (hlam_pos : 0 < gradient
      (fun y ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (φ x : EReal)) y).toReal)
      (halfLineGenInv
        (fun y ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (φ x : EReal)) y).toReal) c)) :
    val ≤ halfLineGenInv
      (fun y ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (φ x : EReal)) y).toReal) c := by
  set φ_star : ℝ → ℝ :=
    fun y ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (φ x : EReal)) y).toReal
  set t := halfLineGenInv φ_star c
  set lam := gradient φ_star t
  have hstrict : StrictConvexOn ℝ Set.univ φ := hconv.strictConvexOn hm
  have hcont_φ : Continuous φ :=
    continuousOn_univ.1 (hstrict.convexOn.continuousOn isOpen_univ)
  have hsuper : Filter.Tendsto (fun x : ℝ ↦ φ x / ‖x‖) (Filter.cocompact ℝ) Filter.atTop :=
    superlinear_of_strongConvexOn hm hconv
  have hcont_star : Continuous φ_star :=
    (TauCeti.contDiff_fenchelConjugate_toReal_of_superlinear hstrict hsuper).continuous
  have htend_star : Filter.Tendsto φ_star Filter.atTop Filter.atTop := by
    have haff : ∀ y : ℝ, 1 * y - φ 1 ≤ φ_star y := fun y ↦ by
      obtain ⟨_, hx₀⟩ := TauCeti.exists_fenchelConjugate_eq_of_superlinear hcont_φ hsuper y
      have hne_top : TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (φ z : EReal)) y ≠ ⊤ := by
        rw [hx₀]
        exact EReal.coe_ne_top _
      have hle := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ ℝ)
        (f := fun z ↦ (φ z : EReal)) (x := (1 : ℝ)) (y := y) (EReal.coe_ne_top (φ 1)) hne_top
      simp only [EReal.toReal_coe, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hle
      linarith
    refine tendsto_atTop_mono haff ?_
    simpa [sub_eq_add_neg] using
      (tendsto_id.const_mul_atTop zero_lt_one).atTop_add (tendsto_const_nhds (x := -φ 1))
  have hc_le : c ≤ φ_star t := le_apply_halfLineGenInv hcont_star.continuousOn htend_star c
  have ht_mem : t ∈ TauCeti.subdifferential (innerₗ ℝ) (fun x ↦ (φ x : EReal)) lam :=
    (TauCeti.mem_subdifferential_iff_eq_gradient_fenchelConjugate_of_superlinear
      hstrict hsuper lam t).2 rfl
  have hconj_eq := TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ ℝ) ht_mem
  have hstar_eq : φ_star t = lam * t - φ lam := by
    have hinner : ((innerₗ ℝ lam t : ℝ) : EReal) - (φ lam : EReal) =
        ((lam * t - φ lam : ℝ) : EReal) := by
      simp [innerₗ_apply_apply, RCLike.inner_apply, mul_comm]
    simp only [φ_star, hconj_eq, hinner, EReal.toReal_coe]
  have hmul_le : lam * val ≤ lam * t := by
    have hd := hdual lam hlam_pos
    have hb := hbound lam hlam_pos
    linarith
  exact le_of_mul_le_mul_left hmul_le hlam_pos

/-- Strong-convexity calculus version of the expectation bound: if `φ` is strongly convex on `ℝ`,
`φ_star` is the real representative of its Legendre–Fenchel conjugate, and
`gradient φ_star (halfLineGenInv φ_star c) > 0`, then `∫ x, f x ∂ν ≤ halfLineGenInv φ_star c`. -/
theorem integral_le_halfLineGenInv_of_strongConvexOn {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {f : X → ℝ} {φ : ℝ → ℝ} {ψ : (X → ℝ) → ℝ} {m c : ℝ}
    (hdual : ∀ lam > 0, lam * (∫ x, f x ∂ν) - ψ (fun x ↦ lam * f x) ≤ c)
    (hbound : ∀ lam > 0, ψ (fun x ↦ lam * f x) ≤ φ lam)
    (hm : 0 < m) (hconv : StrongConvexOn Set.univ m φ)
    (hlam_pos : 0 < gradient
      (fun y ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (φ x : EReal)) y).toReal)
      (halfLineGenInv
        (fun y ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (φ x : EReal)) y).toReal) c)) :
    ∫ x, f x ∂ν ≤ halfLineGenInv
      (fun y ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (φ x : EReal)) y).toReal) c :=
  le_halfLineGenInv_of_strongConvexOn hdual hbound hm hconv hlam_pos

/-- Compactly supported / signed-measure strong-convexity bound using
`TauCeti.fenchelConjugate ccSignedPairing ψ ν` and `TauCeti.fenchelConjugate (innerₗ ℝ)`. -/
theorem ccSignedPairing_le_halfLineGenInv_of_strongConvexOn
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : SignedMeasure X} {f : C_c(X, ℝ)} {ψ : C_c(X, ℝ) → EReal} {φ : ℝ → ℝ} {m : ℝ}
    (hbound : ∀ lam : ℝ, 0 < lam → ψ (lam • f) ≤ (φ lam : EReal))
    (hm : 0 < m) (hconv : StrongConvexOn Set.univ m φ)
    (htop : TauCeti.fenchelConjugate ccSignedPairing ψ ν ≠ ⊤)
    (hlam_pos : 0 < gradient
      (fun y ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (φ x : EReal)) y).toReal)
      (halfLineGenInv
        (fun y ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (φ x : EReal)) y).toReal)
        (TauCeti.fenchelConjugate ccSignedPairing ψ ν).toReal)) :
    ccSignedPairing f ν ≤ halfLineGenInv
      (fun y ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (φ x : EReal)) y).toReal)
      (TauCeti.fenchelConjugate ccSignedPairing ψ ν).toReal := by
  refine le_halfLineGenInv_of_strongConvexOn (ψ_lam := fun r ↦ (ψ (r • f)).toReal) ?_
    (fun r hr ↦ ?_) hm hconv hlam_pos
  · intro r hr
    have hne_lam : ψ (r • f) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top (φ r)) (hbound r hr)
    have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate ccSignedPairing hne_lam htop
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hfy
    linarith
  · have hbot_lam : ψ (r • f) ≠ ⊥ := fun hb ↦
      htop (TauCeti.fenchelConjugate_eq_top_of_eq_bot ccSignedPairing hb ν)
    simpa using EReal.toReal_le_toReal (hbound r hr) hbot_lam (EReal.coe_ne_top (φ r))

/-- Real-valued functional version of `ccSignedPairing_le_halfLineGenInv_of_strongConvexOn` for
`ψ : C_c(X, ℝ) → ℝ`. -/
theorem ccSignedPairing_le_halfLineGenInv_real_of_strongConvexOn
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : SignedMeasure X} {f : C_c(X, ℝ)} {ψ : C_c(X, ℝ) → ℝ} {φ : ℝ → ℝ} {m : ℝ}
    (hbound : ∀ lam : ℝ, 0 < lam → ψ (lam • f) ≤ φ lam)
    (hm : 0 < m) (hconv : StrongConvexOn Set.univ m φ)
    (htop : TauCeti.fenchelConjugate ccSignedPairing (fun g ↦ (ψ g : EReal)) ν ≠ ⊤)
    (hlam_pos : 0 < gradient
      (fun y ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (φ x : EReal)) y).toReal)
      (halfLineGenInv
        (fun y ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (φ x : EReal)) y).toReal)
        (TauCeti.fenchelConjugate ccSignedPairing (fun g ↦ (ψ g : EReal)) ν).toReal)) :
    ccSignedPairing f ν ≤ halfLineGenInv
      (fun y ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (φ x : EReal)) y).toReal)
      (TauCeti.fenchelConjugate ccSignedPairing (fun g ↦ (ψ g : EReal)) ν).toReal :=
  ccSignedPairing_le_halfLineGenInv_of_strongConvexOn
    (fun lam hlam ↦ EReal.coe_le_coe_iff.2 (hbound lam hlam)) hm hconv htop hlam_pos

/-- For `φ x = |x| ^ α / α` (`α > 1`) and `β = α / (α - 1)`, the inverse-derivative composition
`(φ'⁻¹ ∘ (φ⋆)⁻¹) t` simplifies to `(β * t) ^ (1 / α)` and is strictly positive whenever `0 < t`. -/
theorem halfLineGenInv_rpow_unit_pos {α t : ℝ} (hα : 1 < α) (ht : 0 < t) :
    let β : ℝ := α / (α - 1)
    0 < (β * t) ^ (1 / α) ∧
      (halfLineGenInv (youngConjugate (fun x ↦ |x| ^ α / α)) t) ^ (1 / (α - 1)) =
        (β * t) ^ (1 / α) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1_pos : 0 < α - 1 := sub_pos.2 hα
  have hβ1 : 1 < α / (α - 1) := (one_lt_div hα1_pos).2 (sub_lt_self α zero_lt_one)
  have hβ_pos : 0 < α / (α - 1) := zero_lt_one.trans hβ1
  have hinv : halfLineGenInv (youngConjugate (fun x ↦ |x| ^ α / α)) t =
      (α / (α - 1) * t) ^ (1 / (α / (α - 1))) := by
    have hset : {s : ℝ | 0 ≤ s ∧ t ≤ youngConjugate (fun x ↦ |x| ^ α / α) s} =
        {s : ℝ | 0 ≤ s ∧ t ≤ |s / 1| ^ (α / (α - 1)) / (α / (α - 1))} := by
      ext s
      refine and_congr_right fun hs0 ↦ ?_
      have hy := youngConjugate_rpow (c := 1) (β := α) (α := α / (α - 1))
        zero_lt_one hα rfl hs0
      simp only [one_mul] at hy
      rw [hy]
    have hr := halfLineGenInv_rpow (c := 1) (α := α / (α - 1)) zero_lt_one hβ1 ht.le
    rw [halfLineGenInv_def, hset, ← halfLineGenInv_def, hr]
    simp
  refine ⟨Real.rpow_pos_of_pos (mul_pos hβ_pos ht) _, ?_⟩
  rw [hinv, ← Real.rpow_mul (mul_pos hβ_pos ht).le]
  congr 1
  field_simp

/-- Concrete non-vacuous witness for `ccSignedPairing_le_halfLineGenInv_real_of_strongConvexOn` on
`Bool`: taking `φ lam = lam ^ 2 / 2` (`m = 1`), `μ = (1/2) δ_true + (1/2) δ_false`,
`ψ g = (1/2) ∫ g² dμ = ((g true)^2 + (g false)^2) / 4`, `f(true) = 1`, `f(false) = -1`, and
`ν = (3/4) δ_true + (1/4) δ_false`, one has `ψ⋆(ν) = 5 / 8`, `(φ⋆)⁻¹(5 / 8) = √5 / 2`,
`gradient φ_star (√5 / 2) = √5 / 2 > 0`, and `ccSignedPairing f ν = 1 / 2 ≤ √5 / 2`. -/
theorem exists_theorem1_ccSignedPairing_witness :
    let φ : ℝ → ℝ := fun lam ↦ lam ^ 2 / 2
    let f : C_c(Bool, ℝ) :=
      ⟨⟨fun b ↦ if b then 1 else -1, continuous_of_discreteTopology⟩,
        HasCompactSupport.of_compactSpace _⟩
    let ψ : C_c(Bool, ℝ) → ℝ := fun g ↦ ((g true) ^ 2 + (g false) ^ 2) / 4
    let ν : SignedMeasure Bool :=
      (((3 / 4 : ℝ≥0) • Measure.dirac true + (1 / 4 : ℝ≥0) • Measure.dirac false)).toSignedMeasure
    let φ_star : ℝ → ℝ :=
      fun y ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (φ x : EReal)) y).toReal
    let c : ℝ :=
      (TauCeti.fenchelConjugate ccSignedPairing (fun g ↦ (ψ g : EReal)) ν).toReal
    StrongConvexOn Set.univ 1 φ ∧
      (∀ lam : ℝ, 0 < lam → ψ (lam • f) ≤ φ lam) ∧
      TauCeti.fenchelConjugate ccSignedPairing (fun g ↦ (ψ g : EReal)) ν ≠ ⊤ ∧
      0 < gradient φ_star (halfLineGenInv φ_star c) ∧
      ccSignedPairing f ν = 1 / 2 ∧
      halfLineGenInv φ_star c = √5 / 2 ∧
      ccSignedPairing f ν ≤ halfLineGenInv φ_star c := by
  let φ : ℝ → ℝ := fun lam ↦ lam ^ 2 / 2
  let f : C_c(Bool, ℝ) :=
    ⟨⟨fun b ↦ if b then 1 else -1, continuous_of_discreteTopology⟩,
      HasCompactSupport.of_compactSpace _⟩
  let ψ : C_c(Bool, ℝ) → ℝ := fun g ↦ ((g true) ^ 2 + (g false) ^ 2) / 4
  let νpos : Measure Bool :=
    (3 / 4 : ℝ≥0) • Measure.dirac true + (1 / 4 : ℝ≥0) • Measure.dirac false
  let ν : SignedMeasure Bool := νpos.toSignedMeasure
  have hνfin : IsFiniteMeasure νpos := by
    dsimp [νpos]
    infer_instance
  have hconv : StrongConvexOn Set.univ 1 φ := by
    rw [strongConvexOn_iff_convex]
    have hconst : (fun x : ℝ ↦ φ x - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x
      simp [φ, Real.norm_eq_abs, sq_abs]
      ring
    rw [hconst]
    exact convexOn_const 0 convex_univ
  have hbound : ∀ lam : ℝ, 0 < lam → ψ (lam • f) ≤ φ lam := by
    intro lam _
    dsimp [ψ, φ, f]
    have h1 : lam * (-1) = -lam := by ring
    norm_num [mul_one, h1]
    linarith
  have hpair (g : C_c(Bool, ℝ)) :
      ccSignedPairing g ν = (3 / 4 : ℝ) * g true + (1 / 4 : ℝ) * g false := by
    rw [ccSignedPairing_toSignedMeasure g νpos, integral_fintype Integrable.of_finite,
      Fintype.sum_bool]
    have htrue : νpos.real {true} = 3 / 4 := by
      rw [Measure.real, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton true),
        Measure.dirac_apply' _ (measurableSet_singleton true)]
      norm_num [ENNReal.smul_def]
    have hfalse : νpos.real {false} = 1 / 4 := by
      rw [Measure.real, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton false),
        Measure.dirac_apply' _ (measurableSet_singleton false)]
      norm_num [ENNReal.smul_def]
    simp only [smul_eq_mul, htrue, hfalse]
  have hfc_eq :
      TauCeti.fenchelConjugate ccSignedPairing (fun g ↦ (ψ g : EReal)) ν =
        ((5 / 8 : ℝ) : EReal) := by
    refine le_antisymm (TauCeti.fenchelConjugate_le ccSignedPairing fun g ↦ ?_) ?_
    · rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hpair g]
      dsimp [ψ]
      nlinarith [sq_nonneg (g true - 3 / 2), sq_nonneg (g false - 1 / 2)]
    · let g₀ : C_c(Bool, ℝ) :=
        ⟨⟨fun b ↦ if b then (3 / 2 : ℝ) else (1 / 2 : ℝ), continuous_of_discreteTopology⟩,
          HasCompactSupport.of_compactSpace _⟩
      have hsub := TauCeti.sub_le_fenchelConjugate ccSignedPairing (fun g ↦ (ψ g : EReal)) g₀ ν
      have hval : ((ccSignedPairing g₀ ν : EReal) - (ψ g₀ : EReal)) = ((5 / 8 : ℝ) : EReal) := by
        rw [← EReal.coe_sub, hpair g₀]
        norm_num [ψ, g₀]
      exact hval ▸ hsub
  have htop : TauCeti.fenchelConjugate ccSignedPairing (fun g ↦ (ψ g : EReal)) ν ≠ ⊤ := by
    rw [hfc_eq]
    exact EReal.coe_ne_top _
  have hc_val : (TauCeti.fenchelConjugate ccSignedPairing (fun g ↦ (ψ g : EReal)) ν).toReal =
      5 / 8 := by
    rw [hfc_eq, EReal.toReal_coe]
  have hstar_fn :
      (fun y ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (φ x : EReal)) y).toReal) =
        fun y ↦ y ^ 2 / 2 := by
    ext y
    have hconj : TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (φ x : EReal)) y =
        ((y ^ 2 / 2 : ℝ) : EReal) := by
      refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_) ?_
      · rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, φ]
        nlinarith [sq_nonneg (x - y)]
      · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun x ↦ (φ x : EReal)) y y
        have hval : ((innerₗ ℝ y y : ℝ) : EReal) - (φ y : EReal) = ((y ^ 2 / 2 : ℝ) : EReal) := by
          rw [← EReal.coe_sub]
          simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, φ]
          ring_nf
        exact hval ▸ hsub
    rw [hconj, EReal.toReal_coe]
  have hinv_val : halfLineGenInv (fun y ↦ y ^ 2 / 2) (5 / 8) = √5 / 2 := by
    have hq := halfLineGenInv_quadratic (v := 1) (t := 5 / 8) zero_lt_one (by norm_num)
    simp only [mul_one] at hq
    have hsq5 : √(2 * (5 / 8 : ℝ)) = √5 / 2 := by
      rw [show (2 : ℝ) * (5 / 8) = 5 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    exact hq.trans hsq5
  have hgrad_pos :
      0 < gradient (fun y ↦ y ^ 2 / 2) (√5 / 2) := by
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (√5 / 2) (√5 / 2) := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * (√5 / 2)) (√5 / 2) := by
        simpa using hasDerivAt_pow 2 (√5 / 2)
      simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hsq.div_const 2
    rw [hd.hasGradientAt.gradient]
    exact div_pos (Real.sqrt_pos.2 (by norm_num)) zero_lt_two
  have hf_val : ccSignedPairing f ν = 1 / 2 := by
    rw [hpair f]
    norm_num [f]
  have hthm := ccSignedPairing_le_halfLineGenInv_real_of_strongConvexOn
    hbound zero_lt_one hconv htop (by rwa [hstar_fn, hc_val, hinv_val])
  refine ⟨hconv, hbound, htop, ?_, hf_val, ?_, hthm⟩
  · rwa [hstar_fn, hc_val, hinv_val]
  · rw [hstar_fn, hc_val, hinv_val]

end GeneralBounds

/-! ### Section III: Sub-Gaussian KL Expectation Bounds (Corollary 1) -/

section KLBounds

/-- A random variable with a sub-Gaussian moment-generating function under a probability measure
`μ` has mean zero: `∫ x, X x ∂μ = 0`. -/
theorem integral_eq_zero_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {v : ℝ≥0}
    (hsub : HasSubgaussianMGF X v μ) :
    ∫ x, X x ∂μ = 0 := by
  have hle_zero {Y : Ω → ℝ} (hY : HasSubgaussianMGF Y v μ) : ∫ x, Y x ∂μ ≤ 0 := by
    have hslope : Filter.Tendsto (fun t : ℝ ↦ (Real.exp ((v : ℝ) * t ^ 2 / 2) - 1) / t)
        (𝓝[>] 0) (𝓝 0) := by
      have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp ((v : ℝ) * t ^ 2 / 2)) 0 0 := by
        have hinner : HasDerivAt (fun t : ℝ ↦ (v : ℝ) * t ^ 2 / 2) 0 0 := by
          have h := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (v : ℝ)).div_const 2
          simpa using h
        simpa using hinner.exp
      simpa [div_eq_inv_mul, mul_comm] using hderiv.tendsto_slope_zero_right
    refine ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have hpt : ∀ x, 1 + t * Y x ≤ Real.exp (t * Y x) := fun x ↦ by
      linarith [Real.add_one_le_exp (t * Y x)]
    have hint1 : Integrable (fun x ↦ 1 + t * Y x) μ :=
      (integrable_const _).add (hY.integrable.const_mul t)
    have hint_mono := integral_mono hint1 (hY.integrable_exp_mul t) hpt
    rw [integral_add (integrable_const _) (hY.integrable.const_mul t), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hint_mono
    have hmgf := hY.mgf_le t
    rw [mgf] at hmgf
    exact (le_div_iff₀ ht).2 (by linarith)
  have h1 := hle_zero hsub
  have h2 : ∫ x, -X x ∂μ ≤ 0 := hle_zero hsub.neg
  rw [integral_neg] at h2
  linarith

/-- Automatic integrability of a `v`-sub-Gaussian random variable under any finite measure `ν`
with finite Kullback–Leibler divergence `klDiv ν μ ≠ ∞`. -/
theorem integrable_of_klDiv_ne_top_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {X : Ω → ℝ} {v : ℝ≥0}
    (hkl : klDiv ν μ ≠ ∞) (hsub : HasSubgaussianMGF X v μ) :
    Integrable X ν := by
  obtain ⟨hνμ, hllr⟩ := klDiv_ne_top_iff.1 hkl
  have hklFun : Integrable (fun x ↦ klFun (ν.rnDeriv μ x).toReal) μ :=
    (integrable_klFun_rnDeriv_iff hνμ).2 hllr
  rw [← integrable_toReal_rnDeriv_mul_iff hνμ]
  have hmeas : AEStronglyMeasurable (fun x ↦ (ν.rnDeriv μ x).toReal * X x) μ :=
    (Measure.measurable_rnDeriv ν μ).ennreal_toReal.aestronglyMeasurable.mul
      hsub.aestronglyMeasurable
  have hdom_int : Integrable
      (fun x ↦ klFun (ν.rnDeriv μ x).toReal + exp (1 * X x) + exp ((-1) * X x)) μ :=
    (hklFun.add (hsub.integrable_exp_mul 1)).add (hsub.integrable_exp_mul (-1))
  refine hdom_int.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  set r := (ν.rnDeriv μ x).toReal
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have h1 := TauCeti.mul_sub_exp_sub_one_le_klFun hr (X x)
  have h2 := TauCeti.mul_sub_exp_sub_one_le_klFun hr (-X x)
  have hkl_nonneg : 0 ≤ klFun r := klFun_nonneg hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr]
  simp only [one_mul, neg_one_mul]
  rcases le_total 0 (X x) with hx | hx
  · rw [abs_of_nonneg hx]
    have hexp2 : 0 < exp (-X x) := exp_pos _
    linarith
  · rw [abs_of_nonpos hx]
    have hexp1 : 0 < exp (X x) := exp_pos _
    linarith

private lemma integral_le_sqrt_two_mul_klDiv_aux {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → ℝ} {v : ℝ≥0} (hkl : klDiv ν μ ≠ ∞) (hY : Integrable Y ν)
    (hsub : HasSubgaussianMGF Y v μ) :
    ∫ x, Y x ∂ν ≤ √(2 * (v : ℝ) * (klDiv ν μ).toReal) := by
  obtain ⟨hνμ, _⟩ := klDiv_ne_top_iff.1 hkl
  rcases eq_or_ne v 0 with rfl | hv0
  · have hae_μ : Y =ᵐ[μ] 0 := hsub.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hae_ν : Y =ᵐ[ν] 0 := hνμ.ae_eq hae_μ
    rw [integral_congr_ae hae_ν]
    simp
  · have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv0)
    let ψ : (Ω → ℝ) → ℝ := fun g ↦ log (∫ x, exp (g x) ∂μ)
    let ψ_star : Measure Ω → ℝ := fun ρ ↦ (klDiv ρ μ).toReal
    let φ : ℝ → ℝ := fun lam ↦ lam ^ 2 * (v : ℝ) / 2
    have hdual : ∀ lam > 0, lam * (∫ x, Y x ∂ν) - ψ (fun x ↦ lam * Y x) ≤ ψ_star ν := by
      intro lam _
      have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
        (hY.const_mul lam) (hsub.integrable_exp_mul lam)
      rw [integral_const_mul] at hdv
      exact (ENNReal.ofReal_le_iff_le_toReal hkl).1 hdv
    have hbound : ∀ lam > 0, ψ (fun x ↦ lam * Y x) ≤ φ lam := by
      intro lam _
      have hcgf := hsub.cgf_le lam
      simp only [cgf, mgf] at hcgf
      dsimp only [ψ, φ]
      linarith
    have hφ : Filter.Tendsto (fun x : ℝ ↦ φ x / x) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ ↦ x * (v : ℝ) / 2) := by fun_prop
      have ht : Filter.Tendsto (fun x : ℝ ↦ x * (v : ℝ) / 2) (𝓝[>] 0) (𝓝 ((0 : ℝ) * v / 2)) :=
        hc.continuousWithinAt
      have ht0 : Filter.Tendsto (fun x : ℝ ↦ x * (v : ℝ) / 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using ht
      refine ht0.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
      simp only [φ]
      field_simp
    have hbdd : ∀ y, BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0) := fun y ↦ by
      refine ⟨y ^ 2 / (2 * (v : ℝ)), ?_⟩
      rintro _ ⟨x, _, rfl⟩
      have hsq : 0 ≤ (x * (v : ℝ) - y) ^ 2 / (2 * (v : ℝ)) := by positivity
      have hdiff : y ^ 2 / (2 * (v : ℝ)) - (x * y - φ x) =
          (x * (v : ℝ) - y) ^ 2 / (2 * (v : ℝ)) := by
        simp only [φ]
        field_simp
        ring
      linarith
    have hgen := integral_le_halfLineGenInv_youngConjugate hdual hbound hφ hbdd
    have hinv_eq : halfLineGenInv (youngConjugate φ) (ψ_star ν) =
        √(2 * (v : ℝ) * (klDiv ν μ).toReal) := by
      have hset : {s : ℝ | 0 ≤ s ∧ ψ_star ν ≤ youngConjugate φ s} =
          {s : ℝ | 0 ≤ s ∧ ψ_star ν ≤ s ^ 2 / (2 * (v : ℝ))} := by
        ext s
        refine and_congr_right fun hs0 ↦ ?_
        rw [youngConjugate_quadratic hv_pos hs0]
      rw [halfLineGenInv_def, hset, ← halfLineGenInv_def,
        halfLineGenInv_quadratic hv_pos ENNReal.toReal_nonneg]
    exact hgen.trans_eq hinv_eq

/-- Real-valued sub-Gaussian Kullback–Leibler expectation bound for probability measures `ν`:
when `klDiv ν μ ≠ ∞` and `X` is `v`-sub-Gaussian under `μ`,
`∫ x, X x ∂ν ≤ √(2 * (v : ℝ) * (klDiv ν μ).toReal)`. -/
theorem integral_le_sqrt_two_mul_klDiv {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {v : ℝ≥0} (hkl : klDiv ν μ ≠ ∞) (hX : Integrable X ν)
    (hsub : HasSubgaussianMGF X v μ) :
    ∫ x, X x ∂ν ≤ √(2 * (v : ℝ) * (klDiv ν μ).toReal) :=
  integral_le_sqrt_two_mul_klDiv_aux hkl hX hsub

/-- Extended-nonnegative-real sub-Gaussian Kullback–Leibler expectation bound for probability
measures `ν`: `ENNReal.ofReal (∫ x, X x ∂ν) ≤ (2 * (v : ℝ≥0∞) * klDiv ν μ) ^ (1 / 2 : ℝ)`. -/
theorem ofReal_integral_le_sqrt_two_mul_klDiv {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hνμ : ν ≪ μ) {X : Ω → ℝ} {v : ℝ≥0} (hX : Integrable X ν)
    (hsub : HasSubgaussianMGF X v μ) :
    ENNReal.ofReal (∫ x, X x ∂ν) ≤ (2 * (v : ℝ≥0∞) * klDiv ν μ) ^ (1 / 2 : ℝ) := by
  by_cases hkl : klDiv ν μ = ∞
  · rcases eq_or_ne v 0 with rfl | hv0
    · have hae_ν : X =ᵐ[ν] 0 := hνμ.ae_eq hsub.ae_eq_zero_of_hasSubgaussianMGF_zero
      rw [integral_congr_ae hae_ν]
      simp
    · have hmul_top : 2 * (v : ℝ≥0∞) * klDiv ν μ = ⊤ := by
        rw [hkl, ENNReal.mul_top]
        exact mul_ne_zero two_ne_zero (ENNReal.coe_ne_zero.2 hv0)
      rw [hmul_top, ENNReal.top_rpow_of_pos (by positivity)]
      exact le_top
  · have hreal := integral_le_sqrt_two_mul_klDiv hkl hX hsub
    have hnonneg : 0 ≤ 2 * (v : ℝ) * (klDiv ν μ).toReal :=
      mul_nonneg (by positivity) ENNReal.toReal_nonneg
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hnonneg (by positivity)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hkl]

/-- Sub-Gaussian Kullback–Leibler expectation bound without an explicit integrability hypothesis
on `X` under `ν`, deducing `Integrable X ν` from `klDiv ν μ ≠ ∞` and `HasSubgaussianMGF X v μ`. -/
theorem integral_le_sqrt_two_mul_klDiv_of_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {v : ℝ≥0} (hkl : klDiv ν μ ≠ ∞) (hsub : HasSubgaussianMGF X v μ) :
    ∫ x, X x ∂ν ≤ √(2 * (v : ℝ) * (klDiv ν μ).toReal) :=
  integral_le_sqrt_two_mul_klDiv hkl
    (integrable_of_klDiv_ne_top_of_hasSubgaussianMGF hkl hsub) hsub

/-- Centered difference sub-Gaussian Kullback–Leibler expectation bound: when `X - ∫ y, X y ∂μ`
is `v`-sub-Gaussian under `μ` and `klDiv ν μ ≠ ∞`, `X` is `ν`-integrable and
`∫ x, X x ∂ν - ∫ x, X x ∂μ ≤ √(2 * (v : ℝ) * (klDiv ν μ).toReal)`. -/
theorem integral_sub_integral_le_sqrt_two_mul_klDiv_of_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {v : ℝ≥0} (hkl : klDiv ν μ ≠ ∞)
    (hsub : HasSubgaussianMGF (fun x ↦ X x - ∫ y, X y ∂μ) v μ) :
    Integrable X ν ∧ ∫ x, X x ∂ν - ∫ x, X x ∂μ ≤ √(2 * (v : ℝ) * (klDiv ν μ).toReal) := by
  have hint_c : Integrable (fun x ↦ X x - ∫ y, X y ∂μ) ν :=
    integrable_of_klDiv_ne_top_of_hasSubgaussianMGF hkl hsub
  have hint : Integrable X ν := by
    have heq : X = fun x ↦ (X x - ∫ y, X y ∂μ) + ∫ y, X y ∂μ := by ext x; ring
    rw [heq]
    exact hint_c.add (integrable_const _)
  have hbd := integral_le_sqrt_two_mul_klDiv hkl hint_c hsub
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hbd
  exact ⟨hint, hbd⟩

end KLBounds

/-! ### Section V: Converse Inequalities (Theorem 2) -/

section ConverseBounds

/-- Compactly supported / signed-measure pairing converse inequality: if
`ccSignedPairing f ν ≤ halfLineGenInv (youngConjugate φ) (ψ ν)` for all signed measures `ν`, then
`TauCeti.fenchelConjugate ccSignedPairing.flip (fun ν ↦ (ψ ν : EReal)) (lam • f) ≤ (φ lam : EReal)`
for all `lam > 0`. -/
theorem fenchelConjugate_ccSignedPairing_smul_le {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ψ : SignedMeasure X → ℝ}
    (hψ : ∀ ν, 0 ≤ ψ ν) {f : C_c(X, ℝ)} {φ : ℝ → ℝ}
    (hφ : ∀ lam > 0, 0 ≤ φ lam)
    (hbdd : ∀ y, BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0))
    (hle : ∀ ν : SignedMeasure X, ccSignedPairing f ν ≤ halfLineGenInv (youngConjugate φ) (ψ ν))
    {lam : ℝ} (hlam : 0 < lam) :
    TauCeti.fenchelConjugate ccSignedPairing.flip (fun ν ↦ (ψ ν : EReal)) (lam • f) ≤
      (φ lam : EReal) := by
  refine TauCeti.fenchelConjugate_le ccSignedPairing.flip fun ν ↦ ?_
  have h1 : ccSignedPairing f ν ≤ (φ lam + ψ ν) / lam :=
    (hle ν).trans (halfLineGenInv_le_add_div hlam (add_nonneg (hφ lam hlam) (hψ ν)) hbdd)
  have h2 : lam * ccSignedPairing f ν - ψ ν ≤ φ lam := by
    have hmul := (le_div_iff₀ hlam).1 h1
    linarith
  have hflip : ((ccSignedPairing.flip ν (lam • f) : ℝ) : EReal) - (ψ ν : EReal) =
      ((lam * ccSignedPairing f ν - ψ ν : ℝ) : EReal) := by
    simp only [LinearMap.flip_apply, map_smul, smul_eq_mul, EReal.coe_sub]
  rw [hflip, EReal.coe_le_coe_iff]
  exact h2

/-- Unsigned measure converse inequality: if
`∫ x, f x ∂ν ≤ halfLineGenInv (youngConjugate φ) (ψ ν)` for all measures `ν` making `f`
integrable, then `lam * (∫ x, f x ∂ν) - ψ ν ≤ φ lam` for every `lam > 0` and every `ν` making `f`
integrable. -/
theorem measureDual_smul_le {X : Type*} [MeasurableSpace X] {ψ : Measure X → ℝ}
    (hψ : ∀ ν, 0 ≤ ψ ν) {f : X → ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ lam > 0, 0 ≤ φ lam)
    (hbdd : ∀ y, BddAbove ((fun x : ℝ ↦ x * y - φ x) '' Set.Ioi 0))
    (hle : ∀ ν : Measure X, Integrable f ν →
      ∫ x, f x ∂ν ≤ halfLineGenInv (youngConjugate φ) (ψ ν))
    {lam : ℝ} (hlam : 0 < lam) {ν : Measure X} (hν : Integrable f ν) :
    lam * (∫ x, f x ∂ν) - ψ ν ≤ φ lam := by
  have h1 : ∫ x, f x ∂ν ≤ (φ lam + ψ ν) / lam :=
    (hle ν hν).trans (halfLineGenInv_le_add_div hlam (add_nonneg (hφ lam hlam) (hψ ν)) hbdd)
  have hmul := (le_div_iff₀ hlam).1 h1
  linarith

end ConverseBounds

end Papers.arxiv_2202_03956

end
