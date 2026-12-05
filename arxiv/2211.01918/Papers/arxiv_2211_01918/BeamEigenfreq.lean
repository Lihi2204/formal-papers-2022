module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "A Dynamic
   Observer for a Class of Infinite-Dimensional Vibrating Flexible Structures",
   arXiv:2211.01918, https://arxiv.org/abs/2211.01918, DOI:
   https://doi.org/10.23919/ECC57647.2023.10178223. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01918.BeamSpectralOrthogonality
public import Papers.arxiv_2211_01918.ExponentialIndependence
public import Papers.arxiv_2211_01918.HamiltonianSystem

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Set.Card
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.Order.IntermediateValue

/-!
# Eigenfrequency Distribution, Root Counting, and Lemma 3 for the Flexible Beam

This module proves the asymptotic properties of the positive roots of the characteristic
determinant $\Delta(\omega) = 0$ (`beamCharDet p ω = 0`) for any mechanical parameter bundle
`p : BeamParams` under standard Lean axioms:

1. **Analyticity and local finiteness**: the wavenumber determinant `beamMuDet p` is real-analytic
   on $\mathbb{R}$, non-identically-zero, and therefore has finitely many roots in every compact
   interval (`finite_beamMuRoots_Icc`, `finite_beamRootSet_Icc`).
2. **Cauchy–Schwarz strip monotonicity and $O(\sqrt{\Omega})$ root bound**: on every open strip
   $(\frac{k\pi}{l}, \frac{(k+1)\pi}{l})$ beyond an explicit mechanical threshold, dividing
   `beamMuDet p` by $\alpha(\mu)\sin(\mu l)\sinh(\mu l)$ produces a function with strictly positive
   derivative (`strictMonoOn_beamStripQuot`), giving at most one root per open strip and an
   explicit $O(\sqrt{\Omega})$ upper bound (`beamRootSet_ncard_Icc_le`).
3. **Sign alternation, canonical enumeration `beamEigenfreq`, and Lemma 3**:
   consecutive nodal strips $[2m\pi/l, (2m+1)\pi/l]$ contain roots by the intermediate value
   theorem (`exists_beamRoot_gt`), so `beamRootSet p` is countably infinite and well-founded below.
   Its canonical strictly increasing enumeration `beamEigenfreq p : ℕ → ℝ` satisfies Assumption 1,
   uniform quadratic growth `c (j + 1)^2 ≤ beamEigenfreq p j`, summable inverse squares
   `∑ 1 / (beamEigenfreq p j)^2 < ∞`, `HasZeroUpperFrequencyDensity`, $L^2[0, \tau]$ exponential
   linear independence (**Lemma 3**), and admits a canonical family `beamEigenmode p` of nonzero
   $\tilde H$-orthogonal eigenfunctions.

## Main declarations

* `Papers.arxiv_2211_01918.beamRootSet`, `Papers.arxiv_2211_01918.finite_beamRootSet_Icc`,
  `Papers.arxiv_2211_01918.beamRootSet_ncard_Icc_le`: positive roots of `beamCharDet p`, local
  finiteness, and $O(\sqrt{\Omega})$ root-counting bound.
* `Papers.arxiv_2211_01918.beamEigenfreq`,
  `Papers.arxiv_2211_01918.isStrictlyIncreasingPositive_beamEigenfreq`,
  `Papers.arxiv_2211_01918.beamEigenfreq_quadratic_lower_bound`,
  `Papers.arxiv_2211_01918.summable_inv_sq_beamEigenfreq`,
  `Papers.arxiv_2211_01918.hasZeroUpperFrequencyDensity_beamEigenfreq`: canonical strictly
  increasing beam eigenfrequencies and asymptotic growth laws.
* `linearIndependent_signedExp_beamEigenfreq`: **Lemma 3**, $L^2([0, \tau], \mathbb{C})$ linear
  independence of
  $\{e^{\pm i \omega_j t}\}_{j \in \mathbb{N}}$.
* `Papers.arxiv_2211_01918.beamEigenmode`,
  `Papers.arxiv_2211_01918.tildeHInner_beamEigenmode_eq_zero_of_ne`: canonical nonzero
  $\tilde H$-orthogonal eigenfunctions associated with `beamEigenfreq p`.

## Source correspondence

* `root.tex`, Section VI (`\label{sec_beam}`, lines 465–476):
  strictly increasing positive roots of `\eqref{chareq}`, growth condition
  $\limsup_{y \to \infty} \limsup_{\tilde y \to \infty} Q[y, y + \tilde y)/\tilde y = 0$,
  Lemma 3, and $\tilde H$-orthogonal eigenfunction sequence $W_j$.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2211_01918

/-! ### 1. Wavenumber Parameterization and Real Analyticity -/

/-- Wavenumber-rescaled characteristic function $\Phi_p(\mu)$ satisfying
`(-2 * μ^5) * beamCharDet p ω = Φ_p(beamMu p ω)` for all `ω > 0`. -/
def beamMuDet (p : BeamParams) (μ : ℝ) : ℝ :=
  let a := μ * p.l0
  let b := μ * (p.l - p.l0)
  let α := (p.kappa - (p.E * p.I / p.rho) * p.m * μ ^ 4) / (p.E * p.I)
  2 * μ ^ 3 * Real.sin (μ * p.l) * Real.sinh (μ * p.l) +
    α * (Real.sin a * Real.sin b * Real.sinh (μ * p.l) -
      Real.sinh a * Real.sinh b * Real.sin (μ * p.l))

/-- Frequency map `ω(μ) = μ² √(EI / ρ)` inverse to `beamMu p` on `(0, ∞)`. -/
def beamOmegaOfMu (p : BeamParams) (μ : ℝ) : ℝ :=
  μ ^ 2 * Real.sqrt (p.E * p.I / p.rho)

/-- Set of positive characteristic roots `{ω : ℝ | 0 < ω ∧ beamCharDet p ω = 0}`. -/
def beamRootSet (p : BeamParams) : Set ℝ :=
  {ω : ℝ | 0 < ω ∧ beamCharDet p ω = 0}

/-- Set of positive wavenumber roots `{μ : ℝ | 0 < μ ∧ beamMuDet p μ = 0}`. -/
def beamMuRootSet (p : BeamParams) : Set ℝ :=
  {μ : ℝ | 0 < μ ∧ beamMuDet p μ = 0}

lemma beamOmegaOfMu_pos (p : BeamParams) {μ : ℝ} (hμ : 0 < μ) :
    0 < beamOmegaOfMu p μ :=
  mul_pos (pow_pos hμ 2) (Real.sqrt_pos.mpr (div_pos p.EI_pos p.rho_pos))

lemma beamOmegaOfMu_strictMonoOn (p : BeamParams) :
    StrictMonoOn (beamOmegaOfMu p) (Ici 0) := by
  intro μ₁ h₁ μ₂ h₂ hlt
  have hsq : μ₁ ^ 2 < μ₂ ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg h₁, abs_of_nonneg h₂]; exact hlt)
  exact mul_lt_mul_of_pos_right hsq (Real.sqrt_pos.mpr (div_pos p.EI_pos p.rho_pos))

lemma beamMu_beamOmegaOfMu (p : BeamParams) {μ : ℝ} (hμ : 0 < μ) :
    beamMu p (beamOmegaOfMu p μ) = μ := by
  have h1 : 0 < p.E * p.I / p.rho := div_pos p.EI_pos p.rho_pos
  have h2 : 0 < p.rho / (p.E * p.I) := div_pos p.rho_pos p.EI_pos
  simp only [beamMu_apply, beamOmegaOfMu]
  rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le, mul_assoc]
  suffices Real.sqrt (Real.sqrt (p.E * p.I / p.rho)) *
      (p.rho / (p.E * p.I)) ^ ((1 : ℝ) / 4) = 1 by rw [this, mul_one]
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h1.le,
    show ((1 : ℝ) / 2) * (1 / 2) = 1 / 4 by norm_num,
    ← Real.mul_rpow (by positivity) h2.le,
    div_mul_div_cancel₀ p.rho_pos.ne', div_self p.EI_pos.ne', Real.one_rpow]

lemma beamOmegaOfMu_beamMu (p : BeamParams) {ω : ℝ} (hω : 0 < ω) :
    beamOmegaOfMu p (beamMu p ω) = ω :=
  (eq_beamMu_sq_mul_sqrt p hω).symm

lemma beamMuDet_beamMu_eq (p : BeamParams) {ω : ℝ} (hω : 0 < ω) :
    beamMuDet p (beamMu p ω) = (-2 * (beamMu p ω) ^ 5) * beamCharDet p ω := by
  rw [beamCharDet_mul_eq p hω]
  dsimp only [beamMuDet]
  have hμ4 : (beamMu p ω) ^ 4 = ω ^ 2 * (p.rho / (p.E * p.I)) := beamMu_pow_four p hω
  have hα : (p.kappa - (p.E * p.I / p.rho) * p.m * (beamMu p ω) ^ 4) / (p.E * p.I) =
      (p.kappa - ω ^ 2 * p.m) / (p.E * p.I) := by
    rw [hμ4]; congr 1
    have hEI : p.E * p.I ≠ 0 := p.EI_pos.ne'
    have hrho : p.rho ≠ 0 := p.rho_pos.ne'
    have heq : (p.E * p.I / p.rho) * p.m * (ω ^ 2 * (p.rho / (p.E * p.I))) = ω ^ 2 * p.m := by
      calc (p.E * p.I / p.rho) * p.m * (ω ^ 2 * (p.rho / (p.E * p.I)))
          = ((p.E * p.I) / (p.E * p.I)) * (p.rho / p.rho) * (ω ^ 2 * p.m) := by ring
        _ = 1 * 1 * (ω ^ 2 * p.m) := by rw [div_self hEI, div_self hrho]
        _ = ω ^ 2 * p.m := by ring
    rw [heq]
  rw [hα]

lemma beamCharDet_eq_zero_iff_beamMuDet_eq_zero (p : BeamParams) {ω : ℝ} (hω : 0 < ω) :
    beamCharDet p ω = 0 ↔ beamMuDet p (beamMu p ω) = 0 := by
  rw [beamMuDet_beamMu_eq p hω]
  have hnz : -2 * (beamMu p ω) ^ 5 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 5 (beamMu_pos p hω).ne')
  exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left hnz⟩

lemma mem_beamRootSet_iff (p : BeamParams) {ω : ℝ} :
    ω ∈ beamRootSet p ↔ 0 < ω ∧ beamMu p ω ∈ beamMuRootSet p := by
  simp only [beamRootSet, beamMuRootSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hω, h0⟩ ↦ ⟨hω, beamMu_pos p hω,
      (beamCharDet_eq_zero_iff_beamMuDet_eq_zero p hω).mp h0⟩,
    fun ⟨hω, _, h0⟩ ↦ ⟨hω, (beamCharDet_eq_zero_iff_beamMuDet_eq_zero p hω).mpr h0⟩⟩

lemma continuous_beamMuDet (p : BeamParams) : Continuous (beamMuDet p) := by
  unfold beamMuDet; fun_prop

private lemma analyticOnNhd_beamMuDet (p : BeamParams) :
    AnalyticOnNhd ℝ (beamMuDet p) univ := by
  intro x _
  unfold beamMuDet
  have hlin : ∀ c : ℝ, AnalyticAt ℝ (fun μ : ℝ ↦ μ * c) x :=
    fun c ↦ analyticAt_id.mul analyticAt_const
  have hsin : ∀ c : ℝ, AnalyticAt ℝ (fun μ : ℝ ↦ Real.sin (μ * c)) x :=
    fun c ↦ Real.analyticAt_sin.comp (hlin c)
  have hsinh : ∀ c : ℝ, AnalyticAt ℝ (fun μ : ℝ ↦ Real.sinh (μ * c)) x :=
    fun c ↦ Real.analyticAt_sinh.comp (hlin c)
  have hα : AnalyticAt ℝ
      (fun μ : ℝ ↦ (p.kappa - (p.E * p.I / p.rho) * p.m * μ ^ 4) / (p.E * p.I)) x :=
    (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.pow 4))).mul analyticAt_const
  exact ((analyticAt_const.mul (analyticAt_id.pow 3) |>.mul (hsin p.l)).mul (hsinh p.l)).add
    (hα.mul (((hsin p.l0).mul (hsin (p.l - p.l0)) |>.mul (hsinh p.l)).sub
      ((hsinh p.l0).mul (hsinh (p.l - p.l0)) |>.mul (hsin p.l))))

/-! ### 2. Quotient Derivative Lower Bound and Strip Root Bound -/

/-- Auxiliary strip quotient
`sin(μ l₀) sin(μ l₁) / sin(μ l) - sinh(μ l₀) sinh(μ l₁) / sinh(μ l) + 2 μ³ / α(μ)`
whose zeros on `(k π / l, (k + 1) π / l)` (when `α(μ) < 0`) coincide with roots of `beamMuDet p`. -/
private def beamStripQuot (p : BeamParams) (μ : ℝ) : ℝ :=
  let a := μ * p.l0
  let b := μ * (p.l - p.l0)
  let α := (p.kappa - (p.E * p.I / p.rho) * p.m * μ ^ 4) / (p.E * p.I)
  Real.sin a * Real.sin b / Real.sin (μ * p.l) -
    Real.sinh a * Real.sinh b / Real.sinh (μ * p.l) +
    2 * μ ^ 3 / α

private lemma sin_open_strip_ne_zero {l : ℝ} (hl : 0 < l) (k : ℕ) {μ : ℝ}
    (hμ : μ ∈ Ioo ((k : ℝ) * Real.pi / l) (((k : ℝ) + 1) * Real.pi / l)) :
    Real.sin (μ * l) ≠ 0 := by
  have h1 : (k : ℝ) * Real.pi < μ * l := (div_lt_iff₀ hl).mp hμ.1
  have h2 : μ * l < ((k : ℝ) + 1) * Real.pi := (lt_div_iff₀ hl).mp hμ.2
  intro h0
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
  rw [← hm] at h1 h2
  have hm1 : (k : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
  have hm2 : (m : ℝ) < (k : ℝ) + 1 := by nlinarith [Real.pi_pos]
  have hz1 : (k : ℤ) < m := by exact_mod_cast hm1
  have hz2 : m < (k : ℤ) + 1 := by exact_mod_cast hm2
  omega

private lemma hasDerivAt_trig_quot (p : BeamParams) {μ : ℝ} (hsin : Real.sin (μ * p.l) ≠ 0) :
    HasDerivAt (fun x ↦ Real.sin (x * p.l0) * Real.sin (x * (p.l - p.l0)) / Real.sin (x * p.l))
      ((p.l0 * Real.sin (μ * (p.l - p.l0)) ^ 2 +
        (p.l - p.l0) * Real.sin (μ * p.l0) ^ 2) / Real.sin (μ * p.l) ^ 2) μ := by
  let a := μ * p.l0; let b := μ * (p.l - p.l0)
  have hda : HasDerivAt (fun x ↦ Real.sin (x * p.l0)) (p.l0 * Real.cos a) μ := by
    have h1 := (Real.hasDerivAt_sin a).comp μ ((hasDerivAt_id μ).mul_const p.l0)
    exact h1.congr_deriv (by ring)
  have hdb : HasDerivAt (fun x ↦ Real.sin (x * (p.l - p.l0))) ((p.l - p.l0) * Real.cos b) μ := by
    have h1 := (Real.hasDerivAt_sin b).comp μ ((hasDerivAt_id μ).mul_const (p.l - p.l0))
    exact h1.congr_deriv (by ring)
  have hdl : HasDerivAt (fun x ↦ Real.sin (x * p.l)) (p.l * Real.cos (μ * p.l)) μ := by
    have h1 := (Real.hasDerivAt_sin (μ * p.l)).comp μ ((hasDerivAt_id μ).mul_const p.l)
    exact h1.congr_deriv (by ring)
  have hq := (hda.mul hdb).div hdl hsin
  refine hq.congr_deriv ?_
  have hab : μ * p.l = a + b := by simp only [a, b]; ring
  have hsin_ab : Real.sin (μ * p.l) = Real.sin a * Real.cos b + Real.cos a * Real.sin b := by
    rw [hab, Real.sin_add]
  have hcos_ab : Real.cos (μ * p.l) = Real.cos a * Real.cos b - Real.sin a * Real.sin b := by
    rw [hab, Real.cos_add]
  have hsq_a : Real.cos a ^ 2 + Real.sin a ^ 2 = 1 := Real.cos_sq_add_sin_sq a
  have hsq_b : Real.cos b ^ 2 + Real.sin b ^ 2 = 1 := Real.cos_sq_add_sin_sq b
  congr 1
  calc (p.l0 * Real.cos a * Real.sin b + Real.sin a * ((p.l - p.l0) * Real.cos b)) *
          Real.sin (μ * p.l) - Real.sin a * Real.sin b * (p.l * Real.cos (μ * p.l))
      = p.l0 * Real.sin b ^ 2 * (Real.cos a ^ 2 + Real.sin a ^ 2) +
          (p.l - p.l0) * Real.sin a ^ 2 * (Real.cos b ^ 2 + Real.sin b ^ 2) := by
          rw [hsin_ab, hcos_ab]; ring
    _ = p.l0 * Real.sin b ^ 2 + (p.l - p.l0) * Real.sin a ^ 2 := by
          rw [hsq_a, hsq_b]; ring

private lemma trig_quot_deriv_ge (p : BeamParams) {μ : ℝ} (hsin : Real.sin (μ * p.l) ≠ 0) :
    p.l0 * (p.l - p.l0) / p.l ≤
      (p.l0 * Real.sin (μ * (p.l - p.l0)) ^ 2 +
        (p.l - p.l0) * Real.sin (μ * p.l0) ^ 2) / Real.sin (μ * p.l) ^ 2 := by
  let a := μ * p.l0; let b := μ * (p.l - p.l0)
  have hsin_pos : 0 < Real.sin (μ * p.l) ^ 2 := sq_pos_of_ne_zero hsin
  rw [div_le_div_iff₀ p.l_pos hsin_pos]
  have hab : μ * p.l = a + b := by simp only [a, b]; ring
  have habs : |Real.sin (μ * p.l)| ≤ |Real.sin a| + |Real.sin b| := by
    rw [hab, Real.sin_add]
    calc |Real.sin a * Real.cos b + Real.cos a * Real.sin b|
        ≤ |Real.sin a * Real.cos b| + |Real.cos a * Real.sin b| := abs_add_le _ _
      _ = |Real.sin a| * |Real.cos b| + |Real.cos a| * |Real.sin b| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin a| * 1 + 1 * |Real.sin b| := by
          gcongr
          · exact Real.abs_cos_le_one b
          · exact Real.abs_cos_le_one a
      _ = |Real.sin a| + |Real.sin b| := by ring
  have hsq_le : Real.sin (μ * p.l) ^ 2 ≤ (|Real.sin a| + |Real.sin b|) ^ 2 := by
    rw [← sq_abs (Real.sin (μ * p.l))]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hcs : p.l0 * (p.l - p.l0) * (|Real.sin a| + |Real.sin b|) ^ 2 ≤
      (p.l0 * Real.sin b ^ 2 + (p.l - p.l0) * Real.sin a ^ 2) * p.l := by
    have hdiff : (p.l0 * Real.sin b ^ 2 + (p.l - p.l0) * Real.sin a ^ 2) * p.l -
        p.l0 * (p.l - p.l0) * (|Real.sin a| + |Real.sin b|) ^ 2 =
        (p.l0 * |Real.sin b| - (p.l - p.l0) * |Real.sin a|) ^ 2 := by
      have ha2 : |Real.sin a| ^ 2 = Real.sin a ^ 2 := sq_abs _
      have hb2 : |Real.sin b| ^ 2 = Real.sin b ^ 2 := sq_abs _
      calc (p.l0 * Real.sin b ^ 2 + (p.l - p.l0) * Real.sin a ^ 2) * p.l -
              p.l0 * (p.l - p.l0) * (|Real.sin a| + |Real.sin b|) ^ 2
          = (p.l0 * |Real.sin b| ^ 2 + (p.l - p.l0) * |Real.sin a| ^ 2) * p.l -
              p.l0 * (p.l - p.l0) * (|Real.sin a| + |Real.sin b|) ^ 2 := by rw [ha2, hb2]
        _ = (p.l0 * |Real.sin b| - (p.l - p.l0) * |Real.sin a|) ^ 2 := by ring
    linarith [sq_nonneg (p.l0 * |Real.sin b| - (p.l - p.l0) * |Real.sin a|)]
  exact (mul_le_mul_of_nonneg_left hsq_le (mul_pos p.l0_pos p.l_sub_l0_pos).le).trans hcs

private lemma hasDerivAt_hyp_quot (p : BeamParams) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (fun x ↦ Real.sinh (x * p.l0) * Real.sinh (x * (p.l - p.l0)) / Real.sinh (x * p.l))
      ((p.l0 * Real.sinh (μ * (p.l - p.l0)) ^ 2 +
        (p.l - p.l0) * Real.sinh (μ * p.l0) ^ 2) / Real.sinh (μ * p.l) ^ 2) μ := by
  let a := μ * p.l0; let b := μ * (p.l - p.l0)
  have hsh : Real.sinh (μ * p.l) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hμ p.l_pos)).ne'
  have hda : HasDerivAt (fun x ↦ Real.sinh (x * p.l0)) (p.l0 * Real.cosh a) μ := by
    have h1 := (Real.hasDerivAt_sinh a).comp μ ((hasDerivAt_id μ).mul_const p.l0)
    exact h1.congr_deriv (by ring)
  have hdb : HasDerivAt (fun x ↦ Real.sinh (x * (p.l - p.l0))) ((p.l - p.l0) * Real.cosh b) μ := by
    have h1 := (Real.hasDerivAt_sinh b).comp μ ((hasDerivAt_id μ).mul_const (p.l - p.l0))
    exact h1.congr_deriv (by ring)
  have hdl : HasDerivAt (fun x ↦ Real.sinh (x * p.l)) (p.l * Real.cosh (μ * p.l)) μ := by
    have h1 := (Real.hasDerivAt_sinh (μ * p.l)).comp μ ((hasDerivAt_id μ).mul_const p.l)
    exact h1.congr_deriv (by ring)
  have hq := (hda.mul hdb).div hdl hsh
  refine hq.congr_deriv ?_
  have hab : μ * p.l = a + b := by simp only [a, b]; ring
  have hsinh_ab : Real.sinh (μ * p.l) = Real.sinh a * Real.cosh b + Real.cosh a * Real.sinh b := by
    rw [hab, Real.sinh_add]
  have hcosh_ab : Real.cosh (μ * p.l) = Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b := by
    rw [hab, Real.cosh_add]
  have hsq_a : Real.cosh a ^ 2 - Real.sinh a ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq a
  have hsq_b : Real.cosh b ^ 2 - Real.sinh b ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq b
  congr 1
  calc (p.l0 * Real.cosh a * Real.sinh b + Real.sinh a * ((p.l - p.l0) * Real.cosh b)) *
          Real.sinh (μ * p.l) - Real.sinh a * Real.sinh b * (p.l * Real.cosh (μ * p.l))
      = p.l0 * Real.sinh b ^ 2 * (Real.cosh a ^ 2 - Real.sinh a ^ 2) +
          (p.l - p.l0) * Real.sinh a ^ 2 * (Real.cosh b ^ 2 - Real.sinh b ^ 2) := by
          rw [hsinh_ab, hcosh_ab]; ring
    _ = p.l0 * Real.sinh b ^ 2 + (p.l - p.l0) * Real.sinh a ^ 2 := by
          rw [hsq_a, hsq_b]; ring

private lemma hyp_quot_deriv_le (p : BeamParams) {μ : ℝ} (hμ : 0 < μ) :
    (p.l0 * Real.sinh (μ * (p.l - p.l0)) ^ 2 +
      (p.l - p.l0) * Real.sinh (μ * p.l0) ^ 2) / Real.sinh (μ * p.l) ^ 2 ≤
      p.l0 / Real.cosh (μ * p.l0) ^ 2 + (p.l - p.l0) / Real.cosh (μ * (p.l - p.l0)) ^ 2 := by
  let a := μ * p.l0; let b := μ * (p.l - p.l0)
  have hsha : 0 < Real.sinh a := Real.sinh_pos_iff.mpr (mul_pos hμ p.l0_pos)
  have hshb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr (mul_pos hμ p.l_sub_l0_pos)
  have hcha : 0 < Real.cosh a := Real.cosh_pos a
  have hchb : 0 < Real.cosh b := Real.cosh_pos b
  have hsh_ab : Real.sinh (μ * p.l) = Real.sinh a * Real.cosh b + Real.cosh a * Real.sinh b := by
    rw [show μ * p.l = a + b by simp only [a, b]; ring, Real.sinh_add]
  have hsh_l : 0 < Real.sinh (μ * p.l) := Real.sinh_pos_iff.mpr (mul_pos hμ p.l_pos)
  have hb_le : Real.sinh b / Real.sinh (μ * p.l) ≤ 1 / Real.cosh a := by
    rw [div_le_div_iff₀ hsh_l hcha, one_mul]
    rw [hsh_ab]; nlinarith [mul_pos hsha hchb]
  have ha_le : Real.sinh a / Real.sinh (μ * p.l) ≤ 1 / Real.cosh b := by
    rw [div_le_div_iff₀ hsh_l hchb, one_mul]
    rw [hsh_ab]; nlinarith [mul_pos hcha hshb]
  have hb2 : Real.sinh b ^ 2 / Real.sinh (μ * p.l) ^ 2 ≤ 1 / Real.cosh a ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hb_le 2
    simpa [div_pow] using h1
  have ha2 : Real.sinh a ^ 2 / Real.sinh (μ * p.l) ^ 2 ≤ 1 / Real.cosh b ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) ha_le 2
    simpa [div_pow] using h1
  calc (p.l0 * Real.sinh b ^ 2 + (p.l - p.l0) * Real.sinh a ^ 2) / Real.sinh (μ * p.l) ^ 2
      = p.l0 * (Real.sinh b ^ 2 / Real.sinh (μ * p.l) ^ 2) +
          (p.l - p.l0) * (Real.sinh a ^ 2 / Real.sinh (μ * p.l) ^ 2) := by ring
    _ ≤ p.l0 * (1 / Real.cosh a ^ 2) + (p.l - p.l0) * (1 / Real.cosh b ^ 2) := by
          gcongr
          · exact p.l0_pos.le
          · exact p.l_sub_l0_pos.le
    _ = p.l0 / Real.cosh a ^ 2 + (p.l - p.l0) / Real.cosh b ^ 2 := by ring

/-- Explicit threshold wavenumber `M₀(p) > 0` above which `α(μ) < 0` and the strip quotient
`beamStripQuot p` has strictly positive derivative on every open strip. -/
private def beamMuThreshold (p : BeamParams) : ℝ :=
  max 1 (max ((p.kappa * p.rho / (p.E * p.I * p.m)) + 1)
    (max (2 * Real.sqrt (2 * p.l / (p.l - p.l0)) / p.l0)
      (2 * Real.sqrt (2 * p.l / p.l0) / (p.l - p.l0))))

private lemma beamMuThreshold_ge_one (p : BeamParams) : 1 ≤ beamMuThreshold p :=
  le_max_left _ _

private lemma alpha_neg_of_ge_threshold (p : BeamParams) {μ : ℝ} (hμ : beamMuThreshold p ≤ μ) :
    (p.kappa - (p.E * p.I / p.rho) * p.m * μ ^ 4) / (p.E * p.I) < 0 := by
  have h1 : 1 ≤ μ := (beamMuThreshold_ge_one p).trans hμ
  have h2 : p.kappa * p.rho / (p.E * p.I * p.m) + 1 ≤ μ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hμ)
  have hμ2 : μ ≤ μ ^ 2 := by nlinarith
  have hμ4_ge : μ ≤ μ ^ 4 := by nlinarith [sq_nonneg μ]
  have hlt : p.kappa * p.rho / (p.E * p.I * p.m) < μ ^ 4 := by linarith
  have hEIm : 0 < p.E * p.I * p.m := mul_pos p.EI_pos p.m_pos
  have hmul : p.kappa * p.rho < μ ^ 4 * (p.E * p.I * p.m) := (div_lt_iff₀ hEIm).mp hlt
  have hnum : p.kappa - (p.E * p.I / p.rho) * p.m * μ ^ 4 < 0 := by
    have hdiv : (p.E * p.I / p.rho) * p.m * μ ^ 4 = μ ^ 4 * (p.E * p.I * p.m) / p.rho := by ring
    rw [hdiv, sub_lt_zero, lt_div_iff₀ p.rho_pos]
    exact hmul
  exact div_neg_of_neg_of_pos hnum p.EI_pos

private lemma cosh_ge_half_self {x : ℝ} (_hx : 0 ≤ x) : x / 2 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have h2 : 0 ≤ Real.exp (-x) := (Real.exp_pos (-x)).le
  linarith

private lemma strictMonoOn_beamStripQuot (p : BeamParams) (k : ℕ)
    (hk : beamMuThreshold p ≤ (k : ℝ) * Real.pi / p.l) :
    StrictMonoOn (beamStripQuot p)
      (Ioo ((k : ℝ) * Real.pi / p.l) (((k : ℝ) + 1) * Real.pi / p.l)) := by
  let a_k := (k : ℝ) * Real.pi / p.l
  let b_k := ((k : ℝ) + 1) * Real.pi / p.l
  have hderiv_pos : ∀ μ ∈ Ioo a_k b_k,
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (beamStripQuot p) d μ := by
    intro μ hμ
    have hμ_ge : beamMuThreshold p ≤ μ := hk.trans hμ.1.le
    have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one ((beamMuThreshold_ge_one p).trans hμ_ge)
    have hsin : Real.sin (μ * p.l) ≠ 0 := sin_open_strip_ne_zero p.l_pos k hμ
    have hd1 := hasDerivAt_trig_quot p hsin
    have hd2 := hasDerivAt_hyp_quot p hμ_pos
    let κ₀ := p.kappa / (p.E * p.I)
    let m₀ := p.m / p.rho
    have hκ₀_pos : 0 < κ₀ := div_pos p.kappa_pos p.EI_pos
    have hm₀_pos : 0 < m₀ := div_pos p.m_pos p.rho_pos
    have hα_eq : ∀ x : ℝ,
        (p.kappa - (p.E * p.I / p.rho) * p.m * x ^ 4) / (p.E * p.I) = κ₀ - m₀ * x ^ 4 := by
      intro x; dsimp only [κ₀, m₀]
      have hEI : p.E * p.I ≠ 0 := p.EI_pos.ne'
      have hrho : p.rho ≠ 0 := p.rho_pos.ne'
      calc (p.kappa - (p.E * p.I / p.rho) * p.m * x ^ 4) / (p.E * p.I)
          = p.kappa / (p.E * p.I) - ((p.E * p.I) / (p.E * p.I)) * (p.m * x ^ 4 / p.rho) := by ring
        _ = p.kappa / (p.E * p.I) - 1 * (p.m / p.rho * x ^ 4) := by rw [div_self hEI]; ring
        _ = p.kappa / (p.E * p.I) - p.m / p.rho * x ^ 4 := by ring
    have hα_neg : κ₀ - m₀ * μ ^ 4 < 0 := by
      rw [← hα_eq μ]; exact alpha_neg_of_ge_threshold p hμ_ge
    have hd3 : HasDerivAt
        (fun x ↦ 2 * x ^ 3 / ((p.kappa - (p.E * p.I / p.rho) * p.m * x ^ 4) / (p.E * p.I)))
        ((2 * m₀ * μ ^ 6 + 6 * κ₀ * μ ^ 2) / (κ₀ - m₀ * μ ^ 4) ^ 2) μ := by
      simp_rw [hα_eq]
      have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3) (6 * μ ^ 2) μ := by
        have h := ((hasDerivAt_pow 3 μ).const_mul 2)
        exact h.congr_deriv (by ring)
      have hden : HasDerivAt (fun x : ℝ ↦ κ₀ - m₀ * x ^ 4) (-(4 * m₀ * μ ^ 3)) μ := by
        have h := (hasDerivAt_const μ κ₀).sub ((hasDerivAt_pow 4 μ).const_mul m₀)
        exact h.congr_deriv (by ring)
      exact (hnum.div hden hα_neg.ne).congr_deriv (by ring)
    have hd_all : HasDerivAt (beamStripQuot p)
        (((p.l0 * Real.sin (μ * (p.l - p.l0)) ^ 2 +
            (p.l - p.l0) * Real.sin (μ * p.l0) ^ 2) / Real.sin (μ * p.l) ^ 2) -
          ((p.l0 * Real.sinh (μ * (p.l - p.l0)) ^ 2 +
            (p.l - p.l0) * Real.sinh (μ * p.l0) ^ 2) / Real.sinh (μ * p.l) ^ 2) +
          (2 * m₀ * μ ^ 6 + 6 * κ₀ * μ ^ 2) / (κ₀ - m₀ * μ ^ 4) ^ 2) μ := by
      unfold beamStripQuot; exact (hd1.sub hd2).add hd3
    refine ⟨_, ?_, hd_all⟩
    have htrig_ge := trig_quot_deriv_ge p hsin
    have hhyp_le := hyp_quot_deriv_le p hμ_pos
    have hch1 : 2 * Real.sqrt (2 * p.l / (p.l - p.l0)) / p.l0 ≤ μ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hμ_ge))
    have hch2 : 2 * Real.sqrt (2 * p.l / p.l0) / (p.l - p.l0) ≤ μ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hμ_ge))
    have hcosh_a : Real.sqrt (2 * p.l / (p.l - p.l0)) ≤ Real.cosh (μ * p.l0) := by
      have h1 : Real.sqrt (2 * p.l / (p.l - p.l0)) ≤ μ * p.l0 / 2 := by
        have hm := mul_le_mul_of_nonneg_right hch1 p.l0_pos.le
        rw [div_mul_cancel₀ _ p.l0_pos.ne'] at hm; linarith
      exact h1.trans (cosh_ge_half_self (mul_pos hμ_pos p.l0_pos).le)
    have hcosh_b : Real.sqrt (2 * p.l / p.l0) ≤ Real.cosh (μ * (p.l - p.l0)) := by
      have h1 : Real.sqrt (2 * p.l / p.l0) ≤ μ * (p.l - p.l0) / 2 := by
        have hm := mul_le_mul_of_nonneg_right hch2 p.l_sub_l0_pos.le
        rw [div_mul_cancel₀ _ p.l_sub_l0_pos.ne'] at hm; linarith
      exact h1.trans (cosh_ge_half_self (mul_pos hμ_pos p.l_sub_l0_pos).le)
    have hterm_a : p.l0 / Real.cosh (μ * p.l0) ^ 2 ≤ p.l0 * (p.l - p.l0) / (2 * p.l) := by
      have hpos_arg : 0 < 2 * p.l / (p.l - p.l0) := div_pos (mul_pos two_pos p.l_pos) p.l_sub_l0_pos
      have hsq : 2 * p.l / (p.l - p.l0) ≤ Real.cosh (μ * p.l0) ^ 2 := by
        rw [← Real.sq_sqrt hpos_arg.le]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hcosh_a 2
      have hdiv := div_le_div_of_nonneg_left p.l0_pos.le hpos_arg hsq
      rwa [div_div_eq_mul_div] at hdiv
    have hterm_b : (p.l - p.l0) / Real.cosh (μ * (p.l - p.l0)) ^ 2 ≤
        p.l0 * (p.l - p.l0) / (2 * p.l) := by
      have hpos_arg : 0 < 2 * p.l / p.l0 := div_pos (mul_pos two_pos p.l_pos) p.l0_pos
      have hsq : 2 * p.l / p.l0 ≤ Real.cosh (μ * (p.l - p.l0)) ^ 2 := by
        rw [← Real.sq_sqrt hpos_arg.le]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hcosh_b 2
      have hdiv := div_le_div_of_nonneg_left p.l_sub_l0_pos.le hpos_arg hsq
      rw [div_div_eq_mul_div, mul_comm (p.l - p.l0) p.l0] at hdiv
      exact hdiv
    have hhyp_le_trig : (p.l0 * Real.sinh (μ * (p.l - p.l0)) ^ 2 +
        (p.l - p.l0) * Real.sinh (μ * p.l0) ^ 2) / Real.sinh (μ * p.l) ^ 2 ≤
        p.l0 * (p.l - p.l0) / p.l := by
      calc _ ≤ p.l0 / Real.cosh (μ * p.l0) ^ 2 +
              (p.l - p.l0) / Real.cosh (μ * (p.l - p.l0)) ^ 2 := hhyp_le
        _ ≤ p.l0 * (p.l - p.l0) / (2 * p.l) + p.l0 * (p.l - p.l0) / (2 * p.l) :=
              add_le_add hterm_a hterm_b
        _ = p.l0 * (p.l - p.l0) / p.l := by ring
    have hrat_pos : 0 < (2 * m₀ * μ ^ 6 + 6 * κ₀ * μ ^ 2) / (κ₀ - m₀ * μ ^ 4) ^ 2 :=
      div_pos (by positivity) (sq_pos_of_ne_zero hα_neg.ne)
    linarith
  refine strictMonoOn_of_deriv_pos (convex_Ioo a_k b_k) ?_ fun μ hμ ↦ ?_
  · intro μ hμ
    have hμ_ge : beamMuThreshold p ≤ μ := hk.trans hμ.1.le
    have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one ((beamMuThreshold_ge_one p).trans hμ_ge)
    have hsin : Real.sin (μ * p.l) ≠ 0 := sin_open_strip_ne_zero p.l_pos k hμ
    have hsh : Real.sinh (μ * p.l) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hμ_pos p.l_pos)).ne'
    have hα : (p.kappa - (p.E * p.I / p.rho) * p.m * μ ^ 4) / (p.E * p.I) ≠ 0 :=
      (alpha_neg_of_ge_threshold p hμ_ge).ne
    refine ContinuousAt.continuousWithinAt ?_
    unfold beamStripQuot
    fun_prop (disch := first | exact hsin | exact hsh | exact hα)
  · obtain ⟨d, hd_pos, hd⟩ := hderiv_pos μ (by simpa [interior_Ioo] using hμ)
    rw [hd.deriv]
    exact hd_pos

private lemma subsingleton_beamMuRoots_open_strip (p : BeamParams) (k : ℕ)
    (hk : beamMuThreshold p ≤ (k : ℝ) * Real.pi / p.l) :
    (beamMuRootSet p ∩
      Ioo ((k : ℝ) * Real.pi / p.l) (((k : ℝ) + 1) * Real.pi / p.l)).Subsingleton := by
  intro μ₁ h₁ μ₂ h₂
  have hzero : ∀ μ ∈ beamMuRootSet p ∩
      Ioo ((k : ℝ) * Real.pi / p.l) (((k : ℝ) + 1) * Real.pi / p.l),
      beamStripQuot p μ = 0 := by
    rintro μ ⟨⟨hμ_pos, hdet0⟩, hμ_mem⟩
    have hsin : Real.sin (μ * p.l) ≠ 0 := sin_open_strip_ne_zero p.l_pos k hμ_mem
    have hsh : Real.sinh (μ * p.l) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hμ_pos p.l_pos)).ne'
    let α := (p.kappa - (p.E * p.I / p.rho) * p.m * μ ^ 4) / (p.E * p.I)
    have hα : α ≠ 0 := (alpha_neg_of_ge_threshold p (hk.trans hμ_mem.1.le)).ne
    have hdiv : beamMuDet p μ / (α * Real.sin (μ * p.l) * Real.sinh (μ * p.l)) =
        beamStripQuot p μ := by
      dsimp only [beamMuDet, beamStripQuot, α]
      calc (2 * μ ^ 3 * Real.sin (μ * p.l) * Real.sinh (μ * p.l) +
              α * (Real.sin (μ * p.l0) * Real.sin (μ * (p.l - p.l0)) * Real.sinh (μ * p.l) -
                Real.sinh (μ * p.l0) * Real.sinh (μ * (p.l - p.l0)) * Real.sin (μ * p.l))) /
            (α * Real.sin (μ * p.l) * Real.sinh (μ * p.l))
          = (Real.sin (μ * p.l0) * Real.sin (μ * (p.l - p.l0)) / Real.sin (μ * p.l)) *
              ((α * Real.sin (μ * p.l) * Real.sinh (μ * p.l)) /
                (α * Real.sin (μ * p.l) * Real.sinh (μ * p.l))) -
            (Real.sinh (μ * p.l0) * Real.sinh (μ * (p.l - p.l0)) / Real.sinh (μ * p.l)) *
              ((α * Real.sin (μ * p.l) * Real.sinh (μ * p.l)) /
                (α * Real.sin (μ * p.l) * Real.sinh (μ * p.l))) +
            (2 * μ ^ 3 / α) *
              ((α * Real.sin (μ * p.l) * Real.sinh (μ * p.l)) /
                (α * Real.sin (μ * p.l) * Real.sinh (μ * p.l))) := by
            field_simp [hsin, hsh, hα]
            ring
        _ = beamStripQuot p μ := by
            rw [div_self (mul_ne_zero (mul_ne_zero hα hsin) hsh)]
            dsimp only [beamStripQuot, α]; ring
    rw [← hdiv, hdet0, zero_div]
  exact (strictMonoOn_beamStripQuot p k hk).injOn h₁.2 h₂.2 ((hzero μ₁ h₁).trans (hzero μ₂ h₂).symm)

/-! ### 3. Non-Identical Vanishing, Local Finiteness, and Infinitely Many Roots -/

private lemma exists_beamMuDet_ne_zero (p : BeamParams) :
    ∃ μ₀ : ℝ, beamMuDet p μ₀ ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_nat_ge (beamMuThreshold p * p.l / Real.pi + 1)
  have hk_ge : beamMuThreshold p ≤ (k : ℝ) * Real.pi / p.l := by
    have h1 : beamMuThreshold p * p.l / Real.pi < (k : ℝ) := by linarith
    have h2 : beamMuThreshold p * p.l < (k : ℝ) * Real.pi :=
      (div_lt_iff₀ Real.pi_pos).mp h1
    exact ((le_div_iff₀ p.l_pos).mpr h2.le)
  let x₁ := ((k : ℝ) + 1 / 4) * Real.pi / p.l
  let x₂ := ((k : ℝ) + 3 / 4) * Real.pi / p.l
  have hx₁ : x₁ ∈ Ioo ((k : ℝ) * Real.pi / p.l) (((k : ℝ) + 1) * Real.pi / p.l) := by
    dsimp only [x₁]
    exact ⟨div_lt_div_of_pos_right (by linarith [Real.pi_pos]) p.l_pos,
      div_lt_div_of_pos_right (by linarith [Real.pi_pos]) p.l_pos⟩
  have hx₂ : x₂ ∈ Ioo ((k : ℝ) * Real.pi / p.l) (((k : ℝ) + 1) * Real.pi / p.l) := by
    dsimp only [x₂]
    exact ⟨div_lt_div_of_pos_right (by linarith [Real.pi_pos]) p.l_pos,
      div_lt_div_of_pos_right (by linarith [Real.pi_pos]) p.l_pos⟩
  have hlt : x₁ < x₂ :=
    div_lt_div_of_pos_right (by linarith [Real.pi_pos]) p.l_pos
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le zero_lt_one ((beamMuThreshold_ge_one p).trans
    (hk_ge.trans hx₁.1.le))
  have hx₂_pos : 0 < x₂ := hx₁_pos.trans hlt
  by_contra hall
  push Not at hall
  have heq := subsingleton_beamMuRoots_open_strip p k hk_ge
    ⟨⟨hx₁_pos, hall x₁⟩, hx₁⟩ ⟨⟨hx₂_pos, hall x₂⟩, hx₂⟩
  exact hlt.ne heq

/-- Finiteness of wavenumber roots in any compact interval `[0, M]`, via `AnalyticOnNhd` and
Bolzano–Weierstrass. -/
lemma finite_beamMuRoots_Icc (p : BeamParams) (M : ℝ) :
    ({μ ∈ Icc 0 M | beamMuDet p μ = 0}).Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  have : Infinite {μ ∈ Icc 0 M | beamMuDet p μ = 0} := hinf.to_subtype
  let u := Infinite.natEmbedding {μ ∈ Icc 0 M | beamMuDet p μ = 0}
  have hu_mem : ∀ n : ℕ, ((u n : {μ ∈ Icc 0 M | beamMuDet p μ = 0}) : ℝ) ∈ Icc 0 M :=
    fun n ↦ (u n).2.1
  obtain ⟨z₀, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hu_mem
  have hinj : Function.Injective (fun n : ℕ ↦ ((u (φ n) : _) : ℝ)) :=
    (Subtype.val_injective.comp u.injective).comp hφ_mono.injective
  have hev_ne : ∀ᶠ n : ℕ in atTop, ((u (φ n) : _) : ℝ) ≠ z₀ := by
    by_cases hex : ∃ n₀, ((u (φ n₀) : _) : ℝ) = z₀
    · obtain ⟨n₀, hn₀⟩ := hex
      filter_upwards [eventually_gt_atTop n₀] with n hn heq
      have heq' : (fun k : ℕ ↦ ((u (φ k) : _) : ℝ)) n =
          (fun k : ℕ ↦ ((u (φ k) : _) : ℝ)) n₀ := heq.trans hn₀.symm
      exact hn.ne' (hinj heq')
    · push Not at hex
      exact Eventually.of_forall hex
  have htend_nhdsWithin : Tendsto (fun n : ℕ ↦ ((u (φ n) : _) : ℝ)) atTop (𝓝[≠] z₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hφ_lim, hev_ne⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, beamMuDet p z = (fun _ : ℝ ↦ (0 : ℝ)) z := by
    rw [Filter.Frequently]
    intro h_ev
    have h_atTop := htend_nhdsWithin.eventually h_ev
    obtain ⟨n, hn⟩ := h_atTop.exists
    exact hn (u (φ n)).2.2
  have heq_zero := AnalyticOnNhd.eq_of_frequently_eq (analyticOnNhd_beamMuDet p)
    (fun _ _ ↦ analyticAt_const) hfreq
  obtain ⟨μ₀, hμ₀⟩ := exists_beamMuDet_ne_zero p
  exact hμ₀ (congr_fun heq_zero μ₀)

/-- Every bounded interval `[0, B]` contains only finitely many positive roots of `beamCharDet p`.
-/
theorem finite_beamRootSet_Icc (p : BeamParams) (B : ℝ) :
    (beamRootSet p ∩ Icc 0 B).Finite := by
  by_cases hB : B ≤ 0
  · refine Set.finite_empty.subset fun ω ⟨⟨hω, _⟩, ⟨_, hle⟩⟩ ↦ ?_
    linarith
  · push Not at hB
    let M := beamMu p B
    refine ((finite_beamMuRoots_Icc p M).image (beamOmegaOfMu p)).subset ?_
    rintro ω ⟨⟨hω, hdet⟩, ⟨_, hωB⟩⟩
    refine ⟨beamMu p ω, ⟨⟨(beamMu_pos p hω).le, ?_⟩,
      (beamCharDet_eq_zero_iff_beamMuDet_eq_zero p hω).mp hdet⟩,
      beamOmegaOfMu_beamMu p hω⟩
    dsimp only [M]
    rw [beamMu_apply, beamMu_apply]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hωB)
      (Real.rpow_pos_of_pos (div_pos p.rho_pos p.EI_pos) _).le

/-- Every even-indexed strip `[2 m π / l, (2 m + 1) π / l]` beyond `beamMuThreshold p` contains a
positive root of `beamMuDet p`, by endpoint sign alternation and the intermediate value theorem. -/
private lemma exists_beamMuRoot_in_even_strip (p : BeamParams) (m : ℕ) (hm_pos : 1 ≤ m)
    (hm : beamMuThreshold p ≤ ((2 * m : ℕ) : ℝ) * Real.pi / p.l) :
    ∃ μ ∈ Icc (((2 * m : ℕ) : ℝ) * Real.pi / p.l)
      (((2 * m + 1 : ℕ) : ℝ) * Real.pi / p.l),
      μ ∈ beamMuRootSet p := by
  have hnodal : ∀ n : ℕ, beamMuDet p ((n : ℝ) * Real.pi / p.l) =
      -((-1 : ℝ) ^ n) *
        ((p.kappa - (p.E * p.I / p.rho) * p.m * ((n : ℝ) * Real.pi / p.l) ^ 4) / (p.E * p.I)) *
        Real.sin ((n : ℝ) * Real.pi / p.l * p.l0) ^ 2 *
        Real.sinh ((n : ℝ) * Real.pi) := by
    intro n
    let μ := (n : ℝ) * Real.pi / p.l
    have hμl : μ * p.l = (n : ℝ) * Real.pi := div_mul_cancel₀ _ p.l_pos.ne'
    have hsin_l : Real.sin (μ * p.l) = 0 := by rw [hμl, Real.sin_nat_mul_pi]
    have hsin_b : Real.sin (μ * (p.l - p.l0)) = -((-1 : ℝ) ^ n) * Real.sin (μ * p.l0) := by
      have hb : μ * (p.l - p.l0) = (n : ℝ) * Real.pi - μ * p.l0 := by
        calc μ * (p.l - p.l0) = μ * p.l - μ * p.l0 := by ring
          _ = (n : ℝ) * Real.pi - μ * p.l0 := by rw [hμl]
      rw [hb, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
      ring
    dsimp only [beamMuDet]
    change 2 * μ ^ 3 * Real.sin (μ * p.l) * Real.sinh (μ * p.l) +
      ((p.kappa - (p.E * p.I / p.rho) * p.m * μ ^ 4) / (p.E * p.I)) *
        (Real.sin (μ * p.l0) * Real.sin (μ * (p.l - p.l0)) * Real.sinh (μ * p.l) -
          Real.sinh (μ * p.l0) * Real.sinh (μ * (p.l - p.l0)) * Real.sin (μ * p.l)) = _
    rw [hsin_l, hsin_b, hμl]
    ring
  let μ_even := ((2 * m : ℕ) : ℝ) * Real.pi / p.l
  let μ_odd := ((2 * m + 1 : ℕ) : ℝ) * Real.pi / p.l
  have hle : μ_even ≤ μ_odd := by
    dsimp only [μ_even, μ_odd]
    refine div_le_div_of_nonneg_right ?_ p.l_pos.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (2 * m)) Real.pi_pos.le
  have hα_even : (p.kappa - (p.E * p.I / p.rho) * p.m * μ_even ^ 4) / (p.E * p.I) < 0 :=
    alpha_neg_of_ge_threshold p hm
  have hα_odd : (p.kappa - (p.E * p.I / p.rho) * p.m * μ_odd ^ 4) / (p.E * p.I) < 0 :=
    alpha_neg_of_ge_threshold p (hm.trans hle)
  have hfeven : 0 ≤ beamMuDet p μ_even := by
    dsimp only [μ_even]
    rw [hnodal (2 * m), Even.neg_one_pow ⟨m, by ring⟩]
    have hsh : 0 ≤ Real.sinh (((2 * m : ℕ) : ℝ) * Real.pi) :=
      (Real.sinh_pos_iff.mpr (by
        have : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
        positivity)).le
    have hpos_coeff : 0 ≤ -(1 : ℝ) *
        ((p.kappa - (p.E * p.I / p.rho) * p.m * (((2 * m : ℕ) : ℝ) * Real.pi / p.l) ^ 4) /
          (p.E * p.I)) := by
      have hneg : (p.kappa - (p.E * p.I / p.rho) * p.m *
          (((2 * m : ℕ) : ℝ) * Real.pi / p.l) ^ 4) / (p.E * p.I) < 0 := hα_even
      linarith
    exact mul_nonneg (mul_nonneg hpos_coeff (sq_nonneg _)) hsh
  have hfodd : beamMuDet p μ_odd ≤ 0 := by
    dsimp only [μ_odd]
    rw [hnodal (2 * m + 1), Odd.neg_one_pow ⟨m, rfl⟩]
    have hsh : 0 ≤ Real.sinh (((2 * m + 1 : ℕ) : ℝ) * Real.pi) :=
      (Real.sinh_pos_iff.mpr (by positivity)).le
    have hneg_coeff : -(-1 : ℝ) *
        ((p.kappa - (p.E * p.I / p.rho) * p.m * (((2 * m + 1 : ℕ) : ℝ) * Real.pi / p.l) ^ 4) /
          (p.E * p.I)) ≤ 0 := by
      have hneg : (p.kappa - (p.E * p.I / p.rho) * p.m *
          (((2 * m + 1 : ℕ) : ℝ) * Real.pi / p.l) ^ 4) / (p.E * p.I) < 0 := hα_odd
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hneg_coeff (sq_nonneg _)) hsh
  have h0_mem : (0 : ℝ) ∈ Icc (beamMuDet p μ_odd) (beamMuDet p μ_even) := ⟨hfodd, hfeven⟩
  obtain ⟨μ, hμ_mem, hμ_eq⟩ :=
    intermediate_value_Icc' hle (continuous_beamMuDet p).continuousOn h0_mem
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one
    ((beamMuThreshold_ge_one p).trans (hm.trans hμ_mem.1))
  exact ⟨μ, hμ_mem, hμ_pos, hμ_eq⟩

/-- Unboundedness of `beamRootSet p`: above every `B : ℝ` there exists a positive root `ω > B` of
`beamCharDet p`. -/
theorem exists_beamRoot_gt (p : BeamParams) (B : ℝ) :
    ∃ ω ∈ beamRootSet p, B < ω := by
  let M := max (beamMuThreshold p) (Real.sqrt (max B 0 / Real.sqrt (p.E * p.I / p.rho)) + 1)
  obtain ⟨m, hm_raw⟩ := exists_nat_ge (M * p.l / (2 * Real.pi) + 1)
  let m' := max m 1
  have hm'_ge1 : 1 ≤ m' := le_max_right m 1
  have hm'_M : M ≤ ((2 * m' : ℕ) : ℝ) * Real.pi / p.l := by
    have hm_le : (m : ℝ) ≤ (m' : ℝ) := by exact_mod_cast le_max_left m 1
    have h1 : M * p.l / (2 * Real.pi) < (m' : ℝ) := by linarith
    have h2 : M * p.l < (m' : ℝ) * (2 * Real.pi) :=
      (div_lt_iff₀ (by positivity)).mp h1
    have hcast : ((2 * m' : ℕ) : ℝ) * Real.pi = (m' : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [le_div_iff₀ p.l_pos, hcast]
    exact h2.le
  obtain ⟨μ, hμ_Icc, hμ_root⟩ := exists_beamMuRoot_in_even_strip p m' hm'_ge1
    ((le_max_left _ _).trans hm'_M)
  refine ⟨beamOmegaOfMu p μ, ?_, ?_⟩
  · rw [mem_beamRootSet_iff]
    exact ⟨beamOmegaOfMu_pos p hμ_root.1, by rwa [beamMu_beamOmegaOfMu p hμ_root.1]⟩
  · have hμ_gt : Real.sqrt (max B 0 / Real.sqrt (p.E * p.I / p.rho)) < μ := by
      have h1 : Real.sqrt (max B 0 / Real.sqrt (p.E * p.I / p.rho)) + 1 ≤ M := le_max_right _ _
      linarith [hμ_Icc.1]
    have hsq : max B 0 / Real.sqrt (p.E * p.I / p.rho) < μ ^ 2 := by
      have hnonneg : 0 ≤ max B 0 / Real.sqrt (p.E * p.I / p.rho) := by positivity
      calc max B 0 / Real.sqrt (p.E * p.I / p.rho)
          = Real.sqrt (max B 0 / Real.sqrt (p.E * p.I / p.rho)) ^ 2 := (Real.sq_sqrt hnonneg).symm
        _ < μ ^ 2 := pow_lt_pow_left₀ hμ_gt (Real.sqrt_nonneg _) two_ne_zero
    have hB_lt : max B 0 < beamOmegaOfMu p μ :=
      (div_lt_iff₀ (Real.sqrt_pos.mpr (div_pos p.EI_pos p.rho_pos))).mp hsq
    exact (le_max_left B 0).trans_lt hB_lt

/-! ### 4. $O(\sqrt{\Omega})$ Root Count and Canonical `beamEigenfreq` Sequence -/

/-- Explicit $O(N)$ upper bound on the number of wavenumber roots in `(0, (K₀ + N) π / l]`:
at most `C₀ + 2 * N` roots, where `K₀ = ⌈beamMuThreshold p * l / π⌉₊` and `C₀` is the finite root
count in `[0, K₀ π / l]`. -/
private lemma beamMuRootSet_ncard_le_strips (p : BeamParams) :
    ∃ (K₀ C₀ : ℕ), 1 ≤ K₀ ∧
      ∀ N : ℕ, (beamMuRootSet p ∩ Iic (((K₀ + N : ℕ) : ℝ) * Real.pi / p.l)).Finite ∧
        (beamMuRootSet p ∩ Iic (((K₀ + N : ℕ) : ℝ) * Real.pi / p.l)).ncard ≤ C₀ + 2 * N := by
  let K₀ : ℕ := max 1 ⌈beamMuThreshold p * p.l / Real.pi⌉₊
  have hK₀_pos : 1 ≤ K₀ := le_max_left _ _
  have hK₀_ge : beamMuThreshold p ≤ (K₀ : ℝ) * Real.pi / p.l := by
    have hceil : beamMuThreshold p * p.l / Real.pi ≤ (K₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    rw [le_div_iff₀ p.l_pos]
    exact (div_le_iff₀ Real.pi_pos).mp hceil
  let S₀ := {μ ∈ Icc 0 ((K₀ : ℝ) * Real.pi / p.l) | beamMuDet p μ = 0}
  have hS₀_fin : S₀.Finite := finite_beamMuRoots_Icc p _
  refine ⟨K₀, S₀.ncard, hK₀_pos, fun N ↦ ?_⟩
  have hfin_all : ∀ n : ℕ,
      (beamMuRootSet p ∩ Iic (((K₀ + n : ℕ) : ℝ) * Real.pi / p.l)).Finite := fun n ↦
    (finite_beamMuRoots_Icc p (((K₀ + n : ℕ) : ℝ) * Real.pi / p.l)).subset
      fun μ ⟨⟨hμ_pos, hdet⟩, hle⟩ ↦ ⟨⟨hμ_pos.le, hle⟩, hdet⟩
  refine ⟨hfin_all N, ?_⟩
  induction N with
  | zero =>
    simp only [mul_zero, add_zero]
    refine Set.ncard_le_ncard (fun μ ⟨⟨hμ_pos, hdet⟩, hle⟩ ↦ ⟨⟨hμ_pos.le, hle⟩, hdet⟩) hS₀_fin
  | succ n ih =>
    let a := ((K₀ + n : ℕ) : ℝ) * Real.pi / p.l
    let b := ((K₀ + (n + 1) : ℕ) : ℝ) * Real.pi / p.l
    have ha_ge : beamMuThreshold p ≤ a := by
      refine hK₀_ge.trans (div_le_div_of_nonneg_right ?_ p.l_pos.le)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right K₀ n) Real.pi_pos.le
    have hsub : beamMuRootSet p ∩ Iic b ⊆
        (beamMuRootSet p ∩ Iic a) ∪
          ((beamMuRootSet p ∩ Ioo a b) ∪ {b}) := by
      rintro μ ⟨hμ_r, hμ_le⟩
      rcases le_or_gt μ a with h1 | h1
      · exact Or.inl ⟨hμ_r, h1⟩
      · rcases lt_or_eq_of_le hμ_le with h2 | rfl
        · exact Or.inr (Or.inl ⟨hμ_r, h1, h2⟩)
        · exact Or.inr (Or.inr rfl)
    have hopen_sub : (beamMuRootSet p ∩ Ioo a b).Subsingleton := by
      have hb_eq : b = (((K₀ + n : ℕ) : ℝ) + 1) * Real.pi / p.l := by
        dsimp only [b]; push_cast; ring
      rw [hb_eq]
      exact subsingleton_beamMuRoots_open_strip p (K₀ + n) ha_ge
    have hopen_fin : (beamMuRootSet p ∩ Ioo a b).Finite := hopen_sub.finite
    have hopen_card : (beamMuRootSet p ∩ Ioo a b).ncard ≤ 1 := by
      have : (beamMuRootSet p ∩ Ioo a b).Subsingleton := hopen_sub
      exact Set.ncard_le_one hopen_fin |>.mpr (fun _ ha _ hb ↦ this ha hb)
    have hunion_fin : ((beamMuRootSet p ∩ Iic a) ∪
        ((beamMuRootSet p ∩ Ioo a b) ∪ {b})).Finite :=
      (hfin_all n).union (hopen_fin.union (Set.finite_singleton b))
    calc (beamMuRootSet p ∩ Iic b).ncard
        ≤ ((beamMuRootSet p ∩ Iic a) ∪ ((beamMuRootSet p ∩ Ioo a b) ∪ {b})).ncard :=
          Set.ncard_le_ncard hsub hunion_fin
      _ ≤ (beamMuRootSet p ∩ Iic a).ncard + ((beamMuRootSet p ∩ Ioo a b) ∪ {b}).ncard :=
          Set.ncard_union_le _ _
      _ ≤ (beamMuRootSet p ∩ Iic a).ncard +
            ((beamMuRootSet p ∩ Ioo a b).ncard + ({b} : Set ℝ).ncard) :=
          add_le_add_right (Set.ncard_union_le _ _) _
      _ ≤ (S₀.ncard + 2 * n) + (1 + 1) := by
          rw [Set.ncard_singleton]
          exact add_le_add ih (add_le_add_left hopen_card 1 |> fun h ↦ by linarith)
      _ = S₀.ncard + 2 * (n + 1) := by ring

/-- Explicit $O(\sqrt{\Omega})$ upper bound on the number of positive characteristic roots in
`[0, Ω]` for any `p : BeamParams`. -/
theorem beamRootSet_ncard_Icc_le (p : BeamParams) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ Ω : ℝ, 0 ≤ Ω → ((beamRootSet p ∩ Icc 0 Ω).ncard : ℝ) ≤ C₁ + C₂ * Real.sqrt Ω := by
  obtain ⟨K₀, C₀, _, hbound⟩ := beamMuRootSet_ncard_le_strips p
  let κ_mu := (p.rho / (p.E * p.I)) ^ ((1 : ℝ) / 4)
  have hκ_pos : 0 < κ_mu := Real.rpow_pos_of_pos (div_pos p.rho_pos p.EI_pos) _
  have hC₂_pos : 0 < 2 * p.l * κ_mu / Real.pi :=
    div_pos (mul_pos (mul_pos two_pos p.l_pos) hκ_pos) Real.pi_pos
  refine ⟨(C₀ : ℝ) + 2, 2 * p.l * κ_mu / Real.pi, by positivity, hC₂_pos, fun Ω hΩ ↦ ?_⟩
  let N : ℕ := ⌈beamMu p Ω * p.l / Real.pi⌉₊
  have hsub : beamRootSet p ∩ Icc 0 Ω ⊆
      beamOmegaOfMu p '' (beamMuRootSet p ∩ Iic (((K₀ + N : ℕ) : ℝ) * Real.pi / p.l)) := by
    rintro ω ⟨⟨hω, hdet⟩, ⟨_, hωΩ⟩⟩
    refine ⟨beamMu p ω, ⟨⟨beamMu_pos p hω,
      (beamCharDet_eq_zero_iff_beamMuDet_eq_zero p hω).mp hdet⟩, ?_⟩,
      beamOmegaOfMu_beamMu p hω⟩
    have hmu_le : beamMu p ω ≤ beamMu p Ω :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hωΩ) hκ_pos.le
    have hN_ge : beamMu p Ω * p.l / Real.pi ≤ (N : ℝ) := Nat.le_ceil _
    have hΩ_le : beamMu p Ω ≤ (N : ℝ) * Real.pi / p.l := by
      rw [le_div_iff₀ p.l_pos]; exact (div_le_iff₀ Real.pi_pos).mp hN_ge
    refine hmu_le.trans (hΩ_le.trans (div_le_div_of_nonneg_right ?_ p.l_pos.le))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left N K₀) Real.pi_pos.le
  obtain ⟨hfin_N, hcard_N⟩ := hbound N
  have hcard_le : (beamRootSet p ∩ Icc 0 Ω).ncard ≤ C₀ + 2 * N :=
    (Set.ncard_le_ncard hsub (hfin_N.image _)).trans
      ((Set.ncard_image_le hfin_N).trans hcard_N)
  have hN_nonneg : 0 ≤ beamMu p Ω * p.l / Real.pi := by
    have h1 : 0 ≤ beamMu p Ω := mul_nonneg (Real.sqrt_nonneg Ω) hκ_pos.le
    exact div_nonneg (mul_nonneg h1 p.l_pos.le) Real.pi_pos.le
  have hN_real : (N : ℝ) ≤ beamMu p Ω * p.l / Real.pi + 1 :=
    (Nat.ceil_lt_add_one hN_nonneg).le
  have hcast : ((beamRootSet p ∩ Icc 0 Ω).ncard : ℝ) ≤ (C₀ : ℝ) + 2 * (N : ℝ) := by
    exact_mod_cast hcard_le
  have hbeamMu_eq : beamMu p Ω = Real.sqrt Ω * κ_mu := rfl
  rw [hbeamMu_eq] at hN_real
  have hmul2 : (C₀ : ℝ) + 2 * (N : ℝ) ≤
      (C₀ : ℝ) + 2 + 2 * p.l * κ_mu / Real.pi * Real.sqrt Ω := by
    calc (C₀ : ℝ) + 2 * (N : ℝ)
        ≤ (C₀ : ℝ) + 2 * (Real.sqrt Ω * κ_mu * p.l / Real.pi + 1) := by linarith
      _ = (C₀ : ℝ) + 2 + 2 * p.l * κ_mu / Real.pi * Real.sqrt Ω := by ring
  exact hcast.trans hmul2

/-! ### 5. Well-Founded Order Isomorphism `ℕ ≃o beamRootSet p` and `beamEigenfreq` -/

lemma wellFounded_lt_beamRootSet (p : BeamParams) :
    WellFounded (fun a b : beamRootSet p ↦ a < b) := by
  rw [RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f ↦ ?_⟩
  let B := (f 0 : ℝ)
  have hmem : ∀ n : ℕ, (f n : ℝ) ∈ beamRootSet p ∩ Icc 0 B := by
    intro n
    refine ⟨(f n).2, (f n).2.1.le, ?_⟩
    induction n with
    | zero => exact le_rfl
    | succ k ih =>
      have hlt : f (k + 1) < f k := f.map_rel_iff.mpr (Nat.lt_succ_self k)
      exact (Subtype.coe_lt_coe.mpr hlt).le.trans ih
  let g : ℕ → ↑(beamRootSet p ∩ Icc 0 B) := fun n ↦ ⟨(f n : ℝ), hmem n⟩
  have hinj : Function.Injective g := by
    intro m n hmn
    apply f.injective
    have hval : (f m : ℝ) = (f n : ℝ) := congrArg (fun z : ↑(beamRootSet p ∩ Icc 0 B) ↦ (z : ℝ)) hmn
    exact Subtype.ext hval
  have : Finite ↑(beamRootSet p ∩ Icc 0 B) := (finite_beamRootSet_Icc p B).to_subtype
  exact not_infinite_iff_finite.mpr ‹_› (Infinite.of_injective g hinj)

/-- Recursive construction of the `j`-th smallest element of `beamRootSet p`: at step `n`, pick
the minimum (`WellFounded.min`) of the non-empty set `{ω ∈ beamRootSet p | ∀ k < n, ω_k < ω}`. -/
noncomputable def beamEigenfreqAux (p : BeamParams) : ℕ → beamRootSet p :=
  Nat.lt_wfRel.wf.fix fun n ih ↦
    let S : Set (beamRootSet p) := {x | ∀ k : ℕ, (hk : k < n) → ih k hk < x}
    have hne : S.Nonempty := by
      by_cases hn : n = 0
      · subst hn
        obtain ⟨ω, hω, _⟩ := exists_beamRoot_gt p 0
        exact ⟨⟨ω, hω⟩, fun k hk ↦ by omega⟩
      · have hfin : (Finset.univ : Finset (Fin n)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
        let M := (Finset.univ : Finset (Fin n)).sup' hfin fun j ↦ (ih j.1 j.2 : ℝ)
        obtain ⟨ω, hω_mem, hω_gt⟩ := exists_beamRoot_gt p M
        refine ⟨⟨ω, hω_mem⟩, fun k hk ↦ ?_⟩
        have hk_le : (ih k hk : ℝ) ≤ M :=
          Finset.le_sup' (fun j : Fin n ↦ (ih j.1 j.2 : ℝ)) (Finset.mem_univ ⟨k, hk⟩)
        exact Subtype.coe_lt_coe.mp (lt_of_le_of_lt hk_le hω_gt)
    WellFounded.min (wellFounded_lt_beamRootSet p) S hne

/-- Canonical strictly increasing enumeration `ℕ → ℝ` of all positive roots of `beamCharDet p`. -/
def beamEigenfreq (p : BeamParams) (j : ℕ) : ℝ :=
  (beamEigenfreqAux p j : ℝ)

theorem beamEigenfreq_mem_beamRootSet (p : BeamParams) (j : ℕ) :
    beamEigenfreq p j ∈ beamRootSet p :=
  (beamEigenfreqAux p j).2

theorem beamEigenfreq_pos (p : BeamParams) (j : ℕ) :
    0 < beamEigenfreq p j :=
  (beamEigenfreq_mem_beamRootSet p j).1

theorem beamCharDet_beamEigenfreq (p : BeamParams) (j : ℕ) :
    beamCharDet p (beamEigenfreq p j) = 0 :=
  (beamEigenfreq_mem_beamRootSet p j).2

private lemma beamEigenfreqAux_strictMono (p : BeamParams) :
    StrictMono (beamEigenfreqAux p) := by
  intro k n hkn
  unfold beamEigenfreqAux
  rw [WellFounded.fix_eq (x := n)]
  dsimp only
  let S : Set (beamRootSet p) :=
    {x | ∀ m : ℕ, (hm : m < n) → beamEigenfreqAux p m < x}
  exact WellFounded.min_mem (wellFounded_lt_beamRootSet p) S _ k hkn

theorem strictMono_beamEigenfreq (p : BeamParams) :
    StrictMono (beamEigenfreq p) :=
  fun _ _ hlt ↦ Subtype.coe_lt_coe.mpr (beamEigenfreqAux_strictMono p hlt)

/-- **Assumption 1** (`IsStrictlyIncreasingPositive`) holds unconditionally for `beamEigenfreq p`.
-/
theorem isStrictlyIncreasingPositive_beamEigenfreq (p : BeamParams) :
    IsStrictlyIncreasingPositive (beamEigenfreq p) :=
  ⟨beamEigenfreq_pos p, strictMono_beamEigenfreq p⟩

/-- Surjectivity onto `beamRootSet p`: every positive root `ω > 0` of `beamCharDet p ω = 0` occurs
as `beamEigenfreq p j` for a unique index `j : ℕ`. -/
theorem exists_beamEigenfreq_eq_of_beamCharDet_eq_zero (p : BeamParams) {ω : ℝ}
    (hω : 0 < ω) (hdet : beamCharDet p ω = 0) :
    ∃ j : ℕ, beamEigenfreq p j = ω := by
  let target : beamRootSet p := ⟨ω, hω, hdet⟩
  by_contra hmiss
  push Not at hmiss
  have hall_lt : ∀ j : ℕ, beamEigenfreqAux p j < target := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind n ih =>
      have hne : beamEigenfreqAux p n ≠ target := fun heq ↦
        hmiss n (congrArg Subtype.val heq)
      rcases lt_trichotomy (beamEigenfreqAux p n) target with hlt | heq | hgt
      · exact hlt
      · exact False.elim (hne heq)
      · exfalso
        let S : Set (beamRootSet p) := {x | ∀ k : ℕ, k < n → beamEigenfreqAux p k < x}
        have hS_target : target ∈ S := fun k hk ↦ ih k hk
        have hfix : beamEigenfreqAux p n =
            WellFounded.min (wellFounded_lt_beamRootSet p) S ⟨target, hS_target⟩ := by
          unfold beamEigenfreqAux
          rw [WellFounded.fix_eq (x := n)]
          rfl
        rw [hfix] at hgt
        exact WellFounded.not_lt_min (wellFounded_lt_beamRootSet p) S hS_target hgt
  have hmem : ∀ j : ℕ, beamEigenfreq p j ∈ beamRootSet p ∩ Icc 0 ω := fun j ↦
    ⟨beamEigenfreq_mem_beamRootSet p j, (beamEigenfreq_pos p j).le,
      (Subtype.coe_lt_coe.mpr (hall_lt j)).le⟩
  let g : ℕ → ↑(beamRootSet p ∩ Icc 0 ω) := fun j ↦ ⟨beamEigenfreq p j, hmem j⟩
  have hinj : Function.Injective g := by
    intro i j hij
    exact (strictMono_beamEigenfreq p).injective
      (congrArg (fun z : ↑(beamRootSet p ∩ Icc 0 ω) ↦ (z : ℝ)) hij)
  have : Finite ↑(beamRootSet p ∩ Icc 0 ω) := (finite_beamRootSet_Icc p ω).to_subtype
  exact not_infinite_iff_finite.mpr ‹_› (Infinite.of_injective g hinj)

/-- Uniform quadratic lower bound `c * (j + 1)^2 ≤ beamEigenfreq p j` (`c > 0`) derived from the
$O(\sqrt{\Omega})$ root-counting bound `beamRootSet_ncard_Icc_le`. -/
theorem beamEigenfreq_quadratic_lower_bound (p : BeamParams) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, c * ((j : ℝ) + 1) ^ 2 ≤ beamEigenfreq p j := by
  obtain ⟨C₁, C₂, _, hC₂, hcount⟩ := beamRootSet_ncard_Icc_le p
  let J₀ : ℕ := 2 * ⌈C₁⌉₊ + 1
  have hcard_ge : ∀ j : ℕ, j + 1 ≤ (beamRootSet p ∩ Icc 0 (beamEigenfreq p j)).ncard := by
    intro j
    let img := (beamEigenfreq p) '' (Finset.range (j + 1) : Set ℕ)
    have himg_sub : img ⊆ beamRootSet p ∩ Icc 0 (beamEigenfreq p j) := by
      rintro _ ⟨k, hk, rfl⟩
      simp only [Finset.coe_range, mem_Iio, Nat.lt_succ_iff] at hk
      exact ⟨beamEigenfreq_mem_beamRootSet p k, (beamEigenfreq_pos p k).le,
        (strictMono_beamEigenfreq p).monotone hk⟩
    have himg_card : img.ncard = j + 1 := by
      rw [Set.ncard_image_of_injective _ (strictMono_beamEigenfreq p).injective,
        Set.ncard_coe_finset, Finset.card_range]
    rw [← himg_card]
    exact Set.ncard_le_ncard himg_sub (finite_beamRootSet_Icc p _)
  let c_large : ℝ := 1 / (4 * C₂ ^ 2)
  let c : ℝ := min c_large (beamEigenfreq p 0 / ((J₀ : ℝ) + 1) ^ 2)
  have hc_pos : 0 < c := lt_min (by positivity)
    (div_pos (beamEigenfreq_pos p 0) (by positivity))
  refine ⟨c, hc_pos, fun j ↦ ?_⟩
  by_cases hj : j < J₀
  · have hle_J₀ : (j : ℝ) + 1 ≤ (J₀ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hj.le 1
    have hsq_le : ((j : ℝ) + 1) ^ 2 ≤ ((J₀ : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle_J₀ 2
    calc c * ((j : ℝ) + 1) ^ 2
        ≤ (beamEigenfreq p 0 / ((J₀ : ℝ) + 1) ^ 2) * ((J₀ : ℝ) + 1) ^ 2 :=
          mul_le_mul (min_le_right _ _) hsq_le (by positivity)
            (div_pos (beamEigenfreq_pos p 0) (by positivity)).le
      _ = beamEigenfreq p 0 := div_mul_cancel₀ _ (by positivity)
      _ ≤ beamEigenfreq p j := (strictMono_beamEigenfreq p).monotone (Nat.zero_le j)
  · push Not at hj
    have h1 : (j : ℝ) + 1 ≤ C₁ + C₂ * Real.sqrt (beamEigenfreq p j) := by
      have hc1 : ((j + 1 : ℕ) : ℝ) ≤
          ((beamRootSet p ∩ Icc 0 (beamEigenfreq p j)).ncard : ℝ) := by
        exact_mod_cast hcard_ge j
      have hc2 := hcount (beamEigenfreq p j) (beamEigenfreq_pos p j).le
      push_cast at hc1
      linarith
    have hC₁_le_half : C₁ ≤ ((j : ℝ) + 1) / 2 := by
      have hceil : C₁ ≤ ((⌈C₁⌉₊ : ℕ) : ℝ) := Nat.le_ceil C₁
      have hj_ge : 2 * ((⌈C₁⌉₊ : ℕ) : ℝ) + 1 ≤ (j : ℝ) := by
        have hcast : ((2 * ⌈C₁⌉₊ + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        push_cast at hcast; exact hcast
      linarith
    have hsqrt_ge : ((j : ℝ) + 1) / (2 * C₂) ≤ Real.sqrt (beamEigenfreq p j) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hsq : (((j : ℝ) + 1) / (2 * C₂)) ^ 2 ≤ beamEigenfreq p j := by
      calc (((j : ℝ) + 1) / (2 * C₂)) ^ 2
          ≤ Real.sqrt (beamEigenfreq p j) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsqrt_ge 2
        _ = beamEigenfreq p j := Real.sq_sqrt (beamEigenfreq_pos p j).le
    have hc_le : c * ((j : ℝ) + 1) ^ 2 ≤ c_large * ((j : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have hcl_eq : c_large * ((j : ℝ) + 1) ^ 2 = (((j : ℝ) + 1) / (2 * C₂)) ^ 2 := by
      dsimp only [c_large]; ring
    exact hc_le.trans (hcl_eq.trans_le hsq)

/-! ### 6. Summable Inverse Squares, Zero Upper Density, Lemma 3, and Eigenfunctions -/

/-- Summable inverse squares `∑_{j=0}^∞ 1 / (beamEigenfreq p j)^2 < ∞` holds unconditionally for
`beamEigenfreq p`. -/
theorem summable_inv_sq_beamEigenfreq (p : BeamParams) :
    Summable (fun j : ℕ ↦ 1 / (beamEigenfreq p j) ^ 2) := by
  obtain ⟨c, hc, hquad⟩ := beamEigenfreq_quadratic_lower_bound p
  exact summable_inv_sq_of_quadratic_lower_bound hc hquad

/-- Zero upper uniform frequency density
$\limsup_{y \to \infty} \limsup_{\tilde y \to \infty} Q[y, y + \tilde y) / \tilde y = 0$
holds unconditionally for `beamEigenfreq p` (Section VI, lines 466–468). -/
theorem hasZeroUpperFrequencyDensity_beamEigenfreq (p : BeamParams) :
    HasZeroUpperFrequencyDensity (beamEigenfreq p) := by
  obtain ⟨c, hc, hquad⟩ := beamEigenfreq_quadratic_lower_bound p
  exact hasZeroUpperFrequencyDensity_of_quadratic_lower_bound
    (strictMono_beamEigenfreq p) hc hquad

/-- **Lemma 3** (`\label{prop}`, Section VI, lines 470–472): for any `p : BeamParams` and any
horizon `τ > 0`, the system of complex exponentials $\{e^{\pm i \omega_j t}\}_{j \in \mathbb{N}}$
associated with $\omega_j = \mathrm{beamEigenfreq}\,p\,j$ is linearly independent in
$L^2([0, \tau], \mathbb{C})$. -/
theorem linearIndependent_signedExp_beamEigenfreq (p : BeamParams) {τ : ℝ} (hτ : 0 < τ) :
    LinearIndependent ℂ (signedExpIccLp τ (beamEigenfreq p)) :=
  linearIndependent_signedExpIccLp (beamEigenfreq_pos p)
    (strictMono_beamEigenfreq p).injective hτ

/-- Real trigonometric counterpart of Lemma 3 (used in the proof of Theorem 2, line 525): for any
`p : BeamParams` and `τ > 0`, the family $\{\cos(\omega_j t), \sin(\omega_j t)\}_{j \in \mathbb{N}}$
is linearly independent in $L^2([0, \tau], \mathbb{R})$. -/
theorem linearIndependent_cosSin_beamEigenfreq (p : BeamParams) {τ : ℝ} (hτ : 0 < τ) :
    LinearIndependent ℝ (cosSinIccLp τ (beamEigenfreq p)) :=
  linearIndependent_cosSinIccLp (beamEigenfreq_pos p)
    (strictMono_beamEigenfreq p).injective hτ

/-- Canonical smooth piecewise eigenfunction `beamEigenmode p j` for `beamEigenfreq p j`,
defined explicitly without `Classical.choice` from the elementary beam basis modes. -/
def beamEigenmode (p : BeamParams) (j : ℕ) : ℝ → ℝ :=
  let ω := beamEigenfreq p j
  let μ := beamMu p ω
  if Real.sin (μ * p.l0) = 0 ∧ Real.sin (μ * (p.l - p.l0)) = 0 then
    leftBeamBasis μ 1 0
  else
    let a := μ * p.l0
    let b := μ * (p.l - p.l0)
    let A₁ := -Real.sinh (μ * p.l) * Real.sin b
    let B₁ := Real.sin (μ * p.l) * Real.sinh b
    let A₂ := -Real.sinh (μ * p.l) * Real.sin a
    let B₂ := Real.sin (μ * p.l) * Real.sinh a
    fun x ↦ if x ≤ p.l0 then leftBeamBasis μ A₁ B₁ x else rightBeamBasis μ p.l A₂ B₂ x

/-- Every `beamEigenmode p j` is a nonzero solution of `IsBeamEigenfunction p (beamEigenfreq p j)`
with strictly positive $\tilde H$-norm squared. -/
theorem isBeamEigenfunction_beamEigenmode (p : BeamParams) (j : ℕ) :
    IsBeamEigenfunction p (beamEigenfreq p j) (beamEigenmode p j) ∧
      (∃ x ∈ Icc 0 p.l, beamEigenmode p j x ≠ 0) ∧
      0 < tildeHNormSq p (beamEigenmode p j) := by
  let ω := beamEigenfreq p j
  have hω : 0 < ω := beamEigenfreq_pos p j
  have hdet : beamCharDet p ω = 0 := beamCharDet_beamEigenfreq p j
  let μ := beamMu p ω
  have hμ_pos : 0 < μ := beamMu_pos p hω
  have hμ4 : μ ^ 4 = ω ^ 2 * (p.rho / (p.E * p.I)) := beamMu_pow_four p hω
  suffices hmain : IsBeamEigenfunction p ω (beamEigenmode p j) ∧
      ∃ x ∈ Icc 0 p.l, beamEigenmode p j x ≠ 0 by
    exact ⟨hmain.1, hmain.2, tildeHNormSq_pos_of_continuousOn p hmain.1.continuousOn hmain.2⟩
  dsimp only [beamEigenmode]
  change IsBeamEigenfunction p ω (if Real.sin (μ * p.l0) = 0 ∧ Real.sin (μ * (p.l - p.l0)) = 0
      then leftBeamBasis μ 1 0 else _) ∧ _
  split_ifs with hres
  · have hsin_l : Real.sin (μ * p.l) = 0 := by
      rw [show μ * p.l = μ * p.l0 + μ * (p.l - p.l0) by ring, Real.sin_add, hres.1, hres.2]; ring
    have hW_c : ContDiff ℝ ⊤ (leftBeamBasis μ 1 0) := contDiff_leftBeamBasis μ 1 0
    have hU : UniqueDiffOn ℝ (Icc 0 p.l) := uniqueDiffOn_Icc p.l_pos
    have heig : IsBeamEigenfunction p ω (leftBeamBasis μ 1 0) := by
      refine ⟨(hW_c.of_le le_top).contDiffOn, by simp [leftBeamBasis_apply],
        by simp [leftBeamBasis_apply, hsin_l], ?_, ?_, ?_,
        iteratedDeriv 3 (leftBeamBasis μ 1 0) p.l0,
        iteratedDeriv 3 (leftBeamBasis μ 1 0) p.l0, ?_, ?_, ?_⟩
      · rw [iteratedDerivWithin_eq_iteratedDeriv hU (hW_c.of_le le_top).contDiffAt
          ⟨le_rfl, p.l_nonneg⟩, iteratedDeriv_two_leftBeamBasis]; simp
      · rw [iteratedDerivWithin_eq_iteratedDeriv hU (hW_c.of_le le_top).contDiffAt
          ⟨p.l_nonneg, le_rfl⟩, iteratedDeriv_two_leftBeamBasis, hsin_l]; simp
      · intro x _ _
        exact ⟨(hW_c.of_le le_top).contDiffAt, by rw [iteratedDeriv_four_leftBeamBasis, hμ4]⟩
      · exact ((hW_c.continuous_iteratedDeriv 3 le_top).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      · exact ((hW_c.continuous_iteratedDeriv 3 le_top).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      · rw [leftBeamBasis_apply, hres.1]; simp
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hres.1
    have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by
      have hkp : (0 : ℝ) < (k : ℝ) := by nlinarith [mul_pos hμ_pos p.l0_pos, Real.pi_pos]
      have hk_int : (0 : ℤ) < k := by exact_mod_cast hkp
      exact_mod_cast hk_int
    let x₀ : ℝ := Real.pi / (2 * μ)
    have hx₀_mem : x₀ ∈ Icc 0 p.l := by
      refine ⟨by positivity, ?_⟩
      have hx₀_lt_l0 : x₀ < p.l0 := by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
      exact hx₀_lt_l0.le.trans p.l0_lt_l.le
    refine ⟨heig, x₀, hx₀_mem, ?_⟩
    change leftBeamBasis μ 1 0 x₀ ≠ 0
    simp only [leftBeamBasis_apply, x₀]
    rw [show μ * (Real.pi / (2 * μ)) = Real.pi / 2 by field_simp [hμ_pos.ne']]
    simp
  · let a := μ * p.l0; let b := μ * (p.l - p.l0)
    let A₁ := -Real.sinh (μ * p.l) * Real.sin b
    let B₁ := Real.sin (μ * p.l) * Real.sinh b
    let A₂ := -Real.sinh (μ * p.l) * Real.sin a
    let B₂ := Real.sin (μ * p.l) * Real.sinh a
    have hab_add : a + b = μ * p.l := by simp only [a, b]; ring
    have hcos_add_sin : Real.sin (μ * p.l) = Real.sin a * Real.cos b + Real.cos a * Real.sin b := by
      rw [← hab_add, Real.sin_add]
    have hsinh_add :
        Real.sinh (μ * p.l) = Real.sinh a * Real.cosh b + Real.cosh a * Real.sinh b := by
      rw [← hab_add, Real.sinh_add]
    have hm0 : leftBeamBasis μ A₁ B₁ p.l0 = rightBeamBasis μ p.l A₂ B₂ p.l0 := by
      simp only [leftBeamBasis_apply, rightBeamBasis_apply, A₁, B₁, A₂, B₂, a, b]; ring
    have hm1 : deriv (leftBeamBasis μ A₁ B₁) p.l0 = deriv (rightBeamBasis μ p.l A₂ B₂) p.l0 := by
      rw [deriv_leftBeamBasis, deriv_rightBeamBasis]
      simp only [A₁, B₁, A₂, B₂]
      change μ * (-Real.sinh (μ * p.l) * Real.sin b * Real.cos a +
          Real.sin (μ * p.l) * Real.sinh b * Real.cosh a) =
        -μ * (-Real.sinh (μ * p.l) * Real.sin a * Real.cos b +
          Real.sin (μ * p.l) * Real.sinh a * Real.cosh b)
      linear_combination μ * Real.sinh (μ * p.l) * hcos_add_sin -
        μ * Real.sin (μ * p.l) * hsinh_add
    have hm2 : iteratedDeriv 2 (leftBeamBasis μ A₁ B₁) p.l0 =
        iteratedDeriv 2 (rightBeamBasis μ p.l A₂ B₂) p.l0 := by
      rw [iteratedDeriv_two_leftBeamBasis, iteratedDeriv_two_rightBeamBasis]
      simp only [A₁, B₁, A₂, B₂]
      change μ ^ 2 * (-(-Real.sinh (μ * p.l) * Real.sin b) * Real.sin a +
          Real.sin (μ * p.l) * Real.sinh b * Real.sinh a) =
        μ ^ 2 * (-(-Real.sinh (μ * p.l) * Real.sin a) * Real.sin b +
          Real.sin (μ * p.l) * Real.sinh a * Real.sinh b)
      ring
    have hjump : iteratedDeriv 3 (leftBeamBasis μ A₁ B₁) p.l0 -
        iteratedDeriv 3 (rightBeamBasis μ p.l A₂ B₂) p.l0 =
        ((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) * leftBeamBasis μ A₁ B₁ p.l0 := by
      have hmul := beamCharDet_mul_eq p hω
      dsimp only at hmul
      rw [hdet, mul_zero] at hmul
      rw [iteratedDeriv_three_leftBeamBasis, iteratedDeriv_three_rightBeamBasis]
      simp only [leftBeamBasis_apply]
      change μ ^ 3 * (-A₁ * Real.cos a + B₁ * Real.cosh a) -
          μ ^ 3 * (A₂ * Real.cos b - B₂ * Real.cosh b) =
        ((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) * (A₁ * Real.sin a + B₁ * Real.sinh a)
      have hlhs : μ ^ 3 * (-A₁ * Real.cos a + B₁ * Real.cosh a) -
          μ ^ 3 * (A₂ * Real.cos b - B₂ * Real.cosh b) =
          2 * μ ^ 3 * Real.sin (μ * p.l) * Real.sinh (μ * p.l) := by
        simp only [A₁, B₁, A₂, B₂]
        linear_combination -(μ ^ 3 * Real.sinh (μ * p.l) * hcos_add_sin) -
          μ ^ 3 * Real.sin (μ * p.l) * hsinh_add
      have hrhs : A₁ * Real.sin a + B₁ * Real.sinh a =
          -(Real.sin a * Real.sin b * Real.sinh (μ * p.l) -
            Real.sinh a * Real.sinh b * Real.sin (μ * p.l)) := by
        simp only [A₁, B₁]; ring
      rw [hlhs, hrhs]
      change 2 * μ ^ 3 * Real.sin (μ * p.l) * Real.sinh (μ * p.l) =
        ((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) *
          -(Real.sin (μ * p.l0) * Real.sin (μ * (p.l - p.l0)) * Real.sinh (μ * p.l) -
            Real.sinh (μ * p.l0) * Real.sinh (μ * (p.l - p.l0)) * Real.sin (μ * p.l))
      linarith [hmul]
    have heig := piecewise_beamBasis_isBeamEigenfunction p hω A₁ B₁ A₂ B₂ hm0 hm1 hm2 hjump
    refine ⟨heig, ?_⟩
    have hsh_pos : 0 < Real.sinh (μ * p.l) := Real.sinh_pos_iff.mpr (mul_pos hμ_pos p.l_pos)
    rw [not_and_or] at hres
    rcases hres with ha_ne | hb_ne
    · by_contra hzero
      push Not at hzero
      have hR_zero : ∀ x ∈ Icc p.l0 p.l, rightBeamBasis μ p.l A₂ B₂ x = 0 := by
        intro x hx
        rcases eq_or_lt_of_le hx.1 with rfl | hgt
        · rw [← hm0]
          have hz0 := hzero p.l0 p.l0_mem_Icc
          change (if p.l0 ≤ p.l0 then leftBeamBasis μ A₁ B₁ p.l0
            else rightBeamBasis μ p.l A₂ B₂ p.l0) = 0 at hz0
          rwa [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl))] at hz0
        · have hz := hzero x ⟨p.l0_pos.le.trans hgt.le, hx.2⟩
          change (if x ≤ p.l0 then leftBeamBasis μ A₁ B₁ x
            else rightBeamBasis μ p.l A₂ B₂ x) = 0 at hz
          rwa [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr hgt h))] at hz
      have hd1R : deriv (rightBeamBasis μ p.l A₂ B₂) p.l = 0 := by
        have hdw : derivWithin (rightBeamBasis μ p.l A₂ B₂) (Icc p.l0 p.l) p.l = 0 := by
          rw [derivWithin_congr (fun y hy ↦ hR_zero y hy)
            (hR_zero p.l ⟨p.l0_lt_l.le, le_rfl⟩)]
          simp
        have hda := ((contDiff_rightBeamBasis μ p.l A₂ B₂).differentiable
          (by norm_num) p.l).hasDerivAt
        rw [(hda.hasDerivWithinAt (s := Icc p.l0 p.l)).derivWithin
          ((uniqueDiffOn_Icc p.l0_lt_l) p.l ⟨p.l0_lt_l.le, le_rfl⟩)] at hdw
        exact hdw
      have hd3R : iteratedDeriv 3 (rightBeamBasis μ p.l A₂ B₂) p.l = 0 := by
        have hcR : ContDiff ℝ ⊤ (rightBeamBasis μ p.l A₂ B₂) :=
          contDiff_rightBeamBasis μ p.l A₂ B₂
        have hd_eq : ∀ n : ℕ, ∀ x ∈ Ioo p.l0 p.l,
            iteratedDeriv n (rightBeamBasis μ p.l A₂ B₂) x = 0 := by
          intro n; induction n with
          | zero => intro x hx; simpa using hR_zero x (Ioo_subset_Icc_self hx)
          | succ n ih =>
            intro x hx
            rw [iteratedDeriv_succ,
              (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) ih).deriv_eq]; simp
        have htend : Tendsto (iteratedDeriv 3 (rightBeamBasis μ p.l A₂ B₂)) (𝓝[<] p.l) (𝓝 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [Ioo_mem_nhdsLT p.l0_lt_l] with x hx; exact (hd_eq 3 x hx).symm)
        have hcont3 : Tendsto (iteratedDeriv 3 (rightBeamBasis μ p.l A₂ B₂)) (𝓝[<] p.l)
            (𝓝 (iteratedDeriv 3 (rightBeamBasis μ p.l A₂ B₂) p.l)) :=
          (hcR.continuous_iteratedDeriv 3 le_top).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        exact tendsto_nhds_unique hcont3 htend
      rw [deriv_rightBeamBasis, sub_self, mul_zero, Real.cos_zero, Real.cosh_zero, mul_one,
        mul_one] at hd1R
      rw [iteratedDeriv_three_rightBeamBasis, sub_self, mul_zero, Real.cos_zero, Real.cosh_zero,
        mul_one, mul_one] at hd3R
      have h1 : A₂ + B₂ = 0 := (mul_eq_zero.mp hd1R).resolve_left (neg_ne_zero.mpr hμ_pos.ne')
      have h3 : A₂ - B₂ = 0 := (mul_eq_zero.mp hd3R).resolve_left (pow_ne_zero 3 hμ_pos.ne')
      have hA₂0 : A₂ = 0 := by linarith
      exact mul_ne_zero (neg_ne_zero.mpr hsh_pos.ne') ha_ne hA₂0
    · by_contra hzero
      push Not at hzero
      have hL_zero : ∀ x ∈ Icc 0 p.l0, leftBeamBasis μ A₁ B₁ x = 0 := fun x hx ↦ by
        have hz := hzero x ⟨hx.1, hx.2.trans p.l0_lt_l.le⟩
        change (if x ≤ p.l0 then leftBeamBasis μ A₁ B₁ x
          else rightBeamBasis μ p.l A₂ B₂ x) = 0 at hz
        rwa [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx.2))] at hz
      have hd1L : deriv (leftBeamBasis μ A₁ B₁) 0 = 0 := by
        have hdw : derivWithin (leftBeamBasis μ A₁ B₁) (Icc 0 p.l0) 0 = 0 := by
          rw [derivWithin_congr (fun y hy ↦ hL_zero y hy)
            (hL_zero 0 ⟨le_rfl, p.l0_pos.le⟩)]; simp
        have hda := ((contDiff_leftBeamBasis μ A₁ B₁).differentiable
          (by norm_num) 0).hasDerivAt
        rw [(hda.hasDerivWithinAt (s := Icc 0 p.l0)).derivWithin
          ((uniqueDiffOn_Icc p.l0_pos) 0 ⟨le_rfl, p.l0_pos.le⟩)] at hdw
        exact hdw
      have hd3L : iteratedDeriv 3 (leftBeamBasis μ A₁ B₁) 0 = 0 := by
        have hcL : ContDiff ℝ ⊤ (leftBeamBasis μ A₁ B₁) := contDiff_leftBeamBasis μ A₁ B₁
        have hd_eq : ∀ n : ℕ, ∀ x ∈ Ioo 0 p.l0,
            iteratedDeriv n (leftBeamBasis μ A₁ B₁) x = 0 := by
          intro n; induction n with
          | zero => intro x hx; simpa using hL_zero x (Ioo_subset_Icc_self hx)
          | succ n ih =>
            intro x hx
            rw [iteratedDeriv_succ,
              (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) ih).deriv_eq]; simp
        have htend : Tendsto (iteratedDeriv 3 (leftBeamBasis μ A₁ B₁)) (𝓝[>] 0) (𝓝 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [Ioo_mem_nhdsGT p.l0_pos] with x hx; exact (hd_eq 3 x hx).symm)
        have hcont3 : Tendsto (iteratedDeriv 3 (leftBeamBasis μ A₁ B₁)) (𝓝[>] 0)
            (𝓝 (iteratedDeriv 3 (leftBeamBasis μ A₁ B₁) 0)) :=
          (hcL.continuous_iteratedDeriv 3 le_top).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        exact tendsto_nhds_unique hcont3 htend
      rw [deriv_leftBeamBasis, mul_zero, Real.cos_zero, Real.cosh_zero, mul_one, mul_one] at hd1L
      rw [iteratedDeriv_three_leftBeamBasis, mul_zero, Real.cos_zero, Real.cosh_zero, mul_one,
        mul_one] at hd3L
      have h1 : A₁ + B₁ = 0 := (mul_eq_zero.mp hd1L).resolve_left hμ_pos.ne'
      have h3 : -A₁ + B₁ = 0 := (mul_eq_zero.mp hd3L).resolve_left (pow_ne_zero 3 hμ_pos.ne')
      have hA₁0 : A₁ = 0 := by linarith
      exact mul_ne_zero (neg_ne_zero.mpr hsh_pos.ne') hb_ne hA₁0

/-- Pairwise $\tilde H$-orthogonality of the canonical eigenfunctions `beamEigenmode p i` and
`beamEigenmode p j` for `i ≠ j` (Section VI, line 475). -/
theorem tildeHInner_beamEigenmode_eq_zero_of_ne (p : BeamParams) {i j : ℕ} (hij : i ≠ j) :
    tildeHInner p (beamEigenmode p i) (beamEigenmode p j) = 0 :=
  tildeHInner_eq_zero_of_ne p (beamEigenfreq_pos p i) (beamEigenfreq_pos p j)
    ((strictMono_beamEigenfreq p).injective.ne hij)
    (isBeamEigenfunction_beamEigenmode p i).1
    (isBeamEigenfunction_beamEigenmode p j).1

/-- Linear independence of `{beamEigenmode p j}_{j ∈ ℕ}` on `[0, l]` (Section VI, line 475): any
finite linear combination of `beamEigenmode p` that vanishes on `[0, l]` has all coefficients zero.
-/
theorem linearIndependent_beamEigenmode_on_Icc (p : BeamParams) (s : Finset ℕ) (c : ℕ → ℝ)
    (hzero : EqOn (fun x ↦ ∑ j ∈ s, c j * beamEigenmode p j x) 0 (Icc 0 p.l)) :
    ∀ j ∈ s, c j = 0 := by
  intro j hj
  have hinner : tildeHInner p (fun x ↦ ∑ i ∈ s, c i * beamEigenmode p i x)
      (beamEigenmode p j) = 0 := by
    rw [tildeHInner_def]
    have hint0 : (∫ x in (0 : ℝ)..p.l,
        p.rho * (∑ i ∈ s, c i * beamEigenmode p i x) * beamEigenmode p j x) = 0 := by
      have hcongr : (∫ x in (0 : ℝ)..p.l,
          p.rho * (∑ i ∈ s, c i * beamEigenmode p i x) * beamEigenmode p j x) =
          ∫ _x in (0 : ℝ)..p.l, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le p.l_pos.le] at hx
        have hzx : ∑ i ∈ s, c i * beamEigenmode p i x = 0 := hzero hx
        rw [hzx, mul_zero, zero_mul]
      rw [hcongr, intervalIntegral.integral_zero]
    have hl0 : ∑ i ∈ s, c i * beamEigenmode p i p.l0 = 0 := hzero p.l0_mem_Icc
    rw [hint0, hl0, mul_zero, zero_mul, add_zero]
  have hexpand : tildeHInner p (fun x ↦ ∑ i ∈ s, c i * beamEigenmode p i x)
      (beamEigenmode p j) =
      ∑ i ∈ s, c i * tildeHInner p (beamEigenmode p i) (beamEigenmode p j) := by
    rw [tildeHInner_def]
    have hcont : ∀ i : ℕ, ContinuousOn (beamEigenmode p i) (Icc 0 p.l) :=
      fun i ↦ (isBeamEigenfunction_beamEigenmode p i).1.continuousOn
    have hint_sum : (∫ x in (0 : ℝ)..p.l,
        p.rho * (∑ i ∈ s, c i * beamEigenmode p i x) * beamEigenmode p j x) =
        ∑ i ∈ s, c i * ∫ x in (0 : ℝ)..p.l,
          p.rho * beamEigenmode p i x * beamEigenmode p j x := by
      have hcongr : (∫ x in (0 : ℝ)..p.l,
          p.rho * (∑ i ∈ s, c i * beamEigenmode p i x) * beamEigenmode p j x) =
          ∫ x in (0 : ℝ)..p.l,
            ∑ i ∈ s, c i * (p.rho * beamEigenmode p i x * beamEigenmode p j x) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
      · intro i _
        exact ((continuousOn_const.mul
          ((continuousOn_const.mul (hcont i)).mul (hcont j))).intervalIntegrable_of_Icc
            p.l_pos.le)
    rw [hint_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tildeHInner_def]; ring
  rw [hexpand, Finset.sum_eq_single j] at hinner
  · exact (mul_eq_zero.mp hinner).resolve_right
      (isBeamEigenfunction_beamEigenmode p j).2.2.ne'
  · intro i _ hij
    rw [tildeHInner_beamEigenmode_eq_zero_of_ne p hij, mul_zero]
  · intro hnot; exact False.elim (hnot hj)

end Papers.arxiv_2211_01918

