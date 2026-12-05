module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liudmyla Kryvonos, "Almost optimal
   polynomial approximation on convex sets in $\mathbb{C}$", arXiv:2210.09567 (v1),
   https://arxiv.org/abs/2210.09567. Original paper copyright (c) 2022 Liudmyla Kryvonos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import PaperLib.Analysis.Complex.FaberSeries
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exterior Conformal Level Curves and Class $B_k$ Domains

Exterior conformal level curves, level distances, and the Dzjadyk--Andrievskii--Belyi class $B_k$
of compact sets with rectifiable boundaries for `arXiv:2210.09567v1`, together with positive and
negative domain witnesses.

## Main declarations

* `Papers.«arxiv-2210.09567».exteriorLevelCurve`, `Papers.«arxiv-2210.09567».exteriorLevelDist`,
  `Papers.«arxiv-2210.09567».IsClassBk`, `Papers.«arxiv-2210.09567».not_isClassBk_zero`,
  `Papers.«arxiv-2210.09567».isClassBk_one_closedBall`,
  `Papers.«arxiv-2210.09567».not_isClassBk_singleton`.

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`):
* Section 2, lines 133--167 (`\label{definition}`): `exteriorLevelCurve`, `exteriorLevelDist`,
  `IsClassBk`, `not_isClassBk_zero`, `isClassBk_one_closedBall`, `not_isClassBk_singleton`.
-/

public section

namespace Papers.arxiv_2210_09567

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped Pointwise Real

/-- Exterior conformal level curve $\mathcal{L}_u := \Psi(\{\omega : |\omega| = 1 + u\})$. -/
noncomputable def exteriorLevelCurve (Ψ : ℂ → ℂ) (u : ℝ) : Set ℂ := Ψ '' sphere (0 : ℂ) (1 + u)

/-- Definitional formula for `exteriorLevelCurve`. -/
theorem exteriorLevelCurve_def (Ψ : ℂ → ℂ) (u : ℝ) :
    exteriorLevelCurve Ψ u = Ψ '' sphere (0 : ℂ) (1 + u) := by rfl

@[simp, grind =] theorem mem_exteriorLevelCurve_iff {Ψ : ℂ → ℂ} {u : ℝ} {ζ : ℂ} :
    ζ ∈ exteriorLevelCurve Ψ u ↔ ∃ ω : ℂ, ‖ω‖ = 1 + u ∧ Ψ ω = ζ := by simp [exteriorLevelCurve]

/-- Identification of `exteriorLevelCurve Ψ u` with $\{\zeta \in K^c : |\Phi(\zeta)| = 1 + u\}$ for
$u > 0$ when $\Phi$ and $\Psi$ are inverse between $K^c$ and $\{|\omega| > 1\}$. -/
theorem exteriorLevelCurve_eq_setOf_norm_eq {K : Set ℂ} {Φ Ψ : ℂ → ℂ}
    (hΨ : MapsTo Ψ {ω : ℂ | 1 < ‖ω‖} Kᶜ) (hinv : InvOn Φ Ψ {ω : ℂ | 1 < ‖ω‖} Kᶜ)
    {u : ℝ} (hu : 0 < u) : exteriorLevelCurve Ψ u = {ζ ∈ Kᶜ | ‖Φ ζ‖ = 1 + u} := by
  apply Set.ext; intro ζ; simp only [mem_exteriorLevelCurve_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨ω, hω, hEq⟩ ↦ ?_, fun ⟨hζ, hΦζ⟩ ↦ ⟨Φ ζ, hΦζ, hinv.2 hζ⟩⟩
  subst hEq; have hω1 : 1 < ‖ω‖ := by linarith
  exact ⟨hΨ hω1, by rw [hinv.1 hω1, hω]⟩

/-- Distance $\rho_u(z) := \mathrm{dist}(z, \mathcal{L}_u)$ to `exteriorLevelCurve Ψ u`. -/
noncomputable def exteriorLevelDist (Ψ : ℂ → ℂ) (u : ℝ) (z : ℂ) : ℝ :=
  infDist z (exteriorLevelCurve Ψ u)

/-- Definitional formula for `exteriorLevelDist`. -/
theorem exteriorLevelDist_def (Ψ : ℂ → ℂ) (u : ℝ) (z : ℂ) :
    exteriorLevelDist Ψ u z = infDist z (exteriorLevelCurve Ψ u) := by rfl

@[simp, grind =] theorem exteriorLevelDist_apply (Ψ : ℂ → ℂ) (u : ℝ) (z : ℂ) :
    exteriorLevelDist Ψ u z = infDist z (exteriorLevelCurve Ψ u) := by rfl

/-- Membership of a compact set $K \subseteq \mathbb{C}$ in the Dzjadyk--Andrievskii--Belyi class
$B_k$ ($k \ge 1$): compact with connected complement, rectifiable boundary
$\mathcal{H}^1(\partial K) < \infty$, Ahlfors linear measure bound, and $k$-arc level bounds. -/
def IsClassBk (k : ℕ) (K : Set ℂ) : Prop :=
  1 ≤ k ∧ IsCompact K ∧ IsConnected Kᶜ ∧ μH[1] (frontier K) < ⊤ ∧
    (∃ C₁ > (0 : ℝ), ∀ ζ ∈ frontier K, ∀ z ∈ frontier K,
      (μH[1] (frontier K ∩ ball z ‖z - ζ‖)).toReal ≤ C₁ * ‖z - ζ‖) ∧
    ∃ (Ψ : ℂ → ℂ) (γ : ℝ), IsExteriorConformalMap K Ψ γ ∧ ContinuousOn Ψ {ω : ℂ | 1 ≤ ‖ω‖} ∧
      Ψ '' sphere 0 1 = frontier K ∧ ∃ I : Fin k → Set ℂ, (⋃ j, I j) = sphere 0 1 ∧
        (∀ j, I j ⊆ sphere 0 1) ∧ ∃ c₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ C₃ > (0 : ℝ),
          ∀ n : ℕ, 1 ≤ n → ∀ (j : Fin k) (w₁ : ℂ), w₁ ∈ I j → ∀ w₂ ∈ I j,
            c₁ * infDist (Ψ w₁) (Ψ '' ((fun w : ℂ ↦ (1 + (n : ℝ)⁻¹ : ℂ) * w) '' I j)) ≤
                ‖Ψ w₁ - Ψ ((1 + (n : ℝ)⁻¹ : ℂ) * w₁)‖ ∧
              ‖Ψ w₁ - Ψ ((1 + (n : ℝ)⁻¹ : ℂ) * w₁)‖ ≤
                C₂ * infDist (Ψ w₁) (Ψ '' ((fun w : ℂ ↦ (1 + (n : ℝ)⁻¹ : ℂ) * w) '' I j)) ∧
              ‖Ψ w₂ - Ψ ((1 + (n : ℝ)⁻¹ : ℂ) * w₂)‖ ^ k ≤
                C₃ * ‖Ψ ((1 + (n : ℝ)⁻¹ : ℂ) * w₂) - Ψ w₁‖ ^ (k - 1) *
                  ‖Ψ ((1 + (n : ℝ)⁻¹ : ℂ) * w₁) - Ψ w₁‖

/-- Definitional formula for `IsClassBk`. -/
theorem isClassBk_def (k : ℕ) (K : Set ℂ) :
    IsClassBk k K = (1 ≤ k ∧ IsCompact K ∧ IsConnected Kᶜ ∧ μH[1] (frontier K) < ⊤ ∧
      (∃ C₁ > (0 : ℝ), ∀ ζ ∈ frontier K, ∀ z ∈ frontier K,
        (μH[1] (frontier K ∩ ball z ‖z - ζ‖)).toReal ≤ C₁ * ‖z - ζ‖) ∧
      ∃ (Ψ : ℂ → ℂ) (γ : ℝ), IsExteriorConformalMap K Ψ γ ∧ ContinuousOn Ψ {ω : ℂ | 1 ≤ ‖ω‖} ∧
        Ψ '' sphere 0 1 = frontier K ∧ ∃ I : Fin k → Set ℂ, (⋃ j, I j) = sphere 0 1 ∧
          (∀ j, I j ⊆ sphere 0 1) ∧ ∃ c₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ C₃ > (0 : ℝ),
            ∀ n : ℕ, 1 ≤ n → ∀ (j : Fin k) (w₁ : ℂ), w₁ ∈ I j → ∀ w₂ ∈ I j,
              c₁ * infDist (Ψ w₁) (Ψ '' ((fun w : ℂ ↦ (1 + (n : ℝ)⁻¹ : ℂ) * w) '' I j)) ≤
                  ‖Ψ w₁ - Ψ ((1 + (n : ℝ)⁻¹ : ℂ) * w₁)‖ ∧
                ‖Ψ w₁ - Ψ ((1 + (n : ℝ)⁻¹ : ℂ) * w₁)‖ ≤
                  C₂ * infDist (Ψ w₁) (Ψ '' ((fun w : ℂ ↦ (1 + (n : ℝ)⁻¹ : ℂ) * w) '' I j)) ∧
                ‖Ψ w₂ - Ψ ((1 + (n : ℝ)⁻¹ : ℂ) * w₂)‖ ^ k ≤
                  C₃ * ‖Ψ ((1 + (n : ℝ)⁻¹ : ℂ) * w₂) - Ψ w₁‖ ^ (k - 1) *
                    ‖Ψ ((1 + (n : ℝ)⁻¹ : ℂ) * w₁) - Ψ w₁‖) := by rfl

@[simp, grind =] theorem isClassBk_iff {k : ℕ} {K : Set ℂ} :
    IsClassBk k K ↔ 1 ≤ k ∧ IsCompact K ∧ IsConnected Kᶜ ∧ μH[1] (frontier K) < ⊤ ∧
      (∃ C₁ > (0 : ℝ), ∀ ζ ∈ frontier K, ∀ z ∈ frontier K,
        (μH[1] (frontier K ∩ ball z ‖z - ζ‖)).toReal ≤ C₁ * ‖z - ζ‖) ∧
      ∃ (Ψ : ℂ → ℂ) (γ : ℝ), IsExteriorConformalMap K Ψ γ ∧ ContinuousOn Ψ {ω : ℂ | 1 ≤ ‖ω‖} ∧
        Ψ '' sphere 0 1 = frontier K ∧ ∃ I : Fin k → Set ℂ, (⋃ j, I j) = sphere 0 1 ∧
          (∀ j, I j ⊆ sphere 0 1) ∧ ∃ c₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ C₃ > (0 : ℝ),
            ∀ n : ℕ, 1 ≤ n → ∀ (j : Fin k) (w₁ : ℂ), w₁ ∈ I j → ∀ w₂ ∈ I j,
              c₁ * infDist (Ψ w₁) (Ψ '' ((fun w : ℂ ↦ (1 + (n : ℝ)⁻¹ : ℂ) * w) '' I j)) ≤
                  ‖Ψ w₁ - Ψ ((1 + (n : ℝ)⁻¹ : ℂ) * w₁)‖ ∧
                ‖Ψ w₁ - Ψ ((1 + (n : ℝ)⁻¹ : ℂ) * w₁)‖ ≤
                  C₂ * infDist (Ψ w₁) (Ψ '' ((fun w : ℂ ↦ (1 + (n : ℝ)⁻¹ : ℂ) * w) '' I j)) ∧
                ‖Ψ w₂ - Ψ ((1 + (n : ℝ)⁻¹ : ℂ) * w₂)‖ ^ k ≤
                  C₃ * ‖Ψ ((1 + (n : ℝ)⁻¹ : ℂ) * w₂) - Ψ w₁‖ ^ (k - 1) *
                    ‖Ψ ((1 + (n : ℝ)⁻¹ : ℂ) * w₁) - Ψ w₁‖ := by rfl

/-- No set belongs to `IsClassBk 0`, since $k \ge 1$ is required. -/
theorem not_isClassBk_zero (K : Set ℂ) : ¬ IsClassBk 0 K :=
  fun h ↦ Nat.not_succ_le_zero 0 h.1

private lemma isConnected_norm_gt_one : IsConnected {w : ℂ | 1 < ‖w‖} := by
  let p : ℝ × ℝ → ℂ := fun x ↦ (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I)
  have himg : p '' (Ioi (1 : ℝ) ×ˢ (univ : Set ℝ)) = {w : ℂ | 1 < ‖w‖} := by
    apply Set.ext; intro w
    refine ⟨?_, fun hw ↦ ⟨(‖w‖, w.arg), ⟨hw, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩⟩
    rintro ⟨⟨ρ, θ⟩, ⟨hρ, -⟩, rfl⟩; simp only [p, Set.mem_ofPred_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (zero_lt_one.trans hρ).le, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hρ
  exact himg ▸ (isConnected_Ioi.prod isConnected_univ).image p (by fun_prop)

private lemma lipschitzWith_circleParam (c u₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) (hu₀ : ‖u₀‖ = 1) :
    LipschitzWith (⟨r, hr⟩ : NNReal)
      (fun θ : ℝ ↦ c + (r : ℂ) * u₀ * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let r_nn : NNReal := ⟨r, hr⟩; change LipschitzWith r_nn _
  refine lipschitzWith_of_nnNorm_deriv_le (by fun_prop) fun θ ↦ ?_
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
  have hd : HasDerivAt (fun t : ℝ ↦ c + (r : ℂ) * u₀ * Complex.exp ((t : ℂ) * Complex.I))
      ((r : ℂ) * u₀ * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ := by
    simpa [mul_assoc] using (h1.cexp.const_mul ((r : ℂ) * u₀)).const_add c
  rw [← NNReal.coe_le_coe, coe_nnNorm, hd.deriv]; change _ ≤ r
  simp [Complex.norm_real, abs_of_nonneg hr, hu₀, Complex.norm_exp_ofReal_mul_I]

private lemma abs_le_pi_div_two_mul_norm_exp_sub_one {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    |θ| ≤ (Real.pi / 2) * ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := by
  have hsin_ge := Real.mul_le_sin (x := |θ| / 2) (by positivity) (by linarith)
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (x := |θ| / 2) (by positivity)
    (by linarith [Real.pi_pos])
  have hnorm_sq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (|θ| / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have hdouble := Real.cos_two_mul' (|θ| / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_abs] at hdouble
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq (|θ| / 2)]
  rw [(sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq]
  have hdiv : |θ| / Real.pi ≤ Real.sin (|θ| / 2) :=
    (by ring : |θ| / Real.pi = 2 / Real.pi * (|θ| / 2)) ▸ hsin_ge
  exact ((div_le_iff₀ Real.pi_pos).mp hdiv).trans_eq (by ring)

/-- Every closed disc $\overline{B}(c, r)$ of positive radius $r > 0$ belongs to $B_1$. -/
theorem isClassBk_one_closedBall (c : ℂ) {r : ℝ} (hr : 0 < r) : IsClassBk 1 (closedBall c r) := by
  have hfr : frontier (closedBall c r) = sphere c r := frontier_closedBall' c r
  have hΨ_ext := isExteriorConformalMap_diskExteriorMap c hr
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'; let r_nn : NNReal := ⟨r, hr.le⟩
  have hKc_conn : IsConnected (closedBall c r)ᶜ := hΨ_ext.bijOn.image_eq ▸
    isConnected_norm_gt_one.image _ (continuous_diskExteriorMap c r).continuousOn
  have hfin_meas : μH[1] (frontier (closedBall c r)) < ⊤ := by
    rw [hfr]; let γ₀ : ℝ → ℂ := fun θ ↦ c + (r : ℂ) * 1 * Complex.exp ((θ : ℂ) * Complex.I)
    have hlip : LipschitzWith r_nn γ₀ := lipschitzWith_circleParam c 1 hr.le norm_one
    have hsub : sphere c r ⊆ γ₀ '' Icc (-Real.pi) Real.pi := fun w hw ↦ by
      have hw_norm : ‖(w - c) / (r : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, mem_sphere_iff_norm.mp hw,
          div_self hr.ne']
      refine ⟨((w - c) / (r : ℂ)).arg, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
      have hexp := Complex.norm_mul_exp_arg_mul_I ((w - c) / (r : ℂ))
      rw [hw_norm, Complex.ofReal_one, one_mul] at hexp
      dsimp only [γ₀]; rw [mul_one, hexp, mul_div_cancel₀ _ hrC, add_sub_cancel]
    refine (measure_mono hsub).trans_lt ((hlip.hausdorffMeasure_image_le zero_le_one _).trans_lt ?_)
    rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  refine ⟨le_rfl, isCompact_closedBall c r, hKc_conn, hfin_meas, ?_, ?_⟩
  · refine ⟨Real.pi, Real.pi_pos, fun ζ hζ z hz ↦ ?_⟩
    rw [hfr] at hζ hz ⊢; set d : ℝ := ‖z - ζ‖; let u₀ : ℂ := (z - c) / (r : ℂ)
    have hu₀ : ‖u₀‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, mem_sphere_iff_norm.mp hz,
        div_self hr.ne']
    let γ : ℝ → ℂ := fun θ ↦ c + (r : ℂ) * u₀ * Complex.exp ((θ : ℂ) * Complex.I)
    have hlip : LipschitzWith r_nn γ := lipschitzWith_circleParam c u₀ hr.le hu₀
    set δ : ℝ := (Real.pi / (2 * r)) * d; have hsub : sphere c r ∩ ball z d ⊆ γ '' Icc (-δ) δ := by
      rintro w ⟨hw_sph, hw_ball⟩
      have hzc_ne : z - c ≠ 0 := fun h0 ↦ hr.ne (by simpa [h0] using mem_sphere_iff_norm.mp hz)
      let v : ℂ := (w - c) / (z - c); have hv_norm : ‖v‖ = 1 := by
        rw [norm_div, mem_sphere_iff_norm.mp hw_sph, mem_sphere_iff_norm.mp hz, div_self hr.ne']
      have hexp : Complex.exp ((v.arg : ℂ) * Complex.I) = v := by
        simpa [hv_norm] using Complex.norm_mul_exp_arg_mul_I v
      have hv_sub : ‖v - 1‖ ≤ d / r := by
        have h1 : v - 1 = (w - z) / (z - c) := by dsimp only [v]; field_simp [hzc_ne]; ring
        rw [h1, norm_div, mem_sphere_iff_norm.mp hz]
        exact div_le_div_of_nonneg_right (mem_ball_iff_norm.mp hw_ball).le hr.le
      have hθ_le : |v.arg| ≤ δ := by
        calc |v.arg| ≤ (Real.pi / 2) * ‖Complex.exp ((v.arg : ℂ) * Complex.I) - 1‖ :=
              abs_le_pi_div_two_mul_norm_exp_sub_one
                (abs_le.mpr ⟨(Complex.neg_pi_lt_arg v).le, Complex.arg_le_pi v⟩)
          _ = (Real.pi / 2) * ‖v - 1‖ := by rw [hexp]
          _ ≤ (Real.pi / 2) * (d / r) := mul_le_mul_of_nonneg_left hv_sub (by positivity)
          _ = δ := by dsimp [δ]; ring
      refine ⟨v.arg, abs_le.mp hθ_le, ?_⟩; dsimp only [γ, u₀, v]
      rw [hexp, mul_div_cancel₀ _ hrC, mul_div_cancel₀ _ hzc_ne, add_sub_cancel]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    calc μH[1] (sphere c r ∩ ball z d) ≤ μH[1] (γ '' Icc (-δ) δ) := measure_mono hsub
      _ ≤ (r_nn : ENNReal) ^ (1 : ℝ) * μH[1] (Icc (-δ) δ) :=
          hlip.hausdorffMeasure_image_le zero_le_one _
      _ = ENNReal.ofReal r * ENNReal.ofReal (δ - -δ) := by
          rw [ENNReal.rpow_one, ← ENNReal.ofReal_coe_nnreal, hausdorffMeasure_real, Real.volume_Icc]
          rfl
      _ = ENNReal.ofReal (Real.pi * d) := by
          rw [← ENNReal.ofReal_mul hr.le]; congr 1; dsimp [δ]; field_simp [hr.ne']; ring
  · refine ⟨diskExteriorMap c r, r, hΨ_ext, (continuous_diskExteriorMap c r).continuousOn, ?_,
      fun _ ↦ sphere 0 1, iUnion_const (sphere (0 : ℂ) 1), fun _ ↦ Subset.rfl, 1, zero_lt_one, 1,
      zero_lt_one, 1, zero_lt_one, ?_⟩
    · rw [hfr]; apply Set.ext; intro z; rw [mem_image, mem_sphere_iff_norm]
      refine ⟨?_, fun hz ↦ ⟨(z - c) / (r : ℂ), ?_, ?_⟩⟩
      · rintro ⟨w, hw, rfl⟩; rw [mem_sphere_zero_iff_norm] at hw
        rw [diskExteriorMap_apply, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.le, hw, mul_one]
      · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
          hz, div_self hr.ne']
      · rw [diskExteriorMap_apply, mul_div_cancel₀ _ hrC, add_sub_cancel]
    · intro n hn _ w₁ hw₁ w₂ hw₂
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
      have hw₁_n := mem_sphere_zero_iff_norm.mp hw₁; have hw₂_n := mem_sphere_zero_iff_norm.mp hw₂
      have hdiff : ∀ w : ℂ, ‖w‖ = 1 →
          ‖diskExteriorMap c r w - diskExteriorMap c r ((1 + (n : ℝ)⁻¹ : ℂ) * w)‖ =
            r * (n : ℝ)⁻¹ := fun w hw ↦ by
        have hsub_eq : diskExteriorMap c r w - diskExteriorMap c r ((1 + (n : ℝ)⁻¹ : ℂ) * w) =
            -((r * (n : ℝ)⁻¹ : ℝ) : ℂ) * w := by simp only [diskExteriorMap_apply]; push_cast; ring
        rw [hsub_eq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          hw, mul_one]
      let S : Set ℂ := diskExteriorMap c r '' ((fun w : ℂ ↦ (1 + (n : ℝ)⁻¹ : ℂ) * w) '' sphere 0 1)
      have hmem1 : diskExteriorMap c r ((1 + (n : ℝ)⁻¹ : ℂ) * w₁) ∈ S :=
        ⟨(1 + (n : ℝ)⁻¹ : ℂ) * w₁, ⟨w₁, hw₁, rfl⟩, rfl⟩
      have hinf_eq : infDist (diskExteriorMap c r w₁) S = r * (n : ℝ)⁻¹ := by
        refine le_antisymm ((infDist_le_dist_of_mem hmem1).trans_eq ?_)
          ((le_infDist ⟨_, hmem1⟩).mpr ?_)
        · rw [dist_eq_norm, hdiff w₁ hw₁_n]
        · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩; have hw_n := mem_sphere_zero_iff_norm.mp hw
          rw [dist_eq_norm, norm_sub_rev, (by simp only [diskExteriorMap_apply]; ring :
            diskExteriorMap c r ((1 + (n : ℝ)⁻¹ : ℂ) * w) - diskExteriorMap c r w₁ =
              (r : ℂ) * ((1 + (n : ℝ)⁻¹ : ℂ) * w) - (r : ℂ) * w₁)]
          have htri := norm_sub_norm_le ((r : ℂ) * ((1 + (n : ℝ)⁻¹ : ℂ) * w)) ((r : ℂ) * w₁)
          have h1n : (1 + (n : ℝ)⁻¹ : ℂ) = ((1 + (n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
          have hn1 : ‖(r : ℂ) * ((1 + (n : ℝ)⁻¹ : ℂ) * w)‖ = r * (1 + (n : ℝ)⁻¹) := by
            rw [h1n, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
              Complex.norm_real, Real.norm_of_nonneg (by positivity), hw_n, mul_one]
          have hn2 : ‖(r : ℂ) * w₁‖ = r := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hw₁_n, mul_one]
          linarith
      have hd1 := hdiff w₁ hw₁_n; have hd2 := hdiff w₂ hw₂_n
      have hd1_rev : ‖diskExteriorMap c r ((1 + (n : ℝ)⁻¹ : ℂ) * w₁) - diskExteriorMap c r w₁‖ =
          r * (n : ℝ)⁻¹ := by rw [norm_sub_rev, hd1]
      refine ⟨by linarith, by linarith, ?_⟩
      rw [pow_one, Nat.sub_self, pow_zero, mul_one, one_mul, hd2, hd1_rev]

/-- No singleton $\{c\} \subseteq \mathbb{C}$ belongs to `IsClassBk k` for any $k$. -/
theorem not_isClassBk_singleton (k : ℕ) (c : ℂ) : ¬ IsClassBk k ({c} : Set ℂ) := by
  rintro ⟨-, -, -, -, -, Ψ, γ, hΨ, hΨ_cont, hΨ_sph, -⟩
  rw [(by rw [frontier, closure_singleton, interior_singleton, Set.sdiff_empty] :
    frontier ({c} : Set ℂ) = {c})] at hΨ_sph
  let g : ℂ → ℂ := Function.update (fun z : ℂ ↦ z * (Ψ z⁻¹ - c)) 0 (γ : ℂ)
  have hg_zero : g 0 = (γ : ℂ) := by simp [g]
  have hg_ne : ∀ {z : ℂ}, z ≠ 0 → g z = z * (Ψ z⁻¹ - c) := fun hz ↦ by simp [g, hz]
  have hinv_cc : Tendsto (fun z : ℂ ↦ z⁻¹) (𝓝[≠] 0) (cocompact ℂ) :=
    Metric.cobounded_eq_cocompact (α := ℂ) ▸ tendsto_inv₀_nhdsNE_zero
  have hg_cont0 : ContinuousAt g 0 := by
    refine continuousAt_iff_punctured_nhds.mpr ?_
    have h1 : Tendsto (fun z : ℂ ↦ (Ψ z⁻¹ / ((γ : ℂ) * z⁻¹)) * (γ : ℂ) - z * c)
        (𝓝[≠] 0) (𝓝 ((1 : ℂ) * (γ : ℂ) - (0 : ℂ) * c)) :=
      ((hΨ.tendsto_div_cocompact.comp hinv_cc).mul_const (γ : ℂ)).sub
        (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.mul continuous_const).continuousAt)
    rw [one_mul, zero_mul, sub_zero] at h1; rw [hg_zero]
    refine h1.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun z hz0 ↦ ?_))
    have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΨ.capacity_pos.ne'
    rw [hg_ne hz0]; field_simp [hz0, hγ0]
  have hg_diff_punc : DifferentiableOn ℂ g (ball (0 : ℂ) 1 \ {0}) := by
    refine DifferentiableOn.congr (f := fun z : ℂ ↦ z * (Ψ z⁻¹ - c)) ?_ fun _ hz ↦ hg_ne hz.2
    intro z ⟨hz_ball, hz0⟩
    have hinv_gt : 1 < ‖z⁻¹‖ := (norm_inv z).symm ▸
      one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hz0, mem_ball_zero_iff.mp hz_ball⟩
    have hΨ_at := hΨ.differentiableOn.differentiableAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hinv_gt)
    exact (differentiableAt_id.mul ((hΨ_at.comp z (differentiableAt_inv hz0)).sub_const c))
      |>.differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds 0 zero_lt_one)).mp
      ⟨hg_diff_punc, hg_cont0⟩
  have hg_cont_cl : ContinuousOn g (closure (ball (0 : ℂ) 1)) := by
    rw [closure_ball 0 one_ne_zero]; intro z hz
    by_cases hz0 : z = 0
    · subst hz0; exact hg_cont0.continuousWithinAt
    · have hinv_cont : ContinuousOn (fun w : ℂ ↦ w⁻¹) (closedBall (0 : ℂ) 1 \ {0}) :=
        continuousOn_inv₀.mono fun _ hw ↦ hw.2
      have hmaps : MapsTo (fun w : ℂ ↦ w⁻¹) (closedBall (0 : ℂ) 1 \ {0}) {ω : ℂ | 1 ≤ ‖ω‖} := by
        rintro w ⟨hw_cb, hw0⟩; simp only [Set.mem_ofPred_eq, norm_inv]
        exact (one_le_inv₀ (norm_pos_iff.mpr hw0)).mpr (mem_closedBall_zero_iff.mp hw_cb)
      have hcont_sub : ContinuousOn (fun w : ℂ ↦ w * (Ψ w⁻¹ - c)) (closedBall (0 : ℂ) 1 \ {0}) :=
        continuousOn_id.mul ((hΨ_cont.comp hinv_cont hmaps).sub continuousOn_const)
      have hcw := (hcont_sub z ⟨hz, hz0⟩).mono_of_mem_nhdsWithin (Filter.inter_mem
        self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hz0)))
      have hev : g =ᶠ[𝓝 z] fun w : ℂ ↦ w * (Ψ w⁻¹ - c) :=
        Filter.Eventually.mono (isOpen_compl_singleton.mem_nhds hz0) fun w hw0 ↦ hg_ne hw0
      exact hcw.congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds hev) (hg_ne hz0)
  have hg_fr : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖g z‖ ≤ 0 := by
    rw [frontier_ball (0 : ℂ) one_ne_zero]; intro z hz; have hz1 := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz1
    have hΨ_eq : Ψ z⁻¹ = c := mem_singleton_iff.mp (hΨ_sph ▸ mem_image_of_mem Ψ (by simp [hz1]))
    rw [hg_ne hz0, hΨ_eq, sub_self, mul_zero, norm_zero]
  have h0_le := norm_le_of_forall_mem_frontier_norm_le isBounded_ball ⟨hg_diff, hg_cont_cl⟩ hg_fr
    (subset_closure (mem_ball_self zero_lt_one))
  rw [hg_zero, Complex.norm_real, Real.norm_of_nonneg hΨ.capacity_pos.le] at h0_le
  linarith [hΨ.capacity_pos]

end Papers.arxiv_2210_09567
