module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boxin Zhao, Boxiang Lyu, Mladen Kolar,
   "L-SVRG and L-Katyusha with Adaptive Sampling", arXiv:2201.13387 (v1),
   https://arxiv.org/abs/2201.13387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_13387.LSVRG
public import Papers.arxiv_2201_13387.LSVRGWeak
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Counterexamples for Printed Discrepancies in AS-LSVRG Theorems

This module formalizes concrete counterexamples to printed discrepancies in Theorems 1 and 2 of
`arXiv:2201.13387v1`, all verified on canonical Euclidean carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_13387.asLsvrgWeakLyapunovPrinted`: literal printed weakly convex Lyapunov
  potential $\Xi_{\mathrm{lit}}(x, w) = \frac{1}{2\eta}\Vert x - x^\star\Vert^2 +
  \frac{6\eta\bar{L}(1-\rho)}{5\rho}\mathcal{D}(x^\star, w)$ carrying the $(1-\rho)$ factor.
* `Papers.arxiv_2201_13387.exists_thm1_printed_index_counterexample`: concrete two-component
  counterexample on `ℝ` showing the printed summation range $t = 0, \dots, T$ with exponent
  $\alpha_1^{T-t}$ can strictly underestimate the left-hand side at $T = 2$.
* `Papers.arxiv_2201_13387.exists_thm2_printed_stepsize_counterexample`: `EuclideanSpace ℝ
  (Fin 90000)` counterexample showing $\eta \le 1 / (6 L_F)$ fails when $L_F < \bar{L}$.
* `Papers.arxiv_2201_13387.exists_thm2_printed_lyapunov_counterexample`: counterexamples showing
  the $(1 - \rho)$ factor in `asLsvrgWeakLyapunovPrinted` breaks the one-step conditional descent
  (even for $x^0 = w^0$ and $\eta \le 1 / (6\bar{L})$) as well as the uninitialized final bound.

## Source correspondence

Anchored to `main.tex` (`arXiv:2201.13387v1`):
*  (Appendix ):
  `exists_thm1_printed_index_counterexample`.
*  (, Appendix
  ): `asLsvrgWeakLyapunovPrinted`,
  `exists_thm2_printed_stepsize_counterexample`, `exists_thm2_printed_lyapunov_counterexample`.
-/

public section

noncomputable section

open Set Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2201_13387

section PrintedLyapunov

variable {E : Type*} [NormedAddCommGroup E]

/-- Literal printed Lyapunov potential
$\Xi_{\mathrm{lit}}(x, w) = \frac{1}{2\eta}\Vert x - x^\star\Vert^2 +
\frac{6\eta\bar{L}(1-\rho)}{5\rho}\mathcal{D}(x^\star, w)$ carrying the $(1-\rho)$ factor. -/
def asLsvrgWeakLyapunovPrinted {n : ℕ} (L : Fin n → ℝ) (g : Fin n → E → E) (η ρ : ℝ)
    (xStar x w : E) : ℝ :=
  1 / (2 * η) * ‖x - xStar‖ ^ 2 +
    6 * η * avgSmoothness L * (1 - ρ) / (5 * ρ) * controlVariateDist L g xStar w

theorem asLsvrgWeakLyapunovPrinted_def {n : ℕ} (L : Fin n → ℝ) (g : Fin n → E → E) (η ρ : ℝ)
    (xStar x w : E) :
    asLsvrgWeakLyapunovPrinted L g η ρ xStar x w =
      1 / (2 * η) * ‖x - xStar‖ ^ 2 +
        6 * η * avgSmoothness L * (1 - ρ) / (5 * ρ) * controlVariateDist L g xStar w := by rfl

@[simp, grind =]
theorem asLsvrgWeakLyapunovPrinted_self {n : ℕ} (L : Fin n → ℝ) (g : Fin n → E → E) (η ρ : ℝ)
    (xStar : E) : asLsvrgWeakLyapunovPrinted L g η ρ xStar xStar xStar = 0 := by
  simp [asLsvrgWeakLyapunovPrinted_def]

/-- Nonnegativity of `asLsvrgWeakLyapunovPrinted` when all $L_i \ge 0$, $\eta \ge 0$, and
$0 \le \rho \le 1$. -/
theorem asLsvrgWeakLyapunovPrinted_nonneg {n : ℕ} {L : Fin n → ℝ} (hL : ∀ i : Fin n, 0 ≤ L i)
    (g : Fin n → E → E) {η ρ : ℝ} (hη : 0 ≤ η) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (xStar x w : E) :
    0 ≤ asLsvrgWeakLyapunovPrinted L g η ρ xStar x w := by
  rw [asLsvrgWeakLyapunovPrinted_def]
  exact add_nonneg (mul_nonneg (div_nonneg zero_le_one (by positivity)) (sq_nonneg _))
    (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hη)
      (avgSmoothness_nonneg hL)) (sub_nonneg.mpr hρ1)) (by positivity))
      (controlVariateDist_nonneg hL g xStar w))

end PrintedLyapunov

/-- Counterexample showing the printed index-shifted variance sum
$\sum_{t=0}^T \alpha_1^{T-t} \mathbb{E}[V_e^t(\mathbf{p}^t) - V_e^t(\mathbf{p}^{\mathrm{IS}})]$
is strictly smaller than the left-hand side at $T = 2$ on a two-component problem in `ℝ`, even
under Algorithm 1 initialization $x^0 = w^0$ and `truncatedSimplex` sampling. -/
theorem exists_thm1_printed_index_counterexample :
    ∃ (n T : ℕ) (L : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (g : Fin n → ℝ → ℝ)
      (L_F μ η ρ xStar x₀ w₀ : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ)
      (hpPol : ∀ hist, IsProbDist (pPol hist)) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1),
      0 < n ∧
      (∀ i : Fin n, 0 < L i) ∧
      (∀ i : Fin n, ConvexOn ℝ univ (f i)) ∧
      (∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) ∧
      TauCeti.HasLipschitzGrad L_F (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) ∧
      StrongConvexOn univ μ (TauCeti.finiteSumObj f) ∧ 0 < μ ∧
      IsMinOn (TauCeti.finiteSumObj f) univ xStar ∧
      0 < η ∧ η ≤ 1 / (6 * avgSmoothness L + L_F) ∧
      x₀ = w₀ ∧
      pPol [] = uniformDist n ∧
      (∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ hist, pPol hist ∈ truncatedSimplex n α) ∧
      let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
      let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
      let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀
      asLsvrgRate η μ ρ ^ T * asLsvrgStrongLyapunov L g η ρ xStar x₀ w₀ +
        η ^ 2 * ∑ t ∈ Finset.range (T + 1), asLsvrgRate η μ ρ ^ (T - t) *
          ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
            effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas <
      ∫ ω, asLsvrgStrongLyapunov L g η ρ xStar (x T ω) (w T ω) ∂μMeas := by
  let L : Fin 2 → ℝ := fun _ ↦ 1
  let f : Fin 2 → ℝ → ℝ := fun i u ↦ if i = 0 then (u - 1) ^ 2 / 2 else (u + 1) ^ 2 / 2
  let g : Fin 2 → ℝ → ℝ := fun i u ↦ if i = 0 then u - 1 else u + 1
  let p1 : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 20000 : ℝ) else 19999 / 20000
  let pPol : List (Fin 2 × Bool) → Fin 2 → ℝ := fun hist ↦
    if hist.length = 1 then p1 else uniformDist 2
  have hpPol : ∀ hist, IsProbDist (pPol hist) := fun hist ↦ by
    by_cases hlen : hist.length = 1
    · rw [isProbDist_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> simp [pPol, hlen, p1]; norm_num
      · simp [pPol, hlen, p1, Fin.sum_univ_two]; norm_num
    · simp [pPol, hlen]
  refine ⟨2, 2, L, f, g, 1, 1, 1 / 7, 1, 0, 1, 1, pPol, hpPol, by norm_num, le_rfl,
    by norm_num, fun _ ↦ by norm_num, ?_, ?_, ?_, ?_, by norm_num, ?_, by norm_num, ?_, rfl,
    ?_, ⟨1 / 10000, by norm_num, by norm_num, ?_⟩, ?_⟩
  · intro i
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    obtain rfl : a = 1 - b := eq_sub_of_add_eq hab
    by_cases hi : i = 0
    · simp only [f, hi, ↓reduceIte, smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
    · simp only [f, hi, ↓reduceIte, smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
  · intro i
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, fun u ↦ ?_, fun u v ↦ ?_⟩
    · by_cases hi : i = 0
      · simp only [f, g, hi, ↓reduceIte]
        have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 u := (hasDerivAt_id u).sub_const 1
        have hd : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2 / 2) (u - 1) u := by
          have hmul : HasDerivAt (fun t : ℝ ↦ (t - 1) * (t - 1) / 2)
              ((1 * (u - 1) + (u - 1) * 1) / 2) u := (h1.mul h1).div_const 2
          simpa only [sq] using hmul.congr_deriv (by ring)
        exact hd.hasFDerivAt.congr_fderiv (by ext; simp [mul_comm])
      · simp only [f, g, hi, ↓reduceIte]
        have h1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 u := (hasDerivAt_id u).add_const 1
        have hd : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 2 / 2) (u + 1) u := by
          have hmul : HasDerivAt (fun t : ℝ ↦ (t + 1) * (t + 1) / 2)
              ((1 * (u + 1) + (u + 1) * 1) / 2) u := (h1.mul h1).div_const 2
          simpa only [sq] using hmul.congr_deriv (by ring)
        exact hd.hasFDerivAt.congr_fderiv (by ext; simp [mul_comm])
    · fin_cases i <;> simp [g, L, Real.norm_eq_abs]
  · refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, fun u ↦ ?_, fun u v ↦ ?_⟩
    · have hF : TauCeti.finiteSumObj f = fun t : ℝ ↦ t ^ 2 / 2 + 1 / 2 := by
        ext t; simp [TauCeti.finiteSumObj_def, Fin.sum_univ_two, f]; ring
      have hgF : TauCeti.finiteSumGrad g = id := by
        ext t; simp [TauCeti.finiteSumGrad_def, Fin.sum_univ_two, g]; ring
      rw [hF, hgF]
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 + 1 / 2) u u := by
        have hmul : HasDerivAt (fun t : ℝ ↦ t * t / 2 + 1 / 2)
            ((1 * u + u * 1) / 2) u :=
          (((hasDerivAt_id u).mul (hasDerivAt_id u)).div_const 2).add_const (1 / 2 : ℝ)
        simpa only [sq] using hmul.congr_deriv (by ring)
      exact hd.hasFDerivAt.congr_fderiv (by ext; simp [mul_comm])
    · simp [TauCeti.finiteSumGrad_def, Fin.sum_univ_two, g, Real.norm_eq_abs]; ring_nf; rfl
  · refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, f, Fin.isValue, ↓reduceIte,
      one_ne_zero, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
  · intro u _
    simp [TauCeti.finiteSumObj_def, Fin.sum_univ_two, f]; nlinarith [sq_nonneg u]
  · have havg : avgSmoothness L = 1 := by simp [avgSmoothness_def, L]
    rw [havg]; norm_num
  · simp [pPol]
  · intro hist
    rw [mem_truncatedSimplex_iff]
    refine ⟨hpPol hist, fun i ↦ ?_⟩
    by_cases hlen : hist.length = 1
    · fin_cases i <;> simp [pPol, hlen, p1] <;> norm_num
    · simp [pPol, hlen, uniformDist_apply]; norm_num
  · dsimp only
    let μMeas := samplingPathMeasure pPol hpPol (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    let x := asLsvrgIterX g (fun _ ↦ (1 / 7 : ℝ)) pPol 1 1
    let w := asLsvrgIterW g (fun _ ↦ (1 / 7 : ℝ)) pPol 1 1
    have hLavg : avgSmoothness L = 1 := by simp [avgSmoothness_def, L]
    have hpIS : importanceSamplingDist L = uniformDist 2 := by
      funext i; simp [importanceSamplingDist_apply, L, uniformDist_apply]
    have hrate : asLsvrgRate (1 / 7) 1 1 = 6 / 7 := by rw [asLsvrgRate_def]; norm_num
    have hLyap0 : asLsvrgStrongLyapunov L g (1 / 7) 1 0 1 1 = 53 / 49 := by
      simp [asLsvrgStrongLyapunov_def, hLavg, controlVariateDist_def, Fin.sum_univ_two, g, L]
      norm_num
    have hx1 : ∀ ω, x 1 ω = 6 / 7 := fun ω ↦ by
      have hg1 : TauCeti.finiteSumGrad g 1 = 1 := by
        simp [TauCeti.finiteSumGrad_def, Fin.sum_univ_two, g]; norm_num
      simp [x, asLsvrgIterX_succ, asLsvrgIterX_zero, asLsvrgIterW_zero, asLsvrgIterGrad_def,
        asLsvrgXStep_def, asLsvrgGradEst_apply, hg1]
      norm_num
    have hw1 : ∀ ω, w 1 ω = 1 := fun ω ↦ by
      simp only [w, asLsvrgIterW_succ, asLsvrgIterX_zero, asLsvrgIterW_zero]
      cases (ω 0).2 <;> simp [coinFlipUpdate_true, coinFlipUpdate_false]
    have hgap0 : ∫ ω, (effSamplingVar g (x 0 ω) (w 0 ω) (pPol (prefixList 0 ω)) -
        effSamplingVar g (x 0 ω) (w 0 ω) (importanceSamplingDist L)) ∂μMeas = 0 := by
      simp [x, w, asLsvrgIterX_zero, asLsvrgIterW_zero]
    have hgap1_pt : ∀ ω, effSamplingVar g (x 1 ω) (w 1 ω) (pPol (prefixList 1 ω)) -
        effSamplingVar g (x 1 ω) (w 1 ω) (importanceSamplingDist L) =
        99980001 / 979951 := fun ω ↦ by
      rw [hx1 ω, hw1 ω, hpIS]
      have hlen1 : (prefixList 1 ω).length = 1 := length_prefixList 1 ω
      simp only [pPol, hlen1, ↓reduceIte, effSamplingVar_def, Fin.sum_univ_two, p1,
        uniformDist_apply, g]
      norm_num
    have hgap1 : ∫ ω, (effSamplingVar g (x 1 ω) (w 1 ω) (pPol (prefixList 1 ω)) -
        effSamplingVar g (x 1 ω) (w 1 ω) (importanceSamplingDist L)) ∂μMeas =
        99980001 / 979951 := by
      simp_rw [hgap1_pt]
      simp [integral_const, μMeas]
    have hgap2 : ∫ ω, (effSamplingVar g (x 2 ω) (w 2 ω) (pPol (prefixList 2 ω)) -
        effSamplingVar g (x 2 ω) (w 2 ω) (importanceSamplingDist L)) ∂μMeas = 0 := by
      have hpt : ∀ ω, effSamplingVar g (x 2 ω) (w 2 ω) (pPol (prefixList 2 ω)) -
          effSamplingVar g (x 2 ω) (w 2 ω) (importanceSamplingDist L) = 0 := fun ω ↦ by
        simp [pPol, hpIS]
      simp_rw [hpt]
      simp
    have hRHS :
        asLsvrgRate (1 / 7) 1 1 ^ 2 * asLsvrgStrongLyapunov L g (1 / 7) 1 0 1 1 +
          (1 / 7 : ℝ) ^ 2 * ∑ t ∈ Finset.range (2 + 1), asLsvrgRate (1 / 7) 1 1 ^ (2 - t) *
            ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
              effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas =
          1908 / 2401 + (1 / 49) * (6 / 7) * (99980001 / 979951) := by
      rw [hrate, hLyap0, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      rw [hgap0, hgap1, hgap2]
      norm_num
    let φ : Fin 2 × Bool → ℝ := fun ab ↦
      asLsvrgStrongLyapunov L g (1 / 7) 1 0
        (asLsvrgXStep (1 / 7) (6 / 7) (asLsvrgGradEst g (6 / 7) 1 p1 ab.1))
        (coinFlipUpdate (6 / 7) 1 ab.2)
    have hLHS_eq :
        (fun ω ↦ asLsvrgStrongLyapunov L g (1 / 7) 1 0 (x 2 ω) (w 2 ω)) =
          fun ω ↦ (fun _ ab ↦ φ ab) (prefixList 1 ω) (ω 1) := by
      funext ω
      dsimp only [φ]
      have hx2 : x 2 ω = asLsvrgXStep (1 / 7) (6 / 7) (asLsvrgGradEst g (6 / 7) 1 p1 (ω 1).1) := by
        change asLsvrgIterX g (fun _ ↦ (1 / 7 : ℝ)) pPol 1 1 (1 + 1) ω = _
        rw [asLsvrgIterX_succ, asLsvrgIterGrad_def]
        change asLsvrgXStep (1 / 7) (x 1 ω)
          (asLsvrgGradEst g (x 1 ω) (w 1 ω) (pPol (prefixList 1 ω)) (ω 1).1) = _
        rw [hx1 ω, hw1 ω]
        simp [pPol]
      have hw2 : w 2 ω = coinFlipUpdate (6 / 7) 1 (ω 1).2 := by
        change asLsvrgIterW g (fun _ ↦ (1 / 7 : ℝ)) pPol 1 1 (1 + 1) ω = _
        rw [asLsvrgIterW_succ]
        change coinFlipUpdate (x 1 ω) (w 1 ω) (ω 1).2 = _
        rw [hx1 ω, hw1 ω]
      rw [hx2, hw2]
    have hLHS_int : ∫ ω, asLsvrgStrongLyapunov L g (1 / 7) 1 0 (x 2 ω) (w 2 ω) ∂μMeas =
        ∑ ab : Fin 2 × Bool, (p1 ab.1 * if ab.2 then (1 : ℝ) else 0) * φ ab := by
      rw [hLHS_eq, integral_eval_succ pPol hpPol (by norm_num : (0 : ℝ) ≤ 1) le_rfl 1
        (fun _ ab ↦ φ ab)]
      have hconst : ∀ ω, (∑ ab : Fin 2 × Bool,
          stepTransProb pPol 1 (prefixList 1 ω) ab * φ ab) =
          ∑ ab : Fin 2 × Bool, (p1 ab.1 * if ab.2 then (1 : ℝ) else 0) * φ ab := fun ω ↦ by
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        simp [stepTransProb_apply, pPol]
      simp_rw [hconst]
      simp [integral_const]
    have hLHS_val : ∫ ω, asLsvrgStrongLyapunov L g (1 / 7) 1 0 (x 2 ω) (w 2 ω) ∂μMeas =
        1 / 20000 * ((10035 / 49) ^ 2 + 144 / 2401) +
        19999 / 20000 * ((709965 / 979951) ^ 2 + 144 / 2401) := by
      rw [hLHS_int, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_zero,
        zero_mul, add_zero, mul_one]
      have hg1 : TauCeti.finiteSumGrad g 1 = 1 := by
        simp [TauCeti.finiteSumGrad_def, Fin.sum_univ_two, g]; norm_num
      simp only [φ, asLsvrgStrongLyapunov_def, hLavg, asLsvrgXStep_def, asLsvrgGradEst_apply, hg1,
        coinFlipUpdate_true, controlVariateDist_def, Fin.sum_univ_two, p1, g, L, ↓reduceIte,
        one_ne_zero, Real.norm_eq_abs, sq_abs, smul_eq_mul]
      norm_num
    rw [hRHS, hLHS_val]
    norm_num

private lemma euclidean_stepsize_symbolic {n : ℕ} (hn : 0 < n) :
    let L : Fin n → ℝ := fun _ ↦ (n : ℝ)
    let f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ (n : ℝ) / 2 * (x i) ^ 2
    let g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun i x ↦ EuclideanSpace.single i ((n : ℝ) * x i)
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    let pPol : List (Fin n × Bool) → Fin n → ℝ := fun _ ↦ uniformDist n
    let hpPol : ∀ hist, IsProbDist (pPol hist) := fun _ ↦ isProbDist_uniformDist hn
    let μMeas := samplingPathMeasure pPol hpPol (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    (∀ i : Fin n, ConvexOn ℝ univ (f i)) ∧
    (∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) ∧
    TauCeti.HasLipschitzGrad 1 (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) ∧
    IsMinOn (TauCeti.finiteSumObj f) univ (0 : EuclideanSpace ℝ (Fin n)) ∧
    (n : ℝ)⁻¹ * (3 / 4 + (n : ℝ) / 72) ^ 2 / 2 ≤
      ∫ ω, (TauCeti.finiteSumObj f (asLsvrgAvgIter g (fun _ ↦ (1 / 6 : ℝ)) pPol e₀ e₀ 2 ω) -
        TauCeti.finiteSumObj f (0 : EuclideanSpace ℝ (Fin n))) ∂μMeas := by
  intro L f g e₀ pPol hpPol μMeas
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hF : ∀ x : EuclideanSpace ℝ (Fin n), TauCeti.finiteSumObj f x = ‖x‖ ^ 2 / 2 := fun x ↦ by
    rw [TauCeti.finiteSumObj_def, EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin n, f i x = (n : ℝ) / 2 * ∑ i : Fin n, (x i) ^ 2 := by
      simp only [f, ← mul_sum]
    rw [hsum]
    field_simp [hnR.ne']
  have hgF : ∀ x : EuclideanSpace ℝ (Fin n), TauCeti.finiteSumGrad g x = x := fun x ↦ by
    ext j
    rw [TauCeti.finiteSumGrad_def, PiLp.smul_apply, smul_eq_mul]
    simp only [g]
    have hsum_j : (∑ i : Fin n, EuclideanSpace.single i ((n : ℝ) * x i)) j = (n : ℝ) * x j := by
      have happly : ∀ s : Finset (Fin n), ∀ u : Fin n → EuclideanSpace ℝ (Fin n),
          (∑ i ∈ s, u i) j = ∑ i ∈ s, (u i) j := by
        intro s u
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]
      rw [happly]
      have hsingle : ∀ i : Fin n, (EuclideanSpace.single i ((n : ℝ) * x i)) j =
          if i = j then (n : ℝ) * x j else 0 := fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, PiLp.single_eq_same]
        · have hji : j ≠ i := Ne.symm hij
          simp only [hij, ↓reduceIte, ne_eq, hji, not_false_eq_true, PiLp.single_eq_of_ne]
      simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum_j]
    field_simp [hnR.ne']
  have hconv_f : ∀ i : Fin n, ConvexOn ℝ univ (f i) := fun i ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hxy : (a • x + b • y) i = a * x i + b * y i := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp only [f]
    rw [hxy]
    have hsq : (a * x i + b * y i) ^ 2 ≤ a * (x i) ^ 2 + b * (y i) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))]
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (n : ℝ) / 2)
    simpa only [smul_eq_mul] using by linarith
  have hsmooth_f : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i) := fun i ↦ by
    have hin_coord : ∀ z : EuclideanSpace ℝ (Fin n),
        ⟪EuclideanSpace.single i (1 : ℝ), z⟫_ℝ = z i := fun z ↦ by
      rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨hnR.le, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
          (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) x := by
        have hEq : (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) =
            fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪EuclideanSpace.single i (1 : ℝ), z⟫_ℝ :=
          funext fun z ↦ (hin_coord z).symm
        rw [hEq]
        exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
      have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i) ^ 2)
          ((x i) • innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) +
            (x i) • innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) x := by
        simpa only [sq] using hlin.fun_mul hlin
      refine ((hsq.const_smul ((n : ℝ) / 2)).congr_fderiv ?_)
      ext v
      simp only [FunLike.coe_smul, add_apply, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
      rw [hin_coord v, EuclideanSpace.inner_single_left, RCLike.conj_to_real]
      dsimp only [g]
      ring
    · have hdiff : g i x - g i y = EuclideanSpace.single i ((n : ℝ) * (x i - y i)) := by
        ext j
        rw [PiLp.sub_apply]
        by_cases hj : j = i
        · subst hj; simp only [g, PiLp.single_eq_same]; ring
        · simp only [g, ne_eq, hj, not_false_eq_true, PiLp.single_eq_of_ne, sub_self]
      rw [hdiff]
      have hsingle_norm : ∀ c : ℝ, ‖EuclideanSpace.single i c‖ = |c| := fun c ↦ by
        have hsq : ‖EuclideanSpace.single i c‖ ^ 2 = |c| ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, sq_abs]
          have hterm : ∀ j : Fin n, (EuclideanSpace.single i c j) ^ 2 =
              if j = i then c ^ 2 else 0 := fun j ↦ by
            by_cases hj : j = i
            · subst hj; simp only [↓reduceIte, PiLp.single_eq_same]
            · simp only [hj, ↓reduceIte, ne_eq, not_false_eq_true, PiLp.single_eq_of_ne,
                OfNat.ofNat_ne_zero, zero_pow]
          simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
      have hcoord : |x i - y i| ≤ ‖x - y‖ := by
        have hsq : |x i - y i| ^ 2 ≤ ‖x - y‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, sq_abs]
          exact Finset.single_le_sum (f := fun j : Fin n ↦ ((x - y) j) ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
        exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
      rw [hsingle_norm, abs_mul, abs_of_nonneg hnR.le]
      exact mul_le_mul_of_nonneg_left hcoord hnR.le
  have hsmoothF :
      TauCeti.HasLipschitzGrad 1 (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) := by
    have hF_eq : TauCeti.finiteSumObj f = fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 / 2 :=
      funext hF
    have hgF_eq : TauCeti.finiteSumGrad g = id := funext hgF
    rw [hF_eq, hgF_eq]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hxStar :
      IsMinOn (TauCeti.finiteSumObj f) univ (0 : EuclideanSpace ℝ (Fin n)) := fun x _ ↦ by
    change TauCeti.finiteSumObj f (0 : EuclideanSpace ℝ (Fin n)) ≤ TauCeti.finiteSumObj f x
    rw [hF x, hF 0, norm_zero, sq, mul_zero, zero_div]
    positivity
  refine ⟨hconv_f, hsmooth_f, hsmoothF, hxStar, ?_⟩
  have hF0 : TauCeti.finiteSumObj f (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [hF]
  have hx1 : ∀ ω, asLsvrgIterX g (fun _ ↦ (1 / 6 : ℝ)) pPol e₀ e₀ 1 ω = (5 / 6 : ℝ) • e₀ :=
    fun ω ↦ by
      simp only [asLsvrgIterX_succ, asLsvrgIterX_zero, asLsvrgIterW_zero, asLsvrgIterGrad_def,
        asLsvrgGradEst_apply, sub_self, smul_zero, zero_add, hgF e₀, asLsvrgXStep_def]
      match_scalars; norm_num
  have hw1 : ∀ ω, asLsvrgIterW g (fun _ ↦ (1 / 6 : ℝ)) pPol e₀ e₀ 1 ω = e₀ := fun ω ↦ by
    simp only [asLsvrgIterW_succ, asLsvrgIterX_zero, asLsvrgIterW_zero]
    cases (ω 0).2 <;> simp [coinFlipUpdate_true, coinFlipUpdate_false]
  let φ : Fin n → ℝ := fun i ↦
    TauCeti.finiteSumObj f ((1 / 2 : ℝ) • ((5 / 6 : ℝ) • e₀ +
      asLsvrgXStep (1 / 6) ((5 / 6 : ℝ) • e₀)
        (asLsvrgGradEst g ((5 / 6 : ℝ) • e₀) e₀ (uniformDist n) i))) - 0
  have havg_eq :
      (fun ω ↦ TauCeti.finiteSumObj f (asLsvrgAvgIter g (fun _ ↦ (1 / 6 : ℝ)) pPol e₀ e₀ 2 ω) -
          TauCeti.finiteSumObj f (0 : EuclideanSpace ℝ (Fin n))) =
        fun ω ↦ (fun _ (ab : Fin n × Bool) ↦ φ ab.1) (prefixList 1 ω) (ω 1) := by
    funext ω
    rw [hF0]
    dsimp only [φ]
    congr 2
    rw [asLsvrgAvgIter_def, Finset.sum_range_succ, Finset.sum_range_one]
    have hx2 : asLsvrgIterX g (fun _ ↦ (1 / 6 : ℝ)) pPol e₀ e₀ 2 ω =
        asLsvrgXStep (1 / 6) ((5 / 6 : ℝ) • e₀)
          (asLsvrgGradEst g ((5 / 6 : ℝ) • e₀) e₀ (uniformDist n) (ω 1).1) := by
      change asLsvrgIterX g (fun _ ↦ (1 / 6 : ℝ)) pPol e₀ e₀ (1 + 1) ω = _
      rw [asLsvrgIterX_succ, asLsvrgIterGrad_def, hx1 ω, hw1 ω]
    rw [hx1 ω, hx2]
    norm_num
  have hint_eq :
      ∫ ω, (TauCeti.finiteSumObj f (asLsvrgAvgIter g (fun _ ↦ (1 / 6 : ℝ)) pPol e₀ e₀ 2 ω) -
          TauCeti.finiteSumObj f (0 : EuclideanSpace ℝ (Fin n))) ∂μMeas =
        ∑ i : Fin n, (n : ℝ)⁻¹ * φ i := by
    rw [havg_eq, integral_eval_succ pPol hpPol (by norm_num : (0 : ℝ) ≤ 1) le_rfl 1
      (fun _ (ab : Fin n × Bool) ↦ φ ab.1)]
    have hconst : ∀ ω, (∑ ab : Fin n × Bool,
        stepTransProb pPol 1 (prefixList 1 ω) ab * φ ab.1) =
        ∑ i : Fin n, (n : ℝ)⁻¹ * φ i := fun ω ↦ by
      rw [sum_stepTransProb_fst]
      simp [pPol, uniformDist_apply]
    simp_rw [hconst]
    simp [integral_const]
  rw [hint_eq]
  have hnonneg : ∀ i : Fin n, 0 ≤ (n : ℝ)⁻¹ * φ i := fun i ↦ by
    dsimp only [φ]
    rw [sub_zero, hF]
    positivity
  have hsingle := Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  have h0_eq : φ ⟨0, hn⟩ = (3 / 4 + (n : ℝ) / 72) ^ 2 / 2 := by
    dsimp only [φ]
    have hg_diff : g ⟨0, hn⟩ ((5 / 6 : ℝ) • e₀) - g ⟨0, hn⟩ e₀ =
        (-(n : ℝ) / 6) • e₀ := by
      ext j
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hj : j = ⟨0, hn⟩
      · subst hj; simp only [g, e₀, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same]; ring
      · simp only [g, e₀, PiLp.smul_apply, smul_eq_mul, ne_eq, hj, not_false_eq_true,
          PiLp.single_eq_of_ne, sub_self, mul_zero]
    have he0_norm : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hterm : ∀ j : Fin n, (e₀ j) ^ 2 = if j = ⟨0, hn⟩ then 1 else 0 := fun j ↦ by
        simp only [e₀, EuclideanSpace.single, PiLp.single_apply]
        split_ifs <;> simp
      simp [hterm]
    have hcoeff : ((n : ℝ) * uniformDist n ⟨0, hn⟩)⁻¹ = 1 := by
      simp [uniformDist_apply, mul_inv_cancel₀ hnR.ne']
    have hvec :
        (1 / 2 : ℝ) • ((5 / 6 : ℝ) • e₀ + asLsvrgXStep (1 / 6) ((5 / 6 : ℝ) • e₀)
          (asLsvrgGradEst g ((5 / 6 : ℝ) • e₀) e₀ (uniformDist n) ⟨0, hn⟩)) =
          (3 / 4 + (n : ℝ) / 72) • e₀ := by
      rw [asLsvrgXStep_def, asLsvrgGradEst_apply, hg_diff, hcoeff, one_smul, hgF e₀]
      match_scalars; ring
    rw [sub_zero, hvec, hF, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, he0_norm, mul_one]
  rw [h0_eq] at hsingle
  linarith [hsingle]

/-- Concrete `EuclideanSpace ℝ (Fin 90000)` counterexample showing the printed weakly convex
step-size bound $\eta \le 1 / (6 L_F)$ is false when $L_F = 1 < 90000 = \bar{L}$: at
$\eta = 1/6$, $\rho = 1$, $x^0 = w^0$, $\mathbf{p}^t = \mathbf{p}^{\mathrm{IS}}$, and $T = 2$,
every printed assumption holds yet the printed bound $17/2$ is strictly violated. -/
theorem exists_thm2_printed_stepsize_counterexample :
    ∃ (n T : ℕ) (L : Fin n → ℝ) (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
      (g : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (L_F η ρ : ℝ) (xStar x₀ w₀ : EuclideanSpace ℝ (Fin n))
      (pPol : List (Fin n × Bool) → Fin n → ℝ)
      (hpPol : ∀ hist, IsProbDist (pPol hist)) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1),
      0 < n ∧ 0 < T ∧
      (∀ i : Fin n, 0 < L i) ∧
      (∀ i : Fin n, ConvexOn ℝ univ (f i)) ∧
      (∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) ∧
      TauCeti.HasLipschitzGrad L_F (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) ∧
      IsMinOn (TauCeti.finiteSumObj f) univ xStar ∧
      0 < η ∧ η ≤ 1 / (6 * L_F) ∧
      x₀ = w₀ ∧
      pPol [] = uniformDist n ∧
      (∀ hist i, 0 < pPol hist i) ∧
      let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
      let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
      let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀
      4 / (T : ℝ) * (TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar) +
        5 / (T : ℝ) * (1 / (2 * η) * ‖x₀ - xStar‖ ^ 2 +
          12 * η * avgSmoothness L * (1 - ρ) / (5 * ρ) *
            (TauCeti.finiteSumObj f w₀ - TauCeti.finiteSumObj f xStar)) +
        3 * η / (T : ℝ) * ∑ t ∈ Finset.range (T + 1),
          ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
            effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas <
      ∫ ω, (TauCeti.finiteSumObj f (asLsvrgAvgIter g (fun _ ↦ η) pPol x₀ w₀ T ω) -
        TauCeti.finiteSumObj f xStar) ∂μMeas := by
  have hn : 0 < (90000 : ℕ) := by norm_num
  have hsym := euclidean_stepsize_symbolic hn
  let E := EuclideanSpace ℝ (Fin 90000)
  let L : Fin 90000 → ℝ := fun _ ↦ (90000 : ℝ)
  let f : Fin 90000 → E → ℝ := fun i x ↦ (90000 : ℝ) / 2 * (x i) ^ 2
  let g : Fin 90000 → E → E := fun i x ↦ EuclideanSpace.single i ((90000 : ℝ) * x i)
  let e₀ : E := EuclideanSpace.single ⟨0, hn⟩ 1
  let pPol : List (Fin 90000 × Bool) → Fin 90000 → ℝ := fun _ ↦ uniformDist 90000
  have hpPol : ∀ hist, IsProbDist (pPol hist) := fun _ ↦ isProbDist_uniformDist hn
  refine ⟨90000, 2, L, f, g, 1, 1 / 6, 1, 0, e₀, e₀, pPol, hpPol, by norm_num, le_rfl, hn,
    by norm_num, fun _ ↦ by norm_num, hsym.1, hsym.2.1, hsym.2.2.1, hsym.2.2.2.1, by norm_num,
    by norm_num, rfl, rfl, fun _ _ ↦ by simp [pPol, uniformDist_apply], ?_⟩
  dsimp only
  have hpIS : importanceSamplingDist L = uniformDist 90000 := by
    funext i; simp [importanceSamplingDist_apply, L, uniformDist_apply]
  have he0_norm : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ j : Fin 90000, (e₀ j) ^ 2 = if j = ⟨0, hn⟩ then 1 else 0 := fun j ↦ by
      simp only [e₀, EuclideanSpace.single, PiLp.single_apply]
      split_ifs <;> simp
    simp [hterm]
  have hFe0 : TauCeti.finiteSumObj f e₀ = 1 / 2 := by
    rw [TauCeti.finiteSumObj_def]
    have hsum : ∑ i : Fin 90000, f i e₀ = (90000 : ℝ) / 2 := by
      have hterm : ∀ i : Fin 90000, f i e₀ =
          if i = ⟨0, hn⟩ then (90000 : ℝ) / 2 else 0 := fun i ↦ by
        simp only [f, e₀, EuclideanSpace.single, PiLp.single_apply]
        split_ifs <;> simp
      simp [hterm]
    rw [hsum]; norm_num
  have hF0 : TauCeti.finiteSumObj f (0 : E) = 0 := by simp [TauCeti.finiteSumObj_def, f]
  have hgap : ∀ t : ℕ, ∫ ω, (effSamplingVar g
      (asLsvrgIterX g (fun _ ↦ (1 / 6 : ℝ)) pPol e₀ e₀ t ω)
      (asLsvrgIterW g (fun _ ↦ (1 / 6 : ℝ)) pPol e₀ e₀ t ω)
      (pPol (prefixList t ω)) -
      effSamplingVar g
      (asLsvrgIterX g (fun _ ↦ (1 / 6 : ℝ)) pPol e₀ e₀ t ω)
      (asLsvrgIterW g (fun _ ↦ (1 / 6 : ℝ)) pPol e₀ e₀ t ω)
      (importanceSamplingDist L)) ∂samplingPathMeasure pPol hpPol
        (by norm_num : (0 : ℝ) ≤ 1) le_rfl = 0 := fun t ↦ by
    simp [pPol, hpIS]
  have hRHS :
      4 / (2 : ℝ) * (TauCeti.finiteSumObj f e₀ - TauCeti.finiteSumObj f (0 : E)) +
        5 / (2 : ℝ) * (1 / (2 * (1 / 6 : ℝ)) * ‖e₀ - 0‖ ^ 2 +
          12 * (1 / 6 : ℝ) * avgSmoothness L * (1 - 1) / (5 * 1) *
            (TauCeti.finiteSumObj f e₀ - TauCeti.finiteSumObj f (0 : E))) +
        3 * (1 / 6 : ℝ) / (2 : ℝ) * ∑ t ∈ Finset.range (2 + 1),
          ∫ ω, (effSamplingVar g
            (asLsvrgIterX g (fun _ ↦ (1 / 6 : ℝ)) pPol e₀ e₀ t ω)
            (asLsvrgIterW g (fun _ ↦ (1 / 6 : ℝ)) pPol e₀ e₀ t ω)
            (pPol (prefixList t ω)) -
            effSamplingVar g
            (asLsvrgIterX g (fun _ ↦ (1 / 6 : ℝ)) pPol e₀ e₀ t ω)
            (asLsvrgIterW g (fun _ ↦ (1 / 6 : ℝ)) pPol e₀ e₀ t ω)
            (importanceSamplingDist L)) ∂samplingPathMeasure pPol hpPol
              (by norm_num : (0 : ℝ) ≤ 1) le_rfl = 17 / 2 := by
    simp only [hgap, sum_const_zero, mul_zero, add_zero, sub_zero, he0_norm, hFe0, hF0]
    norm_num
  have hLHS :
      (90000 : ℝ)⁻¹ * (3 / 4 + (90000 : ℝ) / 72) ^ 2 / 2 ≤
        ∫ ω, (TauCeti.finiteSumObj f (asLsvrgAvgIter g (fun _ ↦ (1 / 6 : ℝ))
          pPol e₀ e₀ 2 ω) - TauCeti.finiteSumObj f (0 : E))
          ∂samplingPathMeasure pPol hpPol (by norm_num : (0 : ℝ) ≤ 1) le_rfl :=
    hsym.2.2.2.2
  have hnum : (17 / 2 : ℝ) < (90000 : ℝ)⁻¹ * (3 / 4 + (90000 : ℝ) / 72) ^ 2 / 2 := by norm_num
  push_cast
  rw [hRHS]
  exact hnum.trans_le hLHS

/-- Counterexamples demonstrating both consequences of the spurious $(1 - \rho)$ factor in
`asLsvrgWeakLyapunovPrinted`: (1) even under Algorithm 1 initialization $x^0 = w^0$ and the
repaired step size $\eta = 1 / (6 \bar{L})$, the printed conditional one-step descent inequality
fails on a positive-measure word cylinder; and (2) without $x^0 = w^0$, the printed final bound
fails at $T = 1$, $\rho = 1$, and $\eta = 1 / (6 \bar{L})$. -/
theorem exists_thm2_printed_lyapunov_counterexample :
    (∃ (n t : ℕ) (L : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (g : Fin n → ℝ → ℝ)
      (η ρ xStar x₀ w₀ : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ)
      (hpPol : ∀ hist, IsProbDist (pPol hist)) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1),
      0 < n ∧
      (∀ i : Fin n, 0 < L i) ∧
      (∀ i : Fin n, ConvexOn ℝ univ (f i)) ∧
      (∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) ∧
      IsMinOn (TauCeti.finiteSumObj f) univ xStar ∧
      0 < η ∧ η ≤ 1 / (6 * avgSmoothness L) ∧
      x₀ = w₀ ∧
      (∀ hist i, 0 < pPol hist i) ∧
      let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
      let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
      let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀
      ¬ ((fun ω ↦ μMeas[fun ω' ↦ (TauCeti.finiteSumObj f (x (t + 1) ω') -
          TauCeti.finiteSumObj f xStar) +
          asLsvrgWeakLyapunovPrinted L g η ρ xStar (x (t + 1) ω') (w (t + 1) ω') |
          prefixFiltration (Fin n × Bool) t] ω -
          asLsvrgWeakLyapunovPrinted L g η ρ xStar (x t ω) (w t ω)) ≤ᵐ[μMeas]
        fun ω ↦ 4 / 5 * (TauCeti.finiteSumObj f (x t ω) - TauCeti.finiteSumObj f xStar) +
          3 / 5 * η * (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
            effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)))) ∧
    (∃ (n T : ℕ) (L : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (g : Fin n → ℝ → ℝ)
      (η ρ xStar x₀ w₀ : ℝ) (pPol : List (Fin n × Bool) → Fin n → ℝ)
      (hpPol : ∀ hist, IsProbDist (pPol hist)) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1),
      0 < n ∧ 0 < T ∧
      (∀ i : Fin n, 0 < L i) ∧
      (∀ i : Fin n, ConvexOn ℝ univ (f i)) ∧
      (∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) ∧
      IsMinOn (TauCeti.finiteSumObj f) univ xStar ∧
      0 < η ∧ η ≤ 1 / (6 * avgSmoothness L) ∧
      (∀ hist i, 0 < pPol hist i) ∧
      let μMeas := samplingPathMeasure pPol hpPol hρ0.le hρ1
      let x := asLsvrgIterX g (fun _ ↦ η) pPol x₀ w₀
      let w := asLsvrgIterW g (fun _ ↦ η) pPol x₀ w₀
      4 / (T : ℝ) * (TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar) +
        5 / (T : ℝ) * (1 / (2 * η) * ‖x₀ - xStar‖ ^ 2 +
          12 * η * avgSmoothness L * (1 - ρ) / (5 * ρ) *
            (TauCeti.finiteSumObj f w₀ - TauCeti.finiteSumObj f xStar)) +
        3 * η / (T : ℝ) * ∑ t ∈ Finset.range (T + 1),
          ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
            effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas <
      ∫ ω, (TauCeti.finiteSumObj f (asLsvrgAvgIter g (fun _ ↦ η) pPol x₀ w₀ T ω) -
        TauCeti.finiteSumObj f xStar) ∂μMeas) := by
  let L : Fin 2 → ℝ := fun _ ↦ 1
  let f : Fin 2 → ℝ → ℝ := fun i u ↦ if i = 0 then u ^ 2 / 2 else 0
  let g : Fin 2 → ℝ → ℝ := fun i u ↦ if i = 0 then u else 0
  let pPol : List (Fin 2 × Bool) → Fin 2 → ℝ := fun _ ↦ uniformDist 2
  have hpPol : ∀ hist, IsProbDist (pPol hist) := fun _ ↦ isProbDist_uniformDist (by norm_num)
  have hconv : ∀ i : Fin 2, ConvexOn ℝ univ (f i) := fun i ↦ by
    by_cases hi : i = 0
    · refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [f, hi, ↓reduceIte, smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
    · have hEq : f i = fun _ ↦ (0 : ℝ) := funext fun u ↦ by simp [f, hi]
      rw [hEq]
      exact convexOn_const (0 : ℝ) convex_univ
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (L i) (f i) (g i) := fun i ↦ by
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, fun u ↦ ?_, fun u v ↦ ?_⟩
    · by_cases hi : i = 0
      · simp only [f, g, hi, ↓reduceIte]
        have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
          have hmul : HasDerivAt (fun t : ℝ ↦ t * t / 2) ((1 * u + u * 1) / 2) u :=
            ((hasDerivAt_id u).mul (hasDerivAt_id u)).div_const 2
          simpa only [sq] using hmul.congr_deriv (by ring)
        exact hd.hasFDerivAt.congr_fderiv (by ext; simp [mul_comm])
      · simp only [f, g, hi, ↓reduceIte]
        exact (hasFDerivAt_const (0 : ℝ) u).congr_fderiv (by ext; simp)
    · fin_cases i <;> simp [g, L, Real.norm_eq_abs]
  have hxStar : IsMinOn (TauCeti.finiteSumObj f) univ (0 : ℝ) := fun u _ ↦ by
    change TauCeti.finiteSumObj f (0 : ℝ) ≤ TauCeti.finiteSumObj f u
    simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, f, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    norm_num
    positivity
  have hLavg : avgSmoothness L = 1 := by simp [avgSmoothness_def, L]
  have hpIS : importanceSamplingDist L = uniformDist 2 := by
    funext i; simp [importanceSamplingDist_apply, L, uniformDist_apply]
  have hpPos : ∀ hist i, 0 < pPol hist i := fun _ _ ↦ by simp [pPol, uniformDist_apply]
  refine ⟨?_, ?_⟩
  · refine ⟨2, 12, L, f, g, 1 / 6, 99 / 100, 0, 1, 1, pPol, hpPol, by norm_num, by norm_num,
      by norm_num, fun _ ↦ by norm_num, hconv, hsmooth, hxStar, by norm_num,
      by rw [hLavg]; norm_num, rfl, hpPos, ?_⟩
    dsimp only
    let μMeas := samplingPathMeasure pPol hpPol (by norm_num : (0 : ℝ) ≤ 99 / 100) (by norm_num)
    let x := asLsvrgIterX g (fun _ ↦ (1 / 6 : ℝ)) pPol 1 1
    let w := asLsvrgIterW g (fun _ ↦ (1 / 6 : ℝ)) pPol 1 1
    let word : List (Fin 2 × Bool) := List.replicate 12 ((1 : Fin 2), false)
    have hword_state : ∀ k : ℕ,
        asLsvrgWordState g (fun _ ↦ (1 / 6 : ℝ)) pPol 1 1
          (List.replicate k ((1 : Fin 2), false)) = (1 - (k : ℝ) / 12, 1) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_add, List.replicate_one]
        rw [asLsvrgWordState_append_singleton, ih]
        have hg1 : TauCeti.finiteSumGrad g 1 = 1 / 2 := by
          simp [TauCeti.finiteSumGrad_def, g]
        simp only [asLsvrgXStep_def, asLsvrgGradEst_apply, g, one_ne_zero, ↓reduceIte, sub_self,
          smul_zero, zero_add, hg1, coinFlipUpdate_false, Prod.mk.injEq, and_true]
        push_cast; ring
    have hword_pos : μMeas (wordCylinder word) ≠ 0 := by
      dsimp only [μMeas]
      rw [samplingPathMeasure_def, treePathMeasure_wordCylinder]
      have hw_pos : 0 < wordWeight (stepTransProb pPol (99 / 100)) word := by
        rw [wordWeight_def]
        refine Finset.prod_pos fun k _ ↦ ?_
        have hget : word[k.1]'k.2 = ((1 : Fin 2), false) := by
          dsimp only [word]; simp only [List.getElem_replicate]
        rw [hget, stepTransProb_apply]
        simp only [pPol, uniformDist_apply, Bool.false_eq_true, ↓reduceIte]
        norm_num
      exact (ENNReal.ofReal_pos.mpr hw_pos).ne'
    intro hle
    let G : List (Fin 2 × Bool) → Fin 2 × Bool → ℝ := fun hist ab ↦
      let cur := asLsvrgWordState g (fun _ ↦ (1 / 6 : ℝ)) pPol 1 1 hist
      let xNext := asLsvrgXStep (1 / 6) cur.1 (asLsvrgGradEst g cur.1 cur.2 (pPol hist) ab.1)
      let wNext := coinFlipUpdate cur.1 cur.2 ab.2
      (TauCeti.finiteSumObj f xNext - TauCeti.finiteSumObj f 0) +
        asLsvrgWeakLyapunovPrinted L g (1 / 6) (99 / 100) 0 xNext wNext
    have hce := condExp_eval_succ pPol hpPol (by norm_num : (0 : ℝ) ≤ 99 / 100)
      (by norm_num : (99 / 100 : ℝ) ≤ 1) 12 G
    have hgen : ∀ k : ℕ,
        (fun ω ↦ (TauCeti.finiteSumObj f (x (k + 1) ω) - TauCeti.finiteSumObj f 0) +
          asLsvrgWeakLyapunovPrinted L g (1 / 6) (99 / 100) 0 (x (k + 1) ω) (w (k + 1) ω)) =
          fun ω ↦ G (prefixList k ω) (ω k) := fun k ↦ by
      funext ω
      simp only [G, x, w, asLsvrgIterX_succ, asLsvrgIterW_succ, asLsvrgIterGrad_def,
        asLsvrgIterX_def, asLsvrgIterW_def]
    rw [hgen 12] at hle
    have hboth : ∀ᵐ ω ∂μMeas,
        μMeas[fun ω' ↦ G (prefixList 12 ω') (ω' 12) |
            prefixFiltration (Fin 2 × Bool) 12] ω =
          ∑ ab : Fin 2 × Bool, stepTransProb pPol (99 / 100) (prefixList 12 ω) ab *
            G (prefixList 12 ω) ab ∧
        μMeas[fun ω' ↦ G (prefixList 12 ω') (ω' 12) |
            prefixFiltration (Fin 2 × Bool) 12] ω -
          asLsvrgWeakLyapunovPrinted L g (1 / 6) (99 / 100) 0 (x 12 ω) (w 12 ω) ≤
          4 / 5 * (TauCeti.finiteSumObj f (x 12 ω) - TauCeti.finiteSumObj f 0) +
            3 / 5 * (1 / 6 : ℝ) * (effSamplingVar g (x 12 ω) (w 12 ω) (pPol (prefixList 12 ω)) -
              effSamplingVar g (x 12 ω) (w 12 ω) (importanceSamplingDist L)) :=
      Eventually.mono (hce.and hle) fun _ h ↦ h
    have hbad : ∀ ω ∈ wordCylinder word, ¬ (μMeas[fun ω' ↦ G (prefixList 12 ω') (ω' 12) |
          prefixFiltration (Fin 2 × Bool) 12] ω =
        ∑ ab : Fin 2 × Bool, stepTransProb pPol (99 / 100) (prefixList 12 ω) ab *
          G (prefixList 12 ω) ab ∧
        μMeas[fun ω' ↦ G (prefixList 12 ω') (ω' 12) | prefixFiltration (Fin 2 × Bool) 12] ω -
          asLsvrgWeakLyapunovPrinted L g (1 / 6) (99 / 100) 0 (x 12 ω) (w 12 ω) ≤
        4 / 5 * (TauCeti.finiteSumObj f (x 12 ω) - TauCeti.finiteSumObj f 0) +
          3 / 5 * (1 / 6 : ℝ) * (effSamplingVar g (x 12 ω) (w 12 ω) (pPol (prefixList 12 ω)) -
            effSamplingVar g (x 12 ω) (w 12 ω) (importanceSamplingDist L))) := by
      intro ω hω ⟨hω1, hω2⟩
      have hpre : prefixList 12 ω = word := by
        simpa [word, List.length_replicate] using mem_wordCylinder_iff.mp hω
      have hx12 : x 12 ω = 0 := by
        simp only [x, asLsvrgIterX_def, hpre]
        rw [hword_state 12]; norm_num
      have hw12 : w 12 ω = 1 := by
        simp only [w, asLsvrgIterW_def, hpre]
        rw [hword_state 12]
      have hsum_val : ∑ ab : Fin 2 × Bool, stepTransProb pPol (99 / 100) word ab * G word ab =
          13 / 576 + 1 / 99000 := by
        rw [Fintype.sum_prod_type]
        dsimp only [G, word]
        rw [hword_state 12]
        simp only [Fin.sum_univ_two, Fintype.sum_bool, stepTransProb_apply, pPol, uniformDist_apply,
          ↓reduceIte, Bool.false_eq_true, asLsvrgXStep_def, asLsvrgGradEst_apply,
          coinFlipUpdate_true, coinFlipUpdate_false, asLsvrgWeakLyapunovPrinted_def, hLavg,
          TauCeti.finiteSumObj_def, TauCeti.finiteSumGrad_def, controlVariateDist_def,
          f, g, L, one_ne_zero, Real.norm_eq_abs, sq_abs]
        norm_num
      have hcur_val : asLsvrgWeakLyapunovPrinted L g (1 / 6) (99 / 100) 0 (x 12 ω) (w 12 ω) =
          1 / 990 := by
        rw [hx12, hw12]
        simp [asLsvrgWeakLyapunovPrinted_def, hLavg, controlVariateDist_def, g, L]
        norm_num
      have hR_val : 4 / 5 * (TauCeti.finiteSumObj f (x 12 ω) - TauCeti.finiteSumObj f 0) +
          3 / 5 * (1 / 6 : ℝ) * (effSamplingVar g (x 12 ω) (w 12 ω) (pPol (prefixList 12 ω)) -
            effSamplingVar g (x 12 ω) (w 12 ω) (importanceSamplingDist L)) = 0 := by
        rw [hx12, sub_self, mul_zero, zero_add]
        simp [pPol, hpIS]
      rw [hω1, hpre, hsum_val, hcur_val, hR_val] at hω2
      norm_num at hω2
    have hnull : μMeas (wordCylinder word) = 0 :=
      measure_mono_null (fun ω hω ↦ hbad ω hω) (ae_iff.mp hboth)
    exact hword_pos hnull
  · refine ⟨2, 1, L, f, g, 1 / 6, 1, 0, 0, 1, pPol, hpPol, by norm_num, le_rfl,
      by norm_num, by norm_num, fun _ ↦ by norm_num, hconv, hsmooth, hxStar, by norm_num,
      by rw [hLavg]; norm_num, hpPos, ?_⟩
    dsimp only
    let μMeas := samplingPathMeasure pPol hpPol (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    let x := asLsvrgIterX g (fun _ ↦ (1 / 6 : ℝ)) pPol 0 1
    let w := asLsvrgIterW g (fun _ ↦ (1 / 6 : ℝ)) pPol 0 1
    have hF0 : TauCeti.finiteSumObj f 0 = 0 := by simp [TauCeti.finiteSumObj_def, f]
    have hRHS : 4 / (1 : ℝ) * (TauCeti.finiteSumObj f 0 - TauCeti.finiteSumObj f 0) +
        5 / (1 : ℝ) * (1 / (2 * (1 / 6 : ℝ)) * ‖(0 : ℝ) - 0‖ ^ 2 +
          12 * (1 / 6 : ℝ) * avgSmoothness L * (1 - 1) / (5 * 1) *
            (TauCeti.finiteSumObj f 1 - TauCeti.finiteSumObj f 0)) +
        3 * (1 / 6 : ℝ) / (1 : ℝ) * ∑ t ∈ Finset.range (1 + 1),
          ∫ ω, (effSamplingVar g (x t ω) (w t ω) (pPol (prefixList t ω)) -
            effSamplingVar g (x t ω) (w t ω) (importanceSamplingDist L)) ∂μMeas = 0 := by
      simp [pPol, hpIS]
    have hLHS : ∫ ω, (TauCeti.finiteSumObj f (asLsvrgAvgIter g (fun _ ↦ (1 / 6 : ℝ))
          pPol 0 1 1 ω) - TauCeti.finiteSumObj f 0) ∂μMeas = 1 / 576 := by
      let φ : Fin 2 × Bool → ℝ := fun ab ↦
        TauCeti.finiteSumObj f (asLsvrgXStep (1 / 6) 0
          (asLsvrgGradEst g 0 1 (uniformDist 2) ab.1)) - TauCeti.finiteSumObj f 0
      have heq : (fun ω ↦ TauCeti.finiteSumObj f
          (asLsvrgAvgIter g (fun _ ↦ (1 / 6 : ℝ)) pPol 0 1 1 ω) - TauCeti.finiteSumObj f 0) =
          fun ω ↦ (fun _ ab ↦ φ ab) (prefixList 0 ω) (ω 0) := by
        funext ω
        dsimp only [φ]
        congr 2
        simp [asLsvrgAvgIter_def, asLsvrgIterX_succ, asLsvrgIterX_zero, asLsvrgIterW_zero,
          asLsvrgIterGrad_def, pPol]
      rw [heq, integral_eval_succ pPol hpPol (by norm_num : (0 : ℝ) ≤ 1) le_rfl 0
        (fun _ ab ↦ φ ab)]
      have hconst : ∀ ω, (∑ ab : Fin 2 × Bool,
          stepTransProb pPol 1 (prefixList 0 ω) ab * φ ab) = 1 / 576 := fun ω ↦ by
        rw [Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, Fintype.sum_bool, stepTransProb_apply, pPol, uniformDist_apply,
          ↓reduceIte, Bool.false_eq_true, φ, hF0, sub_zero, asLsvrgXStep_def,
          asLsvrgGradEst_apply, TauCeti.finiteSumObj_def, TauCeti.finiteSumGrad_def, f, g,
          one_ne_zero]
        norm_num
      simp_rw [hconst]
      simp [integral_const]
    push_cast
    rw [hRHS, hLHS]
    norm_num

end Papers.arxiv_2201_13387
