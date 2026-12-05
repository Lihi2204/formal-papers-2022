module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Ascher, Armin Schikorra,
   "Carnot-Caratheodory and Koranyi-Geodesics in the Heisenberg Group", arXiv:2211.04412v1,
   https://arxiv.org/abs/2211.04412v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04412.HeisenbergDefs
public import Papers.arxiv_2211_04412.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Intrinsic Carnot–Carathéodory Lower Bound and Vertical Circular Spiral Geodesics

This module establishes the global metric lower bound $d_{cc}(p, q) \le \mathcal{L}_K(\gamma)$ for
arbitrary continuous curves $\gamma : [0, 1] \to \mathbb{R}^3$ connecting $p$ to $q$ in the first
Heisenberg group $\mathbb{H}_1$, constructs explicit smooth horizontal circular spiral geodesics
between vertically aligned points, and analyzes the vertical spiral curves from the introductory
example of Josh Ascher and Armin Schikorra, *"Carnot-Carathéodory and Korányi-Geodesics in the
Heisenberg Group"*, `arXiv:2211.04412v1`, under standard Lean axioms.

Unlike differentiable horizontal curves in $Y(p, q)$, a general curve in $\tilde{X}(p, q)$ need not
be differentiable or horizontal. When $\mathcal{L}_K(\gamma) < \infty$, we reparametrize $\gamma$
by Korányi arclength to a Lipschitz curve $\eta$ with constant $L = \mathcal{L}_K(\gamma)$, track
its horizontal coordinates along uniform partitions $t_k = k / N$ via affine horizontal line steps
`horizStepPoint`, control the accumulated vertical drift at $t_N = 1$ by $L^2 / N$ using the
fourth-power structure of $d_K$, close the vertical gap of order $O(N^{-1/2})$ in $d_{cc}$, and let
$N \to \infty$ to deduce $d_{cc}(p, q) \le \mathcal{L}_K(\gamma)$.

## Main declarations

* `Papers.arxiv_2211_04412.horizStepPoint`,
  `Papers.arxiv_2211_04412.horizStepLine_mem_admissibleHorizontalSet`,
  `Papers.arxiv_2211_04412.ccLength_horizStepLine`,
  `Papers.arxiv_2211_04412.ccDistPaper_horizStepPoint_le`,
  `Papers.arxiv_2211_04412.ccDistPaper_horizStepPoint`: horizontal affine steps matching a target
  planar projection $(x_1, y_1)$ and their exact Carnot–Carathéodory length and distance.
* `Papers.arxiv_2211_04412.ofReal_ccDistPaper_le_koranyiELength`,
  `Papers.arxiv_2211_04412.ccDistPaper_le_koranyiLength`,
  `Papers.arxiv_2211_04412.ofReal_ccDistPaper_le_iInf_koranyiELength`: global lower bound
  $d_{cc}(p, q) \le \mathcal{L}_K(\gamma)$ for all continuous curves $\gamma \in \tilde{X}(p, q)$.
* `Papers.arxiv_2211_04412.verticalOriginSpiral`,
  `Papers.arxiv_2211_04412.verticalOriginSpiral_mem_admissibleHorizontalSet`,
  `Papers.arxiv_2211_04412.ccSpeed_verticalOriginSpiral`,
  `Papers.arxiv_2211_04412.ccLength_verticalOriginSpiral`: explicit $C^\infty$ circular spiral
  horizontal geodesics joining $0$ to $(0, 0, z)$ ($z \ge 0$) with constant horizontal speed
  $\sqrt{\pi z}$ and minimal length $\mathcal{L}_{cc} = d_{cc}(0, (0, 0, z))$.
* `Papers.arxiv_2211_04412.example13RawCurve`,
  `Papers.arxiv_2211_04412.not_isHorizontalOnIoo_example13RawCurve`,
  `Papers.arxiv_2211_04412.example13SpiralCurve`,
  `Papers.arxiv_2211_04412.koranyiDist_lt_ccLength_example13SpiralCurve`,
  `Papers.arxiv_2211_04412.example13UnscaledSpiralCurve`,
  `Papers.arxiv_2211_04412.koranyiDist_lt_ccLength_example13UnscaledSpiralCurve`: analysis of the
  displayed curve in the Section 1 example alongside both rescaled horizontal spiral geodesics,
  witnessing strict gap $d_K(p, q) < d_{cc}(p, q) \le \mathcal{L}_K(\gamma)$.

## Source correspondence

* Section 1 prose on non-length-space behavior of $(\mathbb{R}^3, d_K)$ (`main.tex`, lines
  194–203): `ofReal_ccDistPaper_le_koranyiELength`, `ccDistPaper_le_koranyiLength`,
  `koranyiDist_lt_koranyiELength_example13`.
* Section 1 Example 1.3 (`main.tex`, lines 205–216): `verticalOriginSpiral`,
  `example13RawCurve`, `not_isHorizontalOnIoo_example13RawCurve`, `ccLength_example13RawCurve`,
  `example13SpiralCurve`, `isHorizontalOnIoo_example13SpiralCurve`,
  `ccLength_example13SpiralCurve`, `ccDistPaper_example13`, `koranyiDist_example13`,
  `koranyiDist_lt_ccLength_example13SpiralCurve`, `example13UnscaledSpiralCurve`,
  `ccLength_example13UnscaledSpiralCurve`, `koranyiDist_lt_ccLength_example13UnscaledSpiralCurve`.

## Formalization notes

* In the example at the end of Section 1 (`main.tex`, lines 205–216, `arXiv:2211.04412v1`), the
  curve
  $\gamma(t) = (1 - \cos(2\pi t), \sin(2\pi t), \frac{1}{4\pi}(t - \frac{\sin(2\pi t)}{2\pi}))^\top$
  is cited from Hajłasz–Zimmerman [HZ, Theorem 2.1] (which uses the horizontal contact convention
  $\dot{\gamma}^3 = \frac{1}{2}(\gamma^1 \dot{\gamma}^2 - \gamma^2 \dot{\gamma}^1)$) as a horizontal
  geodesic from $p = (0, 0, 0)$ to $q = (0, 0, \frac{1}{4\pi})$ under Equation (1.2),
  $\dot{\gamma}^3 = -2(\gamma^1 \dot{\gamma}^2 - \gamma^2 \dot{\gamma}^1)$. Because Equation (1.2)
  carries a factor of $-2$ rather than $+\frac{1}{2}$, the displayed curve (`example13RawCurve`) has
  $\dot{\gamma}^3(1/2) = \frac{1}{2\pi}$ whereas
  $-2(\gamma^1 \dot{\gamma}^2 - \gamma^2 \dot{\gamma}^1)(1/2) = 8\pi$, so it does not satisfy
  Equation (1.2) (`not_isHorizontalOnIoo_example13RawCurve`). Scaling the first two coordinates by
  $\frac{1}{4\pi}$ gives `example13SpiralCurve`, a smooth horizontal geodesic from $(0, 0, 0)$ to
  $(0, 0, \frac{1}{4\pi})$ with $\mathcal{L}_{cc} = d_{cc}(p, q) = \frac{1}{2} >
  \frac{1}{2\sqrt{\pi}} = d_K(p, q)$; equivalently, keeping the unit-radius circle in the first two
  coordinates and scaling the third coordinate to $4\pi(t - \frac{\sin(2\pi t)}{2\pi})$ gives
  `example13UnscaledSpiralCurve`, a smooth horizontal geodesic from $(0, 0, 0)$ to $(0, 0, 4\pi)$
  with $\mathcal{L}_{cc} = d_{cc} = 2\pi > 2\sqrt{\pi} = d_K$.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Papers.arxiv_2211_04412

/-! ### 1. Horizontal Affine Line Steps and Exact Step Distance -/

/-- The unique point in $\mathbb{R}^3$ projecting to $(x_1, y_1)$ in the horizontal coordinates that
is reachable from $p$ along a Euclidean straight line tangent to the Heisenberg horizontal
distribution: $(x_1, y_1, p^3 + 2(p^2 x_1 - p^1 y_1))$. -/
def horizStepPoint (p : EuclideanSpace ℝ (Fin 3)) (x₁ y₁ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mkR3 x₁ y₁ (p 2 + 2 * (p 1 * x₁ - p 0 * y₁))

/-- Definitional unfolding of `horizStepPoint`. -/
theorem horizStepPoint_def (p : EuclideanSpace ℝ (Fin 3)) (x₁ y₁ : ℝ) :
    horizStepPoint p x₁ y₁ = mkR3 x₁ y₁ (p 2 + 2 * (p 1 * x₁ - p 0 * y₁)) := by rfl

/-- First coordinate of `horizStepPoint p x₁ y₁`. -/
@[simp, grind =] theorem horizStepPoint_apply_zero (p : EuclideanSpace ℝ (Fin 3)) (x₁ y₁ : ℝ) :
    horizStepPoint p x₁ y₁ 0 = x₁ := by rw [horizStepPoint_def, mkR3_apply_zero]

/-- Second coordinate of `horizStepPoint p x₁ y₁`. -/
@[simp, grind =] theorem horizStepPoint_apply_one (p : EuclideanSpace ℝ (Fin 3)) (x₁ y₁ : ℝ) :
    horizStepPoint p x₁ y₁ 1 = y₁ := by rw [horizStepPoint_def, mkR3_apply_one]

/-- Third coordinate of `horizStepPoint p x₁ y₁`. -/
@[simp, grind =] theorem horizStepPoint_apply_two (p : EuclideanSpace ℝ (Fin 3)) (x₁ y₁ : ℝ) :
    horizStepPoint p x₁ y₁ 2 = p 2 + 2 * (p 1 * x₁ - p 0 * y₁) := by
  rw [horizStepPoint_def, mkR3_apply_two]

/-- Taking a horizontal step from `p` to its own horizontal coordinates `(p 0, p 1)` returns `p`. -/
@[simp] theorem horizStepPoint_self (p : EuclideanSpace ℝ (Fin 3)) :
    horizStepPoint p (p 0) (p 1) = p := by
  apply r3_ext <;>
    simp only [horizStepPoint_def, mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]; ring

/-- Along a horizontal step `q = horizStepPoint p x₁ y₁`, the twisted vertical term in the Korányi
gauge vanishes identically, so `koranyiDist p (horizStepPoint p x₁ y₁)` equals the planar Euclidean
displacement `√((x₁ - p 0) ^ 2 + (y₁ - p 1) ^ 2)`. -/
theorem koranyiDist_horizStepPoint (p : EuclideanSpace ℝ (Fin 3)) (x₁ y₁ : ℝ) :
    koranyiDist p (horizStepPoint p x₁ y₁) = √((x₁ - p 0) ^ 2 + (y₁ - p 1) ^ 2) := by
  have h4 : koranyiDist p (horizStepPoint p x₁ y₁) ^ 4 =
      √((x₁ - p 0) ^ 2 + (y₁ - p 1) ^ 2) ^ 4 := by
    rw [koranyiDist_pow_four,
      show √((x₁ - p 0) ^ 2 + (y₁ - p 1) ^ 2) ^ 4 =
        (√((x₁ - p 0) ^ 2 + (y₁ - p 1) ^ 2) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by positivity)]
    simp only [horizStepPoint_apply_zero, horizStepPoint_apply_one, horizStepPoint_apply_two]
    ring
  exact (pow_left_inj₀ (koranyiDist_nonneg _ _) (Real.sqrt_nonneg _) (by norm_num : 4 ≠ 0)).mp h4

private lemma hasDerivAt_affine_coord (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) * a + s * b) (b - a) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * a) (-a) t := by
    simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const a
  have h2 : HasDerivAt (fun s : ℝ ↦ s * b) b t := by
    simpa using (hasDerivAt_id t).mul_const b
  exact (h1.add h2).congr_deriv (by ring)

/-- The affine segment `t ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁` satisfies the Heisenberg
horizontal differential equation at every `t ∈ ℝ`. -/
theorem horizontal_deriv_horizStepLine (p : EuclideanSpace ℝ (Fin 3)) (x₁ y₁ t : ℝ) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ (1 - s) • p + s • horizStepPoint p x₁ y₁
    deriv (fun s ↦ γ s 2) t =
      -2 * (γ t 0 * deriv (fun s ↦ γ s 1) t - γ t 1 * deriv (fun s ↦ γ s 0) t) := by
  intro γ
  have h0 : (fun s ↦ γ s 0) = fun s ↦ (1 - s) * p 0 + s * x₁ := by
    funext s; simp [γ]
  have h1 : (fun s ↦ γ s 1) = fun s ↦ (1 - s) * p 1 + s * y₁ := by
    funext s; simp [γ]
  have h2 : (fun s ↦ γ s 2) =
      fun s ↦ (1 - s) * p 2 + s * (p 2 + 2 * (p 1 * x₁ - p 0 * y₁)) := by
    funext s; simp [γ]
  have γt0 : γ t 0 = (1 - t) * p 0 + t * x₁ := by simp [γ]
  have γt1 : γ t 1 = (1 - t) * p 1 + t * y₁ := by simp [γ]
  rw [h0, h1, h2, γt0, γt1, (hasDerivAt_affine_coord (p 0) x₁ t).deriv,
    (hasDerivAt_affine_coord (p 1) y₁ t).deriv,
    (hasDerivAt_affine_coord (p 2) (p 2 + 2 * (p 1 * x₁ - p 0 * y₁)) t).deriv]
  ring

/-- The affine segment `t ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁` satisfies
`IsHorizontalOnIoo`. -/
theorem isHorizontalOnIoo_horizStepLine (p : EuclideanSpace ℝ (Fin 3)) (x₁ y₁ : ℝ) :
    IsHorizontalOnIoo (fun t ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁) :=
  isHorizontalOnIoo_iff.mpr fun t _ ↦ horizontal_deriv_horizStepLine p x₁ y₁ t

/-- The affine segment `t ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁` is an admissible `C¹`
horizontal curve connecting `p` to `horizStepPoint p x₁ y₁`. -/
theorem horizStepLine_mem_admissibleHorizontalSet (p : EuclideanSpace ℝ (Fin 3)) (x₁ y₁ : ℝ) :
    (fun t : ℝ ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁) ∈
      AdmissibleHorizontalSet p (horizStepPoint p x₁ y₁) := by
  have heq : (fun t : ℝ ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁) =
      euclideanLine p (horizStepPoint p x₁ y₁) :=
    funext fun t ↦ (euclideanLine_def p (horizStepPoint p x₁ y₁) t).symm
  rw [heq, mem_admissibleHorizontalSet_iff]
  exact ⟨(contDiff_euclideanLine p _).contDiffOn, euclideanLine_zero p _, euclideanLine_one p _,
    heq ▸ isHorizontalOnIoo_horizStepLine p x₁ y₁⟩

/-- The Carnot–Carathéodory length of the affine horizontal step from `p` to
`horizStepPoint p x₁ y₁` equals the Euclidean horizontal displacement
`√((x₁ - p 0) ^ 2 + (y₁ - p 1) ^ 2)`. -/
theorem ccLength_horizStepLine (p : EuclideanSpace ℝ (Fin 3)) (x₁ y₁ : ℝ) :
    ccLength (fun t : ℝ ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁) =
      √((x₁ - p 0) ^ 2 + (y₁ - p 1) ^ 2) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (1 - t) • p + t • horizStepPoint p x₁ y₁
  have h0 : (fun s ↦ γ s 0) = fun s ↦ (1 - s) * p 0 + s * x₁ := by funext s; simp [γ]
  have h1 : (fun s ↦ γ s 1) = fun s ↦ (1 - s) * p 1 + s * y₁ := by funext s; simp [γ]
  have hspd : ∀ t : ℝ,
      √((deriv (fun s ↦ γ s 0) t) ^ 2 + (deriv (fun s ↦ γ s 1) t) ^ 2) =
        √((x₁ - p 0) ^ 2 + (y₁ - p 1) ^ 2) := fun t ↦ by
    rw [h0, h1, (hasDerivAt_affine_coord (p 0) x₁ t).deriv,
      (hasDerivAt_affine_coord (p 1) y₁ t).deriv]
  change ccLength γ = _
  rw [ccLength_def]
  simp_rw [hspd]
  simp

/-- Upper bound on the Carnot–Carathéodory distance along a horizontal affine step:
`ccDistPaper p (horizStepPoint p x₁ y₁) ≤ √((x₁ - p 0) ^ 2 + (y₁ - p 1) ^ 2)`. -/
theorem ccDistPaper_horizStepPoint_le (p : EuclideanSpace ℝ (Fin 3)) (x₁ y₁ : ℝ) :
    ccDistPaper p (horizStepPoint p x₁ y₁) ≤ √((x₁ - p 0) ^ 2 + (y₁ - p 1) ^ 2) :=
  (ccDistPaper_le_ccLength (horizStepLine_mem_admissibleHorizontalSet p x₁ y₁)).trans_eq
    (ccLength_horizStepLine p x₁ y₁)

private lemma hypot_sub_le_ccDistPaper (p q : EuclideanSpace ℝ (Fin 3)) :
    √((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) ≤ ccDistPaper p q := by
  rw [ccDistPaper_def]
  refine le_csInf ((admissibleHorizontalSet_nonempty p q).image ccLength) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨hc1, h0, h1, -⟩ := mem_admissibleHorizontalSet_iff.mp hγ
  let γ_xy : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ mkR3 (γ t 0) (γ t 1) 0
  have hc1_0 : ContDiffOn ℝ 1 (fun t ↦ γ t 0) (Icc 0 1) := (contDiffOn_iff_coord.mp hc1) 0
  have hc1_1 : ContDiffOn ℝ 1 (fun t ↦ γ t 1) (Icc 0 1) := (contDiffOn_iff_coord.mp hc1) 1
  have hmem : γ_xy ∈ EuclideanConnectingSet (mkR3 (p 0) (p 1) 0) (mkR3 (q 0) (q 1) 0) := by
    rw [mem_euclideanConnectingSet_iff]
    exact ⟨contDiffOn_mkR3 hc1_0 hc1_1 contDiffOn_const, by simp [γ_xy, h0], by simp [γ_xy, h1]⟩
  have hle := norm_sub_le_euclideanCurveLength hmem
  have hnorm : ‖mkR3 (p 0) (p 1) 0 - mkR3 (q 0) (q 1) 0‖ =
      √((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) := by
    rw [mkR3_sub, norm_r3_eq_sqrt]
    simp only [mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]
    congr 1; ring
  have hlen : euclideanCurveLength γ_xy = ccLength γ := by
    rw [euclideanCurveLength_eq_integral_deriv, ccLength_def,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      restrict_Ioc_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hd0 : HasDerivAt (fun s ↦ γ s 0) (deriv (fun s ↦ γ s 0) t) t :=
      ((hc1_0.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
    have hd1 : HasDerivAt (fun s ↦ γ s 1) (deriv (fun s ↦ γ s 1) t) t :=
      ((hc1_1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
    have hd_xy : deriv γ_xy t = mkR3 (deriv (fun s ↦ γ s 0) t) (deriv (fun s ↦ γ s 1) t) 0 :=
      (hasDerivAt_mkR3 hd0 hd1 (hasDerivAt_const t (0 : ℝ))).deriv
    rw [hd_xy, norm_r3_eq_sqrt]
    simp
  rwa [hnorm, hlen] at hle

/-- Exact Carnot–Carathéodory distance along a horizontal affine step:
`ccDistPaper p (horizStepPoint p x₁ y₁) = √((x₁ - p 0) ^ 2 + (y₁ - p 1) ^ 2)`. -/
theorem ccDistPaper_horizStepPoint (p : EuclideanSpace ℝ (Fin 3)) (x₁ y₁ : ℝ) :
    ccDistPaper p (horizStepPoint p x₁ y₁) = √((x₁ - p 0) ^ 2 + (y₁ - p 1) ^ 2) :=
  le_antisymm (ccDistPaper_horizStepPoint_le p x₁ y₁) (by
    simpa using hypot_sub_le_ccDistPaper p (horizStepPoint p x₁ y₁))

/-! ### 2. Global Lower Bound `d_cc(p, q) ≤ L_K(γ)` for Arbitrary Continuous Curves -/

private def horizStepChain (p : EuclideanSpace ℝ (Fin 3))
    (η : ℝ → EuclideanSpace ℝ (Fin 3)) (N : ℕ) : ℕ → EuclideanSpace ℝ (Fin 3)
  | 0 => p
  | k + 1 =>
      horizStepPoint (horizStepChain p η N k)
        (η (((k + 1 : ℕ) : ℝ) / (N : ℝ)) 0)
        (η (((k + 1 : ℕ) : ℝ) / (N : ℝ)) 1)

private lemma horizStepChain_estimates {p : EuclideanSpace ℝ (Fin 3)}
    {η : ℝ → EuclideanSpace ℝ (Fin 3)} {L : ℝ} (hη0 : η 0 = p)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, koranyiDist (η s) (η t) ≤ L * |s - t|)
    {N : ℕ} (hN : 1 ≤ N) :
    ∀ k ≤ N,
      let tk : ℝ := (k : ℝ) / (N : ℝ)
      let Pk := horizStepChain p η N k
      Pk 0 = η tk 0 ∧
      Pk 1 = η tk 1 ∧
      ccDistPaper p Pk ≤ (k : ℝ) * (L / (N : ℝ)) ∧
      |Pk 2 - η tk 2| ≤ (k : ℝ) * (L / (N : ℝ)) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have ht_mem : ∀ m ≤ N, ((m : ℝ) / (N : ℝ)) ∈ Icc (0 : ℝ) 1 := fun m hm ↦
    ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hm)⟩
  intro k hk
  induction k with
  | zero =>
    simp [horizStepChain, hη0]
  | succ k ih =>
    obtain ⟨ih0, ih1, ih_cc, ih_z⟩ := ih (Nat.le_of_succ_le hk)
    set tk : ℝ := (k : ℝ) / (N : ℝ)
    set tk1 : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
    set Pk := horizStepChain p η N k
    have hstep_t : |tk1 - tk| = 1 / (N : ℝ) := by
      have hdiff : tk1 - tk = 1 / (N : ℝ) := by
        dsimp only [tk, tk1]
        push_cast
        ring
      rw [hdiff, abs_of_pos (by positivity)]
    have hdist_le : koranyiDist (η tk1) (η tk) ≤ L / (N : ℝ) := by
      calc koranyiDist (η tk1) (η tk)
          ≤ L * |tk1 - tk| := hlip tk1 (ht_mem (k + 1) hk) tk (ht_mem k (Nat.le_of_succ_le hk))
        _ = L * (1 / (N : ℝ)) := by rw [hstep_t]
        _ = L / (N : ℝ) := mul_one_div L (N : ℝ)
    have hcc_step : ccDistPaper Pk (horizStepChain p η N (k + 1)) ≤ L / (N : ℝ) := by
      calc ccDistPaper Pk (horizStepChain p η N (k + 1))
          ≤ √((η tk1 0 - Pk 0) ^ 2 + (η tk1 1 - Pk 1) ^ 2) :=
            ccDistPaper_horizStepPoint_le Pk (η tk1 0) (η tk1 1)
        _ = √((η tk1 0 - η tk 0) ^ 2 + (η tk1 1 - η tk 1) ^ 2) := by rw [ih0, ih1]
        _ ≤ koranyiDist (η tk1) (η tk) := hypot_sub_le_koranyiDist (η tk1) (η tk)
        _ ≤ L / (N : ℝ) := hdist_le
    have hcc_next : ccDistPaper p (horizStepChain p η N (k + 1)) ≤
        ((k + 1 : ℕ) : ℝ) * (L / (N : ℝ)) := by
      calc ccDistPaper p (horizStepChain p η N (k + 1))
          ≤ ccDistPaper p Pk + ccDistPaper Pk (horizStepChain p η N (k + 1)) :=
            ccDistPaper_triangle p Pk _
        _ ≤ (k : ℝ) * (L / (N : ℝ)) + L / (N : ℝ) := add_le_add ih_cc hcc_step
        _ = ((k + 1 : ℕ) : ℝ) * (L / (N : ℝ)) := by push_cast; ring
    have hz_eq : horizStepChain p η N (k + 1) 2 - η tk1 2 =
        (Pk 2 - η tk 2) -
          (η tk1 2 - η tk 2 + 2 * (η tk1 1 * η tk 0 - η tk1 0 * η tk 1)) := by
      dsimp only [horizStepChain]
      rw [horizStepPoint_apply_two]
      change (Pk 2 + 2 * (Pk 1 * η tk1 0 - Pk 0 * η tk1 1)) - η tk1 2 = _
      rw [ih0, ih1]
      ring
    have hz_step : |η tk1 2 - η tk 2 + 2 * (η tk1 1 * η tk 0 - η tk1 0 * η tk 1)| ≤
        (L / (N : ℝ)) ^ 2 := by
      calc |η tk1 2 - η tk 2 + 2 * (η tk1 1 * η tk 0 - η tk1 0 * η tk 1)|
          ≤ koranyiDist (η tk1) (η tk) ^ 2 := abs_vertical_le_sq_koranyiDist (η tk1) (η tk)
        _ ≤ (L / (N : ℝ)) ^ 2 := pow_le_pow_left₀ (koranyiDist_nonneg _ _) hdist_le 2
    have hz_next : |horizStepChain p η N (k + 1) 2 - η tk1 2| ≤
        ((k + 1 : ℕ) : ℝ) * (L / (N : ℝ)) ^ 2 := by
      rw [hz_eq]
      calc |(Pk 2 - η tk 2) -
              (η tk1 2 - η tk 2 + 2 * (η tk1 1 * η tk 0 - η tk1 0 * η tk 1))|
          ≤ |Pk 2 - η tk 2| +
              |η tk1 2 - η tk 2 + 2 * (η tk1 1 * η tk 0 - η tk1 0 * η tk 1)| :=
            abs_sub _ _
        _ ≤ (k : ℝ) * (L / (N : ℝ)) ^ 2 + (L / (N : ℝ)) ^ 2 := add_le_add ih_z hz_step
        _ = ((k + 1 : ℕ) : ℝ) * (L / (N : ℝ)) ^ 2 := by push_cast; ring
    exact ⟨by simp [horizStepChain, tk1], by simp [horizStepChain, tk1], hcc_next, hz_next⟩

private lemma le_of_forall_le_add_sqrt_div {d L : ℝ}
    (hbound : ∀ N : ℕ, 1 ≤ N → d ≤ L + √(Real.pi * (L ^ 2 / (N : ℝ)))) : d ≤ L := by
  by_contra hlt
  have hε : 0 < d - L := sub_pos.mpr (not_le.mp hlt)
  have hε2 : 0 < (d - L) ^ 2 := sq_pos_of_pos hε
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.pi * L ^ 2 / (d - L) ^ 2)
  let N : ℕ := m + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le m)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hltN : Real.pi * L ^ 2 / (d - L) ^ 2 < (N : ℝ) :=
    hm.trans (by exact_mod_cast Nat.lt_succ_self m)
  have hmul_lt : Real.pi * L ^ 2 < (N : ℝ) * (d - L) ^ 2 := (div_lt_iff₀ hε2).mp hltN
  have hle_sqrt : d - L ≤ √(Real.pi * (L ^ 2 / (N : ℝ))) := by linarith [hbound N hN1]
  have hsq_le : (d - L) ^ 2 ≤ Real.pi * (L ^ 2 / (N : ℝ)) := by
    calc (d - L) ^ 2
        ≤ √(Real.pi * (L ^ 2 / (N : ℝ))) ^ 2 := pow_le_pow_left₀ hε.le hle_sqrt 2
      _ = Real.pi * (L ^ 2 / (N : ℝ)) := Real.sq_sqrt (by positivity)
  have hmul_le : (N : ℝ) * (d - L) ^ 2 ≤ Real.pi * L ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hsq_le hN_pos.le
    have hrhs : (N : ℝ) * (Real.pi * (L ^ 2 / (N : ℝ))) = Real.pi * L ^ 2 := by
      field_simp [hN_pos.ne']
    rwa [hrhs] at h
  linarith

/-- Global intrinsic lower bound: for every continuous curve `γ : [0, 1] → ℝ³` connecting `p` to
`q` (`γ ∈ ContinuousConnectingSet p q`), the Carnot–Carathéodory distance `ccDistPaper p q` never
exceeds the extended Korányi length `koranyiELength γ`. -/
theorem ofReal_ccDistPaper_le_koranyiELength {p q : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : γ ∈ ContinuousConnectingSet p q) :
    ENNReal.ofReal (ccDistPaper p q) ≤ koranyiELength γ := by
  rcases eq_or_ne (koranyiELength γ) ⊤ with htop | hne_top
  · rw [htop]; exact le_top
  · obtain ⟨hcont, hγ0, hγ1⟩ := mem_continuousConnectingSet_iff.mp hγ
    let γK : ℝ → HeisenbergKoranyi := toHeisenbergKoranyi ∘ γ
    have hcurveK : IsCurveOn γK 0 1 :=
      isCurveOn_iff.mpr ⟨zero_le_one, continuousOn_toHeisenbergKoranyi_comp_iff.mpr hcont⟩
    have hlenK_eq : curveELengthOn γK 0 1 = koranyiELength γ := by
      rw [curveELengthOn_eq_eVariationOn zero_le_one, ← koranyiELength_def]
    have hfinK : curveELengthOn γK 0 1 < ⊤ := hlenK_eq ▸ hne_top.lt_top
    obtain ⟨γ_tilde, _, ht0, ht1, _, _, hlipK⟩ :=
      exists_lipschitz_reparametrization hcurveK hfinK
    let η : ℝ → EuclideanSpace ℝ (Fin 3) := ofHeisenbergKoranyi ∘ γ_tilde
    let L : ℝ := koranyiLength γ
    have hL_eq : (curveELengthOn γK 0 1).toReal = L := by
      rw [hlenK_eq, ← koranyiLength_def]
    have hη0 : η 0 = p := by
      change ofHeisenbergKoranyi (γ_tilde 0) = p
      rw [ht0]
      simpa [γK] using hγ0
    have hη1 : η 1 = q := by
      change ofHeisenbergKoranyi (γ_tilde 1) = q
      rw [ht1]
      simpa [γK] using hγ1
    have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        koranyiDist (η s) (η t) ≤ L * |s - t| := fun s hs t ht ↦ by
      have hd := hlipK s hs t ht
      rwa [dist_heisenbergKoranyi_def, hL_eq] at hd
    have hN_bound : ∀ N : ℕ, 1 ≤ N →
        ccDistPaper p q ≤ L + √(Real.pi * (L ^ 2 / (N : ℝ))) := by
      intro N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      obtain ⟨hPN0, hPN1, hPN_cc, hPN_z⟩ := horizStepChain_estimates hη0 hlip hN N le_rfl
      have htN : (N : ℝ) / (N : ℝ) = 1 := div_self hN_ne
      rw [htN, hη1] at hPN0 hPN1 hPN_z
      set PN := horizStepChain p η N N
      have hcc1 : ccDistPaper p PN ≤ L :=
        hPN_cc.trans_eq (mul_div_cancel₀ L hN_ne)
      have hz_le : |q 2 - PN 2| ≤ L ^ 2 / (N : ℝ) := by
        rw [abs_sub_comm]
        refine hPN_z.trans_eq ?_
        field_simp [hN_ne]
      have hcc2 : ccDistPaper PN q ≤ √(Real.pi * (L ^ 2 / (N : ℝ))) := by
        have hPN_mk : PN = mkR3 (q 0) (q 1) (PN 2) := by
          rw [← hPN0, ← hPN1, mkR3_eta]
        have hvert : ccDistPaper PN q = √(Real.pi * |q 2 - PN 2|) := by
          have hv := ccDistPaper_vertical (q 0) (q 1) (PN 2) (q 2)
          rwa [← hPN_mk, mkR3_eta] at hv
        rw [hvert]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hz_le Real.pi_pos.le)
      exact (ccDistPaper_triangle p PN q).trans (add_le_add hcc1 hcc2)
    have hle_L : ccDistPaper p q ≤ L := le_of_forall_le_add_sqrt_div hN_bound
    calc ENNReal.ofReal (ccDistPaper p q)
        ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal hle_L
      _ = koranyiELength γ := by
        dsimp only [L]
        rw [koranyiLength_def, ENNReal.ofReal_toReal hne_top]

/-- Real-valued global lower bound: for every continuous curve `γ ∈ ContinuousConnectingSet p q`
of finite Korányi length (`koranyiELength γ ≠ ⊤`), `ccDistPaper p q ≤ koranyiLength γ`. -/
theorem ccDistPaper_le_koranyiLength {p q : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : γ ∈ ContinuousConnectingSet p q)
    (hfin : koranyiELength γ ≠ ⊤) : ccDistPaper p q ≤ koranyiLength γ := by
  rw [koranyiLength_def, ← ENNReal.toReal_ofReal (ccDistPaper_nonneg p q)]
  exact ENNReal.toReal_mono hfin (ofReal_ccDistPaper_le_koranyiELength hγ)

/-- Taking the infimum over all continuous connecting curves in `ContinuousConnectingSet p q`
preserves the lower bound `ENNReal.ofReal (ccDistPaper p q) ≤ ⨅ γ ∈ ..., koranyiELength γ`. -/
theorem ofReal_ccDistPaper_le_iInf_koranyiELength (p q : EuclideanSpace ℝ (Fin 3)) :
    ENNReal.ofReal (ccDistPaper p q) ≤
      ⨅ γ ∈ ContinuousConnectingSet p q, koranyiELength γ :=
  le_iInf₂ fun _ hγ ↦ ofReal_ccDistPaper_le_koranyiELength hγ

/-! ### 3. Explicit Circular Spiral Geodesics Along Vertical Fibers -/

private lemma hasDerivAt_two_pi_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
  simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)

private lemma hasDerivAt_one_sub_cos_two_pi (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - Real.cos (2 * Real.pi * s))
      (2 * Real.pi * Real.sin (2 * Real.pi * t)) t := by
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
      (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t :=
    (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t (hasDerivAt_two_pi_mul t)
  exact ((hasDerivAt_const t (1 : ℝ)).sub hcos).congr_deriv (by ring)

private lemma hasDerivAt_sin_two_pi (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
      (2 * Real.pi * Real.cos (2 * Real.pi * t)) t :=
  ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t (hasDerivAt_two_pi_mul t)).congr_deriv (by ring)

private lemma hasDerivAt_sub_sin_div_two_pi (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s - Real.sin (2 * Real.pi * s) / (2 * Real.pi))
      (1 - Real.cos (2 * Real.pi * t)) t := by
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  exact ((hasDerivAt_id t).sub ((hasDerivAt_sin_two_pi t).div_const (2 * Real.pi))).congr_deriv
    (by field_simp [h2pi])

private lemma one_lt_sqrt_pi : 1 < √Real.pi := by
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one hpi

/-- Explicit horizontal circular spiral curve from `(0, 0, 0)` to `(0, 0, z)` (`0 ≤ z`):
`t ↦ (r(1 - cos(2πt)), r sin(2πt), z(t - sin(2πt)/(2π)))` with `r = √(z / (4π))`. -/
def verticalOriginSpiral (z : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let r := √(z / (4 * Real.pi))
  mkR3 (r * (1 - Real.cos (2 * Real.pi * t)))
    (r * Real.sin (2 * Real.pi * t))
    (z * (t - Real.sin (2 * Real.pi * t) / (2 * Real.pi)))

/-- Definitional unfolding of `verticalOriginSpiral`. -/
theorem verticalOriginSpiral_def (z t : ℝ) :
    verticalOriginSpiral z t =
      let r := √(z / (4 * Real.pi))
      mkR3 (r * (1 - Real.cos (2 * Real.pi * t)))
        (r * Real.sin (2 * Real.pi * t))
        (z * (t - Real.sin (2 * Real.pi * t) / (2 * Real.pi))) := by rfl
/-- First coordinate of `verticalOriginSpiral z t`. -/
@[simp, grind =] theorem verticalOriginSpiral_apply_zero (z t : ℝ) :
    verticalOriginSpiral z t 0 = √(z / (4 * Real.pi)) * (1 - Real.cos (2 * Real.pi * t)) := by
  rw [verticalOriginSpiral_def, mkR3_apply_zero]
/-- Second coordinate of `verticalOriginSpiral z t`. -/
@[simp, grind =] theorem verticalOriginSpiral_apply_one (z t : ℝ) :
    verticalOriginSpiral z t 1 = √(z / (4 * Real.pi)) * Real.sin (2 * Real.pi * t) := by
  rw [verticalOriginSpiral_def, mkR3_apply_one]
/-- Third coordinate of `verticalOriginSpiral z t`. -/
@[simp, grind =] theorem verticalOriginSpiral_apply_two (z t : ℝ) :
    verticalOriginSpiral z t 2 = z * (t - Real.sin (2 * Real.pi * t) / (2 * Real.pi)) := by
  rw [verticalOriginSpiral_def, mkR3_apply_two]
/-- `verticalOriginSpiral z` starts at the origin `0` at `t = 0`. -/
@[simp, grind =] theorem verticalOriginSpiral_zero (z : ℝ) : verticalOriginSpiral z 0 = 0 := by
  apply r3_ext <;> simp [verticalOriginSpiral_def]
/-- `verticalOriginSpiral z` reaches `mkR3 0 0 z` at `t = 1`. -/
@[simp, grind =] theorem verticalOriginSpiral_one (z : ℝ) :
    verticalOriginSpiral z 1 = mkR3 0 0 z := by
  apply r3_ext <;> simp [verticalOriginSpiral_def]
/-- At `z = 0`, `verticalOriginSpiral 0` is identically the constant zero curve. -/
theorem verticalOriginSpiral_zero_height (t : ℝ) : verticalOriginSpiral 0 t = 0 := by
  apply r3_ext <;> simp [verticalOriginSpiral_def]
/-- `verticalOriginSpiral z` is globally `C^n` smooth for every `n : ℕ∞ω` (in particular `C^∞`). -/
theorem contDiff_verticalOriginSpiral {n : ℕ∞ω} (z : ℝ) :
    ContDiff ℝ n (verticalOriginSpiral z) := by apply contDiff_mkR3 <;> fun_prop

private lemma deriv_coords_verticalOriginSpiral (z t : ℝ) :
    let r := √(z / (4 * Real.pi))
    deriv (fun s ↦ verticalOriginSpiral z s 0) t =
      2 * Real.pi * r * Real.sin (2 * Real.pi * t) ∧
    deriv (fun s ↦ verticalOriginSpiral z s 1) t =
      2 * Real.pi * r * Real.cos (2 * Real.pi * t) ∧
    deriv (fun s ↦ verticalOriginSpiral z s 2) t =
      z * (1 - Real.cos (2 * Real.pi * t)) := by
  intro r
  have hf0 : (fun s ↦ verticalOriginSpiral z s 0) =
      fun s ↦ r * (1 - Real.cos (2 * Real.pi * s)) :=
    funext fun s ↦ verticalOriginSpiral_apply_zero z s
  have hf1 : (fun s ↦ verticalOriginSpiral z s 1) =
      fun s ↦ r * Real.sin (2 * Real.pi * s) :=
    funext fun s ↦ verticalOriginSpiral_apply_one z s
  have hf2 : (fun s ↦ verticalOriginSpiral z s 2) =
      fun s ↦ z * (s - Real.sin (2 * Real.pi * s) / (2 * Real.pi)) :=
    funext fun s ↦ verticalOriginSpiral_apply_two z s
  rw [hf0, hf1, hf2]
  exact ⟨(((hasDerivAt_one_sub_cos_two_pi t).const_mul r).congr_deriv (by ring)).deriv,
    (((hasDerivAt_sin_two_pi t).const_mul r).congr_deriv (by ring)).deriv,
    ((hasDerivAt_sub_sin_div_two_pi t).const_mul z).deriv⟩

private lemma speed_deriv_verticalOriginSpiral {z : ℝ} (hz : 0 ≤ z) (t : ℝ) :
    √((deriv (fun s ↦ verticalOriginSpiral z s 0) t) ^ 2 +
        (deriv (fun s ↦ verticalOriginSpiral z s 1) t) ^ 2) = √(Real.pi * z) := by
  obtain ⟨hd0, hd1, -⟩ := deriv_coords_verticalOriginSpiral z t
  set r : ℝ := √(z / (4 * Real.pi))
  have h4pi_ne : (4 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hr_sq : 4 * Real.pi * r ^ 2 = z := by
    dsimp only [r]; rw [Real.sq_sqrt (by positivity)]; field_simp [h4pi_ne]
  have htrig := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  rw [hd0, hd1]; congr 1
  calc (2 * Real.pi * r * Real.sin (2 * Real.pi * t)) ^ 2 +
        (2 * Real.pi * r * Real.cos (2 * Real.pi * t)) ^ 2
      = Real.pi * (4 * Real.pi * r ^ 2) *
          (Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2) := by ring
    _ = Real.pi * z := by rw [hr_sq, htrig, mul_one]

/-- For `0 ≤ z`, `verticalOriginSpiral z` satisfies the Heisenberg horizontal ODE at every
`t ∈ ℝ`. -/
theorem horizontal_deriv_verticalOriginSpiral {z : ℝ} (hz : 0 ≤ z) (t : ℝ) :
    deriv (fun s ↦ verticalOriginSpiral z s 2) t =
      -2 * (verticalOriginSpiral z t 0 * deriv (fun s ↦ verticalOriginSpiral z s 1) t -
        verticalOriginSpiral z t 1 * deriv (fun s ↦ verticalOriginSpiral z s 0) t) := by
  obtain ⟨hd0, hd1, hd2⟩ := deriv_coords_verticalOriginSpiral z t
  set r : ℝ := √(z / (4 * Real.pi))
  have h4pi_ne : (4 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hr_sq : 4 * Real.pi * r ^ 2 = z := by
    dsimp only [r]; rw [Real.sq_sqrt (by positivity)]; field_simp [h4pi_ne]
  have htrig := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  rw [hd2, hd1, hd0, verticalOriginSpiral_apply_zero, verticalOriginSpiral_apply_one]
  change z * (1 - Real.cos (2 * Real.pi * t)) =
    -2 * ((r * (1 - Real.cos (2 * Real.pi * t))) *
        (2 * Real.pi * r * Real.cos (2 * Real.pi * t)) -
      (r * Real.sin (2 * Real.pi * t)) * (2 * Real.pi * r * Real.sin (2 * Real.pi * t)))
  calc z * (1 - Real.cos (2 * Real.pi * t))
      = (4 * Real.pi * r ^ 2) *
          (Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2 -
            Real.cos (2 * Real.pi * t)) := by rw [hr_sq, htrig]
    _ = -2 * ((r * (1 - Real.cos (2 * Real.pi * t))) *
            (2 * Real.pi * r * Real.cos (2 * Real.pi * t)) -
          (r * Real.sin (2 * Real.pi * t)) *
            (2 * Real.pi * r * Real.sin (2 * Real.pi * t))) := by ring

/-- For `0 ≤ z`, `verticalOriginSpiral z` satisfies `IsHorizontalOnIoo`. -/
theorem isHorizontalOnIoo_verticalOriginSpiral {z : ℝ} (hz : 0 ≤ z) :
    IsHorizontalOnIoo (verticalOriginSpiral z) :=
  isHorizontalOnIoo_iff.mpr fun t _ ↦ horizontal_deriv_verticalOriginSpiral hz t

/-- For `0 ≤ z`, `verticalOriginSpiral z` belongs to `AdmissibleHorizontalSet 0 (mkR3 0 0 z)`. -/
theorem verticalOriginSpiral_mem_admissibleHorizontalSet {z : ℝ} (hz : 0 ≤ z) :
    verticalOriginSpiral z ∈ AdmissibleHorizontalSet 0 (mkR3 0 0 z) :=
  mem_admissibleHorizontalSet_iff.mpr
    ⟨(contDiff_verticalOriginSpiral z).contDiffOn, verticalOriginSpiral_zero z,
      verticalOriginSpiral_one z, isHorizontalOnIoo_verticalOriginSpiral hz⟩

/-- For every `z : ℝ`, `verticalOriginSpiral z` belongs to
`ContinuousConnectingSet 0 (mkR3 0 0 z)`. -/
theorem verticalOriginSpiral_mem_continuousConnectingSet (z : ℝ) :
    verticalOriginSpiral z ∈ ContinuousConnectingSet 0 (mkR3 0 0 z) :=
  mem_continuousConnectingSet_iff.mpr
    ⟨(contDiff_verticalOriginSpiral (n := 0) z).continuous.continuousOn,
      verticalOriginSpiral_zero z, verticalOriginSpiral_one z⟩

/-- For `0 ≤ z` and `t ∈ [0, 1]`, `verticalOriginSpiral z` has constant horizontal speed
`√(π * z)`. -/
theorem ccSpeed_verticalOriginSpiral {z : ℝ} (hz : 0 ≤ z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ccSpeed (verticalOriginSpiral z) t = √(Real.pi * z) := by
  rw [ccSpeed_eq_of_contDiff (contDiff_verticalOriginSpiral z) ht]
  exact speed_deriv_verticalOriginSpiral hz t

/-- For `0 ≤ z`, `ccLength (verticalOriginSpiral z) = √(π * z)`. -/
theorem ccLength_verticalOriginSpiral {z : ℝ} (hz : 0 ≤ z) :
    ccLength (verticalOriginSpiral z) = √(Real.pi * z) := by
  rw [ccLength_def]; simp_rw [speed_deriv_verticalOriginSpiral hz]; simp

/-- For `0 ≤ z`, the Carnot–Carathéodory distance from `0` to `(0, 0, z)` equals `√(π * z)`. -/
theorem ccDistPaper_origin_vertical {z : ℝ} (hz : 0 ≤ z) :
    ccDistPaper 0 (mkR3 0 0 z) = √(Real.pi * z) := by
  rw [← mkR3_zero, ccDistPaper_vertical, sub_zero, abs_of_nonneg hz]

/-- For `0 ≤ z`, `verticalOriginSpiral z` achieves the minimal Carnot–Carathéodory length
`ccDistPaper 0 (mkR3 0 0 z)`. -/
theorem ccLength_verticalOriginSpiral_eq_ccDistPaper {z : ℝ} (hz : 0 ≤ z) :
    ccLength (verticalOriginSpiral z) = ccDistPaper 0 (mkR3 0 0 z) := by
  rw [ccLength_verticalOriginSpiral hz, ccDistPaper_origin_vertical hz]

/-- For `0 ≤ z`, the Korányi distance from `0` to `(0, 0, z)` equals `√z`. -/
theorem koranyiDist_origin_vertical {z : ℝ} (hz : 0 ≤ z) :
    koranyiDist 0 (mkR3 0 0 z) = √z := by
  rw [← mkR3_zero, koranyiDist_vertical, zero_sub, abs_neg, abs_of_nonneg hz]

/-- For every strictly positive vertical height `0 < z`, the Korányi distance from `0` to
`(0, 0, z)` is strictly smaller than the Carnot–Carathéodory length of `verticalOriginSpiral z`. -/
theorem koranyiDist_lt_ccLength_verticalOriginSpiral {z : ℝ} (hz : 0 < z) :
    koranyiDist 0 (mkR3 0 0 z) < ccLength (verticalOriginSpiral z) := by
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  rw [koranyiDist_origin_vertical hz.le, ccLength_verticalOriginSpiral hz.le]
  exact Real.sqrt_lt_sqrt hz.le (by nlinarith)

/-! ### 4. Vertical Spiral Curves for the Introductory Non-Length-Space Example -/

/-- The curve `t ↦ (1 - cos(2πt), sin(2πt), (1 / (4π)) * (t - sin(2πt) / (2π)))` displayed
verbatim in the introductory vertical geodesic example. -/
def example13RawCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mkR3 (1 - Real.cos (2 * Real.pi * t))
    (Real.sin (2 * Real.pi * t))
    ((1 / (4 * Real.pi)) * (t - Real.sin (2 * Real.pi * t) / (2 * Real.pi)))

/-- Definitional unfolding of `example13RawCurve`. -/
theorem example13RawCurve_def (t : ℝ) :
    example13RawCurve t =
      mkR3 (1 - Real.cos (2 * Real.pi * t))
        (Real.sin (2 * Real.pi * t))
        ((1 / (4 * Real.pi)) * (t - Real.sin (2 * Real.pi * t) / (2 * Real.pi))) := by rfl
/-- First coordinate of `example13RawCurve t`. -/
@[simp, grind =] theorem example13RawCurve_apply_zero (t : ℝ) :
    example13RawCurve t 0 = 1 - Real.cos (2 * Real.pi * t) := by
  rw [example13RawCurve_def, mkR3_apply_zero]
/-- Second coordinate of `example13RawCurve t`. -/
@[simp, grind =] theorem example13RawCurve_apply_one (t : ℝ) :
    example13RawCurve t 1 = Real.sin (2 * Real.pi * t) := by
  rw [example13RawCurve_def, mkR3_apply_one]
/-- Third coordinate of `example13RawCurve t`. -/
theorem example13RawCurve_apply_two (t : ℝ) :
    example13RawCurve t 2 =
      (1 / (4 * Real.pi)) * (t - Real.sin (2 * Real.pi * t) / (2 * Real.pi)) := by
  rw [example13RawCurve_def, mkR3_apply_two]
/-- `example13RawCurve` starts at `(0, 0, 0)` at `t = 0`. -/
theorem example13RawCurve_zero : example13RawCurve 0 = mkR3 0 0 0 := by
  apply r3_ext <;> simp [example13RawCurve_def]
/-- `example13RawCurve` arrives at `(0, 0, 1 / (4π))` at `t = 1`. -/
theorem example13RawCurve_one : example13RawCurve 1 = mkR3 0 0 (1 / (4 * Real.pi)) := by
  apply r3_ext <;> simp [example13RawCurve_def]
/-- `example13RawCurve` is `C^n` smooth for every `n : ℕ∞ω`. -/
theorem contDiff_example13RawCurve {n : ℕ∞ω} : ContDiff ℝ n example13RawCurve := by
  apply contDiff_mkR3 <;> fun_prop

/-- Under the contact horizontal distribution $\dot{\gamma}^3 = -2(\gamma^1 \dot{\gamma}^2 -
\gamma^2 \dot{\gamma}^1)$, `example13RawCurve` is not horizontal on `(0, 1)`: at `t = 1 / 2`,
its vertical derivative is `1 / (2π)` whereas `-2(γ^1 γ̇^2 - γ^2 γ̇^1)` equals `8π`. -/
theorem not_isHorizontalOnIoo_example13RawCurve : ¬ IsHorizontalOnIoo example13RawCurve := by
  intro hhor
  have hmem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have h := isHorizontalOnIoo_iff.mp hhor (1 / 2) hmem
  have hd0 : deriv (fun s ↦ example13RawCurve s 0) (1 / 2) = 0 := by
    have hd := (hasDerivAt_one_sub_cos_two_pi (1 / 2)).deriv
    have heq : (fun s ↦ example13RawCurve s 0) = fun s ↦ 1 - Real.cos (2 * Real.pi * s) :=
      funext example13RawCurve_apply_zero
    rw [heq, hd, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi, mul_zero]
  have hd1 : deriv (fun s ↦ example13RawCurve s 1) (1 / 2) = -2 * Real.pi := by
    have hd := (hasDerivAt_sin_two_pi (1 / 2)).deriv
    have heq : (fun s ↦ example13RawCurve s 1) = fun s ↦ Real.sin (2 * Real.pi * s) :=
      funext example13RawCurve_apply_one
    rw [heq, hd, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]; ring
  have hd2 : deriv (fun s ↦ example13RawCurve s 2) (1 / 2) = 1 / (2 * Real.pi) := by
    have hd := ((hasDerivAt_sub_sin_div_two_pi (1 / 2)).const_mul (1 / (4 * Real.pi))).deriv
    have heq : (fun s ↦ example13RawCurve s 2) =
        fun s ↦ (1 / (4 * Real.pi)) * (s - Real.sin (2 * Real.pi * s) / (2 * Real.pi)) :=
      funext example13RawCurve_apply_two
    rw [heq, hd, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; ring
  have hc0 : example13RawCurve (1 / 2) 0 = 2 := by
    rw [example13RawCurve_apply_zero, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
      Real.cos_pi]; norm_num
  have hc1 : example13RawCurve (1 / 2) 1 = 0 := by
    rw [example13RawCurve_apply_one, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
      Real.sin_pi]
  rw [hd0, hd1, hd2, hc0, hc1] at h
  have hpi_ne : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hmul : (1 : ℝ) = 16 * Real.pi ^ 2 := by
    have h' := congrArg (fun x ↦ (2 * Real.pi) * x) h
    dsimp only at h'; field_simp [hpi_ne] at h'; linarith
  nlinarith [Real.two_le_pi]

/-- `example13RawCurve` does not belong to
`AdmissibleHorizontalSet (mkR3 0 0 0) (mkR3 0 0 (1 / (4 * Real.pi)))`. -/
theorem example13RawCurve_not_mem_admissibleHorizontalSet :
    example13RawCurve ∉ AdmissibleHorizontalSet (mkR3 0 0 0) (mkR3 0 0 (1 / (4 * Real.pi))) := by
  rw [mem_admissibleHorizontalSet_iff]; rintro ⟨_, _, _, hhor⟩
  exact not_isHorizontalOnIoo_example13RawCurve hhor

/-- The horizontal velocity integral `ccLength example13RawCurve` equals `2π`. -/
theorem ccLength_example13RawCurve : ccLength example13RawCurve = 2 * Real.pi := by
  have hf0 : (fun s ↦ example13RawCurve s 0) = fun s ↦ 1 - Real.cos (2 * Real.pi * s) :=
    funext example13RawCurve_apply_zero
  have hf1 : (fun s ↦ example13RawCurve s 1) = fun s ↦ Real.sin (2 * Real.pi * s) :=
    funext example13RawCurve_apply_one
  have hspd : ∀ t : ℝ,
      √((deriv (fun s ↦ example13RawCurve s 0) t) ^ 2 +
          (deriv (fun s ↦ example13RawCurve s 1) t) ^ 2) = 2 * Real.pi := fun t ↦ by
    rw [hf0, hf1, (hasDerivAt_one_sub_cos_two_pi t).deriv, (hasDerivAt_sin_two_pi t).deriv,
      show (2 * Real.pi * Real.sin (2 * Real.pi * t)) ^ 2 +
          (2 * Real.pi * Real.cos (2 * Real.pi * t)) ^ 2 =
        (2 * Real.pi) ^ 2 * (Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2)
        by ring,
      Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq (by positivity)]
  rw [ccLength_def]; simp_rw [hspd]; simp

/-- Horizontal circular spiral geodesic connecting `(0, 0, 0)` to `(0, 0, 1 / (4π))`, obtained by
rescaling the horizontal coordinates by `1 / (4π)`. -/
def example13SpiralCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mkR3 ((1 - Real.cos (2 * Real.pi * t)) / (4 * Real.pi))
    (Real.sin (2 * Real.pi * t) / (4 * Real.pi))
    ((1 / (4 * Real.pi)) * (t - Real.sin (2 * Real.pi * t) / (2 * Real.pi)))
/-- Definitional unfolding of `example13SpiralCurve`. -/
theorem example13SpiralCurve_def (t : ℝ) :
    example13SpiralCurve t =
      mkR3 ((1 - Real.cos (2 * Real.pi * t)) / (4 * Real.pi))
        (Real.sin (2 * Real.pi * t) / (4 * Real.pi))
        ((1 / (4 * Real.pi)) * (t - Real.sin (2 * Real.pi * t) / (2 * Real.pi))) := by rfl
/-- `example13SpiralCurve` coincides with `verticalOriginSpiral (1 / (4 * Real.pi))`. -/
theorem example13SpiralCurve_eq_verticalOriginSpiral :
    example13SpiralCurve = verticalOriginSpiral (1 / (4 * Real.pi)) := by
  have hr : √((1 / (4 * Real.pi)) / (4 * Real.pi)) = 1 / (4 * Real.pi) := by
    rw [show (1 / (4 * Real.pi)) / (4 * Real.pi) = (1 / (4 * Real.pi)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  funext t
  apply r3_ext <;> simp only [example13SpiralCurve_def, verticalOriginSpiral_def, mkR3_apply_zero,
    mkR3_apply_one, mkR3_apply_two, hr] <;> ring
/-- `example13SpiralCurve` starts at `(0, 0, 0)` at `t = 0`. -/
theorem example13SpiralCurve_zero : example13SpiralCurve 0 = mkR3 0 0 0 := by
  rw [example13SpiralCurve_eq_verticalOriginSpiral, verticalOriginSpiral_zero, mkR3_zero]
/-- `example13SpiralCurve` arrives at `(0, 0, 1 / (4π))` at `t = 1`. -/
theorem example13SpiralCurve_one : example13SpiralCurve 1 = mkR3 0 0 (1 / (4 * Real.pi)) := by
  rw [example13SpiralCurve_eq_verticalOriginSpiral, verticalOriginSpiral_one]
/-- `example13SpiralCurve` is `C^n` smooth for every `n : ℕ∞ω`. -/
theorem contDiff_example13SpiralCurve {n : ℕ∞ω} : ContDiff ℝ n example13SpiralCurve := by
  rw [example13SpiralCurve_eq_verticalOriginSpiral]; exact contDiff_verticalOriginSpiral _
/-- `example13SpiralCurve` satisfies the Heisenberg horizontal ODE on `(0, 1)`. -/
theorem isHorizontalOnIoo_example13SpiralCurve : IsHorizontalOnIoo example13SpiralCurve := by
  rw [example13SpiralCurve_eq_verticalOriginSpiral]
  exact isHorizontalOnIoo_verticalOriginSpiral (by positivity)
/-- `example13SpiralCurve` belongs to
`AdmissibleHorizontalSet (mkR3 0 0 0) (mkR3 0 0 (1 / (4 * Real.pi)))`. -/
theorem example13SpiralCurve_mem_admissibleHorizontalSet :
    example13SpiralCurve ∈
      AdmissibleHorizontalSet (mkR3 0 0 0) (mkR3 0 0 (1 / (4 * Real.pi))) := by
  rw [mkR3_zero, example13SpiralCurve_eq_verticalOriginSpiral]
  exact verticalOriginSpiral_mem_admissibleHorizontalSet (by positivity)

/-- The Carnot–Carathéodory length of `example13SpiralCurve` equals `1 / 2`. -/
theorem ccLength_example13SpiralCurve : ccLength example13SpiralCurve = 1 / 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [example13SpiralCurve_eq_verticalOriginSpiral,
    ccLength_verticalOriginSpiral (by positivity),
    show Real.pi * (1 / (4 * Real.pi)) = (1 / 2 : ℝ) ^ 2 by field_simp [hpi]; ring,
    Real.sqrt_sq (by norm_num)]
/-- The Carnot–Carathéodory distance between `(0, 0, 0)` and `(0, 0, 1 / (4π))` equals `1 / 2`. -/
theorem ccDistPaper_example13 :
    ccDistPaper (mkR3 0 0 0) (mkR3 0 0 (1 / (4 * Real.pi))) = 1 / 2 := by
  rw [mkR3_zero, ← ccLength_verticalOriginSpiral_eq_ccDistPaper (by positivity),
    ← example13SpiralCurve_eq_verticalOriginSpiral, ccLength_example13SpiralCurve]
/-- The Korányi distance between `(0, 0, 0)` and `(0, 0, 1 / (4π))` equals `1 / (2 * √π)`. -/
theorem koranyiDist_example13 :
    koranyiDist (mkR3 0 0 0) (mkR3 0 0 (1 / (4 * Real.pi))) = 1 / (2 * √Real.pi) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq : 1 / (4 * Real.pi) = (1 / (2 * √Real.pi)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hpi_pos.le]; ring
  rw [mkR3_zero, koranyiDist_origin_vertical (by positivity), hsq, Real.sqrt_sq (by positivity)]
/-- Strict length gap for `(0, 0, 0)` and `(0, 0, 1 / (4π))`: the Korányi distance `1 / (2√π)` is
strictly smaller than `ccLength example13SpiralCurve = 1 / 2`. -/
theorem koranyiDist_lt_ccLength_example13SpiralCurve :
    koranyiDist (mkR3 0 0 0) (mkR3 0 0 (1 / (4 * Real.pi))) < ccLength example13SpiralCurve := by
  rw [koranyiDist_example13, ccLength_example13SpiralCurve,
    div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith [one_lt_sqrt_pi]

/-- Every continuous curve `γ ∈ ContinuousConnectingSet (mkR3 0 0 0) (mkR3 0 0 (1 / (4π)))` has
extended Korányi length strictly greater than the Korányi distance between its endpoints. -/
theorem koranyiDist_lt_koranyiELength_example13 {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : γ ∈ ContinuousConnectingSet (mkR3 0 0 0) (mkR3 0 0 (1 / (4 * Real.pi)))) :
    ENNReal.ofReal (koranyiDist (mkR3 0 0 0) (mkR3 0 0 (1 / (4 * Real.pi)))) <
      koranyiELength γ := by
  have hlt : ENNReal.ofReal (koranyiDist (mkR3 0 0 0) (mkR3 0 0 (1 / (4 * Real.pi)))) <
      ENNReal.ofReal (ccDistPaper (mkR3 0 0 0) (mkR3 0 0 (1 / (4 * Real.pi)))) := by
    rw [ccDistPaper_example13, ← ccLength_example13SpiralCurve]
    exact (ENNReal.ofReal_lt_ofReal_iff (by rw [ccLength_example13SpiralCurve]; norm_num)).mpr
      koranyiDist_lt_ccLength_example13SpiralCurve
  exact hlt.trans_le (ofReal_ccDistPaper_le_koranyiELength hγ)

/-- Unit-radius horizontal circular spiral geodesic connecting `(0, 0, 0)` to `(0, 0, 4π)`:
`t ↦ (1 - cos(2πt), sin(2πt), 4π * (t - sin(2πt) / (2π)))`. -/
def example13UnscaledSpiralCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mkR3 (1 - Real.cos (2 * Real.pi * t))
    (Real.sin (2 * Real.pi * t))
    (4 * Real.pi * (t - Real.sin (2 * Real.pi * t) / (2 * Real.pi)))
/-- Definitional unfolding of `example13UnscaledSpiralCurve`. -/
theorem example13UnscaledSpiralCurve_def (t : ℝ) :
    example13UnscaledSpiralCurve t =
      mkR3 (1 - Real.cos (2 * Real.pi * t))
        (Real.sin (2 * Real.pi * t))
        (4 * Real.pi * (t - Real.sin (2 * Real.pi * t) / (2 * Real.pi))) := by rfl
/-- `example13UnscaledSpiralCurve` coincides with `verticalOriginSpiral (4 * Real.pi)`. -/
theorem example13UnscaledSpiralCurve_eq_verticalOriginSpiral :
    example13UnscaledSpiralCurve = verticalOriginSpiral (4 * Real.pi) := by
  have h4pi : (4 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  funext t
  apply r3_ext <;> simp [example13UnscaledSpiralCurve_def, verticalOriginSpiral_def, h4pi]
/-- `example13UnscaledSpiralCurve` starts at `(0, 0, 0)` at `t = 0`. -/
theorem example13UnscaledSpiralCurve_zero : example13UnscaledSpiralCurve 0 = mkR3 0 0 0 := by
  rw [example13UnscaledSpiralCurve_eq_verticalOriginSpiral, verticalOriginSpiral_zero, mkR3_zero]
/-- `example13UnscaledSpiralCurve` arrives at `(0, 0, 4π)` at `t = 1`. -/
theorem example13UnscaledSpiralCurve_one :
    example13UnscaledSpiralCurve 1 = mkR3 0 0 (4 * Real.pi) := by
  rw [example13UnscaledSpiralCurve_eq_verticalOriginSpiral, verticalOriginSpiral_one]
/-- `example13UnscaledSpiralCurve` is `C^n` smooth for every `n : ℕ∞ω`. -/
theorem contDiff_example13UnscaledSpiralCurve {n : ℕ∞ω} :
    ContDiff ℝ n example13UnscaledSpiralCurve := by
  rw [example13UnscaledSpiralCurve_eq_verticalOriginSpiral]; exact contDiff_verticalOriginSpiral _
/-- `example13UnscaledSpiralCurve` satisfies `IsHorizontalOnIoo`. -/
theorem isHorizontalOnIoo_example13UnscaledSpiralCurve :
    IsHorizontalOnIoo example13UnscaledSpiralCurve := by
  rw [example13UnscaledSpiralCurve_eq_verticalOriginSpiral]
  exact isHorizontalOnIoo_verticalOriginSpiral (by positivity)
/-- `example13UnscaledSpiralCurve` belongs to
`AdmissibleHorizontalSet (mkR3 0 0 0) (mkR3 0 0 (4 * Real.pi))`. -/
theorem example13UnscaledSpiralCurve_mem_admissibleHorizontalSet :
    example13UnscaledSpiralCurve ∈
      AdmissibleHorizontalSet (mkR3 0 0 0) (mkR3 0 0 (4 * Real.pi)) := by
  rw [mkR3_zero, example13UnscaledSpiralCurve_eq_verticalOriginSpiral]
  exact verticalOriginSpiral_mem_admissibleHorizontalSet (by positivity)

/-- The Carnot–Carathéodory length of `example13UnscaledSpiralCurve` equals `2π`. -/
theorem ccLength_example13UnscaledSpiralCurve :
    ccLength example13UnscaledSpiralCurve = 2 * Real.pi := by
  rw [example13UnscaledSpiralCurve_eq_verticalOriginSpiral,
    ccLength_verticalOriginSpiral (by positivity),
    show Real.pi * (4 * Real.pi) = (2 * Real.pi) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
/-- The Carnot–Carathéodory distance between `(0, 0, 0)` and `(0, 0, 4π)` equals `2π`. -/
theorem ccDistPaper_example13Unscaled :
    ccDistPaper (mkR3 0 0 0) (mkR3 0 0 (4 * Real.pi)) = 2 * Real.pi := by
  rw [mkR3_zero, ← ccLength_verticalOriginSpiral_eq_ccDistPaper (by positivity),
    ← example13UnscaledSpiralCurve_eq_verticalOriginSpiral, ccLength_example13UnscaledSpiralCurve]
/-- The Korányi distance between `(0, 0, 0)` and `(0, 0, 4π)` equals `2 * √π`. -/
theorem koranyiDist_example13Unscaled :
    koranyiDist (mkR3 0 0 0) (mkR3 0 0 (4 * Real.pi)) = 2 * √Real.pi := by
  rw [mkR3_zero, koranyiDist_origin_vertical (by positivity),
    show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
/-- Strict length gap for `(0, 0, 0)` and `(0, 0, 4π)`: the Korányi distance `2√π` is strictly
smaller than `ccLength example13UnscaledSpiralCurve = 2π`. -/
theorem koranyiDist_lt_ccLength_example13UnscaledSpiralCurve :
    koranyiDist (mkR3 0 0 0) (mkR3 0 0 (4 * Real.pi)) <
      ccLength example13UnscaledSpiralCurve := by
  have hsqrt_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlt : √Real.pi < Real.pi := by
    calc √Real.pi = 1 * √Real.pi := (one_mul _).symm
      _ < √Real.pi * √Real.pi := mul_lt_mul_of_pos_right one_lt_sqrt_pi hsqrt_pos
      _ = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  rw [koranyiDist_example13Unscaled, ccLength_example13UnscaledSpiralCurve]
  linarith

end Papers.arxiv_2211_04412

end
