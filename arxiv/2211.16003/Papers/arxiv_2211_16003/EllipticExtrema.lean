module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weili Meng, Chao Zhang, "Asymptotic mean
   value properties for the elliptic and parabolic double phase equations", arXiv:2211.16003,
   https://arxiv.org/abs/2211.16003, DOI: https://doi.org/10.1007/s00030-023-00884-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16003.Defs
public import TauCeti.Analysis.Calculus.Morse.Linearization
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Closed-Ball Extremum Asymptotics for Smooth Test Functions (Elliptic Case)

Establishes the local second-order Taylor remainder, closed-ball extremum bounds, and extremum
direction limits at scale $\varepsilon \to 0^+$ for a $C^2$ test function $\phi$ on $\mathbb{R}^N$
under standard Lean axioms:
* Closed-ball minimizers and maximizers `ballMinPoint` and `ballMaxPoint` on
  $\overline{B_\varepsilon(x)}$.
* Second-order Taylor remainder `taylorTwoRem` and its $o(\|y - x\|^2)$ asymptotic
  `isLittleO_taylorTwoRem`.
* Two-sided second-order bounds for $-\phi(x) + \frac{1}{2}(\max_{\overline{B_\varepsilon(x)}}
  \phi + \min_{\overline{B_\varepsilon(x)}} \phi)$ (`elliptic_extremum_lower_bound`,
  `elliptic_extremum_upper_bound`).
* Asymptotic alignment of extremum directions with $\mp \nabla \phi(x) / \|\nabla \phi(x)\|$ when
  $\nabla \phi(x) \neq 0$ (`tendsto_ballMinPoint_sub_div`, `tendsto_ballMaxPoint_sub_div`),
  yielding the normalized $\infty$-Laplacian expansion (`elliptic_extremum_asymptotic`).

## Main declarations

* `Papers.arxiv_2211_16003.ballMinPoint`, `Papers.arxiv_2211_16003.ballMaxPoint`:
  points in $\overline{B_\varepsilon(x)}$ attaining `ballMin φ x ε` and `ballMax φ x ε`.
* `Papers.arxiv_2211_16003.taylorTwoRem`, `Papers.arxiv_2211_16003.isLittleO_taylorTwoRem`:
  second-order spatial Taylor remainder and its $o(\|y - x\|^2)$ bound.
* `Papers.arxiv_2211_16003.elliptic_extremum_lower_bound`,
  `Papers.arxiv_2211_16003.elliptic_extremum_upper_bound`: two-sided Hessian bounds for
  closed-ball extrema.
* `Papers.arxiv_2211_16003.tendsto_ballMinPoint_sub_div`,
  `Papers.arxiv_2211_16003.tendsto_ballMaxPoint_sub_div`,
  `Papers.arxiv_2211_16003.elliptic_extremum_asymptotic`: extremum direction limits and
  normalized $\infty$-Laplacian asymptotic when $\nabla \phi(x) \neq 0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.16003`), Section 2:
*  (`\eqref{2-6}`, `\eqref{2-7}`): `elliptic_extremum_lower_bound`,
  `elliptic_extremum_upper_bound`.
*  (`\eqref{2-8}`): `tendsto_ballMinPoint_sub_div`, `tendsto_ballMaxPoint_sub_div`,
  `elliptic_extremum_asymptotic`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_16003

open Asymptotics Filter InnerProductSpace Metric Set Topology
open scoped Gradient

/-! ### Closed-Ball Extremum Points -/

section ExtremumPoints

variable {N : ℕ}

/-- A point in $\overline{B_\varepsilon(x)}$ attaining the minimum of $\phi$ on
$\overline{B_\varepsilon(x)}$ when $\phi$ is continuous on $\overline{B_\varepsilon(x)}$ and
$0 \le \varepsilon$, defaulting to $x$ otherwise. -/
def ballMinPoint (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) : EuclideanSpace ℝ (Fin N) := by
  classical
  exact if h : ∃ y ∈ Metric.closedBall x ε, IsMinOn φ (Metric.closedBall x ε) y then
    Classical.choose h
  else x

/-- A point in $\overline{B_\varepsilon(x)}$ attaining the maximum of $\phi$ on
$\overline{B_\varepsilon(x)}$ when $\phi$ is continuous on $\overline{B_\varepsilon(x)}$ and
$0 \le \varepsilon$, defaulting to $x$ otherwise. -/
def ballMaxPoint (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) : EuclideanSpace ℝ (Fin N) := by
  classical
  exact if h : ∃ y ∈ Metric.closedBall x ε, IsMaxOn φ (Metric.closedBall x ε) y then
    Classical.choose h
  else x

private lemma exists_isMinOn_closedBall {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε)) (hε : 0 ≤ ε) :
    ∃ y ∈ Metric.closedBall x ε, IsMinOn φ (Metric.closedBall x ε) y :=
  (ProperSpace.isCompact_closedBall x ε).exists_isMinOn (Metric.nonempty_closedBall.mpr hε) hφ

private lemma exists_isMaxOn_closedBall {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε)) (hε : 0 ≤ ε) :
    ∃ y ∈ Metric.closedBall x ε, IsMaxOn φ (Metric.closedBall x ε) y :=
  (ProperSpace.isCompact_closedBall x ε).exists_isMaxOn (Metric.nonempty_closedBall.mpr hε) hφ

lemma ballMinPoint_mem {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε)) (hε : 0 ≤ ε) :
    ballMinPoint φ x ε ∈ Metric.closedBall x ε := by
  have h := exists_isMinOn_closedBall hφ hε
  rw [ballMinPoint, dite_eq_left_of_eq_true (eq_true h)]
  exact (Classical.choose_spec h).1

lemma isMinOn_ballMinPoint {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε)) (hε : 0 ≤ ε) :
    IsMinOn φ (Metric.closedBall x ε) (ballMinPoint φ x ε) := by
  have h := exists_isMinOn_closedBall hφ hε
  rw [ballMinPoint, dite_eq_left_of_eq_true (eq_true h)]
  exact (Classical.choose_spec h).2

lemma phi_ballMinPoint_eq_ballMin {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε)) (hε : 0 ≤ ε) :
    φ (ballMinPoint φ x ε) = ballMin φ x ε := by
  rw [ballMin_def]
  have hmem := ballMinPoint_mem hφ hε
  have hmin := isMinOn_ballMinPoint hφ hε
  have hleast : IsLeast (φ '' Metric.closedBall x ε) (φ (ballMinPoint φ x ε)) := by
    refine ⟨⟨ballMinPoint φ x ε, hmem, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmin hy
  exact hleast.csInf_eq.symm

lemma ballMin_le_of_mem_closedBall {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε)) (hε : 0 ≤ ε)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ Metric.closedBall x ε) :
    ballMin φ x ε ≤ φ y := by
  rw [← phi_ballMinPoint_eq_ballMin hφ hε]
  exact isMinOn_ballMinPoint hφ hε hy

lemma ballMaxPoint_mem {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε)) (hε : 0 ≤ ε) :
    ballMaxPoint φ x ε ∈ Metric.closedBall x ε := by
  have h := exists_isMaxOn_closedBall hφ hε
  rw [ballMaxPoint, dite_eq_left_of_eq_true (eq_true h)]
  exact (Classical.choose_spec h).1

lemma isMaxOn_ballMaxPoint {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε)) (hε : 0 ≤ ε) :
    IsMaxOn φ (Metric.closedBall x ε) (ballMaxPoint φ x ε) := by
  have h := exists_isMaxOn_closedBall hφ hε
  rw [ballMaxPoint, dite_eq_left_of_eq_true (eq_true h)]
  exact (Classical.choose_spec h).2

lemma phi_ballMaxPoint_eq_ballMax {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε)) (hε : 0 ≤ ε) :
    φ (ballMaxPoint φ x ε) = ballMax φ x ε := by
  rw [ballMax_def]
  have hmem := ballMaxPoint_mem hφ hε
  have hmax := isMaxOn_ballMaxPoint hφ hε
  have hgreatest : IsGreatest (φ '' Metric.closedBall x ε) (φ (ballMaxPoint φ x ε)) := by
    refine ⟨⟨ballMaxPoint φ x ε, hmem, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  exact hgreatest.csSup_eq.symm

lemma le_ballMax_of_mem_closedBall {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε)) (hε : 0 ≤ ε)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ Metric.closedBall x ε) :
    φ y ≤ ballMax φ x ε := by
  rw [← phi_ballMaxPoint_eq_ballMax hφ hε]
  exact isMaxOn_ballMaxPoint hφ hε hy

end ExtremumPoints

/-! ### Second-Order Taylor Remainder and Extremum Bounds -/

section SecondOrderTaylor

variable {N : ℕ}

/-- Second-order Taylor remainder
$\phi(y) - \phi(x) - \langle \nabla \phi(x), y - x \rangle -
\frac{1}{2} \langle D^2 \phi(x)(y - x), y - x \rangle$ on $\mathbb{R}^N$. -/
def taylorTwoRem (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  φ y - φ x - ⟪∇ φ x, y - x⟫_ℝ -
    (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x (y - x), y - x⟫_ℝ

theorem taylorTwoRem_def (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) :
    taylorTwoRem φ x y =
      φ y - φ x - ⟪∇ φ x, y - x⟫_ℝ -
        (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x (y - x), y - x⟫_ℝ := by
  rw [taylorTwoRem]

/-- For a $C^2$ function $\phi$ at $x$, the second-order Taylor remainder is $o(\|y - x\|^2)$ as
$y \to x$. -/
theorem isLittleO_taylorTwoRem {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 φ x) :
    taylorTwoRem φ x =o[𝓝 x] fun y ↦ ‖y - x‖ ^ 2 := by
  rw [isLittleO_iff]
  intro c hc
  have hev : ∀ᶠ w in 𝓝 x, ContDiffAt ℝ 2 φ w := hf.eventually (by simp)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨r₀, hr₀0, hr₀⟩
  have hgrad_o := (hf.hasFDerivAt_gradient.isLittleO.norm_right)
  have hgrad_bound := (isLittleO_iff.mp hgrad_o) hc
  rcases Metric.eventually_nhds_iff.mp hgrad_bound with ⟨r₁, hr₁0, hr₁⟩
  let r : ℝ := min r₀ r₁
  have hr0 : 0 < r := lt_min hr₀0 hr₁0
  filter_upwards [Metric.ball_mem_nhds x hr0] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let H := TauCeti.hessianOperator φ x
  let γ : ℝ → ℝ := fun t ↦
    φ (x + t • (y - x)) - φ x - t * ⟪∇ φ x, y - x⟫_ℝ -
      (t ^ 2 / 2) * ⟪H (y - x), y - x⟫_ℝ
  let γ' : ℝ → ℝ := fun t ↦
    ⟪∇ φ (x + t • (y - x)) - ∇ φ x - H ((x + t • (y - x)) - x), y - x⟫_ℝ
  have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := by
    intro t ht
    have hpt : x + t • (y - x) ∈ Metric.ball x r₀ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
      calc t * ‖y - x‖ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ < r := by simpa using hy
        _ ≤ r₀ := min_le_left r₀ r₁
    have hd_phi : HasFDerivAt φ (fderiv ℝ φ (x + t • (y - x))) (x + t • (y - x)) :=
      ((hr₀ hpt).differentiableAt (by norm_num)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have h1 : HasDerivAt (fun s : ℝ ↦ φ (x + s • (y - x)))
        (⟪∇ φ (x + t • (y - x)), y - x⟫_ℝ) t := by
      rw [← toDual_apply_apply, toDual_gradient]
      exact hd_phi.comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪∇ φ x, y - x⟫_ℝ) (⟪∇ φ x, y - x⟫_ℝ) t := by
      simpa using (hasDerivAt_id t).mul_const ⟪∇ φ x, y - x⟫_ℝ
    have h3 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * ⟪H (y - x), y - x⟫_ℝ)
        (t * ⟪H (y - x), y - x⟫_ℝ) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
      simpa using hsq.mul_const ⟪H (y - x), y - x⟫_ℝ
    have hcomb := ((h1.sub_const (φ x)).sub h2).sub h3
    refine hcomb.congr_deriv ?_
    dsimp only [γ']
    simp only [add_sub_cancel_left, map_smul, inner_sub_left, real_inner_smul_left]
  have hγ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ' t‖ ≤ c * ‖y - x‖ ^ 2 := by
    intro t ht
    have hpt : dist (x + t • (y - x)) x < r₁ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      calc t * ‖y - x‖ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ < r := by simpa using hy
        _ ≤ r₁ := min_le_right r₀ r₁
    have hgb := hr₁ hpt
    rw [Real.norm_of_nonneg (norm_nonneg _), add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1] at hgb
    have hcs : ‖γ' t‖ ≤
        ‖∇ φ (x + t • (y - x)) - ∇ φ x - H ((x + t • (y - x)) - x)‖ * ‖y - x‖ := by
      simpa [γ', Real.norm_eq_abs] using
        abs_real_inner_le_norm (∇ φ (x + t • (y - x)) - ∇ φ x - H ((x + t • (y - x)) - x)) (y - x)
    rw [add_sub_cancel_left] at hcs
    have ht_le : c * (t * ‖y - x‖) ≤ c * ‖y - x‖ :=
      mul_le_mul_of_nonneg_left
        (by nlinarith [ht.2, norm_nonneg (y - x)]) (le_of_lt hc)
    calc ‖γ' t‖ ≤ ‖∇ φ (x + t • (y - x)) - ∇ φ x - H (t • (y - x))‖ * ‖y - x‖ := hcs
      _ ≤ (c * (t * ‖y - x‖)) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hgb (norm_nonneg _)
      _ ≤ (c * ‖y - x‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
      _ = c * ‖y - x‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hγ_deriv t ht).hasDerivWithinAt) hγ_bound (convex_Icc (0 : ℝ) 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hγ1 : γ 1 = taylorTwoRem φ x y := by
    simp only [γ, taylorTwoRem, H, one_smul, one_mul, one_pow, add_sub_cancel]
  rw [hγ1, hγ0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg zero_le_one,
    mul_one] at hmvt
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hmvt

/-- A function that is $C^2$ at $x$ is continuous on $\overline{B_\varepsilon(x)}$ for all
sufficiently small $\varepsilon > 0$. -/
lemma eventually_continuousOn_closedBall {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 φ x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn φ (Metric.closedBall x ε) := by
  have hcont : ∀ᶠ y in 𝓝 x, ContinuousAt φ y :=
    (hf.eventually (by norm_num)).mono fun _ hy ↦ hy.continuousAt
  rcases Metric.eventually_nhds_iff.mp hcont with ⟨r, hr0, hr⟩
  filter_upwards [Ioo_mem_nhdsGT hr0] with ε hε
  intro y hy
  refine (hr ?_).continuousWithinAt
  exact lt_of_le_of_lt (Metric.mem_closedBall.mp hy) hε.2

private lemma isLittleO_taylorTwoRem_comp_sq {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 φ x)
    {p : ℝ → EuclideanSpace ℝ (Fin N)}
    (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖p ε - x‖ ≤ ε) :
    (fun ε ↦ taylorTwoRem φ x (p ε)) =o[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ 2 := by
  have hp_tendsto : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hp ?_
    exact continuous_id.continuousWithinAt
  have hcomp : (fun ε ↦ taylorTwoRem φ x (p ε)) =o[𝓝[>] (0 : ℝ)] fun ε ↦ ‖p ε - x‖ ^ 2 :=
    (isLittleO_taylorTwoRem hf).comp_tendsto hp_tendsto
  have hbig : (fun ε ↦ ‖p ε - x‖ ^ 2) =O[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ 2 := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [hp, self_mem_nhdsWithin] with ε hε _
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hε 2
  exact hcomp.trans_isBigO hbig

/-- Lower bound for the closed-ball extremum combination in terms of the Hessian evaluated at the
closed-ball minimizer displacement. -/
theorem elliptic_extremum_lower_bound {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 φ x) :
    ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x (ballMinPoint φ x ε - x),
          ballMinPoint φ x ε - x⟫_ℝ + g ε ≤
          -φ x + (1 / 2 : ℝ) * (ballMax φ x ε + ballMin φ x ε) := by
  let yMin : ℝ → EuclideanSpace ℝ (Fin N) := fun ε ↦ ballMinPoint φ x ε
  let zOpp : ℝ → EuclideanSpace ℝ (Fin N) := fun ε ↦ x - (yMin ε - x)
  have hcont := eventually_continuousOn_closedBall hf
  have hy_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), yMin ε ∈ Metric.closedBall x ε := by
    filter_upwards [hcont, self_mem_nhdsWithin] with ε hεc hεpos
    exact ballMinPoint_mem hεc (le_of_lt hεpos)
  have hz_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), zOpp ε ∈ Metric.closedBall x ε := by
    filter_upwards [hy_mem] with ε hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    have hsub : zOpp ε - x = -(yMin ε - x) := by simp [zOpp]
    rw [hsub, norm_neg]
    exact hy
  have hy_norm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖yMin ε - x‖ ≤ ε := by
    filter_upwards [hy_mem] with ε hy
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hy
  have hz_norm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖zOpp ε - x‖ ≤ ε := by
    filter_upwards [hz_mem] with ε hz
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
  refine ⟨fun ε ↦ (1 / 2 : ℝ) * (taylorTwoRem φ x (yMin ε) + taylorTwoRem φ x (zOpp ε)), ?_, ?_⟩
  · exact ((isLittleO_taylorTwoRem_comp_sq hf hy_norm).add
      (isLittleO_taylorTwoRem_comp_sq hf hz_norm)).const_mul_left (1 / 2 : ℝ)
  · filter_upwards [hcont, self_mem_nhdsWithin, hz_mem] with ε hεc hεpos hz
    have hε0 : 0 ≤ ε := le_of_lt hεpos
    have hmin_eq : φ (yMin ε) = ballMin φ x ε := phi_ballMinPoint_eq_ballMin hεc hε0
    have hmax_ge : φ (zOpp ε) ≤ ballMax φ x ε := le_ballMax_of_mem_closedBall hεc hε0 hz
    have hsub : zOpp ε - x = -(yMin ε - x) := by simp [zOpp]
    have hid :
        (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x (yMin ε - x), yMin ε - x⟫_ℝ +
          (1 / 2 : ℝ) * (taylorTwoRem φ x (yMin ε) + taylorTwoRem φ x (zOpp ε)) =
          -φ x + (1 / 2 : ℝ) * (φ (zOpp ε) + φ (yMin ε)) := by
      simp only [taylorTwoRem, hsub, inner_neg_right, map_neg, inner_neg_left, neg_neg]
      ring
    linarith

/-- Upper bound for the closed-ball extremum combination in terms of the Hessian evaluated at the
closed-ball maximizer displacement. -/
theorem elliptic_extremum_upper_bound {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 φ x) :
    ∃ g : ℝ → ℝ, Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0)) g (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        -φ x + (1 / 2 : ℝ) * (ballMax φ x ε + ballMin φ x ε) + g ε ≤
          (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x (ballMaxPoint φ x ε - x),
            ballMaxPoint φ x ε - x⟫_ℝ := by
  let yMax : ℝ → EuclideanSpace ℝ (Fin N) := fun ε ↦ ballMaxPoint φ x ε
  let zOpp : ℝ → EuclideanSpace ℝ (Fin N) := fun ε ↦ x - (yMax ε - x)
  have hcont := eventually_continuousOn_closedBall hf
  have hy_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), yMax ε ∈ Metric.closedBall x ε := by
    filter_upwards [hcont, self_mem_nhdsWithin] with ε hεc hεpos
    exact ballMaxPoint_mem hεc (le_of_lt hεpos)
  have hz_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), zOpp ε ∈ Metric.closedBall x ε := by
    filter_upwards [hy_mem] with ε hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    have hsub : zOpp ε - x = -(yMax ε - x) := by simp [zOpp]
    rw [hsub, norm_neg]
    exact hy
  have hy_norm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖yMax ε - x‖ ≤ ε := by
    filter_upwards [hy_mem] with ε hy
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hy
  have hz_norm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖zOpp ε - x‖ ≤ ε := by
    filter_upwards [hz_mem] with ε hz
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
  refine ⟨fun ε ↦ -((1 / 2 : ℝ) * (taylorTwoRem φ x (yMax ε) + taylorTwoRem φ x (zOpp ε))), ?_, ?_⟩
  · exact (((isLittleO_taylorTwoRem_comp_sq hf hy_norm).add
      (isLittleO_taylorTwoRem_comp_sq hf hz_norm)).const_mul_left (1 / 2 : ℝ)).neg_left
  · filter_upwards [hcont, self_mem_nhdsWithin, hz_mem] with ε hεc hεpos hz
    have hε0 : 0 ≤ ε := le_of_lt hεpos
    have hmax_eq : φ (yMax ε) = ballMax φ x ε := phi_ballMaxPoint_eq_ballMax hεc hε0
    have hmin_le : ballMin φ x ε ≤ φ (zOpp ε) := ballMin_le_of_mem_closedBall hεc hε0 hz
    have hsub : zOpp ε - x = -(yMax ε - x) := by simp [zOpp]
    have hid :
        -φ x + (1 / 2 : ℝ) * (φ (yMax ε) + φ (zOpp ε)) -
          (1 / 2 : ℝ) * (taylorTwoRem φ x (yMax ε) + taylorTwoRem φ x (zOpp ε)) =
          (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x (yMax ε - x), yMax ε - x⟫_ℝ := by
      simp only [taylorTwoRem, hsub, inner_neg_right, map_neg, inner_neg_left, neg_neg]
      ring
    linarith

end SecondOrderTaylor

/-! ### Extremum Direction Limits and Normalized Infinity-Laplacian Expansion -/

section ExtremumDirection

variable {N : ℕ}

private lemma isLittleO_firstOrderRem {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 φ x) :
    (fun y ↦ φ y - φ x - ⟪∇ φ x, y - x⟫_ℝ) =o[𝓝 x] fun y ↦ ‖y - x‖ := by
  have hd : HasFDerivAt φ (fderiv ℝ φ x) x := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have h := hd.isLittleO.norm_right
  refine h.congr' (Eventually.of_forall fun y ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [← toDual_apply_apply, toDual_gradient]

private lemma tendsto_firstOrderRem_div {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 φ x)
    {p : ℝ → EuclideanSpace ℝ (Fin N)}
    (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖p ε - x‖ ≤ ε) :
    Tendsto (fun ε ↦ ε⁻¹ * (φ (p ε) - φ x - ⟪∇ φ x, p ε - x⟫_ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hp_tendsto : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hp ?_
    exact continuous_id.continuousWithinAt
  have hcomp := (isLittleO_firstOrderRem hf).comp_tendsto hp_tendsto
  have hbig : (fun ε ↦ ‖p ε - x‖) =O[𝓝[>] (0 : ℝ)] fun ε ↦ ε := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [hp, self_mem_nhdsWithin] with ε hε hεpos
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (le_of_lt hεpos), one_mul]
    exact hε
  have hprod : (fun ε ↦ ε⁻¹ * (φ (p ε) - φ x - ⟪∇ φ x, p ε - x⟫_ℝ)) =o[𝓝[>] (0 : ℝ)]
      fun _ : ℝ ↦ (1 : ℝ) := by
    have h1 := (isBigO_refl (fun ε : ℝ ↦ ε⁻¹) (𝓝[>] (0 : ℝ))).mul_isLittleO
      (hcomp.trans_isBigO hbig)
    refine h1.congr' EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with ε hεpos
    exact inv_mul_cancel₀ (ne_of_gt hεpos)
  exact hprod.tendsto_div_nhds_zero.congr fun ε ↦ by simp

/-- Normalized displacement of a closed-ball minimizer converges to
$-\nabla \phi(x) / \|\nabla \phi(x)\|$ as $\varepsilon \to 0^+$ when $\nabla \phi(x) \neq 0$. -/
theorem tendsto_ballMinPoint_sub_div {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 φ x) (hgrad : ∇ φ x ≠ 0) :
    Tendsto (fun ε ↦ ε⁻¹ • (ballMinPoint φ x ε - x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(‖∇ φ x‖⁻¹ • ∇ φ x))) := by
  have hg_pos : 0 < ‖∇ φ x‖ := norm_pos_iff.mpr hgrad
  have hg_ne : ‖∇ φ x‖ ≠ 0 := ne_of_gt hg_pos
  let d : EuclideanSpace ℝ (Fin N) := ‖∇ φ x‖⁻¹ • ∇ φ x
  have hd_norm : ‖d‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hg_pos)), inv_mul_cancel₀ hg_ne]
  have hd_inner : ⟪d, ∇ φ x⟫_ℝ = ‖∇ φ x‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hg_ne, one_mul]
  let yMin : ℝ → EuclideanSpace ℝ (Fin N) := fun ε ↦ ballMinPoint φ x ε
  let pProbe : ℝ → EuclideanSpace ℝ (Fin N) := fun ε ↦ x - ε • d
  have hcont := eventually_continuousOn_closedBall hf
  have hy_norm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖yMin ε - x‖ ≤ ε := by
    filter_upwards [hcont, self_mem_nhdsWithin] with ε hεc hεpos
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp (ballMinPoint_mem hεc (le_of_lt hεpos))
  have hp_norm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖pProbe ε - x‖ ≤ ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hεpos
    have hsub : pProbe ε - x = -(ε • d) := by simp [pProbe]
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hεpos), hd_norm, mul_one]
  let err : ℝ → ℝ := fun ε ↦
    2 * ‖∇ φ x‖⁻¹ *
      (ε⁻¹ * (φ (pProbe ε) - φ x - ⟪∇ φ x, pProbe ε - x⟫_ℝ) -
        ε⁻¹ * (φ (yMin ε) - φ x - ⟪∇ φ x, yMin ε - x⟫_ℝ))
  have herr_tendsto : Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 := ((tendsto_firstOrderRem_div hf hp_norm).sub
      (tendsto_firstOrderRem_div hf hy_norm)).const_mul (2 * ‖∇ φ x‖⁻¹)
    simpa [err] using h0
  have hsq_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖ε⁻¹ • (yMin ε - x) - (-d)‖ ^ 2 ≤ err ε := by
    filter_upwards [hcont, self_mem_nhdsWithin, hp_norm] with ε hεc hεpos hp
    have hε0 : 0 ≤ ε := le_of_lt hεpos
    have hε_ne : ε ≠ 0 := ne_of_gt hεpos
    have hp_mem : pProbe ε ∈ Metric.closedBall x ε := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hp
    have hmin_le : φ (yMin ε) ≤ φ (pProbe ε) := isMinOn_ballMinPoint hεc hε0 hp_mem
    have hy_mem_norm : ‖yMin ε - x‖ ≤ ε := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp (ballMinPoint_mem hεc hε0)
    have hv_norm : ‖ε⁻¹ • (yMin ε - x)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε0)]
      calc ε⁻¹ * ‖yMin ε - x‖ ≤ ε⁻¹ * ε :=
            mul_le_mul_of_nonneg_left hy_mem_norm (inv_nonneg.mpr hε0)
        _ = 1 := inv_mul_cancel₀ hε_ne
    have hinner_bound : ⟪∇ φ x, ε⁻¹ • (yMin ε - x)⟫_ℝ ≤
        -‖∇ φ x‖ +
          (ε⁻¹ * (φ (pProbe ε) - φ x - ⟪∇ φ x, pProbe ε - x⟫_ℝ) -
            ε⁻¹ * (φ (yMin ε) - φ x - ⟪∇ φ x, yMin ε - x⟫_ℝ)) := by
      have hp_sub : pProbe ε - x = -(ε • d) := by simp [pProbe]
      have hp_inner : ⟪∇ φ x, pProbe ε - x⟫_ℝ = -ε * ‖∇ φ x‖ := by
        rw [hp_sub, inner_neg_right, real_inner_smul_right, real_inner_comm, hd_inner]
        ring
      have h1 : ε⁻¹ * (φ (yMin ε) - φ x) ≤ ε⁻¹ * (φ (pProbe ε) - φ x) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hmin_le (φ x)) (inv_nonneg.mpr hε0)
      rw [real_inner_smul_right]
      have h2 : ε⁻¹ * (φ (pProbe ε) - φ x) =
          -‖∇ φ x‖ + ε⁻¹ * (φ (pProbe ε) - φ x - ⟪∇ φ x, pProbe ε - x⟫_ℝ) := by
        rw [hp_inner]
        field_simp [hε_ne]
        ring
      linarith
    have hd_bound : ⟪d, ε⁻¹ • (yMin ε - x)⟫_ℝ ≤ -1 + err ε / 2 := by
      rw [real_inner_smul_left]
      have hmul := mul_le_mul_of_nonneg_left hinner_bound (inv_nonneg.mpr (le_of_lt hg_pos))
      have hinv_g : ‖∇ φ x‖⁻¹ * (-‖∇ φ x‖) = -1 := by
        rw [mul_neg, inv_mul_cancel₀ hg_ne]
      have herr_half : ‖∇ φ x‖⁻¹ *
          (ε⁻¹ * (φ (pProbe ε) - φ x - ⟪∇ φ x, pProbe ε - x⟫_ℝ) -
            ε⁻¹ * (φ (yMin ε) - φ x - ⟪∇ φ x, yMin ε - x⟫_ℝ)) = err ε / 2 := by
        simp only [err]
        ring
      linarith
    have hnorm_expand :
        ‖ε⁻¹ • (yMin ε - x) - (-d)‖ ^ 2 =
          ‖ε⁻¹ • (yMin ε - x)‖ ^ 2 + 2 * ⟪d, ε⁻¹ • (yMin ε - x)⟫_ℝ + ‖d‖ ^ 2 := by
      rw [sub_neg_eq_add, norm_add_sq_real, real_inner_comm]
    have hv_sq : ‖ε⁻¹ • (yMin ε - x)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (ε⁻¹ • (yMin ε - x))]
    rw [hnorm_expand, hd_norm, one_pow]
    linarith
  have hsq_tendsto : Tendsto (fun ε ↦ ‖ε⁻¹ • (yMin ε - x) - (-d)‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_le herr_tendsto
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_tendsto : Tendsto (fun ε ↦ ‖ε⁻¹ • (yMin ε - x) - (-d)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsqrt := hsq_tendsto.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact hnorm_tendsto

/-- Normalized displacement of a closed-ball maximizer converges to
$\nabla \phi(x) / \|\nabla \phi(x)\|$ as $\varepsilon \to 0^+$ when $\nabla \phi(x) \neq 0$. -/
theorem tendsto_ballMaxPoint_sub_div {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 φ x) (hgrad : ∇ φ x ≠ 0) :
    Tendsto (fun ε ↦ ε⁻¹ • (ballMaxPoint φ x ε - x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (‖∇ φ x‖⁻¹ • ∇ φ x)) := by
  have hg_pos : 0 < ‖∇ φ x‖ := norm_pos_iff.mpr hgrad
  have hg_ne : ‖∇ φ x‖ ≠ 0 := ne_of_gt hg_pos
  let d : EuclideanSpace ℝ (Fin N) := ‖∇ φ x‖⁻¹ • ∇ φ x
  have hd_norm : ‖d‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hg_pos)), inv_mul_cancel₀ hg_ne]
  have hd_inner : ⟪d, ∇ φ x⟫_ℝ = ‖∇ φ x‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hg_ne, one_mul]
  let yMax : ℝ → EuclideanSpace ℝ (Fin N) := fun ε ↦ ballMaxPoint φ x ε
  let pProbe : ℝ → EuclideanSpace ℝ (Fin N) := fun ε ↦ x + ε • d
  have hcont := eventually_continuousOn_closedBall hf
  have hy_norm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖yMax ε - x‖ ≤ ε := by
    filter_upwards [hcont, self_mem_nhdsWithin] with ε hεc hεpos
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp (ballMaxPoint_mem hεc (le_of_lt hεpos))
  have hp_norm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖pProbe ε - x‖ ≤ ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hεpos
    have hsub : pProbe ε - x = ε • d := by simp [pProbe]
    rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hεpos), hd_norm, mul_one]
  let err : ℝ → ℝ := fun ε ↦
    2 * ‖∇ φ x‖⁻¹ *
      (ε⁻¹ * (φ (yMax ε) - φ x - ⟪∇ φ x, yMax ε - x⟫_ℝ) -
        ε⁻¹ * (φ (pProbe ε) - φ x - ⟪∇ φ x, pProbe ε - x⟫_ℝ))
  have herr_tendsto : Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 := ((tendsto_firstOrderRem_div hf hy_norm).sub
      (tendsto_firstOrderRem_div hf hp_norm)).const_mul (2 * ‖∇ φ x‖⁻¹)
    simpa [err] using h0
  have hsq_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖ε⁻¹ • (yMax ε - x) - d‖ ^ 2 ≤ err ε := by
    filter_upwards [hcont, self_mem_nhdsWithin, hp_norm] with ε hεc hεpos hp
    have hε0 : 0 ≤ ε := le_of_lt hεpos
    have hε_ne : ε ≠ 0 := ne_of_gt hεpos
    have hp_mem : pProbe ε ∈ Metric.closedBall x ε := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hp
    have hmax_ge : φ (pProbe ε) ≤ φ (yMax ε) := isMaxOn_ballMaxPoint hεc hε0 hp_mem
    have hy_mem_norm : ‖yMax ε - x‖ ≤ ε := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp (ballMaxPoint_mem hεc hε0)
    have hv_norm : ‖ε⁻¹ • (yMax ε - x)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε0)]
      calc ε⁻¹ * ‖yMax ε - x‖ ≤ ε⁻¹ * ε :=
            mul_le_mul_of_nonneg_left hy_mem_norm (inv_nonneg.mpr hε0)
        _ = 1 := inv_mul_cancel₀ hε_ne
    have hinner_bound :
        ‖∇ φ x‖ -
          (ε⁻¹ * (φ (yMax ε) - φ x - ⟪∇ φ x, yMax ε - x⟫_ℝ) -
            ε⁻¹ * (φ (pProbe ε) - φ x - ⟪∇ φ x, pProbe ε - x⟫_ℝ)) ≤
          ⟪∇ φ x, ε⁻¹ • (yMax ε - x)⟫_ℝ := by
      have hp_sub : pProbe ε - x = ε • d := by simp [pProbe]
      have hp_inner : ⟪∇ φ x, pProbe ε - x⟫_ℝ = ε * ‖∇ φ x‖ := by
        rw [hp_sub, real_inner_smul_right, real_inner_comm, hd_inner]
      have h1 : ε⁻¹ * (φ (pProbe ε) - φ x) ≤ ε⁻¹ * (φ (yMax ε) - φ x) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hmax_ge (φ x)) (inv_nonneg.mpr hε0)
      rw [real_inner_smul_right]
      have h2 : ε⁻¹ * (φ (pProbe ε) - φ x) =
          ‖∇ φ x‖ + ε⁻¹ * (φ (pProbe ε) - φ x - ⟪∇ φ x, pProbe ε - x⟫_ℝ) := by
        rw [hp_inner]
        field_simp [hε_ne]
        ring
      linarith
    have hd_bound : 1 - err ε / 2 ≤ ⟪d, ε⁻¹ • (yMax ε - x)⟫_ℝ := by
      rw [real_inner_smul_left]
      have hmul := mul_le_mul_of_nonneg_left hinner_bound (inv_nonneg.mpr (le_of_lt hg_pos))
      have hinv_g : ‖∇ φ x‖⁻¹ * ‖∇ φ x‖ = 1 := inv_mul_cancel₀ hg_ne
      have herr_half : ‖∇ φ x‖⁻¹ *
          (ε⁻¹ * (φ (yMax ε) - φ x - ⟪∇ φ x, yMax ε - x⟫_ℝ) -
            ε⁻¹ * (φ (pProbe ε) - φ x - ⟪∇ φ x, pProbe ε - x⟫_ℝ)) = err ε / 2 := by
        simp only [err]
        ring
      linarith
    have hnorm_expand :
        ‖ε⁻¹ • (yMax ε - x) - d‖ ^ 2 =
          ‖ε⁻¹ • (yMax ε - x)‖ ^ 2 - 2 * ⟪d, ε⁻¹ • (yMax ε - x)⟫_ℝ + ‖d‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have hv_sq : ‖ε⁻¹ • (yMax ε - x)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (ε⁻¹ • (yMax ε - x))]
    rw [hnorm_expand, hd_norm, one_pow]
    linarith
  have hsq_tendsto : Tendsto (fun ε ↦ ‖ε⁻¹ • (yMax ε - x) - d‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_le herr_tendsto
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_tendsto : Tendsto (fun ε ↦ ‖ε⁻¹ • (yMax ε - x) - d‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsqrt := hsq_tendsto.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact hnorm_tendsto

private lemma isLittleO_hessian_extremum_sub {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)}
    {p : ℝ → EuclideanSpace ℝ (Fin N)} {s : ℝ} (hs : s ^ 2 = 1)
    (hp : Tendsto (fun ε ↦ ε⁻¹ • (p ε - x)) (𝓝[>] (0 : ℝ))
      (nhds (s • (‖∇ φ x‖⁻¹ • ∇ φ x)))) :
    (fun ε ↦ (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x (p ε - x), p ε - x⟫_ℝ -
      (ε ^ 2 / 2) * EllipticPDE.normalizedInfinityLaplacian φ x) =o[𝓝[>] (0 : ℝ)]
        fun ε ↦ ε ^ 2 := by
  let H := TauCeti.hessianOperator φ x
  let d := ‖∇ φ x‖⁻¹ • ∇ φ x
  have hquad_cont : Continuous (fun v : EuclideanSpace ℝ (Fin N) ↦ ⟪H v, v⟫_ℝ) :=
    (H.continuous.inner continuous_id)
  have hquad_lim :
      Tendsto (fun ε ↦ ⟪H (ε⁻¹ • (p ε - x)), ε⁻¹ • (p ε - x)⟫_ℝ - ⟪H (s • d), s • d⟫_ℝ)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 := (hquad_cont.tendsto (s • d)).comp hp
    simpa [sub_self] using h0.sub_const ⟪H (s • d), s • d⟫_ℝ
  have hlim_eq : ⟪H (s • d), s • d⟫_ℝ = s ^ 2 * EllipticPDE.normalizedInfinityLaplacian φ x := by
    rw [EllipticPDE.normalizedInfinityLaplacian_def, TauCeti.PDE.infinityLaplacian_def,
      div_eq_inv_mul]
    simp only [d, map_smul, real_inner_smul_left, real_inner_smul_right, H]
    ring
  rw [isLittleO_iff_tendsto']
  · refine Filter.Tendsto.congr' ?_ (by simpa using hquad_lim.const_mul (1 / 2 : ℝ))
    filter_upwards [self_mem_nhdsWithin] with ε hεpos
    have hε_ne : ε ≠ 0 := ne_of_gt hεpos
    have hlim' : ⟪s • H d, s • d⟫_ℝ = EllipticPDE.normalizedInfinityLaplacian φ x := by
      have h1 : ⟪s • H d, s • d⟫_ℝ = s ^ 2 * EllipticPDE.normalizedInfinityLaplacian φ x := by
        simpa [map_smul] using hlim_eq
      rw [h1, hs, one_mul]
    rw [hlim']
    simp only [map_sub, real_inner_smul_left, real_inner_smul_right]
    field_simp [hε_ne]
    ring
  · filter_upwards [self_mem_nhdsWithin] with ε hεpos h0
    exfalso
    exact (pow_ne_zero 2 (ne_of_gt hεpos)) h0

/-- Exact asymptotic expansion of the closed-ball extremum combination in terms of the
normalized $\infty$-Laplacian when $\nabla \phi(x) \neq 0$. -/
theorem elliptic_extremum_asymptotic {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 φ x) (hgrad : ∇ φ x ≠ 0) :
    Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε ↦ -φ x + (1 / 2 : ℝ) * (ballMax φ x ε + ballMin φ x ε) -
        (ε ^ 2 / 2) * EllipticPDE.normalizedInfinityLaplacian φ x)
      (fun ε ↦ ε ^ 2) := by
  rcases elliptic_extremum_lower_bound hf with ⟨g₁, hg₁o, hg₁⟩
  rcases elliptic_extremum_upper_bound hf with ⟨g₂, hg₂o, hg₂⟩
  have hmin_dir : Tendsto (fun ε ↦ ε⁻¹ • (ballMinPoint φ x ε - x))
      (𝓝[>] (0 : ℝ)) (nhds ((-1 : ℝ) • (‖∇ φ x‖⁻¹ • ∇ φ x))) := by
    simpa using tendsto_ballMinPoint_sub_div hf hgrad
  have hmax_dir : Tendsto (fun ε ↦ ε⁻¹ • (ballMaxPoint φ x ε - x))
      (𝓝[>] (0 : ℝ)) (nhds ((1 : ℝ) • (‖∇ φ x‖⁻¹ • ∇ φ x))) := by
    simpa using tendsto_ballMaxPoint_sub_div hf hgrad
  have hmin_hess := isLittleO_hessian_extremum_sub (by norm_num) hmin_dir
  have hmax_hess := isLittleO_hessian_extremum_sub (by norm_num) hmax_dir
  have hlow_o :
      (fun ε ↦ (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x (ballMinPoint φ x ε - x),
        ballMinPoint φ x ε - x⟫_ℝ + g₁ ε -
        (ε ^ 2 / 2) * EllipticPDE.normalizedInfinityLaplacian φ x) =o[𝓝[>] (0 : ℝ)]
          fun ε ↦ ε ^ 2 := by
    refine (hmin_hess.add hg₁o).congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    ring
  have hupp_o :
      (fun ε ↦ (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator φ x (ballMaxPoint φ x ε - x),
        ballMaxPoint φ x ε - x⟫_ℝ - g₂ ε -
        (ε ^ 2 / 2) * EllipticPDE.normalizedInfinityLaplacian φ x) =o[𝓝[>] (0 : ℝ)]
          fun ε ↦ ε ^ 2 := by
    refine (hmax_hess.sub hg₂o).congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    ring
  rw [isLittleO_iff] at hlow_o hupp_o ⊢
  intro c hc
  filter_upwards [hlow_o hc, hupp_o hc, hg₁, hg₂] with ε hl hu h1 h2
  rw [Real.norm_eq_abs, abs_le] at hl hu ⊢
  constructor <;> linarith

end ExtremumDirection

end Papers.arxiv_2211_16003
