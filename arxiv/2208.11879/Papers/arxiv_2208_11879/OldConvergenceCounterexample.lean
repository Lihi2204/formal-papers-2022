module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lindon Roberts, Edward Smyth, "A simplified
   convergence theory for Byzantine resilient stochastic gradient descent", arXiv:2208.11879
   (v1), https://arxiv.org/abs/2208.11879, DOI: https://doi.org/10.1016/j.ejco.2022.100038.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11879.ExistingTheory
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Counterexample to Quoted Theorem 2.6 Without the Cone-Angle Condition

Formalization of an explicit counterexample proving under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) that Theorem 2.6 (`\label{thm_old_convergence}`,
`main_arxiv.tex:311–323`) as literally quoted in `arXiv:2208.11879v1`
is false without Blanchard et al. (2017)'s cone-angle condition
$$\cos(\alpha)\|\mathbb{E}_k[A_k]\|\|\nabla F(w_k)\| \le
\langle \mathbb{E}_k[A_k], \nabla F(w_k)\rangle.$$

## Construction

On the trivial probability space $\Omega = \mathrm{Unit}$, $\mu = \delta_{()}$, $\mathcal{F} = \bot$
in dimension $d = 2$ with $m = 5$, $q = 1$ ($2q + 2 < m$), $\alpha = 0$, and
$\beta = \arccos(1 / 4) \in (0, \pi / 2)$ ($\alpha + \beta < \pi / 2$):

1. **Smooth eventually convex objective (`ceObj`)**:
   $$F(w_0, w_1) = \frac{1}{2}(w_0^2 + w_1^2) +
     \frac{\kappa}{2}\,\chi(w)\,w_0^2 w_1^2\,\psi(w_0^2 w_1^2),$$
   where $\chi(w) = \mathrm{smoothTransition}(2\|w\|^2 - \tfrac{1}{2})$ and
   $\psi(t) = 1 - \mathrm{smoothTransition}(t - 1)$ with $\kappa > 0$ small enough so that
   $F \in C^3(\mathbb{R}^2)$, $F(w) \ge 0$, $\|\nabla F(w)\| \ge \frac{1}{2}$, and
   $\frac{\langle w, \nabla F(w)\rangle}{\|w\|\|\nabla F(w)\|} \ge \frac{1}{4} = \cos(\beta)$
   whenever $\|w\|^2 \ge 1$ (`OldSmoothnessAssumption`).
2. **Exact alternating-hyperbola BRSGD trajectory (`ceW`, `ceA`, `ceG`, `ceStep`)**:
   Starting at $w_0 = (2, 1/2)$ with deterministic unbiased
   gradients $G_k = \nabla F(w_k)$ and Byzantine-resilient aggregated updates
   $A_k = \nabla F(w_k) + (-1)^k c_0 J(\nabla F(w_k))$ ($c_0 = 2/\kappa$), the iterates follow the
   exact hyperbola $w_k = (x_k, (-1)^k / x_k)$ with $x_k \ge 2$, step sizes satisfying
   $\sum_{k=0}^\infty \alpha_k = \infty$ and $\sum_{k=0}^\infty \alpha_k^2 < \infty$, and
   $\|\nabla F(w_k)\| \ge \frac{1}{2}$ for all $k \in \mathbb{N}$, refuting
   $\lim_{k \to \infty} \|\nabla F(w_k)\| = 0$.

## Main declarations

* `Papers.arxiv_2208_11879.errata_thm_2_6_false_without_cone_angle`: existential refutation of
  literally quoted Theorem 2.6 without the cone-angle hypothesis.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_11879

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped RealInnerProductSpace Gradient Topology BigOperators

section Counterexample

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def vec2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

@[simp]
private lemma vec2_ofLp_zero (x y : ℝ) : (vec2 x y).ofLp 0 = x := rfl

@[simp]
private lemma vec2_ofLp_one (x y : ℝ) : (vec2 x y).ofLp 1 = y := rfl

private def normSq2 (w : E2) : ℝ := w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2

private lemma norm_sq_eq_normSq2 (w : E2) : ‖w‖ ^ 2 = normSq2 w := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [normSq2, Real.norm_eq_abs, sq_abs]

private lemma inner_eq_coords (u v : E2) :
    ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change v.ofLp 0 * u.ofLp 0 + v.ofLp 1 * u.ofLp 1 = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1
  ring

private def rot90 (v : E2) : E2 := vec2 (-v.ofLp 1) (v.ofLp 0)

private lemma inner_rot90_self (v : E2) : ⟪rot90 v, v⟫ = 0 := by
  rw [inner_eq_coords]
  simp [rot90]
  ring

private lemma norm_rot90_sq (v : E2) : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [norm_sq_eq_normSq2, norm_sq_eq_normSq2]
  simp [normSq2, rot90]
  ring

private lemma inner_add_rot90_self (v : E2) (c : ℝ) :
    ⟪v + c • rot90 v, v⟫ = ‖v‖ ^ 2 := by
  rw [inner_add_left, inner_smul_left, inner_rot90_self, real_inner_self_eq_norm_sq]
  simp

private lemma norm_add_rot90_sq (v : E2) (c : ℝ) :
    ‖v + c • rot90 v‖ ^ 2 = (1 + c ^ 2) * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_rot90_sq,
    inner_smul_right, real_inner_comm, inner_rot90_self]
  ring

/-! ### Smooth transition derivative bound and bump functions -/

private lemma deriv_smoothTransition_zero : deriv Real.smoothTransition 0 = 0 := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  let s : ℕ → ℝ := fun n ↦ -(((n : ℝ) + 1)⁻¹)
  have hs_lim : Tendsto s atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [s] using h1.neg
  have hval : ∀ n : ℕ, deriv Real.smoothTransition (s n) = 0 := by
    intro n
    have hneg : s n < 0 := by
      dsimp [s]
      exact neg_lt_zero.2 (by positivity)
    have hev : Real.smoothTransition =ᶠ[𝓝 (s n)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hneg] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [hev.deriv_eq, deriv_const]
  have hlim1 : Tendsto (fun n ↦ deriv Real.smoothTransition (s n)) atTop
      (nhds (deriv Real.smoothTransition 0)) :=
    (hcont.tendsto 0).comp hs_lim
  have hlim2 : Tendsto (fun n ↦ deriv Real.smoothTransition (s n)) atTop (nhds 0) := by
    simp only [hval]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim1 hlim2

private lemma exists_smoothDerivBound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, |deriv Real.smoothTransition τ| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn with ⟨M₀, hM₀⟩
  refine ⟨max M₀ 0, le_max_right _ _, fun τ ↦ ?_⟩
  by_cases hlt : τ < -1
  · have hev : Real.smoothTransition =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (by linarith : τ < 0)] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _
  · by_cases hgt : 2 < τ
    · have hev : Real.smoothTransition =ᶠ[𝓝 τ] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (by linarith : 1 < τ)] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_max_right _ _
    · have hmem : τ ∈ Set.Icc (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
      exact (hM₀ τ hmem).trans (le_max_left _ _)

private def smoothDerivBound : ℝ := Classical.choose exists_smoothDerivBound

private lemma smoothDerivBound_nonneg : 0 ≤ smoothDerivBound :=
  (Classical.choose_spec exists_smoothDerivBound).1

private lemma abs_deriv_smoothTransition_le (τ : ℝ) :
    |deriv Real.smoothTransition τ| ≤ smoothDerivBound :=
  (Classical.choose_spec exists_smoothDerivBound).2 τ

private def kappa : ℝ := 1 / (16 * (1 + smoothDerivBound))

private lemma kappa_pos : 0 < kappa := by
  have h := smoothDerivBound_nonneg
  dsimp [kappa]
  positivity

private lemma kappa_le_one_sixteenth : kappa ≤ 1 / 16 := by
  have h := smoothDerivBound_nonneg
  dsimp [kappa]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma kappa_mul_bound : kappa * (2 + 4 * smoothDerivBound) ≤ 1 / 4 := by
  have h := smoothDerivBound_nonneg
  dsimp [kappa]
  rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private def bumpPsi (t : ℝ) : ℝ := 1 - Real.smoothTransition (t - 1)

private def bumpPsiDeriv (t : ℝ) : ℝ := -deriv Real.smoothTransition (t - 1)

private lemma hasDerivAt_bumpPsi (t : ℝ) : HasDerivAt bumpPsi (bumpPsiDeriv t) t := by
  have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (t - 1)) (t - 1) :=
    ((Real.smoothTransition.contDiffAt (n := 1)).differentiableAt one_ne_zero).hasDerivAt
  have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have hcomp := hd.comp t hsub
  rw [mul_one] at hcomp
  exact hcomp.const_sub (1 : ℝ)

private lemma bumpPsi_one : bumpPsi 1 = 1 := by
  simp [bumpPsi, Real.smoothTransition.zero]

private lemma bumpPsiDeriv_one : bumpPsiDeriv 1 = 0 := by
  simp [bumpPsiDeriv, deriv_smoothTransition_zero]

private lemma bumpPsi_nonneg (t : ℝ) : 0 ≤ bumpPsi t := by
  dsimp [bumpPsi]
  linarith [Real.smoothTransition.le_one (t - 1)]

private lemma bumpPsi_le_one (t : ℝ) : bumpPsi t ≤ 1 := by
  dsimp [bumpPsi]
  linarith [Real.smoothTransition.nonneg (t - 1)]

private lemma bumpPsi_eq_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) : bumpPsi t = 0 := by
  dsimp [bumpPsi]
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private lemma abs_bumpPsi_add_mul_deriv_le (t : ℝ) :
    |bumpPsi t + t * bumpPsiDeriv t| ≤ if t ≤ 2 then 1 + 2 * smoothDerivBound else 0 := by
  split_ifs with ht
  · by_cases ht0 : t < 0
    · have hd0 : bumpPsiDeriv t = 0 := by
        dsimp [bumpPsiDeriv]
        have hev : Real.smoothTransition =ᶠ[𝓝 (t - 1)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds (by linarith : t - 1 < 0)] with y hy
          exact Real.smoothTransition.zero_of_nonpos hy.le
        rw [hev.deriv_eq, deriv_const, neg_zero]
      rw [hd0, mul_zero, add_zero, abs_of_nonneg (bumpPsi_nonneg t)]
      linarith [bumpPsi_le_one t, smoothDerivBound_nonneg]
    · push Not at ht0
      calc
        |bumpPsi t + t * bumpPsiDeriv t|
            ≤ |bumpPsi t| + |t * bumpPsiDeriv t| := abs_add_le _ _
        _ = bumpPsi t + t * |deriv Real.smoothTransition (t - 1)| := by
          rw [abs_of_nonneg (bumpPsi_nonneg t), abs_mul, abs_of_nonneg ht0, bumpPsiDeriv, abs_neg]
        _ ≤ 1 + 2 * smoothDerivBound := by
          have h1 := bumpPsi_le_one t
          have h2 := abs_deriv_smoothTransition_le (t - 1)
          have h3 := smoothDerivBound_nonneg
          nlinarith
  · push Not at ht
    have h0 : bumpPsi t = 0 := bumpPsi_eq_zero_of_two_le ht.le
    have hd0 : bumpPsiDeriv t = 0 := by
      dsimp [bumpPsiDeriv]
      have hev : Real.smoothTransition =ᶠ[𝓝 (t - 1)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (by linarith : 1 < t - 1)] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [hev.deriv_eq, deriv_const, neg_zero]
    rw [h0, hd0, mul_zero, add_zero, abs_zero]

/-! ### Smooth objective function and its gradient -/

private def radialCutoff (w : E2) : ℝ :=
  Real.smoothTransition (2 * normSq2 w - 1 / 2)

private lemma radialCutoff_nonneg (w : E2) : 0 ≤ radialCutoff w :=
  Real.smoothTransition.nonneg _

private lemma radialCutoff_eq_one_of_three_quarters_le {w : E2} (hw : 3 / 4 ≤ normSq2 w) :
    radialCutoff w = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private def ceObj (w : E2) : ℝ :=
  (1 / 2 : ℝ) * normSq2 w +
    (kappa / 2) * radialCutoff w *
      (w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2 * bumpPsi (w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2))

private lemma contDiff_ceObj : ContDiff ℝ 3 ceObj := by
  have hp0 : ContDiff ℝ 3 (fun w : E2 ↦ w.ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ 3 (fun w : E2 ↦ w.ofLp 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
  have hnormSq : ContDiff ℝ 3 normSq2 := (hp0.pow 2).add (hp1.pow 2)
  have hcut : ContDiff ℝ 3 radialCutoff :=
    (Real.smoothTransition.contDiff (n := 3)).comp
      ((contDiff_const.mul hnormSq).sub contDiff_const)
  have ht : ContDiff ℝ 3 (fun w : E2 ↦ w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2) :=
    (hp0.pow 2).mul (hp1.pow 2)
  have hpsi : ContDiff ℝ 3 (fun w : E2 ↦ bumpPsi (w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2)) :=
    contDiff_const.sub ((Real.smoothTransition.contDiff (n := 3)).comp (ht.sub contDiff_const))
  exact (contDiff_const.mul hnormSq).add
    ((contDiff_const.mul hcut).mul (ht.mul hpsi))

private lemma ceObj_nonneg (w : E2) : 0 ≤ ceObj w := by
  have h1 : 0 ≤ normSq2 w := by dsimp [normSq2]; positivity
  have h2 : 0 ≤ kappa := kappa_pos.le
  have h3 : 0 ≤ radialCutoff w := radialCutoff_nonneg w
  have h4 : 0 ≤ bumpPsi (w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2) := bumpPsi_nonneg _
  dsimp [ceObj]
  positivity

private def ceGradOuter (w : E2) : E2 :=
  let t := w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2
  let h := bumpPsi t + t * bumpPsiDeriv t
  vec2 (w.ofLp 0 * (1 + kappa * w.ofLp 1 ^ 2 * h))
       (w.ofLp 1 * (1 + kappa * w.ofLp 0 ^ 2 * h))

private lemma hasFDerivAt_ceObj_of_three_quarters_lt {w : E2} (hw : 3 / 4 < normSq2 w) :
    HasFDerivAt ceObj (innerSL ℝ (ceGradOuter w)) w := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0 : HasFDerivAt (fun y : E2 ↦ y.ofLp 0) p0 w := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : E2 ↦ y.ofLp 1) p1 w := p1.hasFDerivAt
  have hp0_sq : HasFDerivAt (fun y : E2 ↦ y.ofLp 0 ^ 2) ((2 * w.ofLp 0) • p0) w := by
    simpa [pow_one] using hp0.pow 2
  have hp1_sq : HasFDerivAt (fun y : E2 ↦ y.ofLp 1 ^ 2) ((2 * w.ofLp 1) • p1) w := by
    simpa [pow_one] using hp1.pow 2
  have hnormSq : HasFDerivAt normSq2
      ((2 * w.ofLp 0) • p0 + (2 * w.ofLp 1) • p1) w :=
    hp0_sq.add hp1_sq
  let t : E2 → ℝ := fun y ↦ y.ofLp 0 ^ 2 * y.ofLp 1 ^ 2
  let dt : E2 →L[ℝ] ℝ :=
    (w.ofLp 0 ^ 2) • ((2 * w.ofLp 1) • p1) + (w.ofLp 1 ^ 2) • ((2 * w.ofLp 0) • p0)
  have ht : HasFDerivAt t dt w := hp0_sq.mul hp1_sq
  have hpsi : HasFDerivAt (fun y : E2 ↦ bumpPsi (t y)) ((bumpPsiDeriv (t w)) • dt) w :=
    (hasDerivAt_bumpPsi (t w)).comp_hasFDerivAt w ht
  have hprod : HasFDerivAt (fun y : E2 ↦ t y * bumpPsi (t y))
      ((t w) • ((bumpPsiDeriv (t w)) • dt) + (bumpPsi (t w)) • dt) w :=
    ht.mul hpsi
  let F_out : E2 → ℝ := fun y ↦ (1 / 2 : ℝ) * normSq2 y + (kappa / 2) * (t y * bumpPsi (t y))
  have hF_out : HasFDerivAt F_out
      ((1 / 2 : ℝ) • ((2 * w.ofLp 0) • p0 + (2 * w.ofLp 1) • p1) +
        (kappa / 2) • ((t w) • ((bumpPsiDeriv (t w)) • dt) + (bumpPsi (t w)) • dt)) w :=
    (hnormSq.const_mul (1 / 2 : ℝ)).add (hprod.const_mul (kappa / 2))
  have hcont_ns : Continuous normSq2 :=
    (p0.continuous.pow 2).add (p1.continuous.pow 2)
  have hev : ceObj =ᶠ[𝓝 w] F_out := by
    filter_upwards [(isOpen_lt continuous_const hcont_ns).mem_nhds hw] with y hy
    dsimp [ceObj, F_out, t]
    rw [radialCutoff_eq_one_of_three_quarters_le hy.le, mul_one]
  refine (hF_out.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext h
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
    inner_eq_coords, ceGradOuter, vec2_ofLp_zero, vec2_ofLp_one, dt, p0, p1, t]
  change (1 / 2 : ℝ) * (2 * w.ofLp 0 * h.ofLp 0 + 2 * w.ofLp 1 * h.ofLp 1) +
      kappa / 2 * (w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2 *
        (bumpPsiDeriv (w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2) *
          (w.ofLp 0 ^ 2 * (2 * w.ofLp 1 * h.ofLp 1) +
            w.ofLp 1 ^ 2 * (2 * w.ofLp 0 * h.ofLp 0))) +
        bumpPsi (w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2) *
          (w.ofLp 0 ^ 2 * (2 * w.ofLp 1 * h.ofLp 1) +
            w.ofLp 1 ^ 2 * (2 * w.ofLp 0 * h.ofLp 0))) =
    w.ofLp 0 * (1 + kappa * w.ofLp 1 ^ 2 *
        (bumpPsi (w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2) +
          w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2 * bumpPsiDeriv (w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2))) *
      h.ofLp 0 +
    w.ofLp 1 * (1 + kappa * w.ofLp 0 ^ 2 *
        (bumpPsi (w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2) +
          w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2 * bumpPsiDeriv (w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2))) *
      h.ofLp 1
  ring

private lemma gradient_ceObj_of_three_quarters_lt {w : E2} (hw : 3 / 4 < normSq2 w) :
    ∇ ceObj w = ceGradOuter w := by
  have hgrad : HasGradientAt ceObj (ceGradOuter w) w :=
    hasFDerivAt_ceObj_of_three_quarters_lt hw
  exact hgrad.gradient

private lemma inner_and_norm_grad_ceObj_of_one_le {w : E2} (hw : 1 ≤ ‖w‖ ^ 2) :
    (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ ⟪w, ∇ ceObj w⟫ ∧ ‖∇ ceObj w‖ ≤ 2 * ‖w‖ := by
  have hns : 1 ≤ normSq2 w := by rwa [← norm_sq_eq_normSq2]
  rw [gradient_ceObj_of_three_quarters_lt (by linarith)]
  set t := w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2
  set h := bumpPsi t + t * bumpPsiDeriv t
  have ht_nonneg : 0 ≤ t := by dsimp [t]; positivity
  have hkth : 2 * kappa * |t * h| ≤ 1 / 2 := by
    have hb := abs_bumpPsi_add_mul_deriv_le t
    split_ifs at hb with ht2
    · have hprod : t * |h| ≤ 2 + 4 * smoothDerivBound := by
        calc
          t * |h| ≤ 2 * (1 + 2 * smoothDerivBound) :=
            mul_le_mul ht2 hb (abs_nonneg _) zero_le_two
          _ = 2 + 4 * smoothDerivBound := by ring
      calc
        2 * kappa * |t * h| = 2 * (kappa * (t * |h|)) := by
          rw [abs_mul, abs_of_nonneg ht_nonneg]; ring
        _ ≤ 2 * (kappa * (2 + 4 * smoothDerivBound)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hprod kappa_pos.le) zero_le_two
        _ ≤ 2 * (1 / 4) := mul_le_mul_of_nonneg_left kappa_mul_bound zero_le_two
        _ = 1 / 2 := by ring
    · push Not at ht2
      have hh0 : |h| = 0 := le_antisymm hb (abs_nonneg _)
      rw [abs_mul, hh0, mul_zero, mul_zero]
      norm_num
  have hinner : (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ ⟪w, ceGradOuter w⟫ := by
    rw [inner_eq_coords, norm_sq_eq_normSq2]
    simp only [ceGradOuter, vec2_ofLp_zero, vec2_ofLp_one]
    have hid :
        w.ofLp 0 * (w.ofLp 0 * (1 + kappa * w.ofLp 1 ^ 2 * h)) +
            w.ofLp 1 * (w.ofLp 1 * (1 + kappa * w.ofLp 0 ^ 2 * h)) =
          normSq2 w + 2 * kappa * (t * h) := by
      dsimp [normSq2, t]
      ring
    rw [hid]
    have habs := neg_abs_le (t * h)
    have hmul : -(2 * kappa * |t * h|) ≤ 2 * kappa * (t * h) := by
      nlinarith [kappa_pos]
    linarith
  have hc0 : |w.ofLp 0 * (1 + kappa * w.ofLp 1 ^ 2 * h)| ≤ (5 / 4 : ℝ) * ‖w‖ := by
    have hb := abs_bumpPsi_add_mul_deriv_le t
    have hcoord0 : |w.ofLp 0| ≤ ‖w‖ := by
      have hsq : |w.ofLp 0| ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [sq_abs, norm_sq_eq_normSq2]; dsimp [normSq2]; linarith [sq_nonneg (w.ofLp 1)]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg w) (by linarith)
    have hcoord1 : |w.ofLp 1| ≤ ‖w‖ := by
      have hsq : |w.ofLp 1| ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [sq_abs, norm_sq_eq_normSq2]; dsimp [normSq2]; linarith [sq_nonneg (w.ofLp 0)]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg w) (by linarith)
    split_ifs at hb with ht2
    · by_cases hx1 : 1 ≤ |w.ofLp 0|
      · have hxsq : 1 ≤ w.ofLp 0 ^ 2 := by nlinarith [sq_abs (w.ofLp 0)]
        have hysq : w.ofLp 1 ^ 2 ≤ 2 := by
          have : 1 * w.ofLp 1 ^ 2 ≤ w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2 :=
            mul_le_mul_of_nonneg_right hxsq (sq_nonneg _)
          dsimp [t] at ht2; linarith
        have hterm : kappa * w.ofLp 1 ^ 2 * |h| ≤ 1 / 4 := by
          have h1 : kappa * w.ofLp 1 ^ 2 * |h| ≤ (kappa * 2) * (1 + 2 * smoothDerivBound) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hysq kappa_pos.le) hb (abs_nonneg h)
              (by positivity [kappa_pos])
          calc
            kappa * w.ofLp 1 ^ 2 * |h| ≤ kappa * (2 + 4 * smoothDerivBound) := by linarith
            _ ≤ 1 / 4 := kappa_mul_bound
        rw [abs_mul]
        have habs_term : |kappa * w.ofLp 1 ^ 2 * h| ≤ 1 / 4 := by
          rw [abs_mul, abs_mul, abs_of_nonneg kappa_pos.le, abs_of_nonneg (sq_nonneg (w.ofLp 1))]
          exact hterm
        have h1 : |1 + kappa * w.ofLp 1 ^ 2 * h| ≤ 5 / 4 := by
          calc
            |1 + kappa * w.ofLp 1 ^ 2 * h| ≤ |1| + |kappa * w.ofLp 1 ^ 2 * h| := abs_add_le _ _
            _ ≤ 1 + 1 / 4 := by rw [abs_one]; linarith
            _ = 5 / 4 := by norm_num
        calc
          |w.ofLp 0| * |1 + kappa * w.ofLp 1 ^ 2 * h| ≤ ‖w‖ * (5 / 4) :=
            mul_le_mul hcoord0 h1 (abs_nonneg _) (by positivity)
          _ = (5 / 4) * ‖w‖ := by ring
      · push Not at hx1
        have hxy : |w.ofLp 0| * |w.ofLp 1| ≤ 2 := by
          have hsq : (|w.ofLp 0| * |w.ofLp 1|) ^ 2 = t := by
            dsimp [t]; rw [mul_pow, sq_abs, sq_abs]
          nlinarith [sq_nonneg (|w.ofLp 0| * |w.ofLp 1| - 1)]
        have hterm : kappa * (|w.ofLp 0| * w.ofLp 1 ^ 2) * |h| ≤ (1 / 4) * |w.ofLp 1| := by
          have h1 : |w.ofLp 0| * w.ofLp 1 ^ 2 = (|w.ofLp 0| * |w.ofLp 1|) * |w.ofLp 1| := by
            rw [← sq_abs (w.ofLp 1)]; ring
          rw [h1]
          have h2 :
              kappa * ((|w.ofLp 0| * |w.ofLp 1|) * |w.ofLp 1|) * |h| ≤
                (kappa * (2 * |w.ofLp 1|)) * (1 + 2 * smoothDerivBound) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hxy (abs_nonneg (w.ofLp 1))) kappa_pos.le)
              hb (abs_nonneg h) (by positivity [kappa_pos])
          calc
            kappa * ((|w.ofLp 0| * |w.ofLp 1|) * |w.ofLp 1|) * |h|
                ≤ (kappa * (2 + 4 * smoothDerivBound)) * |w.ofLp 1| := by linarith
            _ ≤ (1 / 4) * |w.ofLp 1| :=
              mul_le_mul_of_nonneg_right kappa_mul_bound (abs_nonneg _)
        have htri : |w.ofLp 0 * (1 + kappa * w.ofLp 1 ^ 2 * h)| ≤
            |w.ofLp 0| + kappa * (|w.ofLp 0| * w.ofLp 1 ^ 2) * |h| := by
          have heq : w.ofLp 0 * (1 + kappa * w.ofLp 1 ^ 2 * h) =
              w.ofLp 0 + kappa * (w.ofLp 0 * w.ofLp 1 ^ 2) * h := by ring
          rw [heq]
          calc
            |w.ofLp 0 + kappa * (w.ofLp 0 * w.ofLp 1 ^ 2) * h|
                ≤ |w.ofLp 0| + |kappa * (w.ofLp 0 * w.ofLp 1 ^ 2) * h| := abs_add_le _ _
            _ = |w.ofLp 0| + kappa * (|w.ofLp 0| * w.ofLp 1 ^ 2) * |h| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg kappa_pos.le,
                abs_of_nonneg (sq_nonneg (w.ofLp 1))]
        linarith
    · push Not at ht2
      have hh0 : h = 0 := abs_eq_zero.1 (le_antisymm hb (abs_nonneg _))
      rw [hh0, mul_zero, add_zero, mul_one]
      linarith [norm_nonneg w]
  have hc1 : |w.ofLp 1 * (1 + kappa * w.ofLp 0 ^ 2 * h)| ≤ (5 / 4 : ℝ) * ‖w‖ := by
    have hb := abs_bumpPsi_add_mul_deriv_le t
    have hcoord0 : |w.ofLp 0| ≤ ‖w‖ := by
      have hsq : |w.ofLp 0| ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [sq_abs, norm_sq_eq_normSq2]; dsimp [normSq2]; linarith [sq_nonneg (w.ofLp 1)]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg w) (by linarith)
    have hcoord1 : |w.ofLp 1| ≤ ‖w‖ := by
      have hsq : |w.ofLp 1| ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [sq_abs, norm_sq_eq_normSq2]; dsimp [normSq2]; linarith [sq_nonneg (w.ofLp 0)]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg w) (by linarith)
    split_ifs at hb with ht2
    · by_cases hy1 : 1 ≤ |w.ofLp 1|
      · have hysq : 1 ≤ w.ofLp 1 ^ 2 := by nlinarith [sq_abs (w.ofLp 1)]
        have hxsq : w.ofLp 0 ^ 2 ≤ 2 := by
          have : w.ofLp 0 ^ 2 * 1 ≤ w.ofLp 0 ^ 2 * w.ofLp 1 ^ 2 :=
            mul_le_mul_of_nonneg_left hysq (sq_nonneg _)
          dsimp [t] at ht2; linarith
        have hterm : kappa * w.ofLp 0 ^ 2 * |h| ≤ 1 / 4 := by
          have h1 : kappa * w.ofLp 0 ^ 2 * |h| ≤ (kappa * 2) * (1 + 2 * smoothDerivBound) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hxsq kappa_pos.le) hb (abs_nonneg h)
              (by positivity [kappa_pos])
          calc
            kappa * w.ofLp 0 ^ 2 * |h| ≤ kappa * (2 + 4 * smoothDerivBound) := by linarith
            _ ≤ 1 / 4 := kappa_mul_bound
        rw [abs_mul]
        have habs_term : |kappa * w.ofLp 0 ^ 2 * h| ≤ 1 / 4 := by
          rw [abs_mul, abs_mul, abs_of_nonneg kappa_pos.le, abs_of_nonneg (sq_nonneg (w.ofLp 0))]
          exact hterm
        have h1 : |1 + kappa * w.ofLp 0 ^ 2 * h| ≤ 5 / 4 := by
          calc
            |1 + kappa * w.ofLp 0 ^ 2 * h| ≤ |1| + |kappa * w.ofLp 0 ^ 2 * h| := abs_add_le _ _
            _ ≤ 1 + 1 / 4 := by rw [abs_one]; linarith
            _ = 5 / 4 := by norm_num
        calc
          |w.ofLp 1| * |1 + kappa * w.ofLp 0 ^ 2 * h| ≤ ‖w‖ * (5 / 4) :=
            mul_le_mul hcoord1 h1 (abs_nonneg _) (by positivity)
          _ = (5 / 4) * ‖w‖ := by ring
      · push Not at hy1
        have hxy : |w.ofLp 1| * |w.ofLp 0| ≤ 2 := by
          have hsq : (|w.ofLp 1| * |w.ofLp 0|) ^ 2 = t := by
            dsimp [t]; rw [mul_pow, sq_abs, sq_abs]; ring
          nlinarith [sq_nonneg (|w.ofLp 1| * |w.ofLp 0| - 1)]
        have hterm : kappa * (|w.ofLp 1| * w.ofLp 0 ^ 2) * |h| ≤ (1 / 4) * |w.ofLp 0| := by
          have h1 : |w.ofLp 1| * w.ofLp 0 ^ 2 = (|w.ofLp 1| * |w.ofLp 0|) * |w.ofLp 0| := by
            rw [← sq_abs (w.ofLp 0)]; ring
          rw [h1]
          have h2 :
              kappa * ((|w.ofLp 1| * |w.ofLp 0|) * |w.ofLp 0|) * |h| ≤
                (kappa * (2 * |w.ofLp 0|)) * (1 + 2 * smoothDerivBound) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hxy (abs_nonneg (w.ofLp 0))) kappa_pos.le)
              hb (abs_nonneg h) (by positivity [kappa_pos])
          calc
            kappa * ((|w.ofLp 1| * |w.ofLp 0|) * |w.ofLp 0|) * |h|
                ≤ (kappa * (2 + 4 * smoothDerivBound)) * |w.ofLp 0| := by linarith
            _ ≤ (1 / 4) * |w.ofLp 0| :=
              mul_le_mul_of_nonneg_right kappa_mul_bound (abs_nonneg _)
        have htri : |w.ofLp 1 * (1 + kappa * w.ofLp 0 ^ 2 * h)| ≤
            |w.ofLp 1| + kappa * (|w.ofLp 1| * w.ofLp 0 ^ 2) * |h| := by
          have heq : w.ofLp 1 * (1 + kappa * w.ofLp 0 ^ 2 * h) =
              w.ofLp 1 + kappa * (w.ofLp 1 * w.ofLp 0 ^ 2) * h := by ring
          rw [heq]
          calc
            |w.ofLp 1 + kappa * (w.ofLp 1 * w.ofLp 0 ^ 2) * h|
                ≤ |w.ofLp 1| + |kappa * (w.ofLp 1 * w.ofLp 0 ^ 2) * h| := abs_add_le _ _
            _ = |w.ofLp 1| + kappa * (|w.ofLp 1| * w.ofLp 0 ^ 2) * |h| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg kappa_pos.le,
                abs_of_nonneg (sq_nonneg (w.ofLp 0))]
        linarith
    · push Not at ht2
      have hh0 : h = 0 := abs_eq_zero.1 (le_antisymm hb (abs_nonneg _))
      rw [hh0, mul_zero, add_zero, mul_one]
      linarith [norm_nonneg w]
  have hnorm : ‖ceGradOuter w‖ ≤ 2 * ‖w‖ := by
    have hsq : ‖ceGradOuter w‖ ^ 2 ≤ (2 * ‖w‖) ^ 2 := by
      rw [norm_sq_eq_normSq2]
      dsimp [normSq2, ceGradOuter, vec2]
      nlinarith [sq_abs (w.ofLp 0 * (1 + kappa * w.ofLp 1 ^ 2 * h)),
        sq_abs (w.ofLp 1 * (1 + kappa * w.ofLp 0 ^ 2 * h)),
        abs_nonneg (w.ofLp 0 * (1 + kappa * w.ofLp 1 ^ 2 * h)),
        abs_nonneg (w.ofLp 1 * (1 + kappa * w.ofLp 0 ^ 2 * h)),
        norm_nonneg w]
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by linarith)
  exact ⟨hinner, hnorm⟩

private lemma ceObj_oldSmoothness :
    OldSmoothnessAssumption ceObj 0 1 (1 / 2) (Real.arccos (1 / 4)) where
  contDiff_three := contDiff_ceObj
  bddBelow := ceObj_nonneg
  d_nonneg := zero_le_one
  eps_nonneg := by norm_num
  beta_nonneg := Real.arccos_nonneg _
  beta_lt_pi_div_two := Real.arccos_lt_pi_div_two.2 (by norm_num)
  norm_grad_ge w hw := by
    rcases inner_and_norm_grad_ceObj_of_one_le hw with ⟨hin, _⟩
    have hw_pos : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
    have hcs : ⟪w, ∇ ceObj w⟫ ≤ ‖w‖ * ‖∇ ceObj w‖ := real_inner_le_norm _ _
    nlinarith
  cos_beta_le w hw := by
    rw [Real.cos_arccos (by norm_num) (by norm_num)]
    rcases inner_and_norm_grad_ceObj_of_one_le hw with ⟨hin, hnorm⟩
    have hw_pos : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
    have hgrad_pos : 0 < ‖∇ ceObj w‖ := by
      have hcs : ⟪w, ∇ ceObj w⟫ ≤ ‖w‖ * ‖∇ ceObj w‖ := real_inner_le_norm _ _
      nlinarith
    rw [le_div_iff₀ (mul_pos hw_pos hgrad_pos)]
    nlinarith

private lemma gradient_ceObj_at_hyperbola {x s : ℝ} (hx : 2 ≤ x) (hs : s ^ 2 = 1) :
    ∇ ceObj (vec2 x (s / x)) =
      vec2 (x * (1 + kappa / x ^ 2)) ((s / x) * (1 + kappa * x ^ 2)) := by
  have hx_ne : x ≠ 0 := by linarith
  have hns : 3 / 4 < normSq2 (vec2 x (s / x)) := by
    dsimp [normSq2, vec2]
    have : 0 ≤ (s / x) ^ 2 := sq_nonneg _
    nlinarith
  rw [gradient_ceObj_of_three_quarters_lt hns]
  have ht : x ^ 2 * (s / x) ^ 2 = 1 := by
    field_simp
    exact hs
  dsimp [ceGradOuter, vec2]
  simp only [ht, bumpPsi_one, bumpPsiDeriv_one]
  congr 1
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    field_simp
    rw [hs]
    ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    ring

/-! ### Exact alternating-hyperbola BRSGD trajectory -/

private def cAdv : ℝ := 2 / kappa

private lemma cAdv_ge_thirtyTwo : 32 ≤ cAdv := by
  dsimp [cAdv]
  have hk := kappa_pos
  have hk16 := kappa_le_one_sixteenth
  rw [le_div_iff₀ hk]
  linarith

private def signSeq (k : ℕ) : ℝ := (-1 : ℝ) ^ k

private lemma signSeq_sq (k : ℕ) : (signSeq k) ^ 2 = 1 := by
  dsimp [signSeq]
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma signSeq_succ (k : ℕ) : signSeq (k + 1) = -signSeq k := by
  dsimp [signSeq]
  rw [pow_succ']
  ring

private def mCoeff (x : ℝ) : ℝ := x + (cAdv - kappa) / x

private def nCoeff (x : ℝ) : ℝ := (cAdv + kappa) * x + 3 / x

private lemma mCoeff_ge_self {x : ℝ} (hx : 2 ≤ x) : x ≤ mCoeff x := by
  dsimp [mCoeff]
  have hc := cAdv_ge_thirtyTwo
  have hk := kappa_le_one_sixteenth
  have hnum : 0 ≤ cAdv - kappa := by linarith
  have hdiv : 0 ≤ (cAdv - kappa) / x := div_nonneg hnum (by linarith)
  linarith

private lemma mCoeff_le {x : ℝ} (hx : 2 ≤ x) : mCoeff x ≤ 2 * cAdv * x := by
  dsimp [mCoeff]
  have hc := cAdv_ge_thirtyTwo
  have hk := kappa_pos
  have hdiv : (cAdv - kappa) / x ≤ cAdv * x := by
    rw [div_le_iff₀ (by linarith)]
    have hx2 : 4 ≤ x * x := by nlinarith
    have h4 : 4 * cAdv ≤ cAdv * (x * x) := by nlinarith
    linarith
  nlinarith [hx, hc, hk]

private lemma nCoeff_ge {x : ℝ} (hx : 2 ≤ x) : cAdv * x ≤ nCoeff x := by
  dsimp [nCoeff]
  have hk := kappa_pos
  have h1 : 0 ≤ kappa * x := by positivity
  have h2 : 0 ≤ 3 / x := by positivity
  linarith

private lemma nCoeff_le {x : ℝ} (hx : 2 ≤ x) : nCoeff x ≤ (cAdv + 2) * x := by
  dsimp [nCoeff]
  have hk := kappa_le_one_sixteenth
  have hdiv : 3 / x ≤ x := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith

private def stepOfX (x : ℝ) : ℝ :=
  let b := nCoeff x * x - mCoeff x / x
  (-b + Real.sqrt (b ^ 2 + 8 * nCoeff x * mCoeff x)) / (2 * nCoeff x * mCoeff x)

private lemma nCoeff_pos {x : ℝ} (hx : 2 ≤ x) : 0 < nCoeff x := by
  have := nCoeff_ge hx
  have := cAdv_ge_thirtyTwo
  nlinarith

private lemma stepOfX_pos {x : ℝ} (hx : 2 ≤ x) : 0 < stepOfX x := by
  have hm : 0 < mCoeff x := lt_of_lt_of_le (by linarith) (mCoeff_ge_self hx)
  have hn : 0 < nCoeff x := nCoeff_pos hx
  dsimp [stepOfX]
  set b := nCoeff x * x - mCoeff x / x
  have hrad : b ^ 2 < b ^ 2 + 8 * nCoeff x * mCoeff x := by nlinarith
  have hsqrt : |b| < Real.sqrt (b ^ 2 + 8 * nCoeff x * mCoeff x) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) hrad
  have hb_le : b ≤ |b| := le_abs_self b
  have hnum : 0 < -b + Real.sqrt (b ^ 2 + 8 * nCoeff x * mCoeff x) := by linarith
  positivity

private lemma stepOfX_quad_eq {x : ℝ} (hx : 2 ≤ x) :
    stepOfX x * nCoeff x = 1 / x + 1 / (x + stepOfX x * mCoeff x) := by
  have hx_pos : 0 < x := by linarith
  have hm : 0 < mCoeff x := lt_of_lt_of_le hx_pos (mCoeff_ge_self hx)
  have hn : 0 < nCoeff x := nCoeff_pos hx
  have hs_pos : 0 < stepOfX x := stepOfX_pos hx
  have hden_pos : 0 < x + stepOfX x * mCoeff x := by positivity
  set b := nCoeff x * x - mCoeff x / x
  set s := stepOfX x
  have hquad : nCoeff x * mCoeff x * s ^ 2 + b * s - 2 = 0 := by
    have hrad_nonneg : 0 ≤ b ^ 2 + 8 * nCoeff x * mCoeff x := by positivity
    have hsq : Real.sqrt (b ^ 2 + 8 * nCoeff x * mCoeff x) ^ 2 =
        b ^ 2 + 8 * nCoeff x * mCoeff x := Real.sq_sqrt hrad_nonneg
    have hlin : 2 * nCoeff x * mCoeff x * s + b =
        Real.sqrt (b ^ 2 + 8 * nCoeff x * mCoeff x) := by
      dsimp [s, stepOfX]
      have hden : 2 * nCoeff x * mCoeff x ≠ 0 := by positivity
      calc
        2 * nCoeff x * mCoeff x *
            ((-b + Real.sqrt (b ^ 2 + 8 * nCoeff x * mCoeff x)) /
              (2 * nCoeff x * mCoeff x)) + b
            = (-b + Real.sqrt (b ^ 2 + 8 * nCoeff x * mCoeff x)) + b := by
          rw [mul_div_cancel₀ _ hden]
        _ = Real.sqrt (b ^ 2 + 8 * nCoeff x * mCoeff x) := by ring
    have hsq2 : (2 * nCoeff x * mCoeff x * s + b) ^ 2 =
        b ^ 2 + 8 * nCoeff x * mCoeff x := by
      rw [hlin, hsq]
    have hfact : 4 * (nCoeff x * mCoeff x) * (nCoeff x * mCoeff x * s ^ 2 + b * s - 2) =
        (2 * nCoeff x * mCoeff x * s + b) ^ 2 - (b ^ 2 + 8 * nCoeff x * mCoeff x) := by
      ring
    have h4 : 4 * (nCoeff x * mCoeff x) * (nCoeff x * mCoeff x * s ^ 2 + b * s - 2) = 0 := by
      linarith
    exact (mul_eq_zero.1 h4).resolve_left (by positivity)
  have hclear : s * nCoeff x * (x * (x + s * mCoeff x)) =
      (1 / x + 1 / (x + s * mCoeff x)) * (x * (x + s * mCoeff x)) := by
    have hrhs : (1 / x + 1 / (x + s * mCoeff x)) * (x * (x + s * mCoeff x)) =
        2 * x + s * mCoeff x := by
      field_simp
      ring
    rw [hrhs]
    have hlhs : s * nCoeff x * (x * (x + s * mCoeff x)) - (2 * x + s * mCoeff x) =
        x * (nCoeff x * mCoeff x * s ^ 2 + b * s - 2) := by
      dsimp [b]
      field_simp
      ring
    rw [hquad, mul_zero] at hlhs
    linarith
  exact mul_right_cancel₀ (mul_pos hx_pos hden_pos).ne' hclear

private lemma stepOfX_le {x : ℝ} (hx : 2 ≤ x) :
    stepOfX x ≤ 1 / (16 * x ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hm : 0 < mCoeff x := lt_of_lt_of_le hx_pos (mCoeff_ge_self hx)
  have hs_pos : 0 < stepOfX x := stepOfX_pos hx
  have hquad := stepOfX_quad_eq hx
  have hinv_le : 1 / (x + stepOfX x * mCoeff x) ≤ 1 / x :=
    one_div_le_one_div_of_le hx_pos (by linarith [mul_pos hs_pos hm])
  have hsum_le : stepOfX x * nCoeff x ≤ 2 / x := by
    have h2 : 1 / x + 1 / x = 2 / x := by ring
    linarith
  have hn : 32 * x ≤ nCoeff x := by
    have := nCoeff_ge hx
    have := cAdv_ge_thirtyTwo
    nlinarith
  have hmul : stepOfX x * (32 * x) ≤ 2 / x := by
    have h1 : stepOfX x * (32 * x) ≤ stepOfX x * nCoeff x :=
      mul_le_mul_of_nonneg_left hn hs_pos.le
    linarith
  rw [le_div_iff₀ (by positivity)]
  have h1 : stepOfX x * (16 * x ^ 2) = (stepOfX x * (32 * x)) * (x / 2) := by ring
  rw [h1]
  calc
    (stepOfX x * (32 * x)) * (x / 2) ≤ (2 / x) * (x / 2) :=
      mul_le_mul_of_nonneg_right hmul (by linarith)
    _ = 1 := by field_simp

private lemma stepOfX_ge {x : ℝ} (hx : 2 ≤ x) :
    1 / ((cAdv + 2) * x ^ 2) ≤ stepOfX x := by
  have hx_pos : 0 < x := by linarith
  have hm : 0 < mCoeff x := lt_of_lt_of_le hx_pos (mCoeff_ge_self hx)
  have hs_pos : 0 < stepOfX x := stepOfX_pos hx
  have hquad := stepOfX_quad_eq hx
  have hinv_nonneg : 0 ≤ 1 / (x + stepOfX x * mCoeff x) := by positivity
  have hn := nCoeff_le hx
  have hmul : 1 / x ≤ stepOfX x * ((cAdv + 2) * x) := by
    have h1 : stepOfX x * nCoeff x ≤ stepOfX x * ((cAdv + 2) * x) :=
      mul_le_mul_of_nonneg_left hn hs_pos.le
    linarith
  rw [div_le_iff₀ (by have := cAdv_ge_thirtyTwo; positivity)]
  have h1 : stepOfX x * ((cAdv + 2) * x ^ 2) = (stepOfX x * ((cAdv + 2) * x)) * x := by ring
  rw [h1]
  calc
    1 = (1 / x) * x := by field_simp
    _ ≤ (stepOfX x * ((cAdv + 2) * x)) * x :=
      mul_le_mul_of_nonneg_right hmul hx_pos.le

private def xSeq : ℕ → ℝ
  | 0 => 2
  | k + 1 => xSeq k + stepOfX (xSeq k) * mCoeff (xSeq k)

private lemma xSeq_ge_two (k : ℕ) : 2 ≤ xSeq k := by
  induction k with
  | zero => simp [xSeq]
  | succ k ih =>
    dsimp [xSeq]
    have hs := stepOfX_pos ih
    have hm := mCoeff_ge_self ih
    nlinarith

private lemma xSeq_sq_le (k : ℕ) :
    (xSeq k) ^ 2 ≤ (4 + (cAdv / 4 + cAdv ^ 2 / 256)) * ((k : ℝ) + 1) := by
  let C : ℝ := cAdv / 4 + cAdv ^ 2 / 256
  have hC_pos : 0 < C := by
    have hc := cAdv_ge_thirtyTwo
    dsimp [C]
    positivity
  have hstep_sq : ∀ n : ℕ, (xSeq (n + 1)) ^ 2 ≤ (xSeq n) ^ 2 + C := by
    intro n
    have hx := xSeq_ge_two n
    have hs := stepOfX_le hx
    have hs_pos := stepOfX_pos hx
    have hm := mCoeff_le hx
    have hm_pos : 0 < mCoeff (xSeq n) := lt_of_lt_of_le (by linarith) (mCoeff_ge_self hx)
    have hsm : stepOfX (xSeq n) * mCoeff (xSeq n) ≤ cAdv / (8 * xSeq n) := by
      calc
        stepOfX (xSeq n) * mCoeff (xSeq n)
            ≤ (1 / (16 * (xSeq n) ^ 2)) * (2 * cAdv * xSeq n) :=
          mul_le_mul hs hm hm_pos.le (by positivity)
        _ = cAdv / (8 * xSeq n) := by field_simp; ring
    have hprod : 2 * xSeq n * (stepOfX (xSeq n) * mCoeff (xSeq n)) ≤ cAdv / 4 := by
      calc
        2 * xSeq n * (stepOfX (xSeq n) * mCoeff (xSeq n))
            ≤ 2 * xSeq n * (cAdv / (8 * xSeq n)) :=
          mul_le_mul_of_nonneg_left hsm (by linarith)
        _ = cAdv / 4 := by field_simp; ring
    have hsq_term : (stepOfX (xSeq n) * mCoeff (xSeq n)) ^ 2 ≤ cAdv ^ 2 / 256 := by
      have h1 : stepOfX (xSeq n) * mCoeff (xSeq n) ≤ cAdv / 16 := by
        calc
          stepOfX (xSeq n) * mCoeff (xSeq n) ≤ cAdv / (8 * xSeq n) := hsm
          _ ≤ cAdv / (8 * 2) := by
            apply div_le_div_of_nonneg_left (by have := cAdv_ge_thirtyTwo; linarith)
              (by norm_num) (by linarith)
          _ = cAdv / 16 := by ring
      calc
        (stepOfX (xSeq n) * mCoeff (xSeq n)) ^ 2 ≤ (cAdv / 16) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hs_pos.le hm_pos.le) h1 2
        _ = cAdv ^ 2 / 256 := by ring
    have hexp : (xSeq (n + 1)) ^ 2 =
        (xSeq n) ^ 2 + 2 * xSeq n * (stepOfX (xSeq n) * mCoeff (xSeq n)) +
          (stepOfX (xSeq n) * mCoeff (xSeq n)) ^ 2 := by
      dsimp [xSeq]
      ring
    have hC_eq : C = cAdv / 4 + cAdv ^ 2 / 256 := rfl
    linarith
  change (xSeq k) ^ 2 ≤ (4 + C) * ((k : ℝ) + 1)
  induction k with
  | zero =>
    simp only [xSeq, Nat.cast_zero, zero_add, mul_one]
    norm_num
    exact hC_pos.le
  | succ k ih =>
    have h1 := hstep_sq k
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast]
    linarith

private lemma xSeq_sq_ge (k : ℕ) :
    (2 / (cAdv + 2)) * ((k : ℝ) + 1) ≤ (xSeq k) ^ 2 := by
  have hc := cAdv_ge_thirtyTwo
  have hstep_sq : ∀ n : ℕ, (xSeq n) ^ 2 + 2 / (cAdv + 2) ≤ (xSeq (n + 1)) ^ 2 := by
    intro n
    have hx := xSeq_ge_two n
    have hs := stepOfX_ge hx
    have hm := mCoeff_ge_self hx
    have hsm : stepOfX (xSeq n) * mCoeff (xSeq n) ≥ (1 / ((cAdv + 2) * (xSeq n) ^ 2)) * xSeq n :=
      mul_le_mul hs hm (by linarith) (stepOfX_pos hx).le
    have hprod : 2 / (cAdv + 2) ≤ 2 * xSeq n * (stepOfX (xSeq n) * mCoeff (xSeq n)) := by
      calc
        2 / (cAdv + 2) = 2 * xSeq n * ((1 / ((cAdv + 2) * (xSeq n) ^ 2)) * xSeq n) := by
          field_simp
        _ ≤ 2 * xSeq n * (stepOfX (xSeq n) * mCoeff (xSeq n)) :=
          mul_le_mul_of_nonneg_left hsm (by linarith)
    dsimp [xSeq]
    nlinarith [sq_nonneg (stepOfX (xSeq n) * mCoeff (xSeq n))]
  induction k with
  | zero =>
    simp only [xSeq, Nat.cast_zero, zero_add, mul_one]
    rw [div_le_iff₀ (by linarith)]
    linarith
  | succ k ih =>
    have h1 := hstep_sq k
    push_cast
    linarith

private def ceStep (k : ℕ) : ℝ := stepOfX (xSeq k)

private lemma ceStep_pos (k : ℕ) : 0 < ceStep k :=
  stepOfX_pos (xSeq_ge_two k)

private lemma not_summable_ceStep : ¬ Summable ceStep := by
  let C : ℝ := (cAdv + 2) * (4 + (cAdv / 4 + cAdv ^ 2 / 256))
  have hC_pos : 0 < C := by
    have hc := cAdv_ge_thirtyTwo
    dsimp [C]
    positivity
  have hlow : ∀ k : ℕ, (1 / C) * ((k : ℝ) + 1)⁻¹ ≤ ceStep k := by
    intro k
    have hx := xSeq_ge_two k
    have hs := stepOfX_ge hx
    have hxsq := xSeq_sq_le k
    have hden : (cAdv + 2) * (xSeq k) ^ 2 ≤ C * ((k : ℝ) + 1) := by
      dsimp [C]
      nlinarith [cAdv_ge_thirtyTwo]
    calc
      (1 / C) * ((k : ℝ) + 1)⁻¹ = 1 / (C * ((k : ℝ) + 1)) := by field_simp
      _ ≤ 1 / ((cAdv + 2) * (xSeq k) ^ 2) :=
        one_div_le_one_div_of_le (by have := cAdv_ge_thirtyTwo; positivity) hden
      _ ≤ ceStep k := hs
  intro hsum
  have hharm_shift : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) := by
    have h1 := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlow hsum
    have h2 := h1.mul_left C
    refine h2.congr fun k ↦ ?_
    rw [← mul_assoc, mul_one_div_cancel hC_pos.ne', one_mul]
  have hharm : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
    (summable_nat_add_iff 1).1 (by simpa [Nat.cast_add, Nat.cast_one] using hharm_shift)
  exact Real.not_summable_natCast_inv hharm

private lemma summable_ceStep_sq : Summable (fun k : ℕ ↦ (ceStep k) ^ 2) := by
  let K : ℝ := ((cAdv + 2) / 32) ^ 2
  have hupp : ∀ k : ℕ, (ceStep k) ^ 2 ≤ K * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have hx := xSeq_ge_two k
    have hs := stepOfX_le hx
    have hxsq := xSeq_sq_ge k
    have hc := cAdv_ge_thirtyTwo
    have hs_le : ceStep k ≤ ((cAdv + 2) / 32) * (1 / ((k : ℝ) + 1)) := by
      calc
        ceStep k ≤ 1 / (16 * (xSeq k) ^ 2) := hs
        _ ≤ 1 / (16 * ((2 / (cAdv + 2)) * ((k : ℝ) + 1))) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = ((cAdv + 2) / 32) * (1 / ((k : ℝ) + 1)) := by field_simp; ring
    calc
      (ceStep k) ^ 2 ≤ (((cAdv + 2) / 32) * (1 / ((k : ℝ) + 1))) ^ 2 :=
        pow_le_pow_left₀ (ceStep_pos k).le hs_le 2
      _ = K * (1 / ((k : ℝ) + 1) ^ 2) := by dsimp [K]; field_simp
  have hbase : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
    have h1 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa [Nat.cast_add, Nat.cast_one] using h1
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hupp (hbase.mul_left K)

/-! ### Process definitions and verification of all hypotheses -/

private def ceW (k : ℕ) (_ : Unit) : E2 :=
  vec2 (xSeq k) (signSeq k / xSeq k)

private def ceG (k : ℕ) (_ : Unit) : E2 :=
  ∇ ceObj (ceW k ())

private def ceA (k : ℕ) (_ : Unit) : E2 :=
  ceG k () + (signSeq k * cAdv) • rot90 (ceG k ())

private lemma ceW_update (k : ℕ) (ω : Unit) :
    ceW (k + 1) ω = ceW k ω - ceStep k • ceA k ω := by
  cases ω
  have hx := xSeq_ge_two k
  have hx_ne : xSeq k ≠ 0 := by linarith
  have hgrad := gradient_ceObj_at_hyperbola hx (signSeq_sq k)
  have hG : ceG k () =
      vec2 (xSeq k * (1 + kappa / (xSeq k) ^ 2))
           ((signSeq k / xSeq k) * (1 + kappa * (xSeq k) ^ 2)) := hgrad
  have hA0 : (ceA k ()).ofLp 0 = -mCoeff (xSeq k) := by
    dsimp [ceA, rot90]
    rw [hG]
    simp only [vec2_ofLp_zero, vec2_ofLp_one]
    have hs2 := signSeq_sq k
    dsimp [mCoeff, cAdv]
    have hk_ne : kappa ≠ 0 := kappa_pos.ne'
    calc
      xSeq k * (1 + kappa / (xSeq k) ^ 2) +
          signSeq k * (2 / kappa) * -((signSeq k / xSeq k) * (1 + kappa * (xSeq k) ^ 2))
          = xSeq k + kappa / xSeq k -
              (signSeq k) ^ 2 * ((2 / kappa) / xSeq k + 2 * xSeq k) := by field_simp; ring
      _ = xSeq k + kappa / xSeq k - 1 * ((2 / kappa) / xSeq k + 2 * xSeq k) := by rw [hs2]
      _ = -(xSeq k + (2 / kappa - kappa) / xSeq k) := by field_simp; ring
  have hA1 : (ceA k ()).ofLp 1 = signSeq k * nCoeff (xSeq k) := by
    dsimp [ceA, rot90]
    rw [hG]
    simp only [vec2_ofLp_zero, vec2_ofLp_one]
    dsimp [nCoeff, cAdv]
    have hk_ne : kappa ≠ 0 := kappa_pos.ne'
    field_simp
    ring
  ext i
  fin_cases i
  · change (vec2 (xSeq (k + 1)) (signSeq (k + 1) / xSeq (k + 1))).ofLp 0 =
      (vec2 (xSeq k) (signSeq k / xSeq k)).ofLp 0 - ceStep k * (ceA k ()).ofLp 0
    simp only [vec2_ofLp_zero, xSeq, ceStep]
    rw [hA0]
    ring
  · change (vec2 (xSeq (k + 1)) (signSeq (k + 1) / xSeq (k + 1))).ofLp 1 =
      (vec2 (xSeq k) (signSeq k / xSeq k)).ofLp 1 - ceStep k * (ceA k ()).ofLp 1
    simp only [vec2_ofLp_one, signSeq_succ]
    rw [hA1]
    have hquad := stepOfX_quad_eq hx
    have hden_ne : xSeq k + stepOfX (xSeq k) * mCoeff (xSeq k) ≠ 0 := by
      have := xSeq_ge_two (k + 1)
      dsimp [xSeq] at this
      linarith
    have hstep_eq : ceStep k * nCoeff (xSeq k) =
        1 / xSeq k + 1 / (xSeq k + stepOfX (xSeq k) * mCoeff (xSeq k)) := hquad
    have hrem : signSeq k / xSeq k - ceStep k * (signSeq k * nCoeff (xSeq k)) =
        signSeq k * (1 / xSeq k - ceStep k * nCoeff (xSeq k)) := by ring
    rw [hrem, hstep_eq]
    dsimp [xSeq]
    ring

private lemma condExp_dirac_fn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : Unit → E) :
    (Measure.dirac () : Measure Unit)[f | (⊥ : Filtration ℕ (⊤ : MeasurableSpace Unit)) k] =
      fun _ : Unit ↦ f () := by
  have hf : f = fun _ : Unit ↦ f () := by ext ⟨⟩; rfl
  rw [hf]
  exact condExp_const ((⊥ : Filtration ℕ (⊤ : MeasurableSpace Unit)).le k) (f ())

private lemma ce_adaptedBrsgd :
    IsAdaptedBrsgd (⊥ : Filtration ℕ (⊤ : MeasurableSpace Unit)) (Measure.dirac ())
      ceStep ceW ceA ceG where
  step_pos := ceStep_pos
  update_eq := ceW_update
  adapted_w _ := stronglyMeasurable_const
  integrable_w k := integrable_const (ceW k ())
  integrable_sq_w k := integrable_const (‖ceW k ()‖ ^ 2)
  integrable_A k := integrable_const (ceA k ())
  integrable_sq_A k := integrable_const (‖ceA k ()‖ ^ 2)
  integrable_G k := integrable_const (ceG k ())
  integrable_sq_G k := integrable_const (‖ceG k ()‖ ^ 2)

private lemma ce_alphaByzantineResilient :
    IsAlphaByzantineResilient (⊥ : Filtration ℕ (⊤ : MeasurableSpace Unit)) (Measure.dirac ())
      ceObj ceW ceA ceG 0 (1 + cAdv ^ 2) 1 where
  alpha_nonneg := le_rfl
  alpha_lt_pi_div_two := by positivity
  c1_pos := by positivity
  c2_pos := zero_lt_one
  inner_condExp_ge k := by
    rw [condExp_dirac_fn k]
    refine Eventually.of_forall fun ω ↦ ?_
    simp only [Real.sin_zero, sub_zero, one_mul, ceA, ceG, inner_add_rot90_self, le_refl]
  condExp_norm_sq_le k := by
    rw [condExp_dirac_fn k, condExp_dirac_fn k, condExp_dirac_fn k]
    refine Eventually.of_forall fun ω ↦ ?_
    have hA : ‖ceA k ()‖ ^ 2 = (1 + cAdv ^ 2) * ‖ceG k ()‖ ^ 2 := by
      dsimp [ceA]
      rw [norm_add_rot90_sq, mul_pow, signSeq_sq, one_mul]
    rw [hA]
    nlinarith [sq_nonneg ‖ceG k ()‖]
  condExp_norm_cube_le := by
    refine ⟨(1 + cAdv ^ 2) ^ 3, 0, 0, fun k ↦ ?_⟩
    rw [condExp_dirac_fn k, condExp_dirac_fn k, condExp_dirac_fn k, condExp_dirac_fn k]
    refine Eventually.of_forall fun ω ↦ ?_
    have hA2 : ‖ceA k ()‖ ^ 2 = (1 + cAdv ^ 2) * ‖ceG k ()‖ ^ 2 := by
      dsimp [ceA]
      rw [norm_add_rot90_sq, mul_pow, signSeq_sq, one_mul]
    have hA_le : ‖ceA k ()‖ ≤ (1 + cAdv ^ 2) * ‖ceG k ()‖ := by
      have hsq : ‖ceA k ()‖ ^ 2 ≤ ((1 + cAdv ^ 2) * ‖ceG k ()‖) ^ 2 := by
        rw [hA2, mul_pow]
        have h1 : 1 ≤ 1 + cAdv ^ 2 := by nlinarith
        nlinarith [sq_nonneg ‖ceG k ()‖]
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by linarith)
    have hcube : ‖ceA k ()‖ ^ 3 ≤ ((1 + cAdv ^ 2) * ‖ceG k ()‖) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) hA_le 3
    rw [mul_pow] at hcube
    linarith
  condExp_norm_fourth_le := by
    refine ⟨(1 + cAdv ^ 2) ^ 2, 0, 0, 0, 0, fun k ↦ ?_⟩
    rw [condExp_dirac_fn k, condExp_dirac_fn k, condExp_dirac_fn k, condExp_dirac_fn k,
      condExp_dirac_fn k]
    refine Eventually.of_forall fun ω ↦ ?_
    have hA2 : ‖ceA k ()‖ ^ 2 = (1 + cAdv ^ 2) * ‖ceG k ()‖ ^ 2 := by
      dsimp [ceA]
      rw [norm_add_rot90_sq, mul_pow, signSeq_sq, one_mul]
    have hA4 : ‖ceA k ()‖ ^ 4 = (1 + cAdv ^ 2) ^ 2 * ‖ceG k ()‖ ^ 4 := by
      calc
        ‖ceA k ()‖ ^ 4 = (‖ceA k ()‖ ^ 2) ^ 2 := by ring
        _ = ((1 + cAdv ^ 2) * ‖ceG k ()‖ ^ 2) ^ 2 := by rw [hA2]
        _ = (1 + cAdv ^ 2) ^ 2 * ‖ceG k ()‖ ^ 4 := by ring
    linarith

private lemma ce_oldGradientAssumption :
    OldGradientAssumption (⊥ : Filtration ℕ (⊤ : MeasurableSpace Unit)) (Measure.dirac ())
      ceObj ceW ceG 0 4 0 8 0 16 where
  unbiased k := by
    rw [condExp_dirac_fn k]
    exact Eventually.of_forall fun _ ↦ rfl
  a2_nonneg := le_rfl
  b2_nonneg := by norm_num
  a3_nonneg := le_rfl
  b3_nonneg := by norm_num
  a4_nonneg := le_rfl
  b4_nonneg := by norm_num
  condExp_norm_sq_le k := by
    rw [condExp_dirac_fn k]
    refine Eventually.of_forall fun _ ↦ ?_
    have hw : 1 ≤ ‖ceW k ()‖ ^ 2 := by
      rw [norm_sq_eq_normSq2]
      dsimp [normSq2, ceW, vec2]
      have hx := xSeq_ge_two k
      nlinarith [sq_nonneg (signSeq k / xSeq k)]
    have hgrad := (inner_and_norm_grad_ceObj_of_one_le hw).2
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hgrad 2
    dsimp [ceG]
    linarith
  condExp_norm_cube_le k := by
    rw [condExp_dirac_fn k]
    refine Eventually.of_forall fun _ ↦ ?_
    have hw : 1 ≤ ‖ceW k ()‖ ^ 2 := by
      rw [norm_sq_eq_normSq2]
      dsimp [normSq2, ceW, vec2]
      have hx := xSeq_ge_two k
      nlinarith [sq_nonneg (signSeq k / xSeq k)]
    have hgrad := (inner_and_norm_grad_ceObj_of_one_le hw).2
    have hcube := pow_le_pow_left₀ (norm_nonneg _) hgrad 3
    dsimp [ceG]
    linarith
  condExp_norm_fourth_le k := by
    rw [condExp_dirac_fn k]
    refine Eventually.of_forall fun _ ↦ ?_
    have hw : 1 ≤ ‖ceW k ()‖ ^ 2 := by
      rw [norm_sq_eq_normSq2]
      dsimp [normSq2, ceW, vec2]
      have hx := xSeq_ge_two k
      nlinarith [sq_nonneg (signSeq k / xSeq k)]
    have hgrad := (inner_and_norm_grad_ceObj_of_one_le hw).2
    have hfourth := pow_le_pow_left₀ (norm_nonneg _) hgrad 4
    dsimp [ceG]
    linarith

/-! ### Public refutation theorem -/

/-- **Counterexample to literally quoted Theorem 2.6** (`\label{thm_old_convergence}`,
`main_arxiv.tex:311–323`):
without Blanchard et al. (2017)'s cone-angle condition
$\cos(\alpha)\|\mathbb{E}_k[A_k]\|\|\nabla F(w_k)\| \le \langle \mathbb{E}_k[A_k], \nabla
F(w_k)\rangle$,
Assumptions 2.2, 2.4, and 2.5 together with $\alpha + \beta < \pi / 2$, $m > 2q + 2$,
equation (2.10), $\sum_{k=0}^\infty \alpha_k = \infty$, and $\sum_{k=0}^\infty \alpha_k^2 < \infty$
do not imply $\lim_{k \to \infty} \|\nabla F(w_k)\| = 0$ almost surely. -/
theorem errata_thm_2_6_false_without_cone_angle :
    ∃ (d m q : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
      (F_low D ε β α C₁ C₂ A₂ B₂ A₃ B₃ A₄ B₄ : ℝ)
      (step : ℕ → ℝ) (w A G : ℕ → Unit → EuclideanSpace ℝ (Fin d)),
      let ℱ : Filtration ℕ (⊤ : MeasurableSpace Unit) := ⊥
      let μ : Measure Unit := Measure.dirac ()
      IsAlphaByzantineResilient ℱ μ F w A G α C₁ C₂ ∧
        OldSmoothnessAssumption F F_low D ε β ∧
        OldGradientAssumption ℱ μ F w G A₂ B₂ A₃ B₃ A₄ B₄ ∧
        IsAdaptedBrsgd ℱ μ step w A G ∧
        α + β < Real.pi / 2 ∧
        2 * q + 2 < m ∧
        (∀ k : ℕ, ∀ᵐ ω ∂μ,
          blanchardEta m q *
              Real.sqrt (μ[fun ω' ↦ ‖G k ω' - ∇ F (w k ω')‖ ^ 2 | ℱ k] ω) ≤
            Real.sin α * ‖∇ F (w k ω)‖) ∧
        ¬ Summable step ∧
        Summable (fun k ↦ (step k) ^ 2) ∧
        ¬ (∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖∇ F (w k ω)‖) atTop (nhds 0)) := by
  refine ⟨2, 5, 1, ceObj, 0, 1, 1 / 2, Real.arccos (1 / 4), 0, 1 + cAdv ^ 2, 1,
    0, 4, 0, 8, 0, 16, ceStep, ceW, ceA, ceG, ?_⟩
  dsimp only
  refine ⟨ce_alphaByzantineResilient, ceObj_oldSmoothness, ce_oldGradientAssumption,
    ce_adaptedBrsgd, ?_, by norm_num, ?_, not_summable_ceStep, summable_ceStep_sq, ?_⟩
  · rw [zero_add]
    exact Real.arccos_lt_pi_div_two.2 (by norm_num)
  · intro k
    have hzero : (fun ω' : Unit ↦ ‖ceG k ω' - ∇ ceObj (ceW k ω')‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext ω'
      simp [ceG]
    rw [hzero, condExp_dirac_fn k]
    refine Eventually.of_forall fun ω ↦ ?_
    simp [Real.sqrt_zero]
  · intro hae
    rcases hae.exists with ⟨⟨⟩, hae⟩
    have hlow : ∀ k : ℕ, (1 / 2 : ℝ) ≤ ‖∇ ceObj (ceW k ())‖ := by
      intro k
      have hw : 1 ≤ ‖ceW k ()‖ ^ 2 := by
        rw [norm_sq_eq_normSq2]
        dsimp [normSq2, ceW, vec2]
        have hx := xSeq_ge_two k
        nlinarith [sq_nonneg (signSeq k / xSeq k)]
      exact ceObj_oldSmoothness.norm_grad_ge (ceW k ()) hw
    have hle := ge_of_tendsto' hae hlow
    norm_num at hle

end Counterexample

end Papers.arxiv_2208_11879
