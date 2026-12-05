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
import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import Mathlib.Analysis.Calculus.Deriv.Pow
import Papers.arxiv_2211_16003.EllipticExtrema
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Parabolic Taylor Remainder and Measurable Closed-Ball Extremum Selections

Establishes the uniform parabolic second-order Taylor remainder bound on backward parabolic
cylinders $\overline{B_\varepsilon(x)} \times [t - \varepsilon^2 / A, t]$ and constructs
Borel-measurable closed-ball extremum selections across spatial slices for $C^2$ test functions on
$\mathbb{R}^N \times \mathbb{R}$, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_16003.parabolicTaylorRem`,
  `Papers.arxiv_2211_16003.parabolic_uniform_taylor`: parabolic Taylor remainder and uniform
  $o(\varepsilon^2)$ bound on $\overline{B_\varepsilon(x)} \times [t - \varepsilon^2 / A, t]$.
* `Papers.arxiv_2211_16003.parabolicBallMinPoint`,
  `Papers.arxiv_2211_16003.parabolicBallMaxPoint`: Borel-measurable closed-ball extremum
  selections on spatial slices, together with measurability, membership, optimality, and
  slice-continuity/integrability lemmas.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.16003`), Section 4:
*  (parabolic Taylor remainder and measurable slice extremum points
  $x^{\varepsilon, s}_1, x^{\varepsilon, s}_2$): `parabolicTaylorRem`, `parabolic_uniform_taylor`,
  `parabolicBallMinPoint`, `parabolicBallMaxPoint`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_16003

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient

/-! ### Parabolic Second-Order Taylor Remainder -/

section TaylorHelpers

private lemma hasDerivAt_line_banach {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (φ : H → ℝ) (z h : H) (τ : ℝ) (hφ : ContDiffAt ℝ 2 φ (z + τ • h)) :
    HasDerivAt (fun s : ℝ ↦ φ (z + s • h)) (fderiv ℝ φ (z + τ • h) h) τ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ z + s • h) h τ := by
    simpa using ((hasDerivAt_id τ).smul_const h).const_add z
  exact (hφ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt τ h1

private lemma hasDerivAt_line_deriv_banach {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (φ : H → ℝ) (z h : H) (τ : ℝ) (hφ : ContDiffAt ℝ 2 φ (z + τ • h)) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ φ (z + s • h) h)
      (fderiv ℝ (fderiv ℝ φ) (z + τ • h) h h) τ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ z + s • h) h τ := by
    simpa using ((hasDerivAt_id τ).smul_const h).const_add z
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (z + τ • h)) (z + τ • h) :=
    hφ.hasFDerivAt_fderiv (by norm_num)
  have h3 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ φ (z + s • h))
      (fderiv ℝ (fderiv ℝ φ) (z + τ • h) h) τ :=
    h2.comp_hasDerivAt τ h1
  exact by simpa using h3.clm_apply (hasDerivAt_const τ h)

private lemma banach_taylor_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {φ : H → ℝ} {x : H} (hφ : ContDiffAt ℝ 2 φ x) :
    ∀ η > 0, ∃ r > 0, ∀ h : H, ‖h‖ < r →
      |φ (x + h) - φ x - fderiv ℝ φ x h -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) x h h| ≤ η * ‖h‖ ^ 2 := by
  intro η hη
  have hcontH : ContinuousAt (fderiv ℝ (fderiv ℝ φ)) x := by
    have hc1 : ContDiffAt ℝ 1 (fderiv ℝ φ) x := hφ.fderiv_right (m := 1) (by norm_num)
    have hc2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ φ)) x := hc1.fderiv_right (m := 0) (by norm_num)
    exact hc2.continuousAt
  have hcontφ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 φ y :=
    hφ.eventually (by norm_num)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hcontφ
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
    (hcontH.eventually (Metric.ball_mem_nhds (fderiv ℝ (fderiv ℝ φ) x)
      (mul_pos (by norm_num : (0 : ℝ) < 2) hη)))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun h hh ↦ ?_⟩
  have hh₁ : ‖h‖ < r₁ := lt_of_lt_of_le hh (min_le_left _ _)
  have hh₂ : ‖h‖ < r₂ := lt_of_lt_of_le hh (min_le_right _ _)
  set q : ℝ := fderiv ℝ (fderiv ℝ φ) x h h
  set g : ℝ → ℝ := fun τ ↦ φ (x + τ • h) - (1 / 2 : ℝ) * q * τ ^ 2
  have hdist_le : ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ 1 → dist (x + τ • h) x ≤ ‖h‖ := by
    intro τ hτ0 hτ1
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ0]
    simpa using mul_le_mul_of_nonneg_right hτ1 (norm_nonneg h)
  have hg_cd : ∀ τ ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ 2 g τ := by
    intro τ hτ
    rw [uIcc_of_le zero_le_one] at hτ
    have hline : ContDiffAt ℝ 2 (fun s : ℝ ↦ x + s • h) τ :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    exact ((hball₁ ((hdist_le hτ.1 hτ.2).trans_lt hh₁)).comp τ hline).sub
      (contDiffAt_const.mul (contDiffAt_id.pow 2))
  have hg1 : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (fderiv ℝ φ (x + τ • h) h - q * τ) τ := by
    intro τ hτ
    have hd1 := hasDerivAt_line_banach φ x h τ (hball₁ ((hdist_le hτ.1 hτ.2).trans_lt hh₁))
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * q * s ^ 2) (q * τ) τ := by
      convert ((hasDerivAt_pow 2 τ).const_mul ((1 / 2 : ℝ) * q)) using 1
      ring
    exact hd1.sub hd2
  have hg2 : ∀ τ ∈ uIoo (0 : ℝ) 1,
      |iteratedDeriv 2 g τ| ≤ (2 * η) * ‖h‖ ^ 2 := by
    intro τ hτ
    rw [uIoo_of_le zero_le_one] at hτ
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 τ := Icc_mem_nhds hτ.1 hτ.2
    have heq : deriv g =ᶠ[𝓝 τ] fun s : ℝ ↦ fderiv ℝ φ (x + s • h) h - q * s := by
      filter_upwards [hmem] with s hs using (hg1 s hs).deriv
    have hd_rhs : HasDerivAt (fun s : ℝ ↦ fderiv ℝ φ (x + s • h) h - q * s)
        (fderiv ℝ (fderiv ℝ φ) (x + τ • h) h h - q) τ :=
      (hasDerivAt_line_deriv_banach φ x h τ
        (hball₁ ((hdist_le (le_of_lt hτ.1) (le_of_lt hτ.2)).trans_lt hh₁))).sub
        (by simpa using (hasDerivAt_id τ).const_mul q)
    have hd_g : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ φ) (x + τ • h) h h - q) τ :=
      hd_rhs.congr_of_eventuallyEq heq
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_g.deriv]
    have hsub : fderiv ℝ (fderiv ℝ φ) (x + τ • h) h h - q =
        (fderiv ℝ (fderiv ℝ φ) (x + τ • h) - fderiv ℝ (fderiv ℝ φ) x) h h := by
      simp [q]
    rw [hsub]
    have hcs : |(fderiv ℝ (fderiv ℝ φ) (x + τ • h) - fderiv ℝ (fderiv ℝ φ) x) h h| ≤
        ‖fderiv ℝ (fderiv ℝ φ) (x + τ • h) - fderiv ℝ (fderiv ℝ φ) x‖ * ‖h‖ ^ 2 := by
      calc |(fderiv ℝ (fderiv ℝ φ) (x + τ • h) - fderiv ℝ (fderiv ℝ φ) x) h h|
          = ‖(fderiv ℝ (fderiv ℝ φ) (x + τ • h) - fderiv ℝ (fderiv ℝ φ) x) h h‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖(fderiv ℝ (fderiv ℝ φ) (x + τ • h) - fderiv ℝ (fderiv ℝ φ) x) h‖ * ‖h‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ φ) (x + τ • h) - fderiv ℝ (fderiv ℝ φ) x‖ * ‖h‖) * ‖h‖ := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (fderiv ℝ φ) (x + τ • h) - fderiv ℝ (fderiv ℝ φ) x‖ * ‖h‖ ^ 2 := by ring
    have hop : ‖fderiv ℝ (fderiv ℝ φ) (x + τ • h) - fderiv ℝ (fderiv ℝ φ) x‖ ≤ 2 * η := by
      rw [← dist_eq_norm]
      exact le_of_lt (hball₂ ((hdist_le (le_of_lt hτ.1) (le_of_lt hτ.2)).trans_lt hh₂))
    exact hcs.trans (mul_le_mul_of_nonneg_right hop (sq_nonneg ‖h‖))
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (n := 1) (x₀ := 0) (x := 1) hg_cd hg2
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    iteratedDeriv_one, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add, mul_one,
    inv_one, one_mul, sub_zero, one_pow, smul_eq_mul] at hrem
  have hg0 : g 0 = φ x := by simp [g]
  have hg1_val : g 1 = φ (x + h) - (1 / 2 : ℝ) * q := by simp [g]
  have hdg0 : deriv g 0 = fderiv ℝ φ x h := by
    have h0 := (hg1 0 (left_mem_Icc.mpr zero_le_one)).deriv
    simpa using h0
  rw [hg1_val, hg0, hdg0] at hrem
  have hsimp : φ (x + h) - (1 / 2 : ℝ) * q - (φ x + fderiv ℝ φ x h) =
      φ (x + h) - φ x - fderiv ℝ φ x h - (1 / 2 : ℝ) * q := by ring
  rw [hsimp] at hrem
  have hbound : (2 * η) * ‖h‖ ^ 2 * |(1 : ℝ)| ^ (1 + 1) / ((1 + 1 : ℕ).factorial : ℝ) =
      η * ‖h‖ ^ 2 := by
    norm_num [Nat.factorial]
    ring
  exact hrem.trans_eq hbound

private lemma spaceGrad_inner_eq_fderiv {N : ℕ} (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) (hφ : ContDiffAt ℝ 2 φ (x, t))
    (h : EuclideanSpace ℝ (Fin N)) :
    ⟪spaceGrad φ x t, h⟫_ℝ = fderiv ℝ φ (x, t) (h, 0) := by
  rw [spaceGrad_def]
  have h2 : spaceSlice φ t = fun y ↦ φ (y, t) := funext fun y ↦ spaceSlice_def φ t y
  have hdiff_s : DifferentiableAt ℝ (spaceSlice φ t) x := by
    rw [h2]
    exact (hφ.comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  rw [← toDual_apply_apply, toDual_gradient, ← hdiff_s.hasFDerivAt.fderiv]
  have hcomp : HasFDerivAt (fun y ↦ φ (y, t))
      ((fderiv ℝ φ (x, t)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ)) x :=
    (hφ.differentiableAt (by norm_num)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
  rw [h2, hcomp.fderiv]
  rfl

private lemma timeDeriv_eq_fderiv {N : ℕ} (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) (hφ : ContDiffAt ℝ 2 φ (x, t)) :
    timeDeriv φ x t = fderiv ℝ φ (x, t) (0, 1) := by
  rw [timeDeriv_def]
  have hcomp : HasDerivAt (fun s : ℝ ↦ φ (x, s)) (fderiv ℝ φ (x, t) (0, 1)) t :=
    (hφ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have h2 : timeSlice φ x = fun s ↦ φ (x, s) := funext fun s ↦ timeSlice_def φ x s
  rw [h2, hcomp.deriv]

private lemma spaceHessian_inner_eq_fderiv_fderiv {N : ℕ}
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (hφ : ContDiffAt ℝ 2 φ (x, t)) (h : EuclideanSpace ℝ (Fin N)) :
    ⟪spaceHessian φ x t h, h⟫_ℝ = fderiv ℝ (fderiv ℝ φ) (x, t) (h, 0) (h, 0) := by
  rw [spaceHessian_def, TauCeti.inner_hessianOperator_left]
  have h2 : spaceSlice φ t = fun y ↦ φ (y, t) := funext fun y ↦ spaceSlice_def φ t y
  rw [h2]
  have hinl : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ (y, t)) x :=
    contDiffAt_id.prodMk contDiffAt_const
  have hcomp := TauCeti.fderiv_fderiv_comp_apply (φ := fun y : EuclideanSpace ℝ (Fin N) ↦ (y, t))
    hφ hinl h h
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦ (y, t)) x =
      ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ :=
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)).fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦ (y, t))) x = 0 := by
    have heq : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦ (y, t)) =
        fun _ ↦ ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ := by
      ext1 y
      exact ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)).fderiv
    rw [heq, fderiv_const_apply]
  change fderiv ℝ (fderiv ℝ (φ ∘ fun y : EuclideanSpace ℝ (Fin N) ↦ (y, t))) x h h = _
  rw [hcomp, hfd, hfd2]
  simp

/-- Parabolic Taylor remainder
$\phi(y, s) - \phi(x, t) - \langle \nabla_x \phi(x, t), y - x \rangle - \phi_t(x, t)(s - t) -
\frac{1}{2}\langle D^2_x \phi(x, t)(y - x), y - x \rangle$ on $\mathbb{R}^N \times \mathbb{R}$. -/
def parabolicTaylorRem {N : ℕ} (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (s : ℝ) : ℝ :=
  φ (y, s) - φ (x, t) - ⟪spaceGrad φ x t, y - x⟫_ℝ - timeDeriv φ x t * (s - t) -
    (1 / 2 : ℝ) * ⟪spaceHessian φ x t (y - x), y - x⟫_ℝ

theorem parabolicTaylorRem_def {N : ℕ} (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (s : ℝ) :
    parabolicTaylorRem φ x t y s =
      φ (y, s) - φ (x, t) - ⟪spaceGrad φ x t, y - x⟫_ℝ - timeDeriv φ x t * (s - t) -
        (1 / 2 : ℝ) * ⟪spaceHessian φ x t (y - x), y - x⟫_ℝ := by
  rw [parabolicTaylorRem]

/-- Uniform $o(\varepsilon^2)$ parabolic Taylor bound on the backward cylinder
$\overline{B_\varepsilon(x)} \times [t - \varepsilon^2 / A, t]$ for a $C^2$ function at $(x, t)$. -/
theorem parabolic_uniform_taylor {N : ℕ} {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {t A : ℝ} (hφ : ContDiffAt ℝ 2 φ (x, t)) (hA : 0 < A) :
    ∀ η > 0, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∀ y ∈ Metric.closedBall x ε, ∀ s ∈ Set.Icc (t - ε ^ 2 / A) t,
        |parabolicTaylorRem φ x t y s| ≤ η * ε ^ 2 := by
  intro η hη
  set B2 := fderiv ℝ (fderiv ℝ φ) (x, t)
  set C : ℝ := ‖B2‖ + 1
  have hC : 0 < C := by positivity
  set η₀ : ℝ := η / (4 * (1 + 1 / A ^ 2))
  have hη₀ : 0 < η₀ := by positivity
  obtain ⟨r, hr, htaylor⟩ := banach_taylor_bound hφ η₀ hη₀
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < ε ∧ ε < min 1 (r / 2) ∧ ε ^ 2 / A < r / 2 ∧
        C * (ε / A + ε ^ 2 / (2 * A ^ 2)) ≤ η / 2 := by
    have h1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := eventually_mem_nhdsWithin
    have h2 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < min 1 (r / 2) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min one_pos (half_pos hr)))
    have h3 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ^ 2 / A < r / 2 := by
      have hc : Continuous fun ε : ℝ ↦ ε ^ 2 / A := by continuity
      refine nhdsWithin_le_nhds (hc.continuousAt.eventually (Iio_mem_nhds ?_))
      simpa using half_pos hr
    have h4 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        C * (ε / A + ε ^ 2 / (2 * A ^ 2)) ≤ η / 2 := by
      have hc : Continuous fun ε : ℝ ↦ C * (ε / A + ε ^ 2 / (2 * A ^ 2)) := by continuity
      refine nhdsWithin_le_nhds (hc.continuousAt.eventually (Iic_mem_nhds ?_))
      simpa using half_pos hη
    exact h1.and (h2.and (h3.and h4))
  filter_upwards [hev] with ε ⟨hε0, hεr, hεA, hεC⟩ y hy s hs
  rw [parabolicTaylorRem_def]
  have hy_norm : ‖y - x‖ ≤ ε := by simpa [dist_eq_norm] using hy
  have hs_abs : |s - t| ≤ ε ^ 2 / A := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  set z : EuclideanSpace ℝ (Fin N) × ℝ := (y - x, s - t)
  have hz_eq : (x, t) + z = (y, s) := by
    ext <;> simp [z]
  have hz_norm_lt : ‖z‖ < r := by
    rw [Prod.norm_def]
    refine max_lt ?_ ?_
    · exact lt_of_le_of_lt hy_norm
        ((lt_of_lt_of_le hεr (min_le_right _ _)).trans (half_lt_self hr))
    · exact (lt_of_le_of_lt hs_abs hεA).trans (half_lt_self hr)
  have hz_norm_sq : ‖z‖ ^ 2 ≤ ε ^ 2 * (1 + 1 / A ^ 2) := by
    rw [Prod.norm_def]
    have hmax : max ‖y - x‖ |s - t| ^ 2 ≤ ‖y - x‖ ^ 2 + |s - t| ^ 2 := by
      rcases le_total ‖y - x‖ |s - t| with hle | hle
      · rw [max_eq_right hle]
        linarith [sq_nonneg ‖y - x‖]
      · rw [max_eq_left hle]
        linarith [sq_nonneg |s - t|]
    have hε1 : ε ≤ 1 := le_of_lt (lt_of_lt_of_le hεr (min_le_left _ _))
    have hε4 : ε ^ 4 ≤ ε ^ 2 := by
      have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
      calc ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
        _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hε2_le (sq_nonneg ε)
        _ = ε ^ 2 := mul_one _
    calc max ‖y - x‖ |s - t| ^ 2
        ≤ ‖y - x‖ ^ 2 + |s - t| ^ 2 := hmax
      _ ≤ ε ^ 2 + (ε ^ 2 / A) ^ 2 := by gcongr
      _ = ε ^ 2 + ε ^ 4 / A ^ 2 := by ring
      _ ≤ ε ^ 2 + ε ^ 2 / A ^ 2 := by gcongr
      _ = ε ^ 2 * (1 + 1 / A ^ 2) := by ring
  have hmain := htaylor z hz_norm_lt
  rw [hz_eq] at hmain
  have hgrad_decomp : fderiv ℝ φ (x, t) z =
      ⟪spaceGrad φ x t, y - x⟫_ℝ + timeDeriv φ x t * (s - t) := by
    rw [spaceGrad_inner_eq_fderiv φ x t hφ, timeDeriv_eq_fderiv φ x t hφ]
    have hsplit : z = (y - x, 0) + (s - t) • ((0 : EuclideanSpace ℝ (Fin N)), (1 : ℝ)) := by
      ext <;> simp [z]
    rw [hsplit, map_add, map_smul, smul_eq_mul, mul_comm]
  set cross : ℝ := B2 (y - x, 0) (0, s - t) + B2 (0, s - t) (y - x, 0) + B2 (0, s - t) (0, s - t)
  have hhess_decomp : fderiv ℝ (fderiv ℝ φ) (x, t) z z =
      ⟪spaceHessian φ x t (y - x), y - x⟫_ℝ + cross := by
    rw [spaceHessian_inner_eq_fderiv_fderiv φ x t hφ]
    change B2 z z = _
    have hsplit : z = (y - x, 0) + (0, s - t) := by ext <;> simp [z]
    rw [hsplit]
    simp only [map_add, add_apply]
    dsimp [cross]
    ring
  have hcross_bound : |cross| ≤ C * (2 * (ε ^ 3 / A) + ε ^ 4 / A ^ 2) := by
    have hb1 : |B2 (y - x, 0) (0, s - t)| ≤ ‖B2‖ * ‖y - x‖ * |s - t| := by
      calc |B2 (y - x, 0) (0, s - t)|
          = ‖B2 (y - x, 0) (0, s - t)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖B2 (y - x, 0)‖ * ‖((0 : EuclideanSpace ℝ (Fin N)), s - t)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖B2‖ * ‖((y - x), (0 : ℝ))‖) * ‖((0 : EuclideanSpace ℝ (Fin N)), s - t)‖ := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖B2‖ * ‖y - x‖ * |s - t| := by
            simp [Prod.norm_def]
    have hb2 : |B2 (0, s - t) (y - x, 0)| ≤ ‖B2‖ * |s - t| * ‖y - x‖ := by
      calc |B2 (0, s - t) (y - x, 0)|
          = ‖B2 (0, s - t) (y - x, 0)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖B2 (0, s - t)‖ * ‖((y - x), (0 : ℝ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖B2‖ * ‖((0 : EuclideanSpace ℝ (Fin N)), s - t)‖) * ‖((y - x), (0 : ℝ))‖ := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖B2‖ * |s - t| * ‖y - x‖ := by
            simp [Prod.norm_def]
    have hb3 : |B2 (0, s - t) (0, s - t)| ≤ ‖B2‖ * |s - t| ^ 2 := by
      calc |B2 (0, s - t) (0, s - t)|
          = ‖B2 (0, s - t) (0, s - t)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖B2 (0, s - t)‖ * ‖((0 : EuclideanSpace ℝ (Fin N)), s - t)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖B2‖ * ‖((0 : EuclideanSpace ℝ (Fin N)), s - t)‖) *
              ‖((0 : EuclideanSpace ℝ (Fin N)), s - t)‖ := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖B2‖ * |s - t| ^ 2 := by
            simp [Prod.norm_def, sq, mul_assoc]
    calc |cross|
        ≤ |B2 (y - x, 0) (0, s - t) + B2 (0, s - t) (y - x, 0)| +
            |B2 (0, s - t) (0, s - t)| := by
          dsimp [cross]
          exact abs_add_le _ _
      _ ≤ |B2 (y - x, 0) (0, s - t)| + |B2 (0, s - t) (y - x, 0)| +
            |B2 (0, s - t) (0, s - t)| :=
          add_le_add_left (abs_add_le _ _) _
      _ ≤ ‖B2‖ * ‖y - x‖ * |s - t| + ‖B2‖ * |s - t| * ‖y - x‖ + ‖B2‖ * |s - t| ^ 2 := by
          linarith
      _ ≤ ‖B2‖ * ε * (ε ^ 2 / A) + ‖B2‖ * (ε ^ 2 / A) * ε + ‖B2‖ * (ε ^ 2 / A) ^ 2 := by
          gcongr
      _ ≤ C * (2 * (ε ^ 3 / A) + ε ^ 4 / A ^ 2) := by
          have hB2C : ‖B2‖ ≤ C := by dsimp [C]; linarith
          calc ‖B2‖ * ε * (ε ^ 2 / A) + ‖B2‖ * (ε ^ 2 / A) * ε + ‖B2‖ * (ε ^ 2 / A) ^ 2
              = ‖B2‖ * (2 * (ε ^ 3 / A) + ε ^ 4 / A ^ 2) := by ring
            _ ≤ C * (2 * (ε ^ 3 / A) + ε ^ 4 / A ^ 2) :=
                mul_le_mul_of_nonneg_right hB2C (by positivity)
  have hdiff_eq : φ (y, s) - φ (x, t) - ⟪spaceGrad φ x t, y - x⟫_ℝ - timeDeriv φ x t * (s - t) -
      (1 / 2 : ℝ) * ⟪spaceHessian φ x t (y - x), y - x⟫_ℝ =
      (φ (y, s) - φ (x, t) - fderiv ℝ φ (x, t) z -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) (x, t) z z) + (1 / 2 : ℝ) * cross := by
    rw [hgrad_decomp, hhess_decomp]
    ring
  rw [hdiff_eq]
  have h1 : η₀ * ‖z‖ ^ 2 ≤ (η / 2) * ε ^ 2 := by
    have hA_pos : 0 < 1 + 1 / A ^ 2 := by positivity
    calc η₀ * ‖z‖ ^ 2
        ≤ η₀ * (ε ^ 2 * (1 + 1 / A ^ 2)) := mul_le_mul_of_nonneg_left hz_norm_sq (le_of_lt hη₀)
      _ = (η / 4) * ε ^ 2 := by
          dsimp [η₀]
          field_simp [ne_of_gt hA_pos]
      _ ≤ (η / 2) * ε ^ 2 := by nlinarith [sq_nonneg ε]
  have h2 : (1 / 2 : ℝ) * |cross| ≤ (η / 2) * ε ^ 2 := by
    calc (1 / 2 : ℝ) * |cross|
        ≤ (1 / 2 : ℝ) * (C * (2 * (ε ^ 3 / A) + ε ^ 4 / A ^ 2)) := by gcongr
      _ = (C * (ε / A + ε ^ 2 / (2 * A ^ 2))) * ε ^ 2 := by ring
      _ ≤ (η / 2) * ε ^ 2 := mul_le_mul_of_nonneg_right hεC (sq_nonneg ε)
  calc |(φ (y, s) - φ (x, t) - fderiv ℝ φ (x, t) z -
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) (x, t) z z) + (1 / 2 : ℝ) * cross|
      ≤ |φ (y, s) - φ (x, t) - fderiv ℝ φ (x, t) z -
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) (x, t) z z| + |(1 / 2 : ℝ) * cross| :=
        abs_add_le _ _
    _ = |φ (y, s) - φ (x, t) - fderiv ℝ φ (x, t) z -
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) (x, t) z z| + (1 / 2 : ℝ) * |cross| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ η₀ * ‖z‖ ^ 2 + (1 / 2 : ℝ) * |cross| := add_le_add_left hmain _
    _ ≤ (η / 2) * ε ^ 2 + (η / 2) * ε ^ 2 := add_le_add h1 h2
    _ = η * ε ^ 2 := by ring

end TaylorHelpers

/-! ### Spatial-Slice Closed-Ball Extremum Selections -/

section ParabolicExtremumPoints

variable {N : ℕ}

lemma continuousOn_spaceSlice_of_prod {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε a b : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc a b))
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    ContinuousOn (spaceSlice φ s) (Metric.closedBall x ε) := by
  have h2 : spaceSlice φ s = fun y ↦ φ (y, s) := funext fun y ↦ spaceSlice_def φ s y
  rw [h2]
  exact hφ.comp (continuous_id.prodMk continuous_const).continuousOn fun y hy ↦ ⟨hy, hs⟩

private lemma continuousOn_ballExtremum_Icc
    (val : (EuclideanSpace ℝ (Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (pt : (EuclideanSpace ℝ (Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ →
      EuclideanSpace ℝ (Fin N))
    (hpt_mem : ∀ {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)} {ε : ℝ},
      ContinuousOn ψ (Metric.closedBall x ε) → 0 ≤ ε → pt ψ x ε ∈ Metric.closedBall x ε)
    (h_two : ∀ {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)} {ε η : ℝ},
      ContinuousOn ψ₁ (Metric.closedBall x ε) → ContinuousOn ψ₂ (Metric.closedBall x ε) →
      0 ≤ ε → |ψ₁ (pt ψ₂ x ε) - ψ₂ (pt ψ₂ x ε)| < η → |ψ₁ (pt ψ₁ x ε) - ψ₂ (pt ψ₁ x ε)| < η →
      |val ψ₁ x ε - val ψ₂ x ε| < η)
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} {ε a b : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc a b)) (hε : 0 ≤ ε) :
    ContinuousOn (fun s ↦ val (spaceSlice φ s) x ε) (Set.Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ η hη
  have hcomp : IsCompact (Metric.closedBall x ε ×ˢ Set.Icc a b) :=
    (ProperSpace.isCompact_closedBall x ε).prod isCompact_Icc
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hφ) η hη
  refine ⟨δ, hδ0, fun s hs hdist ↦ ?_⟩
  have hcs₀ := continuousOn_spaceSlice_of_prod hφ hs₀
  have hcs := continuousOn_spaceSlice_of_prod hφ hs
  rw [Real.dist_eq]
  refine h_two hcs hcs₀ hε ?_ ?_
  · have hmem := hpt_mem hcs₀ hε
    simpa [spaceSlice_def, Real.dist_eq] using
      hδ (pt (spaceSlice φ s₀) x ε, s) ⟨hmem, hs⟩ (pt (spaceSlice φ s₀) x ε, s₀) ⟨hmem, hs₀⟩
        (by simpa [Prod.dist_eq] using hdist)
  · have hmem := hpt_mem hcs hε
    simpa [spaceSlice_def, Real.dist_eq] using
      hδ (pt (spaceSlice φ s) x ε, s) ⟨hmem, hs⟩ (pt (spaceSlice φ s) x ε, s₀) ⟨hmem, hs₀⟩
        (by simpa [Prod.dist_eq] using hdist)

lemma continuousOn_ballMin_Icc {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε a b : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc a b)) (hε : 0 ≤ ε) :
    ContinuousOn (fun s ↦ ballMin (spaceSlice φ s) x ε) (Set.Icc a b) :=
  continuousOn_ballExtremum_Icc ballMin ballMinPoint
    (fun hψ hε ↦ ballMinPoint_mem hψ hε)
    (fun hψ₁ hψ₂ hε h1 h2 ↦ by
      have ha := ballMin_le_of_mem_closedBall hψ₁ hε (ballMinPoint_mem hψ₂ hε)
      have hb := ballMin_le_of_mem_closedBall hψ₂ hε (ballMinPoint_mem hψ₁ hε)
      rw [phi_ballMinPoint_eq_ballMin hψ₂ hε] at h1
      rw [phi_ballMinPoint_eq_ballMin hψ₁ hε] at h2
      rw [abs_sub_lt_iff] at h1 h2 ⊢
      constructor <;> linarith)
    hφ hε

lemma continuousOn_ballMax_Icc {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε a b : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc a b)) (hε : 0 ≤ ε) :
    ContinuousOn (fun s ↦ ballMax (spaceSlice φ s) x ε) (Set.Icc a b) :=
  continuousOn_ballExtremum_Icc ballMax ballMaxPoint
    (fun hψ hε ↦ ballMaxPoint_mem hψ hε)
    (fun hψ₁ hψ₂ hε h1 h2 ↦ by
      have ha := le_ballMax_of_mem_closedBall hψ₁ hε (ballMaxPoint_mem hψ₂ hε)
      have hb := le_ballMax_of_mem_closedBall hψ₂ hε (ballMaxPoint_mem hψ₁ hε)
      rw [phi_ballMaxPoint_eq_ballMax hψ₂ hε] at h1
      rw [phi_ballMaxPoint_eq_ballMax hψ₁ hε] at h2
      rw [abs_sub_lt_iff] at h1 h2 ⊢
      constructor <;> linarith)
    hφ hε

lemma integrableOn_ballMax_add_ballMin_Icc {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε a b : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc a b)) (hε : 0 ≤ ε) :
    IntegrableOn (fun s ↦ ballMax (spaceSlice φ s) x ε + ballMin (spaceSlice φ s) x ε)
      (Set.Icc a b) volume :=
  ((continuousOn_ballMax_Icc hφ hε).add (continuousOn_ballMin_Icc hφ hε)).integrableOn_Icc

private lemma measurable_natFind_glue {E : Type*} [MeasurableSpace E] (x₀ : E)
    (A : ℕ → Set ℝ) (hA : ∀ n, MeasurableSet (A n))
    (f : ℕ → ℝ → E) (hf : ∀ n, Measurable (f n)) :
    Measurable (fun s : ℝ ↦ by
      classical
      exact if h : ∃ n, s ∈ A n then f (Nat.find h) s else x₀) := by
  classical
  let g : ℝ → E := fun s ↦ if h : ∃ n, s ∈ A n then f (Nat.find h) s else x₀
  let B : ℕ → Set ℝ := fun n ↦ A n \ ⋃ k < n, A k
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
    (hA n).diff (MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ hA k)
  have hU_eq : (⋃ n, B n) = (⋃ n, A n) := by
    ext s
    simp only [mem_iUnion, B, Set.mem_sdiff]
    exact ⟨fun ⟨n, hn, _⟩ ↦ ⟨n, hn⟩,
      fun h ↦ ⟨Nat.find h, Nat.find_spec h, fun ⟨k, hk, hsk⟩ ↦ Nat.find_min h hk hsk⟩⟩
  have hB_val : ∀ n, ∀ s ∈ B n, g s = f n s := by
    intro n s hs
    have hex : ∃ k, s ∈ A k := ⟨n, hs.1⟩
    have hfind : Nat.find hex = n := le_antisymm (Nat.find_min' hex hs.1)
      (not_lt.mp fun hlt ↦ hs.2 (Set.mem_iUnion₂.mpr ⟨_, hlt, Nat.find_spec hex⟩))
    dsimp only [g]
    rw [dite_eq_left_of_eq_true (eq_true hex), hfind]
  have hCompl_val : ∀ s ∈ (⋃ n, B n)ᶜ, g s = x₀ := by
    intro s hs
    rw [hU_eq, mem_compl_iff, mem_iUnion] at hs
    dsimp only [g]
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h hs]
  intro S hS
  have hpre : g ⁻¹' S = (⋃ n, (B n ∩ f n ⁻¹' S)) ∪ ((⋃ n, B n)ᶜ ∩ {s : ℝ | x₀ ∈ S}) := by
    ext s
    by_cases hex : ∃ n, s ∈ B n
    · obtain ⟨n, hsn⟩ := hex
      have hnot_compl : s ∉ (⋃ m, B m)ᶜ := by
        rw [mem_compl_iff, mem_iUnion]; exact fun h ↦ h ⟨n, hsn⟩
      have huniq : ∀ m, s ∈ B m → m = n := by
        intro m hsm; by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hsn.2 (Set.mem_iUnion₂.mpr ⟨m, hlt, hsm.1⟩)
        · exact hsm.2 (Set.mem_iUnion₂.mpr ⟨n, hgt, hsn.1⟩)
      simp only [mem_preimage, hB_val n s hsn, mem_union, mem_iUnion, mem_inter_iff,
        hnot_compl, false_and, or_false]
      exact ⟨fun hfS ↦ ⟨n, hsn, hfS⟩, fun ⟨m, hsm, hfS⟩ ↦ by rwa [huniq m hsm] at hfS⟩
    · have hcompl : s ∈ (⋃ n, B n)ᶜ := by rw [mem_compl_iff, mem_iUnion]; exact hex
      simp only [mem_preimage, hCompl_val s hcompl, mem_union, mem_iUnion, mem_inter_iff,
        Set.mem_ofPred_eq, hcompl, true_and]
      exact ⟨fun hxS ↦ Or.inr hxS, fun h ↦ h.elim (fun ⟨n, hsn, _⟩ ↦ absurd ⟨n, hsn⟩ hex) id⟩
  rw [hpre]
  refine (MeasurableSet.iUnion fun n ↦ (hB_meas n).inter (hf n hS)).union
    ((MeasurableSet.iUnion hB_meas).compl.inter ?_)
  by_cases hxS : x₀ ∈ S <;> simp [hxS]

private lemma isClosed_extremum_preimage_compact {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε a b : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc a b))
    {val : ℝ → ℝ} (hval_cont : ContinuousOn val (Set.Icc a b))
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) :
    IsClosed {s ∈ Set.Icc a b |
      ({y ∈ Metric.closedBall x ε | φ (y, s) = val s} ∩ K).Nonempty} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u s hu hlim
  have hsI : s ∈ Set.Icc a b := isClosed_Icc.isSeqClosed (fun k ↦ (hu k).1) hlim
  have hex_y : ∀ k, ∃ y, y ∈ Metric.closedBall x ε ∧ φ (y, u k) = val (u k) ∧ y ∈ K := by
    intro k; obtain ⟨y, ⟨hy1, hy2⟩, hyK⟩ := (hu k).2; exact ⟨y, hy1, hy2, hyK⟩
  let y : ℕ → EuclideanSpace ℝ (Fin N) := fun k ↦ (hex_y k).choose
  obtain ⟨y₀, hy₀_ball, ψ, hψ_mono, hy_lim⟩ :=
    (ProperSpace.isCompact_closedBall x ε).isSeqCompact fun k ↦ (hex_y k).choose_spec.1
  have hy₀_K : y₀ ∈ K :=
    hK.isClosed.isSeqClosed (fun k ↦ (hex_y (ψ k)).choose_spec.2.2) hy_lim
  have heq : φ (y₀, s) = val s := by
    rw [← sub_eq_zero, ← abs_eq_zero, le_antisymm_iff]
    refine ⟨le_of_forall_pos_le_add fun η hη ↦ ?_, abs_nonneg _⟩
    rw [zero_add]
    obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.continuousOn_iff.mp hφ (y₀, s) ⟨hy₀_ball, hsI⟩
      (η / 2) (half_pos hη)
    obtain ⟨δ₂, hδ₂0, hδ₂⟩ := Metric.continuousOn_iff.mp hval_cont s hsI (η / 2) (half_pos hη)
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hy_lim δ₁ hδ₁0
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp (hlim.comp hψ_mono.tendsto_atTop)
      (min δ₁ δ₂) (lt_min hδ₁0 hδ₂0)
    let k := max K₁ K₂
    have hk₂ : dist (u (ψ k)) s < min δ₁ δ₂ := hK₂ k (le_max_right K₁ K₂)
    have h1 := hδ₁ (y (ψ k), u (ψ k))
      ⟨(hex_y (ψ k)).choose_spec.1, (hu (ψ k)).1⟩
      (by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hK₁ k (le_max_left K₁ K₂), lt_of_lt_of_le hk₂ (min_le_left _ _)⟩)
    have h2 := hδ₂ (u (ψ k)) (hu (ψ k)).1 (lt_of_lt_of_le hk₂ (min_le_right _ _))
    rw [Real.dist_eq, (hex_y (ψ k)).choose_spec.2.1, abs_sub_comm] at h1
    rw [Real.dist_eq] at h2
    linarith [abs_sub_le (φ (y₀, s)) (val (u (ψ k))) (val s)]
  exact ⟨hsI, ⟨y₀, ⟨hy₀_ball, heq⟩, hy₀_K⟩⟩

private lemma isEffrosMeasurable_extremum_closedBall {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε a b : ℝ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc a b))
    {val : ℝ → ℝ} (hval_cont : ContinuousOn val (Set.Icc a b)) :
    MeasureTheory.IsEffrosMeasurable
      (fun s : ℝ ↦ if s ∈ Set.Icc a b then
        {y ∈ Metric.closedBall x ε | φ (y, s) = val s} else {x}) := by
  let Φ : ℝ → Set (EuclideanSpace ℝ (Fin N)) := fun s ↦
    if s ∈ Set.Icc a b then {y ∈ Metric.closedBall x ε | φ (y, s) = val s} else {x}
  change MeasureTheory.IsEffrosMeasurable Φ
  rw [MeasureTheory.isEffrosMeasurable_iff]
  intro U hU
  have hK_meas : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
      MeasurableSet {s : ℝ | (Φ s ∩ K).Nonempty} := by
    intro K hK
    have hsplit : {s : ℝ | (Φ s ∩ K).Nonempty} =
        {s ∈ Set.Icc a b | ({y ∈ Metric.closedBall x ε | φ (y, s) = val s} ∩ K).Nonempty} ∪
          ((Set.Icc a b)ᶜ ∩ {s : ℝ | x ∈ K}) := by
      ext s
      by_cases hs : s ∈ Set.Icc a b
      · simp only [Φ, hs, ↓reduceIte, mem_union, mem_inter_iff, mem_compl_iff,
          mem_ofPred_eq, true_and, not_true_eq_false, false_and, or_false]
      · simp only [Φ, hs, ↓reduceIte, singleton_inter_nonempty, mem_union, mem_inter_iff,
          mem_compl_iff, mem_ofPred_eq, false_and, not_false_eq_true, true_and, false_or]
    rw [hsplit]
    refine (isClosed_extremum_preimage_compact hφ hval_cont hK).measurableSet.union
      (isClosed_Icc.measurableSet.compl.inter ?_)
    by_cases hxK : x ∈ K <;> simp [hxK]
  obtain ⟨D, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin N))
  have : Countable D := hD_count.to_subtype
  classical
  let B : D × ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun p ↦
    if Metric.closedBall (p.1 : EuclideanSpace ℝ (Fin N)) ((p.2 : ℝ) + 1)⁻¹ ⊆ U then
      Metric.closedBall (p.1 : EuclideanSpace ℝ (Fin N)) ((p.2 : ℝ) + 1)⁻¹
    else ∅
  have hB_comp : ∀ p : D × ℕ, IsCompact (B p) := by
    intro p; dsimp [B]; split_ifs
    · exact ProperSpace.isCompact_closedBall _ _
    · exact isCompact_empty
  have hU_eq : U = ⋃ p : D × ℕ, B p := by
    ext y; simp only [mem_iUnion]
    refine ⟨fun hy ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU y hy
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hr0)
      obtain ⟨q, hqD, hqy⟩ := hD_dense.exists_dist_lt y (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)
      have hsub : Metric.closedBall q ((m : ℝ) + 1)⁻¹ ⊆ U := by
        intro z hz; refine hrU ?_; rw [Metric.mem_ball]
        have hzq : dist z q ≤ ((m : ℝ) + 1)⁻¹ := Metric.mem_closedBall.mp hz
        have h1 : ((m : ℝ) + 1)⁻¹ < r / 2 := by simpa [one_div] using hm
        linarith [dist_triangle z q y, dist_comm y q]
      refine ⟨(⟨q, hqD⟩, m), ?_⟩
      dsimp only [B]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub h, Metric.mem_closedBall]
      exact le_of_lt hqy
    · dsimp [B] at hp; split_ifs at hp with hsub
      · exact hsub hp
      · simp at hp
  have hpre_eq : {s : ℝ | (Φ s ∩ U).Nonempty} =
      ⋃ p : D × ℕ, {s : ℝ | (Φ s ∩ B p).Nonempty} := by
    rw [hU_eq]; ext s; simp only [Set.mem_ofPred_eq, mem_iUnion, Set.Nonempty, mem_inter_iff]
    exact ⟨fun ⟨y, hyΦ, p, hyp⟩ ↦ ⟨p, y, hyΦ, hyp⟩, fun ⟨p, y, hyΦ, hyp⟩ ↦ ⟨y, hyΦ, p, hyp⟩⟩
  rw [SetValuedMap.preimage_def, hpre_eq]
  exact MeasurableSet.iUnion fun p ↦ hK_meas (B p) (hB_comp p)

private lemma exists_measurable_parabolicBallExtremum
    (val : (EuclideanSpace ℝ (Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (isExt : (EuclideanSpace ℝ (Fin N) → ℝ) → Set (EuclideanSpace ℝ (Fin N)) →
      EuclideanSpace ℝ (Fin N) → Prop)
    (pt : (EuclideanSpace ℝ (Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ →
      EuclideanSpace ℝ (Fin N))
    (hpt_mem : ∀ {ψ x ε}, ContinuousOn ψ (Metric.closedBall x ε) → 0 ≤ ε →
      pt ψ x ε ∈ Metric.closedBall x ε)
    (hpt_val : ∀ {ψ x ε}, ContinuousOn ψ (Metric.closedBall x ε) → 0 ≤ ε →
      ψ (pt ψ x ε) = val ψ x ε)
    (hpt_ext : ∀ {ψ x ε y}, ContinuousOn ψ (Metric.closedBall x ε) → 0 ≤ ε →
      y ∈ Metric.closedBall x ε → ψ y = val ψ x ε → isExt ψ (Metric.closedBall x ε) y)
    (hval_cont : ∀ {φ x ε a b}, ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc a b) → 0 ≤ ε →
      ContinuousOn (fun s ↦ val (spaceSlice φ s) x ε) (Set.Icc a b))
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    ∃ sel : ℝ → EuclideanSpace ℝ (Fin N), Measurable sel ∧
      ∀ a b : ℚ, ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc (a : ℝ) b) → 0 ≤ ε →
        ∀ τ ∈ Set.Icc (a : ℝ) b,
          sel τ ∈ Metric.closedBall x ε ∧
            isExt (spaceSlice φ τ) (Metric.closedBall x ε) (sel τ) := by
  let P : ℚ × ℚ → Prop := fun p ↦
    ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc (p.1 : ℝ) p.2) ∧ 0 ≤ ε
  have hex_one : ∀ p : ℚ × ℚ, P p →
      ∃ f : ℝ → EuclideanSpace ℝ (Fin N), Measurable f ∧
        ∀ τ ∈ Set.Icc (p.1 : ℝ) p.2,
          f τ ∈ Metric.closedBall x ε ∧
            isExt (spaceSlice φ τ) (Metric.closedBall x ε) (f τ) := by
    rintro ⟨a, b⟩ ⟨hφ, hε⟩
    let Φ : ℝ → Set (EuclideanSpace ℝ (Fin N)) := fun s ↦
      if s ∈ Set.Icc (a : ℝ) b then
        {y ∈ Metric.closedBall x ε | φ (y, s) = val (spaceSlice φ s) x ε}
      else {x}
    have h_ne : ∀ s, (Φ s).Nonempty := by
      intro s; by_cases hs : s ∈ Set.Icc (a : ℝ) b
      · have hcs := continuousOn_spaceSlice_of_prod hφ hs
        refine ⟨pt (spaceSlice φ s) x ε, ?_⟩
        simp only [Φ, hs, ↓reduceIte, Set.mem_ofPred_eq]
        exact ⟨hpt_mem hcs hε, by simpa [spaceSlice_def] using hpt_val hcs hε⟩
      · simp only [Φ, hs, ↓reduceIte]; exact ⟨x, rfl⟩
    have h_closed : ∀ s, IsClosed (Φ s) := by
      intro s; by_cases hs : s ∈ Set.Icc (a : ℝ) b
      · have hcs := continuousOn_spaceSlice_of_prod hφ hs
        simp only [Φ, hs, ↓reduceIte]
        have h_eq : {y ∈ Metric.closedBall x ε | φ (y, s) = val (spaceSlice φ s) x ε} =
            Metric.closedBall x ε ∩ (spaceSlice φ s) ⁻¹' {val (spaceSlice φ s) x ε} := by
          ext y; simp [spaceSlice_def]
        rw [h_eq]
        exact hcs.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton
      · simp only [Φ, hs, ↓reduceIte]; exact isClosed_singleton
    have h_meas := isEffrosMeasurable_extremum_closedBall hφ (hval_cont hφ hε)
    refine ⟨MeasureTheory.measurableSelection h_ne h_closed h_meas,
      MeasureTheory.measurable_measurableSelection h_ne h_closed h_meas, ?_⟩
    intro τ hτ
    have hmem : MeasureTheory.measurableSelection h_ne h_closed h_meas τ ∈ Φ τ :=
      MeasureTheory.measurableSelection_mem h_ne h_closed h_meas τ
    simp only [Φ, hτ, ↓reduceIte, Set.mem_ofPred_eq] at hmem
    refine ⟨hmem.1, hpt_ext (continuousOn_spaceSlice_of_prod hφ hτ) hε hmem.1 ?_⟩
    rw [spaceSlice_def]
    exact hmem.2
  classical
  let A : ℕ → Set ℝ := fun n ↦
    match Encodable.decode₂ (ℚ × ℚ) n with
    | some p => if P p then Set.Icc (p.1 : ℝ) p.2 else ∅
    | none => ∅
  let f : ℕ → ℝ → EuclideanSpace ℝ (Fin N) := fun n ↦
    match Encodable.decode₂ (ℚ × ℚ) n with
    | some p => if hp : P p then Classical.choose (hex_one p hp) else fun _ ↦ x
    | none => fun _ ↦ x
  have hA_meas : ∀ n, MeasurableSet (A n) := by
    intro n
    dsimp only [A]
    rcases Encodable.decode₂ (ℚ × ℚ) n with _ | p
    · exact MeasurableSet.empty
    · dsimp only
      split_ifs
      · exact isClosed_Icc.measurableSet
      · exact MeasurableSet.empty
  have hf_meas : ∀ n, Measurable (f n) := by
    intro n
    dsimp only [f]
    rcases Encodable.decode₂ (ℚ × ℚ) n with _ | p
    · exact measurable_const
    · dsimp only
      split_ifs with hp
      · exact (Classical.choose_spec (hex_one p hp)).1
      · exact measurable_const
  refine ⟨fun s ↦ if h : ∃ n, s ∈ A n then f (Nat.find h) s else x,
    measurable_natFind_glue x A hA_meas f hf_meas, ?_⟩
  intro a b hφ hε τ hτ
  have hτA : τ ∈ A (Encodable.encode (a, b)) := by
    have hp : P (a, b) := ⟨hφ, hε⟩
    simp only [A, Encodable.decode₂_encode, hp, ↓reduceIte]
    exact hτ
  have hex : ∃ n, τ ∈ A n := ⟨Encodable.encode (a, b), hτA⟩
  have hfind_mem : τ ∈ A (Nat.find hex) := Nat.find_spec hex
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  dsimp only [A, f] at hfind_mem ⊢
  generalize Encodable.decode₂ (ℚ × ℚ) (Nat.find hex) = dec at hfind_mem ⊢
  rcases dec with _ | q
  · exact False.elim hfind_mem
  · dsimp only at hfind_mem ⊢
    by_cases hq : P q
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq h] at hfind_mem
      rw [dite_eq_left_of_eq_true (eq_true hq)]
      exact (Classical.choose_spec (hex_one q hq)).2 τ hfind_mem
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq] at hfind_mem
      exact False.elim hfind_mem

private lemma exists_measurable_parabolicBallMinPoint
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    ∃ sel : ℝ → EuclideanSpace ℝ (Fin N), Measurable sel ∧
      ∀ a b : ℚ, ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc (a : ℝ) b) → 0 ≤ ε →
        ∀ τ ∈ Set.Icc (a : ℝ) b,
          sel τ ∈ Metric.closedBall x ε ∧
            IsMinOn (spaceSlice φ τ) (Metric.closedBall x ε) (sel τ) :=
  exists_measurable_parabolicBallExtremum ballMin IsMinOn ballMinPoint
    (fun hψ hε ↦ ballMinPoint_mem hψ hε) (fun hψ hε ↦ phi_ballMinPoint_eq_ballMin hψ hε)
    (fun hψ hε _ hval z hz ↦ by rw [hval]; exact ballMin_le_of_mem_closedBall hψ hε hz)
    (fun hφ hε ↦ continuousOn_ballMin_Icc hφ hε) φ x ε

private lemma exists_measurable_parabolicBallMaxPoint
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    ∃ sel : ℝ → EuclideanSpace ℝ (Fin N), Measurable sel ∧
      ∀ a b : ℚ, ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc (a : ℝ) b) → 0 ≤ ε →
        ∀ τ ∈ Set.Icc (a : ℝ) b,
          sel τ ∈ Metric.closedBall x ε ∧
            IsMaxOn (spaceSlice φ τ) (Metric.closedBall x ε) (sel τ) :=
  exists_measurable_parabolicBallExtremum ballMax IsMaxOn ballMaxPoint
    (fun hψ hε ↦ ballMaxPoint_mem hψ hε) (fun hψ hε ↦ phi_ballMaxPoint_eq_ballMax hψ hε)
    (fun hψ hε _ hval z hz ↦ by rw [hval]; exact le_ballMax_of_mem_closedBall hψ hε hz)
    (fun hφ hε ↦ continuousOn_ballMax_Icc hφ hε) φ x ε

/-- Borel-measurable selection of a point in $\overline{B_\varepsilon(x)}$ attaining the minimum
of $y \mapsto \phi(y, s)$ on $\overline{B_\varepsilon(x)}$ across spatial slices. -/
def parabolicBallMinPoint (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (ε s : ℝ) : EuclideanSpace ℝ (Fin N) := by
  classical
  exact if h : ∃ sel : ℝ → EuclideanSpace ℝ (Fin N), Measurable sel ∧
      ∀ a b : ℚ, ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc (a : ℝ) b) → 0 ≤ ε →
        ∀ τ ∈ Set.Icc (a : ℝ) b,
          sel τ ∈ Metric.closedBall x ε ∧
            IsMinOn (spaceSlice φ τ) (Metric.closedBall x ε) (sel τ) then
    Classical.choose h s
  else x

/-- Borel-measurable selection of a point in $\overline{B_\varepsilon(x)}$ attaining the maximum
of $y \mapsto \phi(y, s)$ on $\overline{B_\varepsilon(x)}$ across spatial slices. -/
def parabolicBallMaxPoint (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (ε s : ℝ) : EuclideanSpace ℝ (Fin N) := by
  classical
  exact if h : ∃ sel : ℝ → EuclideanSpace ℝ (Fin N), Measurable sel ∧
      ∀ a b : ℚ, ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc (a : ℝ) b) → 0 ≤ ε →
        ∀ τ ∈ Set.Icc (a : ℝ) b,
          sel τ ∈ Metric.closedBall x ε ∧
            IsMaxOn (spaceSlice φ τ) (Metric.closedBall x ε) (sel τ) then
    Classical.choose h s
  else x

lemma measurable_parabolicBallMinPoint (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    Measurable (parabolicBallMinPoint φ x ε) := by
  classical
  have h := exists_measurable_parabolicBallMinPoint φ x ε
  have heq : parabolicBallMinPoint φ x ε = Classical.choose h := by
    ext s; rw [parabolicBallMinPoint, dite_eq_left_of_eq_true (eq_true h)]
  rw [heq]; exact (Classical.choose_spec h).1

lemma measurable_parabolicBallMaxPoint (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    Measurable (parabolicBallMaxPoint φ x ε) := by
  classical
  have h := exists_measurable_parabolicBallMaxPoint φ x ε
  have heq : parabolicBallMaxPoint φ x ε = Classical.choose h := by
    ext s; rw [parabolicBallMaxPoint, dite_eq_left_of_eq_true (eq_true h)]
  rw [heq]; exact (Classical.choose_spec h).1

lemma parabolicBallMinPoint_mem_of_Icc {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε : ℝ} {a b : ℚ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc (a : ℝ) b)) (hε : 0 ≤ ε)
    {s : ℝ} (hs : s ∈ Set.Icc (a : ℝ) b) :
    parabolicBallMinPoint φ x ε s ∈ Metric.closedBall x ε := by
  classical
  have h := exists_measurable_parabolicBallMinPoint φ x ε
  rw [parabolicBallMinPoint, dite_eq_left_of_eq_true (eq_true h)]
  exact ((Classical.choose_spec h).2 a b hφ hε s hs).1

lemma isMinOn_parabolicBallMinPoint_of_Icc {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε : ℝ} {a b : ℚ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc (a : ℝ) b)) (hε : 0 ≤ ε)
    {s : ℝ} (hs : s ∈ Set.Icc (a : ℝ) b) :
    IsMinOn (spaceSlice φ s) (Metric.closedBall x ε) (parabolicBallMinPoint φ x ε s) := by
  classical
  have h := exists_measurable_parabolicBallMinPoint φ x ε
  rw [parabolicBallMinPoint, dite_eq_left_of_eq_true (eq_true h)]
  exact ((Classical.choose_spec h).2 a b hφ hε s hs).2

lemma phi_parabolicBallMinPoint_eq_ballMin_of_Icc {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε : ℝ} {a b : ℚ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc (a : ℝ) b)) (hε : 0 ≤ ε)
    {s : ℝ} (hs : s ∈ Set.Icc (a : ℝ) b) :
    φ (parabolicBallMinPoint φ x ε s, s) = ballMin (spaceSlice φ s) x ε := by
  rw [ballMin_def]
  have hleast : IsLeast (spaceSlice φ s '' Metric.closedBall x ε)
      (spaceSlice φ s (parabolicBallMinPoint φ x ε s)) := by
    refine ⟨⟨parabolicBallMinPoint φ x ε s, parabolicBallMinPoint_mem_of_Icc hφ hε hs, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact isMinOn_parabolicBallMinPoint_of_Icc hφ hε hs hy
  simpa [spaceSlice_def] using hleast.csInf_eq.symm

lemma parabolicBallMaxPoint_mem_of_Icc {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε : ℝ} {a b : ℚ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc (a : ℝ) b)) (hε : 0 ≤ ε)
    {s : ℝ} (hs : s ∈ Set.Icc (a : ℝ) b) :
    parabolicBallMaxPoint φ x ε s ∈ Metric.closedBall x ε := by
  classical
  have h := exists_measurable_parabolicBallMaxPoint φ x ε
  rw [parabolicBallMaxPoint, dite_eq_left_of_eq_true (eq_true h)]
  exact ((Classical.choose_spec h).2 a b hφ hε s hs).1

lemma isMaxOn_parabolicBallMaxPoint_of_Icc {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε : ℝ} {a b : ℚ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc (a : ℝ) b)) (hε : 0 ≤ ε)
    {s : ℝ} (hs : s ∈ Set.Icc (a : ℝ) b) :
    IsMaxOn (spaceSlice φ s) (Metric.closedBall x ε) (parabolicBallMaxPoint φ x ε s) := by
  classical
  have h := exists_measurable_parabolicBallMaxPoint φ x ε
  rw [parabolicBallMaxPoint, dite_eq_left_of_eq_true (eq_true h)]
  exact ((Classical.choose_spec h).2 a b hφ hε s hs).2

lemma phi_parabolicBallMaxPoint_eq_ballMax_of_Icc {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {ε : ℝ} {a b : ℚ}
    (hφ : ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc (a : ℝ) b)) (hε : 0 ≤ ε)
    {s : ℝ} (hs : s ∈ Set.Icc (a : ℝ) b) :
    φ (parabolicBallMaxPoint φ x ε s, s) = ballMax (spaceSlice φ s) x ε := by
  rw [ballMax_def]
  have hgreatest : IsGreatest (spaceSlice φ s '' Metric.closedBall x ε)
      (spaceSlice φ s (parabolicBallMaxPoint φ x ε s)) := by
    refine ⟨⟨parabolicBallMaxPoint φ x ε s, parabolicBallMaxPoint_mem_of_Icc hφ hε hs, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact isMaxOn_parabolicBallMaxPoint_of_Icc hφ hε hs hy
  simpa [spaceSlice_def] using hgreatest.csSup_eq.symm

lemma eventually_rat_Icc_continuousOn {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (A : ℝ) (hφ : ContDiffAt ℝ 2 φ (x, t)) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∃ a b : ℚ, (a : ℝ) < t - ε ^ 2 / A ∧ t < (b : ℝ) ∧
        ContinuousOn φ (Metric.closedBall x ε ×ˢ Set.Icc (a : ℝ) b) := by
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.mp
    ((hφ.eventually (by norm_num)).mono fun _ hp ↦ hp.continuousAt)
  obtain ⟨a, ha_gt, ha_lt⟩ := exists_rat_btwn (sub_lt_self t (half_pos hr0))
  obtain ⟨b, hb_gt, hb_lt⟩ := exists_rat_btwn (lt_add_of_pos_right t (half_pos hr0))
  have h2 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), (a : ℝ) < t - ε ^ 2 / A :=
    nhdsWithin_le_nhds ((by fun_prop : Continuous fun ε : ℝ ↦ t - ε ^ 2 / A).continuousAt.eventually
      (Ioi_mem_nhds (by simpa using ha_lt)))
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr0), h2] with ε hεr hεa
  refine ⟨a, b, hεa, hb_gt, fun p hp ↦ (hr ?_).continuousWithinAt⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
  exact ⟨lt_of_le_of_lt (Metric.mem_closedBall.mp hp.1) hεr,
    ⟨by linarith [hp.2.1, ha_gt], by linarith [hp.2.2, hb_lt]⟩⟩

end ParabolicExtremumPoints

end Papers.arxiv_2211_16003
