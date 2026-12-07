module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh P. N. Le, Thuy T. Le, Loc H. Nguyen,
   "The Carleman convexification method for Hamilton-Jacobi equations on the whole space",
   arXiv:2206.09824, https://arxiv.org/abs/2206.09824, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.021. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_09824.PointwiseCarlemanDefs

import Papers.arxiv_2206_09824.Beta0CounterexampleDefs
import Papers.arxiv_2206_09824.SmoothDomainBridge
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Counterexample to Domain-Independent $\beta_0$ in Theorem 3.1

Shows that the printed dependency claim in Theorem 3.1 (`main.tex:480`, `arXiv:2206.09824v1`) —
that there exists $\beta_0 > 0$ depending only on $\|A\|_{C^1(\overline{\Omega})}$ and $\Lambda$ —
is false as printed, even in fixed dimension $d = 2$ with fixed $\Lambda = 2$ and uniform bounds
$\|A(\mathbf{x})\| \le 4$, $\|DA(\mathbf{x})\| \le 4$ on $\overline{\Omega}$.

## Main declarations

* `not_theorem_3_1_beta0_indep_of_domain`: refutes the literal `main.tex:480` uniformity of
  $\beta_0$ across smooth bounded nonempty domains $\Omega \subset \mathbb{R}^2$ and observation
  points $\mathbf{x}_0 \notin \overline{\Omega}$, via a localized WKB test family on
  $\Omega = B((2\beta, 0), 1/2)$ with $\mathbf{x}_0 = 0$ and elliptic field
  $A(\mathbf{x}) = I + \frac{x_0 - 2\beta}{2}\mathrm{diag}(1, -1)$ for $\mathbf{x} = (x_0, x_1)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.09824v1`), Section 3, Theorem 3.1 (`main.tex` line 480)
and its proof / Corollary 3.1 (where constants depend on $\Omega$, $\mathbf{x}_0$, $d$,
$\|A\|_{C^2}$, and $\Lambda$).

## Formalization Notes

* `theorem_3_1_pointwise_carleman` in `Papers.arxiv_2206_09824.PointwiseCarleman` allows $\beta_0$
  to depend on $(\Omega, \mathbf{x}_0, A, \Lambda, d)$, matching the proof of Theorem 3.1 and
  Corollary 3.1 in `main.tex`. The counterexample `not_theorem_3_1_beta0_indep_of_domain` proves
  that any statement making $\beta_0$ independent of $(\Omega, \mathbf{x}_0)$ fails.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09824

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.PDE Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

section Beta0Counterexample

private lemma b0_conjugation_lhs_bound {β : ℝ} (hβ : 1 ≤ β) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧
      ∀ {lam : ℝ}, 64 ≤ lam →
      let ρ := lam ^ (-(1 / 3 : ℝ))
      let u := fun y : EuclideanSpace ℝ (Fin 2) ↦
        carlemanNegHalfWeight lam β 0 y * (b0Bump (2 * β) ρ y * Real.cos (lam * b0Psi (2 * β) β y))
      (∀ x ∉ Metric.closedBall ((2 * β) • b0E0) ρ,
        u x = 0 ∧ gradient u x = 0 ∧ ellipticDivOp (b0CounterA (2 * β)) u x = 0) ∧
      (∀ x ∈ Metric.closedBall ((2 * β) • b0E0) ρ,
        carlemanHalfWeight lam β 0 x * |ellipticDivOp (b0CounterA (2 * β)) u x| ≤
          C_L * lam ^ (4 / 3 : ℝ)) := by
  let r₀ : ℝ := 2 * β
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  obtain ⟨C_p1, C_p2, hCp1_nn, hCp2_nn, hp1p2⟩ := b0_taylor_p1_p2_bounds hβ
  let M_ψ1 : ℝ := β * r₀ ^ (-β - 2) + 2 * β * r₀ ^ (-β - 1)
  let M_ψ2 : ℝ := (1 / 2) * β * r₀ ^ (-β - 2)
  let M_r2 : ℝ := (7 / 4 : ℝ) ^ (-β - 2)
  let M_r4 : ℝ := (7 / 4 : ℝ) ^ (-β - 4)
  let M_x : ℝ := r₀ + 1
  let M_divA : ℝ := 2 + (r₀ + 1) / 2
  obtain ⟨C_b1, C_b2, hCb1_nn, hCb2_nn, hBump_bd⟩ := b0Bump_grad_and_div_bound r₀
  let C_L : ℝ :=
    C_p1 + C_p2 +
    (M_ψ2 + 2 * M_ψ1 * 4 * C_b1 + β * (β + 2) * M_r4 * (4 * M_x ^ 2) + β * M_r2 * M_divA) +
    (2 * β * M_r2 * M_x * 4 * C_b1 + C_b2)
  refine ⟨C_L, by positivity, fun {lam} hlam ↦ ?_⟩
  intro ρ u
  change (∀ x ∉ Metric.closedBall (r₀ • b0E0) ρ,
      u x = 0 ∧ gradient u x = 0 ∧ ellipticDivOp (b0CounterA r₀) u x = 0) ∧
    (∀ x ∈ Metric.closedBall (r₀ • b0E0) ρ,
      carlemanHalfWeight lam β 0 x * |ellipticDivOp (b0CounterA r₀) u x| ≤
        C_L * lam ^ (4 / 3 : ℝ))
  have hu_def : u = fun y ↦
      carlemanNegHalfWeight lam β 0 y * (b0Bump r₀ ρ y * Real.cos (lam * b0Psi r₀ β y)) := rfl
  have hlam_pos : 0 < lam := by linarith
  have hlam_ge1 : 1 ≤ lam := by linarith
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hlam_pos _
  have hρ_le_quarter : ρ ≤ 1 / 4 := by
    have h64 : (64 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 4 := by
      rw [show (64 : ℝ) = 4 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h64]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hlam (by norm_num)
  have hρ_half : ρ ≤ 1 / 2 := by linarith
  have houtside : ∀ x ∉ Metric.closedBall (r₀ • b0E0) ρ,
      u x = 0 ∧ gradient u x = 0 ∧ ellipticDivOp (b0CounterA r₀) u x = 0 := by
    have hzero_on : ∀ z ∉ Metric.closedBall (r₀ • b0E0) ρ, u z = 0 := fun z hz ↦ by
      have hz_gt : ρ < ‖z - r₀ • b0E0‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hsq_ge : ρ ^ 2 ≤ (z 0 - r₀) ^ 2 + (z 1) ^ 2 := by
        have hns : ‖z - r₀ • b0E0‖ ^ 2 = (z 0 - r₀) ^ 2 + (z 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [b0E0_apply.1, b0E0_apply.2, Real.norm_eq_abs, sq_abs]
        rw [← hns]
        exact pow_le_pow_left₀ hρ_pos.le hz_gt.le 2
      rw [hu_def]; dsimp only; rw [b0Bump_eq_zero_of_ge hρ_pos hsq_ge, zero_mul, mul_zero]
    have hopen : IsOpen (Metric.closedBall (r₀ • b0E0) ρ)ᶜ := isClosed_closedBall.isOpen_compl
    have hgu_zero : ∀ z ∉ Metric.closedBall (r₀ • b0E0) ρ, gradient u z = 0 := fun z hz ↦ by
      have hloc : u =ᶠ[𝓝 z] fun _ ↦ 0 :=
        Filter.Eventually.mono (hopen.mem_nhds hz) hzero_on
      have hfd : fderiv ℝ u z = 0 := by rw [hloc.fderiv_eq]; simp
      rw [gradient, hfd, map_zero]
    intro x hx
    refine ⟨hzero_on x hx, hgu_zero x hx, ?_⟩
    have hF_ev : (fun y ↦ b0CounterA r₀ y (gradient u y)) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Filter.Eventually.mono (hopen.mem_nhds hx) fun y hy ↦ by
        dsimp only; rw [hgu_zero y hy, map_zero]
    rw [ellipticDivOp_apply, divVec_congr_nhds hF_ev]
    simp [divVec_eq_sum_single (differentiableAt_const _)]
  refine ⟨houtside, fun x hx ↦ ?_⟩
  have hball : ‖x - r₀ • b0E0‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hx1_le1 : |x 1| ≤ 1 := by
    have h1 : |x 1| = |(x - r₀ • b0E0) 1| := by simp [b0E0_apply.2]
    exact h1.symm ▸ (by simpa [Real.norm_eq_abs] using
      ((PiLp.norm_apply_le (x - r₀ • b0E0) 1).trans hball).trans (by linarith))
  have hrad_ge : 7 / 4 ≤ carlemanRadius 0 x := by
    have h0 : r₀ - ρ ≤ ‖x‖ := by
      have hn : ‖r₀ • b0E0‖ = r₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos, b0E0_norm, mul_one]
      linarith [norm_sub_norm_le (r₀ • b0E0) x, norm_sub_rev x (r₀ • b0E0)]
    rw [carlemanRadius_def, sub_zero]
    linarith
  have hrad_pos : 0 < carlemanRadius 0 x := by linarith
  have hxne0 : x ≠ 0 := fun h ↦ by
    rw [h, carlemanRadius_def, sub_zero, norm_zero] at hrad_pos; linarith
  have hx_norm_le : ‖x‖ ≤ M_x := by
    have hn : ‖r₀ • b0E0‖ = r₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos, b0E0_norm, mul_one]
    calc ‖x‖ = ‖(x - r₀ • b0E0) + r₀ • b0E0‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - r₀ • b0E0‖ + ‖r₀ • b0E0‖ := norm_add_le _ _
      _ ≤ ρ + r₀ := add_le_add hball hn.le
      _ ≤ M_x := by dsimp [M_x]; linarith
  have hA_ell := (b0CounterA_elliptic_and_c1 (r₀ := r₀)).1
  have hA_c1 := (b0CounterA_elliptic_and_c1 (r₀ := r₀)).2
  have hx_clΩ : x ∈ closure (Metric.ball (r₀ • b0E0) (1 / 2)) :=
    subset_closure (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith))
  have hA_cd : ContDiffAt ℝ 2 (b0CounterA r₀) x :=
    (b0CounterA_contDiff r₀).contDiffAt.of_le (by decide)
  have hA_symm : ∀ ξ η, ⟪b0CounterA r₀ x ξ, η⟫_ℝ = ⟪ξ, b0CounterA r₀ x η⟫_ℝ :=
    (ellipticMatrixField_iff.mp hA_ell).2.2.1 x hx_clΩ
  have hA_norm : ‖b0CounterA r₀ x‖ ≤ 4 := (hA_c1 x hx_clΩ).1
  let χ := b0Bump r₀ ρ
  let ψ := b0Psi r₀ β
  let cψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.cos (lam * ψ y)
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ χ y * cψ y
  have hχ_cd : ContDiffAt ℝ 2 χ x := (b0Bump_contDiff r₀ ρ).contDiffAt.of_le (by decide)
  have hψ_cd : ContDiff ℝ ∞ ψ := b0Psi_contDiff r₀ β
  have hcψ_cd : ContDiffAt ℝ 2 cψ x :=
    ((Real.contDiff_cos.comp (contDiff_const.mul hψ_cd)).contDiffAt).of_le (by decide)
  have hv_cd : ContDiffAt ℝ 2 v x := hχ_cd.mul hcψ_cd
  have hw_cd : ContDiffAt ℝ 2 (carlemanNegHalfWeight lam β 0) x :=
    (contDiffAt_carlemanNegHalfWeight lam β hxne0).of_le (by decide)
  have hstep1 := b0_ellipticDivOp_mul hA_cd hA_symm hw_cd hv_cd
  have hstep2 := b0_ellipticDivOp_mul hA_cd hA_symm hχ_cd hcψ_cd
  have hcos := b0_ellipticDivOp_cos_mul hA_cd hψ_cd lam
  have hdivw := divVec_elliptic_carlemanNegHalfWeight lam β hxne0 hA_cd
  have hgradw := gradient_carlemanNegHalfWeight lam β hxne0
  have hgradv : gradient v x = cψ x • gradient χ x + χ x • gradient cψ x :=
    gradient_mul (hχ_cd.differentiableAt (by decide)) (hcψ_cd.differentiableAt (by decide))
  have hdivA_x : divVec (fun y ↦ b0CounterA r₀ y (y - 0)) x = 2 + x 0 / 2 := by
    have hF_d : DifferentiableAt ℝ (fun y ↦ b0CounterA r₀ y (y - 0)) x :=
      ((b0CounterA_contDiff r₀).differentiable (by simp) x).clm_apply
        (differentiableAt_id.sub (differentiableAt_const _))
    have hd0 : HasDerivAt (fun s ↦ (1 + (s - r₀) / 2) * s)
        ((1 / 2) * x 0 + (1 + (x 0 - r₀) / 2)) (x 0) := by
      have ha : HasDerivAt (fun s ↦ 1 + (s - r₀) / 2) (1 / 2 : ℝ) (x 0) :=
        ((((hasDerivAt_id' (x 0)).sub_const r₀).div_const 2).const_add 1).congr_deriv (by ring)
      exact (ha.mul (hasDerivAt_id' (x 0))).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun t ↦ (1 - (x 0 - r₀) / 2) * t) (1 - (x 0 - r₀) / 2) (x 1) := by
      simpa using (hasDerivAt_id' (x 1)).const_mul (1 - (x 0 - r₀) / 2)
    have h := b0_divVec_fin2_eq hF_d
      (h₀ := fun s _t ↦ (1 + (s - r₀) / 2) * s)
      (h₁ := fun s t ↦ (1 - (s - r₀) / 2) * t)
      (fun y ↦ by simpa using (b0CounterA_apply r₀ y (y - 0)).1)
      (fun y ↦ by simpa using (b0CounterA_apply r₀ y (y - 0)).2) hd0 hd1
    linarith
  have hmul_id : carlemanHalfWeight lam β 0 x * ellipticDivOp (b0CounterA r₀) u x =
      lam ^ 2 * χ x * Real.cos (lam * ψ x) *
        (β ^ 2 * (carlemanRadius 0 x) ^ (-2 * β - 4) * ⟪x, b0CounterA r₀ x x⟫_ℝ -
          ⟪gradient ψ x, b0CounterA r₀ x (gradient ψ x)⟫_ℝ) +
      lam ^ 2 * χ x * Real.sin (lam * ψ x) *
        (-2 * β * (carlemanRadius 0 x) ^ (-β - 2) * ⟪x, b0CounterA r₀ x (gradient ψ x)⟫_ℝ) +
      lam * (-χ x * Real.sin (lam * ψ x) * ellipticDivOp (b0CounterA r₀) ψ x -
        2 * Real.sin (lam * ψ x) * ⟪gradient ψ x, b0CounterA r₀ x (gradient χ x)⟫_ℝ -
        β * (β + 2) * (carlemanRadius 0 x) ^ (-β - 4) * χ x * Real.cos (lam * ψ x) *
          ⟪x, b0CounterA r₀ x x⟫_ℝ +
        β * (carlemanRadius 0 x) ^ (-β - 2) * χ x * Real.cos (lam * ψ x) * (2 + x 0 / 2)) +
      (2 * lam * β * (carlemanRadius 0 x) ^ (-β - 2) * Real.cos (lam * ψ x) *
          ⟪x, b0CounterA r₀ x (gradient χ x)⟫_ℝ +
        Real.cos (lam * ψ x) * ellipticDivOp (b0CounterA r₀) χ x) := by
    have hu_eq : u = fun y ↦ carlemanNegHalfWeight lam β 0 y * v y := rfl
    have hcancel : carlemanHalfWeight lam β 0 x * carlemanNegHalfWeight lam β 0 x = 1 :=
      carlemanHalfWeight_mul_negHalfWeight lam β 0 x
    have hsym_x : ∀ ξ, ⟪ξ, b0CounterA r₀ x x⟫_ℝ = ⟪x, b0CounterA r₀ x ξ⟫_ℝ := fun ξ ↦
      (real_inner_comm _ _).trans (hA_symm x ξ)
    have hgrad_ip : ⟪gradient v x, b0CounterA r₀ x x⟫_ℝ =
        Real.cos (lam * ψ x) * ⟪x, b0CounterA r₀ x (gradient χ x)⟫_ℝ -
          lam * χ x * Real.sin (lam * ψ x) * ⟪x, b0CounterA r₀ x (gradient ψ x)⟫_ℝ := by
      rw [hgradv, hcos.1, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, hsym_x (gradient χ x), hsym_x (gradient ψ x)]
      dsimp only [cψ]; ring
    have hgrad_cψ_χ : ⟪gradient cψ x, b0CounterA r₀ x (gradient χ x)⟫_ℝ =
        (-lam * Real.sin (lam * ψ x)) * ⟪gradient ψ x, b0CounterA r₀ x (gradient χ x)⟫_ℝ := by
      rw [hcos.1, real_inner_smul_left]
    rw [hu_eq, hstep1, hgradw, hdivw, hdivA_x, sub_zero, map_smul, real_inner_smul_right,
      hgrad_ip, hstep2, hcos.2, hgrad_cψ_χ]
    calc carlemanHalfWeight lam β 0 x *
          (v x * (lam * β * carlemanNegHalfWeight lam β 0 x *
              ((-(β + 2) * (carlemanRadius 0 x) ^ (-β - 4) +
                  lam * β * (carlemanRadius 0 x) ^ (-2 * β - 4)) * ⟪x, b0CounterA r₀ x x⟫_ℝ +
                (carlemanRadius 0 x) ^ (-β - 2) * (2 + x 0 / 2))) +
            2 * (lam * β * (carlemanRadius 0 x) ^ (-β - 2) * carlemanNegHalfWeight lam β 0 x *
              (Real.cos (lam * ψ x) * ⟪x, b0CounterA r₀ x (gradient χ x)⟫_ℝ -
                lam * χ x * Real.sin (lam * ψ x) * ⟪x, b0CounterA r₀ x (gradient ψ x)⟫_ℝ)) +
            carlemanNegHalfWeight lam β 0 x *
              (cψ x * ellipticDivOp (b0CounterA r₀) χ x +
                2 * (-lam * Real.sin (lam * ψ x) *
                  ⟪gradient ψ x, b0CounterA r₀ x (gradient χ x)⟫_ℝ) +
                χ x * (-lam * Real.sin (lam * ψ x) * ellipticDivOp (b0CounterA r₀) ψ x -
                  lam ^ 2 * Real.cos (lam * ψ x) *
                    ⟪gradient ψ x, b0CounterA r₀ x (gradient ψ x)⟫_ℝ)))
        = (carlemanHalfWeight lam β 0 x * carlemanNegHalfWeight lam β 0 x) *
            (v x * (lam * β *
                ((-(β + 2) * (carlemanRadius 0 x) ^ (-β - 4) +
                    lam * β * (carlemanRadius 0 x) ^ (-2 * β - 4)) * ⟪x, b0CounterA r₀ x x⟫_ℝ +
                  (carlemanRadius 0 x) ^ (-β - 2) * (2 + x 0 / 2))) +
              2 * (lam * β * (carlemanRadius 0 x) ^ (-β - 2) *
                (Real.cos (lam * ψ x) * ⟪x, b0CounterA r₀ x (gradient χ x)⟫_ℝ -
                  lam * χ x * Real.sin (lam * ψ x) * ⟪x, b0CounterA r₀ x (gradient ψ x)⟫_ℝ)) +
              (cψ x * ellipticDivOp (b0CounterA r₀) χ x +
                2 * (-lam * Real.sin (lam * ψ x) *
                  ⟪gradient ψ x, b0CounterA r₀ x (gradient χ x)⟫_ℝ) +
                χ x * (-lam * Real.sin (lam * ψ x) * ellipticDivOp (b0CounterA r₀) ψ x -
                  lam ^ 2 * Real.cos (lam * ψ x) *
                    ⟪gradient ψ x, b0CounterA r₀ x (gradient ψ x)⟫_ℝ))) := by ring
      _ = _ := by rw [hcancel, one_mul]; dsimp only [v, cψ]; ring
  have hχ_bd := b0Bump_nonneg_le_one r₀ ρ x
  have hχ_abs : |χ x| ≤ 1 := abs_le.mpr ⟨by linarith [hχ_bd.1], hχ_bd.2⟩
  have hBump_x := hBump_bd hρ_pos hρ_half x hx
  have hp_x := hp1p2 hρ_pos hρ_le_quarter x hx
  have hψg := b0Psi_grad_and_div (β := β) hr₀_pos x
  have hψ_grad_norm : ‖gradient ψ x‖ ≤ M_ψ1 := by
    have h0 : |gradient ψ x 0| ≤ β * r₀ ^ (-β - 2) := by
      rw [hψg.1, abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith only [hβ]),
        abs_of_pos (Real.rpow_pos_of_pos hr₀_pos _)]
      exact mul_le_of_le_one_right (by positivity) hx1_le1
    have h1 : |gradient ψ x 1| ≤ 2 * β * r₀ ^ (-β - 1) := by
      have hsub : |1 - (x 0 - r₀) / r₀| ≤ 2 := by
        have hx0_le : |x 0 - r₀| ≤ ρ := by
          have h0 : |x 0 - r₀| = |(x - r₀ • b0E0) 0| := by simp [b0E0_apply.1]
          exact h0.symm ▸ (by simpa [Real.norm_eq_abs] using
            (PiLp.norm_apply_le (x - r₀ • b0E0) 0).trans hball)
        have hd : |(x 0 - r₀) / r₀| ≤ 1 := by
          rw [abs_div, abs_of_pos hr₀_pos, div_le_one hr₀_pos]
          linarith
        obtain ⟨a, b⟩ := abs_le.mp hd; rw [abs_le]; constructor <;> linarith
      rw [hψg.2.1, abs_mul, abs_mul, abs_of_pos (by linarith),
        abs_of_pos (Real.rpow_pos_of_pos hr₀_pos _)]
      calc β * r₀ ^ (-β - 1) * |1 - (x 0 - r₀) / r₀| ≤ β * r₀ ^ (-β - 1) * 2 :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = 2 * β * r₀ ^ (-β - 1) := by ring
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0sq : gradient ψ x 0 ^ 2 ≤ (β * r₀ ^ (-β - 2)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have h1sq : gradient ψ x 1 ^ 2 ≤ (2 * β * r₀ ^ (-β - 1)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hprod : 0 ≤ (β * r₀ ^ (-β - 2)) * (2 * β * r₀ ^ (-β - 1)) := by positivity
    dsimp only [M_ψ1]
    calc gradient ψ x 0 ^ 2 + gradient ψ x 1 ^ 2
        ≤ (β * r₀ ^ (-β - 2)) ^ 2 + (2 * β * r₀ ^ (-β - 1)) ^ 2 := add_le_add h0sq h1sq
      _ ≤ (β * r₀ ^ (-β - 2) + 2 * β * r₀ ^ (-β - 1)) ^ 2 := by
          rw [add_sq]; linarith only [hprod]
  have hψ_div_abs : |ellipticDivOp (b0CounterA r₀) ψ x| ≤ M_ψ2 := by
    rw [hψg.2.2, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (by linarith), abs_of_pos (Real.rpow_pos_of_pos hr₀_pos _)]
    exact mul_le_of_le_one_right (by positivity) hx1_le1
  have hr2_bd : (carlemanRadius 0 x) ^ (-β - 2) ≤ M_r2 :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hrad_ge (by linarith)
  have hr4_bd : (carlemanRadius 0 x) ^ (-β - 4) ≤ M_r4 :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hrad_ge (by linarith)
  have hdivA_abs : |2 + x 0 / 2| ≤ M_divA := by
    have hx0_abs : |x 0| ≤ r₀ + 1 := by
      have h1 : |x 0| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
      linarith only [h1, hx_norm_le, show M_x = r₀ + 1 from rfl]
    calc |2 + x 0 / 2| ≤ |(2 : ℝ)| + |x 0 / 2| := abs_add_le _ _
      _ = 2 + |x 0| / 2 := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ M_divA := by dsimp [M_divA]; linarith
  have hAxx_bd : |⟪x, b0CounterA r₀ x x⟫_ℝ| ≤ 4 * M_x ^ 2 := by
    calc |⟪x, b0CounterA r₀ x x⟫_ℝ| ≤ ‖x‖ * ‖b0CounterA r₀ x x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖b0CounterA r₀ x‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((b0CounterA r₀ x).le_opNorm x) (norm_nonneg _)
      _ ≤ M_x * (4 * M_x) :=
          mul_le_mul hx_norm_le (mul_le_mul hA_norm hx_norm_le (norm_nonneg _) (by norm_num))
            (by positivity) (by dsimp [M_x]; linarith)
      _ = 4 * M_x ^ 2 := by ring
  have hlam2_ρ2 : lam ^ 2 * ρ ^ 2 = lam ^ (4 / 3 : ℝ) := by
    dsimp only [ρ]
    rw [show lam ^ 2 = lam ^ (2 : ℝ) from (Real.rpow_two lam).symm,
      show (lam ^ (-(1 / 3 : ℝ))) ^ 2 = (lam ^ (-(1 / 3 : ℝ))) ^ (2 : ℝ) from
        (Real.rpow_two _).symm,
      ← Real.rpow_mul hlam_pos.le, ← Real.rpow_add hlam_pos]
    congr 1; norm_num
  have hlam_invρ : lam / ρ = lam ^ (4 / 3 : ℝ) := by
    dsimp only [ρ]
    calc lam / lam ^ (-(1 / 3 : ℝ))
        = lam ^ (1 : ℝ) * lam ^ (-(-(1 / 3 : ℝ))) := by
          rw [div_eq_mul_inv, Real.rpow_one, ← Real.rpow_neg hlam_pos.le]
      _ = lam ^ ((1 : ℝ) + -(-(1 / 3 : ℝ))) := (Real.rpow_add hlam_pos _ _).symm
      _ = lam ^ (4 / 3 : ℝ) := by congr 1; norm_num
  have hinvρ2_le : 1 / ρ ^ 2 ≤ lam ^ (4 / 3 : ℝ) := by
    dsimp only [ρ]
    rw [one_div, ← Real.rpow_two, ← Real.rpow_mul hlam_pos.le, ← Real.rpow_neg hlam_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hlam_ge1 (by norm_num)
  have hlam_le : lam ≤ lam ^ (4 / 3 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one lam]
    exact Real.rpow_le_rpow_of_exponent_le hlam_ge1 (by norm_num)
  have hlam_ge_invρ : 1 ≤ 1 / ρ := by
    rw [one_le_div hρ_pos]; linarith
  have h_invρ_le : lam ≤ lam / ρ := by
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_right hlam_pos.le (by simpa [one_div] using hlam_ge_invρ)
  have hcos_abs : |Real.cos (lam * ψ x)| ≤ 1 := Real.abs_cos_le_one _
  have hsin_abs : |Real.sin (lam * ψ x)| ≤ 1 := Real.abs_sin_le_one _
  have hP1 : |lam ^ 2 * χ x * Real.cos (lam * ψ x) *
        (β ^ 2 * (carlemanRadius 0 x) ^ (-2 * β - 4) * ⟪x, b0CounterA r₀ x x⟫_ℝ -
          ⟪gradient ψ x, b0CounterA r₀ x (gradient ψ x)⟫_ℝ)| ≤ C_p1 * lam ^ (4 / 3 : ℝ) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg lam)]
    calc lam ^ 2 * |χ x| * |Real.cos (lam * ψ x)| * _
        ≤ lam ^ 2 * 1 * 1 * (C_p1 * ρ ^ 2) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hχ_abs (sq_nonneg _)) hcos_abs
            (abs_nonneg _) (by positivity)) hp_x.1 (abs_nonneg _) (by positivity)
      _ = C_p1 * (lam ^ 2 * ρ ^ 2) := by ring
      _ = C_p1 * lam ^ (4 / 3 : ℝ) := by rw [hlam2_ρ2]
  have hP2 : |lam ^ 2 * χ x * Real.sin (lam * ψ x) *
        (-2 * β * (carlemanRadius 0 x) ^ (-β - 2) * ⟪x, b0CounterA r₀ x (gradient ψ x)⟫_ℝ)| ≤
      C_p2 * lam ^ (4 / 3 : ℝ) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg lam)]
    calc lam ^ 2 * |χ x| * |Real.sin (lam * ψ x)| * _
        ≤ lam ^ 2 * 1 * 1 * (C_p2 * ρ ^ 2) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hχ_abs (sq_nonneg _)) hsin_abs
            (abs_nonneg _) (by positivity)) hp_x.2 (abs_nonneg _) (by positivity)
      _ = C_p2 * (lam ^ 2 * ρ ^ 2) := by ring
      _ = C_p2 * lam ^ (4 / 3 : ℝ) := by rw [hlam2_ρ2]
  have hP3a : |(-χ x * Real.sin (lam * ψ x) * ellipticDivOp (b0CounterA r₀) ψ x)| ≤
      M_ψ2 * (1 / ρ) := by
    rw [abs_mul, abs_mul, abs_neg]
    calc |χ x| * |Real.sin (lam * ψ x)| * |ellipticDivOp (b0CounterA r₀) ψ x|
        ≤ 1 * 1 * M_ψ2 :=
          mul_le_mul (mul_le_mul hχ_abs hsin_abs (abs_nonneg _) zero_le_one) hψ_div_abs
            (abs_nonneg _) (by norm_num)
      _ = M_ψ2 * 1 := by ring
      _ ≤ M_ψ2 * (1 / ρ) := mul_le_mul_of_nonneg_left hlam_ge_invρ (by positivity)
  have hP3b : |2 * Real.sin (lam * ψ x) * ⟪gradient ψ x, b0CounterA r₀ x (gradient χ x)⟫_ℝ| ≤
      (2 * M_ψ1 * 4 * C_b1) * (1 / ρ) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hip : |⟪gradient ψ x, b0CounterA r₀ x (gradient χ x)⟫_ℝ| ≤ M_ψ1 * (4 * (C_b1 / ρ)) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hψ_grad_norm
        (((b0CounterA r₀ x).le_opNorm _).trans (mul_le_mul hA_norm hBump_x.1 (norm_nonneg _)
          (by norm_num))) (norm_nonneg _) (by positivity))
    calc 2 * |Real.sin (lam * ψ x)| * |⟪gradient ψ x, b0CounterA r₀ x (gradient χ x)⟫_ℝ|
        ≤ 2 * 1 * (M_ψ1 * (4 * (C_b1 / ρ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsin_abs (by norm_num)) hip (abs_nonneg _)
            (by norm_num)
      _ = (2 * M_ψ1 * 4 * C_b1) * (1 / ρ) := by ring
  have hP3c : |β * (β + 2) * (carlemanRadius 0 x) ^ (-β - 4) * χ x * Real.cos (lam * ψ x) *
        ⟪x, b0CounterA r₀ x x⟫_ℝ| ≤ (β * (β + 2) * M_r4 * (4 * M_x ^ 2)) * (1 / ρ) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith),
      abs_of_pos (by linarith), abs_of_pos (Real.rpow_pos_of_pos hrad_pos _)]
    calc β * (β + 2) * (carlemanRadius 0 x) ^ (-β - 4) * |χ x| * |Real.cos (lam * ψ x)| *
          |⟪x, b0CounterA r₀ x x⟫_ℝ|
        ≤ β * (β + 2) * M_r4 * 1 * 1 * (4 * M_x ^ 2) :=
          mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr4_bd (by positivity))
            hχ_abs (abs_nonneg _) (by positivity)) hcos_abs (abs_nonneg _) (by positivity))
            hAxx_bd (abs_nonneg _) (by positivity)
      _ = (β * (β + 2) * M_r4 * (4 * M_x ^ 2)) * 1 := by ring
      _ ≤ (β * (β + 2) * M_r4 * (4 * M_x ^ 2)) * (1 / ρ) :=
          mul_le_mul_of_nonneg_left hlam_ge_invρ (by positivity)
  have hP3d : |β * (carlemanRadius 0 x) ^ (-β - 2) * χ x * Real.cos (lam * ψ x) * (2 + x 0 / 2)| ≤
      (β * M_r2 * M_divA) * (1 / ρ) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith),
      abs_of_pos (Real.rpow_pos_of_pos hrad_pos _)]
    calc β * (carlemanRadius 0 x) ^ (-β - 2) * |χ x| * |Real.cos (lam * ψ x)| * |2 + x 0 / 2|
        ≤ β * M_r2 * 1 * 1 * M_divA :=
          mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr2_bd (by positivity))
            hχ_abs (abs_nonneg _) (by positivity)) hcos_abs (abs_nonneg _) (by positivity))
            hdivA_abs (abs_nonneg _) (by positivity)
      _ = (β * M_r2 * M_divA) * 1 := by ring
      _ ≤ (β * M_r2 * M_divA) * (1 / ρ) := mul_le_mul_of_nonneg_left hlam_ge_invρ (by positivity)
  have hP3 : |lam * (-χ x * Real.sin (lam * ψ x) * ellipticDivOp (b0CounterA r₀) ψ x -
        2 * Real.sin (lam * ψ x) * ⟪gradient ψ x, b0CounterA r₀ x (gradient χ x)⟫_ℝ -
        β * (β + 2) * (carlemanRadius 0 x) ^ (-β - 4) * χ x * Real.cos (lam * ψ x) *
          ⟪x, b0CounterA r₀ x x⟫_ℝ +
        β * (carlemanRadius 0 x) ^ (-β - 2) * χ x * Real.cos (lam * ψ x) * (2 + x 0 / 2))| ≤
      (M_ψ2 + 2 * M_ψ1 * 4 * C_b1 + β * (β + 2) * M_r4 * (4 * M_x ^ 2) + β * M_r2 * M_divA) *
        lam ^ (4 / 3 : ℝ) := by
    rw [abs_mul, abs_of_pos hlam_pos]
    have htri :
        |-χ x * Real.sin (lam * ψ x) * ellipticDivOp (b0CounterA r₀) ψ x -
            2 * Real.sin (lam * ψ x) * ⟪gradient ψ x, b0CounterA r₀ x (gradient χ x)⟫_ℝ -
            β * (β + 2) * (carlemanRadius 0 x) ^ (-β - 4) * χ x * Real.cos (lam * ψ x) *
              ⟪x, b0CounterA r₀ x x⟫_ℝ +
            β * (carlemanRadius 0 x) ^ (-β - 2) * χ x * Real.cos (lam * ψ x) * (2 + x 0 / 2)| ≤
          (M_ψ2 + 2 * M_ψ1 * 4 * C_b1 + β * (β + 2) * M_r4 * (4 * M_x ^ 2) +
            β * M_r2 * M_divA) * (1 / ρ) := by
      have ha := abs_add_le
        (-χ x * Real.sin (lam * ψ x) * ellipticDivOp (b0CounterA r₀) ψ x -
          2 * Real.sin (lam * ψ x) * ⟪gradient ψ x, b0CounterA r₀ x (gradient χ x)⟫_ℝ -
          β * (β + 2) * (carlemanRadius 0 x) ^ (-β - 4) * χ x * Real.cos (lam * ψ x) *
            ⟪x, b0CounterA r₀ x x⟫_ℝ)
        (β * (carlemanRadius 0 x) ^ (-β - 2) * χ x * Real.cos (lam * ψ x) * (2 + x 0 / 2))
      have hb := abs_sub
        (-χ x * Real.sin (lam * ψ x) * ellipticDivOp (b0CounterA r₀) ψ x -
          2 * Real.sin (lam * ψ x) * ⟪gradient ψ x, b0CounterA r₀ x (gradient χ x)⟫_ℝ)
        (β * (β + 2) * (carlemanRadius 0 x) ^ (-β - 4) * χ x * Real.cos (lam * ψ x) *
          ⟪x, b0CounterA r₀ x x⟫_ℝ)
      have hc := abs_sub
        (-χ x * Real.sin (lam * ψ x) * ellipticDivOp (b0CounterA r₀) ψ x)
        (2 * Real.sin (lam * ψ x) * ⟪gradient ψ x, b0CounterA r₀ x (gradient χ x)⟫_ℝ)
      linarith only [ha, hb, hc, hP3a, hP3b, hP3c, hP3d]
    calc lam *
          |-χ x * Real.sin (lam * ψ x) * ellipticDivOp (b0CounterA r₀) ψ x -
            2 * Real.sin (lam * ψ x) * ⟪gradient ψ x, b0CounterA r₀ x (gradient χ x)⟫_ℝ -
            β * (β + 2) * (carlemanRadius 0 x) ^ (-β - 4) * χ x * Real.cos (lam * ψ x) *
              ⟪x, b0CounterA r₀ x x⟫_ℝ +
            β * (carlemanRadius 0 x) ^ (-β - 2) * χ x * Real.cos (lam * ψ x) * (2 + x 0 / 2)|
        ≤ lam * ((M_ψ2 + 2 * M_ψ1 * 4 * C_b1 + β * (β + 2) * M_r4 * (4 * M_x ^ 2) +
            β * M_r2 * M_divA) * (1 / ρ)) :=
          mul_le_mul_of_nonneg_left htri hlam_pos.le
      _ = (M_ψ2 + 2 * M_ψ1 * 4 * C_b1 + β * (β + 2) * M_r4 * (4 * M_x ^ 2) +
            β * M_r2 * M_divA) * (lam / ρ) := by ring
      _ = _ := by rw [hlam_invρ]
  have hP4a : |2 * lam * β * (carlemanRadius 0 x) ^ (-β - 2) * Real.cos (lam * ψ x) *
        ⟪x, b0CounterA r₀ x (gradient χ x)⟫_ℝ| ≤
      (2 * β * M_r2 * M_x * 4 * C_b1) * lam ^ (4 / 3 : ℝ) := by
    have hip : |⟪x, b0CounterA r₀ x (gradient χ x)⟫_ℝ| ≤ M_x * (4 * (C_b1 / ρ)) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hx_norm_le
        (((b0CounterA r₀ x).le_opNorm _).trans (mul_le_mul hA_norm hBump_x.1 (norm_nonneg _)
          (by norm_num))) (norm_nonneg _) (by positivity))
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hlam_pos, abs_of_pos (by linarith),
      abs_of_pos (Real.rpow_pos_of_pos hrad_pos _)]
    calc 2 * lam * β * (carlemanRadius 0 x) ^ (-β - 2) * |Real.cos (lam * ψ x)| *
          |⟪x, b0CounterA r₀ x (gradient χ x)⟫_ℝ|
        ≤ 2 * lam * β * M_r2 * 1 * (M_x * (4 * (C_b1 / ρ))) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr2_bd (by positivity)) hcos_abs
            (abs_nonneg _) (by positivity)) hip (abs_nonneg _) (by positivity)
      _ = (2 * β * M_r2 * M_x * 4 * C_b1) * (lam / ρ) := by ring
      _ = (2 * β * M_r2 * M_x * 4 * C_b1) * lam ^ (4 / 3 : ℝ) := by rw [hlam_invρ]
  have hP4b : |Real.cos (lam * ψ x) * ellipticDivOp (b0CounterA r₀) χ x| ≤
      C_b2 * lam ^ (4 / 3 : ℝ) := by
    rw [abs_mul]
    calc |Real.cos (lam * ψ x)| * |ellipticDivOp (b0CounterA r₀) χ x|
        ≤ 1 * (C_b2 / ρ ^ 2) := mul_le_mul hcos_abs hBump_x.2 (abs_nonneg _) zero_le_one
      _ = C_b2 * (1 / ρ ^ 2) := by ring
      _ ≤ C_b2 * lam ^ (4 / 3 : ℝ) := mul_le_mul_of_nonneg_left hinvρ2_le hCb2_nn
  rw [show carlemanHalfWeight lam β 0 x * |ellipticDivOp (b0CounterA r₀) u x| =
      |carlemanHalfWeight lam β 0 x * ellipticDivOp (b0CounterA r₀) u x| from by
    rw [abs_mul, abs_of_pos (carlemanHalfWeight_pos _ _ _ _)], hmul_id]
  have htri := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hP1 hP2)) hP3))
    ((abs_add_le _ _).trans (add_le_add hP4a hP4b)))
  exact htri.trans_eq (by dsimp [C_L]; ring)

private lemma b0_square_cos_lower_bound {β : ℝ} (hβ : 1 ≤ β) :
    let r₀ := 2 * β
    ∃ lam_cos : ℝ, 64 ≤ lam_cos ∧
      ∀ {lam : ℝ}, lam_cos ≤ lam →
      let ρ := lam ^ (-(1 / 3 : ℝ))
      let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
        {x | |x 0 - r₀| ≤ ρ / 4 ∧ |x 1| ≤ ρ / 4}
      (1 / 16 : ℝ) * ρ ^ 2 ≤ ∫ x in Q, (Real.cos (lam * b0Psi r₀ β x)) ^ 2 := by
  let r₀ : ℝ := 2 * β
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀_ge2 : 2 ≤ r₀ := by dsimp [r₀]; linarith
  let lam_cos : ℝ := max 64 ((16 * r₀ ^ (β + 1) / β) ^ (3 / 2 : ℝ) + 1)
  refine ⟨lam_cos, le_max_left _ _, fun {lam} hlam ↦ ?_⟩
  intro ρ Q
  have hlam64 : 64 ≤ lam := (le_max_left _ _).trans hlam
  have hlam_pos : 0 < lam := by linarith
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hlam_pos _
  have hρ_quarter : ρ ≤ 1 / 4 := by
    have h64 : (64 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 4 := by
      rw [show (64 : ℝ) = 4 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h64]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hlam64 (by norm_num)
  have hlam_ρ : 16 * r₀ ^ (β + 1) / β ≤ lam * ρ := by
    have hpow : (16 * r₀ ^ (β + 1) / β) ^ (3 / 2 : ℝ) ≤ lam := by
      linarith [le_max_right (64 : ℝ) ((16 * r₀ ^ (β + 1) / β) ^ (3 / 2 : ℝ) + 1)]
    have h23 : ((16 * r₀ ^ (β + 1) / β) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤ lam ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    have hlhs : ((16 * r₀ ^ (β + 1) / β) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = 16 * r₀ ^ (β + 1) / β := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    have hrhs : lam ^ (2 / 3 : ℝ) = lam * ρ := by
      dsimp only [ρ]
      calc lam ^ (2 / 3 : ℝ) = lam ^ ((1 : ℝ) + -(1 / 3 : ℝ)) := by congr 1; norm_num
        _ = lam ^ (1 : ℝ) * lam ^ (-(1 / 3 : ℝ)) := Real.rpow_add hlam_pos 1 _
        _ = lam * lam ^ (-(1 / 3 : ℝ)) := by rw [Real.rpow_one]
    rwa [hlhs, hrhs] at h23
  let e : (ℝ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ (r₀ + p.1) • b0E0 + p.2 • b0E1
      invFun := fun x ↦ (x 0 - r₀, x 1)
      left_inv := fun p ↦ by
        ext <;> simp [b0E0_apply.1, b0E0_apply.2, b0E1_apply.1, b0E1_apply.2]
      right_inv := fun x ↦ by
        ext i; fin_cases i <;> simp [b0E0_apply.1, b0E0_apply.2, b0E1_apply.1, b0E1_apply.2]
      continuous_toFun :=
        ((continuous_const.add continuous_fst).smul continuous_const).add
          (continuous_snd.smul continuous_const)
      continuous_invFun :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.sub continuous_const).prodMk
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous }
  let I : Set ℝ := Set.Icc (-ρ / 4) (ρ / 4)
  have hpre : e ⁻¹' Q = I ×ˢ I := by
    ext p
    have he0' : e p 0 - 2 * β = p.1 := by
      change ((r₀ + p.1) • b0E0 + p.2 • b0E1) 0 - 2 * β = p.1
      simp [b0E0_apply.1, b0E1_apply.1, r₀]
    have he1 : e p 1 = p.2 := by
      change ((r₀ + p.1) • b0E0 + p.2 • b0E1) 1 = p.2
      simp [b0E0_apply.2, b0E1_apply.2]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, I, Set.mem_Icc, Q, he0', he1]
    rw [abs_le, abs_le, show -ρ / 4 = -(ρ / 4) by ring]
  have he_mp : MeasurePreserving e volume volume := b0PairToEuclid_measurePreserving r₀
  have hvol_eq : ∫ x in Q, (Real.cos (lam * b0Psi r₀ β x)) ^ 2 =
      ∫ p in I ×ˢ I, (Real.cos (lam * b0Psi r₀ β (e p))) ^ 2 := by
    have hpre_int := he_mp.setIntegral_preimage_emb e.isClosedEmbedding.measurableEmbedding
      (fun x ↦ (Real.cos (lam * b0Psi r₀ β x)) ^ 2) Q
    rw [hpre] at hpre_int
    exact hpre_int.symm
  have hcont_p : Continuous (fun p : ℝ × ℝ ↦ (Real.cos (lam * b0Psi r₀ β (e p))) ^ 2) :=
    (Real.continuous_cos.comp (continuous_const.mul
      ((b0Psi_contDiff r₀ β).continuous.comp e.continuous))).pow 2
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ (Real.cos (lam * b0Psi r₀ β (e p))) ^ 2)
      (I ×ˢ I) volume :=
    hcont_p.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [hvol_eq, Measure.volume_eq_prod]
  rw [setIntegral_prod (fun p : ℝ × ℝ ↦ (Real.cos (lam * b0Psi r₀ β (e p))) ^ 2) hint_prod]
  have h_inner : ∀ s ∈ I,
      ρ / 8 ≤ ∫ t in I, (Real.cos (lam * b0Psi r₀ β (e (s, t)))) ^ 2 := fun s hs ↦ by
    let α : ℝ := lam * β * r₀ ^ (-β - 1) * (1 - s / r₀)
    have hs_abs : |s| ≤ ρ / 4 := by
      have : -ρ / 4 = -(ρ / 4) := by ring
      exact abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    have h1s : 1 / 2 ≤ 1 - s / r₀ := by
      have hsr : |s / r₀| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hr₀_pos]
        calc |s| / r₀ ≤ (1 / 16) / 2 :=
              div_le_div₀ (by positivity) (by linarith) (by norm_num : (0 : ℝ) < 2) hr₀_ge2
          _ ≤ 1 / 2 := by norm_num
      linarith [(abs_le.mp hsr).2]
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hα_inv_bd : 1 / α ≤ ρ / 8 := by
      have hα_ge : lam * β * r₀ ^ (-β - 1) * (1 / 2) ≤ α :=
        mul_le_mul_of_nonneg_left h1s (by positivity)
      rw [div_le_iff₀ hα_pos]
      calc 1 ≤ (lam * ρ) * (β / (16 * r₀ ^ (β + 1))) := by
            rw [← div_le_iff₀ (by positivity)]
            simpa [div_div] using hlam_ρ
        _ = (lam * β * r₀ ^ (-β - 1) * (1 / 2)) * (ρ / 8) := by
            rw [show -β - 1 = -(β + 1) by ring, Real.rpow_neg hr₀_pos.le]
            ring
        _ ≤ α * (ρ / 8) := mul_le_mul_of_nonneg_right hα_ge (by positivity)
        _ = (ρ / 8) * α := by ring
    have hfn_eq : (fun t ↦ (Real.cos (lam * b0Psi r₀ β (e (s, t)))) ^ 2) =
        fun t ↦ (Real.cos (α * t)) ^ 2 := by
      ext t
      have he0 : e (s, t) 0 = r₀ + s := by
        change ((r₀ + s) • b0E0 + t • b0E1) 0 = r₀ + s
        simp [b0E0_apply.1, b0E1_apply.1]
      have he1 : e (s, t) 1 = t := by
        change ((r₀ + s) • b0E0 + t • b0E1) 1 = t
        simp [b0E0_apply.2, b0E1_apply.2]
      have hpsi : b0Psi r₀ β (e (s, t)) = β * r₀ ^ (-β - 1) * t * (1 - s / r₀) := by
        rw [b0Psi_apply, he0, he1, add_sub_cancel_left]
      rw [hpsi,
        show lam * (β * r₀ ^ (-β - 1) * t * (1 - s / r₀)) = α * t from by dsimp [α]; ring]
    rw [hfn_eq]
    have hint_eq : ∫ t in I, (Real.cos (α * t)) ^ 2 =
        ∫ t in (-ρ / 4)..(ρ / 4), (Real.cos (α * t)) ^ 2 := by
      dsimp [I]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (by linarith : -ρ / 4 ≤ ρ / 4)]
    rw [hint_eq, intervalIntegral.integral_comp_mul_left (fun u ↦ (Real.cos u) ^ 2) hα_pos.ne',
      integral_cos_sq, smul_eq_mul]
    have herr_bd : |(Real.cos (α * (ρ / 4)) * Real.sin (α * (ρ / 4)) -
        Real.cos (α * (-ρ / 4)) * Real.sin (α * (-ρ / 4))) / (2 * α)| ≤ 1 / α := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * α)]
      have hnum : |Real.cos (α * (ρ / 4)) * Real.sin (α * (ρ / 4)) -
          Real.cos (α * (-ρ / 4)) * Real.sin (α * (-ρ / 4))| ≤ 2 := by
        have h1 : |Real.cos (α * (ρ / 4)) * Real.sin (α * (ρ / 4))| ≤ 1 := by
          rw [abs_mul]
          calc |Real.cos (α * (ρ / 4))| * |Real.sin (α * (ρ / 4))| ≤ 1 * 1 :=
                mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _)
                  zero_le_one
            _ = 1 := one_mul 1
        have h2 : |Real.cos (α * (-ρ / 4)) * Real.sin (α * (-ρ / 4))| ≤ 1 := by
          rw [abs_mul]
          calc |Real.cos (α * (-ρ / 4))| * |Real.sin (α * (-ρ / 4))| ≤ 1 * 1 :=
                mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _)
                  zero_le_one
            _ = 1 := one_mul 1
        exact (abs_sub _ _).trans (by linarith)
      calc |Real.cos (α * (ρ / 4)) * Real.sin (α * (ρ / 4)) -
            Real.cos (α * (-ρ / 4)) * Real.sin (α * (-ρ / 4))| / (2 * α)
          ≤ 2 / (2 * α) := div_le_div_of_nonneg_right hnum (by positivity)
        _ = 1 / α := by field_simp
    have heq_calc : α⁻¹ * ((Real.cos (α * (ρ / 4)) * Real.sin (α * (ρ / 4)) -
        Real.cos (α * (-ρ / 4)) * Real.sin (α * (-ρ / 4)) + α * (ρ / 4) - α * (-ρ / 4)) / 2) =
        ρ / 4 + (Real.cos (α * (ρ / 4)) * Real.sin (α * (ρ / 4)) -
          Real.cos (α * (-ρ / 4)) * Real.sin (α * (-ρ / 4))) / (2 * α) := by
      field_simp [hα_pos.ne']; ring
    rw [heq_calc]
    linarith [(abs_le.mp herr_bd).1]
  have hint_const : ∫ _s in I, (ρ / 8) = (1 / 16 : ℝ) * ρ ^ 2 := by
    dsimp [I]
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  have hint_prod_r : Integrable (fun p : ℝ × ℝ ↦ (Real.cos (lam * b0Psi r₀ β (e p))) ^ 2)
      ((volume.restrict I).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint_prod
  have houter_int : IntegrableOn (fun s ↦ ∫ t in I, (Real.cos (lam * b0Psi r₀ β (e (s, t)))) ^ 2)
      I volume := hint_prod_r.integral_prod_left
  calc (1 / 16 : ℝ) * ρ ^ 2 = ∫ _s in I, (ρ / 8) := hint_const.symm
    _ ≤ ∫ s in I, ∫ t in I, (Real.cos (lam * b0Psi r₀ β (e (s, t)))) ^ 2 :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) houter_int
          measurableSet_Icc h_inner

/-- Counterexample refuting the literal claim in Theorem 3.1
(`main.tex:480`, `arXiv:2206.09824v1`) that $\beta_0$ depends only on
$\|A\|_{C^1(\overline{\Omega})}$ and $\Lambda$. Even in fixed dimension $d = 2$ with fixed
$\Lambda = 2$ and uniform $C^1$ bounds $\|A(\mathbf{x})\| \le 4$,
$\|DA(\mathbf{x})\| \le 4$ on $\overline{\Omega}$, no single $\beta_0 > 0$ can work for all smooth
bounded nonempty domains $\Omega \subset \mathbb{R}^2$ and observation points
$\mathbf{x}_0 \notin \overline{\Omega}$. -/
theorem not_theorem_3_1_beta0_indep_of_domain :
    ¬ (∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin 2))},
        TauCeti.PDE.IsSmoothBoundedDomain Ω → Ω.Nonempty →
        ∀ {x₀ : EuclideanSpace ℝ (Fin 2)}, x₀ ∉ closure Ω →
        ∀ {Λ : ℝ}
          {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ]
            EuclideanSpace ℝ (Fin 2)},
          EllipticMatrixField Ω Λ A →
          Λ ≤ 2 →
          (∀ x ∈ closure Ω, ‖A x‖ ≤ 4 ∧ ‖fderiv ℝ A x‖ ≤ 4) →
        ∃ C₁ > 0, ∃ C₂ > 0, ∀ {β : ℝ}, β₀ ≤ β →
          ∀ {lam : ℝ}, 2 * (domainRMax Ω x₀) ^ β ≤ lam →
          ∀ {u : EuclideanSpace ℝ (Fin 2) → ℝ}, (∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x) →
          ∃ U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
            ContDiff ℝ 1 U ∧
            (∀ x ∈ closure Ω,
              (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
                |ellipticDivOp A u x| ^ 2 ≥
              C₁ * (TauCeti.PDE.divVec U x +
                lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
                  (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
                lam * β * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2)) ∧
            (∀ x ∈ closure Ω,
              ‖U x‖ ≤ C₂ * carlemanWeight lam β x₀ x *
                (lam ^ 3 * β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
                  lam * β * ‖gradient u x‖ ^ 2))) := by
  rintro ⟨β₀, hβ₀, hUnif⟩
  let β : ℝ := max β₀ 1
  have hβ_ge0 : β₀ ≤ β := le_max_left _ _
  have hβ_ge1 : 1 ≤ β := le_max_right _ _
  have hβ_pos : 0 < β := by linarith
  let r₀ : ℝ := 2 * β
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀_ge2 : 2 ≤ r₀ := by dsimp [r₀]; linarith
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (r₀ • b0E0) (1 / 2)
  have hΩ_sm : TauCeti.PDE.IsSmoothBoundedDomain Ω :=
    TauCeti.PDE.isSmoothBoundedDomain_ball _ (by norm_num)
  have hΩ_ne : Ω.Nonempty := ⟨r₀ • b0E0, Metric.mem_ball_self (by norm_num)⟩
  have h0_not_cl : (0 : EuclideanSpace ℝ (Fin 2)) ∉ closure Ω := by
    intro h0
    have hball : ‖(0 : EuclideanSpace ℝ (Fin 2)) - r₀ • b0E0‖ ≤ 1 / 2 := by
      simpa [dist_eq_norm] using closure_ball_subset_closedBall h0
    have hn : ‖(0 : EuclideanSpace ℝ (Fin 2)) - r₀ • b0E0‖ = r₀ := by
      rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos, b0E0_norm, mul_one]
    linarith
  obtain ⟨hA_ell, hA_c1⟩ := b0CounterA_elliptic_and_c1 (r₀ := r₀)
  obtain ⟨C₁, hC₁, C₂, _, hEst⟩ := hUnif hΩ_sm hΩ_ne h0_not_cl hA_ell (le_refl 2) hA_c1
  obtain ⟨C_L, hCL_nn, hL_bd⟩ := b0_conjugation_lhs_bound hβ_ge1
  obtain ⟨lam_cos, hlam_cos64, hcos_bd⟩ := b0_square_cos_lower_bound hβ_ge1
  have h_ball_rad_le : ∀ x ∈ Ω, carlemanRadius 0 x ≤ r₀ + 1 / 2 := fun x hx ↦ by
    have hball : ‖x - r₀ • b0E0‖ ≤ 1 / 2 := (Metric.mem_ball.mp hx).le
    have hn : ‖r₀ • b0E0‖ = r₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos, b0E0_norm, mul_one]
    rw [carlemanRadius_def, sub_zero]
    calc ‖x‖ = ‖(x - r₀ • b0E0) + r₀ • b0E0‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - r₀ • b0E0‖ + ‖r₀ • b0E0‖ := norm_add_le _ _
      _ ≤ 1 / 2 + r₀ := add_le_add hball hn.le
      _ = r₀ + 1 / 2 := by ring
  let C_lhs : ℝ := 4 * (r₀ + 1 / 2) ^ (β + 2) * C_L ^ 2
  let c_rhs : ℝ := (1 / 16 : ℝ) * β ^ 4 * (r₀ + 1 / 2) ^ (-2 * β - 2)
  have hcrhs_pos : 0 < c_rhs := by positivity
  let M_ratio : ℝ := (C_lhs / (C₁ * c_rhs)) + 1
  let lam : ℝ := max lam_cos (max (2 * (domainRMax Ω 0) ^ β) (M_ratio ^ (3 : ℕ)))
  have hlam_cos : lam_cos ≤ lam := le_max_left _ _
  have hlam64 : 64 ≤ lam := hlam_cos64.trans hlam_cos
  have hlam_pos : 0 < lam := by linarith
  have hlam_R : 2 * (domainRMax Ω 0) ^ β ≤ lam :=
    (le_max_left _ _).trans (le_max_right _ _)
  let ρ : ℝ := lam ^ (-(1 / 3 : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hlam_pos _
  have hρ_quarter : ρ ≤ 1 / 4 := by
    have h64 : (64 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 4 := by
      rw [show (64 : ℝ) = 4 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hlam64 (by norm_num)).trans_eq h64
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    carlemanNegHalfWeight lam β 0 y * (b0Bump r₀ ρ y * Real.cos (lam * b0Psi r₀ β y))
  have hu_cd : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x := fun x hx ↦ by
    have hxne0 : x ≠ 0 := fun h ↦ h0_not_cl (h ▸ hx)
    have h1 : ContDiffAt ℝ 2 (carlemanNegHalfWeight lam β 0) x :=
      (contDiffAt_carlemanNegHalfWeight lam β hxne0).of_le (by decide)
    have h2 : ContDiffAt ℝ 2 (b0Bump r₀ ρ) x := (b0Bump_contDiff r₀ ρ).contDiffAt.of_le (by decide)
    have h3 : ContDiffAt ℝ 2 (fun y ↦ Real.cos (lam * b0Psi r₀ β y)) x :=
      (Real.contDiff_cos.comp (contDiff_const.mul (b0Psi_contDiff r₀ β))).contDiffAt.of_le
        (by decide)
    exact h1.mul (h2.mul h3)
  obtain ⟨U, hU_cd, hpt, hfl⟩ := hEst hβ_ge0 hlam_R hu_cd
  obtain ⟨hout, hin⟩ := hL_bd hlam64
  have hU_surf_zero : (∫ x, ‖U x‖ ∂(TauCeti.PDE.surfaceMeasure Ω)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxF
    have hx_sph : ‖x - r₀ • b0E0‖ = 1 / 2 := by
      rw [show Ω = Metric.ball (r₀ • b0E0) (1 / 2) from rfl,
        frontier_ball (r₀ • b0E0) (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hxF
      simpa [Metric.mem_sphere, dist_eq_norm] using hxF
    have hx_not_ball : x ∉ Metric.closedBall (r₀ • b0E0) ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm, hx_sph]; linarith
    obtain ⟨hu0, hgu0, _⟩ := hout x hx_not_ball
    have hu0' : u x = 0 := hu0
    have hgu0' : gradient u x = 0 := hgu0
    have hbd := hfl x (frontier_subset_closure hxF)
    rw [hu0', hgu0', abs_zero, norm_zero] at hbd
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hbd
    exact le_antisymm hbd (norm_nonneg _)
  have hdiv_nonneg : 0 ≤ ∫ x in Ω, TauCeti.PDE.divVec U x := by
    have hgg := neg_integral_norm_surfaceMeasure_le_integral_divVec (by decide : 1 ≤ 2) hΩ_sm hU_cd
    linarith [hU_surf_zero]
  let B_ρ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (r₀ • b0E0) ρ
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0 - r₀| ≤ ρ / 4 ∧ |x 1| ≤ ρ / 4}
  have hB_sub_Ω : B_ρ ⊆ Ω := fun x hx ↦ by
    have hx' : ‖x - r₀ • b0E0‖ ≤ ρ := by simpa [B_ρ, Metric.mem_closedBall, dist_eq_norm] using hx
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hQ_sub_Ω : Q ⊆ Ω := fun x hx ↦ by
    have hns : ‖x - r₀ • b0E0‖ ^ 2 = (x 0 - r₀) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [b0E0_apply.1, b0E0_apply.2, Real.norm_eq_abs, sq_abs]
    have hx0 : (x 0 - r₀) ^ 2 ≤ (ρ / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.1 2
    have hx1 : (x 1) ^ 2 ≤ (ρ / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.2 2
    have hsum_sq : (x 0 - r₀) ^ 2 + (x 1) ^ 2 ≤ (ρ / 2) ^ 2 := by
      calc (x 0 - r₀) ^ 2 + (x 1) ^ 2 ≤ (ρ / 4) ^ 2 + (ρ / 4) ^ 2 := add_le_add hx0 hx1
        _ = ρ ^ 2 / 8 := by ring
        _ ≤ (ρ / 2) ^ 2 := by nlinarith [sq_nonneg ρ]
    have hnorm : ‖x - r₀ • b0E0‖ ≤ ρ / 2 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hns]; exact hsum_sq
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hQ_bump : ∀ x ∈ Q, b0Bump r₀ ρ x = 1 := fun x hx ↦ by
    refine b0Bump_eq_one hρ_pos ?_
    have hx0 : (x 0 - r₀) ^ 2 ≤ (ρ / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.1 2
    have hx1 : (x 1) ^ 2 ≤ (ρ / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.2 2
    calc (x 0 - r₀) ^ 2 + (x 1) ^ 2 ≤ (ρ / 4) ^ 2 + (ρ / 4) ^ 2 := add_le_add hx0 hx1
      _ = ρ ^ 2 / 8 := by ring
      _ ≤ ρ ^ 2 / 4 := by nlinarith [sq_nonneg ρ]
  have hu_cd_ne0 : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → ContDiffAt ℝ 2 u x := fun x hxne0 ↦
    ((contDiffAt_carlemanNegHalfWeight lam β hxne0).of_le (by decide)).mul
      (((b0Bump_contDiff r₀ ρ).contDiffAt.of_le (by decide)).mul
        ((Real.contDiff_cos.comp (contDiff_const.mul (b0Psi_contDiff r₀ β))).contDiffAt.of_le
          (by decide)))
  have hL_cont : ContinuousOn (ellipticDivOp (b0CounterA r₀) u) (closure Ω) := by
    intro x hx
    have hxne0 : x ≠ 0 := fun h ↦ h0_not_cl (h ▸ hx)
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ b0CounterA r₀ y (gradient u y)
    have hF_cd : ContDiffAt ℝ 1 F x :=
      ((b0CounterA_contDiff r₀).contDiffAt.of_le (by decide)).clm_apply
        ((hu_cd_ne0 x hxne0).gradient_right (by norm_num))
    have hF_eq : ellipticDivOp (b0CounterA r₀) u =ᶠ[𝓝 x]
        fun y ↦ ∑ i : Fin 2, fderiv ℝ F y (EuclideanSpace.single i 1) i := by
      filter_upwards [isOpen_ne.mem_nhds hxne0] with y hy
      have hFy_diff : DifferentiableAt ℝ F y :=
        ((b0CounterA_contDiff r₀).differentiable (by simp) y).clm_apply
          (((hu_cd_ne0 y hy).gradient_right (by norm_num)).differentiableAt one_ne_zero)
      have hcoord : ∀ i : Fin 2, fderiv ℝ (fun z ↦ F z i) y =
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).comp (fderiv ℝ F y) := fun i ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt.comp y
          hFy_diff.hasFDerivAt).fderiv
      rw [ellipticDivOp_apply, divVec_eq_sum_single hFy_diff]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoord i]
      rfl
    have hsum_cont : ContinuousAt
        (fun y ↦ ∑ i : Fin 2, fderiv ℝ F y (EuclideanSpace.single i 1) i) x := by
      simp_rw [Fin.sum_univ_two]
      have hterm : ∀ i : Fin 2, ContinuousAt
          (fun y ↦ fderiv ℝ F y (EuclideanSpace.single i 1) i) x := fun i ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).continuous.continuousAt.comp
          (((hF_cd.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt).clm_apply
            continuousAt_const)
      exact (hterm 0).add (hterm 1)
    exact (hsum_cont.congr hF_eq.symm).continuousWithinAt
  have hgu_cont : ContinuousOn (gradient u) (closure Ω) := fun x hx ↦
    (((hu_cd_ne0 x (fun h ↦ h0_not_cl (h ▸ hx))).gradient_right
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt).continuousWithinAt
  have hu_cont : ContinuousOn u (closure Ω) := fun x hx ↦
    ((hu_cd_ne0 x (fun h ↦ h0_not_cl (h ▸ hx))).continuousAt).continuousWithinAt
  have hrad_cont : ContinuousOn (carlemanRadius 0) (closure Ω) :=
    (continuous_carlemanRadius 0).continuousOn
  have hrad_ne0 : ∀ x ∈ closure Ω, carlemanRadius 0 x ≠ 0 := fun x hx ↦
    (carlemanRadius_pos (show x ≠ 0 from fun h ↦ h0_not_cl (h ▸ hx))).ne'
  have hW_cont : ContinuousOn (carlemanWeight lam β 0) (closure Ω) := fun x hx ↦
    ((contDiffAt_carlemanWeight lam β
      (show x ≠ 0 from fun h ↦ h0_not_cl (h ▸ hx))).continuousAt).continuousWithinAt
  have hLHS_cont : ContinuousOn
      (fun x ↦ (carlemanRadius 0 x) ^ (β + 2) * carlemanWeight lam β 0 x *
        |ellipticDivOp (b0CounterA r₀) u x| ^ 2) (closure Ω) :=
    ((hrad_cont.rpow continuousOn_const (fun x hx ↦ Or.inl (hrad_ne0 x hx))).mul hW_cont).mul
      (hL_cont.abs.pow 2)
  have hT1_cont : ContinuousOn
      (fun x ↦ lam ^ 3 * β ^ 4 * carlemanWeight lam β 0 x *
        (carlemanRadius 0 x) ^ (-2 * β - 2) * |u x| ^ 2) (closure Ω) :=
    ((continuousOn_const.mul hW_cont).mul
      (hrad_cont.rpow continuousOn_const (fun x hx ↦ Or.inl (hrad_ne0 x hx)))).mul
      (hu_cont.abs.pow 2)
  have hT2_cont : ContinuousOn
      (fun x ↦ lam * β * carlemanWeight lam β 0 x * ‖gradient u x‖ ^ 2) (closure Ω) :=
    (continuousOn_const.mul hW_cont).mul (hgu_cont.norm.pow 2)
  have hdivU_cont : ContinuousOn (TauCeti.PDE.divVec U) (closure Ω) :=
    (TauCeti.PDE.continuous_divVec hU_cd).continuousOn
  have hint_cl : ∀ {f : EuclideanSpace ℝ (Fin 2) → ℝ}, ContinuousOn f (closure Ω) →
      IntegrableOn f Ω volume := fun hf ↦
    (hf.integrableOn_compact hΩ_sm.isBounded.isCompact_closure).mono_set subset_closure
  have hLHS_int := hint_cl hLHS_cont
  have hT1_int := hint_cl hT1_cont
  have hT2_int := hint_cl hT2_cont
  have hdivU_int := hint_cl hdivU_cont
  let Box : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0 - r₀| ≤ ρ ∧ |x 1| ≤ ρ}
  have hB_sub_Box : B_ρ ⊆ Box := fun x hx ↦ by
    have hball : ‖x - r₀ • b0E0‖ ≤ ρ := by simpa [B_ρ, Metric.mem_closedBall, dist_eq_norm] using hx
    refine ⟨?_, ?_⟩
    · have h0 : |x 0 - r₀| = |(x - r₀ • b0E0) 0| := by simp [b0E0_apply.1]
      rw [h0]
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - r₀ • b0E0) 0).trans hball
    · have h1 : |x 1| = |(x - r₀ • b0E0) 1| := by simp [b0E0_apply.2]
      rw [h1]
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - r₀ • b0E0) 1).trans hball
  have hBox_sub_Ω : Box ⊆ Ω := fun x hx ↦ by
    have hns : ‖x - r₀ • b0E0‖ ^ 2 = (x 0 - r₀) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [b0E0_apply.1, b0E0_apply.2, Real.norm_eq_abs, sq_abs]
    have hx0 : (x 0 - r₀) ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.1 2
    have hx1 : (x 1) ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.2 2
    have hsq_lt : ‖x - r₀ • b0E0‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      have hρsq : ρ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ_quarter 2
      linarith
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq_lt
  let c_lhs_pt : ℝ := (r₀ + 1 / 2) ^ (β + 2) * (C_L * lam ^ (4 / 3 : ℝ)) ^ 2
  have hBox_meas : MeasurableSet Box := by
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0 - r₀|) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.sub continuous_const).abs
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1|) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.abs
    exact (isClosed_le hc0 continuous_const).measurableSet.inter
      (isClosed_le hc1 continuous_const).measurableSet
  have hBox_vol : ∫ _x in Box, (c_lhs_pt : ℝ) = C_lhs * lam ^ (8 / 3 : ℝ) * ρ ^ 2 := by
    let e : (ℝ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun p ↦ (r₀ + p.1) • b0E0 + p.2 • b0E1
        invFun := fun x ↦ (x 0 - r₀, x 1)
        left_inv := fun p ↦ by
          ext <;> simp [b0E0_apply.1, b0E0_apply.2, b0E1_apply.1, b0E1_apply.2]
        right_inv := fun x ↦ by
          ext i; fin_cases i <;> simp [b0E0_apply.1, b0E0_apply.2, b0E1_apply.1, b0E1_apply.2]
        continuous_toFun :=
          ((continuous_const.add continuous_fst).smul continuous_const).add
            (continuous_snd.smul continuous_const)
        continuous_invFun :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.sub continuous_const).prodMk
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous }
    let J : Set ℝ := Set.Icc (-ρ) ρ
    have hpre : e ⁻¹' Box = J ×ˢ J := by
      ext p
      have he0 : e p 0 - r₀ = p.1 := by
        change ((r₀ + p.1) • b0E0 + p.2 • b0E1) 0 - r₀ = p.1
        simp [b0E0_apply.1, b0E1_apply.1]
      have he1 : e p 1 = p.2 := by
        change ((r₀ + p.1) • b0E0 + p.2 • b0E1) 1 = p.2
        simp [b0E0_apply.2, b0E1_apply.2]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, J, Set.mem_Icc, Box,
        he0, he1, abs_le]
    have he_mp : MeasurePreserving e volume volume := b0PairToEuclid_measurePreserving r₀
    have hpre_int := he_mp.setIntegral_preimage_emb e.isClosedEmbedding.measurableEmbedding
      (fun _ ↦ c_lhs_pt) Box
    rw [hpre] at hpre_int
    have hint_J : IntegrableOn (fun _ : ℝ × ℝ ↦ c_lhs_pt) (J ×ˢ J) volume :=
      continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hprod := setIntegral_prod (fun _ : ℝ × ℝ ↦ c_lhs_pt) hint_J
    have hconst_J : ∫ _t in J, c_lhs_pt = (2 * ρ) * c_lhs_pt := by
      dsimp [J]; rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
    have houter : ∫ _s in J, ((2 * ρ) * c_lhs_pt) = 4 * ρ ^ 2 * c_lhs_pt := by
      dsimp [J]; rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
    rw [← hpre_int, Measure.volume_eq_prod, hprod]
    simp_rw [hconst_J]
    rw [houter]
    have hlam83 : (lam ^ (4 / 3 : ℝ)) ^ 2 = lam ^ (8 / 3 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hlam_pos.le]; congr 1; norm_num
    dsimp only [c_lhs_pt, C_lhs]
    rw [mul_pow, hlam83]; ring
  have hLHS_le : ∫ x in Ω, (carlemanRadius 0 x) ^ (β + 2) * carlemanWeight lam β 0 x *
      |ellipticDivOp (b0CounterA r₀) u x| ^ 2 ≤ C_lhs * lam ^ (8 / 3 : ℝ) * ρ ^ 2 := by
    have hint_ind : IntegrableOn (Box.indicator (fun _ ↦ c_lhs_pt)) Ω volume := by
      refine IntegrableOn.indicator ?_ hBox_meas
      exact (continuousOn_const.integrableOn_compact hΩ_sm.isBounded.isCompact_closure).mono_set
        subset_closure
    have hpt_ind : ∀ x ∈ Ω,
        (carlemanRadius 0 x) ^ (β + 2) * carlemanWeight lam β 0 x *
          |ellipticDivOp (b0CounterA r₀) u x| ^ 2 ≤ Box.indicator (fun _ ↦ c_lhs_pt) x := by
      intro x hxΩ
      by_cases hxB : x ∈ B_ρ
      · rw [Set.indicator_of_mem (hB_sub_Box hxB)]
        have hrad_le : carlemanRadius 0 x ≤ r₀ + 1 / 2 := h_ball_rad_le x hxΩ
        have hrad_pos : 0 < carlemanRadius 0 x :=
          carlemanRadius_pos (fun h ↦ h0_not_cl (h ▸ subset_closure hxΩ))
        have hr_pow : (carlemanRadius 0 x) ^ (β + 2) ≤ (r₀ + 1 / 2) ^ (β + 2) :=
          Real.rpow_le_rpow hrad_pos.le hrad_le (by linarith)
        have hW_sq : carlemanWeight lam β 0 x * |ellipticDivOp (b0CounterA r₀) u x| ^ 2 =
            (carlemanHalfWeight lam β 0 x * |ellipticDivOp (b0CounterA r₀) u x|) ^ 2 := by
          rw [mul_pow, carlemanHalfWeight_sq]
        have hL_sq : (carlemanHalfWeight lam β 0 x * |ellipticDivOp (b0CounterA r₀) u x|) ^ 2 ≤
            (C_L * lam ^ (4 / 3 : ℝ)) ^ 2 :=
          pow_le_pow_left₀
            (mul_nonneg (carlemanHalfWeight_pos _ _ _ _).le (abs_nonneg _)) (hin x hxB) 2
        rw [mul_assoc, hW_sq]
        exact mul_le_mul hr_pow hL_sq (sq_nonneg _)
          (Real.rpow_nonneg (by linarith : 0 ≤ r₀ + 1 / 2) _)
      · obtain ⟨_, _, hdiv0⟩ := hout x hxB
        rw [hdiv0, abs_zero, zero_pow two_ne_zero, mul_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) x
    calc ∫ x in Ω, (carlemanRadius 0 x) ^ (β + 2) * carlemanWeight lam β 0 x *
          |ellipticDivOp (b0CounterA r₀) u x| ^ 2
        ≤ ∫ x in Ω, Box.indicator (fun _ ↦ c_lhs_pt) x :=
          setIntegral_mono_on hLHS_int hint_ind hΩ_sm.isOpen.measurableSet hpt_ind
      _ = ∫ x in Box, (c_lhs_pt : ℝ) := by
          rw [setIntegral_indicator hBox_meas, Set.inter_eq_right.mpr hBox_sub_Ω]
      _ = C_lhs * lam ^ (8 / 3 : ℝ) * ρ ^ 2 := hBox_vol
  have hRHS_ge : C₁ * c_rhs * lam ^ 3 * ρ ^ 2 ≤
      ∫ x in Ω, (carlemanRadius 0 x) ^ (β + 2) * carlemanWeight lam β 0 x *
        |ellipticDivOp (b0CounterA r₀) u x| ^ 2 := by
    have hmono :
        ∫ x in Ω, C₁ * (TauCeti.PDE.divVec U x +
          lam ^ 3 * β ^ 4 * carlemanWeight lam β 0 x *
            (carlemanRadius 0 x) ^ (-2 * β - 2) * |u x| ^ 2 +
          lam * β * carlemanWeight lam β 0 x * ‖gradient u x‖ ^ 2) ≤
        ∫ x in Ω, (carlemanRadius 0 x) ^ (β + 2) * carlemanWeight lam β 0 x *
          |ellipticDivOp (b0CounterA r₀) u x| ^ 2 :=
      setIntegral_mono_on (((hdivU_int.add hT1_int).add hT2_int).const_mul C₁) hLHS_int
        hΩ_sm.isOpen.measurableSet fun x hxΩ ↦ hpt x (subset_closure hxΩ)
    have hsplit :
        ∫ x in Ω, C₁ * (TauCeti.PDE.divVec U x +
          lam ^ 3 * β ^ 4 * carlemanWeight lam β 0 x *
            (carlemanRadius 0 x) ^ (-2 * β - 2) * |u x| ^ 2 +
          lam * β * carlemanWeight lam β 0 x * ‖gradient u x‖ ^ 2) =
        C₁ * ((∫ x in Ω, TauCeti.PDE.divVec U x) +
          (∫ x in Ω, lam ^ 3 * β ^ 4 * carlemanWeight lam β 0 x *
            (carlemanRadius 0 x) ^ (-2 * β - 2) * |u x| ^ 2) +
          (∫ x in Ω, lam * β * carlemanWeight lam β 0 x * ‖gradient u x‖ ^ 2)) := by
      have h12 : IntegrableOn (fun x ↦ TauCeti.PDE.divVec U x +
          lam ^ 3 * β ^ 4 * carlemanWeight lam β 0 x *
            (carlemanRadius 0 x) ^ (-2 * β - 2) * |u x| ^ 2) Ω volume :=
        hdivU_int.add hT1_int
      rw [integral_const_mul, integral_add h12 hT2_int, integral_add hdivU_int hT1_int]
    have hT2_nn : 0 ≤ ∫ x in Ω, lam * β * carlemanWeight lam β 0 x * ‖gradient u x‖ ^ 2 :=
      setIntegral_nonneg hΩ_sm.isOpen.measurableSet fun x _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg hlam_pos.le hβ_pos.le)
          (carlemanWeight_pos _ _ _ _).le) (sq_nonneg _)
    have hQ_int :
        ∫ x in Q, lam ^ 3 * β ^ 4 * carlemanWeight lam β 0 x *
          (carlemanRadius 0 x) ^ (-2 * β - 2) * |u x| ^ 2 ≤
        ∫ x in Ω, lam ^ 3 * β ^ 4 * carlemanWeight lam β 0 x *
          (carlemanRadius 0 x) ^ (-2 * β - 2) * |u x| ^ 2 :=
      setIntegral_mono_set hT1_int
        (Eventually.of_forall fun x ↦
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hlam_pos.le 3)
            (pow_nonneg hβ_pos.le 4)) (carlemanWeight_pos _ _ _ _).le)
            (Real.rpow_nonneg (norm_nonneg (x - 0)) _)) (sq_nonneg _))
        (Eventually.of_forall fun x hx ↦ hQ_sub_Ω hx)
    have hQ_meas : MeasurableSet Q := by
      have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0 - r₀|) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.sub continuous_const).abs
      have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1|) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.abs
      exact (isClosed_le hc0 continuous_const).measurableSet.inter
        (isClosed_le hc1 continuous_const).measurableSet
    have hQ_cos_int : IntegrableOn (fun x ↦ (Real.cos (lam * b0Psi r₀ β x)) ^ 2) Q volume :=
      (((Real.continuous_cos.comp (continuous_const.mul
        (b0Psi_contDiff r₀ β).continuous)).pow 2).continuousOn.integrableOn_compact
        hΩ_sm.isBounded.isCompact_closure).mono_set (hQ_sub_Ω.trans subset_closure)
    have hQ_pt : ∀ x ∈ Q,
        (lam ^ 3 * β ^ 4 * (r₀ + 1 / 2) ^ (-2 * β - 2)) * (Real.cos (lam * b0Psi r₀ β x)) ^ 2 ≤
        lam ^ 3 * β ^ 4 * carlemanWeight lam β 0 x *
          (carlemanRadius 0 x) ^ (-2 * β - 2) * |u x| ^ 2 := by
      intro x hxQ
      have hxΩ : x ∈ Ω := hQ_sub_Ω hxQ
      have hrad_pos : 0 < carlemanRadius 0 x :=
        carlemanRadius_pos (fun h ↦ h0_not_cl (h ▸ subset_closure hxΩ))
      have hrad_le : carlemanRadius 0 x ≤ r₀ + 1 / 2 := h_ball_rad_le x hxΩ
      have hrad_neg : (r₀ + 1 / 2) ^ (-2 * β - 2) ≤ (carlemanRadius 0 x) ^ (-2 * β - 2) :=
        Real.rpow_le_rpow_of_nonpos hrad_pos hrad_le (by linarith)
      have hw_cancel : carlemanWeight lam β 0 x * |u x| ^ 2 =
          (Real.cos (lam * b0Psi r₀ β x)) ^ 2 := by
        have hu_eq : u x = carlemanNegHalfWeight lam β 0 x * Real.cos (lam * b0Psi r₀ β x) := by
          dsimp [u]; rw [hQ_bump x hxQ, one_mul]
        rw [hu_eq, sq_abs, mul_pow, ← mul_assoc, ← carlemanHalfWeight_sq,
          show (carlemanHalfWeight lam β 0 x) ^ 2 * (carlemanNegHalfWeight lam β 0 x) ^ 2 =
            (carlemanHalfWeight lam β 0 x * carlemanNegHalfWeight lam β 0 x) ^ 2 by ring,
          carlemanHalfWeight_mul_negHalfWeight, one_pow, one_mul]
      calc (lam ^ 3 * β ^ 4 * (r₀ + 1 / 2) ^ (-2 * β - 2)) * (Real.cos (lam * b0Psi r₀ β x)) ^ 2
          ≤ (lam ^ 3 * β ^ 4 * (carlemanRadius 0 x) ^ (-2 * β - 2)) *
              (Real.cos (lam * b0Psi r₀ β x)) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrad_neg (by positivity))
              (sq_nonneg _)
        _ = lam ^ 3 * β ^ 4 * (carlemanWeight lam β 0 x * |u x| ^ 2) *
              (carlemanRadius 0 x) ^ (-2 * β - 2) := by rw [hw_cancel]; ring
        _ = _ := by ring
    have hQ_lower : c_rhs * lam ^ 3 * ρ ^ 2 ≤
        ∫ x in Q, lam ^ 3 * β ^ 4 * carlemanWeight lam β 0 x *
          (carlemanRadius 0 x) ^ (-2 * β - 2) * |u x| ^ 2 := by
      calc c_rhs * lam ^ 3 * ρ ^ 2
          = (lam ^ 3 * β ^ 4 * (r₀ + 1 / 2) ^ (-2 * β - 2)) * ((1 / 16 : ℝ) * ρ ^ 2) := by
            dsimp [c_rhs]; ring
        _ ≤ (lam ^ 3 * β ^ 4 * (r₀ + 1 / 2) ^ (-2 * β - 2)) *
              ∫ x in Q, (Real.cos (lam * b0Psi r₀ β x)) ^ 2 :=
            mul_le_mul_of_nonneg_left (hcos_bd hlam_cos) (by positivity)
        _ = ∫ x in Q, (lam ^ 3 * β ^ 4 * (r₀ + 1 / 2) ^ (-2 * β - 2)) *
              (Real.cos (lam * b0Psi r₀ β x)) ^ 2 := (integral_const_mul _ _).symm
        _ ≤ ∫ x in Q, lam ^ 3 * β ^ 4 * carlemanWeight lam β 0 x *
              (carlemanRadius 0 x) ^ (-2 * β - 2) * |u x| ^ 2 :=
            setIntegral_mono_on (hQ_cos_int.const_mul _)
              (hT1_int.mono_set hQ_sub_Ω) hQ_meas hQ_pt
    have hdiv_T1 := add_le_add hdiv_nonneg (hQ_lower.trans hQ_int)
    have hsum_le : c_rhs * lam ^ 3 * ρ ^ 2 ≤
        (∫ x in Ω, TauCeti.PDE.divVec U x) +
        (∫ x in Ω, lam ^ 3 * β ^ 4 * carlemanWeight lam β 0 x *
          (carlemanRadius 0 x) ^ (-2 * β - 2) * |u x| ^ 2) +
        (∫ x in Ω, lam * β * carlemanWeight lam β 0 x * ‖gradient u x‖ ^ 2) := by linarith
    have hmul_C1 := mul_le_mul_of_nonneg_left hsum_le hC₁.le
    rw [← hsplit] at hmul_C1
    linarith
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
  have hlam_83_pos : 0 < lam ^ (8 / 3 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
  have hcomb : C₁ * c_rhs * lam ^ 3 ≤ C_lhs * lam ^ (8 / 3 : ℝ) := by
    have h := hRHS_ge.trans hLHS_le
    nlinarith [hρ2_pos, show (C₁ * c_rhs * lam ^ 3) * ρ ^ 2 = C₁ * c_rhs * lam ^ 3 * ρ ^ 2 by ring,
      show (C_lhs * lam ^ (8 / 3 : ℝ)) * ρ ^ 2 = C_lhs * lam ^ (8 / 3 : ℝ) * ρ ^ 2 by ring]
  have hlam_pow_split : lam ^ 3 = lam ^ (1 / 3 : ℝ) * lam ^ (8 / 3 : ℝ) := by
    rw [show lam ^ 3 = lam ^ (3 : ℝ) from (Real.rpow_natCast lam 3).symm,
      ← Real.rpow_add hlam_pos]
    congr 1; norm_num
  have hlam13_le : C₁ * c_rhs * lam ^ (1 / 3 : ℝ) ≤ C_lhs := by
    rw [hlam_pow_split] at hcomb
    have h' : (C₁ * c_rhs * lam ^ (1 / 3 : ℝ)) * lam ^ (8 / 3 : ℝ) ≤
        C_lhs * lam ^ (8 / 3 : ℝ) := by linarith
    exact le_of_mul_le_mul_right h' hlam_83_pos
  have hM_ge : M_ratio ≤ lam ^ (1 / 3 : ℝ) := by
    have hM_le_lam : M_ratio ^ (3 : ℕ) ≤ lam :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h3 : (M_ratio ^ (3 : ℕ)) ^ (1 / 3 : ℝ) ≤ lam ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hM_le_lam (by norm_num)
    have hMlhs : (M_ratio ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = M_ratio := by
      rw [← Real.rpow_natCast M_ratio 3, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [hMlhs] at h3
  have hlt : C_lhs / (C₁ * c_rhs) < lam ^ (1 / 3 : ℝ) := by
    dsimp only [M_ratio] at hM_ge; linarith
  have hle : lam ^ (1 / 3 : ℝ) ≤ C_lhs / (C₁ * c_rhs) :=
    (le_div_iff₀ (mul_pos hC₁ hcrhs_pos)).mpr (by linarith)
  linarith

end Beta0Counterexample

end Papers.arxiv_2206_09824
