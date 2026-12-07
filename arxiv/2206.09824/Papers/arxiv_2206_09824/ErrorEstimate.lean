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

public import Papers.arxiv_2206_09824.Convexification

import Papers.arxiv_2206_09824.ConvexificationEstimate
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Carleman Minimizer Error Estimates and Joint Intended-Domain Witnesses

Formalizes Theorem 4.2 (`theorem_4_2_error_estimate`), Remark 4.2 (`remark_4_2_h1_error_estimate`),
and joint non-vacuity witnesses (`joint_errorEstimate_witness_2d`, `joint_errorEstimate_witness_1d`)
for Section 4 of `arXiv:2206.09824v1` on the supercritical Hilbert–Sobolev space $H^p(\Omega)$
($p > \lceil d/2 \rceil + 2$) for all spatial dimensions $d \ge 1$.

## Main declarations

* `theorem_4_2_error_estimate`: Carleman-weighted $H^1(\Omega)$, boundary Cauchy, and
  $H^p(\Omega)$ error estimate for the global minimizer $v_{\min}^{\epsilon_0}$ against an exact
  regularized solution $v_{\epsilon_0}$.
* `remark_4_2_h1_error_estimate`: unweighted $H^1(\Omega)$ convergence estimate controlled by
  $\delta^2 + \eta \|v_{\epsilon_0}\|_{H^p(\Omega)}^2$.
* `joint_errorEstimate_witness_2d`, `joint_errorEstimate_witness_1d`: explicit nontrivial
  nonlinear witnesses on Euclidean balls (`d = 2` and `d = 1`, $p = 4$) simultaneously inhabiting
  all hypotheses and conclusions of `theorem_4_1_strong_convexity`,
  `theorem_4_1_unique_minimizer`, `theorem_4_2_error_estimate`, and
  `remark_4_2_h1_error_estimate`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.09824v1`):
* Section 4: Theorem 4.2 (`main.tex` lines 1329–1350) and
  Remark 4.2 (`main.tex` lines 1389–1395).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09824

open BoundedContinuousFunction Filter InnerProductSpace Laplacian MeasureTheory Metric Set Sobolev
  TauCeti.PDE Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

section Helpers

private lemma ee_integrable_volume_of_continuousOn_closure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (closure Ω)) :
    IntegrableOn g Ω volume :=
  (hg.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure

end Helpers

/-! ### Theorem 4.2 and Remark 4.2: Minimizer Error Estimates -/

section ErrorEstimates

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Carleman-weighted $H^1(\Omega)$, boundary Cauchy, and $H^p(\Omega)$ error estimate for a
minimizer $v_{\min}^{\epsilon_0} \in \overline{B(0, M)}$ of `carlemanFunctional` relative to an
exact regularized PDE solution $v_{\epsilon_0} \in \overline{B(0, M)}$ satisfying the boundary
Cauchy bounds $|v_{\epsilon_0}| \le C_{\mathrm{bc}}\delta$ and
$\|\nabla v_{\epsilon_0}\| \le C_{\mathrm{bc}}\delta$ on $\partial\Omega$ ($d \ge 1$). -/
theorem theorem_4_2_error_estimate (hd : 1 ≤ d)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_ne : Ω.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    {F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 2 F) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {M : ℝ} (hM : 0 ≤ M) :
    (let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ;
    ∀ {β : ℝ}, 1 < β →
      ∃ lam₀ > 0, ∀ (C_bc : ℝ), ∃ C_err > 0,
      ∀ {lam : ℝ}, lam₀ ≤ lam →
      ∀ (δ : ℝ) {η : ℝ}, 0 < η →
      ∀ v_eps ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) M,
      ∀ v_min ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) M,
      (∀ x ∈ Ω,
        -ε₀ * Sobolev.SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
            hΩ_lip v_eps x +
          F (x,
            Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_eps x,
            Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip v_eps x) = 0) →
      (∀ x ∈ frontier Ω,
        |Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_eps x| ≤ C_bc * δ ∧
        ‖Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
          hΩ_lip v_eps x‖ ≤ C_bc * δ) →
      (∀ v ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) M,
        carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ v_min ≤
          carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ v) →
      (∫ x in Ω, carlemanWeight lam β x₀ x *
        (|Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (v_eps - v_min) x| ^ 2 +
          ‖Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip (v_eps - v_min) x‖ ^ 2)) +
      lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x *
        (|Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (v_eps - v_min) x| ^ 2 +
          ‖Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip (v_eps - v_min) x‖ ^ 2) ∂(TauCeti.PDE.surfaceMeasure Ω)) +
      η * ‖v_eps - v_min‖ ^ 2 ≤
      C_err * (lam ^ 4 * δ ^ 2 *
        (∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        η * ‖v_eps‖ ^ 2)) := by
  intro hΩ_lip β hβ
  obtain ⟨lam₀, hlam₀, C, hC, hconv⟩ :=
    theorem_4_1_strong_convexity hd hΩ hΩ_ne hx₀ hp hF hε₀ hM hβ
  refine ⟨lam₀, hlam₀, fun C_bc ↦ ?_⟩
  let c_lhs := min C 1
  have hc_lhs_pos : 0 < c_lhs := lt_min hC zero_lt_one
  let C_err := max (2 * C_bc ^ 2) 1 / c_lhs
  refine ⟨C_err, by positivity,
    fun {lam} hlam δ {η} hη v_eps hv_eps v_min hv_min hpde hbc hmin ↦ ?_⟩
  let Ωo : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨Ω, hΩ.isOpen⟩
  let B := Metric.closedBall (0 : SobolevHk Ωo p) M
  let J : SobolevHk Ωo p → ℝ := carlemanFunctional hd hΩ hp F ε₀ lam β η x₀
  -- Step 1: First-order optimality of v_min on convex B: DJ(v_min)(v_eps - v_min) ≥ 0.
  have hfderiv_nonneg :
      0 ≤ carlemanFunctionalFDeriv hd hΩ hx₀ hp (hF.of_le (by decide)) ε₀ lam β η
        v_min (v_eps - v_min) := by
    let Df :=
      carlemanFunctionalFDeriv hd hΩ hx₀ hp (hF.of_le (by decide)) ε₀ lam β η v_min
    have hfd : HasFDerivAt J Df (v_min + (0 : ℝ) • (v_eps - v_min)) := by
      simpa [J, Df] using
        theorem_4_1_frechet_deriv hd hΩ hx₀ hp (hF.of_le (by decide)) ε₀ lam β η v_min
    have hline : HasDerivAt (fun t : ℝ ↦ J (v_min + t • (v_eps - v_min)))
        (Df (v_eps - v_min)) 0 := by
      have hpath : HasDerivAt (fun t : ℝ ↦ v_min + t • (v_eps - v_min)) (v_eps - v_min) 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (v_eps - v_min)).const_add v_min).congr_deriv
          (one_smul ℝ (v_eps - v_min))
      exact hfd.comp_hasDerivAt 0 hpath
    have hquot : Tendsto (fun t : ℝ ↦ t⁻¹ * (J (v_min + t • (v_eps - v_min)) - J v_min))
        (𝓝[>] 0) (𝓝 (Df (v_eps - v_min))) := by
      simpa [smul_eq_mul, zero_add] using hline.tendsto_slope_zero_right
    refine ge_of_tendsto hquot ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hmem : v_min + t • (v_eps - v_min) ∈ B := by
      have hcomb : v_min + t • (v_eps - v_min) = (1 - t) • v_min + t • v_eps := by module
      rw [hcomb]
      exact (convex_closedBall (0 : SobolevHk Ωo p) M) hv_min hv_eps
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hmin _ hmem))
  have hJ_vmin_nonneg : 0 ≤ J v_min :=
    carlemanFunctional_nonneg hd hΩ hp F ε₀ lam β hη.le x₀ v_min
  -- Step 2: Upper bound on J(v_eps) from exact interior PDE residual and boundary bounds.
  have hW_cont : ContinuousOn (carlemanWeight lam β x₀) (closure Ω) := fun x hx ↦
    have hne : x ≠ x₀ := fun h0 ↦ hx₀ (h0 ▸ hx)
    (contDiffAt_carlemanWeight lam β hne).continuousAt.continuousWithinAt
  have hJ_veps_le :
      J v_eps ≤
        (2 * C_bc ^ 2) * (lam ^ 4 * δ ^ 2 *
          (∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure Ω))) +
        η * ‖v_eps‖ ^ 2 := by
    dsimp only [J]
    rw [carlemanFunctional_def]
    have hvol_zero :
        (∫ x in Ω, carlemanWeight lam β x₀ x *
          (-ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
              hΩ_lip v_eps x +
            F (x,
              SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_eps x,
              SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
                hΩ_lip v_eps x)) ^ 2) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hxΩ ↦ ?_
      rw [hpde x hxΩ, sq, mul_zero, mul_zero]
    have hbdry_int1 : Integrable (fun x ↦ carlemanWeight lam β x₀ x *
        (|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_eps x| ^ 2 +
          ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip v_eps x‖ ^ 2)) (TauCeti.PDE.surfaceMeasure Ω) :=
      integrable_surface_of_continuousOn_closure_of_one_le hd hΩ
        (hW_cont.mul (((SobolevHk.continuousOn_evalOnClosure _ _ _).abs.pow 2).add
          ((SobolevHk.continuousOn_gradOnClosure _ _ _ _).norm.pow 2)))
    have hbdry_int2 : Integrable (carlemanWeight lam β x₀) (TauCeti.PDE.surfaceMeasure Ω) :=
      integrable_surface_of_continuousOn_closure_of_one_le hd hΩ hW_cont
    have hbdry_le :
        (∫ x, carlemanWeight lam β x₀ x *
          (|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_eps x| ^ 2 +
            ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip v_eps x‖ ^ 2) ∂(TauCeti.PDE.surfaceMeasure Ω)) ≤
        (2 * C_bc ^ 2 * δ ^ 2) *
          (∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
      rw [← integral_const_mul]
      refine integral_mono_ae hbdry_int1 (hbdry_int2.const_mul (2 * C_bc ^ 2 * δ ^ 2)) ?_
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxF
      obtain ⟨h0, h1⟩ := hbc x hxF
      have hW_nn : 0 ≤ carlemanWeight lam β x₀ x := (carlemanWeight_pos lam β x₀ x).le
      have hsq0 : |SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_eps x| ^ 2 ≤
          (C_bc * δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
      have hsq1 : ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
          hΩ_lip v_eps x‖ ^ 2 ≤ (C_bc * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc carlemanWeight lam β x₀ x *
            (|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_eps x| ^ 2 +
              ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
                hΩ_lip v_eps x‖ ^ 2)
          ≤ carlemanWeight lam β x₀ x * ((C_bc * δ) ^ 2 + (C_bc * δ) ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hsq0 hsq1) hW_nn
        _ = (2 * C_bc ^ 2 * δ ^ 2) * carlemanWeight lam β x₀ x := by ring
    have hlam4_nn : 0 ≤ lam ^ 4 := by positivity
    have hbdry_scaled := mul_le_mul_of_nonneg_left hbdry_le hlam4_nn
    rw [hvol_zero, zero_add]
    calc lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x *
            (|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_eps x| ^ 2 +
              ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
                hΩ_lip v_eps x‖ ^ 2) ∂(TauCeti.PDE.surfaceMeasure Ω)) +
          η * ‖v_eps‖ ^ 2
        ≤ lam ^ 4 * ((2 * C_bc ^ 2 * δ ^ 2) *
            (∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure Ω))) +
          η * ‖v_eps‖ ^ 2 := by linarith
      _ = _ := by ring
  -- Step 3: Combine strong convexity with optimality and the upper bound on J(v_eps).
  have hsc_pair := hconv hlam hη v_eps hv_eps v_min hv_min
  let E_vol := ∫ x in Ω, carlemanWeight lam β x₀ x *
    (|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (v_eps - v_min) x| ^ 2 +
      ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
        hΩ_lip (v_eps - v_min) x‖ ^ 2)
  let E_bdry := ∫ x, carlemanWeight lam β x₀ x *
    (|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (v_eps - v_min) x| ^ 2 +
      ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
        hΩ_lip (v_eps - v_min) x‖ ^ 2) ∂(TauCeti.PDE.surfaceMeasure Ω)
  have hEvol_nn : 0 ≤ E_vol :=
    integral_nonneg fun x ↦ mul_nonneg (carlemanWeight_pos lam β x₀ x).le (by positivity)
  have hEbdry_nn : 0 ≤ E_bdry :=
    integral_nonneg fun x ↦ mul_nonneg (carlemanWeight_pos lam β x₀ x).le (by positivity)
  have hc1 : c_lhs ≤ C := min_le_left _ _
  have hc2 : c_lhs ≤ 1 := min_le_right _ _
  have hlhs_lower :
      c_lhs * (E_vol + lam ^ 4 * E_bdry + η * ‖v_eps - v_min‖ ^ 2) ≤
      C * E_vol + C * lam ^ 4 * E_bdry + η * ‖v_eps - v_min‖ ^ 2 := by
    have t1 : c_lhs * E_vol ≤ C * E_vol := mul_le_mul_of_nonneg_right hc1 hEvol_nn
    have t2 : c_lhs * (lam ^ 4 * E_bdry) ≤ C * lam ^ 4 * E_bdry := by
      calc c_lhs * (lam ^ 4 * E_bdry) = (c_lhs * lam ^ 4) * E_bdry := by ring
        _ ≤ (C * lam ^ 4) * E_bdry :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (by positivity)) hEbdry_nn
        _ = C * lam ^ 4 * E_bdry := by ring
    have t3 : c_lhs * (η * ‖v_eps - v_min‖ ^ 2) ≤ 1 * (η * ‖v_eps - v_min‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hc2 (by positivity)
    linarith
  let M_rhs := max (2 * C_bc ^ 2) 1
  have hrhs_upper :
      (2 * C_bc ^ 2) * (lam ^ 4 * δ ^ 2 *
          (∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure Ω))) +
        η * ‖v_eps‖ ^ 2 ≤
      M_rhs * (lam ^ 4 * δ ^ 2 *
          (∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        η * ‖v_eps‖ ^ 2) := by
    have hm1 : 2 * C_bc ^ 2 ≤ M_rhs := le_max_left _ _
    have hm2 : 1 ≤ M_rhs := le_max_right _ _
    have hint_w_nn : 0 ≤ ∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure Ω) :=
      integral_nonneg fun x ↦ (carlemanWeight_pos lam β x₀ x).le
    have t1 := mul_le_mul_of_nonneg_right hm1 (by positivity :
      0 ≤ lam ^ 4 * δ ^ 2 * ∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure Ω))
    have t2 := mul_le_mul_of_nonneg_right hm2 (by positivity : 0 ≤ η * ‖v_eps‖ ^ 2)
    linarith
  have hcomb :
      c_lhs * (E_vol + lam ^ 4 * E_bdry + η * ‖v_eps - v_min‖ ^ 2) ≤
      M_rhs * (lam ^ 4 * δ ^ 2 *
          (∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        η * ‖v_eps‖ ^ 2) := by
    dsimp only [J, E_vol, E_bdry] at hsc_pair hJ_veps_le hJ_vmin_nonneg hlhs_lower
    linarith
  dsimp only [C_err, M_rhs]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc_lhs_pos, mul_comm _ c_lhs]
  exact hcomb

/-- Unweighted $H^1(\Omega)$ error estimate: for fixed $\beta > 1$ and $\lambda \ge \lambda_0$,
bounding the Carleman weight $e^{2\lambda r^{-\beta}}$ from below and above on
$\overline{\Omega}$ by positive constants yields
$\|v_{\epsilon_0} - v_{\min}^{\epsilon_0}\|_{H^1(\Omega)}^2 \le$
$C_{H^1} (\delta^2 + \eta \|v_{\epsilon_0}\|_{H^p(\Omega)}^2)$ with $C_{H^1}$ independent of
$\delta$ and $\eta$. -/
theorem remark_4_2_h1_error_estimate (hd : 1 ≤ d)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_ne : Ω.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    {F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 2 F) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {M : ℝ} (hM : 0 ≤ M) :
    (let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ;
    ∀ {β : ℝ}, 1 < β →
      ∃ lam₀ > 0, ∀ {lam : ℝ}, lam₀ ≤ lam →
      ∀ (C_bc : ℝ), ∃ C_H1 > 0,
      ∀ (δ : ℝ) {η : ℝ}, 0 < η →
      ∀ v_eps ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) M,
      ∀ v_min ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) M,
      (∀ x ∈ Ω,
        -ε₀ * Sobolev.SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
            hΩ_lip v_eps x +
          F (x,
            Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_eps x,
            Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip v_eps x) = 0) →
      (∀ x ∈ frontier Ω,
        |Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_eps x| ≤ C_bc * δ ∧
        ‖Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
          hΩ_lip v_eps x‖ ≤ C_bc * δ) →
      (∀ v ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) M,
        carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ v_min ≤
          carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ v) →
      ‖Sobolev.SobolevHk.castLEL (hp_one_le hp) (v_eps - v_min)‖ ^ 2 ≤
        C_H1 * (δ ^ 2 + η * ‖v_eps‖ ^ 2)) := by
  intro hΩ_lip β hβ
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
    isFiniteMeasure_surfaceMeasure_of_one_le hd hΩ
  have hrmin_pos : 0 < domainRMin Ω x₀ := domainRMin_pos hΩ.isBounded hΩ_ne hx₀
  let rmin := domainRMin Ω x₀
  let R := domainRMax Ω x₀
  have hR_pos : 0 < R := hrmin_pos.trans_le (domainRMin_le_domainRMax hΩ.isBounded hΩ_ne x₀)
  obtain ⟨lam₀, hlam₀, herr⟩ :=
    theorem_4_2_error_estimate hd hΩ hΩ_ne hx₀ hp hF hε₀ hM hβ
  refine ⟨lam₀, hlam₀, fun {lam} hlam C_bc ↦ ?_⟩
  have hlam_pos : 0 < lam := hlam₀.trans_le hlam
  obtain ⟨C_err, hC_err, herr_lam⟩ := herr C_bc
  let w_min := Real.exp (2 * lam * R ^ (-β))
  let w_max := Real.exp (2 * lam * rmin ^ (-β))
  have hw_min_pos : 0 < w_min := Real.exp_pos _
  let M_bdry := max (lam ^ 4 * w_max * (TauCeti.PDE.surfaceMeasure Ω).real univ) 1
  let C_H1 := C_err * M_bdry / w_min
  refine ⟨C_H1, by positivity, fun δ {η} hη v_eps hv_eps v_min hv_min hpde hbc hmin ↦ ?_⟩
  -- Pointwise lower and upper bounds of carlemanWeight on closure Ω.
  have hW_lower : ∀ x ∈ closure Ω, w_min ≤ carlemanWeight lam β x₀ x := by
    intro x hx
    have hxne : x ≠ x₀ := fun h0 ↦ hx₀ (h0 ▸ hx)
    have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hxne
    have hr_le_R : carlemanRadius x₀ x ≤ R := le_domainRMax hΩ.isBounded x₀ hx
    have hr_neg_ge : R ^ (-β) ≤ (carlemanRadius x₀ x) ^ (-β) := by
      rw [Real.rpow_neg hR_pos.le, Real.rpow_neg hr_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hr_pos β)
        (Real.rpow_le_rpow hr_pos.le hr_le_R hβ_pos.le)
    dsimp only [w_min]
    rw [carlemanWeight_def]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr_neg_ge (by positivity))
  have hW_upper : ∀ x ∈ closure Ω, carlemanWeight lam β x₀ x ≤ w_max := by
    intro x hx
    have hxne : x ≠ x₀ := fun h0 ↦ hx₀ (h0 ▸ hx)
    have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hxne
    have hrmin_le : rmin ≤ carlemanRadius x₀ x := domainRMin_le x₀ hx
    have hr_neg_le : (carlemanRadius x₀ x) ^ (-β) ≤ rmin ^ (-β) := by
      rw [Real.rpow_neg hr_pos.le, Real.rpow_neg hrmin_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hrmin_pos β)
        (Real.rpow_le_rpow hrmin_pos.le hrmin_le hβ_pos.le)
    dsimp only [w_max]
    rw [carlemanWeight_def]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr_neg_le (by positivity))
  -- Exact H^1(Ω) norm identity from SupercriticalJet.
  have hH1_id :
      ‖SobolevHk.castLEL (hp_one_le hp) (v_eps - v_min)‖ ^ 2 =
      ∫ x in Ω, (|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (v_eps - v_min) x| ^ 2 +
        ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
          hΩ_lip (v_eps - v_min) x‖ ^ 2) :=
    SobolevHk.norm_castLEL_one_sq_eq_integral (hp_one_le hp) (hp_d_lt_two_sub_one hp)
      hΩ_lip (v_eps - v_min)
  have hi_unw : IntegrableOn
      (fun x ↦ |SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (v_eps - v_min) x| ^ 2 +
        ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
          hΩ_lip (v_eps - v_min) x‖ ^ 2) Ω volume :=
    ee_integrable_volume_of_continuousOn_closure hΩ
      (((SobolevHk.continuousOn_evalOnClosure _ _ _).abs.pow 2).add
        ((SobolevHk.continuousOn_gradOnClosure _ _ _ _).norm.pow 2))
  have hW_cont : ContinuousOn (carlemanWeight lam β x₀) (closure Ω) := fun x hx ↦
    have hne : x ≠ x₀ := fun h0 ↦ hx₀ (h0 ▸ hx)
    (contDiffAt_carlemanWeight lam β hne).continuousAt.continuousWithinAt
  have hi_w : IntegrableOn
      (fun x ↦ carlemanWeight lam β x₀ x *
        (|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (v_eps - v_min) x| ^ 2 +
          ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip (v_eps - v_min) x‖ ^ 2)) Ω volume :=
    ee_integrable_volume_of_continuousOn_closure hΩ
      (hW_cont.mul (((SobolevHk.continuousOn_evalOnClosure _ _ _).abs.pow 2).add
        ((SobolevHk.continuousOn_gradOnClosure _ _ _ _).norm.pow 2)))
  have hvol_lower :
      w_min * ‖SobolevHk.castLEL (hp_one_le hp) (v_eps - v_min)‖ ^ 2 ≤
      ∫ x in Ω, carlemanWeight lam β x₀ x *
        (|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (v_eps - v_min) x| ^ 2 +
          ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip (v_eps - v_min) x‖ ^ 2) := by
    rw [hH1_id, ← integral_const_mul]
    refine integral_mono_ae (hi_unw.const_mul w_min) hi_w ?_
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
    exact mul_le_mul_of_nonneg_right (hW_lower x (subset_closure hxΩ)) (by positivity)
  have hsurf_w_le :
      (∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure Ω)) ≤
      w_max * (TauCeti.PDE.surfaceMeasure Ω).real univ := by
    have hi_surf : Integrable (carlemanWeight lam β x₀) (TauCeti.PDE.surfaceMeasure Ω) :=
      integrable_surface_of_continuousOn_closure_of_one_le hd hΩ hW_cont
    have h1 : (∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure Ω)) ≤
        ∫ _x, w_max ∂(TauCeti.PDE.surfaceMeasure Ω) := by
      refine integral_mono_ae hi_surf (integrable_const w_max) ?_
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxF
      exact hW_upper x (frontier_subset_closure hxF)
    refine h1.trans_eq ?_
    rw [integral_const, smul_eq_mul, mul_comm]
  have h42 := herr_lam hlam δ hη v_eps hv_eps v_min hv_min hpde hbc hmin
  have hbdry_nonneg :
      0 ≤ lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x *
        (|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (v_eps - v_min) x| ^ 2 +
          ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip (v_eps - v_min) x‖ ^ 2) ∂(TauCeti.PDE.surfaceMeasure Ω)) :=
    mul_nonneg (by positivity) (integral_nonneg fun x ↦
      mul_nonneg (carlemanWeight_pos lam β x₀ x).le (by positivity))
  have hhp_nonneg : 0 ≤ η * ‖v_eps - v_min‖ ^ 2 := by positivity
  have hrhs_bound :
      C_err * (lam ^ 4 * δ ^ 2 *
          (∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        η * ‖v_eps‖ ^ 2) ≤
      C_err * M_bdry * (δ ^ 2 + η * ‖v_eps‖ ^ 2) := by
    have hm1 : lam ^ 4 * w_max * (TauCeti.PDE.surfaceMeasure Ω).real univ ≤ M_bdry :=
      le_max_left _ _
    have hm2 : 1 ≤ M_bdry := le_max_right _ _
    have hterm1 :
        lam ^ 4 * δ ^ 2 * (∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure Ω)) ≤
        M_bdry * δ ^ 2 := by
      calc lam ^ 4 * δ ^ 2 * (∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure Ω))
          ≤ lam ^ 4 * δ ^ 2 * (w_max * (TauCeti.PDE.surfaceMeasure Ω).real univ) :=
            mul_le_mul_of_nonneg_left hsurf_w_le (by positivity)
        _ = (lam ^ 4 * w_max * (TauCeti.PDE.surfaceMeasure Ω).real univ) * δ ^ 2 := by ring
        _ ≤ M_bdry * δ ^ 2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)
    have hterm2 : η * ‖v_eps‖ ^ 2 ≤ M_bdry * (η * ‖v_eps‖ ^ 2) := by
      calc η * ‖v_eps‖ ^ 2 = 1 * (η * ‖v_eps‖ ^ 2) := by ring
        _ ≤ M_bdry * (η * ‖v_eps‖ ^ 2) := mul_le_mul_of_nonneg_right hm2 (by positivity)
    calc C_err * (lam ^ 4 * δ ^ 2 *
            (∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
          η * ‖v_eps‖ ^ 2)
        ≤ C_err * (M_bdry * δ ^ 2 + M_bdry * (η * ‖v_eps‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC_err.le
      _ = C_err * M_bdry * (δ ^ 2 + η * ‖v_eps‖ ^ 2) := by ring
  dsimp only [C_H1]
  rw [div_mul_eq_mul_div, le_div_iff₀ hw_min_pos, mul_comm _ w_min]
  linarith

end ErrorEstimates

/-! ### Joint Intended-Domain Non-Vacuity Witnesses (`d = 2` and `d = 1`) -/

section Witnesses

/-- Carleman-weighted interior $H^1(\Omega)$ squared norm
$\int_\Omega e^{2\lambda r^{-\beta}}(|w|^2 + \|\nabla w\|^2)\,d\mathbf{x}$. -/
def carlemanWeightedVolH1Sq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (lam β : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) : ℝ :=
  let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ
  ∫ x in Ω, carlemanWeight lam β x₀ x *
    (|Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip w x| ^ 2 +
      ‖Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
        hΩ_lip w x‖ ^ 2)

/-- Unfolding identity for `carlemanWeightedVolH1Sq`. -/
theorem carlemanWeightedVolH1Sq_def {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (lam β : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) :
    (let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ;
    carlemanWeightedVolH1Sq hd hΩ hp lam β x₀ w =
      ∫ x in Ω, carlemanWeight lam β x₀ x *
        (|Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip w x| ^ 2 +
          ‖Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip w x‖ ^ 2)) := by rfl

/-- Carleman-weighted boundary Cauchy squared norm
$\int_{\partial\Omega} e^{2\lambda r^{-\beta}}(|w|^2 + \|\nabla w\|^2)\,d\sigma(\mathbf{x})$. -/
def carlemanWeightedBdryH1Sq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (lam β : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) : ℝ :=
  let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ
  ∫ x, carlemanWeight lam β x₀ x *
    (|Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip w x| ^ 2 +
      ‖Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
        hΩ_lip w x‖ ^ 2) ∂(TauCeti.PDE.surfaceMeasure Ω)

/-- Unfolding identity for `carlemanWeightedBdryH1Sq`. -/
theorem carlemanWeightedBdryH1Sq_def {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (lam β : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) :
    (let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ;
    carlemanWeightedBdryH1Sq hd hΩ hp lam β x₀ w =
      ∫ x, carlemanWeight lam β x₀ x *
        (|Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip w x| ^ 2 +
          ‖Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip w x‖ ^ 2) ∂(TauCeti.PDE.surfaceMeasure Ω)) := by rfl

private lemma hp4_of_le_two {d : ℕ} (hd2 : d ≤ 2) :
    Nat.ceil ((d : ℝ) / 2) + 2 < 4 := by
  have hle : (d : ℝ) / 2 ≤ ((1 : ℕ) : ℝ) := by
    have : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
    linarith
  have hceil : Nat.ceil ((d : ℝ) / 2) ≤ 1 := Nat.ceil_le.mpr hle
  omega

private inductive JointBallWitnessPack (d : ℕ) (hd1 : 1 ≤ d) : Prop where
  | intro
    (x₀ : EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (ε₀ M δ C_bc β lam η : ℝ)
    (v_eps : Sobolev.SobolevHk ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, Metric.isOpen_ball⟩ 4)
    (v_min : Sobolev.SobolevHk ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, Metric.isOpen_ball⟩ 4)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < 4)
    (hx₀ : x₀ ∉ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2))
    (hF : ContDiff ℝ 2 F)
    (hε₀ : 0 < ε₀)
    (hM : 0 < M)
    (hδ : 0 < δ)
    (hC_bc : 0 < C_bc)
    (hβ : 0 < β)
    (hlam : 0 < lam)
    (hη : 0 < η)
    (hv_eps_ne : v_eps ≠ 0)
    (hv_eps_mem : v_eps ∈ Metric.closedBall 0 M)
    (hv_min_mem : v_min ∈ Metric.closedBall 0 M)
    (hpde : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2,
      -ε₀ * Sobolev.SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
          (isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd1
            (TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos)) v_eps x +
        F (x,
          Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp)
            (isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd1
              (TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos)) v_eps x,
          Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            (isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd1
              (TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos)) v_eps x) = 0)
    (hbc : ∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2),
      |Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp)
          (isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd1
            (TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos)) v_eps x| ≤ C_bc * δ ∧
      ‖Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
          (isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd1
            (TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos)) v_eps x‖ ≤ C_bc * δ)
    (hmin : ∀ v ∈ Metric.closedBall 0 M,
      carlemanFunctional hd1 (TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos) hp F ε₀ lam β η x₀
          v_min ≤
        carlemanFunctional hd1 (TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos) hp F ε₀ lam β η
          x₀ v)
    (huniq : ∀ w ∈ Metric.closedBall 0 M,
      (∀ v ∈ Metric.closedBall 0 M,
        carlemanFunctional hd1 (TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos) hp F ε₀ lam β η x₀
            w ≤
          carlemanFunctional hd1 (TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos) hp F ε₀ lam β η
            x₀ v) →
      w = v_min)
    (hsc : ∃ C_sc > 0,
      carlemanFunctional hd1 (TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos) hp F ε₀ lam β η x₀
          v_eps -
        carlemanFunctional hd1 (TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos) hp F ε₀ lam β η x₀
          v_min -
        carlemanFunctionalFDeriv hd1 (TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos) hx₀ hp
          (hF.of_le (by decide)) ε₀ lam β η v_min (v_eps - v_min) ≥
        C_sc * carlemanWeightedVolH1Sq hd1
          (TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos) hp lam β x₀ (v_eps - v_min) +
        C_sc * lam ^ 4 * carlemanWeightedBdryH1Sq hd1
          (TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos) hp lam β x₀ (v_eps - v_min) +
        η * ‖v_eps - v_min‖ ^ 2)
    (herr : ∃ C_err > 0,
      carlemanWeightedVolH1Sq hd1 (TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos) hp lam β x₀
          (v_eps - v_min) +
        lam ^ 4 * carlemanWeightedBdryH1Sq hd1
          (TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos) hp lam β x₀ (v_eps - v_min) +
        η * ‖v_eps - v_min‖ ^ 2 ≤
        C_err * (lam ^ 4 * δ ^ 2 *
          (∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure
            (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2))) +
          η * ‖v_eps‖ ^ 2))
    (hh1 : ∃ C_H1 > 0,
      ‖Sobolev.SobolevHk.castLEL (hp_one_le hp) (v_eps - v_min)‖ ^ 2 ≤
        C_H1 * (δ ^ 2 + η * ‖v_eps‖ ^ 2)) : JointBallWitnessPack d hd1

private lemma mkJointBallWitnessPack {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    JointBallWitnessPack d hd1 := by
  let Ω : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 2
  have hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω := TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos
  have hΩ_ne : Ω.Nonempty := ⟨0, Metric.mem_ball_self two_pos⟩
  let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd1 hΩ
  have hp : Nat.ceil ((d : ℝ) / 2) + 2 < 4 := hp4_of_le_two hd2
  let x₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd1⟩ (9 : ℝ)
  have hx₀ : x₀ ∉ closure Ω := by
    intro hmem
    have hcb : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 :=
      closure_ball_subset_closedBall hmem
    rw [mem_closedBall, dist_zero_right] at hcb
    have hnorm : ‖x₀‖ = 9 := by
      simp [x₀, PiLp.norm_single]
    linarith
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (4 - ‖x‖ ^ 2) ^ 2
  have hφ_cd : ContDiff ℝ (4 : ℕ) φ :=
    (contDiff_const.sub (contDiff_norm_sq ℝ (n := (4 : ℕ∞ω)))).pow 2
  have hφ_fr_val : ∀ x ∈ frontier Ω, φ x = 0 := fun x hx ↦ by
    have hsp : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 2 :=
      frontier_ball_subset_sphere hx
    rw [mem_sphere_zero_iff_norm] at hsp
    dsimp only [φ]
    rw [hsp]
    norm_num
  have hφ_fr_grad : ∀ x ∈ frontier Ω, gradient φ x = 0 := fun x hx ↦ by
    have hsp : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 2 :=
      frontier_ball_subset_sphere hx
    rw [mem_sphere_zero_iff_norm] at hsp
    have hψ_diff : DifferentiableAt ℝ (fun y ↦ (4 : ℝ) - ‖y‖ ^ 2) x :=
      (hasStrictFDerivAt_norm_sq x).differentiableAt.const_sub 4
    have hφ_fd := hψ_diff.hasFDerivAt.pow 2
    have hfd0 : fderiv ℝ φ x = 0 := by
      have hsc : (2 • (4 - ‖x‖ ^ 2) ^ (2 - 1) : ℝ) = 0 := by
        rw [hsp]
        norm_num
      rw [hφ_fd.fderiv, hsc, zero_smul]
    simp [gradient, hfd0]
  have hK : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  let v_eps : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ 4 :=
    SobolevHk.ofContDiffOn isOpen_univ hK (subset_univ _) hφ_cd.contDiffOn
  have hv_eps_ne : v_eps ≠ 0 := by
    intro h0
    have h0ball : (0 : EuclideanSpace ℝ (Fin d)) ∈ closure Ω :=
      subset_closure (Metric.mem_ball_self two_pos)
    have hval : SobolevHk.valBCFCLM (Ω := ⟨Ω, hΩ.isOpen⟩) (hp_d_lt_two hp) hΩ_lip v_eps
        ⟨0, h0ball⟩ = φ 0 :=
      SobolevHk.valBCFCLM_ofContDiffOn (Ω := ⟨Ω, hΩ.isOpen⟩) (hp_d_lt_two hp) hΩ_lip
        isOpen_univ (subset_univ _) hφ_cd.contDiffOn ⟨0, h0ball⟩
    have hzero : SobolevHk.valBCFCLM (Ω := ⟨Ω, hΩ.isOpen⟩) (hp_d_lt_two hp) hΩ_lip 0
        ⟨0, h0ball⟩ = 0 := by simp
    rw [h0, hzero] at hval
    have : φ 0 = 16 := by simp [φ]; norm_num
    linarith
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Δ φ x - (φ x ^ 2 + ‖gradient φ x‖ ^ 2)
  have hg_cd : ContDiff ℝ (2 : ℕ) g := by
    have hlap : ContDiff ℝ (2 : ℕ) (Δ φ) :=
      ContDiff.laplacian hφ_cd (by norm_num)
    have hgrad : ContDiff ℝ (2 : ℕ) (gradient φ) := by
      have hf1 : ContDiff ℝ (2 : ℕ) (fderiv ℝ φ) := hφ_cd.fderiv_right (by norm_num)
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp hf1
    have hgrad_sq : ContDiff ℝ (2 : ℕ) (fun x ↦ ‖gradient φ x‖ ^ 2) :=
      (contDiff_norm_sq ℝ (n := (2 : ℕ∞ω))).comp hgrad
    exact hlap.sub (((hφ_cd.of_le (by norm_num)).pow 2).add hgrad_sq)
  let F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ z.2.1 ^ 2 + ‖z.2.2‖ ^ 2 + g z.1
  have hF_cd : ContDiff ℝ 2 F := by
    have hs : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
        z.2.1 ^ 2) := (contDiff_fst.comp contDiff_snd).pow 2
    have hp_cd : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
        ‖z.2.2‖ ^ 2) :=
      (contDiff_norm_sq ℝ (n := (2 : ℕ∞ω))).comp (contDiff_snd.comp contDiff_snd)
    have hg_comp : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
        g z.1) := hg_cd.comp contDiff_fst
    exact (hs.add hp_cd).add hg_comp
  let M : ℝ := ‖v_eps‖ + 1
  have hM_pos : 0 < M := by positivity
  have hv_eps_mem : v_eps ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ 4) M :=
    mem_closedBall_zero_iff.mpr (by dsimp [M]; linarith)
  have hpde : ∀ x ∈ Ω,
      -1 * Sobolev.SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
          hΩ_lip v_eps x +
        F (x,
          Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_eps x,
          Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip v_eps x) = 0 := by
    intro x hxΩ
    have hxcl : x ∈ closure Ω := subset_closure hxΩ
    rw [SobolevHk.evalOnClosure_eq_of_mem_closure _ _ _ hxcl,
      SobolevHk.gradOnClosure_eq_of_mem_closure _ _ _ _ hxcl,
      SobolevHk.laplacianOnClosure_eq_of_mem_closure _ _ _ _ hxcl,
      SobolevHk.valBCFCLM_ofContDiffOn _ _ isOpen_univ (subset_univ _) hφ_cd.contDiffOn ⟨x, hxcl⟩,
      SobolevHk.gradBCFCLM_ofContDiffOn _ _ _ isOpen_univ (subset_univ _) hφ_cd.contDiffOn
        ⟨x, hxcl⟩,
      SobolevHk.laplacianBCFCLM_ofContDiffOn _ _ _ isOpen_univ (subset_univ _) hφ_cd.contDiffOn
        ⟨x, hxcl⟩]
    dsimp only [F, g]
    ring
  have hbc : ∀ x ∈ frontier Ω,
      |Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_eps x| ≤ 1 * (1 / 10 : ℝ) ∧
      ‖Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
        hΩ_lip v_eps x‖ ≤ 1 * (1 / 10 : ℝ) := by
    intro x hxF
    have hxcl : x ∈ closure Ω := frontier_subset_closure hxF
    rw [SobolevHk.evalOnClosure_eq_of_mem_closure _ _ _ hxcl,
      SobolevHk.gradOnClosure_eq_of_mem_closure _ _ _ _ hxcl,
      SobolevHk.valBCFCLM_ofContDiffOn _ _ isOpen_univ (subset_univ _) hφ_cd.contDiffOn ⟨x, hxcl⟩,
      SobolevHk.gradBCFCLM_ofContDiffOn _ _ _ isOpen_univ (subset_univ _) hφ_cd.contDiffOn
        ⟨x, hxcl⟩,
      hφ_fr_val x hxF, hφ_fr_grad x hxF]
    norm_num
  let β : ℝ := 2
  have hβ_gt1 : (1 : ℝ) < β := one_lt_two
  have hβ_pos : 0 < β := zero_lt_one.trans hβ_gt1
  obtain ⟨lam₁, hlam1_pos, C_sc, hCsc_pos, hSC'⟩ :=
    theorem_4_1_strong_convexity hd1 hΩ hΩ_ne hx₀ hp hF_cd one_pos hM_pos.le hβ_gt1
  obtain ⟨lam₂, _, hMin'⟩ :=
    theorem_4_1_unique_minimizer hd1 hΩ hΩ_ne hx₀ hp hF_cd one_pos hM_pos.le hβ_gt1
  obtain ⟨lam₃, _, herr3⟩ :=
    theorem_4_2_error_estimate hd1 hΩ hΩ_ne hx₀ hp hF_cd one_pos hM_pos.le hβ_gt1
  obtain ⟨C_err, hCerr_pos, hThm42'⟩ := herr3 (1 : ℝ)
  obtain ⟨lam₄, _, hRem42'⟩ :=
    remark_4_2_h1_error_estimate hd1 hΩ hΩ_ne hx₀ hp hF_cd one_pos hM_pos.le hβ_gt1
  let lam : ℝ := max lam₁ (max lam₂ (max lam₃ lam₄))
  have hlam1 : lam₁ ≤ lam := le_max_left _ _
  have hlam_pos : 0 < lam := hlam1_pos.trans_le hlam1
  have hlam2 : lam₂ ≤ lam := (le_max_left _ _).trans (le_max_right _ _)
  have hlam3 : lam₃ ≤ lam :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hlam4 : lam₄ ≤ lam :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨v_min, ⟨hv_min_mem, hv_min_prop⟩, hv_min_uniq⟩ := hMin' hlam2 one_pos
  have hsc_inst := hSC' hlam1 one_pos v_eps hv_eps_mem v_min hv_min_mem
  have herr_inst :=
    hThm42' hlam3 (1 / 10 : ℝ) one_pos v_eps hv_eps_mem v_min hv_min_mem hpde hbc hv_min_prop
  obtain ⟨C_H1, hCH1_pos, hh1_bound⟩ := hRem42' hlam4 (1 : ℝ)
  have hh1_inst :=
    hh1_bound (1 / 10 : ℝ) one_pos v_eps hv_eps_mem v_min hv_min_mem hpde hbc hv_min_prop
  exact ⟨x₀, F, 1, M, 1 / 10, 1, β, lam, 1, v_eps, v_min, hp, hx₀, hF_cd,
    one_pos, hM_pos, by norm_num, one_pos, hβ_pos, hlam_pos, one_pos,
    hv_eps_ne, hv_eps_mem, hv_min_mem, hpde, hbc, hv_min_prop,
    fun w hw_mem hw_min ↦ hv_min_uniq w ⟨hw_mem, hw_min⟩,
    ⟨C_sc, hCsc_pos, hsc_inst⟩, ⟨C_err, hCerr_pos, herr_inst⟩, ⟨C_H1, hCH1_pos, hh1_inst⟩⟩

/-- Joint non-vacuity witness in dimension `d = 2` (`Ω = ball 0 2 ⊂ ℝ²`, `p = 4`) simultaneously
inhabiting all hypotheses and conclusions of `theorem_4_1_strong_convexity`,
`theorem_4_1_unique_minimizer`, `theorem_4_2_error_estimate`, and `remark_4_2_h1_error_estimate`
with a nontrivial nonlinear operator `F` and nonzero exact solution `v_eps`. -/
theorem joint_errorEstimate_witness_2d :
    (let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
    let hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω :=
      TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos
    let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain (by decide : 1 ≤ 2) hΩ
    let hp : Nat.ceil (((2 : ℕ) : ℝ) / 2) + 2 < 4 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.ceil_le.mpr (show ((2 : ℕ) : ℝ) / 2 ≤ (1 : ℕ) by norm_num)) 2) (by decide);
    ∃ (x₀ : EuclideanSpace ℝ (Fin 2))
      (F : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
      (ε₀ M δ C_bc β lam η : ℝ)
      (v_eps v_min : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ 4),
      ∃ (hx₀ : x₀ ∉ closure Ω) (hF : ContDiff ℝ 2 F),
        0 < ε₀ ∧ 0 < M ∧ 0 < δ ∧ 0 < C_bc ∧ 0 < β ∧ 0 < lam ∧ 0 < η ∧
        v_eps ≠ 0 ∧
        v_eps ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ 4) M ∧
        v_min ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ 4) M ∧
        (∀ x ∈ Ω,
          -ε₀ * Sobolev.SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
              hΩ_lip v_eps x +
            F (x,
              Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_eps x,
              Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
                hΩ_lip v_eps x) = 0) ∧
        (∀ x ∈ frontier Ω,
          |Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_eps x| ≤ C_bc * δ ∧
          ‖Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip v_eps x‖ ≤ C_bc * δ) ∧
        (∀ v ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ 4) M,
          carlemanFunctional (by decide) hΩ hp F ε₀ lam β η x₀ v_min ≤
            carlemanFunctional (by decide) hΩ hp F ε₀ lam β η x₀ v) ∧
        (∀ w ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ 4) M,
          (∀ v ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ 4) M,
            carlemanFunctional (by decide) hΩ hp F ε₀ lam β η x₀ w ≤
              carlemanFunctional (by decide) hΩ hp F ε₀ lam β η x₀ v) → w = v_min) ∧
        (∃ C_sc > 0,
          carlemanFunctional (by decide) hΩ hp F ε₀ lam β η x₀ v_eps -
            carlemanFunctional (by decide) hΩ hp F ε₀ lam β η x₀ v_min -
            carlemanFunctionalFDeriv (by decide) hΩ hx₀ hp (hF.of_le (by decide)) ε₀ lam β η
              v_min (v_eps - v_min) ≥
            C_sc * carlemanWeightedVolH1Sq (by decide) hΩ hp lam β x₀ (v_eps - v_min) +
            C_sc * lam ^ 4 *
              carlemanWeightedBdryH1Sq (by decide) hΩ hp lam β x₀ (v_eps - v_min) +
            η * ‖v_eps - v_min‖ ^ 2) ∧
        (∃ C_err > 0,
          carlemanWeightedVolH1Sq (by decide) hΩ hp lam β x₀ (v_eps - v_min) +
          lam ^ 4 * carlemanWeightedBdryH1Sq (by decide) hΩ hp lam β x₀ (v_eps - v_min) +
          η * ‖v_eps - v_min‖ ^ 2 ≤
          C_err * (lam ^ 4 * δ ^ 2 *
            (∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
            η * ‖v_eps‖ ^ 2)) ∧
        (∃ C_H1 > 0,
          ‖Sobolev.SobolevHk.castLEL (hp_one_le (d := 2) hp) (v_eps - v_min)‖ ^ 2 ≤
            C_H1 * (δ ^ 2 + η * ‖v_eps‖ ^ 2))) := by
  obtain ⟨x₀, F, ε₀, M, δ, c, β, l, η, ve, vm, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19⟩ := mkJointBallWitnessPack (by decide : 1 ≤ 2) le_rfl
  exact ⟨x₀, F, ε₀, M, δ, c, β, l, η, ve, vm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19⟩

/-- Joint non-vacuity witness in dimension `d = 1` (`Ω = ball 0 2 ⊂ ℝ¹`, `p = 4`) simultaneously
inhabiting all hypotheses and conclusions of `theorem_4_1_strong_convexity`,
`theorem_4_1_unique_minimizer`, `theorem_4_2_error_estimate`, and `remark_4_2_h1_error_estimate`
with a nontrivial nonlinear operator `F` and nonzero exact solution `v_eps`. -/
theorem joint_errorEstimate_witness_1d :
    (let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 2
    let hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω :=
      TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos
    let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain le_rfl hΩ
    let hp : Nat.ceil (((1 : ℕ) : ℝ) / 2) + 2 < 4 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.ceil_le.mpr (show ((1 : ℕ) : ℝ) / 2 ≤ (1 : ℕ) by norm_num)) 2) (by decide);
    ∃ (x₀ : EuclideanSpace ℝ (Fin 1))
      (F : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin 1) → ℝ)
      (ε₀ M δ C_bc β lam η : ℝ)
      (v_eps v_min : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ 4),
      ∃ (hx₀ : x₀ ∉ closure Ω) (hF : ContDiff ℝ 2 F),
        0 < ε₀ ∧ 0 < M ∧ 0 < δ ∧ 0 < C_bc ∧ 0 < β ∧ 0 < lam ∧ 0 < η ∧
        v_eps ≠ 0 ∧
        v_eps ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ 4) M ∧
        v_min ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ 4) M ∧
        (∀ x ∈ Ω,
          -ε₀ * Sobolev.SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
              hΩ_lip v_eps x +
            F (x,
              Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_eps x,
              Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
                hΩ_lip v_eps x) = 0) ∧
        (∀ x ∈ frontier Ω,
          |Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_eps x| ≤ C_bc * δ ∧
          ‖Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip v_eps x‖ ≤ C_bc * δ) ∧
        (∀ v ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ 4) M,
          carlemanFunctional le_rfl hΩ hp F ε₀ lam β η x₀ v_min ≤
            carlemanFunctional le_rfl hΩ hp F ε₀ lam β η x₀ v) ∧
        (∀ w ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ 4) M,
          (∀ v ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ 4) M,
            carlemanFunctional le_rfl hΩ hp F ε₀ lam β η x₀ w ≤
              carlemanFunctional le_rfl hΩ hp F ε₀ lam β η x₀ v) → w = v_min) ∧
        (∃ C_sc > 0,
          carlemanFunctional le_rfl hΩ hp F ε₀ lam β η x₀ v_eps -
            carlemanFunctional le_rfl hΩ hp F ε₀ lam β η x₀ v_min -
            carlemanFunctionalFDeriv le_rfl hΩ hx₀ hp (hF.of_le (by decide)) ε₀ lam β η
              v_min (v_eps - v_min) ≥
            C_sc * carlemanWeightedVolH1Sq le_rfl hΩ hp lam β x₀ (v_eps - v_min) +
            C_sc * lam ^ 4 * carlemanWeightedBdryH1Sq le_rfl hΩ hp lam β x₀ (v_eps - v_min) +
            η * ‖v_eps - v_min‖ ^ 2) ∧
        (∃ C_err > 0,
          carlemanWeightedVolH1Sq le_rfl hΩ hp lam β x₀ (v_eps - v_min) +
          lam ^ 4 * carlemanWeightedBdryH1Sq le_rfl hΩ hp lam β x₀ (v_eps - v_min) +
          η * ‖v_eps - v_min‖ ^ 2 ≤
          C_err * (lam ^ 4 * δ ^ 2 *
            (∫ x, carlemanWeight lam β x₀ x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
            η * ‖v_eps‖ ^ 2)) ∧
        (∃ C_H1 > 0,
          ‖Sobolev.SobolevHk.castLEL (hp_one_le (d := 1) hp) (v_eps - v_min)‖ ^ 2 ≤
            C_H1 * (δ ^ 2 + η * ‖v_eps‖ ^ 2))) := by
  obtain ⟨x₀, F, ε₀, M, δ, c, β, l, η, ve, vm, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19⟩ := mkJointBallWitnessPack le_rfl (by decide : 1 ≤ 2)
  exact ⟨x₀, F, ε₀, M, δ, c, β, l, η, ve, vm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19⟩

end Witnesses

end Papers.arxiv_2206_09824
