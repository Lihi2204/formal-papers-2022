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
public import Papers.arxiv_2206_09824.SobolevCarleman
public import Papers.arxiv_2206_09824.SmoothDomainBridge

/-!
# Strong Convexity and Unique Minimizer for Carleman Convexification

Formalizes Parts 2 and 3 of the Convexification Theorem (`theorem_4_1_strong_convexity` and
`theorem_4_1_unique_minimizer`) of Section 4 of `arXiv:2206.09824v1` on the supercritical
Hilbert–Sobolev space $H^p(\Omega)$ ($p > \lceil d/2 \rceil + 2$) for all spatial dimensions
$d \ge 1$.

## Main declarations

* `theorem_4_1_strong_convexity`: global strong convexity of the Carleman weighted mismatch
  functional $J_{\lambda, \eta}$ on any closed ball $\overline{B(0, M)} \subset H^p(\Omega)$.
* `theorem_4_1_unique_minimizer`: existence and uniqueness of the global minimizer of
  $J_{\lambda, \eta}$ in $\overline{B(0, M)} \subset H^p(\Omega)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.09824v1`):
* Section 4: Theorem 4.1 Parts 2 and 3 (`\label{thm convex}`,
  `\eqref{convexity}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09824

open BoundedContinuousFunction Filter InnerProductSpace MeasureTheory Metric Set Sobolev
  TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

section Helpers

private lemma ce_integrable_volume_of_continuousOn_closure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (closure Ω)) :
    IntegrableOn g Ω volume :=
  (hg.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure

/-- First- and second-order Taylor remainder bounds along a line segment inside a convex set on
which `fderiv ℝ F` and `iteratedFDeriv ℝ 2 F` are uniformly bounded. -/
private lemma c2_taylor_bounds_on_segment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    {S : Set E} (hS_conv : Convex ℝ S)
    {M₁ M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hb₁ : ∀ z ∈ S, ‖fderiv ℝ F z‖ ≤ M₁)
    (hb₂ : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 F z‖ ≤ M₂)
    {z₀ z₁ : E} (hz₀ : z₀ ∈ S) (hz₁ : z₁ ∈ S) :
    |F z₁ - F z₀| ≤ M₁ * ‖z₁ - z₀‖ ∧
    |F z₁ - F z₀ - fderiv ℝ F z₀ (z₁ - z₀)| ≤ M₂ * ‖z₁ - z₀‖ ^ 2 := by
  have hdiff1 : Differentiable ℝ F := hF.differentiable (by decide)
  have hdiff2 : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (by norm_num)).differentiable one_ne_zero
  have h1 : |F z₁ - F z₀| ≤ M₁ * ‖z₁ - z₀‖ := by
    simpa [Real.norm_eq_abs] using
      hS_conv.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hdiff1.differentiableAt) hb₁ hz₀ hz₁
  have hseg_sub : segment ℝ z₀ z₁ ⊆ S := hS_conv.segment_subset hz₀ hz₁
  have hseg_conv : Convex ℝ (segment ℝ z₀ z₁) := convex_segment z₀ z₁
  have hfderiv_lip : ∀ z ∈ segment ℝ z₀ z₁,
      ‖fderiv ℝ F z - fderiv ℝ F z₀‖ ≤ M₂ * ‖z₁ - z₀‖ := by
    intro z hz
    have hz_len : ‖z - z₀‖ ≤ ‖z₁ - z₀‖ := by
      rw [segment_eq_image] at hz
      rcases hz with ⟨b, ⟨hb0, hb1⟩, rfl⟩
      have hsub : ((1 - b) • z₀ + b • z₁) - z₀ = b • (z₁ - z₀) := by module
      rw [hsub, norm_smul, Real.norm_of_nonneg hb0]
      exact mul_le_of_le_one_left (norm_nonneg _) hb1
    have hlip := hseg_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hdiff2.differentiableAt)
      (fun w hw ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ hM₂ fun u ↦
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        have happ : ((fderiv ℝ (fderiv ℝ F) w) u) v = (iteratedFDeriv ℝ 2 F w) ![u, v] :=
          (iteratedFDeriv_two_apply F w ![u, v]).symm
        rw [happ]
        refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
        have hprod : ∏ i : Fin 2, ‖(![u, v] : Fin 2 → E) i‖ = ‖u‖ * ‖v‖ := by
          simp [Fin.prod_univ_two]
        rw [hprod, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hb₂ w (hseg_sub hw)) (by positivity))
      (left_mem_segment ℝ z₀ z₁) hz
    exact hlip.trans (mul_le_mul_of_nonneg_left hz_len hM₂)
  let g : E → ℝ := fun z ↦ F z - fderiv ℝ F z₀ z
  have hg_diff : ∀ z, DifferentiableAt ℝ g z := fun z ↦
    hdiff1.differentiableAt.sub (fderiv ℝ F z₀).differentiableAt
  have hg_fderiv : ∀ z, fderiv ℝ g z = fderiv ℝ F z - fderiv ℝ F z₀ := fun z ↦ by
    change fderiv ℝ (fun w ↦ F w - (fderiv ℝ F z₀) w) z = _
    rw [fderiv_fun_sub hdiff1.differentiableAt (fderiv ℝ F z₀).differentiableAt,
      ContinuousLinearMap.fderiv]
  have h2_raw := hseg_conv.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hg_diff z)
    (fun z hz ↦ by rw [hg_fderiv]; exact hfderiv_lip z hz)
    (left_mem_segment ℝ z₀ z₁) (right_mem_segment ℝ z₀ z₁)
  have hg_sub_eq : g z₁ - g z₀ = F z₁ - F z₀ - fderiv ℝ F z₀ (z₁ - z₀) := by
    dsimp only [g]
    rw [map_sub]
    ring
  rw [hg_sub_eq, Real.norm_eq_abs] at h2_raw
  refine ⟨h1, h2_raw.trans_eq ?_⟩
  ring

end Helpers

/-! ### Theorem 4.1, Part 2: Global Strong Convexity (`\label{thm convex}`, `\eqref{convexity}`) -/

section StrongConvexity

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Global strong convexity of `carlemanFunctional`: for any $M \ge 0$ and each $\beta > 1$,
there exist $\lambda_0 > 0$ and $C > 0$ such that for all $\lambda \ge \lambda_0$, $\eta > 0$,
and $u, v \in \overline{B(0, M)} \subset H^p(\Omega)$ ($p > \lceil d/2 \rceil + 2$, $d \ge 1$), the
Bregman divergence $J_{\lambda, \eta}(u) - J_{\lambda, \eta}(v) - DJ_{\lambda, \eta}(v)(u - v)$
dominates the weighted $H^1(\Omega)$ norm, weighted $\partial\Omega$ Cauchy norm, and
$\eta \|u - v\|_{H^p}^2$. -/
theorem theorem_4_1_strong_convexity (hd : 1 ≤ d)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_ne : Ω.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    {F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 2 F) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {M : ℝ} (hM : 0 ≤ M) :
    let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ
    ∀ {β : ℝ}, 1 < β →
      ∃ lam₀ > 0, ∃ C > 0,
      ∀ {lam : ℝ}, lam₀ ≤ lam →
      ∀ {η : ℝ}, 0 < η →
      ∀ u ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) M,
      ∀ v ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) M,
      carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ u -
        carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ v -
        carlemanFunctionalFDeriv hd hΩ hx₀ hp (hF.of_le (by decide)) ε₀ lam β η v (u - v) ≥
        C * (∫ x in Ω, carlemanWeight lam β x₀ x *
          (|Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (u - v) x| ^ 2 +
            ‖Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip (u - v) x‖ ^ 2)) +
        C * lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x *
          (|Sobolev.SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (u - v) x| ^ 2 +
            ‖Sobolev.SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip (u - v) x‖ ^ 2) ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        η * ‖u - v‖ ^ 2 := by
  intro hΩ_lip β hβ
  let Ωo : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Ω, hΩ.isOpen⟩
  let T_val := SobolevHk.valBCFCLM (Ω := Ωo) (hp_d_lt_two hp) hΩ_lip
  let T_grad := SobolevHk.gradBCFCLM (Ω := Ωo) (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip
  let T_lap :=
    SobolevHk.laplacianBCFCLM (Ω := Ωo) (hp_two_le hp) (hp_d_lt_two_sub_two hp) hΩ_lip
  -- Uniform C^2 bounds on F over the compact jet box determined by closedBall 0 M.
  let R_val := ‖T_val‖ * M
  let R_grad := ‖T_grad‖ * M
  let K_box : Set (EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)) :=
    closure Ω ×ˢ (Metric.closedBall (0 : ℝ) R_val ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_grad)
  have hK_cpt : IsCompact K_box :=
    hΩ.isBounded.isCompact_closure.prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨M_F0, hM_F0⟩ := hK_cpt.exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨M_DF0, hM_DF0⟩ := hK_cpt.exists_bound_of_continuousOn
    (hF.continuous_fderiv (by decide)).continuousOn
  obtain ⟨M_D2F0, hM_D2F0⟩ := hK_cpt.exists_bound_of_continuousOn
    (hF.continuous_iteratedFDeriv (m := 2) le_rfl).continuousOn
  let M_F := max M_F0 1
  let M_DF := max M_DF0 1
  let M_D2F := max M_D2F0 1
  let M_res := ε₀ * (‖T_lap‖ * M) + M_F
  let C_23 := 4 * M_res * M_D2F
  let C_absorb := 2 * M_DF ^ 2 + C_23
  obtain ⟨lam₁, hlam₁, C_vol, hC_vol, C_bdry, hC_bdry, hCar⟩ :=
    corollary_3_2_sobolev_laplacian hd hΩ hΩ_ne hx₀ (zero_lt_one.trans hβ)
  let c_half := (1 / 2 : ℝ) * ε₀ ^ 2
  let lam₀ : ℝ := max lam₁ (max 1 (max ((C_absorb + 1) / (c_half * C_vol) + 1)
    (2 * c_half * C_bdry + 1)))
  refine ⟨lam₀, by positivity, (1 / 2 : ℝ), by norm_num,
    fun {lam} hlam {η} hη u hu v hv ↦ ?_⟩
  have hlam_ge1 : 1 ≤ lam := (le_max_left _ _).trans ((le_max_right _ _).trans hlam)
  have hlam_ge_lam₁ : lam₁ ≤ lam := (le_max_left _ _).trans hlam
  have hlam_pos : 0 < lam := by linarith
  have hu_norm : ‖u‖ ≤ M := mem_closedBall_zero_iff.mp hu
  have hv_norm : ‖v‖ ≤ M := mem_closedBall_zero_iff.mp hv
  let h := u - v
  -- Shorthand pointwise evaluators on closure Ω.
  let ev : SobolevHk Ωo p → EuclideanSpace ℝ (Fin d) → ℝ := fun w x ↦
    SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip w x
  let gr : SobolevHk Ωo p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun w x ↦
    SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip w x
  let lp : SobolevHk Ωo p → EuclideanSpace ℝ (Fin d) → ℝ := fun w x ↦
    SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp) hΩ_lip w x
  have hW_cont : ContinuousOn (carlemanWeight lam β x₀) (closure Ω) := fun x hx ↦
    have hne : x ≠ x₀ := fun h0 ↦ hx₀ (h0 ▸ hx)
    (contDiffAt_carlemanWeight lam β hne).continuousAt.continuousWithinAt
  have hev_cont : ∀ w, ContinuousOn (ev w) (closure Ω) := fun w ↦
    SobolevHk.continuousOn_evalOnClosure _ _ w
  have hgr_cont : ∀ w, ContinuousOn (gr w) (closure Ω) := fun w ↦
    SobolevHk.continuousOn_gradOnClosure _ _ _ w
  have hlp_cont : ∀ w, ContinuousOn (lp w) (closure Ω) := fun w ↦
    SobolevHk.continuousOn_laplacianOnClosure _ _ _ w
  -- Linearity of ev, gr, lp on h = u - v.
  have hev_sub : ∀ x ∈ closure Ω, ev h x = ev u x - ev v x := fun x hx ↦ by
    dsimp only [ev, h]
    rw [SobolevHk.evalOnClosure_eq_of_mem_closure _ _ (u - v) hx,
      SobolevHk.evalOnClosure_eq_of_mem_closure _ _ u hx,
      SobolevHk.evalOnClosure_eq_of_mem_closure _ _ v hx, map_sub]
    rfl
  have hgr_sub : ∀ x ∈ closure Ω, gr h x = gr u x - gr v x := fun x hx ↦ by
    dsimp only [gr, h]
    rw [SobolevHk.gradOnClosure_eq_of_mem_closure _ _ _ (u - v) hx,
      SobolevHk.gradOnClosure_eq_of_mem_closure _ _ _ u hx,
      SobolevHk.gradOnClosure_eq_of_mem_closure _ _ _ v hx, map_sub]
    rfl
  have hlp_sub : ∀ x ∈ closure Ω, lp h x = lp u x - lp v x := fun x hx ↦ by
    dsimp only [lp, h]
    rw [SobolevHk.laplacianOnClosure_eq_of_mem_closure _ _ _ (u - v) hx,
      SobolevHk.laplacianOnClosure_eq_of_mem_closure _ _ _ u hx,
      SobolevHk.laplacianOnClosure_eq_of_mem_closure _ _ _ v hx, map_sub]
    rfl
  -- Exact algebraic Bregman identity (equations (4.5)-(4.7)).
  let res : SobolevHk Ωo p → EuclideanSpace ℝ (Fin d) → ℝ := fun w x ↦
    -ε₀ * lp w x + F (x, ev w x, gr w x)
  let dres : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    -ε₀ * lp h x + (F (x, ev u x, gr u x) - F (x, ev v x, gr v x))
  let taylorRem : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    F (x, ev u x, gr u x) - F (x, ev v x, gr v x) -
      fderiv ℝ F (x, ev v x, gr v x) (0, ev h x, gr h x)
  have hres_cont : ∀ w, ContinuousOn (res w) (closure Ω) := fun w ↦
    (continuous_const.continuousOn.mul (hlp_cont w)).add
      (hF.continuous.comp_continuousOn
        (continuousOn_id.prodMk ((hev_cont w).prodMk (hgr_cont w))))
  have hdres_cont : ContinuousOn dres (closure Ω) :=
    (continuous_const.continuousOn.mul (hlp_cont h)).add
      ((hF.continuous.comp_continuousOn
        (continuousOn_id.prodMk ((hev_cont u).prodMk (hgr_cont u)))).sub
       (hF.continuous.comp_continuousOn
        (continuousOn_id.prodMk ((hev_cont v).prodMk (hgr_cont v)))))
  have htaylor_cont : ContinuousOn taylorRem (closure Ω) := by
    have hfd_cont : ContinuousOn
        (fun x ↦ fderiv ℝ F (x, ev v x, gr v x) (0, ev h x, gr h x)) (closure Ω) :=
      Continuous.comp_continuousOn
        (isBoundedBilinearMap_apply.continuous)
        (((hF.continuous_fderiv (by decide)).comp_continuousOn
          (continuousOn_id.prodMk ((hev_cont v).prodMk (hgr_cont v)))).prodMk
          (continuousOn_const.prodMk ((hev_cont h).prodMk (hgr_cont h))))
    exact ((hF.continuous.comp_continuousOn
      (continuousOn_id.prodMk ((hev_cont u).prodMk (hgr_cont u)))).sub
     (hF.continuous.comp_continuousOn
      (continuousOn_id.prodMk ((hev_cont v).prodMk (hgr_cont v))))).sub hfd_cont
  have hlin_cont : ContinuousOn (fun x ↦
      -ε₀ * lp h x + partialSF F (x, ev v x, gr v x) * ev h x +
        ⟪gradPF F (x, ev v x, gr v x), gr h x⟫_ℝ) (closure Ω) := by
    have h1 : ContinuousOn (fun x ↦ fderiv ℝ F (x, ev v x, gr v x) (0, ev h x, gr h x))
        (closure Ω) :=
      Continuous.comp_continuousOn
        (isBoundedBilinearMap_apply.continuous)
        (((hF.continuous_fderiv (by decide)).comp_continuousOn
          (continuousOn_id.prodMk ((hev_cont v).prodMk (hgr_cont v)))).prodMk
          (continuousOn_const.prodMk ((hev_cont h).prodMk (hgr_cont h))))
    exact (ContinuousOn.add ((continuousOn_const (c := -ε₀)).mul (hlp_cont h)) h1).congr
      fun x _ ↦ by
        dsimp
        rw [← partialSF_mul_add_inner_gradPF_eq_fderiv]
        ring
  have hbreg_id :
      carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ u -
        carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ v -
        carlemanFunctionalFDeriv hd hΩ hx₀ hp (hF.of_le (by decide)) ε₀ lam β η v h =
      (∫ x in Ω, carlemanWeight lam β x₀ x * (dres x) ^ 2) +
      (2 * ∫ x in Ω, carlemanWeight lam β x₀ x * res v x * taylorRem x) +
      lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2)
        ∂(TauCeti.PDE.surfaceMeasure Ω)) +
      η * ‖h‖ ^ 2 := by
    rw [carlemanFunctional_def, carlemanFunctional_def, carlemanFunctionalFDeriv_apply]
    -- Volume integral combination
    have hvi1 : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x * (res u x) ^ 2) Ω volume :=
      ce_integrable_volume_of_continuousOn_closure hΩ (hW_cont.mul ((hres_cont u).pow 2))
    have hvi2 : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x * (res v x) ^ 2) Ω volume :=
      ce_integrable_volume_of_continuousOn_closure hΩ (hW_cont.mul ((hres_cont v).pow 2))
    have hvi3 : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x * res v x *
        (-ε₀ * lp h x + partialSF F (x, ev v x, gr v x) * ev h x +
          ⟪gradPF F (x, ev v x, gr v x), gr h x⟫_ℝ)) Ω volume :=
      ce_integrable_volume_of_continuousOn_closure hΩ
        ((hW_cont.mul (hres_cont v)).mul hlin_cont)
    have hvi_rhs1 : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x * (dres x) ^ 2) Ω volume :=
      ce_integrable_volume_of_continuousOn_closure hΩ (hW_cont.mul (hdres_cont.pow 2))
    have hvi_rhs2 : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x * res v x * taylorRem x)
        Ω volume :=
      ce_integrable_volume_of_continuousOn_closure hΩ
        ((hW_cont.mul (hres_cont v)).mul htaylor_cont)
    have hvol_comb :
        (∫ x in Ω, carlemanWeight lam β x₀ x * (res u x) ^ 2) -
        (∫ x in Ω, carlemanWeight lam β x₀ x * (res v x) ^ 2) -
        2 * (∫ x in Ω, carlemanWeight lam β x₀ x * res v x *
          (-ε₀ * lp h x + partialSF F (x, ev v x, gr v x) * ev h x +
            ⟪gradPF F (x, ev v x, gr v x), gr h x⟫_ℝ)) =
        (∫ x in Ω, carlemanWeight lam β x₀ x * (dres x) ^ 2) +
        2 * (∫ x in Ω, carlemanWeight lam β x₀ x * res v x * taylorRem x) := by
      have hvi12 : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x * (res u x) ^ 2 -
          carlemanWeight lam β x₀ x * (res v x) ^ 2) Ω volume := hvi1.sub hvi2
      have hvi3_2 : IntegrableOn (fun x ↦ 2 * (carlemanWeight lam β x₀ x * res v x *
          (-ε₀ * lp h x + partialSF F (x, ev v x, gr v x) * ev h x +
            ⟪gradPF F (x, ev v x, gr v x), gr h x⟫_ℝ))) Ω volume := hvi3.const_mul 2
      have hvi_rhs2_2 : IntegrableOn
          (fun x ↦ 2 * (carlemanWeight lam β x₀ x * res v x * taylorRem x)) Ω volume :=
        hvi_rhs2.const_mul 2
      rw [← integral_sub hvi1 hvi2, ← integral_const_mul, ← integral_sub hvi12 hvi3_2,
        ← integral_const_mul, ← integral_add hvi_rhs1 hvi_rhs2_2]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
      have hx := subset_closure hxΩ
      have hru_eq : res u x = res v x + dres x := by
        dsimp only [res, dres]
        rw [hlp_sub x hx]
        ring
      have hdres_eq : dres x - (-ε₀ * lp h x + partialSF F (x, ev v x, gr v x) * ev h x +
          ⟪gradPF F (x, ev v x, gr v x), gr h x⟫_ℝ) = taylorRem x := by
        dsimp only [dres, taylorRem]
        rw [← partialSF_mul_add_inner_gradPF_eq_fderiv]
        ring
      rw [hru_eq]
      calc carlemanWeight lam β x₀ x * (res v x + dres x) ^ 2 -
            carlemanWeight lam β x₀ x * res v x ^ 2 -
            2 * (carlemanWeight lam β x₀ x * res v x *
              (-ε₀ * lp h x + partialSF F (x, ev v x, gr v x) * ev h x +
                ⟪gradPF F (x, ev v x, gr v x), gr h x⟫_ℝ))
          = carlemanWeight lam β x₀ x * dres x ^ 2 +
              2 * (carlemanWeight lam β x₀ x * res v x *
                (dres x - (-ε₀ * lp h x + partialSF F (x, ev v x, gr v x) * ev h x +
                  ⟪gradPF F (x, ev v x, gr v x), gr h x⟫_ℝ))) := by ring
        _ = carlemanWeight lam β x₀ x * dres x ^ 2 +
              2 * (carlemanWeight lam β x₀ x * res v x * taylorRem x) := by
            rw [hdres_eq]
    -- Boundary integral combination
    have hbi1 : Integrable (fun x ↦ carlemanWeight lam β x₀ x * (|ev u x| ^ 2 + ‖gr u x‖ ^ 2))
        (TauCeti.PDE.surfaceMeasure Ω) :=
      integrable_surface_of_continuousOn_closure_of_one_le hd hΩ
        (hW_cont.mul (((hev_cont u).abs.pow 2).add ((hgr_cont u).norm.pow 2)))
    have hbi2 : Integrable (fun x ↦ carlemanWeight lam β x₀ x * (|ev v x| ^ 2 + ‖gr v x‖ ^ 2))
        (TauCeti.PDE.surfaceMeasure Ω) :=
      integrable_surface_of_continuousOn_closure_of_one_le hd hΩ
        (hW_cont.mul (((hev_cont v).abs.pow 2).add ((hgr_cont v).norm.pow 2)))
    have hbi3 : Integrable (fun x ↦ carlemanWeight lam β x₀ x *
        (ev v x * ev h x + ⟪gr v x, gr h x⟫_ℝ)) (TauCeti.PDE.surfaceMeasure Ω) :=
      integrable_surface_of_continuousOn_closure_of_one_le hd hΩ
        (hW_cont.mul (((hev_cont v).mul (hev_cont h)).add ((hgr_cont v).inner (hgr_cont h))))
    have hbdry_comb :
        lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * (|ev u x| ^ 2 + ‖gr u x‖ ^ 2)
          ∂(TauCeti.PDE.surfaceMeasure Ω)) -
        lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * (|ev v x| ^ 2 + ‖gr v x‖ ^ 2)
          ∂(TauCeti.PDE.surfaceMeasure Ω)) -
        2 * lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * (ev v x * ev h x + ⟪gr v x, gr h x⟫_ℝ)
          ∂(TauCeti.PDE.surfaceMeasure Ω)) =
        lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2)
          ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
      have hfactor :
          lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * (|ev u x| ^ 2 + ‖gr u x‖ ^ 2)
            ∂(TauCeti.PDE.surfaceMeasure Ω)) -
          lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * (|ev v x| ^ 2 + ‖gr v x‖ ^ 2)
            ∂(TauCeti.PDE.surfaceMeasure Ω)) -
          2 * lam ^ 4 * (∫ x, carlemanWeight lam β x₀ x * (ev v x * ev h x + ⟪gr v x, gr h x⟫_ℝ)
            ∂(TauCeti.PDE.surfaceMeasure Ω)) =
          lam ^ 4 * ((∫ x, carlemanWeight lam β x₀ x * (|ev u x| ^ 2 + ‖gr u x‖ ^ 2)
            ∂(TauCeti.PDE.surfaceMeasure Ω)) -
          (∫ x, carlemanWeight lam β x₀ x * (|ev v x| ^ 2 + ‖gr v x‖ ^ 2)
            ∂(TauCeti.PDE.surfaceMeasure Ω)) -
          2 * (∫ x, carlemanWeight lam β x₀ x * (ev v x * ev h x + ⟪gr v x, gr h x⟫_ℝ)
            ∂(TauCeti.PDE.surfaceMeasure Ω))) := by ring
      have hbi12 : Integrable (fun x ↦
          carlemanWeight lam β x₀ x * (|ev u x| ^ 2 + ‖gr u x‖ ^ 2) -
          carlemanWeight lam β x₀ x * (|ev v x| ^ 2 + ‖gr v x‖ ^ 2))
          (TauCeti.PDE.surfaceMeasure Ω) := hbi1.sub hbi2
      have hbi3_2 : Integrable (fun x ↦
          2 * (carlemanWeight lam β x₀ x * (ev v x * ev h x + ⟪gr v x, gr h x⟫_ℝ)))
          (TauCeti.PDE.surfaceMeasure Ω) := hbi3.const_mul 2
      rw [hfactor, ← integral_sub hbi1 hbi2, ← integral_const_mul, ← integral_sub hbi12 hbi3_2]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxF
      have hx := frontier_subset_closure hxF
      have hgr_norm : ‖gr u x‖ ^ 2 - ‖gr v x‖ ^ 2 - 2 * ⟪gr v x, gr h x⟫_ℝ = ‖gr h x‖ ^ 2 := by
        rw [hgr_sub x hx, norm_sub_sq_real, inner_sub_right,
          real_inner_comm (gr v x) (gr u x), real_inner_self_eq_norm_sq]
        ring
      have hev_sq : |ev u x| ^ 2 - |ev v x| ^ 2 - 2 * (ev v x * ev h x) = |ev h x| ^ 2 := by
        rw [sq_abs, sq_abs, sq_abs, hev_sub x hx]
        ring
      calc carlemanWeight lam β x₀ x * (|ev u x| ^ 2 + ‖gr u x‖ ^ 2) -
            carlemanWeight lam β x₀ x * (|ev v x| ^ 2 + ‖gr v x‖ ^ 2) -
            2 * (carlemanWeight lam β x₀ x * (ev v x * ev h x + ⟪gr v x, gr h x⟫_ℝ))
          = carlemanWeight lam β x₀ x *
              ((|ev u x| ^ 2 - |ev v x| ^ 2 - 2 * (ev v x * ev h x)) +
                (‖gr u x‖ ^ 2 - ‖gr v x‖ ^ 2 - 2 * ⟪gr v x, gr h x⟫_ℝ)) := by ring
        _ = carlemanWeight lam β x₀ x * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2) := by
            rw [hev_sq, hgr_norm]
    -- Hilbert-space norm identity
    have hnorm_comb : η * ‖u‖ ^ 2 - η * ‖v‖ ^ 2 - 2 * η * ⟪v, h⟫_ℝ = η * ‖h‖ ^ 2 := by
      have h1 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := by
        rw [sobolevHk_inner_eq_toInner]
        exact @norm_sub_sq_real (SobolevHk Ωo p) _ _ u v
      have h2 : ⟪v, u - v⟫_ℝ = ⟪u, v⟫_ℝ - ‖v‖ ^ 2 := by
        rw [sobolevHk_inner_eq_toInner v (u - v), sobolevHk_inner_eq_toInner u v,
          @inner_sub_right ℝ (SobolevHk Ωo p) _ _ _ v u v,
          @real_inner_comm (SobolevHk Ωo p) _ _ v u,
          @real_inner_self_eq_norm_sq (SobolevHk Ωo p) _ _ v]
      dsimp only [h]
      rw [h1, h2]
      ring
    -- Assemble all three components.
    dsimp only [ev, gr, lp, res] at hvol_comb hbdry_comb ⊢
    linarith [hvol_comb, hbdry_comb, hnorm_comb]
  -- Pointwise bounds on K_box for u, v ∈ closedBall 0 M.
  have hz_mem : ∀ {w : SobolevHk Ωo p}, ‖w‖ ≤ M →
      ∀ x (hx : x ∈ closure Ω), (x, ev w x, gr w x) ∈ K_box := by
    intro w hw x hx
    refine ⟨hx, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      dsimp only [ev]
      rw [SobolevHk.evalOnClosure_eq_of_mem_closure _ _ w hx]
      exact ((T_val w).norm_coe_le_norm ⟨x, hx⟩).trans
        ((ContinuousLinearMap.le_opNorm T_val w).trans
          (mul_le_mul_of_nonneg_left hw (norm_nonneg T_val)))
    · rw [mem_closedBall, dist_zero_right]
      dsimp only [gr]
      rw [SobolevHk.gradOnClosure_eq_of_mem_closure _ _ _ w hx]
      exact ((T_grad w).norm_coe_le_norm ⟨x, hx⟩).trans
        ((ContinuousLinearMap.le_opNorm T_grad w).trans
          (mul_le_mul_of_nonneg_left hw (norm_nonneg T_grad)))
  have hres_v_le : ∀ x ∈ closure Ω, |res v x| ≤ M_res := by
    intro x hx
    have hlp_le : |lp v x| ≤ ‖T_lap‖ * M := by
      dsimp only [lp]
      rw [SobolevHk.laplacianOnClosure_eq_of_mem_closure _ _ _ v hx]
      exact ((T_lap v).norm_coe_le_norm ⟨x, hx⟩).trans
        ((ContinuousLinearMap.le_opNorm T_lap v).trans
          (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg T_lap)))
    have hFv_le : |F (x, ev v x, gr v x)| ≤ M_F :=
      (Real.norm_eq_abs _ ▸ hM_F0 _ (hz_mem hv_norm x hx)).trans (le_max_left _ _)
    dsimp only [res]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_pos hε₀]
    have := mul_le_mul_of_nonneg_left hlp_le hε₀.le
    dsimp only [M_res]
    linarith
  have hF_pt_bounds : ∀ x ∈ closure Ω,
      |F (x, ev u x, gr u x) - F (x, ev v x, gr v x)| ^ 2 ≤
        2 * M_DF ^ 2 * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2) ∧
      |taylorRem x| ≤ 2 * M_D2F * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2) := by
    intro x hx
    let S_x : Set (EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d)) :=
      {x} ×ˢ (Metric.closedBall (0 : ℝ) R_val ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_grad)
    have hSx_conv : Convex ℝ S_x :=
      (convex_singleton x).prod ((convex_closedBall _ _).prod (convex_closedBall _ _))
    have hSx_sub : S_x ⊆ K_box := by
      rintro ⟨y, s, q⟩ ⟨hy, hs, hq⟩
      rw [mem_singleton_iff] at hy
      exact ⟨hy ▸ hx, hs, hq⟩
    have hzu : (x, ev u x, gr u x) ∈ S_x :=
      ⟨mem_singleton x, (hz_mem hu_norm x hx).2⟩
    have hzv : (x, ev v x, gr v x) ∈ S_x :=
      ⟨mem_singleton x, (hz_mem hv_norm x hx).2⟩
    obtain ⟨ht1, ht2⟩ := c2_taylor_bounds_on_segment (M₁ := M_DF) hF hSx_conv
      (by positivity : 0 ≤ M_D2F)
      (fun z hz ↦ (hM_DF0 z (hSx_sub hz)).trans (le_max_left _ _))
      (fun z hz ↦ (hM_D2F0 z (hSx_sub hz)).trans (le_max_left _ _))
      hzv hzu
    let dz : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) := (0, ev h x, gr h x)
    have hdz_eq : (x, ev u x, gr u x) - (x, ev v x, gr v x) = dz := by
      ext <;> simp [dz, hev_sub x hx, hgr_sub x hx]
    have hdz_norm : ‖dz‖ ≤ |ev h x| + ‖gr h x‖ := by
      dsimp only [dz]
      rw [Prod.norm_def, Prod.norm_def, norm_zero, Real.norm_eq_abs,
        max_eq_right (le_max_of_le_left (abs_nonneg _))]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _))
    have hdz_sq : ‖dz‖ ^ 2 ≤ 2 * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2) := by
      have h1 : ‖dz‖ ^ 2 ≤ (|ev h x| + ‖gr h x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdz_norm 2
      nlinarith [sq_nonneg (|ev h x| - ‖gr h x‖)]
    rw [hdz_eq] at ht1 ht2
    refine ⟨?_, ?_⟩
    · calc |F (x, ev u x, gr u x) - F (x, ev v x, gr v x)| ^ 2
          ≤ (M_DF * ‖dz‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) ht1 2
        _ = M_DF ^ 2 * ‖dz‖ ^ 2 := by ring
        _ ≤ M_DF ^ 2 * (2 * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hdz_sq (sq_nonneg _)
        _ = 2 * M_DF ^ 2 * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2) := by ring
    · dsimp only [taylorRem]
      calc |F (x, ev u x, gr u x) - F (x, ev v x, gr v x) -
              fderiv ℝ F (x, ev v x, gr v x) dz|
          ≤ M_D2F * ‖dz‖ ^ 2 := ht2
        _ ≤ M_D2F * (2 * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hdz_sq (by positivity)
        _ = 2 * M_D2F * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2) := by ring
  -- Integral lower bounds (4.8) and (4.10).
  let E_vol : ℝ := ∫ x in Ω, carlemanWeight lam β x₀ x * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2)
  let E_bdry : ℝ := ∫ x, carlemanWeight lam β x₀ x * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2)
    ∂(TauCeti.PDE.surfaceMeasure Ω)
  have hI1_lower :
      c_half * (∫ x in Ω, carlemanWeight lam β x₀ x * |lp h x| ^ 2) -
        2 * M_DF ^ 2 * E_vol ≤
      ∫ x in Ω, carlemanWeight lam β x₀ x * (dres x) ^ 2 := by
    have hi_lhs1 : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x * |lp h x| ^ 2) Ω volume :=
      ce_integrable_volume_of_continuousOn_closure hΩ
        (hW_cont.mul ((hlp_cont h).abs.pow 2))
    have hi_lhs2 : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x *
        (|ev h x| ^ 2 + ‖gr h x‖ ^ 2)) Ω volume :=
      ce_integrable_volume_of_continuousOn_closure hΩ
        (hW_cont.mul (((hev_cont h).abs.pow 2).add ((hgr_cont h).norm.pow 2)))
    have hi_rhs : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x * (dres x) ^ 2) Ω volume :=
      ce_integrable_volume_of_continuousOn_closure hΩ (hW_cont.mul (hdres_cont.pow 2))
    have hpt : ∀ x ∈ closure Ω,
        c_half * (carlemanWeight lam β x₀ x * |lp h x| ^ 2) -
          2 * M_DF ^ 2 * (carlemanWeight lam β x₀ x * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2)) ≤
        carlemanWeight lam β x₀ x * (dres x) ^ 2 := by
      intro x hx
      have hW_nn : 0 ≤ carlemanWeight lam β x₀ x := (carlemanWeight_pos lam β x₀ x).le
      have hsq_ineq : c_half * |lp h x| ^ 2 -
          |F (x, ev u x, gr u x) - F (x, ev v x, gr v x)| ^ 2 ≤ (dres x) ^ 2 := by
        dsimp only [dres, c_half]
        rw [sq_abs, sq_abs]
        nlinarith [sq_nonneg (ε₀ * lp h x - 2 * (F (x, ev u x, gr u x) - F (x, ev v x, gr v x)))]
      have hF1 := (hF_pt_bounds x hx).1
      calc c_half * (carlemanWeight lam β x₀ x * |lp h x| ^ 2) -
            2 * M_DF ^ 2 * (carlemanWeight lam β x₀ x * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2))
          = carlemanWeight lam β x₀ x *
              (c_half * |lp h x| ^ 2 - 2 * M_DF ^ 2 * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2)) := by ring
        _ ≤ carlemanWeight lam β x₀ x *
              (c_half * |lp h x| ^ 2 -
                |F (x, ev u x, gr u x) - F (x, ev v x, gr v x)| ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hW_nn
        _ ≤ carlemanWeight lam β x₀ x * (dres x) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_ineq hW_nn
    have hi_lhs1c : IntegrableOn (fun x ↦ c_half * (carlemanWeight lam β x₀ x * |lp h x| ^ 2))
        Ω volume := hi_lhs1.const_mul c_half
    have hi_lhs2c : IntegrableOn (fun x ↦ 2 * M_DF ^ 2 *
        (carlemanWeight lam β x₀ x * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2))) Ω volume :=
      hi_lhs2.const_mul (2 * M_DF ^ 2)
    have hi_lhs : IntegrableOn (fun x ↦
        c_half * (carlemanWeight lam β x₀ x * |lp h x| ^ 2) -
        2 * M_DF ^ 2 * (carlemanWeight lam β x₀ x * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2)))
        Ω volume := hi_lhs1c.sub hi_lhs2c
    have hint := integral_mono_ae hi_lhs hi_rhs
      (by filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
          exact hpt x (subset_closure hxΩ))
    rw [integral_sub hi_lhs1c hi_lhs2c, integral_const_mul, integral_const_mul] at hint
    exact hint
  have hI23_lower :
      -C_23 * E_vol ≤
      2 * ∫ x in Ω, carlemanWeight lam β x₀ x * res v x * taylorRem x := by
    have hi_lhs : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x *
        (|ev h x| ^ 2 + ‖gr h x‖ ^ 2)) Ω volume :=
      ce_integrable_volume_of_continuousOn_closure hΩ
        (hW_cont.mul (((hev_cont h).abs.pow 2).add ((hgr_cont h).norm.pow 2)))
    have hi_rhs : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x * res v x * taylorRem x)
        Ω volume :=
      ce_integrable_volume_of_continuousOn_closure hΩ
        ((hW_cont.mul (hres_cont v)).mul htaylor_cont)
    have hpt : ∀ x ∈ closure Ω,
        -C_23 * (carlemanWeight lam β x₀ x * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2)) ≤
        2 * (carlemanWeight lam β x₀ x * res v x * taylorRem x) := by
      intro x hx
      have hW_nn : 0 ≤ carlemanWeight lam β x₀ x := (carlemanWeight_pos lam β x₀ x).le
      have habs_prod : |res v x * taylorRem x| ≤
          M_res * (2 * M_D2F * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2)) := by
        rw [abs_mul]
        exact mul_le_mul (hres_v_le x hx) (hF_pt_bounds x hx).2 (abs_nonneg _) (by positivity)
      have hneg := neg_abs_le (res v x * taylorRem x)
      have h2 := mul_le_mul_of_nonneg_left (by linarith :
        -C_23 * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2) ≤ 2 * (res v x * taylorRem x)) hW_nn
      calc -C_23 * (carlemanWeight lam β x₀ x * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2))
          = carlemanWeight lam β x₀ x * (-C_23 * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2)) := by ring
        _ ≤ carlemanWeight lam β x₀ x * (2 * (res v x * taylorRem x)) := h2
        _ = 2 * (carlemanWeight lam β x₀ x * res v x * taylorRem x) := by ring
    have hint := integral_mono_ae
      (hi_lhs.const_mul (-C_23)) (hi_rhs.const_mul 2)
      (by filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
          exact hpt x (subset_closure hxΩ))
    rw [integral_const_mul, integral_const_mul] at hint
    exact hint
  -- Apply Sobolev H^p(Ω) integral Carleman estimate (4.12) to h = u - v.
  have hCar_h := hCar hlam_ge_lam₁ hp h
  have hcar_vol_ge :
      lam * E_vol ≤
      ∫ x in Ω, carlemanWeight lam β x₀ x *
        (lam ^ 3 * |ev h x| ^ 2 + lam * ‖gr h x‖ ^ 2) := by
    have hi1 : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x *
        (|ev h x| ^ 2 + ‖gr h x‖ ^ 2)) Ω volume :=
      ce_integrable_volume_of_continuousOn_closure hΩ
        (hW_cont.mul (((hev_cont h).abs.pow 2).add ((hgr_cont h).norm.pow 2)))
    have hi2 : IntegrableOn (fun x ↦ carlemanWeight lam β x₀ x *
        (lam ^ 3 * |ev h x| ^ 2 + lam * ‖gr h x‖ ^ 2)) Ω volume :=
      ce_integrable_volume_of_continuousOn_closure hΩ
        (hW_cont.mul ((continuousOn_const.mul ((hev_cont h).abs.pow 2)).add
          (continuousOn_const.mul ((hgr_cont h).norm.pow 2))))
    rw [← integral_const_mul]
    refine integral_mono_ae (hi1.const_mul lam) hi2 ?_
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
    have hW_nn : 0 ≤ carlemanWeight lam β x₀ x := (carlemanWeight_pos lam β x₀ x).le
    have hlam_le3 : lam ≤ lam ^ 3 := by
      have : 1 ≤ lam ^ 2 := one_le_pow₀ hlam_ge1
      nlinarith
    calc lam * (carlemanWeight lam β x₀ x * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2))
        = carlemanWeight lam β x₀ x * (lam * |ev h x| ^ 2 + lam * ‖gr h x‖ ^ 2) := by ring
      _ ≤ carlemanWeight lam β x₀ x * (lam ^ 3 * |ev h x| ^ 2 + lam * ‖gr h x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right hlam_le3 (sq_nonneg _)) le_rfl) hW_nn
  have hcar_bdry_le :
      (∫ x, carlemanWeight lam β x₀ x *
        (lam ^ 3 * |ev h x| ^ 2 + lam * ‖gr h x‖ ^ 2)
        ∂(TauCeti.PDE.surfaceMeasure Ω)) ≤
      lam ^ 3 * E_bdry := by
    have hi1 : Integrable (fun x ↦ carlemanWeight lam β x₀ x *
        (lam ^ 3 * |ev h x| ^ 2 + lam * ‖gr h x‖ ^ 2)) (TauCeti.PDE.surfaceMeasure Ω) :=
      integrable_surface_of_continuousOn_closure_of_one_le hd hΩ
        (hW_cont.mul ((continuousOn_const.mul ((hev_cont h).abs.pow 2)).add
          (continuousOn_const.mul ((hgr_cont h).norm.pow 2))))
    have hi2 : Integrable (fun x ↦ carlemanWeight lam β x₀ x *
        (|ev h x| ^ 2 + ‖gr h x‖ ^ 2)) (TauCeti.PDE.surfaceMeasure Ω) :=
      integrable_surface_of_continuousOn_closure_of_one_le hd hΩ
        (hW_cont.mul (((hev_cont h).abs.pow 2).add ((hgr_cont h).norm.pow 2)))
    rw [← integral_const_mul]
    refine integral_mono_ae hi1 (hi2.const_mul (lam ^ 3)) ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x _
    have hW_nn : 0 ≤ carlemanWeight lam β x₀ x := (carlemanWeight_pos lam β x₀ x).le
    have hlam_le3 : lam ≤ lam ^ 3 := by
      have : 1 ≤ lam ^ 2 := one_le_pow₀ hlam_ge1
      nlinarith
    calc carlemanWeight lam β x₀ x * (lam ^ 3 * |ev h x| ^ 2 + lam * ‖gr h x‖ ^ 2)
        ≤ carlemanWeight lam β x₀ x * (lam ^ 3 * |ev h x| ^ 2 + lam ^ 3 * ‖gr h x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right hlam_le3 (sq_nonneg _))) hW_nn
      _ = lam ^ 3 * (carlemanWeight lam β x₀ x * (|ev h x| ^ 2 + ‖gr h x‖ ^ 2)) := by ring
  -- Parameter absorption for λ ≥ λ₀.
  have hE_vol_nn : 0 ≤ E_vol :=
    integral_nonneg fun x ↦ mul_nonneg (carlemanWeight_pos lam β x₀ x).le (by positivity)
  have hE_bdry_nn : 0 ≤ E_bdry :=
    integral_nonneg fun x ↦ mul_nonneg (carlemanWeight_pos lam β x₀ x).le (by positivity)
  have hvol_coeff : (1 / 2 : ℝ) ≤ c_half * C_vol * lam - C_absorb := by
    have h1 : (C_absorb + 1) / (c_half * C_vol) + 1 ≤ lam :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlam))
    have hcc_pos : 0 < c_half * C_vol := by positivity
    have hcc_ne : c_half * C_vol ≠ 0 := hcc_pos.ne'
    have h2 : C_absorb + 1 ≤ (c_half * C_vol) * lam := by
      calc C_absorb + 1 = (c_half * C_vol) * ((C_absorb + 1) / (c_half * C_vol)) :=
            (mul_div_cancel₀ (C_absorb + 1) hcc_ne).symm
        _ ≤ (c_half * C_vol) * lam := mul_le_mul_of_nonneg_left (by linarith) hcc_pos.le
    linarith
  have hbdry_coeff : (1 / 2 : ℝ) * lam ^ 4 ≤ lam ^ 4 - c_half * C_bdry * lam ^ 3 := by
    have h1 : 2 * c_half * C_bdry + 1 ≤ lam :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlam))
    have hmul : (2 * c_half * C_bdry) * lam ^ 3 ≤ lam * lam ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hpow : lam * lam ^ 3 = lam ^ 4 := by ring
    linarith
  have hcar_scaled :
      c_half * C_vol * lam * E_vol - c_half * C_bdry * lam ^ 3 * E_bdry ≤
      c_half * (∫ x in Ω, carlemanWeight lam β x₀ x * |lp h x| ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hCar_h (by positivity : 0 ≤ c_half)
    have h2 := mul_le_mul_of_nonneg_left hcar_vol_ge (by positivity : 0 ≤ c_half * C_vol)
    have h3 := mul_le_mul_of_nonneg_left hcar_bdry_le (by positivity : 0 ≤ c_half * C_bdry)
    linarith
  have hfinal_vol : (1 / 2 : ℝ) * E_vol ≤
      c_half * C_vol * lam * E_vol - 2 * M_DF ^ 2 * E_vol - C_23 * E_vol := by
    have h1 := mul_le_mul_of_nonneg_right hvol_coeff hE_vol_nn
    dsimp only [C_absorb] at h1
    linarith [show (c_half * C_vol * lam - (2 * M_DF ^ 2 + C_23)) * E_vol =
      c_half * C_vol * lam * E_vol - 2 * M_DF ^ 2 * E_vol - C_23 * E_vol by ring]
  have hfinal_bdry : (1 / 2 : ℝ) * lam ^ 4 * E_bdry ≤
      lam ^ 4 * E_bdry - c_half * C_bdry * lam ^ 3 * E_bdry := by
    have h1 := mul_le_mul_of_nonneg_right hbdry_coeff hE_bdry_nn
    linarith [show (lam ^ 4 - c_half * C_bdry * lam ^ 3) * E_bdry =
      lam ^ 4 * E_bdry - c_half * C_bdry * lam ^ 3 * E_bdry by ring,
      show (1 / 2 : ℝ) * lam ^ 4 * E_bdry = ((1 / 2 : ℝ) * lam ^ 4) * E_bdry by ring]
  rw [ge_iff_le]
  dsimp only [E_vol, E_bdry, ev, gr, lp, h] at hbreg_id hI1_lower hI23_lower
  dsimp only [E_vol, E_bdry, ev, gr, lp, h] at hcar_scaled hfinal_vol hfinal_bdry
  linarith

end StrongConvexity

/-! ### Theorem 4.1, Part 3: Existence and Uniqueness of Global Minimizer -/

section UniqueMinimizer

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Existence and uniqueness of a global minimizer: for every $\beta > 1$, $\lambda \ge
\lambda_0$ from `theorem_4_1_strong_convexity`, $\eta > 0$, $M \ge 0$, and $d \ge 1$, the
Carleman weighted mismatch functional `carlemanFunctional` admits a unique global minimizer
$v_{\min}^{\epsilon_0}$ in the closed ball $\overline{B(0, M)} \subset H^p(\Omega)$. -/
theorem theorem_4_1_unique_minimizer (hd : 1 ≤ d)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΩ_ne : Ω.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    {F : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 2 F) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {M : ℝ} (hM : 0 ≤ M) :
    ∀ {β : ℝ}, 1 < β →
      ∃ lam₀ > 0, ∀ {lam : ℝ}, lam₀ ≤ lam →
      ∀ {η : ℝ}, 0 < η →
      ∃! v_min ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) M,
        ∀ v ∈ Metric.closedBall (0 : Sobolev.SobolevHk ⟨Ω, hΩ.isOpen⟩ p) M,
          carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ v_min ≤
            carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ v := by
  intro β hβ
  let hΩ_lip := isBoundedLipschitzDomain_of_isSmoothBoundedDomain hd hΩ
  obtain ⟨lam₀, hlam₀, C, hC, hconv⟩ :=
    theorem_4_1_strong_convexity hd hΩ hΩ_ne hx₀ hp hF hε₀ hM hβ
  refine ⟨lam₀, hlam₀, fun {lam} hlam {η} hη ↦ ?_⟩
  let Ωo : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Ω, hΩ.isOpen⟩
  let B := Metric.closedBall (0 : SobolevHk Ωo p) M
  let J : SobolevHk Ωo p → ℝ := carlemanFunctional hd hΩ hp F ε₀ lam β η x₀
  -- Step 1: Existence of a minimizer via weak-to-uniform C^2(closure Ω) subsequence extraction.
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self hM⟩
  have hB_bdd : BddBelow (J '' B) :=
    ⟨0, by rintro _ ⟨w, _, rfl⟩; exact carlemanFunctional_nonneg hd hΩ hp F ε₀ lam β hη.le x₀ w⟩
  obtain ⟨u, _, hu_tendsto, hu_mem⟩ :=
    exists_seq_tendsto_sInf (hB_ne.image J) hB_bdd
  choose u_seq hu_seq_B hu_seq_eq using hu_mem
  obtain ⟨v_star, hv_star_B, φ, hφ, _, hnorm_liminf, hval_lim, hgrad_lim, _, hlap_lim⟩ :=
    SobolevHk.exists_subseq_weak_and_c2_jet_tendsto_on_closedBall
      (Ω := Ωo) (hp_two_le hp) (hp_d_lt_two_sub_two hp) hΩ_lip hu_seq_B
  -- Volume and surface integrals converge along `u_seq ∘ φ`.
  have hW_cont : ContinuousOn (carlemanWeight lam β x₀) (closure Ω) := fun x hx ↦
    have hne : x ≠ x₀ := fun h0 ↦ hx₀ (h0 ▸ hx)
    (contDiffAt_carlemanWeight lam β hne).continuousAt.continuousWithinAt
  obtain ⟨MW_raw, hMW_raw⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hW_cont
  let MW := max MW_raw 1
  let volTerm : SobolevHk Ωo p → ℝ := fun w ↦
    ∫ x in Ω, carlemanWeight lam β x₀ x *
      (-ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
          hΩ_lip w x +
        F (x,
          SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip w x,
          SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip w x)) ^ 2
  let bdryTerm : SobolevHk Ωo p → ℝ := fun w ↦
    lam ^ 4 * ∫ x, carlemanWeight lam β x₀ x *
      (|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip w x| ^ 2 +
        ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
          hΩ_lip w x‖ ^ 2) ∂(TauCeti.PDE.surfaceMeasure Ω)
  have hval_pt_lim : ∀ x ∈ closure Ω, Tendsto (fun n ↦ SobolevHk.evalOnClosure
      (hp_d_lt_two hp) hΩ_lip (u_seq (φ n)) x) atTop
      (𝓝 (SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_star x)) := fun x hx ↦ by
    have hev := (continuous_apply (⟨x, hx⟩ : closure (Ωo : Set (EuclideanSpace ℝ (Fin d))))).comp
      (BoundedContinuousFunction.continuous_coe
        (α := closure (Ωo : Set (EuclideanSpace ℝ (Fin d)))) (β := ℝ))
    have heq_n : (fun n ↦ SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (u_seq (φ n)) x) =
        fun n ↦ SobolevHk.valBCFCLM (hp_d_lt_two hp) hΩ_lip (u_seq (φ n)) ⟨x, hx⟩ :=
      funext fun n ↦ SobolevHk.evalOnClosure_eq_of_mem_closure _ hΩ_lip (u_seq (φ n)) hx
    rw [heq_n, SobolevHk.evalOnClosure_eq_of_mem_closure _ hΩ_lip v_star hx]
    exact (hev.tendsto _).comp hval_lim
  have hgrad_pt_lim : ∀ x ∈ closure Ω, Tendsto (fun n ↦ SobolevHk.gradOnClosure
      (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip (u_seq (φ n)) x) atTop
      (𝓝 (SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
        hΩ_lip v_star x)) := fun x hx ↦ by
    have hev := (continuous_apply (⟨x, hx⟩ : closure (Ωo : Set (EuclideanSpace ℝ (Fin d))))).comp
      (BoundedContinuousFunction.continuous_coe
        (α := closure (Ωo : Set (EuclideanSpace ℝ (Fin d)))) (β := EuclideanSpace ℝ (Fin d)))
    have heq_n : (fun n ↦ SobolevHk.gradOnClosure
        (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip (u_seq (φ n)) x) =
        fun n ↦ SobolevHk.gradBCFCLM (hp_one_le hp) (hp_d_lt_two_sub_one hp) hΩ_lip
          (u_seq (φ n)) ⟨x, hx⟩ :=
      funext fun n ↦ SobolevHk.gradOnClosure_eq_of_mem_closure _ _ hΩ_lip (u_seq (φ n)) hx
    rw [heq_n, SobolevHk.gradOnClosure_eq_of_mem_closure _ _ hΩ_lip v_star hx]
    exact (hev.tendsto _).comp hgrad_lim
  have hvol_tendsto : Tendsto (fun n ↦ volTerm (u_seq (φ n))) atTop (𝓝 (volTerm v_star)) := by
    let g_n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
      carlemanWeight lam β x₀ x *
        (-ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
            hΩ_lip (u_seq (φ n)) x +
          F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (u_seq (φ n)) x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip (u_seq (φ n)) x)) ^ 2
    let g_lim : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      carlemanWeight lam β x₀ x *
        (-ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp) (hp_d_lt_two_sub_two hp)
            hΩ_lip v_star x +
          F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_star x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip v_star x)) ^ 2
    have hpt_lim : ∀ x ∈ closure Ω, Tendsto (fun n ↦ g_n n x) atTop (𝓝 (g_lim x)) := by
      intro x hx
      have hv1 := hval_pt_lim x hx
      have hg1 := hgrad_pt_lim x hx
      have hev := (continuous_apply (⟨x, hx⟩ : closure (Ωo : Set (EuclideanSpace ℝ (Fin d))))).comp
        (BoundedContinuousFunction.continuous_coe
          (α := closure (Ωo : Set (EuclideanSpace ℝ (Fin d)))) (β := ℝ))
      have hl1 : Tendsto (fun n ↦ SobolevHk.laplacianOnClosure (hp_two_le hp)
          (hp_d_lt_two_sub_two hp) hΩ_lip (u_seq (φ n)) x) atTop
          (𝓝 (SobolevHk.laplacianOnClosure (hp_two_le hp)
            (hp_d_lt_two_sub_two hp) hΩ_lip v_star x)) := by
        have heq_n : (fun n ↦ SobolevHk.laplacianOnClosure (hp_two_le hp)
            (hp_d_lt_two_sub_two hp) hΩ_lip (u_seq (φ n)) x) =
            fun n ↦ SobolevHk.laplacianBCFCLM (hp_two_le hp) (hp_d_lt_two_sub_two hp) hΩ_lip
              (u_seq (φ n)) ⟨x, hx⟩ :=
          funext fun n ↦
            SobolevHk.laplacianOnClosure_eq_of_mem_closure _ _ hΩ_lip (u_seq (φ n)) hx
        rw [heq_n, SobolevHk.laplacianOnClosure_eq_of_mem_closure _ _ hΩ_lip v_star hx]
        exact (hev.tendsto _).comp hlap_lim
      have hF_lim := (hF.continuous.tendsto (x,
        SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip v_star x,
        SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
          hΩ_lip v_star x)).comp (tendsto_const_nhds.prodMk_nhds (hv1.prodMk_nhds hg1))
      exact tendsto_const_nhds.mul (((tendsto_const_nhds.mul hl1).add hF_lim).pow 2)
    -- Dominated convergence on bounded Ω using compact box bound on F.
    let T_val := SobolevHk.valBCFCLM (Ω := Ωo) (hp_d_lt_two hp) hΩ_lip
    let T_grad := SobolevHk.gradBCFCLM (Ω := Ωo) (hp_one_le hp)
      (hp_d_lt_two_sub_one hp) hΩ_lip
    let T_lap := SobolevHk.laplacianBCFCLM (Ω := Ωo) (hp_two_le hp)
      (hp_d_lt_two_sub_two hp) hΩ_lip
    let K_box := closure Ω ×ˢ (Metric.closedBall (0 : ℝ) (‖T_val‖ * M) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖T_grad‖ * M))
    have hK_cpt : IsCompact K_box :=
      hΩ.isBounded.isCompact_closure.prod
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    obtain ⟨M_F0, hM_F0⟩ := hK_cpt.exists_bound_of_continuousOn hF.continuous.continuousOn
    let M_res := ε₀ * (‖T_lap‖ * M) + max M_F0 1
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ MW * M_res ^ 2)
      (fun n ↦ ?_) (integrableOn_const (hs := hΩ.isBounded.measure_lt_top.ne))
      (fun n ↦ ?_) ?_
    · have hcont : ContinuousOn (g_n n) (closure Ω) :=
        hW_cont.mul (((continuousOn_const (c := -ε₀).mul
          (SobolevHk.continuousOn_laplacianOnClosure _ _ _ _)).add
          (hF.continuous.comp_continuousOn (continuousOn_id.prodMk
            ((SobolevHk.continuousOn_evalOnClosure _ _ _).prodMk
              (SobolevHk.continuousOn_gradOnClosure _ _ _ _))))).pow 2)
      exact (hcont.aestronglyMeasurable isClosed_closure.measurableSet).mono_measure
        (Measure.restrict_mono subset_closure le_rfl)
    · filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
      have hx := subset_closure hxΩ
      have hn_norm : ‖u_seq (φ n)‖ ≤ M := mem_closedBall_zero_iff.mp (hu_seq_B (φ n))
      have hW_le : carlemanWeight lam β x₀ x ≤ MW :=
        (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMW_raw x hx).trans (le_max_left MW_raw 1))
      have hlp_le : |SobolevHk.laplacianOnClosure (hp_two_le hp)
          (hp_d_lt_two_sub_two hp) hΩ_lip (u_seq (φ n)) x| ≤ ‖T_lap‖ * M := by
        rw [SobolevHk.laplacianOnClosure_eq_of_mem_closure _ _ _ _ hx]
        exact ((T_lap _).norm_coe_le_norm ⟨x, hx⟩).trans
          ((ContinuousLinearMap.le_opNorm T_lap _).trans
            (mul_le_mul_of_nonneg_left hn_norm (norm_nonneg T_lap)))
      have hz_mem : (x,
          SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (u_seq (φ n)) x,
          SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip (u_seq (φ n)) x) ∈ K_box := by
        refine ⟨hx, ?_, ?_⟩
        · rw [mem_closedBall, dist_zero_right,
            SobolevHk.evalOnClosure_eq_of_mem_closure _ _ _ hx]
          exact ((T_val _).norm_coe_le_norm ⟨x, hx⟩).trans
            ((ContinuousLinearMap.le_opNorm T_val _).trans
              (mul_le_mul_of_nonneg_left hn_norm (norm_nonneg T_val)))
        · rw [mem_closedBall, dist_zero_right,
            SobolevHk.gradOnClosure_eq_of_mem_closure _ _ _ _ hx]
          exact ((T_grad _).norm_coe_le_norm ⟨x, hx⟩).trans
            ((ContinuousLinearMap.le_opNorm T_grad _).trans
              (mul_le_mul_of_nonneg_left hn_norm (norm_nonneg T_grad)))
      have hF_le : |F (x,
          SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (u_seq (φ n)) x,
          SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
            hΩ_lip (u_seq (φ n)) x)| ≤ max M_F0 1 :=
        (Real.norm_eq_abs _ ▸ hM_F0 _ hz_mem).trans (le_max_left _ _)
      have hres_le : |-ε₀ * SobolevHk.laplacianOnClosure (hp_two_le hp)
          (hp_d_lt_two_sub_two hp) hΩ_lip (u_seq (φ n)) x +
          F (x,
            SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (u_seq (φ n)) x,
            SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip (u_seq (φ n)) x)| ≤ M_res := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_neg, abs_of_pos hε₀]
        have := mul_le_mul_of_nonneg_left hlp_le hε₀.le
        dsimp only [M_res]
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (carlemanWeight_pos lam β x₀ x), abs_sq]
      refine mul_le_mul hW_le ?_ (sq_nonneg _) (by positivity)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hres_le 2
    · filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
      exact hpt_lim x (subset_closure hxΩ)
  have hbdry_tendsto : Tendsto (fun n ↦ bdryTerm (u_seq (φ n))) atTop (𝓝 (bdryTerm v_star)) := by
    have : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
      isFiniteMeasure_surfaceMeasure_of_one_le hd hΩ
    let T_val := SobolevHk.valBCFCLM (Ω := Ωo) (hp_d_lt_two hp) hΩ_lip
    let T_grad := SobolevHk.gradBCFCLM (Ω := Ωo) (hp_one_le hp)
      (hp_d_lt_two_sub_one hp) hΩ_lip
    let M_b := MW * ((‖T_val‖ * M) ^ 2 + (‖T_grad‖ * M) ^ 2)
    refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence (fun _ ↦ M_b)
      (fun n ↦ ?_) (integrable_const _) (fun n ↦ ?_) ?_)
    · have hcont : ContinuousOn (fun x ↦ carlemanWeight lam β x₀ x *
          (|SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (u_seq (φ n)) x| ^ 2 +
            ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
              hΩ_lip (u_seq (φ n)) x‖ ^ 2)) (closure Ω) :=
        hW_cont.mul (((SobolevHk.continuousOn_evalOnClosure _ _ _).abs.pow 2).add
          ((SobolevHk.continuousOn_gradOnClosure _ _ _ _).norm.pow 2))
      have hae_cl : ∀ᵐ x ∂(TauCeti.PDE.surfaceMeasure Ω), x ∈ closure Ω := by
        filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
        exact frontier_subset_closure hx
      have hrest : (TauCeti.PDE.surfaceMeasure Ω).restrict (closure Ω) =
          TauCeti.PDE.surfaceMeasure Ω :=
        Measure.restrict_eq_self_of_ae_mem hae_cl
      rw [← hrest]
      exact hcont.aestronglyMeasurable isClosed_closure.measurableSet
    · filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxF
      have hx := frontier_subset_closure hxF
      have hn_norm : ‖u_seq (φ n)‖ ≤ M := mem_closedBall_zero_iff.mp (hu_seq_B (φ n))
      have hW_le : carlemanWeight lam β x₀ x ≤ MW :=
        (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMW_raw x hx).trans (le_max_left MW_raw 1))
      have hv_le : |SobolevHk.evalOnClosure (hp_d_lt_two hp) hΩ_lip (u_seq (φ n)) x| ≤
          ‖T_val‖ * M := by
        rw [SobolevHk.evalOnClosure_eq_of_mem_closure _ _ _ hx]
        exact ((T_val _).norm_coe_le_norm ⟨x, hx⟩).trans
          ((ContinuousLinearMap.le_opNorm T_val _).trans
            (mul_le_mul_of_nonneg_left hn_norm (norm_nonneg T_val)))
      have hg_le : ‖SobolevHk.gradOnClosure (hp_one_le hp) (hp_d_lt_two_sub_one hp)
          hΩ_lip (u_seq (φ n)) x‖ ≤ ‖T_grad‖ * M := by
        rw [SobolevHk.gradOnClosure_eq_of_mem_closure _ _ _ _ hx]
        exact ((T_grad _).norm_coe_le_norm ⟨x, hx⟩).trans
          ((ContinuousLinearMap.le_opNorm T_grad _).trans
            (mul_le_mul_of_nonneg_left hn_norm (norm_nonneg T_grad)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (carlemanWeight_pos lam β x₀ x),
        abs_of_nonneg (by positivity)]
      exact mul_le_mul hW_le (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hv_le 2)
        (pow_le_pow_left₀ (norm_nonneg _) hg_le 2)) (by positivity) (by positivity)
    · filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxF
      have hx := frontier_subset_closure hxF
      exact tendsto_const_nhds.mul
        (((hval_pt_lim x hx).abs.pow 2).add ((hgrad_pt_lim x hx).norm.pow 2))
  -- Weak lower semicontinuity of `η * ‖·‖ ^ 2` gives `J v_star ≤ sInf (J '' B)`.
  have hv_star_min : ∀ v ∈ B, J v_star ≤ J v := by
    intro v hv
    have hinf_le : sInf (J '' B) ≤ J v := csInf_le hB_bdd ⟨v, hv, rfl⟩
    have hsub_tendsto : Tendsto (fun n ↦ J (u_seq (φ n))) atTop (𝓝 (sInf (J '' B))) := by
      have h1 : (fun n ↦ J (u_seq (φ n))) = fun n ↦ u (φ n) := funext fun n ↦ hu_seq_eq (φ n)
      rw [h1]
      exact hu_tendsto.comp hφ.tendsto_atTop
    have hvb_lim : Tendsto (fun n ↦ volTerm (u_seq (φ n)) + bdryTerm (u_seq (φ n))) atTop
        (𝓝 (volTerm v_star + bdryTerm v_star)) := hvol_tendsto.add hbdry_tendsto
    have hJ_split : ∀ w, J w = (volTerm w + bdryTerm w) + η * ‖w‖ ^ 2 := fun w ↦ by
      dsimp only [J, volTerm, bdryTerm]
      rw [carlemanFunctional_def]
    have hnorm_sq_le : ‖v_star‖ ^ 2 ≤ (Filter.liminf (fun n ↦ ‖u_seq (φ n)‖) atTop) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_liminf 2
    -- For every ε > 0, eventually J (u_seq (φ n)) ≥ J v_star - ε.
    suffices h_eps : ∀ ε > 0, J v_star - ε ≤ sInf (J '' B) by
      by_contra hlt
      push Not at hlt
      have := h_eps ((J v_star - sInf (J '' B)) / 2) (by linarith)
      linarith
    intro ε hε
    have hev_vb : ∀ᶠ n in atTop,
        (volTerm v_star + bdryTerm v_star) - ε / 4 ≤
          volTerm (u_seq (φ n)) + bdryTerm (u_seq (φ n)) := by
      filter_upwards [hvb_lim.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))]
        with n hn
      rw [Real.dist_eq, abs_sub_lt_iff] at hn
      linarith
    have hev_J : ∀ᶠ n in atTop, J (u_seq (φ n)) ≤ sInf (J '' B) + ε / 4 := by
      filter_upwards [hsub_tendsto.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))]
        with n hn
      rw [Real.dist_eq, abs_sub_lt_iff] at hn
      linarith
    set δn : ℝ := min (1 : ℝ) (ε / (8 * η * (M + 1)))
    have hδn_pos : 0 < δn := lt_min zero_lt_one (by positivity)
    have hδn_le1 : δn ≤ 1 := min_le_left _ _
    have hδn_le : δn ≤ ε / (8 * η * (M + 1)) := min_le_right _ _
    have hliminf_ge : ∀ᶠ n in atTop, ‖v_star‖ - δn ≤ ‖u_seq (φ n)‖ := by
      by_cases hvs0 : ‖v_star‖ = 0
      · filter_upwards with n
        have := norm_nonneg (u_seq (φ n))
        linarith
      · have hlt_v : ‖v_star‖ - δn < Filter.liminf (fun n ↦ ‖u_seq (φ n)‖) atTop := by
          linarith
        have hbdd : Filter.IsBoundedUnder (fun x1 x2 ↦ x1 ≥ x2) atTop
            (fun n ↦ ‖u_seq (φ n)‖) :=
          ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun _ ↦ norm_nonneg _)⟩
        exact (eventually_lt_of_lt_liminf hlt_v hbdd).mono fun _ hn ↦ hn.le
    obtain ⟨n, hn1, hn2, hn3⟩ := (hev_vb.and (hev_J.and hliminf_ge)).exists
    have hn_le_M : ‖u_seq (φ n)‖ ≤ M := mem_closedBall_zero_iff.mp (hu_seq_B (φ n))
    have hsq_diff : η * ‖v_star‖ ^ 2 - η * ‖u_seq (φ n)‖ ^ 2 ≤ ε / 4 := by
      have h1 : ‖v_star‖ ≤ ‖u_seq (φ n)‖ + δn := by linarith
      have h2 : ‖v_star‖ ^ 2 ≤ (‖u_seq (φ n)‖ + δn) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (2 * ‖u_seq (φ n)‖ + δn) * δn ≤ 2 * (M + 1) * δn :=
        mul_le_mul_of_nonneg_right (by linarith) hδn_pos.le
      have h4 : η * (2 * (M + 1) * δn) ≤ ε / 4 := by
        calc η * (2 * (M + 1) * δn)
            ≤ η * (2 * (M + 1) * (ε / (8 * η * (M + 1)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hδn_le (by positivity)) hη.le
          _ = ε / 4 := by
              field_simp [(by positivity : η ≠ 0), (by positivity : M + 1 ≠ 0)]
              ring
      nlinarith
    rw [hJ_split (u_seq (φ n))] at hn2
    rw [hJ_split v_star]
    linarith
  -- Step 2: Uniqueness via first-order variational inequality on convex B and strong convexity.
  have hfderiv_nonneg : ∀ {a b : SobolevHk Ωo p}, a ∈ B → b ∈ B →
      (∀ z ∈ B, J b ≤ J z) →
      0 ≤ carlemanFunctionalFDeriv hd hΩ hx₀ hp (hF.of_le (by decide))
        ε₀ lam β η b (a - b) := by
    intro a b ha hb hb_min
    let Df :=
      carlemanFunctionalFDeriv hd hΩ hx₀ hp (hF.of_le (by decide)) ε₀ lam β η b
    have hfd : HasFDerivAt J Df (b + (0 : ℝ) • (a - b)) := by
      simpa [J, Df] using
        theorem_4_1_frechet_deriv hd hΩ hx₀ hp (hF.of_le (by decide)) ε₀ lam β η b
    have hline : HasDerivAt (fun t : ℝ ↦ J (b + t • (a - b))) (Df (a - b)) 0 := by
      have hpath : HasDerivAt (fun t : ℝ ↦ b + t • (a - b)) (a - b) 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (a - b)).const_add b).congr_deriv
          (one_smul ℝ (a - b))
      exact hfd.comp_hasDerivAt 0 hpath
    have hquot : Tendsto (fun t : ℝ ↦ t⁻¹ * (J (b + t • (a - b)) - J b)) (𝓝[>] 0)
        (𝓝 (Df (a - b))) := by
      simpa [smul_eq_mul, zero_add] using hline.tendsto_slope_zero_right
    refine ge_of_tendsto hquot ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hmem : b + t • (a - b) ∈ B := by
      have hcomb : b + t • (a - b) = (1 - t) • b + t • a := by module
      rw [hcomb]
      exact (convex_closedBall (0 : SobolevHk Ωo p) M) hb ha
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hb_min _ hmem))
  refine ⟨v_star, ⟨hv_star_B, hv_star_min⟩, fun w ⟨hw_B, hw_min⟩ ↦ ?_⟩
  have h12 := hconv hlam hη w hw_B v_star hv_star_B
  have h21 := hconv hlam hη v_star hv_star_B w hw_B
  have hd12 := hfderiv_nonneg hw_B hv_star_B hv_star_min
  have hd21 := hfderiv_nonneg hv_star_B hw_B hw_min
  have hdrop : ∀ {x₁ x₂ x₃ y : ℝ}, 0 ≤ x₁ → 0 ≤ x₂ → y ≥ x₁ + x₂ + x₃ → x₃ ≤ y :=
    fun hx₁ hx₂ hy ↦ by linarith
  have hsc1 : η * ‖w - v_star‖ ^ 2 ≤
      carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ w -
        carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ v_star -
        carlemanFunctionalFDeriv hd hΩ hx₀ hp (hF.of_le (by decide))
          ε₀ lam β η v_star (w - v_star) :=
    hdrop (mul_nonneg hC.le (integral_nonneg fun x ↦
      mul_nonneg (carlemanWeight_pos lam β x₀ x).le (by positivity)))
      (mul_nonneg (by positivity) (integral_nonneg fun x ↦
        mul_nonneg (carlemanWeight_pos lam β x₀ x).le (by positivity))) h12
  have hsc2 : η * ‖v_star - w‖ ^ 2 ≤
      carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ v_star -
        carlemanFunctional hd hΩ hp F ε₀ lam β η x₀ w -
        carlemanFunctionalFDeriv hd hΩ hx₀ hp (hF.of_le (by decide))
          ε₀ lam β η w (v_star - w) :=
    hdrop (mul_nonneg hC.le (integral_nonneg fun x ↦
      mul_nonneg (carlemanWeight_pos lam β x₀ x).le (by positivity)))
      (mul_nonneg (by positivity) (integral_nonneg fun x ↦
        mul_nonneg (carlemanWeight_pos lam β x₀ x).le (by positivity))) h21
  have hnorm_sq_zero : η * ‖w - v_star‖ ^ 2 ≤ 0 := by
    rw [norm_sub_rev] at hsc2
    linarith
  by_contra hne
  have hpos : 0 < η * ‖w - v_star‖ ^ 2 :=
    mul_pos hη (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  linarith

end UniqueMinimizer

end Papers.arxiv_2206_09824
