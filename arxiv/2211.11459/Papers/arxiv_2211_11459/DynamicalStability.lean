module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Ivan, "Dynamics analysis of the
   fractional-order Lagrange system", arXiv:2211.11459, https://arxiv.org/abs/2211.11459.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11459.ExistenceUniqueness
public import Papers.arxiv_2211_11459.StabilityControl

import PaperLib.Analysis.FractionalCalculus.AlikhanovInequality
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Genuine Dynamical Caputo Stability, Instability, and Shifted-Feedback Stabilization

Formalizes the genuine nonlinear Caputo dynamical stability and instability analysis for the
fractional-order Lagrange system from Sections 2 and 3 of Mihai Ivan, *Dynamics analysis of the
fractional-order Lagrange system*, `arXiv:2211.11459` (2022), under standard Lean axioms:
quadratic Lyapunov stabilization (`isCaputoLocallyAsymptoticallyStable_of_quadratic_dissipative`),
Proposition 2.4 genuine dynamical instability of all uncontrolled equilibria, Proposition 2.3
literal equivalence on `(2.1)`, Proposition 3.1 nonlinear stabilization/instability of $e_0$,
formal refutations of Propositions 3.2(i), 3.3(i), and Example 3.1 on literal `(3.3)`, and
repaired shifted-feedback dynamical stabilization along $E_1, E_2, E_3$.
-/

public section

namespace Papers.arxiv_2211_11459

open Filter MeasureTheory Metric Set Topology

/-! ### Section 1: General Quadratic Lyapunov Stabilization Lemma -/

private lemma abs_coord_le_norm (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  have hsq : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs, norm_sq_euclidean3]
    fin_cases i
    · change (x 0) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    · change (x 1) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    · change (x 2) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  nlinarith [abs_nonneg (x i), norm_nonneg x]

private lemma mittagLefflerOne_neg_mul_rpow_le_one {q μ t : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hμ : 0 ≤ μ) (ht : 0 ≤ t) :
    Real.mittagLefflerOne q (-μ * t ^ q) ≤ 1 := by
  rw [Real.mittagLefflerOne_def, show -μ * t ^ q = -(μ * t ^ q) by ring]
  simpa [Real.Gamma_one] using Real.mittagLeffler_neg_le_inv_Gamma hq0 hq1.le hq1.le
    (mul_nonneg hμ (Real.rpow_nonneg ht q))

private lemma tendsto_mittagLefflerOne_neg_mul_rpow {q μ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hμ : 0 < μ) :
    Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne q (-μ * t ^ q)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add hq0 (by linarith : q < 2) 1
  have hdiv : Tendsto (fun t : ℝ ↦ C / (1 + μ * t ^ q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_left atTop 1
      (Filter.Tendsto.const_mul_atTop hμ (tendsto_rpow_atTop hq0)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdiv
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, Real.mittagLefflerOne_def, show -μ * t ^ q = -(μ * t ^ q) by ring]
  exact hC (μ * t ^ q) (mul_nonneg hμ.le (Real.rpow_nonneg ht q))

private lemma volterra_norm_sub_sq_le_mittagLeffler_of_ball
    {q r μ T : ℝ} {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {xe x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hq0 : 0 < q) (hq1 : q < 1) (hf_lip : LocallyLipschitzOn univ f)
    (hμ : 0 < μ) (hT : 0 < T)
    (hdiss : ∀ z : EuclideanSpace ℝ (Fin 3),
      ‖z - xe‖ ≤ r → 2 * @inner ℝ _ _ (z - xe) (f z) ≤ -μ * ‖z - xe‖ ^ 2)
    (hx : ODE.IsVolterraCaputoSolutionOn q 0 (Icc 0 T) univ f x₀ x)
    (hball : ∀ t ∈ Icc (0 : ℝ) T, ‖x t - xe‖ ≤ r) :
    ‖x T - xe‖ ^ 2 ≤ ‖x₀ - xe‖ ^ 2 * Real.mittagLefflerOne q (-μ * T ^ q) := by
  have hx_ac := hx.absolutelyContinuousOnInterval hq0 hq1 hT.le hf_lip
  have hx_cap := hx.isCaputoSolutionOn_Icc hq0 hq1 hT.le hf_lip
  let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ x s - xe
  have hy_ac : AbsolutelyContinuousOnInterval y 0 T :=
    hx_ac.comp_of_contDiffAt fun _ _ ↦ (contDiff_id.sub contDiff_const).contDiffAt
  have hderiv_eq : deriv y = deriv x := funext fun _ ↦ deriv_sub_const xe
  have hcap_sq : ∀ τ ∈ Ioo (0 : ℝ) T,
      caputoDeriv q 0 (fun s ↦ ‖y s‖ ^ 2) τ ≤ 0 - μ * ‖y τ‖ ^ 2 := by
    intro τ hτ
    have hint : RiemannLiouvilleIntegrable (1 - q) 0 (fun s ↦ ‖deriv y s‖) τ := by
      simpa only [hderiv_eq] using
        hx.riemannLiouvilleIntegrable_norm_deriv hq0 hq1 hT hf_lip ⟨hτ.1, hτ.2.le⟩
    have h1 := MeasureTheory.caputoDeriv_norm_sq_le hq0 hq1 hy_ac ⟨hτ.1, hτ.2.le⟩ hint
    have hcap_y : caputoDeriv q 0 y τ = f (x τ) := by
      rw [show caputoDeriv q 0 y τ = caputoDeriv q 0 x τ by simp only [caputoDeriv_def, hderiv_eq]]
      exact hx_cap.caputoDeriv_eq τ (Ioo_subset_Icc_self hτ) hτ.1
    rw [hcap_y] at h1
    have h2 := hdiss (x τ) (hball τ (Ioo_subset_Icc_self hτ))
    dsimp only [y] at h1 ⊢; linarith
  have hgron := MeasureTheory.le_mittagLefflerOne_of_forall_caputoDeriv_le hq0 hq1 hμ
    (MeasureTheory.absolutelyContinuousOnInterval_norm_sq hy_ac) hcap_sq (right_mem_Icc.mpr hT.le)
  have hy0 : y 0 = x₀ - xe := by simp [y, hx.init]
  simpa only [y, hy0, sub_zero, zero_div, zero_mul, add_zero] using hgron

private lemma volterra_norm_sub_le_and_mittagLeffler_bound
    {q r μ S : ℝ} {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {xe x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hq0 : 0 < q) (hq1 : q < 1) (hf_lip : LocallyLipschitzOn univ f)
    (hμ : 0 < μ) (_hS : 0 ≤ S) (hx₀ : ‖x₀ - xe‖ < r)
    (hdiss : ∀ z : EuclideanSpace ℝ (Fin 3),
      ‖z - xe‖ ≤ r → 2 * @inner ℝ _ _ (z - xe) (f z) ≤ -μ * ‖z - xe‖ ^ 2)
    (hx : ODE.IsVolterraCaputoSolutionOn q 0 (Icc 0 S) univ f x₀ x) :
    (∀ t ∈ Icc (0 : ℝ) S, ‖x t - xe‖ ≤ ‖x₀ - xe‖) ∧
    (∀ t ∈ Icc (0 : ℝ) S,
      ‖x t - xe‖ ^ 2 ≤ ‖x₀ - xe‖ ^ 2 * Real.mittagLefflerOne q (-μ * t ^ q)) := by
  have hnorm_cont : ContinuousOn (fun s ↦ ‖x s - xe‖) (Icc 0 S) :=
    (hx.continuousOn.sub continuousOn_const).norm
  have hstrict : ∀ t ∈ Icc (0 : ℝ) S, ‖x t - xe‖ < r := by
    by_contra hnot; push Not at hnot; obtain ⟨t₁, ht₁, hr₁⟩ := hnot
    let E : Set ℝ := {t ∈ Icc (0 : ℝ) S | r ≤ ‖x t - xe‖}
    have hE_ne : E.Nonempty := ⟨t₁, ht₁, hr₁⟩
    have hE_bdd : BddBelow E := ⟨0, fun t ht ↦ ht.1.1⟩
    let tstar : ℝ := sInf E
    have htstar_mem : tstar ∈ E :=
      (hnorm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem hE_ne hE_bdd
    have htstar_ne : tstar ≠ 0 := fun h0 ↦ by
      have hle := htstar_mem.2; rw [h0, hx.init] at hle; linarith
    have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 (Ne.symm htstar_ne)
    have hball_tstar : ∀ t ∈ Icc (0 : ℝ) tstar, ‖x t - xe‖ ≤ r := by
      intro t ht
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · by_contra hgt; push Not at hgt
        exact not_lt_of_ge (csInf_le hE_bdd ⟨⟨ht.1, hlt.le.trans htstar_mem.1.2⟩, hgt.le⟩) hlt
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
          (hnorm_cont.continuousWithinAt htstar_mem.1) ε hε
        let s₀ : ℝ := max 0 (tstar - δ / 2)
        have hs₀_lt : s₀ < tstar := max_lt htstar_pos (by linarith)
        have hs₀_mem : s₀ ∈ Icc (0 : ℝ) S := ⟨le_max_left _ _, hs₀_lt.le.trans htstar_mem.1.2⟩
        have hs₀_dist : dist s₀ tstar < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₀_lt), neg_sub]
          have hle : tstar - δ / 2 ≤ s₀ := le_max_right _ _; linarith
        have hs₀_lt_r : ‖x s₀ - xe‖ < r := by
          by_contra hge; push Not at hge
          exact not_lt_of_ge (csInf_le hE_bdd ⟨hs₀_mem, hge⟩) hs₀_lt
        have hdist_norm :
            ‖x tstar - xe‖ - ‖x s₀ - xe‖ ≤ dist (‖x s₀ - xe‖) (‖x tstar - xe‖) := by
          rw [dist_comm, Real.dist_eq]; exact le_abs_self _
        have hbound := (hδ hs₀_mem hs₀_dist).le; linarith
    have hsq_le := volterra_norm_sub_sq_le_mittagLeffler_of_ball hq0 hq1 hf_lip hμ
      htstar_pos hdiss (hx.mono (Icc_subset_Icc_right htstar_mem.1.2)) hball_tstar
    have hml_le := mittagLefflerOne_neg_mul_rpow_le_one hq0 hq1 hμ.le htstar_mem.1.1
    have hsq_lt : ‖x₀ - xe‖ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hx₀ (norm_nonneg _) (by decide)
    have hr_sq_le : r ^ 2 ≤ ‖x tstar - xe‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith [norm_nonneg (x₀ - xe)]) htstar_mem.2 2
    nlinarith [sq_nonneg ‖x₀ - xe‖]
  have hsq_all : ∀ t ∈ Icc (0 : ℝ) S,
      ‖x t - xe‖ ^ 2 ≤ ‖x₀ - xe‖ ^ 2 * Real.mittagLefflerOne q (-μ * t ^ q) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hx.init, Real.zero_rpow hq0.ne', Real.mittagLefflerOne_zero]
    · exact volterra_norm_sub_sq_le_mittagLeffler_of_ball hq0 hq1 hf_lip hμ ht_pos hdiss
        (hx.mono (Icc_subset_Icc_right ht.2)) (fun s hs ↦ (hstrict s ⟨hs.1, hs.2.trans ht.2⟩).le)
  refine ⟨fun t ht ↦ ?_, hsq_all⟩
  have h1 := hsq_all t ht; have h2 := mittagLefflerOne_neg_mul_rpow_le_one hq0 hq1 hμ.le ht.1
  nlinarith [norm_nonneg (x t - xe), norm_nonneg (x₀ - xe), sq_nonneg ‖x₀ - xe‖]

private lemma isVolterraCaputoSolutionOn_of_isCaputoLocalSol
    {q T : ℝ} {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hq0 : 0 < q) (hq1 : q < 1) (hy : ODE.IsCaputoLocalSol q f T y) :
    ODE.IsVolterraCaputoSolutionOn q 0 (Icc 0 T) univ f (y 0) y where
  continuousOn := hy.continuousOn
  init := rfl
  mapsTo := mapsTo_univ _ _
  volterra_eq _ ht _ := hy.eq_add_riemannLiouvilleIntegral hq0 hq1 ht

private lemma isCaputoLocalSol_of_isVolterraCaputoSolutionOn
    {q T : ℝ} {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 ≤ T) (hf : LocallyLipschitzOn univ f)
    (hx : ODE.IsVolterraCaputoSolutionOn q 0 (Icc 0 T) univ f x₀ x) :
    ODE.IsCaputoLocalSol q f T x := by
  rcases hT.eq_or_lt with rfl | hTpos
  · exact ODE.isCaputoLocalSol_zero q f x
  · have hx_cap := hx.isCaputoSolutionOn_Icc hq0 hq1 hTpos.le hf
    have hcd := hx.contDiffOn_Ioo hq0 hq1 hTpos hf
    rw [ODE.isCaputoLocalSol_iff]
    refine ⟨hTpos.le, hx.continuousOn,
      fun t ht ↦ (hcd.differentiableOn one_ne_zero t ht).differentiableAt (isOpen_Ioo.mem_nhds ht),
      (AbsolutelyContinuousOnInterval.integrableOn_deriv_Ioc
        (hx_cap.ac_on T (right_mem_Icc.mpr hTpos.le) hTpos.le)).mono_set Ioo_subset_Ioc_self,
      fun t ht ↦ hx_cap.rlIntegrable_deriv t (Ioo_subset_Icc_self ht) ht.1,
      fun t ht ↦ hx_cap.caputoDeriv_eq t (Ioo_subset_Icc_self ht) ht.1⟩

private lemma isCaputoLocalSol_of_isCaputoSolutionOn_Ici
    {q T : ℝ} {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 ≤ T) (hf : LocallyLipschitzOn univ f)
    (hx : ODE.IsCaputoSolutionOn q 0 (Ici 0) univ f x₀ x) :
    ODE.IsCaputoLocalSol q f T x :=
  isCaputoLocalSol_of_isVolterraCaputoSolutionOn hq0 hq1 hT hf
    ((hx.mono Icc_subset_Ici_self).isVolterraCaputoSolutionOn hq0 hq1
      (left_mem_Icc.mpr hT) Icc_subset_Ici_self)

/-- **General Quadratic Lyapunov Stabilization Lemma**: if $q \in (0, 1)$,
$f : \mathbb{R}^3 \to \mathbb{R}^3$ is locally Lipschitz on $\mathbb{R}^3$ with equilibrium
$f(x_e) = 0$, and $f$ satisfies local quadratic dissipativity
$2 \langle x - x_e, f(x) \rangle \le -\mu \|x - x_e\|^2$ ($\mu > 0$) on a closed ball
$\|x - x_e\| \le r$ ($r > 0$), then $x_e$ is genuinely locally asymptotically stable
(`IsCaputoLocallyAsymptoticallyStable q f xe`) for $D_0^q x(t) = f(x(t))$. -/
theorem isCaputoLocallyAsymptoticallyStable_of_quadratic_dissipative
    {q r μ : ℝ} {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {xe : EuclideanSpace ℝ (Fin 3)}
    (hq0 : 0 < q) (hq1 : q < 1) (hf_lip : LocallyLipschitzOn univ f) (hxe : f xe = 0)
    (hr : 0 < r) (hμ : 0 < μ)
    (hdiss : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖x - xe‖ ≤ r → 2 * @inner ℝ _ _ (x - xe) (f x) ≤ -μ * ‖x - xe‖ ^ 2) :
    IsCaputoLocallyAsymptoticallyStable q f xe := by
  rw [isCaputoLocallyAsymptoticallyStable_iff, isCaputoLyapunovStable_iff]
  refine ⟨⟨hxe, fun ε hε ↦ ?_⟩, r, hr, fun y hy hy₀ ↦ ?_⟩
  · refine ⟨min ε r, lt_min hε hr, fun T hT y hy hy₀ t ht ↦ ?_⟩
    have hy₀_r : ‖y 0 - xe‖ < r := lt_of_lt_of_le hy₀ (min_le_right _ _)
    have hy₀_ε : ‖y 0 - xe‖ < ε := lt_of_lt_of_le hy₀ (min_le_left _ _)
    have hy_vol := isVolterraCaputoSolutionOn_of_isCaputoLocalSol hq0 hq1 hy
    have hle := (volterra_norm_sub_le_and_mittagLeffler_bound
      hq0 hq1 hf_lip hμ hT hy₀_r hdiss hy_vol).1 t ht
    exact lt_of_le_of_lt hle hy₀_ε
  · have hml_lim : Tendsto (fun t : ℝ ↦ ‖y 0 - xe‖ ^ 2 * Real.mittagLefflerOne q (-μ * t ^ q))
        atTop (𝓝 0) := by
      simpa using (tendsto_mittagLefflerOne_neg_mul_rpow hq0 hq1 hμ).const_mul (‖y 0 - xe‖ ^ 2)
    have hsq_lim : Tendsto (fun t : ℝ ↦ ‖y t - xe‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hml_lim
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hy_vol := isVolterraCaputoSolutionOn_of_isCaputoLocalSol hq0 hq1 (hy.restrict_Icc ht)
      exact (volterra_norm_sub_le_and_mittagLeffler_bound
        hq0 hq1 hf_lip hμ ht hy₀ hdiss hy_vol).2 t (right_mem_Icc.mpr ht)
    have hsqrt : Tendsto (fun t : ℝ ↦ ‖y t - xe‖) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hsqrt

/-! ### Section 2: Genuine Dynamical Instability of Uncontrolled Equilibria (Proposition 2.4) -/

private noncomputable def cyclicPermLinear :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := vec3 (v 1) (v 2) (v 0)
  map_add' _ _ := by apply euclidean3_ext <;> simp
  map_smul' _ _ := by apply euclidean3_ext <;> simp

private noncomputable def cyclicPermCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  cyclicPermLinear.toContinuousLinearMap

private lemma cyclicPermCLM_apply (v : EuclideanSpace ℝ (Fin 3)) :
    cyclicPermCLM v = vec3 (v 1) (v 2) (v 0) := rfl

private noncomputable def cyclicPermCLE :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { toLinearMap := cyclicPermLinear
      invFun := fun v ↦ vec3 (v 2) (v 0) (v 1)
      left_inv := fun v ↦ by apply euclidean3_ext <;> simp [cyclicPermLinear]
      right_inv := fun v ↦ by apply euclidean3_ext <;> simp [cyclicPermLinear] }
  continuous_toFun := cyclicPermCLM.continuous
  continuous_invFun := (cyclicPermCLM.comp cyclicPermCLM).continuous

private lemma lagrangeField_cyclicPermCLM (v : EuclideanSpace ℝ (Fin 3)) :
    lagrangeField (cyclicPermCLM v) = cyclicPermCLM (lagrangeField v) := by
  apply euclidean3_ext <;> simp [cyclicPermCLM_apply, mul_comm]

private lemma not_lyapunovStable_of_cyclicPerm {q : ℝ} {xe : EuclideanSpace ℝ (Fin 3)}
    (hnot : ¬ IsCaputoLyapunovStable q lagrangeField (cyclicPermCLM xe)) :
    ¬ IsCaputoLyapunovStable q lagrangeField xe := by
  intro hstab
  apply hnot
  have hconj := (ODE.isCaputoLyapunovStable_conj_iff cyclicPermCLE).mpr hstab
  have hfeq : (fun w ↦ cyclicPermCLE (lagrangeField (cyclicPermCLE.symm w))) = lagrangeField := by
    ext w i
    have h1 : cyclicPermCLE (lagrangeField (cyclicPermCLE.symm w)) =
        lagrangeField (cyclicPermCLE (cyclicPermCLE.symm w)) := by
      change cyclicPermCLM (lagrangeField (cyclicPermCLE.symm w)) =
        lagrangeField (cyclicPermCLM (cyclicPermCLE.symm w))
      exact (lagrangeField_cyclicPermCLM (cyclicPermCLE.symm w)).symm
    rw [h1, cyclicPermCLE.apply_symm_apply]
  rw [hfeq] at hconj
  exact hconj

private lemma exists_global_lagrange_of_lyapunov_bound
    {q δ : ℝ} {xe x₀ : EuclideanSpace ℝ (Fin 3)}
    (hq0 : 0 < q) (hq1 : q < 1) (hx₀ : ‖x₀ - xe‖ < δ)
    (hstab1 : ∀ T ≥ (0 : ℝ), ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsCaputoLocalSol q lagrangeField T y → ‖y 0 - xe‖ < δ →
      ∀ t ∈ Icc (0 : ℝ) T, ‖y t - xe‖ < 1) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsCaputoSolutionOn q 0 (Ici 0) univ lagrangeField x₀ x ∧
      ∀ T ≥ (0 : ℝ), ‖x T - xe‖ < 1 := by
  have hB : ∀ S : ℝ, 0 ≤ S → ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsVolterraCaputoSolutionOn q 0 (Icc 0 S) univ lagrangeField x₀ y →
      ∀ t ∈ Icc (0 : ℝ) S, ‖y t‖ ≤ ‖xe‖ + 1 := by
    intro S hS y hy t ht
    have hy_loc := isCaputoLocalSol_of_isVolterraCaputoSolutionOn hq0 hq1 hS
      locallyLipschitzOn_lagrangeField hy
    have hlt := hstab1 S hS y hy_loc (by rwa [hy.init]) t ht
    have htri : ‖y t‖ ≤ ‖xe‖ + ‖y t - xe‖ := by
      simpa [sub_add_cancel] using norm_add_le xe (y t - xe)
    linarith
  obtain ⟨x, hx, _⟩ := ODE.existsUnique_globalCaputoSolution_of_dissipative_bound
    hq0 hq1 locallyLipschitzOn_lagrangeField monotoneOn_const hB
  refine ⟨x, hx, fun T hT ↦ ?_⟩
  have hx_loc := isCaputoLocalSol_of_isCaputoSolutionOn_Ici hq0 hq1 hT
    locallyLipschitzOn_lagrangeField hx
  exact hstab1 T hT x hx_loc (by rwa [hx.init]) T (right_mem_Icc.mpr hT)

private noncomputable def axisReflectLinear (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := vec3 (v 0) (s * v 2) (s * v 1)
  map_add' _ _ := by apply euclidean3_ext <;> simp [mul_add]
  map_smul' _ _ := by apply euclidean3_ext <;> simp <;> ring

private noncomputable def axisReflectCLM (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (axisReflectLinear s).toContinuousLinearMap

private lemma axisReflectCLM_apply (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    axisReflectCLM s v = vec3 (v 0) (s * v 2) (s * v 1) := rfl

private lemma lagrangeField_axisReflectCLM {s : ℝ} (hs : s * s = 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    lagrangeField (axisReflectCLM s v) = axisReflectCLM s (lagrangeField v) := by
  apply euclidean3_ext
  · simp only [lagrangeField_zero, axisReflectCLM_apply, vec3_zero, vec3_one, vec3_two]
    calc (s * v 2) * (s * v 1) = (s * s) * (v 1 * v 2) := by ring
      _ = v 1 * v 2 := by rw [hs, one_mul]
  · simp only [lagrangeField_one, lagrangeField_two, axisReflectCLM_apply,
      vec3_zero, vec3_one, vec3_two]; ring
  · simp only [lagrangeField_one, lagrangeField_two, axisReflectCLM_apply,
      vec3_zero, vec3_one, vec3_two]; ring

private lemma riemannLiouvilleIntegral_nonneg_of_Ioo {q : ℝ} (t : ℝ) (g : ℝ → ℝ)
    (hq : 0 < q) (hg_nn : ∀ s ∈ Ioo (0 : ℝ) t, 0 ≤ g s) :
    0 ≤ riemannLiouvilleIntegral q 0 g t := by
  rw [riemannLiouvilleIntegral_def]
  refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
  exact smul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
    (Real.Gamma_pos_of_pos hq).le) (hg_nn s hs)

private lemma riemannLiouvilleIntegral_ge_const_mul {q c t : ℝ} {g : ℝ → ℝ}
    (hq : 0 < q) (ht : 0 ≤ t) (hg_cont : ContinuousOn g (Icc 0 t))
    (hg_ge : ∀ s ∈ Ioo (0 : ℝ) t, c ≤ g s) :
    c * (t ^ q / Real.Gamma (q + 1)) ≤ riemannLiouvilleIntegral q 0 g t := by
  have hint_c : RiemannLiouvilleIntegrable q 0 (fun _ : ℝ ↦ c) t :=
    (continuousOn_const (c := c)).riemannLiouvilleIntegrable hq
  have hint_g : RiemannLiouvilleIntegrable q 0 g t := hg_cont.riemannLiouvilleIntegrable hq
  have hsub := riemannLiouvilleIntegral_nonneg_of_Ioo t (g - fun _ : ℝ ↦ c) hq
    (fun s hs ↦ sub_nonneg.mpr (hg_ge s hs))
  rw [riemannLiouvilleIntegral_sub hint_g hint_c,
    MeasureTheory.riemannLiouvilleIntegral_const hq ht c, sub_zero, smul_eq_mul, mul_comm] at hsub
  linarith

private lemma eventual_rpow_mul_gt_one {q C : ℝ} (hq : 0 < q) (hC : 0 < C) :
    ∃ T₀ ≥ (0 : ℝ), 1 < T₀ ^ q * C := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hq).atTop_mul_const hC).eventually_gt_atTop 1)
  exact ⟨max T 0, le_max_right _ _, hT (max T 0) (le_max_left _ _)⟩

private lemma uncontrolled_eqPt0_not_lyapunovStable {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ IsCaputoLyapunovStable q lagrangeField eqPt0 := by
  intro hstab; rw [isCaputoLyapunovStable_iff] at hstab
  obtain ⟨δ, hδ, hstab1⟩ := hstab.2 1 zero_lt_one
  let η : ℝ := min (δ / 3) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  let x₀ : EuclideanSpace ℝ (Fin 3) := vec3 η η η
  have hx₀_dist : ‖x₀ - eqPt0‖ < δ := by
    have hsq : ‖x₀ - eqPt0‖ ^ 2 < δ ^ 2 := by
      rw [norm_sq_euclidean3]
      simp only [x₀, sub_eqPt0, vec3_zero, vec3_one, vec3_two]
      have hη_le : η ≤ δ / 3 := min_le_left _ _; nlinarith [sq_nonneg η, sq_nonneg δ]
    nlinarith [norm_nonneg (x₀ - eqPt0)]
  obtain ⟨x, hx, hbound⟩ :=
    exists_global_lagrange_of_lyapunov_bound hq.1 hq.2 hx₀_dist hstab1
  have hperm_sol : ODE.IsCaputoSolutionOn q 0 (Ici 0) univ lagrangeField x₀
      (cyclicPermCLM ∘ x) := by
    have hinit : cyclicPermCLM x₀ = x₀ := by apply euclidean3_ext <;> simp [x₀, cyclicPermCLM_apply]
    rw [← hinit]
    exact hx.comp_continuousLinearMap cyclicPermCLM (mapsTo_univ _ _)
      fun z _ ↦ (lagrangeField_cyclicPermCLM z).symm
  have heq_perm : EqOn (cyclicPermCLM ∘ x) x (Ici 0) :=
    hperm_sol.eqOn hq.1 hq.2 locallyLipschitzOn_lagrangeField hx (mem_Ici.mpr le_rfl) Subset.rfl
  have hcoord_eq : ∀ t ≥ (0 : ℝ), x t 1 = x t 0 ∧ x t 2 = x t 0 := fun t ht ↦ by
    have hpt := heq_perm ht; simp only [Function.comp_apply] at hpt
    have h0 : x t 1 = x t 0 := by
      simpa [cyclicPermCLM_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hpt
    have h1 : x t 2 = x t 1 := by
      simpa [cyclicPermCLM_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hpt
    exact ⟨h0, h1.trans h0⟩
  have hx_vol := hx.isVolterraCaputoSolutionOn hq.1 hq.2 (mem_Ici.mpr le_rfl) Subset.rfl
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  have hp0 : ∀ v : EuclideanSpace ℝ (Fin 3), p0 v = v 0 := fun _ ↦ rfl
  have hvol0 : ∀ t ≥ (0 : ℝ),
      x t 0 = η + riemannLiouvilleIntegral q 0 (fun s ↦ (x s 0) ^ 2) t := by
    intro t ht
    have hve := congrArg p0 (hx_vol.volterra_eq t ht ht)
    have hint : RiemannLiouvilleIntegrable q 0 (lagrangeField ∘ x) t :=
      (continuous_lagrangeField.comp_continuousOn
        (hx_vol.continuousOn.mono Icc_subset_Ici_self)).riemannLiouvilleIntegrable hq.1
    rw [map_add, ← ODE.riemannLiouvilleIntegral_comp_continuousLinearMap p0 hint] at hve
    have hcongr : riemannLiouvilleIntegral q 0 (p0 ∘ (lagrangeField ∘ x)) t =
        riemannLiouvilleIntegral q 0 (fun s ↦ (x s 0) ^ 2) t := by
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      simp only [Function.comp_apply, hp0, lagrangeField_zero]
      obtain ⟨h1, h2⟩ := hcoord_eq s hs.1.le; rw [h1, h2]; ring
    rw [hp0, hp0, hcongr] at hve; simpa [x₀] using hve
  have hx0_cont : ContinuousOn (fun s ↦ x s 0) (Ici 0) :=
    p0.continuous.comp_continuousOn hx_vol.continuousOn
  have hge_η : ∀ t ≥ (0 : ℝ), η ≤ x t 0 := fun t ht ↦ by
    rw [hvol0 t ht]
    have hnn := riemannLiouvilleIntegral_nonneg_of_Ioo t (fun s ↦ (x s 0) ^ 2) hq.1
      (fun _ _ ↦ sq_nonneg _)
    linarith
  have hG : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith [hq.1])
  obtain ⟨T₀, hT₀_nn, hbig⟩ := eventual_rpow_mul_gt_one hq.1 (div_pos (sq_pos_of_pos hη) hG)
  have hsq_cont : ContinuousOn (fun s ↦ (x s 0) ^ 2) (Icc 0 T₀) :=
    (hx0_cont.mono Icc_subset_Ici_self).pow 2
  have hlb := riemannLiouvilleIntegral_ge_const_mul hq.1 hT₀_nn hsq_cont fun s hs ↦
    pow_le_pow_left₀ hη.le (hge_η s hs.1.le) 2
  have hb := hbound T₀ hT₀_nn
  have hcoord_le : |x T₀ 0| ≤ ‖x T₀ - eqPt0‖ := by
    simpa [sub_eqPt0] using abs_coord_le_norm (x T₀ - eqPt0) 0
  have habs : x T₀ 0 ≤ |x T₀ 0| := le_abs_self _
  have hvolT := hvol0 T₀ hT₀_nn
  have hrew : η ^ 2 * (T₀ ^ q / Real.Gamma (q + 1)) = T₀ ^ q * (η ^ 2 / Real.Gamma (q + 1)) := by
    ring
  linarith

private lemma uncontrolled_eqPt1_not_lyapunovStable {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (m : ℝ) :
    ¬ IsCaputoLyapunovStable q lagrangeField (eqPt1 m) := by
  by_cases hm : m = 0
  · subst hm; simpa only [eqPt1_zero_eq] using uncontrolled_eqPt0_not_lyapunovStable hq
  · intro hstab; rw [isCaputoLyapunovStable_iff] at hstab
    let s : ℝ := if 0 < m then 1 else -1
    have hs_sq : s * s = 1 := by dsimp only [s]; split_ifs <;> norm_num
    have hsm : s * m = |m| := by
      dsimp only [s]; split_ifs with hpos
      · rw [one_mul, abs_of_pos hpos]
      · rw [neg_one_mul, abs_of_nonpos (not_lt.mp hpos)]
    have hm_abs : 0 < |m| := abs_pos.mpr hm
    obtain ⟨δ, hδ, hstab1⟩ := hstab.2 1 zero_lt_one
    let η : ℝ := min (δ / 3) (1 / 2)
    have hη : 0 < η := lt_min (by positivity) (by norm_num)
    let x₀ : EuclideanSpace ℝ (Fin 3) := vec3 m η (s * η)
    have hx₀_dist : ‖x₀ - eqPt1 m‖ < δ := by
      have hsq : ‖x₀ - eqPt1 m‖ ^ 2 < δ ^ 2 := by
        rw [norm_sq_euclidean3]
        simp only [x₀, eqPt1_def, vec3_sub, vec3_zero, vec3_one, vec3_two, sub_self, sub_zero]
        have hη_le : η ≤ δ / 3 := min_le_left _ _
        have hmul : (s * η) ^ 2 = (s * s) * η ^ 2 := by ring
        rw [hmul, hs_sq, one_mul]; nlinarith [sq_nonneg η, sq_nonneg δ]
      nlinarith [norm_nonneg (x₀ - eqPt1 m)]
    obtain ⟨x, hx, hbound⟩ :=
      exists_global_lagrange_of_lyapunov_bound hq.1 hq.2 hx₀_dist hstab1
    have hrefl_sol : ODE.IsCaputoSolutionOn q 0 (Ici 0) univ lagrangeField x₀
        (axisReflectCLM s ∘ x) := by
      have hinit : axisReflectCLM s x₀ = x₀ := by
        apply euclidean3_ext
        · simp [x₀, axisReflectCLM_apply]
        · simp only [x₀, axisReflectCLM_apply, vec3_zero, vec3_one, vec3_two]
          calc s * (s * η) = (s * s) * η := by ring
            _ = η := by rw [hs_sq, one_mul]
        · simp [x₀, axisReflectCLM_apply]
      rw [← hinit]
      exact hx.comp_continuousLinearMap (axisReflectCLM s) (mapsTo_univ _ _)
        fun z _ ↦ (lagrangeField_axisReflectCLM hs_sq z).symm
    have heq_refl : EqOn (axisReflectCLM s ∘ x) x (Ici 0) :=
      hrefl_sol.eqOn hq.1 hq.2 locallyLipschitzOn_lagrangeField hx (mem_Ici.mpr le_rfl) Subset.rfl
    have hcoord2 : ∀ t ≥ (0 : ℝ), x t 2 = s * x t 1 := fun t ht ↦ by
      have hpt := heq_refl ht; simp only [Function.comp_apply] at hpt
      simpa [axisReflectCLM_apply] using
        (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hpt).symm
    have hx_vol := hx.isVolterraCaputoSolutionOn hq.1 hq.2 (mem_Ici.mpr le_rfl) Subset.rfl
    let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
    let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
    have hp0 : ∀ v : EuclideanSpace ℝ (Fin 3), p0 v = v 0 := fun _ ↦ rfl
    have hp1 : ∀ v : EuclideanSpace ℝ (Fin 3), p1 v = v 1 := fun _ ↦ rfl
    have hhint : ∀ t ≥ (0 : ℝ), RiemannLiouvilleIntegrable q 0 (lagrangeField ∘ x) t :=
      fun _ _ ↦ (continuous_lagrangeField.comp_continuousOn
        (hx_vol.continuousOn.mono Icc_subset_Ici_self)).riemannLiouvilleIntegrable hq.1
    have hx0_cont : ContinuousOn (fun u ↦ x u 0) (Ici 0) :=
      p0.continuous.comp_continuousOn hx_vol.continuousOn
    have hx1_cont : ContinuousOn (fun u ↦ x u 1) (Ici 0) :=
      p1.continuous.comp_continuousOn hx_vol.continuousOn
    have hvol0 : ∀ t ≥ (0 : ℝ),
        s * x t 0 = |m| + riemannLiouvilleIntegral q 0 (fun u ↦ (x u 1) ^ 2) t := by
      intro t ht
      have hve := congrArg p0 (hx_vol.volterra_eq t ht ht)
      rw [map_add, ← ODE.riemannLiouvilleIntegral_comp_continuousLinearMap p0 (hhint t ht)] at hve
      have hcongr : riemannLiouvilleIntegral q 0 (p0 ∘ (lagrangeField ∘ x)) t =
          riemannLiouvilleIntegral q 0 (fun u ↦ s * (x u 1) ^ 2) t := by
        refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
        simp only [Function.comp_apply, hp0, lagrangeField_zero]
        rw [hcoord2 u hu.1.le]; ring
      have hpull : riemannLiouvilleIntegral q 0 (fun u ↦ s * (x u 1) ^ 2) t =
          s * riemannLiouvilleIntegral q 0 (fun u ↦ (x u 1) ^ 2) t :=
        riemannLiouvilleIntegral_const_smul (α := q) (a := 0) (x := t) s (fun u ↦ (x u 1) ^ 2)
      rw [hp0, hp0, hcongr, hpull] at hve
      have hve' : x t 0 = m + s * riemannLiouvilleIntegral q 0 (fun u ↦ (x u 1) ^ 2) t := by
        simpa [x₀] using hve
      calc s * x t 0 = s * (m + s * riemannLiouvilleIntegral q 0 (fun u ↦ (x u 1) ^ 2) t) := by
            rw [hve']
        _ = (s * m) + (s * s) * riemannLiouvilleIntegral q 0 (fun u ↦ (x u 1) ^ 2) t := by ring
        _ = |m| + riemannLiouvilleIntegral q 0 (fun u ↦ (x u 1) ^ 2) t := by
            rw [hsm, hs_sq, one_mul]
    have hsx0_ge : ∀ t ≥ (0 : ℝ), |m| ≤ s * x t 0 := fun t ht ↦ by
      rw [hvol0 t ht]
      have hnn := riemannLiouvilleIntegral_nonneg_of_Ioo t (fun u ↦ (x u 1) ^ 2) hq.1
        (fun _ _ ↦ sq_nonneg _)
      linarith
    have hvol1 : ∀ t ≥ (0 : ℝ),
        x t 1 = η + riemannLiouvilleIntegral q 0 (fun u ↦ (s * x u 0) * x u 1) t := by
      intro t ht
      have hve := congrArg p1 (hx_vol.volterra_eq t ht ht)
      rw [map_add, ← ODE.riemannLiouvilleIntegral_comp_continuousLinearMap p1 (hhint t ht)] at hve
      have hcongr : riemannLiouvilleIntegral q 0 (p1 ∘ (lagrangeField ∘ x)) t =
          riemannLiouvilleIntegral q 0 (fun u ↦ (s * x u 0) * x u 1) t := by
        refine riemannLiouvilleIntegral_congr fun u hu ↦ ?_
        simp only [Function.comp_apply, hp1, lagrangeField_one]
        rw [hcoord2 u hu.1.le]; ring
      rw [hp1, hp1, hcongr] at hve; simpa [x₀] using hve
    have hx1_ge_half : ∀ t ≥ (0 : ℝ), η / 2 ≤ x t 1 := by
      by_contra hnot; push Not at hnot; obtain ⟨t₁, ht₁, hlt₁⟩ := hnot
      let E : Set ℝ := {t ∈ Ici (0 : ℝ) | x t 1 ≤ η / 2}
      have hE_ne : E.Nonempty := ⟨t₁, ht₁, hlt₁.le⟩
      have hE_bdd : BddBelow E := ⟨0, fun t ht ↦ ht.1⟩
      let tstar : ℝ := sInf E
      have htstar_mem : tstar ∈ E :=
        (hx1_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic).csInf_mem hE_ne hE_bdd
      have hpos_on : ∀ u ∈ Ioo (0 : ℝ) tstar, 0 ≤ x u 1 := fun u hu ↦ by
        have hgt : η / 2 < x u 1 := by
          by_contra hle; push Not at hle
          exact not_lt_of_ge (csInf_le hE_bdd ⟨hu.1.le, hle⟩) hu.2
        linarith
      have hint_nn := riemannLiouvilleIntegral_nonneg_of_Ioo tstar (fun u ↦ (s * x u 0) * x u 1)
        hq.1 fun u hu ↦ mul_nonneg (le_trans hm_abs.le (hsx0_ge u hu.1.le)) (hpos_on u hu)
      have hval := hvol1 tstar htstar_mem.1
      have hle := htstar_mem.2; linarith
    have hG : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith [hq.1])
    obtain ⟨T₀, hT₀_nn, hbig⟩ :=
      eventual_rpow_mul_gt_one hq.1 (div_pos (mul_pos hm_abs (half_pos hη)) hG)
    have hprod_cont : ContinuousOn (fun u ↦ (s * x u 0) * x u 1) (Icc 0 T₀) :=
      (continuousOn_const.mul (hx0_cont.mono Icc_subset_Ici_self)).mul
        (hx1_cont.mono Icc_subset_Ici_self)
    have hlb := riemannLiouvilleIntegral_ge_const_mul hq.1 hT₀_nn hprod_cont fun u hu ↦
      mul_le_mul (hsx0_ge u hu.1.le) (hx1_ge_half u hu.1.le)
        (half_pos hη).le (hm_abs.le.trans (hsx0_ge u hu.1.le))
    have hb := hbound T₀ hT₀_nn
    have hcoord_le : |x T₀ 1| ≤ ‖x T₀ - eqPt1 m‖ := by
      simpa [eqPt1_one] using abs_coord_le_norm (x T₀ - eqPt1 m) 1
    have habs : x T₀ 1 ≤ |x T₀ 1| := le_abs_self _
    have hvolT := hvol1 T₀ hT₀_nn
    have hrew : (|m| * (η / 2)) * (T₀ ^ q / Real.Gamma (q + 1)) =
        T₀ ^ q * (|m| * (η / 2) / Real.Gamma (q + 1)) := by ring
    linarith

/-- **Proposition 2.4** (genuine dynamical instability): for every fractional order
$q \in (0, 1)$, every equilibrium $x_e \in E_1 \cup E_2 \cup E_3$ of the uncontrolled
fractional-order Lagrange system `(2.1)` fails to be Lyapunov stable (`IsCaputoLyapunovStable`). -/
theorem uncontrolled_equilibriumSet_not_lyapunovStable
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {xe : EuclideanSpace ℝ (Fin 3)}
    (hxe : xe ∈ equilibriumSet) :
    ¬ IsCaputoLyapunovStable q lagrangeField xe := by
  rcases hxe with (⟨m, rfl⟩ | ⟨m, rfl⟩) | ⟨m, rfl⟩
  · exact uncontrolled_eqPt1_not_lyapunovStable hq m
  · refine not_lyapunovStable_of_cyclicPerm ?_
    have heq : cyclicPermCLM (eqPt2 m) = eqPt1 m := by
      apply euclidean3_ext <;> simp [cyclicPermCLM_apply]
    rw [heq]; exact uncontrolled_eqPt1_not_lyapunovStable hq m
  · refine not_lyapunovStable_of_cyclicPerm (not_lyapunovStable_of_cyclicPerm ?_)
    have heq : cyclicPermCLM (cyclicPermCLM (eqPt3 m)) = eqPt1 m := by
      apply euclidean3_ext <;> simp [cyclicPermCLM_apply]
    rw [heq]; exact uncontrolled_eqPt1_not_lyapunovStable hq m

/-- **Proposition 2.4** (corollary for local asymptotic stability): for every fractional order
$q \in (0, 1)$, every equilibrium $x_e \in E_1 \cup E_2 \cup E_3$ of the uncontrolled
fractional-order Lagrange system `(2.1)` fails to be locally asymptotically stable
(`IsCaputoLocallyAsymptoticallyStable`). -/
theorem uncontrolled_equilibriumSet_not_locallyAsymptoticallyStable
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {xe : EuclideanSpace ℝ (Fin 3)}
    (hxe : xe ∈ equilibriumSet) :
    ¬ IsCaputoLocallyAsymptoticallyStable q lagrangeField xe := by
  rw [isCaputoLocallyAsymptoticallyStable_iff]
  exact fun h ↦ uncontrolled_equilibriumSet_not_lyapunovStable hq hxe h.1

/-! ### Section 3: Proposition 2.3 Literal Equivalence on Uncontrolled System `(2.1)` -/

/-- **Proposition 2.3** (literal equivalence on the uncontrolled system `(2.1)`): for every
$q \in (0, 1)$ and every equilibrium $x_e$ of `(2.1)` ($f(x_e) = 0$), genuine dynamical local
asymptotic stability of $x_e$ is equivalent to Matignon spectral stability of $J(x_e)$ (both
sides being false at every uncontrolled equilibrium). -/
theorem prop2_3_lagrange_locallyAsymptoticallyStable_iff_isMatignonStable
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {xe : EuclideanSpace ℝ (Fin 3)}
    (hxe : lagrangeField xe = 0) :
    IsCaputoLocallyAsymptoticallyStable q lagrangeField xe ↔
      (lagrangeJacobian xe).IsMatignonStable q := by
  have heq : xe ∈ equilibriumSet := (lagrangeField_eq_zero_iff xe).mp hxe
  exact ⟨fun h ↦ False.elim (uncontrolled_equilibriumSet_not_locallyAsymptoticallyStable hq heq h),
    fun h ↦ False.elim
      ((uncontrolled_equilibriumSet_unstable hq heq).not_isMatignonSpectrallyStable h)⟩

/-! ### Section 4: Exact Invariant-Axis Trajectories and Proposition 3.1 -/

private lemma controlledLagrange_axis_isCaputoSol {c₁ c₂ q gain m : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (axis : ℝ → EuclideanSpace ℝ (Fin 3))
    (haxis_smul : ∀ r : ℝ, axis r = r • axis 1)
    (haxis_field : ∀ r : ℝ, controlledLagrangeField c₁ c₂ (axis r) = gain • axis r) :
    ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (axis m)
      (fun t ↦ axis (m * Real.causalMittagLeffler q gain 0 t)) := by
  let x := fun t ↦ axis (m * Real.causalMittagLeffler q gain 0 t)
  have hx_smul : x = fun t ↦ Real.causalMittagLeffler q gain 0 t • axis m := by
    ext t; dsimp only [x]
    rw [haxis_smul (m * Real.causalMittagLeffler q gain 0 t), haxis_smul m, mul_comm, mul_smul]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    gain • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))
  have hLv : L (axis m) = gain • axis m := by simp [L]
  have hlin : ODE.IsCaputoLinearSol q 0 L x := by
    rw [hx_smul]; exact ODE.isCaputoLinearSol_causalMittagLeffler_smul hq0 hq1 hLv
  have hx0 : x 0 = axis m := by simp [x, Real.causalMittagLeffler_same hq0]
  have hvol : ODE.IsVolterraCaputoSolutionOn q 0 (Ici 0) univ
      (controlledLagrangeField c₁ c₂) (axis m) x := by
    refine ⟨hlin.1, hx0, mapsTo_univ _ _, fun t _ hat ↦ ?_⟩
    have heq := hlin.eq_add_riemannLiouvilleIntegral hq0 hq1 hat
    rw [hx0] at heq; rw [heq]; congr 1
    refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
    simpa [L, x] using (haxis_field (m * Real.causalMittagLeffler q gain 0 s)).symm
  exact (ODE.isCaputoSolutionOn_Ici_iff_isVolterraCaputoSolutionOn hq0 hq1
    (locallyLipschitzOn_controlledLagrangeField c₁ c₂)).mpr hvol

/-- Exact global Caputo solution of `(3.3)` on $[0, \infty)$ starting on the invariant $x^1$-axis
$x(0) = e_1^m = (m, 0, 0)^T$: $x(t) = e_1^{m E_q(c_1 t^q)} = \bigl(m E_q(c_1 t^q), 0, 0\bigr)^T$. -/
theorem controlledLagrange_axis1_isCaputoSol {c₁ c₂ q m : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (eqPt1 m)
      (fun t ↦ eqPt1 (m * Real.causalMittagLeffler q c₁ 0 t)) :=
  controlledLagrange_axis_isCaputoSol hq0 hq1 eqPt1
    (fun _ ↦ by apply euclidean3_ext <;> simp) (fun _ ↦ by apply euclidean3_ext <;> simp)

/-- Exact global Caputo solution of `(3.3)` on $[0, \infty)$ starting on the invariant $x^2$-axis
$x(0) = e_2^m = (0, m, 0)^T$: $x(t) = e_2^{m E_q(c_2 t^q)} = \bigl(0, m E_q(c_2 t^q), 0\bigr)^T$. -/
theorem controlledLagrange_axis2_isCaputoSol {c₁ c₂ q m : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (eqPt2 m)
      (fun t ↦ eqPt2 (m * Real.causalMittagLeffler q c₂ 0 t)) :=
  controlledLagrange_axis_isCaputoSol hq0 hq1 eqPt2
    (fun _ ↦ by apply euclidean3_ext <;> simp) (fun _ ↦ by apply euclidean3_ext <;> simp)

private lemma controlledLagrange_axis3_sol {c₁ c₂ q m : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (eqPt3 m)
      (fun t ↦ eqPt3 (m * Real.causalMittagLeffler q c₂ 0 t)) :=
  controlledLagrange_axis_isCaputoSol hq0 hq1 eqPt3
    (fun _ ↦ by apply euclidean3_ext <;> simp) (fun _ ↦ by apply euclidean3_ext <;> simp)

private lemma causalMittagLeffler_ge_one_add_of_pos {q w t : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hw : 0 < w) (ht : 0 ≤ t) :
    1 + w * (t ^ q / Real.Gamma (q + 1)) ≤ Real.causalMittagLeffler q w 0 t := by
  let L : ℝ →L[ℝ] ℝ := w • ContinuousLinearMap.id ℝ ℝ
  have hLv : L (1 : ℝ) = w • (1 : ℝ) := by simp [L]
  have hlin : ODE.IsCaputoLinearSol q 0 L (fun s ↦ Real.causalMittagLeffler q w 0 s • (1 : ℝ)) :=
    ODE.isCaputoLinearSol_causalMittagLeffler_smul hq0 hq1 hLv
  have heq : ∀ s ≥ (0 : ℝ), Real.causalMittagLeffler q w 0 s =
      1 + w * riemannLiouvilleIntegral q 0 (fun u ↦ Real.causalMittagLeffler q w 0 u) s := by
    intro s hs
    have h1 := hlin.eq_add_riemannLiouvilleIntegral hq0 hq1 hs
    simp only [smul_eq_mul, mul_one, Real.causalMittagLeffler_same hq0, L,
      smul_apply, ContinuousLinearMap.id_apply] at h1
    rw [h1]; congr 1
    exact riemannLiouvilleIntegral_const_smul (α := q) (a := 0) (x := s) w
      (fun u ↦ Real.causalMittagLeffler q w 0 u)
  have hnonneg : ∀ s ≥ (0 : ℝ), 0 ≤ Real.causalMittagLeffler q w 0 s := fun s hs ↦ by
    rw [Real.causalMittagLeffler_of_ge hs, sub_zero]
    exact (Real.mittagLefflerOne_pos hq0 (mul_nonneg hw.le (Real.rpow_nonneg hs q))).le
  have hcont : ContinuousOn (fun u ↦ Real.causalMittagLeffler q w 0 u) (Icc 0 t) := by
    simpa [smul_eq_mul, mul_one] using hlin.1.mono Icc_subset_Ici_self
  have hge1 : ∀ s ≥ (0 : ℝ), 1 ≤ Real.causalMittagLeffler q w 0 s := fun s hs ↦ by
    rw [heq s hs]
    have hnn := riemannLiouvilleIntegral_nonneg_of_Ioo s (fun u ↦ Real.causalMittagLeffler q w 0 u)
      hq0 (fun u hu ↦ hnonneg u hu.1.le)
    nlinarith
  rw [heq t ht]
  have hlb := riemannLiouvilleIntegral_ge_const_mul hq0 ht hcont (fun u hu ↦ hge1 u hu.1.le)
  have hrew : (1 : ℝ) * (t ^ q / Real.Gamma (q + 1)) = t ^ q / Real.Gamma (q + 1) := one_mul _
  rw [hrew] at hlb; nlinarith

private lemma cubic_three_mul_le {y : EuclideanSpace ℝ (Fin 3)} {r μ : ℝ}
    (hy : ‖y‖ ≤ r) (hr : 6 * r = μ) :
    6 * (y 0 * y 1 * y 2) ≤ μ * ‖y‖ ^ 2 := by
  have h0 := abs_coord_le_norm y 0; have h1 := abs_coord_le_norm y 1; have h2 :=
    abs_coord_le_norm y 2
  have hcub : y 0 * y 1 * y 2 ≤ ‖y‖ ^ 3 := by
    calc y 0 * y 1 * y 2 ≤ |y 0 * y 1 * y 2| := le_abs_self _
      _ = |y 0| * |y 1| * |y 2| := by rw [abs_mul, abs_mul]
      _ ≤ ‖y‖ * ‖y‖ * ‖y‖ :=
          mul_le_mul (mul_le_mul h0 h1 (abs_nonneg _) (norm_nonneg _)) h2
            (abs_nonneg _) (by positivity)
      _ = ‖y‖ ^ 3 := by ring
  calc 6 * (y 0 * y 1 * y 2) ≤ 6 * ‖y‖ ^ 3 := by linarith
    _ = (6 * ‖y‖) * ‖y‖ ^ 2 := by ring
    _ ≤ (6 * r) * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = μ * ‖y‖ ^ 2 := by rw [hr]

/-- **Proposition 3.1(i)** (genuine nonlinear dynamical asymptotic stability of $e_0$): if
$c_1 < 0$ and $c_2 < 0$, then the origin $e_0 = (0, 0, 0)^T$ of `(3.3)` is genuinely locally
asymptotically stable (`IsCaputoLocallyAsymptoticallyStable`) for every $q \in (0, 1)$. -/
theorem prop3_1_eqPt0_locallyAsymptoticallyStable
    {c₁ c₂ q : ℝ} (hc₁ : c₁ < 0) (hc₂ : c₂ < 0) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsCaputoLocallyAsymptoticallyStable q (controlledLagrangeField c₁ c₂) eqPt0 := by
  let μ : ℝ := min (-c₁) (-c₂)
  have hμ : 0 < μ := lt_min (neg_pos.mpr hc₁) (neg_pos.mpr hc₂)
  let r : ℝ := μ / 6
  have hr : 0 < r := by positivity
  refine isCaputoLocallyAsymptoticallyStable_of_quadratic_dissipative hq.1 hq.2
    (locallyLipschitzOn_controlledLagrangeField c₁ c₂)
    (controlledLagrangeField_eqPt0 c₁ c₂) hr hμ fun x hx ↦ ?_
  have heq0 : x - eqPt0 = x := sub_eqPt0 x
  have hx_norm : ‖x‖ ≤ r := by rwa [heq0] at hx
  have hcub := cubic_three_mul_le hx_norm (by dsimp only [r])
  have hc₁_le : c₁ ≤ -μ := by linarith [min_le_left (-c₁) (-c₂)]
  have hc₂_le : c₂ ≤ -μ := by linarith [min_le_right (-c₁) (-c₂)]
  rw [heq0]
  have hinner : 2 * @inner ℝ _ _ x (controlledLagrangeField c₁ c₂ x) =
      2 * c₁ * (x 0) ^ 2 + 2 * c₂ * (x 1) ^ 2 + 2 * c₂ * (x 2) ^ 2 + 6 * (x 0 * x 1 * x 2) := by
    simp only [real_inner_euclidean3, controlledLagrangeField_zero,
      controlledLagrangeField_one, controlledLagrangeField_two]; ring
  rw [hinner]; simp only [norm_sq_euclidean3] at hcub ⊢
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma not_lyapunovStable_eqPt0_of_pos_axis {c₁ c₂ q gain : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hgain : 0 < gain)
    (axis : ℝ → EuclideanSpace ℝ (Fin 3)) (idx : Fin 3)
    (haxis_coord : ∀ r : ℝ, axis r idx = r)
    (haxis_norm : ∀ r : ℝ, ‖axis r - eqPt0‖ ^ 2 = r ^ 2)
    (haxis_sol : ∀ r : ℝ,
      ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (axis r)
        (fun t ↦ axis (r * Real.causalMittagLeffler q gain 0 t))) :
    ¬ IsCaputoLyapunovStable q (controlledLagrangeField c₁ c₂) eqPt0 := by
  intro hstab; rw [isCaputoLyapunovStable_iff] at hstab
  obtain ⟨δ, hδ, hstab1⟩ := hstab.2 1 zero_lt_one
  let η : ℝ := min (δ / 2) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hx₀_dist : ‖axis η - eqPt0‖ < δ := by
    have hsq : ‖axis η - eqPt0‖ ^ 2 < δ ^ 2 := by
      rw [haxis_norm]; have hη_le : η ≤ δ / 2 :=
        min_le_left _ _; nlinarith [sq_nonneg η, sq_nonneg δ]
    nlinarith [norm_nonneg (axis η - eqPt0)]
  have hG : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith [hq.1])
  obtain ⟨T₀, hT₀_nn, hbig⟩ := eventual_rpow_mul_gt_one hq.1 (div_pos (mul_pos hη hgain) hG)
  let x := fun t ↦ axis (η * Real.causalMittagLeffler q gain 0 t)
  have hx_loc := isCaputoLocalSol_of_isCaputoSolutionOn_Ici hq.1 hq.2 hT₀_nn
    (locallyLipschitzOn_controlledLagrangeField c₁ c₂) (haxis_sol η)
  have hx_init : x 0 - eqPt0 = axis η - eqPt0 := by simp [x, (haxis_sol η).init]
  have hb := hstab1 T₀ hT₀_nn x hx_loc (by rw [hx_init]; exact hx₀_dist)
    T₀ (right_mem_Icc.mpr hT₀_nn)
  have hcoord : η * Real.causalMittagLeffler q gain 0 T₀ ≤ ‖x T₀ - eqPt0‖ := by
    have h1 : |x T₀ idx| ≤ ‖x T₀ - eqPt0‖ := by
      simpa [sub_eqPt0] using abs_coord_le_norm (x T₀ - eqPt0) idx
    simpa [x, haxis_coord] using le_trans (le_abs_self _) h1
  have hml := causalMittagLeffler_ge_one_add_of_pos hq.1 hq.2 hgain hT₀_nn
  have hmul := mul_le_mul_of_nonneg_left hml hη.le
  have hrew : η * (1 + gain * (T₀ ^ q / Real.Gamma (q + 1))) =
      η + T₀ ^ q * (η * gain / Real.Gamma (q + 1)) := by ring
  linarith

/-- **Proposition 3.1(ii)** (genuine dynamical instability of $e_0$): if $c_1 > 0, c_2 > 0$ or
$c_1 c_2 < 0$, then the origin $e_0 = (0, 0, 0)^T$ of `(3.3)` fails to be Lyapunov stable
(`¬ IsCaputoLyapunovStable`) for every $q \in (0, 1)$. -/
theorem prop3_1_eqPt0_not_lyapunovStable
    {c₁ c₂ q : ℝ} (hc : (0 < c₁ ∧ 0 < c₂) ∨ c₁ * c₂ < 0) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ IsCaputoLyapunovStable q (controlledLagrangeField c₁ c₂) eqPt0 := by
  have hpos : 0 < c₁ ∨ 0 < c₂ := by
    rcases hc with ⟨h1, _⟩ | hprod
    · exact Or.inl h1
    · by_cases h1 : 0 < c₁
      · exact Or.inl h1
      · refine Or.inr ?_; by_contra h2; push Not at h1 h2
        exact not_le_of_gt hprod (mul_nonneg_of_nonpos_of_nonpos h1 h2)
  rcases hpos with hc₁ | hc₂
  · exact not_lyapunovStable_eqPt0_of_pos_axis hq hc₁ eqPt1 0 (fun _ ↦ rfl)
      (fun r ↦ by rw [norm_sq_euclidean3]; simp [sub_eqPt0])
      (fun _ ↦ controlledLagrange_axis1_isCaputoSol hq.1 hq.2)
  · exact not_lyapunovStable_eqPt0_of_pos_axis hq hc₂ eqPt3 2 (fun _ ↦ rfl)
      (fun r ↦ by rw [norm_sq_euclidean3]; simp [sub_eqPt0])
      (fun _ ↦ controlledLagrange_axis3_sol hq.1 hq.2)

/-- **Proposition 3.1(ii)** (corollary for local asymptotic stability): if $c_1 > 0, c_2 > 0$ or
$c_1 c_2 < 0$, then the origin $e_0 = (0, 0, 0)^T$ of `(3.3)` fails to be locally asymptotically
stable (`¬ IsCaputoLocallyAsymptoticallyStable`) for every $q \in (0, 1)$. -/
theorem prop3_1_eqPt0_not_locallyAsymptoticallyStable
    {c₁ c₂ q : ℝ} (hc : (0 < c₁ ∧ 0 < c₂) ∨ c₁ * c₂ < 0) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ IsCaputoLocallyAsymptoticallyStable q (controlledLagrangeField c₁ c₂) eqPt0 := by
  rw [isCaputoLocallyAsymptoticallyStable_iff]
  exact fun h ↦ prop3_1_eqPt0_not_lyapunovStable hc hq h.1

/-! ### Section 5: Formal Refutations of Literal `(3.3)` Stability Claims (Props. 3.2(i), 3.3(i),
  Ex. 3.1) -/

private lemma tendsto_causalMittagLeffler_zero_of_neg {q w : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hw : w < 0) :
    Tendsto (fun t : ℝ ↦ Real.causalMittagLeffler q w 0 t) atTop (𝓝 0) := by
  refine (tendsto_mittagLefflerOne_neg_mul_rpow hq0 hq1 (neg_pos.mpr hw)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.causalMittagLeffler_of_ge ht, sub_zero]; congr 1; ring

private lemma refute_controlled_axis {c₁ c₂ gain m q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hgain : gain < 0) (hm0 : m ≠ 0)
    (axis : ℝ → EuclideanSpace ℝ (Fin 3))
    (haxis0 : axis 0 = eqPt0) (haxis_cont : Continuous axis) (haxis_inj : Function.Injective axis)
    (hne0 : controlledLagrangeField c₁ c₂ (axis m) ≠ 0)
    (hsol : ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (axis m)
      (fun t ↦ axis (m * Real.causalMittagLeffler q gain 0 t))) :
    controlledLagrangeField c₁ c₂ (axis m) ≠ 0 ∧
    (∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (axis m) x ∧
      (∀ y, ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (axis m) y →
        EqOn y x (Ici 0)) ∧
      Tendsto x atTop (𝓝 eqPt0) ∧
      ¬ Tendsto (fun t ↦ ‖x t - axis m‖) atTop (𝓝 0)) ∧
    ¬ IsCaputoLyapunovStable q (controlledLagrangeField c₁ c₂) (axis m) ∧
    ¬ IsCaputoLocallyAsymptoticallyStable q (controlledLagrangeField c₁ c₂) (axis m) := by
  let x := fun t ↦ axis (m * Real.causalMittagLeffler q gain 0 t)
  have huniq : ∀ y,
      ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (axis m) y →
      EqOn y x (Ici 0) :=
    fun y hy ↦ hy.eqOn hq0 hq1 (locallyLipschitzOn_controlledLagrangeField c₁ c₂) hsol
      (mem_Ici.mpr le_rfl) Subset.rfl
  have hlim : Tendsto x atTop (𝓝 eqPt0) := by
    have hmul_lim : Tendsto (fun t : ℝ ↦ m * Real.causalMittagLeffler q gain 0 t) atTop (𝓝 0) := by
      simpa using (tendsto_causalMittagLeffler_zero_of_neg hq0 hq1 hgain).const_mul m
    simpa [Function.comp_def, x, haxis0] using (haxis_cont.tendsto 0).comp hmul_lim
  have hnot_conv : ¬ Tendsto (fun t ↦ ‖x t - axis m‖) atTop (𝓝 0) := by
    intro hconv
    have heq := tendsto_nhds_unique hlim (tendsto_iff_norm_sub_tendsto_zero.mpr hconv)
    rw [← haxis0] at heq; exact hm0 (haxis_inj heq).symm
  have hnot_lyap : ¬ IsCaputoLyapunovStable q (controlledLagrangeField c₁ c₂) (axis m) := by
    rw [isCaputoLyapunovStable_iff]; exact fun h ↦ hne0 h.1
  have hnot_asymp :
      ¬ IsCaputoLocallyAsymptoticallyStable q (controlledLagrangeField c₁ c₂) (axis m) := by
    rw [isCaputoLocallyAsymptoticallyStable_iff]; exact fun h ↦ hnot_lyap h.1
  exact ⟨hne0, ⟨x, hsol, huniq, hlim, hnot_conv⟩, hnot_lyap, hnot_asymp⟩

private lemma continuous_eqPt1 : Continuous eqPt1 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

private lemma continuous_eqPt2 : Continuous eqPt2 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

private lemma continuous_eqPt3 : Continuous eqPt3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

/-- **Refutation of Proposition 3.2(i) on literal `(3.3)`**
(`MI-stability_fractional-order-Lagrange_system-2022.tex`, lines 278–299): when $c_1 < 0$,
$c_2 < 0$, $m \in (c_2, -c_2)$ with $m \ne 0$, and $q \in (0, 1)$, $e_1^m = (m, 0, 0)^T$ is not an
equilibrium of literal `(3.3)`, its unique global Caputo trajectory converges to $e_0 \ne e_1^m$,
and $e_1^m$ is neither Lyapunov stable nor locally asymptotically stable for `(3.3)`. -/
theorem refute_prop3_2_controlled_eqPt1 {c₁ c₂ m q : ℝ}
    (hc₁ : c₁ < 0) (_hc₂ : c₂ < 0) (_hm : m ∈ Set.Ioo c₂ (-c₂)) (hm0 : m ≠ 0)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    controlledLagrangeField c₁ c₂ (eqPt1 m) ≠ 0 ∧
    (∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (eqPt1 m) x ∧
      (∀ y, ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (eqPt1 m) y →
        EqOn y x (Ici 0)) ∧
      Tendsto x atTop (𝓝 eqPt0) ∧
      ¬ Tendsto (fun t ↦ ‖x t - eqPt1 m‖) atTop (𝓝 0)) ∧
    ¬ IsCaputoLyapunovStable q (controlledLagrangeField c₁ c₂) (eqPt1 m) ∧
    ¬ IsCaputoLocallyAsymptoticallyStable q (controlledLagrangeField c₁ c₂) (eqPt1 m) :=
  refute_controlled_axis hq.1 hq.2 hc₁ hm0 eqPt1 eqPt1_zero_eq continuous_eqPt1
    (fun _ _ h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h)
    (controlledLagrangeField_eqPt1_ne_zero hc₁.ne hm0)
      (controlledLagrange_axis1_isCaputoSol hq.1 hq.2)

/-- **Refutation of Proposition 3.3(i) along $E_2$ on literal `(3.3)`**
(`MI-stability_fractional-order-Lagrange_system-2022.tex`, lines 300–323): when $c_1 < 0$,
$c_2 < 0$, $m \in (-\sqrt{c_1 c_2}, \sqrt{c_1 c_2})$ with $m \ne 0$, and $q \in (0, 1)$,
$e_2^m = (0, m, 0)^T$ is not an equilibrium of literal `(3.3)`, its unique global Caputo
trajectory converges to $e_0 \ne e_2^m$, and $e_2^m$ is neither Lyapunov stable nor locally
asymptotically stable for `(3.3)`. -/
theorem refute_prop3_3_controlled_eqPt2 {c₁ c₂ m q : ℝ}
    (_hc₁ : c₁ < 0) (hc₂ : c₂ < 0)
    (_hm : m ∈ Set.Ioo (-Real.sqrt (c₁ * c₂)) (Real.sqrt (c₁ * c₂))) (hm0 : m ≠ 0)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    controlledLagrangeField c₁ c₂ (eqPt2 m) ≠ 0 ∧
    (∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (eqPt2 m) x ∧
      (∀ y, ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (eqPt2 m) y →
        EqOn y x (Ici 0)) ∧
      Tendsto x atTop (𝓝 eqPt0) ∧
      ¬ Tendsto (fun t ↦ ‖x t - eqPt2 m‖) atTop (𝓝 0)) ∧
    ¬ IsCaputoLyapunovStable q (controlledLagrangeField c₁ c₂) (eqPt2 m) ∧
    ¬ IsCaputoLocallyAsymptoticallyStable q (controlledLagrangeField c₁ c₂) (eqPt2 m) :=
  refute_controlled_axis hq.1 hq.2 hc₂ hm0 eqPt2 eqPt2_zero_eq continuous_eqPt2
    (fun _ _ h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h)
    (controlledLagrangeField_eqPt2_ne_zero hc₂.ne hm0)
      (controlledLagrange_axis2_isCaputoSol hq.1 hq.2)

/-- **Refutation of Proposition 3.3(i) along $E_3$ on literal `(3.3)`**
(`MI-stability_fractional-order-Lagrange_system-2022.tex`, lines 300–323): when $c_1 < 0$,
$c_2 < 0$, $m \in (-\sqrt{c_1 c_2}, \sqrt{c_1 c_2})$ with $m \ne 0$, and $q \in (0, 1)$,
$e_3^m = (0, 0, m)^T$ is not an equilibrium of literal `(3.3)`, its unique global Caputo
trajectory converges to $e_0 \ne e_3^m$, and $e_3^m$ is neither Lyapunov stable nor locally
asymptotically stable for `(3.3)`. -/
theorem refute_prop3_3_controlled_eqPt3 {c₁ c₂ m q : ℝ}
    (_hc₁ : c₁ < 0) (hc₂ : c₂ < 0)
    (_hm : m ∈ Set.Ioo (-Real.sqrt (c₁ * c₂)) (Real.sqrt (c₁ * c₂))) (hm0 : m ≠ 0)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    controlledLagrangeField c₁ c₂ (eqPt3 m) ≠ 0 ∧
    (∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (eqPt3 m) x ∧
      (∀ y, ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField c₁ c₂) (eqPt3 m) y →
        EqOn y x (Ici 0)) ∧
      Tendsto x atTop (𝓝 eqPt0) ∧
      ¬ Tendsto (fun t ↦ ‖x t - eqPt3 m‖) atTop (𝓝 0)) ∧
    ¬ IsCaputoLyapunovStable q (controlledLagrangeField c₁ c₂) (eqPt3 m) ∧
    ¬ IsCaputoLocallyAsymptoticallyStable q (controlledLagrangeField c₁ c₂) (eqPt3 m) :=
  refute_controlled_axis hq.1 hq.2 hc₂ hm0 eqPt3 eqPt3_zero_eq continuous_eqPt3
    (fun _ _ h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h)
    (controlledLagrangeField_eqPt3_ne_zero hc₂.ne hm0) (controlledLagrange_axis3_sol hq.1 hq.2)

private lemma sqrt_three_point_five_gt : (1.75 : ℝ) < Real.sqrt ((-1.75) * (-2)) := by
  have h1 : (1.75 : ℝ) ^ 2 < (-1.75) * (-2) := by norm_num
  have h2 : Real.sqrt ((1.75 : ℝ) ^ 2) < Real.sqrt ((-1.75) * (-2)) :=
    Real.sqrt_lt_sqrt (by positivity) h1
  rwa [Real.sqrt_sq (by norm_num)] at h2

/-- **Refutation of Example 3.1 on literal `(3.3)`**
(`MI-stability_fractional-order-Lagrange_system-2022.tex`, lines 324–330): at $c_1 = -1.75$,
$c_2 = -2$, and $m = 1.75$, $e_3^{1.75} = (0, 0, 1.75)^T$ is not an equilibrium of literal `(3.3)`
and is dynamically unstable for every $q \in (0, 1)$. -/
theorem refute_example3_1 {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    controlledLagrangeField (-1.75) (-2) (eqPt3 1.75) ≠ 0 ∧
    (∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField (-1.75) (-2))
        (eqPt3 1.75) x ∧
      (∀ y, ODE.IsCaputoSolutionOn q 0 (Ici 0) univ (controlledLagrangeField (-1.75) (-2))
        (eqPt3 1.75) y → EqOn y x (Ici 0)) ∧
      Tendsto x atTop (𝓝 eqPt0) ∧
      ¬ Tendsto (fun t ↦ ‖x t - eqPt3 1.75‖) atTop (𝓝 0)) ∧
    ¬ IsCaputoLyapunovStable q (controlledLagrangeField (-1.75) (-2)) (eqPt3 1.75) ∧
    ¬ IsCaputoLocallyAsymptoticallyStable q (controlledLagrangeField (-1.75) (-2)) (eqPt3 1.75) :=
  refute_prop3_3_controlled_eqPt3 (by norm_num) (by norm_num)
    ⟨by linarith [sqrt_three_point_five_gt], sqrt_three_point_five_gt⟩ (by norm_num) hq

/-- Unconditional non-vacuity witness for `refute_prop3_2_controlled_eqPt1`. -/
theorem refute_prop3_2_hypotheses_nonvacuous :
    ∃ c₁ c₂ m q : ℝ, c₁ < 0 ∧ c₂ < 0 ∧ m ∈ Set.Ioo c₂ (-c₂) ∧ m ≠ 0 ∧ q ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨-2, -1.85, 1, 0.5, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, ⟨by norm_num, by norm_num⟩⟩

/-- Unconditional non-vacuity witness for `refute_prop3_3_controlled_eqPt2` and
`refute_prop3_3_controlled_eqPt3` (at the Example 3.1 parameters). -/
theorem refute_prop3_3_hypotheses_nonvacuous :
    ∃ c₁ c₂ m q : ℝ, c₁ < 0 ∧ c₂ < 0 ∧
      m ∈ Set.Ioo (-Real.sqrt (c₁ * c₂)) (Real.sqrt (c₁ * c₂)) ∧ m ≠ 0 ∧
      q ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨-1.75, -2, 1.75, 0.65, by norm_num, by norm_num,
    ⟨by linarith [sqrt_three_point_five_gt], sqrt_three_point_five_gt⟩,
    by norm_num, ⟨by norm_num, by norm_num⟩⟩

/-! ### Section 6: Repaired Shifted-Feedback Dynamical Stabilization Theorems -/

private lemma neg_def_two_var_quadratic {c₁ c₂ m μ : ℝ}
    (hc₁_mu : c₁ + μ < 0) (hdet_mu : m ^ 2 ≤ (c₁ + μ) * (c₂ + μ)) (a b : ℝ) :
    c₁ * a ^ 2 + 2 * m * a * b + c₂ * b ^ 2 ≤ -μ * (a ^ 2 + b ^ 2) := by
  have hpos : 0 < -(c₁ + μ) := neg_pos.mpr hc₁_mu
  have hsq1 : 0 ≤ ((c₁ + μ) * a + m * b) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ ((c₁ + μ) * (c₂ + μ) - m ^ 2) * b ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hdet_mu) (sq_nonneg b)
  have hid : -(c₁ + μ) * ((c₁ + μ) * a ^ 2 + 2 * m * a * b + (c₂ + μ) * b ^ 2) =
      -((c₁ + μ) * a + m * b) ^ 2 - ((c₁ + μ) * (c₂ + μ) - m ^ 2) * b ^ 2 := by ring
  have hnonpos : (c₁ + μ) * a ^ 2 + 2 * m * a * b + (c₂ + μ) * b ^ 2 ≤ 0 := by nlinarith
  linarith [show (c₁ + μ) * a ^ 2 + 2 * m * a * b + (c₂ + μ) * b ^ 2 =
    (c₁ * a ^ 2 + 2 * m * a * b + c₂ * b ^ 2) + μ * (a ^ 2 + b ^ 2) by ring]

private lemma exists_shifted_eqPt23_dissipative_params {c₁ c₂ m : ℝ}
    (hc₁ : c₁ < 0) (hc₂ : c₂ < 0)
    (hm : m ∈ Set.Ioo (-Real.sqrt (c₁ * c₂)) (Real.sqrt (c₁ * c₂))) :
    ∃ μ > 0, c₁ + μ < 0 ∧ c₂ + μ ≤ 0 ∧ m ^ 2 ≤ (c₁ + μ) * (c₂ + μ) := by
  have hprod_pos : 0 < c₁ * c₂ := mul_pos_of_neg_of_neg hc₁ hc₂
  have hm_sq : m ^ 2 < c₁ * c₂ := by
    have h1 : |m| ^ 2 < Real.sqrt (c₁ * c₂) ^ 2 :=
      pow_lt_pow_left₀ (abs_lt.mpr hm) (abs_nonneg m) (by decide)
    rwa [sq_abs, Real.sq_sqrt hprod_pos.le] at h1
  let μ : ℝ := min (min (-c₁ / 2) (-c₂ / 2)) ((c₁ * c₂ - m ^ 2) / (2 * (-c₁ - c₂)))
  refine ⟨μ, lt_min (lt_min (by linarith) (by linarith))
    (div_pos (sub_pos.mpr hm_sq) (by linarith)), ?_, ?_, ?_⟩
  · have h1 : μ ≤ -c₁ / 2 := le_trans (min_le_left _ _) (min_le_left (-c₁ / 2) (-c₂ / 2))
    linarith
  · have h1 : μ ≤ -c₂ / 2 := le_trans (min_le_left _ _) (min_le_right (-c₁ / 2) (-c₂ / 2))
    linarith
  · have h2 : 2 * (-c₁ - c₂) * μ ≤ c₁ * c₂ - m ^ 2 :=
      (le_div_iff₀' (by linarith)).mp (min_le_right _ _)
    nlinarith [sq_nonneg μ]

private lemma shifted_eqPt23_locallyAsymptoticallyStable {c₁ c₂ m q : ℝ}
    {xe : EuclideanSpace ℝ (Fin 3)}
    (hc₁ : c₁ < 0) (hc₂ : c₂ < 0)
    (hm : m ∈ Set.Ioo (-Real.sqrt (c₁ * c₂)) (Real.sqrt (c₁ * c₂)))
    (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hxe : shiftedControlledLagrangeField c₁ c₂ xe xe = 0)
    (hquad_form : ∀ x : EuclideanSpace ℝ (Fin 3),
      let y := x - xe
      2 * @inner ℝ _ _ y (shiftedControlledLagrangeField c₁ c₂ xe x) ≤
        2 * (c₁ * (y 0) ^ 2 + 2 * m * y 0 * y 1 + c₂ * (y 1) ^ 2) +
          2 * c₂ * (y 2) ^ 2 + 6 * (y 0 * y 1 * y 2) ∨
      2 * @inner ℝ _ _ y (shiftedControlledLagrangeField c₁ c₂ xe x) ≤
        2 * (c₁ * (y 0) ^ 2 + 2 * m * y 0 * y 2 + c₂ * (y 2) ^ 2) +
          2 * c₂ * (y 1) ^ 2 + 6 * (y 0 * y 1 * y 2)) :
    IsCaputoLocallyAsymptoticallyStable q (shiftedControlledLagrangeField c₁ c₂ xe) xe := by
  obtain ⟨μ, hμ, hc₁_mu, hc₂_mu, hdet_mu⟩ :=
    exists_shifted_eqPt23_dissipative_params hc₁ hc₂ hm
  let r : ℝ := μ / 6
  have hr : 0 < r := by positivity
  refine isCaputoLocallyAsymptoticallyStable_of_quadratic_dissipative hq.1 hq.2
    (locallyLipschitzOn_shiftedControlledLagrangeField c₁ c₂ xe) hxe hr hμ fun x hx ↦ ?_
  set y : EuclideanSpace ℝ (Fin 3) := x - xe
  have hcub := cubic_three_mul_le (y := y) hx (by dsimp only [r])
  simp only [norm_sq_euclidean3] at hcub ⊢
  rcases hquad_form x with h1 | h2
  · have hquad := neg_def_two_var_quadratic hc₁_mu hdet_mu (y 0) (y 1)
    nlinarith [sq_nonneg (y 2)]
  · have hquad := neg_def_two_var_quadratic hc₁_mu hdet_mu (y 0) (y 2)
    nlinarith [sq_nonneg (y 1)]

/-- **Repaired Proposition 3.2(i)** (shifted-feedback dynamical stabilization along $E_1$): when
$c_1 < 0$, $c_2 < 0$, and $m \in (c_2, -c_2)$, the equilibrium $e_1^m = (m, 0, 0)^T$ is genuinely
locally asymptotically stable (`IsCaputoLocallyAsymptoticallyStable`) for the equilibrium-preserving
shifted feedback system `shiftedControlledLagrangeField c₁ c₂ (eqPt1 m)` for all $q \in (0, 1)$. -/
theorem shifted_eqPt1_locallyAsymptoticallyStable {c₁ c₂ m q : ℝ}
    (hc₁ : c₁ < 0) (_hc₂ : c₂ < 0) (hm : m ∈ Set.Ioo c₂ (-c₂))
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsCaputoLocallyAsymptoticallyStable q (shiftedControlledLagrangeField c₁ c₂ (eqPt1 m))
      (eqPt1 m) := by
  have habs_m : |m| < -c₂ := abs_lt.mpr ⟨by linarith [hm.1], hm.2⟩
  let μ : ℝ := min (-c₁) (-c₂ - |m|)
  have hμ : 0 < μ := lt_min (neg_pos.mpr hc₁) (sub_pos.mpr habs_m)
  let r : ℝ := μ / 6
  have hr : 0 < r := by positivity
  have hxe := shiftedControlledLagrangeField_self_eq_zero (c₁ := c₁) (c₂ := c₂)
    ((lagrangeField_eq_zero_iff _).mpr (Or.inl (Or.inl ⟨m, rfl⟩)))
  refine isCaputoLocallyAsymptoticallyStable_of_quadratic_dissipative hq.1 hq.2
    (locallyLipschitzOn_shiftedControlledLagrangeField c₁ c₂ (eqPt1 m)) hxe hr hμ fun x hx ↦ ?_
  set y : EuclideanSpace ℝ (Fin 3) := x - eqPt1 m
  have hx0 : x 0 = m + y 0 := by simp [y]
  have hx1 : x 1 = y 1 := by simp [y]
  have hx2 : x 2 = y 2 := by simp [y]
  have hcub := cubic_three_mul_le (y := y) hx (by dsimp only [r])
  have hc₁_le : c₁ ≤ -μ := by linarith [min_le_left (-c₁) (-c₂ - |m|)]
  have hc₂_m_le : c₂ + |m| ≤ -μ := by linarith [min_le_right (-c₁) (-c₂ - |m|)]
  have hcross : 2 * m * y 1 * y 2 ≤ |m| * ((y 1) ^ 2 + (y 2) ^ 2) := by
    have h1 : m * y 1 * y 2 ≤ |m * y 1 * y 2| := le_abs_self _
    have h2 : |m * y 1 * y 2| = |m| * (|y 1| * |y 2|) := by rw [abs_mul, abs_mul]; ring
    have h3 : 2 * (|y 1| * |y 2|) ≤ (y 1) ^ 2 + (y 2) ^ 2 := by
      nlinarith [sq_nonneg (|y 1| - |y 2|), sq_abs (y 1), sq_abs (y 2)]
    nlinarith [abs_nonneg m]
  have hinner : 2 * @inner ℝ _ _ y (shiftedControlledLagrangeField c₁ c₂ (eqPt1 m) x) =
      2 * c₁ * (y 0) ^ 2 + 2 * (c₂ * (y 1) ^ 2 + 2 * m * y 1 * y 2 + c₂ * (y 2) ^ 2) +
        6 * (y 0 * y 1 * y 2) := by
    simp only [real_inner_euclidean3, shiftedControlledLagrangeField_zero,
      shiftedControlledLagrangeField_one, shiftedControlledLagrangeField_two, eqPt1_zero,
      eqPt1_one, eqPt1_two, hx0, hx1, hx2]; ring
  rw [hinner]; simp only [norm_sq_euclidean3] at hcub ⊢
  nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]

/-- **Repaired Proposition 3.3(i)** (shifted-feedback dynamical stabilization along $E_2$): when
$c_1 < 0$, $c_2 < 0$, and $m \in (-\sqrt{c_1 c_2}, \sqrt{c_1 c_2})$, the equilibrium
$e_2^m = (0, m, 0)^T$ is genuinely locally asymptotically stable
(`IsCaputoLocallyAsymptoticallyStable`) for `shiftedControlledLagrangeField c₁ c₂ (eqPt2 m)` for
all $q \in (0, 1)$. -/
theorem shifted_eqPt2_locallyAsymptoticallyStable {c₁ c₂ m q : ℝ}
    (hc₁ : c₁ < 0) (hc₂ : c₂ < 0)
    (hm : m ∈ Set.Ioo (-Real.sqrt (c₁ * c₂)) (Real.sqrt (c₁ * c₂)))
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsCaputoLocallyAsymptoticallyStable q (shiftedControlledLagrangeField c₁ c₂ (eqPt2 m))
      (eqPt2 m) := by
  refine shifted_eqPt23_locallyAsymptoticallyStable hc₁ hc₂ hm hq
    (shiftedControlledLagrangeField_self_eq_zero ((lagrangeField_eq_zero_iff _).mpr
      (Or.inl (Or.inr ⟨m, rfl⟩)))) fun x ↦ Or.inr ?_
  set y : EuclideanSpace ℝ (Fin 3) := x - eqPt2 m
  have hx0 : x 0 = y 0 := by simp [y]
  have hx1 : x 1 = m + y 1 := by simp [y]
  have hx2 : x 2 = y 2 := by simp [y]
  simp only [real_inner_euclidean3, shiftedControlledLagrangeField_zero,
    shiftedControlledLagrangeField_one, shiftedControlledLagrangeField_two, eqPt2_zero,
    eqPt2_one, eqPt2_two, hx0, hx1, hx2]
  linarith [show 2 * (y 0 * ((m + y 1) * y 2 + c₁ * y 0) + y 1 * (y 0 * y 2 + c₂ * y 1) +
    y 2 * (y 0 * (m + y 1) + c₂ * y 2)) =
    2 * (c₁ * (y 0) ^ 2 + 2 * m * y 0 * y 2 + c₂ * (y 2) ^ 2) +
      2 * c₂ * (y 1) ^ 2 + 6 * (y 0 * y 1 * y 2) by ring]

/-- **Repaired Proposition 3.3(i)** (shifted-feedback dynamical stabilization along $E_3$): when
$c_1 < 0$, $c_2 < 0$, and $m \in (-\sqrt{c_1 c_2}, \sqrt{c_1 c_2})$, the equilibrium
$e_3^m = (0, 0, m)^T$ is genuinely locally asymptotically stable
(`IsCaputoLocallyAsymptoticallyStable`) for `shiftedControlledLagrangeField c₁ c₂ (eqPt3 m)` for
all $q \in (0, 1)$. -/
theorem shifted_eqPt3_locallyAsymptoticallyStable {c₁ c₂ m q : ℝ}
    (hc₁ : c₁ < 0) (hc₂ : c₂ < 0)
    (hm : m ∈ Set.Ioo (-Real.sqrt (c₁ * c₂)) (Real.sqrt (c₁ * c₂)))
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsCaputoLocallyAsymptoticallyStable q (shiftedControlledLagrangeField c₁ c₂ (eqPt3 m))
      (eqPt3 m) := by
  refine shifted_eqPt23_locallyAsymptoticallyStable hc₁ hc₂ hm hq
    (shiftedControlledLagrangeField_self_eq_zero ((lagrangeField_eq_zero_iff _).mpr
      (Or.inr ⟨m, rfl⟩))) fun x ↦ Or.inl ?_
  set y : EuclideanSpace ℝ (Fin 3) := x - eqPt3 m
  have hx0 : x 0 = y 0 := by simp [y]
  have hx1 : x 1 = y 1 := by simp [y]
  have hx2 : x 2 = m + y 2 := by simp [y]
  simp only [real_inner_euclidean3, shiftedControlledLagrangeField_zero,
    shiftedControlledLagrangeField_one, shiftedControlledLagrangeField_two, eqPt3_zero,
    eqPt3_one, eqPt3_two, hx0, hx1, hx2]
  linarith [show 2 * (y 0 * (y 1 * (m + y 2) + c₁ * y 0) + y 1 * (y 0 * (m + y 2) + c₂ * y 1) +
    y 2 * (y 0 * y 1 + c₂ * y 2)) =
    2 * (c₁ * (y 0) ^ 2 + 2 * m * y 0 * y 1 + c₂ * (y 1) ^ 2) +
      2 * c₂ * (y 2) ^ 2 + 6 * (y 0 * y 1 * y 2) by ring]

/-- **Repaired Example 3.1** (shifted-feedback dynamical stabilization at $c_1 = -1.75$,
$c_2 = -2$, $m = 1.75$): $e_3^{1.75} = (0, 0, 1.75)^T$ is genuinely locally asymptotically stable
for `shiftedControlledLagrangeField (-1.75) (-2) (eqPt3 1.75)` for all $q \in (0, 1)$. -/
theorem shifted_example3_1_locallyAsymptoticallyStable {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsCaputoLocallyAsymptoticallyStable q
      (shiftedControlledLagrangeField (-1.75) (-2) (eqPt3 1.75)) (eqPt3 1.75) :=
  shifted_eqPt3_locallyAsymptoticallyStable (by norm_num) (by norm_num)
    ⟨by linarith [sqrt_three_point_five_gt], sqrt_three_point_five_gt⟩ hq

end Papers.arxiv_2211_11459
