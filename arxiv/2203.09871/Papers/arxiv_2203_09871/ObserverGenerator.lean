module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v2),
   https://arxiv.org/abs/2203.09871v2, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.ObserverDynamics

/-!
# Generator Characterization, Admissible Output `Q`, and Weak PDE Equation of the Observer

Second half of the operator-theoretic analysis of `generalObserverController`
(Eq. (4), `Theorem 3.2` and `Lemma 3.4`) of Paunonen and Humaloja (2022),
*On Robust Regulation of PDEs: from Abstract Methods to PDE Controllers* (`arXiv:2203.09871v2`):

- Complete characterization of $D(\mathcal{G}_1) \subseteq Z_0 \oplus_2 D(C_\Lambda)$, weak
  generator formula, and exact resolvent output identity (`generalObserver_generator_spec`,
  `generalObserver_generator_domain_le`).
- Construction of `generalObserverAdmissibleQ : AdmissibleControllerOutput` with
  `generalObserverQOp ≤ generalObserverAdmissibleQ.obsLambda` (`generalObserverQOp_le_obsLambda`).
- Mild-to-Volterra trajectory identification (`generalObserverController_mildState_eq_volterra`)
  and unconditional proof of the weak PDE observer integral equation (`generalObserver_mild_weak`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2203_09871

section GeneralObserverGenerator

variable {Z0 X U Y : Type*}
  [NormedAddCommGroup Z0] [InnerProductSpace ℂ Z0] [CompleteSpace Z0]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {sys : RegularLinearSystem X U Y}
  (stab : FeedbackStabilizable sys)
  (G1 : Z0 →L[ℂ] Z0)
  (G2 : Y →L[ℂ] Z0)
  (K1 : Z0 →L[ℂ] U)
  (K2 : X →L[ℂ] U)

private theorem complexGenerator_tendsto {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (S : TauCeti.Semigroups.StronglyContinuousSemigroup V)
    (hS : S.IsComplexLinear) (x : (S.complexGenerator hS).domain) :
    Tendsto (fun h : ℝ ↦ (1 / h) • (S.realOperator h (x : V) - (x : V)))
      (nhdsWithin 0 (Ioi 0)) (nhds (S.complexGenerator hS x)) := by
  have hxDom : (x : V) ∈ S.complexDomain hS := by
    rw [← S.complexGenerator_domain hS]; exact x.2
  have hxS : (x : V) ∈ S.domain := (S.mem_complexDomain_iff hS _).mp hxDom
  have hxG : (x : V) ∈ S.generator.domain := by rw [S.generator_domain]; exact hxS
  have hlim_eq : S.complexGenerator hS x =
      S.generator ⟨(⟨(x : V), hxS⟩ : S.domain), S.generator_domain.symm ▸ hxS⟩ :=
    S.complexGenerator_apply hS x
  rw [hlim_eq]
  exact S.generator_tendsto ⟨(x : V), hxS⟩

private theorem tendsto_inner_left_nhds {E α : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {l : Filter α} {f : α → E} {e0 : E} (w : E)
    (hf : Tendsto f l (nhds e0)) :
    Tendsto (fun h ↦ ⟪f h, w⟫_ℂ) l (nhds ⟪e0, w⟫_ℂ) := by
  rw [← innerLeftCLM_apply w e0]
  exact (((innerLeftCLM w).continuous.tendsto e0).comp hf).congr fun h ↦
    innerLeftCLM_apply w (f h)

private theorem norm_clm_semigroup_l2_unit {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup V} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (L_op : V →L[ℂ] W) (v0 : V) :
    (∫ t in Ioc (0 : ℝ) 1, ‖L_op (S.realOperator t v0)‖ ^ 2) ≤
      (‖L_op‖ * (M * Real.exp (max ω 0 * 1))) ^ 2 * ‖v0‖ ^ 2 := by
  let B1 : ℝ := M * Real.exp (max ω 0 * 1)
  have hm : (∫ t in Ioc (0 : ℝ) 1, ‖L_op (S.realOperator t v0)‖ ^ 2) ≤
      ∫ (_ : ℝ) in Ioc (0 : ℝ) 1, (‖L_op‖ * B1 * ‖v0‖) ^ 2 := by
    refine integral_mono_ae
      (((((L_op.continuous.comp (S.continuous_realOperator_apply v0)).norm.pow 2
        ).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 : ‖S.realOperator t v0‖ ≤ B1 * ‖v0‖ :=
      ((S.realOperator t).le_opNorm v0).trans
        (mul_le_mul_of_nonneg_right
          (hb.norm_le_mul_exp_max_zero_mul_of_le ht.1.le ht.2) (norm_nonneg v0))
    have hop : ‖L_op (S.realOperator t v0)‖ ≤ ‖L_op‖ * B1 * ‖v0‖ :=
      (L_op.le_opNorm _).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg L_op))
    exact pow_le_pow_left₀ (norm_nonneg _) hop 2
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul, mul_pow] at hm
  exact hm

private theorem continuousOn_Ici_primitive {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : ℝ → W}
    (hf_int : ∀ T : ℝ, 0 ≤ T → IntegrableOn f (Ioc 0 T) volume) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in Ioc 0 t, f s) (Ici 0) := by
  intro t0 ht0
  have ht0_nn : 0 ≤ t0 := ht0
  have hi_on : IntegrableOn f (uIcc 0 (t0 + 1)) volume := by
    rw [uIcc_of_le (by linarith), integrableOn_Icc_iff_integrableOn_Ioc]
    exact hf_int (t0 + 1) (by linarith)
  have hc := intervalIntegral.continuousOn_primitive_interval hi_on
  rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ t0 + 1)] at hc
  have hc' : ContinuousOn (fun t : ℝ ↦ ∫ s in Ioc 0 t, f s) (Icc 0 (t0 + 1)) :=
    hc.congr fun t ht ↦ (intervalIntegral.integral_of_le ht.1).symm
  exact (hc' t0 ⟨ht0_nn, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (t0 + 1), isOpen_Iio, mem_Iio.mpr (lt_add_one t0),
      fun t ht ↦ ⟨ht.2, (mem_Iio.mp ht.1).le⟩⟩)

private theorem mem_obsLambda_of_mem_outputInjectionGenerator {x : X}
    (hx : x ∈ stab.outputInjectionGenerator.domain) :
    x ∈ sys.obsLambda.domain :=
  stab.outputInjection_domain_le_obsLambda hx

private def obsLambdaResolventAL (lam : ℂ) (w : X) : Y :=
  @dite Y (lam ∈ LinearPMap.resolventSet stab.outputInjectionGenerator)
    (Classical.propDecidable _)
    (fun hlam ↦ sys.obsLambda ⟨LinearPMap.resolvent stab.outputInjectionGenerator lam w,
      mem_obsLambda_of_mem_outputInjectionGenerator stab
        (LinearPMap.resolvent_mem_domain hlam w)⟩)
    (fun _ ↦ 0)

private theorem obsLambdaResolventAL_of_mem {lam : ℂ}
    (hlam : lam ∈ LinearPMap.resolventSet stab.outputInjectionGenerator) (w : X) :
    obsLambdaResolventAL stab lam w =
      sys.obsLambda ⟨LinearPMap.resolvent stab.outputInjectionGenerator lam w,
        mem_obsLambda_of_mem_outputInjectionGenerator stab
          (LinearPMap.resolvent_mem_domain hlam w)⟩ :=
  dite_eq_left_of_eq_true (eq_true hlam)

/-- Uniqueness of weak plant trajectories: any continuous $x : [0, \infty) \to X$ satisfying the
weak integral identity with control $u \in L^2_{\mathrm{loc}}$ and distributed forcing
$f \in L^2_{\mathrm{loc}}$ agrees with $T(t) x_0 + \Phi_t u + \int_0^t T(t - r) f(r)\,dr$. -/
theorem weak_plant_eq_mild (sys : RegularLinearSystem X U Y)
    {x0 : X} {x : ℝ → X} {u : ℝ → U} {f : ℝ → X}
    (hx_cont : ContinuousOn x (Ici 0)) (hx0 : x 0 = x0)
    (hu : MemL2Loc u) (hf : MemL2Loc f)
    (hweak : ∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
      ⟪x t - x0, (phi : X)⟫_ℂ =
        ∫ s in Ioc 0 t,
          (⟪x s, sys.generator.adjoint phi⟫_ℂ + ⟪u s, sys.controlAdj phi⟫_ℂ +
            ⟪f s, (phi : X)⟫_ℂ))
    {t : ℝ} (ht : 0 ≤ t) :
    x t = sys.semigroup.realOperator t x0 + sys.controlChannel.inputMap t u +
      ∫ r in Ioc 0 t, sys.semigroup.realOperator (t - r) (f r) := by
  let xm : ℝ → X := fun τ ↦
    sys.semigroup.realOperator τ x0 + sys.controlChannel.inputMap τ u +
      duhamelIntegral sys.semigroup f τ
  have hxm_cont : ContinuousOn xm (Ici 0) :=
    ((sys.semigroup.realOperator_continuousOn_Ici x0).add
      (sys.controlChannel.inputMap_continuousOn hu)).add
      (duhamelIntegral_continuousOn sys.semigroup hf)
  have hxm0 : x 0 - xm 0 = 0 := by
    dsimp [xm]
    rw [hx0, sys.semigroup.realOperator_zero, ContinuousLinearMap.id_apply,
      sys.controlChannel.inputMap_zero_time, duhamelIntegral_zero_time, add_zero, add_zero,
      sub_self]
  have hdiff_zero := weak_solution_eq_duhamel (z0 := 0) sys.semigroup sys.isComplexLinear
    (hx_cont.sub hxm_cont) hxm0 (MemL2Loc.zero : MemL2Loc 0) (fun s phi hs ↦ by
      have hw_x := hweak s phi hs
      dsimp only [Pi.sub_apply, RegularLinearSystem.generator_def] at hw_x ⊢
      have hw_in := sys.controlChannel.inputMap_weak hu s phi hs
      rw [sys.controlChannel_adj_eq] at hw_in
      have hw_du := duhamelIntegral_weak sys.semigroup sys.isComplexLinear hf s phi hs
      have hw_x0 := realOperator_weak sys.semigroup sys.isComplexLinear x0 s phi hs
      have hlhs : (x s - xm s) - 0 =
          (x s - x0) - (sys.semigroup.realOperator s x0 - x0) -
            sys.controlChannel.inputMap s u - duhamelIntegral sys.semigroup f s := by
        dsimp [xm]; abel
      rw [hlhs, inner_sub_left, inner_sub_left, inner_sub_left, hw_x, hw_x0, hw_in, hw_du]
      have hix_raw : IntegrableOn x (Ioc 0 s) volume :=
        ((hx_cont.mono (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have his0_raw : IntegrableOn (fun r ↦ sys.semigroup.realOperator r x0) (Ioc 0 s) volume :=
        (((sys.semigroup.realOperator_continuousOn_Ici x0).mono
          (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hisin_raw : IntegrableOn (fun r ↦ sys.controlChannel.inputMap r u) (Ioc 0 s) volume :=
        (((sys.controlChannel.inputMap_continuousOn hu).mono
          (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hisdu_raw : IntegrableOn (duhamelIntegral sys.semigroup f) (Ioc 0 s) volume :=
        (((duhamelIntegral_continuousOn sys.semigroup hf).mono
          (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hi_x := integrable_inner_left hix_raw (sys.generator.adjoint phi)
      have hi_u := integrable_inner_left (hu.integrableOn hs) (sys.controlAdj phi)
      have hi_f := integrable_inner_left (hf.integrableOn hs) (phi : X)
      have hi_s0 := integrable_inner_left his0_raw (sys.generator.adjoint phi)
      have hi_sin := integrable_inner_left hisin_raw (sys.generator.adjoint phi)
      have hi_sdu := integrable_inner_left hisdu_raw (sys.generator.adjoint phi)
      dsimp only [RegularLinearSystem.generator_def] at hi_x hi_s0 hi_sin hi_sdu
      rw [integral_add3 hi_x hi_u hi_f, integral_add hi_sin hi_u, integral_add hi_sdu hi_f]
      have heq_A : (fun r ↦ ⟪x r - xm r,
            (sys.semigroup.complexGenerator sys.isComplexLinear).adjoint phi⟫_ℂ +
          ⟪(0 : ℝ → X) r, (phi : X)⟫_ℂ) =
          fun r ↦ ((⟪x r, (sys.semigroup.complexGenerator sys.isComplexLinear).adjoint phi⟫_ℂ -
            ⟪sys.semigroup.realOperator r x0,
              (sys.semigroup.complexGenerator sys.isComplexLinear).adjoint phi⟫_ℂ) -
            ⟪sys.controlChannel.inputMap r u,
              (sys.semigroup.complexGenerator sys.isComplexLinear).adjoint phi⟫_ℂ) -
            ⟪duhamelIntegral sys.semigroup f r,
              (sys.semigroup.complexGenerator sys.isComplexLinear).adjoint phi⟫_ℂ :=
        funext fun r ↦ by
          dsimp [xm]
          simp only [inner_zero_left, add_zero, inner_sub_left, inner_add_left]
          ring
      conv_rhs => rw [setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ congrFun heq_A r]
      rw [integral_sub4 hi_x hi_s0 hi_sin hi_sdu]
      ring) ht
  dsimp only [Pi.sub_apply, xm, duhamelIntegral_def] at hdiff_zero
  have hdu0 : (∫ r in Ioc 0 t, sys.semigroup.realOperator (t - r) ((0 : ℝ → X) r)) = 0 := by
    simp only [Pi.zero_apply, map_zero, integral_zero]
  rw [map_zero, zero_add, hdu0] at hdiff_zero
  exact sub_eq_zero.mp hdiff_zero

/-- Resolvent-shifting lemma for weak step equations $\langle \delta, \phi \rangle =
\langle \bar{x}, A^* \phi \rangle + \langle \bar{u}, B^* \phi \rangle + \langle L \bar{y}, \phi
\rangle$: proves $\bar{x} \in D(C_\Lambda)$ and expresses $C_\Lambda \bar{x} + D \bar{u}$ via
$R(\lambda, A_L)$ and $P_L(\lambda)$ for every $\lambda \in \rho(A_L)$. -/
private theorem weak_step_obsLambda_and_PL
    {x_bar delta : X} {u_bar : U} {y_bar : Y}
    (hstep : ∀ phi : sys.generator.adjoint.domain,
      ⟪delta, (phi : X)⟫_ℂ =
        ⟪x_bar, sys.generator.adjoint phi⟫_ℂ + ⟪u_bar, sys.controlAdj phi⟫_ℂ +
          ⟪stab.L y_bar, (phi : X)⟫_ℂ) :
    ∃ hx : x_bar ∈ sys.obsLambda.domain,
      (y_bar = sys.obsLambda ⟨x_bar, hx⟩ + sys.feedthrough u_bar →
        ∀ {lam : ℂ} (hlam : lam ∈ LinearPMap.resolventSet stab.outputInjectionGenerator),
          y_bar =
            sys.obsLambda ⟨LinearPMap.resolvent stab.outputInjectionGenerator lam
                (lam • x_bar - delta),
              stab.outputInjection_domain_le_obsLambda
                (LinearPMap.resolvent_mem_domain hlam _)⟩ +
              stab.transferFunPL lam u_bar) := by
  obtain ⟨ωA, MA, hbA⟩ := sys.semigroup.existsGrowthBound
  let r0 : ℝ := max ωA 0 + 1
  have hr0_re : ωA < ((r0 : ℂ)).re := by simp [r0]; linarith [le_max_left ωA 0]
  have hr0_res : (r0 : ℂ) ∈ LinearPMap.resolventSet sys.generator :=
    sys.semigroup.mem_resolventSet_complexGenerator sys.isComplexLinear hbA hr0_re
  let w0 : X := LinearPMap.resolvent sys.generator (r0 : ℂ)
    ((r0 : ℂ) • x_bar - delta + stab.L y_bar)
  have hw0_domA : w0 ∈ sys.generator.domain := LinearPMap.resolvent_mem_domain hr0_res _
  have hw0_eq : (r0 : ℂ) • w0 - sys.generator ⟨w0, hw0_domA⟩ =
      (r0 : ℂ) • x_bar - delta + stab.L y_bar := by
    dsimp only [w0]; rw [LinearPMap.apply_resolvent hr0_res]; abel
  obtain ⟨hx_diff, _⟩ := sys.transferOp_spec hr0_res u_bar (x_bar - w0) (fun phi ↦ by
    have hadj := congrArg (starRingEnd ℂ)
      (LinearPMap.adjoint_isFormalAdjoint sys.dense_domain phi ⟨w0, hw0_domA⟩)
    simp only [inner_conj_symm] at hadj
    have hin := congrArg (fun z ↦ ⟪z, (phi : X)⟫_ℂ) hw0_eq
    simp only [inner_sub_left, inner_add_left, inner_smul_left] at hin
    rw [← hadj, hstep phi] at hin
    rw [inner_sub_left, inner_sub_left]
    dsimp only [RegularLinearSystem.generator_def] at hin ⊢; linear_combination -hin)
  have hx : x_bar ∈ sys.obsLambda.domain := by
    rw [show x_bar = (x_bar - w0) + w0 from (sub_add_cancel x_bar w0).symm]
    exact sys.obsLambda.domain.add_mem hx_diff (sys.domain_le_obsLambda hw0_domA)
  refine ⟨hx, fun hy_eq {lam} hlam ↦ ?_⟩
  let q_lam : X := LinearPMap.resolvent stab.outputInjectionGenerator lam (lam • x_bar - delta)
  have hq_domL : q_lam ∈ stab.outputInjectionGenerator.domain :=
    LinearPMap.resolvent_mem_domain hlam _
  have hq_domC : q_lam ∈ sys.obsLambda.domain := stab.outputInjection_domain_le_obsLambda hq_domL
  have hq_eq : lam • q_lam - stab.outputInjectionGenerator ⟨q_lam, hq_domL⟩ =
      lam • x_bar - delta := by dsimp only [q_lam]; rw [LinearPMap.apply_resolvent hlam]; abel
  have hx_sub_dom : x_bar - q_lam ∈ sys.obsLambda.domain :=
    sys.obsLambda.domain.sub_mem hx hq_domC
  have hobs_sub : sys.obsLambda ⟨x_bar - q_lam, hx_sub_dom⟩ =
      sys.obsLambda ⟨x_bar, hx⟩ - sys.obsLambda ⟨q_lam, hq_domC⟩ :=
    sys.obsLambda.map_sub ⟨x_bar, hx⟩ ⟨q_lam, hq_domC⟩
  have hPL := stab.transferFunPL_spec hlam u_bar (x_bar - q_lam) hx_sub_dom (fun phi ↦ by
    have hweak_q := stab.outputInjection_generator_weak ⟨q_lam, hq_domL⟩ phi
    dsimp only at hweak_q
    have hin := congrArg (fun z ↦ ⟪z, (phi : X)⟫_ℂ) hq_eq
    simp only [inner_sub_left, inner_smul_left] at hin
    rw [hweak_q, hstep phi, hy_eq,
      show (⟨q_lam, _⟩ : sys.obsLambda.domain) = ⟨q_lam, hq_domC⟩ from rfl] at hin
    rw [hobs_sub, inner_sub_left, inner_sub_left,
      show sys.obsLambda ⟨x_bar, hx⟩ - sys.obsLambda ⟨q_lam, hq_domC⟩ + sys.feedthrough u_bar =
        (sys.obsLambda ⟨x_bar, hx⟩ + sys.feedthrough u_bar) - sys.obsLambda ⟨q_lam, hq_domC⟩
        by abel, map_sub, inner_sub_left]
    dsimp only [RegularLinearSystem.generator_def] at hin ⊢; linear_combination -hin)
  rw [hobs_sub] at hPL; rw [hy_eq, hPL]; abel

private theorem exists_obsLambda_resolvent_clm
    {lam : ℂ} (hlam : lam ∈ LinearPMap.resolventSet stab.outputInjectionGenerator) :
    ∃ CL_lam : X →L[ℂ] Y, ∀ w : X,
      CL_lam w = sys.obsLambda ⟨LinearPMap.resolvent stab.outputInjectionGenerator lam w,
        stab.outputInjection_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hlam w)⟩ := by
  obtain ⟨C_gr, hC_nn, hgr⟩ := stab.obsLambda_graph_bound_on_outputInjectionDomain
  let R_lam := LinearPMap.resolvent stab.outputInjectionGenerator lam
  let B_norm : ℝ := C_gr * (‖R_lam‖ + ‖lam‖ * ‖R_lam‖ + 1)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun w ↦ sys.obsLambda ⟨R_lam w,
        stab.outputInjection_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hlam w)⟩
      map_add' := fun w1 w2 ↦ by
        rw [show (⟨R_lam (w1 + w2), _⟩ : sys.obsLambda.domain) = ⟨R_lam w1, _⟩ + ⟨R_lam w2, _⟩
          from Subtype.ext (map_add R_lam w1 w2), sys.obsLambda.map_add]
      map_smul' := fun c w ↦ by
        rw [show (⟨R_lam (c • w), _⟩ : sys.obsLambda.domain) = c • ⟨R_lam w, _⟩
          from Subtype.ext (map_smul R_lam c w), sys.obsLambda.map_smul]; rfl }
    B_norm (fun w ↦ by
      have hgen_R : stab.outputInjectionGenerator
          ⟨R_lam w, LinearPMap.resolvent_mem_domain hlam w⟩ = lam • R_lam w - w :=
        LinearPMap.apply_resolvent hlam w
      have hgr_w : ‖sys.obsLambda ⟨R_lam w,
            stab.outputInjection_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hlam w)⟩‖ ≤
          C_gr * (‖R_lam w‖ +
            ‖stab.outputInjectionGenerator ⟨R_lam w, LinearPMap.resolvent_mem_domain hlam w⟩‖) :=
        hgr ⟨R_lam w, LinearPMap.resolvent_mem_domain hlam w⟩
      calc ‖sys.obsLambda ⟨R_lam w, _⟩‖
          ≤ C_gr * (‖R_lam w‖ + ‖stab.outputInjectionGenerator ⟨R_lam w, _⟩‖) := hgr_w
        _ ≤ C_gr * (‖R_lam‖ * ‖w‖ + (‖lam‖ * ‖R_lam‖ * ‖w‖ + ‖w‖)) := by
            rw [hgen_R]
            refine mul_le_mul_of_nonneg_left (add_le_add (R_lam.le_opNorm w) ?_) hC_nn
            refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
            rw [norm_smul, mul_assoc]
            exact mul_le_mul_of_nonneg_left (R_lam.le_opNorm w) (norm_nonneg lam)
        _ = B_norm * ‖w‖ := by dsimp [B_norm]; ring), fun _ ↦ rfl⟩

/-- Domain inclusion $D(\mathcal{G}_1) \subseteq Z_0 \oplus_2 D(C_\Lambda)$, weak generator action,
and exact resolvent output identity for `generalObserverController`. -/
theorem generalObserver_generator_spec
    (z : (generalObserverController stab G1 G2 K1 K2).generator.domain) :
    ∃ hx : (WithLp.ofLp (z : GeneralObserverSpace Z0 X)).2 ∈ sys.obsLambda.domain,
      (WithLp.ofLp ((generalObserverController stab G1 G2 K1 K2).generator z :
          GeneralObserverSpace Z0 X)).1 =
        G1 (WithLp.ofLp (z : GeneralObserverSpace Z0 X)).1 ∧
      (∀ phi : sys.generator.adjoint.domain,
        ⟪(WithLp.ofLp ((generalObserverController stab G1 G2 K1 K2).generator z :
            GeneralObserverSpace Z0 X)).2, (phi : X)⟫_ℂ =
          ⟪(WithLp.ofLp (z : GeneralObserverSpace Z0 X)).2, sys.generator.adjoint phi⟫_ℂ +
            ⟪K1 (WithLp.ofLp (z : GeneralObserverSpace Z0 X)).1 +
              K2 (WithLp.ofLp (z : GeneralObserverSpace Z0 X)).2, sys.controlAdj phi⟫_ℂ +
            ⟪stab.L (sys.obsLambda ⟨(WithLp.ofLp (z : GeneralObserverSpace Z0 X)).2, hx⟩ +
              sys.feedthrough (K1 (WithLp.ofLp (z : GeneralObserverSpace Z0 X)).1 +
                K2 (WithLp.ofLp (z : GeneralObserverSpace Z0 X)).2)), (phi : X)⟫_ℂ) ∧
      ∀ {lam : ℂ} (hlam : lam ∈ LinearPMap.resolventSet stab.outputInjectionGenerator),
        sys.obsLambda ⟨(WithLp.ofLp (z : GeneralObserverSpace Z0 X)).2, hx⟩ +
            sys.feedthrough (K1 (WithLp.ofLp (z : GeneralObserverSpace Z0 X)).1 +
              K2 (WithLp.ofLp (z : GeneralObserverSpace Z0 X)).2) =
          sys.obsLambda ⟨LinearPMap.resolvent stab.outputInjectionGenerator lam
              (lam • (WithLp.ofLp (z : GeneralObserverSpace Z0 X)).2 -
                (WithLp.ofLp ((generalObserverController stab G1 G2 K1 K2).generator z :
                  GeneralObserverSpace Z0 X)).2),
            stab.outputInjection_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hlam _)⟩ +
            stab.transferFunPL lam (K1 (WithLp.ofLp (z : GeneralObserverSpace Z0 X)).1 +
              K2 (WithLp.ofLp (z : GeneralObserverSpace Z0 X)).2) := by
  let ctrl := generalObserverController stab G1 G2 K1 K2
  let z0 : GeneralObserverSpace Z0 X := (z : GeneralObserverSpace Z0 X)
  let v : GeneralObserverSpace Z0 X := ctrl.generator z
  let z1_0 : Z0 := (WithLp.ofLp z0).1
  let xhat_0 : X := (WithLp.ofLp z0).2
  let v1 : Z0 := (WithLp.ofLp v).1
  let v2 : X := (WithLp.ofLp v).2
  let u0 : U := K1 z1_0 + K2 xhat_0
  have hquot_z := complexGenerator_tendsto ctrl.semigroup ctrl.isComplexLinear z
  let z_orb := observerVolterraMap stab G1 G2 K1 K2 z0 0
  obtain ⟨hz_cont, hz0_orb, hu_l2, _, yhat, hyhat_l2, hyhat_ae, hweak_orb⟩ :=
    observerVolterra_obs_weak stab G1 G2 K1 K2 z0 (MemL2Loc.zero : MemL2Loc 0)
  have hz_spec0 := observerVolterraMap_spec stab G1 G2 K1 K2 z0 (MemL2Loc.zero : MemL2Loc 0)
  have horb_eq : ∀ {t : ℝ}, 0 ≤ t → ctrl.semigroup.realOperator t z0 = z_orb t :=
    fun {t} ht ↦ generalObserverSemigroup_realOperator_apply stab G1 G2 K1 K2 ht z0
  have hv1_eq : v1 = G1 z1_0 := by
    let S_G1 := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (G1.restrictScalars ℝ)
    obtain ⟨hSG1_cl, hSG1_gen⟩ := ofBounded_complexLinear_and_generator G1
    have hz1_dom : z1_0 ∈ (S_G1.complexGenerator hSG1_cl).domain := by
      rw [hSG1_gen hSG1_cl]; trivial
    have hq_g1 : Tendsto (fun h : ℝ ↦ (1 / h) • (S_G1.realOperator h z1_0 - z1_0))
        (nhdsWithin 0 (Ioi 0)) (nhds (G1 z1_0)) := by
      have ht := complexGenerator_tendsto S_G1 hSG1_cl ⟨z1_0, hz1_dom⟩
      rwa [ofBounded_complexGenerator_apply G1 hSG1_cl] at ht
    have hq_fst : Tendsto (fun h : ℝ ↦ (1 / h) • (S_G1.realOperator h z1_0 - z1_0))
        (nhdsWithin 0 (Ioi 0)) (nhds v1) := by
      refine (((WithLp.fstL 2 ℂ Z0 X).restrictScalars ℝ).continuous.tendsto v |>.comp
        hquot_z).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh_gt : 0 < h)
      have hv_fst : (WithLp.ofLp (z_orb h)).1 = S_G1.realOperator h z1_0 := by
        have hv := congrArg (fun w ↦ (WithLp.ofLp w).1) (hz_spec0.2.2.1 h hh_gt.le)
        change (WithLp.ofLp (z_orb h)).1 = S_G1.realOperator h z1_0 +
          duhamelIntegral S_G1 (fun s ↦ G2 ((0 : ℝ → Y) s)) h at hv
        have hg0 : (fun s : ℝ ↦ G2 ((0 : ℝ → Y) s)) = fun _ ↦ (0 : Z0) := funext fun _ ↦ map_zero G2
        rwa [hg0, duhamelIntegral_zero_fun S_G1 hSG1_cl h, add_zero] at hv
      change (1 / h) • ((WithLp.ofLp (ctrl.semigroup.realOperator h z0)).1 - z1_0) = _
      rw [horb_eq hh_gt.le, hv_fst]
    exact tendsto_nhdsWithin_Ioi_unique hq_fst hq_g1
  let xhat := fun s ↦ (WithLp.ofLp (z_orb s)).2
  let u := fun s ↦ K1 (WithLp.ofLp (z_orb s)).1 + K2 (xhat s)
  let X_avg : ℝ → X := fun h ↦ (1 / h) • ∫ s in Ioc 0 h, xhat s
  let U_avg : ℝ → U := fun h ↦ (1 / h) • ∫ s in Ioc 0 h, u s
  let Y_avg : ℝ → Y := fun h ↦ (1 / h) • ∫ s in Ioc 0 h, yhat s
  let D_quot : ℝ → X := fun h ↦ (1 / h) • (xhat h - xhat_0)
  have hxhat_cont : ContinuousOn xhat (Ici 0) :=
    (WithLp.sndL 2 ℂ Z0 X).continuous.comp_continuousOn hz_cont
  have hu_cont : ContinuousOn u (Ici 0) :=
    (generalObserverOutputOp K1 K2).continuous.comp_continuousOn hz_cont
  have hxhat0 : xhat 0 = xhat_0 := congrArg (fun w ↦ (WithLp.ofLp w).2) hz0_orb
  have hX_lim : Tendsto X_avg (nhdsWithin 0 (Ioi 0)) (nhds xhat_0) := by
    simpa only [hxhat0] using tendsto_average_right_zero hxhat_cont
  have hU_lim : Tendsto U_avg (nhdsWithin 0 (Ioi 0)) (nhds u0) := by
    have h0 : u 0 = u0 := by dsimp [u, u0, xhat, xhat_0, z1_0, z_orb]; rw [hz0_orb]
    simpa only [h0] using tendsto_average_right_zero hu_cont
  have hD_lim : Tendsto D_quot (nhdsWithin 0 (Ioi 0)) (nhds v2) := by
    refine (((WithLp.sndL 2 ℂ Z0 X).restrictScalars ℝ).continuous.tendsto v |>.comp
      hquot_z).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh_gt : 0 < h)
    change (1 / h) • ((WithLp.ofLp (ctrl.semigroup.realOperator h z0)).2 - xhat_0) =
      (1 / h) • ((WithLp.ofLp (z_orb h)).2 - xhat_0)
    rw [horb_eq hh_gt.le]
  -- Mild state representation of `xhat` on `sys` for `traj_obs_integral`:
  have hxhat_sys_mild : ∀ {s : ℝ}, 0 ≤ s →
      xhat s = sys.semigroup.realOperator s xhat_0 + sys.controlChannel.inputMap s u +
        ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (stab.L (yhat r)) :=
    fun {s} hs ↦ weak_plant_eq_mild sys hxhat_cont hxhat0 hu_l2 (hyhat_l2.comp_clm stab.L)
      (fun t phi ht ↦ by simpa only [Pi.zero_apply, sub_zero] using hweak_orb t phi ht) hs
  -- Step equation for `(X_avg h, D_quot h, U_avg h, Y_avg h)` for every `h > 0`:
  have havg_PL : ∀ {h : ℝ}, 0 < h →
      (∀ phi : sys.generator.adjoint.domain,
        ⟪D_quot h, (phi : X)⟫_ℂ =
          ⟪X_avg h, sys.generator.adjoint phi⟫_ℂ + ⟪U_avg h, sys.controlAdj phi⟫_ℂ +
            ⟪stab.L (Y_avg h), (phi : X)⟫_ℂ) ∧
      ∀ {lam : ℂ} (hlam : lam ∈ LinearPMap.resolventSet stab.outputInjectionGenerator),
        Y_avg h =
          sys.obsLambda ⟨LinearPMap.resolvent stab.outputInjectionGenerator lam
              (lam • X_avg h - D_quot h),
            stab.outputInjection_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hlam _)⟩ +
            stab.transferFunPL lam (U_avg h) := by
    intro h hh_pos
    have hstep_h : ∀ phi : sys.generator.adjoint.domain,
        ⟪D_quot h, (phi : X)⟫_ℂ =
          ⟪X_avg h, sys.generator.adjoint phi⟫_ℂ + ⟪U_avg h, sys.controlAdj phi⟫_ℂ +
            ⟪stab.L (Y_avg h), (phi : X)⟫_ℂ := fun phi ↦ by
      have hw := hweak_orb h phi hh_pos.le
      simp only [Pi.zero_apply, sub_zero] at hw
      have hi_x : IntegrableOn xhat (Ioc 0 h) volume :=
        ((hxhat_cont.mono (Icc_subset_Ici_self : Icc 0 h ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hi_u : IntegrableOn u (Ioc 0 h) volume := hu_l2.integrableOn hh_pos.le
      have hi_y : IntegrableOn yhat (Ioc 0 h) volume := hyhat_l2.integrableOn hh_pos.le
      have hi_Ly : IntegrableOn (fun s ↦ stab.L (yhat s)) (Ioc 0 h) volume :=
        stab.L.integrable_comp hi_y
      have hc_x := inner_integral_left hi_x (sys.generator.adjoint phi)
      have hc_u := inner_integral_left hi_u (sys.controlAdj phi)
      have hc_y : ⟪stab.L (∫ s in Ioc 0 h, yhat s), (phi : X)⟫_ℂ =
          ∫ s in Ioc 0 h, ⟪stab.L (yhat s), (phi : X)⟫_ℂ := by
        rw [← stab.L.integral_comp_comm hi_y, inner_integral_left hi_Ly]
      dsimp only [D_quot, X_avg, U_avg, Y_avg]
      rw [← ofReal_smul_eq', ← ofReal_smul_eq', ← ofReal_smul_eq', ← ofReal_smul_eq',
        map_smul, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        hc_x, hc_u, hc_y, hw,
        integral_add3 (integrable_inner_left hi_x _) (integrable_inner_left hi_u _)
          (integrable_inner_left hi_Ly _)]
      ring
    obtain ⟨hx_avg, hPL_avg⟩ := weak_step_obsLambda_and_PL stab hstep_h
    refine ⟨hstep_h, fun {lam} hlam ↦ hPL_avg ?_ hlam⟩
    have hX_int_dom : (∫ s in Ioc 0 h, xhat s) ∈ sys.obsLambda.domain := by
      have h_inv : (h : ℂ) * ((1 / h : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_one_div_cancel hh_pos.ne'
      have heq : (∫ s in Ioc 0 h, xhat s) = (h : ℂ) • X_avg h := by
        dsimp only [X_avg]
        rw [← ofReal_smul_eq', smul_smul, h_inv, one_smul]
      rw [heq]; exact sys.obsLambda.domain.smul_mem (h : ℂ) hx_avg
    have hcongr_int : (∫ s in Ioc 0 h,
          (sys.semigroup.realOperator s xhat_0 + sys.controlChannel.inputMap s u +
            ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (stab.L (yhat r)))) =
        ∫ s in Ioc 0 h, xhat s :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hxhat_sys_mild hs.1.le).symm
    have hX_int_dom' : (∫ s in Ioc 0 h,
        (sys.semigroup.realOperator s xhat_0 + sys.controlChannel.inputMap s u +
          ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (stab.L (yhat r)))) ∈
        sys.obsLambda.domain := by
      rwa [hcongr_int]
    have hobs_int := sys.traj_obs_integral hh_pos.le hu_l2 (hyhat_l2.comp_clm stab.L) hyhat_l2
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hyhat_ae] with s hs_pos ⟨hx, hys⟩
        have hms := hxhat_sys_mild hs_pos.le
        have hx' : (sys.semigroup.realOperator s xhat_0 + sys.controlChannel.inputMap s u +
            ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (stab.L (yhat r))) ∈
            sys.obsLambda.domain := hms ▸ hx
        refine ⟨hx', ?_⟩
        exact hys.trans (congrArg (fun v ↦ v + sys.feedthrough (u s))
          (congrArg sys.obsLambda (Subtype.ext hms))))
      hX_int_dom'
    have hobs_X : sys.obsLambda ⟨∫ s in Ioc 0 h, xhat s, hX_int_dom⟩ +
        sys.feedthrough (∫ s in Ioc 0 h, u s) = ∫ s in Ioc 0 h, yhat s :=
      (congrArg (fun v ↦ v + sys.feedthrough (∫ s in Ioc 0 h, u s))
        (congrArg sys.obsLambda (Subtype.ext hcongr_int.symm))).trans hobs_int
    dsimp [Y_avg, X_avg, U_avg]
    have hsub_X : (⟨(1 / h) • ∫ s in Ioc 0 h, xhat s, hx_avg⟩ : sys.obsLambda.domain) =
        ((1 / h : ℝ) : ℂ) • ⟨∫ s in Ioc 0 h, xhat s, hX_int_dom⟩ :=
      Subtype.ext (ofReal_smul_eq' (1 / h) _).symm
    rw [← ofReal_smul_eq' (1 / h) (∫ s in Ioc 0 h, yhat s), ← hobs_X, smul_add,
      hsub_X, sys.obsLambda.map_smul, ← ofReal_smul_eq' (1 / h) (∫ s in Ioc 0 h, u s), map_smul]
  -- Pass `h → 0⁺` at `lam = 0 ∈ ρ(A_L)`:
  have h0_res : (0 : ℂ) ∈ LinearPMap.resolventSet stab.outputInjectionGenerator := by
    simpa using stab.imaginary_mem_resolventSet_outputInjection 0
  obtain ⟨CL_0, hCL_0⟩ := exists_obsLambda_resolvent_clm stab h0_res
  let y_star : Y := CL_0 (-v2) + stab.transferFunPL 0 u0
  have hY_lim : Tendsto Y_avg (nhdsWithin 0 (Ioi 0)) (nhds y_star) := by
    have h1 : Tendsto (fun h : ℝ ↦ CL_0 ((0 : ℂ) • X_avg h - D_quot h) +
        stab.transferFunPL 0 (U_avg h)) (nhdsWithin 0 (Ioi 0)) (nhds y_star) := by
      have hd : Tendsto (fun h : ℝ ↦ (0 : ℂ) • X_avg h - D_quot h)
          (nhdsWithin 0 (Ioi 0)) (nhds (-v2)) := by
        simpa only [zero_smul, zero_sub] using hD_lim.neg
      exact (CL_0.continuous.tendsto (-v2) |>.comp hd).add
        ((stab.transferFunPL 0).continuous.tendsto u0 |>.comp hU_lim)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh_pos
    rw [hCL_0, ← (havg_PL hh_pos).2 h0_res]
  -- For every `lam ∈ ρ(A_L)`, `y_star = C_Λ(R(lam, A_L)(lam • xhat_0 - v2)) + P_L(lam) u0`:
  have hy_star_lam :
      ∀ {lam : ℂ} (hlam : lam ∈ LinearPMap.resolventSet stab.outputInjectionGenerator),
        y_star =
          sys.obsLambda ⟨LinearPMap.resolvent stab.outputInjectionGenerator lam
              (lam • xhat_0 - v2),
            stab.outputInjection_domain_le_obsLambda (LinearPMap.resolvent_mem_domain hlam _)⟩ +
            stab.transferFunPL lam u0 := by
    intro lam hlam
    obtain ⟨CL_lam, hCL_lam⟩ := exists_obsLambda_resolvent_clm stab hlam
    have hlim_lam : Tendsto Y_avg (nhdsWithin 0 (Ioi 0))
        (nhds (CL_lam (lam • xhat_0 - v2) + stab.transferFunPL lam u0)) := by
      have hd : Tendsto (fun h : ℝ ↦ lam • X_avg h - D_quot h)
          (nhdsWithin 0 (Ioi 0)) (nhds (lam • xhat_0 - v2)) :=
        (hX_lim.const_smul lam).sub hD_lim
      refine ((CL_lam.continuous.tendsto _ |>.comp hd).add
        ((stab.transferFunPL lam).continuous.tendsto u0 |>.comp hU_lim)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh_pos
      dsimp only [Function.comp_apply]
      rw [hCL_lam, ← (havg_PL hh_pos).2 hlam]
    rw [← hCL_lam]
    exact tendsto_nhdsWithin_Ioi_unique hY_lim hlim_lam
  -- Pass `h → 0⁺` in the weak step equation:
  have hstep_0 : ∀ phi : sys.generator.adjoint.domain,
      ⟪v2, (phi : X)⟫_ℂ =
        ⟪xhat_0, sys.generator.adjoint phi⟫_ℂ + ⟪u0, sys.controlAdj phi⟫_ℂ +
          ⟪stab.L y_star, (phi : X)⟫_ℂ := fun phi ↦ by
    have hlhs := tendsto_inner_left_nhds (phi : X) hD_lim
    have hrhs := ((tendsto_inner_left_nhds (sys.generator.adjoint phi) hX_lim).add
      (tendsto_inner_left_nhds (sys.controlAdj phi) hU_lim)).add
      (tendsto_inner_left_nhds (phi : X) (stab.L.continuous.tendsto y_star |>.comp hY_lim))
    refine tendsto_nhdsWithin_Ioi_unique hlhs (hrhs.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with h hh_pos
    exact ((havg_PL hh_pos).1 phi).symm
  obtain ⟨hx0_dom, _⟩ := weak_step_obsLambda_and_PL stab hstep_0
  -- Send `r → +∞` in `hy_star_lam` to identify `y_star = C_Λ xhat_0 + D u0`:
  have hy_star_eq : y_star = sys.obsLambda ⟨xhat_0, hx0_dom⟩ + sys.feedthrough u0 := by
    obtain ⟨ωL, ML, hbL⟩ := stab.outputInjectionSemigroup.existsGrowthBound
    obtain ⟨C_gr, hC_nn, hgr⟩ := stab.obsLambda_graph_bound_on_outputInjectionDomain
    let R_Lbase : ℝ := 2 * (max ωL 0 + 1)
    have hlim_C : Tendsto (fun r : ℝ ↦
        obsLambdaResolventAL stab (r : ℂ) ((r : ℂ) • xhat_0))
        atTop (nhds (sys.obsLambda ⟨xhat_0, hx0_dom⟩)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨R0, hR0⟩ := stab.outputInjection_obsLambda_tendsto ⟨xhat_0, hx0_dom⟩ hε
      filter_upwards [eventually_ge_atTop (max R0 R_Lbase)] with r hr
      obtain ⟨hmem_r, _⟩ := stab.outputInjectionController.norm_yosidaId_le_of_growthBound hbL
        ((le_max_right _ _).trans hr)
      have hmem_r' : (r : ℂ) ∈ LinearPMap.resolventSet stab.outputInjectionGenerator := hmem_r
      have hsmul_sub : (⟨LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ)
            ((r : ℂ) • xhat_0),
          mem_obsLambda_of_mem_outputInjectionGenerator stab
            (LinearPMap.resolvent_mem_domain hmem_r' _)⟩ : sys.obsLambda.domain) =
          ⟨(r : ℂ) • LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ) xhat_0,
            sys.obsLambda.domain.smul_mem _
              (stab.outputInjection_domain_le_obsLambda
                (LinearPMap.resolvent_mem_domain hmem_r xhat_0))⟩ :=
        Subtype.ext (map_smul _ (r : ℂ) xhat_0)
      rw [obsLambdaResolventAL_of_mem stab hmem_r', dist_eq_norm, hsmul_sub]
      exact hR0 r ((le_max_left _ _).trans hr) hmem_r
    have hlim_v2 : Tendsto (fun r : ℝ ↦
        obsLambdaResolventAL stab (r : ℂ) v2) atTop (nhds 0) := by
      have hJ_v2 := tendsto_iff_norm_sub_tendsto_zero.mp
        (stab.outputInjectionController.tendsto_yosidaId v2)
      have hres_0 : Tendsto (fun r : ℝ ↦ (ML / (r - ωL)) * ‖v2‖) atTop (nhds 0) := by
        have h1 : Tendsto (fun r : ℝ ↦ r - ωL) atTop atTop :=
          tendsto_atTop_add_const_right atTop (-ωL) tendsto_id
        have h2 : Tendsto (fun r : ℝ ↦ ML * (r - ωL)⁻¹ * ‖v2‖) atTop (nhds 0) := by
          simpa only [Function.comp_apply, mul_zero, zero_mul] using
            ((tendsto_inv_atTop_zero.comp h1).const_mul ML).mul_const ‖v2‖
        exact h2.congr fun r ↦ by rw [div_eq_mul_inv]
      have hdom0 : Tendsto (fun r : ℝ ↦
          C_gr * ((ML / (r - ωL)) * ‖v2‖ +
            ‖stab.outputInjectionController.yosidaId r v2 - v2‖))
          atTop (nhds 0) := by
        simpa using (hres_0.add hJ_v2).const_mul C_gr
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom0)
      filter_upwards [eventually_ge_atTop R_Lbase] with r hr
      obtain ⟨hmem_r, _⟩ := stab.outputInjectionController.norm_yosidaId_le_of_growthBound hbL hr
      have hmem_r' : (r : ℂ) ∈ LinearPMap.resolventSet stab.outputInjectionGenerator := hmem_r
      rw [obsLambdaResolventAL_of_mem stab hmem_r']
      have hω_lt : ωL < ((r : ℂ)).re := by
        simp only [ofReal_re]; dsimp [R_Lbase] at hr
        linarith [le_max_left ωL 0, le_max_right ωL 0]
      have hnorm_res := stab.outputInjectionSemigroup.norm_resolvent_complexGenerator_le
        stab.outputInjection_isComplexLinear hbL hω_lt
      simp only [ofReal_re] at hnorm_res
      have hgen_R : stab.outputInjectionGenerator
          ⟨LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ) v2,
            LinearPMap.resolvent_mem_domain hmem_r' v2⟩ =
          stab.outputInjectionController.yosidaId r v2 - v2 := by
        rw [LinearPMap.apply_resolvent hmem_r' v2]; rfl
      have hgr_r : ‖sys.obsLambda ⟨LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ) v2,
            mem_obsLambda_of_mem_outputInjectionGenerator stab
              (LinearPMap.resolvent_mem_domain hmem_r' v2)⟩‖ ≤
          C_gr * (‖LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ) v2‖ +
            ‖stab.outputInjectionGenerator
              ⟨LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ) v2,
                LinearPMap.resolvent_mem_domain hmem_r' v2⟩‖) :=
        hgr ⟨LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ) v2,
          LinearPMap.resolvent_mem_domain hmem_r' v2⟩
      calc ‖sys.obsLambda ⟨LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ) v2, _⟩‖
          ≤ C_gr * (‖LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ) v2‖ +
              ‖stab.outputInjectionGenerator
                ⟨LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ) v2,
                  LinearPMap.resolvent_mem_domain hmem_r' v2⟩‖) := hgr_r
        _ ≤ C_gr * ((ML / (r - ωL)) * ‖v2‖ +
              ‖stab.outputInjectionController.yosidaId r v2 - v2‖) := by
            rw [hgen_R]
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC_nn
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hnorm_res (norm_nonneg v2))
    have hsum_lim : Tendsto (fun _ : ℝ ↦ y_star) atTop
        (nhds (sys.obsLambda ⟨xhat_0, hx0_dom⟩ + sys.feedthrough u0)) := by
      have hrhs_lim : Tendsto _ atTop
          (nhds (sys.obsLambda ⟨xhat_0, hx0_dom⟩ - 0 + sys.feedthrough u0)) :=
        (hlim_C.sub hlim_v2).add (stab.transferFunPL_tendsto u0)
      rw [sub_zero] at hrhs_lim
      refine hrhs_lim.congr' ?_
      filter_upwards [eventually_ge_atTop R_Lbase] with r hr
      obtain ⟨hmem_r, _⟩ := stab.outputInjectionController.norm_yosidaId_le_of_growthBound hbL hr
      have hmem_r' : (r : ℂ) ∈ LinearPMap.resolventSet stab.outputInjectionGenerator := hmem_r
      rw [obsLambdaResolventAL_of_mem stab hmem_r', obsLambdaResolventAL_of_mem stab hmem_r',
        hy_star_lam hmem_r']
      congr 1
      have hsub : (⟨LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ)
            ((r : ℂ) • xhat_0 - v2),
          stab.outputInjection_domain_le_obsLambda
            (LinearPMap.resolvent_mem_domain hmem_r' _)⟩ : sys.obsLambda.domain) =
          ⟨LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ) ((r : ℂ) • xhat_0),
            mem_obsLambda_of_mem_outputInjectionGenerator stab
              (LinearPMap.resolvent_mem_domain hmem_r' _)⟩ -
            ⟨LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ) v2,
              mem_obsLambda_of_mem_outputInjectionGenerator stab
                (LinearPMap.resolvent_mem_domain hmem_r' v2)⟩ :=
        Subtype.ext (map_sub _ _ _)
      rw [hsub, sys.obsLambda.map_sub]
    exact tendsto_nhds_unique tendsto_const_nhds hsum_lim
  refine ⟨hx0_dom, hv1_eq, fun phi ↦ ?_, fun {lam} hlam ↦ ?_⟩
  · rw [← hy_star_eq]; exact hstep_0 phi
  · rw [← hy_star_eq]; exact hy_star_lam hlam

/-- Domain inclusion $D(\mathcal{G}_1) \subseteq Z_0 \oplus_2 D(C_\Lambda)$. -/
theorem generalObserver_generator_domain_le :
    (generalObserverController stab G1 G2 K1 K2).generator.domain ≤ generalObserverObsDomain sys :=
  fun z hz ↦ (generalObserver_generator_spec stab G1 G2 K1 K2 ⟨z, hz⟩).1

theorem generalObserver_generator_domain_le_Q :
    (generalObserverController stab G1 G2 K1 K2).generator.domain ≤
      (generalObserverQOp sys K1 K2).domain :=
  generalObserver_generator_domain_le stab G1 G2 K1 K2

/-- Admissibility of $Q_{\mathrm{obs}}|_{D(\mathcal{G}_1)}$ for `generalObserverController`. -/
def generalObserverAdmissibleQ :
    AdmissibleControllerOutput (generalObserverController stab G1 G2 K1 K2)
      (WithLp 2 (U × Y)) where
  obsOp :=
    { toFun := fun z ↦
        generalObserverQOp sys K1 K2 ⟨(z : GeneralObserverSpace Z0 X),
          generalObserver_generator_domain_le_Q stab G1 G2 K1 K2 z.2⟩
      map_add' := fun z w ↦ (generalObserverQOp sys K1 K2).map_add
        ⟨(z : _), generalObserver_generator_domain_le_Q stab G1 G2 K1 K2 z.2⟩
        ⟨(w : _), generalObserver_generator_domain_le_Q stab G1 G2 K1 K2 w.2⟩
      map_smul' := fun c z ↦ (generalObserverQOp sys K1 K2).map_smul c
        ⟨(z : _), generalObserver_generator_domain_le_Q stab G1 G2 K1 K2 z.2⟩ }
  graph_bound := by
    let ctrl := generalObserverController stab G1 G2 K1 K2
    have h0_res : (0 : ℂ) ∈ LinearPMap.resolventSet stab.outputInjectionGenerator := by
      simpa using stab.imaginary_mem_resolventSet_outputInjection 0
    obtain ⟨C_grL, hCL_nn, hgrL⟩ := stab.obsLambda_graph_bound_on_outputInjectionDomain
    let C_v2 : ℝ := C_grL * (‖LinearPMap.resolvent stab.outputInjectionGenerator 0‖ + 1)
    let C_z : ℝ := (1 + ‖stab.transferFunPL 0 - sys.feedthrough‖) * ‖ctrl.outputOp‖
    refine ⟨max C_z C_v2, by positivity, fun z ↦ ?_⟩
    obtain ⟨hx, _, _, hPL0⟩ := generalObserver_generator_spec stab G1 G2 K1 K2 z
    have hC_eq : sys.obsLambda ⟨(WithLp.ofLp (z : GeneralObserverSpace Z0 X)).2, hx⟩ =
        sys.obsLambda ⟨LinearPMap.resolvent stab.outputInjectionGenerator 0
            (-(WithLp.ofLp (ctrl.generator z : GeneralObserverSpace Z0 X)).2),
          stab.outputInjection_domain_le_obsLambda (LinearPMap.resolvent_mem_domain h0_res _)⟩ +
          (stab.transferFunPL 0 - sys.feedthrough)
            (ctrl.outputOp (z : GeneralObserverSpace Z0 X)) := by
      have h0 := hPL0 h0_res
      dsimp only [ctrl] at h0 ⊢
      simp only [generalObserverController_outputOp, generalObserverOutputOp_apply] at h0 ⊢
      simp only [zero_smul, zero_sub, sub_apply] at h0 ⊢
      rw [eq_sub_of_add_eq h0, add_sub_assoc]
    have hnorm_C : ‖sys.obsLambda ⟨(WithLp.ofLp (z : GeneralObserverSpace Z0 X)).2, hx⟩‖ ≤
        C_v2 * ‖ctrl.generator z‖ +
          ‖stab.transferFunPL 0 - sys.feedthrough‖ * ‖ctrl.outputOp‖ *
            ‖(z : GeneralObserverSpace Z0 X)‖ := by
      rw [hC_eq]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · let v2 := (WithLp.ofLp (ctrl.generator z : GeneralObserverSpace Z0 X)).2
        have hgen_R0 : stab.outputInjectionGenerator
            ⟨LinearPMap.resolvent stab.outputInjectionGenerator 0 (-v2),
              LinearPMap.resolvent_mem_domain h0_res (-v2)⟩ = v2 := by
          rw [LinearPMap.apply_resolvent h0_res (-v2), zero_smul, zero_sub, neg_neg]
        let y0 : stab.outputInjectionGenerator.domain :=
          ⟨LinearPMap.resolvent stab.outputInjectionGenerator 0 (-v2),
            LinearPMap.resolvent_mem_domain h0_res (-v2)⟩
        have hgr_0 : ‖sys.obsLambda ⟨(y0 : X),
              stab.outputInjection_domain_le_obsLambda y0.2⟩‖ ≤
            C_grL * (‖(y0 : X)‖ + ‖stab.outputInjectionGenerator y0‖) := hgrL y0
        calc ‖sys.obsLambda ⟨LinearPMap.resolvent stab.outputInjectionGenerator 0 (-v2), _⟩‖
            ≤ C_grL * (‖(y0 : X)‖ + ‖stab.outputInjectionGenerator y0‖) := hgr_0
          _ ≤ C_grL * (‖LinearPMap.resolvent stab.outputInjectionGenerator 0‖ * ‖v2‖ + ‖v2‖) := by
              dsimp only [y0]
              rw [hgen_R0, map_neg, norm_neg]
              exact mul_le_mul_of_nonneg_left
                (add_le_add (ContinuousLinearMap.le_opNorm _ v2) le_rfl) hCL_nn
          _ = C_v2 * ‖v2‖ := by dsimp [C_v2]; ring
          _ ≤ C_v2 * ‖ctrl.generator z‖ :=
              mul_le_mul_of_nonneg_left (withLp2_norm_snd_le (ctrl.generator z)) (by positivity)
      · calc ‖(stab.transferFunPL 0 - sys.feedthrough)
              (ctrl.outputOp (z : GeneralObserverSpace Z0 X))‖
            ≤ ‖stab.transferFunPL 0 - sys.feedthrough‖ *
                (‖ctrl.outputOp‖ * ‖(z : GeneralObserverSpace Z0 X)‖) :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_left (ctrl.outputOp.le_opNorm _) (norm_nonneg _))
          _ = ‖stab.transferFunPL 0 - sys.feedthrough‖ * ‖ctrl.outputOp‖ *
                ‖(z : GeneralObserverSpace Z0 X)‖ := by ring
    change ‖generalObserverQOp sys K1 K2 ⟨(z : GeneralObserverSpace Z0 X),
        generalObserver_generator_domain_le_Q stab G1 G2 K1 K2 z.2⟩‖ ≤ _
    rw [generalObserverQOp_apply]
    refine (withLp2_norm_toLp_le _ _).trans ?_
    have hu_le := ctrl.outputOp.le_opNorm (z : GeneralObserverSpace Z0 X)
    change ‖K1 (WithLp.ofLp (z : GeneralObserverSpace Z0 X)).1 +
          K2 (WithLp.ofLp (z : GeneralObserverSpace Z0 X)).2‖ ≤ _ at hu_le
    change ‖K1 (WithLp.ofLp (z : GeneralObserverSpace Z0 X)).1 +
          K2 (WithLp.ofLp (z : GeneralObserverSpace Z0 X)).2‖ +
        ‖sys.obsLambda ⟨(WithLp.ofLp (z : GeneralObserverSpace Z0 X)).2, hx⟩‖ ≤ _
    calc ‖K1 (WithLp.ofLp (z : GeneralObserverSpace Z0 X)).1 +
            K2 (WithLp.ofLp (z : GeneralObserverSpace Z0 X)).2‖ +
          ‖sys.obsLambda ⟨(WithLp.ofLp (z : GeneralObserverSpace Z0 X)).2, hx⟩‖
        ≤ C_z * ‖(z : GeneralObserverSpace Z0 X)‖ + C_v2 * ‖ctrl.generator z‖ := by
          dsimp only [C_z]; linarith
      _ ≤ max C_z C_v2 * ‖(z : GeneralObserverSpace Z0 X)‖ + max C_z C_v2 * ‖ctrl.generator z‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      _ = max C_z C_v2 * (‖(z : GeneralObserverSpace Z0 X)‖ + ‖ctrl.generator z‖) := by ring
  admissible_unit := by
    let ctrl := generalObserverController stab G1 G2 K1 K2
    obtain ⟨ωc, Mc, hbc⟩ := ctrl.semigroup.existsGrowthBound
    obtain ⟨C_obs1, _, hunf1⟩ := observerVolterra_unforced_l2_unit stab G1 G2 K1 K2
    let B1 : ℝ := Mc * Real.exp (max ωc 0 * 1)
    have hB1_nn : 0 ≤ B1 := mul_nonneg (zero_le_one.trans hbc.one_le) (Real.exp_nonneg _)
    let C_adm : ℝ := Real.sqrt ((‖ctrl.outputOp‖ * B1) ^ 2 + 2 * C_obs1 ^ 2 +
      2 * (‖sys.feedthrough‖ * ‖ctrl.outputOp‖ * B1) ^ 2)
    refine ⟨C_adm, Real.sqrt_nonneg _, fun z0 ↦ ?_⟩
    have hC_sq : C_adm ^ 2 = (‖ctrl.outputOp‖ * B1) ^ 2 + 2 * C_obs1 ^ 2 +
        2 * (‖sys.feedthrough‖ * ‖ctrl.outputOp‖ * B1) ^ 2 := Real.sq_sqrt (by positivity)
    obtain ⟨_, _, _, _, yhat, hyhat_l2, hyhat_ae, _⟩ :=
      observerVolterra_obs_weak stab G1 G2 K1 K2 (z0 : _) (MemL2Loc.zero : MemL2Loc 0)
    have hyhat_b := hunf1 (z0 : _) hyhat_l2 hyhat_ae
    have hu_b := norm_clm_semigroup_l2_unit hbc ctrl.outputOp (z0 : _)
    have hDu_b : (∫ t in Ioc (0 : ℝ) 1,
          ‖sys.feedthrough (ctrl.outputOp (ctrl.semigroup.realOperator t (z0 : _)))‖ ^ 2) ≤
        (‖sys.feedthrough‖ * ‖ctrl.outputOp‖ * B1) ^ 2 *
          ‖(z0 : GeneralObserverSpace Z0 X)‖ ^ 2 :=
      (norm_clm_semigroup_l2_unit hbc (sys.feedthrough.comp ctrl.outputOp) (z0 : _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hB1_nn)
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) hB1_nn) 2)
          (sq_nonneg _))
    let f_u := fun t ↦ ‖ctrl.outputOp (ctrl.semigroup.realOperator t (z0 : _))‖ ^ 2
    let f_y := fun t ↦ 2 * ‖yhat t‖ ^ 2
    let f_d := fun t ↦
      2 * ‖sys.feedthrough (ctrl.outputOp (ctrl.semigroup.realOperator t (z0 : _)))‖ ^ 2
    have hi_u : IntegrableOn f_u (Ioc 0 1) volume :=
      ((((ctrl.outputOp.continuous.comp (ctrl.semigroup.continuous_realOperator_apply (z0 : _)
        )).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self)
    have hi_y : IntegrableOn f_y (Ioc 0 1) volume :=
      (hyhat_l2.integrableOn_norm_sq zero_le_one).const_mul 2
    have hi_d : IntegrableOn f_d (Ioc 0 1) volume :=
      (((((sys.feedthrough.comp ctrl.outputOp).continuous.comp
        (ctrl.semigroup.continuous_realOperator_apply (z0 : _))).norm.pow 2
        ).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).const_mul 2
    have h0_res : (0 : ℂ) ∈ LinearPMap.resolventSet stab.outputInjectionGenerator := by
      simpa using stab.imaginary_mem_resolventSet_outputInjection 0
    obtain ⟨CL_0, hCL_0⟩ := exists_obsLambda_resolvent_clm stab h0_res
    have hcont_orb : Continuous (fun t : ℝ ↦
        generalObserverQOp sys K1 K2 ⟨ctrl.semigroup.realOperator t (z0 : _),
          generalObserver_generator_domain_le_Q stab G1 G2 K1 K2
            (ctrl.domain_invariant t z0)⟩) := by
      have hc1 := ctrl.semigroup.continuous_realOperator_apply (z0 : _)
      have hc2 := ctrl.semigroup.continuous_realOperator_apply (ctrl.generator z0)
      let f_u1 : ℝ → U := fun t ↦ ctrl.outputOp (ctrl.semigroup.realOperator t (z0 : _))
      let f_y2 : ℝ → Y := fun t ↦
        CL_0 (-(WithLp.ofLp (ctrl.semigroup.realOperator t (ctrl.generator z0))).2) +
          (stab.transferFunPL 0 - sys.feedthrough) (f_u1 t)
      have hc_u1 : Continuous f_u1 := ctrl.outputOp.continuous.comp hc1
      have hc_y2 : Continuous f_y2 :=
        (CL_0.continuous.comp ((WithLp.sndL 2 ℂ Z0 X).continuous.comp hc2).neg).add
          ((stab.transferFunPL 0 - sys.feedthrough).continuous.comp hc_u1)
      refine ((WithLp.prodContinuousLinearEquiv 2 ℂ U Y).symm.continuous.comp
        (hc_u1.prodMk hc_y2)).congr fun t ↦ ?_
      apply WithLp.ofLp_injective
      refine Prod.ext rfl ?_
      change f_y2 t = sys.obsLambda ⟨(WithLp.ofLp (ctrl.semigroup.realOperator t (z0 : _))).2,
        generalObserver_generator_domain_le stab G1 G2 K1 K2 (ctrl.domain_invariant t z0)⟩
      dsimp only [f_y2, f_u1]; rw [hCL_0]
      obtain ⟨_, _, _, hPL_t⟩ := generalObserver_generator_spec stab G1 G2 K1 K2
        ⟨ctrl.semigroup.realOperator t (z0 : _), ctrl.domain_invariant t z0⟩
      have h0 := hPL_t h0_res
      rw [ctrl.generator_realOperator_comm t z0] at h0
      dsimp only [ctrl] at h0 ⊢
      simp only [generalObserverController_outputOp, generalObserverOutputOp_apply] at h0 ⊢
      simp only [zero_smul, zero_sub, sub_apply] at h0 ⊢
      rw [eq_sub_of_add_eq h0, add_sub_assoc]
    have hm : (∫ t in Ioc 0 1,
          ‖generalObserverQOp sys K1 K2 ⟨ctrl.semigroup.realOperator t (z0 : _),
            generalObserver_generator_domain_le_Q stab G1 G2 K1 K2
              (ctrl.domain_invariant t z0)⟩‖ ^ 2) ≤
        ∫ t in Ioc 0 1, ((f_u t + f_y t) + f_d t) :=
      integral_mono_ae
        ((((hcont_orb.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self))
        ((hi_u.add hi_y).add hi_d) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc,
            ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
              hyhat_ae]
            with t ht ⟨hx_v, hy_v⟩
          have hzt := generalObserverSemigroup_realOperator_apply stab G1 G2 K1 K2 ht.1.le (z0 : _)
          let hx_orb : (WithLp.ofLp (ctrl.semigroup.realOperator t (z0 : _))).2 ∈
              sys.obsLambda.domain :=
            generalObserver_generator_domain_le stab G1 G2 K1 K2 (ctrl.domain_invariant t z0)
          change ‖generalObserverQOp sys K1 K2 ⟨ctrl.semigroup.realOperator t (z0 : _),
              hx_orb⟩‖ ^ 2 ≤ (f_u t + f_y t) + f_d t
          rw [generalObserverQOp_apply, withLp2_prod_norm_sq]
          dsimp only [f_u, f_y, f_d]
          have hsub : (⟨(WithLp.ofLp (ctrl.semigroup.realOperator t (z0 : _))).2,
              hx_orb⟩ : sys.obsLambda.domain) =
              ⟨(WithLp.ofLp (observerVolterraMap stab G1 G2 K1 K2 (z0 : _) 0 t)).2, hx_v⟩ :=
            Subtype.ext (congrArg (fun w ↦ (WithLp.ofLp w).2) hzt)
          have hC_diff :
              sys.obsLambda ⟨(WithLp.ofLp (ctrl.semigroup.realOperator t (z0 : _))).2, hx_orb⟩ =
                yhat t -
                  sys.feedthrough (ctrl.outputOp (ctrl.semigroup.realOperator t (z0 : _))) := by
            rw [hsub, hy_v]
            dsimp only [ctrl]
            simp only [generalObserverController_semigroup,
              generalObserverController_outputOp, generalObserverOutputOp_apply]
            rw [hzt]; abel
          change ‖ctrl.outputOp (ctrl.semigroup.realOperator t (z0 : _))‖ ^ 2 +
            ‖sys.obsLambda ⟨(WithLp.ofLp (ctrl.semigroup.realOperator t (z0 : _))).2,
              hx_orb⟩‖ ^ 2 ≤ _
          rw [hC_diff]
          have htri := norm_sub_le (yhat t)
            (sys.feedthrough (ctrl.outputOp (ctrl.semigroup.realOperator t (z0 : _))))
          have htri_sq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          linarith [sq_nonneg (‖yhat t‖ -
            ‖sys.feedthrough (ctrl.outputOp (ctrl.semigroup.realOperator t (z0 : _)))‖)])
    rw [integral_add3 hi_u hi_y hi_d] at hm
    dsimp only [f_u, f_y, f_d] at hm
    rw [integral_const_mul, integral_const_mul] at hm
    change (∫ t in Ioc 0 1,
        ‖generalObserverQOp sys K1 K2 ⟨ctrl.semigroup.realOperator t (z0 : _),
          generalObserver_generator_domain_le_Q stab G1 G2 K1 K2
            (ctrl.domain_invariant t z0)⟩‖ ^ 2) ≤
      C_adm ^ 2 * ‖(z0 : GeneralObserverSpace Z0 X)‖ ^ 2
    dsimp only [B1] at hC_sq hDu_b
    rw [hC_sq]; linarith

@[simp]
theorem generalObserverAdmissibleQ_obsOp_apply
    (z : (generalObserverController stab G1 G2 K1 K2).generator.domain) :
    (generalObserverAdmissibleQ stab G1 G2 K1 K2).obsOp z =
      generalObserverQOp sys K1 K2 ⟨(z : GeneralObserverSpace Z0 X),
        generalObserver_generator_domain_le_Q stab G1 G2 K1 K2 z.2⟩ := by
  unfold generalObserverAdmissibleQ; rfl

/-- Inclusion `generalObserverQOp ≤ generalObserverAdmissibleQ.obsLambda`: on $Z_0 \oplus_2
D(C_\Lambda)$, the $\Lambda$-extension of `generalObserverAdmissibleQ` agrees with
`generalObserverQOp`. -/
theorem generalObserverQOp_le_obsLambda (z : (generalObserverQOp sys K1 K2).domain) :
    ∃ hz : (z : GeneralObserverSpace Z0 X) ∈
        (generalObserverAdmissibleQ stab G1 G2 K1 K2).obsLambda.domain,
      (generalObserverAdmissibleQ stab G1 G2 K1 K2).obsLambda
        ⟨(z : GeneralObserverSpace Z0 X), hz⟩ = generalObserverQOp sys K1 K2 z := by
  let ctrl := generalObserverController stab G1 G2 K1 K2
  let Q := generalObserverAdmissibleQ stab G1 G2 K1 K2
  obtain ⟨ωc, Mc, hbc⟩ := ctrl.semigroup.existsGrowthBound
  obtain ⟨ωL, ML, hbL⟩ := stab.outputInjectionSemigroup.existsGrowthBound
  obtain ⟨R_PL, M_PL, _, hPL_b⟩ := stab.transferFunPL_bound_atTop
  let R_all : ℝ := max (max (2 * (max ωc 0 + 1)) (2 * (max ωL 0 + 1))) R_PL
  let z0 : GeneralObserverSpace Z0 X := (z : GeneralObserverSpace Z0 X)
  let xhat : X := (WithLp.ofLp z0).2
  have hx_dom : xhat ∈ sys.obsLambda.domain := z.2
  let u : U := ctrl.outputOp z0
  have htend_u : Tendsto (fun r : ℝ ↦ ctrl.outputOp (ctrl.yosidaId r z0)) atTop (nhds u) :=
    (ctrl.outputOp.continuous.tendsto z0).comp (ctrl.tendsto_yosidaId z0)
  have htend_PL_diff : Tendsto (fun r : ℝ ↦
      stab.transferFunPL (r : ℂ) (ctrl.outputOp (ctrl.yosidaId r z0) - u)) atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [mul_zero] using
          ((tendsto_iff_norm_sub_tendsto_zero.mp htend_u).const_mul M_PL)))
    filter_upwards [eventually_ge_atTop R_all] with r hr
    have hr_PL : R_PL ≤ r := (le_max_right _ _).trans hr
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hPL_b r hr_PL) (norm_nonneg _))
  have htend_C_AL : Tendsto (fun r : ℝ ↦
      obsLambdaResolventAL stab (r : ℂ) ((r : ℂ) • xhat))
      atTop (nhds (sys.obsLambda ⟨xhat, hx_dom⟩)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R0, hR0⟩ := stab.outputInjection_obsLambda_tendsto ⟨xhat, hx_dom⟩ hε
    filter_upwards [eventually_ge_atTop (max R0 R_all)] with r hr
    have hrL_b : 2 * (max ωL 0 + 1) ≤ r :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hr)
    obtain ⟨hmem_L, _⟩ := stab.outputInjectionController.norm_yosidaId_le_of_growthBound hbL hrL_b
    have hmem_L' : (r : ℂ) ∈ LinearPMap.resolventSet stab.outputInjectionGenerator := hmem_L
    have hsmul_sub : (⟨LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ)
          ((r : ℂ) • xhat),
        mem_obsLambda_of_mem_outputInjectionGenerator stab
          (LinearPMap.resolvent_mem_domain hmem_L' _)⟩ : sys.obsLambda.domain) =
        ⟨(r : ℂ) • LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ) xhat,
          sys.obsLambda.domain.smul_mem _
            (stab.outputInjection_domain_le_obsLambda
              (LinearPMap.resolvent_mem_domain hmem_L xhat))⟩ :=
      Subtype.ext (map_smul _ (r : ℂ) xhat)
    rw [obsLambdaResolventAL_of_mem stab hmem_L', dist_eq_norm, hsmul_sub]
    exact hR0 r ((le_max_left _ _).trans hr) hmem_L
  have htend_snd : Tendsto (fun r : ℝ ↦ (WithLp.ofLp (Q.yosidaApprox r z0)).2)
      atTop (nhds (sys.obsLambda ⟨xhat, hx_dom⟩)) := by
    have hcomb : Tendsto _ atTop
        (nhds (sys.obsLambda ⟨xhat, hx_dom⟩ + (0 + sys.feedthrough u) - sys.feedthrough u)) :=
      (htend_C_AL.add (htend_PL_diff.add (stab.transferFunPL_tendsto u))).sub
        ((sys.feedthrough.continuous.tendsto u).comp htend_u)
    rw [zero_add, add_sub_cancel_right] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop R_all] with r hr
    have hrc_b : 2 * (max ωc 0 + 1) ≤ r :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hr
    have hrL_b : 2 * (max ωL 0 + 1) ≤ r :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hr
    obtain ⟨hmem_c, _⟩ := ctrl.norm_yosidaId_le_of_growthBound hbc hrc_b
    obtain ⟨hmem_L, _⟩ := stab.outputInjectionController.norm_yosidaId_le_of_growthBound hbL hrL_b
    have hmem_L' : (r : ℂ) ∈ LinearPMap.resolventSet stab.outputInjectionGenerator := hmem_L
    dsimp only [Function.comp_apply]
    rw [obsLambdaResolventAL_of_mem stab hmem_L', Q.yosidaApprox_apply_of_mem hmem_c z0]
    let zr : ctrl.generator.domain := ⟨ctrl.yosidaId r z0, ctrl.yosidaId_mem_domain hmem_c z0⟩
    obtain ⟨_, _, _, hPL_r⟩ := generalObserver_generator_spec stab G1 G2 K1 K2 zr
    have hgen_zr : ctrl.generator zr = (r : ℂ) • (ctrl.yosidaId r z0 - z0) :=
      ctrl.generator_yosidaId_apply hmem_c z0
    have harg_eq : (r : ℂ) • (WithLp.ofLp (zr : GeneralObserverSpace Z0 X)).2 -
        (WithLp.ofLp (ctrl.generator zr : GeneralObserverSpace Z0 X)).2 = (r : ℂ) • xhat := by
      rw [hgen_zr]
      change (r : ℂ) • (WithLp.ofLp (ctrl.yosidaId r z0)).2 -
          (r : ℂ) • ((WithLp.ofLp (ctrl.yosidaId r z0)).2 - xhat) = (r : ℂ) • xhat
      rw [smul_sub, sub_sub_cancel]
    have hPL_eq := hPL_r hmem_L'
    have hsub_R : (⟨LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ)
          ((r : ℂ) • (WithLp.ofLp (zr : GeneralObserverSpace Z0 X)).2 -
            (WithLp.ofLp (ctrl.generator zr : GeneralObserverSpace Z0 X)).2),
        stab.outputInjection_domain_le_obsLambda
          (LinearPMap.resolvent_mem_domain hmem_L' _)⟩ : sys.obsLambda.domain) =
        ⟨LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ) ((r : ℂ) • xhat),
          mem_obsLambda_of_mem_outputInjectionGenerator stab
            (LinearPMap.resolvent_mem_domain hmem_L' _)⟩ :=
      Subtype.ext (congrArg (LinearPMap.resolvent stab.outputInjectionGenerator (r : ℂ)) harg_eq)
    rw [hsub_R] at hPL_eq
    change _ = sys.obsLambda ⟨(WithLp.ofLp (zr : GeneralObserverSpace Z0 X)).2,
      generalObserver_generator_domain_le_Q stab G1 G2 K1 K2 zr.2⟩
    have hPL_split : stab.transferFunPL (r : ℂ) (ctrl.outputOp (ctrl.yosidaId r z0) - u) +
        stab.transferFunPL (r : ℂ) u =
        stab.transferFunPL (r : ℂ) (ctrl.outputOp (ctrl.yosidaId r z0)) := by
      rw [← map_add, sub_add_cancel]
    rw [hPL_split]; exact (eq_sub_of_add_eq hPL_eq).symm
  have htend_fst : Tendsto (fun r : ℝ ↦ (WithLp.ofLp (Q.yosidaApprox r z0)).1)
      atTop (nhds u) := by
    refine htend_u.congr' ?_
    filter_upwards [eventually_ge_atTop R_all] with r hr
    obtain ⟨hmem_c, _⟩ := ctrl.norm_yosidaId_le_of_growthBound hbc
      (((le_max_left _ _).trans (le_max_left _ _)).trans hr)
    rw [Q.yosidaApprox_apply_of_mem hmem_c z0]; rfl
  have htend_Q : Tendsto (fun r : ℝ ↦ Q.yosidaApprox r z0)
      atTop (nhds (generalObserverQOp sys K1 K2 z)) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℂ U Y).symm.continuous.tendsto _ |>.comp
      (htend_fst.prodMk_nhds htend_snd)).congr fun _ ↦ rfl
  exact Q.obsLambda_spec htend_Q

/-- Mild controller state of `generalObserverController` coincides pointwise on $[0, \infty)$ with
the Volterra observer trajectory `observerVolterraMap`. -/
theorem generalObserverController_mildState_eq_volterra
    (z0 : GeneralObserverSpace Z0 X) {e : ℝ → Y} (he : MemL2Loc e) :
    EqOn ((generalObserverController stab G1 G2 K1 K2).mildState z0 e)
      (observerVolterraMap stab G1 G2 K1 K2 z0 e) (Ici 0) := by
  let ctrl := generalObserverController stab G1 G2 K1 K2
  -- First reduce to `z0 = 0` by linearity:
  have hzero_case : EqOn (ctrl.mildState 0 e)
      (observerVolterraMap stab G1 G2 K1 K2 0 e) (Ici 0) := by
    let zm := ctrl.mildState 0 e
    let zv := observerVolterraMap stab G1 G2 K1 K2 0 e
    have hzm_tr := ctrl.isControllerTrajectory_mildState 0 he
    obtain ⟨hzv_cont, hzv0, huv_l2, hzv1_ode, yv, hyv_l2, hyv_ae, hzv_weak⟩ :=
      observerVolterra_obs_weak stab G1 G2 K1 K2 0 he
    have hzv1_ode' : ∀ t : ℝ, 0 ≤ t → (WithLp.ofLp (zv t)).1 =
        ∫ s in Ioc 0 t, (G1 (WithLp.ofLp (zv s)).1 + G2 (e s)) := fun t ht ↦ by
      have h := hzv1_ode t ht
      change (WithLp.ofLp (zv t)).1 - 0 = _ at h; rwa [sub_zero] at h
    have hzv_weak' : ∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
        ⟪(WithLp.ofLp (zv t)).2, (phi : X)⟫_ℂ =
          ∫ s in Ioc 0 t, (⟪(WithLp.ofLp (zv s)).2, sys.generator.adjoint phi⟫_ℂ +
            ⟪ctrl.outputOp (zv s), sys.controlAdj phi⟫_ℂ +
            ⟪stab.L (yv s - e s), (phi : X)⟫_ℂ) := fun t phi ht ↦ by
      have h := hzv_weak t phi ht
      change ⟪(WithLp.ofLp (zv t)).2 - 0, (phi : X)⟫_ℂ = _ at h; rwa [sub_zero] at h
    let Zm : ℝ → GeneralObserverSpace Z0 X := fun t ↦ ∫ s in Ioc 0 t, zm s
    let Zv : ℝ → GeneralObserverSpace Z0 X := fun t ↦ ∫ s in Ioc 0 t, zv s
    let E : ℝ → Y := fun t ↦ ∫ s in Ioc 0 t, e s
    have hZm_cont : ContinuousOn Zm (Ici 0) := continuousOn_Ici_primitive fun T hT ↦
      ((hzm_tr.2.1.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hZv_cont : ContinuousOn Zv (Ici 0) := continuousOn_Ici_primitive fun T hT ↦
      ((hzv_cont.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hE_cont : ContinuousOn E (Ici 0) := continuousOn_Ici_primitive fun T hT ↦
      he.integrableOn hT
    have hE_l2 : MemL2Loc E := MemL2Loc.of_continuousOn hE_cont
    -- Show both `Zm` and `Zv` solve the Volterra fixed-point equation for `(0, E)`:
    have hsol_E : ∀ {W : ℝ → GeneralObserverSpace Z0 X},
        ContinuousOn W (Ici 0) → W 0 = 0 →
        (∀ t : ℝ, 0 ≤ t → (WithLp.ofLp (W t)).1 =
          ∫ s in Ioc 0 t, (G1 (WithLp.ofLp (W s)).1 + G2 (E s))) →
        (∃ YW : ℝ → Y, MemL2Loc YW ∧
          (∀ᵐ s ∂(volume.restrict (Ioi 0)),
            ∃ hx : (WithLp.ofLp (W s)).2 ∈ sys.obsLambda.domain,
              YW s = sys.obsLambda ⟨(WithLp.ofLp (W s)).2, hx⟩ +
                sys.feedthrough (ctrl.outputOp (W s))) ∧
          ∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
            ⟪(WithLp.ofLp (W t)).2, (phi : X)⟫_ℂ =
              ∫ s in Ioc 0 t,
                (⟪(WithLp.ofLp (W s)).2, sys.generator.adjoint phi⟫_ℂ +
                  ⟪ctrl.outputOp (W s), sys.controlAdj phi⟫_ℂ +
                  ⟪stab.L (YW s - E s), (phi : X)⟫_ℂ)) →
        EqOn W (observerVolterraMap stab G1 G2 K1 K2 0 E) (Ici 0) := by
      intro W hW_cont hW0 hW1_ode ⟨YW, hYW_l2, hYW_ae, hW2_weak⟩
      have hvolE := observerVolterraMap_spec stab G1 G2 K1 K2 0 hE_l2
      refine hvolE.2.2.2 W hW_cont fun t ht ↦ ?_
      apply WithLp.ofLp_injective
      refine Prod.ext ?_ ?_
      · let S_G1 := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (G1.restrictScalars ℝ)
        obtain ⟨hSG1_cl, hSG1_gen⟩ := ofBounded_complexLinear_and_generator G1
        have hW0_fst : (WithLp.ofLp (W 0)).1 = 0 := by rw [hW0]; rfl
        have hw1 := weak_solution_eq_duhamel (z0 := 0) S_G1 hSG1_cl
          (show ContinuousOn (fun r ↦ (WithLp.ofLp (W r)).1) (Ici 0) from
            (WithLp.fstL 2 ℂ Z0 X).continuous.comp_continuousOn hW_cont) hW0_fst
          (hE_l2.comp_clm G2) (fun s psi hs ↦ by
            have h1 := hW1_ode s hs
            have hint1 : IntegrableOn (fun r ↦ G1 (WithLp.ofLp (W r)).1) (Ioc 0 s) volume :=
              (((G1.comp (WithLp.fstL 2 ℂ Z0 X)).continuous.comp_continuousOn hW_cont).mono
                (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0) |>.integrableOn_compact
                isCompact_Icc).mono_set Ioc_subset_Icc_self
            have hint2 : IntegrableOn (fun r ↦ G2 (E r)) (Ioc 0 s) volume :=
              (hE_l2.comp_clm G2).integrableOn hs
            have hint12 : IntegrableOn
                (fun r ↦ G1 (WithLp.ofLp (W r)).1 + G2 (E r)) (Ioc 0 s) volume :=
              hint1.add hint2
            rw [sub_zero, h1, inner_integral_left hint12]
            refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
            rw [inner_add_left]
            congr 1
            have hdom_r : (WithLp.ofLp (W r)).1 ∈ (S_G1.complexGenerator hSG1_cl).domain := by
              rw [hSG1_gen hSG1_cl]; trivial
            have hdense_G1 : Dense ((S_G1.complexGenerator hSG1_cl).domain : Set Z0) := by
              rw [hSG1_gen hSG1_cl]; exact dense_univ
            have hadj := congrArg (starRingEnd ℂ)
              (LinearPMap.adjoint_isFormalAdjoint hdense_G1 psi ⟨(WithLp.ofLp (W r)).1, hdom_r⟩)
            simp only [inner_conj_symm] at hadj
            rw [ofBounded_complexGenerator_apply G1 hSG1_cl] at hadj
            exact hadj.symm) ht
        change (WithLp.ofLp (W t)).1 =
          S_G1.realOperator t 0 + duhamelIntegral S_G1 (fun s ↦ G2 (E s)) t
        exact hw1
      · let UW := fun s ↦ ctrl.outputOp (W s)
        have hUW_l2 : MemL2Loc UW := (MemL2Loc.of_continuousOn hW_cont).comp_clm ctrl.outputOp
        obtain ⟨y_homE, hyhomE_l2, hyhomE_ae, _, hyhomE_weak⟩ :=
          stab.outputInjection_hom_weak 0 hE_l2
        obtain ⟨_, _, hLio⟩ := stab.outputInjectionInputMap_obs_weak
        obtain ⟨y_LE, hyLE_l2, hyLE_ae, _, hyLE_weak⟩ := hLio hUW_l2
        let w_rhs : ℝ → X := fun s ↦
          stab.outputInjectionController.mildState 0 E s + stab.outputInjectionInputMap s UW
        have hw_rhs_cont : ContinuousOn w_rhs (Ici 0) :=
          (stab.outputInjectionController.continuousOn_mildState 0 hE_l2).add
            (stab.outputInjectionInputMap_continuousOn hUW_l2)
        have hd0_zero : (WithLp.ofLp (W 0)).2 - w_rhs 0 = 0 := by
          dsimp [w_rhs]
          rw [hW0, mildState_zero_time, stab.outputInjectionInputMap_zero_time, add_zero]
          exact sub_self 0
        have hd_cont : ContinuousOn (fun s ↦ (WithLp.ofLp (W s)).2 - w_rhs s) (Ici 0) :=
          ((WithLp.sndL 2 ℂ Z0 X).continuous.comp_continuousOn hW_cont).sub hw_rhs_cont
        have hd_zero := stab.outputInjection_weak_unique (d0 := 0) hd_cont hd0_zero
          (hYW_l2.sub (hyhomE_l2.add hyLE_l2))
          (by
            filter_upwards [hYW_ae, hyhomE_ae, hyLE_ae]
              with s ⟨hxW, hyW⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
            have hxr : w_rhs s ∈ sys.obsLambda.domain := sys.obsLambda.domain.add_mem hx1 hx2
            have hxd : (WithLp.ofLp (W s)).2 - w_rhs s ∈ sys.obsLambda.domain :=
              sys.obsLambda.domain.sub_mem hxW hxr
            refine ⟨hxd, ?_⟩
            have hsub_r : (⟨w_rhs s, hxr⟩ : sys.obsLambda.domain) =
                ⟨stab.outputInjectionController.mildState 0 E s, hx1⟩ +
                  ⟨stab.outputInjectionInputMap s UW, hx2⟩ := Subtype.ext rfl
            have hsub_d : (⟨(WithLp.ofLp (W s)).2 - w_rhs s, hxd⟩ : sys.obsLambda.domain) =
                ⟨(WithLp.ofLp (W s)).2, hxW⟩ - ⟨w_rhs s, hxr⟩ := Subtype.ext rfl
            rw [hsub_d, sys.obsLambda.map_sub, hsub_r, sys.obsLambda.map_add, hyW, hy1, hy2]
            dsimp [UW]; abel)
          (fun s phi hs ↦ by
            have hwW := hW2_weak s phi hs
            have hw1 := hyhomE_weak s phi hs
            have hw2 := hyLE_weak s phi hs
            simp only [sub_zero] at hw1 ⊢
            have hlhs : (WithLp.ofLp (W s)).2 - w_rhs s =
                (WithLp.ofLp (W s)).2 - stab.outputInjectionController.mildState 0 E s -
                  stab.outputInjectionInputMap s UW := by dsimp [w_rhs]; abel
            rw [hlhs, inner_sub_left, inner_sub_left, hwW, hw1, hw2]
            have hW2_raw : IntegrableOn (fun r ↦ (WithLp.ofLp (W r)).2) (Ioc 0 s) volume :=
              ((((WithLp.sndL 2 ℂ Z0 X).continuous.comp_continuousOn hW_cont).mono
                (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)).integrableOn_compact
                isCompact_Icc).mono_set Ioc_subset_Icc_self
            have h1_raw : IntegrableOn
                (stab.outputInjectionController.mildState 0 E) (Ioc 0 s) volume :=
              (((stab.outputInjectionController.continuousOn_mildState 0 hE_l2).mono
                (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)).integrableOn_compact
                isCompact_Icc).mono_set Ioc_subset_Icc_self
            have h2_raw : IntegrableOn
                (fun r ↦ stab.outputInjectionInputMap r UW) (Ioc 0 s) volume :=
              (((stab.outputInjectionInputMap_continuousOn hUW_l2).mono
                (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)).integrableOn_compact
                isCompact_Icc).mono_set Ioc_subset_Icc_self
            have hi_fW : IntegrableOn
                (fun r ↦ ⟪(WithLp.ofLp (W r)).2, sys.generator.adjoint phi⟫_ℂ +
                  ⟪ctrl.outputOp (W r), sys.controlAdj phi⟫_ℂ +
                  ⟪stab.L (YW r - E r), (phi : X)⟫_ℂ) (Ioc 0 s) volume :=
              ((integrable_inner_left hW2_raw (sys.generator.adjoint phi)).add
                (integrable_inner_left (hUW_l2.integrableOn hs) (sys.controlAdj phi))).add
                (integrable_inner_left
                  (((hYW_l2.sub hE_l2).comp_clm stab.L).integrableOn hs) (phi : X))
            have hi_f1 : IntegrableOn
                (fun r ↦ ⟪stab.outputInjectionController.mildState 0 E r,
                    sys.generator.adjoint phi⟫_ℂ +
                  ⟪stab.L (y_homE r - E r), (phi : X)⟫_ℂ) (Ioc 0 s) volume :=
              (integrable_inner_left h1_raw (sys.generator.adjoint phi)).add
                (integrable_inner_left
                  (((hyhomE_l2.sub hE_l2).comp_clm stab.L).integrableOn hs) (phi : X))
            have hi_f2 : IntegrableOn
                (fun r ↦ ⟪stab.outputInjectionInputMap r UW, sys.generator.adjoint phi⟫_ℂ +
                  ⟪UW r, sys.controlAdj phi⟫_ℂ +
                  ⟪stab.L (y_LE r), (phi : X)⟫_ℂ) (Ioc 0 s) volume :=
              ((integrable_inner_left h2_raw (sys.generator.adjoint phi)).add
                (integrable_inner_left (hUW_l2.integrableOn hs) (sys.controlAdj phi))).add
                (integrable_inner_left ((hyLE_l2.comp_clm stab.L).integrableOn hs) (phi : X))
            have hi_fW1 : IntegrableOn
                (fun r ↦ (⟪(WithLp.ofLp (W r)).2, sys.generator.adjoint phi⟫_ℂ +
                  ⟪ctrl.outputOp (W r), sys.controlAdj phi⟫_ℂ +
                  ⟪stab.L (YW r - E r), (phi : X)⟫_ℂ) -
                  (⟪stab.outputInjectionController.mildState 0 E r, sys.generator.adjoint phi⟫_ℂ +
                    ⟪stab.L (y_homE r - E r), (phi : X)⟫_ℂ)) (Ioc 0 s) volume :=
              hi_fW.sub hi_f1
            rw [← integral_sub hi_fW hi_f1, ← integral_sub hi_fW1 hi_f2]
            refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
            dsimp only [Pi.sub_apply, w_rhs, UW]
            simp only [map_sub, map_add, inner_sub_left, inner_add_left]
            ring) ht
        rw [map_zero] at hd_zero; exact sub_eq_zero.mp hd_zero
    -- Verify `Zm` satisfies `hsol_E`:
    have hZm_eq : EqOn Zm (observerVolterraMap stab G1 G2 K1 K2 0 E) (Ici 0) := by
      let Q := generalObserverAdmissibleQ stab G1 G2 K1 K2
      obtain ⟨vQ, hvQ_l2, _, hvQ_int⟩ := Q.trajectory_obs_regular_with_integral hzm_tr
      have hZm_dom_all : ∀ {s : ℝ}, 0 ≤ s →
          ∃ hZ : Zm s ∈ ctrl.generator.domain,
            ctrl.generator ⟨Zm s, hZ⟩ = zm s - ctrl.inputOp (E s) ∧
            Q.obsOp ⟨Zm s, hZ⟩ = ∫ r in Ioc 0 s, vQ r := by
        intro s hs
        obtain ⟨hZ, hgen, hQ⟩ := hvQ_int hs
        have hin_E : (∫ r in Ioc 0 s, ctrl.inputOp (e r)) = ctrl.inputOp (E s) :=
          ctrl.inputOp.integral_comp_comm (he.integrableOn hs)
        rw [sub_zero, hin_E] at hgen
        exact ⟨hZ, hgen, hQ⟩
      let Ym : ℝ → Y := fun s ↦
        (WithLp.ofLp (∫ r in Ioc 0 s, vQ r)).2 + sys.feedthrough (ctrl.outputOp (Zm s))
      have hYm_cont : ContinuousOn Ym (Ici 0) :=
        ((WithLp.sndL 2 ℂ U Y).continuous.comp_continuousOn
          (continuousOn_Ici_primitive fun T hT ↦ hvQ_l2.integrableOn hT)).add
          ((sys.feedthrough.comp ctrl.outputOp).continuous.comp_continuousOn hZm_cont)
      refine hsol_E hZm_cont (by simp [Zm]) (fun t ht ↦ ?_)
        ⟨Ym, MemL2Loc.of_continuousOn hYm_cont, ?_, fun t phi ht ↦ ?_⟩
      · have h1 : (WithLp.ofLp (Zm t)).1 = ∫ s in Ioc 0 t, (WithLp.ofLp (zm s)).1 :=
          ((WithLp.fstL 2 ℂ Z0 X).integral_comp_comm
            (((hzm_tr.2.1.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
              isCompact_Icc).mono_set Ioc_subset_Icc_self)).symm
        rw [h1]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        obtain ⟨hZ, hgen, _⟩ := hZm_dom_all hs.1.le
        obtain ⟨_, hv1, _, _⟩ := generalObserver_generator_spec stab G1 G2 K1 K2 ⟨Zm s, hZ⟩
        rw [hgen] at hv1
        change (WithLp.ofLp (zm s)).1 - G2 (E s) = G1 (WithLp.ofLp (Zm s)).1 at hv1
        exact eq_add_of_sub_eq hv1
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs_pos
        obtain ⟨hZ, _, hQ⟩ := hZm_dom_all hs_pos.le
        obtain ⟨hx, _, _, _⟩ := generalObserver_generator_spec stab G1 G2 K1 K2 ⟨Zm s, hZ⟩
        refine ⟨hx, ?_⟩
        dsimp [Ym]; rw [← hQ]; rfl
      · dsimp only [RegularLinearSystem.generator_def] at phi ⊢
        have hi_zm2 : IntegrableOn (fun s ↦ (WithLp.ofLp (zm s)).2) (Ioc 0 t) volume :=
          (((WithLp.sndL 2 ℂ Z0 X).continuous.comp_continuousOn hzm_tr.2.1 |>.mono
            (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
            isCompact_Icc).mono_set Ioc_subset_Icc_self
        have h2 : (WithLp.ofLp (Zm t)).2 = ∫ s in Ioc 0 t, (WithLp.ofLp (zm s)).2 :=
          ((WithLp.sndL 2 ℂ Z0 X).integral_comp_comm
            (((hzm_tr.2.1.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
              isCompact_Icc).mono_set Ioc_subset_Icc_self)).symm
        rw [h2, inner_integral_left hi_zm2]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        obtain ⟨hZ, hgen, hQ⟩ := hZm_dom_all hs.1.le
        obtain ⟨hx, _, hw_s, _⟩ := generalObserver_generator_spec stab G1 G2 K1 K2 ⟨Zm s, hZ⟩
        have hw_phi := hw_s phi
        rw [hgen] at hw_phi
        have hYm_s : Ym s = sys.obsLambda ⟨(WithLp.ofLp (Zm s)).2, hx⟩ +
            sys.feedthrough (ctrl.outputOp (Zm s)) := by dsimp [Ym]; rw [← hQ]; rfl
        rw [hYm_s]
        change ⟪(WithLp.ofLp (zm s)).2 - (-stab.L (E s)), (phi : X)⟫_ℂ = _ at hw_phi
        rw [sub_neg_eq_add, inner_add_left] at hw_phi
        rw [map_sub, inner_sub_left]
        dsimp only [RegularLinearSystem.generator_def, ctrl] at hw_phi ⊢
        simp only [generalObserverController_outputOp, generalObserverOutputOp_apply] at hw_phi ⊢
        linear_combination hw_phi
    -- Verify `Zv` also satisfies `hsol_E`:
    have hZv_eq : EqOn Zv (observerVolterraMap stab G1 G2 K1 K2 0 E) (Ici 0) := by
      let Yv : ℝ → Y := fun s ↦ ∫ r in Ioc 0 s, yv r
      have hYv_cont : ContinuousOn Yv (Ici 0) :=
        continuousOn_Ici_primitive fun T hT ↦ hyv_l2.integrableOn hT
      have hstep_all : ∀ {s : ℝ}, 0 ≤ s → ∀ phi : sys.generator.adjoint.domain,
          ⟪(WithLp.ofLp (zv s)).2, (phi : X)⟫_ℂ =
            ⟪(WithLp.ofLp (Zv s)).2, sys.generator.adjoint phi⟫_ℂ +
              ⟪ctrl.outputOp (Zv s), sys.controlAdj phi⟫_ℂ +
              ⟪stab.L (Yv s - E s), (phi : X)⟫_ℂ := fun {s} hs phi ↦ by
        have hw := hzv_weak' s phi hs
        dsimp only [RegularLinearSystem.generator_def] at phi hw ⊢
        have hi_zv : IntegrableOn zv (Ioc 0 s) volume :=
          ((hzv_cont.mono (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)).integrableOn_compact
            isCompact_Icc).mono_set Ioc_subset_Icc_self
        have hi_x : IntegrableOn (fun r ↦ (WithLp.ofLp (zv r)).2) (Ioc 0 s) volume :=
          (WithLp.sndL 2 ℂ Z0 X).integrable_comp hi_zv
        have hi_u : IntegrableOn (fun r ↦ ctrl.outputOp (zv r)) (Ioc 0 s) volume :=
          ctrl.outputOp.integrable_comp hi_zv
        have hi_ye : IntegrableOn (fun r ↦ yv r - e r) (Ioc 0 s) volume :=
          (hyv_l2.sub he).integrableOn hs
        have hi_Lye : IntegrableOn (fun r ↦ stab.L (yv r - e r)) (Ioc 0 s) volume :=
          stab.L.integrable_comp hi_ye
        have hXv_s : (WithLp.ofLp (Zv s)).2 = ∫ r in Ioc 0 s, (WithLp.ofLp (zv r)).2 :=
          ((WithLp.sndL 2 ℂ Z0 X).integral_comp_comm hi_zv).symm
        have hUv_s : ctrl.outputOp (Zv s) = ∫ r in Ioc 0 s, ctrl.outputOp (zv r) :=
          (ctrl.outputOp.integral_comp_comm hi_zv).symm
        have hYE_s : Yv s - E s = ∫ r in Ioc 0 s, (yv r - e r) :=
          (integral_sub (hyv_l2.integrableOn hs) (he.integrableOn hs)).symm
        rw [hw, hXv_s, hUv_s, hYE_s, ← stab.L.integral_comp_comm hi_ye,
          integral_add3 (integrable_inner_left hi_x _) (integrable_inner_left hi_u _)
            (integrable_inner_left hi_Lye _),
          inner_integral_left hi_x, inner_integral_left hi_u, inner_integral_left hi_Lye]
      have hxv_mild : ∀ {r : ℝ}, 0 ≤ r →
          (WithLp.ofLp (zv r)).2 =
            sys.semigroup.realOperator r 0 +
              sys.controlChannel.inputMap r (fun τ ↦ ctrl.outputOp (zv τ)) +
              ∫ τ in Ioc 0 r, sys.semigroup.realOperator (r - τ) (stab.L (yv τ - e τ)) :=
        fun {r} hr ↦ weak_plant_eq_mild sys
          (show ContinuousOn (fun τ ↦ (WithLp.ofLp (zv τ)).2) (Ici 0) from
            (WithLp.sndL 2 ℂ Z0 X).continuous.comp_continuousOn hzv_cont)
          (by dsimp [zv]; rw [hzv0]; rfl)
          (show MemL2Loc (fun τ ↦ ctrl.outputOp (zv τ)) from huv_l2)
          ((hyv_l2.sub he).comp_clm stab.L)
          (fun q phi hq ↦ by simpa only [sub_zero] using hzv_weak' q phi hq) hr
      have hXv_obs : ∀ {s : ℝ}, 0 ≤ s →
          ∃ hx : (WithLp.ofLp (Zv s)).2 ∈ sys.obsLambda.domain,
            Yv s = sys.obsLambda ⟨(WithLp.ofLp (Zv s)).2, hx⟩ +
              sys.feedthrough (ctrl.outputOp (Zv s)) := fun {s} hs ↦ by
        have hi_zv : IntegrableOn zv (Ioc 0 s) volume :=
          ((hzv_cont.mono (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)).integrableOn_compact
            isCompact_Icc).mono_set Ioc_subset_Icc_self
        have hXv_eq : (WithLp.ofLp (Zv s)).2 = ∫ r in Ioc 0 s, (WithLp.ofLp (zv r)).2 :=
          ((WithLp.sndL 2 ℂ Z0 X).integral_comp_comm hi_zv).symm
        have hUv_eq : ctrl.outputOp (Zv s) = ∫ r in Ioc 0 s, ctrl.outputOp (zv r) :=
          (ctrl.outputOp.integral_comp_comm hi_zv).symm
        obtain ⟨hx_s, _⟩ := weak_step_obsLambda_and_PL stab (hstep_all hs)
        refine ⟨hx_s, ?_⟩
        have hcongr_int : (∫ r in Ioc 0 s,
              (sys.semigroup.realOperator r 0 +
                sys.controlChannel.inputMap r (fun τ ↦ ctrl.outputOp (zv τ)) +
                ∫ τ in Ioc 0 r, sys.semigroup.realOperator (r - τ) (stab.L (yv τ - e τ)))) =
            (WithLp.ofLp (Zv s)).2 := by
          rw [hXv_eq]
          exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ (hxv_mild hr.1.le).symm
        have hx_s' : (∫ r in Ioc 0 s,
            (sys.semigroup.realOperator r 0 +
              sys.controlChannel.inputMap r (fun τ ↦ ctrl.outputOp (zv τ)) +
              ∫ τ in Ioc 0 r, sys.semigroup.realOperator (r - τ) (stab.L (yv τ - e τ)))) ∈
            sys.obsLambda.domain := by rwa [hcongr_int]
        have hu_zv : MemL2Loc (fun τ ↦ ctrl.outputOp (zv τ)) := huv_l2
        have hobs_int := sys.traj_obs_integral hs hu_zv ((hyv_l2.sub he).comp_clm stab.L) hyv_l2
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi, hyv_ae] with r hr_pos ⟨hxr, hyr⟩
            have hmr := hxv_mild hr_pos.le
            have hxr' : (sys.semigroup.realOperator r 0 +
                sys.controlChannel.inputMap r (fun τ ↦ ctrl.outputOp (zv τ)) +
                ∫ τ in Ioc 0 r, sys.semigroup.realOperator (r - τ) (stab.L (yv τ - e τ))) ∈
                sys.obsLambda.domain := hmr ▸ hxr
            exact ⟨hxr', hyr.trans (congrArg (fun v ↦ v + sys.feedthrough (ctrl.outputOp (zv r)))
              (congrArg sys.obsLambda (Subtype.ext hmr)))⟩)
          hx_s'
        dsimp [Yv]; rw [← hobs_int, ← hUv_eq]
        exact congrArg (fun v ↦ v + sys.feedthrough (ctrl.outputOp (Zv s)))
          (congrArg sys.obsLambda (Subtype.ext hcongr_int))
      refine hsol_E hZv_cont (by simp [Zv]) (fun t ht ↦ ?_)
        ⟨Yv, MemL2Loc.of_continuousOn hYv_cont, ?_, fun t phi ht ↦ ?_⟩
      · have hi_zv : IntegrableOn zv (Ioc 0 t) volume :=
          ((hzv_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
            isCompact_Icc).mono_set Ioc_subset_Icc_self
        have hZ1_t : (WithLp.ofLp (Zv t)).1 = ∫ s in Ioc 0 t, (WithLp.ofLp (zv s)).1 :=
          ((WithLp.fstL 2 ℂ Z0 X).integral_comp_comm hi_zv).symm
        rw [hZ1_t]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hi_zvs : IntegrableOn zv (Ioc 0 s) volume :=
          hi_zv.mono_set (Ioc_subset_Ioc_right hs.2)
        have hi_z1s : IntegrableOn (fun r ↦ (WithLp.ofLp (zv r)).1) (Ioc 0 s) volume :=
          (WithLp.fstL 2 ℂ Z0 X).integrable_comp hi_zvs
        have hZ1_s : (WithLp.ofLp (Zv s)).1 = ∫ r in Ioc 0 s, (WithLp.ofLp (zv r)).1 :=
          ((WithLp.fstL 2 ℂ Z0 X).integral_comp_comm hi_zvs).symm
        rw [hzv1_ode' s hs.1.le, hZ1_s,
          ← G1.integral_comp_comm hi_z1s, ← G2.integral_comp_comm (he.integrableOn hs.1.le),
          ← integral_add (G1.integrable_comp hi_z1s)
            (G2.integrable_comp (he.integrableOn hs.1.le))]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs_pos
        exact hXv_obs hs_pos.le
      · dsimp only [RegularLinearSystem.generator_def] at phi ⊢
        have hi_zv : IntegrableOn zv (Ioc 0 t) volume :=
          ((hzv_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
            isCompact_Icc).mono_set Ioc_subset_Icc_self
        have hi_xv : IntegrableOn (fun s ↦ (WithLp.ofLp (zv s)).2) (Ioc 0 t) volume :=
          (WithLp.sndL 2 ℂ Z0 X).integrable_comp hi_zv
        have hZ2_t : (WithLp.ofLp (Zv t)).2 = ∫ s in Ioc 0 t, (WithLp.ofLp (zv s)).2 :=
          ((WithLp.sndL 2 ℂ Z0 X).integral_comp_comm hi_zv).symm
        rw [hZ2_t, inner_integral_left hi_xv]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hstep_all hs.1.le phi
    -- Differentiate `Zm t - Zv t = 0` via `eqOn_zero_of_integral_Ioc_eq_zero`:
    have hint_diff0 : ∀ t : ℝ, 0 ≤ t → ∫ s in Ioc 0 t, (zm s - zv s) = 0 := fun t ht ↦ by
      have hi1 : IntegrableOn zm (Ioc 0 t) volume :=
        ((hzm_tr.2.1.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hi2 : IntegrableOn zv (Ioc 0 t) volume :=
        ((hzv_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      rw [integral_sub hi1 hi2]
      change Zm t - Zv t = 0
      rw [hZm_eq ht, hZv_eq ht, sub_self]
    have hdiff_eq0 := eqOn_zero_of_integral_Ioc_eq_zero (hzm_tr.2.1.sub hzv_cont) hint_diff0
    intro t ht
    exact sub_eq_zero.mp (hdiff_eq0 ht)
  -- General `z0`: `z_vol z0 e = z_vol z0 0 + z_vol 0 e`:
  have hvol_z0_e := observerVolterraMap_spec stab G1 G2 K1 K2 z0 he
  have hvol_z0_0 := observerVolterraMap_spec stab G1 G2 K1 K2 z0 (MemL2Loc.zero : MemL2Loc 0)
  have hvol_0_e := observerVolterraMap_spec stab G1 G2 K1 K2 0 he
  let S_G1 := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (G1.restrictScalars ℝ)
  have hSG1_cl := (ofBounded_complexLinear_and_generator G1).1
  have hvol_sum := hvol_z0_e.2.2.2
    (fun s ↦ observerVolterraMap stab G1 G2 K1 K2 z0 0 s +
      observerVolterraMap stab G1 G2 K1 K2 0 e s)
    (hvol_z0_0.1.add hvol_0_e.1) (fun s hs ↦ by
      have hu1 := (MemL2Loc.of_continuousOn hvol_z0_0.1).comp_clm (generalObserverOutputOp K1 K2)
      have hu2 := (MemL2Loc.of_continuousOn hvol_0_e.1).comp_clm (generalObserverOutputOp K1 K2)
      have hu_s : (fun r ↦ generalObserverOutputOp K1 K2
            (observerVolterraMap stab G1 G2 K1 K2 z0 0 r +
              observerVolterraMap stab G1 G2 K1 K2 0 e r)) =
          fun r ↦ generalObserverOutputOp K1 K2 (observerVolterraMap stab G1 G2 K1 K2 z0 0 r) +
            generalObserverOutputOp K1 K2 (observerVolterraMap stab G1 G2 K1 K2 0 e r) :=
        funext fun r ↦ map_add _ _ _
      rw [hvol_z0_0.2.2.1 s hs, hvol_0_e.2.2.1 s hs]
      apply WithLp.ofLp_injective
      refine Prod.ext ?_ ?_
      · have hg0 : (fun r : ℝ ↦ G2 ((0 : ℝ → Y) r)) = fun _ ↦ (0 : Z0) := funext fun _ ↦ map_zero G2
        change (S_G1.realOperator s (WithLp.ofLp z0).1 +
            duhamelIntegral S_G1 (fun r ↦ G2 ((0 : ℝ → Y) r)) s) +
          (S_G1.realOperator s 0 + duhamelIntegral S_G1 (fun r ↦ G2 (e r)) s) = _
        rw [hg0, duhamelIntegral_zero_fun S_G1 hSG1_cl s, add_zero, map_zero, zero_add]
      · change (stab.outputInjectionController.mildState (WithLp.ofLp z0).2 0 s +
            stab.outputInjectionInputMap s (fun r ↦ generalObserverOutputOp K1 K2
              (observerVolterraMap stab G1 G2 K1 K2 z0 0 r))) +
          (stab.outputInjectionController.mildState 0 e s +
            stab.outputInjectionInputMap s (fun r ↦ generalObserverOutputOp K1 K2
              (observerVolterraMap stab G1 G2 K1 K2 0 e r))) = _
        rw [mildState_zero_input,
          mildState_add_zero_state stab.outputInjectionController (WithLp.ofLp z0).2 e s,
          FeedbackStabilizable.outputInjectionController_semigroup, hu_s,
          stab.outputInjectionInputMap_add s hu1 hu2]
        abel_nf)
  intro t ht
  rw [mildState_add_zero_state ctrl z0 e t,
    show ctrl.semigroup = generalObserverSemigroup stab G1 G2 K1 K2 from rfl,
    generalObserverSemigroup_realOperator_apply stab G1 G2 K1 K2 ht z0,
    hzero_case ht]
  exact hvol_sum ht

/-- **Weak PDE Observer Equation (Eq. (4), `Theorem 3.2`)**: every mild controller
trajectory $z = (z_1, \hat{x})$ of `generalObserverController` satisfies the weak PDE integral
equation against all $\phi \in D(A^*)$, together with a.e. membership $\hat{x}(t) \in D(C_\Lambda)$
and $L^2_{\mathrm{loc}}$ observer output $\hat{y} = C_\Lambda \hat{x} + D u$. -/
theorem generalObserver_mild_weak
    {z0 : GeneralObserverSpace Z0 X} {e : ℝ → Y} {z : ℝ → GeneralObserverSpace Z0 X}
    (hctrl : (generalObserverController stab G1 G2 K1 K2).IsControllerTrajectory z0 e z) :
    (∃ yhat0 : ℝ → Y, MemL2Loc yhat0 ∧
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        ∃ hx : (WithLp.ofLp (z t)).2 ∈ sys.obsLambda.domain,
          yhat0 t = sys.obsLambda ⟨(WithLp.ofLp (z t)).2, hx⟩ +
            sys.feedthrough (K1 (WithLp.ofLp (z t)).1 + K2 (WithLp.ofLp (z t)).2))) ∧
    ∀ {yhat : ℝ → Y}, MemL2Loc yhat →
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        ∃ hx : (WithLp.ofLp (z t)).2 ∈ sys.obsLambda.domain,
          yhat t = sys.obsLambda ⟨(WithLp.ofLp (z t)).2, hx⟩ +
            sys.feedthrough (K1 (WithLp.ofLp (z t)).1 + K2 (WithLp.ofLp (z t)).2)) →
      ∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
        ⟪(WithLp.ofLp (z t)).2 - (WithLp.ofLp z0).2, (phi : X)⟫_ℂ =
          ∫ s in Ioc 0 t,
            (⟪(WithLp.ofLp (z s)).2, sys.generator.adjoint phi⟫_ℂ +
              ⟪K1 (WithLp.ofLp (z s)).1 + K2 (WithLp.ofLp (z s)).2, sys.controlAdj phi⟫_ℂ +
              ⟪stab.L (yhat s - e s), (phi : X)⟫_ℂ) := by
  let ctrl := generalObserverController stab G1 G2 K1 K2
  have he : MemL2Loc e := hctrl.1
  have hz_eq_m : EqOn z (ctrl.mildState z0 e) (Ici 0) :=
    ctrl.eq_mildState_of_isControllerTrajectory hctrl
  have hm_eq_v : EqOn (ctrl.mildState z0 e)
      (observerVolterraMap stab G1 G2 K1 K2 z0 e) (Ici 0) :=
    generalObserverController_mildState_eq_volterra stab G1 G2 K1 K2 z0 he
  have hz_eq_v : EqOn z (observerVolterraMap stab G1 G2 K1 K2 z0 e) (Ici 0) :=
    hz_eq_m.trans hm_eq_v
  obtain ⟨_, _, _, _, yv, hyv_l2, hyv_ae, hv_weak⟩ :=
    observerVolterra_obs_weak stab G1 G2 K1 K2 z0 he
  have hyv_z : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∃ hx : (WithLp.ofLp (z t)).2 ∈ sys.obsLambda.domain,
        yv t = sys.obsLambda ⟨(WithLp.ofLp (z t)).2, hx⟩ +
          sys.feedthrough (K1 (WithLp.ofLp (z t)).1 + K2 (WithLp.ofLp (z t)).2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hyv_ae] with t ht_pos ⟨hxv, hyv_t⟩
    have hzt := hz_eq_v ht_pos.le
    refine ⟨hzt.symm ▸ hxv, ?_⟩
    have hsub : (⟨(WithLp.ofLp (z t)).2, hzt.symm ▸ hxv⟩ : sys.obsLambda.domain) =
        ⟨(WithLp.ofLp (observerVolterraMap stab G1 G2 K1 K2 z0 e t)).2, hxv⟩ :=
      Subtype.ext (congrArg (fun w ↦ (WithLp.ofLp w).2) hzt)
    rw [hyv_t, hsub, hzt]
  refine ⟨⟨yv, hyv_l2, hyv_z⟩, fun {yhat} _ hyhat_ae t phi ht ↦ ?_⟩
  have hw := hv_weak t phi ht
  change ⟪(WithLp.ofLp (observerVolterraMap stab G1 G2 K1 K2 z0 e t)).2 -
      (WithLp.ofLp z0).2, (phi : X)⟫_ℂ =
    ∫ s in Ioc 0 t,
      (⟪(WithLp.ofLp (observerVolterraMap stab G1 G2 K1 K2 z0 e s)).2,
          sys.generator.adjoint phi⟫_ℂ +
        ⟪K1 (WithLp.ofLp (observerVolterraMap stab G1 G2 K1 K2 z0 e s)).1 +
          K2 (WithLp.ofLp (observerVolterraMap stab G1 G2 K1 K2 z0 e s)).2,
          sys.controlAdj phi⟫_ℂ +
        ⟪stab.L (yv s - e s), (phi : X)⟫_ℂ) at hw
  rw [← hz_eq_v ht] at hw
  rw [hw]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioi_self : Ioc 0 t ⊆ Ioi 0) hyv_z,
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioi_self : Ioc 0 t ⊆ Ioi 0) hyhat_ae]
    with s hs_mem ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
  have hy_eq : yv s = yhat s := by
    have hsub : (⟨(WithLp.ofLp (z s)).2, hx1⟩ : sys.obsLambda.domain) =
        ⟨(WithLp.ofLp (z s)).2, hx2⟩ := Subtype.ext rfl
    rw [hy1, hy2, hsub]
  rw [← hz_eq_v hs_mem.1.le, hy_eq]

end GeneralObserverGenerator

end Papers.arxiv_2203_09871
