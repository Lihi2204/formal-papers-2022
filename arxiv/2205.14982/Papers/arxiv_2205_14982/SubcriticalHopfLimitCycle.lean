module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasmita Mukherjee, Sishu Shankar Muni,
   Hammed Olawale Fatoyinbo, "Dynamical Model of Mild Atherosclerosis: Applied Mathematical
   Aspects", arXiv:2205.14982, https://arxiv.org/abs/2205.14982. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14982.SubcriticalHopfReturn
public import PaperLib.Analysis.ODE.Chetaev

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# Subcritical Hopf Bifurcation: Unstable Limit-Cycle Direction and Orbital Instability

General $C^4$ planar subcritical Poincaré–Andronov–Hopf bifurcation theorem under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `exists_polarTurn_localForwardODESol`: reconstructs a $[0, 2\pi]$ polar shooting integral curve
  as a local forward ODE solution `ODE.IsLocalForwardODESol` in `Metric.ball 0 δ₁` mapping
  `(r, 0)` to `(r * Real.exp (ρ ⟨2π, _⟩), 0)`.
* `exists_subcriticalHopf_unstable_periodic_branch_canonical` and
  `exists_subcriticalHopf_unstable_periodic_branch`: whenever
  $\mathrm{tr}\,DF_x(\mu_0, x_{\mathrm{eq}}(\mu_0)) = 0$,
  $\det DF_x(\mu_0, x_{\mathrm{eq}}(\mu_0)) > 0$,
  $\frac{d}{d\mu}\mathrm{tr}\,DF_x(\mu, x_{\mathrm{eq}}(\mu))|_{\mu_0} < 0$, and
  $l_1(F_{\mu_0}, x_{\mathrm{eq}}(\mu_0)) > 0$ (`0 < Bifurcation.hopfFirstLyapunov`), the
  bifurcating periodic orbits $\gamma(s, \cdot)$ ($s \in (0, \varepsilon)$) emerge on the
  subcritical side $\mu_0 < \mu(s)$ as non-constant $T(s)$-periodic solutions that are orbitally
  unstable (`¬ ODE.IsOrbitallyStableIn (F (μ s)) U U (γ s)` and
  `¬ ODE.IsOrbitallyStableIn (F (μ s)) univ univ (γ s)`) and converge uniformly to
  $x_{\mathrm{eq}}(\mu_0)$ as $s \to 0^+$.
-/

public section

namespace Papers.arxiv_2205_14982

open Asymptotics Filter Matrix Metric ODE Set Topology
open scoped ContDiff NNReal

private lemma polarField_per_zsmul {g : ℝ → ℝ} (hg : Function.Periodic g (2 * Real.pi))
    (k : ℤ) (θ : ℝ) : g (θ - k * (2 * Real.pi)) = g θ := by
  simpa [zsmul_eq_mul] using (hg.zsmul k (θ - k * (2 * Real.pi))).symm

private lemma strictMono_surj_of_deriv_ge {σ g : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hσ0 : σ 0 = 0) (hd : ∀ s, HasDerivAt σ (g s) s) (hge : ∀ s, m ≤ g s) :
    StrictMono σ ∧ Function.Surjective σ := by
  have hdiff : Differentiable ℝ σ := fun s ↦ (hd s).differentiableAt
  have hmono : StrictMono σ :=
    strictMono_of_deriv_pos fun s ↦ by rw [(hd s).deriv]; exact lt_of_lt_of_le hm (hge s)
  have hsub : Monotone (fun u ↦ σ u - m * u) :=
    monotone_of_deriv_nonneg (hdiff.sub (differentiable_id.const_mul m)) fun u ↦ by
      rw [(show HasDerivAt (fun v ↦ σ v - m * v) (g u - m * 1) u by
        simpa using (hd u).fun_sub ((hasDerivAt_id u).const_mul m)).deriv]
      linarith [hge u]
  refine ⟨hmono, fun y ↦ ?_⟩
  let R : ℝ := (|y| + 1) / m
  have ha : σ (-R) ≤ y := by
    have := hsub (by linarith [div_pos (by positivity : 0 < |y| + 1) hm] : -R ≤ 0)
    have hmul : m * (-R) = -(|y| + 1) := by dsimp [R]; field_simp [hm.ne']
    linarith [hσ0, neg_abs_le y]
  have hb : y ≤ σ R := by
    have := hsub (div_pos (by positivity : 0 < |y| + 1) hm).le
    have hmul : m * R = |y| + 1 := by dsimp [R]; field_simp [hm.ne']
    linarith [hσ0, le_abs_self y]
  exact (intermediate_value_Icc (by linarith [div_pos (by positivity : 0 < |y| + 1) hm] : -R ≤ R)
    hdiff.continuous.continuousOn ⟨ha, hb⟩).imp fun _ hx ↦ hx.2

private lemma not_isOrbitallyStableIn_mono {f : ℝ × ℝ → ℝ × ℝ} {S₁ S₂ Ω₁ Ω₂ : Set (ℝ × ℝ)}
    {γ : ℝ → ℝ × ℝ} (hS : S₁ ⊆ S₂) (hΩ : Ω₁ ⊆ Ω₂) (hγ₀ : γ 0 ∈ S₁)
    (hγ_sol : ODE.IsGlobalForwardODESol f Ω₁ (γ 0) γ)
    (h_unstab : ¬ ODE.IsOrbitallyStableIn f S₁ Ω₁ γ) :
    ¬ ODE.IsOrbitallyStableIn f S₂ Ω₂ γ := by
  intro hstab
  apply h_unstab
  refine ⟨hγ_sol, hγ₀, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2.2 ε hε
  exact ⟨δ, hδ, fun T hT x hx hxS₁ ↦
    hδ_stab T hT x ⟨hx.1, hx.2.1, fun t ht ↦ hΩ (hx.2.2.1 t ht), hx.2.2.2⟩ (hS hxS₁)⟩

/-! ### 1. Single Polar Turn Local Forward ODE Solution -/

/-- Reconstructs a single `[0, 2π]` polar shooting integral curve `ρ` at fixed parameter `μ*` and
initial radius `r > 0` as a local forward ODE solution `x` inside `Metric.ball 0 δ₁` with
`x 0 = (r, 0)` and `x T_turn = (r * Real.exp (ρ ⟨2 * Real.pi, _⟩), 0)`. -/
theorem exists_polarTurn_localForwardODESol {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {I₀ : Set ℝ}
    {δ₁ ω₀ μs r : ℝ} (hI₀ : IsOpen I₀) (hμs : μs ∈ I₀) (hδ₁ : 0 < δ₁) (hω₀ : 0 < ω₀)
    (hr : 0 < r)
    (hG2 : ContDiffOn ℝ 2 G (I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ₁))
    (hzero : ∀ μ' ∈ I₀, G (μ', (0, 0)) = (0, 0))
    (hI₀_tube : ∀ μ' ∈ I₀, ∀ r' ∈ Ioo (-δ₁) δ₁, ∀ θ : ℝ,
      ω₀ / 2 < Bifurcation.polarAngularVel G μ' r' θ)
    {ρ : C(Icc (0 : ℝ) (2 * Real.pi), ℝ)}
    (hρ0 : ρ ⟨0, zero_mem_Icc_two_pi⟩ = 0)
    (hρ_bd : ∀ ϑ : Icc (0 : ℝ) (2 * Real.pi), |r * Real.exp (ρ ϑ)| < δ₁)
    (hρ_int : ∀ θ (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)),
      ρ ⟨θ, hθ⟩ = ∫ ϑ in (0 : ℝ)..θ, Bifurcation.polarSlope G μs
        (r * Real.exp (ρ (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le ϑ))) ϑ) :
    ∃ (T_turn : ℝ) (x : ℝ → ℝ × ℝ), 0 < T_turn ∧
      ODE.IsLocalForwardODESol (fun y ↦ G (μs, y)) (Metric.ball (0 : ℝ × ℝ) δ₁)
        (r, 0) T_turn x ∧
      x T_turn = (r * Real.exp (ρ ⟨2 * Real.pi, two_pi_mem_Icc⟩), 0) ∧
      (∀ t ∈ Icc 0 T_turn, ∃ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∃ rad > 0,
        x t = (rad * Real.cos θ, rad * Real.sin θ) ∧
        (∀ hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi),
          θ = 0 ∨ θ = 2 * Real.pi → rad = r * Real.exp (ρ ⟨θ, hθ⟩))) := by
  let K := Icc (0 : ℝ) (2 * Real.pi)
  let proj : ℝ → K := Set.projIcc (0 : ℝ) (2 * Real.pi) Real.two_pi_pos.le
  let R_fun : ℝ → ℝ := fun θ ↦ r * Real.exp (ρ (proj θ))
  have hR_bd : ∀ θ : ℝ, |R_fun θ| < δ₁ := fun θ ↦ hρ_bd (proj θ)
  have hmaps0 : ∀ μ' ∈ I₀, ∀ r' ∈ Ioo (-δ₁) δ₁, ∀ θ : ℝ,
      (μ', (r' * Real.cos θ, r' * Real.sin θ)) ∈ I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ₁ :=
    fun μ' hμ' r' hr' θ ↦ ⟨hμ', Metric.mem_ball.mpr (by
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt
        (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_cos_le_one θ)).trans_lt (abs_lt.mpr hr'))
        (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_sin_le_one θ)).trans_lt (abs_lt.mpr hr')))⟩
  have hG2' : ContDiffOn ℝ ((1 + 1 : ℕ∞) : ℕ∞ω) G (I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ₁) := by
    have h2 : ((1 + 1 : ℕ∞) : ℕ∞ω) = 2 := by decide
    rw [h2]; exact hG2
  have hang_smooth : ContDiffOn ℝ 1
      (fun q : (ℝ × ℝ) × ℝ ↦ Bifurcation.polarAngularVel G q.1.1 q.2 q.1.2)
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ₁) δ₁) :=
    Bifurcation.contDiffOn_polarAngularVel hI₀ hmaps0 hG2'
  have hslope_smooth : ContDiffOn ℝ 1
      (fun q : (ℝ × ℝ) × ℝ ↦ Bifurcation.polarSlope G q.1.1 q.2 q.1.2)
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ₁) δ₁) :=
    Bifurcation.contDiffOn_polarSlope hI₀ hmaps0
      (fun μ' hμ' r' hr' θ ↦ by linarith [hI₀_tube μ' hμ' r' hr' θ]) hG2'
  let ang : ℝ → ℝ := fun θ ↦ Bifurcation.polarAngularVel G μs (R_fun θ) θ
  have hang_cont : Continuous ang := by
    have hc_R : Continuous R_fun := continuous_const.mul (Real.continuous_exp.comp
      (ρ.continuous.comp continuous_projIcc))
    have hc_arg : Continuous (fun θ : ℝ ↦ ((μs, θ), R_fun θ)) :=
      (continuous_const.prodMk continuous_id).prodMk hc_R
    exact hang_smooth.continuousOn.comp_continuous hc_arg fun θ ↦
      ⟨⟨hμs, mem_univ _⟩, abs_lt.mp (hR_bd θ)⟩
  have hang_pos : ∀ θ : ℝ, ω₀ / 2 < ang θ := fun θ ↦
    hI₀_tube μs hμs (R_fun θ) (abs_lt.mp (hR_bd θ)) θ
  let S_rad : Set ℝ := (fun ϑ : K ↦ r * Real.exp (ρ ϑ)) '' univ
  have hS_comp : IsCompact S_rad :=
    isCompact_univ.image (continuous_const.mul (Real.continuous_exp.comp ρ.continuous))
  have hS_ne : S_rad.Nonempty :=
    ⟨r * Real.exp (ρ ⟨0, zero_mem_Icc_two_pi⟩), ⟨0, zero_mem_Icc_two_pi⟩, mem_univ _, rfl⟩
  have hK_comp : IsCompact K := isCompact_Icc
  have hK_ne : K.Nonempty := ⟨0, zero_mem_Icc_two_pi⟩
  have hang2_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Bifurcation.polarAngularVel G μs p.1 p.2)
      (S_rad ×ˢ K) := by
    refine hang_smooth.continuousOn.comp (continuousOn_const.prodMk continuousOn_snd |>.prodMk
      continuousOn_fst) fun p hp ↦ ?_
    rcases hp.1 with ⟨ϑ, -, hϑ⟩
    refine ⟨⟨hμs, mem_univ _⟩, ?_⟩
    dsimp only; rw [← hϑ]; exact abs_lt.mp (hρ_bd ϑ)
  obtain ⟨p_max, -, hp_max⟩ := (hS_comp.prod hK_comp).exists_isMaxOn (hS_ne.prod hK_ne) hang2_cont
  let M : ℝ := max (Bifurcation.polarAngularVel G μs p_max.1 p_max.2) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hang_le_M : ∀ θ : ℝ, ang θ ≤ M := fun θ ↦ by
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    have hθ'_mem : θ - k * (2 * Real.pi) ∈ K :=
      ⟨Int.sub_floor_div_mul_nonneg θ Real.two_pi_pos,
        (Int.sub_floor_div_mul_lt θ Real.two_pi_pos).le⟩
    have hR_mem : R_fun θ ∈ S_rad := ⟨proj θ, mem_univ _, rfl⟩
    have hper :=
      polarField_per_zsmul (Bifurcation.polarAngularVel_periodic (G := G) μs (R_fun θ)) k θ
    change Bifurcation.polarAngularVel G μs (R_fun θ) θ ≤ M
    rw [← hper]
    have hSK : (R_fun θ, θ - k * (2 * Real.pi)) ∈ S_rad ×ˢ K := ⟨hR_mem, hθ'_mem⟩
    exact (hp_max hSK).trans (le_max_left _ _)
  let tOf : ℝ → ℝ := fun θ ↦ ∫ ϑ in (0 : ℝ)..θ, 1 / ang ϑ
  have h_inv_cont : Continuous (fun θ : ℝ ↦ 1 / ang θ) :=
    continuous_const.div hang_cont fun θ ↦ by linarith [hang_pos θ]
  have htOf_deriv : ∀ θ : ℝ, HasDerivAt tOf (1 / ang θ) θ := fun θ ↦
    intervalIntegral.integral_hasDerivAt_right (h_inv_cont.intervalIntegrable 0 θ)
      (h_inv_cont.stronglyMeasurableAtFilter _ _) h_inv_cont.continuousAt
  have htOf_ge : ∀ θ : ℝ, 1 / M ≤ 1 / ang θ := fun θ ↦
    one_div_le_one_div_of_le (by linarith [hang_pos θ]) (hang_le_M θ)
  obtain ⟨htOf_mono, htOf_surj⟩ := strictMono_surj_of_deriv_ge (one_div_pos.mpr hM_pos)
    (by simp [tOf]) htOf_deriv htOf_ge
  let iso := htOf_mono.orderIsoOfSurjective tOf htOf_surj
  let θOf : ℝ → ℝ := fun t ↦ iso.symm t
  let T_turn : ℝ := tOf (2 * Real.pi)
  have hT_pos : 0 < T_turn := by dsimp only [T_turn]; simpa [tOf] using htOf_mono Real.two_pi_pos
  have hθOf_tOf : ∀ θ : ℝ, θOf (tOf θ) = θ := fun θ ↦ iso.symm_apply_apply θ
  have htOf_θOf : ∀ t : ℝ, tOf (θOf t) = t := fun t ↦ iso.apply_symm_apply t
  have hθOf_0 : θOf 0 = 0 := by simpa [tOf] using hθOf_tOf 0
  have hθOf_T : θOf T_turn = 2 * Real.pi := hθOf_tOf (2 * Real.pi)
  have hθOf_mem : ∀ t ∈ Icc 0 T_turn, θOf t ∈ K := fun t ht ↦
    ⟨hθOf_0 ▸ iso.symm.monotone ht.1, hθOf_T ▸ iso.symm.monotone ht.2⟩
  have hθOf_deriv : ∀ t : ℝ, HasDerivAt θOf (ang (θOf t)) t := fun t ↦ by
    simpa using HasDerivAt.of_local_left_inverse iso.symm.continuous.continuousAt
      (htOf_deriv (θOf t)) (one_div_pos.mpr (by linarith [hang_pos (θOf t)])).ne'
      (Filter.Eventually.of_forall htOf_θOf)
  let sl : ℝ → ℝ := fun θ ↦ Bifurcation.polarSlope G μs (R_fun θ) θ
  have hsl_cont : Continuous sl := by
    have hc_R : Continuous R_fun := continuous_const.mul (Real.continuous_exp.comp
      (ρ.continuous.comp continuous_projIcc))
    have hc_arg : Continuous (fun θ : ℝ ↦ ((μs, θ), R_fun θ)) :=
      (continuous_const.prodMk continuous_id).prodMk hc_R
    exact hslope_smooth.continuousOn.comp_continuous hc_arg fun θ ↦
      ⟨⟨hμs, mem_univ _⟩, abs_lt.mp (hR_bd θ)⟩
  let F_int : ℝ → ℝ := fun θ ↦ ∫ ϑ in (0 : ℝ)..θ, sl ϑ
  have hF_int_deriv : ∀ θ : ℝ, HasDerivAt F_int (sl θ) θ := fun θ ↦
    intervalIntegral.integral_hasDerivAt_right (hsl_cont.intervalIntegrable 0 θ)
      (hsl_cont.stronglyMeasurableAtFilter _ _) hsl_cont.continuousAt
  have hF_int_eq_ρ : ∀ θ (hθ : θ ∈ K), F_int θ = ρ ⟨θ, hθ⟩ := fun θ hθ ↦
    (hρ_int θ hθ).symm
  let x_aux : ℝ → ℝ × ℝ := fun t ↦
    (r * Real.exp (F_int (θOf t)) * Real.cos (θOf t),
     r * Real.exp (F_int (θOf t)) * Real.sin (θOf t))
  let x : ℝ → ℝ × ℝ := fun t ↦
    (R_fun (θOf t) * Real.cos (θOf t), R_fun (θOf t) * Real.sin (θOf t))
  have hx_eq_aux : EqOn x x_aux (Icc 0 T_turn) := fun t ht ↦ by
    have hθ := hθOf_mem t ht
    have hproj : proj (θOf t) = ⟨θOf t, hθ⟩ := Set.projIcc_of_mem Real.two_pi_pos.le hθ
    simp only [x, x_aux, R_fun, hproj, hF_int_eq_ρ (θOf t) hθ]
  have hx0 : x 0 = (r, 0) := by
    have hproj : proj 0 = ⟨0, zero_mem_Icc_two_pi⟩ :=
      Set.projIcc_of_mem Real.two_pi_pos.le zero_mem_Icc_two_pi
    simp [x, R_fun, hθOf_0, hproj, hρ0]
  have hxT : x T_turn = (r * Real.exp (ρ ⟨2 * Real.pi, two_pi_mem_Icc⟩), 0) := by
    have hproj : proj (2 * Real.pi) = ⟨2 * Real.pi, two_pi_mem_Icc⟩ :=
      Set.projIcc_of_mem Real.two_pi_pos.le two_pi_mem_Icc
    simp [x, R_fun, hθOf_T, hproj]
  have hx_ball : ∀ t ∈ Icc 0 T_turn, x t ∈ Metric.ball (0 : ℝ × ℝ) δ₁ := fun t _ ↦ by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have hbd := hR_bd (θOf t)
    exact max_lt
      (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_cos_le_one _)).trans_lt hbd)
      (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_sin_le_one _)).trans_lt hbd)
  have hG1 : ContDiffOn ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦
      G (q.1.1, (q.2 * Real.cos q.1.2, q.2 * Real.sin q.1.2)))
      ((I₀ ×ˢ univ) ×ˢ Ioo (-δ₁) δ₁) :=
    (hG2.of_le (by decide)).comp
      ((contDiff_fst.fst).prodMk ((contDiff_snd.mul (contDiff_fst.snd).cos).prodMk
        (contDiff_snd.mul (contDiff_fst.snd).sin))).contDiffOn
      fun q hq ↦ hmaps0 q.1.1 hq.1.1 q.2 hq.2 q.1.2
  have hx_deriv : ∀ t ∈ Icc 0 T_turn, HasDerivWithinAt x (G (μs, x t)) (Icc 0 T_turn) t := by
    intro t ht
    refine (HasDerivAt.hasDerivWithinAt ?_).congr hx_eq_aux (hx_eq_aux ht)
    let θ := θOf t
    let rt := R_fun θ
    have hrt_eq : r * Real.exp (F_int θ) = rt := by
      have hθ := hθOf_mem t ht
      have hproj : proj θ = ⟨θ, hθ⟩ := Set.projIcc_of_mem Real.two_pi_pos.le hθ
      dsimp only [rt, R_fun]; rw [hproj, hF_int_eq_ρ θ hθ]
    have hdθ : HasDerivAt θOf (ang θ) t := hθOf_deriv t
    have hdr_log : HasDerivAt (fun u ↦ F_int (θOf u)) (sl θ * ang θ) t := by
      simpa [Function.comp_def] using (hF_int_deriv θ).comp t hdθ
    have hdr : HasDerivAt (fun u ↦ r * Real.exp (F_int (θOf u)))
        (rt * (sl θ * ang θ)) t := by
      simpa only [Function.comp_def, ← mul_assoc, hrt_eq] using
        ((Real.hasDerivAt_exp (F_int θ)).comp t hdr_log).const_mul r
    have hdx := hdr.mul ((Real.hasDerivAt_cos θ).comp t hdθ)
    have hdy := hdr.mul ((Real.hasDerivAt_sin θ).comp t hdθ)
    have hang_ne : ang θ ≠ 0 := by linarith [hang_pos θ]
    have h_div_eq : sl θ * ang θ = Bifurcation.polarRadialVel G μs rt θ := by
      dsimp [sl, ang]; rw [Bifurcation.polarSlope_apply, div_mul_cancel₀ _ hang_ne]
    let Rmap : (ℝ × ℝ) × ℝ → ℝ × ℝ :=
      fun q ↦ G (q.1.1, (q.2 * Real.cos q.1.2, q.2 * Real.sin q.1.2))
    have hR0 : ∀ p ∈ (I₀ ×ˢ univ : Set (ℝ × ℝ)), Rmap (p, 0) = (0, 0) := fun p hp ↦ by
      simp only [Rmap, zero_mul]; exact hzero p.1 hp.1
    have hG_sm : (rt * (Bifurcation.polarDividedField G μs rt θ).1,
        rt * (Bifurcation.polarDividedField G μs rt θ).2) = G (μs, x t) := by
      have hsm := PaperLib.Dynamics.smul_hadamardDividedSlope_eq (R := Rmap)
        (hI₀.prod isOpen_univ) hδ₁ hG1 hR0 (p := (μs, θ))
        ⟨hμs, mem_univ θ⟩ (abs_lt.mp (hR_bd θ))
      simpa [Bifurcation.polarDividedField_apply, x, rt, θ, Rmap, Prod.ext_iff, Prod.fst_smul,
        Prod.snd_smul, smul_eq_mul] using hsm
    have h_rhs :
        (rt * (sl θ * ang θ) * Real.cos θ + r * Real.exp (F_int θ) * (-Real.sin θ * ang θ),
         rt * (sl θ * ang θ) * Real.sin θ + r * Real.exp (F_int θ) * (Real.cos θ * ang θ)) =
          G (μs, x t) := by
      rw [h_div_eq, hrt_eq, ← hG_sm]
      dsimp only [ang, rt]
      rw [Bifurcation.polarRadialVel_apply, Bifurcation.polarAngularVel_apply]
      ext <;> dsimp
      · linear_combination (R_fun θ * (Bifurcation.polarDividedField G μs (R_fun θ) θ).1) *
          Real.cos_sq_add_sin_sq θ
      · linear_combination (R_fun θ * (Bifurcation.polarDividedField G μs (R_fun θ) θ).2) *
          Real.cos_sq_add_sin_sq θ
    exact h_rhs ▸ hdx.prodMk hdy
  refine ⟨T_turn, x, hT_pos, ⟨hT_pos.le, hx0, hx_ball, hx_deriv⟩, hxT, fun t ht ↦ ?_⟩
  refine ⟨θOf t, hθOf_mem t ht, R_fun (θOf t), mul_pos hr (Real.exp_pos _), rfl, fun hθ _ ↦ ?_⟩
  have hproj : proj (θOf t) = ⟨θOf t, hθ⟩ := Set.projIcc_of_mem Real.two_pi_pos.le hθ
  dsimp only [R_fun]; rw [hproj]

/-! ### 2. Orbital Instability from Outward Polar Return -/

private lemma not_isOrbitallyStableIn_of_outward_return {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {I₀ : Set ℝ}
    {δ₁ ω₀ μs s η₂ η₁ : ℝ} (hI₀ : IsOpen I₀) (hμs : μs ∈ I₀) (hδ₁ : 0 < δ₁)
    (hω₀ : 0 < ω₀) (hs : 0 < s) (hη₂ : 0 < η₂) (hη₂_le : η₂ ≤ η₁ / 2)
    (hG2 : ContDiffOn ℝ 2 G (I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ₁))
    (hzero : ∀ μ' ∈ I₀, G (μ', (0, 0)) = (0, 0))
    (hI₀_tube : ∀ μ' ∈ I₀, ∀ r' ∈ Ioo (-δ₁) δ₁, ∀ θ : ℝ,
      ω₀ / 2 < Bifurcation.polarAngularVel G μ' r' θ)
    {ρFun : ℝ → C(Icc (0 : ℝ) (2 * Real.pi), ℝ)}
    (hρ_sol : ∀ r ∈ Icc s (s + η₁),
      (∀ ϑ : Icc (0 : ℝ) (2 * Real.pi), |r * Real.exp (ρFun r ϑ)| < δ₁) ∧
      ρFun r ⟨0, zero_mem_Icc_two_pi⟩ = 0 ∧
      ∀ θ (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)),
        ρFun r ⟨θ, hθ⟩ = ∫ ϑ in (0 : ℝ)..θ, Bifurcation.polarSlope G μs
          (r * Real.exp (ρFun r (Set.projIcc 0 (2 * Real.pi) Real.two_pi_pos.le ϑ))) ϑ)
    (hΦ_pos : ∀ r ∈ Ioc s (s + η₁), 0 < ρFun r ⟨2 * Real.pi, two_pi_mem_Icc⟩)
    (hΦ_step : ∀ r ∈ Icc s (s + η₂),
      r * Real.exp (ρFun r ⟨2 * Real.pi, two_pi_mem_Icc⟩) ≤ s + η₁)
    (hΦ_cont : ContinuousOn (fun r ↦ ρFun r ⟨2 * Real.pi, two_pi_mem_Icc⟩) (Icc s (s + η₁)))
    (hρs_2pi : ρFun s ⟨2 * Real.pi, two_pi_mem_Icc⟩ = 0)
    {γs : ℝ → ℝ × ℝ} (hγs0 : γs 0 = (s, 0))
    (hγs_sol : ODE.IsGlobalForwardODESol (fun y ↦ G (μs, y)) (Metric.ball (0 : ℝ × ℝ) δ₁)
      (s, 0) γs) :
    ¬ ODE.IsOrbitallyStableIn (fun y ↦ G (μs, y)) (Metric.ball (0 : ℝ × ℝ) δ₁)
      (Metric.ball (0 : ℝ × ℝ) δ₁) γs := by
  classical
  have hη₁ : 0 < η₁ := by linarith
  have hs_icc : s ∈ Icc s (s + η₁) := ⟨le_rfl, by linarith⟩
  obtain ⟨T_s, x_s, hTs_pos, hx_s_sol, hx_s_T, hx_s_polar⟩ :=
    exists_polarTurn_localForwardODESol hI₀ hμs hδ₁ hω₀ hs hG2 hzero hI₀_tube
      (hρ_sol s hs_icc).2.1 (hρ_sol s hs_icc).1 (hρ_sol s hs_icc).2.2
  have hx_s_T' : x_s T_s = (s, 0) := by
    rw [hx_s_T, hρs_2pi, Real.exp_zero, mul_one]
  have hG_lip : LocallyLipschitzOn (Metric.ball (0 : ℝ × ℝ) δ₁) (fun y ↦ G (μs, y)) := by
    have hc1 : ContDiffOn ℝ 1 (fun y : ℝ × ℝ ↦ G (μs, y)) (Metric.ball (0 : ℝ × ℝ) δ₁) :=
      (hG2.of_le (by decide)).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun y hy ↦ ⟨hμs, hy⟩
    exact hc1.locallyLipschitzOn (convex_ball 0 δ₁)
  have hγs_eq_turn : ∀ t ∈ Icc 0 T_s, γs t = x_s t := fun t ht ↦
    ODE.eqOn_Icc_of_locallyLipschitzOn hG_lip
      ⟨hTs_pos.le, hγs0, fun u hu ↦ hγs_sol.mem_domain hu.1,
        fun u hu ↦ hγs_sol.hasDerivWithinAt hu.1 |>.mono (Icc_subset_Ici_self)⟩
      hx_s_sol ht
  have hγs_T_eq : γs T_s = (s, 0) := by
    rw [hγs_eq_turn T_s ⟨hTs_pos.le, le_rfl⟩, hx_s_T']
  have hγs_shift : ∀ t ≥ 0, γs (t + T_s) = γs t := fun t ht ↦ by
    have hshift : ODE.IsGlobalForwardODESol (fun y ↦ G (μs, y)) (Metric.ball (0 : ℝ × ℝ) δ₁)
        (s, 0) (fun u ↦ γs (u + T_s)) := by
      refine ⟨by simpa using hγs_T_eq, fun u (hu : 0 ≤ u) ↦ hγs_sol.mem_domain (by linarith),
        fun u (hu : 0 ≤ u) ↦ ?_⟩
      have hd := hγs_sol.hasDerivWithinAt (by linarith : 0 ≤ u + T_s)
      have hmap : MapsTo (fun v : ℝ ↦ v + T_s) (Ici 0) (Ici 0) :=
        fun v (hv : 0 ≤ v) ↦ add_nonneg hv hTs_pos.le
      simpa only [Function.comp_def, one_smul] using
        hd.scomp u ((hasDerivAt_id' u).add_const T_s).hasDerivWithinAt hmap
    exact ODE.eqOn_Ici_of_locallyLipschitzOn hG_lip hshift hγs_sol ht
  have hγs_image : ∀ t ≥ 0, γs t ∈ x_s '' Icc 0 T_s := fun t ht ↦ by
    let k : ℕ := ⌊t / T_s⌋₊
    have hk_le : (k : ℝ) * T_s ≤ t :=
      (le_div_iff₀ hTs_pos).mp (Nat.floor_le (div_nonneg ht hTs_pos.le))
    have hk_lt : t < ((k : ℝ) + 1) * T_s :=
      (div_lt_iff₀ hTs_pos).mp (Nat.lt_floor_add_one (t / T_s))
    have hper_k : ∀ n : ℕ, ∀ u ≥ 0, γs (u + n * T_s) = γs u := fun n ↦ by
      induction n with
      | zero => intro u _; simp
      | succ n ih =>
        intro u hu
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hγs_shift (u + n * T_s) (by positivity),
          ih u hu]
    let τ : ℝ := t - k * T_s
    have hτ : τ ∈ Icc 0 T_s := ⟨by linarith, by linarith⟩
    have ht_eq : γs t = x_s τ := by
      rw [show t = τ + k * T_s by ring, hper_k k τ hτ.1, hγs_eq_turn τ hτ]
    exact ⟨τ, hτ, ht_eq.symm⟩
  let Γ : Set (ℝ × ℝ) := x_s '' Icc 0 T_s
  let K_exit : Set (ℝ × ℝ) := Icc (s + η₂) (s + η₁) ×ˢ ({0} : Set ℝ)
  have hΓ_comp : IsCompact Γ :=
    isCompact_Icc.image_of_continuousOn (ODE.IsLocalForwardODESol.continuousOn hx_s_sol)
  have hK_comp : IsCompact K_exit := isCompact_Icc.prod isCompact_singleton
  have hΓ_ne : Γ.Nonempty := ⟨x_s 0, 0, ⟨le_rfl, hTs_pos.le⟩, rfl⟩
  have hK_ne : K_exit.Nonempty := ⟨(s + η₂, 0), ⟨le_rfl, by linarith⟩, mem_singleton 0⟩
  have hdisj : Disjoint Γ K_exit := by
    rw [Set.disjoint_iff]
    rintro p ⟨⟨t, ht, rfl⟩, ⟨hp1, hp2⟩⟩
    rw [mem_singleton_iff] at hp2
    obtain ⟨θ, hθK, rad, hrad, hx_eq, hend⟩ := hx_s_polar t ht
    rw [hx_eq] at hp1 hp2
    have hsin0 : Real.sin θ = 0 := (mul_eq_zero.mp hp2).resolve_left hrad.ne'
    have hcos_pos : 0 ≤ Real.cos θ := by
      have : 0 < rad * Real.cos θ := by linarith [hp1.1]
      exact (mul_pos_iff.mp this).elim (fun h ↦ h.2.le) (fun h ↦ absurd h.1 hrad.not_gt)
    have hθ_end : θ = 0 ∨ θ = 2 * Real.pi := by
      rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
      have hk_lo : (0 : ℝ) ≤ k := by
        have : 0 ≤ (k : ℝ) * Real.pi := hk ▸ hθK.1
        exact nonneg_of_mul_nonneg_left this Real.pi_pos
      have hk_hi : (k : ℝ) ≤ 2 := by
        have : (k : ℝ) * Real.pi ≤ 2 * Real.pi := hk ▸ hθK.2
        exact le_of_mul_le_mul_right this Real.pi_pos
      have hk02 : k = 0 ∨ k = 1 ∨ k = 2 := by
        have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast hk_lo
        have hk2 : k ≤ (2 : ℤ) := by exact_mod_cast hk_hi
        omega
      rcases hk02 with rfl | rfl | rfl
      · left; norm_num at hk; linarith
      · exfalso; rw [Int.cast_one, one_mul] at hk; rw [← hk, Real.cos_pi] at hcos_pos; linarith
      · right; push_cast at hk; linarith
    have hrad_s : rad = s := by
      rw [hend hθK hθ_end]
      rcases hθ_end with rfl | rfl
      · rw [(hρ_sol s hs_icc).2.1, Real.exp_zero, mul_one]
      · rw [hρs_2pi, Real.exp_zero, mul_one]
    have hle : rad * Real.cos θ ≤ s := by
      rw [hrad_s]; exact mul_le_of_le_one_right hs.le (Real.cos_le_one θ)
    linarith [hp1.1]
  have hdist_cont : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ dist p.1 p.2) (K_exit ×ˢ Γ) :=
    continuous_dist.continuousOn
  obtain ⟨⟨q_min, y_min⟩, hmem_min, h_min⟩ :=
    (hK_comp.prod hΓ_comp).exists_isMinOn (hK_ne.prod hΓ_ne) hdist_cont
  let ε₀ : ℝ := dist q_min y_min
  have hε₀ : 0 < ε₀ :=
    dist_pos.mpr fun heq ↦ Set.disjoint_left.mp hdisj (heq ▸ hmem_min.2) hmem_min.1
  intro hstab
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2.2 ε₀ hε₀
  let r₀ : ℝ := s + min (η₂ / 2) (δ / 2)
  have hr₀_gt : s < r₀ := by dsimp [r₀]; linarith [lt_min (half_pos hη₂) (half_pos hδ)]
  have hr₀_lt : r₀ < s + η₂ := by
    dsimp [r₀]; linarith [min_le_left (η₂ / 2) (δ / 2), half_lt_self hη₂]
  have hr₀_δ : ‖((r₀, (0 : ℝ)) - γs 0)‖ < δ := by
    rw [hγs0, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_zero, max_eq_left (abs_nonneg _), abs_of_pos (sub_pos.mpr hr₀_gt)]
    dsimp [r₀]; linarith [min_le_right (η₂ / 2) (δ / 2), half_lt_self hδ]
  let Φ_slice : ℝ → ℝ := fun r ↦ ρFun r ⟨2 * Real.pi, two_pi_mem_Icc⟩
  let stepR : ℝ → ℝ := fun r ↦ r * Real.exp (Φ_slice r)
  let rSeq : ℕ → ℝ := Nat.rec r₀ (fun _ r ↦ stepR r)
  have hstep_reach : ∀ n : ℕ, (∀ k ≤ n, rSeq k < s + η₂) →
      r₀ ≤ rSeq (n + 1) ∧ rSeq (n + 1) ≤ s + η₁ ∧
      ∃ (t_n : ℝ) (x_n : ℝ → ℝ × ℝ), 0 ≤ t_n ∧
        ODE.IsLocalForwardODESol (fun y ↦ G (μs, y)) (Metric.ball (0 : ℝ × ℝ) δ₁)
          (r₀, 0) t_n x_n ∧ x_n t_n = (rSeq (n + 1), 0) := by
    intro n
    induction n with
    | zero =>
      intro hlt0
      have hr₀_mem : r₀ ∈ Icc s (s + η₁) := ⟨hr₀_gt.le, (hlt0 0 le_rfl).le.trans (by linarith)⟩
      obtain ⟨T_turn, x_turn, hTt_pos, hxt_sol, hxt_T, -⟩ :=
        exists_polarTurn_localForwardODESol hI₀ hμs hδ₁ hω₀ (lt_trans hs hr₀_gt) hG2 hzero
          hI₀_tube (hρ_sol r₀ hr₀_mem).2.1 (hρ_sol r₀ hr₀_mem).1 (hρ_sol r₀ hr₀_mem).2.2
      have hr₁_gt : r₀ < rSeq 1 := by
        change r₀ < r₀ * Real.exp (Φ_slice r₀)
        have hpos : 0 < Φ_slice r₀ := hΦ_pos r₀ ⟨hr₀_gt, hr₀_mem.2⟩
        exact lt_mul_of_one_lt_right (lt_trans hs hr₀_gt) (Real.one_lt_exp_iff.mpr hpos)
      have hr₁_le : rSeq 1 ≤ s + η₁ := hΦ_step r₀ ⟨hr₀_gt.le, (hlt0 0 le_rfl).le⟩
      exact ⟨hr₁_gt.le, hr₁_le, T_turn, x_turn, hTt_pos.le, hxt_sol, hxt_T⟩
    | succ n ih =>
      intro hlt
      obtain ⟨hrn_ge, hrn_le, t_n, x_n, htn_nonneg, hxn_sol, hxn_end⟩ :=
        ih fun k hk ↦ hlt k (Nat.le_succ_of_le hk)
      have hrn_lt : rSeq (n + 1) < s + η₂ := hlt (n + 1) le_rfl
      have hrn_mem : rSeq (n + 1) ∈ Icc s (s + η₁) := ⟨by linarith, hrn_le⟩
      have hrn_pos : 0 < rSeq (n + 1) := by linarith
      obtain ⟨T_turn, y_turn, hTt_pos, hyt_sol, hyt_T, -⟩ :=
        exists_polarTurn_localForwardODESol hI₀ hμs hδ₁ hω₀ hrn_pos hG2 hzero
          hI₀_tube (hρ_sol (rSeq (n + 1)) hrn_mem).2.1 (hρ_sol (rSeq (n + 1)) hrn_mem).1
          (hρ_sol (rSeq (n + 1)) hrn_mem).2.2
      have hrn1_gt : rSeq (n + 1) < rSeq (n + 2) := by
        change rSeq (n + 1) < rSeq (n + 1) * Real.exp (Φ_slice (rSeq (n + 1)))
        have hpos : 0 < Φ_slice (rSeq (n + 1)) :=
          hΦ_pos (rSeq (n + 1)) ⟨by linarith, hrn_le⟩
        exact lt_mul_of_one_lt_right hrn_pos (Real.one_lt_exp_iff.mpr hpos)
      have hrn1_le : rSeq (n + 2) ≤ s + η₁ :=
        hΦ_step (rSeq (n + 1)) ⟨by linarith, hrn_lt.le⟩
      have hyt_sol' : ODE.IsLocalForwardODESol (fun y ↦ G (μs, y)) (Metric.ball (0 : ℝ × ℝ) δ₁)
          (x_n t_n) T_turn y_turn := by rwa [hxn_end]
      refine ⟨hrn_ge.trans hrn1_gt.le, hrn1_le, t_n + T_turn,
        ODE.glueForward t_n x_n y_turn, add_nonneg htn_nonneg hTt_pos.le,
        hxn_sol.glue hyt_sol', ?_⟩
      rw [ODE.glueForward_of_gt x_n y_turn (by linarith : t_n < t_n + T_turn),
        show t_n + T_turn - t_n = T_turn by ring]
      exact hyt_T
  have hex_ge : ∃ n : ℕ, s + η₂ ≤ rSeq n := by
    by_contra hno
    push Not at hno
    have h_in : ∀ n : ℕ, rSeq n ∈ Icc r₀ (s + η₂) := fun n ↦ by
      cases n with
      | zero => exact ⟨le_rfl, (hno 0).le⟩
      | succ m =>
        have h1 := (hstep_reach m fun k _ ↦ hno k).1
        exact ⟨h1, (hno (m + 1)).le⟩
    have hI_comp : IsCompact (Icc r₀ (s + η₂)) := isCompact_Icc
    have hI_ne : (Icc r₀ (s + η₂)).Nonempty := ⟨r₀, le_rfl, hr₀_lt.le⟩
    have hI_sub : Icc r₀ (s + η₂) ⊆ Icc s (s + η₁) := fun r hr ↦
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    obtain ⟨r_m, hr_m, hmin⟩ := hI_comp.exists_isMinOn hI_ne (hΦ_cont.mono hI_sub)
    let m : ℝ := Φ_slice r_m
    have hm_pos : 0 < m := hΦ_pos r_m ⟨by linarith [hr_m.1], by linarith [hr_m.2]⟩
    have hgeom : ∀ n : ℕ, r₀ * (Real.exp m) ^ n ≤ rSeq n := fun n ↦ by
      induction n with
      | zero => simp [rSeq]
      | succ n ih =>
        have hle : m ≤ Φ_slice (rSeq n) := hmin (h_in n)
        have hrn_pos : 0 < rSeq n := by linarith [(h_in n).1, hs, hr₀_gt]
        change r₀ * (Real.exp m) ^ (n + 1) ≤ rSeq n * Real.exp (Φ_slice (rSeq n))
        calc r₀ * (Real.exp m) ^ (n + 1) = (r₀ * (Real.exp m) ^ n) * Real.exp m := by ring
          _ ≤ rSeq n * Real.exp m :=
              mul_le_mul_of_nonneg_right ih (Real.exp_pos m).le
          _ ≤ rSeq n * Real.exp (Φ_slice (rSeq n)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hrn_pos.le
    have htend : Tendsto (fun n : ℕ ↦ r₀ * (Real.exp m) ^ n) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_exp_iff.mpr hm_pos)).const_mul_atTop
        (lt_trans hs hr₀_gt)
    obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop (s + η₂)).exists
    have hlt := hno N
    linarith [hgeom N]
  let N : ℕ := @Nat.find _ (Classical.decPred _) hex_ge
  have hN_ge : s + η₂ ≤ rSeq N := @Nat.find_spec _ (Classical.decPred _) hex_ge
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0] at hN_ge
    change s + η₂ ≤ r₀ at hN_ge
    linarith
  obtain ⟨N₀, hN_succ⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
  have hlt_lt : ∀ k ≤ N₀, rSeq k < s + η₂ := fun k hk ↦ by
    have hltN : k < N := by rw [hN_succ]; exact Nat.lt_succ_of_le hk
    exact lt_of_not_ge (@Nat.find_min _ (Classical.decPred _) hex_ge k hltN)
  obtain ⟨_, hrN_le, t_N, x_N, htN_nonneg, hxN_sol, hxN_end⟩ := hstep_reach N₀ hlt_lt
  rw [Nat.succ_eq_add_one] at hN_succ
  rw [← hN_succ] at hrN_le hxN_end
  have hxN_mem_K : x_N t_N ∈ K_exit := by
    rw [hxN_end]; exact ⟨⟨hN_ge, hrN_le⟩, mem_singleton 0⟩
  have hxN_0_mem : x_N 0 ∈ Metric.ball (0 : ℝ × ℝ) δ₁ :=
    hxN_sol.mem_domain ⟨le_rfl, htN_nonneg⟩
  have hxN_0_dist : ‖x_N 0 - γs 0‖ < δ := by
    rw [hxN_sol.apply_zero]; exact hr₀_δ
  have hxN_sol' : ODE.IsLocalForwardODESol (fun y ↦ G (μs, y)) (Metric.ball (0 : ℝ × ℝ) δ₁)
      (x_N 0) t_N x_N := hxN_sol.apply_zero.symm ▸ hxN_sol
  obtain ⟨s', hs', hs'_lt⟩ :=
    hδ_stab t_N htN_nonneg x_N hxN_sol' hxN_0_mem hxN_0_dist t_N ⟨htN_nonneg, le_rfl⟩
  have hmin_dist : ε₀ ≤ dist (x_N t_N) (γs s') :=
    h_min (mk_mem_prod hxN_mem_K (hγs_image s' hs'))
  rw [dist_eq_norm] at hmin_dist
  linarith

/-! ### 3. Canonical and General Planar Subcritical Hopf Instability Theorems -/

/-- **Canonical $C^4$ planar subcritical Hopf theorem**: for a canonical skew-symmetric family `G`
with `DV(0, 0) = !![0, -ω₀; ω₀, 0]` (`0 < ω₀`), `deriv trace < 0`, and
`0 < Bifurcation.hopfFirstLyapunov (fun y ↦ G (μ₀, y)) (0, 0)`, non-constant $T(s)$-periodic
orbits bifurcate into `μ₀ < μ s` and are orbitally unstable in `Metric.ball 0 δ₁` (and hence in
any open neighborhood `U_G ⊆ Ω(μ s)` and `univ`). -/
theorem exists_subcriticalHopf_unstable_periodic_branch_canonical
    {G : ℝ × (ℝ × ℝ) → ℝ × ℝ} {Ω : Set (ℝ × (ℝ × ℝ))}
    (hΩ : IsOpen Ω) {μ₀ ω₀ : ℝ} (hω₀ : 0 < ω₀) (hmem : (μ₀, (0, 0)) ∈ Ω)
    (hG : ContDiffOn ℝ 4 G Ω)
    (hzero : ∀ᶠ μ in 𝓝 μ₀, G (μ, (0, 0)) = (0, 0))
    (hLin : PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ₀, y)) (0, 0) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => -ω₀ | 1, 0 => ω₀ | 1, 1 => 0)
    (htrans : deriv (fun μ ↦
      (PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ, y)) (0, 0)).trace) μ₀ < 0)
    (hlyap : 0 < Bifurcation.hopfFirstLyapunov (fun y ↦ G (μ₀, y)) (0, 0)) :
    ∃ (I₀ : Set ℝ) (δ₁ ε : ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
      IsOpen I₀ ∧ μ₀ ∈ I₀ ∧ 0 < δ₁ ∧ 0 < ε ∧
      I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ₁ ⊆ Ω ∧
      ContinuousOn μ (Ico 0 ε) ∧ μ 0 = μ₀ ∧
      (∀ s ∈ Ioo 0 ε, μ s ∈ I₀ ∧ μ₀ < μ s) ∧
      ContinuousOn T (Ico 0 ε) ∧ T 0 = 2 * Real.pi / ω₀ ∧
      ContinuousOn (Function.uncurry γ) (Ioo 0 ε ×ˢ univ) ∧
      (∀ s ∈ Ioo 0 ε,
        Bifurcation.IsNonconstantPeriodicSol (fun y ↦ G (μ s, y)) (Metric.ball (0 : ℝ × ℝ) δ₁)
          (T s) (γ s) ∧
        ¬ ODE.IsOrbitallyStableIn (fun y ↦ G (μ s, y)) (Metric.ball (0 : ℝ × ℝ) δ₁)
          (Metric.ball (0 : ℝ × ℝ) δ₁) (γ s)) ∧
      (∀ δ > 0, ∀ᶠ s in 𝓝[>] 0, ∀ t : ℝ, ‖γ s t‖ < δ) := by
  obtain ⟨I₀, δ₁, ε, μ, ρImp, hI₀, hμ₀_I₀, hδ₁, hε, hI₀_sub, hzero_I₀, hI₀_tube,
    hμ_smooth, hμ_0, hμ_in, hμ_gt, hrad_bd, hρ_smooth, hρ_bdy, hρ_int, h_out⟩ :=
    exists_subcriticalHopf_return_data hΩ hω₀ hmem hG hzero hLin htrans hlyap
  have hG3 : ContDiffOn ℝ ((2 + 1 : ℕ∞) : ℕ∞ω) G Ω := by
    have h3 : ((2 + 1 : ℕ∞) : ℕ∞ω) ≤ (4 : ℕ∞ω) := by decide
    exact hG.of_le h3
  have hG2 : ContDiffOn ℝ 2 G (I₀ ×ˢ Metric.ball (0 : ℝ × ℝ) δ₁) :=
    (hG.of_le (by decide)).mono hI₀_sub
  have h0_ang : ∀ θ : ℝ, Bifurcation.polarAngularVel G (μ 0) 0 θ = ω₀ := fun θ ↦ by
    rw [hμ_0]
    exact (Bifurcation.polarSlope_zero_center
      ((hG.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt (by simp)) hLin θ).1
  obtain ⟨T, γ, hT_smooth, hT_0, hγ_cont, hγ_bd, hγ_sol⟩ :=
    Bifurcation.exists_periodicSol_of_polarSlope (k := 2) (by decide) hI₀ hδ₁ hω₀ hε
      (fun μ' hμ' r hr θ ↦ (hI₀_tube μ' hμ' r hr θ).1) hI₀_sub hG3 hzero_I₀
      (fun μ' hμ' r hr θ ↦ (hI₀_tube μ' hμ' r hr θ).2) hμ_smooth hμ_in h0_ang hρ_smooth hρ_bdy
      (fun s hs ϑ ↦ (hrad_bd s hs).1 ϑ) hρ_int
  refine ⟨I₀, δ₁, ε, μ, T, γ, hI₀, hμ₀_I₀, hδ₁, hε, hI₀_sub,
    hμ_smooth.continuousOn.mono (Ico_subset_Ioo_left (neg_lt_zero.mpr hε)), hμ_0,
    fun s hs ↦ ⟨hμ_in s (Ioo_subset_Ioo_left (neg_lt_zero.mpr hε).le hs), hμ_gt s hs⟩,
    hT_smooth.continuousOn.mono (Ico_subset_Ioo_left (neg_lt_zero.mpr hε)), hT_0, hγ_cont,
    fun s hs ↦ ?_, fun δ hδ ↦ ?_⟩
  · have hsol := (hγ_sol s hs).2.2
    have hγ0 := (hγ_sol s hs).1
    have hmem_ball : ∀ t : ℝ, γ s t ∈ Metric.ball (0 : ℝ × ℝ) δ₁ := fun t ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖γ s t‖ ≤ s * Real.exp ‖ρImp (s, μ s)‖ := hγ_bd s hs t
        _ < δ₁ := by
            simpa [abs_of_pos hs.1] using
              (hrad_bd s (Ioo_subset_Ioo_left (neg_lt_zero.mpr hε).le hs)).2.1
    have hsol_ball : Bifurcation.IsNonconstantPeriodicSol (fun y ↦ G (μ s, y))
        (Metric.ball (0 : ℝ × ℝ) δ₁) (T s) (γ s) :=
      Bifurcation.isNonconstantPeriodicSol_iff.mpr
        ⟨hsol.period_pos, hsol.periodic, hmem_ball, hsol.hasDerivAt, hsol.exists_ne⟩
    have hglobal_ball : ODE.IsGlobalForwardODESol (fun y ↦ G (μ s, y))
        (Metric.ball (0 : ℝ × ℝ) δ₁) (s, 0) (γ s) :=
      ⟨hγ0, fun t _ ↦ hmem_ball t, fun t _ ↦ (hsol.hasDerivAt t).hasDerivWithinAt⟩
    obtain ⟨η₂, η₁, hη₂, hη₂_le, hρ_sol, hΦ_pos, hΦ_step, hΦ_cont⟩ := h_out s hs
    have hρs_2pi : ρImp (s, μ s) ⟨2 * Real.pi, two_pi_mem_Icc⟩ = 0 :=
      (hρ_bdy s (Ioo_subset_Ioo_left (neg_lt_zero.mpr hε).le hs)).2
    have hunstab := not_isOrbitallyStableIn_of_outward_return hI₀ (hμ_in s
      (Ioo_subset_Ioo_left (neg_lt_zero.mpr hε).le hs)) hδ₁ hω₀ hs.1 hη₂ hη₂_le hG2 hzero_I₀
      (fun μ' hμ' r' hr' θ ↦ (hI₀_tube μ' hμ' r' hr' θ).2)
      hρ_sol hΦ_pos hΦ_step hΦ_cont hρs_2pi hγ0 hglobal_ball
    exact ⟨hsol_ball, hunstab⟩
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min ε (δ / Real.exp 1), lt_min hε (div_pos hδ (Real.exp_pos 1)),
      fun s hs hs_pos t ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hs
    have hs_mem : s ∈ Ioo 0 ε := ⟨hs_pos, lt_of_lt_of_le hs (min_le_left _ _)⟩
    have hρ_lt : ‖ρImp (s, μ s)‖ < 1 :=
      (hrad_bd s (Ioo_subset_Ioo_left (neg_lt_zero.mpr hε).le hs_mem)).2.2
    calc ‖γ s t‖ ≤ s * Real.exp ‖ρImp (s, μ s)‖ := hγ_bd s hs_mem t
      _ ≤ s * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_lt_exp.mpr hρ_lt).le hs_pos.le
      _ < (δ / Real.exp 1) * Real.exp 1 :=
          mul_lt_mul_of_pos_right (lt_of_lt_of_le hs (min_le_right _ _)) (Real.exp_pos 1)
      _ = δ := div_mul_cancel₀ _ (Real.exp_pos 1).ne'

/-- **General $C^4$ planar subcritical Poincaré–Andronov–Hopf bifurcation theorem**:
if `F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)` is `C^4` on `I ×ˢ U`, `xEq` is a continuous equilibrium branch
near `μ₀` with `det DF_x(μ₀, xEq μ₀) > 0`, `tr DF_x(μ₀, xEq μ₀) = 0`,
`deriv (fun μ ↦ (planarDerivMatrix (F μ) (xEq μ)).trace) μ₀ < 0`, and
`0 < Bifurcation.hopfFirstLyapunov (F μ₀) (xEq μ₀)`, then non-constant $T(s)$-periodic orbits
`γ s` emerge on the subcritical side `μ₀ < μ s`, shrink to `xEq μ₀` as `s → 0⁺`, and are
orbitally unstable (`¬ ODE.IsOrbitallyStableIn (F (μ s)) U U (γ s)` and
`¬ ODE.IsOrbitallyStableIn (F (μ s)) univ univ (γ s)`). -/
theorem exists_subcriticalHopf_unstable_periodic_branch {F : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {I : Set ℝ} {U : Set (ℝ × ℝ)} {xEq : ℝ → ℝ × ℝ} {μ₀ : ℝ}
    (hI : IsOpen I) (hμ₀ : μ₀ ∈ I) (hU : IsOpen U) (hx₀ : xEq μ₀ ∈ U)
    (hF : ContDiffOn ℝ 4 (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2) (I ×ˢ U))
    (hxEq : ContinuousAt xEq μ₀) (hzero : ∀ᶠ μ in 𝓝 μ₀, F μ (xEq μ) = 0)
    (hdet : 0 < (PaperLib.Dynamics.planarDerivMatrix (F μ₀) (xEq μ₀)).det)
    (htr : (PaperLib.Dynamics.planarDerivMatrix (F μ₀) (xEq μ₀)).trace = 0)
    (htrans : deriv (fun μ ↦ (PaperLib.Dynamics.planarDerivMatrix (F μ) (xEq μ)).trace) μ₀ < 0)
    (hlyap : 0 < Bifurcation.hopfFirstLyapunov (F μ₀) (xEq μ₀)) :
    ∃ (ε : ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
      0 < ε ∧ ContinuousOn μ (Ico 0 ε) ∧ μ 0 = μ₀ ∧
      (∀ s ∈ Ioo 0 ε, μ₀ < μ s) ∧
      ContinuousOn T (Ico 0 ε) ∧
      T 0 = 2 * Real.pi /
        Real.sqrt (PaperLib.Dynamics.planarDerivMatrix (F μ₀) (xEq μ₀)).det ∧
      ContinuousOn (Function.uncurry γ) (Ioo 0 ε ×ˢ univ) ∧
      (∀ s ∈ Ioo 0 ε,
        Bifurcation.IsNonconstantPeriodicSol (F (μ s)) U (T s) (γ s) ∧
        ¬ ODE.IsOrbitallyStableIn (F (μ s)) U U (γ s) ∧
        ¬ ODE.IsOrbitallyStableIn (F (μ s)) univ univ (γ s)) ∧
      (∀ δ > 0, ∀ᶠ s in 𝓝[>] 0, ∀ t : ℝ, ‖γ s t - xEq μ₀‖ < δ) := by
  let H : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ F p.1 p.2
  have hF_open : IsOpen (I ×ˢ U) := hI.prod hU
  have hmem₀ : (μ₀, xEq μ₀) ∈ I ×ˢ U := ⟨hμ₀, hx₀⟩
  have hH_at : ContDiffAt ℝ 4 H (μ₀, xEq μ₀) := hF.contDiffAt (hF_open.mem_nhds hmem₀)
  let M₀ := PaperLib.Dynamics.planarDerivMatrix (F μ₀) (xEq μ₀)
  let e₀ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := PaperLib.Dynamics.linearEquivOfDetNeZero M₀ hdet.ne'
  have he₀_eq : (e₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = PaperLib.Dynamics.matToPlanarCLM M₀ := by
    refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext ?_ ?_ <;>
      simp [e₀, PaperLib.Dynamics.linearEquivOfDetNeZero_apply,
        PaperLib.Dynamics.matToPlanarCLM_apply]
  have hDFx₀ : fderiv ℝ H (μ₀, xEq μ₀) ∘SL ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) =
      (e₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    have hslice := (hH_at.differentiableAt (by simp)).hasFDerivAt.comp (xEq μ₀)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) μ₀ (xEq μ₀))
    rw [he₀_eq, ← PaperLib.Dynamics.fderiv_eq_matToPlanarCLM (F μ₀) (xEq μ₀), ← hslice.fderiv]
    rfl
  have hinv : (fderiv ℝ H (μ₀, xEq μ₀) ∘SL ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    rw [hDFx₀]
    exact ContinuousLinearMap.IsInvertible.of_inverse
      (g := (e₀.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
      (ContinuousLinearMap.ext fun v ↦ e₀.apply_symm_apply v)
      (ContinuousLinearMap.ext fun v ↦ e₀.symm_apply_apply v)
  obtain ⟨U_imp, hU_imp_open, hμ₀_imp, hg_smooth⟩ :=
    hF.exists_isOpen_contDiffOn_implicitFunction hF_open hmem₀ (by decide) hinv
  change μ₀ ∈ U_imp at hμ₀_imp
  let g : ℝ → ℝ × ℝ := hH_at.implicitFunction (by decide) hinv
  have hg_0 : g μ₀ = xEq μ₀ := hH_at.implicitFunction_apply_self (by decide) hinv
  have hF0 : F μ₀ (xEq μ₀) = 0 := hzero.self_of_nhds
  have hg_zero : ∀ᶠ μ in 𝓝 μ₀, F μ (g μ) = 0 := by
    filter_upwards [hH_at.eventually_apply_implicitFunction (by decide) hinv] with μ hμ
    exact hμ.trans hF0
  have hg_cont : ContinuousAt g μ₀ :=
    (hg_smooth.contDiffAt (hU_imp_open.mem_nhds hμ₀_imp)).continuousAt
  have hxEq_eq_g : xEq =ᶠ[𝓝 μ₀] g := by
    let c₀ : ℝ := (max ‖(e₀.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ 1)⁻¹
    have hc₀ : 0 < c₀ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    have hc₀_le : ∀ v : ℝ × ℝ, c₀ * ‖v‖ ≤ ‖e₀ v‖ := fun v ↦ by
      have h1 : ‖v‖ = ‖(e₀.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (e₀ v)‖ := by
        simp [ContinuousLinearEquiv.coe_coe]
      have h2 := ContinuousLinearMap.le_opNorm (e₀.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (e₀ v)
      have h3 : ‖(e₀.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ ≤ c₀⁻¹ := by
        dsimp [c₀]; rw [inv_inv]; exact le_max_left _ _
      calc c₀ * ‖v‖ ≤ c₀ * (c₀⁻¹ * ‖e₀ v‖) := mul_le_mul_of_nonneg_left
              (h1.symm ▸ h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))) hc₀.le
        _ = ‖e₀ v‖ := by rw [← mul_assoc, mul_inv_cancel₀ hc₀.ne', one_mul]
    let DFx : ℝ × (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p ↦
      (fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
    have hF1 : ContDiffOn ℝ 1 H (I ×ˢ U) := hF.of_le (by decide)
    have hDFx_cont : ContinuousAt DFx (μ₀, xEq μ₀) :=
      (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ)) (ℝ × ℝ)).flip
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))).continuous.comp_continuousOn
        (hF1.fderiv_of_isOpen hF_open (m := 0) (by simp)).continuousOn
        (μ₀, xEq μ₀) hmem₀).continuousAt (hF_open.mem_nhds hmem₀)
    have hev_op : ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (μ₀, xEq μ₀),
        p ∈ I ×ˢ U ∧ ‖DFx p - (e₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ < c₀ / 2 := by
      refine Filter.Eventually.and (hF_open.mem_nhds hmem₀) ?_
      filter_upwards [hDFx_cont.eventually
        (Metric.ball_mem_nhds (DFx (μ₀, xEq μ₀)) (half_pos hc₀))] with p hp
      rw [dist_eq_norm] at hp; rwa [← hDFx₀]
    obtain ⟨r_u, hr_u, hball_u⟩ := Metric.eventually_nhds_iff.mp hev_op
    have huniq : ∀ μ ∈ Metric.ball μ₀ r_u, ∀ x₁ ∈ Metric.ball (xEq μ₀) r_u,
        ∀ x₂ ∈ Metric.ball (xEq μ₀) r_u, F μ x₁ = 0 → F μ x₂ = 0 → x₁ = x₂ := by
      intro μ hμ x₁ hx₁ x₂ hx₂ hf1 hf2
      let φ : ℝ × ℝ → ℝ × ℝ := fun y ↦ F μ y - (e₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) y
      have h_on : ∀ y ∈ Metric.ball (xEq μ₀) r_u,
          DifferentiableWithinAt ℝ φ (Metric.ball (xEq μ₀) r_u) y ∧
            ‖fderivWithin ℝ φ (Metric.ball (xEq μ₀) r_u) y‖ ≤ c₀ / 2 := fun y hy ↦ by
        have h_p := hball_u (show dist (μ, y) (μ₀, xEq μ₀) < r_u by
          rw [Prod.dist_eq]; exact max_lt hμ hy)
        have hHd := (hF1.contDiffAt (hF_open.mem_nhds h_p.1)).differentiableAt (by simp)
        have hslice := hHd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) μ y)
        have hφ_at : HasFDerivAt φ (DFx (μ, y) - (e₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) y :=
          hslice.sub (e₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hy, hφ_at.fderiv]
        exact ⟨hφ_at.differentiableAt.differentiableWithinAt, h_p.2.le⟩
      have hmvt := (convex_ball (xEq μ₀) r_u).norm_image_sub_le_of_norm_fderivWithin_le
        (fun y hy ↦ (h_on y hy).1) (fun y hy ↦ (h_on y hy).2) hx₂ hx₁
      have hdiff_eq : φ x₁ - φ x₂ = -e₀ (x₁ - x₂) := by simp [φ, hf1, hf2, map_sub]; abel
      change ‖φ x₁ - φ x₂‖ ≤ (c₀ / 2) * ‖x₁ - x₂‖ at hmvt
      rw [hdiff_eq, norm_neg] at hmvt
      have hnorm0 : ‖x₁ - x₂‖ = 0 := by nlinarith [hc₀_le (x₁ - x₂), norm_nonneg (x₁ - x₂)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    filter_upwards [Metric.ball_mem_nhds μ₀ hr_u,
      hxEq.eventually (Metric.ball_mem_nhds (xEq μ₀) hr_u),
      hg_cont.eventually (by rw [hg_0]; exact Metric.ball_mem_nhds (xEq μ₀) hr_u),
      hzero, hg_zero] with μ hμ hx1 hx2 hf1 hf2
    exact huniq μ hμ (xEq μ) hx1 (g μ) hx2 hf1 hf2
  let ω₀ : ℝ := Real.sqrt M₀.det
  have hω₀ : 0 < ω₀ := Real.sqrt_pos.mpr hdet
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := Bifurcation.hopfNormalFormLinearEquiv hdet htr
  let I₁ := I ∩ U_imp
  have hI₁_open : IsOpen I₁ := hI.inter hU_imp_open
  have hμ₀_I₁ : μ₀ ∈ I₁ := ⟨hμ₀, hμ₀_imp⟩
  let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ e.symm (F p.1 (g p.1 + e p.2))
  let Ω : Set (ℝ × (ℝ × ℝ)) := (I₁ ×ˢ univ) ∩ (fun p : ℝ × (ℝ × ℝ) ↦ g p.1 + e p.2) ⁻¹' U
  have hg_contOn : ContinuousOn g I₁ := (hg_smooth.mono inter_subset_right).continuousOn
  have hmap_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ g p.1 + e p.2) (I₁ ×ˢ univ) :=
    (hg_contOn.comp (continuousOn_fst : ContinuousOn Prod.fst (I₁ ×ˢ univ)) fun _ hp ↦ hp.1).add
      (e.continuous.comp_continuousOn continuousOn_snd)
  have hΩ_open : IsOpen Ω := hmap_cont.isOpen_inter_preimage (hI₁_open.prod isOpen_univ) hU
  have hmem_G : (μ₀, (0, 0)) ∈ Ω := ⟨⟨hμ₀_I₁, mem_univ _⟩, by
    change g μ₀ + e (0, 0) ∈ U
    rw [hg_0, show e (0, 0) = 0 from map_zero e, add_zero]
    exact hx₀⟩
  have hG_smooth : ContDiffOn ℝ 4 G Ω := by
    have harg_smooth : ContDiffOn ℝ 4 (fun p : ℝ × (ℝ × ℝ) ↦ (p.1, g p.1 + e p.2)) Ω :=
      contDiffOn_fst.prodMk
        ((hg_smooth.comp (contDiffOn_fst : ContDiffOn ℝ 4 Prod.fst Ω) fun _ hp ↦ hp.1.1.2).add
          (e.toContinuousLinearMap.contDiff.contDiffOn.comp contDiffOn_snd
            fun _ _ ↦ mem_univ _))
    exact e.symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hF.comp harg_smooth fun _ hp ↦ ⟨hp.1.1.1, hp.2⟩)
  have hG_zero : ∀ᶠ μ in 𝓝 μ₀, G (μ, (0, 0)) = (0, 0) := by
    filter_upwards [hg_zero] with μ hμ
    change e.symm (F μ (g μ + e (0, 0))) = (0, 0)
    rw [show e (0, 0) = 0 from map_zero e, add_zero, hμ]; exact map_zero e.symm
  have hF_diff₀ : DifferentiableAt ℝ (F μ₀) (xEq μ₀) :=
    ((hH_at.differentiableAt (by simp)).hasFDerivAt.comp (xEq μ₀)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) μ₀ (xEq μ₀))).differentiableAt
  let W : (ℝ × ℝ) → (ℝ × ℝ) := fun y ↦ G (μ₀, y)
  have hW_eq : W = Bifurcation.hopfNormalFormField (F μ₀) (xEq μ₀) hdet htr :=
    funext fun y ↦ by simp [W, G, hg_0, e, Bifurcation.hopfNormalFormField_apply]
  have hG_Lin : PaperLib.Dynamics.planarDerivMatrix W (0, 0) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => -ω₀ | 1, 0 => ω₀ | 1, 1 => 0 := by
    have hfd := Bifurcation.hopfNormalFormField_hasFDerivAt hdet htr rfl hF_diff₀
    rw [← hW_eq] at hfd
    dsimp only [ω₀, M₀]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [PaperLib.Dynamics.planarDerivMatrix_def, hfd.fderiv,
        PaperLib.Dynamics.matToPlanarCLM_apply, Matrix.det_fin_two]
  have hP_det : (!![M₀ 0 1, 0; -M₀ 0 0, -ω₀] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    have h01 : M₀ 0 1 ≠ 0 := by
      intro h0
      have htr_d : M₀ 1 1 = -M₀ 0 0 := by
        have : M₀.trace = 0 := htr; rw [Matrix.trace_fin_two] at this; linarith
      have hdet_le : M₀.det ≤ 0 := by
        rw [Matrix.det_fin_two, h0, zero_mul, sub_zero, htr_d]
        nlinarith [sq_nonneg (M₀ 0 0)]
      linarith
    simp [h01, hω₀.ne']
  have he_mat : e = PaperLib.Dynamics.linearEquivOfDetNeZero
      !![M₀ 0 1, 0; -M₀ 0 0, -ω₀] hP_det := by
    refine DFunLike.ext e _ fun ⟨u, v⟩ ↦ Prod.ext ?_ ?_ <;>
      dsimp only [e, ω₀, M₀] <;>
      simp [Bifurcation.hopfNormalFormLinearEquiv_apply,
        PaperLib.Dynamics.linearEquivOfDetNeZero_apply];
      ring
  have htr_ev :
      (fun μ ↦ (PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ, y)) (0, 0)).trace) =ᶠ[𝓝 μ₀]
      fun μ ↦ (PaperLib.Dynamics.planarDerivMatrix (F μ) (xEq μ)).trace := by
    have hg_in_U : ∀ᶠ μ in 𝓝 μ₀, μ ∈ I₁ ∧ g μ ∈ U :=
      Filter.Eventually.and (hI₁_open.mem_nhds hμ₀_I₁)
        (hg_cont.eventually (hg_0 ▸ hU.mem_nhds hx₀))
    filter_upwards [hg_in_U, hxEq_eq_g] with μ ⟨hμI₁, hgU⟩ hx_eq
    have hF_at_μ := hF.contDiffAt (hF_open.mem_nhds (⟨hμI₁.1, hgU⟩ : (μ, g μ) ∈ I ×ˢ U))
    have hF_diff_μ : HasFDerivAt (F μ)
        (PaperLib.Dynamics.matToPlanarCLM (PaperLib.Dynamics.planarDerivMatrix (F μ) (g μ)))
        (g μ) := by
      rw [← PaperLib.Dynamics.fderiv_eq_matToPlanarCLM (F μ) (g μ)]
      exact ((hF_at_μ.differentiableAt (by simp)).hasFDerivAt.comp (g μ)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) μ (g μ))).differentiableAt.hasFDerivAt
    have hG_at_μ : HasFDerivAt (fun y ↦ G (μ, y))
        ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ∘L
          (PaperLib.Dynamics.matToPlanarCLM (PaperLib.Dynamics.planarDerivMatrix (F μ) (g μ)) ∘L
            (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))) (0, 0) := by
      have h1 : HasFDerivAt (fun y ↦ g μ + e y) (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
        simpa using (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.const_add (g μ)
      have h2 : HasFDerivAt (F μ)
          (PaperLib.Dynamics.matToPlanarCLM (PaperLib.Dynamics.planarDerivMatrix (F μ) (g μ)))
          (g μ + e (0, 0)) := by
        rw [show e (0, 0) = 0 from map_zero e, add_zero]; exact hF_diff_μ
      have h3 : HasFDerivAt (fun y ↦ F μ (g μ + e y))
          (PaperLib.Dynamics.matToPlanarCLM (PaperLib.Dynamics.planarDerivMatrix (F μ) (g μ)) ∘L
            (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (0, 0) := by
        simpa only [Function.comp_def] using h2.comp (0, 0) h1
      convert ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp (0, 0) h3) using 1; rfl
    let Mμ := PaperLib.Dynamics.planarDerivMatrix (F μ) (g μ)
    let P := !![M₀ 0 1, 0; -M₀ 0 0, -ω₀]
    have hsymm : ∀ w : ℝ × ℝ,
        e.symm (PaperLib.Dynamics.matToPlanarCLM Mμ (e w)) =
          PaperLib.Dynamics.matToPlanarCLM (P⁻¹ * Mμ * P) w := fun w ↦ by
      have hMP : Mμ * P = P * (P⁻¹ * Mμ * P) := by
        have hinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP_det)
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
      rw [he_mat, PaperLib.Dynamics.linearConj_symm_of_matrix_eq Mμ (P⁻¹ * Mμ * P) P hP_det hMP]
      congr 1
      rw [← he_mat]; exact e.symm_apply_apply w
    have hf_conj : ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ∘L
        (PaperLib.Dynamics.matToPlanarCLM Mμ ∘L (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))) =
        PaperLib.Dynamics.matToPlanarCLM (P⁻¹ * Mμ * P) :=
      ContinuousLinearMap.ext fun w ↦ hsymm w
    have hJ : PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ, y)) (0, 0) = P⁻¹ * Mμ * P := by
      rw [hf_conj] at hG_at_μ
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [PaperLib.Dynamics.planarDerivMatrix_def, hG_at_μ.fderiv,
          PaperLib.Dynamics.matToPlanarCLM_apply]
    rw [hJ, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP_det),
      Matrix.one_mul, hx_eq]
  have hG_trans : deriv (fun μ ↦
      (PaperLib.Dynamics.planarDerivMatrix (fun y ↦ G (μ, y)) (0, 0)).trace) μ₀ < 0 := by
    rw [htr_ev.deriv_eq]; exact htrans
  have hW_c3 : ContDiffAt ℝ 3 W (0, 0) :=
    (hG_smooth.contDiffAt (hΩ_open.mem_nhds hmem_G)).of_le (by decide) |>.comp (0, 0)
      (contDiffAt_const.prodMk contDiffAt_id)
  have hW0 : W (0, 0) = (0, 0) := hG_zero.self_of_nhds
  have hG_lyap_eq : Bifurcation.hopfFirstLyapunov W (0, 0) =
      ω₀ ^ 2 * Bifurcation.hopfFirstLyapunov (F μ₀) (xEq μ₀) := by
    rw [hopfFirstLyapunov_canonical_eq hω₀ hW0 hW_c3 hG_Lin]
    have hW_id : PaperLib.PeanoTaylor.IteratedDifferentiableAt 3 W (0, 0) :=
      PaperLib.PeanoTaylor.ContDiffAt.iteratedDifferentiableAt hW_c3 (by simp)
    have hW_lo : (fun y : ℝ × ℝ ↦ W y - PaperLib.PeanoTaylor.peanoTaylorPoly W 3 (0, 0) y)
        =o[𝓝 (0 : ℝ × ℝ)] fun y ↦ ‖y‖ ^ 3 := by
      simpa only [← Prod.zero_eq_mk, sub_zero] using hW_id.taylor_isLittleO (by decide)
    have hW_d1 : HasFDerivAt W (PaperLib.Dynamics.matToPlanarCLM !![0, -ω₀; ω₀, 0]) (0, 0) := by
      have hd := (hW_c3.differentiableAt (by simp)).hasFDerivAt
      rw [PaperLib.Dynamics.fderiv_eq_matToPlanarCLM, hG_Lin] at hd
      convert hd using 2; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hpeano_W := Bifurcation.peanoTaylor_three_expand hW_id hW0 hW_d1
    have hF_c3 : ContDiffAt ℝ 3 (F μ₀) (xEq μ₀) :=
      (hH_at.of_le (by decide)).comp (xEq μ₀) (contDiffAt_const.prodMk contDiffAt_id)
    have hF0_eq : F μ₀ (xEq μ₀) = (0, 0) := hF0
    let d2W := iteratedFDeriv ℝ 2 W (0, 0)
    let d3W := iteratedFDeriv ℝ 3 W (0, 0)
    let e₁ : ℝ × ℝ := (1, 0)
    let e₂ : ℝ × ℝ := (0, 1)
    have hlyap_F := Bifurcation.hopfFirstLyapunov_eq_of_isLittleO hF0_eq hF_c3 hdet htr
      (d2W ![e₁, e₁]).1 (d2W ![e₁, e₂]).1 (d2W ![e₂, e₂]).1
      (d2W ![e₁, e₁]).2 (d2W ![e₁, e₂]).2 (d2W ![e₂, e₂]).2
      (d3W ![e₁, e₁, e₁]).1 (d3W ![e₁, e₁, e₂]).1
      (d3W ![e₁, e₂, e₂]).1 (d3W ![e₂, e₂, e₂]).1
      (d3W ![e₁, e₁, e₁]).2 (d3W ![e₁, e₁, e₂]).2
      (d3W ![e₁, e₂, e₂]).2 (d3W ![e₂, e₂, e₂]).2
      (by
        refine hW_lo.congr_left fun y ↦ ?_
        rw [hpeano_W y]
        dsimp only [W, G, e, ω₀, M₀, d2W, d3W, e₁, e₂]
        rw [hg_0])
    rw [hlyap_F]
  have hG_lyap : 0 < Bifurcation.hopfFirstLyapunov W (0, 0) := by
    rw [hG_lyap_eq]; exact mul_pos (sq_pos_of_pos hω₀) hlyap
  obtain ⟨I₀, δ₁, ε, μ, T, γ_G, hI₀, hμ₀_I₀, hδ₁, hε, hI₀_sub, hμ_cont, hμ_0, hμ_gt,
    hT_cont, hT_0, hγG_cont, hγG_spec, hγG_small⟩ :=
    exists_subcriticalHopf_unstable_periodic_branch_canonical hΩ_open hω₀ hmem_G hG_smooth
      hG_zero hG_Lin hG_trans hG_lyap
  let γ : ℝ → ℝ → ℝ × ℝ := fun s t ↦ g (μ s) + e (γ_G s t)
  have hμ_in_imp : ∀ s ∈ Ico 0 ε, μ s ∈ U_imp := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [hμ_0]; exact hμ₀_imp
    · exact (hI₀_sub (mk_mem_prod (hμ_gt s ⟨hs_pos, hs.2⟩).1
        (Metric.mem_ball_self hδ₁ : (0 : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) δ₁))).1.1.2
  have hg_cont_Ico : ContinuousOn (fun s ↦ g (μ s)) (Ico 0 ε) :=
    (hg_smooth.continuousOn).comp hμ_cont hμ_in_imp
  refine ⟨ε, μ, T, γ, hε, hμ_cont, hμ_0, fun s hs ↦ (hμ_gt s hs).2, hT_cont, hT_0, ?_,
    fun s hs ↦ ?_, fun δ hδ ↦ ?_⟩
  · exact ((hg_cont_Ico.mono Ioo_subset_Ico_self).comp
      (continuousOn_fst : ContinuousOn Prod.fst (Ioo 0 ε ×ˢ univ))
      fun _ hp ↦ hp.1).add (e.continuous.comp_continuousOn hγG_cont)
  · have hsol_G := (hγG_spec s hs).1
    have hunstab_G := (hγG_spec s hs).2
    have he_inj : Function.Injective e := e.injective
    have hsol_tr : Bifurcation.IsNonconstantPeriodicSol (fun z ↦ F (μ s) (g (μ s) + z))
        {z | g (μ s) + z ∈ U} (T s) (fun t ↦ e (γ_G s t)) := by
      refine Bifurcation.isNonconstantPeriodicSol_iff.mpr
        ⟨hsol_G.period_pos, fun t ↦ by simp [hsol_G.periodic t], fun t ↦ ?_, fun t ↦ ?_,
          let ⟨t₁, t₂, hne⟩ := hsol_G.exists_ne; ⟨t₁, t₂, fun h ↦ hne (he_inj h)⟩⟩
      · exact (hI₀_sub (mk_mem_prod (hμ_gt s hs).1 (hsol_G.mem t))).2
      · have hd := (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hsol_G.hasDerivAt t)
        simpa [Function.comp_def, G] using hd
    have hsol_F : Bifurcation.IsNonconstantPeriodicSol (F (μ s)) U (T s) (γ s) :=
      hsol_tr.translate
    have hunstab_U : ¬ ODE.IsOrbitallyStableIn (F (μ s)) U U (γ s) := by
      intro hstab
      apply hunstab_G
      have hglob_G : ODE.IsGlobalForwardODESol (fun y ↦ G (μ s, y)) (Metric.ball (0 : ℝ × ℝ) δ₁)
          (γ_G s 0) (γ_G s) :=
        ⟨rfl, fun t _ ↦ hsol_G.mem t, fun t _ ↦ (hsol_G.hasDerivAt t).hasDerivWithinAt⟩
      refine ⟨hglob_G, hsol_G.mem 0, fun ε' hε' ↦ ?_⟩
      let c_inv : ℝ := ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1
      let c_fwd : ℝ := ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1
      have hc_inv : 0 < c_inv := by positivity
      have hc_fwd : 0 < c_fwd := by positivity
      obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2.2 (ε' / c_inv) (div_pos hε' hc_inv)
      refine ⟨δ / c_fwd, div_pos hδ hc_fwd, fun T_x hTx x hx hx_mem hx0 t ht ↦ ?_⟩
      let y : ℝ → ℝ × ℝ := fun u ↦ g (μ s) + e (x u)
      have hy_sol : ODE.IsLocalForwardODESol (F (μ s)) U (y 0) T_x y := by
        refine ⟨hTx, rfl, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
        · exact (hI₀_sub (mk_mem_prod (hμ_gt s hs).1 (hx.mem_domain hu))).2
        · have hd := ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt u
            (hx.hasDerivWithinAt hu)).const_add (g (μ s))
          simpa [Function.comp_def, G, y] using hd
      have hy0 : ‖y 0 - γ s 0‖ < δ := by
        have h_eq : y 0 - γ s 0 = e (x 0 - γ_G s 0) := by simp [y, γ, map_sub]
        rw [h_eq]
        calc ‖e (x 0 - γ_G s 0)‖ ≤ ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖x 0 - γ_G s 0‖ :=
              (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _
          _ ≤ c_fwd * ‖x 0 - γ_G s 0‖ :=
              mul_le_mul_of_nonneg_right (by dsimp [c_fwd]; linarith) (norm_nonneg _)
          _ < c_fwd * (δ / c_fwd) := mul_lt_mul_of_pos_left hx0 hc_fwd
          _ = δ := mul_div_cancel₀ _ hc_fwd.ne'
      obtain ⟨u, hu, hu_lt⟩ :=
        hδ_stab T_x hTx y hy_sol (hy_sol.mem_domain ⟨le_rfl, hTx⟩) hy0 t ht
      refine ⟨u, hu, ?_⟩
      have h_eq : x t - γ_G s u = e.symm (y t - γ s u) := by simp [y, γ, map_sub]
      rw [h_eq]
      calc ‖e.symm (y t - γ s u)‖ ≤ ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖y t - γ s u‖ :=
            (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _
        _ ≤ c_inv * ‖y t - γ s u‖ :=
            mul_le_mul_of_nonneg_right (by dsimp [c_inv]; linarith) (norm_nonneg _)
        _ < c_inv * (ε' / c_inv) := mul_lt_mul_of_pos_left hu_lt hc_inv
        _ = ε' := mul_div_cancel₀ _ hc_inv.ne'
    have hglob_F : ODE.IsGlobalForwardODESol (F (μ s)) U (γ s 0) (γ s) :=
      ⟨rfl, fun t _ ↦ hsol_F.mem t, fun t _ ↦ (hsol_F.hasDerivAt t).hasDerivWithinAt⟩
    exact ⟨hsol_F, hunstab_U,
      not_isOrbitallyStableIn_mono (subset_univ U) (subset_univ U) (hsol_F.mem 0) hglob_F
        hunstab_U⟩
  · let c_fwd : ℝ := ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1
    have hc_fwd : 0 < c_fwd := by positivity
    have hg_tend : Tendsto (fun s ↦ g (μ s)) (𝓝[>] 0) (𝓝 (xEq μ₀)) := by
      rw [← hg_0]
      have hμ_tend : Tendsto μ (𝓝[>] 0) (𝓝 μ₀) := by
        rw [← hμ_0]
        have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ico 0 ε] 0 :=
          nhdsWithin_le_iff.mpr (mem_of_superset (inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hε))
            fun s hs ↦ ⟨hs.1.le, hs.2⟩)
        exact (hμ_cont 0 ⟨le_rfl, hε⟩).tendsto.mono_left hle
      exact hg_cont.tendsto.comp hμ_tend
    have hg_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖g (μ s) - xEq μ₀‖ < δ / 2 :=
      hg_tend.eventually (Metric.ball_mem_nhds (xEq μ₀) (half_pos hδ))
    have he_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ t : ℝ, ‖γ_G s t‖ < δ / (2 * c_fwd) :=
      hγG_small (δ / (2 * c_fwd)) (by positivity)
    filter_upwards [hg_ev, he_ev] with s hs_g hs_e t
    have htri : ‖γ s t - xEq μ₀‖ ≤ ‖g (μ s) - xEq μ₀‖ + ‖e (γ_G s t)‖ := by
      have : γ s t - xEq μ₀ = (g (μ s) - xEq μ₀) + e (γ_G s t) := by dsimp [γ]; abel
      rw [this]; exact norm_add_le _ _
    have he_bd : ‖e (γ_G s t)‖ < δ / 2 := by
      calc ‖e (γ_G s t)‖ ≤ ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖γ_G s t‖ :=
            (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _
        _ ≤ c_fwd * ‖γ_G s t‖ :=
            mul_le_mul_of_nonneg_right (by dsimp [c_fwd]; linarith) (norm_nonneg _)
        _ < c_fwd * (δ / (2 * c_fwd)) := mul_lt_mul_of_pos_left (hs_e t) hc_fwd
        _ = δ / 2 := by field_simp [hc_fwd.ne']
    linarith

end Papers.arxiv_2205_14982

end


