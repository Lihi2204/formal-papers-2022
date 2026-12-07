module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Rajagopal, Casey Rodriguez, "On an
   elastic strain-limiting special Cosserat rod model", arXiv:2205.10875 (v2),
   https://arxiv.org/abs/2205.10875. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10875.EulerAngles
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Equilibrium States Subject to Isolated Contact Forces and Boundary Conditions

This module formalizes the first half of Section 4.2 ("Rod subject to isolated contact forces",
Propositions 4.1 and 4.2, chirality sign laws, and asymptotic large-thrust strain limits) together
with the clamped-base versus zero-resultant-couple boundary-value discussion of Section 5.1
("Mathematical perspectives") of K. R. Rajagopal and Casey Rodriguez, *"On an elastic
strain-limiting special Cosserat rod model"* (`arXiv:2205.10875v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_10875.eq_m_eq_zero_iff_eulerCoupleM_eq_zero`,
  `Papers.arxiv_2205_10875.eq_m_eq_zero_iff_coupleComp_eq_zero`,
  `Papers.arxiv_2205_10875.pure_force_reduced_equations`,
  `Papers.arxiv_2205_10875.theta_eq_const_of_pure_force`, and
  `Papers.arxiv_2205_10875.exists_pure_force_equilibrium_of_reduced_equations`: necessity and
  semi-inverse sufficiency of the reduced pure-force equilibrium system.
- `Papers.arxiv_2205_10875.inner_deriv_r_g0_of_eq_smul_g2`,
  `Papers.arxiv_2205_10875.inner_deriv_r_g1_of_eq_smul_g2`,
  `Papers.arxiv_2205_10875.inner_deriv_r_g2_of_eq_smul_g2`,
  `Papers.arxiv_2205_10875.centerline_parallel_g2_of_alt`, and
  `Papers.arxiv_2205_10875.centerline_parallel_g2_of_pure_force_ne_zero`: ambient inner-product
  formulas for `r'(s)` and center-line parallelism to `g₃` for nonzero end thrust `N ≠ 0`.
- `Papers.arxiv_2205_10875.exists_printed_prop41_zero_thrust_counterexample`: genuine tilted
  stress-free straight-rod counterexample at `N = 0` refuting center-line parallelism without the
  hypothesis `N ≠ 0`.
- `Papers.arxiv_2205_10875.unshearedTwistU3`,
  `Papers.arxiv_2205_10875.unshearedDilatationV3`,
  `Papers.arxiv_2205_10875.unsheared_pure_force_equilibrium_characterization`,
  `Papers.arxiv_2205_10875.unshearedThrustConfig`, and
  `Papers.arxiv_2205_10875.unshearedThrustEquilibrium`: closed-form strains, center line, and
  directors of the unsheared twisted equilibrium state at `θ = 0`, together with chirality sign
  laws and asymptotic limits as `N → ±∞`.
- `Papers.arxiv_2205_10875.clamped_base_excludes_sheared_branch`,
  `Papers.arxiv_2205_10875.clamped_base_uniqueness_unsheared`, and
  `Papers.arxiv_2205_10875.unshearedThrust_satisfies_clamped_and_zero_resultant_couple_bvp`:
  exclusion of sheared branches under clamped-base boundary conditions and compatibility of the
  unsheared branch with both clamped-base and zero-resultant-couple boundary conditions.

## Source correspondence

- Section 4.2 (`Strain_Limited_SCRod.tex`, lines 936–950): pure-force condition `m(s) = 0 ↔
  M₁ = M₂ = M₃ = 0` and reduced equilibrium equations –.
- Section 4.2, Proposition 4.1 (`Strain_Limited_SCRod.tex`, lines 951–969): transverse inner
  products of `r'`, alternative , and center-line parallelism to `g₃`.
- Section 4.2, Proposition 4.2 (`Strain_Limited_SCRod.tex`, lines 970–999): unsheared equilibrium
  strains , center-line stretch, twisted directors, chirality interpretation of
  `ι`, and large-thrust strain limits .
- Section 5.1 (`Strain_Limited_SCRod.tex`, lines 1363–1372): clamped-base boundary conditions
  versus zero-resultant-couple boundary conditions for straight-center-line equilibria.

## Formalization Notes

Proposition 4.1 (`Strain_Limited_SCRod.tex`, lines 951–963) states that the center line of any
equilibrium state satisfying `\eqref{eq:TTtheta}` (`N sin θ (v₃ - v N cos θ) = 0`) is parallel to
`g₃`, and its proof concludes `sin θ cos φ (v₃ - v N cos θ) = 0` and
`sin θ sin φ (v₃ - v N cos θ) = 0` by cancelling `N`. At `N = 0`, `\eqref{eq:TTtheta}` holds
identically for every polar angle `θ`, whereas a stress-free straight rod tilted at `θ = π / 4` is
a genuine orientation-preserving strain-limited equilibrium whose center line is not parallel to
`g₃` (`exists_printed_prop41_zero_thrust_counterexample`). The sharp statement holds under
`\eqref{eq:TTalt}` (`centerline_parallel_g2_of_alt`) and hence for all pure-force equilibria with
`N ≠ 0` (`centerline_parallel_g2_of_pure_force_ne_zero`).
-/

public section

namespace Papers.arxiv_2205_10875

open Matrix Real InnerProductSpace Filter
open scoped RealInnerProductSpace

/-! ## Pure Contact Force Equilibrium System -/

private theorem deriv_eq_zero_of_eqOn_zero_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b s : ℝ} (hab : a < b) (hs : s ∈ Set.Icc a b) {f : ℝ → E}
    (hf : DifferentiableAt ℝ f s) (heq : ∀ t ∈ Set.Icc a b, f t = 0) :
    deriv f s = 0 := by
  have huniq := uniqueDiffOn_Icc hab s hs
  have h1 : derivWithin f (Set.Icc a b) s = deriv f s :=
    hf.hasDerivAt.hasDerivWithinAt.derivWithin huniq
  have h0 : derivWithin (fun _ : ℝ ↦ (0 : E)) (Set.Icc a b) s = 0 :=
    (hasDerivAt_const s (0 : E)).hasDerivWithinAt.derivWithin huniq
  rw [← h1, derivWithin_congr heq (heq s hs), h0]

private theorem eq_const_of_deriv_eq_zero_on_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {f : ℝ → E} (hf : Differentiable ℝ f)
    (hd : ∀ t ∈ Set.Icc a b, deriv f t = 0) {x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    f x = f y := by
  have hle := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun t _ ↦ hf t) (fun t ht ↦ by rw [hd t ht, norm_zero]) hy hx
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Vanishing of the contact couple `eq.m s = 0` is equivalent to vanishing of its Euler-basis
components `eulerCoupleM eq g φ θ s = 0` relative to any right-handed orthonormal frame `g`. -/
theorem eq_m_eq_zero_iff_eulerCoupleM_eq_zero {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} (hg : IsRightHandedOrthonormalFrame g) (φ θ : ℝ → ℝ) (s : ℝ) :
    eq.m s = 0 ↔ eulerCoupleM eq g φ θ s = 0 := by
  constructor
  · intro hm
    funext k
    rw [eulerCoupleM_apply, hm, inner_zero_left]
    rfl
  · intro hM
    rw [m_eq_sum_eulerCoupleM eq hg φ θ s, hM]
    simp

/-- On `[0, cfg.L]`, vanishing of the contact couple `eq.m s = 0` is equivalent to vanishing of
its director-frame components `eq.coupleComp s = 0`. -/
theorem eq_m_eq_zero_iff_coupleComp_eq_zero {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    eq.m s = 0 ↔ eq.coupleComp s = 0 := by
  constructor
  · intro hm
    funext k
    rw [eq.coupleComp_apply, hm, inner_zero_left]
    rfl
  · intro hc
    rw [eq.m_eq_sum_coupleComp hs, hc]
    simp

/-- Necessity of the reduced four-equation system for a strain-limited Cosserat rod equilibrium
subject to pure contact forces (`eq.m = 0`), zero external body loads, and end thrust
`N • g 2`. -/
theorem pure_force_reduced_equations {P : RodMaterialConstants} {cfg : RodConfiguration}
    {eq : RodEquilibrium cfg} (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    {N : ℝ} (hnL : eq.n cfg.L = N • g 2) (hm : ∀ s ∈ Set.Icc 0 cfg.L, eq.m s = 0)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    Real.sin (θ s) * deriv φ s = 0 ∧
      deriv θ s = 0 ∧
      deriv ψ s + Real.cos (θ s) * deriv φ s = cfg.strainU s 2 ∧
      N * Real.sin (θ s) *
        (cfg.strainV s 2 - shearComplianceV P 0 (eq.forceComp s) * N * Real.cos (θ s)) = 0 := by
  have hsys := reduced_euler_ode_system hconst hparam hf hl hnL hs
  have hM_zero : ∀ t ∈ Set.Icc 0 cfg.L, eulerCoupleM eq g φ θ t = 0 := fun t ht ↦
    (eq_m_eq_zero_iff_eulerCoupleM_eq_zero eq hparam.hg φ θ t).mp (hm t ht)
  have hc_zero : eq.coupleComp s = 0 :=
    (eq_m_eq_zero_iff_coupleComp_eq_zero eq hs).mp (hm s hs)
  have hM0 : eulerCoupleM eq g φ θ s 0 = 0 := congr_fun (hM_zero s hs) 0
  have hM1 : eulerCoupleM eq g φ θ s 1 = 0 := congr_fun (hM_zero s hs) 1
  have hM2 : eulerCoupleM eq g φ θ s 2 = 0 := congr_fun (hM_zero s hs) 2
  have hdM1 : deriv (fun t ↦ eulerCoupleM eq g φ θ t 1) s = 0 :=
    deriv_eq_zero_of_eqOn_zero_Icc cfg.hL hs
      (differentiable_eulerCoupleM eq g hparam.differentiable_φ hparam.differentiable_θ 1 s)
      (fun t ht ↦ congr_fun (hM_zero t ht) 1)
  rcases hsys with ⟨hφ_eq, hθ_eq, hψ_eq, _, hM1_ode, _⟩
  rw [hM0, mul_zero] at hφ_eq
  rw [hM1, mul_zero] at hθ_eq
  rw [hdM1, hM0, hM2, hc_zero] at hM1_ode
  refine ⟨hφ_eq, hθ_eq, hψ_eq, ?_⟩
  linear_combination -hM1_ode

/-- In any pure-force strain-limited equilibrium with zero external body loads and prescribed end
thrust `N • g 2`, the polar Euler angle `θ` is constant across `[0, cfg.L]`. -/
theorem theta_eq_const_of_pure_force {P : RodMaterialConstants} {cfg : RodConfiguration}
    {eq : RodEquilibrium cfg} (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    {N : ℝ} (hnL : eq.n cfg.L = N • g 2) (hm : ∀ s ∈ Set.Icc 0 cfg.L, eq.m s = 0)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    θ s = θ 0 :=
  eq_const_of_deriv_eq_zero_on_Icc hparam.differentiable_θ
    (fun _ ht ↦ (pure_force_reduced_equations hconst hparam hf hl hnL hm ht).2.1)
    hs ⟨le_rfl, le_of_lt cfg.hL⟩

/-- Semi-inverse sufficiency: any differentiable curve `r` and Euler angles `(φ, θ, ψ)` satisfying
the reduced pure-force equations and director-strain tangent relation on `[0, L]` define a genuine
strain-limited Cosserat rod equilibrium under pure contact force `n(s) = N • g 2` and
`m(s) = 0`. -/
theorem exists_pure_force_equilibrium_of_reduced_equations (P : RodMaterialConstants)
    {L : ℝ} (hL : 0 < L) {g : Fin 3 → Vec3} (hg : IsRightHandedOrthonormalFrame g)
    {r : ℝ → Vec3} {φ θ ψ : ℝ → ℝ} (hr : Differentiable ℝ r)
    (hφ : Differentiable ℝ φ) (hθ : Differentiable ℝ θ) (hψ : Differentiable ℝ ψ) (N : ℝ)
    (hφ_eq : ∀ s ∈ Set.Icc 0 L, Real.sin (θ s) * deriv φ s = 0)
    (hθ_eq : ∀ s ∈ Set.Icc 0 L, deriv θ s = 0)
    (hψ_eq : ∀ s ∈ Set.Icc 0 L,
      deriv ψ s + Real.cos (θ s) * deriv φ s =
        strainFromStressU P 0
          ![-N * Real.sin (θ s) * Real.cos (ψ s),
            N * Real.sin (θ s) * Real.sin (ψ s),
            N * Real.cos (θ s)] 2)
    (hTTθ : ∀ s ∈ Set.Icc 0 L,
      N * Real.sin (θ s) *
        (strainFromStressV P 0
            ![-N * Real.sin (θ s) * Real.cos (ψ s),
              N * Real.sin (θ s) * Real.sin (ψ s),
              N * Real.cos (θ s)] 2 -
          shearComplianceV P 0
            ![-N * Real.sin (θ s) * Real.cos (ψ s),
              N * Real.sin (θ s) * Real.sin (ψ s),
              N * Real.cos (θ s)] * N * Real.cos (θ s)) = 0)
    (hr_eq : ∀ s ∈ Set.Icc 0 L,
      deriv r s =
        ∑ k : Fin 3,
          strainFromStressV P 0
            ![-N * Real.sin (θ s) * Real.cos (ψ s),
              N * Real.sin (θ s) * Real.sin (ψ s),
              N * Real.cos (θ s)] k • eulerFrame g (φ s) (θ s) (ψ s) k) :
    let cfg := eulerRodConfiguration L hL g hg r φ θ ψ hr hφ hθ hψ
    ∃ eq : RodEquilibrium cfg,
      IsStrainLimitedEquilibrium P cfg eq ∧
        (∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) ∧
        (∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0) ∧
        (∀ s ∈ Set.Icc 0 cfg.L, eq.m s = 0) ∧
        (∀ s ∈ Set.Icc 0 cfg.L, eq.n s = N • g 2) ∧
        eq.n cfg.L = N • g 2 := by
  intro cfg
  let f_vec : ℝ → Fin 3 → ℝ := fun s ↦
    ![-N * Real.sin (θ s) * Real.cos (ψ s),
      N * Real.sin (θ s) * Real.sin (ψ s),
      N * Real.cos (θ s)]
  have hcfg_L : cfg.L = L := eulerRodConfiguration_L L hL g hg r φ θ ψ hr hφ hθ hψ
  have hparam : HasEulerParameterization cfg g φ θ ψ :=
    eulerRodConfiguration_hasEulerParameterization L hL g hg r φ θ ψ hr hφ hθ hψ
  have hang : ∀ s ∈ Set.Icc 0 cfg.L, cross3 (deriv cfg.r s) (N • g 2) = 0 := by
    intro s hs
    have hsL : s ∈ Set.Icc 0 L := hcfg_L ▸ hs
    let e := eulerE g (φ s) (θ s)
    have he : IsRightHandedOrthonormalFrame e :=
      isRightHandedOrthonormalFrame_eulerE hg (φ s) (θ s)
    let v_sc : ℝ := shearComplianceV P 0 (f_vec s)
    have hv0 : strainFromStressV P 0 (f_vec s) 0 =
        -v_sc * N * Real.sin (θ s) * Real.cos (ψ s) := by
      rw [strainFromStressV_zero, ← shearComplianceV_def]
      simp only [f_vec, cons_val_zero]; ring
    have hv1 : strainFromStressV P 0 (f_vec s) 1 =
        v_sc * N * Real.sin (θ s) * Real.sin (ψ s) := by
      rw [strainFromStressV_one, ← shearComplianceV_def]
      simp only [f_vec, cons_val_one, cons_val_zero]; ring
    have hdr_e : deriv cfg.r s =
        (-v_sc * N * Real.sin (θ s)) • e 0 +
          strainFromStressV P 0 (f_vec s) 2 • e 2 := by
      rw [eulerRodConfiguration_r, hr_eq s hsL, Fin.sum_univ_three,
        eulerFrame_zero, eulerFrame_one, eulerFrame_two, hv0, hv1]
      ext i
      simp only [e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination
        (-v_sc * N * Real.sin (θ s) * eulerE g (φ s) (θ s) 0 i) *
          Real.cos_sq_add_sin_sq (ψ s)
    have hn_e : N • g 2 = (-N * Real.sin (θ s)) • e 0 + (N * Real.cos (θ s)) • e 2 := by
      rw [g2_eq_eulerE g (φ s) (θ s)]
      ext i
      simp only [e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hdr_e, hn_e]
    simp only [cross3_add_left, cross3_add_right, cross3_smul_left, cross3_smul_right,
      cross3_self, smul_zero, zero_add, add_zero]
    rw [cross3_anticomm (e 0) (e 2), he.cross3_two_zero]
    have hcoeff :
        -((-v_sc * N * Real.sin (θ s)) * (N * Real.cos (θ s))) +
            strainFromStressV P 0 (f_vec s) 2 * (-N * Real.sin (θ s)) = 0 := by
      linear_combination -(hTTθ s hsL)
    ext i
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    linear_combination (e 1 i) * hcoeff
  let eq : RodEquilibrium cfg :=
    { n := fun _ ↦ N • g 2
      m := 0
      f := 0
      l := 0
      differentiable_n := differentiable_const _
      differentiable_m := differentiable_const 0
      linear_momentum := fun _ _ ↦ by simp
      angular_momentum := fun s hs ↦ by simp [hang s hs] }
  refine ⟨eq, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩
  rw [isStrainLimitedEquilibrium_iff]
  intro s hs
  have hsL : s ∈ Set.Icc 0 L := hcfg_L ▸ hs
  have hc0 : eq.coupleComp s = 0 := (eq_m_eq_zero_iff_coupleComp_eq_zero eq hs).mp rfl
  have hf_comp : eq.forceComp s = f_vec s := forceComp_of_eq_smul_g2 eq hparam hs rfl
  rw [hc0, hf_comp]
  refine ⟨?_, ?_⟩
  · funext k; fin_cases k
    · rw [Fin.zero_eta, strainU_zero_euler hparam hs, hθ_eq s hsL, zero_mul, zero_sub,
        strainFromStressU_zero]
      simp only [Pi.zero_apply, mul_zero]
      linear_combination -(Real.cos (ψ s)) * (hφ_eq s hsL)
    · rw [Fin.mk_one, strainU_one_euler hparam hs, hθ_eq s hsL, zero_mul, zero_add,
        strainFromStressU_one]
      simp only [Pi.zero_apply, mul_zero]
      linear_combination Real.sin (ψ s) * (hφ_eq s hsL)
    · change cfg.strainU s 2 = strainFromStressU P 0 (f_vec s) 2
      rw [← deriv_psi_add_cos_theta_mul_deriv_phi_eq hparam hs, hψ_eq s hsL]
  · have hfr := isRightHandedOrthonormalFrame_eulerFrame hg (φ s) (θ s) (ψ s)
    funext k
    rw [cfg.strainV_apply, eulerRodConfiguration_r, hr_eq s hsL, hparam.frame_eq hs, sum_inner]
    simp_rw [real_inner_smul_left, hfr.inner_eq_ite]
    rw [Fin.sum_univ_three]
    fin_cases k <;> simp [f_vec]

/-! ## Center-Line Parallelism and the Zero-Thrust Counterexample -/

/-- Ambient inner product `⟪r'(s), g 0⟫` when `n(s) = N • g 2` for a strain-limited
equilibrium. -/
theorem inner_deriv_r_g0_of_eq_smul_g2 {P : RodMaterialConstants} {cfg : RodConfiguration}
    {eq : RodEquilibrium cfg} (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {N s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) (hn : eq.n s = N • g 2) :
    ⟪deriv cfg.r s, g 0⟫ =
      Real.sin (θ s) * Real.cos (φ s) *
        (cfg.strainV s 2 -
          shearComplianceV P (eq.coupleComp s) (eq.forceComp s) * N * Real.cos (θ s)) := by
  have hg := hparam.hg
  rw [deriv_r_eq_eulerE_of_eq_smul_g2 hconst hparam hs hn, eulerE_zero, eulerE_two]
  simp only [sub_eq_add_neg, ← neg_smul, smul_add, inner_add_left, real_inner_smul_left,
    hg.inner_self 0, hg.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0),
    hg.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0)]
  ring

/-- Ambient inner product `⟪r'(s), g 1⟫` when `n(s) = N • g 2` for a strain-limited
equilibrium. -/
theorem inner_deriv_r_g1_of_eq_smul_g2 {P : RodMaterialConstants} {cfg : RodConfiguration}
    {eq : RodEquilibrium cfg} (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {N s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) (hn : eq.n s = N • g 2) :
    ⟪deriv cfg.r s, g 1⟫ =
      Real.sin (θ s) * Real.sin (φ s) *
        (cfg.strainV s 2 -
          shearComplianceV P (eq.coupleComp s) (eq.forceComp s) * N * Real.cos (θ s)) := by
  have hg := hparam.hg
  rw [deriv_r_eq_eulerE_of_eq_smul_g2 hconst hparam hs hn, eulerE_zero, eulerE_two]
  simp only [sub_eq_add_neg, ← neg_smul, smul_add, inner_add_left, real_inner_smul_left,
    hg.inner_self 1, hg.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1),
    hg.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]
  ring

/-- Ambient inner product `⟪r'(s), g 2⟫` when `n(s) = N • g 2` for a strain-limited
equilibrium. -/
theorem inner_deriv_r_g2_of_eq_smul_g2 {P : RodMaterialConstants} {cfg : RodConfiguration}
    {eq : RodEquilibrium cfg} (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {N s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) (hn : eq.n s = N • g 2) :
    ⟪deriv cfg.r s, g 2⟫ =
      shearComplianceV P (eq.coupleComp s) (eq.forceComp s) * N * Real.sin (θ s) ^ 2 +
        cfg.strainV s 2 * Real.cos (θ s) := by
  have hg := hparam.hg
  rw [deriv_r_eq_eulerE_of_eq_smul_g2 hconst hparam hs hn, eulerE_zero, eulerE_two]
  simp only [sub_eq_add_neg, ← neg_smul, smul_add, inner_add_left, real_inner_smul_left,
    hg.inner_self 2, hg.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2),
    hg.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2)]
  ring

private theorem hasDerivAt_inner_const_right {u : ℝ → Vec3} {u' : Vec3} {s : ℝ}
    (hu : HasDerivAt u u' s) (v : Vec3) :
    HasDerivAt (fun t ↦ ⟪u t, v⟫) ⟪u', v⟫ s := by
  let e : Vec3 ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  have hu_pi := hasDerivAt_pi.mp (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hu)
  have hsum := (((hu_pi 0).mul_const (v 0)).add ((hu_pi 1).mul_const (v 1))).add
    ((hu_pi 2).mul_const (v 2))
  refine hsum.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    simp [e, PiLp.inner_apply, Fin.sum_univ_three, mul_comm, add_assoc]
  · simp [e, PiLp.inner_apply, Fin.sum_univ_three, mul_comm, add_assoc]

/-- Under the alternative `sin(θ(s)) = 0` or `v₃(s) = v(s) * N * cos(θ(s))` across `[0, cfg.L]`
with `n(s) = N • g 2`, the center-line tangent `r'(s)` and displacement `r(s) - r(0)` are parallel
to `g 2` throughout `[0, cfg.L]`. -/
theorem centerline_parallel_g2_of_alt {P : RodMaterialConstants} {cfg : RodConfiguration}
    {eq : RodEquilibrium cfg} (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {N : ℝ} (hn : ∀ s ∈ Set.Icc 0 cfg.L, eq.n s = N • g 2)
    (halt : ∀ s ∈ Set.Icc 0 cfg.L,
      Real.sin (θ s) = 0 ∨
        cfg.strainV s 2 =
          shearComplianceV P (eq.coupleComp s) (eq.forceComp s) * N * Real.cos (θ s)) :
    ∀ s ∈ Set.Icc 0 cfg.L,
      deriv cfg.r s = ⟪deriv cfg.r s, g 2⟫ • g 2 ∧
        cfg.r s - cfg.r 0 = ⟪cfg.r s - cfg.r 0, g 2⟫ • g 2 := by
  have hg := hparam.hg
  have hprod : ∀ t ∈ Set.Icc 0 cfg.L,
      Real.sin (θ t) *
        (cfg.strainV t 2 -
          shearComplianceV P (eq.coupleComp t) (eq.forceComp t) * N * Real.cos (θ t)) = 0 := by
    intro t ht
    rcases halt t ht with hsin | hv
    · rw [hsin, zero_mul]
    · rw [hv, sub_self, mul_zero]
  have hg0 : ∀ t ∈ Set.Icc 0 cfg.L, ⟪deriv cfg.r t, g 0⟫ = 0 := by
    intro t ht
    rw [inner_deriv_r_g0_of_eq_smul_g2 hconst hparam ht (hn t ht)]
    linear_combination Real.cos (φ t) * hprod t ht
  have hg1 : ∀ t ∈ Set.Icc 0 cfg.L, ⟪deriv cfg.r t, g 1⟫ = 0 := by
    intro t ht
    rw [inner_deriv_r_g1_of_eq_smul_g2 hconst hparam ht (hn t ht)]
    linear_combination Real.sin (φ t) * hprod t ht
  intro s hs
  have hdr : deriv cfg.r s = ⟪deriv cfg.r s, g 2⟫ • g 2 := by
    conv_lhs => rw [hg.eq_sum_inner_smul (deriv cfg.r s)]
    rw [Fin.sum_univ_three, hg0 s hs, hg1 s hs, zero_smul, zero_smul, add_zero, zero_add]
  have hdisp_orth : ∀ i : Fin 3, (∀ t ∈ Set.Icc 0 cfg.L, ⟪deriv cfg.r t, g i⟫ = 0) →
      ⟪cfg.r s - cfg.r 0, g i⟫ = 0 := by
    intro i horth
    let F : ℝ → ℝ := fun t ↦ ⟪cfg.r t - cfg.r 0, g i⟫
    have hF_at : ∀ t : ℝ, HasDerivAt F ⟪deriv cfg.r t, g i⟫ t := fun t ↦
      hasDerivAt_inner_const_right
        ((cfg.differentiable_r t).hasDerivAt.sub_const (cfg.r 0)) (g i)
    have hF_eq : F s = F 0 :=
      eq_const_of_deriv_eq_zero_on_Icc (fun t ↦ (hF_at t).differentiableAt)
        (fun t ht ↦ by rw [(hF_at t).deriv, horth t ht])
        hs ⟨le_rfl, le_of_lt cfg.hL⟩
    simpa [F] using hF_eq
  refine ⟨hdr, ?_⟩
  conv_lhs => rw [hg.eq_sum_inner_smul (cfg.r s - cfg.r 0)]
  rw [Fin.sum_univ_three, hdisp_orth 0 hg0, hdisp_orth 1 hg1,
    zero_smul, zero_smul, add_zero, zero_add]

/-- For any pure-force strain-limited equilibrium with zero external body loads and nonzero end
thrust `N ≠ 0` along `g 2`, the center-line tangent `r'(s)` and displacement `r(s) - r(0)` are
parallel to `g 2` across `[0, cfg.L]`. -/
theorem centerline_parallel_g2_of_pure_force_ne_zero {P : RodMaterialConstants}
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    {N : ℝ} (hnL : eq.n cfg.L = N • g 2) (hm : ∀ s ∈ Set.Icc 0 cfg.L, eq.m s = 0)
    (hN : N ≠ 0) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    deriv cfg.r s = ⟪deriv cfg.r s, g 2⟫ • g 2 ∧
      cfg.r s - cfg.r 0 = ⟪cfg.r s - cfg.r 0, g 2⟫ • g 2 := by
  refine centerline_parallel_g2_of_alt hconst hparam
    (fun t ht ↦ eq_n_of_end_thrust eq hf hnL ht) (fun t ht ↦ ?_) s hs
  have hred := (pure_force_reduced_equations hconst hparam hf hl hnL hm ht).2.2.2
  have hc0 : eq.coupleComp t = 0 := (eq_m_eq_zero_iff_coupleComp_eq_zero eq ht).mp (hm t ht)
  rw [← hc0, mul_assoc] at hred
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hred).resolve_left hN) with hsin | hsub
  · exact Or.inl hsin
  · exact Or.inr (sub_eq_zero.mp hsub)

/-- Counterexample at `N = 0`: a stress-free straight rod tilted at polar angle `θ = π / 4` is an
orientation-preserving strain-limited pure-force equilibrium satisfying the reduced equation
`N * sin θ * (v₃ - v * N * cos θ) = 0`, yet its center line has nonzero `stdBasis3 0` tangent
component and is not parallel to `stdBasis3 2`. -/
theorem exists_printed_prop41_zero_thrust_counterexample :
    ∃ (P : RodMaterialConstants) (cfg : RodConfiguration) (eq : RodEquilibrium cfg)
      (φ θ ψ : ℝ → ℝ),
      cfg.L = 1 ∧ P.γ = 1 ∧ cfg.IsOrientationPreserving ∧
        IsStrainLimitedEquilibrium P cfg eq ∧
        HasEulerParameterization cfg stdBasis3 φ θ ψ ∧
        φ 0 = 0 ∧ (∀ s ∈ Set.Icc 0 cfg.L, θ s ∈ Set.Ioo 0 (Real.pi / 2)) ∧
        (∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) ∧
        (∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0) ∧
        (∀ s ∈ Set.Icc 0 cfg.L, eq.m s = 0) ∧
        eq.n cfg.L = (0 : ℝ) • stdBasis3 2 ∧
        (∀ s ∈ Set.Icc 0 cfg.L,
          (0 : ℝ) * Real.sin (θ s) *
            (cfg.strainV s 2 -
              shearComplianceV P (eq.coupleComp s) (eq.forceComp s) *
                (0 : ℝ) * Real.cos (θ s)) = 0) ∧
        ⟪deriv cfg.r 0, stdBasis3 0⟫ ≠ 0 ∧
        ¬ ∃ c : ℝ, cfg.r 1 - cfg.r 0 = c • stdBasis3 2 := by
  let P : RodMaterialConstants :=
    { p := 2, α := 1, β := 1, γ := 1, ζ := 1, η := 2, ι := 0
      hp := by norm_num, hα := by norm_num, hβ := by norm_num
      hγ := by norm_num, hζ := by norm_num, hη := by norm_num, hΔ := by norm_num }
  let d3_tilt : Vec3 := eulerFrame stdBasis3 0 (Real.pi / 4) 0 2
  let r : ℝ → Vec3 := fun s ↦ s • d3_tilt
  let φ : ℝ → ℝ := fun _ ↦ 0
  let θ : ℝ → ℝ := fun _ ↦ Real.pi / 4
  let ψ : ℝ → ℝ := fun _ ↦ 0
  have hr_diff : Differentiable ℝ r :=
    fun s ↦ (hasDerivAt_smul_const_vec3 d3_tilt s).differentiableAt
  have hφ_diff : Differentiable ℝ φ := differentiable_const 0
  have hθ_diff : Differentiable ℝ θ := differentiable_const (Real.pi / 4)
  have hψ_diff : Differentiable ℝ ψ := differentiable_const 0
  let cfg := eulerRodConfiguration 1 one_pos stdBasis3 isRightHandedOrthonormalFrame_stdBasis3
    r φ θ ψ hr_diff hφ_diff hθ_diff hψ_diff
  have hcfg_L : cfg.L = 1 :=
    eulerRodConfiguration_L 1 one_pos stdBasis3 isRightHandedOrthonormalFrame_stdBasis3
      r φ θ ψ hr_diff hφ_diff hθ_diff hψ_diff
  have hparam : HasEulerParameterization cfg stdBasis3 φ θ ψ :=
    eulerRodConfiguration_hasEulerParameterization 1 one_pos stdBasis3
      isRightHandedOrthonormalFrame_stdBasis3 r φ θ ψ hr_diff hφ_diff hθ_diff hψ_diff
  let eq : RodEquilibrium cfg :=
    { n := 0
      m := 0
      f := 0
      l := 0
      differentiable_n := differentiable_const 0
      differentiable_m := differentiable_const 0
      linear_momentum := fun _ _ ↦ by simp
      angular_momentum := fun _ _ ↦ by simp }
  have hv_eq : ∀ s ∈ Set.Icc (0 : ℝ) cfg.L, cfg.strainV s = ![0, 0, 1] := by
    intro s hs
    have hfr := cfg.frame_isRightHandedOrthonormal hs
    have hdr : deriv cfg.r s = cfg.frame s 2 := by
      rw [eulerRodConfiguration_r, (hasDerivAt_smul_const_vec3 d3_tilt s).deriv,
        eulerRodConfiguration_frame]
    funext k; fin_cases k
    · rw [Fin.zero_eta, cfg.strainV_apply, hdr, hfr.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0)]
      rfl
    · rw [Fin.mk_one, cfg.strainV_apply, hdr, hfr.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]
      rfl
    · change cfg.strainV s 2 = 1
      rw [cfg.strainV_apply, hdr, hfr.inner_self 2]
  have hu_eq : ∀ s ∈ Set.Icc (0 : ℝ) cfg.L, cfg.strainU s = 0 := by
    intro s hs
    have hdφ : deriv φ s = 0 := deriv_const s (0 : ℝ)
    have hdθ : deriv θ s = 0 := deriv_const s (Real.pi / 4)
    funext k; fin_cases k
    · rw [Fin.zero_eta, strainU_zero_euler hparam hs, hdφ, hdθ]; simp
    · rw [Fin.mk_one, strainU_one_euler hparam hs, hdφ, hdθ]; simp
    · change cfg.strainU s 2 = 0
      rw [strainU_two_euler hparam hs, hdφ]; simp
  have hconst : IsStrainLimitedEquilibrium P cfg eq := by
    rw [isStrainLimitedEquilibrium_iff]
    intro s hs
    have hc0 : eq.coupleComp s = 0 := (eq_m_eq_zero_iff_coupleComp_eq_zero eq hs).mp rfl
    have hf0 : eq.forceComp s = 0 := by
      funext k; rw [eq.forceComp_apply]; change ⟪(0 : Vec3), cfg.frame s k⟫ = 0; simp
    rw [hu_eq s hs, hv_eq s hs, hc0, hf0]
    refine ⟨?_, ?_⟩
    · funext k; fin_cases k <;> simp
    · funext k; fin_cases k <;> simp
  have hsin_pos : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  refine ⟨P, cfg, eq, φ, θ, ψ, hcfg_L, rfl, ?_, hconst, hparam, rfl, ?_,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, by simp [eq],
    fun _ _ ↦ by ring, ?_, ?_⟩
  · rw [cfg.isOrientationPreserving_iff]
    intro s hs; rw [hv_eq s hs]; norm_num
  · intro _ _
    exact ⟨by dsimp [θ]; linarith [Real.pi_pos], by dsimp [θ]; linarith [Real.pi_pos]⟩
  · have h0_mem : (0 : ℝ) ∈ Set.Icc 0 cfg.L := ⟨le_rfl, by linarith [hcfg_L]⟩
    have hn0 : eq.n 0 = (0 : ℝ) • stdBasis3 2 := by simp [eq]
    have hv0_2 : cfg.strainV 0 2 = 1 := congr_fun (hv_eq 0 h0_mem) 2
    rw [inner_deriv_r_g0_of_eq_smul_g2 hconst hparam h0_mem hn0, hv0_2]
    simp only [φ, θ, Real.cos_zero, mul_one, mul_zero, zero_mul, sub_zero]
    exact ne_of_gt hsin_pos
  · rintro ⟨c, hc⟩
    have hval := congr_arg (fun v : Vec3 ↦ v 0) hc
    simp only [cfg, eulerRodConfiguration_r, r, d3_tilt, eulerFrame_two_phi_zero,
      one_smul, zero_smul, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      stdBasis3_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hval
    linarith

/-! ## Unsheared Twisted Equilibrium State, Chirality, and Asymptotic Limits -/

/-- Closed-form constant torsional strain `u₃` of the unsheared (`θ = 0`) pure-force equilibrium
state under end thrust `N` (with normalized force scale `γ = 1`). -/
noncomputable def unshearedTwistU3 (P : RodMaterialConstants) (N : ℝ) : ℝ :=
  (1 + (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p) ^ (-(1 / P.p)) *
    (-P.ι * N / P.det23)

/-- Definitional formula for `unshearedTwistU3`. -/
theorem unshearedTwistU3_def (P : RodMaterialConstants) (N : ℝ) :
    unshearedTwistU3 P N =
      (1 + (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p) ^ (-(1 / P.p)) *
        (-P.ι * N / P.det23) := by rfl

/-- Closed-form constant dilatation strain `v₃` of the unsheared (`θ = 0`) pure-force equilibrium
state under end thrust `N` (with normalized force scale `γ = 1`). -/
noncomputable def unshearedDilatationV3 (P : RodMaterialConstants) (N : ℝ) : ℝ :=
  1 + (1 + (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p) ^ (-(1 / P.p)) *
    (P.β ^ 2 * N / P.det23)

/-- Definitional formula for `unshearedDilatationV3`. -/
theorem unshearedDilatationV3_def (P : RodMaterialConstants) (N : ℝ) :
    unshearedDilatationV3 P N =
      1 + (1 + (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p) ^ (-(1 / P.p)) *
        (P.β ^ 2 * N / P.det23) := by rfl

private theorem complianceFactor_zero_unsheared {P : RodMaterialConstants} (hγ : P.γ = 1)
    (N : ℝ) :
    complianceFactor P 0 ![0, 0, N] =
      (1 + (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p) ^ (-(1 / P.p)) := by
  have hβ_pos : 0 < P.β := P.hβ
  have hΔ_pos : 0 < P.det23 := P.det23_pos
  have hq : stressQuadForm P 0 ![0, 0, N] = (P.β ^ 2 / P.det23) * |N| ^ 2 := by
    rw [stressQuadForm_def, sq_abs]
    simp
  have hβ_rpow : (P.β ^ 2) ^ (P.p / 2) = P.β ^ P.p := by
    rw [← rpow_natCast P.β 2, ← rpow_mul (le_of_lt hβ_pos)]
    congr 1; push_cast; ring
  have hN_rpow : (|N| ^ 2) ^ (P.p / 2) = |N| ^ P.p := by
    rw [← rpow_natCast |N| 2, ← rpow_mul (abs_nonneg N)]
    congr 1; push_cast; ring
  rw [complianceFactor_def, hγ, one_rpow, hq,
    mul_rpow (div_nonneg (sq_nonneg P.β) (le_of_lt hΔ_pos)) (sq_nonneg |N|),
    div_rpow (sq_nonneg P.β) (le_of_lt hΔ_pos), hβ_rpow, hN_rpow]

/-- Forward flexural-torsional strain formula at `m = 0` and `n = ![0, 0, N]` when `P.γ = 1`. -/
theorem strainFromStressU_zero_unsheared {P : RodMaterialConstants} (hγ : P.γ = 1) (N : ℝ) :
    strainFromStressU P 0 ![0, 0, N] = ![0, 0, unshearedTwistU3 P N] := by
  funext k; fin_cases k
  · simp
  · simp
  · change strainFromStressU P 0 ![0, 0, N] 2 = unshearedTwistU3 P N
    have hm2 : (0 : Fin 3 → ℝ) 2 = 0 := rfl
    have hn2 : (![0, 0, N] : Fin 3 → ℝ) 2 = N := rfl
    rw [strainFromStressU_two, complianceFactor_zero_unsheared hγ N, unshearedTwistU3_def,
      hm2, hn2]
    ring

/-- Forward shear-dilatation strain formula at `m = 0` and `n = ![0, 0, N]` when `P.γ = 1`. -/
theorem strainFromStressV_zero_unsheared {P : RodMaterialConstants} (hγ : P.γ = 1) (N : ℝ) :
    strainFromStressV P 0 ![0, 0, N] = ![0, 0, unshearedDilatationV3 P N] := by
  funext k; fin_cases k
  · simp
  · simp
  · change strainFromStressV P 0 ![0, 0, N] 2 = unshearedDilatationV3 P N
    have hm2 : (0 : Fin 3 → ℝ) 2 = 0 := rfl
    have hn2 : (![0, 0, N] : Fin 3 → ℝ) 2 = N := rfl
    rw [strainFromStressV_two, complianceFactor_zero_unsheared hγ N, unshearedDilatationV3_def,
      hm2, hn2]
    ring

/-- Complete characterization of the unsheared (`θ(0) = 0`, `φ(0) = 0`) pure-force strain-limited
equilibrium state with normalized force scale `P.γ = 1`: constant strains, straight center line
parallel to `g 2`, and uniformly precessing transverse directors. -/
theorem unsheared_pure_force_equilibrium_characterization {P : RodMaterialConstants}
    (hγ : P.γ = 1) {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    {N : ℝ} (hnL : eq.n cfg.L = N • g 2) (hm : ∀ s ∈ Set.Icc 0 cfg.L, eq.m s = 0)
    (hθ0 : θ 0 = 0) (hφ0 : φ 0 = 0) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    θ s = 0 ∧
      cfg.strainU s = ![0, 0, unshearedTwistU3 P N] ∧
      cfg.strainV s = ![0, 0, unshearedDilatationV3 P N] ∧
      deriv cfg.r s = unshearedDilatationV3 P N • g 2 ∧
      (cfg.IsOrientationPreserving →
        deriv cfg.r s =
          Real.sqrt (cfg.strainV s 0 ^ 2 + cfg.strainV s 1 ^ 2 + cfg.strainV s 2 ^ 2) • g 2) ∧
      cfg.d1 s =
        Real.cos (unshearedTwistU3 P N * s + ψ 0) • g 0 +
          Real.sin (unshearedTwistU3 P N * s + ψ 0) • g 1 ∧
      cfg.d2 s =
        -Real.sin (unshearedTwistU3 P N * s + ψ 0) • g 0 +
          Real.cos (unshearedTwistU3 P N * s + ψ 0) • g 1 ∧
      cfg.d3 s = g 2 := by
  have hθ_all : ∀ t ∈ Set.Icc 0 cfg.L, θ t = 0 := fun t ht ↦ by
    rw [theta_eq_const_of_pure_force hconst hparam hf hl hnL hm ht, hθ0]
  have hfc_all : ∀ t ∈ Set.Icc 0 cfg.L, eq.forceComp t = ![0, 0, N] := by
    intro t ht
    rw [forceComp_of_eq_smul_g2 eq hparam ht (eq_n_of_end_thrust eq hf hnL ht), hθ_all t ht,
      Real.sin_zero, Real.cos_zero]
    funext k; fin_cases k <;> simp
  have hu_all : ∀ t ∈ Set.Icc 0 cfg.L, cfg.strainU t = ![0, 0, unshearedTwistU3 P N] := by
    intro t ht
    rcases (isStrainLimitedEquilibrium_iff P cfg eq).mp hconst t ht with ⟨hu, _⟩
    rw [hu, (eq_m_eq_zero_iff_coupleComp_eq_zero eq ht).mp (hm t ht), hfc_all t ht,
      strainFromStressU_zero_unsheared hγ N]
  have hv_all : ∀ t ∈ Set.Icc 0 cfg.L, cfg.strainV t = ![0, 0, unshearedDilatationV3 P N] := by
    intro t ht
    rcases (isStrainLimitedEquilibrium_iff P cfg eq).mp hconst t ht with ⟨_, hv⟩
    rw [hv, (eq_m_eq_zero_iff_coupleComp_eq_zero eq ht).mp (hm t ht), hfc_all t ht,
      strainFromStressV_zero_unsheared hγ N]
  have hd3_all : ∀ t ∈ Set.Icc 0 cfg.L, cfg.d3 t = g 2 := by
    intro t ht
    rw [← cfg.frame_two t, hparam.frame_eq ht, hθ_all t ht, eulerFrame_two_theta_zero]
  have hdr_s : deriv cfg.r s = unshearedDilatationV3 P N • g 2 := by
    rw [cfg.deriv_r_eq_sum_strainV hs, hv_all s hs, Fin.sum_univ_three, cfg.frame_two,
      hd3_all s hs]
    change (0 : ℝ) • cfg.frame s 0 + (0 : ℝ) • cfg.frame s 1 + unshearedDilatationV3 P N • g 2 = _
    simp
  have hangle_sum : ψ s + φ s = unshearedTwistU3 P N * s + ψ 0 := by
    let G : ℝ → ℝ := fun t ↦ (ψ t + φ t) - (unshearedTwistU3 P N * t + ψ 0)
    have hG_at : ∀ t : ℝ,
        HasDerivAt G ((deriv ψ t + deriv φ t) - unshearedTwistU3 P N) t := fun t ↦ by
      have hlin : HasDerivAt (fun τ ↦ unshearedTwistU3 P N * τ + ψ 0)
          (unshearedTwistU3 P N) t := by
        simpa using ((hasDerivAt_id t).const_mul (unshearedTwistU3 P N)).add_const (ψ 0)
      exact ((hparam.differentiable_ψ t).hasDerivAt.add
        (hparam.differentiable_φ t).hasDerivAt).sub hlin
    have hG_deriv : ∀ t ∈ Set.Icc 0 cfg.L, deriv G t = 0 := by
      intro t ht
      rw [(hG_at t).deriv]
      have hψt := deriv_psi_add_cos_theta_mul_deriv_phi_eq hparam ht
      have hu2_t : cfg.strainU t 2 = unshearedTwistU3 P N := congr_fun (hu_all t ht) 2
      rw [hθ_all t ht, Real.cos_zero, one_mul, hu2_t] at hψt
      linarith
    have hG_eq : G s = G 0 :=
      eq_const_of_deriv_eq_zero_on_Icc (fun t ↦ (hG_at t).differentiableAt) hG_deriv
        hs ⟨le_rfl, le_of_lt cfg.hL⟩
    dsimp [G] at hG_eq
    linarith
  have hd1_s :
      cfg.d1 s =
        Real.cos (unshearedTwistU3 P N * s + ψ 0) • g 0 +
          Real.sin (unshearedTwistU3 P N * s + ψ 0) • g 1 := by
    rw [← cfg.frame_zero s, hparam.frame_eq hs, hθ_all s hs, eulerFrame_zero_theta_zero,
      hangle_sum]
  have hd2_s :
      cfg.d2 s =
        -Real.sin (unshearedTwistU3 P N * s + ψ 0) • g 0 +
          Real.cos (unshearedTwistU3 P N * s + ψ 0) • g 1 := by
    rw [← cfg.frame_one s, hparam.frame_eq hs, hθ_all s hs, eulerFrame_one_theta_zero,
      hangle_sum]
  refine ⟨hθ_all s hs, hu_all s hs, hv_all s hs, hdr_s, ?_, hd1_s, hd2_s, hd3_all s hs⟩
  intro horient
  have hv0 : cfg.strainV s 0 = 0 := congr_fun (hv_all s hs) 0
  have hv1 : cfg.strainV s 1 = 0 := congr_fun (hv_all s hs) 1
  have hv2 : cfg.strainV s 2 = unshearedDilatationV3 P N := congr_fun (hv_all s hs) 2
  have hv2_pos : 0 < unshearedDilatationV3 P N := by
    have hp := (cfg.isOrientationPreserving_iff.mp horient) s hs
    rwa [hv2] at hp
  rw [hdr_s, hv0, hv1, hv2]
  have hsq : (0 : ℝ) ^ 2 + 0 ^ 2 + unshearedDilatationV3 P N ^ 2 =
      unshearedDilatationV3 P N ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (le_of_lt hv2_pos)]

private theorem hasDerivAt_unshearedThrust_r (P : RodMaterialConstants) (g : Fin 3 → Vec3)
    (r₀ : Vec3) (N s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ r₀ + (unshearedDilatationV3 P N * t) • g 2)
      (unshearedDilatationV3 P N • g 2) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ unshearedDilatationV3 P N * t)
      (unshearedDilatationV3 P N) s := by
    simpa using (hasDerivAt_id s).const_mul (unshearedDilatationV3 P N)
  simpa using (h1.smul_const (g 2)).const_add r₀

/-- Explicit unsheared twisted Cosserat rod configuration of length `L > 0` under end thrust `N`,
with base position `r₀` and initial twist angle `ψ₀` relative to ambient frame `g`. -/
noncomputable def unshearedThrustConfig (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g)
    (r₀ : Vec3) (ψ₀ N : ℝ) : RodConfiguration :=
  eulerRodConfiguration L hL g hg
    (fun s ↦ r₀ + (unshearedDilatationV3 P N * s) • g 2)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun s ↦ unshearedTwistU3 P N * s + ψ₀)
    (fun s ↦ (hasDerivAt_unshearedThrust_r P g r₀ N s).differentiableAt)
    (differentiable_const 0) (differentiable_const 0)
    ((differentiable_id.const_mul (unshearedTwistU3 P N)).add_const ψ₀)

private theorem unshearedThrustConfig_r_eq (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N : ℝ) :
    (unshearedThrustConfig P L hL g hg r₀ ψ₀ N).r =
      fun s ↦ r₀ + (unshearedDilatationV3 P N * s) • g 2 :=
  eulerRodConfiguration_r _ _ _ _ _ _ _ _ _ _ _ _

@[simp]
theorem unshearedThrustConfig_L (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N : ℝ) :
    (unshearedThrustConfig P L hL g hg r₀ ψ₀ N).L = L :=
  eulerRodConfiguration_L _ _ _ _ _ _ _ _ _ _ _ _

@[simp]
theorem unshearedThrustConfig_r (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N s : ℝ) :
    (unshearedThrustConfig P L hL g hg r₀ ψ₀ N).r s =
      r₀ + (unshearedDilatationV3 P N * s) • g 2 :=
  congr_fun (unshearedThrustConfig_r_eq P L hL g hg r₀ ψ₀ N) s

@[simp]
theorem unshearedThrustConfig_frame (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N s : ℝ) :
    (unshearedThrustConfig P L hL g hg r₀ ψ₀ N).frame s =
      eulerFrame g 0 0 (unshearedTwistU3 P N * s + ψ₀) :=
  eulerRodConfiguration_frame _ _ _ _ _ _ _ _ _ _ _ _ s

/-- Explicit pure-force `RodEquilibrium` (`n(s) = N • g 2`, `m = 0`, `f = 0`, `l = 0`) associated
with `unshearedThrustConfig`. -/
noncomputable def unshearedThrustEquilibrium (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g)
    (r₀ : Vec3) (ψ₀ N : ℝ) :
    RodEquilibrium (unshearedThrustConfig P L hL g hg r₀ ψ₀ N) where
  n := fun _ ↦ N • g 2
  m := 0
  f := 0
  l := 0
  differentiable_n := differentiable_const _
  differentiable_m := differentiable_const 0
  linear_momentum := fun _ _ ↦ by simp
  angular_momentum := fun s _ ↦ by
    have hdr : deriv (unshearedThrustConfig P L hL g hg r₀ ψ₀ N).r s =
        unshearedDilatationV3 P N • g 2 := by
      rw [unshearedThrustConfig_r_eq]
      exact (hasDerivAt_unshearedThrust_r P g r₀ N s).deriv
    change deriv (fun _ : ℝ ↦ (0 : Vec3)) s +
      cross3 (deriv (unshearedThrustConfig P L hL g hg r₀ ψ₀ N).r s) (N • g 2) + 0 = 0
    rw [deriv_const, hdr, cross3_smul_left, cross3_smul_right, cross3_self]
    simp

@[simp]
theorem unshearedThrustEquilibrium_n (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N s : ℝ) :
    (unshearedThrustEquilibrium P L hL g hg r₀ ψ₀ N).n s = N • g 2 := by rfl

@[simp]
theorem unshearedThrustEquilibrium_m (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N : ℝ) :
    (unshearedThrustEquilibrium P L hL g hg r₀ ψ₀ N).m = 0 := by rfl

@[simp]
theorem unshearedThrustEquilibrium_f (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N : ℝ) :
    (unshearedThrustEquilibrium P L hL g hg r₀ ψ₀ N).f = 0 := by rfl

@[simp]
theorem unshearedThrustEquilibrium_l (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N : ℝ) :
    (unshearedThrustEquilibrium P L hL g hg r₀ ψ₀ N).l = 0 := by rfl

/-- When `P.γ = 1`, `unshearedThrustConfig` and `unshearedThrustEquilibrium` satisfy the
strain-limiting constitutive law across `[0, L]`. -/
theorem unshearedThrustEquilibrium_isStrainLimitedEquilibrium {P : RodMaterialConstants}
    (hγ : P.γ = 1) (L : ℝ) (hL : 0 < L) (g : Fin 3 → Vec3)
    (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N : ℝ) :
    IsStrainLimitedEquilibrium P
      (unshearedThrustConfig P L hL g hg r₀ ψ₀ N)
      (unshearedThrustEquilibrium P L hL g hg r₀ ψ₀ N) := by
  let cfg := unshearedThrustConfig P L hL g hg r₀ ψ₀ N
  let eq := unshearedThrustEquilibrium P L hL g hg r₀ ψ₀ N
  have hparam : HasEulerParameterization cfg g
      (fun _ ↦ 0) (fun _ ↦ 0) (fun s ↦ unshearedTwistU3 P N * s + ψ₀) :=
    eulerRodConfiguration_hasEulerParameterization _ _ _ _ _ _ _ _ _ _ _ _
  rw [isStrainLimitedEquilibrium_iff]
  intro s hs
  have hc0 : eq.coupleComp s = 0 := (eq_m_eq_zero_iff_coupleComp_eq_zero eq hs).mp rfl
  have hf_comp : eq.forceComp s = ![0, 0, N] := by
    rw [forceComp_of_eq_smul_g2 eq hparam hs rfl, Real.sin_zero, Real.cos_zero]
    funext k; fin_cases k <;> simp
  rw [hc0, hf_comp, strainFromStressU_zero_unsheared hγ N, strainFromStressV_zero_unsheared hγ N]
  have hdφ : deriv (fun _ : ℝ ↦ (0 : ℝ)) s = 0 := deriv_const s 0
  have hdψ : deriv (fun t : ℝ ↦ unshearedTwistU3 P N * t + ψ₀) s = unshearedTwistU3 P N := by
    have h1 : HasDerivAt (fun t : ℝ ↦ unshearedTwistU3 P N * t + ψ₀)
        (unshearedTwistU3 P N) s := by
      simpa using ((hasDerivAt_id s).const_mul (unshearedTwistU3 P N)).add_const ψ₀
    exact h1.deriv
  refine ⟨?_, ?_⟩
  · funext k; fin_cases k
    · rw [Fin.zero_eta, strainU_zero_euler hparam hs, hdφ]; simp
    · rw [Fin.mk_one, strainU_one_euler hparam hs, hdφ]; simp
    · change cfg.strainU s 2 = unshearedTwistU3 P N
      rw [strainU_two_euler hparam hs, hdφ, hdψ]; simp
  · have hfr := cfg.frame_isRightHandedOrthonormal hs
    have hdr : deriv cfg.r s = unshearedDilatationV3 P N • cfg.frame s 2 := by
      rw [show cfg.r = _ from unshearedThrustConfig_r_eq P L hL g hg r₀ ψ₀ N,
        (hasDerivAt_unshearedThrust_r P g r₀ N s).deriv,
        show cfg.frame s = _ from unshearedThrustConfig_frame P L hL g hg r₀ ψ₀ N s,
        eulerFrame_two_theta_zero]
    funext k; fin_cases k
    · rw [Fin.zero_eta, cfg.strainV_apply, hdr, real_inner_smul_left,
        hfr.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0), mul_zero]; rfl
    · rw [Fin.mk_one, cfg.strainV_apply, hdr, real_inner_smul_left,
        hfr.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1), mul_zero]; rfl
    · change cfg.strainV s 2 = unshearedDilatationV3 P N
      rw [cfg.strainV_apply, hdr, real_inner_smul_left, hfr.inner_self 2, mul_one]

/-- Positivity of `unshearedDilatationV3 P N` whenever either the end thrust is tensile
(`0 ≤ N`) or the material constants satisfy the universal orientation-preservation inequality
`1 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2`. -/
theorem unshearedDilatationV3_pos (P : RodMaterialConstants) (N : ℝ)
    (h : 0 ≤ N ∨ 1 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2) :
    0 < unshearedDilatationV3 P N := by
  have hβ : 0 < P.β := P.hβ
  have hΔ : 0 < P.det23 := P.det23_pos
  have ha : 0 < P.β ^ P.p / P.det23 ^ (P.p / 2) :=
    div_pos (rpow_pos_of_pos hβ P.p) (rpow_pos_of_pos hΔ (P.p / 2))
  have hpref : 0 < (1 + (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p) ^ (-(1 / P.p)) := by
    apply rpow_pos_of_pos
    have hnn : 0 ≤ (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p :=
      mul_nonneg (le_of_lt ha) (rpow_nonneg (abs_nonneg N) P.p)
    linarith
  rcases h with hN | hmat
  · rw [unshearedDilatationV3_def]
    have hterm : 0 ≤ P.β ^ 2 * N / P.det23 :=
      div_nonneg (mul_nonneg (sq_nonneg P.β) hN) (le_of_lt hΔ)
    linarith [mul_nonneg (le_of_lt hpref) hterm]
  · rcases le_or_gt 0 N with hN0 | hN_neg
    · rw [unshearedDilatationV3_def]
      have hterm : 0 ≤ P.β ^ 2 * N / P.det23 :=
        div_nonneg (mul_nonneg (sq_nonneg P.β) hN0) (le_of_lt hΔ)
      linarith [mul_nonneg (le_of_lt hpref) hterm]
    · have hN_abs_pos : 0 < |N| := abs_pos.mpr (ne_of_lt hN_neg)
      let x : ℝ := P.β * P.det23 ^ (-(1 / 2 : ℝ)) * |N|
      have hx_pos : 0 < x :=
        mul_pos (mul_pos hβ (rpow_pos_of_pos hΔ _)) hN_abs_pos
      have hxp_eq : (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p = x ^ P.p := by
        dsimp [x]
        rw [mul_rpow (mul_nonneg (le_of_lt hβ) (rpow_nonneg (le_of_lt hΔ) _)) (abs_nonneg N),
          mul_rpow (le_of_lt hβ) (rpow_nonneg (le_of_lt hΔ) _), ← rpow_mul (le_of_lt hΔ)]
        have hexp : -(1 / 2 : ℝ) * P.p = -(P.p / 2) := by ring
        rw [hexp, rpow_neg (le_of_lt hΔ), ← div_eq_mul_inv]
      have hpref_lt :
          (1 + (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p) ^ (-(1 / P.p)) < x⁻¹ := by
        rw [hxp_eq]
        have hxp_pos : 0 < x ^ P.p := rpow_pos_of_pos hx_pos P.p
        have hlt := rpow_lt_rpow_of_neg hxp_pos (lt_add_of_pos_left _ one_pos)
          (neg_lt_zero.mpr (one_div_pos.mpr P.hp))
        have hinv : (x ^ P.p) ^ (-(1 / P.p)) = x⁻¹ := by
          rw [← rpow_mul (le_of_lt hx_pos)]
          have hp_ne : P.p ≠ 0 := ne_of_gt P.hp
          have hexp : P.p * (-(1 / P.p)) = -1 := by field_simp
          rw [hexp, rpow_neg_one]
        rwa [hinv] at hlt
      have hfac_pos : 0 < P.β ^ 2 * (-N) / P.det23 :=
        div_pos (mul_pos (sq_pos_of_pos hβ) (neg_pos.mpr hN_neg)) hΔ
      have hprod_lt :
          (1 + (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p) ^ (-(1 / P.p)) *
            (P.β ^ 2 * (-N) / P.det23) <
            P.β * P.det23 ^ (-(1 / 2 : ℝ)) := by
        have hmul := mul_lt_mul_of_pos_right hpref_lt hfac_pos
        have hrhs : x⁻¹ * (P.β ^ 2 * (-N) / P.det23) = P.β * P.det23 ^ (-(1 / 2 : ℝ)) := by
          dsimp [x]
          rw [abs_of_neg hN_neg]
          have hβ_ne : P.β ≠ 0 := ne_of_gt hβ
          have hN_ne : -N ≠ 0 := ne_of_gt (neg_pos.mpr hN_neg)
          have hpow : (P.det23 ^ (-(1 / 2 : ℝ)))⁻¹ * P.det23⁻¹ =
              P.det23 ^ (-(1 / 2 : ℝ)) := by
            rw [← rpow_neg (le_of_lt hΔ), neg_neg, ← rpow_neg_one P.det23, ← rpow_add hΔ]
            congr 1; norm_num
          calc
            (P.β * P.det23 ^ (-(1 / 2 : ℝ)) * (-N))⁻¹ * (P.β ^ 2 * (-N) / P.det23) =
                (P.β⁻¹ * P.β ^ 2) * ((-N)⁻¹ * (-N)) *
                  ((P.det23 ^ (-(1 / 2 : ℝ)))⁻¹ * P.det23⁻¹) := by
                rw [div_eq_mul_inv, mul_inv, mul_inv]; ring
            _ = P.β * P.det23 ^ (-(1 / 2 : ℝ)) := by
                rw [hpow, inv_mul_cancel₀ hN_ne, mul_one]
                field_simp
        rwa [hrhs] at hmul
      have hβ2_lt : P.β ^ 2 < P.det23 := by
        have hΔ_eq : P.det23 = P.β ^ 2 * P.η ^ 2 - P.ι ^ 2 := rfl
        have hmul := mul_lt_mul_of_pos_left hmat (sq_pos_of_pos hβ)
        have hβ_ne : P.β ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hβ)
        have hlhs : P.β ^ 2 * (1 + P.ι ^ 2 / P.β ^ 2) = P.β ^ 2 + P.ι ^ 2 := by field_simp
        rw [hlhs] at hmul
        rw [hΔ_eq]
        linarith
      have hlim_sq : (P.β * P.det23 ^ (-(1 / 2 : ℝ))) ^ 2 < 1 := by
        rw [mul_pow, ← rpow_natCast (P.det23 ^ _), ← rpow_mul (le_of_lt hΔ)]
        have hexp : (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 := by norm_num
        rw [hexp, rpow_neg_one, ← div_eq_mul_inv]
        exact (div_lt_one hΔ).mpr hβ2_lt
      have hlim_pos : 0 < P.β * P.det23 ^ (-(1 / 2 : ℝ)) :=
        mul_pos hβ (rpow_pos_of_pos hΔ _)
      have hlim_lt_one : P.β * P.det23 ^ (-(1 / 2 : ℝ)) < 1 := by nlinarith
      rw [unshearedDilatationV3_def]
      have hneg_eq :
          (1 + (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p) ^ (-(1 / P.p)) *
            (P.β ^ 2 * N / P.det23) =
          -((1 + (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p) ^ (-(1 / P.p)) *
            (P.β ^ 2 * (-N) / P.det23)) := by ring
      linarith

/-- Orientation preservation of `unshearedThrustConfig` whenever `0 ≤ N` or
`1 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2`. -/
theorem unshearedThrustConfig_isOrientationPreserving (P : RodMaterialConstants)
    (L : ℝ) (hL : 0 < L) (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g)
    (r₀ : Vec3) (ψ₀ N : ℝ) (h : 0 ≤ N ∨ 1 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2) :
    (unshearedThrustConfig P L hL g hg r₀ ψ₀ N).IsOrientationPreserving := by
  let cfg := unshearedThrustConfig P L hL g hg r₀ ψ₀ N
  rw [cfg.isOrientationPreserving_iff]
  intro s hs
  have hfr := cfg.frame_isRightHandedOrthonormal hs
  have hdr : deriv cfg.r s = unshearedDilatationV3 P N • cfg.frame s 2 := by
    rw [show cfg.r = _ from unshearedThrustConfig_r_eq P L hL g hg r₀ ψ₀ N,
      (hasDerivAt_unshearedThrust_r P g r₀ N s).deriv,
      show cfg.frame s = _ from unshearedThrustConfig_frame P L hL g hg r₀ ψ₀ N s,
      eulerFrame_two_theta_zero]
  rw [cfg.strainV_apply, hdr, real_inner_smul_left, hfr.inner_self 2, mul_one]
  exact unshearedDilatationV3_pos P N h

/-- Right-handed chirality sign law: under tensile end thrust `N > 0`, `ι > 0` produces negative
torsional twist `unshearedTwistU3 P N < 0` (unwinding under tension). -/
theorem unshearedTwistU3_neg_of_pos_of_iota_pos (P : RodMaterialConstants) {N : ℝ}
    (hN : 0 < N) (hι : 0 < P.ι) :
    unshearedTwistU3 P N < 0 := by
  rw [unshearedTwistU3_def]
  have ha : 0 ≤ (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p :=
    mul_nonneg (div_nonneg (rpow_nonneg (le_of_lt P.hβ) _)
      (rpow_nonneg (le_of_lt P.det23_pos) _)) (rpow_nonneg (abs_nonneg N) _)
  have hpref : 0 < (1 + (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p) ^ (-(1 / P.p)) :=
    rpow_pos_of_pos (by linarith) _
  have hfrac : -P.ι * N / P.det23 < 0 :=
    div_neg_of_neg_of_pos (by nlinarith) P.det23_pos
  exact mul_neg_of_pos_of_neg hpref hfrac

/-- Left-handed chirality sign law: under tensile end thrust `N > 0`, `ι < 0` produces positive
torsional twist `0 < unshearedTwistU3 P N`. -/
theorem unshearedTwistU3_pos_of_pos_of_iota_neg (P : RodMaterialConstants) {N : ℝ}
    (hN : 0 < N) (hι : P.ι < 0) :
    0 < unshearedTwistU3 P N := by
  rw [unshearedTwistU3_def]
  have ha : 0 ≤ (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p :=
    mul_nonneg (div_nonneg (rpow_nonneg (le_of_lt P.hβ) _)
      (rpow_nonneg (le_of_lt P.det23_pos) _)) (rpow_nonneg (abs_nonneg N) _)
  have hpref : 0 < (1 + (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p) ^ (-(1 / P.p)) :=
    rpow_pos_of_pos (by linarith) _
  have hfrac : 0 < -P.ι * N / P.det23 :=
    div_pos (by nlinarith) P.det23_pos
  exact mul_pos hpref hfrac

/-- For any nonzero end thrust `N ≠ 0`, the unsheared rod is twisted (`unshearedTwistU3 P N ≠ 0`)
if and only if the chirality parameter `P.ι` is nonzero. -/
theorem unshearedTwistU3_ne_zero_iff (P : RodMaterialConstants) {N : ℝ} (hN : N ≠ 0) :
    unshearedTwistU3 P N ≠ 0 ↔ P.ι ≠ 0 := by
  rw [unshearedTwistU3_def]
  have ha : 0 ≤ (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p :=
    mul_nonneg (div_nonneg (rpow_nonneg (le_of_lt P.hβ) _)
      (rpow_nonneg (le_of_lt P.det23_pos) _)) (rpow_nonneg (abs_nonneg N) _)
  have hpref_ne : (1 + (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p) ^ (-(1 / P.p)) ≠ 0 :=
    ne_of_gt (rpow_pos_of_pos (by linarith) _)
  have hΔ_ne : P.det23 ≠ 0 := ne_of_gt P.det23_pos
  rw [mul_ne_zero_iff, div_ne_zero_iff, mul_ne_zero_iff, neg_ne_zero]
  exact ⟨fun h ↦ h.2.1.1, fun hι ↦ ⟨hpref_ne, ⟨hι, hN⟩, hΔ_ne⟩⟩

/-- Odd symmetry `unshearedTwistU3 P (-N) = -unshearedTwistU3 P N` under thrust reversal. -/
theorem unshearedTwistU3_neg (P : RodMaterialConstants) (N : ℝ) :
    unshearedTwistU3 P (-N) = -unshearedTwistU3 P N := by
  rw [unshearedTwistU3_def, unshearedTwistU3_def, abs_neg]
  ring

/-- Odd symmetry of the extensional strain `unshearedDilatationV3 P (-N) - 1` under thrust
reversal. -/
theorem unshearedDilatationV3_sub_one_neg (P : RodMaterialConstants) (N : ℝ) :
    unshearedDilatationV3 P (-N) - 1 = -(unshearedDilatationV3 P N - 1) := by
  rw [unshearedDilatationV3_def, unshearedDilatationV3_def, abs_neg]
  ring

private theorem tendsto_unsheared_scaled_atTop (P : RodMaterialConstants) (c : ℝ) :
    Tendsto
      (fun N : ℝ ↦
        (1 + (P.β ^ P.p / P.det23 ^ (P.p / 2)) * |N| ^ P.p) ^ (-(1 / P.p)) * (c * N))
      atTop (nhds ((P.β⁻¹ * P.det23 ^ (1 / 2 : ℝ)) * c)) := by
  let a : ℝ := P.β ^ P.p / P.det23 ^ (P.p / 2)
  have hβ : 0 < P.β := P.hβ
  have hΔ : 0 < P.det23 := P.det23_pos
  have hp_ne : P.p ≠ 0 := ne_of_gt P.hp
  have ha_pos : 0 < a := div_pos (rpow_pos_of_pos hβ P.p) (rpow_pos_of_pos hΔ (P.p / 2))
  have ha_rpow : a ^ (-(1 / P.p)) = P.β⁻¹ * P.det23 ^ (1 / 2 : ℝ) := by
    have ha_eq : a = (P.β * P.det23 ^ (-(1 / 2 : ℝ))) ^ P.p := by
      rw [mul_rpow (le_of_lt hβ) (rpow_nonneg (le_of_lt hΔ) _), ← rpow_mul (le_of_lt hΔ)]
      have hexp : -(1 / 2 : ℝ) * P.p = -(P.p / 2) := by ring
      rw [hexp, rpow_neg (le_of_lt hΔ), ← div_eq_mul_inv]
    rw [ha_eq, ← rpow_mul (mul_nonneg (le_of_lt hβ) (rpow_nonneg (le_of_lt hΔ) _))]
    have hexp1 : P.p * (-(1 / P.p)) = -1 := by field_simp
    rw [hexp1, rpow_neg_one, mul_inv, ← rpow_neg (le_of_lt hΔ)]
    congr 2; ring
  have htend_base : Tendsto (fun N : ℝ ↦ N ^ (-P.p) + a) atTop (nhds a) := by
    simpa [zero_add] using (tendsto_rpow_neg_atTop P.hp).add_const a
  have htend_rpow :
      Tendsto (fun N : ℝ ↦ (N ^ (-P.p) + a) ^ (-(1 / P.p)) * c) atTop
        (nhds ((P.β⁻¹ * P.det23 ^ (1 / 2 : ℝ)) * c)) := by
    rw [← ha_rpow]
    exact ((ContinuousAt.rpow_const continuousAt_id
      (Or.inl (ne_of_gt ha_pos))).tendsto.comp htend_base).mul_const c
  refine htend_rpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  have hNp_pos : 0 < N ^ P.p := rpow_pos_of_pos hN P.p
  have hNneg_pos : 0 < N ^ (-P.p) := rpow_pos_of_pos hN (-P.p)
  have hmul_one : N ^ P.p * N ^ (-P.p) = 1 := by
    rw [← rpow_add hN, add_neg_cancel, rpow_zero]
  have h1add : 1 + a * |N| ^ P.p = N ^ P.p * (N ^ (-P.p) + a) := by
    rw [abs_of_pos hN]
    linear_combination -hmul_one
  have hNp_inv : (N ^ P.p) ^ (-(1 / P.p)) = N⁻¹ := by
    rw [← rpow_mul (le_of_lt hN)]
    have hexp : P.p * (-(1 / P.p)) = -1 := by field_simp
    rw [hexp, rpow_neg_one]
  change (N ^ (-P.p) + a) ^ (-(1 / P.p)) * c = (1 + a * |N| ^ P.p) ^ (-(1 / P.p)) * (c * N)
  rw [h1add, mul_rpow (le_of_lt hNp_pos) (by linarith), hNp_inv]
  have hN_ne : N ≠ 0 := ne_of_gt hN
  field_simp

/-- Asymptotic torsional strain limit as `N → +∞`:
`lim_{N → +∞} u₃(N) = -(ι / β) (β² η² - ι²)⁻¹/²`. -/
theorem tendsto_unshearedTwistU3_atTop (P : RodMaterialConstants) :
    Tendsto (unshearedTwistU3 P) atTop
      (nhds (-(P.ι / P.β) * P.det23 ^ (-(1 / 2 : ℝ)))) := by
  have hΔ : 0 < P.det23 := P.det23_pos
  have hlim_eq :
      (P.β⁻¹ * P.det23 ^ (1 / 2 : ℝ)) * (-P.ι / P.det23) =
        -(P.ι / P.β) * P.det23 ^ (-(1 / 2 : ℝ)) := by
    have hpow : P.det23 ^ (1 / 2 : ℝ) * P.det23⁻¹ = P.det23 ^ (-(1 / 2 : ℝ)) := by
      rw [← rpow_neg_one P.det23, ← rpow_add hΔ]
      congr 1; norm_num
    calc
      (P.β⁻¹ * P.det23 ^ (1 / 2 : ℝ)) * (-P.ι / P.det23) =
          -(P.ι / P.β) * (P.det23 ^ (1 / 2 : ℝ) * P.det23⁻¹) := by ring
      _ = -(P.ι / P.β) * P.det23 ^ (-(1 / 2 : ℝ)) := by rw [hpow]
  rw [← hlim_eq]
  refine (tendsto_unsheared_scaled_atTop P (-P.ι / P.det23)).congr (fun N ↦ ?_)
  rw [unshearedTwistU3_def]
  ring

/-- Asymptotic torsional strain limit as `N → -∞`:
`lim_{N → -∞} u₃(N) = (ι / β) (β² η² - ι²)⁻¹/²`. -/
theorem tendsto_unshearedTwistU3_atBot (P : RodMaterialConstants) :
    Tendsto (unshearedTwistU3 P) atBot
      (nhds ((P.ι / P.β) * P.det23 ^ (-(1 / 2 : ℝ)))) := by
  have hlim :
      -(-(P.ι / P.β) * P.det23 ^ (-(1 / 2 : ℝ))) =
        (P.ι / P.β) * P.det23 ^ (-(1 / 2 : ℝ)) := by ring
  rw [← hlim]
  have hcomp := ((tendsto_unshearedTwistU3_atTop P).comp tendsto_neg_atBot_atTop).neg
  refine hcomp.congr fun N ↦ ?_
  dsimp
  rw [unshearedTwistU3_neg, neg_neg]

/-- Asymptotic extensional strain limit as `N → +∞`:
`lim_{N → +∞} (v₃(N) - 1) = β (β² η² - ι²)⁻¹/²`. -/
theorem tendsto_unshearedDilatationV3_sub_one_atTop (P : RodMaterialConstants) :
    Tendsto (fun N ↦ unshearedDilatationV3 P N - 1) atTop
      (nhds (P.β * P.det23 ^ (-(1 / 2 : ℝ)))) := by
  have hβ_ne : P.β ≠ 0 := ne_of_gt P.hβ
  have hΔ : 0 < P.det23 := P.det23_pos
  have hlim_eq :
      (P.β⁻¹ * P.det23 ^ (1 / 2 : ℝ)) * (P.β ^ 2 / P.det23) =
        P.β * P.det23 ^ (-(1 / 2 : ℝ)) := by
    have hpow : P.det23 ^ (1 / 2 : ℝ) * P.det23⁻¹ = P.det23 ^ (-(1 / 2 : ℝ)) := by
      rw [← rpow_neg_one P.det23, ← rpow_add hΔ]
      congr 1; norm_num
    calc
      (P.β⁻¹ * P.det23 ^ (1 / 2 : ℝ)) * (P.β ^ 2 / P.det23) =
          (P.β⁻¹ * P.β ^ 2) * (P.det23 ^ (1 / 2 : ℝ) * P.det23⁻¹) := by ring
      _ = P.β * P.det23 ^ (-(1 / 2 : ℝ)) := by
          rw [hpow]
          field_simp
  rw [← hlim_eq]
  refine (tendsto_unsheared_scaled_atTop P (P.β ^ 2 / P.det23)).congr (fun N ↦ ?_)
  rw [unshearedDilatationV3_def]
  ring

/-- Asymptotic compressive strain limit as `N → -∞`:
`lim_{N → -∞} (v₃(N) - 1) = -β (β² η² - ι²)⁻¹/²`. -/
theorem tendsto_unshearedDilatationV3_sub_one_atBot (P : RodMaterialConstants) :
    Tendsto (fun N ↦ unshearedDilatationV3 P N - 1) atBot
      (nhds (-(P.β * P.det23 ^ (-(1 / 2 : ℝ))))) := by
  have hcomp :=
    ((tendsto_unshearedDilatationV3_sub_one_atTop P).comp tendsto_neg_atBot_atTop).neg
  refine hcomp.congr fun N ↦ ?_
  dsimp
  rw [unshearedDilatationV3_sub_one_neg, neg_neg]

/-! ## Clamped-Base vs Zero-Resultant-Couple Boundary Conditions -/

/-- Any straight-center-line strain-limited equilibrium parallel to `g 2` with zero external body
loads, clamped base (`r(0) = o` and `frame(0) = g`), and end loads `m(L) = 0`, `n(L) = N • g 2`
necessarily has vanishing contact couple `m(s) = 0`, center line along `o + ℝ • g 2`, and zero
polar sine `sin(θ(s)) = 0` with `d₃(s) = g 2` across `[0, cfg.L]`, excluding any sheared branch
with `θ(s) ∈ (0, π)`. -/
theorem clamped_base_excludes_sheared_branch {P : RodMaterialConstants}
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0)
    (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    {g : Fin 3 → Vec3}
    (hstraight : ∀ s ∈ Set.Icc 0 cfg.L, ∃ c : ℝ, deriv cfg.r s = c • g 2)
    {o : Vec3} (hr0 : cfg.r 0 = o)
    (hd0 : ∀ k : Fin 3, cfg.frame 0 k = g k)
    (hmL : eq.m cfg.L = 0) {N : ℝ} (hnL : eq.n cfg.L = N • g 2) :
    (∀ s ∈ Set.Icc 0 cfg.L, eq.m s = 0) ∧
      (∀ s ∈ Set.Icc 0 cfg.L, cfg.r s = o + ⟪cfg.r s - o, g 2⟫ • g 2) ∧
      (∀ φ θ ψ : ℝ → ℝ, HasEulerParameterization cfg g φ θ ψ →
        Real.cos (ψ 0 + φ 0) = 1 ∧ Real.sin (ψ 0 + φ 0) = 0 ∧
          ∀ s ∈ Set.Icc 0 cfg.L,
            Real.sin (θ s) = 0 ∧ Real.cos (θ s) = 1 ∧
              cfg.d3 s = g 2 ∧ θ s ∉ Set.Ioo 0 Real.pi) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 cfg.L := ⟨le_rfl, le_of_lt cfg.hL⟩
  have hL_mem : cfg.L ∈ Set.Icc 0 cfg.L := ⟨le_of_lt cfg.hL, le_rfl⟩
  have hg : IsRightHandedOrthonormalFrame g := by
    have hfr0 := cfg.frame_isRightHandedOrthonormal h0_mem
    have hge : g = cfg.frame 0 := funext fun k ↦ (hd0 k).symm
    rwa [hge]
  have hm_zero : ∀ s ∈ Set.Icc 0 cfg.L, eq.m s = 0 := by
    have hdm : ∀ t ∈ Set.Icc 0 cfg.L, deriv eq.m t = 0 := by
      intro t ht
      rcases hstraight t ht with ⟨c, hc⟩
      have hnt := eq_n_of_end_thrust eq hf hnL ht
      have hang := eq.angular_momentum t ht
      rw [hl t ht, add_zero, hc, hnt, cross3_smul_left, cross3_smul_right, cross3_self,
        smul_zero, smul_zero, add_zero] at hang
      exact hang
    intro s hs
    rw [eq_const_of_deriv_eq_zero_on_Icc eq.differentiable_m hdm hs hL_mem, hmL]
  have hr_line : ∀ s ∈ Set.Icc 0 cfg.L, cfg.r s = o + ⟪cfg.r s - o, g 2⟫ • g 2 := by
    have horth : ∀ (i : Fin 3), i ≠ 2 → ∀ s ∈ Set.Icc 0 cfg.L, ⟪cfg.r s - o, g i⟫ = 0 := by
      intro i hi s hs
      let F : ℝ → ℝ := fun t ↦ ⟪cfg.r t - o, g i⟫
      have hF_at : ∀ t : ℝ, HasDerivAt F ⟪deriv cfg.r t, g i⟫ t := fun t ↦
        hasDerivAt_inner_const_right ((cfg.differentiable_r t).hasDerivAt.sub_const o) (g i)
      have hF_deriv : ∀ t ∈ Set.Icc 0 cfg.L, deriv F t = 0 := by
        intro t ht
        rcases hstraight t ht with ⟨c, hc⟩
        rw [(hF_at t).deriv, hc, real_inner_smul_left, hg.inner_eq_zero hi.symm, mul_zero]
      have hF_eq : F s = F 0 :=
        eq_const_of_deriv_eq_zero_on_Icc (fun t ↦ (hF_at t).differentiableAt) hF_deriv hs h0_mem
      simpa [F, hr0] using hF_eq
    intro s hs
    have hexp := hg.eq_sum_inner_smul (cfg.r s - o)
    rw [Fin.sum_univ_three, horth 0 (by decide) s hs, horth 1 (by decide) s hs,
      zero_smul, zero_smul, add_zero, zero_add] at hexp
    exact eq_add_of_sub_eq' hexp
  refine ⟨hm_zero, hr_line, ?_⟩
  intro φ θ ψ hparam
  have hd0_2 : eulerE g (φ 0) (θ 0) 2 = g 2 := by
    rw [← eulerFrame_two g (φ 0) (θ 0) (ψ 0), ← hparam.frame_eq h0_mem, hd0 2]
  have hcos_θ0 : Real.cos (θ 0) = 1 := by
    have hin := congr_arg (fun v : Vec3 ↦ ⟪v, g 2⟫) hd0_2
    simp only [eulerE_two, smul_add, inner_add_left, real_inner_smul_left, hg.inner_self 2,
      hg.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2),
      hg.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2)] at hin
    linarith
  have hsin_θ0 : Real.sin (θ 0) = 0 := by
    have hsq := Real.cos_sq_add_sin_sq (θ 0)
    rw [hcos_θ0] at hsq
    exact sq_eq_zero_iff.mp (by linarith)
  have hd0_0 :
      Real.cos (ψ 0 + φ 0) • g 0 + Real.sin (ψ 0 + φ 0) • g 1 = g 0 := by
    have h0_eq : eulerFrame g (φ 0) (θ 0) (ψ 0) 0 = g 0 := by
      rw [← hparam.frame_eq h0_mem, hd0 0]
    rw [eulerFrame_zero, eulerE_zero, eulerE_one, hcos_θ0, hsin_θ0] at h0_eq
    have htrig :
        Real.cos (ψ 0) • ((1 : ℝ) • (Real.cos (φ 0) • g 0 + Real.sin (φ 0) • g 1) -
            (0 : ℝ) • g 2) +
          Real.sin (ψ 0) • (-Real.sin (φ 0) • g 0 + Real.cos (φ 0) • g 1) =
        Real.cos (ψ 0 + φ 0) • g 0 + Real.sin (ψ 0 + φ 0) • g 1 := by
      ext i
      simp only [Real.cos_add, Real.sin_add, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    rwa [← htrig]
  have hcos_ψφ0 : Real.cos (ψ 0 + φ 0) = 1 := by
    have hin := congr_arg (fun v : Vec3 ↦ ⟪v, g 0⟫) hd0_0
    simp only [inner_add_left, real_inner_smul_left, hg.inner_self 0,
      hg.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0)] at hin
    linarith
  have hsin_ψφ0 : Real.sin (ψ 0 + φ 0) = 0 := by
    have hin := congr_arg (fun v : Vec3 ↦ ⟪v, g 1⟫) hd0_0
    simp only [inner_add_left, real_inner_smul_left, hg.inner_self 1,
      hg.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1)] at hin
    linarith
  refine ⟨hcos_ψφ0, hsin_ψφ0, fun s hs ↦ ?_⟩
  have hθs : θ s = θ 0 :=
    theta_eq_const_of_pure_force hconst hparam hf hl hnL hm_zero hs
  have hsin_s : Real.sin (θ s) = 0 := by rw [hθs, hsin_θ0]
  have hcos_s : Real.cos (θ s) = 1 := by rw [hθs, hcos_θ0]
  have hd3_s : cfg.d3 s = g 2 := by
    rw [← cfg.frame_two s, hparam.frame_eq hs, eulerFrame_two, eulerE_two, hsin_s, hcos_s,
      zero_smul, zero_add, one_smul]
  have hnot_Ioo : θ s ∉ Set.Ioo 0 Real.pi := by
    intro hmem
    exact absurd hsin_s (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2))
  exact ⟨hsin_s, hcos_s, hd3_s, hnot_Ioo⟩

/-- Uniqueness on `[0, cfg.L]` under clamped-base boundary conditions (`P.γ = 1`): any
straight-center-line strain-limited equilibrium parallel to `g 2` with zero external body loads,
clamped base (`r(0) = o`, `frame(0) = g`), and end loads `m(L) = 0`, `n(L) = N • g 2` coincides
pointwise on `[0, cfg.L]` with `unshearedThrustConfig` and `unshearedThrustEquilibrium` at
`r₀ = o, ψ₀ = 0`. -/
theorem clamped_base_uniqueness_unsheared {P : RodMaterialConstants} (hγ : P.γ = 1)
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0)
    (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hstraight : ∀ s ∈ Set.Icc 0 cfg.L, ∃ c : ℝ, deriv cfg.r s = c • g 2)
    {o : Vec3} (hr0 : cfg.r 0 = o)
    (hd0 : ∀ k : Fin 3, cfg.frame 0 k = g k)
    (hmL : eq.m cfg.L = 0) {N : ℝ} (hnL : eq.n cfg.L = N • g 2)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    cfg.r s = (unshearedThrustConfig P cfg.L cfg.hL g hparam.hg o 0 N).r s ∧
      cfg.frame s = (unshearedThrustConfig P cfg.L cfg.hL g hparam.hg o 0 N).frame s ∧
      eq.m s = (unshearedThrustEquilibrium P cfg.L cfg.hL g hparam.hg o 0 N).m s ∧
      eq.n s = (unshearedThrustEquilibrium P cfg.L cfg.hL g hparam.hg o 0 N).n s := by
  rcases clamped_base_excludes_sheared_branch hconst hf hl hstraight hr0 hd0 hmL hnL with
    ⟨hm_zero, _, hclamped_euler⟩
  rcases hclamped_euler φ θ ψ hparam with ⟨hcos0, hsin0, hθ_all⟩
  have hfc_all : ∀ t ∈ Set.Icc 0 cfg.L, eq.forceComp t = ![0, 0, N] := by
    intro t ht
    rcases hθ_all t ht with ⟨hsin_t, hcos_t, _, _⟩
    rw [forceComp_of_eq_smul_g2 eq hparam ht (eq_n_of_end_thrust eq hf hnL ht), hsin_t, hcos_t]
    funext k; fin_cases k <;> simp
  have hv_all : ∀ t ∈ Set.Icc 0 cfg.L, cfg.strainV t = ![0, 0, unshearedDilatationV3 P N] := by
    intro t ht
    rcases (isStrainLimitedEquilibrium_iff P cfg eq).mp hconst t ht with ⟨_, hv⟩
    rw [hv, (eq_m_eq_zero_iff_coupleComp_eq_zero eq ht).mp (hm_zero t ht), hfc_all t ht,
      strainFromStressV_zero_unsheared hγ N]
  have hu_all : ∀ t ∈ Set.Icc 0 cfg.L, cfg.strainU t = ![0, 0, unshearedTwistU3 P N] := by
    intro t ht
    rcases (isStrainLimitedEquilibrium_iff P cfg eq).mp hconst t ht with ⟨hu, _⟩
    rw [hu, (eq_m_eq_zero_iff_coupleComp_eq_zero eq ht).mp (hm_zero t ht), hfc_all t ht,
      strainFromStressU_zero_unsheared hγ N]
  have hdr_all : ∀ t ∈ Set.Icc 0 cfg.L, deriv cfg.r t = unshearedDilatationV3 P N • g 2 := by
    intro t ht
    rcases hθ_all t ht with ⟨_, _, hd3_t, _⟩
    rw [cfg.deriv_r_eq_sum_strainV ht, hv_all t ht, Fin.sum_univ_three, cfg.frame_two, hd3_t]
    change (0 : ℝ) • cfg.frame t 0 + (0 : ℝ) • cfg.frame t 1 + unshearedDilatationV3 P N • g 2 = _
    simp
  have hr_eq : cfg.r s = o + (unshearedDilatationV3 P N * s) • g 2 := by
    let R : ℝ → Vec3 := fun t ↦ cfg.r t - (o + (unshearedDilatationV3 P N * t) • g 2)
    have hR_at : ∀ t : ℝ,
        HasDerivAt R (deriv cfg.r t - unshearedDilatationV3 P N • g 2) t := fun t ↦
      (cfg.differentiable_r t).hasDerivAt.sub (hasDerivAt_unshearedThrust_r P g o N t)
    have hR_eq : R s = R 0 :=
      eq_const_of_deriv_eq_zero_on_Icc (fun t ↦ (hR_at t).differentiableAt)
        (fun t ht ↦ by rw [(hR_at t).deriv, hdr_all t ht, sub_self])
        hs ⟨le_rfl, le_of_lt cfg.hL⟩
    dsimp [R] at hR_eq
    rw [hr0, mul_zero, zero_smul, add_zero, sub_self] at hR_eq
    exact sub_eq_zero.mp hR_eq
  have hangle_sum : ψ s + φ s = unshearedTwistU3 P N * s + (ψ 0 + φ 0) := by
    let G : ℝ → ℝ := fun t ↦ (ψ t + φ t) - (unshearedTwistU3 P N * t + (ψ 0 + φ 0))
    have hG_at : ∀ t : ℝ,
        HasDerivAt G ((deriv ψ t + deriv φ t) - unshearedTwistU3 P N) t := fun t ↦ by
      have hlin : HasDerivAt (fun τ ↦ unshearedTwistU3 P N * τ + (ψ 0 + φ 0))
          (unshearedTwistU3 P N) t := by
        simpa using ((hasDerivAt_id t).const_mul (unshearedTwistU3 P N)).add_const (ψ 0 + φ 0)
      exact ((hparam.differentiable_ψ t).hasDerivAt.add
        (hparam.differentiable_φ t).hasDerivAt).sub hlin
    have hG_eq : G s = G 0 :=
      eq_const_of_deriv_eq_zero_on_Icc (fun t ↦ (hG_at t).differentiableAt)
        (fun t ht ↦ by
          rcases hθ_all t ht with ⟨_, hcos_t, _, _⟩
          have hψt := deriv_psi_add_cos_theta_mul_deriv_phi_eq hparam ht
          have hu2_t : cfg.strainU t 2 = unshearedTwistU3 P N := congr_fun (hu_all t ht) 2
          rw [hcos_t, one_mul, hu2_t] at hψt
          rw [(hG_at t).deriv, hψt, sub_self])
        hs ⟨le_rfl, le_of_lt cfg.hL⟩
    dsimp [G] at hG_eq
    linarith
  have hcos_s : Real.cos (ψ s + φ s) = Real.cos (unshearedTwistU3 P N * s) := by
    rw [hangle_sum, Real.cos_add, hcos0, hsin0]; ring
  have hsin_s : Real.sin (ψ s + φ s) = Real.sin (unshearedTwistU3 P N * s) := by
    rw [hangle_sum, Real.sin_add, hcos0, hsin0]; ring
  rcases hθ_all s hs with ⟨hsin_θs, hcos_θs, hd3_s, _⟩
  have hfr_eq : cfg.frame s = eulerFrame g 0 0 (unshearedTwistU3 P N * s + 0) := by
    rw [add_zero]
    funext k; fin_cases k
    · rw [Fin.zero_eta, hparam.frame_eq hs, eulerFrame_zero, eulerE_zero, eulerE_one,
        hsin_θs, hcos_θs, eulerFrame_zero_theta_zero, add_zero]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        ← hcos_s, ← hsin_s, Real.cos_add, Real.sin_add]
      ring
    · rw [Fin.mk_one, hparam.frame_eq hs, eulerFrame_one, eulerE_zero, eulerE_one,
        hsin_θs, hcos_θs, eulerFrame_one_theta_zero, add_zero]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        ← hcos_s, ← hsin_s, Real.cos_add, Real.sin_add]
      ring
    · change cfg.frame s 2 = eulerFrame g 0 0 (unshearedTwistU3 P N * s) 2
      rw [cfg.frame_two, hd3_s, eulerFrame_two_theta_zero]
  rw [unshearedThrustConfig_r, unshearedThrustConfig_frame, unshearedThrustEquilibrium_m,
    unshearedThrustEquilibrium_n]
  exact ⟨hr_eq, hfr_eq, hm_zero s hs, eq_n_of_end_thrust eq hf hnL hs⟩

/-- At `r₀ = o` and `ψ₀ = 0`, the unsheared pure-force state `(unshearedThrustConfig,
unshearedThrustEquilibrium)` satisfies both the clamped-base boundary conditions and the
zero-resultant-couple boundary conditions about `o`. -/
theorem unshearedThrust_satisfies_clamped_and_zero_resultant_couple_bvp
    {P : RodMaterialConstants} (hγ : P.γ = 1) (L : ℝ) (hL : 0 < L)
    {g : Fin 3 → Vec3} (hg : IsRightHandedOrthonormalFrame g) (o : Vec3) (N : ℝ) :
    let cfg := unshearedThrustConfig P L hL g hg o 0 N
    let eq := unshearedThrustEquilibrium P L hL g hg o 0 N
    IsStrainLimitedEquilibrium P cfg eq ∧
      (cfg.r 0 = o ∧ (∀ k : Fin 3, cfg.frame 0 k = g k) ∧
        eq.m cfg.L = 0 ∧ eq.n cfg.L = N • g 2) ∧
      (cfg.r 0 = o ∧
        eq.m cfg.L + cross3 (cfg.r cfg.L - o) (eq.n cfg.L) - eq.m 0 = 0 ∧
        eq.n cfg.L = N • g 2) := by
  intro cfg eq
  have hr0 : cfg.r 0 = o := by simp [cfg]
  have hd0 : ∀ k : Fin 3, cfg.frame 0 k = g k := by
    intro k
    rw [unshearedThrustConfig_frame, mul_zero, add_zero]
    fin_cases k
    · rw [Fin.zero_eta, eulerFrame_zero_theta_zero]; simp
    · rw [Fin.mk_one, eulerFrame_one_theta_zero]; simp
    · exact eulerFrame_two_theta_zero g 0 0
  have hres : eq.m cfg.L + cross3 (cfg.r cfg.L - o) (eq.n cfg.L) - eq.m 0 = 0 := by
    have hrc := eq.resultant_couple_eq_zero (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) o
      ⟨le_rfl, le_of_lt cfg.hL⟩ ⟨le_of_lt cfg.hL, le_rfl⟩
    rw [hr0, sub_self, cross3_zero_left, add_zero] at hrc
    exact hrc
  exact ⟨unshearedThrustEquilibrium_isStrainLimitedEquilibrium hγ L hL g hg o 0 N,
    ⟨hr0, hd0, rfl, rfl⟩, ⟨hr0, hres, rfl⟩⟩

end Papers.arxiv_2205_10875
