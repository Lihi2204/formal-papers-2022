module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Rajagopal, Casey Rodriguez, "On an
   elastic strain-limiting special Cosserat rod model", arXiv:2205.10875 (v1),
   https://arxiv.org/abs/2205.10875. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10875.EulerAngles
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Isolated Contact Couple Reduced System and Pure Twisting Equilibria

This module formalizes the isolated-couple reduction (`N = 0`), pure twisting couple equilibria
(Proposition 4.5), Poynting elongation, and large-couple asymptotic limits of Section 4.3 ("Rod
subject to isolated contact couples") of K. R. Rajagopal and Casey Rodriguez, *"On an elastic
strain-limiting special Cosserat rod model"* (`arXiv:2205.10875v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_10875.eulerCoupleM_one_eq_zero_iff_deriv_theta_eq_zero`,
  `Papers.arxiv_2205_10875.isolated_couple_reduced_ode_system`, and
  `Papers.arxiv_2205_10875.exists_sin_theta_mul_deriv_phi_eq_zero_iff`: reduction of the
  Euler-angle equilibrium system under isolated contact couples (`N = 0`), constancy of
  `(θ, M₁, M₃)` when `M₂ = 0`, and equivalence between `∃ s, sin θ(s) φ'(s) = 0` and `M₁ = 0`.
- `Papers.arxiv_2205_10875.pureCoupleTwistU3`,
  `Papers.arxiv_2205_10875.pureCoupleDilatationV3`,
  `Papers.arxiv_2205_10875.pure_twisting_couple_equilibrium_characterization`,
  `Papers.arxiv_2205_10875.pureTwistCoupleConfig`,
  `Papers.arxiv_2205_10875.pureTwistCoupleEquilibrium`,
  `Papers.arxiv_2205_10875.pure_twisting_couple_length_sub_one`, and
  `Papers.arxiv_2205_10875.pureTwistCoupleConfig_poynting_elongation`: pure twisting couple
  characterization, explicit equilibrium construction, rod length change, chiral Poynting
  elongation (`-ι M₃ > 0`), and large-couple asymptotic limits as `M₃ → ±∞`.

## Source correspondence

- Section 4.3 (`Strain_Limited_SCRod.tex`, lines 1218–1271): `M₂ = 0 ↔ θ' = 0` (line 1221),
  reduced system  (lines 1230–1234), Proposition 4.5 and
  (lines 1238–1258), rod length, Poynting effect, and `M₃ → ±∞` limits (lines 1260–1268), and
  vanishing criterion (line 1270).

## Formalization Notes

None for the pure-twist and reduced-system results in this module; see
`HelicalEquilibria.lean` and `ViscoelasticAndDNA.lean` for Section 4.3 Proposition 4.6 and
Section 5.1 typographical notes.
-/

public section

namespace Papers.arxiv_2205_10875

open Matrix Real InnerProductSpace
open scoped RealInnerProductSpace


private theorem eq_const_of_deriv_eq_zero_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {f : ℝ → E} (hf : Differentiable ℝ f)
    (hd : ∀ s ∈ Set.Icc 0 L, deriv f s = 0) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 L) (hb : b ∈ Set.Icc 0 L) : f a = f b := by
  have hle := (convex_Icc 0 L).norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun s _ ↦ hf s) (fun s hs ↦ by rw [hd s hs, norm_zero]) hb ha
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private theorem eq_linear_of_deriv_eq_const_Icc {L c : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hf : Differentiable ℝ f)
    (hd : ∀ s ∈ Set.Icc 0 L, deriv f s = c) {s : ℝ} (hs : s ∈ Set.Icc 0 L) :
    f s = c * s + f 0 := by
  let g : ℝ → ℝ := fun t ↦ f t - c * t
  have hg_deriv : ∀ t ∈ Set.Icc 0 L, deriv g t = 0 := fun t ht ↦ by
    have hsub := ((hf t).hasDerivAt.sub ((hasDerivAt_id t).const_mul c)).deriv
    change deriv g t = _ at hsub; rw [hsub, hd t ht, mul_one, sub_self]
  have heq := eq_const_of_deriv_eq_zero_Icc (hf.sub ((differentiable_id).const_mul c))
    hg_deriv hs ⟨le_rfl, le_of_lt hL⟩
  dsimp [g] at heq; linarith

private theorem deriv_eq_zero_of_eq_zero_Icc {L s : ℝ} (hL : 0 < L) (hs : s ∈ Set.Icc 0 L)
    {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f s) (hzero : ∀ t ∈ Set.Icc 0 L, f t = 0) :
    deriv f s = 0 := by
  have huniq := uniqueDiffOn_Icc hL s hs
  rw [← hf.hasDerivAt.hasDerivWithinAt.derivWithin huniq,
    derivWithin_congr (fun t ht ↦ hzero t ht) (hzero s hs),
    (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt.derivWithin huniq]

private theorem norm_sq_span_zero_one {g : Fin 3 → Vec3} (hg : IsRightHandedOrthonormalFrame g)
    (x y : ℝ) : ‖x • g 0 + y • g 1‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    hg.inner_self 0, hg.inner_self 1, hg.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1),
    hg.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0)]
  ring

private theorem tendsto_compliance_mul_atTop (P : RodMaterialConstants) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ ↦ (1 + c * |x| ^ P.p) ^ (-(1 / P.p)) * x)
      Filter.atTop (nhds (c ^ (-(1 / P.p)))) := by
  have hp_ne : P.p ≠ 0 := ne_of_gt P.hp
  have hlim_inner : Filter.Tendsto (fun x : ℝ ↦ x ^ (-P.p) + c) Filter.atTop (nhds c) := by
    simpa only [zero_add] using (tendsto_rpow_neg_atTop P.hp).add_const c
  refine (((continuousAt_id.rpow_const (Or.inl (ne_of_gt hc))).tendsto).comp hlim_inner).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hprod : x ^ P.p * x ^ (-P.p) = 1 := by rw [← rpow_add hx, add_neg_cancel, rpow_zero]
  have hfac : 1 + c * |x| ^ P.p = x ^ P.p * (x ^ (-P.p) + c) := by
    rw [abs_of_pos hx]; linear_combination -hprod
  have hxinv : (x ^ P.p) ^ (-(1 / P.p)) = x⁻¹ := by
    rw [← rpow_mul (le_of_lt hx), show P.p * (-(1 / P.p)) = -1 by field_simp, rpow_neg_one]
  rw [hfac, mul_rpow (le_of_lt (rpow_pos_of_pos hx P.p))
    (le_of_lt (add_pos (rpow_pos_of_pos hx (-P.p)) hc)), hxinv]
  calc
    (x ^ (-P.p) + c) ^ (-(1 / P.p)) = (x ^ (-P.p) + c) ^ (-(1 / P.p)) * (x⁻¹ * x) := by
      rw [inv_mul_cancel₀ hx_ne, mul_one]
    _ = x⁻¹ * (x ^ (-P.p) + c) ^ (-(1 / P.p)) * x := by ring

/-! ## Isolated Contact Couple Reduced Equilibrium System -/

/-- Under zero external body force on `[0, cfg.L]` and zero end force `eq.n cfg.L = 0`, the
contact force vanishes identically throughout `[0, cfg.L]`. -/
theorem eq_n_zero_of_isolated_couple {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hnL : eq.n cfg.L = 0)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) : eq.n s = 0 := by
  simpa using eq_n_of_end_thrust eq hf (g := stdBasis3) (N := 0) (by rw [hnL, zero_smul]) hs

/-- Under zero external body force and zero end force, all director-frame force components vanish
on `[0, cfg.L]`. -/
theorem forceComp_zero_of_isolated_couple {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hnL : eq.n cfg.L = 0)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) : eq.forceComp s = 0 := by
  funext k; rw [eq.forceComp_apply, eq_n_zero_of_isolated_couple eq hf hnL hs, inner_zero_left]
  rfl

/-- Under zero external body force and zero end force, all Euler-basis force components vanish
on `[0, cfg.L]`. -/
theorem eulerForceN_zero_of_isolated_couple {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hnL : eq.n cfg.L = 0)
    (g : Fin 3 → Vec3) (φ θ : ℝ → ℝ) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    eulerForceN eq g φ θ s = 0 := by
  funext k; rw [eulerForceN_apply, eq_n_zero_of_isolated_couple eq hf hnL hs, inner_zero_left]
  rfl

/-- For any Euler-parameterized strain-limited equilibrium, the second Euler couple component
`M₂(s)` vanishes if and only if the polar angle has zero derivative `θ'(s) = 0`. -/
theorem eulerCoupleM_one_eq_zero_iff_deriv_theta_eq_zero {P : RodMaterialConstants}
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    eulerCoupleM eq g φ θ s 1 = 0 ↔ deriv θ s = 0 := by
  rw [deriv_theta_eq hconst hparam hs]
  have hu_ne := ne_of_gt (bendingComplianceU_pos P (eq.coupleComp s) (eq.forceComp s))
  exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left hu_ne⟩

/-- When `M₂ = 0` across `[0, cfg.L]`, the polar angle `θ` is constant on `[0, cfg.L]`. -/
theorem theta_eq_const_of_eulerCoupleM_one_eq_zero {P : RodMaterialConstants}
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hM2 : ∀ s ∈ Set.Icc 0 cfg.L, eulerCoupleM eq g φ θ s 1 = 0)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 cfg.L) (hb : b ∈ Set.Icc 0 cfg.L) : θ a = θ b := by
  exact eq_const_of_deriv_eq_zero_Icc hparam.differentiable_θ
    (fun s hs ↦
      (eulerCoupleM_one_eq_zero_iff_deriv_theta_eq_zero hconst hparam hs).mp (hM2 s hs)) ha hb

/-- Under zero body loads, zero end force, and `M₂ = 0` on `[0, cfg.L]`, the first Euler couple
component `M₁` is constant across `[0, cfg.L]`. -/
theorem eulerCoupleM_zero_eq_const_of_isolated_couple {P : RodMaterialConstants}
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    (hnL : eq.n cfg.L = 0) (hM2 : ∀ s ∈ Set.Icc 0 cfg.L, eulerCoupleM eq g φ θ s 1 = 0)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 cfg.L) (hb : b ∈ Set.Icc 0 cfg.L) :
    eulerCoupleM eq g φ θ a 0 = eulerCoupleM eq g φ θ b 0 := by
  refine eq_const_of_deriv_eq_zero_Icc
    (differentiable_eulerCoupleM eq g hparam.differentiable_φ hparam.differentiable_θ 0)
    (fun s hs ↦ ?_) ha hb
  have hn : eq.n s = (0 : ℝ) • g 2 := by rw [eq_n_zero_of_isolated_couple eq hf hnL hs, zero_smul]
  have hd0 := eulerCoupleM_zero_deriv_eq hconst hparam hl hs hn
  have hdθ := (eulerCoupleM_one_eq_zero_iff_deriv_theta_eq_zero hconst hparam hs).mp (hM2 s hs)
  rw [hM2 s hs, hdθ] at hd0; linarith

/-- Under zero body loads and zero end force, the twisting couple `M₃` is constant across
`[0, cfg.L]`. -/
theorem eulerCoupleM_two_eq_const_of_isolated_couple {P : RodMaterialConstants}
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    (hnL : eq.n cfg.L = 0) {a b : ℝ} (ha : a ∈ Set.Icc 0 cfg.L) (hb : b ∈ Set.Icc 0 cfg.L) :
    eulerCoupleM eq g φ θ a 2 = eulerCoupleM eq g φ θ b 2 := by
  exact eulerCoupleM_two_eq_const hconst hparam hf hl (N := 0) (by rw [hnL, zero_smul]) ha hb

/-- Reduced equilibrium equations and constancy of `(θ, M₁, M₃)` for an isolated-couple state
satisfying `M₂ = 0` on `[0, cfg.L]`. -/
theorem isolated_couple_reduced_ode_system {P : RodMaterialConstants}
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    (hnL : eq.n cfg.L = 0) (hM2 : ∀ s ∈ Set.Icc 0 cfg.L, eulerCoupleM eq g φ θ s 1 = 0)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    θ s = θ 0 ∧
      eulerCoupleM eq g φ θ s 0 = eulerCoupleM eq g φ θ 0 0 ∧
      eulerCoupleM eq g φ θ s 2 = eulerCoupleM eq g φ θ 0 2 ∧
      Real.sin (θ s) * deriv φ s =
        -bendingComplianceU P (eq.coupleComp s) 0 * eulerCoupleM eq g φ θ s 0 ∧
      deriv ψ s + Real.cos (θ s) * deriv φ s = cfg.strainU s 2 ∧
      (eulerCoupleM eq g φ θ s 0 * Real.cos (θ s) +
        eulerCoupleM eq g φ θ s 2 * Real.sin (θ s)) * deriv φ s = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 cfg.L := ⟨le_rfl, le_of_lt cfg.hL⟩
  have hfc0 : eq.forceComp s = 0 := forceComp_zero_of_isolated_couple eq hf hnL hs
  have hn : eq.n s = (0 : ℝ) • g 2 := by rw [eq_n_zero_of_isolated_couple eq hf hnL hs, zero_smul]
  have hdM2 : deriv (fun t ↦ eulerCoupleM eq g φ θ t 1) s = 0 :=
    deriv_eq_zero_of_eq_zero_Icc cfg.hL hs
      (differentiable_eulerCoupleM eq g hparam.differentiable_φ hparam.differentiable_θ 1 s) hM2
  have hode2 := eulerCoupleM_one_deriv_eq hconst hparam hl hs hn
  rw [hdM2, zero_add] at hode2
  refine ⟨theta_eq_const_of_eulerCoupleM_one_eq_zero hconst hparam hM2 hs h0,
    eulerCoupleM_zero_eq_const_of_isolated_couple hconst hparam hf hl hnL hM2 hs h0,
    eulerCoupleM_two_eq_const_of_isolated_couple hconst hparam hf hl hnL hs h0,
    by rw [← hfc0]; exact sin_theta_mul_deriv_phi_eq hconst hparam hs,
    deriv_psi_add_cos_theta_mul_deriv_phi_eq hparam hs, by linarith⟩

/-- Under isolated contact couples with `M₂ = 0`, there exists `s ∈ [0, cfg.L]` where
`sin θ(s) * φ'(s) = 0` if and only if the constant couple component `M₁(0)` vanishes. -/
theorem exists_sin_theta_mul_deriv_phi_eq_zero_iff {P : RodMaterialConstants}
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    (hnL : eq.n cfg.L = 0) (hM2 : ∀ s ∈ Set.Icc 0 cfg.L, eulerCoupleM eq g φ θ s 1 = 0) :
    (∃ s ∈ Set.Icc 0 cfg.L, Real.sin (θ s) * deriv φ s = 0) ↔
      eulerCoupleM eq g φ θ 0 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 cfg.L := ⟨le_rfl, le_of_lt cfg.hL⟩
  constructor
  · rintro ⟨s, hs, hsin⟩
    rw [sin_theta_mul_deriv_phi_eq hconst hparam hs] at hsin
    rw [← eulerCoupleM_zero_eq_const_of_isolated_couple hconst hparam hf hl hnL hM2 hs h0]
    exact (mul_eq_zero.mp hsin).resolve_left
      (neg_ne_zero.mpr (ne_of_gt (bendingComplianceU_pos P _ _)))
  · intro hM0
    exact ⟨0, h0, by rw [sin_theta_mul_deriv_phi_eq hconst hparam h0, hM0, mul_zero]⟩

/-- Vanishing of `M₁(s)` and `M₂(s)` implies vanishing of the bending couple components `m₁(s)`
and `m₂(s)` in the director frame. -/
theorem coupleComp_zero_one_eq_zero_of_eulerCoupleM_zero_one_eq_zero {cfg : RodConfiguration}
    (eq : RodEquilibrium cfg) {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ}
    (hparam : HasEulerParameterization cfg g φ θ ψ) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L)
    (hM1 : eulerCoupleM eq g φ θ s 0 = 0) (hM2 : eulerCoupleM eq g φ θ s 1 = 0) :
    eq.coupleComp s 0 = 0 ∧ eq.coupleComp s 1 = 0 :=
  ⟨by rw [coupleComp_zero_eq_eulerCoupleM eq hparam hs, hM1, hM2]; ring,
    by rw [coupleComp_one_eq_eulerCoupleM eq hparam hs, hM1, hM2]; ring⟩

/-! ## Pure Twisting Couple Equilibria, Rod Length, and the Poynting Effect -/

/-- Constant torsional strain `u₃` produced by an isolated twisting couple `M₃` under `γ = 1`. -/
noncomputable def pureCoupleTwistU3 (P : RodMaterialConstants) (M₃ : ℝ) : ℝ :=
  (1 + (P.η ^ P.p / P.det23 ^ (P.p / 2)) * |M₃| ^ P.p) ^ (-(1 / P.p)) * (P.η ^ 2 * M₃ / P.det23)

/-- Definitional formula for `pureCoupleTwistU3`. -/
theorem pureCoupleTwistU3_def (P : RodMaterialConstants) (M₃ : ℝ) :
    pureCoupleTwistU3 P M₃ =
      (1 + (P.η ^ P.p / P.det23 ^ (P.p / 2)) * |M₃| ^ P.p) ^ (-(1 / P.p)) *
        (P.η ^ 2 * M₃ / P.det23) := by rfl

/-- Constant dilatation strain `v₃` produced by an isolated twisting couple `M₃` under `γ = 1`. -/
noncomputable def pureCoupleDilatationV3 (P : RodMaterialConstants) (M₃ : ℝ) : ℝ :=
  1 + (1 + (P.η ^ P.p / P.det23 ^ (P.p / 2)) * |M₃| ^ P.p) ^ (-(1 / P.p)) * (-P.ι * M₃ / P.det23)

/-- Definitional formula for `pureCoupleDilatationV3`. -/
theorem pureCoupleDilatationV3_def (P : RodMaterialConstants) (M₃ : ℝ) :
    pureCoupleDilatationV3 P M₃ =
      1 + (1 + (P.η ^ P.p / P.det23 ^ (P.p / 2)) * |M₃| ^ P.p) ^ (-(1 / P.p)) *
        (-P.ι * M₃ / P.det23) := by rfl

private theorem complianceFactor_pureTwist_eq (P : RodMaterialConstants) (hγ1 : P.γ = 1)
    (M₃ : ℝ) :
    complianceFactor P ![0, 0, M₃] 0 =
      (1 + (P.η ^ P.p / P.det23 ^ (P.p / 2)) * |M₃| ^ P.p) ^ (-(1 / P.p)) := by
  have hq : stressQuadForm P ![0, 0, M₃] 0 = (P.η ^ 2 / P.det23) * |M₃| ^ 2 := by
    rw [stressQuadForm_def, sq_abs]; simp
  have hqp : (stressQuadForm P ![0, 0, M₃] 0) ^ (P.p / 2) =
      (P.η ^ P.p / P.det23 ^ (P.p / 2)) * |M₃| ^ P.p := by
    rw [hq, mul_rpow (div_nonneg (sq_nonneg P.η) (le_of_lt P.det23_pos)) (sq_nonneg |M₃|),
      div_rpow (sq_nonneg P.η) (le_of_lt P.det23_pos), ← rpow_natCast P.η 2,
      ← rpow_mul (le_of_lt P.hη), ← rpow_natCast |M₃| 2, ← rpow_mul (abs_nonneg M₃),
      show (2 : ℕ) * (P.p / 2) = P.p by push_cast; ring]
  rw [complianceFactor_def, hγ1, one_rpow, hqp]

private theorem strainFromStress_pureTwist_eq (P : RodMaterialConstants) (hγ1 : P.γ = 1)
    (M₃ : ℝ) :
    strainFromStressU P ![0, 0, M₃] 0 = ![0, 0, pureCoupleTwistU3 P M₃] ∧
      strainFromStressV P ![0, 0, M₃] 0 = ![0, 0, pureCoupleDilatationV3 P M₃] := by
  have hc := complianceFactor_pureTwist_eq P hγ1 M₃
  exact ⟨by funext k; fin_cases k <;> simp [hc, pureCoupleTwistU3_def, div_eq_mul_inv]; ring,
    by funext k; fin_cases k <;> simp [hc, pureCoupleDilatationV3_def, div_eq_mul_inv]; ring⟩

/-- Characterization of strain-limited equilibrium states under pure twisting contact couple
(`N = 0`, `M₁ = 0`, `M₂ = 0`, `θ(0) ∈ [0, π / 2]`, `φ(0) = 0`, `γ = 1`): the strains `(u, v)` and
director `d₃` are constant, `r'(s) = v₃ • d₃(s)`, and `(d₁, d₂)` rotate uniformly at rate `u₃`. -/
theorem pure_twisting_couple_equilibrium_characterization {P : RodMaterialConstants}
    (hγ1 : P.γ = 1) {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    (hnL : eq.n cfg.L = 0)
    (hM2 : ∀ s ∈ Set.Icc 0 cfg.L, eulerCoupleM eq g φ θ s 1 = 0)
    (hM1 : ∀ s ∈ Set.Icc 0 cfg.L, eulerCoupleM eq g φ θ s 0 = 0)
    (hθ0 : θ 0 ∈ Set.Icc 0 (Real.pi / 2)) (hφ0 : φ 0 = 0) :
    let M₃ := eulerCoupleM eq g φ θ 0 2
    let u₃ := pureCoupleTwistU3 P M₃
    ∀ s ∈ Set.Icc 0 cfg.L,
      cfg.strainU s = ![0, 0, u₃] ∧
        cfg.strainV s = ![0, 0, pureCoupleDilatationV3 P M₃] ∧
        cfg.d3 s = Real.sin (θ 0) • g 0 + Real.cos (θ 0) • g 2 ∧
        deriv cfg.r s = pureCoupleDilatationV3 P M₃ • cfg.d3 s ∧
        cfg.d1 s =
          (Real.cos (θ 0) * Real.cos (u₃ * s + ψ 0)) • g 0 +
            Real.sin (u₃ * s + ψ 0) • g 1 -
            (Real.sin (θ 0) * Real.cos (u₃ * s + ψ 0)) • g 2 ∧
        cfg.d2 s =
          -(Real.cos (θ 0) * Real.sin (u₃ * s + ψ 0)) • g 0 +
            Real.cos (u₃ * s + ψ 0) • g 1 +
            (Real.sin (θ 0) * Real.sin (u₃ * s + ψ 0)) • g 2 := by
  dsimp only
  set M₃ := eulerCoupleM eq g φ θ 0 2
  set u₃ := pureCoupleTwistU3 P M₃
  have h0 : (0 : ℝ) ∈ Set.Icc 0 cfg.L := ⟨le_rfl, le_of_lt cfg.hL⟩
  have hθ_eq : ∀ t ∈ Set.Icc 0 cfg.L, θ t = θ 0 :=
    fun t ht ↦ theta_eq_const_of_eulerCoupleM_one_eq_zero hconst hparam hM2 ht h0
  have hstrains : ∀ t ∈ Set.Icc 0 cfg.L,
      cfg.strainU t = ![0, 0, u₃] ∧ cfg.strainV t = ![0, 0, pureCoupleDilatationV3 P M₃] := by
    intro t ht
    have hcc01 := coupleComp_zero_one_eq_zero_of_eulerCoupleM_zero_one_eq_zero eq hparam ht
      (hM1 t ht) (hM2 t ht)
    have hcc2 : eq.coupleComp t 2 = M₃ := by
      rw [coupleComp_two_eq_eulerCoupleM eq hparam ht]
      exact eulerCoupleM_two_eq_const_of_isolated_couple hconst hparam hf hl hnL ht h0
    have hcc : eq.coupleComp t = ![0, 0, M₃] := by
      funext k; fin_cases k <;> [exact hcc01.1; exact hcc01.2; exact hcc2]
    rcases (isStrainLimitedEquilibrium_iff P cfg eq).mp hconst t ht with ⟨hu, hv⟩
    rw [hu, hv, hcc, forceComp_zero_of_isolated_couple eq hf hnL ht]
    exact strainFromStress_pureTwist_eq P hγ1 M₃
  intro s hs
  rcases hstrains s hs with ⟨hus, hvs⟩
  have hdr : deriv cfg.r s = pureCoupleDilatationV3 P M₃ • cfg.d3 s := by
    rw [cfg.deriv_r_eq_sum_strainV hs, Fin.sum_univ_three, hvs]; simp [cfg.frame_two]
  have hf0 : cfg.d1 s = eulerFrame g (φ s) (θ 0) (ψ s) 0 := by
    rw [← cfg.frame_zero, hparam.frame_eq hs, hθ_eq s hs]
  have hf1 : cfg.d2 s = eulerFrame g (φ s) (θ 0) (ψ s) 1 := by
    rw [← cfg.frame_one, hparam.frame_eq hs, hθ_eq s hs]
  have hf2 : cfg.d3 s = eulerFrame g (φ s) (θ 0) (ψ s) 2 := by
    rw [← cfg.frame_two, hparam.frame_eq hs, hθ_eq s hs]
  rcases eq_or_lt_of_le hθ0.1 with hθ_zero | hθ_pos
  · have hθz : θ 0 = 0 := hθ_zero.symm
    have hsum_deriv : ∀ t ∈ Set.Icc 0 cfg.L, deriv (ψ + φ) t = u₃ := fun t ht ↦ by
      have hd := deriv_psi_add_cos_theta_mul_deriv_phi_eq hparam ht
      rw [hθ_eq t ht, hθz, Real.cos_zero, one_mul, (hstrains t ht).1] at hd
      exact (((hparam.differentiable_ψ t).hasDerivAt.add
        (hparam.differentiable_φ t).hasDerivAt).deriv).trans (by simpa using hd)
    have hsum_eq : ψ s + φ s = u₃ * s + ψ 0 := by
      simpa [hφ0] using eq_linear_of_deriv_eq_const_Icc cfg.hL
        (hparam.differentiable_ψ.add hparam.differentiable_φ) hsum_deriv hs
    refine ⟨hus, hvs, ?_, hdr, ?_, ?_⟩
    · rw [hf2, hθz, eulerFrame_two_theta_zero, Real.sin_zero, Real.cos_zero]; simp
    · rw [hf0, hθz, eulerFrame_zero_theta_zero, hsum_eq, Real.cos_zero, Real.sin_zero]; simp
    · rw [hf1, hθz, eulerFrame_one_theta_zero, hsum_eq, Real.cos_zero, Real.sin_zero]; simp
  · have hsin_pos : 0 < Real.sin (θ 0) :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (lt_of_le_of_lt hθ0.2 (half_lt_self Real.pi_pos))
    have hφ_deriv : ∀ t ∈ Set.Icc 0 cfg.L, deriv φ t = 0 := fun t ht ↦ by
      have hode := sin_theta_mul_deriv_phi_eq hconst hparam ht
      rw [hθ_eq t ht, hM1 t ht, mul_zero] at hode
      exact (mul_eq_zero.mp hode).resolve_left (ne_of_gt hsin_pos)
    have hφ_eq : φ s = 0 := by
      rw [eq_const_of_deriv_eq_zero_Icc hparam.differentiable_φ hφ_deriv hs h0, hφ0]
    have hψ_deriv : ∀ t ∈ Set.Icc 0 cfg.L, deriv ψ t = u₃ := fun t ht ↦ by
      have hd := deriv_psi_add_cos_theta_mul_deriv_phi_eq hparam ht
      rw [hφ_deriv t ht, mul_zero, add_zero, (hstrains t ht).1] at hd; exact hd
    have hψ_eq : ψ s = u₃ * s + ψ 0 :=
      eq_linear_of_deriv_eq_const_Icc cfg.hL hparam.differentiable_ψ hψ_deriv hs
    refine ⟨hus, hvs, by rw [hf2, hφ_eq, eulerFrame_two_phi_zero], hdr, ?_, ?_⟩
    · rw [hf0, hφ_eq, hψ_eq, eulerFrame_zero_phi_zero]
      ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · rw [hf1, hφ_eq, hψ_eq, eulerFrame_one_phi_zero]
      ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Explicit Cosserat rod configuration for a pure twisting couple state of length `L > 0`,
ambient frame `g`, initial position `r₀`, polar angle `θ₀`, initial twist angle `ψ₀`, and
twisting couple `M₃`. -/
noncomputable def pureTwistCoupleConfig (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (θ₀ ψ₀ M₃ : ℝ) :
    RodConfiguration :=
  eulerRodConfiguration L hL g hg
    (fun s ↦ r₀ + (pureCoupleDilatationV3 P M₃ * s) • (Real.sin θ₀ • g 0 + Real.cos θ₀ • g 2))
    (fun _ ↦ 0) (fun _ ↦ θ₀) (fun s ↦ pureCoupleTwistU3 P M₃ * s + ψ₀)
    (fun s ↦ ((hasDerivAt_const s r₀).add
      (((hasDerivAt_id s).const_mul (pureCoupleDilatationV3 P M₃)).smul_const
        _)).differentiableAt)
    (differentiable_const 0) (differentiable_const θ₀)
    (((differentiable_id).const_mul (pureCoupleTwistU3 P M₃)).add_const ψ₀)

/-- Explicit static equilibrium state associated with `pureTwistCoupleConfig` under constant
contact couple `m(s) = M₃ (sin θ₀ g₁ + cos θ₀ g₃)` and zero contact force and body loads. -/
noncomputable def pureTwistCoupleEquilibrium (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (θ₀ ψ₀ M₃ : ℝ) :
    RodEquilibrium (pureTwistCoupleConfig P L hL g hg r₀ θ₀ ψ₀ M₃) where
  n := fun _ ↦ 0
  m := fun _ ↦ M₃ • (Real.sin θ₀ • g 0 + Real.cos θ₀ • g 2)
  f := fun _ ↦ 0
  l := fun _ ↦ 0
  differentiable_n := differentiable_const 0
  differentiable_m := differentiable_const _
  linear_momentum := fun _ _ ↦ by simp
  angular_momentum := fun _ _ ↦ by simp

@[simp]
theorem pureTwistCoupleConfig_L (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (θ₀ ψ₀ M₃ : ℝ) :
    (pureTwistCoupleConfig P L hL g hg r₀ θ₀ ψ₀ M₃).L = L := by
  exact eulerRodConfiguration_L _ _ _ _ _ _ _ _ _ _ _ _

@[simp]
theorem pureTwistCoupleConfig_r (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (θ₀ ψ₀ M₃ : ℝ) :
    (pureTwistCoupleConfig P L hL g hg r₀ θ₀ ψ₀ M₃).r =
      fun s ↦ r₀ +
        (pureCoupleDilatationV3 P M₃ * s) • (Real.sin θ₀ • g 0 + Real.cos θ₀ • g 2) := by
  exact eulerRodConfiguration_r _ _ _ _ _ _ _ _ _ _ _ _

private theorem pureTwistCoupleConfig_deriv_r (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (θ₀ ψ₀ M₃ s : ℝ) :
    deriv (pureTwistCoupleConfig P L hL g hg r₀ θ₀ ψ₀ M₃).r s =
      pureCoupleDilatationV3 P M₃ • (Real.sin θ₀ • g 0 + Real.cos θ₀ • g 2) := by
  rw [pureTwistCoupleConfig_r]
  exact (((hasDerivAt_const s r₀).add
    (((hasDerivAt_id s).const_mul (pureCoupleDilatationV3 P M₃)).smul_const _)).congr_deriv
      (by simp)).deriv

private theorem inner_basis02_eq {f : Fin 3 → Vec3} (hf : IsRightHandedOrthonormalFrame f)
    (a b : ℝ) : (fun k : Fin 3 ↦ ⟪a • f 0 + b • f 2, f k⟫) = ![a, 0, b] := by
  funext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, inner_add_left, real_inner_smul_left]
  · rw [hf.inner_self 0, hf.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0)]; ring
  · rw [hf.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1),
      hf.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]; ring
  · rw [hf.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2), hf.inner_self 2]; ring

private theorem inner_basis2_eq {f : Fin 3 → Vec3} (hf : IsRightHandedOrthonormalFrame f)
    (c : ℝ) : (fun k : Fin 3 ↦ ⟪c • f 2, f k⟫) = ![0, 0, c] := by
  simpa using inner_basis02_eq hf 0 c

/-- Strains `(u, v)` of `pureTwistCoupleConfig` on `[0, L]`. -/
theorem pureTwistCoupleConfig_strains (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (θ₀ ψ₀ M₃ : ℝ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 L) :
    (pureTwistCoupleConfig P L hL g hg r₀ θ₀ ψ₀ M₃).strainU s =
        ![0, 0, pureCoupleTwistU3 P M₃] ∧
      (pureTwistCoupleConfig P L hL g hg r₀ θ₀ ψ₀ M₃).strainV s =
        ![0, 0, pureCoupleDilatationV3 P M₃] := by
  set cfg := pureTwistCoupleConfig P L hL g hg r₀ θ₀ ψ₀ M₃
  have hs_cfg : s ∈ Set.Icc 0 cfg.L := by simpa [cfg] using hs
  have hparam : HasEulerParameterization cfg g
      (fun _ ↦ 0) (fun _ ↦ θ₀) (fun t ↦ pureCoupleTwistU3 P M₃ * t + ψ₀) :=
    eulerRodConfiguration_hasEulerParameterization L hL g hg _ _ _ _ _ _ _ _
  have hdφ : deriv (fun _ : ℝ ↦ (0 : ℝ)) s = 0 := deriv_const s 0
  have hdθ : deriv (fun _ : ℝ ↦ θ₀) s = 0 := deriv_const s θ₀
  have hdψ : deriv (fun t : ℝ ↦ pureCoupleTwistU3 P M₃ * t + ψ₀) s = pureCoupleTwistU3 P M₃ :=
    ((((hasDerivAt_id s).const_mul (pureCoupleTwistU3 P M₃)).add_const ψ₀).congr_deriv
      (by simp only [mul_one])).deriv
  have hfr := cfg.frame_isRightHandedOrthonormal hs_cfg
  have hdr : deriv cfg.r s = pureCoupleDilatationV3 P M₃ • cfg.frame s 2 := by
    rw [pureTwistCoupleConfig_deriv_r, hparam.frame_eq hs_cfg, eulerFrame_two_phi_zero]
  refine ⟨?_, ?_⟩
  · funext k; fin_cases k
    · rw [Fin.zero_eta, strainU_zero_euler hparam hs_cfg, hdφ, hdθ]; simp
    · rw [Fin.mk_one, strainU_one_euler hparam hs_cfg, hdφ, hdθ]; simp
    · simp only [Fin.reduceFinMk]; rw [strainU_two_euler hparam hs_cfg, hdφ, hdψ]; simp
  · convert inner_basis2_eq hfr (pureCoupleDilatationV3 P M₃) using 2 with k
    rw [cfg.strainV_apply, hdr]

/-- When `P.γ = 1`, `pureTwistCoupleConfig` and `pureTwistCoupleEquilibrium` form a genuine
strain-limited equilibrium satisfying `eulerCoupleM = ![0, 0, M₃]` on `[0, L]`. -/
theorem pureTwistCouple_isStrainLimitedEquilibrium (P : RodMaterialConstants) (hγ1 : P.γ = 1)
    (L : ℝ) (hL : 0 < L) (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g)
    (r₀ : Vec3) (θ₀ ψ₀ M₃ : ℝ) :
    IsStrainLimitedEquilibrium P (pureTwistCoupleConfig P L hL g hg r₀ θ₀ ψ₀ M₃)
        (pureTwistCoupleEquilibrium P L hL g hg r₀ θ₀ ψ₀ M₃) ∧
      ∀ s ∈ Set.Icc 0 L,
        eulerCoupleM (pureTwistCoupleEquilibrium P L hL g hg r₀ θ₀ ψ₀ M₃) g
          (fun _ ↦ 0) (fun _ ↦ θ₀) s = ![0, 0, M₃] := by
  let cfg := pureTwistCoupleConfig P L hL g hg r₀ θ₀ ψ₀ M₃
  let eq := pureTwistCoupleEquilibrium P L hL g hg r₀ θ₀ ψ₀ M₃
  have hparam : HasEulerParameterization cfg g
      (fun _ ↦ 0) (fun _ ↦ θ₀) (fun t ↦ pureCoupleTwistU3 P M₃ * t + ψ₀) :=
    eulerRodConfiguration_hasEulerParameterization L hL g hg _ _ _ _ _ _ _ _
  have hm_eq : ∀ s : ℝ, eq.m s = M₃ • eulerE g 0 θ₀ 2 := fun _ ↦ by
    change M₃ • (Real.sin θ₀ • g 0 + Real.cos θ₀ • g 2) = M₃ • eulerE g 0 θ₀ 2
    rw [← eulerFrame_two g 0 θ₀ 0, eulerFrame_two_phi_zero]
  have heM : ∀ s : ℝ, eulerCoupleM eq g (fun _ ↦ 0) (fun _ ↦ θ₀) s = ![0, 0, M₃] := fun s ↦ by
    convert inner_basis2_eq (isRightHandedOrthonormalFrame_eulerE hg 0 θ₀) M₃ using 2 with k
    rw [eulerCoupleM_apply, hm_eq s]
  refine ⟨(isStrainLimitedEquilibrium_iff P cfg eq).mpr fun s hs ↦ ?_, fun s _ ↦ heM s⟩
  have hstr := pureTwistCoupleConfig_strains P L hL g hg r₀ θ₀ ψ₀ M₃ (by simpa [cfg] using hs)
  have hfr := cfg.frame_isRightHandedOrthonormal hs
  have hd2 : cfg.frame s 2 = eulerE g 0 θ₀ 2 := by rw [hparam.frame_eq hs, eulerFrame_two]
  have hcc : eq.coupleComp s = ![0, 0, M₃] := by
    convert inner_basis2_eq hfr M₃ using 2 with k
    rw [eq.coupleComp_apply, hm_eq s, hd2]
  have hfc : eq.forceComp s = 0 := by
    funext k; rw [eq.forceComp_apply]; change ⟪(0 : Vec3), _⟫ = 0; simp
  rw [hstr.1, hstr.2, hcc, hfc]
  exact ⟨(strainFromStress_pureTwist_eq P hγ1 M₃).1.symm,
    (strainFromStress_pureTwist_eq P hγ1 M₃).2.symm⟩

/-- For any orientation-preserving unit-length (`L = 1`) pure twisting couple equilibrium with
`γ = 1`, the net length change `∫₀¹ ‖r'(s)‖ ds - 1` equals `pureCoupleDilatationV3 P M₃ - 1`. -/
theorem pure_twisting_couple_length_sub_one {P : RodMaterialConstants} (hγ1 : P.γ = 1)
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg} (hL1 : cfg.L = 1)
    (horient : cfg.IsOrientationPreserving) (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    (hnL : eq.n cfg.L = 0)
    (hM2 : ∀ s ∈ Set.Icc 0 cfg.L, eulerCoupleM eq g φ θ s 1 = 0)
    (hM1 : ∀ s ∈ Set.Icc 0 cfg.L, eulerCoupleM eq g φ θ s 0 = 0)
    (hθ0 : θ 0 ∈ Set.Icc 0 (Real.pi / 2)) (hφ0 : φ 0 = 0) :
    (∫ s in (0 : ℝ)..1, ‖deriv cfg.r s‖) - 1 =
      pureCoupleDilatationV3 P (eulerCoupleM eq g φ θ 0 2) - 1 := by
  have hchar := pure_twisting_couple_equilibrium_characterization hγ1 hconst hparam hf hl hnL
    hM2 hM1 hθ0 hφ0
  set M₃ := eulerCoupleM eq g φ θ 0 2
  have h0 : (0 : ℝ) ∈ Set.Icc 0 cfg.L := ⟨le_rfl, le_of_lt cfg.hL⟩
  have hv3_pos : 0 < pureCoupleDilatationV3 P M₃ := by
    have hp := (RodConfiguration.isOrientationPreserving_iff cfg).mp horient 0 h0
    have hv := congr_fun (hchar 0 h0).2.1 2
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hv; linarith
  have hint_eq :
      (∫ s in (0 : ℝ)..1, ‖deriv cfg.r s‖) = ∫ _ in (0 : ℝ)..1, pureCoupleDilatationV3 P M₃ := by
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le zero_le_one]; intro s hs
    have hsL : s ∈ Set.Icc 0 cfg.L := by rwa [hL1]
    have hd3_norm : ‖cfg.d3 s‖ = 1 := by
      rw [← cfg.frame_two]; exact (cfg.frame_isRightHandedOrthonormal hsL).norm_eq_one 2
    dsimp only
    rw [(hchar s hsL).2.2.2.1, norm_smul, Real.norm_eq_abs, abs_of_pos hv3_pos, hd3_norm, mul_one]
  rw [hint_eq, intervalIntegral.integral_const, sub_zero, one_smul]

/-- Chiral Poynting elongation: when `γ = 1` and `-P.ι * M₃ > 0`, `pureCoupleDilatationV3 P M₃ > 1`,
so the unit-length pure-twist configuration is automatically orientation-preserving and strictly
elongates (`∫₀¹ ‖r'(s)‖ ds > 1`). -/
theorem pureTwistCoupleConfig_poynting_elongation (P : RodMaterialConstants) (hγ1 : P.γ = 1)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (θ₀ ψ₀ M₃ : ℝ)
    (hchiral : 0 < -P.ι * M₃) :
    let cfg := pureTwistCoupleConfig P 1 one_pos g hg r₀ θ₀ ψ₀ M₃
    1 < pureCoupleDilatationV3 P M₃ ∧
      cfg.IsOrientationPreserving ∧
      1 < ∫ s in (0 : ℝ)..1, ‖deriv cfg.r s‖ := by
  dsimp only
  set cfg := pureTwistCoupleConfig P 1 one_pos g hg r₀ θ₀ ψ₀ M₃
  have hpref_pos : 0 < (1 + (P.η ^ P.p / P.det23 ^ (P.p / 2)) * |M₃| ^ P.p) ^ (-(1 / P.p)) := by
    rw [← complianceFactor_pureTwist_eq P hγ1 M₃]; exact complianceFactor_pos P _ _
  have hv3_gt_one : 1 < pureCoupleDilatationV3 P M₃ := by
    rw [pureCoupleDilatationV3_def]; linarith [mul_pos hpref_pos (div_pos hchiral P.det23_pos)]
  have horient : cfg.IsOrientationPreserving := by
    rw [cfg.isOrientationPreserving_iff]; intro s hs
    have hv2 := congr_fun
      (pureTwistCoupleConfig_strains P 1 one_pos g hg r₀ θ₀ ψ₀ M₃ (by simpa [cfg] using hs)).2 2
    change cfg.strainV s 2 = pureCoupleDilatationV3 P M₃ at hv2; linarith
  have hd3_unit : ‖Real.sin θ₀ • g 0 + Real.cos θ₀ • g 2‖ = 1 := by
    rw [← eulerFrame_two_phi_zero g θ₀ 0]
    exact (isRightHandedOrthonormalFrame_eulerFrame hg 0 θ₀ 0).norm_eq_one 2
  have hcongr : (∫ s in (0 : ℝ)..1, ‖deriv cfg.r s‖) =
      ∫ _ in (0 : ℝ)..1, pureCoupleDilatationV3 P M₃ :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [pureTwistCoupleConfig_deriv_r, norm_smul, Real.norm_eq_abs,
        abs_of_pos (lt_trans zero_lt_one hv3_gt_one), hd3_unit, mul_one]
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hcongr
  exact ⟨hv3_gt_one, horient, hcongr.symm ▸ hv3_gt_one⟩

private theorem pureTwist_c_rpow_eq (P : RodMaterialConstants) :
    (P.η ^ P.p / P.det23 ^ (P.p / 2)) ^ (-(1 / P.p)) = P.η⁻¹ * P.det23 ^ (1 / 2 : ℝ) := by
  have hp_ne : P.p ≠ 0 := ne_of_gt P.hp
  rw [div_rpow (le_of_lt (rpow_pos_of_pos P.hη P.p)) (le_of_lt (rpow_pos_of_pos P.det23_pos _)),
    ← rpow_mul (le_of_lt P.hη), ← rpow_mul (le_of_lt P.det23_pos), div_eq_mul_inv,
    ← rpow_neg (le_of_lt P.det23_pos), show P.p * (-(1 / P.p)) = -1 by field_simp,
    show -((P.p / 2) * (-(1 / P.p))) = (1 / 2 : ℝ) by field_simp, rpow_neg_one]

private theorem det23_half_div_det23 (P : RodMaterialConstants) :
    P.det23 ^ (1 / 2 : ℝ) / P.det23 = P.det23 ^ (-(1 / 2 : ℝ)) := by
  rw [div_eq_mul_inv, ← rpow_neg_one P.det23, ← rpow_add P.det23_pos]; congr 1; norm_num

/-- Asymptotic limit of the torsional strain `pureCoupleTwistU3 P M₃` as `M₃ → +∞`. -/
theorem tendsto_pureCoupleTwistU3_atTop (P : RodMaterialConstants) :
    Filter.Tendsto (pureCoupleTwistU3 P) Filter.atTop
      (nhds (P.η * P.det23 ^ (-(1 / 2 : ℝ)))) := by
  have hc : 0 < P.η ^ P.p / P.det23 ^ (P.p / 2) :=
    div_pos (rpow_pos_of_pos P.hη _) (rpow_pos_of_pos P.det23_pos _)
  have hlim := (tendsto_compliance_mul_atTop P hc).mul_const (P.η ^ 2 / P.det23)
  have hη_ne : P.η ≠ 0 := ne_of_gt P.hη
  have hval : (P.η ^ P.p / P.det23 ^ (P.p / 2)) ^ (-(1 / P.p)) * (P.η ^ 2 / P.det23) =
      P.η * P.det23 ^ (-(1 / 2 : ℝ)) := by
    rw [pureTwist_c_rpow_eq P, show P.η⁻¹ * P.det23 ^ (1 / 2 : ℝ) * (P.η ^ 2 / P.det23) =
      (P.η⁻¹ * P.η ^ 2) * (P.det23 ^ (1 / 2 : ℝ) / P.det23) by ring, det23_half_div_det23 P]
    field_simp
  rw [hval] at hlim; exact hlim.congr fun M₃ ↦ by rw [pureCoupleTwistU3_def]; ring

/-- Asymptotic limit of the torsional strain `pureCoupleTwistU3 P M₃` as `M₃ → -∞`. -/
theorem tendsto_pureCoupleTwistU3_atBot (P : RodMaterialConstants) :
    Filter.Tendsto (pureCoupleTwistU3 P) Filter.atBot
      (nhds (-(P.η * P.det23 ^ (-(1 / 2 : ℝ))))) := by
  refine (((tendsto_pureCoupleTwistU3_atTop P).comp Filter.tendsto_neg_atBot_atTop).neg).congr
    fun M₃ ↦ ?_
  simp only [Function.comp_apply, pureCoupleTwistU3_def, abs_neg]; ring

/-- Asymptotic limit of `pureCoupleDilatationV3 P M₃ - 1` as `M₃ → +∞`. -/
theorem tendsto_pureCoupleDilatationV3_sub_one_atTop (P : RodMaterialConstants) :
    Filter.Tendsto (fun M₃ ↦ pureCoupleDilatationV3 P M₃ - 1) Filter.atTop
      (nhds (-(P.ι / P.η) * P.det23 ^ (-(1 / 2 : ℝ)))) := by
  have hc : 0 < P.η ^ P.p / P.det23 ^ (P.p / 2) :=
    div_pos (rpow_pos_of_pos P.hη _) (rpow_pos_of_pos P.det23_pos _)
  have hlim := (tendsto_compliance_mul_atTop P hc).mul_const (-P.ι / P.det23)
  have hval : (P.η ^ P.p / P.det23 ^ (P.p / 2)) ^ (-(1 / P.p)) * (-P.ι / P.det23) =
      -(P.ι / P.η) * P.det23 ^ (-(1 / 2 : ℝ)) := by
    rw [pureTwist_c_rpow_eq P, show P.η⁻¹ * P.det23 ^ (1 / 2 : ℝ) * (-P.ι / P.det23) =
      -(P.ι / P.η) * (P.det23 ^ (1 / 2 : ℝ) / P.det23) by ring, det23_half_div_det23 P]
  rw [hval] at hlim; exact hlim.congr fun M₃ ↦ by rw [pureCoupleDilatationV3_def]; ring

/-- Asymptotic limit of `pureCoupleDilatationV3 P M₃ - 1` as `M₃ → -∞`. -/
theorem tendsto_pureCoupleDilatationV3_sub_one_atBot (P : RodMaterialConstants) :
    Filter.Tendsto (fun M₃ ↦ pureCoupleDilatationV3 P M₃ - 1) Filter.atBot
      (nhds ((P.ι / P.η) * P.det23 ^ (-(1 / 2 : ℝ)))) := by
  have hcomp :=
    ((tendsto_pureCoupleDilatationV3_sub_one_atTop P).comp Filter.tendsto_neg_atBot_atTop).neg
  rw [show -(-(P.ι / P.η) * P.det23 ^ (-(1 / 2 : ℝ))) =
    (P.ι / P.η) * P.det23 ^ (-(1 / 2 : ℝ)) by ring] at hcomp
  refine hcomp.congr fun M₃ ↦ ?_
  simp only [Function.comp_apply, pureCoupleDilatationV3_def, abs_neg]; ring


end Papers.arxiv_2205_10875
