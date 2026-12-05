module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Akerson, "Optimal Structures for
   Failure Resistance Under Impact", arXiv:2207.09678 (arXiv:2207.09678v1),
   https://arxiv.org/abs/2207.09678, DOI: https://doi.org/10.1016/j.jmps.2022.105172. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Poromechanics
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_09678.AdjointIBP
public import Papers.arxiv_2207_09678.AdjointSensitivity
public import Papers.arxiv_2207_09678.Constitutive
public import Papers.arxiv_2207_09678.Defs
public import Papers.arxiv_2207_09678.ForwardVariational
public import Papers.arxiv_2207_09678.SecondDerivatives
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.L2Space

/-! # Adjoint Operator Split, Minimization Reformulation, and Statement Errata

Formalizes the active viscoplastic dual-momentum discrepancy and repair (Eqs. (14b), (69), (74)),
continuous adjoint damage ADMM operator-splitting equivalence (Section 3.2.1, Eqs. (34a)–(34c)),
and the regularized backward-Euler minimization and saddle-point Lagrangian reformulation
(Appendix B, Eqs. (75)–(83)) together with compiled-source counterexamples and repairs for Andrew
Akerson, *Optimal Structures for Failure Resistance Under Impact* (`arXiv:2207.09678v1`),
formalized under standard Lean axioms.

## Main declarations

- **Plastic dual-momentum erratum**: `adjointPlasticMomentumLiteral`,
  `repaired_vs_literal_yield_bracket`, `table1_literal_adjoint_counterexample_and_repair`.
- **Continuous adjoint ADMM split**: `adjointAdmmCouplingEnergy`,
  `adjointAdmm_multiplier_constraint_iff_eq`, `adjoint_admm_split_equivalence`,
  `adjoint_admm_eq34b_weak_eq_eq14d`.
- **Appendix B minimization & errata**: `adjointDamageQuadStiff`,
  `adjointDamageQuadStiffLiteral`, `appBMinLocalDensity`, `strongConvexOn_appBMinLocalDensity`,
  `hasDerivAt_appBMinLocalDensity`, `appBSaddleIntegrandLiteral`, `appBSaddleIntegrandRepaired`,
  `hasDerivAt_appBSaddleIntegrandLiteral_zeta`, `hasDerivAt_appBSaddleIntegrandRepaired_zeta`,
  `appBSaddleIntegrandRepaired_zeta_stationary_iff`, `appBInactiveEulerLiteral`,
  `appBInactiveEulerRepaired`, `appB_errata_counterexamples_and_repairs`,
  `appBSaddleGlobalEnergy`, `hasFDerivAt_appBSaddleGlobalEnergy_z`.

## Source correspondence & errata

- `main.tex` (`arXiv:2207.09678v1`), Section 2.2 (Eq. (14b)),
  Section 3.2.1 (Eqs. (34a)–(34c)), Appendix A (Eqs. (69), (74)), and Appendix B
  (Eqs. (75)–(83)).
- Erratum 1 (Eq. (14b), line 189; Eq. (74), line 837): the $\gamma$ momentum bracket prints
  $-\partial\bar{\psi}^*/\partial\dot{q} = 0$ instead of $-\partial\bar{g}^*/\partial\dot{q}$
  from Eq. (69).
- Erratum 2 (App. B Eq. (77), line 866): on $\Omega_{\dot{a}_n=0}$, the time-difference sign is
  reversed as $(b^n D_a|_{t_n} - P^{n+1})/\Delta t$ instead of
  $(P^{n+1} - b^n D_a|_{t_n})/\Delta t$, conflicting with Eqs. (82)–(83).
- Erratum 3 (App. B Eqs. (77), (79), (80), (82), (83)): omit the quadratic damage-hardening
  stiffness $\frac{G_c}{4 c_w \ell}\frac{\partial^2 w^a}{\partial a^2}$ retained in
  Eqs. (14d), (34b), (39), (69), (74), (75).
- Erratum 4 (App. B Eq. (80), lines 885–886): evaluates the local terms in $z$ instead of the
  split field $\zeta$, causing $\partial_\zeta \hat{\mathcal{L}}$ to miss the repaired Eq. (82).
-/

public section

namespace Papers.arxiv_2207_09678

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Matrix.Norms.Frobenius

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "W12(" Ω ")" => W1p volume Ω 2
local notation "μDom(" d ", " Ω ")" => volume.restrict (Ω : Set (Euc(d)))
local notation "L2Dom(" d ", " Ω ")" => Lp ℝ 2 (μDom(d, Ω))

/-! ### 1. Plastic Dual-Momentum Discrepancy Counterexample and Repair (Eqs. (14b), (69), (74)) -/
section PlasticMomentumErratum

/-- Literal plastic hardening dual momentum writing `∂ψ̄* / ∂q̇ = 0` in place of `∂ḡ* / ∂q̇`. -/
noncomputable def adjointPlasticMomentumLiteral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ElastoplasticMaterial) (ε εp mu : Matrix ι ι ℝ) (q qDot gamma tailInt : ℝ) : ℝ :=
  gamma * (normalizedMisesStress p ε εp - hardeningStress p q) -
    gamma * qDot * plasticRateDeriv2 p qDot + plasticRateDeriv p qDot * tailInt -
    ⟪mu, plasticFlowDir p ε εp⟫_ℝ

theorem adjointPlasticMomentumLiteral_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ElastoplasticMaterial) (ε εp mu : Matrix ι ι ℝ) (q qDot gamma tailInt : ℝ) :
    adjointPlasticMomentumLiteral p ε εp mu q qDot gamma tailInt =
      gamma * (normalizedMisesStress p ε εp - hardeningStress p q) -
        gamma * qDot * plasticRateDeriv2 p qDot + plasticRateDeriv p qDot * tailInt -
        ⟪mu, plasticFlowDir p ε εp⟫_ℝ := by rfl

/-- Along any active viscoplastic step (`0 < q̇`) satisfying forward yield
`σ̄_M - σ₀ = ḡ*'(q̇)`, the repaired yield bracket vanishes identically while the literal bracket
equals `ḡ*'(q̇) > 0`, shifting the plastic dual momentum by `-γ * ḡ*'(q̇)`. -/
theorem repaired_vs_literal_yield_bracket {p : ElastoplasticMaterial} (hy : 0 < p.yieldStress)
    (hr : 0 < p.refPlasticRate) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε εp mu : Matrix ι ι ℝ} {q qDot : ℝ} (hqd : 0 < qDot)
    (hyield : normalizedMisesStress p ε εp - hardeningStress p q = plasticRateDeriv p qDot)
    (gamma tailInt : ℝ) :
    normalizedMisesStress p ε εp - hardeningStress p q - plasticRateDeriv p qDot = 0 ∧
      0 < normalizedMisesStress p ε εp - hardeningStress p q ∧
      adjointPlasticMomentum p ε εp mu q qDot gamma tailInt -
        adjointPlasticMomentumLiteral p ε εp mu q qDot gamma tailInt =
          -gamma * plasticRateDeriv p qDot := by
  refine ⟨sub_eq_zero.mpr hyield, hyield.symm ▸ plasticRateDeriv_pos hy hr hqd, ?_⟩
  rw [adjointPlasticMomentum_def, adjointPlasticMomentumLiteral_def]; ring

/-- Concrete active viscoplastic shear trajectory on `table1Material` over `[0, 1]` satisfying
forward Perzyna yield, associative flow, quiescent initial perturbation `δq 0 = 0`, and terminal
adjoint quiescence `γ 1 = 0`, `μ 1 = 0`, `b 1 = 0`, where solving the literal plastic adjoint
equation leaves a strictly nonzero state-variation integral `-1 / 400 ≠ 0`, whereas solving the
repaired plastic adjoint equation makes the state-variation integral vanish identically. -/
theorem table1_literal_adjoint_counterexample_and_repair :
    let p := table1Material
    let S0 : Matrix (Fin 3) (Fin 3) ℝ := (20 : ℝ) • table1ShearStrain
    let q : ℝ → ℝ := fun t ↦ 1 / 10 + t
    let εp : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ (t * (Real.sqrt 3 / 2)) • S0
    let ε : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦
      εp t + ((hardeningStress p (q t) + 1 / 200) / (2 * Real.sqrt 3 * p.shearModulus)) • S0
    let gamma : ℝ → ℝ := fun t ↦ 1 - t
    let δq : ℝ → ℝ := fun t ↦ t
    let oLit : ℝ → ℝ := fun x ↦
      (-1 / 240) * x + (11 / 10 - x) * hardeningStress p x + plasticPotential p x
    let oRep : ℝ → ℝ := fun x ↦
      (1 / 1200) * x + (11 / 10 - x) * hardeningStress p x + plasticPotential p x
    let doDqLit : ℝ → ℝ := fun t ↦ -1 / 240 + (1 - t) * hardeningStressDeriv p (q t)
    let doDqRep : ℝ → ℝ := fun t ↦ 1 / 1200 + (1 - t) * hardeningStressDeriv p (q t)
    p.IsPhysical ∧ δq 0 = 0 ∧ gamma 1 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt q 1 t ∧
        normalizedMisesStress p (ε t) (εp t) - hardeningStress p (q t) ∈
          TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (plasticRatePot p) 1 ∧
        HasDerivAt εp ((1 : ℝ) • plasticFlowDir p (ε t) (εp t)) t ∧
        HasDerivAt oLit (doDqLit t) (q t) ∧ HasDerivAt oRep (doDqRep t) (q t) ∧
        HasDerivAt (fun s ↦ adjointPlasticMomentumLiteral p (ε s) (εp s) 0 (q s) 1 (gamma s) 0)
          (adjointPlasticRHS p (doDqLit t) (q t) 1 (gamma t) 0 0 0) t ∧
        HasDerivAt (fun s ↦ adjointPlasticMomentum p (ε s) (εp s) 0 (q s) 1 (gamma s) 0)
          (adjointPlasticRHS p (doDqRep t) (q t) 1 (gamma t) 0 0 0) t) ∧
      (∫ t in (0 : ℝ)..1,
        (adjointPlasticRHS p (doDqLit t) (q t) 1 (gamma t) 0 0 0 * δq t +
          (gamma t * (normalizedMisesStress p (ε t) (εp t) - hardeningStress p (q t) -
              plasticRateDeriv p 1) - gamma t * 1 * plasticRateDeriv2 p 1 -
            ⟪(0 : Matrix (Fin 3) (Fin 3) ℝ), plasticFlowDir p (ε t) (εp t)⟫_ℝ) * 1 +
          (0 * 0 * degradationDeriv p.residualStiffness 0) *
            ∫ _τ in (0 : ℝ)..t, plasticRateDeriv p 1 * 1)) = -1 / 400 ∧
      (-1 / 400 : ℝ) ≠ 0 ∧
      (∫ t in (0 : ℝ)..1,
        (adjointPlasticRHS p (doDqRep t) (q t) 1 (gamma t) 0 0 0 * δq t +
          (gamma t * (normalizedMisesStress p (ε t) (εp t) - hardeningStress p (q t) -
              plasticRateDeriv p 1) - gamma t * 1 * plasticRateDeriv2 p 1 -
            ⟪(0 : Matrix (Fin 3) (Fin 3) ℝ), plasticFlowDir p (ε t) (εp t)⟫_ℝ) * 1 +
          (0 * 0 * degradationDeriv p.residualStiffness 0) *
            ∫ _τ in (0 : ℝ)..t, plasticRateDeriv p 1 * 1)) = 0 := by
  intro p S0 q εp ε gamma δq oLit oRep doDqLit doDqRep
  have hy : p.yieldStress = 1 / 200 := table1Material_yieldStress
  have hep0 : p.refPlasticStrain = 1 / 10 := table1Material_refPlasticStrain
  have hn : p.hardeningPower = 10 := table1Material_hardeningPower
  have hr : p.refPlasticRate = 1 := table1Material_refPlasticRate
  have hm : p.ratePower = 6 := table1Material_ratePower
  have hμ : 0 < p.shearModulus := by
    rw [show p.shearModulus = isotropicShear (1 / 2) (3 / 10) from table1Material_shearModulus,
      isotropicShear_def]; norm_num
  have hrate1 : plasticRateDeriv p 1 = 1 / 200 := by
    rw [plasticRateDeriv_def, hy, hr, hm]; norm_num
  have hrate2 : plasticRateDeriv2 p 1 = 1 / 1200 := by
    rw [plasticRateDeriv2_def, hy, hr, hm]; norm_num
  have hS0_dev : Elasticity.deviatoric S0 = S0 :=
    Elasticity.deviatoric_eq_self_iff.mpr (by
      rw [Matrix.trace, Fin.sum_univ_three]; simp [S0])
  have hS0_sq : ‖S0‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [S0, Fin.sum_univ_three]; norm_num
  have hS0_norm : ‖S0‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg S0), hS0_sq]
  have h_pt : ∀ s > (-1 / 10 : ℝ),
      normalizedMisesStress p (ε s) (εp s) - hardeningStress p (q s) = 1 / 200 ∧
      plasticFlowDir p (ε s) (εp s) = (Real.sqrt 3 / 2) • S0 := fun s hs ↦ by
    have hqs : 0 < q s := by dsimp [q]; linarith
    have hsig0_pos : 0 ≤ hardeningStress p (q s) := by
      rw [hardeningStress_def, hy, hep0, hn]; positivity
    set c : ℝ := (hardeningStress p (q s) + 1 / 200) / (2 * Real.sqrt 3 * p.shearModulus)
    have hc : 0 < c := div_pos (by linarith) (by positivity)
    have hdev_eq : Elasticity.deviatoric (ε s - εp s) = c • S0 := by
      rw [show ε s - εp s = c • S0 from by dsimp [ε]; abel, Elasticity.deviatoric_smul, hS0_dev]
    have hflow : plasticFlowDir p (ε s) (εp s) = (Real.sqrt 3 / 2) • S0 := by
      rw [plasticFlowDir_eq_of_shearModulus_pos hμ, hdev_eq, norm_smul, Real.norm_eq_abs,
        abs_of_pos hc, hS0_norm, smul_smul]; congr 1
      rw [Real.sqrt_div (by norm_num)]; field_simp [hc.ne']; rw [Real.sq_sqrt (by norm_num)]
    have hmises : normalizedMisesStress p (ε s) (εp s) = hardeningStress p (q s) + 1 / 200 := by
      rw [normalizedMisesStress_def, normalizedDevStress_def, hdev_eq, smul_smul, norm_smul,
        Real.norm_eq_abs, abs_of_pos (mul_pos (by linarith) hc), mul_pow, hS0_sq,
        show (3 / 2 : ℝ) * ((2 * p.shearModulus * c) ^ 2 * 2) =
          (2 * Real.sqrt 3 * p.shearModulus * c) ^ 2 by
          calc (3 / 2 : ℝ) * ((2 * p.shearModulus * c) ^ 2 * 2)
              = 4 * (Real.sqrt 3 ^ 2) * p.shearModulus ^ 2 * c ^ 2 := by
                rw [Real.sq_sqrt (by norm_num)]; ring
            _ = (2 * Real.sqrt 3 * p.shearModulus * c) ^ 2 := by ring,
        Real.sqrt_sq (by positivity)]
      dsimp [c]; field_simp [hμ.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    exact ⟨by linarith, hflow⟩
  have h_obj : ∀ (a0 t : ℝ), -1 / 10 < t →
      HasDerivAt (fun x ↦ a0 * x + (11 / 10 - x) * hardeningStress p x + plasticPotential p x)
        (a0 + (1 - t) * hardeningStressDeriv p (q t)) (q t) := fun a0 t ht ↦ by
    have hqt : 0 < q t := by dsimp [q]; linarith
    have hd1 := ((hasDerivAt_id' (q t)).const_sub (11 / 10)).mul
      (hasDerivAt_hardeningStress p (by linarith) (by linarith) hqt)
    have hd2 := hasDerivAt_plasticPotential p (by linarith) (by linarith) (q t)
    exact ((((hasDerivAt_id' (q t)).const_mul a0).add hd1).add hd2).congr_deriv (by dsimp [q]; ring)
  refine ⟨table1Material_isPhysical, rfl, by norm_num [gamma], fun t ht ↦ ?_, ?_, by norm_num, ?_⟩
  · have ht0 : -1 / 10 < t := by linarith [ht.1]
    obtain ⟨hm_t, hf_t⟩ := h_pt t ht0
    have hq_d : HasDerivAt q 1 t := (hasDerivAt_id' t).const_add (1 / 10 : ℝ)
    have hsub := (mem_subdifferential_plasticRatePot_iff (by linarith) (by linarith)
      (by linarith)).mpr (Or.inr ⟨zero_lt_one, hm_t.trans hrate1.symm⟩)
    have hεp_d : HasDerivAt εp ((1 : ℝ) • plasticFlowDir p (ε t) (εp t)) t := by
      rw [hf_t, one_smul]
      exact (((hasDerivAt_id' t).mul_const (Real.sqrt 3 / 2)).smul_const S0).congr_deriv
        (by rw [one_mul])
    have hev : ∀ᶠ s in 𝓝 t, -1 / 10 < s := Ioi_mem_nhds ht0
    have hadj_lit : HasDerivAt
        (fun s ↦ adjointPlasticMomentumLiteral p (ε s) (εp s) 0 (q s) 1 (gamma s) 0)
        (adjointPlasticRHS p (doDqLit t) (q t) 1 (gamma t) 0 0 0) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * (1 / 240)) (-1 / 240) t :=
        (((hasDerivAt_id' t).const_sub 1).mul_const (1 / 240 : ℝ)).congr_deriv (by ring)
      refine (hlin.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [hev] with s hs
        rw [adjointPlasticMomentumLiteral_def, (h_pt s hs).1, hrate2, inner_zero_left]
        dsimp [gamma]; ring
      · rw [adjointPlasticRHS_def]; dsimp [doDqLit, gamma]; ring
    have hadj_rep : HasDerivAt
        (fun s ↦ adjointPlasticMomentum p (ε s) (εp s) 0 (q s) 1 (gamma s) 0)
        (adjointPlasticRHS p (doDqRep t) (q t) 1 (gamma t) 0 0 0) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(1 - s) * (1 / 1200)) (1 / 1200) t :=
        ((((hasDerivAt_id' t).const_sub 1).neg).mul_const (1 / 1200 : ℝ)).congr_deriv (by ring)
      refine (hlin.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [hev] with s hs
        rw [adjointPlasticMomentum_def, (h_pt s hs).1, hrate1, hrate2, inner_zero_left]
        dsimp [gamma]; ring
      · rw [adjointPlasticRHS_def]; dsimp [doDqRep, gamma]; ring
    exact ⟨hq_d, hsub, hεp_d, h_obj (-1 / 240) t ht0, h_obj (1 / 1200) t ht0, hadj_lit, hadj_rep⟩
  · have hcongr : ∫ t in (0 : ℝ)..1,
        (adjointPlasticRHS p (doDqLit t) (q t) 1 (gamma t) 0 0 0 * δq t +
          (gamma t * (normalizedMisesStress p (ε t) (εp t) - hardeningStress p (q t) -
              plasticRateDeriv p 1) - gamma t * 1 * plasticRateDeriv2 p 1 -
            ⟪(0 : Matrix (Fin 3) (Fin 3) ℝ), plasticFlowDir p (ε t) (εp t)⟫_ℝ) * 1 +
          (0 * 0 * degradationDeriv p.residualStiffness 0) *
            ∫ _τ in (0 : ℝ)..t, plasticRateDeriv p 1 * 1) =
        ∫ t in (0 : ℝ)..1, (-1 / 1200 - (1 / 300 : ℝ) * t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        rw [adjointPlasticRHS_def, (h_pt t (by linarith [ht.1])).1, hrate1, hrate2,
          inner_zero_left]
        dsimp [doDqLit, gamma, δq]; ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦
      (-1 / 1200 : ℝ) * s - (1 / 600) * s ^ 2)
      (fun s _ ↦ (((hasDerivAt_id' s).const_mul (-1 / 1200 : ℝ)).sub
        ((hasDerivAt_pow 2 s).const_mul (1 / 600 : ℝ))).congr_deriv (by ring))
      ((by fun_prop : Continuous fun s : ℝ ↦ -1 / 1200 - (1 / 300 : ℝ) * s).intervalIntegrable
        0 1)]
    norm_num
  · have hcongr : ∫ t in (0 : ℝ)..1,
        (adjointPlasticRHS p (doDqRep t) (q t) 1 (gamma t) 0 0 0 * δq t +
          (gamma t * (normalizedMisesStress p (ε t) (εp t) - hardeningStress p (q t) -
              plasticRateDeriv p 1) - gamma t * 1 * plasticRateDeriv2 p 1 -
            ⟪(0 : Matrix (Fin 3) (Fin 3) ℝ), plasticFlowDir p (ε t) (εp t)⟫_ℝ) * 1 +
          (0 * 0 * degradationDeriv p.residualStiffness 0) *
            ∫ _τ in (0 : ℝ)..t, plasticRateDeriv p 1 * 1) =
        ∫ t in (0 : ℝ)..1, (-1 / 1200 + (1 / 600 : ℝ) * t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        rw [adjointPlasticRHS_def, (h_pt t (by linarith [ht.1])).1, hrate1, hrate2,
          inner_zero_left]
        dsimp [doDqRep, gamma, δq]; ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦
      (-1 / 1200 : ℝ) * s + (1 / 1200) * s ^ 2)
      (fun s _ ↦ (((hasDerivAt_id' s).const_mul (-1 / 1200 : ℝ)).add
        ((hasDerivAt_pow 2 s).const_mul (1 / 1200 : ℝ))).congr_deriv (by ring))
      ((by fun_prop : Continuous fun s : ℝ ↦ -1 / 1200 + (1 / 600 : ℝ) * s).intervalIntegrable
        0 1)]
    norm_num

end PlasticMomentumErratum

/-! ### 2. Continuous Adjoint Damage ADMM Operator Split (Sec. 3.2.1, Eqs. (34a)–(34c)) -/
section ContinuousAdjointADMM

variable {d : ℕ}

/-- Augmented Lagrangian `L²` coupling energy `(r / 2) ‖z - ȧ b‖² + ⟪χ, z - ȧ b⟫` for the
continuous adjoint damage operator split. -/
noncomputable def adjointAdmmCouplingEnergy (Ω : Opens (Euc(d))) (r : ℝ) (z : W12(Ω))
    (aDotB chi : L2Dom(d, Ω)) : ℝ :=
  (r / 2) * ‖W1p.value z - aDotB‖ ^ 2 + ⟪chi, W1p.value z - aDotB⟫_ℝ

theorem adjointAdmmCouplingEnergy_def (Ω : Opens (Euc(d))) (r : ℝ) (z : W12(Ω))
    (aDotB chi : L2Dom(d, Ω)) : adjointAdmmCouplingEnergy Ω r z aDotB chi =
      (r / 2) * ‖W1p.value z - aDotB‖ ^ 2 + ⟪chi, W1p.value z - aDotB⟫_ℝ := by rfl

@[simp, grind =] theorem adjointAdmmCouplingEnergy_self (Ω : Opens (Euc(d))) (r : ℝ)
    (z : W12(Ω)) (chi : L2Dom(d, Ω)) :
    adjointAdmmCouplingEnergy Ω r z (W1p.value z) chi = 0 := by
  simp [adjointAdmmCouplingEnergy_def]

/-- Riesz characterization of Eq. (34c): weak `L²` orthogonality `∫_Ω (z - ȧ b) δχ = 0` holds iff
`W1p.value z = aDotB` in `L²(Ω)`. -/
theorem adjointAdmm_multiplier_constraint_iff_eq (Ω : Opens (Euc(d))) (z : W12(Ω))
    (aDotB : L2Dom(d, Ω)) :
    (∀ δchi : L2Dom(d, Ω), ∫ x in ↑Ω, (W1p.value z x - aDotB x) * δchi x = 0) ↔
      W1p.value z = aDotB :=
  admm_multiplier_constraint_iff_eq Ω z aDotB

private lemma lp2_mul_int' {α : Type*} [MeasurableSpace α] {μ : Measure α} (u v : Lp ℝ 2 μ) :
    Integrable (fun x ↦ u x * v x) μ := (Lp.memLp u).integrable_mul (Lp.memLp v)

private lemma gradient_eq_zero_of_notMem_tsupport {d : ℕ} {f : Euc(d) → ℝ} {x : Euc(d)}
    (hn : x ∉ tsupport f) : gradient f x = 0 := by
  change (InnerProductSpace.toDual ℝ (Euc(d))).symm (fderiv ℝ f x) = 0
  rw [fderiv_of_notMem_tsupport ℝ hn, map_zero]

private lemma integrable_spatialDiv_mul_of_hasCompactSupport {d : ℕ} {Ω : Opens (Euc(d))}
    {V : Euc(d) → Euc(d)} {φ : Euc(d) → ℝ} (hV_cd : ContDiff ℝ 1 V)
    (hV_supp : HasCompactSupport V) (hφ : Continuous φ) :
    Integrable (fun x ↦ spatialDiv V x * φ x) μDom(d, Ω) :=
  (((continuous_spatialDiv hV_cd).mul hφ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hV_supp fun x hx ↦ by
      by_contra hn; apply hx
      have hVz : ∀ᶠ y in 𝓝 x, V y = 0 := notMem_tsupport_iff_eventuallyEq.mp hn
      have hdz : fderiv ℝ V x = 0 :=
        ((hasFDerivAt_const (0 : Euc(d)) x).congr_of_eventuallyEq hVz).fderiv
      have hdm : Matrix.deformationMatrix V x = 0 := by
        rw [Matrix.deformationMatrix_def, hdz]; simp
      change spatialDiv V x * φ x = 0
      rw [spatialDiv_def, hdm, Matrix.trace_zero, zero_mul])).integrableOn

/-- Continuous adjoint ADMM split equivalence (Eqs. (34a)–(34c) → Eq. (14d)): enforcing the weak
constraint Eq. (34c) and global weak PDE Eq. (34a) collapses `z = ȧ b` in `L²(Ω)`, annihilates
`adjointAdmmCouplingEnergy`, yields the weak nonlocal fracture equation, and via Green's identity
recovers `-∇ · ((G_c ℓ / (2 c_w)) ∇(b ȧ)) + χ = 0` against smooth compactly supported tests. -/
theorem adjoint_admm_split_equivalence {Ω : Opens (Euc(d))} (A : Submodule ℝ W12(Ω))
    (mat : Euc(d) → ElastoplasticMaterial) (r : ℝ) (z : W12(Ω)) (aDotB chi : L2Dom(d, Ω))
    (hκ_meas : AEStronglyMeasurable (fun x ↦ fractureGradCoeff (mat x)) μDom(d, Ω))
    (hκ_bdd : ∃ M : ℝ, ∀ᵐ x ∂μDom(d, Ω), ‖fractureGradCoeff (mat x)‖ ≤ M)
    (hglobal : ∀ δz ∈ A, ∫ x in ↑Ω,
      ((r * (W1p.value z x - aDotB x) + chi x) * W1p.value δz x +
        fractureGradCoeff (mat x) * ⟪W1p.gradient z x, W1p.gradient δz x⟫_ℝ) = 0)
    (hmult : ∀ δchi : L2Dom(d, Ω), ∫ x in ↑Ω, (W1p.value z x - aDotB x) * δchi x = 0) :
    W1p.value z = aDotB ∧ (W1p.value z : Euc(d) → ℝ) =ᵐ[μDom(d, Ω)] aDotB ∧
      adjointAdmmCouplingEnergy Ω r z aDotB chi = 0 ∧
      (∀ δz ∈ A, ∫ x in ↑Ω, (fractureGradCoeff (mat x) *
        ⟪W1p.gradient z x, W1p.gradient δz x⟫_ℝ + chi x * W1p.value δz x) = 0) ∧
      (∀ ba : Euc(d) → ℝ, ContDiff ℝ 2 ba → HasCompactSupport ba → tsupport ba ⊆ ↑Ω →
        ContDiff ℝ 1 (fun y ↦ fractureGradCoeff (mat y)) →
        W1p.gradient z =ᵐ[μDom(d, Ω)] gradient ba →
        ∀ φ : Euc(d) → ℝ, ∀ δz ∈ A, ContDiff ℝ 2 φ →
          (W1p.value δz : Euc(d) → ℝ) =ᵐ[μDom(d, Ω)] φ →
          W1p.gradient δz =ᵐ[μDom(d, Ω)] gradient φ →
          ∫ x in ↑Ω, (-spatialDiv (fun y ↦ fractureGradCoeff (mat y) • gradient ba y) x +
            chi x) * φ x = 0) := by
  have heq : W1p.value z = aDotB := (adjointAdmm_multiplier_constraint_iff_eq Ω z aDotB).mp hmult
  subst heq
  rcases hκ_bdd with ⟨M, hM⟩
  have hgi (δz : W12(Ω)) : Integrable (fun x ↦
      fractureGradCoeff (mat x) * ⟪W1p.gradient z x, W1p.gradient δz x⟫_ℝ) μDom(d, Ω) :=
    ((Lp.memLp (W1p.gradient z)).integrable_inner (Lp.memLp (W1p.gradient δz))).bdd_mul hκ_meas hM
  have hci (δz : W12(Ω)) : Integrable (fun x ↦ chi x * W1p.value δz x) μDom(d, Ω) :=
    lp2_mul_int' chi (W1p.value δz)
  have hweak : ∀ δz ∈ A, ∫ x in ↑Ω, (fractureGradCoeff (mat x) *
      ⟪W1p.gradient z x, W1p.gradient δz x⟫_ℝ + chi x * W1p.value δz x) = 0 := fun δz hδz ↦ by
    have hg := hglobal δz hδz
    refine Eq.trans ?_ hg
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  refine ⟨rfl, EventuallyEq.rfl, adjointAdmmCouplingEnergy_self Ω r z chi, hweak,
    fun ba hba hba_supp hba_Ω hκ_cd hzg φ δz hδz hφ hδv hδg ↦ ?_⟩
  let V : Euc(d) → Euc(d) := fun y ↦ fractureGradCoeff (mat y) • gradient ba y
  have hV_cd : ContDiff ℝ 1 V := hκ_cd.smul
    ((InnerProductSpace.toDual ℝ (Euc(d))).symm.contDiff.comp (hba.fderiv_right (by norm_num)))
  have hV_ts : tsupport V ⊆ tsupport ba := closure_minimal (fun x hx ↦ by
    by_contra hn
    have h0 : gradient ba x = 0 := gradient_eq_zero_of_notMem_tsupport hn
    exact hx (by simp [V, h0])) (isClosed_tsupport ba)
  have hV_supp : HasCompactSupport V :=
    HasCompactSupport.of_support_subset_isCompact hba_supp ((subset_tsupport _).trans hV_ts)
  have hibp := setIntegral_mul_neg_spatialDiv_eq_inner_gradient (hφ.of_le one_le_two) hV_cd
    (Or.inr ⟨hV_supp, hV_ts.trans hba_Ω⟩)
  have hg_eq : ∫ x in ↑Ω, fractureGradCoeff (mat x) * ⟪W1p.gradient z x, W1p.gradient δz x⟫_ℝ =
      ∫ x in ↑Ω, ⟪gradient φ x, V x⟫_ℝ := by
    refine integral_congr_ae ((hzg.and hδg).mono fun x ⟨hzx, hδx⟩ ↦ ?_)
    dsimp only [V]
    rw [hzx, hδx, real_inner_smul_right, real_inner_comm (gradient φ x)]
  have hc_eq : ∫ x in ↑Ω, chi x * W1p.value δz x = ∫ x in ↑Ω, chi x * φ x :=
    integral_congr_ae (hδv.mono fun x hx ↦ by dsimp only; rw [hx])
  have hw := hweak δz hδz
  rw [integral_add (hgi δz) (hci δz), hg_eq, ← hibp, hc_eq] at hw
  have hi1 : Integrable (fun x ↦ φ x * (-spatialDiv V x)) μDom(d, Ω) :=
    (integrable_spatialDiv_mul_of_hasCompactSupport hV_cd hV_supp hφ.continuous).neg.congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.neg_apply]; ring)
  have hi2 : Integrable (fun x ↦ chi x * φ x) μDom(d, Ω) :=
    (hci δz).congr (hδv.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [← integral_add hi1 hi2] at hw
  refine Eq.trans ?_ hw
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)

/-- Weak recovery of Eq. (14d) (`adjointDamageRHS` with divergence flux) from Eqs. (34a)–(34c)
when the local Eq. (34b) multiplier `r (z - ȧ b) + χ` is eliminated against smooth test functions
`φ`. -/
theorem adjoint_admm_eq34b_weak_eq_eq14d {Ω : Opens (Euc(d))} (A : Submodule ℝ W12(Ω))
    (mat : Euc(d) → ElastoplasticMaterial) (r : ℝ) (z : W12(Ω)) (aDotB chi : L2Dom(d, Ω))
    (hκ_meas : AEStronglyMeasurable (fun x ↦ fractureGradCoeff (mat x)) μDom(d, Ω))
    (hκ_bdd : ∃ M : ℝ, ∀ᵐ x ∂μDom(d, Ω), ‖fractureGradCoeff (mat x)‖ ≤ M)
    (hglobal : ∀ δz ∈ A, ∫ x in ↑Ω,
      ((r * (W1p.value z x - aDotB x) + chi x) * W1p.value δz x +
        fractureGradCoeff (mat x) * ⟪W1p.gradient z x, W1p.gradient δz x⟫_ℝ) = 0)
    (hmult : ∀ δchi : L2Dom(d, Ω), ∫ x in ↑Ω, (W1p.value z x - aDotB x) * δchi x = 0)
    (doDa a aDot b q intG : Euc(d) → ℝ) (ε εp gradXi : Euc(d) → Matrix (Fin d) (Fin d) ℝ)
    (ba : Euc(d) → ℝ) (hba : ContDiff ℝ 2 ba) (hba_supp : HasCompactSupport ba)
    (hba_Ω : tsupport ba ⊆ ↑Ω) (hκ_cd : ContDiff ℝ 1 (fun y ↦ fractureGradCoeff (mat y)))
    (hzg : W1p.gradient z =ᵐ[μDom(d, Ω)] gradient ba)
    (φ : Euc(d) → ℝ) (δz : W12(Ω)) (hδz : δz ∈ A) (hφ : ContDiff ℝ 2 φ)
    (hδv : (W1p.value δz : Euc(d) → ℝ) =ᵐ[μDom(d, Ω)] φ)
    (hδg : W1p.gradient δz =ᵐ[μDom(d, Ω)] gradient φ)
    (hbase_int : Integrable (fun x ↦ adjointDamageRHS (mat x) (doDa x) (ε x) (εp x)
      (gradXi x) (q x) (a x) (aDot x) (b x) (intG x) 0 * φ x) μDom(d, Ω)) :
    ∫ x in ↑Ω, adjointDamageRHS (mat x) (doDa x) (ε x) (εp x) (gradXi x) (q x) (a x) (aDot x)
        (b x) (intG x) (r * (W1p.value z x - aDotB x) + chi x) * φ x =
      ∫ x in ↑Ω, adjointDamageRHS (mat x) (doDa x) (ε x) (εp x) (gradXi x) (q x) (a x) (aDot x)
        (b x) (intG x)
        (spatialDiv (fun y ↦ fractureGradCoeff (mat y) • gradient ba y) x) * φ x := by
  have heq_rec := adjoint_admm_split_equivalence A mat r z aDotB chi hκ_meas hκ_bdd hglobal hmult
  have heq : W1p.value z = aDotB := heq_rec.1
  have hibp := heq_rec.2.2.2.2 ba hba hba_supp hba_Ω hκ_cd hzg φ δz hδz hφ hδv hδg
  let V : Euc(d) → Euc(d) := fun y ↦ fractureGradCoeff (mat y) • gradient ba y
  have hV_cd : ContDiff ℝ 1 V := hκ_cd.smul
    ((InnerProductSpace.toDual ℝ (Euc(d))).symm.contDiff.comp (hba.fderiv_right (by norm_num)))
  have hV_ts : tsupport V ⊆ tsupport ba := closure_minimal (fun x hx ↦ by
    by_contra hn
    have h0 : gradient ba x = 0 := gradient_eq_zero_of_notMem_tsupport hn
    exact hx (by simp [V, h0])) (isClosed_tsupport ba)
  have hV_supp : HasCompactSupport V :=
    HasCompactSupport.of_support_subset_isCompact hba_supp ((subset_tsupport _).trans hV_ts)
  have hdiv_int : Integrable (fun x ↦ spatialDiv V x * φ x) μDom(d, Ω) :=
    integrable_spatialDiv_mul_of_hasCompactSupport hV_cd hV_supp hφ.continuous
  have hchi_int : Integrable (fun x ↦ chi x * φ x) μDom(d, Ω) :=
    (lp2_mul_int' chi (W1p.value δz)).congr (hδv.mono fun x hx ↦ by dsimp only; rw [hx])
  have hdiff : (∫ x in ↑Ω, chi x * φ x) = ∫ x in ↑Ω, spatialDiv V x * φ x := by
    have hadd : ∫ x in ↑Ω, (chi x * φ x - spatialDiv V x * φ x) = 0 := by
      refine Eq.trans ?_ hibp
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    rw [integral_sub hchi_int hdiv_int] at hadd; exact sub_eq_zero.mp hadd
  have hsplit (flux : Euc(d) → ℝ) (hfi : Integrable (fun x ↦ flux x * φ x) μDom(d, Ω)) :
      ∫ x in ↑Ω, adjointDamageRHS (mat x) (doDa x) (ε x) (εp x) (gradXi x) (q x) (a x) (aDot x)
          (b x) (intG x) (flux x) * φ x =
        (∫ x in ↑Ω, adjointDamageRHS (mat x) (doDa x) (ε x) (εp x) (gradXi x) (q x) (a x) (aDot x)
          (b x) (intG x) 0 * φ x) - ∫ x in ↑Ω, flux x * φ x := by
    rw [← integral_sub hbase_int hfi]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; simp only [adjointDamageRHS_def]; ring)
  have hlhs_eq : (fun x ↦ adjointDamageRHS (mat x) (doDa x) (ε x) (εp x) (gradXi x) (q x) (a x)
      (aDot x) (b x) (intG x) (r * (W1p.value z x - aDotB x) + chi x) * φ x) =
      fun x ↦ adjointDamageRHS (mat x) (doDa x) (ε x) (εp x) (gradXi x) (q x) (a x) (aDot x)
        (b x) (intG x) (chi x) * φ x := by
    funext x; rw [heq, sub_self, mul_zero, zero_add]
  rw [hlhs_eq, hsplit _ hchi_int, hsplit _ hdiv_int, hdiff]

end ContinuousAdjointADMM

/-! ### 3. Appendix B Regularized Minimization, Saddle-Point Split, and Errata (Eqs. (75)–(83)) -/
section AppendixBMinimizationAndErrata

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Repaired quadratic damage stiffness multiplying `z = b ȧ` in Appendix B (including the
damage-hardening second derivative `G_c / (4 c_w ℓ) w^{a''}`). -/
noncomputable def adjointDamageQuadStiff (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ)
    (q a intG : ℝ) : ℝ :=
  elasticEnergyDeriv2Damage p ε εp a +
    (p.toughness / (4 * p.cw * p.lengthScale)) * damageHardeningDeriv2 p.damageLinearWeight +
    degradationDeriv2 p.residualStiffness * (plasticPotential p q + intG)

theorem adjointDamageQuadStiff_def (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ)
    (q a intG : ℝ) : adjointDamageQuadStiff p ε εp q a intG =
      elasticEnergyDeriv2Damage p ε εp a +
        (p.toughness / (4 * p.cw * p.lengthScale)) * damageHardeningDeriv2 p.damageLinearWeight +
        degradationDeriv2 p.residualStiffness * (plasticPotential p q + intG) := by rfl

/-- Literal Appendix B Eqs. (77), (79), (80), (82), (83) quadratic stiffness omitting
`w^{a''}`. -/
noncomputable def adjointDamageQuadStiffLiteral (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ)
    (q a intG : ℝ) : ℝ :=
  elasticEnergyDeriv2Damage p ε εp a +
    degradationDeriv2 p.residualStiffness * (plasticPotential p q + intG)

theorem adjointDamageQuadStiffLiteral_def (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ)
    (q a intG : ℝ) : adjointDamageQuadStiffLiteral p ε εp q a intG =
      elasticEnergyDeriv2Damage p ε εp a +
        degradationDeriv2 p.residualStiffness * (plasticPotential p q + intG) := by rfl

/-- Nonnegativity of `adjointDamageQuadStiff` for physical materials and nonnegative states. -/
theorem adjointDamageQuadStiff_nonneg {p : ElastoplasticMaterial} (hp : p.IsPhysical)
    (ε εp : Matrix ι ι ℝ) {q : ℝ} (hq : 0 ≤ q) (a : ℝ) {intG : ℝ} (hg : 0 ≤ intG) :
    0 ≤ adjointDamageQuadStiff p ε εp q a intG := by
  rcases p.isPhysical_iff.mp hp with
    ⟨_, hK, hμ, hy, hep0, hn, _, _, hgc, hell, hcw, hd1, _, _, hw11⟩
  have hel := elasticEnergyDeriv2Damage_nonneg hK.le hμ.le hd1.le ε εp a
  have hdw : 0 ≤ damageHardeningDeriv2 p.damageLinearWeight := by
    rw [damageHardeningDeriv2_def]; linarith
  have hdd := (show 0 ≤ degradationDeriv2 p.residualStiffness by
    rw [degradationDeriv2_def]; linarith)
  have hwp : 0 ≤ plasticPotential p q := by
    rw [plasticPotential_def]
    exact mul_nonneg hy.le (add_nonneg hq (mul_nonneg (div_nonneg (mul_nonneg hn.le hep0.le)
      (by linarith)) (Real.rpow_nonneg (div_nonneg hq hep0.le) _)))
  rw [adjointDamageQuadStiff_def]; positivity

/-- Pointwise local energy density in Eq. (79) `I[z]` before integrating the gradient term. -/
noncomputable def appBMinLocalDensity (dt psi2 momNext src quadK z : ℝ) : ℝ :=
  (1 / (2 * dt * psi2)) * (momNext - psi2 * z) ^ 2 + src * z + (quadK / 2) * z ^ 2

theorem appBMinLocalDensity_def (dt psi2 momNext src quadK z : ℝ) :
    appBMinLocalDensity dt psi2 momNext src quadK z =
      (1 / (2 * dt * psi2)) * (momNext - psi2 * z) ^ 2 + src * z + (quadK / 2) * z ^ 2 := by rfl

/-- Strong convexity of `appBMinLocalDensity` with strictly positive modulus `ψ̄*'' / Δt + quadK`
when `Δt > 0`, `ψ̄*'' > 0`, and `quadK ≥ 0`. -/
theorem strongConvexOn_appBMinLocalDensity {dt psi2 quadK : ℝ} (hdt : 0 < dt) (hpsi : 0 < psi2)
    (hk : 0 ≤ quadK) (momNext src : ℝ) :
    0 < psi2 / dt + quadK ∧
      StrongConvexOn univ (psi2 / dt + quadK) (appBMinLocalDensity dt psi2 momNext src quadK) := by
  refine ⟨by positivity, ?_⟩
  rw [strongConvexOn_iff_convex]
  have haff : (fun z : ℝ ↦ appBMinLocalDensity dt psi2 momNext src quadK z -
        (psi2 / dt + quadK) / 2 * ‖z‖ ^ 2) =
      fun z ↦ (src - momNext / dt) * z + momNext ^ 2 / (2 * dt * psi2) := funext fun z ↦ by
    rw [Real.norm_eq_abs, sq_abs, appBMinLocalDensity_def]
    field_simp [hdt.ne', hpsi.ne']; ring
  rw [haff]; refine ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ le_of_eq ?_⟩
  simp only [smul_eq_mul]; nth_rw 1 [← one_mul (momNext ^ 2 / (2 * dt * psi2)), ← huv]; ring

/-- Derivative of `appBMinLocalDensity` with respect to `z`. -/
theorem hasDerivAt_appBMinLocalDensity {dt psi2 : ℝ} (hdt : dt ≠ 0) (hpsi : psi2 ≠ 0)
    (momNext src quadK z : ℝ) :
    HasDerivAt (appBMinLocalDensity dt psi2 momNext src quadK)
      ((psi2 * z - momNext) / dt + src + quadK * z) z := by
  have hd1 := (((hasDerivAt_id' z).const_mul psi2).const_sub momNext).pow 2
  have hd2 := ((hasDerivAt_id' z).const_mul src).add (((hasDerivAt_pow 2 z).const_mul (quadK / 2)))
  have htot := (hd1.const_mul (1 / (2 * dt * psi2))).add hd2
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    dsimp; rw [appBMinLocalDensity_def]; ring)).congr_deriv ?_
  dsimp; field_simp [hdt, hpsi]; ring

/-- Literal Eq. (80) saddle-point integrand keeping the local terms in `z` instead of `ζ`. -/
noncomputable def appBSaddleIntegrandLiteral (dt psi2 momNext src quadK kappaGrad r z : ℝ)
    {d : ℕ} (gradZ : Euc(d)) (zeta chi : ℝ) : ℝ :=
  appBMinLocalDensity dt psi2 momNext src quadK z + (kappaGrad / 2) * ‖gradZ‖ ^ 2 +
    chi * (z - zeta) + (r / 2) * (z - zeta) ^ 2

theorem appBSaddleIntegrandLiteral_def (dt psi2 momNext src quadK kappaGrad r z : ℝ)
    {d : ℕ} (gradZ : Euc(d)) (zeta chi : ℝ) :
    appBSaddleIntegrandLiteral dt psi2 momNext src quadK kappaGrad r z gradZ zeta chi =
      appBMinLocalDensity dt psi2 momNext src quadK z + (kappaGrad / 2) * ‖gradZ‖ ^ 2 +
        chi * (z - zeta) + (r / 2) * (z - zeta) ^ 2 := by rfl

/-- Repaired Eq. (80) saddle-point integrand splitting the local terms into the auxiliary field `ζ`
while retaining only the gradient energy `(κ/2) ‖∇z‖²` in `z`. -/
noncomputable def appBSaddleIntegrandRepaired (dt psi2 momNext src quadK kappaGrad r z : ℝ)
    {d : ℕ} (gradZ : Euc(d)) (zeta chi : ℝ) : ℝ :=
  appBMinLocalDensity dt psi2 momNext src quadK zeta + (kappaGrad / 2) * ‖gradZ‖ ^ 2 +
    chi * (z - zeta) + (r / 2) * (z - zeta) ^ 2

theorem appBSaddleIntegrandRepaired_def (dt psi2 momNext src quadK kappaGrad r z : ℝ)
    {d : ℕ} (gradZ : Euc(d)) (zeta chi : ℝ) :
    appBSaddleIntegrandRepaired dt psi2 momNext src quadK kappaGrad r z gradZ zeta chi =
      appBMinLocalDensity dt psi2 momNext src quadK zeta + (kappaGrad / 2) * ‖gradZ‖ ^ 2 +
        chi * (z - zeta) + (r / 2) * (z - zeta) ^ 2 := by rfl

/-- Derivative of literal `appBSaddleIntegrandLiteral` wrt `ζ` loses all local reaction terms and
collapses to `-(r * (z - ζ) + χ)`. -/
theorem hasDerivAt_appBSaddleIntegrandLiteral_zeta (dt psi2 momNext src quadK kappaGrad r z : ℝ)
    {d : ℕ} (gradZ : Euc(d)) (zeta chi : ℝ) :
    HasDerivAt (fun ζ' ↦ appBSaddleIntegrandLiteral dt psi2 momNext src quadK kappaGrad r z gradZ
        ζ' chi) (-(r * (z - zeta) + chi)) zeta := by
  have hd1 := ((hasDerivAt_id' zeta).const_sub z).const_mul chi
  have hd2 := (((hasDerivAt_id' zeta).const_sub z).pow 2).const_mul (r / 2)
  have hconst := (hd1.add hd2).const_add
    (appBMinLocalDensity dt psi2 momNext src quadK z + (kappaGrad / 2) * ‖gradZ‖ ^ 2)
  refine (hconst.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
  · rw [appBSaddleIntegrandLiteral_def]; dsimp; ring
  · dsimp; ring

/-- Derivative of repaired `appBSaddleIntegrandRepaired` wrt `ζ` equals
`(ψ̄*'' ζ - P^{n+1})/Δt + src + quadK * ζ - r * (z - ζ) - χ`. -/
theorem hasDerivAt_appBSaddleIntegrandRepaired_zeta {dt psi2 : ℝ} (hdt : dt ≠ 0)
    (hpsi : psi2 ≠ 0) (momNext src quadK kappaGrad r z : ℝ) {d : ℕ} (gradZ : Euc(d))
    (zeta chi : ℝ) :
    HasDerivAt (fun ζ' ↦ appBSaddleIntegrandRepaired dt psi2 momNext src quadK kappaGrad r z gradZ
          ζ' chi)
        ((psi2 * zeta - momNext) / dt + src + quadK * zeta - r * (z - zeta) - chi) zeta := by
  have hd_loc := hasDerivAt_appBMinLocalDensity hdt hpsi momNext src quadK zeta
  have hd1 := ((hasDerivAt_id' zeta).const_sub z).const_mul chi
  have hd2 := (((hasDerivAt_id' zeta).const_sub z).pow 2).const_mul (r / 2)
  have htot := hd_loc.add ((hd1.add hd2).const_add ((kappaGrad / 2) * ‖gradZ‖ ^ 2))
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
  · rw [appBSaddleIntegrandRepaired_def]; dsimp; ring
  · dsimp; ring

/-- Vanishing of the `ζ`-derivative of `appBSaddleIntegrandRepaired` holds iff the active
repaired Eq. (82) local ADMM update holds. -/
theorem appBSaddleIntegrandRepaired_zeta_stationary_iff (dt psi2 momNext src quadK r z zeta chi :
    ℝ) : ((psi2 * zeta - momNext) / dt + src + quadK * zeta - r * (z - zeta) - chi = 0) ↔
      (momNext - psi2 * zeta) / dt = src + quadK * zeta - r * (z - zeta) - chi := by
  have hsub : (psi2 * zeta - momNext) / dt = -((momNext - psi2 * zeta) / dt) := by ring
  constructor <;> intro h <;> linarith

/-- Literal Eq. (77) inactive equation on `Ω_{ȧ_n = 0}` (`(b^n D_a^n - P^{n+1}) / Δt = src`). -/
def appBInactiveEulerLiteral (dt momNext bDaCurr src : ℝ) : Prop :=
  (bDaCurr - momNext) / dt = src

/-- Repaired Eq. (77) inactive equation on `Ω_{ȧ_n = 0}` (`(P^{n+1} - b^n D_a^n) / Δt = src`),
consistent with forward-Euler differentiation and Eqs. (82)–(83). -/
def appBInactiveEulerRepaired (dt momNext bDaCurr src : ℝ) : Prop :=
  (momNext - bDaCurr) / dt = src

theorem appBInactiveEulerLiteral_iff (dt momNext bDaCurr src : ℝ) :
    appBInactiveEulerLiteral dt momNext bDaCurr src ↔ (bDaCurr - momNext) / dt = src := Iff.rfl

theorem appBInactiveEulerRepaired_iff (dt momNext bDaCurr src : ℝ) :
    appBInactiveEulerRepaired dt momNext bDaCurr src ↔ (momNext - bDaCurr) / dt = src := Iff.rfl

/-- Concrete `table1Material` counterexamples and repairs for all four Appendix B / Eq. (77)–(83)
discrepancies: missing `w^{a''}` stiffness (`3 / 8000 ≠ 0`), reversed `Ω_{ȧ_n = 0}` sign (`2 ≠ 0`),
and unsplit `z`-vs-`ζ` saddle-point Lagrangian (`∂_ζ L_lit = -1 ≠ 0` at a valid repaired
Eq. (82) point). -/
theorem appB_errata_counterexamples_and_repairs :
    let p := table1Material
    adjointDamageQuadStiff p (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 0 0 -
      adjointDamageQuadStiffLiteral p (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 0 0 = 3 / 8000 ∧
      (3 / 8000 : ℝ) ≠ 0 ∧
      (appBInactiveEulerLiteral 1 1 2 1 ∧ appBInactiveEulerRepaired 1 1 0 1 ∧
        (2 : ℝ) ≠ 0) ∧
      (∃ (z zeta chi : ℝ),
        HasDerivAt (fun ζ' ↦ appBSaddleIntegrandRepaired 1 1 0 0 0 0 1 z
            (0 : EuclideanSpace ℝ (Fin 3)) ζ' chi) 0 zeta ∧
        HasDerivAt (fun ζ' ↦ appBSaddleIntegrandLiteral 1 1 0 0 0 0 1 z
            (0 : EuclideanSpace ℝ (Fin 3)) ζ' chi) (-1) zeta ∧
        (-1 : ℝ) ≠ 0) := by
  intro p
  have hstiff : adjointDamageQuadStiff p (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 0 0 -
      adjointDamageQuadStiffLiteral p (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 0 0 = 3 / 8000 := by
    rw [adjointDamageQuadStiff_def, adjointDamageQuadStiffLiteral_def, damageHardeningDeriv2_def]
    simp only [p, table1Material_toughness, table1Material_cw, table1Material_lengthScale,
      table1Material_damageLinearWeight]
    norm_num
  refine ⟨hstiff, by norm_num, ⟨by rw [appBInactiveEulerLiteral_iff]; norm_num,
    by rw [appBInactiveEulerRepaired_iff]; norm_num, by norm_num⟩, ?_⟩
  refine ⟨1, 1, 1, ?_, ?_, by norm_num⟩
  · simpa using (hasDerivAt_appBSaddleIntegrandRepaired_zeta one_ne_zero one_ne_zero 0 0 0 0 1 1
      (0 : EuclideanSpace ℝ (Fin 3)) 1 1).congr_deriv (by norm_num)
  · simpa using (hasDerivAt_appBSaddleIntegrandLiteral_zeta 1 1 0 0 0 0 1 1
      (0 : EuclideanSpace ℝ (Fin 3)) 1 1).congr_deriv (by norm_num)

/-- Global Eq. (80) repaired saddle-point Lagrangian functional wrt `z ∈ W^{1,2}(Ω)` at fixed
auxiliary field `ζ` and multiplier `χ`, reusing `appBMinLocalDensity` for the `ζ`-local energy. -/
noncomputable def appBSaddleGlobalEnergy {d : ℕ} (Ω : Opens (Euc(d))) (dt psi2 : ℝ)
    (momNext src quadK : Euc(d) → ℝ) (kappaGrad r : ℝ) (z : W12(Ω))
    (zeta chi : L2Dom(d, Ω)) : ℝ :=
  (∫ x in ↑Ω, appBMinLocalDensity dt psi2 (momNext x) (src x) (quadK x) (zeta x)) +
    (kappaGrad / 2) * ‖W1p.gradient z‖ ^ 2 + adjointAdmmCouplingEnergy Ω r z zeta chi

theorem appBSaddleGlobalEnergy_def {d : ℕ} (Ω : Opens (Euc(d))) (dt psi2 : ℝ)
    (momNext src quadK : Euc(d) → ℝ) (kappaGrad r : ℝ) (z : W12(Ω))
    (zeta chi : L2Dom(d, Ω)) :
    appBSaddleGlobalEnergy Ω dt psi2 momNext src quadK kappaGrad r z zeta chi =
      (∫ x in ↑Ω, appBMinLocalDensity dt psi2 (momNext x) (src x) (quadK x) (zeta x)) +
        (kappaGrad / 2) * ‖W1p.gradient z‖ ^ 2 + adjointAdmmCouplingEnergy Ω r z zeta chi := by rfl

/-- Fréchet derivative of `appBSaddleGlobalEnergy` wrt `z ∈ W^{1,2}(Ω)` and its weak Eq. (81a)
integral representation. -/
theorem hasFDerivAt_appBSaddleGlobalEnergy_z {d : ℕ} (Ω : Opens (Euc(d))) (dt psi2 : ℝ)
    (momNext src quadK : Euc(d) → ℝ) (kappaGrad r : ℝ) (z : W12(Ω))
    (zeta chi : L2Dom(d, Ω)) :
    HasFDerivAt (fun z' ↦ appBSaddleGlobalEnergy Ω dt psi2 momNext src quadK kappaGrad r z'
        zeta chi) (augmentedDamageGlobalEnergyFDerivA Ω (2 * kappaGrad) 1 1 r z zeta chi) z ∧
      ∀ δz : W12(Ω),
        augmentedDamageGlobalEnergyFDerivA Ω (2 * kappaGrad) 1 1 r z zeta chi δz =
          ∫ x in ↑Ω, ((r * (W1p.value z x - zeta x) + chi x) * W1p.value δz x +
            kappaGrad * ⟪W1p.gradient z x, W1p.gradient δz x⟫_ℝ) := by
  have heq : (fun z' ↦ appBSaddleGlobalEnergy Ω dt psi2 momNext src quadK kappaGrad r z'
        zeta chi) =
      fun z' ↦ (∫ x in ↑Ω, appBMinLocalDensity dt psi2 (momNext x) (src x) (quadK x) (zeta x)) +
        augmentedDamageGlobalEnergy Ω (2 * kappaGrad) 1 1 r z' zeta chi := funext fun z' ↦ by
    rw [appBSaddleGlobalEnergy_def, augmentedDamageGlobalEnergy_def,
      adjointAdmmCouplingEnergy_def, admmCouplingEnergy_def, integral_const_mul,
      W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hcoeff : (2 * kappaGrad) * 1 / (4 * 1) = kappaGrad / 2 := by ring
    rw [hcoeff]; ring
  refine ⟨heq ▸ (hasFDerivAt_augmentedDamageGlobalEnergy_a Ω (2 * kappaGrad) 1 1 r z zeta
      chi).const_add _, fun δz ↦ ?_⟩
  rw [augmentedDamageGlobalEnergyFDerivA_apply Ω one_ne_zero r z zeta chi δz]
  refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
  dsimp only
  have hcoeff : (2 * kappaGrad) * 1 / (2 * 1) = kappaGrad := by ring
  rw [hcoeff]; ring

end AppendixBMinimizationAndErrata

end Papers.arxiv_2207_09678
