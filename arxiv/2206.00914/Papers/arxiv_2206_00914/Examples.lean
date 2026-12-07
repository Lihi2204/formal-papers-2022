module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felisia Angela Chiarello, Andrea Tosin,
   "Macroscopic limits of non-local kinetic descriptions of vehicular traffic", arXiv:2206.00914
   (v1), https://arxiv.org/abs/2206.00914, DOI: https://doi.org/10.3934/krm.2022038. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00914.OptimalSpeed
public import Papers.arxiv_2206_00914.FollowTheLeader
public import Papers.arxiv_2206_00914.FollowTheLeaderARZ
public import Papers.arxiv_2206_00914.GeneralisedFTL
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Concrete Models, Analytical Remarks, and Non-Vacuity Witnesses

This module formalizes the concrete model families, analytical identities, and joint
non-vacuity checks from Sections 4 and 5 (`sect:gen_FTL`, `sect:numerics`) of Chiarello and Tosin:
1. The reference generalised FTL headway interaction family
   `Ψ_λ(s) = λ s / (1 + λ s^α)^β` (`α, β > 0`, `sect:gen_FTL`), its `α = β = 1` equivalence
   `Ψ_λ(s) = 1 - 1 / (1 + λ s)` (`eq:V2`), and its explicit derivative, Jacobian, inverse, and
   cutoff strong-to-weak change-of-variables instantiation (`eq:Q.cutoff`–`eq:Q.cutoff-weak`).
2. The triangular forward-looking kernel `B(y) = (1 - y / η) χ_{[0, η]}(y)` (`sect:numerics`),
   verifying `IsForwardLookingKernel B η 1`, `ℬ₀ = η / 2`, and `ℬ₁ = η² / 6`.
3. The Bando-type optimal speed `𝒱₁(ρ) = tanh(1 / (1 + ρ)) / tanh(1)` (`eq:V1`), verifying
   `IsOptimalSpeed` (`ass:V`) and strict anti-monotonicity on `[0, ∞)` (Remark 2.2).
4. The finite-`ε` momentum relaxation balance identity of Section 5.1 (`sect:numerics`) derived
   directly from the scaled optimal-speed kinetic PDE (`eq:kinetic.strong.eps-1st.ord`), plus a
   non-degenerate witness.
5. The headway speed `𝒱₂(s) = s / (1 + s)` (`eq:V2`) and its density form
   `𝒱₂(ℓ₀ / ρ) = ℓ₀ / (ρ + ℓ₀)` under `s = ℓ₀ / ρ` (Remark 5.1).
6. Joint non-vacuity witnesses on non-degenerate, non-monokinetic velocity and headway
   distributions, plus the counterexample to the `∫₀¹` domain typo in `eq:feps-balance.laws-s`.

## Main declarations

- `genFTLRefInteraction`, `genFTLRefInteraction_isGeneralisedFTLInteraction`: Reference family
  `Ψ_λ(s) = λ s / (1 + λ s^α)^β` satisfies Standing Assumption 4.1 (`ass:Psi`).
- `genFTLRefDeriv`, `genFTLRefJac`, `genFTLRefInvS`,
  `genFTLRefInteraction_integral_mul_cutoff_eq_weak`: Explicit cutoff change-of-variables
  instantiation for `Ψ_λ(s) = λ s / (1 + λ s)` (`0 < λ ≤ 1`).
- `triangularKernel`, `triangularKernel_isForwardLookingKernel`, `triangularKernel_kernelMass`,
  `triangularKernel_kernelFirstMoment`: Triangular forward-looking kernel (`sect:numerics`).
- `bandoOptimalSpeed`, `bandoOptimalSpeed_isOptimalSpeed`, `bandoOptimalSpeed_strictAntiOn`:
  Bando-type optimal speed (`eq:V1`).
- `ovScaledMomentumBalance`: Finite-`ε` momentum balance equation (`sect:numerics`) derived
  from the scaled kinetic PDE.
- `headwaySpeed`, `headwaySpeed_reciprocity_eq`, `headwayDensitySpeed_isOptimalSpeed`:
  Headway speed (`eq:V2`) and Remark 5.1 reciprocity comparison.
- `nonMonokineticVelDist_moments`, `nonMonokineticHeadwayDist_moments`: Non-vacuity witnesses on
  non-degenerate, non-monokinetic velocity and headway distributions.
- `erratum_eq_feps_balance_laws_s_counterexample`: Disproof of the `∫₀¹` headway integration
  limits printed in `eq:feps-balance.laws-s`.

## Source correspondence

- `CfTa-kinetic_nonlocal.tex` (`arXiv:2206.00914v2`), Sections 4–5:
  `ass:Psi`, `eq:Q.cutoff`, `eq:Q.cutoff-weak`, `eq:V1`, `eq:V2`, `eq:feps-balance.laws-s`,
  `sect:numerics`.

## Formalization notes

- `erratum_eq_feps_balance_laws_s_counterexample` exhibits a positive headway density supported on
  `(1, 2]` whose `∫₀¹` moments vanish while `headwayDensity` and `headwayFirstMoment` are strictly
  positive (`eq:feps-balance.laws-s`, `CfTa-kinetic_nonlocal.tex:505-516`).
-/

@[expose] public section

namespace Papers.arxiv_2206_00914

open MeasureTheory Set Filter
open scoped Topology

/-! ### Reference Generalised FTL Interaction Family (`sect:gen_FTL`, `eq:V2`) -/

/-- Reference generalised FTL headway interaction family
`Ψ_λ(s) = λ s / (1 + λ s^α)^β` (`sect:gen_FTL`). -/
noncomputable def genFTLRefInteraction (α β lam s : ℝ) : ℝ :=
  lam * s / (1 + lam * s ^ α) ^ β

lemma genFTLRefInteraction_def (α β lam s : ℝ) :
    genFTLRefInteraction α β lam s = lam * s / (1 + lam * s ^ α) ^ β := rfl

/-- Equivalent form `Ψ_λ(s) = 1 - 1 / (1 + λ s)` for `α = β = 1` (`sect:gen_FTL`, `eq:V2`). -/
theorem genFTLRefInteraction_eq_one_sub {lam s : ℝ} (h : 1 + lam * s ≠ 0) :
    genFTLRefInteraction 1 1 lam s = 1 - 1 / (1 + lam * s) := by
  rw [genFTLRefInteraction_def, Real.rpow_one, Real.rpow_one]
  field_simp [h]
  ring

/-- For every `α, β > 0`, the reference family `Ψ_λ(s) = λ s / (1 + λ s^α)^β` satisfies Standing
Assumption 4.1 (`ass:Psi`) with uniform bound `C = 1`. -/
theorem genFTLRefInteraction_isGeneralisedFTLInteraction {α β : ℝ} (_hα : 0 < α) (hβ : 0 < β) :
    IsGeneralisedFTLInteraction (genFTLRefInteraction α β) := by
  refine ⟨fun lam s ↦ 1 / (1 + lam * s ^ α) ^ β, 1, zero_lt_one, ?_, ?_, ?_⟩
  · intro lam s _ _
    rw [genFTLRefInteraction_def]
    ring
  · intro lam s hlam hs
    have hpow_nn : 0 ≤ s ^ α := Real.rpow_nonneg hs α
    have hbase_ge : 1 ≤ 1 + lam * s ^ α := by nlinarith
    have hbase_pos : 0 < 1 + lam * s ^ α := by linarith
    have hrpow_ge : 1 ≤ (1 + lam * s ^ α) ^ β := Real.one_le_rpow hbase_ge hβ.le
    have hrpow_pos : 0 < (1 + lam * s ^ α) ^ β := by linarith
    refine ⟨div_nonneg zero_le_one hrpow_pos.le, ?_⟩
    rw [div_le_one hrpow_pos]
    exact hrpow_ge
  · intro s _
    have hcont_base : Continuous (fun lam : ℝ ↦ 1 + lam * s ^ α) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hbase_pos : 0 < 1 + (0 : ℝ) * s ^ α := by simp
    have hcont : ContinuousAt (fun lam : ℝ ↦ 1 / (1 + lam * s ^ α) ^ β) 0 := by
      refine ContinuousAt.div continuousAt_const ?_ ?_
      · exact ContinuousAt.rpow_const hcont_base.continuousAt (Or.inl hbase_pos.ne')
      · simp [Real.one_rpow]
    simpa [Real.one_rpow] using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto

/-! ### Triangular Interaction Kernel (`sect:numerics`) -/

/-- Triangular forward-looking interaction kernel `B(y) = (1 - y / η) χ_{[0, η]}(y)`
(`sect:numerics`). -/
noncomputable def triangularKernel (η y : ℝ) : ℝ :=
  if y ∈ Icc (0 : ℝ) η then 1 - y / η else 0

lemma triangularKernel_def (η y : ℝ) :
    triangularKernel η y = if y ∈ Icc (0 : ℝ) η then 1 - y / η else 0 := rfl

/-- For every `η > 0`, `triangularKernel η` satisfies Standing Assumption 2.1 (`ass:B`) with
upper bound `M_B = 1` and peak `B(0) = 1`. -/
theorem triangularKernel_isForwardLookingKernel {η : ℝ} (hη : 0 < η) :
    IsForwardLookingKernel (triangularKernel η) η 1 ∧ triangularKernel η 0 = 1 := by
  refine ⟨⟨hη, zero_le_one, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have h_eq : triangularKernel η = (Icc (0 : ℝ) η).indicator (fun y ↦ 1 - y / η) := by
      ext y
      simp [triangularKernel_def, Set.indicator]
    rw [h_eq]
    exact (measurable_const.sub (measurable_id.div_const η)).indicator measurableSet_Icc
  · intro y
    rw [triangularKernel_def]
    split_ifs with hy
    · have hdiv : y / η ≤ 1 := (div_le_one hη).mpr hy.2
      linarith
    · exact le_rfl
  · intro y hy
    simp [triangularKernel_def, hy]
  · intro y
    rw [triangularKernel_def]
    split_ifs with hy
    · have hdiv : 0 ≤ y / η := div_nonneg hy.1 hη.le
      linarith
    · exact zero_le_one
  · simp [triangularKernel_def, hη.le]

/-- Zeroth spatial moment of the triangular kernel: `ℬ₀ = η / 2` (`sect:numerics`). -/
theorem triangularKernel_kernelMass {η : ℝ} (hη : 0 < η) :
    kernelMass (triangularKernel η) = η / 2 := by
  rw [kernelMass_def]
  have h_eq : triangularKernel η = (Icc (0 : ℝ) η).indicator (fun y ↦ 1 - y / η) := by
    ext y; simp [triangularKernel_def, Set.indicator]
  rw [h_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hη.le]
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 η := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun y : ℝ ↦ y / η) volume 0 η :=
    (continuous_id.div_const η).intervalIntegrable 0 η
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_div, integral_id]
  simp only [sub_zero, smul_eq_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  field_simp [hη.ne']
  ring

/-- First spatial moment of the triangular kernel: `ℬ₁ = η² / 6` (`sect:numerics`). -/
theorem triangularKernel_kernelFirstMoment {η : ℝ} (hη : 0 < η) :
    kernelFirstMoment (triangularKernel η) = η ^ 2 / 6 := by
  rw [kernelFirstMoment_def]
  have h_eq : (fun y ↦ y * triangularKernel η y) =
      (Icc (0 : ℝ) η).indicator (fun y ↦ y - y ^ 2 / η) := by
    ext y
    by_cases hy : y ∈ Icc (0 : ℝ) η
    · simp only [triangularKernel_def, hy, ↓reduceIte, Set.indicator_of_mem]
      ring
    · simp [triangularKernel_def, hy]
  rw [h_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hη.le]
  have h1 : IntervalIntegrable (fun y : ℝ ↦ y) volume 0 η := continuous_id.intervalIntegrable 0 η
  have h2 : IntervalIntegrable (fun y : ℝ ↦ y ^ 2 / η) volume 0 η :=
    ((continuous_pow 2).div_const η).intervalIntegrable 0 η
  rw [intervalIntegral.integral_sub h1 h2, integral_id, intervalIntegral.integral_div,
    integral_pow]
  norm_num
  field_simp [hη.ne']
  ring

/-! ### Explicit Cutoff Change of Variables for `Ψ_λ(s) = λ s / (1 + λ s)` (`eq:Q.cutoff`) -/

/-- Derivative `Ψ_λ'(w) = λ / (1 + λ w)²` of the reference generalised FTL interaction
`Ψ_λ(w) = λ w / (1 + λ w)` (`α = β = 1`, `eq:V2`, `eq:Q.cutoff`). -/
noncomputable def genFTLRefDeriv (lam w : ℝ) : ℝ :=
  lam / (1 + lam * w) ^ 2

lemma genFTLRefDeriv_def (lam w : ℝ) :
    genFTLRefDeriv lam w = lam / (1 + lam * w) ^ 2 := rfl

/-- Jacobian modulus `J(w) = |1 - Ψ_λ'(w)|` for the reference generalised FTL interaction
(`α = β = 1`, `eq:Q.cutoff`). -/
noncomputable def genFTLRefJac (lam w : ℝ) : ℝ :=
  |1 - genFTLRefDeriv lam w|

lemma genFTLRefJac_def (lam w : ℝ) :
    genFTLRefJac lam w = |1 - genFTLRefDeriv lam w| := rfl

/-- Explicit inverse pre-interaction headway `'s = genFTLRefInvS lam s s_*` solving
`'s - Ψ_λ('s) = s - Ψ_λ(s_*)` for `Ψ_λ(w) = λ w / (1 + λ w)` (`eq:Q.cutoff`):
the positive root `(-b + √(b² + 4 λ u)) / (2 λ)` of `λ w² + b w - u = 0` with
`u := s - Ψ_λ(s_*)` and `b := 1 - λ - λ u` when `u > 0`, and `0` otherwise. -/
noncomputable def genFTLRefInvS (lam s sStar : ℝ) : ℝ :=
  let u := s - genFTLRefInteraction 1 1 lam sStar
  let b := 1 - lam - lam * u
  if 0 < u then (-b + Real.sqrt (b ^ 2 + 4 * lam * u)) / (2 * lam) else 0

lemma genFTLRefInvS_def (lam s sStar : ℝ) :
    genFTLRefInvS lam s sStar =
      let u := s - genFTLRefInteraction 1 1 lam sStar
      let b := 1 - lam - lam * u
      if 0 < u then (-b + Real.sqrt (b ^ 2 + 4 * lam * u)) / (2 * lam) else 0 := rfl

/-- Derivative of `genFTLRefInteraction 1 1 lam` on `Ioi (0 : ℝ)` for `λ > 0`. -/
theorem genFTLRefInteraction_hasDerivWithinAt {lam w : ℝ} (hlam0 : 0 < lam)
    (hw : w ∈ Ioi (0 : ℝ)) :
    HasDerivWithinAt (genFTLRefInteraction 1 1 lam) (genFTLRefDeriv lam w) (Ioi (0 : ℝ)) w := by
  have hfun : genFTLRefInteraction 1 1 lam = fun y ↦ (lam * y) / (1 + lam * y) := by
    ext y
    rw [genFTLRefInteraction_def, Real.rpow_one, Real.rpow_one]
  rw [hfun]
  have hc : HasDerivWithinAt (fun y : ℝ ↦ lam * y) lam (Ioi (0 : ℝ)) w := by
    simpa [mul_one] using (hasDerivWithinAt_id w (Ioi (0 : ℝ))).const_mul lam
  have hd : HasDerivWithinAt (fun y : ℝ ↦ 1 + lam * y) lam (Ioi (0 : ℝ)) w :=
    hc.const_add 1
  have hw0 : 0 < w := hw
  have hden : 1 + lam * w ≠ 0 := by nlinarith
  convert hc.div hd hden using 1
  rw [genFTLRefDeriv_def]
  ring

/-- Positivity of the Jacobian factor `1 - Ψ_λ'(w) > 0` on `(0, ∞)` for `0 < λ ≤ 1`. -/
theorem one_sub_genFTLRefDeriv_pos {lam w : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hw : w ∈ Ioi (0 : ℝ)) :
    0 < 1 - genFTLRefDeriv lam w := by
  have hw0 : 0 < w := hw
  have hgt : 1 < 1 + lam * w := by nlinarith
  have hsq : 1 < (1 + lam * w) ^ 2 := by nlinarith
  have hlt : genFTLRefDeriv lam w < 1 := by
    rw [genFTLRefDeriv_def, div_lt_one (by linarith)]
    linarith
  linarith

/-- Left inverse property `genFTLRefInvS lam (s + Ψ_λ(s_*) - Ψ_λ(w)) s_* = w` for `w > 0`
and `0 < λ ≤ 1` (`hinv_left`). -/
theorem genFTLRefInvS_left {lam sStar w : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hw : w ∈ Ioi (0 : ℝ)) :
    genFTLRefInvS lam (genFTLDirectHeadway (genFTLRefInteraction 1 1 lam) w sStar) sStar = w := by
  have hw0 : 0 < w := hw
  have hden : 0 < 1 + lam * w := by nlinarith
  rw [genFTLRefInvS_def]
  dsimp only
  set u := genFTLDirectHeadway (genFTLRefInteraction 1 1 lam) w sStar -
    genFTLRefInteraction 1 1 lam sStar
  set b := 1 - lam - lam * u
  have hu_eq : u = w - genFTLRefInteraction 1 1 lam w := by
    dsimp only [u]
    rw [genFTLDirectHeadway_apply]
    ring
  have hu_frac : u = (lam * w ^ 2 + (1 - lam) * w) / (1 + lam * w) := by
    rw [hu_eq, genFTLRefInteraction_def, Real.rpow_one, Real.rpow_one]
    field_simp [hden.ne']
    ring
  have hu_pos : 0 < u := by
    rw [hu_frac]
    refine div_pos ?_ hden
    have h1 : 0 < lam * w ^ 2 := mul_pos hlam0 (sq_pos_of_pos hw0)
    have h2 : 0 ≤ (1 - lam) * w := mul_nonneg (sub_nonneg.mpr hlam1) hw0.le
    linarith
  have hquad : lam * w ^ 2 + b * w - u = 0 := by
    dsimp only [b]
    rw [hu_frac]
    field_simp [hden.ne']
    ring
  have hsq : (2 * lam * w + b) ^ 2 = b ^ 2 + 4 * lam * u := by
    linear_combination 4 * lam * hquad
  have hlin_pos : 0 < 2 * lam * w + b := by
    have hfrac : 2 * lam * w + b =
        ((1 - lam) + 2 * lam * w + lam ^ 2 * w ^ 2) / (1 + lam * w) := by
      dsimp only [b]
      rw [hu_frac]
      field_simp [hden.ne']
      ring
    rw [hfrac]
    refine div_pos ?_ hden
    nlinarith [sub_nonneg.mpr hlam1, mul_pos hlam0 hw0, sq_nonneg (lam * w)]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hu_pos h, ← hsq, Real.sqrt_sq hlin_pos.le]
  field_simp [hlam0.ne']
  ring

/-- Right inverse property `genFTLDirectHeadway Ψ_λ (genFTLRefInvS lam s s_*) s_* = s` whenever
`genFTLRefInvS lam s s_* > 0` (`0 < λ`, `hinv_right`). -/
theorem genFTLRefInvS_right {lam sStar s : ℝ} (hlam0 : 0 < lam)
    (hinv : genFTLRefInvS lam s sStar ∈ Ioi (0 : ℝ)) :
    genFTLDirectHeadway (genFTLRefInteraction 1 1 lam) (genFTLRefInvS lam s sStar) sStar = s := by
  rw [genFTLRefInvS_def] at hinv ⊢
  dsimp only at hinv ⊢
  set u := s - genFTLRefInteraction 1 1 lam sStar
  set b := 1 - lam - lam * u
  by_cases hu : 0 < u
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h] at hinv ⊢
    set w := (-b + Real.sqrt (b ^ 2 + 4 * lam * u)) / (2 * lam)
    have hw0 : 0 < w := hinv
    have hdisc_nn : 0 ≤ b ^ 2 + 4 * lam * u := by positivity
    have hsqrt_eq : 2 * lam * w + b = Real.sqrt (b ^ 2 + 4 * lam * u) := by
      dsimp only [w]
      field_simp [hlam0.ne']
      ring
    have hsq : (2 * lam * w + b) ^ 2 = b ^ 2 + 4 * lam * u := by
      rw [hsqrt_eq, Real.sq_sqrt hdisc_nn]
    have hquad : 4 * lam * (lam * w ^ 2 + b * w - u) = 0 := by
      linear_combination hsq
    have hquad0 : lam * w ^ 2 + b * w - u = 0 :=
      (mul_eq_zero.mp hquad).resolve_left (mul_ne_zero (by norm_num) hlam0.ne')
    have hden : 1 + lam * w ≠ 0 := by nlinarith
    have hu_eq : w - genFTLRefInteraction 1 1 lam w = u := by
      rw [genFTLRefInteraction_def, Real.rpow_one, Real.rpow_one]
      have hquad' : lam * w ^ 2 + (1 - lam - lam * u) * w - u = 0 := hquad0
      field_simp [hden]
      linear_combination hquad'
    dsimp only [u] at hu_eq
    rw [genFTLDirectHeadway_apply]
    linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu] at hinv
    exact absurd (show (0 : ℝ) < 0 from hinv) (lt_irrefl 0)

/-- Instantiation of `integral_mul_genFTLCutoffOperator_eq_weak` for the reference generalised FTL
interaction `Ψ_λ(s) = λ s / (1 + λ s)` with `0 < λ ≤ 1`, discharging all derivative, Jacobian, and
inverse hypotheses (`eq:Q.cutoff` = `eq:Q.cutoff-weak`). -/
theorem genFTLRefInteraction_integral_mul_cutoff_eq_weak {B : ℝ → ℝ} {lam : ℝ}
    {f : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {x : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hgain : ∀ sStar ∈ Ioi (0 : ℝ), IntegrableOn
      (fun s ↦ φ s * ((if 0 ≤ s then 1 else 0) *
        (1 / genFTLRefJac lam (genFTLRefInvS lam s sStar)) *
        (Ioi (0 : ℝ)).indicator (f x) (genFTLRefInvS lam s sStar)))
      (Ioi (0 : ℝ)) volume)
    (hloss : ∀ sStar ∈ Ioi (0 : ℝ), IntegrableOn
      (fun s ↦ φ s *
        ((if 0 ≤ genFTLDirectHeadway (genFTLRefInteraction 1 1 lam) s sStar then 1 else 0) *
          f x s))
      (Ioi (0 : ℝ)) volume)
    (hpost : ∀ sStar ∈ Ioi (0 : ℝ), IntegrableOn
      (fun s ↦
        (if 0 ≤ genFTLDirectHeadway (genFTLRefInteraction 1 1 lam) s sStar then 1 else 0) *
          φ (genFTLDirectHeadway (genFTLRefInteraction 1 1 lam) s sStar) * f x s)
      (Ioi (0 : ℝ)) volume)
    (hswap1 : Integrable
      (Function.uncurry fun s xStar : ℝ ↦
        φ s * ∫ sStar in Ioi (0 : ℝ),
          B (xStar - x) *
            ((if 0 ≤ s then 1 else 0) *
                (1 / genFTLRefJac lam (genFTLRefInvS lam s sStar)) *
                (Ioi (0 : ℝ)).indicator (f x) (genFTLRefInvS lam s sStar) * f xStar sStar -
              (if 0 ≤ genFTLDirectHeadway (genFTLRefInteraction 1 1 lam) s sStar
                  then 1 else 0) *
                f x s * f xStar sStar))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume))
    (hswap2 : ∀ xStar : ℝ, Integrable
      (fun p : ℝ × ℝ ↦
        φ p.1 * (B (xStar - x) *
          ((if 0 ≤ p.1 then 1 else 0) *
              (1 / genFTLRefJac lam (genFTLRefInvS lam p.1 p.2)) *
              (Ioi (0 : ℝ)).indicator (f x) (genFTLRefInvS lam p.1 p.2) * f xStar p.2 -
            (if 0 ≤ genFTLDirectHeadway (genFTLRefInteraction 1 1 lam) p.1 p.2
                then 1 else 0) *
              f x p.1 * f xStar p.2)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) :
    (∫ s in Ioi (0 : ℝ),
      φ s * genFTLCutoffOperator B (genFTLRefInteraction 1 1 lam)
        (genFTLRefInvS lam) (genFTLRefJac lam) lam f x s) =
      genFTLCutoffWeakOperator B (genFTLRefInteraction 1 1 lam) lam f φ x :=
  integral_mul_genFTLCutoffOperator_eq_weak
    (fun _ hw ↦ genFTLRefInteraction_hasDerivWithinAt hlam0 hw)
    (fun w _ ↦ genFTLRefJac_def lam w)
    (fun _ hw ↦ (one_sub_genFTLRefDeriv_pos hlam0 hlam1 hw).ne')
    (fun _ _ _ hw ↦ genFTLRefInvS_left hlam0 hlam1 hw)
    (fun _ _ _ _ hinv ↦ genFTLRefInvS_right hlam0 hinv)
    hgain hloss hpost hswap1 hswap2

/-! ### Bando-Type Optimal Speed (`eq:V1`) & Section 5.1 Momentum Balance -/

/-- Bando-type optimal speed function `𝒱₁(ρ) = tanh(1 / (1 + ρ)) / tanh(1)` (`eq:V1`). -/
noncomputable def bandoOptimalSpeed (ρ : ℝ) : ℝ :=
  Real.tanh (1 / (1 + ρ)) / Real.tanh 1

lemma bandoOptimalSpeed_def (ρ : ℝ) :
    bandoOptimalSpeed ρ = Real.tanh (1 / (1 + ρ)) / Real.tanh 1 := rfl

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma strictMono_tanh : StrictMono Real.tanh := by
  intro x y hxy
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos x) (Real.cosh_pos y)]
  have hsub : 0 < Real.sinh y * Real.cosh x - Real.sinh x * Real.cosh y := by
    have hs := Real.sinh_pos_iff.mpr (sub_pos.mpr hxy)
    rw [Real.sinh_sub] at hs
    linarith
  linarith

/-- The Bando-type optimal speed (`eq:V1`) satisfies Standing Assumption 2.2 (`ass:V`):
`0 ≤ 𝒱₁(ρ) ≤ 1` for all `ρ ≥ 0`. -/
theorem bandoOptimalSpeed_isOptimalSpeed : IsOptimalSpeed bandoOptimalSpeed := by
  intro ρ hρ
  have ht1 : 0 < Real.tanh 1 := tanh_pos_of_pos zero_lt_one
  have harg_nn : 0 ≤ 1 / (1 + ρ) := div_nonneg zero_le_one (by linarith)
  have harg_le : 1 / (1 + ρ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  rw [bandoOptimalSpeed_def]
  refine ⟨div_nonneg (tanh_nonneg_of_nonneg harg_nn) ht1.le, ?_⟩
  rw [div_le_one ht1]
  exact strictMono_tanh.monotone harg_le

/-- Bando-type optimal speed `𝒱₁(ρ)` is strictly decreasing on `[0, ∞)` (Remark 2.2). -/
theorem bandoOptimalSpeed_strictAntiOn : StrictAntiOn bandoOptimalSpeed (Ici (0 : ℝ)) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have ht1 : 0 < Real.tanh 1 := tanh_pos_of_pos zero_lt_one
  have harg : 1 / (1 + ρ₂) < 1 / (1 + ρ₁) :=
    div_lt_div_of_pos_left zero_lt_one (by linarith [mem_Ici.mp hρ₁]) (by linarith)
  exact div_lt_div_of_pos_right (strictMono_tanh harg) ht1

private lemma intervalIntegrable_of_norm_le_Ioc {g b : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc 0 1)))
    (h_bound : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)), ‖g v‖ ≤ b v)
    (hb : IntervalIntegrable b volume 0 1) :
    IntervalIntegrable g volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hb ⊢
  exact hb.mono' hg_meas h_bound

/-- Section 5.1 finite-`ε` momentum balance equation (`sect:numerics`), derived directly from the
scaled optimal-speed kinetic PDE `∂_t f^ε + v ∂_x f^ε = (1 / ε) Q(f^ε, f^ε)`
(`eq:kinetic.strong.eps-1st.ord`):
`∂_t ∫₀¹ v f^ε dv + ∂_x ∫₀¹ v² f^ε dv = (a / (2ε)) ρ^ε ((B̃ * (ρ^ε 𝒱(ρ^ε))) - (B̃ * ρ^ε) u^ε)`. -/
theorem ovScaledMomentumBalance {B V : ℝ → ℝ} {a eps : ℝ} (fEps : ℝ → ℝ → ℝ → ℝ)
    {st sx : Set ℝ} {bt bx : ℝ → ℝ} {x₀ t₀ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (heps : eps ≠ 0)
    (hV : IsOptimalSpeed V)
    (hρ_nn : ∀ xStar : ℝ, 0 ≤ velDensity (fun y w ↦ fEps y w t₀) xStar)
    (hρx : velDensity (fun y w ↦ fEps y w t₀) x₀ ≠ 0)
    (hst : st ∈ 𝓝 t₀)
    (ht_meas : ∀ᶠ τ in 𝓝 t₀,
      AEStronglyMeasurable (fun v ↦ fEps x₀ v τ) (volume.restrict (Ioc 0 1)))
    (hf0 : IntervalIntegrable (fun v ↦ fEps x₀ v t₀) volume 0 1)
    (hdt_meas : AEStronglyMeasurable (fun v ↦ deriv (fun τ ↦ fEps x₀ v τ) t₀)
      (volume.restrict (Ioc 0 1)))
    (hdt_bound : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)),
      ∀ τ ∈ st, ‖deriv (fun τ' ↦ fEps x₀ v τ') τ‖ ≤ bt v)
    (hbt_int : IntervalIntegrable bt volume 0 1)
    (hdt_diff : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)),
      ∀ τ ∈ st, DifferentiableAt ℝ (fun τ' ↦ fEps x₀ v τ') τ)
    (hsx : sx ∈ 𝓝 x₀)
    (hx_meas : ∀ᶠ y in 𝓝 x₀,
      AEStronglyMeasurable (fun v ↦ fEps y v t₀) (volume.restrict (Ioc 0 1)))
    (hdx_meas : AEStronglyMeasurable (fun v ↦ deriv (fun z ↦ fEps z v t₀) x₀)
      (volume.restrict (Ioc 0 1)))
    (hdx_bound : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)),
      ∀ y ∈ sx, ‖deriv (fun z ↦ fEps z v t₀) y‖ ≤ bx v)
    (hbx_int : IntervalIntegrable bx volume 0 1)
    (hdx_diff : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)),
      ∀ y ∈ sx, DifferentiableAt ℝ (fun z ↦ fEps z v t₀) y)
    (hgain : ∀ xStar : ℝ,
      IntervalIntegrable
        (fun v ↦ v * ((1 / (1 - a)) *
          (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps x₀ w t₀)
            (ovInverseVel a (V (velDensity (fun y w ↦ fEps y w t₀) xStar)) v)))
        volume 0 1)
    (hswap1 : Integrable
      (Function.uncurry fun v xStar : ℝ ↦
        v * ∫ vStar in (0 : ℝ)..1,
          B (xStar - x₀) * ((1 / (1 - a)) *
            (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps x₀ w t₀)
              (ovInverseVel a (V (velDensity (fun y w ↦ fEps y w t₀) xStar)) v) *
            fEps xStar vStar t₀ - fEps x₀ v t₀ * fEps xStar vStar t₀))
      ((volume.restrict (uIoc 0 1)).prod volume))
    (hswap2 : ∀ xStar : ℝ, Integrable
      (fun p : ℝ × ℝ ↦
        p.1 * (B (xStar - x₀) * ((1 / (1 - a)) *
          (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps x₀ w t₀)
            (ovInverseVel a (V (velDensity (fun y w ↦ fEps y w t₀) xStar)) p.1) *
          fEps xStar p.2 t₀ - fEps x₀ p.1 t₀ * fEps xStar p.2 t₀)))
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))))
    (hInt1 : Integrable
      (fun xStar ↦ B (xStar - x₀) * velDensity (fun y w ↦ fEps y w t₀) xStar *
        V (velDensity (fun y w ↦ fEps y w t₀) xStar))
      volume)
    (hInt2 : Integrable
      (fun xStar ↦ B (xStar - x₀) * velDensity (fun y w ↦ fEps y w t₀) xStar)
      volume)
    (hpde : ∀ v ∈ Ioc (0 : ℝ) 1,
      deriv (fun τ ↦ fEps x₀ v τ) t₀ + v * deriv (fun y ↦ fEps y v t₀) x₀ =
        (1 / eps) * ovKineticOperator B V a (fun y w ↦ fEps y w t₀) x₀ v) :
    deriv (fun τ ↦ velMomentum (fun y v ↦ fEps y v τ) x₀) t₀ +
        deriv (fun y ↦ velSecondMoment (fun z v ↦ fEps z v t₀) y) x₀ =
      (a / (2 * eps)) * velDensity (fun y v ↦ fEps y v t₀) x₀ *
        ((convolution (reflectKernel B)
            (fun y ↦ velDensity (fun z v ↦ fEps z v t₀) y *
              V (velDensity (fun z v ↦ fEps z v t₀) y))
            (ContinuousLinearMap.mul ℝ ℝ) volume) x₀ -
         (convolution (reflectKernel B)
            (fun y ↦ velDensity (fun z v ↦ fEps z v t₀) y)
            (ContinuousLinearMap.mul ℝ ℝ) volume) x₀ *
           velMeanSpeed (fun y v ↦ fEps y v t₀) x₀) := by
  let f_t0 : ℝ → ℝ → ℝ := fun y v ↦ fEps y v t₀
  have hae_v : ∀ᵐ v ∂(volume.restrict (Ioc (0 : ℝ) 1)), v ∈ Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  have hpow_le_one : ∀ v ∈ Ioc (0 : ℝ) 1, |v| ≤ 1 ∧ |v ^ 2| ≤ 1 := fun v hv ↦
    ⟨abs_le.mpr ⟨by linarith [hv.1], hv.2⟩,
      abs_le.mpr ⟨by nlinarith [hv.1], by nlinarith [hv.1, hv.2]⟩⟩
  have hvf0 : IntervalIntegrable (fun v ↦ v * f_t0 x₀ v) volume 0 1 :=
    hf0.continuousOn_mul continuousOn_id
  have hdt_m : deriv (fun τ ↦ velMomentum (fun y v ↦ fEps y v τ) x₀) t₀ =
      ∫ v in (0 : ℝ)..1, v * deriv (fun τ ↦ fEps x₀ v τ) t₀ := by
    have hd := hasDerivAt_intervalIntegral_zero_one hst
      (ht_meas.mono fun _ hτ ↦ continuous_id.aestronglyMeasurable.mul hτ)
      hvf0 (continuous_id.aestronglyMeasurable.mul hdt_meas)
      (by
        filter_upwards [hae_v, hdt_bound] with v hv hbv τ hτ
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hpow_le_one v hv).1 |>.trans (hbv τ hτ))
      hbt_int
      (by filter_upwards [hdt_diff] with v hv τ hτ; exact (hv τ hτ).hasDerivAt.const_mul v)
    simpa [velMomentum_def] using hd.deriv
  have hdx_e : deriv (fun y ↦ velSecondMoment (fun z v ↦ fEps z v t₀) y) x₀ =
      ∫ v in (0 : ℝ)..1, v ^ 2 * deriv (fun z ↦ fEps z v t₀) x₀ := by
    have hd := hasDerivAt_intervalIntegral_zero_one hsx
      (hx_meas.mono fun _ hy ↦ (continuous_pow 2).aestronglyMeasurable.mul hy)
      (hf0.continuousOn_mul (continuous_pow 2).continuousOn)
      ((continuous_pow 2).aestronglyMeasurable.mul hdx_meas)
      (by
        filter_upwards [hae_v, hdx_bound] with v hv hbv y hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hpow_le_one v hv).2 |>.trans (hbv y hy))
      hbx_int
      (by
        filter_upwards [hdx_diff] with v hv y hy
        exact (hv y hy).hasDerivAt.const_mul (v ^ 2))
    simpa [velSecondMoment_def] using hd.deriv
  have hvdt_int :
      IntervalIntegrable (fun v ↦ v * deriv (fun τ ↦ fEps x₀ v τ) t₀) volume 0 1 := by
    refine intervalIntegrable_of_norm_le_Ioc
      (continuous_id.aestronglyMeasurable.mul hdt_meas) ?_ hbt_int
    filter_upwards [hae_v, hdt_bound] with v hv hbv
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hpow_le_one v hv).1 |>.trans
      (hbv t₀ (mem_of_mem_nhds hst))
  have hv2dx_int :
      IntervalIntegrable (fun v ↦ v ^ 2 * deriv (fun z ↦ fEps z v t₀) x₀) volume 0 1 := by
    refine intervalIntegrable_of_norm_le_Ioc
      ((continuous_pow 2).aestronglyMeasurable.mul hdx_meas) ?_ hbx_int
    filter_upwards [hae_v, hdx_bound] with v hv hbv
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hpow_le_one v hv).2 |>.trans
      (hbv x₀ (mem_of_mem_nhds hsx))
  have hpost : ∀ xStar : ℝ,
      IntervalIntegrable
        (fun v ↦ id (ovDirectVel a (V (velDensity f_t0 xStar)) v) * f_t0 x₀ v) volume 0 1 := by
    intro xStar
    have hcont : Continuous (fun v ↦ id (ovDirectVel a (V (velDensity f_t0 xStar)) v)) :=
      continuous_id.add (continuous_const.mul (continuous_const.sub continuous_id))
    exact hf0.continuousOn_mul hcont.continuousOn
  have hlhs :
      eps * (deriv (fun τ ↦ velMomentum (fun y v ↦ fEps y v τ) x₀) t₀ +
          deriv (fun y ↦ velSecondMoment (fun z v ↦ fEps z v t₀) y) x₀) =
        ∫ v in (0 : ℝ)..1, id v * ovKineticOperator B V a f_t0 x₀ v := by
    rw [hdt_m, hdx_e, ← intervalIntegral.integral_add hvdt_int hv2dx_int,
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    have hrew :
        eps * (v * deriv (fun τ ↦ fEps x₀ v τ) t₀ + v ^ 2 * deriv (fun z ↦ fEps z v t₀) x₀) =
          v * (eps * (deriv (fun τ ↦ fEps x₀ v τ) t₀ + v * deriv (fun z ↦ fEps z v t₀) x₀)) := by
      ring
    rw [hrew, hpde v hv]
    field_simp [heps]
    simp [f_t0]
  have hweak :
      (∫ v in (0 : ℝ)..1, id v * ovKineticOperator B V a f_t0 x₀ v) =
        ovWeakKineticOperator B V a f_t0 id x₀ :=
    integral_mul_ovKineticOperator_eq_weak ha0 ha1 hV hρ_nn
      (fun xStar ↦ by simpa only [id_eq] using hgain xStar)
      (by simpa only [id_eq] using hvf0) hpost
      (by simpa only [id_eq] using hswap1)
      (fun xStar ↦ by simpa only [id_eq] using hswap2 xStar)
  have hmom :
      ovWeakKineticOperator B V a f_t0 id x₀ =
        (a / 2 : ℝ) * velDensity f_t0 x₀ *
          ((convolution (reflectKernel B)
              (fun y ↦ velDensity f_t0 y * V (velDensity f_t0 y))
              (ContinuousLinearMap.mul ℝ ℝ) volume) x₀ -
           (convolution (reflectKernel B)
              (velDensity f_t0)
              (ContinuousLinearMap.mul ℝ ℝ) volume) x₀ *
             velMeanSpeed f_t0 x₀) := by
    rw [integral_id_mul_ovWeakKineticOperator hρx hf0 hvf0]
    simp only [reflectKernel_convolution_apply]
    have hrew :
        (fun xStar : ℝ ↦ B (xStar - x₀) * velDensity f_t0 xStar *
          (V (velDensity f_t0 xStar) - velMeanSpeed f_t0 x₀)) =
        (fun xStar : ℝ ↦
          B (xStar - x₀) * velDensity f_t0 xStar * V (velDensity f_t0 xStar) -
          (B (xStar - x₀) * velDensity f_t0 xStar) * velMeanSpeed f_t0 x₀) := by
      ext xStar; ring
    rw [hrew, integral_sub hInt1 (hInt2.mul_const _), integral_mul_const]
    congr 2
    refine integral_congr_ae (ae_of_all _ fun xStar ↦ by ring)
  have hmul :
      eps * (deriv (fun τ ↦ velMomentum (fun y v ↦ fEps y v τ) x₀) t₀ +
          deriv (fun y ↦ velSecondMoment (fun z v ↦ fEps z v t₀) y) x₀) =
        eps * ((a / (2 * eps)) * velDensity f_t0 x₀ *
          ((convolution (reflectKernel B)
              (fun y ↦ velDensity f_t0 y * V (velDensity f_t0 y))
              (ContinuousLinearMap.mul ℝ ℝ) volume) x₀ -
           (convolution (reflectKernel B)
              (velDensity f_t0)
              (ContinuousLinearMap.mul ℝ ℝ) volume) x₀ *
             velMeanSpeed f_t0 x₀)) := by
    rw [hlhs, hweak, hmom]
    field_simp [heps]
  exact mul_left_cancel₀ heps hmul


/-! ### Headway Speed (`eq:V2`) and Remark 5.1 Reciprocity Comparison -/

/-- Headway-based speed function `𝒱₂(s) = s / (1 + s)` (`eq:V2`). -/
noncomputable def headwaySpeed (s : ℝ) : ℝ :=
  s / (1 + s)

lemma headwaySpeed_def (s : ℝ) : headwaySpeed s = s / (1 + s) := rfl

/-- For every `s ≥ 0`, `𝒱₂(s) = s / (1 + s) ∈ [0, 1]` (`eq:V2`). -/
theorem headwaySpeed_mem_Icc {s : ℝ} (hs : 0 ≤ s) : headwaySpeed s ∈ Icc (0 : ℝ) 1 := by
  rw [headwaySpeed_def]
  refine ⟨div_nonneg hs (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith

/-- Remark 5.1 reciprocity identity: under `s = ℓ₀ / ρ` (`ρ > 0`),
`𝒱₂(ℓ₀ / ρ) = ℓ₀ / (ρ + ℓ₀)`. -/
theorem headwaySpeed_reciprocity_eq {ℓ₀ ρ : ℝ} (hρ : 0 < ρ) :
    headwaySpeed (ℓ₀ / ρ) = ℓ₀ / (ρ + ℓ₀) := by
  rw [headwaySpeed_def]
  field_simp [hρ.ne']

/-- The density-expressed headway speed `ρ ↦ ℓ₀ / (ρ + ℓ₀)` (`ℓ₀ > 0`) satisfies Standing
Assumption 2.2 (`ass:V`, Remark 5.1). -/
theorem headwayDensitySpeed_isOptimalSpeed {ℓ₀ : ℝ} (hℓ : 0 < ℓ₀) :
    IsOptimalSpeed (fun ρ ↦ ℓ₀ / (ρ + ℓ₀)) := by
  intro ρ hρ
  refine ⟨div_nonneg hℓ.le (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith

/-! ### Joint Non-Vacuity Witnesses & Erratum Counterexample (`eq:feps-balance.laws-s`) -/

/-- Non-monokinetic velocity distribution `f(x, v) = ρ₀ (2 v)` on `[0, 1]`. -/
def nonMonokineticVelDist (ρ₀ _x v : ℝ) : ℝ :=
  ρ₀ * (2 * v)

/-- Moments and non-vanishing Boltzmann energy dissipation for `nonMonokineticVelDist ρ₀`:
`ρ = ρ₀`, `u = 2 / 3`, `E = 1 / 2 ≠ (2 / 3)²`, and
`∫₀¹ v² Q_B(f, f)(x, v) dv = -(1 / 18) λ (1 - λ) ρ₀² ≠ 0` for `0 < λ < 1`, `ρ₀ ≠ 0`. -/
theorem nonMonokineticVelDist_moments {ρ₀ lam x : ℝ} (hρ₀ : ρ₀ ≠ 0)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    velDensity (nonMonokineticVelDist ρ₀) x = ρ₀ ∧
    velMeanSpeed (nonMonokineticVelDist ρ₀) x = 2 / 3 ∧
    velEnergy (nonMonokineticVelDist ρ₀) x = 1 / 2 ∧
    boltzmannFTLWeakOperator lam (nonMonokineticVelDist ρ₀) (nonMonokineticVelDist ρ₀)
      (fun v ↦ v ^ 2) x ≠ 0 := by
  have hdens : velDensity (nonMonokineticVelDist ρ₀) x = ρ₀ := by
    rw [velDensity_def]
    have hfun : (fun v ↦ nonMonokineticVelDist ρ₀ x v) = (fun v ↦ (2 * ρ₀) * v) := by
      ext v; simp [nonMonokineticVelDist]; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring
  have hmom : velMomentum (nonMonokineticVelDist ρ₀) x = (2 / 3 : ℝ) * ρ₀ := by
    rw [velMomentum_def]
    have hfun : (fun v ↦ v * nonMonokineticVelDist ρ₀ x v) = (fun v ↦ (2 * ρ₀) * v ^ 2) := by
      ext v; simp [nonMonokineticVelDist]; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have hsec : velSecondMoment (nonMonokineticVelDist ρ₀) x = (1 / 2 : ℝ) * ρ₀ := by
    rw [velSecondMoment_def]
    have hfun : (fun v ↦ v ^ 2 * nonMonokineticVelDist ρ₀ x v) =
        (fun v ↦ (2 * ρ₀) * v ^ 3) := by
      ext v; simp [nonMonokineticVelDist]; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have hu : velMeanSpeed (nonMonokineticVelDist ρ₀) x = 2 / 3 := by
    rw [velMeanSpeed_def, hmom, hdens]
    field_simp [hρ₀]
  have hE : velEnergy (nonMonokineticVelDist ρ₀) x = 1 / 2 := by
    rw [velEnergy_def, hsec, hdens]
    field_simp [hρ₀]
  refine ⟨hdens, hu, hE, ?_⟩
  have hf0 : IntervalIntegrable (nonMonokineticVelDist ρ₀ x) volume 0 1 :=
    (continuous_const.mul (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hf1 : IntervalIntegrable (fun v ↦ v * nonMonokineticVelDist ρ₀ x v) volume 0 1 :=
    (continuous_id.mul
      (continuous_const.mul (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  have hf2 : IntervalIntegrable (fun v ↦ v ^ 2 * nonMonokineticVelDist ρ₀ x v) volume 0 1 :=
    ((continuous_pow 2).mul
      (continuous_const.mul (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [integral_boltzmannFTLWeak_sq (by rw [hdens]; exact hρ₀) hf0 hf1 hf2, hdens, hu, hE]
  have hne : ((2 / 3 : ℝ) ^ 2 - (1 / 2 : ℝ)) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hlam0.ne' (sub_pos.mpr hlam1).ne')
    (pow_ne_zero 2 hρ₀)) hne

/-- Non-monokinetic headway distribution `f(x, s) = (ρ₀ / 2) χ_{(0, 2]}(s)` on `(0, ∞)`. -/
noncomputable def nonMonokineticHeadwayDist (ρ₀ _x s : ℝ) : ℝ :=
  if s ∈ Ioc (0 : ℝ) 2 then ρ₀ / 2 else 0

/-- Moments and non-vanishing headway energy dissipation for `nonMonokineticHeadwayDist ρ₀`:
`ρ = ρ₀`, `h = 1`, `E = 4 / 3 ≠ 1²`, and
`∫_{ℝ₊} s² \tilde{Q}_B(f, f)(x, s) ds = -(1 / 3) ρ₀² ≠ 0` for `ρ₀ ≠ 0`. -/
theorem nonMonokineticHeadwayDist_moments {ρ₀ x : ℝ} (hρ₀ : ρ₀ ≠ 0) :
    headwayDensity (nonMonokineticHeadwayDist ρ₀) x = ρ₀ ∧
    headwayMean (nonMonokineticHeadwayDist ρ₀) x = 1 ∧
    headwayEnergy (nonMonokineticHeadwayDist ρ₀) x = 4 / 3 ∧
    genFTLBoltzmannWeak (nonMonokineticHeadwayDist ρ₀) (nonMonokineticHeadwayDist ρ₀)
      (fun s ↦ s ^ 2) x ≠ 0 := by
  have heq0 : ∀ s : ℝ, nonMonokineticHeadwayDist ρ₀ x s =
      (Ioc (0 : ℝ) 2).indicator (fun _ ↦ ρ₀ / 2) s := by
    intro s; simp [nonMonokineticHeadwayDist, Set.indicator]
  have heq1 : ∀ s : ℝ, s * nonMonokineticHeadwayDist ρ₀ x s =
      (Ioc (0 : ℝ) 2).indicator (fun t ↦ (ρ₀ / 2) * t) s := by
    intro s
    by_cases hs : s ∈ Ioc (0 : ℝ) 2
    · simp only [nonMonokineticHeadwayDist, hs, ↓reduceIte, Set.indicator_of_mem]; ring
    · simp [nonMonokineticHeadwayDist, hs]
  have heq2 : ∀ s : ℝ, s ^ 2 * nonMonokineticHeadwayDist ρ₀ x s =
      (Ioc (0 : ℝ) 2).indicator (fun t ↦ (ρ₀ / 2) * t ^ 2) s := by
    intro s
    by_cases hs : s ∈ Ioc (0 : ℝ) 2
    · simp only [nonMonokineticHeadwayDist, hs, ↓reduceIte, Set.indicator_of_mem]; ring
    · simp [nonMonokineticHeadwayDist, hs]
  have hsub : Ioc (0 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun _ hs ↦ hs.1
  have hdens : headwayDensity (nonMonokineticHeadwayDist ρ₀) x = ρ₀ := by
    rw [headwayDensity_def]
    simp_rw [heq0]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      intervalIntegral.integral_const]
    norm_num
    ring
  have hmom : headwayFirstMoment (nonMonokineticHeadwayDist ρ₀) x = ρ₀ := by
    rw [headwayFirstMoment_def]
    simp_rw [heq1]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hsec : headwaySecondMoment (nonMonokineticHeadwayDist ρ₀) x = (4 / 3 : ℝ) * ρ₀ := by
    rw [headwaySecondMoment_def]
    simp_rw [heq2]
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have hh : headwayMean (nonMonokineticHeadwayDist ρ₀) x = 1 := by
    rw [headwayMean_def, hmom, hdens]
    exact div_self hρ₀
  have hE : headwayEnergy (nonMonokineticHeadwayDist ρ₀) x = 4 / 3 := by
    rw [headwayEnergy_def, hsec, hdens]
    field_simp [hρ₀]
  refine ⟨hdens, hh, hE, ?_⟩
  have hf0 : IntegrableOn (nonMonokineticHeadwayDist ρ₀ x) (Ioi (0 : ℝ)) volume := by
    have hfun : nonMonokineticHeadwayDist ρ₀ x = (Ioc (0 : ℝ) 2).indicator (fun _ ↦ ρ₀ / 2) :=
      funext heq0
    rw [hfun]
    have hconst : IntegrableOn (fun _ : ℝ ↦ ρ₀ / 2) (Ioc (0 : ℝ) 2) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    exact (hconst.integrable_indicator measurableSet_Ioc).integrableOn
  have hf1 : IntegrableOn (fun s ↦ s * nonMonokineticHeadwayDist ρ₀ x s) (Ioi (0 : ℝ)) volume := by
    have hfun : (fun s ↦ s * nonMonokineticHeadwayDist ρ₀ x s) =
        (Ioc (0 : ℝ) 2).indicator (fun t ↦ (ρ₀ / 2) * t) := funext heq1
    rw [hfun]
    have hcont : IntegrableOn (fun t : ℝ ↦ (ρ₀ / 2) * t) (Ioc (0 : ℝ) 2) volume :=
      (continuous_const.mul continuous_id).integrableOn_Ioc
    exact (hcont.integrable_indicator measurableSet_Ioc).integrableOn
  have hf2 :
      IntegrableOn (fun s ↦ s ^ 2 * nonMonokineticHeadwayDist ρ₀ x s) (Ioi (0 : ℝ)) volume := by
    have hfun : (fun s ↦ s ^ 2 * nonMonokineticHeadwayDist ρ₀ x s) =
        (Ioc (0 : ℝ) 2).indicator (fun t ↦ (ρ₀ / 2) * t ^ 2) := funext heq2
    rw [hfun]
    have hcont : IntegrableOn (fun t : ℝ ↦ (ρ₀ / 2) * t ^ 2) (Ioc (0 : ℝ) 2) volume :=
      (continuous_const.mul (continuous_pow 2)).integrableOn_Ioc
    exact (hcont.integrable_indicator measurableSet_Ioc).integrableOn
  rw [integral_genFTLBoltzmannWeak_sq (by rw [hdens]; exact hρ₀) hf0 hf1 hf2, hdens, hh, hE]
  have hne : ((1 : ℝ) ^ 2 - (4 / 3 : ℝ)) ≠ 0 := by norm_num
  exact mul_ne_zero (pow_ne_zero 2 hρ₀) hne


/-- Counterexample to the `∫₀¹` integration limits printed in `eq:feps-balance.laws-s`
(`CfTa-kinetic_nonlocal.tex:505-516`): for the positive headway density `f(x, s) = χ_{(1, 2]}(s)`
supported on headways `s ∈ (1, 2]`, the true headway density `∫_{ℝ₊} f(x, s) ds = 1` and first
moment `∫_{ℝ₊} s f(x, s) ds = 3 / 2` are strictly positive, whereas the misprinted `∫₀¹`
integrals both vanish identically. -/
theorem erratum_eq_feps_balance_laws_s_counterexample (x : ℝ) :
    let f : ℝ → ℝ → ℝ := fun _ s ↦ if s ∈ Ioc (1 : ℝ) 2 then 1 else 0
    headwayDensity f x = 1 ∧
    headwayFirstMoment f x = 3 / 2 ∧
    (∫ s in (0 : ℝ)..1, f x s) = 0 ∧
    (∫ s in (0 : ℝ)..1, s * f x s) = 0 := by
  intro f
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun s hs ↦ lt_trans zero_lt_one hs.1
  have hdens : headwayDensity f x = 1 := by
    rw [headwayDensity_def]
    have hfun : f x = (Ioc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) := by
      ext s; simp [f, Set.indicator]
    rw [hfun, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      intervalIntegral.integral_const]
    norm_num
  have hmom : headwayFirstMoment f x = 3 / 2 := by
    rw [headwayFirstMoment_def]
    have hfun : (fun s ↦ s * f x s) = (Ioc (1 : ℝ) 2).indicator (fun s ↦ s) := by
      ext s
      by_cases hs : s ∈ Ioc (1 : ℝ) 2
      · rw [Set.indicator_of_mem hs]; dsimp only [f]; split_ifs; ring
      · rw [Set.indicator_of_notMem hs]; dsimp only [f]; split_ifs; ring
    rw [hfun, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), integral_id]
    norm_num
  have h01_0 : (∫ s in (0 : ℝ)..1, f x s) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hnot : s ∉ Ioc (1 : ℝ) 2 := fun h ↦ not_lt.mpr hs.2 h.1
    simp only [f, hnot, ↓reduceIte]
  have h01_1 : (∫ s in (0 : ℝ)..1, s * f x s) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hnot : s ∉ Ioc (1 : ℝ) 2 := fun h ↦ not_lt.mpr hs.2 h.1
    simp only [f, hnot, ↓reduceIte, mul_zero]
  exact ⟨hdens, hmom, h01_0, h01_1⟩

end Papers.arxiv_2206_00914
