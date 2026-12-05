module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weishi Liu, Hamid Mofidi, "Local
   Hard-Sphere Poisson-Nernst-Planck Models for Ionic Channels with Permanent Charges",
   arXiv:2203.09113 (v1), https://arxiv.org/abs/2203.09113. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2203_09113.BoundaryLayerOrbits

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Boundary and Internal Fast Layers: Matching, Expansions, and Sign Errata

Specialization of the unified general-$Q$ fast-layer theory (`BoundaryLayerOrbits`) to the
subintervals $[0, a]$ ($Q = 0$), $[a, b]$ (general $Q$), and $[b, 1]$ ($Q = 0$) of the
one-dimensional local hard-sphere Poisson–Nernst–Planck (PNP) model, together with exact $d = 0$
uniqueness of heteroclinic boundary fields and disproofs of three printed sign discrepancies,
following Weishi Liu and Hamid Mofidi (`arXiv:2203.09113v1`, Section 3).

## Main declarations

* `fastOrbitToSlow_d0_u0_eq`: exact $d = 0$ uniqueness of $u_0^*$ (including sign) and limit on
  $\mathscr{Z}$.
* `fastPhi1_Q0_eq`, `fastPhi1_Q0_const_eq`, `fastZ1C11_Q0_eq`, `fastZ1C11_Q0_const_eq`,
  `z1_mul_fastC11_eq`, `neg_z2_mul_fastC21_eq`, `fastU0_Q0_eq`, `fastU1_Q0_eq`,
  `fastU1_Q0_const_eq`, `fastPhi1_printed_eq`, `fastZ1C11_printed_eq`, `fastU0_pos_dir_eq`,
  `fastU0_neg_dir_eq`, `fastU1_printed_eq`: unified-to-printed algebraic equivalences.
* `IsFastLayerMatch`, `IsFastLayerMatch_def`, `propHS0a_part1`, `propHS0a_part2`,
  `propHSab_part1`, `propHSab_part2`, `propHSb1_part1`, `propHSb1_part2`: Section 3 matching,
  transversality, and $o(d)$ expansion theorems (, ,
   in `main.tex`, lines 500–540, 852–913,
  1174–1214).
* `propHSab_part1_u0_literal_counterexample`, `propHSab_part2_u0_literal_counterexample`,
  `propHSb1_part1_u0_literal_counterexample`: standard-Lean-axioms disproofs of the sign typos
  at lines 871, 897 (omitted $+ Q$ in `u_0^{a,m}`, `u_0^{b,m}`) and 1188 (extraneous minus sign
  in `u_0^{b,r}`).
-/

public section

namespace Papers.arxiv_2203_09113

open Filter Set Topology

/-! ### Part 1: Exact $d = 0$ heteroclinic uniqueness and sign determination -/

private lemma lim_ge_of_deriv_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf0 : f 0 = a) (hlim : Tendsto f atTop (nhds b)) (hab : b < a)
    (hderiv : ∀ t ≥ 0, HasDerivAt f (f' t) t) (hf'0 : 0 < f' 0)
    (hcrit : ∀ t ≥ 0, f' t = 0 → f t = b) : False := by
  have hev_pos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t⁻¹ * (f (0 + t) - f 0) ∧ 0 < t :=
    ((hderiv 0 le_rfl).tendsto_slope_zero_right.eventually (Ioi_mem_nhds hf'0)).and
      self_mem_nhdsWithin
  obtain ⟨δ, hδ_slope, hδ_pos⟩ := hev_pos.exists
  have hδ_gt : a < f δ := by
    rw [zero_add, hf0] at hδ_slope
    have hmul := mul_pos hδ_pos hδ_slope
    rw [← mul_assoc, mul_inv_cancel₀ hδ_pos.ne', one_mul] at hmul; linarith
  obtain ⟨T, hT_lt, hδT⟩ :=
    ((hlim.eventually (Iio_mem_nhds hab)).and (eventually_gt_atTop δ)).exists
  obtain ⟨tStar, htStar_mem, htStar_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : (0 : ℝ) ≤ T))
    (fun t ht ↦ (hderiv t ht.1).continuousAt.continuousWithinAt)
  have hfStar_gt : a < f tStar := lt_of_lt_of_le hδ_gt (htStar_max ⟨hδ_pos.le, hδT.le⟩)
  have htStar_pos : 0 < tStar :=
    lt_of_le_of_ne htStar_mem.1 fun h ↦ by rw [← h, hf0] at hfStar_gt; exact lt_irrefl a hfStar_gt
  have htStar_lt : tStar < T :=
    lt_of_le_of_ne htStar_mem.2 fun h ↦ by rw [h] at hfStar_gt; linarith
  have hf'Star : f' tStar = 0 :=
    (htStar_max.isLocalMax (Icc_mem_nhds htStar_pos htStar_lt)).hasDerivAt_eq_zero
      (hderiv tStar htStar_mem.1)
  linarith [hcrit tStar htStar_mem.1 hf'Star]

private lemma sign_deriv_eq_sign_lim_sub {f f' : ℝ → ℝ} {a b : ℝ}
    (hf0 : f 0 = a) (hlim : Tendsto f atTop (nhds b)) (hne : a ≠ b)
    (hderiv : ∀ t ≥ 0, HasDerivAt f (f' t) t) (hf'0 : f' 0 ≠ 0)
    (hcrit : ∀ t ≥ 0, f' t = 0 → f t = b) :
    Real.sign (f' 0) = Real.sign (b - a) := by
  rcases hf'0.lt_or_gt with hneg | hpos
  · rcases hne.lt_or_gt with hab | hba
    · exact False.elim <| lim_ge_of_deriv_pos (f := fun t ↦ -f t) (f' := fun t ↦ -f' t)
        (a := -a) (b := -b) (by simp [hf0]) hlim.neg (neg_lt_neg hab)
        (fun t ht ↦ (hderiv t ht).neg) (neg_pos.mpr hneg)
        (fun t ht h0 ↦ by simp [hcrit t ht (neg_eq_zero.mp h0)])
    · rw [Real.sign_of_neg hneg, Real.sign_of_neg (sub_neg.mpr hba)]
  · rcases hne.lt_or_gt with hab | hba
    · rw [Real.sign_of_pos hpos, Real.sign_of_pos (sub_pos.mpr hab)]
    · exact False.elim <| lim_ge_of_deriv_pos hf0 hlim hba hderiv hpos hcrit

/-- At $d = 0$, any heteroclinic fast orbit connecting $x_0$ with boundary data
$(\phi_{B0}, c_{1B0}, c_{2B0})$ to a positive-concentration slow equilibrium $p^* \in \mathscr{Z}$
along $W^s(\mathscr{Z})$ (`dir = 1`) or $W^u(\mathscr{Z})$ (`dir = -1`) uniquely determines the
equilibrium state $p^*$ and the boundary electric field $x_0(1) = u_0^*$ including its sign. -/
theorem fastOrbitToSlow_d0_u0_eq {z₁ z₂ lam Q φB0 c₁B0 c₂B0 φ₀Star dir : ℝ}
    {x₀ pStar : Fin 7 → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0)
    (hx₀0 : x₀ 0 = φB0) (hx₀2 : x₀ 2 = c₁B0) (hx₀3 : x₀ 3 = c₂B0)
    (hφ₀ : fastEquilFunc z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star = 0)
    (hq : z₁ * c₁B0 + z₂ * c₂B0 + Q ≠ 0) (hdir : dir = 1 ∨ dir = -1)
    (horb : isFastOrbitToSlow z₁ z₂ lam Q 0 x₀ pStar dir)
    (hp2 : 0 < pStar 2) (hp3 : 0 < pStar 3) :
    pStar 0 = φ₀Star ∧ pStar 2 = c₁B0 * Real.exp (z₁ * (φB0 - φ₀Star)) ∧
      pStar 3 = c₂B0 * Real.exp (z₂ * (φB0 - φ₀Star)) ∧
      x₀ 1 = fastU0 z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star dir ∧
      pStar 4 = x₀ 4 ∧ pStar 5 = x₀ 5 ∧ pStar 6 = x₀ 6 := by
  have hm := fastOrbitToSlow_matching horb hp2 hp3 (by simp)
  rw [hx₀0, hx₀2, hx₀3] at hm
  obtain ⟨h1, h2, hneut, hE, h4, h5, h6⟩ := hm
  simp only [psi1Full_def, psi2Full_def, muHS_def, zero_mul, mul_zero, sub_zero, zero_div,
    add_zero, Real.log_one, neg_zero] at h1 h2
  have hc1p : pStar 2 = c₁B0 * Real.exp (z₁ * (φB0 - pStar 0)) := by
    rw [← Real.exp_log hp2, show Real.log (pStar 2) = Real.log c₁B0 + z₁ * (φB0 - pStar 0) by
      linarith, Real.exp_add, Real.exp_log hc₁]
  have hc2p : pStar 3 = c₂B0 * Real.exp (z₂ * (φB0 - pStar 0)) := by
    rw [← Real.exp_log hp3, show Real.log (pStar 3) = Real.log c₂B0 + z₂ * (φB0 - pStar 0) by
      linarith, Real.exp_add, Real.exp_log hc₂]
  have hp0 : pStar 0 = φ₀Star :=
    (strictAnti_fastEquilFunc hz₁ hz₂ hc₁ hc₂).injective (by
      rw [hφ₀, fastEquilFunc_def]; rw [hc1p, hc2p] at hneut; linarith)
  rw [hp0] at hc1p hc2p
  have hu_sq : x₀ 1 ^ 2 = fastEnergyRadicand z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star := by
    simp only [energyFull_def, zero_mul, mul_zero, sub_zero, div_one, zero_pow two_ne_zero,
      zero_div, hp0, hc1p, hc2p] at hE
    rw [fastEnergyRadicand_def]; linarith
  have hrad_pos := fastEnergyRadicand_pos hz₁ hz₂ hc₁ hc₂ hφ₀ hq
  have hu_ne : x₀ 1 ≠ 0 := fun h ↦ by rw [h] at hu_sq; linarith
  obtain ⟨_, γ, hγ0, hγ, htend⟩ := (isFastOrbitToSlow_def ..).mp horb
  have hφ_lim : Tendsto (fun ξ ↦ γ ξ 0) (if dir = 1 then atTop else atBot) (nhds φ₀Star) :=
    hp0 ▸ (continuous_apply 0).continuousAt.tendsto.comp htend
  have hsign0 := fastEquilPhi0_sub_sign hz₁ hz₂ hc₁ hc₂ hφ₀
  have hφ_ne : φB0 ≠ φ₀Star := fun h ↦ by
    rw [h, sub_self, Real.sign_zero, eq_comm, Real.sign_eq_zero_iff] at hsign0; exact hq hsign0
  have hu_sgn : Real.sign (x₀ 1) = dir * Real.sign (z₁ * c₁B0 + z₂ * c₂B0 + Q) := by
    rw [← hsign0]
    set s : Set ℝ := {ξ : ℝ | if dir = 1 then 0 ≤ ξ else ξ ≤ 0}
    have h0s : (0 : ℝ) ∈ s := by
      change (if dir = 1 then (0 : ℝ) ≤ 0 else 0 ≤ 0); split_ifs <;> rfl
    have hconv : Convex ℝ s := by
      dsimp only [s]; by_cases hd : dir = 1 <;> simp only [hd, ↓reduceIte]
      exacts [convex_Ici 0, convex_Iic 0]
    have hconst := fun (ξ : ℝ) (hξ : ξ ∈ s) ↦
      limitingFast_firstIntegrals_constOn hconv (fun r hr ↦ (hγ r hr).1)
        (fun r hr ↦ (hγ r hr).2.1.ne') (fun r hr ↦ (hγ r hr).2.2.1.ne')
        (fun r hr ↦ (hγ r hr).2.2.2.ne') hξ h0s
    have hcrit : ∀ ξ ∈ s, γ ξ 1 = 0 → γ ξ 0 = φ₀Star := fun ξ hξ h0 ↦ by
      have hhc := hconst ξ hξ; rw [hγ0, hx₀0, hx₀2, hx₀3] at hhc
      have h1ξ := hhc.1; have h2ξ := hhc.2.1; have hEξ := hhc.2.2.1
      simp only [psi1Full_def, psi2Full_def, muHS_def, energyFull_def, zero_mul, mul_zero,
        sub_zero, zero_div, add_zero, Real.log_one, neg_zero, div_one, h0, zero_pow two_ne_zero]
        at h1ξ h2ξ hEξ
      have hgc1 : γ ξ 2 = c₁B0 * Real.exp (z₁ * (φB0 - γ ξ 0)) := by
        rw [← Real.exp_log (hγ ξ hξ).2.1, show Real.log (γ ξ 2) = Real.log c₁B0 +
          z₁ * (φB0 - γ ξ 0) by linarith, Real.exp_add, Real.exp_log hc₁]
      have hgc2 : γ ξ 3 = c₂B0 * Real.exp (z₂ * (φB0 - γ ξ 0)) := by
        rw [← Real.exp_log (hγ ξ hξ).2.2.1, show Real.log (γ ξ 3) = Real.log c₂B0 +
          z₂ * (φB0 - γ ξ 0) by linarith, Real.exp_add, Real.exp_log hc₂]
      have hV_eq : c₁B0 * Real.exp (z₁ * (φB0 - γ ξ 0)) + c₂B0 * Real.exp (z₂ * (φB0 - γ ξ 0)) +
          Q * (φB0 - γ ξ 0) = c₁B0 * Real.exp (z₁ * (φB0 - φ₀Star)) +
          c₂B0 * Real.exp (z₂ * (φB0 - φ₀Star)) + Q * (φB0 - φ₀Star) := by
        rw [fastEnergyRadicand_def] at hu_sq; linarith
      have hexp : ∀ z c : ℝ, c * Real.exp (z * (φB0 - γ ξ 0)) *
          Real.exp (z * (γ ξ 0 - φ₀Star)) = c * Real.exp (z * (φB0 - φ₀Star)) := fun z c ↦ by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      by_contra hne
      have hpos := fastEnergyRadicand_pos hz₁ hz₂ (Q := Q) (φB0 := γ ξ 0) (φ₀ := φ₀Star)
        (mul_pos hc₁ (Real.exp_pos _)) (mul_pos hc₂ (Real.exp_pos _))
        (by
          rw [fastEquilFunc_def] at hφ₀ ⊢
          rw [← mul_assoc z₁ c₁B0, hexp z₁ (z₁ * c₁B0), ← mul_assoc z₂ c₂B0, hexp z₂ (z₂ * c₂B0)]
          exact hφ₀)
        (fun hq' ↦ hne ((strictAnti_fastEquilFunc hz₁ hz₂ hc₁ hc₂).injective (by
          rw [hφ₀, fastEquilFunc_def]; linarith)))
      rw [fastEnergyRadicand_def, hexp z₁ c₁B0, hexp z₂ c₂B0] at hpos; linarith
    have hderiv0 : ∀ ξ ∈ s, HasDerivAt (fun r ↦ γ r 0) (γ ξ 1) ξ := fun ξ hξ ↦ by
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, limitingFastField_zero] using
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt
          ξ (hγ ξ hξ).1
    rcases hdir with rfl | rfl
    · simp only [one_mul]
      have hres := sign_deriv_eq_sign_lim_sub (f := fun r ↦ γ r 0) (f' := fun r ↦ γ r 1)
        (a := φB0) (b := φ₀Star) (by rw [hγ0, hx₀0]) (by simpa using hφ_lim) hφ_ne
        (fun t ht ↦ hderiv0 t (by simpa [s] using ht)) (by rwa [hγ0])
        (fun t ht h0 ↦ hcrit t (by simpa [s] using ht) h0)
      rwa [hγ0] at hres
    · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
      have hres := sign_deriv_eq_sign_lim_sub (f := fun r ↦ γ (-r) 0) (f' := fun r ↦ -(γ (-r) 1))
        (a := φB0) (b := φ₀Star) (by simp [hγ0, hx₀0])
        (by simp only [hne1, ↓reduceIte] at hφ_lim; exact hφ_lim.comp tendsto_neg_atTop_atBot)
        hφ_ne
        (fun t ht ↦ by
          simpa only [Function.comp_def, mul_neg_one] using
            (hderiv0 (-t) (by simp [s, hne1, ht])).comp t (hasDerivAt_neg t))
        (by simp [hγ0, hu_ne])
        (fun t ht h0 ↦ hcrit (-t) (by simp [s, hne1, ht]) (neg_eq_zero.mp h0))
      rw [neg_zero, hγ0, Real.sign_neg] at hres; linarith
  have hu_eq : x₀ 1 = fastU0 z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star dir := by
    rw [fastU0_def, ← hu_sq, Real.sqrt_sq_eq_abs, ← hu_sgn]
    rcases hu_ne.lt_or_gt with hlt | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  exact ⟨hp0, hc1p, hc2p, hu_eq, h4, h5, h6⟩

/-! ### Part 2: Closed-form $Q = 0$ and general-$Q$ formula-matching lemmas -/

/-- Closed-form identity for `fastPhi1` when $Q = 0$. -/
theorem fastPhi1_Q0_eq {z₁ z₂ lam φB1 c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star c₂₀Star : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁₀ : 0 < c₁₀Star) :
    fastPhi1 z₁ z₂ lam 0 φB1 c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star c₂₀Star =
      φB1 + 1 / (z₁ - z₂) *
        (c₁B1 / c₁B0 - c₂B1 / c₂B0 + (1 - lam) * (c₁B0 + c₂B0 - c₁₀Star - c₂₀Star)) := by
  have hzz : z₁ - z₂ ≠ 0 := by linarith
  rw [fastPhi1_def, sigmaVal_apply]
  field_simp [hz₁.ne', hc₁₀.ne', hzz]; ring

/-- Closed-form identity for `fastPhi1` when $Q = 0$ and boundary data are constant in $d$. -/
theorem fastPhi1_Q0_const_eq {z₁ z₂ lam c₁B0 c₂B0 c₁₀Star c₂₀Star : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁₀ : 0 < c₁₀Star) :
    fastPhi1 z₁ z₂ lam 0 0 c₁B0 0 c₂B0 0 c₁₀Star c₂₀Star =
      (1 - lam) / (z₁ - z₂) * (c₁B0 + c₂B0 - c₁₀Star - c₂₀Star) := by
  rw [fastPhi1_Q0_eq hz₁ hz₂ hc₁₀]; ring

/-- Closed-form identity for `fastZ1C11` when $Q = 0$. -/
theorem fastZ1C11_Q0_eq {z₁ z₂ lam c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁₀ : 0 < c₁₀Star) :
    fastZ1C11 z₁ z₂ lam 0 c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star =
      z₁ * c₁₀Star *
        (1 / (z₁ - z₂) * (z₁ * (c₂B1 / c₂B0) - z₂ * (c₁B1 / c₁B0)) +
          wFunc z₁ z₂ lam c₁B0 c₂B0 + 2 * (lam * z₁ - z₂) / z₂ * c₁₀Star) := by
  have hzz : z₁ - z₂ ≠ 0 := by linarith
  rw [fastZ1C11_def, sigmaVal_apply]
  field_simp [hz₁.ne', hz₂.ne, hc₁₀.ne', hzz]
  ring

/-- Closed-form identity for `fastZ1C11` when $Q = 0$ and boundary concentrations are constant. -/
theorem fastZ1C11_Q0_const_eq {z₁ z₂ lam c₁B0 c₂B0 c₁₀Star : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁₀ : 0 < c₁₀Star) :
    fastZ1C11 z₁ z₂ lam 0 c₁B0 0 c₂B0 0 c₁₀Star =
      z₁ * c₁₀Star * (wFunc z₁ z₂ lam c₁B0 c₂B0 + 2 * (lam * z₁ - z₂) / z₂ * c₁₀Star) := by
  rw [fastZ1C11_Q0_eq hz₁ hz₂ hc₁₀]; ring

/-- Charge-density identity $z_1 c_{11}^* = \mathrm{fastZ1C11}$. -/
theorem z1_mul_fastC11_eq {z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star : ℝ} (hz₁ : z₁ ≠ 0) :
    z₁ * fastC11 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star =
      fastZ1C11 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star := by
  rw [fastC11_def]; field_simp [hz₁]

/-- Charge-density identity $-z_2 c_{21}^* = \mathrm{fastZ1C11}$. -/
theorem neg_z2_mul_fastC21_eq {z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star : ℝ} (hz₂ : z₂ ≠ 0) :
    -z₂ * fastC21 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star =
      fastZ1C11 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star := by
  rw [fastC21_def]; field_simp [hz₂]

/-- Closed-form identity for `fastU0` when $Q = 0$. -/
theorem fastU0_Q0_eq {z₁ z₂ φB0 c₁B0 c₂B0 dir : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0) :
    fastU0 z₁ z₂ 0 φB0 c₁B0 c₂B0 (fastEquilPhi0Q0 z₁ z₂ φB0 c₁B0 c₂B0) dir =
      dir * Real.sign (z₁ * c₁B0 + z₂ * c₂B0) *
        Real.sqrt (2 * (c₁B0 + c₂B0 + (z₁ - z₂) / (z₁ * z₂) *
          ((z₁ * c₁B0) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂B0) ^ (z₁ / (z₁ - z₂))))) := by
  rw [fastU0_def, add_zero, fastEnergyRadicand_Q0_eq hz₁ hz₂ hc₁ hc₂]

/-- Closed-form identity for `fastU1` when $Q = 0$. -/
theorem fastU1_Q0_eq (lam φB1 c₁B0 c₁B1 c₂B0 c₂B1 φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀ : ℝ) :
    fastU1 lam 0 φB1 c₁B0 c₁B1 c₂B0 c₂B1 φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀ =
      1 / u₀ * ((c₁B0 + c₂B0) * (c₁B0 + lam * c₂B0) -
        (c₁₀Star + c₂₀Star) * (c₁₀Star + lam * c₂₀Star) +
        c₁B1 + c₂B1 - c₁₁Star - c₂₁Star) := by
  rw [fastU1_def]; ring

/-- Closed-form identity for `fastU1` when $Q = 0$ and boundary concentrations are constant. -/
theorem fastU1_Q0_const_eq (lam φB1 c₁B0 c₂B0 φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀ : ℝ) :
    fastU1 lam 0 φB1 c₁B0 0 c₂B0 0 φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀ =
      1 / u₀ * ((c₁B0 + c₂B0) * (c₁B0 + lam * c₂B0) -
        (c₁₀Star + c₂₀Star) * (c₁₀Star + lam * c₂₀Star) - c₁₁Star - c₂₁Star) := by
  rw [fastU1_def]; ring

/-- Printed algebraic rearrangement of `fastPhi1` for general permanent charge $Q$. -/
theorem fastPhi1_printed_eq (z₁ z₂ lam Q φB1 c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star c₂₀Star : ℝ) :
    fastPhi1 z₁ z₂ lam Q φB1 c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star c₂₀Star =
      φB1 + z₁ * c₁₀Star / sigmaVal z₁ z₂ Q c₁₀Star *
        (c₁B1 / c₁B0 - c₂B1 / c₂B0 + (1 - lam) * (c₁B0 + c₂B0 - c₁₀Star - c₂₀Star)) -
        1 / sigmaVal z₁ z₂ Q c₁₀Star *
          (c₂B1 / c₂B0 + 2 * lam * c₂B0 + (lam + 1) * c₁B0 -
            2 * lam * c₂₀Star - (lam + 1) * c₁₀Star) * Q := by
  rw [fastPhi1_def]; ring

/-- Printed algebraic rearrangement of `fastZ1C11` for general permanent charge $Q$. -/
theorem fastZ1C11_printed_eq (z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star : ℝ) :
    fastZ1C11 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star =
      z₁ * c₁₀Star / sigmaVal z₁ z₂ Q c₁₀Star * (z₁ * c₁₀Star + Q) *
        (z₁ * (c₂B1 / c₂B0) - z₂ * (c₁B1 / c₁B0) + (z₁ - z₂) * wFunc z₁ z₂ lam c₁B0 c₂B0 +
          1 / z₂ * ((2 * (lam * z₁ - z₂) + (1 - lam) * z₂) * Q +
            2 * (lam * z₁ - z₂) * (z₁ - z₂) * c₁₀Star)) := by
  rw [fastZ1C11_def]; ring

/-- Printed form of `fastU0` on the stable manifold (`dir = 1`). -/
theorem fastU0_pos_dir_eq (z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star : ℝ) :
    fastU0 z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star 1 =
      Real.sign (z₁ * c₁B0 + z₂ * c₂B0 + Q) *
        Real.sqrt (2 * ((c₁B0 - c₁B0 * Real.exp (z₁ * (φB0 - φ₀Star))) +
          (c₂B0 - c₂B0 * Real.exp (z₂ * (φB0 - φ₀Star))) - Q * (φB0 - φ₀Star))) := by
  rw [fastU0_def, one_mul, fastEnergyRadicand_def]

/-- Printed form of `fastU0` on the unstable manifold (`dir = -1`). -/
theorem fastU0_neg_dir_eq (z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star : ℝ) :
    fastU0 z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star (-1) =
      -Real.sign (z₁ * c₁B0 + z₂ * c₂B0 + Q) *
        Real.sqrt (2 * ((c₁B0 - c₁B0 * Real.exp (z₁ * (φB0 - φ₀Star))) +
          (c₂B0 - c₂B0 * Real.exp (z₂ * (φB0 - φ₀Star))) - Q * (φB0 - φ₀Star))) := by
  rw [fastU0_def, fastEnergyRadicand_def]; ring

/-- Printed algebraic rearrangement of `fastU1` for general permanent charge $Q$. -/
theorem fastU1_printed_eq
    (lam Q φB1 c₁B0 c₁B1 c₂B0 c₂B1 φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀ : ℝ) :
    fastU1 lam Q φB1 c₁B0 c₁B1 c₂B0 c₂B1 φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀ =
      1 / u₀ * ((c₁B0 + c₂B0) * (c₁B0 + lam * c₂B0) -
        (c₁₀Star + c₂₀Star) * (c₁₀Star + lam * c₂₀Star) +
        (c₁B1 + c₂B1 - c₁₁Star - c₂₁Star) + (φ₁Star - φB1) * Q) := by
  rw [fastU1_def]; ring

/-! ### Part 3: Boundary-layer and internal-layer propositions -/

/-- Fast boundary- or internal-layer matching summary at $\tau = \tau_0$ with permanent charge $Q$
along $W^s(\mathscr{Z})$ (`dir = 1`) or $W^u(\mathscr{Z})$ (`dir = -1`): existence of smooth curves
$(\phi^*(d), c_1^*(d), c_2^*(d), u_B(d))$ with $o(d)$ expansions about
$(\phi_0^*, c_{10}^*, c_{20}^*, u_0^*)$ and slopes $(\phi_1^*, c_{11}^*, c_{21}^*, u_1^*)$,
transversal intersection of $W^{s/u}(\mathscr{Z})$ with $B_k$, heteroclinic fast orbits for small
$d$, $\omega$- and $\alpha$-limit conservation matching, and exact $d = 0$ uniqueness. -/
def IsFastLayerMatch (z₁ z₂ lam Q dir τ₀ : ℝ) (φB c₁B c₂B J₁ J₂ : ℝ → ℝ)
    (φ₀Star φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀Star u₁Star : ℝ) : Prop :=
  (∃ φStar c₁Star c₂Star uB : ℝ → ℝ,
    φStar 0 = φ₀Star ∧ c₁Star 0 = c₁₀Star ∧ c₂Star 0 = c₂₀Star ∧ uB 0 = u₀Star ∧
    HasStrictDerivAt φStar φ₁Star 0 ∧ HasStrictDerivAt c₁Star c₁₁Star 0 ∧
    HasStrictDerivAt c₂Star c₂₁Star 0 ∧ HasStrictDerivAt uB u₁Star 0 ∧
    ((fun d ↦ φStar d - (φ₀Star + φ₁Star * d)) =o[nhds 0] id) ∧
    ((fun d ↦ c₁Star d - (c₁₀Star + c₁₁Star * d)) =o[nhds 0] id) ∧
    ((fun d ↦ c₂Star d - (c₂₀Star + c₂₁Star * d)) =o[nhds 0] id) ∧
    ((fun d ↦ uB d - (u₀Star + u₁Star * d)) =o[nhds 0] id) ∧
    ∀ᶠ d in nhds 0,
      let x₀ := stateVec (φB d) (uB d) (c₁B d) (c₂B d) (J₁ d) (J₂ d) τ₀
      let pStar := stateVec (φStar d) 0 (c₁Star d) (c₂Star d) (J₁ d) (J₂ d) τ₀
      x₀ ∈ boundarySet (φB d) (c₁B d) (c₂B d) τ₀ ∧ pStar ∈ slowManifold z₁ z₂ Q ∧
      isFastOrbitToSlow z₁ z₂ lam Q d x₀ pStar dir ∧
      uB d ≠ 0 ∧ 0 < 1 - d * c₁B d - lam * d * c₂B d ∧
      (∀ EStar : (Fin 3 → ℝ) → ℝ, ∀ LStar : (Fin 3 → ℝ) →L[ℝ] ℝ,
        HasFDerivAt EStar LStar ![x₀ 0, x₀ 2, x₀ 3] →
        ∃ LG : (Fin 7 → ℝ) →L[ℝ] ℝ,
          HasFDerivAt (fun x ↦ energyFull lam Q d (x 0) (x 1) (x 2) (x 3) -
            EStar ![x 0, x 2, x 3]) LG x₀ ∧
          LinearMap.ker LG.toLinearMap ⊔ boundaryTangent = ⊤) ∧
      (∀ p' : Fin 7 → ℝ, isFastOrbitToSlow z₁ z₂ lam Q d x₀ p' dir →
        0 < p' 2 → 0 < p' 3 → 0 < 1 - d * p' 2 - lam * d * p' 3 →
        psi1Full z₁ lam d (p' 0) (p' 2) (p' 3) = psi1Full z₁ lam d (φB d) (c₁B d) (c₂B d) ∧
        psi2Full z₂ lam d (p' 0) (p' 2) (p' 3) = psi2Full z₂ lam d (φB d) (c₁B d) (c₂B d) ∧
        z₁ * p' 2 + z₂ * p' 3 + Q = 0 ∧
        energyFull lam Q d (φB d) (uB d) (c₁B d) (c₂B d) =
          energyFull lam Q d (p' 0) 0 (p' 2) (p' 3) ∧
        p' 4 = J₁ d ∧ p' 5 = J₂ d ∧ p' 6 = τ₀)) ∧
  (∀ x₀' p' : Fin 7 → ℝ, x₀' 0 = φB 0 → x₀' 2 = c₁B 0 → x₀' 3 = c₂B 0 →
    isFastOrbitToSlow z₁ z₂ lam Q 0 x₀' p' dir → 0 < p' 2 → 0 < p' 3 →
    p' 0 = φ₀Star ∧ p' 2 = c₁₀Star ∧ p' 3 = c₂₀Star ∧ x₀' 1 = u₀Star ∧
    p' 4 = x₀' 4 ∧ p' 5 = x₀' 5 ∧ p' 6 = x₀' 6)

/-- Definitional characterization of `IsFastLayerMatch`. -/
lemma IsFastLayerMatch_def (z₁ z₂ lam Q dir τ₀ : ℝ) (φB c₁B c₂B J₁ J₂ : ℝ → ℝ)
    (φ₀Star φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀Star u₁Star : ℝ) :
    IsFastLayerMatch z₁ z₂ lam Q dir τ₀ φB c₁B c₂B J₁ J₂
        φ₀Star φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀Star u₁Star ↔
      (∃ φStar c₁Star c₂Star uB : ℝ → ℝ,
        φStar 0 = φ₀Star ∧ c₁Star 0 = c₁₀Star ∧ c₂Star 0 = c₂₀Star ∧ uB 0 = u₀Star ∧
        HasStrictDerivAt φStar φ₁Star 0 ∧ HasStrictDerivAt c₁Star c₁₁Star 0 ∧
        HasStrictDerivAt c₂Star c₂₁Star 0 ∧ HasStrictDerivAt uB u₁Star 0 ∧
        ((fun d ↦ φStar d - (φ₀Star + φ₁Star * d)) =o[nhds 0] id) ∧
        ((fun d ↦ c₁Star d - (c₁₀Star + c₁₁Star * d)) =o[nhds 0] id) ∧
        ((fun d ↦ c₂Star d - (c₂₀Star + c₂₁Star * d)) =o[nhds 0] id) ∧
        ((fun d ↦ uB d - (u₀Star + u₁Star * d)) =o[nhds 0] id) ∧
        ∀ᶠ d in nhds 0,
          let x₀ := stateVec (φB d) (uB d) (c₁B d) (c₂B d) (J₁ d) (J₂ d) τ₀
          let pStar := stateVec (φStar d) 0 (c₁Star d) (c₂Star d) (J₁ d) (J₂ d) τ₀
          x₀ ∈ boundarySet (φB d) (c₁B d) (c₂B d) τ₀ ∧ pStar ∈ slowManifold z₁ z₂ Q ∧
          isFastOrbitToSlow z₁ z₂ lam Q d x₀ pStar dir ∧
          uB d ≠ 0 ∧ 0 < 1 - d * c₁B d - lam * d * c₂B d ∧
          (∀ EStar : (Fin 3 → ℝ) → ℝ, ∀ LStar : (Fin 3 → ℝ) →L[ℝ] ℝ,
            HasFDerivAt EStar LStar ![x₀ 0, x₀ 2, x₀ 3] →
            ∃ LG : (Fin 7 → ℝ) →L[ℝ] ℝ,
              HasFDerivAt (fun x ↦ energyFull lam Q d (x 0) (x 1) (x 2) (x 3) -
                EStar ![x 0, x 2, x 3]) LG x₀ ∧
              LinearMap.ker LG.toLinearMap ⊔ boundaryTangent = ⊤) ∧
          (∀ p' : Fin 7 → ℝ, isFastOrbitToSlow z₁ z₂ lam Q d x₀ p' dir →
            0 < p' 2 → 0 < p' 3 → 0 < 1 - d * p' 2 - lam * d * p' 3 →
            psi1Full z₁ lam d (p' 0) (p' 2) (p' 3) = psi1Full z₁ lam d (φB d) (c₁B d) (c₂B d) ∧
            psi2Full z₂ lam d (p' 0) (p' 2) (p' 3) = psi2Full z₂ lam d (φB d) (c₁B d) (c₂B d) ∧
            z₁ * p' 2 + z₂ * p' 3 + Q = 0 ∧
            energyFull lam Q d (φB d) (uB d) (c₁B d) (c₂B d) =
              energyFull lam Q d (p' 0) 0 (p' 2) (p' 3) ∧
            p' 4 = J₁ d ∧ p' 5 = J₂ d ∧ p' 6 = τ₀)) ∧
      (∀ x₀' p' : Fin 7 → ℝ, x₀' 0 = φB 0 → x₀' 2 = c₁B 0 → x₀' 3 = c₂B 0 →
        isFastOrbitToSlow z₁ z₂ lam Q 0 x₀' p' dir → 0 < p' 2 → 0 < p' 3 →
        p' 0 = φ₀Star ∧ p' 2 = c₁₀Star ∧ p' 3 = c₂₀Star ∧ x₀' 1 = u₀Star ∧
        p' 4 = x₀' 4 ∧ p' 5 = x₀' 5 ∧ p' 6 = x₀' 6) := by rfl

private lemma isFastLayerMatch_of_master {z₁ z₂ lam Q φB0 φB1 c₁B0 c₁B1 c₂B0 c₂B1 φ₀Star dir : ℝ}
    {φB c₁B c₂B : ℝ → ℝ} (J₁ J₂ : ℝ → ℝ) (τ₀ : ℝ)
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0)
    (hφB0 : φB 0 = φB0) (hc₁B0 : c₁B 0 = c₁B0) (hc₂B0 : c₂B 0 = c₂B0)
    (hφB : HasStrictDerivAt φB φB1 0) (hc₁B : HasStrictDerivAt c₁B c₁B1 0)
    (hc₂B : HasStrictDerivAt c₂B c₂B1 0)
    (hφ₀ : fastEquilFunc z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star = 0)
    (hq : z₁ * c₁B0 + z₂ * c₂B0 + Q ≠ 0) (hdir : dir = 1 ∨ dir = -1) :
    let c₁₀Star := c₁B0 * Real.exp (z₁ * (φB0 - φ₀Star))
    let c₂₀Star := c₂B0 * Real.exp (z₂ * (φB0 - φ₀Star))
    let φ₁Star := fastPhi1 z₁ z₂ lam Q φB1 c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star c₂₀Star
    let c₁₁Star := fastC11 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star
    let c₂₁Star := fastC21 z₁ z₂ lam Q c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star
    let u₀Star := fastU0 z₁ z₂ Q φB0 c₁B0 c₂B0 φ₀Star dir
    let u₁Star :=
      fastU1 lam Q φB1 c₁B0 c₁B1 c₂B0 c₂B1 φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀Star
    IsFastLayerMatch z₁ z₂ lam Q dir τ₀ φB c₁B c₂B J₁ J₂
      φ₀Star φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀Star u₁Star := by
  intro c₁₀Star c₂₀Star φ₁Star c₁₁Star c₂₁Star u₀Star u₁Star
  obtain ⟨φStar, c₁Star, c₂Star, uB, h01, h02, h03, h04, hd1, hd2, hd3, hd4,
    ho1, ho2, ho3, ho4, hev⟩ :=
    fastLayer_master (lam := lam) (Q := Q) (φ₀Star := φ₀Star) (dir := dir) J₁ J₂ τ₀
      hz₁ hz₂ hc₁ hc₂ hφB0 hc₁B0 hc₂B0 hφB hc₁B hc₂B hφ₀ hq hdir
  refine ⟨⟨φStar, c₁Star, c₂Star, uB, h01, h02, h03, h04, hd1, hd2, hd3, hd4,
    ho1, ho2, ho3, ho4, hev.mono fun d hd ↦ ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1,
      hd.2.2.2.2.2, fun p' horb hp2 hp3 hD ↦ by
        simpa only [stateVec_zero, stateVec_one, stateVec_two, stateVec_three, stateVec_four,
          stateVec_five, stateVec_six] using fastOrbitToSlow_matching horb hp2 hp3 hD⟩⟩,
    fun x₀' p' h0 h2 h3 horb hp2 hp3 ↦
      fastOrbitToSlow_d0_u0_eq hz₁ hz₂ hc₁ hc₂ (h0.trans hφB0) (h2.trans hc₁B0) (h3.trans hc₂B0)
        hφ₀ hq hdir horb hp2 hp3⟩

private lemma isFastLayerMatch_Q0 {z₁ z₂ lam φB0 φB1 c₁B0 c₁B1 c₂B0 c₂B1 dir : ℝ}
    {φB c₁B c₂B : ℝ → ℝ} (J₁ J₂ : ℝ → ℝ) (τ₀ : ℝ)
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁B0) (hc₂ : 0 < c₂B0)
    (hφB0 : φB 0 = φB0) (hc₁B0 : c₁B 0 = c₁B0) (hc₂B0 : c₂B 0 = c₂B0)
    (hφB : HasStrictDerivAt φB φB1 0) (hc₁B : HasStrictDerivAt c₁B c₁B1 0)
    (hc₂B : HasStrictDerivAt c₂B c₂B1 0)
    (hq : z₁ * c₁B0 + z₂ * c₂B0 ≠ 0) (hdir : dir = 1 ∨ dir = -1) :
    let φ₀Star := φB0 - Real.log (-z₂ * c₂B0 / (z₁ * c₁B0)) / (z₁ - z₂)
    let A := (z₁ * c₁B0) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂B0) ^ (z₁ / (z₁ - z₂))
    let c₁₀Star := A / z₁
    let c₂₀Star := -A / z₂
    let u₀Star := dir * Real.sign (z₁ * c₁B0 + z₂ * c₂B0) *
      Real.sqrt (2 * (c₁B0 + c₂B0 + (z₁ - z₂) / (z₁ * z₂) * A))
    let φ₁Star := φB1 + 1 / (z₁ - z₂) *
      (c₁B1 / c₁B0 - c₂B1 / c₂B0 + (1 - lam) * (c₁B0 + c₂B0 - c₁₀Star - c₂₀Star))
    let z₁c₁₁Star := z₁ * c₁₀Star *
      (1 / (z₁ - z₂) * (z₁ * (c₂B1 / c₂B0) - z₂ * (c₁B1 / c₁B0)) +
        wFunc z₁ z₂ lam c₁B0 c₂B0 + 2 * (lam * z₁ - z₂) / z₂ * c₁₀Star)
    let c₁₁Star := z₁c₁₁Star / z₁
    let c₂₁Star := -z₁c₁₁Star / z₂
    let u₁Star := 1 / u₀Star * ((c₁B0 + c₂B0) * (c₁B0 + lam * c₂B0) -
      (c₁₀Star + c₂₀Star) * (c₁₀Star + lam * c₂₀Star) + c₁B1 + c₂B1 - c₁₁Star - c₂₁Star)
    z₁ * c₁₀Star = A ∧ -z₂ * c₂₀Star = A ∧ z₁ * c₁₁Star = z₁c₁₁Star ∧ -z₂ * c₂₁Star = z₁c₁₁Star ∧
      IsFastLayerMatch z₁ z₂ lam 0 dir τ₀ φB c₁B c₂B J₁ J₂
        φ₀Star φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀Star u₁Star := by
  intro φ₀Star A c₁₀Star c₂₀Star u₀Star φ₁Star z₁c₁₁Star c₁₁Star c₂₁Star u₁Star
  have hφ₀_eq : φ₀Star = fastEquilPhi0Q0 z₁ z₂ φB0 c₁B0 c₂B0 := (fastEquilPhi0Q0_def ..).symm
  have hφ₀ := hφ₀_eq ▸ fastEquilFunc_zero_eq_zero (φB0 := φB0) hz₁ hz₂ hc₁ hc₂
  have hc₁₀_eq : c₁B0 * Real.exp (z₁ * (φB0 - φ₀Star)) = c₁₀Star := by
    rw [hφ₀_eq, show c₁₀Star = A / z₁ from rfl, eq_div_iff hz₁.ne', mul_comm]
    exact fastEquilC10Q0_eq hz₁ hz₂ hc₁ hc₂
  have hc₂₀_eq : c₂B0 * Real.exp (z₂ * (φB0 - φ₀Star)) = c₂₀Star := by
    rw [hφ₀_eq, show c₂₀Star = -A / z₂ from rfl, eq_div_iff hz₂.ne]
    linarith [fastEquilC20Q0_eq (φB0 := φB0) hz₁ hz₂ hc₁ hc₂]
  have hc₁₀_pos : 0 < c₁₀Star := hc₁₀_eq ▸ mul_pos hc₁ (Real.exp_pos _)
  have hu₀_eq : fastU0 z₁ z₂ 0 φB0 c₁B0 c₂B0 φ₀Star dir = u₀Star :=
    hφ₀_eq.symm ▸ fastU0_Q0_eq hz₁ hz₂ hc₁ hc₂
  have hφ₁_eq : fastPhi1 z₁ z₂ lam 0 φB1 c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star c₂₀Star = φ₁Star :=
    fastPhi1_Q0_eq hz₁ hz₂ hc₁₀_pos
  have hz₁c₁₁_eq : fastZ1C11 z₁ z₂ lam 0 c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star = z₁c₁₁Star :=
    fastZ1C11_Q0_eq hz₁ hz₂ hc₁₀_pos
  have hc₁₁_eq : fastC11 z₁ z₂ lam 0 c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star = c₁₁Star := by
    rw [fastC11_def, hz₁c₁₁_eq]
  have hc₂₁_eq : fastC21 z₁ z₂ lam 0 c₁B0 c₁B1 c₂B0 c₂B1 c₁₀Star = c₂₁Star := by
    rw [fastC21_def, hz₁c₁₁_eq]
  have hu₁_eq : fastU1 lam 0 φB1 c₁B0 c₁B1 c₂B0 c₂B1 φ₁Star c₁₀Star c₁₁Star c₂₀Star c₂₁Star u₀Star =
      u₁Star := fastU1_Q0_eq ..
  have hm := isFastLayerMatch_of_master (lam := lam) (Q := 0) (φ₀Star := φ₀Star) (dir := dir)
    J₁ J₂ τ₀ hz₁ hz₂ hc₁ hc₂ hφB0 hc₁B0 hc₂B0 hφB hc₁B hc₂B hφ₀ (by simpa using hq) hdir
  dsimp only at hm
  rw [hc₁₀_eq, hc₂₀_eq, hφ₁_eq, hc₁₁_eq, hc₂₁_eq, hu₀_eq, hu₁_eq] at hm
  exact ⟨by dsimp only [c₁₀Star]; field_simp [hz₁.ne'],
    by dsimp only [c₂₀Star]; field_simp [hz₂.ne],
    by dsimp only [c₁₁Star]; field_simp [hz₁.ne'],
    by dsimp only [c₂₁Star]; field_simp [hz₂.ne], hm⟩

/-- Left boundary layer at $x = 0$ with $Q = 0$: transversal intersection of the stable manifold
$W^s(\mathscr{Z}_1)$ with $B_0$ for constant boundary data $(V, l_1, l_2)$, $\omega$-limit set
characterization, exact closed-form zeroth- and first-order coefficients, and $o(d)$ expansions. -/
theorem propHS0a_part1 {z₁ z₂ lam V l₁ l₂ : ℝ} (J₁ J₂ : ℝ → ℝ)
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hq : z₁ * l₁ + z₂ * l₂ ≠ 0) :
    let φ₀L := V - Real.log (-z₂ * l₂ / (z₁ * l₁)) / (z₁ - z₂)
    let A := (z₁ * l₁) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * l₂) ^ (z₁ / (z₁ - z₂))
    let c₁₀L := A / z₁
    let c₂₀L := -A / z₂
    let u₀L := Real.sign (z₁ * l₁ + z₂ * l₂) *
      Real.sqrt (2 * (l₁ + l₂ + (z₁ - z₂) / (z₁ * z₂) * A))
    let φ₁L := (1 - lam) / (z₁ - z₂) * (l₁ + l₂ - c₁₀L - c₂₀L)
    let z₁c₁₁L := z₁ * c₁₀L * (wFunc z₁ z₂ lam l₁ l₂ + 2 * (lam * z₁ - z₂) / z₂ * c₁₀L)
    let c₁₁L := z₁c₁₁L / z₁
    let c₂₁L := -z₁c₁₁L / z₂
    let u₁L := 1 / u₀L * ((l₁ + l₂) * (l₁ + lam * l₂) -
      (c₁₀L + c₂₀L) * (c₁₀L + lam * c₂₀L) - c₁₁L - c₂₁L)
    z₁ * c₁₀L = A ∧ -z₂ * c₂₀L = A ∧ z₁ * c₁₁L = z₁c₁₁L ∧ -z₂ * c₂₁L = z₁c₁₁L ∧
      IsFastLayerMatch z₁ z₂ lam 0 1 0 (fun _ ↦ V) (fun _ ↦ l₁) (fun _ ↦ l₂) J₁ J₂
        φ₀L φ₁L c₁₀L c₁₁L c₂₀L c₂₁L u₀L u₁L := by
  have h := isFastLayerMatch_Q0 (lam := lam) (φB := fun _ ↦ V) (c₁B := fun _ ↦ l₁)
    (c₂B := fun _ ↦ l₂) (φB0 := V) (φB1 := 0) (c₁B0 := l₁) (c₁B1 := 0) (c₂B0 := l₂) (c₂B1 := 0)
    (dir := 1) J₁ J₂ 0 hz₁ hz₂ hl₁ hl₂ rfl rfl rfl (hasStrictDerivAt_const 0 V)
    (hasStrictDerivAt_const 0 l₁) (hasStrictDerivAt_const 0 l₂) hq (Or.inl rfl)
  dsimp only at h
  simp only [one_mul, zero_div, sub_zero, zero_add, mul_zero, add_zero] at h
  rwa [show ∀ x : ℝ, 1 / (z₁ - z₂) * ((1 - lam) * x) = (1 - lam) / (z₁ - z₂) * x from
    fun _ ↦ by ring] at h

/-- Internal boundary layer at $x = a^-$ with $Q = 0$: transversal intersection of the unstable
manifold $W^u(\mathscr{Z}_1)$ with $B_1$, $\alpha$-limit set characterization, exact closed-form
zeroth- and first-order coefficients, and $o(d)$ expansions. -/
theorem propHS0a_part2 {z₁ z₂ lam a φ₀a φ₁a c₁₀a c₁₁a c₂₀a c₂₁a : ℝ}
    {φa c₁a c₂a : ℝ → ℝ} (J₁ J₂ : ℝ → ℝ)
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁₀a) (hc₂ : 0 < c₂₀a)
    (hφa0 : φa 0 = φ₀a) (hc₁a0 : c₁a 0 = c₁₀a) (hc₂a0 : c₂a 0 = c₂₀a)
    (hφa : HasStrictDerivAt φa φ₁a 0) (hc₁a : HasStrictDerivAt c₁a c₁₁a 0)
    (hc₂a : HasStrictDerivAt c₂a c₂₁a 0) (hq : z₁ * c₁₀a + z₂ * c₂₀a ≠ 0) :
    let φ₀AL := φ₀a - Real.log (-z₂ * c₂₀a / (z₁ * c₁₀a)) / (z₁ - z₂)
    let A := (z₁ * c₁₀a) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂₀a) ^ (z₁ / (z₁ - z₂))
    let c₁₀AL := A / z₁
    let c₂₀AL := -A / z₂
    let u₀AL := -Real.sign (z₁ * c₁₀a + z₂ * c₂₀a) *
      Real.sqrt (2 * (c₁₀a + c₂₀a + (z₁ - z₂) / (z₁ * z₂) * A))
    let φ₁AL := φ₁a + 1 / (z₁ - z₂) *
      (c₁₁a / c₁₀a - c₂₁a / c₂₀a + (1 - lam) * (c₁₀a + c₂₀a - c₁₀AL - c₂₀AL))
    let z₁c₁₁AL := z₁ * c₁₀AL *
      (1 / (z₁ - z₂) * (z₁ * (c₂₁a / c₂₀a) - z₂ * (c₁₁a / c₁₀a)) +
        wFunc z₁ z₂ lam c₁₀a c₂₀a + 2 * (lam * z₁ - z₂) / z₂ * c₁₀AL)
    let c₁₁AL := z₁c₁₁AL / z₁
    let c₂₁AL := -z₁c₁₁AL / z₂
    let u₁AL := 1 / u₀AL * ((c₁₀a + c₂₀a) * (c₁₀a + lam * c₂₀a) -
      (c₁₀AL + c₂₀AL) * (c₁₀AL + lam * c₂₀AL) + c₁₁a + c₂₁a - c₁₁AL - c₂₁AL)
    z₁ * c₁₀AL = A ∧ -z₂ * c₂₀AL = A ∧ z₁ * c₁₁AL = z₁c₁₁AL ∧ -z₂ * c₂₁AL = z₁c₁₁AL ∧
      IsFastLayerMatch z₁ z₂ lam 0 (-1) a φa c₁a c₂a J₁ J₂
        φ₀AL φ₁AL c₁₀AL c₁₁AL c₂₀AL c₂₁AL u₀AL u₁AL := by
  have h := isFastLayerMatch_Q0 (lam := lam) (dir := -1) J₁ J₂ a hz₁ hz₂ hc₁ hc₂
    hφa0 hc₁a0 hc₂a0 hφa hc₁a hc₂a hq (Or.inr rfl)
  simpa only [neg_one_mul] using h

/-- Internal boundary layer at $x = a^+$ with general permanent charge $Q$: unique zeroth-order
equilibrium potential $\phi_0^{a,m}$, transversal intersection of $W^s(\mathscr{Z}_2)$ with $B_1$,
$\omega$-limit set characterization, repaired sign $\mathrm{sgn}(z_1 c_{10}^a + z_2 c_{20}^a + Q)$
for $u_0^{a,m}$, exact first-order coefficients, and $o(d)$ expansions. -/
theorem propHSab_part1 {z₁ z₂ lam Q a φ₀a φ₁a c₁₀a c₁₁a c₂₀a c₂₁a : ℝ}
    {φa c₁a c₂a : ℝ → ℝ} (J₁ J₂ : ℝ → ℝ)
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁₀a) (hc₂ : 0 < c₂₀a)
    (hφa0 : φa 0 = φ₀a) (hc₁a0 : c₁a 0 = c₁₀a) (hc₂a0 : c₂a 0 = c₂₀a)
    (hφa : HasStrictDerivAt φa φ₁a 0) (hc₁a : HasStrictDerivAt c₁a c₁₁a 0)
    (hc₂a : HasStrictDerivAt c₂a c₂₁a 0) (hq : z₁ * c₁₀a + z₂ * c₂₀a + Q ≠ 0) :
    (∃! φ₀ : ℝ, z₁ * c₁₀a * Real.exp (z₁ * (φ₀a - φ₀)) +
      z₂ * c₂₀a * Real.exp (z₂ * (φ₀a - φ₀)) + Q = 0) ∧
    ∀ φ₀AM : ℝ,
      z₁ * c₁₀a * Real.exp (z₁ * (φ₀a - φ₀AM)) +
        z₂ * c₂₀a * Real.exp (z₂ * (φ₀a - φ₀AM)) + Q = 0 →
      let c₁₀AM := c₁₀a * Real.exp (z₁ * (φ₀a - φ₀AM))
      let c₂₀AM := c₂₀a * Real.exp (z₂ * (φ₀a - φ₀AM))
      let u₀AM := Real.sign (z₁ * c₁₀a + z₂ * c₂₀a + Q) *
        Real.sqrt (2 * ((c₁₀a - c₁₀a * Real.exp (z₁ * (φ₀a - φ₀AM))) +
          (c₂₀a - c₂₀a * Real.exp (z₂ * (φ₀a - φ₀AM))) - Q * (φ₀a - φ₀AM)))
      let σAM := sigmaVal z₁ z₂ Q c₁₀AM
      let φ₁AM := φ₁a + z₁ * c₁₀AM / σAM *
          (c₁₁a / c₁₀a - c₂₁a / c₂₀a + (1 - lam) * (c₁₀a + c₂₀a - c₁₀AM - c₂₀AM)) -
        1 / σAM * (c₂₁a / c₂₀a + 2 * lam * c₂₀a + (lam + 1) * c₁₀a -
          2 * lam * c₂₀AM - (lam + 1) * c₁₀AM) * Q
      let z₁c₁₁AM := z₁ * c₁₀AM / σAM * (z₁ * c₁₀AM + Q) *
        (z₁ * (c₂₁a / c₂₀a) - z₂ * (c₁₁a / c₁₀a) + (z₁ - z₂) * wFunc z₁ z₂ lam c₁₀a c₂₀a +
          1 / z₂ * ((2 * (lam * z₁ - z₂) + (1 - lam) * z₂) * Q +
            2 * (lam * z₁ - z₂) * (z₁ - z₂) * c₁₀AM))
      let c₁₁AM := z₁c₁₁AM / z₁
      let c₂₁AM := -z₁c₁₁AM / z₂
      let u₁AM := 1 / u₀AM * ((c₁₀a + c₂₀a) * (c₁₀a + lam * c₂₀a) -
        (c₁₀AM + c₂₀AM) * (c₁₀AM + lam * c₂₀AM) +
        (c₁₁a + c₂₁a - c₁₁AM - c₂₁AM) + (φ₁AM - φ₁a) * Q)
      z₁ * c₁₁AM = z₁c₁₁AM ∧ -z₂ * c₂₁AM = z₁c₁₁AM ∧
        IsFastLayerMatch z₁ z₂ lam Q 1 a φa c₁a c₂a J₁ J₂
          φ₀AM φ₁AM c₁₀AM c₁₁AM c₂₀AM c₂₁AM u₀AM u₁AM := by
  refine ⟨by simpa only [fastEquilFunc_def] using
      existsUnique_fastEquilPhi0 (Q := Q) (φB0 := φ₀a) hz₁ hz₂ hc₁ hc₂, fun φ₀AM hφ₀ ↦ ?_⟩
  intro c₁₀AM c₂₀AM u₀AM σAM φ₁AM z₁c₁₁AM c₁₁AM c₂₁AM u₁AM
  have hφ₀' : fastEquilFunc z₁ z₂ Q φ₀a c₁₀a c₂₀a φ₀AM = 0 := by rwa [fastEquilFunc_def]
  have hm := isFastLayerMatch_of_master (lam := lam) (Q := Q) (φ₀Star := φ₀AM) (dir := 1)
    J₁ J₂ a hz₁ hz₂ hc₁ hc₂ hφa0 hc₁a0 hc₂a0 hφa hc₁a hc₂a hφ₀' hq (Or.inl rfl)
  dsimp only at hm
  rw [fastPhi1_printed_eq, fastC11_def, fastC21_def, fastZ1C11_printed_eq, fastU0_pos_dir_eq,
    fastU1_printed_eq] at hm
  exact ⟨by dsimp only [c₁₁AM]; field_simp [hz₁.ne'],
    by dsimp only [c₂₁AM]; field_simp [hz₂.ne], hm⟩

/-- Internal boundary layer at $x = b^-$ with general permanent charge $Q$: unique zeroth-order
equilibrium potential $\phi_0^{b,m}$, transversal intersection of $W^u(\mathscr{Z}_2)$ with $B_2$,
$\alpha$-limit set characterization, repaired sign $-\mathrm{sgn}(z_1 c_{10}^b + z_2 c_{20}^b + Q)$
for $u_0^{b,m}$, exact first-order coefficients, and $o(d)$ expansions. -/
theorem propHSab_part2 {z₁ z₂ lam Q b φ₀b φ₁b c₁₀b c₁₁b c₂₀b c₂₁b : ℝ}
    {φb c₁b c₂b : ℝ → ℝ} (J₁ J₂ : ℝ → ℝ)
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁₀b) (hc₂ : 0 < c₂₀b)
    (hφb0 : φb 0 = φ₀b) (hc₁b0 : c₁b 0 = c₁₀b) (hc₂b0 : c₂b 0 = c₂₀b)
    (hφb : HasStrictDerivAt φb φ₁b 0) (hc₁b : HasStrictDerivAt c₁b c₁₁b 0)
    (hc₂b : HasStrictDerivAt c₂b c₂₁b 0) (hq : z₁ * c₁₀b + z₂ * c₂₀b + Q ≠ 0) :
    (∃! φ₀ : ℝ, z₁ * c₁₀b * Real.exp (z₁ * (φ₀b - φ₀)) +
      z₂ * c₂₀b * Real.exp (z₂ * (φ₀b - φ₀)) + Q = 0) ∧
    ∀ φ₀BM : ℝ,
      z₁ * c₁₀b * Real.exp (z₁ * (φ₀b - φ₀BM)) +
        z₂ * c₂₀b * Real.exp (z₂ * (φ₀b - φ₀BM)) + Q = 0 →
      let c₁₀BM := c₁₀b * Real.exp (z₁ * (φ₀b - φ₀BM))
      let c₂₀BM := c₂₀b * Real.exp (-z₂ * (φ₀BM - φ₀b))
      let u₀BM := -Real.sign (z₁ * c₁₀b + z₂ * c₂₀b + Q) *
        Real.sqrt (2 * ((c₁₀b - c₁₀b * Real.exp (z₁ * (φ₀b - φ₀BM))) +
          (c₂₀b - c₂₀b * Real.exp (z₂ * (φ₀b - φ₀BM))) - Q * (φ₀b - φ₀BM)))
      let σBM := sigmaVal z₁ z₂ Q c₁₀BM
      let φ₁BM := φ₁b + z₁ * c₁₀BM / σBM *
          (c₁₁b / c₁₀b - c₂₁b / c₂₀b + (1 - lam) * (c₁₀b + c₂₀b - c₁₀BM - c₂₀BM)) -
        1 / σBM * (c₂₁b / c₂₀b + 2 * lam * c₂₀b + (lam + 1) * c₁₀b -
          2 * lam * c₂₀BM - (lam + 1) * c₁₀BM) * Q
      let z₁c₁₁BM := z₁ * c₁₀BM / σBM * (z₁ * c₁₀BM + Q) *
        (z₁ * (c₂₁b / c₂₀b) - z₂ * (c₁₁b / c₁₀b) + (z₁ - z₂) * wFunc z₁ z₂ lam c₁₀b c₂₀b +
          1 / z₂ * ((2 * (lam * z₁ - z₂) + (1 - lam) * z₂) * Q +
            2 * (lam * z₁ - z₂) * (z₁ - z₂) * c₁₀BM))
      let c₁₁BM := z₁c₁₁BM / z₁
      let c₂₁BM := -z₁c₁₁BM / z₂
      let u₁BM := 1 / u₀BM * ((c₁₀b + c₂₀b) * (c₁₀b + lam * c₂₀b) -
        (c₁₀BM + c₂₀BM) * (c₁₀BM + lam * c₂₀BM) +
        (c₁₁b + c₂₁b - c₁₁BM - c₂₁BM) + (φ₁BM - φ₁b) * Q)
      z₁ * c₁₁BM = z₁c₁₁BM ∧ -z₂ * c₂₁BM = z₁c₁₁BM ∧
        IsFastLayerMatch z₁ z₂ lam Q (-1) b φb c₁b c₂b J₁ J₂
          φ₀BM φ₁BM c₁₀BM c₁₁BM c₂₀BM c₂₁BM u₀BM u₁BM := by
  refine ⟨by simpa only [fastEquilFunc_def] using
      existsUnique_fastEquilPhi0 (Q := Q) (φB0 := φ₀b) hz₁ hz₂ hc₁ hc₂, fun φ₀BM hφ₀ ↦ ?_⟩
  intro c₁₀BM c₂₀BM u₀BM σBM φ₁BM z₁c₁₁BM c₁₁BM c₂₁BM u₁BM
  have hφ₀' : fastEquilFunc z₁ z₂ Q φ₀b c₁₀b c₂₀b φ₀BM = 0 := by rwa [fastEquilFunc_def]
  have hc₂₀_eq : c₂₀b * Real.exp (z₂ * (φ₀b - φ₀BM)) = c₂₀BM := by
    dsimp only [c₂₀BM]; congr 2; ring
  have hm := isFastLayerMatch_of_master (lam := lam) (Q := Q) (φ₀Star := φ₀BM) (dir := -1)
    J₁ J₂ b hz₁ hz₂ hc₁ hc₂ hφb0 hc₁b0 hc₂b0 hφb hc₁b hc₂b hφ₀' hq (Or.inr rfl)
  dsimp only at hm
  rw [hc₂₀_eq, fastPhi1_printed_eq, fastC11_def, fastC21_def, fastZ1C11_printed_eq,
    fastU0_neg_dir_eq, fastU1_printed_eq] at hm
  exact ⟨by dsimp only [c₁₁BM]; field_simp [hz₁.ne'],
    by dsimp only [c₂₁BM]; field_simp [hz₂.ne], hm⟩

/-- Internal boundary layer at $x = b^+$ with $Q = 0$: transversal intersection of the stable
manifold $W^s(\mathscr{Z}_3)$ with $B_2$, $\omega$-limit set characterization, repaired sign
$+\mathrm{sgn}(z_1 c_{10}^b + z_2 c_{20}^b)$ for $u_0^{b,r}$, exact closed-form zeroth- and
first-order coefficients, and $o(d)$ expansions. -/
theorem propHSb1_part1 {z₁ z₂ lam b φ₀b φ₁b c₁₀b c₁₁b c₂₀b c₂₁b : ℝ}
    {φb c₁b c₂b : ℝ → ℝ} (J₁ J₂ : ℝ → ℝ)
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hc₁ : 0 < c₁₀b) (hc₂ : 0 < c₂₀b)
    (hφb0 : φb 0 = φ₀b) (hc₁b0 : c₁b 0 = c₁₀b) (hc₂b0 : c₂b 0 = c₂₀b)
    (hφb : HasStrictDerivAt φb φ₁b 0) (hc₁b : HasStrictDerivAt c₁b c₁₁b 0)
    (hc₂b : HasStrictDerivAt c₂b c₂₁b 0) (hq : z₁ * c₁₀b + z₂ * c₂₀b ≠ 0) :
    let φ₀BR := φ₀b - Real.log (-z₂ * c₂₀b / (z₁ * c₁₀b)) / (z₁ - z₂)
    let A := (z₁ * c₁₀b) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂₀b) ^ (z₁ / (z₁ - z₂))
    let c₁₀BR := A / z₁
    let c₂₀BR := -A / z₂
    let u₀BR := Real.sign (z₁ * c₁₀b + z₂ * c₂₀b) *
      Real.sqrt (2 * (c₁₀b + c₂₀b + (z₁ - z₂) / (z₁ * z₂) * A))
    let φ₁BR := φ₁b + 1 / (z₁ - z₂) *
      (c₁₁b / c₁₀b - c₂₁b / c₂₀b + (1 - lam) * (c₁₀b + c₂₀b - c₁₀BR - c₂₀BR))
    let z₁c₁₁BR := z₁ * c₁₀BR *
      (1 / (z₁ - z₂) * (z₁ * (c₂₁b / c₂₀b) - z₂ * (c₁₁b / c₁₀b)) +
        wFunc z₁ z₂ lam c₁₀b c₂₀b + 2 * (lam * z₁ - z₂) / z₂ * c₁₀BR)
    let c₁₁BR := z₁c₁₁BR / z₁
    let c₂₁BR := -z₁c₁₁BR / z₂
    let u₁BR := 1 / u₀BR * ((c₁₀b + c₂₀b) * (c₁₀b + lam * c₂₀b) -
      (c₁₀BR + c₂₀BR) * (c₁₀BR + lam * c₂₀BR) + c₁₁b + c₂₁b - c₁₁BR - c₂₁BR)
    z₁ * c₁₀BR = A ∧ -z₂ * c₂₀BR = A ∧ z₁ * c₁₁BR = z₁c₁₁BR ∧ -z₂ * c₂₁BR = z₁c₁₁BR ∧
      IsFastLayerMatch z₁ z₂ lam 0 1 b φb c₁b c₂b J₁ J₂
        φ₀BR φ₁BR c₁₀BR c₁₁BR c₂₀BR c₂₁BR u₀BR u₁BR := by
  have h := isFastLayerMatch_Q0 (lam := lam) (dir := 1) J₁ J₂ b hz₁ hz₂ hc₁ hc₂
    hφb0 hc₁b0 hc₂b0 hφb hc₁b hc₂b hq (Or.inl rfl)
  simpa only [one_mul] using h

/-- Right boundary layer at $x = 1$ with $Q = 0$: transversal intersection of the unstable manifold
$W^u(\mathscr{Z}_3)$ with $B_3$ for constant boundary data $(0, r_1, r_2)$, $\alpha$-limit set
characterization, exact closed-form zeroth- and first-order coefficients, and $o(d)$ expansions. -/
theorem propHSb1_part2 {z₁ z₂ lam r₁ r₂ : ℝ} (J₁ J₂ : ℝ → ℝ)
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hq : z₁ * r₁ + z₂ * r₂ ≠ 0) :
    let φ₀R := -Real.log (-z₂ * r₂ / (z₁ * r₁)) / (z₁ - z₂)
    let A := (z₁ * r₁) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * r₂) ^ (z₁ / (z₁ - z₂))
    let c₁₀R := A / z₁
    let c₂₀R := -A / z₂
    let u₀R := -Real.sign (z₁ * r₁ + z₂ * r₂) *
      Real.sqrt (2 * (r₁ + r₂ + (z₁ - z₂) / (z₁ * z₂) * A))
    let φ₁R := (1 - lam) / (z₁ - z₂) * (r₁ + r₂ - c₁₀R - c₂₀R)
    let z₁c₁₁R := z₁ * c₁₀R * (wFunc z₁ z₂ lam r₁ r₂ + 2 * (lam * z₁ - z₂) / z₂ * c₁₀R)
    let c₁₁R := z₁c₁₁R / z₁
    let c₂₁R := -z₁c₁₁R / z₂
    let u₁R := 1 / u₀R * ((r₁ + r₂) * (r₁ + lam * r₂) -
      (c₁₀R + c₂₀R) * (c₁₀R + lam * c₂₀R) - c₁₁R - c₂₁R)
    z₁ * c₁₀R = A ∧ -z₂ * c₂₀R = A ∧ z₁ * c₁₁R = z₁c₁₁R ∧ -z₂ * c₂₁R = z₁c₁₁R ∧
      IsFastLayerMatch z₁ z₂ lam 0 (-1) 1 (fun _ ↦ 0) (fun _ ↦ r₁) (fun _ ↦ r₂) J₁ J₂
        φ₀R φ₁R c₁₀R c₁₁R c₂₀R c₂₁R u₀R u₁R := by
  have h := isFastLayerMatch_Q0 (lam := lam) (φB := fun _ ↦ 0) (c₁B := fun _ ↦ r₁)
    (c₂B := fun _ ↦ r₂) (φB0 := 0) (φB1 := 0) (c₁B0 := r₁) (c₁B1 := 0) (c₂B0 := r₂) (c₂B1 := 0)
    (dir := -1) J₁ J₂ 1 hz₁ hz₂ hr₁ hr₂ rfl rfl rfl (hasStrictDerivAt_const 0 0)
    (hasStrictDerivAt_const 0 r₁) (hasStrictDerivAt_const 0 r₂) hq (Or.inr rfl)
  dsimp only at h
  simp only [neg_one_mul, zero_div, sub_zero, zero_sub, zero_add, mul_zero, add_zero] at h
  rwa [show -(Real.log (-z₂ * r₂ / (z₁ * r₁)) / (z₁ - z₂)) =
      -Real.log (-z₂ * r₂ / (z₁ * r₁)) / (z₁ - z₂) from (neg_div ..).symm,
    show ∀ x : ℝ, 1 / (z₁ - z₂) * ((1 - lam) * x) = (1 - lam) / (z₁ - z₂) * x from
      fun _ ↦ by ring] at h

/-! ### Part 4: Literal sign-erratum counterexamples -/

private lemma propHSab_u0_literal_counterexample_aux {dir : ℝ} (hdir : dir = 1 ∨ dir = -1) :
    ∃ φ₀M : ℝ,
      (0 : ℝ) < 1 ∧ (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      (1 : ℝ) * 1 + (-1) * 2 ≠ 0 ∧ (1 : ℝ) * 1 + (-1) * 2 + 2 ≠ 0 ∧
      fastEquilFunc 1 (-1) 2 0 1 2 φ₀M = 0 ∧
      let u₀Lit : ℝ := dir * Real.sign ((1 : ℝ) * 1 + (-1) * 2) *
        Real.sqrt (fastEnergyRadicand 1 (-1) 2 0 1 2 φ₀M)
      u₀Lit ≠ fastU0 1 (-1) 2 0 1 2 φ₀M dir ∧
      ∀ x₀ pStar : Fin 7 → ℝ,
        x₀ 0 = 0 → x₀ 1 = u₀Lit → x₀ 2 = 1 → x₀ 3 = 2 →
        0 < pStar 2 → 0 < pStar 3 →
        ¬isFastOrbitToSlow 1 (-1) 1 2 0 x₀ pStar dir := by
  have hz₁ : (0 : ℝ) < 1 := by norm_num
  have hz₂ : (-1 : ℝ) < 0 := by norm_num
  have hc₁ : (0 : ℝ) < 1 := by norm_num
  have hc₂ : (0 : ℝ) < 2 := by norm_num
  have hq : (1 : ℝ) * 1 + (-1) * 2 + 2 ≠ 0 := by norm_num
  obtain ⟨φ₀M, hφ₀, -⟩ := existsUnique_fastEquilPhi0 (Q := 2) (φB0 := 0) hz₁ hz₂ hc₁ hc₂
  have hsq_pos : 0 < Real.sqrt (fastEnergyRadicand 1 (-1) 2 0 1 2 φ₀M) :=
    Real.sqrt_pos.mpr (fastEnergyRadicand_pos hz₁ hz₂ hc₁ hc₂ hφ₀ hq)
  have hne : dir * Real.sign ((1 : ℝ) * 1 + (-1) * 2) *
      Real.sqrt (fastEnergyRadicand 1 (-1) 2 0 1 2 φ₀M) ≠
      fastU0 1 (-1) 2 0 1 2 φ₀M dir := by
    rw [fastU0_def, Real.sign_of_neg (by norm_num), Real.sign_of_pos (by norm_num)]
    rcases hdir with rfl | rfl <;> linarith
  exact ⟨φ₀M, hz₁, hz₂, by norm_num, hc₁, hc₂, by norm_num, hq, hφ₀, hne,
    fun x₀ pStar h0 h1 h2 h3 hp2 hp3 horb ↦ hne (h1.symm.trans
      (fastOrbitToSlow_d0_u0_eq hz₁ hz₂ hc₁ hc₂ h0 h2 h3 hφ₀ hq hdir horb hp2 hp3).2.2.2.1)⟩

/-- Counterexample showing that omitting $+ Q$ from the sign factor of $u_0^{a,m}$ on the stable
manifold $W^s(\mathscr{Z}_2)$ fails to match any $d = 0$ heteroclinic fast orbit. -/
theorem propHSab_part1_u0_literal_counterexample :
    let z₁ : ℝ := 1; let z₂ : ℝ := -1; let lam : ℝ := 1; let Q : ℝ := 2
    let φ₀a : ℝ := 0; let c₁₀a : ℝ := 1; let c₂₀a : ℝ := 2
    ∃ φ₀AM : ℝ,
      0 < z₁ ∧ z₂ < 0 ∧ 0 < lam ∧ 0 < c₁₀a ∧ 0 < c₂₀a ∧
      z₁ * c₁₀a + z₂ * c₂₀a ≠ 0 ∧ z₁ * c₁₀a + z₂ * c₂₀a + Q ≠ 0 ∧
      fastEquilFunc z₁ z₂ Q φ₀a c₁₀a c₂₀a φ₀AM = 0 ∧
      let u₀Lit : ℝ := Real.sign (z₁ * c₁₀a + z₂ * c₂₀a) *
        Real.sqrt (fastEnergyRadicand z₁ z₂ Q φ₀a c₁₀a c₂₀a φ₀AM)
      u₀Lit ≠ fastU0 z₁ z₂ Q φ₀a c₁₀a c₂₀a φ₀AM 1 ∧
      ∀ x₀ pStar : Fin 7 → ℝ,
        x₀ 0 = φ₀a → x₀ 1 = u₀Lit → x₀ 2 = c₁₀a → x₀ 3 = c₂₀a →
        0 < pStar 2 → 0 < pStar 3 →
        ¬isFastOrbitToSlow z₁ z₂ lam Q 0 x₀ pStar 1 := by
  simpa only [one_mul] using propHSab_u0_literal_counterexample_aux (Or.inl rfl)

/-- Counterexample showing that omitting $+ Q$ from the sign factor of $u_0^{b,m}$ on the unstable
manifold $W^u(\mathscr{Z}_2)$ fails to match any $d = 0$ heteroclinic fast orbit. -/
theorem propHSab_part2_u0_literal_counterexample :
    let z₁ : ℝ := 1; let z₂ : ℝ := -1; let lam : ℝ := 1; let Q : ℝ := 2
    let φ₀b : ℝ := 0; let c₁₀b : ℝ := 1; let c₂₀b : ℝ := 2
    ∃ φ₀BM : ℝ,
      0 < z₁ ∧ z₂ < 0 ∧ 0 < lam ∧ 0 < c₁₀b ∧ 0 < c₂₀b ∧
      z₁ * c₁₀b + z₂ * c₂₀b ≠ 0 ∧ z₁ * c₁₀b + z₂ * c₂₀b + Q ≠ 0 ∧
      fastEquilFunc z₁ z₂ Q φ₀b c₁₀b c₂₀b φ₀BM = 0 ∧
      let u₀Lit : ℝ := -Real.sign (z₁ * c₁₀b + z₂ * c₂₀b) *
        Real.sqrt (fastEnergyRadicand z₁ z₂ Q φ₀b c₁₀b c₂₀b φ₀BM)
      u₀Lit ≠ fastU0 z₁ z₂ Q φ₀b c₁₀b c₂₀b φ₀BM (-1) ∧
      ∀ x₀ pStar : Fin 7 → ℝ,
        x₀ 0 = φ₀b → x₀ 1 = u₀Lit → x₀ 2 = c₁₀b → x₀ 3 = c₂₀b →
        0 < pStar 2 → 0 < pStar 3 →
        ¬isFastOrbitToSlow z₁ z₂ lam Q 0 x₀ pStar (-1) := by
  simpa only [neg_one_mul] using propHSab_u0_literal_counterexample_aux (Or.inr rfl)

/-- Counterexample showing that the extraneous minus sign in the literal formula for $u_0^{b,r}$ on
the stable manifold $W^s(\mathscr{Z}_3)$ with $Q = 0$ fails to match any $d = 0$ heteroclinic fast
orbit. -/
theorem propHSb1_part1_u0_literal_counterexample :
    let z₁ : ℝ := 1; let z₂ : ℝ := -1; let lam : ℝ := 1
    let φ₀b : ℝ := 0; let c₁₀b : ℝ := 2; let c₂₀b : ℝ := 1
    let φ₀BR : ℝ := fastEquilPhi0Q0 z₁ z₂ φ₀b c₁₀b c₂₀b
    let u₀Lit : ℝ := -Real.sign (z₁ * c₁₀b + z₂ * c₂₀b) *
      Real.sqrt (2 * (c₁₀b + c₂₀b + (z₁ - z₂) / (z₁ * z₂) *
        ((z₁ * c₁₀b) ^ (-z₂ / (z₁ - z₂)) * (-z₂ * c₂₀b) ^ (z₁ / (z₁ - z₂)))))
    0 < z₁ ∧ z₂ < 0 ∧ 0 < lam ∧ 0 < c₁₀b ∧ 0 < c₂₀b ∧ z₁ * c₁₀b + z₂ * c₂₀b ≠ 0 ∧
    u₀Lit ≠ fastU0 z₁ z₂ 0 φ₀b c₁₀b c₂₀b φ₀BR 1 ∧
    ∀ x₀ pStar : Fin 7 → ℝ,
      x₀ 0 = φ₀b → x₀ 1 = u₀Lit → x₀ 2 = c₁₀b → x₀ 3 = c₂₀b →
      0 < pStar 2 → 0 < pStar 3 →
      ¬isFastOrbitToSlow z₁ z₂ lam 0 0 x₀ pStar 1 := by
  intro z₁ z₂ lam φ₀b c₁₀b c₂₀b φ₀BR u₀Lit
  have hz₁ : (0 : ℝ) < z₁ := by norm_num [z₁]
  have hz₂ : z₂ < (0 : ℝ) := by norm_num [z₂]
  have hc₁ : (0 : ℝ) < c₁₀b := by norm_num [c₁₀b]
  have hc₂ : (0 : ℝ) < c₂₀b := by norm_num [c₂₀b]
  have hq : z₁ * c₁₀b + z₂ * c₂₀b ≠ 0 := by norm_num [z₁, z₂, c₁₀b, c₂₀b]
  have hφ₀ := fastEquilFunc_zero_eq_zero (φB0 := φ₀b) hz₁ hz₂ hc₁ hc₂
  have hrad_eq := fastEnergyRadicand_Q0_eq (φB0 := φ₀b) hz₁ hz₂ hc₁ hc₂
  have hsq_pos : 0 < Real.sqrt (fastEnergyRadicand z₁ z₂ 0 φ₀b c₁₀b c₂₀b φ₀BR) :=
    Real.sqrt_pos.mpr (fastEnergyRadicand_pos hz₁ hz₂ hc₁ hc₂ hφ₀ (by simpa using hq))
  have hne : u₀Lit ≠ fastU0 z₁ z₂ 0 φ₀b c₁₀b c₂₀b φ₀BR 1 := by
    dsimp only [u₀Lit, φ₀BR]
    rw [← hrad_eq, fastU0_def, add_zero, Real.sign_of_pos (by norm_num [z₁, z₂, c₁₀b, c₂₀b])]
    linarith
  exact ⟨hz₁, hz₂, by norm_num [lam], hc₁, hc₂, hq, hne, fun x₀ pStar h0 h1 h2 h3 hp2 hp3 horb ↦
    hne (h1.symm.trans (fastOrbitToSlow_d0_u0_eq hz₁ hz₂ hc₁ hc₂ h0 h2 h3 hφ₀
      (by simpa using hq) (Or.inl rfl) horb hp2 hp3).2.2.2.1)⟩

end Papers.arxiv_2203_09113
