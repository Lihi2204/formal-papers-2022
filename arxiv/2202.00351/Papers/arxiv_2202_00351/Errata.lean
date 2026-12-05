module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Khasawneh, Mohammed F. Daqaq,
   "Response Behavior of Bi-stable Point Wave Energy Absorbers under Harmonic Wave Excitations",
   arXiv:2202.00351, https://arxiv.org/abs/2202.00351. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00351.BifurcationStability
public import Papers.arxiv_2202_00351.Model
public import Papers.arxiv_2202_00351.MultipleScales
public import Papers.arxiv_2202_00351.PeriodDoubling
public import Papers.arxiv_2202_00351.RadiationIntegral
public import Papers.arxiv_2202_00351.SymmetryBreaking

/-!
# Counterexamples and Exact Repairs for Compiled-TeX Discrepancies

This module collects compiling, intended-domain counterexamples and exact algebraic comparisons
for the six typographical/algebraic discrepancies identified in
`main.tex` (`arXiv:2202.00351v1`), verified under standard Lean
axioms.

## Main declarations

- `errata_nondim_counterexample`: nondimensional group prefactors `δ₁`, `g_wave`, and `h̄` in
  Section 3.1 (`\label{eq:ComminsWN}`).
- `errata_radiation_coeff_counterexample`: transposed `(λ₂, λ₃)` terms in
  `\label{eq:C_1 -intrawell}`, `\label{eq:C_2 -interwell}`, and `\label{eq:C_3 -pd}`, and the
  `G₀^{2/3}` vs `G₀^{3/2}` exponent in `\label{eq:C_3 -pd}`.
- `errata_multiScale_second_counterexample`: second-order multiple-scales derivative operator
  `ε² D₁²` vs `ε² D₁` in `\label{eq:time scales_intra}`.
- `errata_cyclicFold1_counterexample`: leading coefficients of the inter-well cyclic-fold octic
  polynomial in `\label{eq: CF1}`.
- `errata_interWellVoltage_power_counterexample`: steady-state inter-well voltage amplitude
  frequency (`Ω` vs `ωn`) in `\label{eq: interwell oscillations}` and truncated `O(γ³), O(γ⁴)`
  terms in `\label{eq: POWER interwell}`.
- `errata_sbCoeffK0_counterexample`: quadratic `R₁² / 2` vs linear `R₁ / 2` term in `K₀` in
  Appendix B (`\label{Apndx: Parametric constants}`).
-/

public section

namespace Papers.arxiv_2202_00351

/-- Counterexample on genuine hemispherical-buoy physical parameters (`R = 5`, `ρ = 1025`,
`g = 49 / 5`, `m = 2 M`, `mInf = M / 2`, `A_wave = 1 / 2`, `Ω = 2`, `B_bar = 1 / 4`, `h₀ = 1`)
showing that the three nondimensional groups printed in Section 3.1 (`\label{eq:ComminsWN}`)
differ from the exact rescaling of `\label{eq:Subeq1}` and `\label{eq:Haskind}`. -/
theorem errata_nondim_counterexample :
    let R : ℝ := 5
    let ρ : ℝ := 1025
    let g : ℝ := 49 / 5
    let M : ℝ := 2 / 3 * Real.pi * R ^ 3 * ρ
    let m : ℝ := 2 * M
    let mInf : ℝ := M / 2
    let A_wave : ℝ := 1 / 2
    let Ω : ℝ := 2
    let B_bar : ℝ := 1 / 4
    let ω : ℝ := Ω * Real.sqrt (g / R)
    let B : ℝ := M * ω * B_bar
    let h₀ : ℝ := 1
    M / (m + mInf) ≠ (m + mInf) / M ∧
    haskindForceAmp A_wave ρ g ω B / ((m + mInf) * g) ≠
      (A_wave * M / (R * (m + mInf))) * Ω * Real.sqrt (3 * B_bar / Real.pi) ∧
    h₀ / (M * g / R) ≠ (h₀ / M) * Real.sqrt (R / g) := by
  intro R ρ g M m mInf A_wave Ω B_bar ω B h₀
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM_pos : 0 < M := by dsimp only [M, R, ρ]; positivity
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hg_pos : 0 < g := by dsimp only [g]; norm_num
  have hR_pos : 0 < R := by dsimp only [R]; norm_num
  have hsqrt_gR : 0 < Real.sqrt (g / R) := Real.sqrt_pos.mpr (div_pos hg_pos hR_pos)
  have hω_pos : 0 < ω := by dsimp only [ω, Ω]; positivity
  have hm_ne : m + mInf ≠ 0 := by dsimp only [m, mInf]; linarith
  have hΩ_eq : Ω = ω / Real.sqrt (g / R) := by
    dsimp only [ω]; rw [mul_div_cancel_right₀ _ hsqrt_gR.ne']
  have hρ_pos : 0 < ρ := by change (0 : ℝ) < 1025; norm_num
  have hId := haskindForceAmp_div_eq_dimlessHaskindForceAmp
    (A_wave := A_wave) (B := B) (B_bar := B_bar)
    hR_pos hg_pos hρ_pos hω_pos hm_ne rfl rfl hΩ_eq
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [m, mInf]
    intro heq
    have h1 : M / (2 * M + M / 2) = 2 / 5 := by field_simp [hM_ne]; ring
    have h2 : (2 * M + M / 2) / M = 5 / 2 := by field_simp [hM_ne]; ring
    linarith
  · rw [hId, dimlessHaskindForceAmp_apply]
    have hsqrt_B : 0 < Real.sqrt (3 * B_bar / Real.pi) := by
      dsimp only [B_bar]; exact Real.sqrt_pos.mpr (by positivity)
    have hpref : 0 < A_wave * M / (R * (m + mInf)) := by
      dsimp only [A_wave, R, m, mInf]; positivity
    intro heq
    have h1 : (1 / Ω) = Ω := mul_left_cancel₀ hpref.ne'
      (mul_right_cancel₀ hsqrt_B.ne' heq)
    dsimp only [Ω] at h1; norm_num at h1
  · intro heq
    have hleft : h₀ / (M * g / R) = (1 / M) * (R / g) := by
      dsimp only [h₀]; field_simp [hM_ne, hg_pos.ne', hR_pos.ne']
    have hright : (h₀ / M) * Real.sqrt (R / g) = (1 / M) * Real.sqrt (R / g) := by
      dsimp only [h₀]
    rw [hleft, hright] at heq
    have hsq_eq : R / g = Real.sqrt (R / g) :=
      mul_left_cancel₀ (one_div_ne_zero hM_ne) heq
    have hrg_val : R / g = 25 / 49 := by dsimp only [R, g]; norm_num
    have hsqrt_val : Real.sqrt (R / g) = 5 / 7 := by
      rw [hrg_val, show (25 : ℝ) / 49 = (5 / 7) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith

/-- Counterexample at Table 1 parameters `(μ, λ₁, λ₂, λ₃) = (0.8, -0.44, 0.62, 0.24)` and `ω = 1`
showing that swapping `(λ₂, λ₃) ↦ (λ₃, -λ₂)` in `\label{eq:C_1 -intrawell}` /
`\label{eq:C_2 -interwell}` / `\label{eq:C_3 -pd}` reverses the sign of the radiation damping
coefficient `radXiBar` from positive to negative, and that `G₀^{2/3} ≠ G₀^{3/2}` at `G₀ = 8`. -/
theorem errata_radiation_coeff_counterexample :
    0 < radXiBar (4 / 5) (-44 / 100) (62 / 100) (24 / 100) 1 ∧
    radXiBar (4 / 5) (-44 / 100) (24 / 100) (-62 / 100) 1 < 0 ∧
    (8 : ℝ) ^ ((2 : ℝ) / 3) ≠ (8 : ℝ) ^ ((3 : ℝ) / 2) := by
  refine ⟨radXiBar_table1_one_pos, ?_, ?_⟩
  · rw [radXiBar_def]; norm_num
  · have h23 : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have h32 : (8 : ℝ) ^ ((3 : ℝ) / 2) = 16 * Real.sqrt 2 := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow,
        show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring
    rw [h23, h32]
    have hgt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- Counterexample showing that for `F(T₀, T₁, T₂) = T₁²` and `ε = 1`, the second derivative of
`t ↦ F(t, ε t, ε² t)` at `t = 0` equals `ε² D₁² F(0, 0, 0) = 2`, whereas the printed
`\label{eq:time scales_intra}` term `ε² D₁ F(0, 0, 0)` equals `0`. -/
theorem errata_multiScale_second_counterexample :
    let F : ℝ → ℝ → ℝ → ℝ := fun _ T₁ _ ↦ T₁ ^ 2
    let ε : ℝ := 1
    deriv (deriv (fun t : ℝ ↦ F t (ε * t) (ε ^ 2 * t))) 0 = 2 ∧
    ε ^ 2 * msD1 F 0 0 0 = 0 := by
  intro F ε
  have hfn : (fun t : ℝ ↦ F t (ε * t) (ε ^ 2 * t)) = fun t : ℝ ↦ t ^ 2 := by
    ext t; dsimp only [F, ε]; ring
  have hd1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := by
    ext t
    exact ((hasDerivAt_pow 2 t).congr_deriv (by ring)).deriv
  have hd2 : deriv (fun t : ℝ ↦ 2 * t) 0 = 2 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    exact h0.deriv
  have hms1 : deriv (fun s : ℝ ↦ F 0 s 0) 0 = 0 := by
    have h0 := (hasDerivAt_pow 2 (0 : ℝ)).deriv
    simp [F]
  refine ⟨?_, ?_⟩
  · rw [hfn, hd1, hd2]
  · rw [msD1_def, hms1]; dsimp only [ε]; ring

/-- Counterexample at Table 2 parameters (`ωn = 78 / 100`, `γ = 50`, `δ₁ = 1 / 2`, `δ₂ = 13 / 100`,
`Ω = 1`, `u = a_b² = 1 / 4`) showing that the printed octic polynomial `\label{eq: CF1}` differs
from the exact derivative `interCyclicFoldPolyExact` of the inter-well FRC. -/
theorem errata_cyclicFold1_counterexample :
    let ωn : ℝ := 78 / 100
    let γ : ℝ := 50
    let δ₁ : ℝ := 1 / 2
    let δ₂ : ℝ := 13 / 100
    let Ω : ℝ := 1
    let ξ₁ : ℝ := radXi (4 / 5) (-44 / 100) (62 / 100) (24 / 100) ωn
    let ξ₁Bar : ℝ := radXiBar (4 / 5) (-44 / 100) (62 / 100) (24 / 100) ωn
    interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn 1 (1 / 4) ≠
      interCyclicFoldPolyPrinted δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn (1 / 4) := by
  intro ωn γ δ₁ δ₂ Ω ξ₁ ξ₁Bar heq
  have hsub := interCyclicFoldPolyExact_sub_printed δ₁ δ₂ ξ₁ ξ₁Bar Ω γ
    (by dsimp only [ωn]; norm_num : ωn ≠ 0) (1 / 4)
  rw [heq, sub_self] at hsub
  have hxi1 : ξ₁ = radXi (4 / 5) (-44 / 100) (62 / 100) (24 / 100) (78 / 100) := rfl
  rw [hxi1, radXi_def] at hsub
  dsimp only [ωn, γ, δ₁, Ω] at hsub
  norm_num at hsub

/-- Counterexamples for Section 3.3 (`\label{eq: interwell oscillations}` and
`\label{eq: POWER interwell}`):
1. At `Ω = 2`, `ωn = 78 / 100`, `θ = 1`, `a₀ = 1`, `ψ₀ = 0`, replacing `Ω` by `ωn` in the
   voltage amplitude prefactors violates `v'(0) + θ * v(0) = Y'(0)` for `Y(t) = a₀ cos(Ω t - ψ₀)`;
2. At Table 2 parameters (`ωn = 78 / 100`, `γ = 50`, `δ₂ = 13 / 100`, `Ω = 1`, `a₀ = 1`), the
   exact period-averaged power of the three-harmonic inter-well response strictly exceeds the
   `O(γ²)`-truncated expression in `\label{eq: POWER interwell}`. -/
theorem errata_interWellVoltage_power_counterexample :
    (let Ω : ℝ := 2
     let ωn : ℝ := 78 / 100
     let θ : ℝ := 1
     let vWrong : ℝ → ℝ := fun t ↦
       (ωn ^ 2 / (ωn ^ 2 + θ ^ 2)) * Real.cos (Ω * t) -
         (ωn * θ / (ωn ^ 2 + θ ^ 2)) * Real.sin (Ω * t)
     deriv vWrong 0 + θ * vWrong 0 ≠ deriv (fun t : ℝ ↦ Real.cos (Ω * t)) 0) ∧
    (let Ω : ℝ := 1
     let ωn : ℝ := 78 / 100
     let γ : ℝ := 50
     let δ₂ : ℝ := 13 / 100
     let a₀ : ℝ := 1
     avgPower Ω δ₂ (deriv (interWellResponse a₀ Ω 0 γ ωn)) >
       δ₂ * (Ω ^ 2 * a₀ ^ 2 / 2 + 9 * γ ^ 2 * Ω ^ 2 * a₀ ^ 6 / (2048 * ωn ^ 4))) := by
  refine ⟨?_, ?_⟩
  · intro Ω ωn θ vWrong
    have hdv : deriv vWrong 0 = -(ωn * θ / (ωn ^ 2 + θ ^ 2)) * Ω := by
      have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (Ω * t)) (-Ω * Real.sin (Ω * 0)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ Ω * t) Ω 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul Ω
        exact ((Real.hasDerivAt_cos (Ω * 0)).comp (0 : ℝ) h1).congr_deriv (by ring)
      have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (Ω * t)) (Ω * Real.cos (Ω * 0)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ Ω * t) Ω 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul Ω
        exact ((Real.hasDerivAt_sin (Ω * 0)).comp (0 : ℝ) h1).congr_deriv (by ring)
      have htot := ((hc.const_mul (ωn ^ 2 / (ωn ^ 2 + θ ^ 2))).sub
        (hs.const_mul (ωn * θ / (ωn ^ 2 + θ ^ 2)))).deriv
      have hfn : ((fun t ↦ (ωn ^ 2 / (ωn ^ 2 + θ ^ 2)) * Real.cos (Ω * t)) -
          (fun t ↦ (ωn * θ / (ωn ^ 2 + θ ^ 2)) * Real.sin (Ω * t))) = vWrong := rfl
      rw [hfn] at htot
      simpa using htot
    have hdy : deriv (fun t : ℝ ↦ Real.cos (Ω * t)) 0 = 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Ω * t) Ω 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul Ω
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (Ω * t)) 0 0 :=
        ((Real.hasDerivAt_cos (Ω * 0)).comp (0 : ℝ) h1).congr_deriv (by simp)
      exact h2.deriv
    have hv0 : vWrong 0 = ωn ^ 2 / (ωn ^ 2 + θ ^ 2) := by simp [vWrong]
    rw [hdv, hv0, hdy]
    dsimp only [Ω, ωn, θ]; norm_num
  · intro Ω ωn γ δ₂ a₀
    have hp := avgPower_interWellResponse (by dsimp only [Ω]; norm_num : 0 < Ω)
      (by dsimp only [ωn]; norm_num : ωn ≠ 0) a₀ 0 γ δ₂
    rw [hp]
    dsimp only [Ω, ωn, γ, δ₂, a₀]; norm_num

/-- Counterexample at `ωn = 78 / 100`, `γ = 50`, `R₁ = 2`, `R₃ = 0`, `R₅ = 0` showing that the
exact constant Fourier coefficient `sbCoeffK0 ωn γ R₁ R₃ R₅` differs from the printed expression
`-ωn² + 3 γ (R₁ / 2 + R₃² / 2 + R₅² / 2)` in Appendix B (`\label{Apndx: Parametric constants}`). -/
theorem errata_sbCoeffK0_counterexample :
    let ωn : ℝ := 78 / 100
    let γ : ℝ := 50
    let R₁ : ℝ := 2
    sbCoeffK0 ωn γ R₁ 0 0 ≠ -ωn ^ 2 + 3 * γ * (R₁ / 2 + 0 ^ 2 / 2 + 0 ^ 2 / 2) := by
  intro ωn γ R₁
  rw [sbCoeffK0_def]
  dsimp only [ωn, γ, R₁]; norm_num

end Papers.arxiv_2202_00351
