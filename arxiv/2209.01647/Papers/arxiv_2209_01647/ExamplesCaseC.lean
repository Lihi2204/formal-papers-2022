module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, "Supersymmetry and
   Convection-Diffusion-Reaction equations", arXiv:2209.01647 (v1),
   https://arxiv.org/abs/2209.01647. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01647.CaseCAndSimilarity
public import Papers.arxiv_2209_01647.ExamplesCaseA

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Case C Fokker–Planck–CDR Worked Example

Formalization of the Case C worked example (Section 2.3, Eqs. 37–42) from Choon-Lin Ho,
*Supersymmetry and Convection–Diffusion–Reaction equations* (`arXiv:2209.01647v1`), using the
repaired `a ^ 2 * t` partner parameters.

## Main declarations

- `Papers.arxiv_2209_01647.caseC_ex_omega0`, `caseC_ex_PF0`, `caseC_ex_S0`, `caseC_ex_P0`.
- `Papers.arxiv_2209_01647.caseC_ex_omega1`, `caseC_ex_W1`, `caseC_ex_S1`, `caseC_ex_P1`.
- `Papers.arxiv_2209_01647.caseC_ex_PF0_isFPESolOn`, `caseC_ex_P0_isCDRSolOn`,
  `caseC_ex_omega1_eq_sub`, `caseC_ex_aux_darboux`, `caseC_ex_reaction1_eq`,
  `caseC_ex_partner_eq_neg`, `caseC_ex_P1_isCDRSolOn`.

## Source correspondence

- `main.tex` (`arXiv:2209.01647v1`):
  - Section 2.3, lines 336–361, Eqs. (37)–(42) (`caseC_ex_omega0`–`caseC_ex_P1_isCDRSolOn`).

## Formalization Notes

- In `main.tex` lines 353–354, the source prints
  `ω₁ = a x + a x^2 - ln(t+C)/2` and `S₁ = ln(t+C)/2 - a t^2` instead of
  `a x + a^2 t - ln(t+C)/2` and `ln(t+C)/2 - a^2 t`. Here `caseC_ex_omega1` and `caseC_ex_S1`
  formalize the corrected parameters, and `caseC_ex_partner_eq_neg` records the exact `-1` factor
  between `\label{P1c}` and Eq. (42) (`line 360`).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2209_01647

section CaseCExample

private lemma mem_Ioi_max_zero_neg' {C t : ℝ} (ht : t ∈ Set.Ioi (max 0 (-C))) :
    0 < t ∧ 0 < t + C := by
  have ht' : max 0 (-C) < t := Set.mem_Ioi.mp ht
  exact ⟨lt_of_le_of_lt (le_max_left _ _) ht', by linarith [le_max_right (0 : ℝ) (-C)]⟩

/-- Case C example FPE prepotential `ω₀(x, t) = -x^2 / (4 (t + C))`. -/
noncomputable def caseC_ex_omega0 (C x t : ℝ) : ℝ := -x ^ 2 / (4 * (t + C))

/-- Definitional formula for `caseC_ex_omega0`. -/
theorem caseC_ex_omega0_def (C : ℝ) :
    caseC_ex_omega0 C = fun x t ↦ -x ^ 2 / (4 * (t + C)) := by rfl

/-- Pointwise evaluation formula for `caseC_ex_omega0`. -/
@[simp, grind =]
theorem caseC_ex_omega0_apply (C x t : ℝ) :
    caseC_ex_omega0 C x t = -x ^ 2 / (4 * (t + C)) := by rfl

/-- Case C example Fokker–Planck solution `P_{F,0}(x, t)`. -/
noncomputable def caseC_ex_PF0 (C x t : ℝ) : ℝ :=
  1 / Real.sqrt (4 * Real.pi * t * (t + C)) * Real.exp (-C * x ^ 2 / (4 * t * (t + C)))

/-- Definitional formula for `caseC_ex_PF0`. -/
theorem caseC_ex_PF0_def (C : ℝ) :
    caseC_ex_PF0 C = fun x t ↦
      1 / Real.sqrt (4 * Real.pi * t * (t + C)) * Real.exp (-C * x ^ 2 / (4 * t * (t + C))) := by
  rfl

/-- Pointwise evaluation formula for `caseC_ex_PF0`. -/
@[simp, grind =]
theorem caseC_ex_PF0_apply (C x t : ℝ) :
    caseC_ex_PF0 C x t =
      1 / Real.sqrt (4 * Real.pi * t * (t + C)) * Real.exp (-C * x ^ 2 / (4 * t * (t + C))) := by
  rfl

/-- Case C example phase shift `S₀(x, t) = x^2 / (4 (t + C))`. -/
noncomputable def caseC_ex_S0 (C x t : ℝ) : ℝ := x ^ 2 / (4 * (t + C))

/-- Definitional formula for `caseC_ex_S0`. -/
theorem caseC_ex_S0_def (C : ℝ) :
    caseC_ex_S0 C = fun x t ↦ x ^ 2 / (4 * (t + C)) := by rfl

/-- Pointwise evaluation formula for `caseC_ex_S0`. -/
@[simp, grind =]
theorem caseC_ex_S0_apply (C x t : ℝ) :
    caseC_ex_S0 C x t = x ^ 2 / (4 * (t + C)) := by rfl

/-- Case C example initial CDR solution `P₀(x, t)`. -/
noncomputable def caseC_ex_P0 (C x t : ℝ) : ℝ :=
  1 / Real.sqrt (4 * Real.pi * t * (t + C)) * Real.exp (-x ^ 2 / (4 * t))

/-- Definitional formula for `caseC_ex_P0`. -/
theorem caseC_ex_P0_def (C : ℝ) :
    caseC_ex_P0 C = fun x t ↦
      1 / Real.sqrt (4 * Real.pi * t * (t + C)) * Real.exp (-x ^ 2 / (4 * t)) := by rfl

/-- Pointwise evaluation formula for `caseC_ex_P0`. -/
@[simp, grind =]
theorem caseC_ex_P0_apply (C x t : ℝ) :
    caseC_ex_P0 C x t =
      1 / Real.sqrt (4 * Real.pi * t * (t + C)) * Real.exp (-x ^ 2 / (4 * t)) := by rfl

/-- Repaired Case C partner FPE prepotential `ω₁(x, t) = a x + a^2 t - log(t + C) / 2`. -/
noncomputable def caseC_ex_omega1 (a C x t : ℝ) : ℝ :=
  a * x + a ^ 2 * t - Real.log (t + C) / 2

/-- Definitional formula for `caseC_ex_omega1`. -/
theorem caseC_ex_omega1_def (a C : ℝ) :
    caseC_ex_omega1 a C = fun x t ↦ a * x + a ^ 2 * t - Real.log (t + C) / 2 := by rfl

/-- Pointwise evaluation formula for `caseC_ex_omega1`. -/
@[simp, grind =]
theorem caseC_ex_omega1_apply (a C x t : ℝ) :
    caseC_ex_omega1 a C x t = a * x + a ^ 2 * t - Real.log (t + C) / 2 := by rfl

/-- Case C partner prepotential `W₁(x, t) = a x`. -/
def caseC_ex_W1 (a x _ : ℝ) : ℝ := a * x

/-- Definitional formula for `caseC_ex_W1`. -/
theorem caseC_ex_W1_def (a : ℝ) : caseC_ex_W1 a = fun x _ ↦ a * x := by rfl

/-- Pointwise evaluation formula for `caseC_ex_W1`. -/
@[simp, grind =]
theorem caseC_ex_W1_apply (a x t : ℝ) : caseC_ex_W1 a x t = a * x := by rfl

/-- Repaired Case C partner shift `S₁(x, t) = log(t + C) / 2 - a^2 t`. -/
noncomputable def caseC_ex_S1 (a C _ t : ℝ) : ℝ := Real.log (t + C) / 2 - a ^ 2 * t

/-- Definitional formula for `caseC_ex_S1`. -/
theorem caseC_ex_S1_def (a C : ℝ) :
    caseC_ex_S1 a C = fun _ t ↦ Real.log (t + C) / 2 - a ^ 2 * t := by rfl

/-- Pointwise evaluation formula for `caseC_ex_S1`. -/
@[simp, grind =]
theorem caseC_ex_S1_apply (a C x t : ℝ) :
    caseC_ex_S1 a C x t = Real.log (t + C) / 2 - a ^ 2 * t := by rfl

/-- Case C partner CDR solution `P₁(x, t)`. -/
noncomputable def caseC_ex_P1 (a C x t : ℝ) : ℝ :=
  (x + 2 * a * t) / (4 * Real.sqrt (Real.pi * (t + C)) * t ^ ((3 : ℝ) / 2)) *
    Real.exp (-(x ^ 2 + 4 * a * x * t) / (4 * t))

/-- Definitional formula for `caseC_ex_P1`. -/
theorem caseC_ex_P1_def (a C : ℝ) :
    caseC_ex_P1 a C = fun x t ↦
      (x + 2 * a * t) / (4 * Real.sqrt (Real.pi * (t + C)) * t ^ ((3 : ℝ) / 2)) *
        Real.exp (-(x ^ 2 + 4 * a * x * t) / (4 * t)) := by rfl

/-- Pointwise evaluation formula for `caseC_ex_P1`. -/
@[simp, grind =]
theorem caseC_ex_P1_apply (a C x t : ℝ) :
    caseC_ex_P1 a C x t =
      (x + 2 * a * t) / (4 * Real.sqrt (Real.pi * (t + C)) * t ^ ((3 : ℝ) / 2)) *
        Real.exp (-(x ^ 2 + 4 * a * x * t) / (4 * t)) := by rfl

private lemma caseC_ex_omega0_eq_ho (C : ℝ) :
    caseC_ex_omega0 C = fun x t ↦ hoPrepotential x (hoParam C 0 t) t := by
  ext x t; rw [caseC_ex_omega0_apply, hoPrepotential_apply, hoParam_apply]; field_simp

private lemma caseC_ex_PF0_rel {C x t : ℝ} (ht : t ∈ Set.Ioi (max 0 (-C))) :
    Real.exp (Real.log (t + C)) * caseC_ex_PF0 C x t = caseA_ho_P0 C x t := by
  rcases mem_Ioi_max_zero_neg' ht with ⟨ht0, htc⟩
  have hpi4 : 0 < 4 * Real.pi * t := by positivity [Real.pi_pos]
  rw [Real.exp_log htc, caseC_ex_PF0_apply, caseA_ho_P0_apply,
    Real.sqrt_mul hpi4.le (t + C), Real.sqrt_div htc.le _]
  have hsq : Real.sqrt (t + C) ^ 2 = t + C := Real.sq_sqrt htc.le
  field_simp [htc.ne', (Real.sqrt_pos.mpr htc).ne', (Real.sqrt_pos.mpr hpi4).ne']
  rw [hsq]

private lemma caseC_ex_P0_contDiffOn (m : ℕ) (C : ℝ) :
    ContDiffOn ℝ (m : ℕ) (Function.uncurry (caseC_ex_P0 C))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (max 0 (-C))) := by
  let T : Set ℝ := Set.Ioi (max 0 (-C))
  let D : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ T
  have hrad : ContDiffOn ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ 4 * Real.pi * p.2 * (p.2 + C)) D :=
    ((contDiff_const.mul contDiff_snd).mul (contDiff_snd.add contDiff_const)).contDiffOn
  have hsq := hrad.sqrt fun p hp ↦ by
    have h1 := (mem_Ioi_max_zero_neg' hp.2).1; have h2 := (mem_Ioi_max_zero_neg' hp.2).2
    positivity [Real.pi_pos]
  have hden : ∀ p ∈ D, Real.sqrt (4 * Real.pi * p.2 * (p.2 + C)) ≠ 0 := fun p hp ↦ by
    have h1 := (mem_Ioi_max_zero_neg' hp.2).1; have h2 := (mem_Ioi_max_zero_neg' hp.2).2
    exact (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])).ne'
  have hexp_arg : ContDiffOn ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ -p.1 ^ 2 / (4 * p.2)) D :=
    ((contDiff_fst.pow 2).neg.contDiffOn).div (contDiff_const.mul contDiff_snd).contDiffOn
      fun p hp ↦ mul_ne_zero (by norm_num) (mem_Ioi_max_zero_neg' hp.2).1.ne'
  exact ((contDiffOn_const (c := (1 : ℝ))).div hsq hden).mul hexp_arg.exp

private lemma caseC_ex_S0_reaction_eq {C x t : ℝ} (ht : t ∈ Set.Ioi (max 0 (-C))) :
    caseCReaction 0 (caseC_ex_S0 C) x t = -1 / (2 * (t + C)) := by
  have htc := (mem_Ioi_max_zero_neg' ht).2
  have hdx_w0 : PDE.spaceDeriv (0 : ℝ → ℝ → ℝ) x t = 0 := by
    rw [PDE.spaceDeriv_apply]; exact deriv_const x 0
  have hdx_s0 : ∀ ξ : ℝ, PDE.spaceDeriv (caseC_ex_S0 C) ξ t = ξ / (2 * (t + C)) := fun ξ ↦ by
    have h1 : HasDerivAt (fun z ↦ z ^ 2 / (4 * (t + C))) (ξ / (2 * (t + C))) ξ := by
      refine (((hasDerivAt_id ξ).pow 2).div_const (4 * (t + C))).congr_deriv ?_
      simp only [id_eq]; field_simp [htc.ne']; ring
    rw [PDE.spaceDeriv_apply, show (fun z ↦ caseC_ex_S0 C z t) =
        fun z ↦ z ^ 2 / (4 * (t + C)) from rfl, h1.deriv]
  have hxx_s0 : PDE.spaceSecondDeriv (caseC_ex_S0 C) x t = 1 / (2 * (t + C)) := by
    have h1 : HasDerivAt (fun ξ ↦ ξ / (2 * (t + C))) (1 / (2 * (t + C))) x := by
      refine ((hasDerivAt_id x).div_const (2 * (t + C))).congr_deriv ?_; ring
    rw [PDE.spaceSecondDeriv_apply, show (fun ξ ↦ PDE.spaceDeriv (caseC_ex_S0 C) ξ t) =
        fun ξ ↦ ξ / (2 * (t + C)) from funext hdx_s0, h1.deriv]
  have hdt_s0 : PDE.timeDeriv (caseC_ex_S0 C) x t = -x ^ 2 / (4 * (t + C) ^ 2) := by
    have hden : HasDerivAt (fun τ ↦ 4 * (τ + C)) 4 t := by
      simpa using ((hasDerivAt_id t).add_const C).const_mul 4
    have hq := (hasDerivAt_const t (x ^ 2)).fun_div hden (mul_ne_zero (by norm_num) htc.ne')
    rw [PDE.timeDeriv_apply, show (fun τ ↦ caseC_ex_S0 C x τ) =
        fun τ ↦ x ^ 2 / (4 * (τ + C)) from rfl, hq.deriv]
    field_simp [htc.ne']; ring
  rw [caseCReaction_apply, hdx_w0, hdx_s0, hxx_s0, hdt_s0]; field_simp [htc.ne']; ring

private lemma caseC_ex_omega1_spaceDeriv (a C ξ t : ℝ) :
    PDE.spaceDeriv (caseC_ex_omega1 a C) ξ t = a := by
  have hd : HasDerivAt (fun z ↦ (a * z + a ^ 2 * t) - Real.log (t + C) / 2) a ξ := by
    simpa [id_eq] using (((hasDerivAt_id ξ).const_mul a).fun_add
      (hasDerivAt_const ξ (a ^ 2 * t))).fun_sub (hasDerivAt_const ξ (Real.log (t + C) / 2))
  rw [PDE.spaceDeriv_apply, show (fun z ↦ caseC_ex_omega1 a C z t) =
      fun z ↦ (a * z + a ^ 2 * t) - Real.log (t + C) / 2 from rfl, hd.deriv]

/-- `caseC_ex_PF0` solves the Fokker–Planck equation with prepotential `caseC_ex_omega0` on
`Set.univ ×ˢ Set.Ioi (max 0 (-C))`. -/
theorem caseC_ex_PF0_isFPESolOn (C : ℝ) :
    IsFPESolOn (caseC_ex_PF0 C) (prepotentialConvection (caseC_ex_omega0 C))
      Set.univ (Set.Ioi (max 0 (-C))) := by
  rw [isFPESolOn_iff]
  intro x _ t ht
  have htc := (mem_Ioi_max_zero_neg' ht).2
  have hA : HasDerivAt (fun τ ↦ Real.log (τ + C)) (1 / (t + C)) t := by
    simpa [id_eq, one_div] using ((hasDerivAt_id t).add_const C).log htc.ne'
  have hPF_t : DifferentiableAt ℝ (fun τ ↦ caseC_ex_PF0 C x τ) t := by
    let T : Set ℝ := Set.Ioi (max 0 (-C))
    have hrad : ContDiffOn ℝ 1 (fun τ : ℝ ↦ 4 * Real.pi * τ * (τ + C)) T :=
      ((contDiff_const.mul contDiff_id).mul (contDiff_id.add contDiff_const)).contDiffOn
    have hsq := hrad.sqrt fun τ hτ ↦ by
      have h1 := (mem_Ioi_max_zero_neg' hτ).1; have h2 := (mem_Ioi_max_zero_neg' hτ).2
      positivity [Real.pi_pos]
    have hden : ∀ τ ∈ T, Real.sqrt (4 * Real.pi * τ * (τ + C)) ≠ 0 := fun τ hτ ↦ by
      have h1 := (mem_Ioi_max_zero_neg' hτ).1; have h2 := (mem_Ioi_max_zero_neg' hτ).2
      exact (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])).ne'
    have hexp_den : ContDiffOn ℝ 1 (fun τ : ℝ ↦ 4 * τ * (τ + C)) T :=
      ((contDiff_const.mul contDiff_id).mul (contDiff_id.add contDiff_const)).contDiffOn
    have hexp : ContDiffOn ℝ 1 (fun τ : ℝ ↦ Real.exp (-C * x ^ 2 / (4 * τ * (τ + C)))) T :=
      ContDiffOn.exp ((contDiffOn_const (c := (-C * x ^ 2 : ℝ))).div hexp_den fun τ hτ ↦ by
        have h1 := (mem_Ioi_max_zero_neg' hτ).1; have h2 := (mem_Ioi_max_zero_neg' hτ).2
        positivity)
    exact ((((contDiffOn_const (c := (1 : ℝ))).div hsq hden).mul hexp).contDiffAt
      (isOpen_Ioi.mem_nhds ht)).differentiableAt one_ne_zero
  have hho := (isCDRSolOn_iff.mp (isCDRSolOn_congr_coeffs isOpen_univ isOpen_Ioi
    (fun ξ _ τ hτ ↦ (caseC_ex_PF0_rel hτ).symm)
    (fun ξ _ τ _ ↦ by rw [← caseC_ex_omega0_eq_ho])
    (fun _ _ _ _ ↦ rfl) (caseA_ho_P0_isCDRSolOn C))) x (Set.mem_univ x) t ht
  exact (isCDRSolAt_exp_mul_iff_isFPESolAt hA hPF_t).mp hho

/-- `caseC_ex_P0` solves the initial Case C CDR equation (`W₀ = 0`, `r₀ = -1 / (2 (t + C))`) on
`Set.univ ×ˢ Set.Ioi (max 0 (-C))`. -/
theorem caseC_ex_P0_isCDRSolOn (C : ℝ) :
    IsCDRSolOn (caseC_ex_P0 C) (prepotentialConvection 0)
      (fun _ t ↦ -1 / (2 * (t + C))) Set.univ (Set.Ioi (max 0 (-C))) := by
  let T : Set ℝ := Set.Ioi (max 0 (-C))
  let D : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ T
  have hUT : IsOpen D := isOpen_univ.prod isOpen_Ioi
  have hS0_cd : ContDiffOn ℝ 2 (Function.uncurry (caseC_ex_S0 C)) D :=
    ((contDiff_fst.pow 2).contDiffOn).div
      (contDiff_const.mul (contDiff_snd.add contDiff_const)).contDiffOn fun (p : ℝ × ℝ) hp ↦
      mul_ne_zero (by norm_num) (mem_Ioi_max_zero_neg' hp.2).2.ne'
  have hP0_cd := caseC_ex_P0_contDiffOn 2 C
  have hω0_cd : ContDiffOn ℝ 2 (Function.uncurry (caseC_ex_omega0 C)) D :=
    ((contDiff_fst.pow 2).neg.contDiffOn).div
      (contDiff_const.mul (contDiff_snd.add contDiff_const)).contDiffOn fun (p : ℝ × ℝ) hp ↦
      mul_ne_zero (by norm_num) (mem_Ioi_max_zero_neg' hp.2).2.ne'
  have hsol : IsCDRSolOn (caseC_ex_P0 C) (prepotentialConvection 0)
      (caseCReaction 0 (caseC_ex_S0 C)) Set.univ T := by
    rw [isCDRSolOn_iff]
    intro x _ t ht
    have hmem : (x, t) ∈ D := ⟨Set.mem_univ x, ht⟩
    have hS0_at := hS0_cd.contDiffAt (hUT.mem_nhds hmem)
    have hP0_at := hP0_cd.contDiffAt (hUT.mem_nhds hmem)
    have hω0_at := hω0_cd.contDiffAt (hUT.mem_nhds hmem)
    have hW_x : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 x]
        fun ξ ↦ caseC_ex_omega0 C ξ t + caseC_ex_S0 C ξ t :=
      Eventually.of_forall fun ξ ↦ by simp only [caseC_ex_omega0_apply, caseC_ex_S0_apply]; ring
    have heq : ∀ ξ : ℝ, ∀ τ ∈ T,
        Real.exp (caseC_ex_S0 C ξ τ) * caseC_ex_P0 C ξ τ = caseC_ex_PF0 C ξ τ := fun ξ τ hτ ↦ by
      rcases mem_Ioi_max_zero_neg' hτ with ⟨hτ0, hτc⟩
      rw [caseC_ex_S0_apply, caseC_ex_P0_apply, caseC_ex_PF0_apply,
        mul_left_comm, ← Real.exp_add]
      congr 2
      field_simp [hτ0.ne', hτc.ne']; ring
    have hfpe_at : IsFPESolAt (fun ξ τ ↦ Real.exp (caseC_ex_S0 C ξ τ) * caseC_ex_P0 C ξ τ)
        (prepotentialConvection (caseC_ex_omega0 C)) x t := by
      have heq_x : (fun ξ ↦ Real.exp (caseC_ex_S0 C ξ t) * caseC_ex_P0 C ξ t) =ᶠ[𝓝 x]
          fun ξ ↦ caseC_ex_PF0 C ξ t := Eventually.of_forall fun ξ ↦ heq ξ t ht
      have heq_t : (fun τ ↦ Real.exp (caseC_ex_S0 C x τ) * caseC_ex_P0 C x τ) =ᶠ[𝓝 t]
          fun τ ↦ caseC_ex_PF0 C x τ :=
        eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun τ hτ ↦ heq x τ hτ
      have heq_c : (fun ξ ↦ prepotentialConvection (caseC_ex_omega0 C) ξ t *
            (Real.exp (caseC_ex_S0 C ξ t) * caseC_ex_P0 C ξ t)) =ᶠ[𝓝 x]
          fun ξ ↦ prepotentialConvection (caseC_ex_omega0 C) ξ t * caseC_ex_PF0 C ξ t :=
        heq_x.mono fun ξ hξ ↦ congrArg _ hξ
      have hf := (isFPESolOn_iff.mp (caseC_ex_PF0_isFPESolOn C)) x (Set.mem_univ x) t ht
      rw [isFPESolAt_iff] at hf ⊢
      rw [PDE.timeDeriv_congr_time (g := caseC_ex_PF0 C) heq_t,
        PDE.spaceDeriv_congr_space
          (g := fun ξ τ ↦ prepotentialConvection (caseC_ex_omega0 C) ξ τ * caseC_ex_PF0 C ξ τ)
          heq_c,
        PDE.spaceSecondDeriv_congr_space (g := caseC_ex_PF0 C) heq_x]
      exact hf
    exact (isFPESolAt_exp_mul_iff_isCDRSolAt_caseC hW_x
      (PDE.contDiffAt_spaceSlice hω0_at) (PDE.contDiffAt_spaceSlice hS0_at)
      (PDE.contDiffAt_spaceSlice hP0_at)
      ((PDE.contDiffAt_timeSlice hS0_at).differentiableAt (by norm_num))
      ((PDE.contDiffAt_timeSlice hP0_at).differentiableAt (by norm_num))).mp hfpe_at
  exact isCDRSolOn_congr_coeffs isOpen_univ isOpen_Ioi (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ ht ↦ caseC_ex_S0_reaction_eq ht) hsol

/-- The partner prepotentials satisfy `caseC_ex_omega1 a C x t = caseC_ex_W1 a x t -
caseC_ex_S1 a C x t`. -/
theorem caseC_ex_omega1_eq_sub (a C x t : ℝ) :
    caseC_ex_omega1 a C x t = caseC_ex_W1 a x t - caseC_ex_S1 a C x t := by
  rw [caseC_ex_omega1_apply, caseC_ex_W1_apply, caseC_ex_S1_apply]; ring

/-- The auxiliary function `ψ₀(x, t) = (t + C) ^ (-1/2) * exp(a x + a^2 t)` generates the Case C
Darboux partner `caseC_ex_omega1` on `Set.univ ×ˢ Set.Ioi (max 0 (-C))`. -/
theorem caseC_ex_aux_darboux (a C : ℝ) :
    let ψ₀ : ℝ → ℝ → ℝ := fun x t ↦ (t + C) ^ (-(1 / 2 : ℝ)) * Real.exp (a * x + a ^ 2 * t)
    (∀ x ∈ Set.univ, ∀ t ∈ Set.Ioi (max 0 (-C)), ψ₀ x t ≠ 0) ∧
      PDE.IsImaginaryTimeSchrodingerOn (cdrPotential (caseC_ex_omega0 C) 0) ψ₀
        Set.univ (Set.Ioi (max 0 (-C))) ∧
      (∀ x ∈ Set.univ, ∀ t ∈ Set.Ioi (max 0 (-C)),
        PDE.timeDepDarbouxPotential (cdrPotential (caseC_ex_omega0 C) 0) ψ₀ x t =
          cdrPotential (caseC_ex_omega1 a C) 0 x t) ∧
      (∀ x ∈ Set.univ, ∀ t ∈ Set.Ioi (max 0 (-C)),
        PDE.spaceDeriv ψ₀ x t / ψ₀ x t = PDE.spaceDeriv (caseC_ex_omega1 a C) x t) := by
  intro ψ₀
  have hne : ∀ x ∈ Set.univ, ∀ t ∈ Set.Ioi (max 0 (-C)), ψ₀ x t ≠ 0 := fun x _ t ht ↦
    mul_ne_zero (Real.rpow_pos_of_pos (mem_Ioi_max_zero_neg' ht).2 _).ne' (Real.exp_ne_zero _)
  have hcdr0 : ∀ x : ℝ, ∀ t ∈ Set.Ioi (max 0 (-C)),
      cdrPotential (caseC_ex_omega0 C) 0 x t = 1 / (2 * (t + C)) := fun x t ht ↦ by
    have htc := (mem_Ioi_max_zero_neg' ht).2
    rw [caseC_ex_omega0_eq_ho, cdrPotential_apply, hoPrepotential_spaceDeriv 0 htc.ne',
      hoPrepotential_spaceSecondDeriv 0 htc.ne', hoPrepotential_timeDeriv 0 htc.ne']
    simp only [Pi.zero_apply]; field_simp [htc.ne']; ring
  have hcdr1 : ∀ x : ℝ, ∀ t ∈ Set.Ioi (max 0 (-C)),
      cdrPotential (caseC_ex_omega1 a C) 0 x t = 1 / (2 * (t + C)) := fun x t ht ↦ by
    have htc := (mem_Ioi_max_zero_neg' ht).2
    have hxx : PDE.spaceSecondDeriv (caseC_ex_omega1 a C) x t = 0 := by
      rw [PDE.spaceSecondDeriv_apply, show (fun ξ ↦ PDE.spaceDeriv (caseC_ex_omega1 a C) ξ t) =
          fun _ ↦ a from funext fun ξ ↦ caseC_ex_omega1_spaceDeriv a C ξ t, deriv_const']
    have hdt : PDE.timeDeriv (caseC_ex_omega1 a C) x t = a ^ 2 - 1 / (2 * (t + C)) := by
      have h1 : HasDerivAt (fun τ ↦ a * x + a ^ 2 * τ) (a ^ 2) t := by
        simpa [id_eq] using
          (hasDerivAt_const t (a * x)).fun_add ((hasDerivAt_id t).const_mul (a ^ 2))
      have h2 : HasDerivAt (fun τ ↦ Real.log (τ + C) / 2) (1 / (2 * (t + C))) t := by
        refine ((((hasDerivAt_id t).add_const C).log htc.ne').div_const 2).congr_deriv ?_
        simp only [id_eq]; field_simp [htc.ne']
      rw [PDE.timeDeriv_apply, show (fun τ ↦ caseC_ex_omega1 a C x τ) =
          fun τ ↦ (a * x + a ^ 2 * τ) - Real.log (τ + C) / 2 from rfl, (h1.fun_sub h2).deriv]
    rw [cdrPotential_apply, caseC_ex_omega1_spaceDeriv, hxx, hdt]; simp only [Pi.zero_apply]; ring
  have hψ_x : ∀ x t : ℝ,
      HasDerivAt (fun ξ ↦ Real.exp (a * ξ + a ^ 2 * t)) (a * Real.exp (a * x + a ^ 2 * t)) x :=
    fun x t ↦ by
      refine (((hasDerivAt_id x).const_mul a).add_const (a ^ 2 * t)).exp.congr_deriv ?_
      simp only [id_eq]; ring
  have hpsi_dx : ∀ x t : ℝ, PDE.spaceDeriv ψ₀ x t = a * ψ₀ x t := fun x t ↦ by
    rw [PDE.spaceDeriv_apply, show (fun ξ ↦ ψ₀ ξ t) =
        fun ξ ↦ (t + C) ^ (-(1 / 2 : ℝ)) * Real.exp (a * ξ + a ^ 2 * t) from rfl,
      ((hψ_x x t).const_mul _).deriv]
    dsimp only [ψ₀]; ring
  have hschr : PDE.IsImaginaryTimeSchrodingerOn (cdrPotential (caseC_ex_omega0 C) 0) ψ₀
      Set.univ (Set.Ioi (max 0 (-C))) := by
    rw [PDE.isImaginaryTimeSchrodingerOn_iff]
    intro x _ t ht
    have htc := (mem_Ioi_max_zero_neg' ht).2
    rw [PDE.isImaginaryTimeSchrodingerAt_iff, hcdr0 x t ht]
    have hxx : PDE.spaceSecondDeriv ψ₀ x t = a ^ 2 * ψ₀ x t := by
      rw [PDE.spaceSecondDeriv_apply, show (fun ξ ↦ PDE.spaceDeriv ψ₀ ξ t) =
          fun ξ ↦ a * ψ₀ ξ t from funext fun ξ ↦ hpsi_dx ξ t,
        (((hψ_x x t).const_mul ((t + C) ^ (-(1 / 2 : ℝ)))).const_mul a).deriv]
      dsimp only [ψ₀]; ring
    have hdt : PDE.timeDeriv ψ₀ x t = (-1 / (2 * (t + C)) + a ^ 2) * ψ₀ x t := by
      have hrp : HasDerivAt (fun τ : ℝ ↦ (τ + C) ^ (-(1 / 2 : ℝ)))
          (-(1 / 2 : ℝ) * (t + C) ^ (-(1 / 2 : ℝ) - 1)) t := by
        simpa using ((hasDerivAt_id t).add_const C).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl htc.ne')
      have hlin : HasDerivAt (fun τ ↦ a * x + a ^ 2 * τ) (a ^ 2) t := by
        simpa [id_eq] using
          (hasDerivAt_const t (a * x)).fun_add ((hasDerivAt_id t).const_mul (a ^ 2))
      rw [PDE.timeDeriv_apply, show (fun τ ↦ ψ₀ x τ) =
          fun τ ↦ (τ + C) ^ (-(1 / 2 : ℝ)) * Real.exp (a * x + a ^ 2 * τ) from rfl,
        (hrp.fun_mul hlin.exp).deriv]
      have hrp_eq : (t + C) ^ (-(1 / 2 : ℝ) - 1) = (t + C) ^ (-(1 / 2 : ℝ)) * (t + C)⁻¹ := by
        rw [show (-(1 / 2 : ℝ) - 1 : ℝ) = -(1 / 2 : ℝ) + (-1 : ℝ) by ring, Real.rpow_add htc,
          Real.rpow_neg_one]
      dsimp only [ψ₀]; rw [hrp_eq]; field_simp [htc.ne']
    rw [hdt, hxx]; ring
  have hpot : ∀ x ∈ Set.univ, ∀ t ∈ Set.Ioi (max 0 (-C)),
      PDE.timeDepDarbouxPotential (cdrPotential (caseC_ex_omega0 C) 0) ψ₀ x t =
        cdrPotential (caseC_ex_omega1 a C) 0 x t := fun x _ t ht ↦ by
    have htc := (mem_Ioi_max_zero_neg' ht).2
    have hlog : PDE.spaceSecondDeriv (fun ξ τ ↦ Real.log |ψ₀ ξ τ|) x t = 0 := by
      have hfn : (fun ξ ↦ Real.log |ψ₀ ξ t|) =
          fun ξ ↦ a * ξ + (a ^ 2 * t + Real.log ((t + C) ^ (-(1 / 2 : ℝ)))) := funext fun ξ ↦ by
        rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos htc _) (Real.exp_pos _)),
          Real.log_mul (Real.rpow_pos_of_pos htc _).ne' (Real.exp_ne_zero _), Real.log_exp]; ring
      have hd1 : (fun ξ ↦ PDE.spaceDeriv (fun z τ ↦ Real.log |ψ₀ z τ|) ξ t) =
          fun _ ↦ a := funext fun ξ ↦ by
        rw [PDE.spaceDeriv_apply, hfn]
        exact (((hasDerivAt_id ξ).const_mul a).add_const _ |>.congr_deriv (by simp)).deriv
      rw [PDE.spaceSecondDeriv_apply, hd1, deriv_const']
    rw [PDE.timeDepDarbouxPotential_apply, hlog, hcdr0 x t ht, hcdr1 x t ht]; ring
  exact ⟨hne, hschr, hpot, fun x hx t ht ↦ by
    rw [hpsi_dx, mul_div_cancel_right₀ _ (hne x hx t ht), caseC_ex_omega1_spaceDeriv]⟩

/-- Partner reaction coefficient `caseCReaction (caseC_ex_W1 a) (caseC_ex_S1 a C) x t =
-1 / (2 (t + C)) + a^2`. -/
theorem caseC_ex_reaction1_eq {a C x t : ℝ} (ht : t ∈ Set.Ioi (max 0 (-C))) :
    caseCReaction (caseC_ex_W1 a) (caseC_ex_S1 a C) x t = -1 / (2 * (t + C)) + a ^ 2 := by
  have htc := (mem_Ioi_max_zero_neg' ht).2
  have hdx_s1 : ∀ ξ : ℝ, PDE.spaceDeriv (caseC_ex_S1 a C) ξ t = 0 := fun ξ ↦ by
    rw [PDE.spaceDeriv_apply, show (fun z ↦ caseC_ex_S1 a C z t) =
        fun _ ↦ Real.log (t + C) / 2 - a ^ 2 * t from rfl, deriv_const']
  have hxx_s1 : PDE.spaceSecondDeriv (caseC_ex_S1 a C) x t = 0 := by
    rw [PDE.spaceSecondDeriv_apply, show (fun ξ ↦ PDE.spaceDeriv (caseC_ex_S1 a C) ξ t) =
        fun _ ↦ 0 from funext hdx_s1, deriv_const']
  have hdt_s1 : PDE.timeDeriv (caseC_ex_S1 a C) x t = 1 / (2 * (t + C)) - a ^ 2 := by
    have h1 : HasDerivAt (fun τ ↦ Real.log (τ + C) / 2) (1 / (2 * (t + C))) t := by
      refine ((((hasDerivAt_id t).add_const C).log htc.ne').div_const 2).congr_deriv ?_
      simp only [id_eq]; field_simp [htc.ne']
    have h2 : HasDerivAt (fun τ ↦ a ^ 2 * τ) (a ^ 2) t := by
      simpa [id_eq] using (hasDerivAt_id t).const_mul (a ^ 2)
    rw [PDE.timeDeriv_apply, show (fun τ ↦ caseC_ex_S1 a C x τ) =
        fun τ ↦ Real.log (τ + C) / 2 - a ^ 2 * τ from rfl, (h1.fun_sub h2).deriv]
  rw [caseCReaction_apply, hdx_s1, hxx_s1, hdt_s1]; ring

/-- The Case C Darboux partner formula gives `-caseC_ex_P1 a C x t`. -/
theorem caseC_ex_partner_eq_neg {a C x t : ℝ} (ht : t ∈ Set.Ioi (max 0 (-C))) :
    caseCDarbouxPartner 0 (caseC_ex_W1 a) (caseC_ex_omega1 a C) (caseC_ex_P0 C) x t =
      -caseC_ex_P1 a C x t := by
  rcases mem_Ioi_max_zero_neg' ht with ⟨ht0, htc⟩
  have hP0_dx : PDE.spaceDeriv (caseC_ex_P0 C) x t = (-x / (2 * t)) * caseC_ex_P0 C x t := by
    have harg : HasDerivAt (fun ξ ↦ -ξ ^ 2 / (4 * t)) (-x / (2 * t)) x := by
      refine (((hasDerivAt_id x).pow 2).neg.div_const (4 * t)).congr_deriv ?_
      simp only [id_eq]; field_simp [ht0.ne']; ring
    rw [PDE.spaceDeriv_apply, show (fun ξ ↦ caseC_ex_P0 C ξ t) =
        fun ξ ↦ 1 / Real.sqrt (4 * Real.pi * t * (t + C)) * Real.exp (-ξ ^ 2 / (4 * t)) from rfl,
      (harg.exp.const_mul _).deriv, caseC_ex_P0_apply]; ring
  have hsqrt : Real.sqrt (4 * Real.pi * t * (t + C)) =
      2 * Real.sqrt (Real.pi * (t + C)) * Real.sqrt t := by
    rw [show 4 * Real.pi * t * (t + C) = (2 ^ 2 * (Real.pi * (t + C))) * t by ring,
      Real.sqrt_mul (by positivity [Real.pi_pos]), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have ht32 : t * Real.sqrt t = t ^ ((3 : ℝ) / 2) := by
    have h12 : (1 : ℝ) + 1 / 2 ≠ 0 := by norm_num
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' ht0.le h12]; norm_num
  have hexp : Real.exp (-(a * x)) * Real.exp (-x ^ 2 / (4 * t)) =
      Real.exp (-(x ^ 2 + 4 * a * x * t) / (4 * t)) := by
    rw [← Real.exp_add]; congr 1; field_simp [ht0.ne']; ring
  rw [caseCDarbouxPartner_apply]
  simp only [Pi.zero_apply, Real.exp_zero, one_mul, caseC_ex_W1_apply]
  rw [hP0_dx, caseC_ex_omega1_spaceDeriv, caseC_ex_P0_apply, caseC_ex_P1_apply, hsqrt]
  calc
    Real.exp (-(a * x)) *
        ((-x / (2 * t)) * (1 / (2 * Real.sqrt (Real.pi * (t + C)) * Real.sqrt t) *
            Real.exp (-x ^ 2 / (4 * t))) -
          a * (1 / (2 * Real.sqrt (Real.pi * (t + C)) * Real.sqrt t) *
            Real.exp (-x ^ 2 / (4 * t))))
        = -((x + 2 * a * t) / (4 * Real.sqrt (Real.pi * (t + C)) * (t * Real.sqrt t)) *
            (Real.exp (-(a * x)) * Real.exp (-x ^ 2 / (4 * t)))) := by
          field_simp [ht0.ne', (Real.sqrt_pos.mpr (mul_pos Real.pi_pos htc)).ne',
            (Real.sqrt_pos.mpr ht0).ne']; ring
    _ = -((x + 2 * a * t) / (4 * Real.sqrt (Real.pi * (t + C)) * t ^ ((3 : ℝ) / 2)) *
          Real.exp (-(x ^ 2 + 4 * a * x * t) / (4 * t))) := by rw [ht32, hexp]

/-- `caseC_ex_P1` solves the Case C partner CDR equation on `Set.univ ×ˢ Set.Ioi (max 0 (-C))`
(via `caseCDarbouxPartner_isCDRSolOn_of_darboux` and `-1` linearity). -/
theorem caseC_ex_P1_isCDRSolOn (a C : ℝ) :
    IsCDRSolOn (caseC_ex_P1 a C) (prepotentialConvection (caseC_ex_W1 a))
      (fun _ t ↦ -1 / (2 * (t + C)) + a ^ 2) Set.univ (Set.Ioi (max 0 (-C))) := by
  let T : Set ℝ := Set.Ioi (max 0 (-C))
  let D : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ T
  let ψ₀ : ℝ → ℝ → ℝ := fun x t ↦ (t + C) ^ (-(1 / 2 : ℝ)) * Real.exp (a * x + a ^ 2 * t)
  rcases caseC_ex_aux_darboux a C with ⟨hne, hschr, hpot, hlog⟩
  have hUT : IsOpen D := isOpen_univ.prod isOpen_Ioi
  have hP0_cd := caseC_ex_P0_contDiffOn 3 C
  have htc3 : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ p.2 + C) D :=
    (contDiff_snd.add contDiff_const).contDiffOn
  have hψ₀_cd : ContDiffOn ℝ 3 (Function.uncurry ψ₀) D :=
    (htc3.rpow_const_of_ne fun p hp ↦ (mem_Ioi_max_zero_neg' hp.2).2.ne').mul
      ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).exp.contDiffOn
  have hω0_cd : ContDiffOn ℝ 2 (Function.uncurry (caseC_ex_omega0 C)) D :=
    ((contDiff_fst.pow 2).neg.contDiffOn).div
      (contDiff_const.mul (contDiff_snd.add contDiff_const)).contDiffOn fun (p : ℝ × ℝ) hp ↦
      mul_ne_zero (by norm_num) (mem_Ioi_max_zero_neg' hp.2).2.ne'
  have hω1_cd : ContDiffOn ℝ 2 (Function.uncurry (caseC_ex_omega1 a C)) D :=
    ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).contDiffOn.sub
      (((htc3.of_le (by norm_num)).log fun p hp ↦
        (mem_Ioi_max_zero_neg' hp.2).2.ne').div_const 2)
  have hW1_cd : ContDiff ℝ 2 (Function.uncurry (caseC_ex_W1 a)) := contDiff_const.mul contDiff_fst
  have hsol_P0 : IsCDRSolOn (caseC_ex_P0 C) (prepotentialConvection 0)
      (caseCReaction 0 (caseC_ex_S0 C)) Set.univ T :=
    isCDRSolOn_congr_coeffs (r₂ := caseCReaction 0 (caseC_ex_S0 C))
      isOpen_univ isOpen_Ioi (fun _ _ _ _ ↦ rfl)
      (fun _ _ _ _ ↦ rfl) (fun _ _ _ ht ↦ (caseC_ex_S0_reaction_eq ht).symm)
      (caseC_ex_P0_isCDRSolOn C)
  have hdarb := caseCDarbouxPartner_isCDRSolOn_of_darboux
    (W₀ := 0) (ω₀ := caseC_ex_omega0 C) (S₀ := caseC_ex_S0 C)
    (W₁ := caseC_ex_W1 a) (ω₁ := caseC_ex_omega1 a C) (S₁ := caseC_ex_S1 a C)
    (ψ₀ := ψ₀) (P₀ := caseC_ex_P0 C)
    isOpen_univ isOpen_Ioi contDiffOn_const hP0_cd hψ₀_cd
    (fun x _ t ht ↦
      PDE.contDiffAt_spaceSlice (hω0_cd.contDiffAt (hUT.mem_nhds ⟨Set.mem_univ x, ht⟩)))
    (fun x _ t ht ↦ (PDE.contDiffAt_timeSlice (hω0_cd.contDiffAt
      (hUT.mem_nhds ⟨Set.mem_univ x, ht⟩))).differentiableAt (by norm_num))
    (fun x _ t _ ↦ by simp only [Pi.zero_apply, caseC_ex_omega0_apply, caseC_ex_S0_apply]; ring)
    (fun x _ t _ ↦ PDE.contDiffAt_spaceSlice hW1_cd.contDiffAt)
    (fun x _ t _ ↦ (PDE.contDiffAt_timeSlice hW1_cd.contDiffAt).differentiableAt (by norm_num))
    (fun x _ t ht ↦
      PDE.contDiffAt_spaceSlice (hω1_cd.contDiffAt (hUT.mem_nhds ⟨Set.mem_univ x, ht⟩)))
    (fun x _ t ht ↦ (PDE.contDiffAt_timeSlice (hω1_cd.contDiffAt
      (hUT.mem_nhds ⟨Set.mem_univ x, ht⟩))).differentiableAt (by norm_num))
    (fun x _ t _ ↦ by simp [caseC_ex_S1_apply, caseC_ex_W1_apply, caseC_ex_omega1_apply]; ring)
    hne hsol_P0 hschr hpot hlog
  have hneg := isCDRSolOn_congr_coeffs (P₂ := fun ξ τ ↦ (-1 : ℝ) * caseC_ex_P1 a C ξ τ)
    isOpen_univ isOpen_Ioi
    (fun x _ t ht ↦ by rw [caseC_ex_partner_eq_neg ht, neg_one_mul])
    (fun _ _ _ _ ↦ rfl) (fun x _ t ht ↦ caseC_ex_reaction1_eq ht) hdarb
  rw [isCDRSolOn_iff] at hneg ⊢
  intro x hx t ht
  exact (isCDRSolAt_const_mul_iff (by norm_num : (-1 : ℝ) ≠ 0) _ _ _ x t).mp (hneg x hx t ht)

end CaseCExample

end Papers.arxiv_2209_01647
