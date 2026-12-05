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

public import Papers.arxiv_2209_01647.CasesAB

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Case A Harmonic Oscillator SUSY Hierarchy Example

Formalization of the Case A 1D harmonic oscillator worked example (Section 2.1, Eqs. 20–22) of
Choon-Lin Ho, *Supersymmetry and Convection–Diffusion–Reaction equations* (`arXiv:2209.01647v1`),
together with shared domain congruence and linear scaling helpers for CDR equations.

## Main declarations

- `Papers.arxiv_2209_01647.isCDRSolOn_congr_coeffs`, `isCDRSolAt_const_mul_iff`: congruence and
  nonzero scalar invariance of unit-diffusion CDR solutions.
- `Papers.arxiv_2209_01647.hoPrepotential`, `hoParam`, `ho_isShapeInvariantOn`,
  `ho_prepotentialConvection_eq`, `ho_reaction_eq`.
- `Papers.arxiv_2209_01647.caseA_ho_P0`, `caseA_ho_P1`, `caseA_ho_P2`,
  `caseA_ho_P0_isCDRSolOn`, `caseA_ho_hierarchy_one`, `caseA_ho_hierarchy_two`,
  `caseA_ho_hierarchy_isCDRSolOn`, `caseA_ho_P1_isCDRSolOn`, `caseA_ho_P2_isCDRSolOn`.

## Source correspondence

- `main.tex` (`arXiv:2209.01647v1`):
  - Section 2.1, lines 221–235 (`hoPrepotential`–`caseA_ho_P2_isCDRSolOn`).

## Formalization Notes

None for the declarations in this file.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2209_01647

/-! ### Domain Helpers and Heat Kernel Calculus -/

section Helpers

private lemma mem_Ioi_max_zero_neg {C t : ℝ} (ht : t ∈ Set.Ioi (max 0 (-C))) :
    0 < t ∧ 0 < t + C := by
  have ht' : max 0 (-C) < t := Set.mem_Ioi.mp ht
  exact ⟨lt_of_le_of_lt (le_max_left _ _) ht', by linarith [le_max_right (0 : ℝ) (-C)]⟩

/-- Congruence for `IsCDRSolOn` under pointwise agreement on an open rectangle `U ×ˢ T`. -/
theorem isCDRSolOn_congr_coeffs {P₁ P₂ C₁ C₂ r₁ r₂ : ℝ → ℝ → ℝ} {U T : Set ℝ}
    (hU : IsOpen U) (hT : IsOpen T)
    (hP : ∀ x ∈ U, ∀ t ∈ T, P₁ x t = P₂ x t)
    (hC : ∀ x ∈ U, ∀ t ∈ T, C₁ x t = C₂ x t)
    (hr : ∀ x ∈ U, ∀ t ∈ T, r₁ x t = r₂ x t)
    (hsol : IsCDRSolOn P₁ C₁ r₁ U T) :
    IsCDRSolOn P₂ C₂ r₂ U T := by
  rw [isCDRSolOn_iff] at hsol ⊢
  intro x hx t ht
  have h1 := hsol x hx t ht
  have hUx : (fun ξ ↦ P₁ ξ t) =ᶠ[𝓝 x] fun ξ ↦ P₂ ξ t :=
    eventually_of_mem (hU.mem_nhds hx) fun ξ hξ ↦ hP ξ hξ t ht
  have hTt : (fun τ ↦ P₁ x τ) =ᶠ[𝓝 t] fun τ ↦ P₂ x τ :=
    eventually_of_mem (hT.mem_nhds ht) fun τ hτ ↦ hP x hx τ hτ
  have hCx : (fun ξ ↦ C₁ ξ t * P₁ ξ t) =ᶠ[𝓝 x] fun ξ ↦ C₂ ξ t * P₂ ξ t :=
    eventually_of_mem (hU.mem_nhds hx) fun ξ hξ ↦ by dsimp only; rw [hC ξ hξ t ht, hP ξ hξ t ht]
  rw [isCDRSolAt_iff] at h1 ⊢
  rw [← PDE.timeDeriv_congr_time hTt,
    ← PDE.spaceDeriv_congr_space (f := fun ξ τ ↦ C₁ ξ τ * P₁ ξ τ) hCx,
    ← PDE.spaceSecondDeriv_congr_space hUx, ← hP x hx t ht, ← hr x hx t ht]
  exact h1

/-- Nonzero scalar scaling invariance of `IsCDRSolAt`. -/
theorem isCDRSolAt_const_mul_iff {c : ℝ} (hc : c ≠ 0) (P C r : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsCDRSolAt (fun ξ τ ↦ c * P ξ τ) C r x t ↔ IsCDRSolAt P C r x t := by
  have hdt : PDE.timeDeriv (fun ξ τ ↦ c * P ξ τ) x t = c * PDE.timeDeriv P x t := by
    rw [PDE.timeDeriv_apply, deriv_const_mul_field, PDE.timeDeriv_apply]
  have hdxC : PDE.spaceDeriv (fun ξ τ ↦ C ξ τ * (c * P ξ τ)) x t =
      c * PDE.spaceDeriv (fun ξ τ ↦ C ξ τ * P ξ τ) x t := by
    rw [PDE.spaceDeriv_apply, show (fun ξ ↦ C ξ t * (c * P ξ t)) =
        fun ξ ↦ c * (C ξ t * P ξ t) from funext fun _ ↦ by ring,
      deriv_const_mul_field, PDE.spaceDeriv_apply]
  have hxx : PDE.spaceSecondDeriv (fun ξ τ ↦ c * P ξ τ) x t = c * PDE.spaceSecondDeriv P x t := by
    have hd1 : (fun ξ ↦ PDE.spaceDeriv (fun z τ ↦ c * P z τ) ξ t) =
        fun ξ ↦ c * PDE.spaceDeriv P ξ t := funext fun ξ ↦ by
      rw [PDE.spaceDeriv_apply, deriv_const_mul_field, PDE.spaceDeriv_apply]
    rw [PDE.spaceSecondDeriv_apply, hd1, deriv_const_mul_field, PDE.spaceSecondDeriv_apply]
  rw [isCDRSolAt_iff, isCDRSolAt_iff, hdt, hdxC, hxx]
  exact ⟨fun h ↦ mul_left_cancel₀ hc (by linarith), fun h ↦ by linarith [congrArg (c * ·) h]⟩

private noncomputable def heatKernel (x t : ℝ) : ℝ :=
  1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-x ^ 2 / (4 * t))

private lemma heatKernel_contDiffOn (m : ℕ) :
    ContDiffOn ℝ (m : ℕ) (Function.uncurry heatKernel) ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0) := by
  have harg0 : ContDiffOn ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ 4 * Real.pi * p.2)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0) :=
    (contDiff_const.mul contDiff_snd).contDiffOn
  have hsqrt := harg0.sqrt fun p hp ↦ by have := Set.mem_Ioi.mp hp.2; positivity [Real.pi_pos]
  have hden2 : ∀ p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ),
      Real.sqrt (4 * Real.pi * p.2) ≠ 0 := fun p hp ↦
    (Real.sqrt_pos.mpr (by have := Set.mem_Ioi.mp hp.2; positivity [Real.pi_pos])).ne'
  have hexp_arg : ContDiffOn ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ -p.1 ^ 2 / (4 * p.2))
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0) :=
    ((contDiff_fst.pow 2).neg.contDiffOn).div (contDiff_const.mul contDiff_snd).contDiffOn
      fun p hp ↦ mul_ne_zero (by norm_num) (Set.mem_Ioi.mp hp.2).ne'
  exact ((contDiffOn_const (c := (1 : ℝ))).div hsqrt hden2).mul hexp_arg.exp

private lemma hasDerivAt_heatKernel_space (x t : ℝ) :
    HasDerivAt (fun ξ ↦ heatKernel ξ t) ((-x / (2 * t)) * heatKernel x t) x := by
  have harg : HasDerivAt (fun ξ ↦ -ξ ^ 2 / (4 * t)) (-x / (2 * t)) x := by
    refine (((hasDerivAt_id x).pow 2).neg.div_const (4 * t)).congr_deriv ?_
    simp only [id_eq]; ring
  refine (harg.exp.const_mul (1 / Real.sqrt (4 * Real.pi * t))).congr_deriv ?_
  dsimp only [heatKernel]; ring

private lemma heatKernel_spaceDeriv (x t : ℝ) :
    PDE.spaceDeriv heatKernel x t = (-x / (2 * t)) * heatKernel x t := by
  rw [PDE.spaceDeriv_apply, (hasDerivAt_heatKernel_space x t).deriv]

private lemma heatKernel_spaceSecondDeriv (x t : ℝ) :
    PDE.spaceSecondDeriv heatKernel x t =
      (-(1 / (2 * t)) + x ^ 2 / (4 * t ^ 2)) * heatKernel x t := by
  have hev : (fun ξ ↦ PDE.spaceDeriv heatKernel ξ t) =
      fun ξ ↦ (-ξ / (2 * t)) * heatKernel ξ t := funext fun ξ ↦ heatKernel_spaceDeriv ξ t
  have hlin : HasDerivAt (fun ξ ↦ -ξ / (2 * t)) (-1 / (2 * t)) x := by
    simpa [id_eq] using ((hasDerivAt_id x).neg.div_const (2 * t))
  rw [PDE.spaceSecondDeriv_apply, hev, (hlin.fun_mul (hasDerivAt_heatKernel_space x t)).deriv]
  ring

private lemma heatKernel_timeDeriv {x t : ℝ} (ht : 0 < t) :
    PDE.timeDeriv heatKernel x t =
      (-(1 / (2 * t)) + x ^ 2 / (4 * t ^ 2)) * heatKernel x t := by
  have h4pi : 0 < 4 * Real.pi * t := by positivity [Real.pi_pos]
  have hs : HasDerivAt (fun τ ↦ Real.sqrt (4 * Real.pi * τ))
      ((4 * Real.pi) / (2 * Real.sqrt (4 * Real.pi * t))) t :=
    ((hasDerivAt_id t).const_mul (4 * Real.pi) |>.congr_deriv (by simp)).sqrt h4pi.ne'
  have hinv : HasDerivAt (fun τ ↦ 1 / Real.sqrt (4 * Real.pi * τ))
      (-(1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t))) t := by
    refine ((hasDerivAt_const t (1 : ℝ)).fun_div hs (Real.sqrt_pos.mpr h4pi).ne').congr_deriv ?_
    have hsq : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t := Real.sq_sqrt h4pi.le
    field_simp [h4pi.ne', (Real.sqrt_pos.mpr h4pi).ne']; rw [hsq]; ring
  have harg : HasDerivAt (fun τ ↦ -x ^ 2 / (4 * τ)) (x ^ 2 / (4 * t ^ 2)) t := by
    have hden : HasDerivAt (fun τ ↦ 4 * τ) 4 t := by simpa using (hasDerivAt_id t).const_mul 4
    refine ((hasDerivAt_const t (-x ^ 2)).fun_div hden
      (mul_ne_zero (by norm_num) ht.ne')).congr_deriv ?_
    field_simp [ht.ne']; ring
  rw [PDE.timeDeriv_apply, show (fun τ ↦ heatKernel x τ) =
      fun τ ↦ (1 / Real.sqrt (4 * Real.pi * τ)) * Real.exp (-x ^ 2 / (4 * τ)) from rfl,
    (hinv.fun_mul harg.exp).deriv]
  dsimp only [heatKernel]; ring

end Helpers

/-! ### Case A Harmonic Oscillator Example (`main.tex:221-235`, Eqs. 20–22) -/

section CaseAHarmonicOscillator

/-- Harmonic oscillator prepotential `W₀(x; γ, t) = γ * x ^ 2 / 4`. -/
noncomputable def hoPrepotential (x a _ : ℝ) : ℝ := a * x ^ 2 / 4

/-- Definitional formula for `hoPrepotential`. -/
theorem hoPrepotential_def (x a t : ℝ) : hoPrepotential x a t = a * x ^ 2 / 4 := by rfl

/-- Pointwise evaluation formula for `hoPrepotential`. -/
@[simp, grind =]
theorem hoPrepotential_apply (x a t : ℝ) : hoPrepotential x a t = a * x ^ 2 / 4 := by rfl

/-- Time-dependent harmonic oscillator parameter `γ(t) = -1 / (t + C)`. -/
noncomputable def hoParam (C : ℝ) (_ : ℤ) (t : ℝ) : ℝ := -1 / (t + C)

/-- Definitional formula for `hoParam`. -/
theorem hoParam_def (C : ℝ) (n : ℤ) : hoParam C n = fun t ↦ -1 / (t + C) := by rfl

/-- Pointwise evaluation formula for `hoParam`. -/
@[simp, grind =]
theorem hoParam_apply (C : ℝ) (n : ℤ) (t : ℝ) : hoParam C n t = -1 / (t + C) := by rfl

/-- Ground-state Case A harmonic oscillator CDR solution `P₀`. -/
noncomputable def caseA_ho_P0 (C x t : ℝ) : ℝ :=
  Real.sqrt ((t + C) / (4 * Real.pi * t)) * Real.exp (-C * x ^ 2 / (4 * t * (t + C)))

/-- Definitional formula for `caseA_ho_P0`. -/
theorem caseA_ho_P0_def (C : ℝ) :
    caseA_ho_P0 C = fun x t ↦
      Real.sqrt ((t + C) / (4 * Real.pi * t)) * Real.exp (-C * x ^ 2 / (4 * t * (t + C))) := by
  rfl

/-- Pointwise evaluation formula for `caseA_ho_P0`. -/
@[simp, grind =]
theorem caseA_ho_P0_apply (C x t : ℝ) :
    caseA_ho_P0 C x t =
      Real.sqrt ((t + C) / (4 * Real.pi * t)) * Real.exp (-C * x ^ 2 / (4 * t * (t + C))) := by
  rfl

/-- First excited Case A harmonic oscillator hierarchy profile `P₁`. -/
noncomputable def caseA_ho_P1 (C x t : ℝ) : ℝ := (C * x / t) * caseA_ho_P0 C x t

/-- Definitional formula for `caseA_ho_P1`. -/
theorem caseA_ho_P1_def (C : ℝ) :
    caseA_ho_P1 C = fun x t ↦ (C * x / t) * caseA_ho_P0 C x t := by rfl

/-- Pointwise evaluation formula for `caseA_ho_P1`. -/
@[simp, grind =]
theorem caseA_ho_P1_apply (C x t : ℝ) :
    caseA_ho_P1 C x t = (C * x / t) * caseA_ho_P0 C x t := by rfl

/-- Second excited Case A harmonic oscillator hierarchy profile `P₂`. -/
noncomputable def caseA_ho_P2 (C x t : ℝ) : ℝ :=
  (C * (2 * C * t + 2 * t ^ 2 - C * x ^ 2) / t ^ 2) * caseA_ho_P0 C x t

/-- Definitional formula for `caseA_ho_P2`. -/
theorem caseA_ho_P2_def (C : ℝ) :
    caseA_ho_P2 C = fun x t ↦
      (C * (2 * C * t + 2 * t ^ 2 - C * x ^ 2) / t ^ 2) * caseA_ho_P0 C x t := by rfl

/-- Pointwise evaluation formula for `caseA_ho_P2`. -/
@[simp, grind =]
theorem caseA_ho_P2_apply (C x t : ℝ) :
    caseA_ho_P2 C x t =
      (C * (2 * C * t + 2 * t ^ 2 - C * x ^ 2) / t ^ 2) * caseA_ho_P0 C x t := by rfl

/-- Spatial derivative of `hoPrepotential (x, hoParam C n t, t)` away from `t + C = 0`. -/
theorem hoPrepotential_spaceDeriv {C x t : ℝ} (n : ℤ) (htc : t + C ≠ 0) :
    PDE.spaceDeriv (fun ξ τ ↦ hoPrepotential ξ (hoParam C n τ) τ) x t = -x / (2 * (t + C)) := by
  have h1 : HasDerivAt (fun ξ ↦ (-1 / (t + C)) * ξ ^ 2 / 4) (-x / (2 * (t + C))) x := by
    refine ((((hasDerivAt_id x).pow 2).const_mul (-1 / (t + C))).div_const 4).congr_deriv ?_
    simp only [id_eq]; field_simp [htc]; ring
  rw [PDE.spaceDeriv_apply, show (fun ξ ↦ hoPrepotential ξ (hoParam C n t) t) =
      fun ξ ↦ (-1 / (t + C)) * ξ ^ 2 / 4 from rfl, h1.deriv]

/-- Second spatial derivative of `hoPrepotential (x, hoParam C n t, t)` away from `t + C = 0`. -/
theorem hoPrepotential_spaceSecondDeriv {C x t : ℝ} (n : ℤ) (htc : t + C ≠ 0) :
    PDE.spaceSecondDeriv (fun ξ τ ↦ hoPrepotential ξ (hoParam C n τ) τ) x t =
      -1 / (2 * (t + C)) := by
  have hev : (fun ξ ↦ PDE.spaceDeriv (fun z τ ↦ hoPrepotential z (hoParam C n τ) τ) ξ t) =
      fun ξ ↦ -ξ / (2 * (t + C)) :=
    funext fun ξ ↦ hoPrepotential_spaceDeriv (x := ξ) n htc
  have h1 : HasDerivAt (fun ξ ↦ -ξ / (2 * (t + C))) (-1 / (2 * (t + C))) x := by
    refine ((hasDerivAt_id x).neg.div_const (2 * (t + C))).congr_deriv ?_; ring
  rw [PDE.spaceSecondDeriv_apply, hev, h1.deriv]

/-- Time derivative of `hoPrepotential (x, hoParam C n t, t)` away from `t + C = 0`. -/
theorem hoPrepotential_timeDeriv {C x t : ℝ} (n : ℤ) (htc : t + C ≠ 0) :
    PDE.timeDeriv (fun ξ τ ↦ hoPrepotential ξ (hoParam C n τ) τ) x t =
      x ^ 2 / (4 * (t + C) ^ 2) := by
  have hden : HasDerivAt (fun τ ↦ τ + C) 1 t := (hasDerivAt_id t).add_const C
  have hparam : HasDerivAt (fun τ ↦ -1 / (τ + C)) (1 / (t + C) ^ 2) t := by
    refine ((hasDerivAt_const t (-1 : ℝ)).fun_div hden htc).congr_deriv ?_; ring
  have hd : HasDerivAt (fun τ ↦ (-1 / (τ + C)) * x ^ 2 / 4) (x ^ 2 / (4 * (t + C) ^ 2)) t := by
    refine ((hparam.mul_const (x ^ 2)).div_const 4).congr_deriv ?_; field_simp [htc]
  rw [PDE.timeDeriv_apply, show (fun τ ↦ hoPrepotential x (hoParam C n τ) τ) =
      fun τ ↦ (-1 / (τ + C)) * x ^ 2 / 4 from rfl, hd.deriv]

/-- The Case A harmonic oscillator prepotential is shape invariant on
`Set.univ ×ˢ Set.Ioi (max 0 (-C))` with shift `R = id`. -/
theorem ho_isShapeInvariantOn (C : ℝ) (n : ℤ) :
    IsShapeInvariantOn hoPrepotential (hoParam C) id n Set.univ (Set.Ioi (max 0 (-C))) := by
  rw [isShapeInvariantOn_iff]
  intro x _ t ht
  have htc : t + C ≠ 0 := (mem_Ioi_max_zero_neg ht).2.ne'
  rw [isShapeInvariantAt_iff, hoPrepotential_spaceDeriv n htc,
    hoPrepotential_spaceSecondDeriv n htc, hoPrepotential_spaceDeriv (n + 1) htc,
    hoPrepotential_spaceSecondDeriv (n + 1) htc, hoParam_apply, id_eq]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Explicit convection coefficient `C(x, t) = x / (t + C)` for `hoPrepotential` away from
`t + C = 0`. -/
theorem ho_prepotentialConvection_eq {C x t : ℝ} (htc : t + C ≠ 0) :
    prepotentialConvection (fun ξ τ ↦ hoPrepotential ξ (hoParam C 0 τ) τ) x t = x / (t + C) := by
  rw [prepotentialConvection_apply, hoPrepotential_spaceDeriv 0 htc]; field_simp [htc]

/-- Explicit Case A reaction coefficient `r(x, t) = 1 / (t + C)` for `hoPrepotential` away from
`t + C = 0`. -/
theorem ho_reaction_eq {C x t : ℝ} (htc : t + C ≠ 0) :
    -2 * PDE.spaceSecondDeriv (fun ξ τ ↦ hoPrepotential ξ (hoParam C 0 τ) τ) x t =
      1 / (t + C) := by
  rw [hoPrepotential_spaceSecondDeriv 0 htc]; field_simp [htc]

private lemma caseA_ho_psi_eq {C x t : ℝ} (ht : t ∈ Set.Ioi (max 0 (-C))) :
    Real.exp (-hoPrepotential x (hoParam C 0 t) t) * (Real.sqrt (t + C) * heatKernel x t) =
      caseA_ho_P0 C x t := by
  rcases mem_Ioi_max_zero_neg ht with ⟨ht0, htc⟩
  have hsqrt : Real.sqrt (t + C) / Real.sqrt (4 * Real.pi * t) =
      Real.sqrt ((t + C) / (4 * Real.pi * t)) := (Real.sqrt_div htc.le _).symm
  have hexp_arg : -hoPrepotential x (hoParam C 0 t) t + -x ^ 2 / (4 * t) =
      -C * x ^ 2 / (4 * t * (t + C)) := by
    rw [hoPrepotential_apply, hoParam_apply]; field_simp [ht0.ne', htc.ne']; ring
  dsimp only [heatKernel]; rw [caseA_ho_P0_apply]
  calc
    Real.exp (-hoPrepotential x (hoParam C 0 t) t) *
        (Real.sqrt (t + C) * (1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-x ^ 2 / (4 * t))))
        = (Real.sqrt (t + C) / Real.sqrt (4 * Real.pi * t)) *
            (Real.exp (-hoPrepotential x (hoParam C 0 t) t) * Real.exp (-x ^ 2 / (4 * t))) := by
          ring
    _ = Real.sqrt ((t + C) / (4 * Real.pi * t)) * Real.exp (-C * x ^ 2 / (4 * t * (t + C))) := by
        rw [hsqrt, ← Real.exp_add, hexp_arg]

/-- `caseA_ho_P0` solves the Case A harmonic oscillator CDR equation on
`Set.univ ×ˢ Set.Ioi (max 0 (-C))`. -/
theorem caseA_ho_P0_isCDRSolOn (C : ℝ) :
    IsCDRSolOn (caseA_ho_P0 C)
      (prepotentialConvection (fun ξ τ ↦ hoPrepotential ξ (hoParam C 0 τ) τ))
      (fun _ t ↦ 1 / (t + C)) Set.univ (Set.Ioi (max 0 (-C))) := by
  let T := Set.Ioi (max 0 (-C))
  let W₀ : ℝ → ℝ → ℝ := fun ξ τ ↦ hoPrepotential ξ (hoParam C 0 τ) τ
  let Ψ₀ : ℝ → ℝ → ℝ := fun ξ τ ↦ Real.sqrt (τ + C) * heatKernel ξ τ
  let r₀ : ℝ → ℝ → ℝ := fun _ τ ↦ 1 / (τ + C)
  have hUT : IsOpen ((Set.univ : Set ℝ) ×ˢ T) := isOpen_univ.prod isOpen_Ioi
  have hsol_exp : IsCDRSolOn (fun ξ τ ↦ Real.exp (-W₀ ξ τ) * Ψ₀ ξ τ)
      (prepotentialConvection W₀) r₀ Set.univ T := by
    rw [isCDRSolOn_iff]
    intro x _ t ht
    rcases mem_Ioi_max_zero_neg ht with ⟨ht0, htc⟩
    have hxt : (Set.univ : Set ℝ) ×ˢ T ∈ 𝓝 (x, t) := hUT.mem_nhds ⟨Set.mem_univ x, ht⟩
    have htc_cd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ p.2 + C) ((Set.univ : Set ℝ) ×ˢ T) :=
      (contDiff_snd.add contDiff_const).contDiffOn
    have hW_cd : ContDiffAt ℝ 2 (Function.uncurry W₀) (x, t) := by
      have hcd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (-1 / (p.2 + C)) * p.1 ^ 2 / 4)
          ((Set.univ : Set ℝ) ×ˢ T) :=
        (((contDiffOn_const (c := (-1 : ℝ))).div htc_cd
          fun p hp ↦ (mem_Ioi_max_zero_neg hp.2).2.ne').mul
          (contDiff_fst.pow 2).contDiffOn).div_const 4
      exact hcd.contDiffAt hxt
    have hΨ_cd : ContDiffAt ℝ 2 (Function.uncurry Ψ₀) (x, t) := by
      have hs := htc_cd.sqrt fun p hp ↦ (mem_Ioi_max_zero_neg hp.2).2.ne'
      have hk := (heatKernel_contDiffOn 2).mono (Set.prod_mono_right
        fun τ (hτ : τ ∈ Set.Ioi (max 0 (-C))) ↦ (mem_Ioi_max_zero_neg hτ).1)
      exact (hs.mul hk).contDiffAt hxt
    rw [isCDRSolAt_exp_neg_mul_iff (PDE.contDiffAt_spaceSlice hW_cd)
      (PDE.contDiffAt_spaceSlice hΨ_cd) ((PDE.contDiffAt_timeSlice hW_cd).differentiableAt
      (by norm_num)) ((PDE.contDiffAt_timeSlice hΨ_cd).differentiableAt (by norm_num)),
      PDE.isImaginaryTimeSchrodingerAt_iff, cdrPotential_apply]
    have hpot : (PDE.spaceDeriv W₀ x t) ^ 2 - PDE.spaceSecondDeriv W₀ x t - PDE.timeDeriv W₀ x t -
        r₀ x t = -1 / (2 * (t + C)) := by
      rw [hoPrepotential_spaceDeriv 0 htc.ne', hoPrepotential_spaceSecondDeriv 0 htc.ne',
        hoPrepotential_timeDeriv 0 htc.ne']
      dsimp only [r₀]; field_simp [htc.ne']; ring
    have hΨ_dt : PDE.timeDeriv Ψ₀ x t =
        (1 / (2 * (t + C))) * Ψ₀ x t + Real.sqrt (t + C) * PDE.timeDeriv heatKernel x t := by
      have hs_t : HasDerivAt (fun τ ↦ Real.sqrt (τ + C)) (1 / (2 * Real.sqrt (t + C))) t := by
        simpa using ((hasDerivAt_id t).add_const C).sqrt htc.ne'
      have hk_cd : ContDiffAt ℝ 2 (fun τ ↦ heatKernel x τ) t :=
        PDE.contDiffAt_timeSlice ((heatKernel_contDiffOn 2).contDiffAt
          ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨Set.mem_univ x, ht0⟩))
      rw [PDE.timeDeriv_apply, (hs_t.fun_mul (PDE.hasDerivAt_timeDeriv
        (hk_cd.differentiableAt (by norm_num)))).deriv]
      dsimp only [Ψ₀]
      field_simp [htc.ne', (Real.sqrt_pos.mpr htc).ne']; rw [Real.sq_sqrt htc.le]
    have hΨ_xx : PDE.spaceSecondDeriv Ψ₀ x t =
        Real.sqrt (t + C) * PDE.spaceSecondDeriv heatKernel x t := by
      have hd1 : (fun ξ ↦ PDE.spaceDeriv Ψ₀ ξ t) =
          fun ξ ↦ Real.sqrt (t + C) * PDE.spaceDeriv heatKernel ξ t := funext fun ξ ↦ by
        rw [PDE.spaceDeriv_apply, show (fun z ↦ Ψ₀ z t) =
            fun z ↦ Real.sqrt (t + C) * heatKernel z t from rfl, deriv_const_mul_field,
          PDE.spaceDeriv_apply]
      rw [PDE.spaceSecondDeriv_apply, hd1, deriv_const_mul_field, PDE.spaceSecondDeriv_apply]
    rw [hpot, hΨ_dt, hΨ_xx, heatKernel_timeDeriv ht0, heatKernel_spaceSecondDeriv]; ring
  exact isCDRSolOn_congr_coeffs isOpen_univ isOpen_Ioi
    (fun x _ t ht ↦ caseA_ho_psi_eq ht) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hsol_exp

private lemma caseAHierarchyPrepotential_ho_eq {C t₀ x t : ℝ} (k : ℕ)
    (ht₀ : t₀ ∈ Set.Ioi (max 0 (-C))) (ht : t ∈ Set.Ioi (max 0 (-C))) :
    caseAHierarchyPrepotential hoPrepotential (hoParam C) id 0 t₀ k x t =
      hoPrepotential x (hoParam C 0 t) t + (k : ℝ) * (Real.log (t₀ + C) - Real.log (t + C)) := by
  have hsum : ∀ τ : ℝ, (∑ s ∈ Finset.Ico (0 - (k : ℤ)) 0, id (hoParam C s τ)) =
      (k : ℝ) * (-1 / (τ + C)) := fun τ ↦ by simp [Finset.sum_const, Int.card_Ico]
  have hint : (∫ τ in t₀..t, (k : ℝ) * (-1 / (τ + C))) =
      (k : ℝ) * (Real.log (t₀ + C) - Real.log (t + C)) := by
    rw [intervalIntegral.integral_const_mul]
    have hderiv : ∀ τ ∈ Set.uIcc t₀ t,
        HasDerivAt (fun u ↦ -Real.log (u + C)) (-1 / (τ + C)) τ := fun τ hτ ↦ by
      have hτc := (mem_Ioi_max_zero_neg (ordConnected_Ioi.uIcc_subset ht₀ ht hτ)).2
      refine (((hasDerivAt_id τ).add_const C).log hτc.ne').neg.congr_deriv ?_
      simp only [id_eq]; ring
    have hint_neg : IntervalIntegrable (fun τ ↦ -1 / (τ + C)) MeasureTheory.volume t₀ t :=
      ContinuousOn.intervalIntegrable (continuousOn_const.div
        (continuous_id.add continuous_const).continuousOn fun τ hτ ↦
        (mem_Ioi_max_zero_neg (ordConnected_Ioi.uIcc_subset ht₀ ht hτ)).2.ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_neg]; ring
  rw [caseAHierarchyPrepotential_apply, hoPrepotential_apply, hoPrepotential_apply,
    hoParam_apply, hoParam_apply]
  simp_rw [hsum]; rw [hint]

private lemma caseAHierarchyPrepotential_ho_spaceDeriv (C t₀ : ℝ) (k : ℕ) (x t : ℝ) :
    PDE.spaceDeriv (caseAHierarchyPrepotential hoPrepotential (hoParam C) id 0 t₀ k) x t =
      PDE.spaceDeriv (fun ξ τ ↦ hoPrepotential ξ (hoParam C 0 τ) τ) x t := by
  have h : (fun ξ ↦ caseAHierarchyPrepotential hoPrepotential (hoParam C) id 0 t₀ k ξ t) =
      fun ξ ↦ (fun z τ ↦ hoPrepotential z (hoParam C 0 τ) τ) ξ t +
        ∫ τ in t₀..t, ∑ s ∈ Finset.Ico (0 - (k : ℤ)) 0, id (hoParam C s τ) :=
    funext fun ξ ↦ by rw [caseAHierarchyPrepotential_apply]; rfl
  rw [PDE.spaceDeriv_apply, h, deriv_add_const, PDE.spaceDeriv_apply]

/-- First partner `caseAHierarchySol ... 1` equals `-1 / (2 * (t₀ + C)) * caseA_ho_P1 C x t`. -/
theorem caseA_ho_hierarchy_one {C t₀ x t : ℝ}
    (ht₀ : t₀ ∈ Set.Ioi (max 0 (-C))) (ht : t ∈ Set.Ioi (max 0 (-C))) :
    caseAHierarchySol hoPrepotential (hoParam C) id 0 t₀ (caseA_ho_P0 C) 1 x t =
      -1 / (2 * (t₀ + C)) * caseA_ho_P1 C x t := by
  rcases mem_Ioi_max_zero_neg ht₀ with ⟨_, ht₀c⟩
  rcases mem_Ioi_max_zero_neg ht with ⟨ht0, htc⟩
  have hW0_eq := caseAHierarchyPrepotential_zero hoPrepotential (hoParam C) id 0 t₀
  have hprod : ∀ ξ : ℝ,
      Real.exp (caseAHierarchyPrepotential hoPrepotential (hoParam C) id 0 t₀ 0 ξ t) *
          caseA_ho_P0 C ξ t = Real.sqrt (t + C) * heatKernel ξ t := fun ξ ↦ by
    rw [hW0_eq, ← caseA_ho_psi_eq ht, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_mul]
  have hdx : PDE.spaceDeriv
      (fun ξ τ ↦ Real.exp (caseAHierarchyPrepotential hoPrepotential (hoParam C) id 0 t₀ 0 ξ τ) *
        caseA_ho_P0 C ξ τ) x t =
      Real.sqrt (t + C) * ((-x / (2 * t)) * heatKernel x t) := by
    rw [PDE.spaceDeriv_apply, show (fun ξ ↦ Real.exp
        (caseAHierarchyPrepotential hoPrepotential (hoParam C) id 0 t₀ 0 ξ t) *
        caseA_ho_P0 C ξ t) = fun ξ ↦ Real.sqrt (t + C) * heatKernel ξ t from funext hprod,
      deriv_const_mul_field, ← PDE.spaceDeriv_apply, heatKernel_spaceDeriv]
  have hW0_dx : PDE.spaceDeriv
      (caseAHierarchyPrepotential hoPrepotential (hoParam C) id 0 t₀ 0) x t =
      -x / (2 * (t + C)) := by rw [hW0_eq, hoPrepotential_spaceDeriv 0 htc.ne']
  have hexp_W1 : Real.exp
      (-caseAHierarchyPrepotential hoPrepotential (hoParam C) id 0 t₀ 1 x t) =
      ((t + C) / (t₀ + C)) * Real.exp (-hoPrepotential x (hoParam C 0 t) t) := by
    rw [caseAHierarchyPrepotential_ho_eq 1 ht₀ ht,
      show -(hoPrepotential x (hoParam C 0 t) t +
        ((1 : ℕ) : ℝ) * (Real.log (t₀ + C) - Real.log (t + C))) =
        (Real.log (t + C) - Real.log (t₀ + C)) + -hoPrepotential x (hoParam C 0 t) t by
        push_cast; ring,
      Real.exp_add, Real.exp_sub, Real.exp_log htc, Real.exp_log ht₀c]
  rw [caseAHierarchySol_succ, caseAHierarchySol_zero, caseADarbouxPartner_apply, hdx, hW0_dx,
    hprod x, hexp_W1, caseA_ho_P1_apply, ← caseA_ho_psi_eq ht]
  field_simp [ht0.ne', htc.ne', ht₀c.ne']; ring

/-- Second partner `caseAHierarchySol ... 2` equals
`-1 / (4 * (t₀ + C) ^ 2) * caseA_ho_P2 C x t`. -/
theorem caseA_ho_hierarchy_two {C t₀ x t : ℝ}
    (ht₀ : t₀ ∈ Set.Ioi (max 0 (-C))) (ht : t ∈ Set.Ioi (max 0 (-C))) :
    caseAHierarchySol hoPrepotential (hoParam C) id 0 t₀ (caseA_ho_P0 C) 2 x t =
      -1 / (4 * (t₀ + C) ^ 2) * caseA_ho_P2 C x t := by
  rcases mem_Ioi_max_zero_neg ht₀ with ⟨_, ht₀c⟩
  rcases mem_Ioi_max_zero_neg ht with ⟨ht0, htc⟩
  have hW1_eq : ∀ ξ : ℝ,
      Real.exp (caseAHierarchyPrepotential hoPrepotential (hoParam C) id 0 t₀ 1 ξ t) =
        ((t₀ + C) / (t + C)) * Real.exp (hoPrepotential ξ (hoParam C 0 t) t) := fun ξ ↦ by
    rw [caseAHierarchyPrepotential_ho_eq 1 ht₀ ht,
      show hoPrepotential ξ (hoParam C 0 t) t +
        ((1 : ℕ) : ℝ) * (Real.log (t₀ + C) - Real.log (t + C)) =
        (Real.log (t₀ + C) - Real.log (t + C)) + hoPrepotential ξ (hoParam C 0 t) t by
        push_cast; ring,
      Real.exp_add, Real.exp_sub, Real.exp_log ht₀c, Real.exp_log htc]
  have hprod : (fun ξ ↦
      Real.exp (caseAHierarchyPrepotential hoPrepotential (hoParam C) id 0 t₀ 1 ξ t) *
        caseAHierarchySol hoPrepotential (hoParam C) id 0 t₀ (caseA_ho_P0 C) 1 ξ t) =
      fun ξ ↦ ((-C / (2 * t * (t + C))) * Real.sqrt (t + C)) * (ξ * heatKernel ξ t) :=
    funext fun ξ ↦ by
      rw [caseA_ho_hierarchy_one ht₀ ht, caseA_ho_P1_apply, hW1_eq ξ, ← caseA_ho_psi_eq ht]
      have hcan : Real.exp (hoPrepotential ξ (hoParam C 0 t) t) *
          Real.exp (-hoPrepotential ξ (hoParam C 0 t) t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        ((t₀ + C) / (t + C)) * Real.exp (hoPrepotential ξ (hoParam C 0 t) t) *
            (-1 / (2 * (t₀ + C)) * ((C * ξ / t) *
              (Real.exp (-hoPrepotential ξ (hoParam C 0 t) t) *
                (Real.sqrt (t + C) * heatKernel ξ t))))
            = ((t₀ + C) / (t + C)) * (-1 / (2 * (t₀ + C))) * (C / t) *
                (Real.exp (hoPrepotential ξ (hoParam C 0 t) t) *
                  Real.exp (-hoPrepotential ξ (hoParam C 0 t) t)) *
                Real.sqrt (t + C) * (ξ * heatKernel ξ t) := by ring
        _ = ((-C / (2 * t * (t + C))) * Real.sqrt (t + C)) * (ξ * heatKernel ξ t) := by
            rw [hcan]; field_simp [ht0.ne', htc.ne', ht₀c.ne']
  have hdx : PDE.spaceDeriv
      (fun ξ τ ↦ Real.exp (caseAHierarchyPrepotential hoPrepotential (hoParam C) id 0 t₀ 1 ξ τ) *
        caseAHierarchySol hoPrepotential (hoParam C) id 0 t₀ (caseA_ho_P0 C) 1 ξ τ) x t =
      ((-C / (2 * t * (t + C))) * Real.sqrt (t + C)) *
        ((1 - x ^ 2 / (2 * t)) * heatKernel x t) := by
    have hxk : HasDerivAt (fun ξ ↦ ξ * heatKernel ξ t)
        ((1 - x ^ 2 / (2 * t)) * heatKernel x t) x := by
      refine ((hasDerivAt_id x).fun_mul (hasDerivAt_heatKernel_space x t)).congr_deriv ?_
      simp only [id_eq]; ring
    rw [PDE.spaceDeriv_apply, hprod, deriv_const_mul_field, hxk.deriv]
  have hW1_dx : PDE.spaceDeriv
      (caseAHierarchyPrepotential hoPrepotential (hoParam C) id 0 t₀ 1) x t =
      -x / (2 * (t + C)) := by
    rw [caseAHierarchyPrepotential_ho_spaceDeriv, hoPrepotential_spaceDeriv 0 htc.ne']
  have hexp_W2 : Real.exp
      (-caseAHierarchyPrepotential hoPrepotential (hoParam C) id 0 t₀ 2 x t) =
      ((t + C) / (t₀ + C)) ^ 2 * Real.exp (-hoPrepotential x (hoParam C 0 t) t) := by
    rw [caseAHierarchyPrepotential_ho_eq 2 ht₀ ht,
      show -(hoPrepotential x (hoParam C 0 t) t +
        ((2 : ℕ) : ℝ) * (Real.log (t₀ + C) - Real.log (t + C))) =
        ((Real.log (t + C) - Real.log (t₀ + C)) + (Real.log (t + C) - Real.log (t₀ + C))) +
          -hoPrepotential x (hoParam C 0 t) t by push_cast; ring,
      Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_log htc, Real.exp_log ht₀c]
    ring
  rw [caseAHierarchySol_succ, caseADarbouxPartner_apply, hdx, hW1_dx, congrFun hprod x, hexp_W2,
    caseA_ho_P2_apply, ← caseA_ho_psi_eq ht]
  field_simp [ht0.ne', htc.ne', ht₀c.ne']; ring

/-- Every iterate `caseAHierarchySol ... k` solves the same Case A harmonic oscillator CDR
equation on `Set.univ ×ˢ Set.Ioi (max 0 (-C))`. -/
theorem caseA_ho_hierarchy_isCDRSolOn (C t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioi (max 0 (-C))) (k : ℕ) :
    IsCDRSolOn
      (caseAHierarchySol hoPrepotential (hoParam C) id 0 t₀ (caseA_ho_P0 C) k)
      (prepotentialConvection (fun ξ τ ↦ hoPrepotential ξ (hoParam C 0 τ) τ))
      (fun _ t ↦ 1 / (t + C)) Set.univ (Set.Ioi (max 0 (-C))) := by
  let T : Set ℝ := Set.Ioi (max 0 (-C))
  let D : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ T
  have hP0_cd : ContDiffOn ℝ (3 + k : ℕ) (Function.uncurry (caseA_ho_P0 C)) D := by
    have hnum : ContDiffOn ℝ (3 + k : ℕ) (fun p : ℝ × ℝ ↦ p.2 + C) D :=
      (contDiff_snd.add contDiff_const).contDiffOn
    have hden : ContDiffOn ℝ (3 + k : ℕ) (fun p : ℝ × ℝ ↦ 4 * Real.pi * p.2) D :=
      (contDiff_const.mul contDiff_snd).contDiffOn
    have hsq := (hnum.div hden fun p hp ↦ by
        have := (mem_Ioi_max_zero_neg hp.2).1; positivity [Real.pi_pos]).sqrt
      fun p hp ↦ (div_pos (mem_Ioi_max_zero_neg hp.2).2
        (by have := (mem_Ioi_max_zero_neg hp.2).1; positivity [Real.pi_pos])).ne'
    have hexp_num : ContDiffOn ℝ (3 + k : ℕ) (fun p : ℝ × ℝ ↦ -C * p.1 ^ 2) D :=
      (contDiff_const.mul (contDiff_fst.pow 2)).contDiffOn
    have hexp_den : ContDiffOn ℝ (3 + k : ℕ) (fun p : ℝ × ℝ ↦ 4 * p.2 * (p.2 + C)) D :=
      ((contDiff_const.mul contDiff_snd).mul (contDiff_snd.add contDiff_const)).contDiffOn
    have hexp := (hexp_num.div hexp_den fun p hp ↦ by
        have h1 := (mem_Ioi_max_zero_neg hp.2).1
        have h2 := (mem_Ioi_max_zero_neg hp.2).2; positivity).exp
    exact hsq.mul hexp
  have hW_reg : ∀ j ≤ k, ContDiffOn ℝ (3 + k : ℕ)
      (fun p : ℝ × ℝ ↦ hoPrepotential p.1 (hoParam C (0 - (j : ℤ)) p.2) p.2) D := fun _ _ ↦ by
    have htc : ContDiffOn ℝ (3 + k : ℕ) (fun p : ℝ × ℝ ↦ p.2 + C) D :=
      (contDiff_snd.add contDiff_const).contDiffOn
    exact (((contDiffOn_const (c := (-1 : ℝ))).div htc
      fun p hp ↦ (mem_Ioi_max_zero_neg hp.2).2.ne').mul
      (contDiff_fst.pow 2).contDiffOn).div_const 4
  have hR_reg : ∀ s ∈ Finset.Ico (0 - (k : ℤ)) 0, ContDiffOn ℝ (2 + k : ℕ)
      (fun τ ↦ id (hoParam C s τ)) T := fun _ _ ↦
    (contDiffOn_const (c := (-1 : ℝ))).div ((contDiff_id.add contDiff_const).contDiffOn :
      ContDiffOn ℝ (2 + k : ℕ) (fun τ : ℝ ↦ τ + C) T)
      fun τ hτ ↦ (mem_Ioi_max_zero_neg hτ).2.ne'
  have hsol₀ := isCDRSolOn_congr_coeffs isOpen_univ isOpen_Ioi (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl)
    (fun x _ t ht ↦
      (ho_reaction_eq (C := C) (x := x) (t := t) (mem_Ioi_max_zero_neg ht).2.ne').symm)
    (caseA_ho_P0_isCDRSolOn C)
  have hhier := caseAHierarchySol_isCDRSolOn isOpen_univ isOpen_Ioi ordConnected_Ioi ht₀ hP0_cd
    hW_reg hR_reg (fun _ _ ↦ ho_isShapeInvariantOn C _) (fun _ _ _ _ _ _ ↦ rfl) hsol₀
  refine isCDRSolOn_congr_coeffs isOpen_univ isOpen_Ioi (fun _ _ _ _ ↦ rfl) ?_ ?_ hhier
  · intro x _ t _
    rw [prepotentialConvection_apply, prepotentialConvection_apply,
      caseAHierarchyPrepotential_ho_spaceDeriv]
  · intro x _ t ht
    have hd : (fun ξ ↦ PDE.spaceDeriv
        (caseAHierarchyPrepotential hoPrepotential (hoParam C) id 0 t₀ k) ξ t) =
        fun ξ ↦ PDE.spaceDeriv (fun z s ↦ hoPrepotential z (hoParam C 0 s) s) ξ t :=
      funext fun ξ ↦ caseAHierarchyPrepotential_ho_spaceDeriv C t₀ k ξ t
    rw [PDE.spaceSecondDeriv_apply, hd, ← PDE.spaceSecondDeriv_apply,
      ho_reaction_eq (mem_Ioi_max_zero_neg ht).2.ne']

private lemma caseA_ho_sol_of_mul {C c t₀ : ℝ} {k : ℕ} {P : ℝ → ℝ → ℝ}
    (hc : c ≠ 0) (ht₀ : t₀ ∈ Set.Ioi (max 0 (-C)))
    (heq : ∀ x t, t ∈ Set.Ioi (max 0 (-C)) →
      caseAHierarchySol hoPrepotential (hoParam C) id 0 t₀ (caseA_ho_P0 C) k x t = c * P x t) :
    IsCDRSolOn P
      (prepotentialConvection (fun ξ τ ↦ hoPrepotential ξ (hoParam C 0 τ) τ))
      (fun _ t ↦ 1 / (t + C)) Set.univ (Set.Ioi (max 0 (-C))) := by
  have h2 := isCDRSolOn_congr_coeffs isOpen_univ isOpen_Ioi
    (fun x _ t ht ↦ heq x t ht) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (caseA_ho_hierarchy_isCDRSolOn C t₀ ht₀ k)
  rw [isCDRSolOn_iff] at h2 ⊢
  intro x hx t ht
  exact (isCDRSolAt_const_mul_iff hc _ _ _ x t).mp (h2 x hx t ht)

/-- `caseA_ho_P1` directly solves the Case A harmonic oscillator CDR equation. -/
theorem caseA_ho_P1_isCDRSolOn (C : ℝ) :
    IsCDRSolOn (caseA_ho_P1 C)
      (prepotentialConvection (fun ξ τ ↦ hoPrepotential ξ (hoParam C 0 τ) τ))
      (fun _ t ↦ 1 / (t + C)) Set.univ (Set.Ioi (max 0 (-C))) := by
  let t₀ := max 0 (-C) + 1
  have ht₀ : t₀ ∈ Set.Ioi (max 0 (-C)) := lt_add_one _
  have ht₀c := (mem_Ioi_max_zero_neg ht₀).2
  exact caseA_ho_sol_of_mul (div_ne_zero (by norm_num) (by linarith)) ht₀
    (fun _ _ ht ↦ caseA_ho_hierarchy_one ht₀ ht)

/-- `caseA_ho_P2` directly solves the Case A harmonic oscillator CDR equation. -/
theorem caseA_ho_P2_isCDRSolOn (C : ℝ) :
    IsCDRSolOn (caseA_ho_P2 C)
      (prepotentialConvection (fun ξ τ ↦ hoPrepotential ξ (hoParam C 0 τ) τ))
      (fun _ t ↦ 1 / (t + C)) Set.univ (Set.Ioi (max 0 (-C))) := by
  let t₀ := max 0 (-C) + 1
  have ht₀ : t₀ ∈ Set.Ioi (max 0 (-C)) := lt_add_one _
  have ht₀c := (mem_Ioi_max_zero_neg ht₀).2
  exact caseA_ho_sol_of_mul (div_ne_zero (by norm_num) (by positivity)) ht₀
    (fun _ _ ht ↦ caseA_ho_hierarchy_two ht₀ ht)

end CaseAHarmonicOscillator

end Papers.arxiv_2209_01647
