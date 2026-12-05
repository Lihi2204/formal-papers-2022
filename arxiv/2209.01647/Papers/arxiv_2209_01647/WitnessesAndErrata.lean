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

public import Papers.arxiv_2209_01647.ExamplesCaseA
public import Papers.arxiv_2209_01647.ExamplesCaseC

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Case B & Similarity Non-Vacuity Witnesses and Formal Source Discrepancies

Non-vacuity witnesses for Section 2.2 (Case B radial oscillator) and Section 3 (similarity
Pöschl–Teller SUSY partner), together with compiling counterexamples witnessing the source
errata in Choon-Lin Ho, *Supersymmetry and Convection–Diffusion–Reaction equations*
(`arXiv:2209.01647v1`).

## Main declarations

- **Section 2.2 (Case B radial oscillator witness)**: `radPrepotential`, `radParam`, `radShift`,
  `rad_P0`, `rad_isShapeInvariantOn`, `radParam_one_ne_neg_one`, `rad_P0_isCDRSolOn`,
  `rad_hierarchy_one_eq`, `rad_hierarchy_one_ne_zero`, `rad_hierarchy_one_isCDRSolOn`.
- **Section 3 (Similarity SUSY witness)**: `similarity_poschlTeller_partner_sol`.
- **Source discrepancy counterexamples**: `erratum_caseB_shapeInvariance_counterexample`,
  `erratum_caseC_example_params_counterexample`, `erratum_caseC_partner_sign_counterexample`,
  `erratum_similarity_ode_sigma_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2209.01647v1`):
  - Section 2.2, lines 270–293 (`radPrepotential`–`rad_hierarchy_one_isCDRSolOn`, and
    `erratum_caseB_shapeInvariance_counterexample` for line 271).
  - Section 2.3, lines 353–361 (`erratum_caseC_example_params_counterexample` for lines 353–356,
    and `erratum_caseC_partner_sign_counterexample` for line 360).
  - Section 3, lines 396–422 (`similarity_poschlTeller_partner_sol`, and
    `erratum_similarity_ode_sigma_counterexample` for lines 398 and 401).

## Formalization Notes

- `erratum_caseB_shapeInvariance_counterexample`: witnesses the `a_{n-1}(t)` misprint in
  `main.tex` line 271 (`5 ≠ 3` at `n = 1, x = 1, t = 1`).
- `erratum_caseC_example_params_counterexample`: witnesses the misprints
  `ω₁ = a x + a x^2 - ln(t+C)/2` (`main.tex` line 353) and `S₁ = ln(t+C)/2 - a t^2`
  (`main.tex` line 354) at `a = 1, C = 0, x = 1, t = 2`.
- `erratum_caseC_partner_sign_counterexample`: witnesses the omitted `-1` factor between
  `\label{P1c}` and Eq. (42) (`main.tex` line 360) at `a = 0, C = 1, x = 1, t = 1`.
- `erratum_similarity_ode_sigma_counterexample`: witnesses the `σ` for `α` misprint in
  `main.tex` lines 398 and 401 (`-1 ≠ 0` at `α = 2, μ = 0, σ ≡ 1, Φ ≡ -2, y ≡ 1`).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2209_01647

/-! ### Case B Non-Vacuity Radial Oscillator Witness -/

section CaseBRadialOscillator

/-- Radial oscillator prepotential `W(x; a, t) = x^2 / 2 - a log x + t`. -/
noncomputable def radPrepotential (x a t : ℝ) : ℝ := x ^ 2 / 2 - a * Real.log x + t

/-- Definitional formula for `radPrepotential`. -/
theorem radPrepotential_def (x a t : ℝ) :
    radPrepotential x a t = x ^ 2 / 2 - a * Real.log x + t := by rfl

/-- Pointwise evaluation formula for `radPrepotential`. -/
@[simp, grind =]
theorem radPrepotential_apply (x a t : ℝ) :
    radPrepotential x a t = x ^ 2 / 2 - a * Real.log x + t := by rfl

/-- Radial oscillator angular-momentum parameter sequence `a_n(t) = n + 1`. -/
def radParam (n : ℤ) (_ : ℝ) : ℝ := (n : ℝ) + 1

/-- Definitional formula for `radParam`. -/
theorem radParam_def (n : ℤ) : radParam n = fun _ ↦ (n : ℝ) + 1 := by rfl

/-- Pointwise evaluation formula for `radParam`. -/
@[simp, grind =]
theorem radParam_apply (n : ℤ) (t : ℝ) : radParam n t = (n : ℝ) + 1 := by rfl

/-- Radial oscillator shape-invariance shift `R(a) = 4`. -/
def radShift (_ : ℝ) : ℝ := 4

/-- Definitional formula for `radShift`. -/
theorem radShift_def : radShift = fun _ ↦ (4 : ℝ) := by rfl

/-- Pointwise evaluation formula for `radShift`. -/
@[simp, grind =]
theorem radShift_apply (a : ℝ) : radShift a = 4 := by rfl

/-- Ground-state radial oscillator Case B CDR solution `P₀(x, t) = x exp(-x^2)`. -/
noncomputable def rad_P0 (x _ : ℝ) : ℝ := x * Real.exp (-x ^ 2)

/-- Definitional formula for `rad_P0`. -/
theorem rad_P0_def : rad_P0 = fun x _ ↦ x * Real.exp (-x ^ 2) := by rfl

/-- Pointwise evaluation formula for `rad_P0`. -/
@[simp, grind =]
theorem rad_P0_apply (x t : ℝ) : rad_P0 x t = x * Real.exp (-x ^ 2) := by rfl

private lemma radPrepotential_spaceDeriv {x : ℝ} (hx : x ≠ 0) (n : ℤ) (t : ℝ) :
    PDE.spaceDeriv (fun ξ τ ↦ radPrepotential ξ (radParam n τ) τ) x t =
      x - ((n : ℝ) + 1) / x := by
  have h1 : HasDerivAt (fun ξ ↦ ξ ^ 2 / 2) x x := by
    refine (((hasDerivAt_id x).pow 2).div_const 2).congr_deriv ?_; simp only [id_eq]; ring
  have h2 : HasDerivAt (fun ξ ↦ ((n : ℝ) + 1) * Real.log ξ) (((n : ℝ) + 1) / x) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).log hx).const_mul ((n : ℝ) + 1)
  rw [PDE.spaceDeriv_apply, show (fun ξ ↦ radPrepotential ξ (radParam n t) t) =
      fun ξ ↦ ξ ^ 2 / 2 - ((n : ℝ) + 1) * Real.log ξ + t from rfl,
    ((h1.fun_sub h2).add_const t).deriv]

private lemma radPrepotential_spaceSecondDeriv {x : ℝ} (hx : 0 < x) (n : ℤ) (t : ℝ) :
    PDE.spaceSecondDeriv (fun ξ τ ↦ radPrepotential ξ (radParam n τ) τ) x t =
      1 + ((n : ℝ) + 1) / x ^ 2 := by
  have hev : (fun ξ ↦ PDE.spaceDeriv (fun z τ ↦ radPrepotential z (radParam n τ) τ) ξ t) =ᶠ[𝓝 x]
      fun ξ ↦ ξ - ((n : ℝ) + 1) / ξ :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun ξ hξ ↦
      radPrepotential_spaceDeriv (Set.mem_Ioi.mp hξ).ne' n t
  have hdiv : HasDerivAt (fun ξ ↦ ((n : ℝ) + 1) / ξ) (-((n : ℝ) + 1) / x ^ 2) x := by
    refine ((hasDerivAt_const x ((n : ℝ) + 1)).fun_div (hasDerivAt_id x) hx.ne').congr_deriv ?_
    simp only [id_eq]; ring
  have hd : HasDerivAt (fun ξ ↦ ξ - ((n : ℝ) + 1) / ξ) (1 + ((n : ℝ) + 1) / x ^ 2) x := by
    simpa [id_eq] using ((hasDerivAt_id x).fun_sub hdiv).congr_deriv (by simp; ring)
  rw [PDE.spaceSecondDeriv_apply, hev.deriv_eq, hd.deriv]

private lemma radPrepotential_timeDeriv (n : ℤ) (x t : ℝ) :
    PDE.timeDeriv (fun ξ τ ↦ radPrepotential ξ (radParam n τ) τ) x t = 1 := by
  have hd : HasDerivAt (fun τ ↦ (x ^ 2 / 2 - ((n : ℝ) + 1) * Real.log x) + τ) 1 t := by
    simpa using (hasDerivAt_const t (x ^ 2 / 2 - ((n : ℝ) + 1) * Real.log x)).fun_add
      (hasDerivAt_id t)
  rw [PDE.timeDeriv_apply, show (fun τ ↦ radPrepotential x (radParam n τ) τ) =
      fun τ ↦ (x ^ 2 / 2 - ((n : ℝ) + 1) * Real.log x) + τ from rfl, hd.deriv]

/-- The radial oscillator prepotential is shape invariant on `(Set.Ioi 0) ×ˢ Set.univ`. -/
theorem rad_isShapeInvariantOn (n : ℤ) :
    IsShapeInvariantOn radPrepotential radParam radShift n (Set.Ioi 0) Set.univ := by
  rw [isShapeInvariantOn_iff]
  intro x hx t _
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  rw [isShapeInvariantAt_iff, radPrepotential_spaceDeriv hx0.ne',
    radPrepotential_spaceSecondDeriv hx0, radPrepotential_spaceDeriv hx0.ne',
    radPrepotential_spaceSecondDeriv hx0, radShift_apply]
  push_cast; field_simp [hx0.ne']; ring

/-- The radial oscillator parameter sequence genuinely depends on `n`: `a₁(0) ≠ a_{-1}(0)`. -/
theorem radParam_one_ne_neg_one : radParam 1 0 ≠ radParam (-1) 0 := by
  simp only [radParam_apply]; norm_num

/-- `rad_P0` solves the Case B radial oscillator CDR equation (`n = 0`, `r₀ = -2`) on
`(Set.Ioi 0) ×ˢ Set.univ`. -/
theorem rad_P0_isCDRSolOn :
    IsCDRSolOn rad_P0
      (prepotentialConvection (fun ξ τ ↦ radPrepotential ξ (radParam 0 τ) τ))
      (fun _ _ ↦ -2) (Set.Ioi 0) Set.univ := by
  rw [isCDRSolOn_iff]
  intro x hx t _
  rw [isCDRSolAt_iff]
  have hdt : PDE.timeDeriv rad_P0 x t = 0 := by
    rw [PDE.timeDeriv_apply, show (fun τ ↦ rad_P0 x τ) = fun _ ↦ x * Real.exp (-x ^ 2) from rfl,
      deriv_const']
  have hexp_d : ∀ ξ : ℝ, HasDerivAt (fun z ↦ Real.exp (-z ^ 2))
      ((-2 * ξ) * Real.exp (-ξ ^ 2)) ξ := fun ξ ↦ by
    refine (((hasDerivAt_id ξ).pow 2).neg.exp).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.pow_apply, id_eq]; ring
  have hdx_rad : ∀ ξ : ℝ, HasDerivAt (fun z ↦ z * Real.exp (-z ^ 2))
      ((1 - 2 * ξ ^ 2) * Real.exp (-ξ ^ 2)) ξ := fun ξ ↦ by
    refine ((hasDerivAt_id ξ).fun_mul (hexp_d ξ)).congr_deriv ?_; simp only [id_eq]; ring
  have hxx : PDE.spaceSecondDeriv rad_P0 x t = (4 * x ^ 3 - 6 * x) * Real.exp (-x ^ 2) := by
    have h1 : (fun ξ ↦ PDE.spaceDeriv rad_P0 ξ t) =
        fun ξ ↦ (1 - 2 * ξ ^ 2) * Real.exp (-ξ ^ 2) := funext fun ξ ↦ by
      rw [PDE.spaceDeriv_apply, show (fun z ↦ rad_P0 z t) =
          fun z ↦ z * Real.exp (-z ^ 2) from rfl, (hdx_rad ξ).deriv]
    have hpref : HasDerivAt (fun ξ ↦ 1 - 2 * ξ ^ 2) (-4 * x) x := by
      refine ((hasDerivAt_const x (1 : ℝ)).fun_sub
        (((hasDerivAt_id x).pow 2).const_mul 2)).congr_deriv ?_; simp only [id_eq]; ring
    rw [PDE.spaceSecondDeriv_apply, h1]
    exact ((hpref.fun_mul (hexp_d x)).congr_deriv (by ring)).deriv
  have hconv : PDE.spaceDeriv
      (fun ξ τ ↦ prepotentialConvection (fun z s ↦ radPrepotential z (radParam 0 s) s) ξ τ *
        rad_P0 ξ τ) x t =
      (4 * x ^ 3 - 8 * x) * Real.exp (-x ^ 2) := by
    have hev : (fun ξ ↦
        prepotentialConvection (fun z s ↦ radPrepotential z (radParam 0 s) s) ξ t *
        rad_P0 ξ t) =ᶠ[𝓝 x] fun ξ ↦ (-2 * ξ ^ 2 + 2) * Real.exp (-ξ ^ 2) :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun ξ hξ ↦ by
        have hξ0 : 0 < ξ := Set.mem_Ioi.mp hξ
        dsimp only
        rw [prepotentialConvection_apply, radPrepotential_spaceDeriv hξ0.ne', rad_P0_apply]
        simp only [Int.cast_zero, zero_add]; field_simp [hξ0.ne']; ring
    have hpref : HasDerivAt (fun ξ ↦ -2 * ξ ^ 2 + 2) (-4 * x) x := by
      refine ((((hasDerivAt_id x).pow 2).const_mul (-2)).add_const 2).congr_deriv ?_
      simp only [id_eq]; ring
    rw [PDE.spaceDeriv_apply, hev.deriv_eq]
    exact ((hpref.fun_mul (hexp_d x)).congr_deriv (by ring)).deriv
  rw [hdt, hconv, hxx, rad_P0_apply]; ring

/-- Explicit formula for the first Case B radial oscillator hierarchy partner (`k = 1`). -/
theorem rad_hierarchy_one_eq {x t : ℝ} (hx : x ∈ Set.Ioi 0) :
    caseBHierarchySol radPrepotential radParam radShift 0 0 rad_P0 1 x t =
      -x * Real.exp (-x ^ 2 - 4 * t) := by
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  have hW0 := caseBHierarchyPrepotential_zero radPrepotential radParam radShift 0 0
  have hW1 : caseBHierarchyPrepotential radPrepotential radParam radShift 0 0 1 x t =
      x ^ 2 / 2 - 2 * Real.log x + 5 * t := by
    rw [caseBHierarchyPrepotential_apply, radPrepotential_apply, radParam_apply,
      show Finset.Ico (0 : ℤ) (0 + ((1 : ℕ) : ℤ)) = {0} from by decide]
    simp_rw [Finset.sum_singleton, radShift_apply]
    rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num; ring
  have hprod_ev : (fun ξ ↦
      Real.exp (caseBHierarchyPrepotential radPrepotential radParam radShift 0 0 0 ξ t) *
        rad_P0 ξ t) =ᶠ[𝓝 x] fun ξ ↦ Real.exp (-ξ ^ 2 / 2 + t) :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun ξ hξ ↦ by
      have hξ0 : 0 < ξ := Set.mem_Ioi.mp hξ
      dsimp only; rw [hW0]
      simp only [radPrepotential_apply, radParam_apply, rad_P0_apply, Int.cast_zero, zero_add,
        one_mul]
      rw [show ξ ^ 2 / 2 - Real.log ξ + t = (ξ ^ 2 / 2 + t) + -Real.log ξ by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log hξ0]
      calc
        Real.exp (ξ ^ 2 / 2 + t) * ξ⁻¹ * (ξ * Real.exp (-ξ ^ 2))
            = Real.exp (ξ ^ 2 / 2 + t) * Real.exp (-ξ ^ 2) * (ξ⁻¹ * ξ) := by ring
        _ = Real.exp (-ξ ^ 2 / 2 + t) := by
            rw [inv_mul_cancel₀ hξ0.ne', mul_one, ← Real.exp_add]
            congr 1; ring
  have hdx : PDE.spaceDeriv
      (fun ξ τ ↦ Real.exp (caseBHierarchyPrepotential radPrepotential radParam radShift 0 0 0 ξ τ) *
        rad_P0 ξ τ) x t = -x * Real.exp (-x ^ 2 / 2 + t) := by
    have h1 : HasDerivAt (fun ξ ↦ -ξ ^ 2 / 2 + t) (-x) x := by
      refine ((((hasDerivAt_id x).pow 2).neg.div_const 2).add_const t).congr_deriv ?_
      simp only [id_eq]; ring
    rw [PDE.spaceDeriv_apply, hprod_ev.deriv_eq, h1.exp.deriv]; ring
  have hW0_dx : PDE.spaceDeriv
      (caseBHierarchyPrepotential radPrepotential radParam radShift 0 0 0) x t = x - 1 / x := by
    rw [hW0]; simpa using radPrepotential_spaceDeriv hx0.ne' 0 t
  have hexp_W1 : Real.exp
      (-caseBHierarchyPrepotential radPrepotential radParam radShift 0 0 1 x t) =
      x ^ 2 * Real.exp (-x ^ 2 / 2 - 5 * t) := by
    rw [hW1, show -(x ^ 2 / 2 - 2 * Real.log x + 5 * t) =
        (Real.log x + Real.log x) + (-x ^ 2 / 2 - 5 * t) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hx0]; ring
  have hpt := hprod_ev.self_of_nhds; dsimp only at hpt
  rw [caseBHierarchySol_succ, caseBHierarchySol_zero, caseBDarbouxPartner_apply, hdx, hW0_dx,
    hpt, hexp_W1]
  have he : Real.exp (-x ^ 2 / 2 - 5 * t) * Real.exp (-x ^ 2 / 2 + t) =
      Real.exp (-x ^ 2 - 4 * t) := by rw [← Real.exp_add]; congr 1; ring
  calc
    x ^ 2 * Real.exp (-x ^ 2 / 2 - 5 * t) *
        (-x * Real.exp (-x ^ 2 / 2 + t) + (x - 1 / x) * Real.exp (-x ^ 2 / 2 + t))
        = -(x ^ 2 * (1 / x)) * (Real.exp (-x ^ 2 / 2 - 5 * t) * Real.exp (-x ^ 2 / 2 + t)) := by
          ring
    _ = -x * Real.exp (-x ^ 2 - 4 * t) := by rw [he]; field_simp [hx0.ne']

/-- The first Case B radial oscillator hierarchy partner is strictly nonvanishing on
`(Set.Ioi 0) ×ˢ Set.univ`. -/
theorem rad_hierarchy_one_ne_zero :
    ∀ x ∈ Set.Ioi 0, ∀ t ∈ Set.univ,
      caseBHierarchySol radPrepotential radParam radShift 0 0 rad_P0 1 x t ≠ 0 := by
  intro x hx t _; rw [rad_hierarchy_one_eq hx]
  exact mul_ne_zero (neg_ne_zero.mpr (Set.mem_Ioi.mp hx).ne') (Real.exp_ne_zero _)

/-- The first Case B radial oscillator hierarchy partner solves the partner Case B CDR equation
with reaction `r₁ = -10` on `(Set.Ioi 0) ×ˢ Set.univ` (via `caseBHierarchySol_isCDRSolOn`). -/
theorem rad_hierarchy_one_isCDRSolOn :
    IsCDRSolOn (caseBHierarchySol radPrepotential radParam radShift 0 0 rad_P0 1)
      (prepotentialConvection
        (caseBHierarchyPrepotential radPrepotential radParam radShift 0 0 1))
      (fun _ _ ↦ -10) (Set.Ioi 0) Set.univ := by
  have hP0_cd : ContDiffOn ℝ (3 + 1 : ℕ) (Function.uncurry rad_P0) (Set.Ioi 0 ×ˢ Set.univ) :=
    (contDiff_fst.mul ((contDiff_fst.pow 2).neg.exp)).contDiffOn
  have hW_reg : ∀ j : ℕ, j ≤ 1 → ContDiffOn ℝ (3 + 1 : ℕ)
      (fun p : ℝ × ℝ ↦ radPrepotential p.1 (radParam ((0 : ℤ) + j) p.2) p.2)
      (Set.Ioi 0 ×ˢ Set.univ) := fun j _ ↦ by
    have hlog : ContDiffOn ℝ (3 + 1 : ℕ) (fun p : ℝ × ℝ ↦ Real.log p.1)
        (Set.Ioi 0 ×ˢ Set.univ) :=
      contDiff_fst.contDiffOn.log fun (p : ℝ × ℝ) hp ↦ (Set.mem_Ioi.mp hp.1).ne'
    exact (((contDiff_fst.pow 2).div_const 2).contDiffOn.sub
      (contDiffOn_const.mul hlog)).add contDiff_snd.contDiffOn
  have hR_reg : ∀ s ∈ Finset.Ico (0 : ℤ) ((0 : ℤ) + (1 : ℕ)), ContDiffOn ℝ (2 + 1 : ℕ)
      (fun τ ↦ radShift (radParam s τ)) Set.univ := fun _ _ ↦ contDiffOn_const
  have hW_dt : ∀ j < 1, ∀ x ∈ Set.Ioi (0 : ℝ), ∀ t ∈ (Set.univ : Set ℝ),
      PDE.timeDeriv (fun ξ τ ↦ radPrepotential ξ (radParam ((0 : ℤ) + (j + 1 : ℕ)) τ) τ) x t =
        PDE.timeDeriv (fun ξ τ ↦ radPrepotential ξ (radParam ((0 : ℤ) + (j : ℤ)) τ) τ) x t := by
    intro j _ x _ t _; rw [radPrepotential_timeDeriv, radPrepotential_timeDeriv]
  have hsol₀ : IsCDRSolOn rad_P0
      (prepotentialConvection (fun ξ τ ↦ radPrepotential ξ (radParam 0 τ) τ))
      (fun ξ τ ↦ -2 * PDE.timeDeriv (fun z s ↦ radPrepotential z (radParam 0 s) s) ξ τ)
      (Set.Ioi 0) Set.univ :=
    isCDRSolOn_congr_coeffs isOpen_Ioi isOpen_univ (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (fun x _ t _ ↦ by rw [radPrepotential_timeDeriv]; ring) rad_P0_isCDRSolOn
  have hhier := caseBHierarchySol_isCDRSolOn (n := 0) (k := 1) isOpen_Ioi isOpen_univ
    ordConnected_univ (Set.mem_univ 0) hP0_cd hW_reg hR_reg (fun _ _ ↦ rad_isShapeInvariantOn _)
    hW_dt hsol₀
  refine isCDRSolOn_congr_coeffs isOpen_Ioi isOpen_univ (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) ?_ hhier
  intro x _ t _
  have hfun : (fun τ ↦ caseBHierarchyPrepotential radPrepotential radParam radShift 0 0 1 x τ) =
      fun τ ↦ (x ^ 2 / 2 - 2 * Real.log x) + 5 * τ := funext fun τ ↦ by
    rw [caseBHierarchyPrepotential_apply, radPrepotential_apply, radParam_apply,
      show Finset.Ico (0 : ℤ) (0 + ((1 : ℕ) : ℤ)) = {0} from by decide]
    simp_rw [Finset.sum_singleton, radShift_apply]
    rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num; ring
  have hd : HasDerivAt (fun τ ↦ (x ^ 2 / 2 - 2 * Real.log x) + 5 * τ) 5 t := by
    simpa using (hasDerivAt_const t (x ^ 2 / 2 - 2 * Real.log x)).fun_add
      ((hasDerivAt_id t).const_mul 5)
  rw [PDE.timeDeriv_apply, hfun, hd.deriv]; ring

end CaseBRadialOscillator

/-! ### Section 3 Similarity SUSY Witness -/

section SimilarityWitness

/-- Similarity SUSY partner witness (`α = 2`, `μ = 0`, `E = -1`, `V = 0`, `y₀ = Real.cosh`,
`y = Real.exp`): the reflectionless Pöschl–Teller potential `Ṽ(z) = -2 / (cosh z)^2 ≠ 0` and
Darboux partner profile `P̃(x, t) = 1 / cosh (x t^(-2))` solve the partner general CDR equation on
`Set.univ ×ˢ Set.Ioi 0`. -/
theorem similarity_poschlTeller_partner_sol :
    (∀ z : ℝ, ODE.darbouxPotential 0 Real.cosh z = -2 / (Real.cosh z) ^ 2 ∧
      ODE.darbouxPotential 0 Real.cosh z ≠ 0) ∧
      IsGeneralCDRSolOn
        (fun x t ↦ 1 / Real.cosh (similarityVar 2 x t))
        (similarityProfile 2 (2 - 1) (fun ζ ↦ 2 * ζ))
        (fun _ ϑ ↦ ϑ ^ (2 * 2 - 1 : ℝ))
        (fun _ ξ ϑ ↦ -ϑ ^ ((0 : ℝ) - 1) *
          ((-2 / (Real.cosh (similarityVar 2 ξ ϑ)) ^ 2 - (-1) - 0 - 2) *
            (1 / Real.cosh (similarityVar 2 ξ ϑ))))
        Set.univ (Set.Ioi 0) := by
  have hwit : ∀ z : ℝ, ODE.darbouxPotential 0 Real.cosh z = -2 / (Real.cosh z) ^ 2 ∧
      ODE.darbouxPotential 0 Real.cosh z ≠ 0 := fun z ↦
    ⟨(ODE.freeParticle_cosh_poschlTeller_witness z).2.1,
      (ODE.freeParticle_cosh_poschlTeller_witness z).2.2⟩
  refine ⟨hwit, ?_⟩
  have htr : ∀ z : ℝ, ODE.darbouxTransform Real.cosh Real.exp z = 1 / Real.cosh z := fun z ↦ by
    rw [ODE.darbouxTransform_eq_sub (Real.cosh_pos z).ne', Real.deriv_exp,
      show deriv Real.cosh z = Real.sinh z from (Real.hasDerivAt_cosh z).deriv]
    field_simp [(Real.cosh_pos z).ne']
    rw [Real.cosh_sub_sinh, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have heig0 : ∀ z : ℝ, ODE.schrodingerOp 0 Real.cosh z = (-1 : ℝ) * Real.cosh z := fun z ↦
    (ODE.freeParticle_cosh_poschlTeller_witness z).1
  have heig1 : ∀ z : ℝ, ODE.schrodingerOp 0 Real.exp z = (-1 : ℝ) * Real.exp z := fun z ↦ by
    rw [ODE.schrodingerOp_apply, Real.deriv_exp, Real.deriv_exp]; simp
  rw [isGeneralCDRSolOn_iff]
  intro x _ t ht
  have hpartner := similarityDarbouxPartner_isGeneralCDRSolAt (α := 2) (μ := 0) (E := -1)
    (x := x) (t := t) (V := 0) (y₀ := Real.cosh) (y := Real.exp) (Set.mem_Ioi.mp ht)
    Real.contDiff_cosh.contDiffAt Real.contDiff_exp.contDiffAt
    (Real.cosh_pos _).ne' (Eventually.of_forall heig0) (Eventually.of_forall heig1)
  have hP_eq : similarityProfile 2 0 (ODE.darbouxTransform Real.cosh Real.exp) =
      fun ξ ϑ ↦ 1 / Real.cosh (similarityVar 2 ξ ϑ) := by
    ext ξ ϑ; rw [similarityProfile_apply, Real.rpow_zero, one_mul, htr]
  have hR_eq : (fun (_ : ℝ → ℝ → ℝ) ξ ϑ ↦ -ϑ ^ ((0 : ℝ) - 1) *
        ((ODE.darbouxPotential 0 Real.cosh (similarityVar 2 ξ ϑ) - (-1) - 0 - 2) *
          ODE.darbouxTransform Real.cosh Real.exp (similarityVar 2 ξ ϑ))) =
      fun _ ξ ϑ ↦ -ϑ ^ ((0 : ℝ) - 1) *
        ((-2 / (Real.cosh (similarityVar 2 ξ ϑ)) ^ 2 - (-1) - 0 - 2) *
          (1 / Real.cosh (similarityVar 2 ξ ϑ))) := by
    ext _ ξ ϑ; rw [(hwit _).1, htr]
  rwa [hP_eq, hR_eq] at hpartner

end SimilarityWitness

/-! ### Formal Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Counterexample showing that `radPrepotential`, `radParam`, and `radShift` satisfy
`IsShapeInvariantAt` at `n = 1, x = 1, t = 1`, whereas substituting `a_{n-1}` in the Case B
shape-invariance Riccati identity fails (`5 ≠ 3`). -/
theorem erratum_caseB_shapeInvariance_counterexample :
    IsShapeInvariantAt radPrepotential radParam radShift 1 1 1 ∧
      (PDE.spaceDeriv (fun ξ τ ↦ radPrepotential ξ (radParam 1 τ) τ) 1 1) ^ 2 +
          PDE.spaceSecondDeriv (fun ξ τ ↦ radPrepotential ξ (radParam 1 τ) τ) 1 1 +
          PDE.timeDeriv (fun ξ τ ↦ radPrepotential ξ (radParam 1 τ) τ) 1 1 ≠
        (PDE.spaceDeriv (fun ξ τ ↦ radPrepotential ξ (radParam (1 - 1) τ) τ) 1 1) ^ 2 -
          PDE.spaceSecondDeriv (fun ξ τ ↦ radPrepotential ξ (radParam (1 - 1) τ) τ) 1 1 +
          PDE.timeDeriv (fun ξ τ ↦ radPrepotential ξ (radParam 1 τ) τ) 1 1 +
          radShift (radParam 1 1) := by
  refine ⟨(isShapeInvariantOn_iff.mp (rad_isShapeInvariantOn 1)) 1 (by norm_num) 1
    (Set.mem_univ 1), ?_⟩
  rw [radPrepotential_spaceDeriv one_ne_zero, radPrepotential_spaceSecondDeriv one_pos,
    radPrepotential_timeDeriv, radPrepotential_spaceDeriv one_ne_zero,
    radPrepotential_spaceSecondDeriv one_pos, radShift_apply]
  norm_num

/-- Counterexample at `a = 1, C = 0, x = 1, t = 2`: `ω₁_lit(x, t) = x + x^2 - log t / 2` and
`S₁_lit(x, t) = log t / 2 - t^2` violate `W₁ - S₁ = ω₁`, violate
`-∂_t S₁ = -1 / (2 (t + C)) + a^2`, and violate `cdrPotential ω₁ 0 = 1 / (2 (t + C))`. -/
theorem erratum_caseC_example_params_counterexample :
    let ω₁_lit : ℝ → ℝ → ℝ := fun x t ↦ 1 * x + 1 * x ^ 2 - Real.log (t + 0) / 2
    let W₁ : ℝ → ℝ → ℝ := caseC_ex_W1 1
    let S₁_lit : ℝ → ℝ → ℝ := fun _ t ↦ Real.log (t + 0) / 2 - 1 * t ^ 2
    W₁ 1 2 - S₁_lit 1 2 ≠ ω₁_lit 1 2 ∧
      -PDE.timeDeriv S₁_lit 1 2 ≠ -1 / (2 * (2 + 0)) + (1 : ℝ) ^ 2 ∧
      cdrPotential ω₁_lit 0 1 2 ≠ 1 / (2 * (2 + 0)) := by
  intro ω₁_lit W₁ S₁_lit
  have hl : HasDerivAt (fun τ ↦ Real.log (τ + 0) / 2) (1 / 4) 2 := by
    refine ((((hasDerivAt_id (2 : ℝ)).add_const 0).log (by norm_num)).div_const 2).congr_deriv ?_
    simp only [id_eq]; norm_num
  have h1 : W₁ 1 2 - S₁_lit 1 2 ≠ ω₁_lit 1 2 := by
    dsimp only [W₁, S₁_lit, ω₁_lit]; rw [caseC_ex_W1_apply]; intro h; linarith
  have h2 : -PDE.timeDeriv S₁_lit 1 2 ≠ -1 / (2 * (2 + 0)) + (1 : ℝ) ^ 2 := by
    have hp : HasDerivAt (fun τ : ℝ ↦ 1 * τ ^ 2) 4 2 := by
      refine (((hasDerivAt_id (2 : ℝ)).pow 2).const_mul 1).congr_deriv ?_
      simp only [id_eq]; norm_num
    rw [PDE.timeDeriv_apply, show (fun τ ↦ S₁_lit 1 τ) =
        fun τ ↦ Real.log (τ + 0) / 2 - 1 * τ ^ 2 from rfl, (hl.fun_sub hp).deriv]
    norm_num
  have h3 : cdrPotential ω₁_lit 0 1 2 ≠ 1 / (2 * (2 + 0)) := by
    have hdx : ∀ ξ : ℝ, PDE.spaceDeriv ω₁_lit ξ 2 = 1 + 2 * ξ := fun ξ ↦ by
      have h1' : HasDerivAt (fun z ↦ 1 * z + 1 * z ^ 2) (1 + 2 * ξ) ξ := by
        refine (((hasDerivAt_id ξ).const_mul 1).fun_add
          (((hasDerivAt_id ξ).pow 2).const_mul 1)).congr_deriv ?_
        simp only [id_eq]; ring
      rw [PDE.spaceDeriv_apply, show (fun z ↦ ω₁_lit z 2) =
          fun z ↦ (1 * z + 1 * z ^ 2) - Real.log (2 + 0) / 2 from rfl, (h1'.sub_const _).deriv]
    have hxx : PDE.spaceSecondDeriv ω₁_lit 1 2 = 2 := by
      have hd : HasDerivAt (fun ξ : ℝ ↦ 1 + 2 * ξ) 2 1 := by
        simpa [id_eq] using ((hasDerivAt_id (1 : ℝ)).const_mul 2).const_add 1
      rw [PDE.spaceSecondDeriv_apply, show (fun ξ ↦ PDE.spaceDeriv ω₁_lit ξ 2) =
          fun ξ ↦ 1 + 2 * ξ from funext hdx, hd.deriv]
    have hdt : PDE.timeDeriv ω₁_lit 1 2 = -(1 / 4) := by
      rw [PDE.timeDeriv_apply, show (fun τ ↦ ω₁_lit 1 τ) =
          fun τ ↦ (1 * 1 + 1 * (1 : ℝ) ^ 2) - Real.log (τ + 0) / 2 from rfl,
        (hl.const_sub _).deriv]
    rw [cdrPotential_apply, hdx, hxx, hdt]; simp only [Pi.zero_apply]; norm_num
  exact ⟨h1, h2, h3⟩

/-- Sign witness at `a = 0, C = 1, x = 1, t = 1`: evaluating `caseCDarbouxPartner` directly
yields `-caseC_ex_P1 0 1 1 1 ≠ caseC_ex_P1 0 1 1 1`. -/
theorem erratum_caseC_partner_sign_counterexample :
    caseCDarbouxPartner 0 (caseC_ex_W1 0) (caseC_ex_omega1 0 1) (caseC_ex_P0 1) 1 1 ≠
      caseC_ex_P1 0 1 1 1 := by
  have ht : (1 : ℝ) ∈ Set.Ioi (max 0 (-1 : ℝ)) := by norm_num
  rw [caseC_ex_partner_eq_neg ht]
  have hpos : 0 < caseC_ex_P1 0 1 1 1 := by
    rw [caseC_ex_P1_apply]
    positivity [Real.pi_pos]
  linarith

/-- Counterexample for `α = 2, μ = 0, σ ≡ 1, τ(z) = 2 z, Φ ≡ -2, y ≡ 1`:
`IsSimilarityODESolAt` holds (`-y'' + (Φ + μ + α) y = 0`), whereas `-y'' + (Φ + μ + σ) y`
evaluates to `-1 ≠ 0`. -/
theorem erratum_similarity_ode_sigma_counterexample :
    let σ : ℝ → ℝ := fun _ ↦ 1
    let τ : ℝ → ℝ := fun ζ ↦ 2 * ζ
    let Φ : ℝ → ℝ := fun _ ↦ -2
    let y : ℝ → ℝ := fun _ ↦ 1
    IsSimilarityODESolAt 2 0 y τ σ (fun ζ ↦ -Φ ζ * y ζ) 0 ∧
      -iteratedDeriv 2 y 0 + (Φ 0 + 0 + σ 0) * y 0 ≠ 0 := by
  intro σ τ Φ y
  have h2 : iteratedDeriv 2 y 0 = 0 := by simp [y, iteratedDeriv_succ, iteratedDeriv_zero]
  refine ⟨?_, ?_⟩
  · rw [isSimilarityODESolAt_schrodinger_iff, h2]; dsimp only [Φ, y]; norm_num
  · rw [h2]; dsimp only [Φ, σ, y]; norm_num

end ErrataCounterexamples

end Papers.arxiv_2209_01647
