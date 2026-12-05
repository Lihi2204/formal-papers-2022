module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Derr, Chris H. Rycroft, "A
   projection method for porous media flow", arXiv:2206.14379 (v1),
   https://arxiv.org/abs/2206.14379. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14379.ConstitutiveStress
public import Papers.arxiv_2206_14379.ContinuumMixture
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications: Method of Manufactured Solutions and Phase Separating Gels

Formalization of Section 4 (*Applications*, Eqs. 46–52) of Nicholas J. Derr and Chris H. Rycroft,
*"A projection method for porous media flow"*, `arXiv:2206.14379v1`, proven under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Method of manufactured solutions (Section 4.1, Eqs. 46–50)**:
  - Phase variables `mmsPhaseX`, `mmsPhaseY`, `mmsPhaseT` (Eq. 47) and periodicity lemmas.
  - Manufactured fields `mmsPhi`, `mmsPressure` (Eq. 46), `mmsSolidVel` (Eq. 48), `mmsFluidVel`
    (Eq. 49).
  - Strict physical volume-fraction bounds `mmsPhi_mem_Ioo` (`0 < φ < 1` for `|A| < 1/2`),
    spatial/temporal periodicity `mmsPhi_periodic` and `mmsPressure_periodic`, exact phase-flux
    identities `mmsPhi_mul_mmsSolidVel` and `one_sub_mmsPhi_mul_mmsFluidVel`, exact biphasic
    incompressibility `mms_incompressible`, and exact solid volume-fraction conservation PDE
    `mms_solid_mass_conservation`.
  - Carman–Kozeny drag `carmanKozenyDrag`, 2D continuum differential operators `grad2D`,
    `partialT2D`, `velGrad2D`, `tensorDiv2D`, viscous stress `mmsViscousStress`, manufactured
    body forces `mmsSolidBodyForce`, `mmsFluidBodyForce` (Eq. 50), exact momentum balance
    identities `mms_solid_momentum_balance`, `mms_fluid_momentum_balance`,
    `mms_total_momentum_balance`, and concrete verification at the benchmark parameter set
    `{A, P, τ, Lx, Ly, ρ, ηb, ηs, Γ₀} = {0.1, 0.1, 1, 10, 10, 0.01, 1, 0.1, 1}`.
- **Phase separating neo-Hookean gels (Section 4.2, Eqs. 51–52)**:
  - Flory–Huggins mixing free energy density `floryHugginsFreeEnergy` (Eq. 51), exchange symmetry
    `floryHugginsFreeEnergy_one_sub`, chemical potential `floryHugginsChemPot` via `HasDerivAt`
    (`hasDerivAt_floryHugginsFreeEnergy`), second derivative `floryHugginsSecondDeriv` via
    `HasDerivAt` (`hasDerivAt_floryHugginsChemPot`), and the convexity vs. spinodal instability
    classification (`floryHugginsSecondDeriv_nonneg_of_le_two`,
    `floryHugginsSecondDeriv_pos_of_lt_two`, `floryHugginsSecondDeriv_half_neg_of_two_lt`).
  - Gradient free energy density `gradientFreeEnergy` (line 563), Cahn–Hilliard chemical potential
    `cahnHilliardChemPot`, osmotic/capillary solid body force `gelThermodynamicBodyForce` (Eq. 52),
    potential-gradient identity `gelThermodynamicBodyForce_eq_neg_phi_smul_grad_chemPot`, and
    concrete verification at `{ρ, kBT/ν, ηb, ηs, Γ₀, χ, k} = {0.01, 1, 1, 0.1, 1, 2.4, 0.0625}`.
-/

@[expose] public section

namespace Papers.arxiv_2206_14379

/-! ### Private Algebraic and Calculus Helpers -/

private lemma abs_cos_mul_cos_mul_sin_le_one (a b c : ℝ) :
    |Real.cos a * Real.cos b * Real.sin c| ≤ 1 := by
  calc |Real.cos a * Real.cos b * Real.sin c|
      = |Real.cos a| * |Real.cos b| * |Real.sin c| := by simp [abs_mul]
    _ ≤ 1 * 1 * 1 := by
        have h12 : |Real.cos a| * |Real.cos b| ≤ 1 * 1 :=
          mul_le_mul (Real.abs_cos_le_one a) (Real.abs_cos_le_one b) (abs_nonneg _) zero_le_one
        exact mul_le_mul h12 (Real.abs_sin_le_one c) (abs_nonneg _) (by positivity)
    _ = 1 := by ring

private lemma abs_mul_trig_lt_half {A a b c : ℝ} (hA : |A| < 1 / 2) :
    |A * Real.cos a * Real.cos b * Real.sin c| < 1 / 2 := by
  have heq : A * Real.cos a * Real.cos b * Real.sin c =
      A * (Real.cos a * Real.cos b * Real.sin c) := by ring
  rw [heq, abs_mul]
  calc |A| * |Real.cos a * Real.cos b * Real.sin c|
      ≤ |A| * 1 := mul_le_mul_of_nonneg_left (abs_cos_mul_cos_mul_sin_le_one a b c) (abs_nonneg A)
    _ = |A| := mul_one |A|
    _ < 1 / 2 := hA

private lemma hasDerivAt_linear_div (c L x : ℝ) :
    HasDerivAt (fun u : ℝ => c * u / L) (c / L) x := by
  have h1 : HasDerivAt (fun u : ℝ => c * u) c x := by simpa using (hasDerivAt_id x).const_mul c
  simpa [div_eq_mul_inv] using h1.div_const L

/-! ### Section 4.1: Method of Manufactured Solutions (Eqs. 46–50) -/

section ManufacturedSolutions

/-- Spatial `x`-phase variable `φ_x(x) = 2 * π * x / L_x` (Eq. 47). -/
noncomputable def mmsPhaseX (Lx x : ℝ) : ℝ := 2 * Real.pi * x / Lx

theorem mmsPhaseX_def (Lx x : ℝ) : mmsPhaseX Lx x = 2 * Real.pi * x / Lx := rfl

/-- Spatial `y`-phase variable `φ_y(y) = 2 * π * y / L_y` (Eq. 47). -/
noncomputable def mmsPhaseY (Ly y : ℝ) : ℝ := 2 * Real.pi * y / Ly

theorem mmsPhaseY_def (Ly y : ℝ) : mmsPhaseY Ly y = 2 * Real.pi * y / Ly := rfl

/-- Temporal phase variable `φ_t(t) = 2 * π * t / τ` (Eq. 47). -/
noncomputable def mmsPhaseT (τ t : ℝ) : ℝ := 2 * Real.pi * t / τ

theorem mmsPhaseT_def (τ t : ℝ) : mmsPhaseT τ t = 2 * Real.pi * t / τ := rfl

/-- Advancing `x` by one spatial period `L_x` shifts `φ_x` by `2 * π`. -/
theorem mmsPhaseX_add_period {Lx : ℝ} (hLx : Lx ≠ 0) (x : ℝ) :
    mmsPhaseX Lx (x + Lx) = mmsPhaseX Lx x + 2 * Real.pi := by
  rw [mmsPhaseX_def, mmsPhaseX_def]; field_simp [hLx]

/-- Advancing `y` by one spatial period `L_y` shifts `φ_y` by `2 * π`. -/
theorem mmsPhaseY_add_period {Ly : ℝ} (hLy : Ly ≠ 0) (y : ℝ) :
    mmsPhaseY Ly (y + Ly) = mmsPhaseY Ly y + 2 * Real.pi := by
  rw [mmsPhaseY_def, mmsPhaseY_def]; field_simp [hLy]

/-- Advancing `t` by one temporal period `τ` shifts `φ_t` by `2 * π`. -/
theorem mmsPhaseT_add_period {τ : ℝ} (hτ : τ ≠ 0) (t : ℝ) :
    mmsPhaseT τ (t + τ) = mmsPhaseT τ t + 2 * Real.pi := by
  rw [mmsPhaseT_def, mmsPhaseT_def]; field_simp [hτ]

/-- Manufactured solid volume fraction field
`φ(x,y,t) = 1/2 + A cos φ_x cos φ_y sin φ_t` (Eq. 46a). -/
noncomputable def mmsPhi (A Lx Ly τ x y t : ℝ) : ℝ :=
  1 / 2 + A * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) * Real.sin (mmsPhaseT τ t)

theorem mmsPhi_def (A Lx Ly τ x y t : ℝ) :
    mmsPhi A Lx Ly τ x y t =
      1 / 2 + A * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
        Real.sin (mmsPhaseT τ t) := rfl

/-- Manufactured porefluid pressure field
`p(x,y,t) = P cos φ_x cos φ_y sin φ_t` (Eq. 46b). -/
noncomputable def mmsPressure (P Lx Ly τ x y t : ℝ) : ℝ :=
  P * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) * Real.sin (mmsPhaseT τ t)

theorem mmsPressure_def (P Lx Ly τ x y t : ℝ) :
    mmsPressure P Lx Ly τ x y t =
      P * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
        Real.sin (mmsPhaseT τ t) := rfl

/-- Manufactured solid velocity field `v_s(x,y,t)` (Eq. 48). -/
noncomputable def mmsSolidVel (A Lx Ly τ x y t : ℝ) : ℝ × ℝ :=
  ((-A * Lx * Real.sin (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) * Real.cos (mmsPhaseT τ t)) /
      (τ + 2 * τ * A * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
        Real.sin (mmsPhaseT τ t)),
   (-A * Ly * Real.cos (mmsPhaseX Lx x) * Real.sin (mmsPhaseY Ly y) * Real.cos (mmsPhaseT τ t)) /
      (τ + 2 * τ * A * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
        Real.sin (mmsPhaseT τ t)))

theorem mmsSolidVel_def (A Lx Ly τ x y t : ℝ) :
    mmsSolidVel A Lx Ly τ x y t =
      ((-A * Lx * Real.sin (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
          Real.cos (mmsPhaseT τ t)) /
        (τ + 2 * τ * A * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
          Real.sin (mmsPhaseT τ t)),
       (-A * Ly * Real.cos (mmsPhaseX Lx x) * Real.sin (mmsPhaseY Ly y) *
          Real.cos (mmsPhaseT τ t)) /
        (τ + 2 * τ * A * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
          Real.sin (mmsPhaseT τ t))) := rfl

/-- Manufactured fluid velocity field `v_f(x,y,t)` (Eq. 49). -/
noncomputable def mmsFluidVel (A Lx Ly τ x y t : ℝ) : ℝ × ℝ :=
  ((A * Lx * Real.sin (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) * Real.cos (mmsPhaseT τ t)) /
      (τ - 2 * τ * A * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
        Real.sin (mmsPhaseT τ t)),
   (A * Ly * Real.cos (mmsPhaseX Lx x) * Real.sin (mmsPhaseY Ly y) * Real.cos (mmsPhaseT τ t)) /
      (τ - 2 * τ * A * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
        Real.sin (mmsPhaseT τ t)))

theorem mmsFluidVel_def (A Lx Ly τ x y t : ℝ) :
    mmsFluidVel A Lx Ly τ x y t =
      ((A * Lx * Real.sin (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
          Real.cos (mmsPhaseT τ t)) /
        (τ - 2 * τ * A * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
          Real.sin (mmsPhaseT τ t)),
       (A * Ly * Real.cos (mmsPhaseX Lx x) * Real.sin (mmsPhaseY Ly y) *
          Real.cos (mmsPhaseT τ t)) /
        (τ - 2 * τ * A * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
          Real.sin (mmsPhaseT τ t))) := rfl

/-- For `|A| < 1/2`, the manufactured solid volume fraction satisfies `0 < φ(x,y,t) < 1`
everywhere in space and time. -/
theorem mmsPhi_mem_Ioo {A : ℝ} (hA : |A| < 1 / 2) (Lx Ly τ x y t : ℝ) :
    mmsPhi A Lx Ly τ x y t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hb := abs_lt.mp (abs_mul_trig_lt_half (a := mmsPhaseX Lx x)
    (b := mmsPhaseY Ly y) (c := mmsPhaseT τ t) hA)
  rw [Set.mem_Ioo, mmsPhi_def]; constructor <;> linarith

/-- Denominator identity `τ + 2 * τ * A * cos φ_x * cos φ_y * sin φ_t = 2 * τ * φ`. -/
theorem mmsSolidVel_denom_eq (A Lx Ly τ x y t : ℝ) :
    τ + 2 * τ * A * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
      Real.sin (mmsPhaseT τ t) = 2 * τ * mmsPhi A Lx Ly τ x y t := by
  rw [mmsPhi_def]; ring

/-- Denominator identity `τ - 2 * τ * A * cos φ_x * cos φ_y * sin φ_t = 2 * τ * (1 - φ)`. -/
theorem mmsFluidVel_denom_eq (A Lx Ly τ x y t : ℝ) :
    τ - 2 * τ * A * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
      Real.sin (mmsPhaseT τ t) = 2 * τ * (1 - mmsPhi A Lx Ly τ x y t) := by
  rw [mmsPhi_def]; ring

/-- Nonvanishing of the solid velocity denominator for `|A| < 1/2` and `τ ≠ 0`. -/
theorem mmsSolidVel_denom_ne_zero {A τ : ℝ} (hA : |A| < 1 / 2) (hτ : τ ≠ 0)
    (Lx Ly x y t : ℝ) :
    τ + 2 * τ * A * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
      Real.sin (mmsPhaseT τ t) ≠ 0 := by
  rw [mmsSolidVel_denom_eq]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hτ) (mmsPhi_mem_Ioo hA Lx Ly τ x y t).1.ne'

/-- Nonvanishing of the fluid velocity denominator for `|A| < 1/2` and `τ ≠ 0`. -/
theorem mmsFluidVel_denom_ne_zero {A τ : ℝ} (hA : |A| < 1 / 2) (hτ : τ ≠ 0)
    (Lx Ly x y t : ℝ) :
    τ - 2 * τ * A * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
      Real.sin (mmsPhaseT τ t) ≠ 0 := by
  rw [mmsFluidVel_denom_eq]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hτ)
    (sub_pos.mpr (mmsPhi_mem_Ioo hA Lx Ly τ x y t).2).ne'

/-- Spatial and temporal periodicity of `mmsPhi`:
`φ(x + L_x, y + L_y, t + τ) = φ(x, y, t)`. -/
theorem mmsPhi_periodic {Lx Ly τ : ℝ} (hLx : Lx ≠ 0) (hLy : Ly ≠ 0) (hτ : τ ≠ 0)
    (A x y t : ℝ) :
    mmsPhi A Lx Ly τ (x + Lx) (y + Ly) (t + τ) = mmsPhi A Lx Ly τ x y t := by
  simp only [mmsPhi_def, mmsPhaseX_add_period hLx, mmsPhaseY_add_period hLy,
    mmsPhaseT_add_period hτ, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Spatial and temporal periodicity of `mmsPressure`:
`p(x + L_x, y + L_y, t + τ) = p(x, y, t)`. -/
theorem mmsPressure_periodic {Lx Ly τ : ℝ} (hLx : Lx ≠ 0) (hLy : Ly ≠ 0) (hτ : τ ≠ 0)
    (P x y t : ℝ) :
    mmsPressure P Lx Ly τ (x + Lx) (y + Ly) (t + τ) = mmsPressure P Lx Ly τ x y t := by
  simp only [mmsPressure_def, mmsPhaseX_add_period hLx, mmsPhaseY_add_period hLy,
    mmsPhaseT_add_period hτ, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Exact solid volume flux identity:
`φ v_s = -(A cos φ_t / (2 τ)) (L_x sin φ_x cos φ_y, L_y cos φ_x sin φ_y)`. -/
theorem mmsPhi_mul_mmsSolidVel {A τ : ℝ} (hA : |A| < 1 / 2) (hτ : τ ≠ 0)
    (Lx Ly x y t : ℝ) :
    mmsPhi A Lx Ly τ x y t • mmsSolidVel A Lx Ly τ x y t =
      (-(A * Real.cos (mmsPhaseT τ t) / (2 * τ)) *
          (Lx * Real.sin (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y)),
       -(A * Real.cos (mmsPhaseT τ t) / (2 * τ)) *
          (Ly * Real.cos (mmsPhaseX Lx x) * Real.sin (mmsPhaseY Ly y))) := by
  have hφ_ne : mmsPhi A Lx Ly τ x y t ≠ 0 := (mmsPhi_mem_Ioo hA Lx Ly τ x y t).1.ne'
  simp only [mmsSolidVel_def, mmsSolidVel_denom_eq, Prod.smul_mk, smul_eq_mul]
  ext <;> dsimp only <;> field_simp [hτ, hφ_ne]

/-- Exact fluid volume flux identity:
`(1 - φ) v_f = +(A cos φ_t / (2 τ)) (L_x sin φ_x cos φ_y, L_y cos φ_x sin φ_y)`. -/
theorem one_sub_mmsPhi_mul_mmsFluidVel {A τ : ℝ} (hA : |A| < 1 / 2) (hτ : τ ≠ 0)
    (Lx Ly x y t : ℝ) :
    (1 - mmsPhi A Lx Ly τ x y t) • mmsFluidVel A Lx Ly τ x y t =
      ((A * Real.cos (mmsPhaseT τ t) / (2 * τ)) *
          (Lx * Real.sin (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y)),
       (A * Real.cos (mmsPhaseT τ t) / (2 * τ)) *
          (Ly * Real.cos (mmsPhaseX Lx x) * Real.sin (mmsPhaseY Ly y))) := by
  have h1φ_ne : 1 - mmsPhi A Lx Ly τ x y t ≠ 0 :=
    (sub_pos.mpr (mmsPhi_mem_Ioo hA Lx Ly τ x y t).2).ne'
  simp only [mmsFluidVel_def, mmsFluidVel_denom_eq, Prod.smul_mk, smul_eq_mul]
  ext <;> dsimp only <;> field_simp [hτ, h1φ_ne]

/-- Exact biphasic incompressibility (Eq. 9d):
`φ(x,y,t) v_s(x,y,t) + (1 - φ(x,y,t)) v_f(x,y,t) = (0, 0)` identically for all `(x,y,t)`. -/
theorem mms_incompressible {A : ℝ} (hA : |A| < 1 / 2) (Lx Ly τ x y t : ℝ) :
    mmsPhi A Lx Ly τ x y t • mmsSolidVel A Lx Ly τ x y t +
      (1 - mmsPhi A Lx Ly τ x y t) • mmsFluidVel A Lx Ly τ x y t = (0, 0) := by
  by_cases hτ : τ = 0
  · subst hτ; simp [mmsSolidVel_def, mmsFluidVel_def]
  · rw [mmsPhi_mul_mmsSolidVel hA hτ, one_sub_mmsPhi_mul_mmsFluidVel hA hτ]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

/-- Exact partial time derivative of `mmsPhi`:
`∂_t φ(x,y,t) = (2 * π * A / τ) cos φ_x cos φ_y cos φ_t`. -/
theorem deriv_mmsPhi_time (A Lx Ly τ x y t : ℝ) :
    deriv (fun t' => mmsPhi A Lx Ly τ x y t') t =
      (2 * Real.pi * A / τ) * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
        Real.cos (mmsPhaseT τ t) := by
  have hsin : HasDerivAt (fun t' => Real.sin (mmsPhaseT τ t'))
      (Real.cos (mmsPhaseT τ t) * (2 * Real.pi / τ)) t :=
    (Real.hasDerivAt_sin (mmsPhaseT τ t)).comp t (hasDerivAt_linear_div (2 * Real.pi) τ t)
  have hmul : HasDerivAt (fun t' => mmsPhi A Lx Ly τ x y t')
      (0 + A * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
        (Real.cos (mmsPhaseT τ t) * (2 * Real.pi / τ))) t := by
    have hprod := hsin.const_mul (A * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y))
    simpa [mmsPhi_def] using (hasDerivAt_const t (1 / 2 : ℝ)).fun_add hprod
  rw [hmul.deriv]; ring

/-- Exact `x`-derivative of the solid `x`-flux `φ v_{s,x}`:
`∂_x(φ v_{s,x})(x,y,t) = -(π * A / τ) cos φ_x cos φ_y cos φ_t`. -/
theorem deriv_mmsSolidFluxX {A Lx τ : ℝ} (hA : |A| < 1 / 2) (hLx : Lx ≠ 0) (hτ : τ ≠ 0)
    (Ly x y t : ℝ) :
    deriv (fun x' => mmsPhi A Lx Ly τ x' y t * (mmsSolidVel A Lx Ly τ x' y t).1) x =
      -(Real.pi * A / τ) * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
        Real.cos (mmsPhaseT τ t) := by
  have hfun : (fun x' => mmsPhi A Lx Ly τ x' y t * (mmsSolidVel A Lx Ly τ x' y t).1) =
      (fun x' => (-(A * Real.cos (mmsPhaseT τ t) / (2 * τ)) * Lx *
        Real.cos (mmsPhaseY Ly y)) * Real.sin (mmsPhaseX Lx x')) := by
    ext x'
    have h1 : mmsPhi A Lx Ly τ x' y t * (mmsSolidVel A Lx Ly τ x' y t).1 =
        -(A * Real.cos (mmsPhaseT τ t) / (2 * τ)) *
          (Lx * Real.sin (mmsPhaseX Lx x') * Real.cos (mmsPhaseY Ly y)) := by
      simpa [mmsSolidVel_def] using congr_arg Prod.fst (mmsPhi_mul_mmsSolidVel hA hτ Lx Ly x' y t)
    rw [h1]; ring
  rw [hfun]
  have hsin : HasDerivAt (fun x' => Real.sin (mmsPhaseX Lx x'))
      (Real.cos (mmsPhaseX Lx x) * (2 * Real.pi / Lx)) x :=
    (Real.hasDerivAt_sin (mmsPhaseX Lx x)).comp x (hasDerivAt_linear_div (2 * Real.pi) Lx x)
  rw [(hsin.const_mul (-(A * Real.cos (mmsPhaseT τ t) / (2 * τ)) * Lx *
    Real.cos (mmsPhaseY Ly y))).deriv]
  field_simp [hLx, hτ]

/-- Exact `y`-derivative of the solid `y`-flux `φ v_{s,y}`:
`∂_y(φ v_{s,y})(x,y,t) = -(π * A / τ) cos φ_x cos φ_y cos φ_t`. -/
theorem deriv_mmsSolidFluxY {A Ly τ : ℝ} (hA : |A| < 1 / 2) (hLy : Ly ≠ 0) (hτ : τ ≠ 0)
    (Lx x y t : ℝ) :
    deriv (fun y' => mmsPhi A Lx Ly τ x y' t * (mmsSolidVel A Lx Ly τ x y' t).2) y =
      -(Real.pi * A / τ) * Real.cos (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
        Real.cos (mmsPhaseT τ t) := by
  have hfun : (fun y' => mmsPhi A Lx Ly τ x y' t * (mmsSolidVel A Lx Ly τ x y' t).2) =
      (fun y' => (-(A * Real.cos (mmsPhaseT τ t) / (2 * τ)) * Ly *
        Real.cos (mmsPhaseX Lx x)) * Real.sin (mmsPhaseY Ly y')) := by
    ext y'
    have h2 : mmsPhi A Lx Ly τ x y' t * (mmsSolidVel A Lx Ly τ x y' t).2 =
        -(A * Real.cos (mmsPhaseT τ t) / (2 * τ)) *
          (Ly * Real.cos (mmsPhaseX Lx x) * Real.sin (mmsPhaseY Ly y')) := by
      simpa [mmsSolidVel_def] using congr_arg Prod.snd (mmsPhi_mul_mmsSolidVel hA hτ Lx Ly x y' t)
    rw [h2]; ring
  rw [hfun]
  have hsin : HasDerivAt (fun y' => Real.sin (mmsPhaseY Ly y'))
      (Real.cos (mmsPhaseY Ly y) * (2 * Real.pi / Ly)) y :=
    (Real.hasDerivAt_sin (mmsPhaseY Ly y)).comp y (hasDerivAt_linear_div (2 * Real.pi) Ly y)
  rw [(hsin.const_mul (-(A * Real.cos (mmsPhaseT τ t) / (2 * τ)) * Ly *
    Real.cos (mmsPhaseX Lx x))).deriv]
  field_simp [hLy, hτ]

/-- Exact solid volume-fraction conservation PDE (Eq. 9a):
`∂_t φ(x,y,t) + ∂_x(φ v_{s,x})(x,y,t) + ∂_y(φ v_{s,y})(x,y,t) = 0` identically for all `(x,y,t)`. -/
theorem mms_solid_mass_conservation {A Lx Ly τ : ℝ} (hA : |A| < 1 / 2)
    (hLx : Lx ≠ 0) (hLy : Ly ≠ 0) (hτ : τ ≠ 0) (x y t : ℝ) :
    deriv (fun t' => mmsPhi A Lx Ly τ x y t') t +
      deriv (fun x' => mmsPhi A Lx Ly τ x' y t * (mmsSolidVel A Lx Ly τ x' y t).1) x +
      deriv (fun y' => mmsPhi A Lx Ly τ x y' t * (mmsSolidVel A Lx Ly τ x y' t).2) y = 0 := by
  rw [deriv_mmsPhi_time, deriv_mmsSolidFluxX hA hLx hτ, deriv_mmsSolidFluxY hA hLy hτ]; ring

/-! #### Manufactured Body Forces and Momentum Balance (Eq. 50) -/

/-- Two-dimensional spatial gradient `(∂_x g, ∂_y g)` of a scalar field `g : ℝ → ℝ → ℝ`. -/
noncomputable def grad2D (g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ × ℝ :=
  (deriv (fun x' => g x' y) x, deriv (fun y' => g x y') y)

theorem grad2D_def (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    grad2D g x y = (deriv (fun x' => g x' y) x, deriv (fun y' => g x y') y) := rfl

/-- Partial time derivative `(∂_t v_1, ∂_t v_2)` of a 2D vector field `v`. -/
noncomputable def partialT2D (v : ℝ → ℝ → ℝ → ℝ × ℝ) (x y t : ℝ) : ℝ × ℝ :=
  (deriv (fun t' => (v x y t').1) t, deriv (fun t' => (v x y t').2) t)

theorem partialT2D_def (v : ℝ → ℝ → ℝ → ℝ × ℝ) (x y t : ℝ) :
    partialT2D v x y t = (deriv (fun t' => (v x y t').1) t, deriv (fun t' => (v x y t').2) t) := rfl

/-- Two-dimensional velocity gradient matrix `(∇ v)_{ij} = ∂_j v_i` for a 2D vector field `v`. -/
noncomputable def velGrad2D (v : ℝ → ℝ → ℝ × ℝ) (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![deriv (fun x' => (v x' y).1) x, deriv (fun y' => (v x y').1) y],
    ![deriv (fun x' => (v x' y).2) x, deriv (fun y' => (v x y').2) y]]

theorem velGrad2D_def (v : ℝ → ℝ → ℝ × ℝ) (x y : ℝ) :
    velGrad2D v x y =
      ![![deriv (fun x' => (v x' y).1) x, deriv (fun y' => (v x y').1) y],
        ![deriv (fun x' => (v x' y).2) x, deriv (fun y' => (v x y').2) y]] := rfl

/-- Two-dimensional tensor divergence `(∇ · σ)_i = ∂_x σ_{i0} + ∂_y σ_{i1}`. -/
noncomputable def tensorDiv2D (σ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) : ℝ × ℝ :=
  (deriv (fun x' => σ x' y 0 0) x + deriv (fun y' => σ x y' 0 1) y,
   deriv (fun x' => σ x' y 1 0) x + deriv (fun y' => σ x y' 1 1) y)

theorem tensorDiv2D_def (σ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    tensorDiv2D σ x y =
      (deriv (fun x' => σ x' y 0 0) x + deriv (fun y' => σ x y' 0 1) y,
       deriv (fun x' => σ x' y 1 0) x + deriv (fun y' => σ x y' 1 1) y) := rfl

/-- Manufactured Kelvin–Voigt viscous stress tensor `σ_v(x,y,t)` (Eq. 45) evaluated on the
manufactured solid velocity field `mmsSolidVel`. -/
noncomputable def mmsViscousStress (A Lx Ly τ ηb ηs x y t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  kelvinVoigtStress (mmsPhi A Lx Ly τ x y t) ηb ηs
    (strainRateTensor (velGrad2D (fun x' y' => mmsSolidVel A Lx Ly τ x' y' t) x y))

theorem mmsViscousStress_def (A Lx Ly τ ηb ηs x y t : ℝ) :
    mmsViscousStress A Lx Ly τ ηb ηs x y t =
      kelvinVoigtStress (mmsPhi A Lx Ly τ x y t) ηb ηs
        (strainRateTensor (velGrad2D (fun x' y' => mmsSolidVel A Lx Ly τ x' y' t) x y)) := rfl

/-- Exact spatial gradient of the manufactured pressure field `mmsPressure`. -/
theorem grad2D_mmsPressure (P Lx Ly τ x y t : ℝ) :
    grad2D (fun x' y' => mmsPressure P Lx Ly τ x' y' t) x y =
      ((-2 * Real.pi * P / Lx) * Real.sin (mmsPhaseX Lx x) * Real.cos (mmsPhaseY Ly y) *
          Real.sin (mmsPhaseT τ t),
       (-2 * Real.pi * P / Ly) * Real.cos (mmsPhaseX Lx x) * Real.sin (mmsPhaseY Ly y) *
          Real.sin (mmsPhaseT τ t)) := by
  have hx : HasDerivAt (fun x' => mmsPressure P Lx Ly τ x' y t)
      (P * (-Real.sin (mmsPhaseX Lx x) * (2 * Real.pi / Lx)) *
        Real.cos (mmsPhaseY Ly y) * Real.sin (mmsPhaseT τ t)) x := by
    have hcos : HasDerivAt (fun x' => Real.cos (mmsPhaseX Lx x'))
        (-Real.sin (mmsPhaseX Lx x) * (2 * Real.pi / Lx)) x :=
      (Real.hasDerivAt_cos (mmsPhaseX Lx x)).comp x (hasDerivAt_linear_div (2 * Real.pi) Lx x)
    simpa [mmsPressure_def] using
      ((hcos.const_mul P).mul_const (Real.cos (mmsPhaseY Ly y))).mul_const
        (Real.sin (mmsPhaseT τ t))
  have hy : HasDerivAt (fun y' => mmsPressure P Lx Ly τ x y' t)
      (P * Real.cos (mmsPhaseX Lx x) *
        (-Real.sin (mmsPhaseY Ly y) * (2 * Real.pi / Ly)) * Real.sin (mmsPhaseT τ t)) y := by
    have hcos : HasDerivAt (fun y' => Real.cos (mmsPhaseY Ly y'))
        (-Real.sin (mmsPhaseY Ly y) * (2 * Real.pi / Ly)) y :=
      (Real.hasDerivAt_cos (mmsPhaseY Ly y)).comp y (hasDerivAt_linear_div (2 * Real.pi) Ly y)
    simpa [mmsPressure_def] using
      (hcos.const_mul (P * Real.cos (mmsPhaseX Lx x))).mul_const (Real.sin (mmsPhaseT τ t))
  rw [grad2D_def, hx.deriv, hy.deriv]
  ext <;> dsimp only <;> ring

/-- Manufactured solid-phase body force `f_s(x,y,t)` (Eq. 50a):
`f_s = ρ φ ∂_t v_s - ∇ · σ_v - Γ(φ)(v_f - v_s) + φ ∇ p`. -/
noncomputable def mmsSolidBodyForce (A P Lx Ly τ ρ ηb ηs Γ₀ x y t : ℝ) : ℝ × ℝ :=
  let φ := mmsPhi A Lx Ly τ x y t;
  let vs := mmsSolidVel A Lx Ly τ x y t;
  let vf := mmsFluidVel A Lx Ly τ x y t;
  (ρ * φ) • partialT2D (mmsSolidVel A Lx Ly τ) x y t -
    tensorDiv2D (fun x' y' => mmsViscousStress A Lx Ly τ ηb ηs x' y' t) x y -
    carmanKozenyDrag Γ₀ φ • (vf - vs) +
    φ • grad2D (fun x' y' => mmsPressure P Lx Ly τ x' y' t) x y

theorem mmsSolidBodyForce_def (A P Lx Ly τ ρ ηb ηs Γ₀ x y t : ℝ) :
    mmsSolidBodyForce A P Lx Ly τ ρ ηb ηs Γ₀ x y t =
      let φ := mmsPhi A Lx Ly τ x y t;
      let vs := mmsSolidVel A Lx Ly τ x y t;
      let vf := mmsFluidVel A Lx Ly τ x y t;
      (ρ * φ) • partialT2D (mmsSolidVel A Lx Ly τ) x y t -
        tensorDiv2D (fun x' y' => mmsViscousStress A Lx Ly τ ηb ηs x' y' t) x y -
        carmanKozenyDrag Γ₀ φ • (vf - vs) +
        φ • grad2D (fun x' y' => mmsPressure P Lx Ly τ x' y' t) x y := rfl

/-- Manufactured fluid-phase body force `f_f(x,y,t)` (Eq. 50b):
`f_f = (1 - φ) ρ ∂_t v_f - Γ(φ)(v_s - v_f) + (1 - φ) ∇ p`. -/
noncomputable def mmsFluidBodyForce (A P Lx Ly τ ρ Γ₀ x y t : ℝ) : ℝ × ℝ :=
  let φ := mmsPhi A Lx Ly τ x y t;
  let vs := mmsSolidVel A Lx Ly τ x y t;
  let vf := mmsFluidVel A Lx Ly τ x y t;
  ((1 - φ) * ρ) • partialT2D (mmsFluidVel A Lx Ly τ) x y t -
    carmanKozenyDrag Γ₀ φ • (vs - vf) +
    (1 - φ) • grad2D (fun x' y' => mmsPressure P Lx Ly τ x' y' t) x y

theorem mmsFluidBodyForce_def (A P Lx Ly τ ρ Γ₀ x y t : ℝ) :
    mmsFluidBodyForce A P Lx Ly τ ρ Γ₀ x y t =
      let φ := mmsPhi A Lx Ly τ x y t;
      let vs := mmsSolidVel A Lx Ly τ x y t;
      let vf := mmsFluidVel A Lx Ly τ x y t;
      ((1 - φ) * ρ) • partialT2D (mmsFluidVel A Lx Ly τ) x y t -
        carmanKozenyDrag Γ₀ φ • (vs - vf) +
        (1 - φ) • grad2D (fun x' y' => mmsPressure P Lx Ly τ x' y' t) x y := rfl

/-- Exact solid-phase momentum balance satisfied under `mmsSolidBodyForce` (Eq. 9b with
elasticity neglected and body force `f_s`). -/
theorem mms_solid_momentum_balance (A P Lx Ly τ ρ ηb ηs Γ₀ x y t : ℝ) :
    let φ := mmsPhi A Lx Ly τ x y t;
    let vs := mmsSolidVel A Lx Ly τ x y t;
    let vf := mmsFluidVel A Lx Ly τ x y t;
    tensorDiv2D (fun x' y' => mmsViscousStress A Lx Ly τ ηb ηs x' y' t) x y -
      φ • grad2D (fun x' y' => mmsPressure P Lx Ly τ x' y' t) x y +
      carmanKozenyDrag Γ₀ φ • (vf - vs) +
      mmsSolidBodyForce A P Lx Ly τ ρ ηb ηs Γ₀ x y t =
      (ρ * φ) • partialT2D (mmsSolidVel A Lx Ly τ) x y t := by
  dsimp only; rw [mmsSolidBodyForce_def]; dsimp only; abel

/-- Exact fluid-phase momentum balance satisfied under `mmsFluidBodyForce` (Eq. 9c with body
force `f_f`). -/
theorem mms_fluid_momentum_balance (A P Lx Ly τ ρ Γ₀ x y t : ℝ) :
    let φ := mmsPhi A Lx Ly τ x y t;
    let vs := mmsSolidVel A Lx Ly τ x y t;
    let vf := mmsFluidVel A Lx Ly τ x y t;
    -((1 - φ) • grad2D (fun x' y' => mmsPressure P Lx Ly τ x' y' t) x y) -
      carmanKozenyDrag Γ₀ φ • (vf - vs) +
      mmsFluidBodyForce A P Lx Ly τ ρ Γ₀ x y t =
      ((1 - φ) * ρ) • partialT2D (mmsFluidVel A Lx Ly τ) x y t := by
  dsimp only; rw [mmsFluidBodyForce_def]; dsimp only; module

/-- Total mixture mechanical balance obtained by summing the solid and fluid momentum equations
(Eq. 10 with `σ_e = 0`): interphase drag cancels identically and pressure gradients combine to
`∇ p`. -/
theorem mms_total_momentum_balance (A P Lx Ly τ ρ ηb ηs Γ₀ x y t : ℝ) :
    let φ := mmsPhi A Lx Ly τ x y t;
    mmsSolidBodyForce A P Lx Ly τ ρ ηb ηs Γ₀ x y t +
      mmsFluidBodyForce A P Lx Ly τ ρ Γ₀ x y t =
      (ρ * φ) • partialT2D (mmsSolidVel A Lx Ly τ) x y t +
        ((1 - φ) * ρ) • partialT2D (mmsFluidVel A Lx Ly τ) x y t -
        tensorDiv2D (fun x' y' => mmsViscousStress A Lx Ly τ ηb ηs x' y' t) x y +
        grad2D (fun x' y' => mmsPressure P Lx Ly τ x' y' t) x y := by
  dsimp only; rw [mmsSolidBodyForce_def, mmsFluidBodyForce_def]; dsimp only; module

/-- Benchmark verification at the paper's Section 4.1 parameter set
`{A, P, τ, L_x, L_y, ρ, η_b, η_s, Γ_0} = {0.1, 0.1, 1, 10, 10, 0.01, 1, 0.1, 1}`:
strict volume-fraction bounds `0 < φ < 1`, exact biphasic incompressibility, and exact solid
mass conservation hold at all `(x, y, t)`. -/
theorem mms_benchmark_verification (x y t : ℝ) :
    mmsPhi 0.1 10 10 1 x y t ∈ Set.Ioo (0 : ℝ) 1 ∧
      mmsPhi 0.1 10 10 1 x y t • mmsSolidVel 0.1 10 10 1 x y t +
        (1 - mmsPhi 0.1 10 10 1 x y t) • mmsFluidVel 0.1 10 10 1 x y t = (0, 0) ∧
      deriv (fun t' => mmsPhi 0.1 10 10 1 x y t') t +
        deriv (fun x' => mmsPhi 0.1 10 10 1 x' y t *
          (mmsSolidVel 0.1 10 10 1 x' y t).1) x +
        deriv (fun y' => mmsPhi 0.1 10 10 1 x y' t *
          (mmsSolidVel 0.1 10 10 1 x y' t).2) y = 0 := by
  have hA : |(0.1 : ℝ)| < 1 / 2 := by norm_num
  have hL : (10 : ℝ) ≠ 0 := by norm_num
  have hτ : (1 : ℝ) ≠ 0 := by norm_num
  exact ⟨mmsPhi_mem_Ioo hA 10 10 1 x y t, mms_incompressible hA 10 10 1 x y t,
    mms_solid_mass_conservation hA hL hL hτ x y t⟩

/-- Benchmark evaluation at `(x, y, t) = (0, 0, 0)` for
`{A, P, τ, L_x, L_y} = {0.1, 0.1, 1, 10, 10}`:
`φ(0,0,0) = 1/2`, `p(0,0,0) = 0`, `v_s(0,0,0) = (0, 0)`, and `v_f(0,0,0) = (0, 0)`. -/
theorem mms_benchmark_origin :
    mmsPhi 0.1 10 10 1 0 0 0 = 1 / 2 ∧
      mmsPressure 0.1 10 10 1 0 0 0 = 0 ∧
      mmsSolidVel 0.1 10 10 1 0 0 0 = (0, 0) ∧
      mmsFluidVel 0.1 10 10 1 0 0 0 = (0, 0) := by
  simp [mmsPhi_def, mmsPressure_def, mmsSolidVel_def, mmsFluidVel_def, mmsPhaseX_def,
    mmsPhaseY_def, mmsPhaseT_def]

end ManufacturedSolutions

/-! ### Section 4.2: Phase Separating Neo-Hookean Gels (Eqs. 51–52) -/

section PhaseSeparatingGels

/-- Flory–Huggins mixing free energy density (Eq. 51):
`f_mix(φ) = (k_B T / ν) * [φ log φ + (1 - φ) log(1 - φ) + χ φ (1 - φ)]`. -/
noncomputable def floryHugginsFreeEnergy (kBT_div_nu χ φ : ℝ) : ℝ :=
  kBT_div_nu * (φ * Real.log φ + (1 - φ) * Real.log (1 - φ) + χ * φ * (1 - φ))

theorem floryHugginsFreeEnergy_def (kBT_div_nu χ φ : ℝ) :
    floryHugginsFreeEnergy kBT_div_nu χ φ =
      kBT_div_nu * (φ * Real.log φ + (1 - φ) * Real.log (1 - φ) + χ * φ * (1 - φ)) := rfl

/-- Polymer–solvent exchange symmetry `f_mix(1 - φ) = f_mix(φ)`. -/
theorem floryHugginsFreeEnergy_one_sub (kBT_div_nu χ φ : ℝ) :
    floryHugginsFreeEnergy kBT_div_nu χ (1 - φ) = floryHugginsFreeEnergy kBT_div_nu χ φ := by
  rw [floryHugginsFreeEnergy_def, floryHugginsFreeEnergy_def, sub_sub_cancel]; ring

/-- Value of the Flory–Huggins free energy density at the symmetric composition `φ = 1/2`. -/
theorem floryHugginsFreeEnergy_half (kBT_div_nu χ : ℝ) :
    floryHugginsFreeEnergy kBT_div_nu χ (1 / 2) = kBT_div_nu * (-Real.log 2 + χ / 4) := by
  rw [floryHugginsFreeEnergy_def]
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [h1, hlog]; ring

/-- Flory–Huggins chemical potential `μ_mix(φ) = ∂f_mix/∂φ` (line 565 & Eq. 52):
`μ_mix(φ) = (k_B T / ν) * [log φ - log(1 - φ) + χ (1 - 2 φ)]`. -/
noncomputable def floryHugginsChemPot (kBT_div_nu χ φ : ℝ) : ℝ :=
  kBT_div_nu * (Real.log φ - Real.log (1 - φ) + χ * (1 - 2 * φ))

theorem floryHugginsChemPot_def (kBT_div_nu χ φ : ℝ) :
    floryHugginsChemPot kBT_div_nu χ φ =
      kBT_div_nu * (Real.log φ - Real.log (1 - φ) + χ * (1 - 2 * φ)) := rfl

/-- Exact first derivative of `floryHugginsFreeEnergy` on `(0, 1)`:
`HasDerivAt (floryHugginsFreeEnergy (k_B T / ν) χ) (μ_mix(φ)) φ`. -/
theorem hasDerivAt_floryHugginsFreeEnergy (kBT_div_nu χ : ℝ) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (floryHugginsFreeEnergy kBT_div_nu χ)
      (floryHugginsChemPot kBT_div_nu χ φ) φ := by
  have hφ_ne : φ ≠ 0 := hφ.1.ne'
  have h1φ_ne : 1 - φ ≠ 0 := (sub_pos.mpr hφ.2).ne'
  have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log φ + 1) φ := by
    have hd : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log φ + φ * φ⁻¹) φ :=
      (hasDerivAt_id φ).fun_mul (Real.hasDerivAt_log hφ_ne)
    convert hd using 1
    field_simp [hφ_ne]
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) (-Real.log (1 - φ) - 1) φ := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) φ := by
      simpa using (hasDerivAt_id φ).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - φ)⁻¹ * (-1)) φ :=
      (Real.hasDerivAt_log h1φ_ne).comp φ hsub
    have hd := hsub.fun_mul hlog
    convert hd using 1
    field_simp [h1φ_ne]; ring
  have h3 : HasDerivAt (fun x : ℝ => χ * x * (1 - x)) (χ * (1 - 2 * φ)) φ := by
    have ha : HasDerivAt (fun x : ℝ => χ * x) χ φ := by
      simpa using (hasDerivAt_id φ).const_mul χ
    have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) φ := by
      simpa using (hasDerivAt_id φ).const_sub (1 : ℝ)
    convert ha.fun_mul hb using 1; ring
  have hsum := ((h1.fun_add h2).fun_add h3).const_mul kBT_div_nu
  have heq : (fun x : ℝ => kBT_div_nu * (x * Real.log x + (1 - x) * Real.log (1 - x) +
      χ * x * (1 - x))) = floryHugginsFreeEnergy kBT_div_nu χ := by ext x; rfl
  rw [heq] at hsum
  convert hsum using 1
  rw [floryHugginsChemPot_def]; ring

/-- `deriv` form of the Flory–Huggins chemical potential for `φ ∈ (0, 1)`. -/
theorem deriv_floryHugginsFreeEnergy (kBT_div_nu χ : ℝ) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (floryHugginsFreeEnergy kBT_div_nu χ) φ = floryHugginsChemPot kBT_div_nu χ φ :=
  (hasDerivAt_floryHugginsFreeEnergy kBT_div_nu χ hφ).deriv

/-- Odd exchange symmetry of the chemical potential: `μ_mix(1 - φ) = -μ_mix(φ)`. -/
theorem floryHugginsChemPot_one_sub (kBT_div_nu χ φ : ℝ) :
    floryHugginsChemPot kBT_div_nu χ (1 - φ) = -floryHugginsChemPot kBT_div_nu χ φ := by
  rw [floryHugginsChemPot_def, floryHugginsChemPot_def, sub_sub_cancel]; ring

/-- Vanishing of the Flory–Huggins chemical potential at `φ = 1/2`: `μ_mix(1/2) = 0`. -/
theorem floryHugginsChemPot_half (kBT_div_nu χ : ℝ) :
    floryHugginsChemPot kBT_div_nu χ (1 / 2) = 0 := by
  rw [floryHugginsChemPot_def]
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1]; ring

/-- Second derivative of the Flory–Huggins mixing free energy density:
`f_mix''(φ) = (k_B T / ν) * [1 / (φ (1 - φ)) - 2 χ]`. -/
noncomputable def floryHugginsSecondDeriv (kBT_div_nu χ φ : ℝ) : ℝ :=
  kBT_div_nu * (1 / (φ * (1 - φ)) - 2 * χ)

theorem floryHugginsSecondDeriv_def (kBT_div_nu χ φ : ℝ) :
    floryHugginsSecondDeriv kBT_div_nu χ φ =
      kBT_div_nu * (1 / (φ * (1 - φ)) - 2 * χ) := rfl

/-- Exact second derivative of `floryHugginsFreeEnergy` on `(0, 1)`:
`HasDerivAt (floryHugginsChemPot (k_B T / ν) χ) (f_mix''(φ)) φ`. -/
theorem hasDerivAt_floryHugginsChemPot (kBT_div_nu χ : ℝ) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (floryHugginsChemPot kBT_div_nu χ)
      (floryHugginsSecondDeriv kBT_div_nu χ φ) φ := by
  have hφ_ne : φ ≠ 0 := hφ.1.ne'
  have h1φ_ne : 1 - φ ≠ 0 := (sub_pos.mpr hφ.2).ne'
  have h1 : HasDerivAt (fun x : ℝ => Real.log x) φ⁻¹ φ := Real.hasDerivAt_log hφ_ne
  have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - φ)⁻¹ * (-1)) φ := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) φ := by
      simpa using (hasDerivAt_id φ).const_sub (1 : ℝ)
    exact (Real.hasDerivAt_log h1φ_ne).comp φ hsub
  have h3 : HasDerivAt (fun x : ℝ => χ * (1 - 2 * x)) (-2 * χ) φ := by
    have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 φ := by
      simpa using (hasDerivAt_id φ).const_mul (2 : ℝ)
    convert (h2x.const_sub (1 : ℝ)).const_mul χ using 1; ring
  have htot := ((h1.fun_sub h2).fun_add h3).const_mul kBT_div_nu
  have heq : (fun x : ℝ => kBT_div_nu * (Real.log x - Real.log (1 - x) + χ * (1 - 2 * x))) =
      floryHugginsChemPot kBT_div_nu χ := by ext x; rfl
  rw [heq] at htot
  convert htot using 1
  rw [floryHugginsSecondDeriv_def]; field_simp [hφ_ne, h1φ_ne]; ring

/-- `deriv` form of `floryHugginsSecondDeriv` on `(0, 1)`. -/
theorem deriv_floryHugginsChemPot (kBT_div_nu χ : ℝ) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (floryHugginsChemPot kBT_div_nu χ) φ = floryHugginsSecondDeriv kBT_div_nu χ φ :=
  (hasDerivAt_floryHugginsChemPot kBT_div_nu χ hφ).deriv

/-- Convexity regime (`χ ≤ 2`): for `k_B T / ν > 0` and `φ ∈ (0, 1)`, `0 ≤ f_mix''(φ)`. -/
theorem floryHugginsSecondDeriv_nonneg_of_le_two {kBT_div_nu χ φ : ℝ}
    (hk : 0 < kBT_div_nu) (hφ : φ ∈ Set.Ioo (0 : ℝ) 1) (hχ : χ ≤ 2) :
    0 ≤ floryHugginsSecondDeriv kBT_div_nu χ φ := by
  rw [floryHugginsSecondDeriv_def]
  have hprod : 0 < φ * (1 - φ) := mul_pos hφ.1 (sub_pos.mpr hφ.2)
  have hfour : 4 ≤ 1 / (φ * (1 - φ)) := by
    rw [le_div_iff₀ hprod]; nlinarith [sq_nonneg (1 - 2 * φ)]
  exact mul_nonneg hk.le (by linarith)

/-- Strict convexity regime (`χ < 2` or `φ ≠ 1/2` with `χ ≤ 2`): for `k_B T / ν > 0` and
`φ ∈ (0, 1)`, `0 < f_mix''(φ)`. -/
theorem floryHugginsSecondDeriv_pos_of_lt_two {kBT_div_nu χ φ : ℝ}
    (hk : 0 < kBT_div_nu) (hφ : φ ∈ Set.Ioo (0 : ℝ) 1)
    (hstrict : χ < 2 ∨ (χ ≤ 2 ∧ φ ≠ 1 / 2)) :
    0 < floryHugginsSecondDeriv kBT_div_nu χ φ := by
  rw [floryHugginsSecondDeriv_def]
  have hprod : 0 < φ * (1 - φ) := mul_pos hφ.1 (sub_pos.mpr hφ.2)
  have hfour : 4 ≤ 1 / (φ * (1 - φ)) := by
    rw [le_div_iff₀ hprod]; nlinarith [sq_nonneg (1 - 2 * φ)]
  have hinner : 0 < 1 / (φ * (1 - φ)) - 2 * χ := by
    rcases hstrict with hlt | ⟨hle, hne⟩
    · linarith
    · have h12 : 1 - 2 * φ ≠ 0 := fun hz => hne (by linarith)
      have hsq : 0 < (1 - 2 * φ) ^ 2 := sq_pos_of_ne_zero h12
      have hfour_gt : 4 < 1 / (φ * (1 - φ)) := by rw [lt_div_iff₀ hprod]; nlinarith
      linarith
  exact mul_pos hk hinner

/-- Value of `f_mix''(1/2) = (2 * k_B T / ν) * (2 - χ)`. -/
theorem floryHugginsSecondDeriv_half (kBT_div_nu χ : ℝ) :
    floryHugginsSecondDeriv kBT_div_nu χ (1 / 2) = 2 * kBT_div_nu * (2 - χ) := by
  rw [floryHugginsSecondDeriv_def]; ring

/-- Spinodal instability regime (`χ > 2`): for `k_B T / ν > 0` and `χ > 2`, `f_mix''(1/2) < 0`. -/
theorem floryHugginsSecondDeriv_half_neg_of_two_lt {kBT_div_nu χ : ℝ}
    (hk : 0 < kBT_div_nu) (hχ : 2 < χ) :
    floryHugginsSecondDeriv kBT_div_nu χ (1 / 2) < 0 := by
  rw [floryHugginsSecondDeriv_half]; nlinarith

/-! #### Gradient Free Energy, Cahn–Hilliard Potential, and Solid Body Force (Eqs. 51–52) -/

/-- Two-dimensional scalar Laplacian `∇² φ = ∂_x² φ + ∂_y² φ`. -/
noncomputable def laplacian2D (φ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun x' => deriv (fun x'' => φ x'' y) x') x +
    deriv (fun y' => deriv (fun y'' => φ x y'') y') y

theorem laplacian2D_def (φ : ℝ → ℝ → ℝ) (x y : ℝ) :
    laplacian2D φ x y =
      deriv (fun x' => deriv (fun x'' => φ x'' y) x') x +
        deriv (fun y' => deriv (fun y'' => φ x y'') y') y := rfl

/-- Gradient free energy density `f = f_mix(φ) + (k / 2) |∇φ|²` (line 563). -/
noncomputable def gradientFreeEnergy (kBT_div_nu χ k : ℝ) (φ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  let g := grad2D φ x y;
  floryHugginsFreeEnergy kBT_div_nu χ (φ x y) + (k / 2) * (g.1 ^ 2 + g.2 ^ 2)

theorem gradientFreeEnergy_def (kBT_div_nu χ k : ℝ) (φ : ℝ → ℝ → ℝ) (x y : ℝ) :
    gradientFreeEnergy kBT_div_nu χ k φ x y =
      let g := grad2D φ x y;
      floryHugginsFreeEnergy kBT_div_nu χ (φ x y) + (k / 2) * (g.1 ^ 2 + g.2 ^ 2) := rfl

/-- Cahn–Hilliard chemical potential `μ = δf/δφ = μ_mix(φ) - k ∇² φ` (line 565). -/
noncomputable def cahnHilliardChemPot (kBT_div_nu χ k : ℝ) (φ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  floryHugginsChemPot kBT_div_nu χ (φ x y) - k * laplacian2D φ x y

theorem cahnHilliardChemPot_def (kBT_div_nu χ k : ℝ) (φ : ℝ → ℝ → ℝ) (x y : ℝ) :
    cahnHilliardChemPot kBT_div_nu χ k φ x y =
      floryHugginsChemPot kBT_div_nu χ (φ x y) - k * laplacian2D φ x y := rfl

/-- Osmotic and capillary solid-phase body force (Eq. 52):
`f_t = -φ ∇(∂f/∂φ) + φ k ∇ ∇² φ`. -/
noncomputable def gelThermodynamicBodyForce (kBT_div_nu χ k : ℝ) (φ : ℝ → ℝ → ℝ)
    (x y : ℝ) : ℝ × ℝ :=
  -(φ x y) • grad2D (fun x' y' => floryHugginsChemPot kBT_div_nu χ (φ x' y')) x y +
    (φ x y * k) • grad2D (laplacian2D φ) x y

theorem gelThermodynamicBodyForce_def (kBT_div_nu χ k : ℝ) (φ : ℝ → ℝ → ℝ) (x y : ℝ) :
    gelThermodynamicBodyForce kBT_div_nu χ k φ x y =
      -(φ x y) • grad2D (fun x' y' => floryHugginsChemPot kBT_div_nu χ (φ x' y')) x y +
        (φ x y * k) • grad2D (laplacian2D φ) x y := rfl

/-- Chemical-potential gradient formulation of the gel thermodynamic body force:
`f_t = -φ ∇ μ` where `μ = μ_mix(φ) - k ∇² φ` (line 565 & Eq. 52). -/
theorem gelThermodynamicBodyForce_eq_neg_phi_smul_grad_chemPot
    (kBT_div_nu χ k : ℝ) {φ : ℝ → ℝ → ℝ} {x y : ℝ}
    (hx1 : DifferentiableAt ℝ (fun x' => floryHugginsChemPot kBT_div_nu χ (φ x' y)) x)
    (hx2 : DifferentiableAt ℝ (fun x' => laplacian2D φ x' y) x)
    (hy1 : DifferentiableAt ℝ (fun y' => floryHugginsChemPot kBT_div_nu χ (φ x y')) y)
    (hy2 : DifferentiableAt ℝ (fun y' => laplacian2D φ x y') y) :
    gelThermodynamicBodyForce kBT_div_nu χ k φ x y =
      -(φ x y) • grad2D (cahnHilliardChemPot kBT_div_nu χ k φ) x y := by
  have hdx : deriv (fun x' => cahnHilliardChemPot kBT_div_nu χ k φ x' y) x =
      deriv (fun x' => floryHugginsChemPot kBT_div_nu χ (φ x' y)) x -
        k * deriv (fun x' => laplacian2D φ x' y) x :=
    (hx1.hasDerivAt.fun_sub (hx2.hasDerivAt.const_mul k)).deriv
  have hdy : deriv (fun y' => cahnHilliardChemPot kBT_div_nu χ k φ x y') y =
      deriv (fun y' => floryHugginsChemPot kBT_div_nu χ (φ x y')) y -
        k * deriv (fun y' => laplacian2D φ x y') y :=
    (hy1.hasDerivAt.fun_sub (hy2.hasDerivAt.const_mul k)).deriv
  rw [gelThermodynamicBodyForce_def, grad2D_def, grad2D_def, grad2D_def, hdx, hdy]
  ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul] <;> ring

/-- Chain-rule decomposition of `f_t` into the osmotic spinodal term `-(φ f_mix''(φ)) ∇φ`
and the capillary surface-tension term `(φ k) ∇ ∇² φ`. -/
theorem gelThermodynamicBodyForce_chain_rule
    (kBT_div_nu χ k : ℝ) {φ : ℝ → ℝ → ℝ} {x y : ℝ}
    (hφ : φ x y ∈ Set.Ioo (0 : ℝ) 1)
    (hx : DifferentiableAt ℝ (fun x' => φ x' y) x)
    (hy : DifferentiableAt ℝ (fun y' => φ x y') y) :
    gelThermodynamicBodyForce kBT_div_nu χ k φ x y =
      (-(φ x y) * floryHugginsSecondDeriv kBT_div_nu χ (φ x y)) • grad2D φ x y +
        (φ x y * k) • grad2D (laplacian2D φ) x y := by
  have hmu := hasDerivAt_floryHugginsChemPot kBT_div_nu χ hφ
  have hdx : deriv (fun x' => floryHugginsChemPot kBT_div_nu χ (φ x' y)) x =
      floryHugginsSecondDeriv kBT_div_nu χ (φ x y) * deriv (fun x' => φ x' y) x :=
    (HasDerivAt.comp x hmu hx.hasDerivAt :
      HasDerivAt (floryHugginsChemPot kBT_div_nu χ ∘ fun x' => φ x' y) _ x).deriv
  have hdy : deriv (fun y' => floryHugginsChemPot kBT_div_nu χ (φ x y')) y =
      floryHugginsSecondDeriv kBT_div_nu χ (φ x y) * deriv (fun y' => φ x y') y :=
    (HasDerivAt.comp y hmu hy.hasDerivAt :
      HasDerivAt (floryHugginsChemPot kBT_div_nu χ ∘ fun y' => φ x y') _ y).deriv
  rw [gelThermodynamicBodyForce_def, grad2D_def, grad2D_def, grad2D_def, hdx, hdy]
  ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul] <;> ring

/-- Any spatially uniform mixture `φ(x,y) ≡ φ_0` is a thermodynamic equilibrium with zero
gradient energy penalty and zero body force `f_t = (0, 0)`. -/
theorem gelThermodynamicBodyForce_const (kBT_div_nu χ k φ₀ x y : ℝ) :
    gradientFreeEnergy kBT_div_nu χ k (fun _ _ => φ₀) x y =
      floryHugginsFreeEnergy kBT_div_nu χ φ₀ ∧
      gelThermodynamicBodyForce kBT_div_nu χ k (fun _ _ => φ₀) x y = (0, 0) := by
  have hg : grad2D (fun _ _ => φ₀) x y = (0, 0) := by simp [grad2D_def]
  have hlap : laplacian2D (fun _ _ => φ₀) = fun _ _ => 0 := by ext x' y'; simp [laplacian2D_def]
  constructor
  · rw [gradientFreeEnergy_def, hg]; dsimp only; ring
  · rw [gelThermodynamicBodyForce_def, hlap]; simp [grad2D_def]

/-- Concrete verification at the paper's Section 4.2 benchmark parameters
`{ρ, k_B T / ν, η_b, η_s, Γ_0, χ, k} = {0.01, 1, 1, 0.1, 1, 2.4, 0.0625}` (Figs. 2–3):
`χ = 2.4 > 2` places the symmetric state `φ = 1/2` strictly inside the spinodal instability
region (`f_mix''(1/2) = -0.8 < 0`) with zero chemical potential (`μ_mix(1/2) = 0`) and
characteristic interface width `√k = 0.25`. -/
theorem gel_benchmark_spinodal_verification :
    (2 : ℝ) < 2.4 ∧
      floryHugginsSecondDeriv 1 2.4 (1 / 2) = -0.8 ∧
      floryHugginsSecondDeriv 1 2.4 (1 / 2) < 0 ∧
      floryHugginsChemPot 1 2.4 (1 / 2) = 0 ∧
      Real.sqrt 0.0625 = 0.25 := by
  refine ⟨by norm_num, ?_, ?_, floryHugginsChemPot_half 1 2.4, ?_⟩
  · rw [floryHugginsSecondDeriv_half]; norm_num
  · rw [floryHugginsSecondDeriv_half]; norm_num
  · have h : (0.0625 : ℝ) = 0.25 ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num)]

end PhaseSeparatingGels

end Papers.arxiv_2206_14379
