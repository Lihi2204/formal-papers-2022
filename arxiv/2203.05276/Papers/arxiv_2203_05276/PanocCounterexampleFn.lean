module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, Xiaoxi Jia, Christian
   Kanzow, Patrick Mehlitz, "Constrained composite optimization and augmented Lagrangian
   methods", arXiv:2203.05276 (v1), https://arxiv.org/abs/2203.05276, DOI:
   https://doi.org/10.1007/s10107-022-01922-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2203_05276.Defs
import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Counterexample Objective and Calculus Estimates for `prop:PANOC`

Defines the explicit smooth-plus-nonsmooth objective `ω = φ + ψ` on `EuclideanSpace ℝ (Fin 3)`
used to construct an unbounded `PANOC+` counterexample to `prop:PANOC` (`TeX/Text/FB/PANOC.tex`),
and proves the nonnegativity of `φ`, exact partial derivatives `panocCEHx`/`panocCEHy`, gradient
formula `gradient_panocCEPhi_eq`, global/local Lipschitz gradient estimates, `C¹` smoothness, and
planar quadratic descent. All proofs use only standard Lean axioms.

## Main declarations

- `panocCEF0`, `panocCEQ`, `panocCEH`, `panocCEPhi`, `panocCEPsi`: explicit objective terms.
- `panocCEHx`, `panocCEHy`, `panocCEGrad`, `gradient_panocCEPhi_eq`: explicit partial derivatives
  and gradient of `panocCEPhi`.
- `panocCEPhi_nonneg`, `panocCEHx_nonneg`, `panocCEHx_lower_of_pos`, `panocCEHx_lip_x`,
  `abs_panocCEHy_le_div`, `abs_panocCEHy_le_one_div_eight`, `locallyLipschitz_gradient_panocCEPhi`,
  `contDiff_one_panocCEPhi`, `panocCEPhi_plane_descent`.

## Source correspondence

Anchored to `arXiv:2203.05276v1`:

- `ass:PANOC`, `eq:composite_problem` (`TeX/Text/FB/PANOC.tex:5-23`): `panocCEPhi`, `panocCEPsi`,
  and the `C¹` / locally-Lipschitz-gradient standing assumptions on `panocCEPhi`.

## Formalization Notes

Part 1 of the Errata Counterexample 2 construction for `prop:PANOC` in `arXiv:2203.05276v1`;
see `README.md#formalization-notes`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2203_05276

/-! ### 1. Explicit Counterexample Objective (`panocCEH`, `panocCEPhi`, `panocCEPsi`) -/

section ObjectiveDefinitions

/-- First auxiliary 1-periodic trigonometric polynomial `F₀` solving `F₀' - F₀ = -2 cos²(2πu)`. -/
noncomputable def panocCEF0 (u : ℝ) : ℝ :=
  1 + (Real.cos (4 * Real.pi * u) - 4 * Real.pi * Real.sin (4 * Real.pi * u)) /
    (1 + 16 * Real.pi ^ 2)

/-- Definitional unfolding of `panocCEF0`. -/
theorem panocCEF0_def :
    panocCEF0 = fun u ↦ 1 + (Real.cos (4 * Real.pi * u) - 4 * Real.pi * Real.sin (4 * Real.pi * u))
      / (1 + 16 * Real.pi ^ 2) := by rfl

/-- Pointwise evaluation of `panocCEF0`. -/
@[simp]
theorem panocCEF0_apply (u : ℝ) :
    panocCEF0 u = 1 + (Real.cos (4 * Real.pi * u) - 4 * Real.pi * Real.sin (4 * Real.pi * u)) /
      (1 + 16 * Real.pi ^ 2) := by rfl

/-- Second auxiliary 1-periodic trigonometric polynomial `Q` solving `Q' - Q = cos³(2πu)`. -/
noncomputable def panocCEQ (u : ℝ) : ℝ :=
  (3 / 4 : ℝ) * ((2 * Real.pi * Real.sin (2 * Real.pi * u) - Real.cos (2 * Real.pi * u)) /
      (1 + 4 * Real.pi ^ 2)) +
    (1 / 4 : ℝ) * ((6 * Real.pi * Real.sin (6 * Real.pi * u) - Real.cos (6 * Real.pi * u)) /
      (1 + 36 * Real.pi ^ 2))

/-- Definitional unfolding of `panocCEQ`. -/
theorem panocCEQ_def :
    panocCEQ = fun u ↦
      (3 / 4 : ℝ) * ((2 * Real.pi * Real.sin (2 * Real.pi * u) - Real.cos (2 * Real.pi * u)) /
          (1 + 4 * Real.pi ^ 2)) +
        (1 / 4 : ℝ) * ((6 * Real.pi * Real.sin (6 * Real.pi * u) - Real.cos (6 * Real.pi * u)) /
          (1 + 36 * Real.pi ^ 2)) := by rfl

/-- Pointwise evaluation of `panocCEQ`. -/
@[simp]
theorem panocCEQ_apply (u : ℝ) :
    panocCEQ u =
      (3 / 4 : ℝ) * ((2 * Real.pi * Real.sin (2 * Real.pi * u) - Real.cos (2 * Real.pi * u)) /
          (1 + 4 * Real.pi ^ 2)) +
        (1 / 4 : ℝ) * ((6 * Real.pi * Real.sin (6 * Real.pi * u) - Real.cos (6 * Real.pi * u)) /
          (1 + 36 * Real.pi ^ 2)) := by rfl

/-- Planar `C¹` globally Lipschitz-gradient kernel `H(x, y)` underlying `panocCEPhi`:
`0` for `x ≤ 0` and `exp (-x⁻¹) * (F₀(x⁻¹) - (1 / 2) * Q(x⁻¹) * arctan y)` for `x > 0`. -/
noncomputable def panocCEH (x y : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else Real.exp (-x⁻¹) * (panocCEF0 x⁻¹ - (1 / 2 : ℝ) * panocCEQ x⁻¹ * Real.arctan y)

/-- Definitional unfolding of `panocCEH`. -/
theorem panocCEH_def :
    panocCEH = fun x y ↦
      if x ≤ 0 then 0
      else Real.exp (-x⁻¹) * (panocCEF0 x⁻¹ - (1 / 2 : ℝ) * panocCEQ x⁻¹ * Real.arctan y) := by rfl

/-- Pointwise evaluation of `panocCEH`. -/
@[simp]
theorem panocCEH_apply (x y : ℝ) :
    panocCEH x y =
      if x ≤ 0 then 0
      else Real.exp (-x⁻¹) * (panocCEF0 x⁻¹ - (1 / 2 : ℝ) * panocCEQ x⁻¹ * Real.arctan y) := by rfl

/-- Smooth objective term `φ(z) = H(z 0, z 1) + (1 / 2) * (z 2)² * (z 1)²` on
`EuclideanSpace ℝ (Fin 3)` for the `prop:PANOC` counterexample. -/
noncomputable def panocCEPhi (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  panocCEH (z 0) (z 1) + (1 / 2 : ℝ) * (z 2) ^ 2 * (z 1) ^ 2

/-- Definitional unfolding of `panocCEPhi`. -/
theorem panocCEPhi_def :
    panocCEPhi = fun z : EuclideanSpace ℝ (Fin 3) ↦
      panocCEH (z 0) (z 1) + (1 / 2 : ℝ) * (z 2) ^ 2 * (z 1) ^ 2 := by rfl

/-- Pointwise evaluation of `panocCEPhi`. -/
@[simp]
theorem panocCEPhi_apply (z : EuclideanSpace ℝ (Fin 3)) :
    panocCEPhi z = panocCEH (z 0) (z 1) + (1 / 2 : ℝ) * (z 2) ^ 2 * (z 1) ^ 2 := by rfl

/-- Proper lower semicontinuous nonsmooth term `ψ(z)` on `EuclideanSpace ℝ (Fin 3)`:
`⊤` for `z 0 < -1`, `z 0` for `-1 ≤ z 0 ≤ 0`, and `1` for `z 0 > 0`. -/
noncomputable def panocCEPsi (z : EuclideanSpace ℝ (Fin 3)) : EReal :=
  if z 0 < -1 then ⊤ else if z 0 ≤ 0 then (z 0 : EReal) else (1 : EReal)

/-- Definitional unfolding of `panocCEPsi`. -/
theorem panocCEPsi_def :
    panocCEPsi = fun z : EuclideanSpace ℝ (Fin 3) ↦
      if z 0 < -1 then ⊤ else if z 0 ≤ 0 then (z 0 : EReal) else (1 : EReal) := by rfl

/-- Pointwise evaluation of `panocCEPsi`. -/
@[simp]
theorem panocCEPsi_apply (z : EuclideanSpace ℝ (Fin 3)) :
    panocCEPsi z =
      if z 0 < -1 then ⊤ else if z 0 ≤ 0 then (z 0 : EReal) else (1 : EReal) := by rfl

end ObjectiveDefinitions

/-! ### 2. 1D Analytic Identities, Lower Bounds, and Basic Proximal Properties -/

section OneDimAnalytic

private abbrev mkZ (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]

private noncomputable def ceF0' (u : ℝ) : ℝ :=
  (-4 * Real.pi * Real.sin (4 * Real.pi * u) - 16 * Real.pi ^ 2 * Real.cos (4 * Real.pi * u)) /
    (1 + 16 * Real.pi ^ 2)

private noncomputable def ceQ' (u : ℝ) : ℝ :=
  (3 / 4 : ℝ) * ((4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * u) +
      2 * Real.pi * Real.sin (2 * Real.pi * u)) / (1 + 4 * Real.pi ^ 2)) +
    (1 / 4 : ℝ) * ((36 * Real.pi ^ 2 * Real.cos (6 * Real.pi * u) +
      6 * Real.pi * Real.sin (6 * Real.pi * u)) / (1 + 36 * Real.pi ^ 2))

private lemma inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial]; ring

private lemma norm_sq_fin3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]

private lemma abs_coord_le_norm (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i

private lemma abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private lemma pow_mul_exp_neg_le {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    u ^ k * Real.exp (-u) ≤ (k.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hterm : u ^ k / (k.factorial : ℝ) ≤ Real.exp u :=
    (Finset.single_le_sum (f := fun i ↦ u ^ i / (i.factorial : ℝ)) (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (Real.sum_le_exp_of_nonneg hu (k + 1))
  have h1 : u ^ k ≤ Real.exp u * (k.factorial : ℝ) := (div_le_iff₀ hfac).mp hterm
  calc u ^ k * Real.exp (-u) ≤ Real.exp u * (k.factorial : ℝ) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
    _ = (k.factorial : ℝ) * (Real.exp u * Real.exp (-u)) := by ring
    _ = (k.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma hasDerivAt_ceF0 (u : ℝ) : HasDerivAt panocCEF0 (ceF0' u) u := by
  have hl : HasDerivAt (fun t : ℝ ↦ 4 * Real.pi * t) (4 * Real.pi) u := by
    simpa using (hasDerivAt_id u).const_mul (4 * Real.pi)
  have hf := ((((Real.hasDerivAt_cos _).comp u hl).sub
    (((Real.hasDerivAt_sin _).comp u hl).const_mul (4 * Real.pi))).div_const
      (1 + 16 * Real.pi ^ 2)).const_add (1 : ℝ)
  exact (show HasDerivAt panocCEF0 _ u from hf).congr_deriv (by dsimp only [ceF0']; ring)

private lemma ceF0'_sub (u : ℝ) :
    ceF0' u - panocCEF0 u = -2 * (Real.cos (2 * Real.pi * u)) ^ 2 := by
  have hden : 1 + 16 * Real.pi ^ 2 ≠ 0 := by positivity
  have hc : Real.cos (4 * Real.pi * u) = 2 * (Real.cos (2 * Real.pi * u)) ^ 2 - 1 := by
    rw [show 4 * Real.pi * u = 2 * (2 * Real.pi * u) by ring, Real.cos_two_mul]
  dsimp only [ceF0', panocCEF0]; rw [hc]; field_simp [hden]; ring

private lemma hasDerivAt_ceQ (u : ℝ) : HasDerivAt panocCEQ (ceQ' u) u := by
  have hl2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
  have hl6 : HasDerivAt (fun t : ℝ ↦ 6 * Real.pi * t) (6 * Real.pi) u := by
    simpa using (hasDerivAt_id u).const_mul (6 * Real.pi)
  have h1 := ((((Real.hasDerivAt_sin _).comp u hl2).const_mul (2 * Real.pi)).sub
    ((Real.hasDerivAt_cos _).comp u hl2)).div_const (1 + 4 * Real.pi ^ 2) |>.const_mul (3 / 4)
  have h2 := ((((Real.hasDerivAt_sin _).comp u hl6).const_mul (6 * Real.pi)).sub
    ((Real.hasDerivAt_cos _).comp u hl6)).div_const (1 + 36 * Real.pi ^ 2) |>.const_mul (1 / 4)
  exact (show HasDerivAt panocCEQ _ u from h1.add h2).congr_deriv (by dsimp only [ceQ']; ring)

private lemma ceQ'_sub (u : ℝ) : ceQ' u - panocCEQ u = (Real.cos (2 * Real.pi * u)) ^ 3 := by
  have h1 : 1 + 4 * Real.pi ^ 2 ≠ 0 := by positivity
  have h2 : 1 + 36 * Real.pi ^ 2 ≠ 0 := by positivity
  have hc : Real.cos (6 * Real.pi * u) =
      4 * (Real.cos (2 * Real.pi * u)) ^ 3 - 3 * Real.cos (2 * Real.pi * u) := by
    rw [show 6 * Real.pi * u = 3 * (2 * Real.pi * u) by ring, Real.cos_three_mul]
  dsimp only [ceQ', panocCEQ]; rw [hc]; field_simp [h1, h2]; ring

private lemma trig_frac_lt_quarter {c : ℝ} (hc : 6 < c) (a b : ℝ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |c * a - b| / (1 + c ^ 2) < 1 / 4 := by
  have hca : |c * a| ≤ c := by
    simpa only [mul_one] using abs_mul_le (abs_of_pos (by linarith)).le ha
  have hnum : |c * a - b| ≤ c + 1 := (abs_sub _ _).trans (add_le_add hca hb)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; nlinarith

private lemma ceF0_bounds (u : ℝ) : (3 / 4 : ℝ) < panocCEF0 u ∧ panocCEF0 u < 5 / 4 := by
  have hpi := Real.pi_gt_three
  have hfrac : |panocCEF0 u - 1| < 1 / 4 := by
    rw [show panocCEF0 u - 1 = (-(4 * Real.pi * Real.sin (4 * Real.pi * u) -
        Real.cos (4 * Real.pi * u))) / (1 + (4 * Real.pi) ^ 2) by dsimp only [panocCEF0]; ring,
      abs_div, abs_neg, abs_of_pos (by positivity : 0 < 1 + (4 * Real.pi) ^ 2)]
    exact trig_frac_lt_quarter (by linarith) _ _ (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
  rw [abs_lt] at hfrac; exact ⟨by linarith, by linarith⟩

private lemma abs_ceQ_lt_quarter (u : ℝ) : |panocCEQ u| < 1 / 4 := by
  have hpi := Real.pi_gt_three
  have h1 : |(2 * Real.pi * Real.sin (2 * Real.pi * u) - Real.cos (2 * Real.pi * u)) /
      (1 + 4 * Real.pi ^ 2)| < 1 / 4 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + 4 * Real.pi ^ 2)]
    simpa only [show (2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 by ring] using
      trig_frac_lt_quarter (c := 2 * Real.pi) (by linarith) _ _
        (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
  have h2 : |(6 * Real.pi * Real.sin (6 * Real.pi * u) - Real.cos (6 * Real.pi * u)) /
      (1 + 36 * Real.pi ^ 2)| < 1 / 4 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + 36 * Real.pi ^ 2)]
    simpa only [show (6 * Real.pi) ^ 2 = 36 * Real.pi ^ 2 by ring] using
      trig_frac_lt_quarter (c := 6 * Real.pi) (by linarith) _ _
        (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith

private lemma abs_arctan_lt_two (y : ℝ) : |Real.arctan y| < 2 :=
  (Real.abs_arctan_lt_pi_div_two y).trans (by linarith [Real.pi_lt_four])

private lemma panocCEH_bounds_of_pos {x : ℝ} (hx : 0 < x) (y : ℝ) :
    0 ≤ panocCEH x y ∧ panocCEH x y ≤ (3 / 2 : ℝ) * Real.exp (-x⁻¹) := by
  rw [panocCEH_apply, ite_eq_right (not_le.mpr hx)]
  have hF := ceF0_bounds x⁻¹
  have hprod : |(1 / 2 : ℝ) * panocCEQ x⁻¹ * Real.arctan y| < 1 / 4 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [abs_ceQ_lt_quarter x⁻¹, abs_arctan_lt_two y,
      abs_nonneg (panocCEQ x⁻¹), abs_nonneg (Real.arctan y)]
  rw [abs_lt] at hprod
  exact ⟨mul_nonneg (Real.exp_pos _).le (by linarith), by nlinarith [Real.exp_pos (-x⁻¹)]⟩

/-- Nonnegativity `0 ≤ panocCEPhi z` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem panocCEPhi_nonneg (z : EuclideanSpace ℝ (Fin 3)) : 0 ≤ panocCEPhi z := by
  rw [panocCEPhi_apply]
  have hH : 0 ≤ panocCEH (z 0) (z 1) := by
    by_cases hx : z 0 ≤ 0
    · simp [panocCEH_apply, hx]
    · exact (panocCEH_bounds_of_pos (lt_of_not_ge hx) _).1
  positivity

end OneDimAnalytic

/-! ### 3. Smoothness, Exact Gradient, and Global/Local Lipschitz Continuity -/

section GradientAndSmoothness

/-- Explicit first partial derivative `∂₁ H(x, y)` of the planar kernel `panocCEH`. -/
noncomputable def panocCEHx (x y : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else (x⁻¹) ^ 2 * Real.exp (-x⁻¹) * (Real.cos (2 * Real.pi * x⁻¹)) ^ 2 *
    (2 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x⁻¹) * Real.arctan y)

/-- Definitional unfolding of `panocCEHx`. -/
theorem panocCEHx_def :
    panocCEHx = fun x y ↦
      if x ≤ 0 then 0
      else (x⁻¹) ^ 2 * Real.exp (-x⁻¹) * (Real.cos (2 * Real.pi * x⁻¹)) ^ 2 *
        (2 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x⁻¹) * Real.arctan y) := by rfl

/-- Pointwise evaluation of `panocCEHx`. -/
@[simp]
theorem panocCEHx_apply (x y : ℝ) :
    panocCEHx x y =
      if x ≤ 0 then 0
      else (x⁻¹) ^ 2 * Real.exp (-x⁻¹) * (Real.cos (2 * Real.pi * x⁻¹)) ^ 2 *
        (2 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x⁻¹) * Real.arctan y) := by rfl

/-- Explicit second partial derivative `∂₂ H(x, y)` of the planar kernel `panocCEH`. -/
noncomputable def panocCEHy (x y : ℝ) : ℝ :=
  if x ≤ 0 then 0 else -(1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ x⁻¹ / (1 + y ^ 2)

/-- Definitional unfolding of `panocCEHy`. -/
theorem panocCEHy_def :
    panocCEHy = fun x y ↦
      if x ≤ 0 then 0 else -(1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ x⁻¹ / (1 + y ^ 2) := by rfl

/-- Pointwise evaluation of `panocCEHy`. -/
@[simp]
theorem panocCEHy_apply (x y : ℝ) :
    panocCEHy x y =
      if x ≤ 0 then 0 else -(1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ x⁻¹ / (1 + y ^ 2) := by rfl

private noncomputable def panocCEH3 (z : EuclideanSpace ℝ (Fin 3)) : ℝ := panocCEH (z 0) (z 1)

private noncomputable def ceHGrad3 (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  mkZ (panocCEHx (z 0) (z 1)) (panocCEHy (z 0) (z 1)) 0

/-- Explicit gradient vector field `∇φ(z)` of `panocCEPhi` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def panocCEGrad (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  mkZ (panocCEHx (z 0) (z 1)) (panocCEHy (z 0) (z 1) + (z 2) ^ 2 * z 1) (z 2 * (z 1) ^ 2)

/-- Definitional unfolding of `panocCEGrad`. -/
theorem panocCEGrad_def :
    panocCEGrad = fun z : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 ![panocCEHx (z 0) (z 1), panocCEHy (z 0) (z 1) + (z 2) ^ 2 * z 1,
        z 2 * (z 1) ^ 2] := by rfl

/-- Pointwise coordinate formula for `panocCEGrad`. -/
@[simp]
theorem panocCEGrad_apply (z : EuclideanSpace ℝ (Fin 3)) :
    panocCEGrad z =
      WithLp.toLp 2 ![panocCEHx (z 0) (z 1), panocCEHy (z 0) (z 1) + (z 2) ^ 2 * z 1,
        z 2 * (z 1) ^ 2] := by rfl

private lemma ceHx_factor_bounds (u y : ℝ) :
    1 < 2 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * u) * Real.arctan y ∧
      2 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * u) * Real.arctan y < 3 := by
  have hp : |(1 / 2 : ℝ) * Real.cos (2 * Real.pi * u) * Real.arctan y| < 1 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [Real.abs_cos_le_one (2 * Real.pi * u), abs_arctan_lt_two y,
      abs_nonneg (Real.cos (2 * Real.pi * u)), abs_nonneg (Real.arctan y)]
  rw [abs_lt] at hp; exact ⟨by linarith, by linarith⟩

/-- `panocCEHx x y` is everywhere nonnegative. -/
theorem panocCEHx_nonneg (x y : ℝ) : 0 ≤ panocCEHx x y := by
  rw [panocCEHx_apply]; split_ifs with hx
  · exact le_rfl
  · have := (ceHx_factor_bounds x⁻¹ y).1; positivity

/-- Explicit positive lower bound on `panocCEHx x y` for `0 < x`. -/
theorem panocCEHx_lower_of_pos {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (x⁻¹) ^ 2 * Real.exp (-x⁻¹) * (Real.cos (2 * Real.pi * x⁻¹)) ^ 2 ≤ panocCEHx x y := by
  rw [panocCEHx_apply, ite_eq_right (not_le.mpr hx)]
  have : 0 ≤ (x⁻¹) ^ 2 * Real.exp (-x⁻¹) * (Real.cos (2 * Real.pi * x⁻¹)) ^ 2 := by positivity
  nlinarith [(ceHx_factor_bounds x⁻¹ y).1]

/-- Decay bound `|panocCEHy x y| ≤ (1 / 8) / (1 + y²)`. -/
theorem abs_panocCEHy_le_div (x y : ℝ) : |panocCEHy x y| ≤ (1 / 8 : ℝ) / (1 + y ^ 2) := by
  rw [panocCEHy_apply]; split_ifs with hx
  · rw [abs_zero]; positivity
  · have hxpos : 0 < x := lt_of_not_ge hx
    have hexp : Real.exp (-x⁻¹) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := inv_pos.mpr hxpos; linarith)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + y ^ 2), abs_mul, abs_mul,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [abs_ceQ_lt_quarter x⁻¹, abs_nonneg (panocCEQ x⁻¹), Real.exp_pos (-x⁻¹)]

/-- Uniform upper bound `|panocCEHy x y| ≤ 1 / 8`. -/
theorem abs_panocCEHy_le_one_div_eight (x y : ℝ) : |panocCEHy x y| ≤ 1 / 8 :=
  (abs_panocCEHy_le_div x y).trans (div_le_self (by norm_num) (by nlinarith))

private lemma abs_ceHx_le_mul_x {x : ℝ} (hx : 0 < x) (y : ℝ) : |panocCEHx x y| ≤ 18 * x := by
  rw [abs_of_nonneg (panocCEHx_nonneg x y), panocCEHx_apply, ite_eq_right (not_le.mpr hx)]
  have h3 : (x⁻¹) ^ 3 * Real.exp (-x⁻¹) ≤ 6 := by
    simpa [Nat.factorial] using pow_mul_exp_neg_le (inv_pos.mpr hx).le 3
  have ha : (x⁻¹) ^ 2 * Real.exp (-x⁻¹) ≤ 6 * x := by
    rw [show (x⁻¹) ^ 2 * Real.exp (-x⁻¹) = x * ((x⁻¹) ^ 3 * Real.exp (-x⁻¹)) by field_simp [hx.ne']]
    nlinarith
  have h1 : (x⁻¹) ^ 2 * Real.exp (-x⁻¹) * (Real.cos (2 * Real.pi * x⁻¹)) ^ 2 ≤ 6 * x := by
    nlinarith [Real.cos_sq_le_one (2 * Real.pi * x⁻¹),
      show 0 ≤ (x⁻¹) ^ 2 * Real.exp (-x⁻¹) by positivity]
  have : 0 ≤ (x⁻¹) ^ 2 * Real.exp (-x⁻¹) * (Real.cos (2 * Real.pi * x⁻¹)) ^ 2 := by positivity
  nlinarith [(ceHx_factor_bounds x⁻¹ y).2]

private lemma abs_ceHy_le_mul_x {x : ℝ} (hx : 0 < x) (y : ℝ) : |panocCEHy x y| ≤ x := by
  rw [panocCEHy_apply, ite_eq_right (not_le.mpr hx)]
  have h1 : x⁻¹ * Real.exp (-x⁻¹) ≤ 1 := by
    simpa [Nat.factorial] using pow_mul_exp_neg_le (inv_pos.mpr hx).le 1
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + y ^ 2), abs_mul, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _)]
  refine (div_le_self (by positivity) (by nlinarith : (1 : ℝ) ≤ 1 + y ^ 2)).trans ?_
  have hex : Real.exp (-x⁻¹) ≤ x := by
    rw [show Real.exp (-x⁻¹) = x * (x⁻¹ * Real.exp (-x⁻¹)) by field_simp [hx.ne']]; nlinarith
  nlinarith [abs_ceQ_lt_quarter x⁻¹, abs_nonneg (panocCEQ x⁻¹), Real.exp_pos (-x⁻¹)]

private lemma lipschitz_of_zero_nonpos {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hzero : ∀ x ≤ 0, f x = 0) (hle : ∀ x > 0, |f x| ≤ M * x)
    (hderiv : ∀ x > 0, ∃ f', HasDerivAt f f' x ∧ |f'| ≤ M) :
    ∀ x₁ x₂ : ℝ, |f x₁ - f x₂| ≤ M * |x₁ - x₂| := by
  have hord : ∀ x₁ x₂ : ℝ, x₁ ≤ x₂ → |f x₁ - f x₂| ≤ M * (x₂ - x₁) := fun x₁ x₂ hle12 ↦ by
    by_cases h2 : x₂ ≤ 0
    · rw [hzero x₁ (hle12.trans h2), hzero x₂ h2, sub_self, abs_zero]
      exact mul_nonneg hM (sub_nonneg.mpr hle12)
    · push Not at h2
      by_cases h1 : x₁ ≤ 0
      · rw [hzero x₁ h1, zero_sub, abs_neg]
        exact (hle x₂ h2).trans (mul_le_mul_of_nonneg_left (by linarith) hM)
      · push Not at h1
        have hmv := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
          (fun x hx ↦ let ⟨_, hd, _⟩ := hderiv x hx; hd.differentiableAt)
          (fun x hx ↦ by rcases hderiv x hx with ⟨_, hd, hb⟩; rwa [hd.deriv, Real.norm_eq_abs])
          h1 h2
        rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hle12)] at hmv
  intro x₁ x₂
  rcases le_total x₁ x₂ with h | h
  · rw [abs_sub_comm x₁ x₂, abs_of_nonneg (sub_nonneg.mpr h)]; exact hord x₁ x₂ h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (f x₁) (f x₂)]; exact hord x₂ x₁ h

private lemma hasDerivAt_exp_neg (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
  simpa only [Function.comp_def, mul_neg_one] using
    (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)

private lemma abs_cos_pow_le_one (θ : ℝ) (k : ℕ) : |(Real.cos θ) ^ k| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)

private lemma hasDerivAt_ceHx_x {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun t ↦ panocCEHx t y) d x ∧ |d| ≤ 1500 := by
  set u : ℝ := x⁻¹
  have hu : 0 < u := inv_pos.mpr hx
  let p : ℝ → ℝ := fun v ↦
    2 * (Real.cos (2 * Real.pi * v)) ^ 2 +
      (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * v)) ^ 3 * Real.arctan y
  let p' : ℝ → ℝ := fun v ↦
    -8 * Real.pi * Real.cos (2 * Real.pi * v) * Real.sin (2 * Real.pi * v) -
      3 * Real.pi * (Real.cos (2 * Real.pi * v)) ^ 2 * Real.sin (2 * Real.pi * v) * Real.arctan y
  have hp_d : HasDerivAt p (p' u) u := by
    have hcos := (Real.hasDerivAt_cos _).comp u
      (by simpa using (hasDerivAt_id u).const_mul (2 * Real.pi) :
        HasDerivAt (fun v : ℝ ↦ 2 * Real.pi * v) (2 * Real.pi) u)
    exact (((hcos.pow 2).const_mul (2 : ℝ)).add
      (((hcos.pow 3).const_mul (1 / 2 : ℝ)).mul_const (Real.arctan y))).congr_deriv
      (by dsimp only [Function.comp_def, p']; ring)
  have hg_d : HasDerivAt (fun v ↦ v ^ 2 * Real.exp (-v) * p v)
      (((2 * u - u ^ 2) * Real.exp (-u)) * p u + u ^ 2 * Real.exp (-u) * p' u) u :=
    ((((by simpa using hasDerivAt_pow 2 u : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u).mul
      (hasDerivAt_exp_neg u)).mul hp_d).congr_deriv (by dsimp only [Pi.mul_apply]; ring))
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-u ^ 2) x := by
    simpa [u, sq] using hasDerivAt_inv hx.ne'
  have hev : (fun t ↦ panocCEHx t y) =ᶠ[𝓝 x] (fun t ↦ (t⁻¹) ^ 2 * Real.exp (-t⁻¹) * p t⁻¹) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [panocCEHx_apply, ite_eq_right (not_le.mpr ht)]; dsimp only [p]; ring
  refine ⟨_, (hg_d.comp x hinv).congr_of_eventuallyEq hev, ?_⟩
  have hc := Real.abs_cos_le_one (2 * Real.pi * u)
  have hs := Real.abs_sin_le_one (2 * Real.pi * u)
  have ha := (abs_arctan_lt_two y).le
  have hpi := Real.pi_lt_four
  have hp_bd : |p u| ≤ 3 := (abs_add_le _ _).trans (by
    have h1 : |2 * (Real.cos (2 * Real.pi * u)) ^ 2| ≤ 2 := by
      simpa using abs_mul_le (abs_of_pos two_pos).le (abs_cos_pow_le_one (2 * Real.pi * u) 2)
    have h2 : |(1 / 2 : ℝ) * (Real.cos (2 * Real.pi * u)) ^ 3 * Real.arctan y| ≤ 1 := by
      simpa using abs_mul_le (abs_mul_le (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).le
        (abs_cos_pow_le_one (2 * Real.pi * u) 3)) ha
    linarith)
  have hp'_bd : |p' u| ≤ 56 := (abs_sub _ _).trans (by
    have h8 : |-8 * Real.pi| ≤ 32 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos Real.pi_pos]
      linarith
    have h3p : |3 * Real.pi| ≤ 12 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos Real.pi_pos]; linarith
    have h1 := abs_mul_le (abs_mul_le h8 hc) hs
    have h2 := abs_mul_le
      (abs_mul_le (abs_mul_le h3p (abs_cos_pow_le_one (2 * Real.pi * u) 2)) hs) ha
    linarith)
  have hu3 : |u ^ 3 * Real.exp (-u)| ≤ 6 := by
    rw [abs_of_pos (by positivity)]; simpa [Nat.factorial] using pow_mul_exp_neg_le hu.le 3
  have hu4 : |u ^ 4 * Real.exp (-u)| ≤ 24 := by
    rw [abs_of_pos (by positivity)]; simpa [Nat.factorial] using pow_mul_exp_neg_le hu.le 4
  rw [show (((2 * u - u ^ 2) * Real.exp (-u)) * p u + u ^ 2 * Real.exp (-u) * p' u) * (-u ^ 2) =
    -(2 * ((u ^ 3 * Real.exp (-u)) * p u)) + (u ^ 4 * Real.exp (-u)) * p u -
      (u ^ 4 * Real.exp (-u)) * p' u by ring]
  have t1 : |-(2 * ((u ^ 3 * Real.exp (-u)) * p u))| ≤ 36 := by
    rw [abs_neg]
    exact (abs_mul_le (abs_of_pos two_pos).le (abs_mul_le hu3 hp_bd)).trans (by norm_num)
  have t2 : |(u ^ 4 * Real.exp (-u)) * p u| ≤ 72 := (abs_mul_le hu4 hp_bd).trans (by norm_num)
  have t3 : |(u ^ 4 * Real.exp (-u)) * p' u| ≤ 1344 := (abs_mul_le hu4 hp'_bd).trans (by norm_num)
  exact ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans (by linarith)

private lemma hasDerivAt_ceHy_x {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun t ↦ panocCEHy t y) d x ∧ |d| ≤ 1 := by
  set u : ℝ := x⁻¹
  have hu : 0 < u := inv_pos.mpr hx
  have hprod := ((hasDerivAt_exp_neg u).mul (hasDerivAt_ceQ u)).const_mul
    (-(1 / 2 : ℝ) / (1 + y ^ 2))
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-u ^ 2) x := by
    simpa [u, sq] using hasDerivAt_inv hx.ne'
  have hev : (fun t ↦ panocCEHy t y) =ᶠ[𝓝 x]
      (fun t ↦ -(1 / 2 : ℝ) / (1 + y ^ 2) * (Real.exp (-t⁻¹) * panocCEQ t⁻¹)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [panocCEHy_apply, ite_eq_right (not_le.mpr ht)]; ring
  have hd_eq : (-(1 / 2 : ℝ) / (1 + y ^ 2) *
      (-Real.exp (-u) * panocCEQ u + Real.exp (-u) * ceQ' u)) * (-u ^ 2) =
      (1 / 2 : ℝ) * (u ^ 2 * Real.exp (-u)) * (Real.cos (2 * Real.pi * u)) ^ 3 / (1 + y ^ 2) := by
    rw [show ceQ' u = panocCEQ u + (Real.cos (2 * Real.pi * u)) ^ 3 by linarith [ceQ'_sub u]]; ring
  refine ⟨_, ((hprod.comp x hinv).congr_of_eventuallyEq hev).congr_deriv hd_eq, ?_⟩
  have hu2 : |u ^ 2 * Real.exp (-u)| ≤ 2 := by
    rw [abs_of_pos (by positivity)]; simpa [Nat.factorial] using pow_mul_exp_neg_le hu.le 2
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + y ^ 2)]
  refine (div_le_self (abs_nonneg _) (by nlinarith : (1 : ℝ) ≤ 1 + y ^ 2)).trans ?_
  simpa using abs_mul_le (abs_mul_le (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).le hu2)
    (abs_cos_pow_le_one (2 * Real.pi * u) 3)

private lemma abs_arctan_sub_le (y₁ y₂ : ℝ) : |Real.arctan y₁ - Real.arctan y₂| ≤ |y₁ - y₂| := by
  have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ (Real.hasDerivAt_arctan y).differentiableAt)
    (fun y _ ↦ by
      rw [(Real.hasDerivAt_arctan y).deriv, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith) (by positivity))
    (Set.mem_univ y₂) (Set.mem_univ y₁)
  simpa only [Real.norm_eq_abs, one_mul] using hmv

private lemma ceHx_lip_y (x y₁ y₂ : ℝ) : |panocCEHx x y₁ - panocCEHx x y₂| ≤ |y₁ - y₂| := by
  by_cases hx : x ≤ 0
  · simp [panocCEHx_apply, hx]
  · push Not at hx
    rw [show panocCEHx x y₁ - panocCEHx x y₂ = (1 / 2 : ℝ) * ((x⁻¹) ^ 2 * Real.exp (-x⁻¹)) *
        (Real.cos (2 * Real.pi * x⁻¹)) ^ 3 * (Real.arctan y₁ - Real.arctan y₂) by
      rw [panocCEHx_apply, panocCEHx_apply, ite_eq_right (not_le.mpr hx),
        ite_eq_right (not_le.mpr hx)]; ring]
    have hu2 : |(x⁻¹) ^ 2 * Real.exp (-x⁻¹)| ≤ 2 := by
      rw [abs_of_pos (by positivity)]
      simpa [Nat.factorial] using pow_mul_exp_neg_le (inv_pos.mpr hx).le 2
    simpa using abs_mul_le (abs_mul_le (abs_mul_le
      (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).le hu2) (abs_cos_pow_le_one _ 3))
      (abs_arctan_sub_le y₁ y₂)

private lemma ceHy_lip_y (x y₁ y₂ : ℝ) : |panocCEHy x y₁ - panocCEHy x y₂| ≤ |y₁ - y₂| := by
  by_cases hx : x ≤ 0
  · simp [panocCEHy_apply, hx]
  · push Not at hx
    have hd1 : 0 < 1 + y₁ ^ 2 := by positivity
    have hd2 : 0 < 1 + y₂ ^ 2 := by positivity
    rw [show panocCEHy x y₁ - panocCEHy x y₂ = (-(1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ x⁻¹) *
        ((y₂ + y₁) / ((1 + y₁ ^ 2) * (1 + y₂ ^ 2)) * (y₂ - y₁)) by
      rw [panocCEHy_apply, panocCEHy_apply, ite_eq_right (not_le.mpr hx),
        ite_eq_right (not_le.mpr hx)]
      field_simp [hd1.ne', hd2.ne']; ring]
    have hc : |-(1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ x⁻¹| ≤ 1 / 2 := by
      have hexp : Real.exp (-x⁻¹) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := inv_pos.mpr hx; linarith)
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (Real.exp_pos _)]
      nlinarith [abs_ceQ_lt_quarter x⁻¹, abs_nonneg (panocCEQ x⁻¹), Real.exp_pos (-x⁻¹)]
    have hrat : |(y₂ + y₁) / ((1 + y₁ ^ 2) * (1 + y₂ ^ 2))| ≤ 2 := by
      rw [abs_div, abs_of_pos (mul_pos hd1 hd2), div_le_iff₀ (mul_pos hd1 hd2)]
      have h1 : |y₁| ≤ 1 + y₁ ^ 2 := by nlinarith [sq_nonneg (|y₁| - 1), sq_abs y₁]
      have h2 : |y₂| ≤ 1 + y₂ ^ 2 := by nlinarith [sq_nonneg (|y₂| - 1), sq_abs y₂]
      exact (abs_add_le _ _).trans (by nlinarith)
    rw [abs_sub_comm y₁ y₂]; simpa using abs_mul_le hc (abs_mul_le hrat le_rfl)

/-- Global `1500`-Lipschitz bound for `x ↦ panocCEHx x y`. -/
theorem panocCEHx_lip_x (y x₁ x₂ : ℝ) : |panocCEHx x₁ y - panocCEHx x₂ y| ≤ 1500 * |x₁ - x₂| :=
  lipschitz_of_zero_nonpos (by norm_num) (fun x hx ↦ by simp [panocCEHx_apply, hx])
    (fun x hx ↦ (abs_ceHx_le_mul_x hx y).trans (by linarith))
    (fun x hx ↦ hasDerivAt_ceHx_x hx y) x₁ x₂

private lemma ceHy_lip_x (y x₁ x₂ : ℝ) : |panocCEHy x₁ y - panocCEHy x₂ y| ≤ |x₁ - x₂| := by
  simpa only [one_mul] using
    lipschitz_of_zero_nonpos zero_le_one (fun x hx ↦ by simp [panocCEHy_apply, hx])
      (fun x hx ↦ by simpa using abs_ceHy_le_mul_x hx y)
      (fun x hx ↦ hasDerivAt_ceHy_x hx y) x₁ x₂

private lemma ceHGrad3_lipschitz (z₁ z₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖ceHGrad3 z₁ - ceHGrad3 z₂‖ ≤ 3000 * ‖z₁ - z₂‖ := by
  have hx : |panocCEHx (z₁ 0) (z₁ 1) - panocCEHx (z₂ 0) (z₂ 1)| ≤
      1500 * |z₁ 0 - z₂ 0| + |z₁ 1 - z₂ 1| :=
    (abs_sub_le _ (panocCEHx (z₂ 0) (z₁ 1)) _).trans
      (add_le_add (panocCEHx_lip_x _ _ _) (ceHx_lip_y _ _ _))
  have hy : |panocCEHy (z₁ 0) (z₁ 1) - panocCEHy (z₂ 0) (z₂ 1)| ≤
      |z₁ 0 - z₂ 0| + |z₁ 1 - z₂ 1| :=
    (abs_sub_le _ (panocCEHy (z₂ 0) (z₁ 1)) _).trans
      (add_le_add (ceHy_lip_x _ _ _) (ceHy_lip_y _ _ _))
  have hsq : ‖ceHGrad3 z₁ - ceHGrad3 z₂‖ ^ 2 ≤ (3000 * ‖z₁ - z₂‖) ^ 2 := by
    rw [mul_pow, norm_sq_fin3, norm_sq_fin3]
    change (panocCEHx (z₁ 0) (z₁ 1) - panocCEHx (z₂ 0) (z₂ 1)) ^ 2 +
        (panocCEHy (z₁ 0) (z₁ 1) - panocCEHy (z₂ 0) (z₂ 1)) ^ 2 + ((0 : ℝ) - 0) ^ 2 ≤
      3000 ^ 2 * ((z₁ 0 - z₂ 0) ^ 2 + (z₁ 1 - z₂ 1) ^ 2 + (z₁ 2 - z₂ 2) ^ 2)
    have hxsq : (panocCEHx (z₁ 0) (z₁ 1) - panocCEHx (z₂ 0) (z₂ 1)) ^ 2 ≤
        (1500 * |z₁ 0 - z₂ 0| + |z₁ 1 - z₂ 1|) ^ 2 := by
      rw [← sq_abs (panocCEHx (z₁ 0) (z₁ 1) - panocCEHx (z₂ 0) (z₂ 1))]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hysq : (panocCEHy (z₁ 0) (z₁ 1) - panocCEHy (z₂ 0) (z₂ 1)) ^ 2 ≤
        (|z₁ 0 - z₂ 0| + |z₁ 1 - z₂ 1|) ^ 2 := by
      rw [← sq_abs (panocCEHy (z₁ 0) (z₁ 1) - panocCEHy (z₂ 0) (z₂ 1))]
      exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    nlinarith [sq_abs (z₁ 0 - z₂ 0), sq_abs (z₁ 1 - z₂ 1), sq_nonneg (z₁ 2 - z₂ 2),
      sq_nonneg (1500 * |z₁ 0 - z₂ 0| - |z₁ 1 - z₂ 1|), sq_nonneg (|z₁ 0 - z₂ 0| - |z₁ 1 - z₂ 1|)]
  nlinarith [norm_nonneg (ceHGrad3 z₁ - ceHGrad3 z₂), norm_nonneg (z₁ - z₂)]

private lemma hasFDerivAt_panocCEH3 (z : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt panocCEH3 (innerSL ℝ (ceHGrad3 z)) z := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  rcases lt_trichotomy (z 0) 0 with hzlt | hzeq | hzgt
  · have hev : panocCEH3 =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt p0.continuous continuous_const).mem_nhds hzlt] with w hw
      have hw' : w 0 < 0 := hw
      dsimp only [panocCEH3]; rw [panocCEH_apply, ite_eq_left hw'.le]
    rw [show innerSL ℝ (ceHGrad3 z) = 0 by
      ext v; simp [inner_fin3, ceHGrad3, panocCEHx_apply, panocCEHy_apply, ite_eq_left hzlt.le]]
    exact (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev
  · rw [show innerSL ℝ (ceHGrad3 z) = 0 by
      ext v; simp [inner_fin3, ceHGrad3, panocCEHx_apply, panocCEHy_apply, ite_eq_left hzeq.le],
      hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    have hval0 : panocCEH3 z = 0 := by
      dsimp only [panocCEH3]; rw [panocCEH_apply, ite_eq_left hzeq.le]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3))
      (div_pos hc (by norm_num : (0 : ℝ) < 3))] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    simp only [hval0, sub_zero, zero_apply, Real.norm_eq_abs]
    dsimp only [panocCEH3]; rw [show (z + h) 0 = h 0 by change z 0 + h 0 = h 0; rw [hzeq, zero_add]]
    by_cases hh0 : h 0 ≤ 0
    · rw [panocCEH_apply, ite_eq_left hh0, abs_zero]; exact mul_nonneg hc.le (norm_nonneg h)
    · push Not at hh0
      have hb := panocCEH_bounds_of_pos hh0 ((z + h) 1)
      have h2 : ((h 0)⁻¹) ^ 2 * Real.exp (-(h 0)⁻¹) ≤ 2 := by
        simpa [Nat.factorial] using pow_mul_exp_neg_le (inv_pos.mpr hh0).le 2
      have hsq : (h 0) ^ 2 ≤ ‖h‖ ^ 2 := by
        rw [← sq_abs (h 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm h 0) 2
      have hc3 : 3 * ‖h‖ ≤ c := by linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hh]
      rw [abs_of_nonneg hb.1]
      calc panocCEH (h 0) ((z + h) 1) ≤ (3 / 2 : ℝ) * Real.exp (-(h 0)⁻¹) := hb.2
        _ ≤ 3 * ‖h‖ ^ 2 := by
            rw [show Real.exp (-(h 0)⁻¹) = (h 0) ^ 2 * (((h 0)⁻¹) ^ 2 * Real.exp (-(h 0)⁻¹)) by
              field_simp [hh0.ne']]; nlinarith
        _ ≤ c * ‖h‖ := by nlinarith [norm_nonneg h]
  · set u : ℝ := (z 0)⁻¹
    have hu_fd := ((hasDerivAt_inv (x := p0 z) hzgt.ne').congr_deriv
      (by change -((z 0) ^ 2)⁻¹ = -u ^ 2; rw [inv_pow])).comp_hasFDerivAt z
      (p0.hasFDerivAt (x := z))
    have hprod_fd := ((hasDerivAt_exp_neg u).comp_hasFDerivAt z hu_fd).mul
      (((hasDerivAt_ceF0 u).comp_hasFDerivAt z hu_fd).sub
        ((((hasDerivAt_ceQ u).comp_hasFDerivAt z hu_fd).const_mul (1 / 2 : ℝ)).mul
          ((Real.hasDerivAt_arctan (p1 z)).comp_hasFDerivAt z (p1.hasFDerivAt (x := z)))))
    have hev : panocCEH3 =ᶠ[𝓝 z] fun w ↦ Real.exp (-(p0 w)⁻¹) *
        (panocCEF0 (p0 w)⁻¹ - (1 / 2 : ℝ) * panocCEQ (p0 w)⁻¹ * Real.arctan (p1 w)) := by
      filter_upwards [(isOpen_lt continuous_const p0.continuous).mem_nhds hzgt] with w hw
      have hw' : 0 < w 0 := hw
      dsimp only [panocCEH3]; rw [panocCEH_apply, ite_eq_right (not_le.mpr hw')]; rfl
    refine (hprod_fd.congr_of_eventuallyEq hev).congr_fderiv ?_
    ext v
    simp only [innerSL_apply_apply, inner_fin3, ceHGrad3, panocCEHx_apply, panocCEHy_apply,
      ite_eq_right (not_le.mpr hzgt), FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    change Real.exp (-u) * (ceF0' u * (-u ^ 2 * v 0) -
        ((1 / 2 : ℝ) * panocCEQ u * (1 / (1 + (z 1) ^ 2) * v 1) +
          Real.arctan (z 1) * ((1 / 2 : ℝ) * (ceQ' u * (-u ^ 2 * v 0))))) +
      (panocCEF0 u - (1 / 2 : ℝ) * panocCEQ u * Real.arctan (z 1)) *
        (-Real.exp (-u) * (-u ^ 2 * v 0)) =
      u ^ 2 * Real.exp (-u) * (Real.cos (2 * Real.pi * u)) ^ 2 *
          (2 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * u) * Real.arctan (z 1)) * v 0 +
        -(1 / 2 : ℝ) * Real.exp (-u) * panocCEQ u / (1 + (z 1) ^ 2) * v 1 + 0 * v 2
    rw [show ceF0' u = panocCEF0 u - 2 * (Real.cos (2 * Real.pi * u)) ^ 2 by linarith [ceF0'_sub u],
      show ceQ' u = panocCEQ u + (Real.cos (2 * Real.pi * u)) ^ 3 by linarith [ceQ'_sub u]]
    ring

private lemma hasLipschitzGrad_panocCEH3 : TauCeti.HasLipschitzGrad 3000 panocCEH3 ceHGrad3 :=
  ⟨by norm_num, hasFDerivAt_panocCEH3, ceHGrad3_lipschitz⟩

private lemma hasGradientAt_panocCEPhi (z : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt panocCEPhi (panocCEGrad z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hpoly := (((p2.hasFDerivAt (x := z)).pow 2).const_mul (1 / 2 : ℝ)).mul
    ((p1.hasFDerivAt (x := z)).pow 2)
  refine ((hasFDerivAt_panocCEH3 z).add hpoly).congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_fin3, panocCEGrad_apply, ceHGrad3,
    FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  change panocCEHx (z 0) (z 1) * v 0 + panocCEHy (z 0) (z 1) * v 1 + 0 * v 2 +
      ((1 / 2 : ℝ) * (z 2) ^ 2 * (2 * (z 1) ^ (2 - 1) * v 1) +
        (z 1) ^ 2 * ((1 / 2 : ℝ) * (2 * (z 2) ^ (2 - 1) * v 2))) =
    panocCEHx (z 0) (z 1) * v 0 + (panocCEHy (z 0) (z 1) + (z 2) ^ 2 * z 1) * v 1 +
      (z 2 * (z 1) ^ 2) * v 2
  ring

/-- Exact formula `gradient panocCEPhi z = panocCEGrad z`. -/
theorem gradient_panocCEPhi_eq (z : EuclideanSpace ℝ (Fin 3)) :
    gradient panocCEPhi z = panocCEGrad z :=
  (hasGradientAt_panocCEPhi z).gradient

/-- Planar quadratic descent inequality for `panocCEPhi` along the `z 2 = 0` plane. -/
theorem panocCEPhi_plane_descent {z w : EuclideanSpace ℝ (Fin 3)} (hz2 : z 2 = 0) (hw2 : w 2 = 0) :
    panocCEPhi w ≤ panocCEPhi z + ⟪gradient panocCEPhi z, w - z⟫ + 1500 * ‖w - z‖ ^ 2 := by
  have h := hasLipschitzGrad_panocCEH3.apply_le_add_inner_add_div_norm_sq z w
  have hg : gradient panocCEPhi z = ceHGrad3 z := by
    rw [gradient_panocCEPhi_eq]; ext i; fin_cases i <;> simp [panocCEGrad_apply, ceHGrad3, hz2]
  rw [hg]; dsimp only [panocCEH3] at h
  rw [panocCEPhi_apply, panocCEPhi_apply, hz2, hw2]; linarith

/-- The gradient of `panocCEPhi` is locally Lipschitz continuous on `EuclideanSpace ℝ (Fin 3)`
(`ass:phi`). -/
theorem locallyLipschitz_gradient_panocCEPhi : LocallyLipschitz (gradient panocCEPhi) := by
  have heq : gradient panocCEPhi = fun z : EuclideanSpace ℝ (Fin 3) ↦
      ceHGrad3 z + (((z 2) ^ 2 * z 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (z 2 * (z 1) ^ 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    ext z i
    rw [gradient_panocCEPhi_eq]
    fin_cases i <;> simp [panocCEGrad_apply, ceHGrad3, EuclideanSpace.single]
  rw [heq]
  have hH : LocallyLipschitz ceHGrad3 :=
    (LipschitzWith.of_dist_le_mul (K := (3000 : ℝ≥0)) fun z₁ z₂ ↦ by
      simpa only [dist_eq_norm, NNReal.coe_ofNat] using ceHGrad3_lipschitz z₁ z₂).locallyLipschitz
  have hp1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have hp2 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hP : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) ↦
      ((z 2) ^ 2 * z 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (z 2 * (z 1) ^ 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) :=
    (((hp2.pow 2).mul hp1).smul contDiff_const).add ((hp2.mul (hp1.pow 2)).smul contDiff_const)
  intro x
  rcases hH x with ⟨K₁, t₁, ht₁, hl₁⟩; rcases hP.locallyLipschitz x with ⟨K₂, t₂, ht₂, hl₂⟩
  refine ⟨K₁ + K₂, t₁ ∩ t₂, Filter.inter_mem ht₁ ht₂, fun a ha b hb ↦ ?_⟩
  have h1e := hl₁ ha.1 hb.1; have h2e := hl₂ ha.2 hb.2
  rw [edist_dist, edist_dist] at h1e h2e
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h1e
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h2e
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal dist_nonneg] at h1 h2
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((dist_add_add_le _ _ _ _).trans ?_); push_cast; linarith

/-- `panocCEPhi` is continuously differentiable (`C¹`) on `EuclideanSpace ℝ (Fin 3)` (`ass:phi`). -/
theorem contDiff_one_panocCEPhi : ContDiff ℝ 1 panocCEPhi := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z ↦ (hasGradientAt_panocCEPhi z).hasFDerivAt.differentiableAt, ?_⟩
  have hfd : fderiv ℝ panocCEPhi = fun z ↦ innerSL ℝ (gradient panocCEPhi z) := by
    ext z v; rw [gradient_panocCEPhi_eq, (hasGradientAt_panocCEPhi z).hasFDerivAt.fderiv]; rfl
  rw [hfd]; exact (innerSL ℝ).continuous.comp locallyLipschitz_gradient_panocCEPhi.continuous

end GradientAndSmoothness

end Papers.arxiv_2203_05276
