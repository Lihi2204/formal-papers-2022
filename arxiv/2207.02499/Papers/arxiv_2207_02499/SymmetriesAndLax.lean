module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Caso-Huerta, Antonio Degasperis,
   Priscila Leal da Silva, Sara Lombardo, Matteo Sommacal, "Periodic and solitary wave solutions
   of the long wave-short wave Yajima-Oikawa-Newell model", arXiv:2207.02499 (v1),
   https://arxiv.org/abs/2207.02499v1, DOI: https://doi.org/10.3390/fluids7070227. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2207_02499.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Model Reductions, Lax Pair Compatibility, and Symmetries of the YON Model

Formalizes Section 1 of `arXiv:2207.02499v1`: reductions to `(YO)` and `(N)`, the `3 × 3` Lax
pair and zero-curvature compatibility equivalence, and Lie point symmetries with the `α → 0` limit.

## Main declarations

- Reductions: `isYOSolveAt_iff_isYONSolveAt`, `isYOSolve_iff_isYONSolve`,
  `isNewellSolveAt_iff_isYONSolveAt`, `isNewellSolve_iff_isYONSolve`.
- Lax pair: `yonX1`, `yonT2`, `yonX0`, `yonT1`, `yonT0`, `yonX`, `yonT`, `yonLaxCompat`,
  `yonLaxCompat_eq`, `isYONSolveAt_iff_laxCompat`, `isYONSolveAt_iff_laxCompat_zero`.
- Symmetries: `IsYONSolveAt.translate_space`, `IsYONSolveAt.translate_time`,
  `IsYONSolveAt.rotate`, `yonScaleS`, `yonScaleL`, `IsYONSolveAt.yonScale`, `yonShiftS`,
  `yonShiftL`, `tendsto_yonScaleS_nhdsNE_zero`, `tendsto_yonScaleL_nhdsNE_zero`,
  `IsYONSolveAt.yonShift_zero`, `IsYOSolveAt.yonShift`, `yonZeroScaleS`, `yonZeroScaleL`,
  `IsYONSolveAt.yonZeroScale`, `yonBetaZeroScaleS`, `yonBetaZeroScaleL`,
  `IsYONSolveAt.yonBetaZeroScale`, `IsNewellSolveAt.scale`.

## Source correspondence

- `YON_fluids_arXiv.tex` (`arXiv:2207.02499v1`, Section 1): `\eqref{YO}`, `\eqref{N}`,
  `\eqref{YON}` (`:78-95`), `\eqref{laxpair}`–`\eqref{T0}` (`:112-153`), symmetries (`:173-188`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_02499

open Filter Topology
open Complex (I)

/-! ### Private derivative and differentiability helpers -/

private lemma differentiableAt_comp_mul_left_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a : ℝ} (ha : a ≠ 0) {x : ℝ} :
    DifferentiableAt ℝ (fun u ↦ f (a * u)) x ↔ DifferentiableAt ℝ f (a * x) :=
  ⟨fun h ↦ by simpa [Function.comp_def, mul_inv_cancel_left₀ ha] using (h.hasDerivAt.scomp_of_eq
    (a * x) (by simpa using (hasDerivAt_id (a * x)).const_mul a⁻¹ :
      HasDerivAt (fun y : ℝ ↦ a⁻¹ * y) a⁻¹ (a * x)) (by simp [ha])).differentiableAt,
    fun h ↦ h.comp x (differentiableAt_id.const_mul a)⟩

private lemma differentiableAt_comp_add_const_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (c x : ℝ) :
    DifferentiableAt ℝ (fun u ↦ f (u + c)) x ↔ DifferentiableAt ℝ f (x + c) :=
  ⟨fun h ↦ by simpa [Function.comp_def] using (h.hasDerivAt.scomp_of_eq (x + c)
    ((hasDerivAt_id (x + c)).sub_const c) (by simp)).differentiableAt,
    fun h ↦ h.comp x (differentiableAt_id.add_const c)⟩

private lemma differentiableAt_const_mul_field_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {c : 𝕜} (hc : c ≠ 0) (f : ℝ → 𝕜) (x : ℝ) :
    DifferentiableAt ℝ (fun u ↦ c * f u) x ↔ DifferentiableAt ℝ f x :=
  ⟨fun h ↦ by simpa [hc] using h.const_mul c⁻¹, fun h ↦ h.const_mul c⟩

/-! ### Model reductions: Yajima-Oikawa and Newell systems -/

/-- The `α = 0, β = 1` first YON equation coincides with the first Yajima-Oikawa equation. -/
theorem yonEq1_zero_one (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonEq1 0 1 S L x t = yoEq1 S L x t := by simp only [yonEq1_apply, yoEq1_apply]; push_cast; ring

/-- The second YON equation coincides with the second Yajima-Oikawa equation. -/
theorem yonEq2_eq_yoEq2 (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonEq2 S L x t = yoEq2 S L x t := by simp only [yonEq2_apply, yoEq2_apply]

/-- Pointwise equivalence between the Yajima-Oikawa system and the `(0, 1)` YON system. -/
theorem isYOSolveAt_iff_isYONSolveAt {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsYOSolveAt S L x t ↔ IsYONSolveAt 0 1 S L x t := by
  rw [isYOSolveAt_iff, isYONSolveAt_iff, yonEq1_zero_one, yonEq2_eq_yoEq2]

/-- Global equivalence between the Yajima-Oikawa system and the `(0, 1)` YON system. -/
theorem isYOSolve_iff_isYONSolve {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} :
    IsYOSolve S L ↔ IsYONSolve 0 1 S L := by
  rw [isYOSolve_iff, isYONSolve_iff]; simp only [isYOSolveAt_iff_isYONSolveAt]

/-- Reduction of the first YON equation at `α = σ`, `β = 0`, and `σ * L` to `newellEq1`. -/
theorem yonEq1_newell_eq {σ : ℝ} (hσ : σ ^ 2 = 1) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonEq1 σ 0 S (fun x' t' ↦ σ * L x' t') x t = newellEq1 σ S L x t := by
  simp only [yonEq1_apply, newellEq1_apply, dx_apply, deriv_const_mul_field]
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hσ4 : (σ : ℂ) ^ 4 = 1 := by linear_combination ((σ : ℂ) ^ 2 + 1) * hσc
  push_cast; linear_combination
    (I * ((deriv (fun ξ ↦ L ξ t) x : ℝ) : ℂ) * S x t) * hσc + (((L x t : ℂ) ^ 2) * S x t) * hσ4

/-- Reduction of the second YON equation at `σ * L` to `σ` times `newellEq2`. -/
theorem yonEq2_newell_eq {σ : ℝ} (hσ : σ ^ 2 = 1) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonEq2 S (fun x' t' ↦ σ * L x' t') x t = σ * newellEq2 σ S L x t := by
  simp only [yonEq2_apply, newellEq2_apply, dt_apply, deriv_const_mul_field]
  linear_combination (2 * deriv (fun ξ ↦ ‖S ξ t‖ ^ 2) x) * hσ

/-- Pointwise equivalence between `(N)` (`σ ^ 2 = 1`) and `(σ, 0)` YON with field `σ * L`. -/
theorem isNewellSolveAt_iff_isYONSolveAt {σ : ℝ} (hσ : σ ^ 2 = 1) {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    {x t : ℝ} : IsNewellSolveAt σ S L x t ↔ IsYONSolveAt σ 0 S (fun x' t' ↦ σ * L x' t') x t := by
  have hσ0 : σ ≠ 0 := fun h0 ↦ by rw [h0] at hσ; norm_num at hσ
  rw [isNewellSolveAt_iff, isYONSolveAt_iff, yonEq1_newell_eq hσ, yonEq2_newell_eq hσ]
  simp only [differentiableAt_const_mul_field_iff hσ0, mul_eq_zero, or_iff_right hσ0]

/-- Global equivalence between the Newell system and the `(σ, 0)` YON system. -/
theorem isNewellSolve_iff_isYONSolve {σ : ℝ} (hσ : σ ^ 2 = 1) {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} :
    IsNewellSolve σ S L ↔ IsYONSolve σ 0 S (fun x' t' ↦ σ * L x' t') := by
  rw [isNewellSolve_iff, isYONSolve_iff]; simp only [isNewellSolveAt_iff_isYONSolveAt hσ]

/-! ### Lax pair and zero-curvature compatibility -/

/-- Constant diagonal leading matrix `X₁` in the spatial Lax operator. -/
def yonX1 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, -1]]

/-- Pointwise entry evaluation of `yonX1`. -/
@[simp, grind =] theorem yonX1_apply (i j : Fin 3) :
    yonX1 i j = ![![1, 0, 0], ![0, 0, 0], ![0, 0, -1]] i j := by rfl

/-- Constant diagonal leading matrix `T₂` in the temporal Lax operator. -/
noncomputable def yonT2 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![I / 3, 0, 0], ![0, -2 * I / 3, 0], ![0, 0, I / 3]]

/-- Pointwise entry evaluation of `yonT2`. -/
@[simp, grind =] theorem yonT2_apply (i j : Fin 3) :
    yonT2 i j = ![![I / 3, 0, 0], ![0, -2 * I / 3, 0], ![0, 0, I / 3]] i j := by rfl

/-- Field-dependent matrix `X₀(α, β, S, L)` in the spatial Lax operator. -/
def yonX0 (α β : ℝ) (S : ℂ) (L : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, S, I * (L : ℂ)], ![(α : ℂ) * starRingEnd ℂ S, 0, starRingEnd ℂ S],
    ![I * (α : ℂ) ^ 2 * (L : ℂ) - I * (β : ℂ), (α : ℂ) * S, 0]]

/-- Pointwise entry evaluation of `yonX0`. -/
@[simp, grind =] theorem yonX0_apply (α β : ℝ) (S : ℂ) (L : ℝ) (i j : Fin 3) :
    yonX0 α β S L i j = ![![0, S, I * (L : ℂ)], ![(α : ℂ) * starRingEnd ℂ S, 0, starRingEnd ℂ S],
      ![I * (α : ℂ) ^ 2 * (L : ℂ) - I * (β : ℂ), (α : ℂ) * S, 0]] i j := by rfl

/-- Linear-in-spectral-parameter matrix `T₁(α, S)` in the temporal Lax operator. -/
def yonT1 (α : ℝ) (S : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, I * S, 0], ![I * (α : ℂ) * starRingEnd ℂ S, 0, -I * starRingEnd ℂ S],
    ![0, -I * (α : ℂ) * S, 0]]

/-- Pointwise entry evaluation of `yonT1`. -/
@[simp, grind =] theorem yonT1_apply (α : ℝ) (S : ℂ) (i j : Fin 3) :
    yonT1 α S i j = ![![0, I * S, 0], ![I * (α : ℂ) * starRingEnd ℂ S, 0, -I * starRingEnd ℂ S],
      ![0, -I * (α : ℂ) * S, 0]] i j := by rfl

/-- Constant-in-spectral-parameter matrix `T₀(α, β, S, S_x, L)` in the temporal Lax operator. -/
noncomputable def yonT0 (α β : ℝ) (S Sx : ℂ) (L : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![-I * (α : ℂ) * ((‖S‖ ^ 2 : ℝ) : ℂ), -(α : ℂ) * (L : ℂ) * S + I * Sx,
      I * ((‖S‖ ^ 2 : ℝ) : ℂ)], ![-(α : ℂ) ^ 2 * (L : ℂ) * starRingEnd ℂ S +
      (β : ℂ) * starRingEnd ℂ S - I * (α : ℂ) * starRingEnd ℂ Sx,
      2 * I * (α : ℂ) * ((‖S‖ ^ 2 : ℝ) : ℂ), -(α : ℂ) * (L : ℂ) * starRingEnd ℂ S -
      I * starRingEnd ℂ Sx], ![I * (α : ℂ) ^ 2 * ((‖S‖ ^ 2 : ℝ) : ℂ),
      -(α : ℂ) ^ 2 * (L : ℂ) * S + (β : ℂ) * S + I * (α : ℂ) * Sx,
      -I * (α : ℂ) * ((‖S‖ ^ 2 : ℝ) : ℂ)]]

/-- Pointwise entry evaluation of `yonT0`. -/
@[simp, grind =] theorem yonT0_apply (α β : ℝ) (S Sx : ℂ) (L : ℝ) (i j : Fin 3) :
    yonT0 α β S Sx L i j = ![![-I * (α : ℂ) * ((‖S‖ ^ 2 : ℝ) : ℂ),
        -(α : ℂ) * (L : ℂ) * S + I * Sx, I * ((‖S‖ ^ 2 : ℝ) : ℂ)],
      ![-(α : ℂ) ^ 2 * (L : ℂ) * starRingEnd ℂ S + (β : ℂ) * starRingEnd ℂ S -
        I * (α : ℂ) * starRingEnd ℂ Sx, 2 * I * (α : ℂ) * ((‖S‖ ^ 2 : ℝ) : ℂ),
        -(α : ℂ) * (L : ℂ) * starRingEnd ℂ S - I * starRingEnd ℂ Sx],
      ![I * (α : ℂ) ^ 2 * ((‖S‖ ^ 2 : ℝ) : ℂ), -(α : ℂ) ^ 2 * (L : ℂ) * S + (β : ℂ) * S +
        I * (α : ℂ) * Sx, -I * (α : ℂ) * ((‖S‖ ^ 2 : ℝ) : ℂ)]] i j := by rfl

/-- Spatial Lax matrix `X(x, t, λ) = i λ X₁ + X₀(S, L)`. -/
noncomputable def yonX (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (lam : ℂ) (x t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (I * lam) • yonX1 + yonX0 α β (S x t) (L x t)

/-- Entrywise evaluation of `yonX`. -/
theorem yonX_apply (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (lam : ℂ) (x t : ℝ) (i j : Fin 3) :
    yonX α β S L lam x t i j = I * lam * yonX1 i j + yonX0 α β (S x t) (L x t) i j := by rfl

/-- Temporal Lax matrix `T(x, t, λ) = (i λ)² T₂ + i λ T₁(S) + T₀(S, S_x, L)`. -/
noncomputable def yonT (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (lam : ℂ) (x t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  ((I * lam) ^ 2) • yonT2 + (I * lam) • yonT1 α (S x t) + yonT0 α β (S x t) (dx S x t) (L x t)

/-- Entrywise evaluation of `yonT`. -/
theorem yonT_apply (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (lam : ℂ) (x t : ℝ) (i j : Fin 3) :
    yonT α β S L lam x t i j = (I * lam) ^ 2 * yonT2 i j + I * lam * yonT1 α (S x t) i j +
      yonT0 α β (S x t) (dx S x t) (L x t) i j := by rfl

/-- Zero-curvature Lax compatibility residual `X_t - T_x + [X, T]` computed entrywise. -/
noncomputable def yonLaxCompat (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (lam : ℂ) (x t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ dt (fun ξ τ ↦ yonX α β S L lam ξ τ i j) x t -
  dx (fun ξ τ ↦ yonT α β S L lam ξ τ i j) x t + (yonX α β S L lam x t * yonT α β S L lam x t -
  yonT α β S L lam x t * yonX α β S L lam x t) i j

/-- Entrywise evaluation of `yonLaxCompat`. -/
theorem yonLaxCompat_apply (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (lam : ℂ) (x t : ℝ)
    (i j : Fin 3) : yonLaxCompat α β S L lam x t i j = dt (fun ξ τ ↦ yonX α β S L lam ξ τ i j)
      x t - dx (fun ξ τ ↦ yonT α β S L lam ξ τ i j) x t + (yonX α β S L lam x t *
      yonT α β S L lam x t - yonT α β S L lam x t * yonX α β S L lam x t) i j := by rfl

private lemma hasDerivAt_ofReal_norm_sq {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun ξ ↦ ((‖f ξ‖ ^ 2 : ℝ) : ℂ))
      (starRingEnd ℂ (f x) * f' + f x * starRingEnd ℂ f') x := by
  refine ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf).mul hf |>.congr_of_eventuallyEq
    (Eventually.of_forall fun ξ ↦ ?_)).congr_deriv (by simp; ring)
  dsimp; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

private lemma hasDerivAt_conj_of {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun u ↦ starRingEnd ℂ (f u)) (starRingEnd ℂ f') x :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x h

private lemma hasDerivAt_ofReal_of {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun u ↦ ((f u : ℝ) : ℂ)) ((f' : ℝ) : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h

private lemma deriv_eq_of {f g : ℝ → ℂ} {x : ℝ} {v : ℂ}
    (hg : HasDerivAt g v x) (hfg : ∀ y, f y = g y) : deriv f x = v :=
  (hg.congr_of_eventuallyEq (Eventually.of_forall hfg)).deriv

/-- Explicit matrix formula for the Lax compatibility residual `X_t - T_x + [X, T]` under the
five partial-differentiability hypotheses of `IsYONSolveAt`. -/
theorem yonLaxCompat_eq (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (lam : ℂ) {x t : ℝ}
    (hSt : DifferentiableAt ℝ (fun τ ↦ S x τ) t) (hSx : DifferentiableAt ℝ (fun ξ ↦ S ξ t) x)
    (hSxx : DifferentiableAt ℝ (fun ξ ↦ dx S ξ t) x)
    (hLx : DifferentiableAt ℝ (fun ξ ↦ L ξ t) x) (hLt : DifferentiableAt ℝ (fun τ ↦ L x τ) t) :
    yonLaxCompat α β S L lam x t = Matrix.of
      ![![0, -I * yonEq1 α β S L x t, I * ((yonEq2 S L x t : ℝ) : ℂ)],
        ![I * (α : ℂ) * starRingEnd ℂ (yonEq1 α β S L x t), 0,
          I * starRingEnd ℂ (yonEq1 α β S L x t)],
        ![I * (α : ℂ) ^ 2 * ((yonEq2 S L x t : ℝ) : ℂ),
          -I * (α : ℂ) * yonEq1 α β S L x t, 0]] := by
  have hS_t := hSt.hasDerivAt.congr_deriv (dt_apply S x t).symm
  have hSc_t := hasDerivAt_conj_of hS_t
  have hL_t := hasDerivAt_ofReal_of (hLt.hasDerivAt.congr_deriv (dt_apply L x t).symm)
  have hS_x := hSx.hasDerivAt.congr_deriv (dx_apply S x t).symm
  have hSc_x := hasDerivAt_conj_of hS_x
  have hSx_x := hSxx.hasDerivAt.congr_deriv (dxx_apply S x t).symm
  have hSxc_x := hasDerivAt_conj_of hSx_x
  have hL_x := hasDerivAt_ofReal_of (hLx.hasDerivAt.congr_deriv (dx_apply L x t).symm)
  let dN : ℂ := starRingEnd ℂ (S x t) * dx S x t + S x t * starRingEnd ℂ (dx S x t)
  have hN_x : HasDerivAt (fun ξ ↦ ((‖S ξ t‖ ^ 2 : ℝ) : ℂ)) dN x := hasDerivAt_ofReal_norm_sq hS_x
  have hnsq : ‖S x t‖ * ‖S x t‖ = (S x t).re ^ 2 + (S x t).im ^ 2 := by
    rw [← sq, Complex.sq_norm, Complex.normSq_apply]; ring
  have hyn2 : ((yonEq2 S L x t : ℝ) : ℂ) = ((dt L x t : ℝ) : ℂ) - 2 * dN := by
    rw [yonEq2_apply, two_mul_deriv_norm_sq hSx]; push_cast
    rw [show (4 : ℂ) = 2 * 2 by norm_num, mul_assoc, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      ← Complex.add_conj]; simp [dN]
  let z := I * lam; let a : ℂ := (α : ℂ); let b : ℂ := (β : ℂ); let s := S x t
  let sc := starRingEnd ℂ s; let ds := dx S x t; let dsc := starRingEnd ℂ ds; let dsx := dxx S x t
  let dsxc := starRingEnd ℂ dsx; let l : ℂ := (L x t : ℂ); let dl : ℂ := ((dx L x t : ℝ) : ℂ)
  let dL1 := -a * dl; let dL2 := -a ^ 2 * dl
  have hL1 := hL_x.const_mul (-a); have hL2 := hL_x.const_mul (-a ^ 2)
  let dtX : Matrix (Fin 3) (Fin 3) ℂ :=
    ![![0, dt S x t, I * ((dt L x t : ℝ) : ℂ)],
      ![a * starRingEnd ℂ (dt S x t), 0, starRingEnd ℂ (dt S x t)],
      ![I * a ^ 2 * ((dt L x t : ℝ) : ℂ), a * dt S x t, 0]]
  have hdtX (i j : Fin 3) : deriv (fun τ ↦ yonX α β S L lam x τ i j) t = dtX i j := by
    fin_cases i <;> fin_cases j
    · exact deriv_eq_of (hasDerivAt_const t z) fun _ ↦ by simp [yonX_apply, z]
    · exact deriv_eq_of hS_t fun _ ↦ by simp [yonX_apply]
    · exact deriv_eq_of (hL_t.const_mul I) fun _ ↦ by simp [yonX_apply]
    · exact deriv_eq_of (hSc_t.const_mul a) fun _ ↦ by simp [yonX_apply, a]
    · exact deriv_eq_of (hasDerivAt_const t 0) fun _ ↦ by simp [yonX_apply]
    · exact deriv_eq_of hSc_t fun _ ↦ by simp [yonX_apply]
    · exact deriv_eq_of ((hL_t.const_mul (I * a ^ 2)).sub_const (I * b)) fun _ ↦ by
        simp [yonX_apply, a, b]
    · exact deriv_eq_of (hS_t.const_mul a) fun _ ↦ by simp [yonX_apply, a]
    · exact deriv_eq_of (hasDerivAt_const t (-z)) fun _ ↦ by simp [yonX_apply, z]
  let dxT : Matrix (Fin 3) (Fin 3) ℂ :=
    ![![-I * a * dN, z * (I * ds) + (dL1 * s + -a * l * ds + I * dsx), I * dN],
      ![z * (I * a * dsc) + ((dL2 * sc + -a ^ 2 * l * dsc + b * dsc) - I * a * dsxc),
        2 * I * a * dN, z * (-I * dsc) + (dL1 * sc + -a * l * dsc - I * dsxc)],
      ![I * a ^ 2 * dN,
        z * (-I * a * ds) + ((dL2 * s + -a ^ 2 * l * ds + b * ds) + I * a * dsx), -I * a * dN]]
  have hdxT (i j : Fin 3) : deriv (fun ξ ↦ yonT α β S L lam ξ t i j) x = dxT i j := by
    let dT {g : ℝ → ℂ} {v : ℂ} {i j : Fin 3} (hg : HasDerivAt g v x)
        (heq : ∀ ξ, yonT α β S L lam ξ t i j = g ξ) := deriv_eq_of hg heq
    fin_cases i <;> fin_cases j
    · exact dT ((hN_x.const_mul (-I * a)).const_add (z ^ 2 * (I / 3))) fun _ ↦ by
        simp [-dx_apply, yonT_apply, z, a]
    · exact dT (((hS_x.const_mul I).const_mul z).add ((hL1.mul hS_x).add (hSx_x.const_mul I)))
        fun _ ↦ by simp [-dx_apply, yonT_apply, z, a]
    · exact dT (hN_x.const_mul I) fun _ ↦ by simp [-dx_apply, yonT_apply]
    · exact dT (((hSc_x.const_mul (I * a)).const_mul z).add (((hL2.mul hSc_x).add
        (hSc_x.const_mul b)).sub (hSxc_x.const_mul (I * a)))) fun _ ↦ by
        simp [-dx_apply, yonT_apply, z, a, b]
    · exact dT ((hN_x.const_mul (2 * I * a)).const_add (z ^ 2 * (-2 * I / 3))) fun _ ↦ by
        simp [-dx_apply, yonT_apply, z, a]
    · exact dT (((hSc_x.const_mul (-I)).const_mul z).add ((hL1.mul hSc_x).sub
        (hSxc_x.const_mul I))) fun _ ↦ by simp [-dx_apply, yonT_apply, z, a]
    · exact dT (hN_x.const_mul (I * a ^ 2)) fun _ ↦ by simp [-dx_apply, yonT_apply, a]
    · exact dT (((hS_x.const_mul (-I * a)).const_mul z).add (((hL2.mul hS_x).add
        (hS_x.const_mul b)).add (hSx_x.const_mul (I * a)))) fun _ ↦ by
        simp [-dx_apply, yonT_apply, z, a, b]
    · exact dT ((hN_x.const_mul (-I * a)).const_add (z ^ 2 * (I / 3))) fun _ ↦ by
        simp [-dx_apply, yonT_apply, z, a]
  ext i j
  rw [yonLaxCompat_apply, Matrix.of_apply, dt_apply, dx_apply, hdtX, hdxT, yonEq1_apply, hyn2]
  fin_cases i <;> fin_cases j <;> (
    dsimp [dtX, dxT, dN, z, a, b, s, sc, ds, dsc, dsx, dsxc, l, dl, dL1, dL2]
    simp only [neg_mul, sub_neg_eq_add, zero_add, Fin.isValue, Matrix.mul_apply, yonX_apply,
      yonX1_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, yonX0_apply, yonT_apply, yonT2_apply, yonT1_apply, yonT0_apply,
      Complex.ofReal_pow, Fin.sum_univ_three, mul_one, add_zero, mul_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    apply Complex.ext <;> simp only [pow_two, mul_neg, mul_one, neg_mul, Complex.add_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im,
      mul_zero, sub_self, Complex.conj_re, Complex.conj_im, sub_neg_eq_add, Complex.mul_im,
      one_mul, zero_add, Complex.add_im, zero_sub, Complex.sub_re, sub_zero, add_zero,
      Complex.sub_im, Complex.neg_re, neg_zero, neg_sub, Complex.neg_im, neg_add_rev, neg_neg,
      Complex.div_ofNat_re, zero_div, Complex.div_ofNat_im, one_div, Complex.zero_re,
      Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat] <;> (try rw [hnsq]) <;> ring)

/-- Vanishing of `yonLaxCompat` at any `lam` is equivalent to `yonEq1 = 0 ∧ yonEq2 = 0`. -/
theorem yonLaxCompat_eq_zero_iff (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) (lam : ℂ) {x t : ℝ}
    (hSt : DifferentiableAt ℝ (fun τ ↦ S x τ) t) (hSx : DifferentiableAt ℝ (fun ξ ↦ S ξ t) x)
    (hSxx : DifferentiableAt ℝ (fun ξ ↦ dx S ξ t) x)
    (hLx : DifferentiableAt ℝ (fun ξ ↦ L ξ t) x) (hLt : DifferentiableAt ℝ (fun τ ↦ L x τ) t) :
    yonLaxCompat α β S L lam x t = 0 ↔ yonEq1 α β S L x t = 0 ∧ yonEq2 S L x t = 0 := by
  rw [yonLaxCompat_eq α β S L lam hSt hSx hSxx hLx hLt]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have h01 := congrFun (congrFun h 0) 1; have h02 := congrFun (congrFun h 0) 2
  simp only [Matrix.of_apply, Matrix.zero_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h01 h02
  exact ⟨(mul_eq_zero.mp h01).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero),
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h02).resolve_left Complex.I_ne_zero)⟩

/-- Pointwise equivalence between `IsYONSolveAt` and Lax compatibility for all `λ : ℂ`. -/
theorem isYONSolveAt_iff_laxCompat (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) {x t : ℝ}
    (hSt : DifferentiableAt ℝ (fun τ ↦ S x τ) t) (hSx : DifferentiableAt ℝ (fun ξ ↦ S ξ t) x)
    (hSxx : DifferentiableAt ℝ (fun ξ ↦ dx S ξ t) x)
    (hLx : DifferentiableAt ℝ (fun ξ ↦ L ξ t) x) (hLt : DifferentiableAt ℝ (fun τ ↦ L x τ) t) :
    IsYONSolveAt α β S L x t ↔ ∀ lam : ℂ, yonLaxCompat α β S L lam x t = 0 := by
  simp only [isYONSolveAt_iff, hSt, hSx, hSxx, hLx, hLt, true_and,
    yonLaxCompat_eq_zero_iff α β S L _ hSt hSx hSxx hLx hLt, forall_const]

/-- Pointwise equivalence between `IsYONSolveAt` and Lax compatibility at `λ = 0`. -/
theorem isYONSolveAt_iff_laxCompat_zero (α β : ℝ) (S : ℝ → ℝ → ℂ) (L : ℝ → ℝ → ℝ) {x t : ℝ}
    (hSt : DifferentiableAt ℝ (fun τ ↦ S x τ) t) (hSx : DifferentiableAt ℝ (fun ξ ↦ S ξ t) x)
    (hSxx : DifferentiableAt ℝ (fun ξ ↦ dx S ξ t) x)
    (hLx : DifferentiableAt ℝ (fun ξ ↦ L ξ t) x) (hLt : DifferentiableAt ℝ (fun τ ↦ L x τ) t) :
    IsYONSolveAt α β S L x t ↔ yonLaxCompat α β S L 0 x t = 0 := by
  simp only [isYONSolveAt_iff, hSt, hSx, hSxx, hLx, hLt, true_and,
    yonLaxCompat_eq_zero_iff α β S L 0 hSt hSx hSxx hLx hLt]

/-! ### Lie point symmetries and the `α → 0` limit -/

/-- Spatial translation invariance of `IsYONSolveAt`. -/
theorem isYONSolveAt_translate_space_iff {α β x₀ : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsYONSolveAt α β (fun ξ τ ↦ S (ξ + x₀) τ) (fun ξ τ ↦ L (ξ + x₀) τ) x t ↔
      IsYONSolveAt α β S L (x + x₀) t := by
  have hdxS : (fun ξ ↦ dx (fun u τ ↦ S (u + x₀) τ) ξ t) = fun ξ ↦ dx S (ξ + x₀) t := by
    ext ξ; simp only [dx_apply, deriv_comp_add_const (fun u ↦ S u t) x₀ ξ]
  have hdxxS : dxx (fun ξ τ ↦ S (ξ + x₀) τ) x t = dxx S (x + x₀) t := by
    rw [dxx_apply, dxx_apply, hdxS]; exact deriv_comp_add_const (fun u ↦ dx S u t) x₀ x
  rw [isYONSolveAt_iff, isYONSolveAt_iff, hdxS,
    differentiableAt_comp_add_const_iff (fun u ↦ S u t) x₀ x,
    differentiableAt_comp_add_const_iff (fun u ↦ dx S u t) x₀ x,
    differentiableAt_comp_add_const_iff (fun u ↦ L u t) x₀ x]
  simp only [yonEq1_apply, yonEq2_apply, dx_apply, dt_apply, hdxxS,
    deriv_comp_add_const (fun u ↦ L u t) x₀ x, deriv_comp_add_const (fun u ↦ ‖S u t‖ ^ 2) x₀ x]

/-- Spatial translation preserves pointwise YON solutions. -/
theorem IsYONSolveAt.translate_space {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ}
    (x₀ : ℝ) (h : IsYONSolveAt α β S L (x + x₀) t) :
    IsYONSolveAt α β (fun ξ τ ↦ S (ξ + x₀) τ) (fun ξ τ ↦ L (ξ + x₀) τ) x t :=
  isYONSolveAt_translate_space_iff.mpr h

/-- Global spatial translation preserves `IsYONSolve`. -/
theorem IsYONSolve.translate_space {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} (x₀ : ℝ)
    (h : IsYONSolve α β S L) : IsYONSolve α β (fun ξ τ ↦ S (ξ + x₀) τ) (fun ξ τ ↦ L (ξ + x₀) τ) :=
  isYONSolve_iff.mpr fun x t ↦ (isYONSolve_iff.mp h (x + x₀) t).translate_space x₀

/-- Temporal translation invariance of `IsYONSolveAt`. -/
theorem isYONSolveAt_translate_time_iff {α β t₀ : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsYONSolveAt α β (fun ξ τ ↦ S ξ (τ + t₀)) (fun ξ τ ↦ L ξ (τ + t₀)) x t ↔
      IsYONSolveAt α β S L x (t + t₀) := by
  simp only [isYONSolveAt_iff, yonEq1_apply, yonEq2_apply, dx_apply, dxx_apply, dt_apply,
    deriv_comp_add_const (fun τ ↦ S x τ) t₀ t, deriv_comp_add_const (fun τ ↦ L x τ) t₀ t,
    differentiableAt_comp_add_const_iff]

/-- Temporal translation preserves pointwise YON solutions. -/
theorem IsYONSolveAt.translate_time {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ}
    (t₀ : ℝ) (h : IsYONSolveAt α β S L x (t + t₀)) :
    IsYONSolveAt α β (fun ξ τ ↦ S ξ (τ + t₀)) (fun ξ τ ↦ L ξ (τ + t₀)) x t :=
  isYONSolveAt_translate_time_iff.mpr h

/-- Global temporal translation preserves `IsYONSolve`. -/
theorem IsYONSolve.translate_time {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} (t₀ : ℝ)
    (h : IsYONSolve α β S L) : IsYONSolve α β (fun ξ τ ↦ S ξ (τ + t₀)) (fun ξ τ ↦ L ξ (τ + t₀)) :=
  isYONSolve_iff.mpr fun x t ↦ (isYONSolve_iff.mp h x (t + t₀)).translate_time t₀

private lemma isYONSolveAt_affine_iff {α β : ℝ} (a ω φ rx rt b d : ℝ) (ha : a ≠ 0) (hrx : rx ≠ 0)
    (hrt : rt ≠ 0) (hb : b ≠ 0) (h1 : rt = rx ^ 2) (h2 : b * rt = a ^ 2 * rx)
    (h3 : α * b * rx = α * rx ^ 2) (h4 : α ^ 2 * b ^ 2 = α ^ 2 * rx ^ 2)
    (h5 : 2 * α ^ 2 * b * d - β * b = -β * rx ^ 2) (h6 : α ^ 2 * d ^ 2 - β * d - ω = 0)
    (h7 : α * a ^ 2 = α * rx ^ 2) {S S' : ℝ → ℝ → ℂ} {L L' : ℝ → ℝ → ℝ}
    (hS' : ∀ ξ τ, S' ξ τ = (a : ℂ) * Complex.exp (I * ((ω * τ + φ : ℝ) : ℂ)) *
      S (rx * ξ) (rt * τ))
    (hL' : ∀ ξ τ, L' ξ τ = b * L (rx * ξ) (rt * τ) + d) {x t : ℝ} :
    IsYONSolveAt α β S' L' x t ↔ IsYONSolveAt α β S L (rx * x) (rt * t) := by
  obtain rfl : S' = _ := funext fun ξ ↦ funext fun τ ↦ hS' ξ τ
  obtain rfl : L' = _ := funext fun ξ ↦ funext fun τ ↦ hL' ξ τ
  set c : ℝ → ℂ := fun τ ↦ (a : ℂ) * Complex.exp (I * ((ω * τ + φ : ℝ) : ℂ))
  set S₀ : ℝ → ℝ → ℂ := fun ξ τ ↦ c τ * S (rx * ξ) (rt * τ)
  set L₀ : ℝ → ℝ → ℝ := fun ξ τ ↦ b * L (rx * ξ) (rt * τ) + d
  have hc0 (τ) : c τ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) (Complex.exp_ne_zero _)
  have hcnorm (τ) : ‖c τ‖ = |a| := by
    simp only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal,
      mul_one]
  have hc_deriv : HasDerivAt c (I * (ω : ℂ) * c t) t := (((Complex.hasDerivAt_exp _).comp t
    ((hasDerivAt_ofReal_of ((((hasDerivAt_id t).const_mul ω).add_const φ).congr_deriv
    (mul_one ω))).const_mul I)).const_mul (a : ℂ)).congr_deriv (by simp only [c, id_eq]; ring)
  have hSt_iff : DifferentiableAt ℝ (fun τ ↦ S₀ x τ) t ↔
      DifferentiableAt ℝ (fun τ ↦ S (rx * x) τ) (rt * t) := by
    rw [← differentiableAt_comp_mul_left_iff (f := fun τ ↦ S (rx * x) τ) hrt]
    refine ⟨fun h ↦ ?_, fun h ↦ hc_deriv.differentiableAt.mul h⟩
    rw [show (fun τ ↦ S (rx * x) (rt * τ)) = fun τ ↦ (c τ)⁻¹ * S₀ x τ from
      funext fun τ ↦ by simp only [S₀, inv_mul_cancel_left₀ (hc0 τ)]]
    exact (hc_deriv.differentiableAt.inv (hc0 t)).mul h
  have hdxS : (fun ξ ↦ dx S₀ ξ t) = fun ξ ↦ c t * (rx : ℂ) * dx S (rx * ξ) (rt * t) := by
    ext ξ; simp [dx_apply, S₀, deriv_comp_mul_left (f := fun u ↦ S u (rt * t))]; ring
  have hdxxS : dxx S₀ x t = c t * (rx : ℂ) ^ 2 * dxx S (rx * x) (rt * t) := by
    simp only [dxx_apply, hdxS, deriv_const_mul_field (c t * (rx : ℂ)),
      deriv_comp_mul_left (f := fun u ↦ dx S u (rt * t)), Complex.real_smul]; ring
  have hdxL : dx L₀ x t = b * rx * dx L (rx * x) (rt * t) := by
    rw [dx_apply]; simp [L₀, deriv_comp_mul_left (f := fun u ↦ L u (rt * t))]; ring
  have hdtL : dt L₀ x t = b * rt * dt L (rx * x) (rt * t) := by
    rw [dt_apply]; simp [L₀, deriv_comp_mul_left]; ring
  have hnorm_deriv : deriv (fun ξ ↦ ‖S₀ ξ t‖ ^ 2) x =
      a ^ 2 * rx * deriv (fun ξ ↦ ‖S ξ (rt * t)‖ ^ 2) (rx * x) := by
    simp only [S₀, norm_mul, mul_pow, hcnorm, sq_abs, deriv_const_mul_field,
      deriv_comp_mul_left (f := fun ξ ↦ ‖S ξ (rt * t)‖ ^ 2) (c := rx), smul_eq_mul]; ring
  have hy2 : yonEq2 S₀ L₀ x t = (b * rt) * yonEq2 S L (rx * x) (rt * t) := by
    simp only [yonEq2_apply, hdtL, hnorm_deriv, h2]; ring
  have hy1_of : DifferentiableAt ℝ (fun τ ↦ S (rx * x) τ) (rt * t) →
      yonEq1 α β S₀ L₀ x t = c t * (rx : ℂ) ^ 2 * yonEq1 α β S L (rx * x) (rt * t) := by
    intro hSt
    set Sr := S (rx * x) (rt * t); set Lr := L (rx * x) (rt * t)
    have hcomp : HasDerivAt (fun τ ↦ S (rx * x) (rt * τ)) ((rt : ℂ) * dt S (rx * x) (rt * t)) t :=
      by simpa [Function.comp_def, dt_apply, Complex.real_smul] using
        hSt.hasDerivAt.scomp t (by simpa using (hasDerivAt_id t).const_mul rt)
    have hdtS : dt S₀ x t = I * (ω : ℂ) * c t * Sr + c t * ((rt : ℂ) * dt S (rx * x) (rt * t)) :=
      by rw [dt_apply]; exact (hc_deriv.mul hcomp).deriv
    have hSn : ‖S₀ x t‖ ^ 2 = a ^ 2 * ‖Sr‖ ^ 2 := by
      simp only [S₀, Sr, norm_mul, mul_pow, hcnorm, sq_abs]
    simp only [yonEq1_apply, hdtS, hdxxS, hdxL, hSn]; dsimp only [S₀, L₀]; push_cast
    linear_combination ((ω : ℂ) * c t * Sr) * (by rw [Complex.I_sq]; ring : I ^ 2 + 1 = 0) +
      (I * c t * dt S (rx * x) (rt * t)) * (by exact_mod_cast h1 : (rt : ℂ) = rx ^ 2) +
      (I * ((dx L (rx * x) (rt * t) : ℝ) : ℂ) * c t * Sr) * (by exact_mod_cast h3 :
        (α : ℂ) * b * rx = α * rx ^ 2) + ((Lr : ℂ) ^ 2 * c t * Sr) * (by exact_mod_cast h4 :
        (α : ℂ) ^ 2 * b ^ 2 = α ^ 2 * rx ^ 2) + ((Lr : ℂ) * c t * Sr) * (by exact_mod_cast h5 :
        2 * (α : ℂ) ^ 2 * b * d - β * b = -β * rx ^ 2) + (c t * Sr) * (by exact_mod_cast h6 :
        (α : ℂ) ^ 2 * d ^ 2 - β * d - ω = 0) + (-2 * (‖Sr‖ : ℂ) ^ 2 * c t * Sr) *
        (by exact_mod_cast h7 : (α : ℂ) * a ^ 2 = α * rx ^ 2)
  rw [isYONSolveAt_iff, isYONSolveAt_iff, hdxS, hSt_iff]
  refine and_congr_right fun hSt ↦ ?_
  rw [hy1_of hSt, hy2, mul_eq_zero (a := c t * (rx : ℂ) ^ 2), or_iff_right (mul_ne_zero (hc0 t)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hrx))), mul_eq_zero (a := b * rt),
    or_iff_right (mul_ne_zero hb hrt)]
  simp only [S₀, L₀, differentiableAt_add_const_iff, differentiableAt_const_mul_field_iff (hc0 t),
    differentiableAt_const_mul_field_iff (mul_ne_zero (hc0 t) (Complex.ofReal_ne_zero.mpr hrx)),
    differentiableAt_const_mul_field_iff hb]
  rw [differentiableAt_comp_mul_left_iff (f := fun ξ ↦ S ξ (rt * t)) hrx,
    differentiableAt_comp_mul_left_iff (f := fun ξ ↦ dx S ξ (rt * t)) hrx,
    differentiableAt_comp_mul_left_iff (f := fun ξ ↦ L ξ (rt * t)) hrx,
    differentiableAt_comp_mul_left_iff (f := L (rx * x)) hrt]

/-- Phase rotation invariance of `IsYONSolveAt` in the complex `S`-plane. -/
theorem isYONSolveAt_rotate_iff {α β θ : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsYONSolveAt α β (fun ξ τ ↦ Complex.exp (I * (θ : ℂ)) * S ξ τ) L x t ↔
      IsYONSolveAt α β S L x t :=
  (isYONSolveAt_affine_iff (α := α) (β := β) 1 0 θ 1 1 1 0 one_ne_zero one_ne_zero one_ne_zero
    one_ne_zero (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (S := S)
    (S' := fun ξ τ ↦ Complex.exp (I * (θ : ℂ)) * S ξ τ) (L := L) (L' := L)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (x := x) (t := t)).trans (by simp)

/-- Phase rotation preserves pointwise YON solutions. -/
theorem IsYONSolveAt.rotate {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ} (θ : ℝ)
    (h : IsYONSolveAt α β S L x t) :
    IsYONSolveAt α β (fun ξ τ ↦ Complex.exp (I * (θ : ℂ)) * S ξ τ) L x t :=
  isYONSolveAt_rotate_iff.mpr h

/-- Global phase rotation preserves `IsYONSolve`. -/
theorem IsYONSolve.rotate {α β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} (θ : ℝ)
    (h : IsYONSolve α β S L) : IsYONSolve α β (fun ξ τ ↦ Complex.exp (I * (θ : ℂ)) * S ξ τ) L :=
  isYONSolve_iff.mpr fun x t ↦ (isYONSolve_iff.mp h x t).rotate θ

/-- General scaling and phase-boost transformation on `S` for `α ≠ 0`. -/
noncomputable def yonScaleS (α β ε : ℝ) (S : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (ε : ℂ) * Complex.exp (I * (((ε ^ 2 - 1) * β ^ 2 * t / (4 * α ^ 2) : ℝ) : ℂ)) *
    S (ε * x) (ε ^ 2 * t)

/-- Unfolding identity for `yonScaleS`. -/
theorem yonScaleS_def (α β ε : ℝ) (S : ℝ → ℝ → ℂ) : yonScaleS α β ε S = fun x t ↦ (ε : ℂ) *
    Complex.exp (I * (((ε ^ 2 - 1) * β ^ 2 * t / (4 * α ^ 2) : ℝ) : ℂ)) *
    S (ε * x) (ε ^ 2 * t) := by rfl

/-- Pointwise evaluation of `yonScaleS`. -/
@[simp, grind =] theorem yonScaleS_apply (α β ε : ℝ) (S : ℝ → ℝ → ℂ) (x t : ℝ) :
    yonScaleS α β ε S x t = (ε : ℂ) * Complex.exp
      (I * (((ε ^ 2 - 1) * β ^ 2 * t / (4 * α ^ 2) : ℝ) : ℂ)) * S (ε * x) (ε ^ 2 * t) := by rfl

/-- General scaling and Galilean-shift transformation on `L` for `α ≠ 0`. -/
noncomputable def yonScaleL (α β ε : ℝ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ε * L (ε * x) (ε ^ 2 * t) - (ε - 1) * β / (2 * α ^ 2)

/-- Unfolding identity for `yonScaleL`. -/
theorem yonScaleL_def (α β ε : ℝ) (L : ℝ → ℝ → ℝ) :
    yonScaleL α β ε L = fun x t ↦ ε * L (ε * x) (ε ^ 2 * t) - (ε - 1) * β / (2 * α ^ 2) := by rfl

/-- Pointwise evaluation of `yonScaleL`. -/
@[simp, grind =] theorem yonScaleL_apply (α β ε : ℝ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonScaleL α β ε L x t = ε * L (ε * x) (ε ^ 2 * t) - (ε - 1) * β / (2 * α ^ 2) := by rfl

/-- Pointwise equivalence for the general scaling/boost transformation (`α ≠ 0`, `ε ≠ 0`). -/
theorem isYONSolveAt_yonScale_iff {α β ε : ℝ} (hα : α ≠ 0) (hε : ε ≠ 0) {S : ℝ → ℝ → ℂ}
    {L : ℝ → ℝ → ℝ} {x t : ℝ} : IsYONSolveAt α β (yonScaleS α β ε S) (yonScaleL α β ε L) x t ↔
      IsYONSolveAt α β S L (ε * x) (ε ^ 2 * t) :=
  isYONSolveAt_affine_iff ε ((ε ^ 2 - 1) * β ^ 2 / (4 * α ^ 2)) 0 ε (ε ^ 2) ε
    (-(ε - 1) * β / (2 * α ^ 2)) hε hε (pow_ne_zero 2 hε) hε rfl (by ring) (by ring) (by ring)
    (by field_simp; ring) (by field_simp; ring) (by ring) (fun _ _ ↦ by
      simp only [yonScaleS_apply, add_zero]; congr 3; push_cast; ring) (fun _ _ ↦ by simp; ring)

/-- The general scaling/boost transformation preserves pointwise YON solutions. -/
theorem IsYONSolveAt.yonScale {α β ε : ℝ} (hα : α ≠ 0) (hε : ε ≠ 0) {S : ℝ → ℝ → ℂ}
    {L : ℝ → ℝ → ℝ} {x t : ℝ} (h : IsYONSolveAt α β S L (ε * x) (ε ^ 2 * t)) :
    IsYONSolveAt α β (yonScaleS α β ε S) (yonScaleL α β ε L) x t :=
  (isYONSolveAt_yonScale_iff hα hε).mpr h

/-- Global invariance of `IsYONSolve` under the general scaling/boost transformation. -/
theorem IsYONSolve.yonScale {α β ε : ℝ} (hα : α ≠ 0) (hε : ε ≠ 0) {S : ℝ → ℝ → ℂ}
    {L : ℝ → ℝ → ℝ} (h : IsYONSolve α β S L) : IsYONSolve α β (yonScaleS α β ε S)
      (yonScaleL α β ε L) :=
  isYONSolve_iff.mpr fun x t ↦ (isYONSolve_iff.mp h (ε * x) (ε ^ 2 * t)).yonScale hα hε

/-- Limiting `α → 0` gauge-shift transformation on `S`. -/
noncomputable def yonShiftS (β δ : ℝ) (S : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.exp (-I * ((β ^ 2 * δ * t : ℝ) : ℂ)) * S x t

/-- Unfolding identity for `yonShiftS`. -/
theorem yonShiftS_def (β δ : ℝ) (S : ℝ → ℝ → ℂ) :
    yonShiftS β δ S = fun x t ↦ Complex.exp (-I * ((β ^ 2 * δ * t : ℝ) : ℂ)) * S x t := by rfl

/-- Pointwise evaluation of `yonShiftS`. -/
@[simp, grind =] theorem yonShiftS_apply (β δ : ℝ) (S : ℝ → ℝ → ℂ) (x t : ℝ) :
    yonShiftS β δ S x t = Complex.exp (-I * ((β ^ 2 * δ * t : ℝ) : ℂ)) * S x t := by rfl

/-- Limiting `α → 0` constant-shift transformation on `L`. -/
def yonShiftL (β δ : ℝ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := L x t + β * δ

/-- Unfolding identity for `yonShiftL`. -/
theorem yonShiftL_def (β δ : ℝ) (L : ℝ → ℝ → ℝ) :
    yonShiftL β δ L = fun x t ↦ L x t + β * δ := by rfl

/-- Pointwise evaluation of `yonShiftL`. -/
@[simp, grind =] theorem yonShiftL_apply (β δ : ℝ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonShiftL β δ L x t = L x t + β * δ := by rfl

private lemma tendsto_exp_mul_sq_sub_one_div_sq (k δ c : ℝ) (hk : k ≠ 0) :
    Tendsto (fun α : ℝ ↦ (Real.exp (k * α ^ 2 * δ) - 1) * c / (k * α ^ 2))
      (𝓝[≠] 0) (𝓝 (c * δ)) := by
  by_cases hδ : δ = 0
  · subst hδ; simp
  have hd : Tendsto (fun u : ℝ ↦ (Real.exp u - 1) / u) (𝓝[≠] 0) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_exp 0)).congr'
      (Eventually.of_forall fun u ↦ by simp [slope, Real.exp_zero, smul_eq_mul, div_eq_inv_mul])
  have harg : Tendsto (fun α : ℝ ↦ k * α ^ 2 * δ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(by simpa using (by fun_prop :
      ContinuousAt (fun α : ℝ ↦ k * α ^ 2 * δ) 0).tendsto.mono_left nhdsWithin_le_nhds),
      Filter.eventually_iff_exists_mem.mpr ⟨{0}ᶜ, self_mem_nhdsWithin, fun α hα ↦
        mul_ne_zero (mul_ne_zero hk (pow_ne_zero 2 hα)) hδ⟩⟩
  refine (by simpa using (hd.comp harg).mul_const (c * δ) :
    Tendsto (fun α ↦ (Real.exp (k * α ^ 2 * δ) - 1) / (k * α ^ 2 * δ) * (c * δ))
      (𝓝[≠] 0) (𝓝 (c * δ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα; field_simp [hα, hk, hδ]

private lemma tendsto_exp_eps (δ : ℝ) :
    Tendsto (fun α : ℝ ↦ Real.exp (-2 * α ^ 2 * δ)) (𝓝[≠] 0) (𝓝 1) := by
  simpa using (Continuous.tendsto (by fun_prop :
    Continuous fun α : ℝ ↦ Real.exp (-2 * α ^ 2 * δ)) 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_yonScale_arg (δ x t : ℝ) :
    Tendsto (fun α : ℝ ↦ (Real.exp (-2 * α ^ 2 * δ) * x, Real.exp (-2 * α ^ 2 * δ) ^ 2 * t))
      (𝓝[≠] 0) (𝓝 (x, t)) := by
  simpa using ((tendsto_exp_eps δ).mul_const x).prodMk_nhds
    (((tendsto_exp_eps δ).pow 2).mul_const t)

/-- Limit as `α → 0` (`α ≠ 0`) of `yonScaleS α β (Real.exp (-2 * α ^ 2 * δ)) S x t`. -/
theorem tendsto_yonScaleS_nhdsNE_zero {β δ : ℝ} {S : ℝ → ℝ → ℂ} {x t : ℝ}
    (hS : ContinuousAt (Function.uncurry S) (x, t)) :
    Tendsto (fun α ↦ yonScaleS α β (Real.exp (-2 * α ^ 2 * δ)) S x t) (𝓝[≠] 0)
      (𝓝 (yonShiftS β δ S x t)) := by
  have heps : Tendsto (fun α : ℝ ↦ ((Real.exp (-2 * α ^ 2 * δ) : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_exp_eps δ)
  have hpr : Tendsto (fun α : ℝ ↦ (Real.exp (-2 * α ^ 2 * δ) ^ 2 - 1) * β ^ 2 * t / (4 * α ^ 2))
      (𝓝[≠] 0) (𝓝 (-(β ^ 2 * δ * t))) := by
    have h := (tendsto_exp_mul_sq_sub_one_div_sq (-4) δ (β ^ 2 * t) (by norm_num)).neg
    rw [show -(β ^ 2 * t * δ) = -(β ^ 2 * δ * t) by ring] at h
    refine h.congr' (Eventually.of_forall fun α ↦ ?_)
    dsimp only; rw [show Real.exp (-2 * α ^ 2 * δ) ^ 2 = Real.exp (-4 * α ^ 2 * δ) by
      rw [← Real.exp_nat_mul]; ring_nf]; ring
  simpa [yonScaleS_apply, yonShiftS_apply, mul_neg] using
    (heps.mul ((Continuous.tendsto (by fun_prop :
      Continuous fun r : ℝ ↦ Complex.exp (I * (r : ℂ))) _).comp hpr)).mul
      (hS.tendsto.comp (tendsto_yonScale_arg δ x t))

/-- Limit as `α → 0` (`α ≠ 0`) of `yonScaleL α β (Real.exp (-2 * α ^ 2 * δ)) L x t`. -/
theorem tendsto_yonScaleL_nhdsNE_zero {β δ : ℝ} {L : ℝ → ℝ → ℝ} {x t : ℝ}
    (hL : ContinuousAt (Function.uncurry L) (x, t)) :
    Tendsto (fun α ↦ yonScaleL α β (Real.exp (-2 * α ^ 2 * δ)) L x t) (𝓝[≠] 0)
      (𝓝 (yonShiftL β δ L x t)) := by
  simpa [yonScaleL_apply, yonShiftL_apply, sub_neg_eq_add] using
    ((tendsto_exp_eps δ).mul (hL.tendsto.comp (tendsto_yonScale_arg δ x t))).sub
      ((tendsto_exp_mul_sq_sub_one_div_sq (-2) δ β (by norm_num)).neg.congr'
        (Eventually.of_forall fun α ↦ by simp only [neg_mul, div_neg, neg_neg]))

/-- Pointwise invariance of the `α = 0` YON system under `(yonShiftS, yonShiftL)`. -/
theorem isYONSolveAt_zero_yonShift_iff {β δ : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsYONSolveAt 0 β (yonShiftS β δ S) (yonShiftL β δ L) x t ↔ IsYONSolveAt 0 β S L x t :=
  (isYONSolveAt_affine_iff (α := 0) (β := β) 1 (-(β ^ 2 * δ)) 0 1 1 1 (β * δ) one_ne_zero
    one_ne_zero one_ne_zero one_ne_zero (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (S := S) (S' := yonShiftS β δ S) (L := L) (L' := yonShiftL β δ L)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (x := x) (t := t)).trans (by simp)

/-- The `α → 0` limit transformation preserves pointwise solutions of `α = 0` YON. -/
theorem IsYONSolveAt.yonShift_zero {β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ} (δ : ℝ)
    (h : IsYONSolveAt 0 β S L x t) : IsYONSolveAt 0 β (yonShiftS β δ S) (yonShiftL β δ L) x t :=
  isYONSolveAt_zero_yonShift_iff.mpr h

/-- The `α → 0` limit transformation preserves global solutions of `α = 0` YON. -/
theorem IsYONSolve.yonShift_zero {β : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} (δ : ℝ)
    (h : IsYONSolve 0 β S L) : IsYONSolve 0 β (yonShiftS β δ S) (yonShiftL β δ L) :=
  isYONSolve_iff.mpr fun x t ↦ (isYONSolve_iff.mp h x t).yonShift_zero δ

/-- Pointwise invariance of `(YO)` under the `α → 0` limit transformation. -/
theorem isYOSolveAt_yonShift_iff {δ : ℝ} {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsYOSolveAt (yonShiftS 1 δ S) (yonShiftL 1 δ L) x t ↔ IsYOSolveAt S L x t := by
  simp only [isYOSolveAt_iff_isYONSolveAt, isYONSolveAt_zero_yonShift_iff]

/-- The `α → 0` limit transformation preserves pointwise solutions of `(YO)`. -/
theorem IsYOSolveAt.yonShift {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ} (δ : ℝ)
    (h : IsYOSolveAt S L x t) : IsYOSolveAt (yonShiftS 1 δ S) (yonShiftL 1 δ L) x t :=
  isYOSolveAt_yonShift_iff.mpr h

/-- The `α → 0` limit transformation preserves global solutions of `(YO)`. -/
theorem IsYOSolve.yonShift {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} (δ : ℝ) (h : IsYOSolve S L) :
    IsYOSolve (yonShiftS 1 δ S) (yonShiftL 1 δ L) :=
  isYOSolve_iff.mpr fun x t ↦ (isYOSolve_iff.mp h x t).yonShift δ

/-- Scaling transformation on `S` for the `α = 0` system `(YO)`. -/
noncomputable def yonZeroScaleS (ε : ℝ) (S : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  ((ε ^ (-3 : ℤ) : ℝ) : ℂ) * S (ε ^ (-2 : ℤ) * x) (ε ^ (-4 : ℤ) * t)

/-- Unfolding identity for `yonZeroScaleS`. -/
theorem yonZeroScaleS_def (ε : ℝ) (S : ℝ → ℝ → ℂ) : yonZeroScaleS ε S = fun x t ↦
    ((ε ^ (-3 : ℤ) : ℝ) : ℂ) * S (ε ^ (-2 : ℤ) * x) (ε ^ (-4 : ℤ) * t) := by rfl

/-- Pointwise evaluation of `yonZeroScaleS`. -/
@[simp, grind =] theorem yonZeroScaleS_apply (ε : ℝ) (S : ℝ → ℝ → ℂ) (x t : ℝ) :
    yonZeroScaleS ε S x t =
      ((ε ^ (-3 : ℤ) : ℝ) : ℂ) * S (ε ^ (-2 : ℤ) * x) (ε ^ (-4 : ℤ) * t) := by rfl

/-- Scaling transformation on `L` for the `α = 0` system `(YO)`. -/
noncomputable def yonZeroScaleL (ε : ℝ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ε ^ (-4 : ℤ) * L (ε ^ (-2 : ℤ) * x) (ε ^ (-4 : ℤ) * t)

/-- Unfolding identity for `yonZeroScaleL`. -/
theorem yonZeroScaleL_def (ε : ℝ) (L : ℝ → ℝ → ℝ) :
    yonZeroScaleL ε L = fun x t ↦ ε ^ (-4 : ℤ) * L (ε ^ (-2 : ℤ) * x) (ε ^ (-4 : ℤ) * t) := by rfl

/-- Pointwise evaluation of `yonZeroScaleL`. -/
@[simp, grind =] theorem yonZeroScaleL_apply (ε : ℝ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonZeroScaleL ε L x t = ε ^ (-4 : ℤ) * L (ε ^ (-2 : ℤ) * x) (ε ^ (-4 : ℤ) * t) := by rfl

/-- Pointwise scaling invariance for the `α = 0` YON system when `ε ≠ 0`. -/
theorem isYONSolveAt_yonZeroScale_iff {β ε : ℝ} (hε : ε ≠ 0) {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    {x t : ℝ} : IsYONSolveAt 0 β (yonZeroScaleS ε S) (yonZeroScaleL ε L) x t ↔
      IsYONSolveAt 0 β S L (ε ^ (-2 : ℤ) * x) (ε ^ (-4 : ℤ) * t) := by
  have hz22 : ε ^ (-4 : ℤ) = (ε ^ (-2 : ℤ)) ^ 2 := by rw [← zpow_natCast, ← zpow_mul]; norm_num
  have hz44 : ε ^ (-4 : ℤ) * ε ^ (-4 : ℤ) = (ε ^ (-3 : ℤ)) ^ 2 * ε ^ (-2 : ℤ) := by
    rw [← zpow_natCast (ε ^ (-3 : ℤ)) 2, ← zpow_mul, ← zpow_add₀ hε, ← zpow_add₀ hε]; norm_num
  exact isYONSolveAt_affine_iff (ε ^ (-3 : ℤ)) 0 0 (ε ^ (-2 : ℤ)) (ε ^ (-4 : ℤ)) (ε ^ (-4 : ℤ))
    0 (zpow_ne_zero _ hε) (zpow_ne_zero _ hε) (zpow_ne_zero _ hε) (zpow_ne_zero _ hε) hz22 hz44
    (by ring) (by ring) (by rw [← hz22]; ring) (by ring) (by ring) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp)

/-- Pointwise scaling invariance for the `α = 0` YON system when `ε ≠ 0`. -/
theorem IsYONSolveAt.yonZeroScale {β ε : ℝ} (hε : ε ≠ 0) {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    {x t : ℝ} (h : IsYONSolveAt 0 β S L (ε ^ (-2 : ℤ) * x) (ε ^ (-4 : ℤ) * t)) :
    IsYONSolveAt 0 β (yonZeroScaleS ε S) (yonZeroScaleL ε L) x t :=
  (isYONSolveAt_yonZeroScale_iff hε).mpr h

/-- Global scaling invariance for the `α = 0` YON system when `ε ≠ 0`. -/
theorem IsYONSolve.yonZeroScale {β ε : ℝ} (hε : ε ≠ 0) {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    (h : IsYONSolve 0 β S L) : IsYONSolve 0 β (yonZeroScaleS ε S) (yonZeroScaleL ε L) :=
  isYONSolve_iff.mpr fun _ _ ↦ (isYONSolve_iff.mp h _ _).yonZeroScale hε

/-- Pointwise scaling invariance for `(YO)` when `ε ≠ 0`. -/
theorem IsYOSolveAt.yonZeroScale {ε : ℝ} (hε : ε ≠ 0) {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : IsYOSolveAt S L (ε ^ (-2 : ℤ) * x) (ε ^ (-4 : ℤ) * t)) :
    IsYOSolveAt (yonZeroScaleS ε S) (yonZeroScaleL ε L) x t :=
  isYOSolveAt_iff_isYONSolveAt.mpr ((isYOSolveAt_iff_isYONSolveAt.mp h).yonZeroScale hε)

/-- Global scaling invariance for `(YO)` when `ε ≠ 0`. -/
theorem IsYOSolve.yonZeroScale {ε : ℝ} (hε : ε ≠ 0) {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    (h : IsYOSolve S L) : IsYOSolve (yonZeroScaleS ε S) (yonZeroScaleL ε L) :=
  isYOSolve_iff.mpr fun _ _ ↦ (isYOSolve_iff.mp h _ _).yonZeroScale hε

/-- Scaling transformation on `S` for the `β = 0` system `(N)`. -/
noncomputable def yonBetaZeroScaleS (ε : ℝ) (S : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (ε⁻¹ : ℂ) * S (ε⁻¹ * x) (ε ^ (-2 : ℤ) * t)

/-- Unfolding identity for `yonBetaZeroScaleS`. -/
theorem yonBetaZeroScaleS_def (ε : ℝ) (S : ℝ → ℝ → ℂ) :
    yonBetaZeroScaleS ε S = fun x t ↦ (ε⁻¹ : ℂ) * S (ε⁻¹ * x) (ε ^ (-2 : ℤ) * t) := by rfl

/-- Pointwise evaluation of `yonBetaZeroScaleS`. -/
@[simp, grind =] theorem yonBetaZeroScaleS_apply (ε : ℝ) (S : ℝ → ℝ → ℂ) (x t : ℝ) :
    yonBetaZeroScaleS ε S x t = (ε⁻¹ : ℂ) * S (ε⁻¹ * x) (ε ^ (-2 : ℤ) * t) := by rfl

/-- Scaling transformation on `L` for the `β = 0` system `(N)`. -/
noncomputable def yonBetaZeroScaleL (ε : ℝ) (L : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ε⁻¹ * L (ε⁻¹ * x) (ε ^ (-2 : ℤ) * t)

/-- Unfolding identity for `yonBetaZeroScaleL`. -/
theorem yonBetaZeroScaleL_def (ε : ℝ) (L : ℝ → ℝ → ℝ) :
    yonBetaZeroScaleL ε L = fun x t ↦ ε⁻¹ * L (ε⁻¹ * x) (ε ^ (-2 : ℤ) * t) := by rfl

/-- Pointwise evaluation of `yonBetaZeroScaleL`. -/
@[simp, grind =] theorem yonBetaZeroScaleL_apply (ε : ℝ) (L : ℝ → ℝ → ℝ) (x t : ℝ) :
    yonBetaZeroScaleL ε L x t = ε⁻¹ * L (ε⁻¹ * x) (ε ^ (-2 : ℤ) * t) := by rfl

/-- Pointwise scaling invariance for the `β = 0` YON system when `ε ≠ 0`. -/
theorem isYONSolveAt_yonBetaZeroScale_iff {α ε : ℝ} (hε : ε ≠ 0) {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    {x t : ℝ} : IsYONSolveAt α 0 (yonBetaZeroScaleS ε S) (yonBetaZeroScaleL ε L) x t ↔
      IsYONSolveAt α 0 S L (ε⁻¹ * x) (ε ^ (-2 : ℤ) * t) := by
  have hz2 : ε ^ (-2 : ℤ) = ε⁻¹ ^ 2 := by rw [inv_pow, ← zpow_natCast, ← zpow_neg]; rfl
  exact isYONSolveAt_affine_iff ε⁻¹ 0 0 ε⁻¹ (ε ^ (-2 : ℤ)) ε⁻¹ 0 (inv_ne_zero hε) (inv_ne_zero hε)
    (zpow_ne_zero _ hε) (inv_ne_zero hε) hz2 (by rw [hz2]; ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Pointwise scaling invariance for the `β = 0` YON system when `ε ≠ 0`. -/
theorem IsYONSolveAt.yonBetaZeroScale {α ε : ℝ} (hε : ε ≠ 0) {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    {x t : ℝ} (h : IsYONSolveAt α 0 S L (ε⁻¹ * x) (ε ^ (-2 : ℤ) * t)) :
    IsYONSolveAt α 0 (yonBetaZeroScaleS ε S) (yonBetaZeroScaleL ε L) x t :=
  (isYONSolveAt_yonBetaZeroScale_iff hε).mpr h

/-- Global scaling invariance for the `β = 0` YON system when `ε ≠ 0`. -/
theorem IsYONSolve.yonBetaZeroScale {α ε : ℝ} (hε : ε ≠ 0) {S : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}
    (h : IsYONSolve α 0 S L) : IsYONSolve α 0 (yonBetaZeroScaleS ε S) (yonBetaZeroScaleL ε L) :=
  isYONSolve_iff.mpr fun _ _ ↦ (isYONSolve_iff.mp h _ _).yonBetaZeroScale hε

/-- Pointwise scaling invariance for `(N)` when `σ ^ 2 = 1` and `ε ≠ 0`. -/
theorem IsNewellSolveAt.scale {σ ε : ℝ} (hσ : σ ^ 2 = 1) (hε : ε ≠ 0) {S : ℝ → ℝ → ℂ}
    {L : ℝ → ℝ → ℝ} {x t : ℝ} (h : IsNewellSolveAt σ S L (ε⁻¹ * x) (ε ^ (-2 : ℤ) * t)) :
    IsNewellSolveAt σ (yonBetaZeroScaleS ε S) (yonBetaZeroScaleL ε L) x t := by
  rw [isNewellSolveAt_iff_isYONSolveAt hσ] at h ⊢
  rw [show (fun x' t' ↦ σ * yonBetaZeroScaleL ε L x' t') = yonBetaZeroScaleL ε
    (fun x' t' ↦ σ * L x' t') by ext x' t'; simp; ring]; exact h.yonBetaZeroScale hε

/-- Global scaling invariance for `(N)` when `σ ^ 2 = 1` and `ε ≠ 0`. -/
theorem IsNewellSolve.scale {σ ε : ℝ} (hσ : σ ^ 2 = 1) (hε : ε ≠ 0) {S : ℝ → ℝ → ℂ}
    {L : ℝ → ℝ → ℝ} (h : IsNewellSolve σ S L) :
    IsNewellSolve σ (yonBetaZeroScaleS ε S) (yonBetaZeroScaleL ε L) :=
  isNewellSolve_iff.mpr fun _ _ ↦ (isNewellSolve_iff.mp h _ _).scale hσ hε

end Papers.arxiv_2207_02499
