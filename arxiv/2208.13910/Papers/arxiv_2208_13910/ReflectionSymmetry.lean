module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleš Wodecki, Pavel Strachota, Tomáš
   Oberhuber, Kateřina Škardová, Monika Balázsová, "Numerical Optimization of the Dirichlet
   Boundary Condition in the Phase Field Model with an Application to Pure Substance
   Solidification", arXiv:2208.13910, https://arxiv.org/abs/2208.13910, DOI:
   https://doi.org/10.1016/j.camwa.2023.06.007. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13910.PhaseFieldSpaceTime
public import Papers.arxiv_2208_13910.ReactionTerms

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Spatial Reflection Symmetry for Forward and Adjoint Phase-Field Systems

Formalization of 1D spatial reflection invariance (`x ↦ L - x`), `L²`-energy uniqueness for the
coupled heat/Allen–Cahn forward and backward adjoint PDE systems on `[0, T] × [0, L]`, outward
boundary flux symmetry `-p₁_x(t, 0) = p₁_x(t, L)`, and symmetry preservation of gradient-descent
boundary control updates from Section 5.1.2 of Wodecki et al. (`PF-Adjoint1.tex`,
`arXiv:2208.13910v1`) under standard Lean axioms:

- Closure of `IsSpaceTimeC2OneDim T 0 L` under spatial reflection `x ↦ L - x`
  (`IsSpaceTimeC2OneDim.reflect`) and subtraction (`IsSpaceTimeC2OneDim.sub`).
- Reflection invariance of the 1D forward phase-field system (`IsOneDimPhaseFieldForward.reflect`)
  and backward adjoint system (`IsOneDimPhaseFieldAdjoint.reflect`) under symmetric initial,
  boundary, and target data.
- Coupled `L²`-energy Grönwall uniqueness for `C^{1,2}` forward solutions
  (`oneDimPhaseField_forward_unique`), uniform compact-domain Lipschitz continuity of
  `linearReaction` (`linearReaction_compact_lip`), and unconditional uniqueness of `C^{1,2}`
  backward adjoint solutions (`oneDimPhaseField_adjoint_unique`).
- Full 1D spatial reflection symmetry of `(y, ytilde, p₁, q₁)`, equality of outward boundary
  fluxes `-p₁_x(t, 0) = p₁_x(t, L)` (`oneDimPhaseField_symmetric_flux`), and symmetry of
  gradient-descent updates (`gradientDescentStepSymmetric`).

## Main declarations

* `Papers.arxiv_2208_13910.IsSpaceTimeC2OneDim.reflect`,
  `Papers.arxiv_2208_13910.IsSpaceTimeC2OneDim.sub`: spatial reflection and difference closure
  for `IsSpaceTimeC2OneDim`.
* `Papers.arxiv_2208_13910.IsOneDimPhaseFieldForward`,
  `Papers.arxiv_2208_13910.IsOneDimPhaseFieldAdjoint`: 1D forward and backward adjoint
  phase-field PDE systems on `[0, T] × [0, L]`.
* `Papers.arxiv_2208_13910.IsOneDimPhaseFieldForward.reflect`,
  `Papers.arxiv_2208_13910.IsOneDimPhaseFieldAdjoint.reflect`: reflection invariance under
  `x ↦ L - x`.
* `Papers.arxiv_2208_13910.oneDimPhaseField_forward_unique`,
  `Papers.arxiv_2208_13910.linearReaction_compact_lip`,
  `Papers.arxiv_2208_13910.oneDimPhaseField_adjoint_unique`: `L²`-energy uniqueness theorems and
  compact Lipschitz bound for `linearReaction`.
* `Papers.arxiv_2208_13910.oneDimPhaseField_symmetric_flux`,
  `Papers.arxiv_2208_13910.gradientDescentStepSymmetric`: outward flux symmetry and symmetric
  gradient-descent boundary control step.

## Source correspondence

* , , ,
  , , :
  `Papers.arxiv_2208_13910.IsOneDimPhaseFieldForward`,
  `Papers.arxiv_2208_13910.IsOneDimPhaseFieldForward.reflect`,
  `Papers.arxiv_2208_13910.oneDimPhaseField_forward_unique`.
* :
  `Papers.arxiv_2208_13910.linearReaction_compact_lip`.
* , ,
  :
  `Papers.arxiv_2208_13910.IsOneDimPhaseFieldAdjoint`,
  `Papers.arxiv_2208_13910.IsOneDimPhaseFieldAdjoint.reflect`,
  `Papers.arxiv_2208_13910.oneDimPhaseField_adjoint_unique`.
* , ,
  , :
  `Papers.arxiv_2208_13910.oneDimPhaseField_symmetric_flux`,
  `Papers.arxiv_2208_13910.gradientDescentStepSymmetric`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_13910

open Filter MeasureTheory Set
open scoped Topology

section ReflectionSymmetry

private lemma sliceCont {T L : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Icc 0 L)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (f t) (Icc 0 L) :=
  hf.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id)) fun _ hx ↦ ⟨ht, hx⟩

private lemma integral_add_cont {L : ℝ} (hL : 0 ≤ L) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L)) :
    (∫ x in (0 : ℝ)..L, f x + g x) = (∫ x in (0 : ℝ)..L, f x) + (∫ x in (0 : ℝ)..L, g x) :=
  intervalIntegral.integral_add (hf.intervalIntegrable_of_Icc hL) (hg.intervalIntegrable_of_Icc hL)

/-- Spatial reflection `x ↦ L - x` preserves `IsSpaceTimeC2OneDim T 0 L`, negating the first
spatial derivative `u_x`. -/
lemma IsSpaceTimeC2OneDim.reflect {T L : ℝ} {u u_t u_x u_xx : ℝ → ℝ → ℝ}
    (hu : IsSpaceTimeC2OneDim T 0 L u u_t u_x u_xx) :
    IsSpaceTimeC2OneDim T 0 L (fun t x ↦ u t (L - x)) (fun t x ↦ u_t t (L - x))
      (fun t x ↦ -u_x t (L - x)) (fun t x ↦ u_xx t (L - x)) := by
  have hmem : ∀ {x : ℝ}, x ∈ Icc 0 L → L - x ∈ Icc 0 L := fun ⟨h0, hL⟩ ↦
    ⟨sub_nonneg.mpr hL, sub_le_self L h0⟩
  have hrc : Continuous (fun p : ℝ × ℝ ↦ (p.1, L - p.2)) :=
    continuous_fst.prodMk (continuous_const.sub continuous_snd)
  have hmap : MapsTo (fun p : ℝ × ℝ ↦ (p.1, L - p.2)) (Icc 0 T ×ˢ Icc 0 L)
      (Icc 0 T ×ˢ Icc 0 L) := fun _ hp ↦ ⟨hp.1, hmem hp.2⟩
  refine (isSpaceTimeC2OneDim_iff T 0 L (fun t x ↦ u t (L - x)) (fun t x ↦ u_t t (L - x))
    (fun t x ↦ -u_x t (L - x)) (fun t x ↦ u_xx t (L - x))).mpr
    ⟨fun t ht x hx ↦ ((hu.hasDerivAt_space ht (hmem hx)).comp x
        ((hasDerivAt_id' x).const_sub L)).congr_deriv (by ring),
      fun t ht x hx ↦ (((hu.hasDerivAt_space2 ht (hmem hx)).comp x
        ((hasDerivAt_id' x).const_sub L)).neg).congr_deriv (by ring),
      fun t ht x hx ↦ hu.hasDerivAt_time ht (hmem hx),
      hu.continuousOn_val.comp hrc.continuousOn hmap,
      hu.continuousOn_dt.comp hrc.continuousOn hmap,
      (hu.continuousOn_dx.comp hrc.continuousOn hmap).neg,
      hu.continuousOn_dxx.comp hrc.continuousOn hmap⟩

/-- Pointwise subtraction preserves `IsSpaceTimeC2OneDim`. -/
lemma IsSpaceTimeC2OneDim.sub {T a b : ℝ} {u u_t u_x u_xx v v_t v_x v_xx : ℝ → ℝ → ℝ}
    (hu : IsSpaceTimeC2OneDim T a b u u_t u_x u_xx)
    (hv : IsSpaceTimeC2OneDim T a b v v_t v_x v_xx) :
    IsSpaceTimeC2OneDim T a b (fun t x ↦ u t x - v t x) (fun t x ↦ u_t t x - v_t t x)
      (fun t x ↦ u_x t x - v_x t x) (fun t x ↦ u_xx t x - v_xx t x) :=
  (isSpaceTimeC2OneDim_iff T a b _ _ _ _).mpr
    ⟨fun _ ht _ hx ↦ (hu.hasDerivAt_space ht hx).sub (hv.hasDerivAt_space ht hx),
      fun _ ht _ hx ↦ (hu.hasDerivAt_space2 ht hx).sub (hv.hasDerivAt_space2 ht hx),
      fun _ ht _ hx ↦ (hu.hasDerivAt_time ht hx).sub (hv.hasDerivAt_time ht hx),
      hu.continuousOn_val.sub hv.continuousOn_val,
      hu.continuousOn_dt.sub hv.continuousOn_dt,
      hu.continuousOn_dx.sub hv.continuousOn_dx,
      hu.continuousOn_dxx.sub hv.continuousOn_dxx⟩

private lemma IsSpaceTimeC2OneDim.const_mul {T a b : ℝ} (c : ℝ) {u u_t u_x u_xx : ℝ → ℝ → ℝ}
    (hu : IsSpaceTimeC2OneDim T a b u u_t u_x u_xx) :
    IsSpaceTimeC2OneDim T a b (fun t x ↦ c * u t x) (fun t x ↦ c * u_t t x)
      (fun t x ↦ c * u_x t x) (fun t x ↦ c * u_xx t x) :=
  (isSpaceTimeC2OneDim_iff T a b _ _ _ _).mpr
    ⟨fun _ ht _ hx ↦ (hu.hasDerivAt_space ht hx).const_mul c,
      fun _ ht _ hx ↦ (hu.hasDerivAt_space2 ht hx).const_mul c,
      fun _ ht _ hx ↦ (hu.hasDerivAt_time ht hx).const_mul c,
      continuousOn_const.mul hu.continuousOn_val,
      continuousOn_const.mul hu.continuousOn_dt,
      continuousOn_const.mul hu.continuousOn_dx,
      continuousOn_const.mul hu.continuousOn_dxx⟩

/-- Forward 1D coupled heat and Allen–Cahn PDE system on `[0, T] × [0, L]`. -/
def IsOneDimPhaseFieldForward (T L H γ ξ : ℝ) (f₀ : ℝ → ℝ → ℝ)
    (u_left u_right yb_left yb_right y_ini yt_ini : ℝ → ℝ)
    (y y_t y_x y_xx yt yt_t yt_x yt_xx : ℝ → ℝ → ℝ) : Prop :=
  IsSpaceTimeC2OneDim T 0 L y y_t y_x y_xx ∧ IsSpaceTimeC2OneDim T 0 L yt yt_t yt_x yt_xx ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, y_t t x = y_xx t x + H * yt_t t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
      γ * ξ ^ 2 * yt_t t x = ξ ^ 2 * yt_xx t x + f₀ (y t x) (yt t x)) ∧
    (∀ t ∈ Icc 0 T, y t 0 = u_left t ∧ y t L = u_right t) ∧
    (∀ t ∈ Icc 0 T, yt t 0 = yb_left t ∧ yt t L = yb_right t) ∧
    (∀ x ∈ Icc 0 L, y 0 x = y_ini x ∧ yt 0 x = yt_ini x)

/-- Characterization of `IsOneDimPhaseFieldForward`. -/
@[simp, grind =] lemma isOneDimPhaseFieldForward_iff (T L H γ ξ : ℝ) (f₀ : ℝ → ℝ → ℝ)
    (u_left u_right yb_left yb_right y_ini yt_ini : ℝ → ℝ)
    (y y_t y_x y_xx yt yt_t yt_x yt_xx : ℝ → ℝ → ℝ) :
    IsOneDimPhaseFieldForward T L H γ ξ f₀ u_left u_right yb_left yb_right y_ini yt_ini
        y y_t y_x y_xx yt yt_t yt_x yt_xx ↔
      IsSpaceTimeC2OneDim T 0 L y y_t y_x y_xx ∧ IsSpaceTimeC2OneDim T 0 L yt yt_t yt_x yt_xx ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, y_t t x = y_xx t x + H * yt_t t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
          γ * ξ ^ 2 * yt_t t x = ξ ^ 2 * yt_xx t x + f₀ (y t x) (yt t x)) ∧
        (∀ t ∈ Icc 0 T, y t 0 = u_left t ∧ y t L = u_right t) ∧
        (∀ t ∈ Icc 0 T, yt t 0 = yb_left t ∧ yt t L = yb_right t) ∧
        (∀ x ∈ Icc 0 L, y 0 x = y_ini x ∧ yt 0 x = yt_ini x) := by rfl

/-- Backward 1D coupled adjoint PDE system for `(p₁, q₁)` on `[0, T] × [0, L]`. -/
def IsOneDimPhaseFieldAdjoint (T L H γ ξ : ℝ) (r₁ r₂ : ℝ → ℝ → ℝ) (yt_f : ℝ → ℝ)
    (y yt p₁ p₁_t p₁_x p₁_xx q₁ q₁_t q₁_x q₁_xx : ℝ → ℝ → ℝ) : Prop :=
  IsSpaceTimeC2OneDim T 0 L p₁ p₁_t p₁_x p₁_xx ∧
    IsSpaceTimeC2OneDim T 0 L q₁ q₁_t q₁_x q₁_xx ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, p₁_t t x + p₁_xx t x = r₁ (y t x) (yt t x) * q₁ t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
      γ * ξ ^ 2 * q₁_t t x + ξ ^ 2 * q₁_xx t x = H * p₁_t t x + r₂ (y t x) (yt t x) * q₁ t x) ∧
    (∀ t ∈ Icc 0 T, p₁ t 0 = 0 ∧ p₁ t L = 0 ∧ q₁ t 0 = 0 ∧ q₁ t L = 0) ∧
    (∀ x ∈ Icc 0 L, p₁ T x = 0 ∧ γ * ξ ^ 2 * q₁ T x = yt_f x - yt T x)

/-- Characterization of `IsOneDimPhaseFieldAdjoint`. -/
@[simp, grind =] lemma isOneDimPhaseFieldAdjoint_iff (T L H γ ξ : ℝ) (r₁ r₂ : ℝ → ℝ → ℝ)
    (yt_f : ℝ → ℝ) (y yt p₁ p₁_t p₁_x p₁_xx q₁ q₁_t q₁_x q₁_xx : ℝ → ℝ → ℝ) :
    IsOneDimPhaseFieldAdjoint T L H γ ξ r₁ r₂ yt_f y yt p₁ p₁_t p₁_x p₁_xx q₁ q₁_t q₁_x q₁_xx ↔
      IsSpaceTimeC2OneDim T 0 L p₁ p₁_t p₁_x p₁_xx ∧
        IsSpaceTimeC2OneDim T 0 L q₁ q₁_t q₁_x q₁_xx ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, p₁_t t x + p₁_xx t x = r₁ (y t x) (yt t x) * q₁ t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, γ * ξ ^ 2 * q₁_t t x + ξ ^ 2 * q₁_xx t x =
          H * p₁_t t x + r₂ (y t x) (yt t x) * q₁ t x) ∧
        (∀ t ∈ Icc 0 T, p₁ t 0 = 0 ∧ p₁ t L = 0 ∧ q₁ t 0 = 0 ∧ q₁ t L = 0) ∧
        (∀ x ∈ Icc 0 L, p₁ T x = 0 ∧ γ * ξ ^ 2 * q₁ T x = yt_f x - yt T x) := by rfl

/-- Spatial reflection `x ↦ L - x` preserves the forward 1D heat/Allen–Cahn system under
symmetric boundary and initial data. -/
theorem IsOneDimPhaseFieldForward.reflect {T L H γ ξ : ℝ} {f₀ : ℝ → ℝ → ℝ}
    {u_left u_right yb_left yb_right y_ini yt_ini : ℝ → ℝ}
    {y y_t y_x y_xx yt yt_t yt_x yt_xx : ℝ → ℝ → ℝ}
    (hf : IsOneDimPhaseFieldForward T L H γ ξ f₀ u_left u_right yb_left yb_right
      y_ini yt_ini y y_t y_x y_xx yt yt_t yt_x yt_xx)
    (hu_sym : ∀ t ∈ Icc 0 T, u_left t = u_right t)
    (hyb_sym : ∀ t ∈ Icc 0 T, yb_left t = yb_right t)
    (hini_y : ∀ x ∈ Icc 0 L, y_ini (L - x) = y_ini x)
    (hini_yt : ∀ x ∈ Icc 0 L, yt_ini (L - x) = yt_ini x) :
    IsOneDimPhaseFieldForward T L H γ ξ f₀ u_left u_right yb_left yb_right y_ini yt_ini
      (fun t x ↦ y t (L - x)) (fun t x ↦ y_t t (L - x)) (fun t x ↦ -y_x t (L - x))
      (fun t x ↦ y_xx t (L - x)) (fun t x ↦ yt t (L - x)) (fun t x ↦ yt_t t (L - x))
      (fun t x ↦ -yt_x t (L - x)) (fun t x ↦ yt_xx t (L - x)) := by
  have hmem : ∀ {x : ℝ}, x ∈ Icc 0 L → L - x ∈ Icc 0 L := fun ⟨h0, hL⟩ ↦
    ⟨sub_nonneg.mpr hL, sub_le_self L h0⟩
  rcases hf with ⟨hy, hyt, heq_y, heq_yt, hbc_y, hbc_yt, hic⟩
  refine ⟨hy.reflect, hyt.reflect, fun t ht x hx ↦ heq_y t ht (L - x) (hmem hx),
    fun t ht x hx ↦ heq_yt t ht (L - x) (hmem hx),
    fun t ht ↦ ⟨by dsimp only; rw [sub_zero, (hbc_y t ht).2, ← hu_sym t ht],
      by dsimp only; rw [sub_self, (hbc_y t ht).1, hu_sym t ht]⟩,
    fun t ht ↦ ⟨by dsimp only; rw [sub_zero, (hbc_yt t ht).2, ← hyb_sym t ht],
      by dsimp only; rw [sub_self, (hbc_yt t ht).1, hyb_sym t ht]⟩,
    fun x hx ↦ ⟨by dsimp only; rw [(hic (L - x) (hmem hx)).1, hini_y x hx],
      by dsimp only; rw [(hic (L - x) (hmem hx)).2, hini_yt x hx]⟩⟩

/-- Spatial reflection `x ↦ L - x` preserves the backward 1D adjoint PDE system under symmetric
target profile `yt_f(L - x) = yt_f(x)`. -/
theorem IsOneDimPhaseFieldAdjoint.reflect {T L H γ ξ : ℝ} {r₁ r₂ : ℝ → ℝ → ℝ}
    {yt_f : ℝ → ℝ} {y yt p₁ p₁_t p₁_x p₁_xx q₁ q₁_t q₁_x q₁_xx : ℝ → ℝ → ℝ}
    (ha : IsOneDimPhaseFieldAdjoint T L H γ ξ r₁ r₂ yt_f y yt
      p₁ p₁_t p₁_x p₁_xx q₁ q₁_t q₁_x q₁_xx)
    (htf_sym : ∀ x ∈ Icc 0 L, yt_f (L - x) = yt_f x) :
    IsOneDimPhaseFieldAdjoint T L H γ ξ r₁ r₂ yt_f (fun t x ↦ y t (L - x))
      (fun t x ↦ yt t (L - x)) (fun t x ↦ p₁ t (L - x)) (fun t x ↦ p₁_t t (L - x))
      (fun t x ↦ -p₁_x t (L - x)) (fun t x ↦ p₁_xx t (L - x)) (fun t x ↦ q₁ t (L - x))
      (fun t x ↦ q₁_t t (L - x)) (fun t x ↦ -q₁_x t (L - x)) (fun t x ↦ q₁_xx t (L - x)) := by
  have hmem : ∀ {x : ℝ}, x ∈ Icc 0 L → L - x ∈ Icc 0 L := fun ⟨h0, hL⟩ ↦
    ⟨sub_nonneg.mpr hL, sub_le_self L h0⟩
  rcases ha with ⟨hp, hq, heq_p, heq_q, hbc, hterm⟩
  refine ⟨hp.reflect, hq.reflect, fun t ht x hx ↦ heq_p t ht (L - x) (hmem hx),
    fun t ht x hx ↦ heq_q t ht (L - x) (hmem hx),
    fun t ht ↦ ⟨by dsimp only; rw [sub_zero, (hbc t ht).2.1],
      by dsimp only; rw [sub_self, (hbc t ht).1],
      by dsimp only; rw [sub_zero, (hbc t ht).2.2.2],
      by dsimp only; rw [sub_self, (hbc t ht).2.2.1]⟩,
    fun x hx ↦ ⟨(hterm (L - x) (hmem hx)).1,
      by dsimp only; rw [(hterm (L - x) (hmem hx)).2, htf_sym x hx]⟩⟩

private lemma exp_energy_zero {T C : ℝ} (hT : 0 < T) {E : ℝ → ℝ}
    (hE_cont : ContinuousOn E (Icc 0 T)) (hE_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hE_zero : E 0 = 0)
    (hE_deriv : ∀ t ∈ Ioo 0 T, ∃ E' : ℝ, HasDerivAt E E' t ∧ E' ≤ C * E t) :
    ∀ t ∈ Icc 0 T, E t = 0 := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-C * t) * E t
  have hφ_diff : ∀ t ∈ Ioo 0 T, ∃ d : ℝ, HasDerivAt φ d t ∧ d ≤ 0 := fun t ht ↦ by
    obtain ⟨E', hE', hle⟩ := hE_deriv t ht
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-C * s)) (-C * Real.exp (-C * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-C)).exp
    exact ⟨_, hexp.mul hE', by nlinarith [Real.exp_pos (-C * t)]⟩
  have hφ_anti : AntitoneOn φ (Icc 0 T) := antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hE_cont)
    (fun t ht ↦ (hφ_diff t (interior_Icc (a := 0) (b := T) ▸
      ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      obtain ⟨_, hd, hle⟩ := hφ_diff t (interior_Icc (a := 0) (b := T) ▸ ht); rwa [hd.deriv]
  intro t ht
  have hle : φ t ≤ φ 0 := hφ_anti (left_mem_Icc.mpr hT.le) ht ht.1
  rw [show φ 0 = 0 from by simp [φ, hE_zero] ] at hle
  exact le_antisymm (nonpos_of_mul_nonpos_right hle (Real.exp_pos (-C * t))) (hE_nonneg t ht)

private lemma hasDerivAt_integral_sq {T L : ℝ} (hL : 0 ≤ L)
    {u u_t u_x u_xx : ℝ → ℝ → ℝ} (hu : IsSpaceTimeC2OneDim T 0 L u u_t u_x u_xx)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..L, (u t x) ^ 2)
      (∫ x in (0 : ℝ)..L, 2 * u t₀ x * u_t t₀ x) t₀ := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((hu.continuousOn_val.mul hu.continuousOn_dt).const_mul 2)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ (u t x) ^ 2) (F' := fun t x ↦ 2 * u t x * u_t t x) (bound := fun _ ↦ B)
    (isOpen_Ioo.mem_nhds ht₀) ?_
    (((sliceCont hu.continuousOn_val (Ioo_subset_Icc_self ht₀)).pow 2).intervalIntegrable_of_Icc
      hL) ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht; rw [Set.uIoc_of_le hL]
    exact (((sliceCont hu.continuousOn_val (Ioo_subset_Icc_self ht)).pow 2).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [Set.uIoc_of_le hL]
    exact (((((sliceCont hu.continuousOn_val (Ioo_subset_Icc_self ht₀)).const_mul 2).mul
      (sliceCont hu.continuousOn_dt (Ioo_subset_Icc_self ht₀)))).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · refine Filter.Eventually.of_forall fun x hx t ht ↦ ?_; rw [Set.uIoc_of_le hL] at hx
    simpa [Function.uncurry, mul_assoc] using
      hB (t, x) ⟨Ioo_subset_Icc_self ht, Set.Ioc_subset_Icc_self hx⟩
  · refine Filter.Eventually.of_forall fun x hx t ht ↦ ?_; rw [Set.uIoc_of_le hL] at hx
    exact ((hu.hasDerivAt_time (Ioo_subset_Icc_self ht)
      (Set.Ioc_subset_Icc_self hx)).pow 2).congr_deriv (by ring)

private lemma continuousOn_integral_sq {T L : ℝ} (hL : 0 ≤ L)
    {u u_t u_x u_xx : ℝ → ℝ → ℝ} (hu : IsSpaceTimeC2OneDim T 0 L u u_t u_x u_xx) :
    ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..L, (u t x) ^ 2) (Icc 0 T) := by
  have hu2 := hu.continuousOn_val.pow 2
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hu2
  intro t₀ ht₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ B)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht; rw [Set.uIoc_of_le hL]
    exact (((sliceCont hu.continuousOn_val ht).pow 2).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine Filter.Eventually.of_forall fun x hx ↦ ?_; rw [Set.uIoc_of_le hL] at hx
    exact hB (t, x) ⟨ht, Set.Ioc_subset_Icc_self hx⟩
  · refine Filter.Eventually.of_forall fun x hx ↦ ?_; rw [Set.uIoc_of_le hL] at hx
    exact (hu2.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
      (fun _ ht ↦ ⟨ht, Set.Ioc_subset_Icc_self hx⟩)).continuousWithinAt ht₀

private lemma ibp_zero_dirichlet {T L : ℝ} (hL : 0 ≤ L)
    {u u_t u_x u_xx v v_t v_x v_xx : ℝ → ℝ → ℝ}
    (hu : IsSpaceTimeC2OneDim T 0 L u u_t u_x u_xx)
    (hv : IsSpaceTimeC2OneDim T 0 L v v_t v_x v_xx)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hv0 : v t 0 = 0) (hvL : v t L = 0) :
    (∫ x in (0 : ℝ)..L, u_xx t x * v t x) = -∫ x in (0 : ℝ)..L, u_x t x * v_x t x := by
  have hIcc : Set.uIcc (0 : ℝ) L = Icc 0 L := Set.uIcc_of_le hL
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
    (u := u_x t) (v := v t) (u' := u_xx t) (v' := v_x t)
    (fun x hx ↦ hu.hasDerivAt_space2 ht (hIcc ▸ hx))
    (fun x hx ↦ hv.hasDerivAt_space ht (hIcc ▸ hx))
    ((sliceCont hu.continuousOn_dxx ht).intervalIntegrable_of_Icc hL)
    ((sliceCont hv.continuousOn_dx ht).intervalIntegrable_of_Icc hL)
  rw [hv0, hvL, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have heq : (∫ x in (0 : ℝ)..L, u_xx t x * v t x) = ∫ x in (0 : ℝ)..L, v t x * u_xx t x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  linarith

private lemma integral_lap_diag_nonpos {T L : ℝ} (κ c d : ℝ) (hL : 0 ≤ L) (hκ : 0 < κ)
    (hdisc : c ^ 2 ≤ 4 * κ * d) {u u_t u_x u_xx v v_t v_x v_xx : ℝ → ℝ → ℝ}
    (hu : IsSpaceTimeC2OneDim T 0 L u u_t u_x u_xx)
    (hv : IsSpaceTimeC2OneDim T 0 L v v_t v_x v_xx)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hu0 : u t 0 = 0) (huL : u t L = 0)
    (hv0 : v t 0 = 0) (hvL : v t L = 0) :
    (∫ x in (0 : ℝ)..L, κ * (u_xx t x * u t x) + c * (u_xx t x * v t x) +
      d * (v_xx t x * v t x)) ≤ 0 := by
  have huc := sliceCont hu.continuousOn_val ht; have hux := sliceCont hu.continuousOn_dx ht
  have huxx := sliceCont hu.continuousOn_dxx ht; have hvc := sliceCont hv.continuousOn_val ht
  have hvx := sliceCont hv.continuousOn_dx ht; have hvxx := sliceCont hv.continuousOn_dxx ht
  rw [integral_add_cont hL (fun x ↦ κ * (u_xx t x * u t x) + c * (u_xx t x * v t x))
        (fun x ↦ d * (v_xx t x * v t x))
        (((huxx.mul huc).const_mul κ).add ((huxx.mul hvc).const_mul c))
        ((hvxx.mul hvc).const_mul d),
      integral_add_cont hL (fun x ↦ κ * (u_xx t x * u t x)) (fun x ↦ c * (u_xx t x * v t x))
        ((huxx.mul huc).const_mul κ) ((huxx.mul hvc).const_mul c),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      ibp_zero_dirichlet hL hu hu ht hu0 huL, ibp_zero_dirichlet hL hu hv ht hv0 hvL,
      ibp_zero_dirichlet hL hv hv ht hv0 hvL, mul_neg, mul_neg, mul_neg,
      ← intervalIntegral.integral_const_mul κ, ← intervalIntegral.integral_const_mul c,
      ← intervalIntegral.integral_const_mul d, ← neg_add, ← neg_add,
      ← integral_add_cont hL (fun x ↦ κ * (u_x t x * u_x t x)) (fun x ↦ c * (u_x t x * v_x t x))
        ((hux.mul hux).const_mul κ) ((hux.mul hvx).const_mul c),
      ← integral_add_cont hL (fun x ↦ κ * (u_x t x * u_x t x) + c * (u_x t x * v_x t x))
        (fun x ↦ d * (v_x t x * v_x t x))
        (((hux.mul hux).const_mul κ).add ((hux.mul hvx).const_mul c)) ((hvx.mul hvx).const_mul d)]
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..L,
      κ * (u_x t x * u_x t x) + c * (u_x t x * v_x t x) + d * (v_x t x * v_x t x) := by
    refine intervalIntegral.integral_nonneg hL fun x _ ↦ ?_
    have hquad : κ * (u_x t x * u_x t x) + c * (u_x t x * v_x t x) + d * (v_x t x * v_x t x) =
        (κ * u_x t x + (c / 2) * v_x t x) ^ 2 / κ +
          ((4 * κ * d - c ^ 2) / (4 * κ)) * (v_x t x) ^ 2 := by field_simp [hκ.ne']; ring
    rw [hquad]
    have h1 : 0 ≤ (κ * u_x t x + (c / 2) * v_x t x) ^ 2 / κ := by positivity
    have h2 : 0 ≤ ((4 * κ * d - c ^ 2) / (4 * κ)) * (v_x t x) ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hdisc) (by positivity)) (sq_nonneg _)
    linarith
  linarith

private lemma coupledEnergy_eq_zero {T L a b C : ℝ} (hT : 0 < T) (hL : 0 < L)
    (ha : 0 < a) (hb : 0 < b) {U U_t U_x U_xx z z_t z_x z_xx : ℝ → ℝ → ℝ}
    (hU : IsSpaceTimeC2OneDim T 0 L U U_t U_x U_xx)
    (hz : IsSpaceTimeC2OneDim T 0 L z z_t z_x z_xx)
    (hU0 : ∀ x ∈ Icc 0 L, U 0 x = 0) (hz0 : ∀ x ∈ Icc 0 L, z 0 x = 0)
    (hd : ∀ t ∈ Ioo 0 T,
      (∫ x in (0 : ℝ)..L, a * (U t x * U_t t x) + b * (z t x * z_t t x)) ≤
        (∫ x in (0 : ℝ)..L, C * ((a / 2) * (U t x) ^ 2 + (b / 2) * (z t x) ^ 2))) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, U t x = 0 ∧ z t x = 0 := by
  have hi0 : ∀ {g : ℝ → ℝ}, (∀ x ∈ Icc 0 L, g x = 0) → (∫ x in (0 : ℝ)..L, (g x) ^ 2) = 0 :=
    fun hg ↦ (intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hL.le] at hx; rw [hg x hx, zero_pow two_ne_zero]).trans
      intervalIntegral.integral_zero
  have hE_all := exp_energy_zero hT
    (((continuousOn_integral_sq hL.le hU).const_mul (a / 2)).add
      ((continuousOn_integral_sq hL.le hz).const_mul (b / 2)))
    (fun t _ ↦ by
      have h1 : 0 ≤ ∫ x in (0 : ℝ)..L, (U t x) ^ 2 :=
        intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
      have h2 : 0 ≤ ∫ x in (0 : ℝ)..L, (z t x) ^ 2 :=
        intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
      change 0 ≤ (a / 2) * _ + (b / 2) * _; positivity)
    (by change (a / 2) * _ + (b / 2) * _ = 0; rw [hi0 hU0, hi0 hz0]; ring)
    fun t ht ↦ by
      have ht' := Ioo_subset_Icc_self ht
      have hUc := sliceCont hU.continuousOn_val ht'
      have hUtc := sliceCont hU.continuousOn_dt ht'
      have hzc := sliceCont hz.continuousOn_val ht'
      have hztc := sliceCont hz.continuousOn_dt ht'
      refine ⟨_, ((hasDerivAt_integral_sq hL.le hU ht).const_mul (a / 2)).add
        ((hasDerivAt_integral_sq hL.le hz ht).const_mul (b / 2)), ?_⟩
      have hlhs : (a / 2) * (∫ x in (0 : ℝ)..L, 2 * U t x * U_t t x) +
          (b / 2) * (∫ x in (0 : ℝ)..L, 2 * z t x * z_t t x) =
          ∫ x in (0 : ℝ)..L, a * (U t x * U_t t x) + b * (z t x * z_t t x) := by
        rw [integral_add_cont hL.le (fun x ↦ a * (U t x * U_t t x))
              (fun x ↦ b * (z t x * z_t t x))
              ((hUc.mul hUtc).const_mul a) ((hzc.mul hztc).const_mul b),
            ← intervalIntegral.integral_const_mul (a / 2),
            ← intervalIntegral.integral_const_mul (b / 2)]
        congr 1 <;> exact intervalIntegral.integral_congr fun x _ ↦ by ring
      have hrhs : (∫ x in (0 : ℝ)..L, C * ((a / 2) * (U t x) ^ 2 + (b / 2) * (z t x) ^ 2)) =
          C * ((a / 2) * (∫ x in (0 : ℝ)..L, (U t x) ^ 2) +
            (b / 2) * (∫ x in (0 : ℝ)..L, (z t x) ^ 2)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_add_cont hL.le (fun x ↦ (a / 2) * (U t x) ^ 2) (fun x ↦ (b / 2) * (z t x) ^ 2)
            ((hUc.pow 2).const_mul (a / 2)) ((hzc.pow 2).const_mul (b / 2)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      change (a / 2) * _ + (b / 2) * _ ≤ C * ((a / 2) * _ + (b / 2) * _); linarith [hd t ht]
  intro t ht x hx
  have hEt : (a / 2) * (∫ y in (0 : ℝ)..L, (U t y) ^ 2) +
      (b / 2) * (∫ y in (0 : ℝ)..L, (z t y) ^ 2) = 0 := hE_all t ht
  have h1 : 0 ≤ (a / 2) * ∫ y in (0 : ℝ)..L, (U t y) ^ 2 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ (b / 2) * ∫ y in (0 : ℝ)..L, (z t y) ^ 2 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
  have hzero : ∀ (g : ℝ → ℝ), ContinuousOn g (Icc 0 L) →
      (∫ y in (0 : ℝ)..L, (g y) ^ 2) = 0 → g x = 0 := fun g hg hint ↦ by
    by_contra hne
    have hpos := intervalIntegral.integral_pos hL (hg.pow 2) (fun _ _ ↦ sq_nonneg _)
      ⟨x, hx, sq_pos_of_ne_zero hne⟩
    change 0 < ∫ y in (0 : ℝ)..L, (g y) ^ 2 at hpos; linarith
  exact ⟨hzero (U t) (sliceCont hU.continuousOn_val ht)
      ((mul_eq_zero.mp (by linarith : (a / 2) * _ = 0)).resolve_left (by positivity)),
    hzero (z t) (sliceCont hz.continuousOn_val ht)
      ((mul_eq_zero.mp (by linarith : (b / 2) * _ = 0)).resolve_left (by positivity))⟩

private lemma forward_pointwise_bound {H γ ξ κ K C w u u_t w_xx z z_t z_xx df : ℝ}
    (hγ : 0 < γ) (hξ : 0 < ξ) (hκ : 0 < κ) (hC1 : κ * |K| ≤ C)
    (hC2 : |K| * (2 * |H| + 3) / (γ * ξ ^ 2) ≤ C) (hw : w = u + H * z)
    (hu_eq : u_t = w_xx) (hz_eq : γ * ξ ^ 2 * z_t = ξ ^ 2 * z_xx + df)
    (hLip : |df| ≤ K * (|w| + |z|)) :
    u * u_t + (κ * γ * ξ ^ 2) * (z * z_t) ≤ (w_xx * u + (κ * ξ ^ 2) * (z_xx * z)) +
        C * ((1 / 2) * u ^ 2 + (κ * γ * ξ ^ 2 / 2) * z ^ 2) := by
  have hpt : u * u_t + (κ * γ * ξ ^ 2) * (z * z_t) - (w_xx * u + (κ * ξ ^ 2) * (z_xx * z)) =
      κ * df * z := by
    calc _ = u * (u_t - w_xx) + κ * (γ * ξ ^ 2 * z_t - ξ ^ 2 * z_xx) * z := by ring
      _ = κ * df * z := by rw [hu_eq, hz_eq]; ring
  have hw_abs : |w| ≤ |u| + |H| * |z| := by
    rw [hw]; exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
  have hdf_le : |df| ≤ |K| * (|u| + (|H| + 1) * |z|) :=
    hLip.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg K)))
  have h1 : κ * df * z ≤ κ * |K| * (|u| * |z| + (|H| + 1) * z ^ 2) := by
    calc κ * df * z ≤ κ * (|df| * |z|) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_mul _ _)) hκ.le
      _ ≤ κ * (|K| * (|u| + (|H| + 1) * |z|) * |z|) := by gcongr
      _ = _ := by rw [← sq_abs z]; ring
  have ham : |u| * |z| ≤ (1 / 2) * u ^ 2 + (1 / 2) * z ^ 2 := by
    nlinarith [sq_nonneg (|u| - |z|), sq_abs u, sq_abs z]
  have hC2' : κ * |K| * (1 / 2 + (|H| + 1)) ≤ C * (κ * γ * ξ ^ 2 / 2) := by
    have heq : (|K| * (2 * |H| + 3) / (γ * ξ ^ 2)) * (κ * γ * ξ ^ 2 / 2) =
        κ * |K| * (1 / 2 + (|H| + 1)) := by field_simp [hγ.ne', hξ.ne']; ring
    exact heq ▸ mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hC0 : 0 ≤ C := le_trans (by positivity) hC1
  have hbound : κ * df * z ≤ C * ((1 / 2) * u ^ 2 + (κ * γ * ξ ^ 2 / 2) * z ^ 2) := by
    calc κ * df * z ≤ κ * |K| * (|u| * |z| + (|H| + 1) * z ^ 2) := h1
      _ ≤ κ * |K| * ((1 / 2) * u ^ 2 + (1 / 2 + (|H| + 1)) * z ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [ham]) (by positivity)
      _ = (κ * |K|) * ((1 / 2) * u ^ 2) + (κ * |K| * (1 / 2 + (|H| + 1))) * z ^ 2 := by ring
      _ ≤ C * ((1 / 2) * u ^ 2) + (C * (κ * γ * ξ ^ 2 / 2)) * z ^ 2 := by gcongr
      _ = _ := by ring
  linarith

/-- Uniqueness of `C^{1,2}` solutions to the forward 1D heat + Allen–Cahn system on
`[0, T] × [0, L]` under a Lipschitz bound on `f₀` along the two solutions. -/
theorem oneDimPhaseField_forward_unique {T L H γ ξ K : ℝ} (hT : 0 < T) (hL : 0 < L)
    (hγ : 0 < γ) (hξ : 0 < ξ) {f₀ : ℝ → ℝ → ℝ}
    {u_left u_right yb_left yb_right y_ini yt_ini : ℝ → ℝ}
    {y₁ y₁_t y₁_x y₁_xx yt₁ yt₁_t yt₁_x yt₁_xx : ℝ → ℝ → ℝ}
    {y₂ y₂_t y₂_x y₂_xx yt₂ yt₂_t yt₂_x yt₂_xx : ℝ → ℝ → ℝ}
    (hf₁ : IsOneDimPhaseFieldForward T L H γ ξ f₀ u_left u_right yb_left yb_right
      y_ini yt_ini y₁ y₁_t y₁_x y₁_xx yt₁ yt₁_t yt₁_x yt₁_xx)
    (hf₂ : IsOneDimPhaseFieldForward T L H γ ξ f₀ u_left u_right yb_left yb_right
      y_ini yt_ini y₂ y₂_t y₂_x y₂_xx yt₂ yt₂_t yt₂_x yt₂_xx)
    (hLip : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
      |f₀ (y₁ t x) (yt₁ t x) - f₀ (y₂ t x) (yt₂ t x)| ≤
        K * (|y₁ t x - y₂ t x| + |yt₁ t x - yt₂ t x|)) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, y₁ t x = y₂ t x ∧ yt₁ t x = yt₂ t x := by
  let w := fun t x ↦ y₁ t x - y₂ t x; let w_t := fun t x ↦ y₁_t t x - y₂_t t x
  let w_x := fun t x ↦ y₁_x t x - y₂_x t x; let w_xx := fun t x ↦ y₁_xx t x - y₂_xx t x
  let z := fun t x ↦ yt₁ t x - yt₂ t x; let z_t := fun t x ↦ yt₁_t t x - yt₂_t t x
  let z_x := fun t x ↦ yt₁_x t x - yt₂_x t x; let z_xx := fun t x ↦ yt₁_xx t x - yt₂_xx t x
  have hw : IsSpaceTimeC2OneDim T 0 L w w_t w_x w_xx := hf₁.1.sub hf₂.1
  have hz : IsSpaceTimeC2OneDim T 0 L z z_t z_x z_xx := hf₁.2.1.sub hf₂.2.1
  let U := fun t x ↦ w t x - H * z t x; let U_t := fun t x ↦ w_t t x - H * z_t t x
  let U_x := fun t x ↦ w_x t x - H * z_x t x; let U_xx := fun t x ↦ w_xx t x - H * z_xx t x
  have hU : IsSpaceTimeC2OneDim T 0 L U U_t U_x U_xx := hw.sub (hz.const_mul H)
  set κ : ℝ := (H ^ 2 + 1) / (4 * ξ ^ 2)
  have hκ_pos : 0 < κ := div_pos (by positivity) (by positivity)
  set C : ℝ := max (κ * |K|) (|K| * (2 * |H| + 3) / (γ * ξ ^ 2))
  have hzero := coupledEnergy_eq_zero hT hL one_pos (by positivity : 0 < κ * γ * ξ ^ 2) hU hz
    (fun x hx ↦ by
      change (y₁ 0 x - y₂ 0 x) - H * (yt₁ 0 x - yt₂ 0 x) = 0
      rw [(hf₁.2.2.2.2.2.2 x hx).1, (hf₂.2.2.2.2.2.2 x hx).1,
        (hf₁.2.2.2.2.2.2 x hx).2, (hf₂.2.2.2.2.2.2 x hx).2]; ring)
    (fun x hx ↦ by
      dsimp only [z]; rw [(hf₁.2.2.2.2.2.2 x hx).2, (hf₂.2.2.2.2.2.2 x hx).2, sub_self])
    (C := C) fun t ht ↦ by
      have ht' := Ioo_subset_Icc_self ht
      have hw0 : w t 0 = 0 := by simp [w, (hf₁.2.2.2.2.1 t ht').1, (hf₂.2.2.2.2.1 t ht').1]
      have hwL : w t L = 0 := by simp [w, (hf₁.2.2.2.2.1 t ht').2, (hf₂.2.2.2.2.1 t ht').2]
      have hz0 : z t 0 = 0 := by simp [z, (hf₁.2.2.2.2.2.1 t ht').1, (hf₂.2.2.2.2.2.1 t ht').1]
      have hzL : z t L = 0 := by simp [z, (hf₁.2.2.2.2.2.1 t ht').2, (hf₂.2.2.2.2.2.1 t ht').2]
      have hi_lhs : IntervalIntegrable (fun x ↦ 1 * (U t x * U_t t x) +
          (κ * γ * ξ ^ 2) * (z t x * z_t t x)) volume 0 L :=
        ((((sliceCont hU.continuousOn_val ht').mul
            (sliceCont hU.continuousOn_dt ht')).const_mul _).add
          (((sliceCont hz.continuousOn_val ht').mul
            (sliceCont hz.continuousOn_dt ht')).const_mul _)).intervalIntegrable_of_Icc hL.le
      have hi_diss : IntervalIntegrable (fun x ↦ w_xx t x * U t x +
          (κ * ξ ^ 2) * (z_xx t x * z t x)) volume 0 L :=
        (((sliceCont hw.continuousOn_dxx ht').mul (sliceCont hU.continuousOn_val ht')).add
          (((sliceCont hz.continuousOn_dxx ht').mul
            (sliceCont hz.continuousOn_val ht')).const_mul _)).intervalIntegrable_of_Icc hL.le
      have hi_rhs : IntervalIntegrable (fun x ↦ C * ((1 / 2) * (U t x) ^ 2 +
          (κ * γ * ξ ^ 2 / 2) * (z t x) ^ 2)) volume 0 L :=
        (((((sliceCont hU.continuousOn_val ht').pow 2).const_mul _).add
          (((sliceCont hz.continuousOn_val ht').pow 2).const_mul _)).const_mul
            C).intervalIntegrable_of_Icc hL.le
      have hmono :=
        intervalIntegral.integral_mono_on hL.le hi_lhs (hi_diss.add hi_rhs) fun x hx ↦ by
          simpa only [one_mul] using forward_pointwise_bound hγ hξ hκ_pos (le_max_left _ _)
            (le_max_right _ _) (by dsimp [U]; ring)
            (by have h1 := hf₁.2.2.1 t ht' x hx; have h2 := hf₂.2.2.1 t ht' x hx
                dsimp [U_t, w_t, w_xx, z_t]; linarith)
            (by have h3 := hf₁.2.2.2.1 t ht' x hx; have h4 := hf₂.2.2.2.1 t ht' x hx
                dsimp [z_t, z_xx]; linarith) (hLip t ht' x hx)
      have hdiss_eq : (∫ x in (0 : ℝ)..L, w_xx t x * U t x + (κ * ξ ^ 2) * (z_xx t x * z t x)) =
          ∫ x in (0 : ℝ)..L, 1 * (w_xx t x * w t x) + (-H) * (w_xx t x * z t x) +
            (κ * ξ ^ 2) * (z_xx t x * z t x) :=
        intervalIntegral.integral_congr fun x _ ↦ by dsimp [U]; ring
      have hdiss_le := integral_lap_diag_nonpos 1 (-H) (κ * ξ ^ 2) hL.le one_pos
        (by have : κ * ξ ^ 2 = (H ^ 2 + 1) / 4 := by simp only [κ]; field_simp [hξ.ne']
            linarith) hw hz ht' hw0 hwL hz0 hzL
      rw [intervalIntegral.integral_add hi_diss hi_rhs, hdiss_eq] at hmono
      exact hmono.trans (by linarith)
  intro t ht x hx; obtain ⟨hUx, hzx⟩ := hzero t ht x hx
  have hwx : w t x = 0 := by
    dsimp only [U, w, z] at hUx hzx ⊢; rw [hzx, mul_zero, sub_zero] at hUx; exact hUx
  exact ⟨sub_eq_zero.mp hwx, sub_eq_zero.mp hzx⟩

/-- The linear Allen–Cahn cubic reaction `linearReaction β ξ y_mt` satisfies a uniform Lipschitz
bound on any compact space-time rectangle `[0, T] × [0, L]` for continuous phase-field states
`(yt₁, yt₂)`. -/
theorem linearReaction_compact_lip (T L β ξ y_mt : ℝ) {yt₁ yt₂ : ℝ → ℝ → ℝ}
    (hyt₁ : ContinuousOn (Function.uncurry yt₁) (Icc 0 T ×ˢ Icc 0 L))
    (hyt₂ : ContinuousOn (Function.uncurry yt₂) (Icc 0 T ×ˢ Icc 0 L)) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, ∀ y₁ y₂ : ℝ,
      |linearReaction β ξ y_mt y₁ (yt₁ t x) - linearReaction β ξ y_mt y₂ (yt₂ t x)| ≤
        K * (|y₁ - y₂| + |yt₁ t x - yt₂ t x|) := by
  have hc : IsCompact (Icc 0 T ×ˢ Icc 0 L) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hc.exists_bound_of_continuousOn hyt₁
  obtain ⟨M₂, hM₂⟩ := hc.exists_bound_of_continuousOn hyt₂
  set M := max (max M₁ M₂) 0
  refine ⟨3 * M ^ 2 + 3 * M + 1 / 2 + |β * ξ|, fun t ht x hx y₁ y₂ ↦ ?_⟩
  simp only [linearReaction_apply]
  have hm1 : |yt₁ t x| ≤ M :=
    (hM₁ (t, x) ⟨ht, hx⟩).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm2 : |yt₂ t x| ≤ M :=
    (hM₂ (t, x) ⟨ht, hx⟩).trans (le_trans (le_max_right _ _) (le_max_left _ _))
  have heq : (yt₁ t x * (1 - yt₁ t x) * (yt₁ t x - 1 / 2) - β * ξ * (y₁ - y_mt)) -
        (yt₂ t x * (1 - yt₂ t x) * (yt₂ t x - 1 / 2) - β * ξ * (y₂ - y_mt)) =
      (yt₁ t x - yt₂ t x) * (-(yt₁ t x ^ 2 + yt₁ t x * yt₂ t x + yt₂ t x ^ 2) +
          (3 / 2 : ℝ) * (yt₁ t x + yt₂ t x) - 1 / 2) - β * ξ * (y₁ - y₂) := by ring
  have hsq1 : |yt₁ t x| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (yt₁ t x)]
  have hsq2 : |yt₂ t x| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (yt₂ t x)]
  have hprod : |yt₁ t x| * |yt₂ t x| ≤ M ^ 2 :=
    by nlinarith [abs_nonneg (yt₁ t x), abs_nonneg (yt₂ t x)]
  have hpoly : |-(yt₁ t x ^ 2 + yt₁ t x * yt₂ t x + yt₂ t x ^ 2) +
      (3 / 2 : ℝ) * (yt₁ t x + yt₂ t x) - 1 / 2| ≤ 3 * M ^ 2 + 3 * M + 1 / 2 := by
    have ha1 := abs_add_le (yt₁ t x ^ 2 + yt₁ t x * yt₂ t x) (yt₂ t x ^ 2)
    have ha2 := abs_add_le (yt₁ t x ^ 2) (yt₁ t x * yt₂ t x)
    have ha3 := abs_add_le (yt₁ t x) (yt₂ t x)
    rw [abs_pow] at ha1; rw [abs_pow, abs_mul] at ha2
    have htri := (abs_sub (-(yt₁ t x ^ 2 + yt₁ t x * yt₂ t x + yt₂ t x ^ 2) +
      (3 / 2 : ℝ) * (yt₁ t x + yt₂ t x)) (1 / 2 : ℝ)).trans
        (add_le_add_left (abs_add_le _ _) |(1 / 2 : ℝ)|)
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri; linarith
  rw [heq]; refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
  calc _ ≤ |yt₁ t x - yt₂ t x| * (3 * M ^ 2 + 3 * M + 1 / 2) + |β * ξ| * |y₁ - y₂| := by gcongr
    _ ≤ (3 * M ^ 2 + 3 * M + 1 / 2 + |β * ξ|) * (|y₁ - y₂| + |yt₁ t x - yt₂ t x|) := by
        nlinarith [abs_nonneg (y₁ - y₂), abs_nonneg (yt₁ t x - yt₂ t x),
          abs_nonneg (β * ξ), show 0 ≤ 3 * M ^ 2 + 3 * M + 1 / 2 by positivity]

private lemma adjoint_pointwise_bound {H γ ξ κ M₁ M₂ C r₁v r₂v p p_t p_xx q q_t q_xx : ℝ}
    (hγ : 0 < γ) (hξ : 0 < ξ) (hκ : 0 < κ) (hM1 : |r₁v| ≤ M₁) (hM2 : |r₂v| ≤ M₂)
    (hC1 : M₁ ≤ C) (hC2 : (κ * M₁ + 2 * (|H| * M₁ + M₂)) / (γ * ξ ^ 2) ≤ C)
    (hp_eq : p_t = p_xx - r₁v * q) (hq_eq : γ * ξ ^ 2 * q_t = ξ ^ 2 * q_xx + H * p_t - r₂v * q) :
    κ * (p * p_t) + (γ * ξ ^ 2) * (q * q_t) ≤
      (κ * (p_xx * p) + H * (p_xx * q) + ξ ^ 2 * (q_xx * q)) +
        C * ((κ / 2) * p ^ 2 + (γ * ξ ^ 2 / 2) * q ^ 2) := by
  have hM1_0 : 0 ≤ M₁ := (abs_nonneg _).trans hM1
  have hM2_0 : 0 ≤ M₂ := (abs_nonneg _).trans hM2
  have hpt : κ * (p * p_t) + (γ * ξ ^ 2) * (q * q_t) -
      (κ * (p_xx * p) + H * (p_xx * q) + ξ ^ 2 * (q_xx * q)) =
      -(κ * r₁v * p * q + (H * r₁v + r₂v) * q ^ 2) := by
    rw [mul_comm q q_t, ← mul_assoc (γ * ξ ^ 2), hq_eq, hp_eq]; ring
  have hr1_le : -r₁v * (p * q) ≤ M₁ * (|p| * |q|) := by
    calc -r₁v * (p * q) = -(r₁v * (p * q)) := by ring
      _ ≤ |r₁v * (p * q)| := neg_le_abs _
      _ = |r₁v| * (|p| * |q|) := by rw [abs_mul, abs_mul]
      _ ≤ M₁ * (|p| * |q|) := by gcongr
  have hr2_le : -(H * r₁v + r₂v) ≤ |H| * M₁ + M₂ := by
    have htri := abs_add_le (H * r₁v) r₂v; rw [abs_mul] at htri
    exact (neg_le_abs _).trans
      (htri.trans (add_le_add (mul_le_mul_of_nonneg_left hM1 (abs_nonneg _)) hM2))
  have ham : |p| * |q| ≤ (1 / 2) * p ^ 2 + (1 / 2) * q ^ 2 := by
    nlinarith [sq_nonneg (|p| - |q|), sq_abs p, sq_abs q]
  have hC2' : κ * M₁ * (1 / 2) + (|H| * M₁ + M₂) ≤ C * (γ * ξ ^ 2 / 2) := by
    have heq : ((κ * M₁ + 2 * (|H| * M₁ + M₂)) / (γ * ξ ^ 2)) * (γ * ξ ^ 2 / 2) =
        κ * M₁ * (1 / 2) + (|H| * M₁ + M₂) := by field_simp [hγ.ne', hξ.ne']
    exact heq ▸ mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hreac : -(κ * r₁v * p * q + (H * r₁v + r₂v) * q ^ 2) ≤
      C * ((κ / 2) * p ^ 2 + (γ * ξ ^ 2 / 2) * q ^ 2) := by
    calc _ = κ * (-r₁v * (p * q)) + (-(H * r₁v + r₂v)) * q ^ 2 := by ring
      _ ≤ κ * (M₁ * (|p| * |q|)) + (|H| * M₁ + M₂) * q ^ 2 := by gcongr
      _ ≤ κ * M₁ * ((1 / 2) * p ^ 2 + (1 / 2) * q ^ 2) + (|H| * M₁ + M₂) * q ^ 2 := by
          rw [mul_assoc κ M₁]; gcongr
      _ = M₁ * ((κ / 2) * p ^ 2) + (κ * M₁ * (1 / 2) + (|H| * M₁ + M₂)) * q ^ 2 := by ring
      _ ≤ C * ((κ / 2) * p ^ 2) + (C * (γ * ξ ^ 2 / 2)) * q ^ 2 := by gcongr
      _ = _ := by ring
  linarith

/-- Unconditional uniqueness of `C^{1,2}` solutions to the backward 1D linear adjoint PDE system
on `[0, T] × [0, L]` when `(r₁, r₂)` are bounded along `(y, yt)`. -/
theorem oneDimPhaseField_adjoint_unique {T L H γ ξ M₁ M₂ : ℝ} (hT : 0 < T) (hL : 0 < L)
    (hγ : 0 < γ) (hξ : 0 < ξ) {r₁ r₂ : ℝ → ℝ → ℝ} {yt_f : ℝ → ℝ} {y yt : ℝ → ℝ → ℝ}
    {p₁ p₁_t p₁_x p₁_xx q₁ q₁_t q₁_x q₁_xx : ℝ → ℝ → ℝ}
    {p₂ p₂_t p₂_x p₂_xx q₂ q₂_t q₂_x q₂_xx : ℝ → ℝ → ℝ}
    (ha₁ : IsOneDimPhaseFieldAdjoint T L H γ ξ r₁ r₂ yt_f y yt
      p₁ p₁_t p₁_x p₁_xx q₁ q₁_t q₁_x q₁_xx)
    (ha₂ : IsOneDimPhaseFieldAdjoint T L H γ ξ r₁ r₂ yt_f y yt
      p₂ p₂_t p₂_x p₂_xx q₂ q₂_t q₂_x q₂_xx)
    (hr₁ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, |r₁ (y t x) (yt t x)| ≤ M₁)
    (hr₂ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, |r₂ (y t x) (yt t x)| ≤ M₂) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, p₁ t x = p₂ t x ∧ q₁ t x = q₂ t x := by
  have hP := (ha₁.1.sub ha₂.1).timeRev; have hQ := (ha₁.2.1.sub ha₂.2.1).timeRev
  let P := fun t x ↦ p₁ (T - t) x - p₂ (T - t) x
  let P_t := fun t x ↦ -(p₁_t (T - t) x - p₂_t (T - t) x)
  let P_xx := fun t x ↦ p₁_xx (T - t) x - p₂_xx (T - t) x
  let Q := fun t x ↦ q₁ (T - t) x - q₂ (T - t) x
  let Q_t := fun t x ↦ -(q₁_t (T - t) x - q₂_t (T - t) x)
  let Q_xx := fun t x ↦ q₁_xx (T - t) x - q₂_xx (T - t) x
  set κ : ℝ := (H ^ 2 + 1) / (4 * ξ ^ 2)
  have hκ_pos : 0 < κ := div_pos (by positivity) (by positivity)
  set C : ℝ := max M₁ ((κ * M₁ + 2 * (|H| * M₁ + M₂)) / (γ * ξ ^ 2))
  have hzero := coupledEnergy_eq_zero hT hL hκ_pos (by positivity : 0 < γ * ξ ^ 2) hP hQ
    (fun x hx ↦ by simp [(ha₁.2.2.2.2.2 x hx).1, (ha₂.2.2.2.2.2 x hx).1])
    (fun x hx ↦ by
      have hq : γ * ξ ^ 2 * Q 0 x = 0 := by
        dsimp only [Q]; rw [sub_zero]; linarith [(ha₁.2.2.2.2.2 x hx).2, (ha₂.2.2.2.2.2 x hx).2]
      exact (mul_eq_zero.mp hq).resolve_left (by positivity))
    (C := C) fun t ht ↦ by
      have ht' := Ioo_subset_Icc_self ht
      have hrev_t : T - t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht'.2, sub_le_self T ht'.1⟩
      have hP0 : P t 0 = 0 := by
        simp [P, (ha₁.2.2.2.2.1 (T - t) hrev_t).1, (ha₂.2.2.2.2.1 (T - t) hrev_t).1]
      have hPL : P t L = 0 := by
        simp [P, (ha₁.2.2.2.2.1 (T - t) hrev_t).2.1, (ha₂.2.2.2.2.1 (T - t) hrev_t).2.1]
      have hQ0 : Q t 0 = 0 := by
        simp [Q, (ha₁.2.2.2.2.1 (T - t) hrev_t).2.2.1, (ha₂.2.2.2.2.1 (T - t) hrev_t).2.2.1]
      have hQL : Q t L = 0 := by
        simp [Q, (ha₁.2.2.2.2.1 (T - t) hrev_t).2.2.2, (ha₂.2.2.2.2.1 (T - t) hrev_t).2.2.2]
      have hi_lhs : IntervalIntegrable (fun x ↦ κ * (P t x * P_t t x) +
          (γ * ξ ^ 2) * (Q t x * Q_t t x)) volume 0 L :=
        ((((sliceCont hP.continuousOn_val ht').mul
            (sliceCont hP.continuousOn_dt ht')).const_mul _).add
          (((sliceCont hQ.continuousOn_val ht').mul
            (sliceCont hQ.continuousOn_dt ht')).const_mul _)).intervalIntegrable_of_Icc hL.le
      have hi_diss : IntervalIntegrable (fun x ↦ κ * (P_xx t x * P t x) +
          H * (P_xx t x * Q t x) + ξ ^ 2 * (Q_xx t x * Q t x)) volume 0 L :=
        (((((sliceCont hP.continuousOn_dxx ht').mul
            (sliceCont hP.continuousOn_val ht')).const_mul _).add
          (((sliceCont hP.continuousOn_dxx ht').mul
            (sliceCont hQ.continuousOn_val ht')).const_mul _)).add
          (((sliceCont hQ.continuousOn_dxx ht').mul
            (sliceCont hQ.continuousOn_val ht')).const_mul _)).intervalIntegrable_of_Icc hL.le
      have hi_rhs : IntervalIntegrable (fun x ↦ C * ((κ / 2) * (P t x) ^ 2 +
          (γ * ξ ^ 2 / 2) * (Q t x) ^ 2)) volume 0 L :=
        (((((sliceCont hP.continuousOn_val ht').pow 2).const_mul _).add
          (((sliceCont hQ.continuousOn_val ht').pow 2).const_mul _)).const_mul
            C).intervalIntegrable_of_Icc hL.le
      have hmono := intervalIntegral.integral_mono_on hL.le hi_lhs (hi_diss.add hi_rhs) fun x hx ↦
        adjoint_pointwise_bound hγ hξ hκ_pos (hr₁ (T - t) hrev_t x hx)
          (hr₂ (T - t) hrev_t x hx) (le_max_left _ _) (le_max_right _ _)
          (by have h1p := ha₁.2.2.1 (T - t) hrev_t x hx
              have h2p := ha₂.2.2.1 (T - t) hrev_t x hx
              dsimp [P_t, P_xx, Q]; linarith)
          (by have h1q := ha₁.2.2.2.1 (T - t) hrev_t x hx
              have h2q := ha₂.2.2.2.1 (T - t) hrev_t x hx
              dsimp [Q_t, Q_xx, P_t, Q]; linarith)
      have hdiss_le := integral_lap_diag_nonpos κ H (ξ ^ 2) hL.le hκ_pos
        (by have : κ * (4 * ξ ^ 2) = H ^ 2 + 1 := by simp only [κ]; field_simp [hξ.ne']
            linarith) hP hQ ht' hP0 hPL hQ0 hQL
      rw [intervalIntegral.integral_add hi_diss hi_rhs] at hmono; exact hmono.trans (by linarith)
  intro t ht x hx
  obtain ⟨hPt, hQt⟩ := hzero (T - t) ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩ x hx
  simp only [sub_sub_cancel] at hPt hQt; exact ⟨sub_eq_zero.mp hPt, sub_eq_zero.mp hQt⟩

/-- Full 1D spatial reflection symmetry theorem: for any `C^{1,2}` solution `(y, ytilde, p₁, q₁)`
on `[0, T] × [0, L]` with symmetric initial and target data (`g(L - x) = g x`), symmetric boundary
controls (`u_left = u_right`), Lipschitz reaction `f₀`, and bounded adjoint coefficients `(r₁, r₂)`,
the fields `(y, ytilde, p₁, q₁)` are spatially reflection-symmetric and satisfy equal outward
boundary fluxes `-p₁_x(t, 0) = p₁_x(t, L)`. -/
theorem oneDimPhaseField_symmetric_flux {T L H γ ξ K M₁ M₂ : ℝ}
    (hT : 0 < T) (hL : 0 < L) (hγ : 0 < γ) (hξ : 0 < ξ)
    {f₀ r₁ r₂ : ℝ → ℝ → ℝ} {u_left u_right yb_left yb_right y_ini yt_ini yt_f : ℝ → ℝ}
    {y y_t y_x y_xx yt yt_t yt_x yt_xx p₁ p₁_t p₁_x p₁_xx q₁ q₁_t q₁_x q₁_xx : ℝ → ℝ → ℝ}
    (hf : IsOneDimPhaseFieldForward T L H γ ξ f₀ u_left u_right yb_left yb_right
      y_ini yt_ini y y_t y_x y_xx yt yt_t yt_x yt_xx)
    (ha : IsOneDimPhaseFieldAdjoint T L H γ ξ r₁ r₂ yt_f y yt
      p₁ p₁_t p₁_x p₁_xx q₁ q₁_t q₁_x q₁_xx)
    (hu_sym : ∀ t ∈ Icc 0 T, u_left t = u_right t)
    (hyb_sym : ∀ t ∈ Icc 0 T, yb_left t = yb_right t)
    (hini_y : ∀ x ∈ Icc 0 L, y_ini (L - x) = y_ini x)
    (hini_yt : ∀ x ∈ Icc 0 L, yt_ini (L - x) = yt_ini x)
    (htf_sym : ∀ x ∈ Icc 0 L, yt_f (L - x) = yt_f x)
    (hLip : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
      |f₀ (y t (L - x)) (yt t (L - x)) - f₀ (y t x) (yt t x)| ≤
        K * (|y t (L - x) - y t x| + |yt t (L - x) - yt t x|))
    (hr₁ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, |r₁ (y t x) (yt t x)| ≤ M₁)
    (hr₂ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, |r₂ (y t x) (yt t x)| ≤ M₂) :
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L,
      y t (L - x) = y t x ∧ yt t (L - x) = yt t x ∧
        p₁ t (L - x) = p₁ t x ∧ q₁ t (L - x) = q₁ t x) ∧
    (∀ t ∈ Icc 0 T, -p₁_x t 0 = p₁_x t L) := by
  have hy_eq := oneDimPhaseField_forward_unique hT hL hγ hξ
    (hf.reflect hu_sym hyb_sym hini_y hini_yt) hf hLip
  have ha_ref : IsOneDimPhaseFieldAdjoint T L H γ ξ r₁ r₂ yt_f y yt
      (fun t x ↦ p₁ t (L - x)) (fun t x ↦ p₁_t t (L - x)) (fun t x ↦ -p₁_x t (L - x))
      (fun t x ↦ p₁_xx t (L - x)) (fun t x ↦ q₁ t (L - x)) (fun t x ↦ q₁_t t (L - x))
      (fun t x ↦ -q₁_x t (L - x)) (fun t x ↦ q₁_xx t (L - x)) := by
    rcases ha.reflect htf_sym with ⟨hp, hq, heq_p, heq_q, hbc, hterm⟩
    refine ⟨hp, hq, fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_, hbc, fun x hx ↦ ?_⟩
    · simpa [(hy_eq t ht x hx).1, (hy_eq t ht x hx).2] using heq_p t ht x hx
    · simpa [(hy_eq t ht x hx).1, (hy_eq t ht x hx).2] using heq_q t ht x hx
    · simpa [(hy_eq T (right_mem_Icc.mpr hT.le) x hx).2] using hterm x hx
  have hp_eq := oneDimPhaseField_adjoint_unique hT hL hγ hξ ha_ref ha hr₁ hr₂
  refine ⟨fun t ht x hx ↦ ⟨(hy_eq t ht x hx).1, (hy_eq t ht x hx).2,
    (hp_eq t ht x hx).1, (hp_eq t ht x hx).2⟩, fun t ht ↦ ?_⟩
  have hL0 : HasDerivAt (p₁ t) (p₁_x t L) (L - 0) := by
    rw [sub_zero]; exact ha.1.hasDerivAt_space ht (right_mem_Icc.mpr hL.le)
  have hd_ref : HasDerivWithinAt (fun x ↦ p₁ t (L - x)) (-p₁_x t L) (Icc 0 L) 0 :=
    ((hL0.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_sub L)).congr_deriv (by ring)).hasDerivWithinAt
  have heq_d : -p₁_x t L = p₁_x t 0 :=
    ((uniqueDiffOn_Icc hL) 0 (left_mem_Icc.mpr hL.le)).eq_deriv (Icc 0 L)
      (hd_ref.congr (fun x hx ↦ (hp_eq t ht x hx).1.symm)
        (by simpa using (hp_eq t ht 0 (left_mem_Icc.mpr hL.le)).1.symm))
      (ha.1.hasDerivAt_space ht (left_mem_Icc.mpr hL.le)).hasDerivWithinAt
  linarith

/-- Symmetric boundary fluxes (`-p₁_x(t, 0) = p₁_x(t, L)`) and symmetric controls
(`u_left = u_right`) ensure equal gradient-descent updates at `x = 0` and `x = L`. -/
theorem gradientDescentStepSymmetric (α ε : ℝ) {u_left u_right : ℝ → ℝ}
    {p₁_x : ℝ → ℝ → ℝ} {T L : ℝ} (hu_sym : ∀ t ∈ Icc 0 T, u_left t = u_right t)
    (hflux : ∀ t ∈ Icc 0 T, -p₁_x t 0 = p₁_x t L) (t : ℝ) (ht : t ∈ Icc 0 T) :
    u_left t - ε * (α * u_left t - p₁_x t 0) =
      u_right t - ε * (α * u_right t - (-p₁_x t L)) := by
  rw [hu_sym t ht, ← hflux t ht, neg_neg]

end ReflectionSymmetry

end Papers.arxiv_2208_13910
