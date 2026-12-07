module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katsuaki Morisawa, Takiko Sasaki, Hiroyuki
   Takamura, "The combined effect in one space dimension beyond the general theory for nonlinear
   wave equations", arXiv:2205.07198, https://arxiv.org/abs/2205.07198, DOI:
   https://doi.org/10.3934/cpaa.2023040. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.Wave.DAlembert

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Support

/-!
# One-Dimensional Wave Operators, Lightcone Support, and Strong Huygens' Principle

Defines the one-dimensional d'Alembert free-wave solution `freeWave` (as the `(x, t)`-ordered
specialization of `TauCeti.PDE.dAlembert`), its explicit partial derivatives, and the Duhamel
integral operators `duhamelOp`, `duhamelDt`, and `duhamelDx`, establishing linearity, monotonicity,
continuity, lightcone support propagation, and the strong Huygens' principle when the initial
velocity has zero integral, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_07198.freeWave`: d'Alembert representation of the free 1D wave solution.
- `Papers.arxiv_2205_07198.freeWaveDt`, `freeWaveDx`, `freeWaveDtx`, `freeWaveDtt`: explicit
  time and space partial derivatives of `freeWave`.
- `Papers.arxiv_2205_07198.duhamelOp`, `duhamelDt`, `duhamelDx`: Duhamel integral operators
  `L`, `L'`, and `\overline{L'}`.
- `Papers.arxiv_2205_07198.HasInitialSupport`, `InLightCone`, `InLightConeOn`,
  `InHuygensRegion`: support and characteristic-cone predicates.
- `Papers.arxiv_2205_07198.freeWave_eq_zero_of_inHuygensRegion`: strong Huygens' principle in 1D.

## Source correspondence

- Equations (2.1)–(2.13) (lines 251–348) and (5.1) in
  `MST_arXiv3.tex` (`arXiv:2205.07198v4`, labels
  `supp_initial`, `support_sol`, `u`, `u^0`, `nonlinear`, `u_t`, `u^0_t`, `nonlinear_derivative`,
  `u_x`, `u^0_x`, `nonlinear_derivative_conjugate`, `u_tx`, `u^0_tx`, `Huygens`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_07198

open MeasureTheory Set

public section

/-- d'Alembert representation of the free one-dimensional wave solution with initial position `f`
and initial velocity `g`, written in `(x, t)` coordinates via `TauCeti.PDE.dAlembert`. -/
noncomputable def freeWave (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  TauCeti.PDE.dAlembert f g t x

/-- Explicit time derivative `u⁰_t` of the free one-dimensional wave solution. -/
noncomputable def freeWaveDt (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (deriv f (x + t) - deriv f (x - t) + g (x + t) + g (x - t))

/-- Explicit spatial derivative `u⁰_x` of the free one-dimensional wave solution. -/
noncomputable def freeWaveDx (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (deriv f (x + t) + deriv f (x - t) + g (x + t) - g (x - t))

/-- Explicit mixed second partial derivative `u⁰_{tx}` of the free one-dimensional wave
solution. -/
noncomputable def freeWaveDtx (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (deriv (deriv f) (x + t) - deriv (deriv f) (x - t) + deriv g (x + t) + deriv g (x - t))

/-- Explicit second time derivative `u⁰_{tt}` (which equals `u⁰_{xx}`) of the free
one-dimensional wave solution. -/
noncomputable def freeWaveDtt (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (deriv (deriv f) (x + t) + deriv (deriv f) (x - t) + deriv g (x + t) - deriv g (x - t))

/-- Duhamel integral operator
`L(v)(x, t) = \frac{1}{2} \int_0^t \int_{x-t+s}^{x+t-s} v(y,s)\,dy\,ds`
for the one-dimensional wave equation. -/
noncomputable def duhamelOp (v : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), v (y, s)

/-- Time-derivative Duhamel operator
`L'(v)(x, t) = \frac{1}{2} \int_0^t (v(x+t-s,s) + v(x-t+s,s))\,ds`. -/
noncomputable def duhamelDt (v : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (v (x + t - s, s) + v (x - t + s, s))

/-- Conjugate space-derivative Duhamel operator
`\overline{L'}(v)(x, t) = \frac{1}{2} \int_0^t (v(x+t-s,s) - v(x-t+s,s))\,ds`. -/
noncomputable def duhamelDx (v : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (v (x + t - s, s) - v (x - t + s, s))

/-- Initial data `(f, g)` have support contained in `{x ∈ ℝ : |x| ≤ R}`. -/
def HasInitialSupport (f g : ℝ → ℝ) (R : ℝ) : Prop :=
  (∀ x, R < |x| → f x = 0) ∧ (∀ x, R < |x| → g x = 0)

/-- Function `v : ℝ × ℝ → ℝ` vanishes outside the forward lightcone `|x| ≤ t + R` for `t ≥ 0`. -/
def InLightCone (R : ℝ) (v : ℝ × ℝ → ℝ) : Prop :=
  ∀ x t, 0 ≤ t → t + R < |x| → v (x, t) = 0

/-- Function `v : ℝ × ℝ → ℝ` vanishes outside `|x| ≤ t + R` on the time slab `ℝ × [0, T]`. -/
def InLightConeOn (R T : ℝ) (v : ℝ × ℝ → ℝ) : Prop :=
  ∀ x t, t ∈ Icc (0 : ℝ) T → t + R < |x| → v (x, t) = 0

/-- Point `(x, t)` lies in the closed strong Huygens cone `D = {t - |x| ≥ R}`. -/
def InHuygensRegion (R x t : ℝ) : Prop :=
  R ≤ t - |x|

theorem freeWave_eq_dAlembert (f g : ℝ → ℝ) (x t : ℝ) :
    freeWave f g x t = TauCeti.PDE.dAlembert f g t x := by
  unfold freeWave; rfl

theorem freeWave_def (f g : ℝ → ℝ) (x t : ℝ) :
    freeWave f g x t =
      (1 / 2 : ℝ) * (f (x + t) + f (x - t)) + (1 / 2 : ℝ) * ∫ y in (x - t)..(x + t), g y := by
  unfold freeWave
  rw [TauCeti.PDE.dAlembert_def]
  simp only [smul_eq_mul, one_div]

@[simp]
theorem freeWave_apply (f g : ℝ → ℝ) (x t : ℝ) :
    freeWave f g x t =
      (1 / 2 : ℝ) * (f (x + t) + f (x - t)) + (1 / 2 : ℝ) * ∫ y in (x - t)..(x + t), g y :=
  freeWave_def f g x t

@[simp]
theorem freeWaveDt_apply (f g : ℝ → ℝ) (x t : ℝ) :
    freeWaveDt f g x t =
      (1 / 2 : ℝ) * (deriv f (x + t) - deriv f (x - t) + g (x + t) + g (x - t)) := by
  unfold freeWaveDt; rfl

@[simp]
theorem freeWaveDx_apply (f g : ℝ → ℝ) (x t : ℝ) :
    freeWaveDx f g x t =
      (1 / 2 : ℝ) * (deriv f (x + t) + deriv f (x - t) + g (x + t) - g (x - t)) := by
  unfold freeWaveDx; rfl

@[simp]
theorem freeWaveDtx_apply (f g : ℝ → ℝ) (x t : ℝ) :
    freeWaveDtx f g x t =
      (1 / 2 : ℝ) *
        (deriv (deriv f) (x + t) - deriv (deriv f) (x - t) + deriv g (x + t) +
          deriv g (x - t)) := by
  unfold freeWaveDtx; rfl

@[simp]
theorem freeWaveDtt_apply (f g : ℝ → ℝ) (x t : ℝ) :
    freeWaveDtt f g x t =
      (1 / 2 : ℝ) *
        (deriv (deriv f) (x + t) + deriv (deriv f) (x - t) + deriv g (x + t) -
          deriv g (x - t)) := by
  unfold freeWaveDtt; rfl

@[simp]
theorem duhamelOp_apply (v : ℝ × ℝ → ℝ) (x t : ℝ) :
    duhamelOp v x t =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), v (y, s) := by
  unfold duhamelOp; rfl

@[simp]
theorem duhamelDt_apply (v : ℝ × ℝ → ℝ) (x t : ℝ) :
    duhamelDt v x t =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (v (x + t - s, s) + v (x - t + s, s)) := by
  unfold duhamelDt; rfl

@[simp]
theorem duhamelDx_apply (v : ℝ × ℝ → ℝ) (x t : ℝ) :
    duhamelDx v x t =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (v (x + t - s, s) - v (x - t + s, s)) := by
  unfold duhamelDx; rfl

@[simp]
theorem hasInitialSupport_iff {f g : ℝ → ℝ} {R : ℝ} :
    HasInitialSupport f g R ↔ (∀ x, R < |x| → f x = 0) ∧ (∀ x, R < |x| → g x = 0) := by
  unfold HasInitialSupport; exact Iff.rfl

/-- Topological characterization of `HasInitialSupport` via `tsupport`. -/
theorem hasInitialSupport_iff_tsupport {f g : ℝ → ℝ} {R : ℝ} :
    HasInitialSupport f g R ↔
      tsupport f ⊆ {x : ℝ | |x| ≤ R} ∧ tsupport g ⊆ {x : ℝ | |x| ≤ R} := by
  rw [hasInitialSupport_iff]
  have hclosed : IsClosed {x : ℝ | |x| ≤ R} := isClosed_le continuous_abs continuous_const
  constructor
  · rintro ⟨hf, hg⟩
    refine ⟨closure_minimal (fun x hx ↦ ?_) hclosed, closure_minimal (fun x hx ↦ ?_) hclosed⟩
    · by_contra hle
      exact hx (hf x (not_le.mp hle))
    · by_contra hle
      exact hx (hg x (not_le.mp hle))
  · rintro ⟨hf, hg⟩
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · by_contra hfx
      have hmem : x ∈ tsupport f := subset_closure hfx
      exact not_le_of_gt hx (hf hmem)
    · by_contra hgx
      have hmem : x ∈ tsupport g := subset_closure hgx
      exact not_le_of_gt hx (hg hmem)

@[simp]
theorem inLightCone_iff {R : ℝ} {v : ℝ × ℝ → ℝ} :
    InLightCone R v ↔ ∀ x t, 0 ≤ t → t + R < |x| → v (x, t) = 0 := by
  unfold InLightCone; exact Iff.rfl

@[simp]
theorem inLightConeOn_iff {R T : ℝ} {v : ℝ × ℝ → ℝ} :
    InLightConeOn R T v ↔ ∀ x t, t ∈ Icc (0 : ℝ) T → t + R < |x| → v (x, t) = 0 := by
  unfold InLightConeOn; exact Iff.rfl

@[simp]
theorem inHuygensRegion_iff {R x t : ℝ} :
    InHuygensRegion R x t ↔ R ≤ t - |x| := by
  unfold InHuygensRegion; exact Iff.rfl

theorem inLightCone_to_inLightConeOn {R T : ℝ} {v : ℝ × ℝ → ℝ} (hv : InLightCone R v) :
    InLightConeOn R T v := by
  rw [inLightCone_iff] at hv
  rw [inLightConeOn_iff]
  exact fun x t ht hgt ↦ hv x t ht.1 hgt

theorem freeWave_zero_time (f g : ℝ → ℝ) (x : ℝ) : freeWave f g x 0 = f x := by
  simp [freeWave_apply]
  ring

theorem freeWaveDt_zero_time (f g : ℝ → ℝ) (x : ℝ) : freeWaveDt f g x 0 = g x := by
  simp [freeWaveDt_apply]
  ring

theorem freeWave_zero (x t : ℝ) : freeWave 0 0 x t = 0 := by
  simp [freeWave_apply]

theorem freeWaveDt_zero (x t : ℝ) : freeWaveDt 0 0 x t = 0 := by
  simp [freeWaveDt_apply]

theorem freeWaveDx_zero (x t : ℝ) : freeWaveDx 0 0 x t = 0 := by
  simp [freeWaveDx_apply]

theorem freeWaveDtx_zero (x t : ℝ) : freeWaveDtx 0 0 x t = 0 := by
  simp [freeWaveDtx_apply]

theorem freeWaveDtt_zero (x t : ℝ) : freeWaveDtt 0 0 x t = 0 := by
  simp [freeWaveDtt_apply]

theorem duhamelOp_zero_time (v : ℝ × ℝ → ℝ) (x : ℝ) : duhamelOp v x 0 = 0 := by
  simp [duhamelOp_apply]

theorem duhamelDt_zero_time (v : ℝ × ℝ → ℝ) (x : ℝ) : duhamelDt v x 0 = 0 := by
  simp [duhamelDt_apply]

theorem duhamelDx_zero_time (v : ℝ × ℝ → ℝ) (x : ℝ) : duhamelDx v x 0 = 0 := by
  simp [duhamelDx_apply]

theorem duhamelOp_zero_fun (x t : ℝ) : duhamelOp (fun _ ↦ 0) x t = 0 := by
  simp [duhamelOp_apply]

theorem duhamelDt_zero_fun (x t : ℝ) : duhamelDt (fun _ ↦ 0) x t = 0 := by
  simp [duhamelDt_apply]

theorem duhamelDx_zero_fun (x t : ℝ) : duhamelDx (fun _ ↦ 0) x t = 0 := by
  simp [duhamelDx_apply]

/-- Time-clamping map projecting `ℝ` onto `[0, T]` (`T ≥ 0`). -/
def clampTime (T t : ℝ) : ℝ :=
  max 0 (min T t)

theorem clampTime_mem_Icc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clampTime T t ∈ Icc 0 T := by
  unfold clampTime
  exact ⟨le_max_left 0 _, max_le hT (min_le_left T t)⟩

theorem clampTime_of_mem_Icc {T t : ℝ} (ht : t ∈ Icc 0 T) : clampTime T t = t := by
  unfold clampTime
  rw [min_eq_right ht.2, max_eq_right ht.1]

theorem continuous_clampTime (T : ℝ) : Continuous (clampTime T) := by
  unfold clampTime
  exact continuous_const.max (continuous_const.min continuous_id)

theorem duhamelOp_clampTime {T : ℝ} (v : ℝ × ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    duhamelOp (fun r ↦ v (r.1, clampTime T r.2)) x t = duhamelOp v x t := by
  simp only [duhamelOp_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  rw [clampTime_of_mem_Icc ⟨hs.1, le_trans hs.2 ht.2⟩]

theorem duhamelDt_clampTime {T : ℝ} (v : ℝ × ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    duhamelDt (fun r ↦ v (r.1, clampTime T r.2)) x t = duhamelDt v x t := by
  simp only [duhamelDt_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  rw [clampTime_of_mem_Icc ⟨hs.1, le_trans hs.2 ht.2⟩]

theorem duhamelDx_clampTime {T : ℝ} (v : ℝ × ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    duhamelDx (fun r ↦ v (r.1, clampTime T r.2)) x t = duhamelDx v x t := by
  simp only [duhamelDx_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  rw [clampTime_of_mem_Icc ⟨hs.1, le_trans hs.2 ht.2⟩]

private lemma intervalIntegral_eq_zero_of_forall {h : ℝ → ℝ} {a b : ℝ}
    (hz : ∀ y ∈ uIcc a b, h y = 0) : ∫ y in a..b, h y = 0 := by
  have heq : EqOn h (fun _ ↦ 0) (uIcc a b) := fun y hy ↦ hz y hy
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]

private lemma continuous_parametric_intervalIntegral_bounds {X : Type*} [TopologicalSpace X]
    {F : X × ℝ → ℝ} (hF : Continuous F) {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x ↦ ∫ y in (a x)..(b x), F (x, y) := by
  have hchange : ∀ x, (∫ y in (a x)..(b x), F (x, y)) =
      (b x - a x) * ∫ τ in (0 : ℝ)..1, F (x, a x + τ * (b x - a x)) := by
    intro x
    by_cases hdiff : b x - a x = 0
    · have hab : a x = b x := by linarith
      simp [hab]
    · have h2 := intervalIntegral.integral_comp_mul_right (fun y ↦ F (x, a x + y)) hdiff
        (a := 0) (b := 1)
      simp only [zero_mul, one_mul, smul_eq_mul] at h2
      have h3 := intervalIntegral.integral_comp_add_left (fun y ↦ F (x, y)) (a x)
        (a := 0) (b := b x - a x)
      simp only [add_zero, add_sub_cancel] at h3
      rw [← h3, h2]
      field_simp [hdiff]
  simp_rw [hchange]
  refine (hb.sub ha).mul ?_
  have hcomp : Continuous fun p : X × ℝ ↦ F (p.1, a p.1 + p.2 * (b p.1 - a p.1)) := by
    refine hF.comp (Continuous.prodMk continuous_fst ?_)
    exact (ha.comp continuous_fst).add
      (continuous_snd.mul ((hb.comp continuous_fst).sub (ha.comp continuous_fst)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x τ ↦ F (x, a x + τ * (b x - a x))) hcomp 0 1

theorem duhamelOp_smul (c : ℝ) (v : ℝ × ℝ → ℝ) (x t : ℝ) :
    duhamelOp (fun p ↦ c * v p) x t = c * duhamelOp v x t := by
  simp only [duhamelOp_apply, intervalIntegral.integral_const_mul]
  ring

theorem duhamelDt_smul (c : ℝ) (v : ℝ × ℝ → ℝ) (x t : ℝ) :
    duhamelDt (fun p ↦ c * v p) x t = c * duhamelDt v x t := by
  have h1 : (fun s ↦ c * v (x + t - s, s) + c * v (x - t + s, s)) =
      (fun s ↦ c * (v (x + t - s, s) + v (x - t + s, s))) := by
    ext s; ring
  simp only [duhamelDt_apply, h1, intervalIntegral.integral_const_mul]
  ring

theorem duhamelDx_smul (c : ℝ) (v : ℝ × ℝ → ℝ) (x t : ℝ) :
    duhamelDx (fun p ↦ c * v p) x t = c * duhamelDx v x t := by
  have h1 : (fun s ↦ c * v (x + t - s, s) - c * v (x - t + s, s)) =
      (fun s ↦ c * (v (x + t - s, s) - v (x - t + s, s))) := by
    ext s; ring
  simp only [duhamelDx_apply, h1, intervalIntegral.integral_const_mul]
  ring

theorem duhamelOp_add {v₁ v₂ : ℝ × ℝ → ℝ} (hv₁ : Continuous v₁) (hv₂ : Continuous v₂)
    (x t : ℝ) :
    duhamelOp (fun p ↦ v₁ p + v₂ p) x t = duhamelOp v₁ x t + duhamelOp v₂ x t := by
  have h_inner : ∀ s, (∫ y in (x - t + s)..(x + t - s), (v₁ (y, s) + v₂ (y, s))) =
      (∫ y in (x - t + s)..(x + t - s), v₁ (y, s)) +
        (∫ y in (x - t + s)..(x + t - s), v₂ (y, s)) := fun s ↦
    intervalIntegral.integral_add
      ((hv₁.comp (Continuous.prodMk continuous_id continuous_const)).intervalIntegrable _ _)
      ((hv₂.comp (Continuous.prodMk continuous_id continuous_const)).intervalIntegrable _ _)
  have hi₁ : IntervalIntegrable
      (fun s ↦ ∫ y in (x - t + s)..(x + t - s), v₁ (y, s)) volume 0 t := by
    refine Continuous.intervalIntegrable ?_ 0 t
    exact continuous_parametric_intervalIntegral_bounds
      (F := fun p : ℝ × ℝ ↦ v₁ (p.2, p.1))
      (hv₁.comp (Continuous.prodMk continuous_snd continuous_fst))
      (by fun_prop) (by fun_prop)
  have hi₂ : IntervalIntegrable
      (fun s ↦ ∫ y in (x - t + s)..(x + t - s), v₂ (y, s)) volume 0 t := by
    refine Continuous.intervalIntegrable ?_ 0 t
    exact continuous_parametric_intervalIntegral_bounds
      (F := fun p : ℝ × ℝ ↦ v₂ (p.2, p.1))
      (hv₂.comp (Continuous.prodMk continuous_snd continuous_fst))
      (by fun_prop) (by fun_prop)
  simp only [duhamelOp_apply, h_inner, intervalIntegral.integral_add hi₁ hi₂]
  ring

theorem duhamelOp_sub {v₁ v₂ : ℝ × ℝ → ℝ} (hv₁ : Continuous v₁) (hv₂ : Continuous v₂)
    (x t : ℝ) :
    duhamelOp (fun p ↦ v₁ p - v₂ p) x t = duhamelOp v₁ x t - duhamelOp v₂ x t := by
  have h_eq : (fun p ↦ v₁ p - v₂ p) = (fun p ↦ v₁ p + (-1 : ℝ) * v₂ p) := by
    ext p; ring
  have hneg : Continuous (fun p ↦ (-1 : ℝ) * v₂ p) := Continuous.mul continuous_const hv₂
  rw [h_eq, duhamelOp_add hv₁ hneg, duhamelOp_smul]
  ring

theorem duhamelDt_add {v₁ v₂ : ℝ × ℝ → ℝ} (hv₁ : Continuous v₁) (hv₂ : Continuous v₂)
    (x t : ℝ) :
    duhamelDt (fun p ↦ v₁ p + v₂ p) x t = duhamelDt v₁ x t + duhamelDt v₂ x t := by
  have h1 : (fun s ↦ (v₁ (x + t - s, s) + v₂ (x + t - s, s)) +
      (v₁ (x - t + s, s) + v₂ (x - t + s, s))) =
      (fun s ↦ (v₁ (x + t - s, s) + v₁ (x - t + s, s)) +
        (v₂ (x + t - s, s) + v₂ (x - t + s, s))) := by
    ext s; ring
  have hi₁ : IntervalIntegrable (fun s ↦ v₁ (x + t - s, s) + v₁ (x - t + s, s)) volume 0 t :=
    ((hv₁.comp (by fun_prop)).add (hv₁.comp (by fun_prop))).intervalIntegrable 0 t
  have hi₂ : IntervalIntegrable (fun s ↦ v₂ (x + t - s, s) + v₂ (x - t + s, s)) volume 0 t :=
    ((hv₂.comp (by fun_prop)).add (hv₂.comp (by fun_prop))).intervalIntegrable 0 t
  simp only [duhamelDt_apply, h1, intervalIntegral.integral_add hi₁ hi₂]
  ring

theorem duhamelDt_sub {v₁ v₂ : ℝ × ℝ → ℝ} (hv₁ : Continuous v₁) (hv₂ : Continuous v₂)
    (x t : ℝ) :
    duhamelDt (fun p ↦ v₁ p - v₂ p) x t = duhamelDt v₁ x t - duhamelDt v₂ x t := by
  have h_eq : (fun p ↦ v₁ p - v₂ p) = (fun p ↦ v₁ p + (-1 : ℝ) * v₂ p) := by
    ext p; ring
  have hneg : Continuous (fun p ↦ (-1 : ℝ) * v₂ p) := Continuous.mul continuous_const hv₂
  rw [h_eq, duhamelDt_add hv₁ hneg, duhamelDt_smul]
  ring

theorem duhamelDx_add {v₁ v₂ : ℝ × ℝ → ℝ} (hv₁ : Continuous v₁) (hv₂ : Continuous v₂)
    (x t : ℝ) :
    duhamelDx (fun p ↦ v₁ p + v₂ p) x t = duhamelDx v₁ x t + duhamelDx v₂ x t := by
  have h1 : (fun s ↦ (v₁ (x + t - s, s) + v₂ (x + t - s, s)) -
      (v₁ (x - t + s, s) + v₂ (x - t + s, s))) =
      (fun s ↦ (v₁ (x + t - s, s) - v₁ (x - t + s, s)) +
        (v₂ (x + t - s, s) - v₂ (x - t + s, s))) := by
    ext s; ring
  have hi₁ : IntervalIntegrable (fun s ↦ v₁ (x + t - s, s) - v₁ (x - t + s, s)) volume 0 t :=
    ((hv₁.comp (by fun_prop)).sub (hv₁.comp (by fun_prop))).intervalIntegrable 0 t
  have hi₂ : IntervalIntegrable (fun s ↦ v₂ (x + t - s, s) - v₂ (x - t + s, s)) volume 0 t :=
    ((hv₂.comp (by fun_prop)).sub (hv₂.comp (by fun_prop))).intervalIntegrable 0 t
  simp only [duhamelDx_apply, h1, intervalIntegral.integral_add hi₁ hi₂]
  ring

theorem duhamelDx_sub {v₁ v₂ : ℝ × ℝ → ℝ} (hv₁ : Continuous v₁) (hv₂ : Continuous v₂)
    (x t : ℝ) :
    duhamelDx (fun p ↦ v₁ p - v₂ p) x t = duhamelDx v₁ x t - duhamelDx v₂ x t := by
  have h_eq : (fun p ↦ v₁ p - v₂ p) = (fun p ↦ v₁ p + (-1 : ℝ) * v₂ p) := by
    ext p; ring
  have hneg : Continuous (fun p ↦ (-1 : ℝ) * v₂ p) := Continuous.mul continuous_const hv₂
  rw [h_eq, duhamelDx_add hv₁ hneg, duhamelDx_smul]
  ring

theorem duhamelOp_nonneg {v : ℝ × ℝ → ℝ} {x t : ℝ} (ht : 0 ≤ t)
    (hv : ∀ y s, s ∈ Icc (0 : ℝ) t → y ∈ Icc (x - t + s) (x + t - s) → 0 ≤ v (y, s)) :
    0 ≤ duhamelOp v x t := by
  rw [duhamelOp_apply]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht fun s hs ↦ ?_)
  have hle : x - t + s ≤ x + t - s := by linarith [hs.2]
  exact intervalIntegral.integral_nonneg hle fun y hy ↦ hv y s hs hy

theorem duhamelDt_nonneg {v : ℝ × ℝ → ℝ} {x t : ℝ} (ht : 0 ≤ t)
    (hv : ∀ y s, s ∈ Icc (0 : ℝ) t → 0 ≤ v (y, s)) :
    0 ≤ duhamelDt v x t := by
  rw [duhamelDt_apply]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht fun s hs ↦ ?_)
  exact add_nonneg (hv _ s hs) (hv _ s hs)

theorem duhamelOp_mono {v₁ v₂ : ℝ × ℝ → ℝ} (hv₁ : Continuous v₁) (hv₂ : Continuous v₂)
    {x t : ℝ} (ht : 0 ≤ t)
    (hle : ∀ y s, s ∈ Icc (0 : ℝ) t → y ∈ Icc (x - t + s) (x + t - s) → v₁ (y, s) ≤ v₂ (y, s)) :
    duhamelOp v₁ x t ≤ duhamelOp v₂ x t := by
  have hnonneg : 0 ≤ duhamelOp (fun p ↦ v₂ p - v₁ p) x t :=
    duhamelOp_nonneg ht fun y s hs hy ↦ sub_nonneg.mpr (hle y s hs hy)
  rw [duhamelOp_sub hv₂ hv₁] at hnonneg
  linarith

theorem duhamelDt_mono {v₁ v₂ : ℝ × ℝ → ℝ} (hv₁ : Continuous v₁) (hv₂ : Continuous v₂)
    {x t : ℝ} (ht : 0 ≤ t)
    (hle : ∀ y s, s ∈ Icc (0 : ℝ) t → v₁ (y, s) ≤ v₂ (y, s)) :
    duhamelDt v₁ x t ≤ duhamelDt v₂ x t := by
  have hnonneg : 0 ≤ duhamelDt (fun p ↦ v₂ p - v₁ p) x t :=
    duhamelDt_nonneg ht fun y s hs ↦ sub_nonneg.mpr (hle y s hs)
  rw [duhamelDt_sub hv₂ hv₁] at hnonneg
  linarith

theorem abs_duhamelOp_le {v : ℝ × ℝ → ℝ} (hv : Continuous v) {x t : ℝ} (ht : 0 ≤ t) :
    |duhamelOp v x t| ≤ duhamelOp (fun p ↦ |v p|) x t := by
  rw [abs_le]
  have hneg : Continuous (fun p ↦ (-1 : ℝ) * |v p|) := Continuous.mul continuous_const hv.abs
  refine ⟨?_, ?_⟩
  · have h1 := duhamelOp_mono hneg hv (x := x) ht fun y s _ _ ↦ by
      have := neg_abs_le (v (y, s))
      linarith
    rw [duhamelOp_smul] at h1
    linarith
  · exact duhamelOp_mono hv hv.abs (x := x) ht fun y s _ _ ↦ le_abs_self (v (y, s))

theorem abs_duhamelDt_le {v : ℝ × ℝ → ℝ} (hv : Continuous v) {x t : ℝ} (ht : 0 ≤ t) :
    |duhamelDt v x t| ≤ duhamelDt (fun p ↦ |v p|) x t := by
  rw [abs_le]
  have hneg : Continuous (fun p ↦ (-1 : ℝ) * |v p|) := Continuous.mul continuous_const hv.abs
  refine ⟨?_, ?_⟩
  · have h1 := duhamelDt_mono hneg hv (x := x) ht fun y s _ ↦ by
      have := neg_abs_le (v (y, s))
      linarith
    rw [duhamelDt_smul] at h1
    linarith
  · exact duhamelDt_mono hv hv.abs (x := x) ht fun y s _ ↦ le_abs_self (v (y, s))

/-- Pointwise bound `|\overline{L'}(v)(x,t)| ≤ L'(|v|)(x,t)` for `t ≥ 0`. -/
theorem abs_duhamelDx_le {v : ℝ × ℝ → ℝ} (hv : Continuous v) {x t : ℝ} (ht : 0 ≤ t) :
    |duhamelDx v x t| ≤ duhamelDt (fun p ↦ |v p|) x t := by
  rw [abs_le]
  have h_upper : duhamelDx v x t ≤ duhamelDt (fun p ↦ |v p|) x t := by
    have h_diff : 0 ≤ duhamelDt (fun p ↦ |v p|) x t - duhamelDx v x t := by
      have h_integrand : ∀ s ∈ Icc (0 : ℝ) t,
          0 ≤ (|v (x + t - s, s)| + |v (x - t + s, s)|) -
            (v (x + t - s, s) - v (x - t + s, s)) := by
        intro s _
        linarith [le_abs_self (v (x + t - s, s)), neg_abs_le (v (x - t + s, s))]
      have hi1 : IntervalIntegrable
          (fun s ↦ |v (x + t - s, s)| + |v (x - t + s, s)|) volume 0 t :=
        ((hv.abs.comp (by fun_prop)).add (hv.abs.comp (by fun_prop))).intervalIntegrable 0 t
      have hi2 : IntervalIntegrable
          (fun s ↦ v (x + t - s, s) - v (x - t + s, s)) volume 0 t :=
        ((hv.comp (by fun_prop)).sub (hv.comp (by fun_prop))).intervalIntegrable 0 t
      simp only [duhamelDt_apply, duhamelDx_apply]
      have hsub := intervalIntegral.integral_sub hi1 hi2
      have hnn := intervalIntegral.integral_nonneg (μ := volume) ht h_integrand
      linarith
    linarith
  have h_lower : -duhamelDt (fun p ↦ |v p|) x t ≤ duhamelDx v x t := by
    have h_diff : 0 ≤ duhamelDt (fun p ↦ |v p|) x t + duhamelDx v x t := by
      have h_integrand : ∀ s ∈ Icc (0 : ℝ) t,
          0 ≤ (|v (x + t - s, s)| + |v (x - t + s, s)|) +
            (v (x + t - s, s) - v (x - t + s, s)) := by
        intro s _
        linarith [neg_abs_le (v (x + t - s, s)), le_abs_self (v (x - t + s, s))]
      have hi1 : IntervalIntegrable
          (fun s ↦ |v (x + t - s, s)| + |v (x - t + s, s)|) volume 0 t :=
        ((hv.abs.comp (by fun_prop)).add (hv.abs.comp (by fun_prop))).intervalIntegrable 0 t
      have hi2 : IntervalIntegrable
          (fun s ↦ v (x + t - s, s) - v (x - t + s, s)) volume 0 t :=
        ((hv.comp (by fun_prop)).sub (hv.comp (by fun_prop))).intervalIntegrable 0 t
      simp only [duhamelDt_apply, duhamelDx_apply]
      have hadd := intervalIntegral.integral_add hi1 hi2
      have hnn := intervalIntegral.integral_nonneg (μ := volume) ht h_integrand
      linarith
    linarith
  exact ⟨h_lower, h_upper⟩

theorem continuous_freeWave {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p : ℝ × ℝ ↦ freeWave f g p.1 p.2) := by
  simp only [freeWave_apply]
  refine ((continuous_const.mul ((hf.comp (by fun_prop)).add (hf.comp (by fun_prop)))).add ?_)
  exact continuous_const.mul
    (continuous_parametric_intervalIntegral_bounds
      (F := fun p : (ℝ × ℝ) × ℝ ↦ g p.2)
      (hg.comp continuous_snd) (by fun_prop) (by fun_prop))

theorem continuous_freeWaveDt {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g) :
    Continuous (fun p : ℝ × ℝ ↦ freeWaveDt f g p.1 p.2) := by
  have hdf : Continuous (deriv f) := hf.continuous_deriv le_rfl
  simp only [freeWaveDt_apply]
  exact continuous_const.mul
    ((((hdf.comp (by fun_prop)).sub (hdf.comp (by fun_prop))).add
      (hg.comp (by fun_prop))).add (hg.comp (by fun_prop)))

theorem continuous_freeWaveDx {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g) :
    Continuous (fun p : ℝ × ℝ ↦ freeWaveDx f g p.1 p.2) := by
  have hdf : Continuous (deriv f) := hf.continuous_deriv le_rfl
  simp only [freeWaveDx_apply]
  exact continuous_const.mul
    ((((hdf.comp (by fun_prop)).add (hdf.comp (by fun_prop))).add
      (hg.comp (by fun_prop))).sub (hg.comp (by fun_prop)))

theorem continuous_freeWaveDtx {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    Continuous (fun p : ℝ × ℝ ↦ freeWaveDtx f g p.1 p.2) := by
  have hddf : Continuous (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv.mp hf).2.2).continuous_deriv le_rfl
  have hdg : Continuous (deriv g) := hg.continuous_deriv le_rfl
  simp only [freeWaveDtx_apply]
  exact continuous_const.mul
    ((((hddf.comp (by fun_prop)).sub (hddf.comp (by fun_prop))).add
      (hdg.comp (by fun_prop))).add (hdg.comp (by fun_prop)))

theorem continuous_freeWaveDtt {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    Continuous (fun p : ℝ × ℝ ↦ freeWaveDtt f g p.1 p.2) := by
  have hddf : Continuous (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv.mp hf).2.2).continuous_deriv le_rfl
  have hdg : Continuous (deriv g) := hg.continuous_deriv le_rfl
  simp only [freeWaveDtt_apply]
  exact continuous_const.mul
    ((((hddf.comp (by fun_prop)).add (hddf.comp (by fun_prop))).add
      (hdg.comp (by fun_prop))).sub (hdg.comp (by fun_prop)))

theorem continuous_duhamelOp {v : ℝ × ℝ → ℝ} (hv : Continuous v) :
    Continuous (fun p : ℝ × ℝ ↦ duhamelOp v p.1 p.2) := by
  simp only [duhamelOp_apply]
  have h_inner : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      ∫ y in (q.1.1 - q.1.2 + q.2)..(q.1.1 + q.1.2 - q.2), v (y, q.2)) :=
    continuous_parametric_intervalIntegral_bounds
      (F := fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦ v (r.2, r.1.2))
      (hv.comp (Continuous.prodMk continuous_snd (continuous_snd.comp continuous_fst)))
      (by fun_prop) (by fun_prop)
  exact continuous_const.mul
    (continuous_parametric_intervalIntegral_bounds h_inner continuous_const continuous_snd)

theorem continuous_duhamelDt {v : ℝ × ℝ → ℝ} (hv : Continuous v) :
    Continuous (fun p : ℝ × ℝ ↦ duhamelDt v p.1 p.2) := by
  simp only [duhamelDt_apply]
  have h_ing : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      v (q.1.1 + q.1.2 - q.2, q.2) + v (q.1.1 - q.1.2 + q.2, q.2)) :=
    (hv.comp (by fun_prop)).add (hv.comp (by fun_prop))
  exact continuous_const.mul
    (continuous_parametric_intervalIntegral_bounds h_ing continuous_const continuous_snd)

theorem continuous_duhamelDx {v : ℝ × ℝ → ℝ} (hv : Continuous v) :
    Continuous (fun p : ℝ × ℝ ↦ duhamelDx v p.1 p.2) := by
  simp only [duhamelDx_apply]
  have h_ing : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      v (q.1.1 + q.1.2 - q.2, q.2) - v (q.1.1 - q.1.2 + q.2, q.2)) :=
    (hv.comp (by fun_prop)).sub (hv.comp (by fun_prop))
  exact continuous_const.mul
    (continuous_parametric_intervalIntegral_bounds h_ing continuous_const continuous_snd)

private lemma lightCone_endpoints_gt {R x t : ℝ} (ht : 0 ≤ t) (hgt : t + R < |x|) :
    R < |x + t| ∧ R < |x - t| := by
  have h1 : |x| ≤ |x + t| + |t| := by simpa using abs_add_le (x + t) (-t)
  have h2 : |x| ≤ |x - t| + |t| := by simpa using abs_add_le (x - t) t
  rw [abs_of_nonneg ht] at h1 h2
  exact ⟨by linarith, by linarith⟩

private lemma deriv_eq_zero_of_vanish_gt {h : ℝ → ℝ} {R y : ℝ}
    (hvan : ∀ z, R < |z| → h z = 0) (hy : R < |y|) : deriv h y = 0 := by
  have hev : h =ᶠ[nhds y] 0 := Filter.eventuallyEq_of_mem
    (isOpen_lt continuous_const continuous_abs |>.mem_nhds hy) (fun z hz ↦ hvan z hz)
  simp [hev.deriv_eq]

/-- Lightcone support propagation for `freeWave`. -/
theorem freeWave_inLightCone {f g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hsupp : HasInitialSupport f g R) :
    InLightCone R (fun p ↦ freeWave f g p.1 p.2) := by
  rw [hasInitialSupport_iff] at hsupp
  rw [inLightCone_iff]
  intro x t ht hgt
  obtain ⟨h_plus, h_minus⟩ := lightCone_endpoints_gt ht hgt
  have hg_int : ∫ y in (x - t)..(x + t), g y = 0 := by
    refine intervalIntegral_eq_zero_of_forall fun y hy ↦ hsupp.2 y ?_
    rw [uIcc_of_le (by linarith)] at hy
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx] at hgt
      have hy_pos : 0 < y := by linarith [hy.1]
      rw [abs_of_pos hy_pos]
      linarith [hy.1]
    · rw [abs_of_neg hx] at hgt
      have hy_neg : y < 0 := by linarith [hy.2]
      rw [abs_of_neg hy_neg]
      linarith [hy.2]
  simp [freeWave_apply, hsupp.1 _ h_plus, hsupp.1 _ h_minus, hg_int]

/-- Lightcone support propagation for `freeWaveDt`. -/
theorem freeWaveDt_inLightCone {f g : ℝ → ℝ} {R : ℝ} (hsupp : HasInitialSupport f g R) :
    InLightCone R (fun p ↦ freeWaveDt f g p.1 p.2) := by
  rw [hasInitialSupport_iff] at hsupp
  rw [inLightCone_iff]
  intro x t ht hgt
  obtain ⟨h_plus, h_minus⟩ := lightCone_endpoints_gt ht hgt
  simp [freeWaveDt_apply, deriv_eq_zero_of_vanish_gt hsupp.1 h_plus,
    deriv_eq_zero_of_vanish_gt hsupp.1 h_minus, hsupp.2 _ h_plus, hsupp.2 _ h_minus]

/-- Lightcone support propagation for `freeWaveDx`. -/
theorem freeWaveDx_inLightCone {f g : ℝ → ℝ} {R : ℝ} (hsupp : HasInitialSupport f g R) :
    InLightCone R (fun p ↦ freeWaveDx f g p.1 p.2) := by
  rw [hasInitialSupport_iff] at hsupp
  rw [inLightCone_iff]
  intro x t ht hgt
  obtain ⟨h_plus, h_minus⟩ := lightCone_endpoints_gt ht hgt
  simp [freeWaveDx_apply, deriv_eq_zero_of_vanish_gt hsupp.1 h_plus,
    deriv_eq_zero_of_vanish_gt hsupp.1 h_minus, hsupp.2 _ h_plus, hsupp.2 _ h_minus]

private lemma deriv_deriv_zero (z : ℝ) : deriv (deriv (0 : ℝ → ℝ)) z = 0 := by
  have h0 : deriv (0 : ℝ → ℝ) = 0 := funext fun w ↦ deriv_const w (0 : ℝ)
  rw [h0]
  exact deriv_const z (0 : ℝ)

private lemma second_deriv_eq_zero_of_vanish_gt {h : ℝ → ℝ} {R y : ℝ}
    (hvan : ∀ z, R < |z| → h z = 0) (hy : R < |y|) : deriv (deriv h) y = 0 := by
  have hf_ev : h =ᶠ[nhds y] 0 := Filter.eventuallyEq_of_mem
    (isOpen_lt continuous_const continuous_abs |>.mem_nhds hy) (fun z hz ↦ hvan z hz)
  exact hf_ev.deriv.deriv_eq.trans (deriv_deriv_zero y)

/-- Lightcone support propagation for `freeWaveDtx`. -/
theorem freeWaveDtx_inLightCone {f g : ℝ → ℝ} {R : ℝ} (hsupp : HasInitialSupport f g R) :
    InLightCone R (fun p ↦ freeWaveDtx f g p.1 p.2) := by
  rw [hasInitialSupport_iff] at hsupp
  rw [inLightCone_iff]
  intro x t ht hgt
  obtain ⟨h_plus, h_minus⟩ := lightCone_endpoints_gt ht hgt
  simp [freeWaveDtx_apply, second_deriv_eq_zero_of_vanish_gt hsupp.1 h_plus,
    second_deriv_eq_zero_of_vanish_gt hsupp.1 h_minus,
    deriv_eq_zero_of_vanish_gt hsupp.2 h_plus, deriv_eq_zero_of_vanish_gt hsupp.2 h_minus]

/-- Lightcone support propagation for `duhamelOp`. -/
theorem duhamelOp_inLightConeOn {R T : ℝ} {v : ℝ × ℝ → ℝ} (hv : InLightConeOn R T v) :
    InLightConeOn R T (fun p ↦ duhamelOp v p.1 p.2) := by
  rw [inLightConeOn_iff] at hv ⊢
  intro x t ht hgt
  have h_int : ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), v (y, s) = 0 := by
    refine intervalIntegral_eq_zero_of_forall fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    refine intervalIntegral_eq_zero_of_forall fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith [hs.2])] at hy
    refine hv y s ⟨hs.1, le_trans hs.2 ht.2⟩ ?_
    have htri : |x| ≤ |y| + |x - y| := by simpa using abs_add_le y (x - y)
    have hxy : |x - y| ≤ t - s := by
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    linarith
  simp [duhamelOp_apply, h_int]

/-- Lightcone support propagation for `duhamelDt`. -/
theorem duhamelDt_inLightConeOn {R T : ℝ} {v : ℝ × ℝ → ℝ} (hv : InLightConeOn R T v) :
    InLightConeOn R T (fun p ↦ duhamelDt v p.1 p.2) := by
  rw [inLightConeOn_iff] at hv ⊢
  intro x t ht hgt
  have h_int : ∫ s in (0 : ℝ)..t, (v (x + t - s, s) + v (x - t + s, s)) = 0 := by
    refine intervalIntegral_eq_zero_of_forall fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have h1 : s + R < |x + t - s| := by
      have : |x| ≤ |x + t - s| + |-(t - s)| := by
        simpa using abs_add_le (x + t - s) (-(t - s))
      rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr hs.2)] at this
      linarith
    have h2 : s + R < |x - t + s| := by
      have : |x| ≤ |x - t + s| + |t - s| := by simpa using abs_add_le (x - t + s) (t - s)
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2)] at this
      linarith
    rw [hv _ s ⟨hs.1, le_trans hs.2 ht.2⟩ h1, hv _ s ⟨hs.1, le_trans hs.2 ht.2⟩ h2, add_zero]
  simp [duhamelDt_apply, h_int]

/-- Lightcone support propagation for `duhamelDx`. -/
theorem duhamelDx_inLightConeOn {R T : ℝ} {v : ℝ × ℝ → ℝ} (hv : InLightConeOn R T v) :
    InLightConeOn R T (fun p ↦ duhamelDx v p.1 p.2) := by
  rw [inLightConeOn_iff] at hv ⊢
  intro x t ht hgt
  have h_int : ∫ s in (0 : ℝ)..t, (v (x + t - s, s) - v (x - t + s, s)) = 0 := by
    refine intervalIntegral_eq_zero_of_forall fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have h1 : s + R < |x + t - s| := by
      have : |x| ≤ |x + t - s| + |-(t - s)| := by
        simpa using abs_add_le (x + t - s) (-(t - s))
      rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr hs.2)] at this
      linarith
    have h2 : s + R < |x - t + s| := by
      have : |x| ≤ |x - t + s| + |t - s| := by simpa using abs_add_le (x - t + s) (t - s)
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2)] at this
      linarith
    rw [hv _ s ⟨hs.1, le_trans hs.2 ht.2⟩ h1, hv _ s ⟨hs.1, le_trans hs.2 ht.2⟩ h2, sub_zero]
  simp [duhamelDx_apply, h_int]

private lemma eq_zero_of_le_abs_of_continuous {h : ℝ → ℝ} (hh : Continuous h) {R : ℝ}
    (hvan : ∀ y, R < |y| → h y = 0) {y : ℝ} (hy : R ≤ |y|) : h y = 0 := by
  rcases eq_or_lt_of_le hy with heq | hlt
  · have hlim : Filter.Tendsto
        (fun n : ℕ ↦ y + (if 0 ≤ y then (1 : ℝ) else -1) * (1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds y) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 := tendsto_const_nhds (x := y).add
        (tendsto_const_nhds (x := if 0 ≤ y then (1 : ℝ) else -1).mul h0)
      simpa using h1
    have hvan_n : ∀ n : ℕ, h (y + (if 0 ≤ y then (1 : ℝ) else -1) * (1 / ((n : ℝ) + 1))) = 0 := by
      intro n
      refine hvan _ ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      split_ifs at * with hy0
      · rw [abs_of_nonneg hy0] at heq
        rw [abs_of_pos (by linarith)]
        linarith
      · push Not at hy0
        rw [abs_of_neg hy0] at heq
        rw [abs_of_neg (by linarith)]
        linarith
    exact tendsto_nhds_unique (hh.continuousAt.tendsto.comp hlim)
      (tendsto_const_nhds.congr fun n ↦ (hvan_n n).symm)
  · exact hvan y hlt

/-- Bridge between the global Bochner integral `\int_{\mathbb{R}} g(x)\,dx` and the interval
integral `\int_{-R}^R g(x)\,dx` for functions `g` supported in `[-R, R]`. -/
theorem intervalIntegral_eq_integral_of_support {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hvan : ∀ x, R < |x| → g x = 0) :
    ∫ y in (-R)..R, g y = ∫ y, g y := by
  rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc,
    ← integral_indicator measurableSet_Icc]
  congr 1
  ext x
  by_cases hmem : x ∈ Icc (-R) R
  · simp [hmem]
  · simp only [hmem, not_false_eq_true, indicator_of_notMem]
    rw [mem_Icc, not_and_or, not_le, not_le] at hmem
    rcases hmem with hlt | hgt
    · exact (hvan x (by rw [abs_of_neg (by linarith)]; linarith)).symm
    · exact (hvan x (by rw [abs_of_pos (by linarith)]; linarith)).symm

private lemma huygens_endpoints_ge {R x t : ℝ} (hD : R ≤ t - |x|) :
    R ≤ |x + t| ∧ R ≤ |x - t| := by
  have hx1 : -|x| ≤ x := neg_abs_le x
  have hx2 : x ≤ |x| := le_abs_self x
  refine ⟨le_trans (by linarith) (le_abs_self (x + t)), ?_⟩
  have hneg : R ≤ -(x - t) := by linarith
  exact le_trans hneg (neg_le_abs (x - t))

/-- **Strong Huygens' principle in 1D** (equation (5.1) in `arXiv:2205.07198v4`): when `f, g` are
supported in `[-R, R]` and `\int_{-R}^R g(y)\,dy = 0`, the free wave `u⁰(x,t)`
vanishes identically throughout the forward cone `D = {(x,t) : t - |x| ≥ R}`. -/
theorem freeWave_eq_zero_of_inHuygensRegion {f g : ℝ → ℝ} {R : ℝ}
    (hsupp : HasInitialSupport f g R) (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hg_zero : ∫ y in (-R)..R, g y = 0) {x t : ℝ} (hD : InHuygensRegion R x t) :
    freeWave f g x t = 0 := by
  rw [hasInitialSupport_iff] at hsupp
  rw [inHuygensRegion_iff] at hD
  obtain ⟨h_plus, h_minus⟩ := huygens_endpoints_ge hD
  have hf1 : f (x + t) = 0 := eq_zero_of_le_abs_of_continuous hf_cont hsupp.1 h_plus
  have hf2 : f (x - t) = 0 := eq_zero_of_le_abs_of_continuous hf_cont hsupp.1 h_minus
  have hxt_le : x - t ≤ -R := by linarith [le_abs_self x]
  have hxt_ge : R ≤ x + t := by linarith [neg_abs_le x]
  have hg_int : ∫ y in (x - t)..(x + t), g y = 0 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (x - t) (-R))
      (hg_cont.intervalIntegrable (μ := volume) (-R) R)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (x - t) R)
      (hg_cont.intervalIntegrable (μ := volume) R (x + t))
    have hleft : ∫ y in (x - t)..(-R), g y = 0 := by
      refine intervalIntegral_eq_zero_of_forall fun y hy ↦ ?_
      rw [uIcc_of_le hxt_le] at hy
      refine eq_zero_of_le_abs_of_continuous hg_cont hsupp.2 ?_
      exact le_trans (by linarith [hy.2]) (neg_le_abs y)
    have hright : ∫ y in R..(x + t), g y = 0 := by
      refine intervalIntegral_eq_zero_of_forall fun y hy ↦ ?_
      rw [uIcc_of_le hxt_ge] at hy
      refine eq_zero_of_le_abs_of_continuous hg_cont hsupp.2 ?_
      exact le_trans hy.1 (le_abs_self y)
    linarith
  simp [freeWave_apply, hf1, hf2, hg_int]

/-- Time derivative `u⁰_t` vanishes identically in the Huygens cone `D = {t - |x| ≥ R}`. -/
theorem freeWaveDt_eq_zero_of_inHuygensRegion {f g : ℝ → ℝ} {R : ℝ}
    (hsupp : HasInitialSupport f g R) (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    {x t : ℝ} (hD : InHuygensRegion R x t) :
    freeWaveDt f g x t = 0 := by
  rw [hasInitialSupport_iff] at hsupp
  rw [inHuygensRegion_iff] at hD
  obtain ⟨h_plus, h_minus⟩ := huygens_endpoints_ge hD
  have hdf_van : ∀ y, R < |y| → deriv f y = 0 := by
    intro y hy
    have hev : f =ᶠ[nhds y] 0 := Filter.eventuallyEq_of_mem
      (isOpen_lt continuous_const continuous_abs |>.mem_nhds hy) (fun z hz ↦ hsupp.1 z hz)
    simp [hev.deriv_eq]
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  simp [freeWaveDt_apply,
    eq_zero_of_le_abs_of_continuous hdf_cont hdf_van h_plus,
    eq_zero_of_le_abs_of_continuous hdf_cont hdf_van h_minus,
    eq_zero_of_le_abs_of_continuous hg hsupp.2 h_plus,
    eq_zero_of_le_abs_of_continuous hg hsupp.2 h_minus]

/-- Spatial derivative `u⁰_x` vanishes identically in the Huygens cone `D = {t - |x| ≥ R}`. -/
theorem freeWaveDx_eq_zero_of_inHuygensRegion {f g : ℝ → ℝ} {R : ℝ}
    (hsupp : HasInitialSupport f g R) (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    {x t : ℝ} (hD : InHuygensRegion R x t) :
    freeWaveDx f g x t = 0 := by
  rw [hasInitialSupport_iff] at hsupp
  rw [inHuygensRegion_iff] at hD
  obtain ⟨h_plus, h_minus⟩ := huygens_endpoints_ge hD
  have hdf_van : ∀ y, R < |y| → deriv f y = 0 := by
    intro y hy
    have hev : f =ᶠ[nhds y] 0 := Filter.eventuallyEq_of_mem
      (isOpen_lt continuous_const continuous_abs |>.mem_nhds hy) (fun z hz ↦ hsupp.1 z hz)
    simp [hev.deriv_eq]
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  simp [freeWaveDx_apply,
    eq_zero_of_le_abs_of_continuous hdf_cont hdf_van h_plus,
    eq_zero_of_le_abs_of_continuous hdf_cont hdf_van h_minus,
    eq_zero_of_le_abs_of_continuous hg hsupp.2 h_plus,
    eq_zero_of_le_abs_of_continuous hg hsupp.2 h_minus]

/-- Mixed second derivative `u⁰_{tx}` vanishes identically in `D = {t - |x| ≥ R}`. -/
theorem freeWaveDtx_eq_zero_of_inHuygensRegion {f g : ℝ → ℝ} {R : ℝ}
    (hsupp : HasInitialSupport f g R) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    {x t : ℝ} (hD : InHuygensRegion R x t) :
    freeWaveDtx f g x t = 0 := by
  rw [hasInitialSupport_iff] at hsupp
  rw [inHuygensRegion_iff] at hD
  obtain ⟨h_plus, h_minus⟩ := huygens_endpoints_ge hD
  have hddf_van : ∀ y, R < |y| → deriv (deriv f) y = 0 := by
    intro y hy
    have hf_ev : f =ᶠ[nhds y] 0 := Filter.eventuallyEq_of_mem
      (isOpen_lt continuous_const continuous_abs |>.mem_nhds hy) (fun z hz ↦ hsupp.1 z hz)
    exact hf_ev.deriv.deriv_eq.trans (deriv_deriv_zero y)
  have hdg_van : ∀ y, R < |y| → deriv g y = 0 := by
    intro y hy
    have hev : g =ᶠ[nhds y] 0 := Filter.eventuallyEq_of_mem
      (isOpen_lt continuous_const continuous_abs |>.mem_nhds hy) (fun z hz ↦ hsupp.2 z hz)
    simp [hev.deriv_eq]
  have hddf_cont : Continuous (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv.mp hf).2.2).continuous_deriv le_rfl
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  simp [freeWaveDtx_apply,
    eq_zero_of_le_abs_of_continuous hddf_cont hddf_van h_plus,
    eq_zero_of_le_abs_of_continuous hddf_cont hddf_van h_minus,
    eq_zero_of_le_abs_of_continuous hdg_cont hdg_van h_plus,
    eq_zero_of_le_abs_of_continuous hdg_cont hdg_van h_minus]

end

end Papers.arxiv_2205_07198
