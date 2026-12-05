module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukihiko Nakata, "Period two solution for a
   class of distributed delay differential equations", arXiv:2207.13615v3 (2025-02-26),
   https://arxiv.org/abs/2207.13615v3. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13615.HamiltonianODE
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Schaaf Coordinate Transformations and Asymptotic Derivative Lemma

Formalization (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of the
symmetrized square-root coordinate change `(x, y) ↦ (u, v)`, its inverse
`(u, v) ↦ (x(u), y(v))`, the derivative formula `\label{eq:xuyv}`, and Section 4, Lemma 8 from
Section 4 of
`main.tex` (`arXiv:2207.13615v3`, 2025-02-26).

## Main declarations

* Coordinate transformations: `Papers.arxiv_2207_13615.uCoord`,
  `Papers.arxiv_2207_13615.vCoord`, `Papers.arxiv_2207_13615.vCoord_eq_uCoord`,
  `Papers.arxiv_2207_13615.uCoord_neg`, `Papers.arxiv_2207_13615.uCoord_sq_eq`,
  `Papers.arxiv_2207_13615.strictMono_uCoord`, `Papers.arxiv_2207_13615.continuous_uCoord`,
  `Papers.arxiv_2207_13615.bijective_uCoord`.
* Inverse coordinates and `\label{eq:xuyv}`: `Papers.arxiv_2207_13615.xOfU`,
  `Papers.arxiv_2207_13615.yOfV`, `Papers.arxiv_2207_13615.yOfV_eq_xOfU`,
  `Papers.arxiv_2207_13615.strictMono_xOfU`, `Papers.arxiv_2207_13615.continuous_xOfU`,
  `Papers.arxiv_2207_13615.hasDerivAt_xOfU`, `Papers.arxiv_2207_13615.hasDerivAt_yOfV`.
* Potential ratio and derivative limits (Section 4, Lemma 8): `tendsto_hamPotential_div_sq_zero`,
  `Papers.arxiv_2207_13615.tendsto_hamPotential_div_sq_atTop`,
  `Papers.arxiv_2207_13615.hasDerivAt_xOfU_zero_of_tendsto`,
  `Papers.arxiv_2207_13615.tendsto_xOfU_deriv_atTop`,
  `Papers.arxiv_2207_13615.hasDerivAt_yOfV_zero_of_tendsto`,
  `Papers.arxiv_2207_13615.tendsto_yOfV_deriv_atTop`,
  `Papers.arxiv_2207_13615.section4_lemma1`.
* Non-vacuity witness: `Papers.arxiv_2207_13615.section4_lemma1_linear_witness`.

## Source correspondence

* `main.tex` (`arXiv:2207.13615v3`, 2025-02-26):
  - Equations `\label{eq:uv}` (`\label{eq:u}`, lines 433–440): `uCoord`, `vCoord`,
    `uCoord_sq_eq`, `vCoord_sq_eq`, `bijective_uCoord`, `bijective_vCoord`.
  - Equation `\label{eq:xuyv}` (lines 459–467): `hasDerivAt_xOfU`, `hasDerivAt_yOfV`.
  - Section 4, Lemma 8 (`\label{eq:xuyv0}`, lines 468–483):
    `hasDerivAt_xOfU_zero_of_tendsto`, `tendsto_xOfU_deriv_atTop`,
    `hasDerivAt_yOfV_zero_of_tendsto`, `tendsto_yOfV_deriv_atTop`, `section4_lemma1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_13615

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Forward Coordinate Transformations -/

/-- The signed potential coordinate `u(x) = sgn(x) * 2 * √(F(x))` satisfying `2 F(x) = u² / 2`. -/
@[expose] noncomputable def uCoord (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (if 0 ≤ x then 1 else -1) * (2 * Real.sqrt (hamPotential f x))

/-- Explicit defining formula for `Papers.arxiv_2207_13615.uCoord`. -/
theorem uCoord_def (f : ℝ → ℝ) (x : ℝ) :
    uCoord f x = (if 0 ≤ x then 1 else -1) * (2 * Real.sqrt (hamPotential f x)) := rfl

/-- The signed potential coordinate `v(y) = sgn(y) * √(2 G(y))` satisfying `G(y) = v² / 2`. -/
@[expose] noncomputable def vCoord (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  (if 0 ≤ y then 1 else -1) * Real.sqrt (2 * hamPotential g y)

/-- Explicit defining formula for `Papers.arxiv_2207_13615.vCoord`. -/
theorem vCoord_def (g : ℝ → ℝ) (y : ℝ) :
    vCoord g y = (if 0 ≤ y then 1 else -1) * Real.sqrt (2 * hamPotential g y) := rfl

private lemma hamPotential_div_two_eq (g : ℝ → ℝ) (y : ℝ) :
    hamPotential (fun z ↦ g z / 2) y = hamPotential g y / 2 := by
  rw [hamPotential_def, hamPotential_def, intervalIntegral.integral_div]

private lemma two_mul_sqrt_half (a : ℝ) : 2 * Real.sqrt (a / 2) = Real.sqrt (2 * a) := by
  calc
    2 * Real.sqrt (a / 2) = Real.sqrt 4 * Real.sqrt (a / 2) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ = Real.sqrt (4 * (a / 2)) := (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (a / 2)).symm
    _ = Real.sqrt (2 * a) := by ring_nf

/-- Rescaling identity identifying `vCoord g` with `uCoord (fun z ↦ g z / 2)`. -/
theorem vCoord_eq_uCoord (g : ℝ → ℝ) (y : ℝ) : vCoord g y = uCoord (fun z ↦ g z / 2) y := by
  rw [vCoord_def, uCoord_def, hamPotential_div_two_eq, two_mul_sqrt_half (hamPotential g y)]

/-- Evaluation `uCoord f 0 = 0`. -/
@[simp]
theorem uCoord_zero (f : ℝ → ℝ) : uCoord f 0 = 0 := by
  simp only [uCoord_def, le_refl, ↓reduceIte, hamPotential_zero, Real.sqrt_zero, mul_zero]

/-- Evaluation `vCoord g 0 = 0`. -/
@[simp]
theorem vCoord_zero (g : ℝ → ℝ) : vCoord g 0 = 0 := by rw [vCoord_eq_uCoord, uCoord_zero]

private lemma oddSignCond_div_two {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) :
    OddSignCond (fun z ↦ g z / 2) Set.univ := by
  refine ⟨isOpen_univ, convex_univ, Set.mem_univ 0, fun _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · intro x _; dsimp only; rw [hg.odd (Set.mem_univ x), neg_div]
  · intro x _ hx0
    rw [show x * (g x / 2) = (x * g x) / 2 by ring]
    exact div_pos (hg.mul_pos (Set.mem_univ x) hx0) zero_lt_two

private lemma tendsto_hamPotential_div_two_atTop {g : ℝ → ℝ}
    (hG_top : Tendsto (hamPotential g) atTop atTop) :
    Tendsto (hamPotential (fun z ↦ g z / 2)) atTop atTop := by
  rw [show hamPotential (fun z ↦ g z / 2) = fun y ↦ hamPotential g y / 2 from
    funext (hamPotential_div_two_eq g)]
  exact hG_top.atTop_div_const zero_lt_two

/-- Odd symmetry `uCoord f (-x) = -uCoord f x` under `OddSignCond`. -/
theorem uCoord_neg {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (x : ℝ) :
    uCoord f (-x) = -uCoord f x := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · simp only [uCoord_def, (neg_pos.mpr hx_neg).le, ↓reduceIte, not_le.mpr hx_neg,
      hamPotential_neg hf (Set.mem_univ x)]; ring
  · simp only [neg_zero, uCoord_zero]
  · simp only [uCoord_def, hx_pos.le, ↓reduceIte, not_le.mpr (neg_lt_zero.mpr hx_pos),
      hamPotential_neg hf (Set.mem_univ x)]; ring

/-- Odd symmetry `vCoord g (-y) = -vCoord g y` under `OddSignCond`. -/
theorem vCoord_neg {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (y : ℝ) :
    vCoord g (-y) = -vCoord g y := by
  simpa only [vCoord_eq_uCoord] using uCoord_neg (oddSignCond_div_two hg) y

/-- Potential-coordinate identity `2 * hamPotential f x = uCoord f x ^ 2 / 2`. -/
theorem uCoord_sq_eq {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f) (x : ℝ) :
    2 * hamPotential f x = uCoord f x ^ 2 / 2 := by
  have hF := hamPotential_nonneg hf hf_cont.continuousOn (Set.mem_univ x)
  rw [uCoord_def, mul_pow]
  have hs : (if (0 : ℝ) ≤ x then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  rw [hs, one_mul, mul_pow, Real.sq_sqrt hF]; ring

/-- Potential-coordinate identity `hamPotential g y = vCoord g y ^ 2 / 2`. -/
theorem vCoord_sq_eq {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g) (y : ℝ) :
    hamPotential g y = vCoord g y ^ 2 / 2 := by
  have h := uCoord_sq_eq (oddSignCond_div_two hg) (hg_cont.div_const 2) y
  rw [hamPotential_div_two_eq, ← vCoord_eq_uCoord] at h; linarith

/-- Nonnegativity characterization `0 ≤ uCoord f x ↔ 0 ≤ x`. -/
theorem uCoord_nonneg_iff {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (x : ℝ) : 0 ≤ uCoord f x ↔ 0 ≤ x := by
  constructor
  · intro hu; by_contra hx; push Not at hx
    have hsqrt : 0 < Real.sqrt (hamPotential f x) := Real.sqrt_pos.mpr
      (hamPotential_pos_of_ne_zero hf hf_cont.continuousOn (Set.mem_univ x) hx.ne)
    rw [uCoord_def, ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hx) h).elim] at hu; linarith
  · intro hx; rw [uCoord_def, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]; positivity

/-- Positivity characterization `0 < uCoord f x ↔ 0 < x`. -/
theorem uCoord_pos_iff {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (x : ℝ) : 0 < uCoord f x ↔ 0 < x := by
  constructor
  · intro hu; refine lt_of_le_of_ne ((uCoord_nonneg_iff hf hf_cont x).mp hu.le) ?_
    rintro rfl; simp only [uCoord_zero, lt_irrefl] at hu
  · intro hx
    have hsqrt : 0 < Real.sqrt (hamPotential f x) := Real.sqrt_pos.mpr
      (hamPotential_pos_of_ne_zero hf hf_cont.continuousOn (Set.mem_univ x) hx.ne')
    rw [uCoord_def, ite_eq_left_iff.mpr fun h ↦ (h hx.le).elim]; positivity

/-- Negativity characterization `uCoord f x < 0 ↔ x < 0`. -/
theorem uCoord_neg_iff {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (x : ℝ) : uCoord f x < 0 ↔ x < 0 := by
  rw [← not_le, ← not_le, uCoord_nonneg_iff hf hf_cont]

/-- Nonnegativity characterization `0 ≤ vCoord g y ↔ 0 ≤ y`. -/
theorem vCoord_nonneg_iff {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (y : ℝ) : 0 ≤ vCoord g y ↔ 0 ≤ y := by
  rw [vCoord_eq_uCoord]; exact uCoord_nonneg_iff (oddSignCond_div_two hg) (hg_cont.div_const 2) y

/-- Positivity characterization `0 < vCoord g y ↔ 0 < y`. -/
theorem vCoord_pos_iff {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (y : ℝ) : 0 < vCoord g y ↔ 0 < y := by
  rw [vCoord_eq_uCoord]; exact uCoord_pos_iff (oddSignCond_div_two hg) (hg_cont.div_const 2) y

/-- Negativity characterization `vCoord g y < 0 ↔ y < 0`. -/
theorem vCoord_neg_iff {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (y : ℝ) : vCoord g y < 0 ↔ y < 0 := by
  rw [vCoord_eq_uCoord]; exact uCoord_neg_iff (oddSignCond_div_two hg) (hg_cont.div_const 2) y

/-- Strict monotonicity of `uCoord f` on `ℝ` under `OddSignCond` and continuity. -/
theorem strictMono_uCoord {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f) :
    StrictMono (uCoord f) := by
  intro x y hxy
  rcases le_or_gt 0 x with hx0 | hx_neg
  · have hy0 : 0 ≤ y := hx0.trans hxy.le
    have hF_lt := strictMonoOn_hamPotential_nonneg hf hf_cont.continuousOn
      ⟨Set.mem_univ x, hx0⟩ ⟨Set.mem_univ y, hy0⟩ hxy
    simp only [uCoord_def, hx0, ↓reduceIte, hy0, one_mul]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (hamPotential_nonneg hf hf_cont.continuousOn
      (Set.mem_univ x)) hF_lt) zero_lt_two
  · rcases le_or_gt 0 y with hy0 | hy_neg
    · exact ((uCoord_neg_iff hf hf_cont x).mpr hx_neg).trans_le
        ((uCoord_nonneg_iff hf hf_cont y).mpr hy0)
    · have hny0 : 0 ≤ -y := (neg_pos.mpr hy_neg).le
      have hnx0 : 0 ≤ -x := (neg_pos.mpr hx_neg).le
      have hF_lt := strictMonoOn_hamPotential_nonneg hf hf_cont.continuousOn
        ⟨Set.mem_univ (-y), hny0⟩ ⟨Set.mem_univ (-x), hnx0⟩ (neg_lt_neg hxy)
      have hu_neg : uCoord f (-y) < uCoord f (-x) := by
        simp only [uCoord_def, hny0, ↓reduceIte, hnx0, one_mul]
        exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (hamPotential_nonneg hf hf_cont.continuousOn
          (Set.mem_univ (-y))) hF_lt) zero_lt_two
      rw [uCoord_neg hf y, uCoord_neg hf x] at hu_neg; linarith

/-- Strict monotonicity of `vCoord g` on `ℝ` under `OddSignCond` and continuity. -/
theorem strictMono_vCoord {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g) :
    StrictMono (vCoord g) := by
  simpa only [funext (vCoord_eq_uCoord g)] using
    strictMono_uCoord (oddSignCond_div_two hg) (hg_cont.div_const 2)

private lemma continuous_hamPotential {f : ℝ → ℝ} (hf_cont : Continuous f) :
    Continuous (hamPotential f) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hamPotential hf_cont.continuousOn
    isOpen_univ convex_univ (Set.mem_univ 0) (Set.mem_univ x)).continuousAt

/-- Global continuity of `uCoord f` for any continuous `f : ℝ → ℝ`. -/
theorem continuous_uCoord {f : ℝ → ℝ} (hf_cont : Continuous f) : Continuous (uCoord f) := by
  let ϕ : ℝ → ℝ := fun x ↦ 2 * Real.sqrt (hamPotential f x)
  have hϕ_cont : Continuous ϕ := continuous_const.mul (continuous_hamPotential hf_cont).sqrt
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hev : uCoord f =ᶠ[𝓝 x] fun y ↦ -ϕ y := by
      filter_upwards [Iio_mem_nhds hx_neg] with y hy
      simp only [uCoord_def, not_le.mpr hy, ↓reduceIte, ϕ]; ring
    exact hϕ_cont.neg.continuousAt.congr hev.symm
  · have hϕ0 : ϕ 0 = 0 := by simp only [ϕ, hamPotential_zero, Real.sqrt_zero, mul_zero]
    have hnorm : Tendsto (fun y ↦ ‖uCoord f y‖) (𝓝 0) (𝓝 0) := by
      have heq : (fun y ↦ ‖uCoord f y‖) = fun y ↦ ‖ϕ y‖ := by
        ext y; rw [uCoord_def, Real.norm_eq_abs, abs_mul]
        have hs : |(if (0 : ℝ) ≤ y then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
        rw [hs, one_mul, Real.norm_eq_abs]
      rw [heq]
      have h0 : Tendsto (fun y ↦ ‖ϕ y‖) (𝓝 0) (𝓝 ‖ϕ 0‖) := hϕ_cont.norm.continuousAt.tendsto
      rwa [hϕ0, norm_zero] at h0
    simpa only [ContinuousAt, uCoord_zero] using tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  · have hev : uCoord f =ᶠ[𝓝 x] ϕ := by
      filter_upwards [Ioi_mem_nhds hx_pos] with y hy
      simp only [uCoord_def, hy.le, ↓reduceIte, one_mul, ϕ]
    exact hϕ_cont.continuousAt.congr hev.symm

/-- Global continuity of `vCoord g` for any continuous `g : ℝ → ℝ`. -/
theorem continuous_vCoord {g : ℝ → ℝ} (hg_cont : Continuous g) : Continuous (vCoord g) := by
  simpa only [funext (vCoord_eq_uCoord g)] using continuous_uCoord (hg_cont.div_const 2)

/-- Under `(H2)` (`Tendsto (hamPotential f) atTop atTop`), `uCoord f x → +∞` as `x → +∞`. -/
theorem tendsto_uCoord_atTop {f : ℝ → ℝ} (hF_top : Tendsto (hamPotential f) atTop atTop) :
    Tendsto (uCoord f) atTop atTop := by
  refine (Tendsto.const_mul_atTop zero_lt_two (Real.tendsto_sqrt_atTop.comp hF_top)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_def, uCoord_def, hx, ↓reduceIte, one_mul]

/-- Under `OddSignCond` and `(H2)`, `uCoord f x → -∞` as `x → -∞`. -/
theorem tendsto_uCoord_atBot {f : ℝ → ℝ} (hf : OddSignCond f Set.univ)
    (hF_top : Tendsto (hamPotential f) atTop atTop) : Tendsto (uCoord f) atBot atBot := by
  refine (tendsto_neg_atTop_atBot.comp
    ((tendsto_uCoord_atTop hF_top).comp tendsto_neg_atBot_atTop)).congr fun x ↦ ?_
  simp only [Function.comp_def, uCoord_neg hf x, neg_neg]

/-- Surjectivity of `uCoord f : ℝ → ℝ` under `OddSignCond`, continuity, and `(H2)`. -/
theorem surjective_uCoord {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop) : Function.Surjective (uCoord f) :=
  (continuous_uCoord hf_cont).surjective (tendsto_uCoord_atTop hF_top)
    (tendsto_uCoord_atBot hf hF_top)

/-- Bijectivity of `uCoord f : ℝ → ℝ` under `OddSignCond`, continuity, and `(H2)`. -/
theorem bijective_uCoord {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop) : Function.Bijective (uCoord f) :=
  ⟨(strictMono_uCoord hf hf_cont).injective, surjective_uCoord hf hf_cont hF_top⟩

/-- Under `(H2)` for `g`, `vCoord g y → +∞` as `y → +∞`. -/
theorem tendsto_vCoord_atTop {g : ℝ → ℝ} (hG_top : Tendsto (hamPotential g) atTop atTop) :
    Tendsto (vCoord g) atTop atTop := by
  simpa only [funext (vCoord_eq_uCoord g)] using
    tendsto_uCoord_atTop (tendsto_hamPotential_div_two_atTop hG_top)

/-- Under `OddSignCond` and `(H2)` for `g`, `vCoord g y → -∞` as `y → -∞`. -/
theorem tendsto_vCoord_atBot {g : ℝ → ℝ} (hg : OddSignCond g Set.univ)
    (hG_top : Tendsto (hamPotential g) atTop atTop) : Tendsto (vCoord g) atBot atBot := by
  simpa only [funext (vCoord_eq_uCoord g)] using
    tendsto_uCoord_atBot (oddSignCond_div_two hg) (tendsto_hamPotential_div_two_atTop hG_top)

/-- Surjectivity of `vCoord g : ℝ → ℝ` under `OddSignCond`, continuity, and `(H2)`. -/
theorem surjective_vCoord {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) : Function.Surjective (vCoord g) :=
  (continuous_vCoord hg_cont).surjective (tendsto_vCoord_atTop hG_top)
    (tendsto_vCoord_atBot hg hG_top)

/-- Bijectivity of `vCoord g : ℝ → ℝ` under `OddSignCond`, continuity, and `(H2)`. -/
theorem bijective_vCoord {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) : Function.Bijective (vCoord g) :=
  ⟨(strictMono_vCoord hg hg_cont).injective, surjective_vCoord hg hg_cont hG_top⟩

/-! ### 2. Inverse Coordinates `xOfU`, `yOfV` and Derivative Formula -/

/-- Inverse coordinate map `u ↦ x(u)` inverting `uCoord f`. -/
@[expose] noncomputable def xOfU (f : ℝ → ℝ) (u : ℝ) : ℝ := Function.invFun (uCoord f) u

/-- Explicit defining formula for `Papers.arxiv_2207_13615.xOfU`. -/
theorem xOfU_def (f : ℝ → ℝ) (u : ℝ) : xOfU f u = Function.invFun (uCoord f) u := rfl

/-- Inverse coordinate map `v ↦ y(v)` inverting `vCoord g`. -/
@[expose] noncomputable def yOfV (g : ℝ → ℝ) (v : ℝ) : ℝ := Function.invFun (vCoord g) v

/-- Explicit defining formula for `Papers.arxiv_2207_13615.yOfV`. -/
theorem yOfV_def (g : ℝ → ℝ) (v : ℝ) : yOfV g v = Function.invFun (vCoord g) v := rfl

/-- Rescaling identity `yOfV g v = xOfU (fun z ↦ g z / 2) v`. -/
theorem yOfV_eq_xOfU (g : ℝ → ℝ) (v : ℝ) : yOfV g v = xOfU (fun z ↦ g z / 2) v := by
  rw [yOfV_def, xOfU_def, funext (vCoord_eq_uCoord g)]

/-- Right-inverse identity `uCoord f (xOfU f u) = u`. -/
theorem uCoord_xOfU {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop) (u : ℝ) : uCoord f (xOfU f u) = u :=
  Function.invFun_eq (surjective_uCoord hf hf_cont hF_top u)

/-- Left-inverse identity `xOfU f (uCoord f x) = x`. -/
theorem xOfU_uCoord {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (x : ℝ) : xOfU f (uCoord f x) = x :=
  Function.leftInverse_invFun (strictMono_uCoord hf hf_cont).injective x

/-- Evaluation `xOfU f 0 = 0`. -/
theorem xOfU_zero {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f) :
    xOfU f 0 = 0 := by simpa only [uCoord_zero] using xOfU_uCoord hf hf_cont 0

/-- Odd symmetry `xOfU f (-u) = -xOfU f u`. -/
theorem xOfU_neg {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop) (u : ℝ) : xOfU f (-u) = -xOfU f u := by
  apply (strictMono_uCoord hf hf_cont).injective
  rw [uCoord_xOfU hf hf_cont hF_top (-u), uCoord_neg hf, uCoord_xOfU hf hf_cont hF_top u]

/-- Strict monotonicity of `xOfU f` on `ℝ`. -/
theorem strictMono_xOfU {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop) : StrictMono (xOfU f) := by
  intro u₁ u₂ hu; by_contra hle; push Not at hle
  have h := (strictMono_uCoord hf hf_cont).monotone hle
  rw [uCoord_xOfU hf hf_cont hF_top u₂, uCoord_xOfU hf hf_cont hF_top u₁] at h; linarith

/-- Continuity of `xOfU f` on `ℝ`. -/
theorem continuous_xOfU {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop) : Continuous (xOfU f) := by
  let e : ℝ ≃o ℝ := (strictMono_uCoord hf hf_cont).orderIsoOfSurjective
    (uCoord f) (surjective_uCoord hf hf_cont hF_top)
  have hsymm : (e.symm : ℝ → ℝ) = xOfU f := by
    ext u; apply (strictMono_uCoord hf hf_cont).injective
    rw [uCoord_xOfU hf hf_cont hF_top u]; exact e.apply_symm_apply u
  rw [← hsymm]; exact e.symm.continuous

/-- Divergence `xOfU f u → +∞` as `u → +∞`. -/
theorem tendsto_xOfU_atTop {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop) : Tendsto (xOfU f) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  refine ⟨uCoord f M, fun u hu ↦ ?_⟩
  have h := (strictMono_xOfU hf hf_cont hF_top).monotone hu
  rwa [xOfU_uCoord hf hf_cont M] at h

/-- Positivity characterization `0 < xOfU f u ↔ 0 < u`. -/
theorem xOfU_pos_iff {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop) (u : ℝ) : 0 < xOfU f u ↔ 0 < u := by
  rw [← uCoord_pos_iff hf hf_cont (xOfU f u), uCoord_xOfU hf hf_cont hF_top u]

/-- Negativity characterization `xOfU f u < 0 ↔ u < 0`. -/
theorem xOfU_neg_iff {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop) (u : ℝ) : xOfU f u < 0 ↔ u < 0 := by
  rw [← uCoord_neg_iff hf hf_cont (xOfU f u), uCoord_xOfU hf hf_cont hF_top u]

/-- Energy-coordinate identity `2 * hamPotential f (xOfU f u) = u ^ 2 / 2`. -/
theorem two_mul_hamPotential_xOfU {f : ℝ → ℝ} (hf : OddSignCond f Set.univ)
    (hf_cont : Continuous f) (hF_top : Tendsto (hamPotential f) atTop atTop) (u : ℝ) :
    2 * hamPotential f (xOfU f u) = u ^ 2 / 2 := by
  rw [uCoord_sq_eq hf hf_cont (xOfU f u), uCoord_xOfU hf hf_cont hF_top u]

/-- Right-inverse identity `vCoord g (yOfV g v) = v`. -/
theorem vCoord_yOfV {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) (v : ℝ) : vCoord g (yOfV g v) = v := by
  rw [vCoord_eq_uCoord, yOfV_eq_xOfU]; exact uCoord_xOfU (oddSignCond_div_two hg)
    (hg_cont.div_const 2) (tendsto_hamPotential_div_two_atTop hG_top) v

/-- Left-inverse identity `yOfV g (vCoord g y) = y`. -/
theorem yOfV_vCoord {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (y : ℝ) : yOfV g (vCoord g y) = y := by
  rw [vCoord_eq_uCoord, yOfV_eq_xOfU]
  exact xOfU_uCoord (oddSignCond_div_two hg) (hg_cont.div_const 2) y

/-- Evaluation `yOfV g 0 = 0`. -/
theorem yOfV_zero {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g) :
    yOfV g 0 = 0 := by simpa only [vCoord_zero] using yOfV_vCoord hg hg_cont 0

/-- Odd symmetry `yOfV g (-v) = -yOfV g v`. -/
theorem yOfV_neg {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) (v : ℝ) : yOfV g (-v) = -yOfV g v := by
  simp only [yOfV_eq_xOfU]; exact xOfU_neg (oddSignCond_div_two hg) (hg_cont.div_const 2)
    (tendsto_hamPotential_div_two_atTop hG_top) v

/-- Strict monotonicity of `yOfV g` on `ℝ`. -/
theorem strictMono_yOfV {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) : StrictMono (yOfV g) := by
  simpa only [funext (yOfV_eq_xOfU g)] using strictMono_xOfU (oddSignCond_div_two hg)
    (hg_cont.div_const 2) (tendsto_hamPotential_div_two_atTop hG_top)

/-- Continuity of `yOfV g` on `ℝ`. -/
theorem continuous_yOfV {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) : Continuous (yOfV g) := by
  simpa only [funext (yOfV_eq_xOfU g)] using continuous_xOfU (oddSignCond_div_two hg)
    (hg_cont.div_const 2) (tendsto_hamPotential_div_two_atTop hG_top)

/-- Divergence `yOfV g v → +∞` as `v → +∞`. -/
theorem tendsto_yOfV_atTop {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) : Tendsto (yOfV g) atTop atTop := by
  simpa only [funext (yOfV_eq_xOfU g)] using tendsto_xOfU_atTop (oddSignCond_div_two hg)
    (hg_cont.div_const 2) (tendsto_hamPotential_div_two_atTop hG_top)

/-- Positivity characterization `0 < yOfV g v ↔ 0 < v`. -/
theorem yOfV_pos_iff {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) (v : ℝ) : 0 < yOfV g v ↔ 0 < v := by
  rw [← vCoord_pos_iff hg hg_cont (yOfV g v), vCoord_yOfV hg hg_cont hG_top v]

/-- Negativity characterization `yOfV g v < 0 ↔ v < 0`. -/
theorem yOfV_neg_iff {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) (v : ℝ) : yOfV g v < 0 ↔ v < 0 := by
  rw [← vCoord_neg_iff hg hg_cont (yOfV g v), vCoord_yOfV hg hg_cont hG_top v]

/-- Energy-coordinate identity `hamPotential g (yOfV g v) = v ^ 2 / 2`. -/
theorem hamPotential_yOfV {g : ℝ → ℝ} (hg : OddSignCond g Set.univ)
    (hg_cont : Continuous g) (hG_top : Tendsto (hamPotential g) atTop atTop) (v : ℝ) :
    hamPotential g (yOfV g v) = v ^ 2 / 2 := by
  rw [vCoord_sq_eq hg hg_cont (yOfV g v), vCoord_yOfV hg hg_cont hG_top v]

private lemma hasDerivAt_uCoord_of_ne_zero {f : ℝ → ℝ} (hf : OddSignCond f Set.univ)
    (hf_cont : Continuous f) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (uCoord f) (2 * f x / uCoord f x) x := by
  have hF_pos := hamPotential_pos_of_ne_zero hf hf_cont.continuousOn (Set.mem_univ x) hx
  have hF_deriv := hasDerivAt_hamPotential hf_cont.continuousOn isOpen_univ convex_univ
    (Set.mem_univ 0) (Set.mem_univ x)
  have hsqrt : HasDerivAt (fun y ↦ 2 * Real.sqrt (hamPotential f y))
      (2 * ((1 / (2 * Real.sqrt (hamPotential f x))) * f x)) x :=
    ((Real.hasDerivAt_sqrt hF_pos.ne').comp x hF_deriv).const_mul 2
  have hsq_ne : Real.sqrt (hamPotential f x) ≠ 0 := (Real.sqrt_pos.mpr hF_pos).ne'
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · have hev : uCoord f =ᶠ[𝓝 x] fun y ↦ -(2 * Real.sqrt (hamPotential f y)) := by
      filter_upwards [Iio_mem_nhds hx_neg] with y hy
      simp only [uCoord_def, not_le.mpr hy, ↓reduceIte]; ring
    have hu : uCoord f x = -(2 * Real.sqrt (hamPotential f x)) := by
      simp only [uCoord_def, not_le.mpr hx_neg, ↓reduceIte]; ring
    rw [hu]; refine (hsqrt.neg.congr_of_eventuallyEq hev).congr_deriv ?_; field_simp [hsq_ne]
  · have hev : uCoord f =ᶠ[𝓝 x] fun y ↦ 2 * Real.sqrt (hamPotential f y) := by
      filter_upwards [Ioi_mem_nhds hx_pos] with y hy
      simp only [uCoord_def, hy.le, ↓reduceIte, one_mul]
    have hu : uCoord f x = 2 * Real.sqrt (hamPotential f x) := by
      simp only [uCoord_def, hx_pos.le, ↓reduceIte, one_mul]
    rw [hu]; refine (hsqrt.congr_of_eventuallyEq hev).congr_deriv ?_; field_simp [hsq_ne]

private lemma xOfU_ne_zero_of_ne {f : ℝ → ℝ} (hf : OddSignCond f Set.univ)
    (hf_cont : Continuous f) (hF_top : Tendsto (hamPotential f) atTop atTop)
    {u : ℝ} (hu : u ≠ 0) : xOfU f u ≠ 0 := fun h0 ↦ hu <| by
  rw [← uCoord_xOfU hf hf_cont hF_top u, h0, uCoord_zero]

/-- Derivative formula `x_u(u) = u / (2 f(x(u)))` for `u ≠ 0`. -/
theorem hasDerivAt_xOfU {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (xOfU f) (u / (2 * f (xOfU f u))) u := by
  have hx0 := xOfU_ne_zero_of_ne hf hf_cont hF_top hu
  have hfx0 : f (xOfU f u) ≠ 0 := (hf.eq_zero_iff (Set.mem_univ _)).not.mpr hx0
  have hu_deriv : HasDerivAt (uCoord f) (2 * f (xOfU f u) / u) (xOfU f u) := by
    simpa only [uCoord_xOfU hf hf_cont hF_top u] using hasDerivAt_uCoord_of_ne_zero hf hf_cont hx0
  have hd_ne : 2 * f (xOfU f u) / u ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hfx0) hu
  simpa only [inv_div] using HasDerivAt.of_local_left_inverse
    (continuous_xOfU hf hf_cont hF_top).continuousAt hu_deriv hd_ne
    (Eventually.of_forall (uCoord_xOfU hf hf_cont hF_top))

/-- Pointwise derivative value `deriv (xOfU f) u = u / (2 * f (xOfU f u))` for `u ≠ 0`. -/
theorem deriv_xOfU_eq {f : ℝ → ℝ} (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop) {u : ℝ} (hu : u ≠ 0) :
    deriv (xOfU f) u = u / (2 * f (xOfU f u)) := (hasDerivAt_xOfU hf hf_cont hF_top hu).deriv

/-- Derivative formula `y_v(v) = v / g(y(v))` for `v ≠ 0`. -/
theorem hasDerivAt_yOfV {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (yOfV g) (v / g (yOfV g v)) v := by
  have h := hasDerivAt_xOfU (oddSignCond_div_two hg) (hg_cont.div_const 2)
    (tendsto_hamPotential_div_two_atTop hG_top) hv
  simpa only [funext (yOfV_eq_xOfU g), mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h

/-- Pointwise derivative value `deriv (yOfV g) v = v / g (yOfV g v)` for `v ≠ 0`. -/
theorem deriv_yOfV_eq {g : ℝ → ℝ} (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop) {v : ℝ} (hv : v ≠ 0) :
    deriv (yOfV g) v = v / g (yOfV g v) := (hasDerivAt_yOfV hg hg_cont hG_top hv).deriv

/-! ### 3. Asymptotic Potential Ratios and Derivative Limits -/

private lemma integral_linear_bounds {f : ℝ → ℝ} {a b low high : ℝ}
    (hab : a ≤ b) (hf_cont : Continuous f)
    (hbounds : ∀ ξ ∈ Set.Icc a b, low * ξ ≤ f ξ ∧ f ξ ≤ high * ξ) :
    low * ((b ^ 2 - a ^ 2) / 2) ≤ ∫ ξ in a..b, f ξ ∧
      ∫ ξ in a..b, f ξ ≤ high * ((b ^ 2 - a ^ 2) / 2) := by
  have hi (c : ℝ) : ∫ ξ in a..b, c * ξ = c * ((b ^ 2 - a ^ 2) / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]
  exact ⟨hi low ▸ intervalIntegral.integral_mono_on hab
      ((continuous_const.mul continuous_id).intervalIntegrable a b)
      (hf_cont.intervalIntegrable a b) fun ξ hξ ↦ (hbounds ξ hξ).1,
    hi high ▸ intervalIntegral.integral_mono_on hab (hf_cont.intervalIntegrable a b)
      ((continuous_const.mul continuous_id).intervalIntegrable a b) fun ξ hξ ↦ (hbounds ξ hξ).2⟩

/-- Potential-to-quadratic limit `F(x) / x² → a / 2` as `x → 0` when `f(x) / x → a`. -/
theorem tendsto_hamPotential_div_sq_zero {f : ℝ → ℝ} {a : ℝ}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (htend : Tendsto (fun x ↦ f x / x) (𝓝[≠] 0) (𝓝 a)) :
    Tendsto (fun x ↦ hamPotential f x / x ^ 2) (𝓝[≠] 0) (𝓝 (a / 2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds] at htend ⊢; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := htend ε hε
  refine ⟨δ, hδ_pos, fun {x} hx_ne hx_dist ↦ ?_⟩
  have hpos_bound : ∀ {y : ℝ}, 0 < y → dist y 0 < δ →
      dist (hamPotential f y / y ^ 2) (a / 2) < ε := by
    intro y hy hy_dist
    have hbounds : ∀ ξ ∈ Set.Icc (0 : ℝ) y, (a - ε) * ξ ≤ f ξ ∧ f ξ ≤ (a + ε) * ξ := by
      intro ξ hξ; rcases eq_or_lt_of_le hξ.1 with rfl | hξ_pos
      · simp only [mul_zero, hf.map_zero, le_refl, and_self]
      · have hq := hδ hξ_pos.ne' (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hξ_pos]
          rw [Real.dist_eq, sub_zero, abs_of_pos hy] at hy_dist; exact hξ.2.trans_lt hy_dist)
        rw [Real.dist_eq, abs_sub_lt_iff] at hq
        exact ⟨(le_div_iff₀ hξ_pos).mp (by linarith), (div_le_iff₀ hξ_pos).mp (by linarith)⟩
    obtain ⟨hlow, hhigh⟩ := integral_linear_bounds hy.le hf_cont hbounds
    rw [zero_pow two_ne_zero, sub_zero, ← hamPotential_def] at hlow hhigh
    have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy
    have h1 : (a - ε) / 2 ≤ hamPotential f y / y ^ 2 := (le_div_iff₀ hy2).mpr (by linarith)
    have h2 : hamPotential f y / y ^ 2 ≤ (a + ε) / 2 := (div_le_iff₀ hy2).mpr (by linarith)
    rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
  rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
  · rw [show hamPotential f x / x ^ 2 = hamPotential f (-x) / (-x) ^ 2 by
      rw [hamPotential_neg hf (Set.mem_univ x), neg_sq]]
    exact hpos_bound (neg_pos.mpr hx_neg)
      (by simpa only [Real.dist_eq, sub_zero, abs_neg] using hx_dist)
  · exact hpos_bound hx_pos hx_dist

/-- Potential-to-quadratic limit `F(x) / x² → A / 2` as `x → +∞` when `f(x) / x → A`. -/
theorem tendsto_hamPotential_div_sq_atTop {f : ℝ → ℝ} {A : ℝ}
    (hf_cont : Continuous f) (htend : Tendsto (fun x ↦ f x / x) atTop (𝓝 A)) :
    Tendsto (fun x ↦ hamPotential f x / x ^ 2) atTop (𝓝 (A / 2)) := by
  rw [Metric.tendsto_atTop] at htend ⊢; intro ε hε
  obtain ⟨M₀, hM₀⟩ := htend (ε / 2) (half_pos hε)
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  let C : ℝ := hamPotential f M
  let c₁ : ℝ := C - (A - ε / 2) * M ^ 2 / 2
  let c₂ : ℝ := C - (A + ε / 2) * M ^ 2 / 2
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop two_ne_zero) : Tendsto (fun x : ℝ ↦ c₁ / x ^ 2) atTop (𝓝 0))
    (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp (tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop two_ne_zero) : Tendsto (fun x : ℝ ↦ c₂ / x ^ 2) atTop (𝓝 0))
    (ε / 2) (half_pos hε)
  refine ⟨max M (max K₁ K₂), fun x hx ↦ ?_⟩
  have hMx : M ≤ x := (le_max_left M _).trans hx
  have hbounds : ∀ ξ ∈ Set.Icc M x, (A - ε / 2) * ξ ≤ f ξ ∧ f ξ ≤ (A + ε / 2) * ξ := by
    intro ξ hξ; have hξ_pos : 0 < ξ := hM_pos.trans_le hξ.1
    have hq := hM₀ ξ ((le_max_left M₀ 1).trans hξ.1); rw [Real.dist_eq, abs_sub_lt_iff] at hq
    exact ⟨(le_div_iff₀ hξ_pos).mp (by linarith), (div_le_iff₀ hξ_pos).mp (by linarith)⟩
  obtain ⟨hlow_tail, hhigh_tail⟩ := integral_linear_bounds hMx hf_cont hbounds
  have hsplit : hamPotential f x = C + ∫ ξ in M..x, f ξ := by
    rw [hamPotential_def, ← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 M) (hf_cont.intervalIntegrable M x)]; rfl
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos (hM_pos.trans_le hMx)
  have hmul1 : ((A - ε / 2) / 2 + c₁ / x ^ 2) * x ^ 2 = C + (A - ε / 2) * ((x ^ 2 - M ^ 2) / 2) :=
    by rw [add_mul, div_mul_cancel₀ _ hx2.ne']; dsimp only [c₁]; ring
  have hmul2 : ((A + ε / 2) / 2 + c₂ / x ^ 2) * x ^ 2 = C + (A + ε / 2) * ((x ^ 2 - M ^ 2) / 2) :=
    by rw [add_mul, div_mul_cancel₀ _ hx2.ne']; dsimp only [c₂]; ring
  have h1 : (A - ε / 2) / 2 + c₁ / x ^ 2 ≤ hamPotential f x / x ^ 2 :=
    (le_div_iff₀ hx2).mpr (by linarith)
  have h2 : hamPotential f x / x ^ 2 ≤ (A + ε / 2) / 2 + c₂ / x ^ 2 :=
    (div_le_iff₀ hx2).mpr (by linarith)
  have hc1 := hK₁ x ((le_max_left K₁ K₂).trans ((le_max_right M _).trans hx))
  have hc2 := hK₂ x ((le_max_right K₁ K₂).trans ((le_max_right M _).trans hx))
  rw [Real.dist_eq, sub_zero, abs_lt] at hc1 hc2; rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [hc1.1, hc2.2]

private lemma uCoord_div_eq_two_mul_sqrt {f : ℝ → ℝ} (hf : OddSignCond f Set.univ)
    (hf_cont : Continuous f) {x : ℝ} (hx : x ≠ 0) :
    uCoord f x / x = 2 * Real.sqrt (hamPotential f x / x ^ 2) := by
  have hF := hamPotential_nonneg hf hf_cont.continuousOn (Set.mem_univ x)
  rw [Real.sqrt_div hF, Real.sqrt_sq_eq_abs]
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · rw [uCoord_def, ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hx_neg) h).elim,
      abs_of_neg hx_neg]; ring
  · rw [uCoord_def, ite_eq_left_iff.mpr fun h ↦ (h hx_pos.le).elim, abs_of_pos hx_pos]; ring

private lemma sqrt_div_self_eq {c : ℝ} (hc : 0 < c) : Real.sqrt c / c = 1 / Real.sqrt c := by
  have hsq_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  field_simp [hsq_pos.ne']; exact Real.sq_sqrt hc.le

private lemma tendsto_uCoord_div_zero {f : ℝ → ℝ} {a : ℝ}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (htend : Tendsto (fun x ↦ f x / x) (𝓝[≠] 0) (𝓝 a)) :
    Tendsto (fun x ↦ uCoord f x / x) (𝓝[≠] 0) (𝓝 (Real.sqrt (2 * a))) := by
  have hsqrt : Tendsto (fun x ↦ 2 * Real.sqrt (hamPotential f x / x ^ 2))
      (𝓝[≠] 0) (𝓝 (2 * Real.sqrt (a / 2))) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_hamPotential_div_sq_zero hf hf_cont htend)).const_mul 2
  rw [two_mul_sqrt_half] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (uCoord_div_eq_two_mul_sqrt hf hf_cont hx).symm

/-- Differentiability at `u = 0` and derivative limit `x_u(0) = lim_{u → 0} x_u(u) = 1 / √(2a)`. -/
theorem hasDerivAt_xOfU_zero_of_tendsto {f : ℝ → ℝ} {a : ℝ}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (ha : 0 < a) (htend : Tendsto (fun x ↦ f x / x) (𝓝[≠] 0) (𝓝 a)) :
    HasDerivAt (xOfU f) (1 / Real.sqrt (2 * a)) 0 ∧
      Tendsto (fun u ↦ u / (2 * f (xOfU f u))) (𝓝[≠] 0) (𝓝 (1 / Real.sqrt (2 * a))) := by
  have hslope : Tendsto (slope (uCoord f) 0) (𝓝[≠] 0) (𝓝 (Real.sqrt (2 * a))) := by
    refine (tendsto_uCoord_div_zero hf hf_cont htend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp only [slope_def_field, uCoord_zero, sub_zero]
  have hc0 : ContinuousAt (xOfU f) 0 := (continuous_xOfU hf hf_cont hF_top).continuousAt
  have hd0 : HasDerivAt (uCoord f) (Real.sqrt (2 * a)) (xOfU f 0) := by
    simpa only [xOfU_zero hf hf_cont] using hasDerivAt_iff_tendsto_slope.mpr hslope
  have hsq_pos : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.mpr (by positivity)
  have hx_deriv0 : HasDerivAt (xOfU f) (1 / Real.sqrt (2 * a)) 0 := by
    simpa only [one_div] using HasDerivAt.of_local_left_inverse hc0 hd0 hsq_pos.ne'
      (Eventually.of_forall (uCoord_xOfU hf hf_cont hF_top))
  refine ⟨hx_deriv0, ?_⟩
  have hx_tend : Tendsto (xOfU f) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Tendsto (xOfU f) (𝓝 0) (𝓝 (xOfU f 0)) := hc0.tendsto
      rw [xOfU_zero hf hf_cont] at hc; exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact xOfU_ne_zero_of_ne hf hf_cont hF_top hu
  have hquo := ((tendsto_uCoord_div_zero hf hf_cont htend).comp hx_tend).div
    ((htend.comp hx_tend).const_mul 2) (by positivity)
  rw [sqrt_div_self_eq (by positivity : 0 < 2 * a)] at hquo
  refine hquo.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hx_ne := xOfU_ne_zero_of_ne hf hf_cont hF_top hu
  simp only [Pi.div_apply, Function.comp_def, uCoord_xOfU hf hf_cont hF_top u]
  field_simp [hx_ne]

/-- Asymptotic derivative limit `lim_{u → +∞} x_u(u) = 1 / √(2A)`. -/
theorem tendsto_xOfU_deriv_atTop {f : ℝ → ℝ} {A : ℝ}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hA : 0 < A) (htend : Tendsto (fun x ↦ f x / x) atTop (𝓝 A)) :
    Tendsto (fun u ↦ u / (2 * f (xOfU f u))) atTop (𝓝 (1 / Real.sqrt (2 * A))) := by
  have hu_div : Tendsto (fun x ↦ uCoord f x / x) atTop (𝓝 (Real.sqrt (2 * A))) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_hamPotential_div_sq_atTop hf_cont htend)).const_mul 2
    rw [two_mul_sqrt_half] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (uCoord_div_eq_two_mul_sqrt hf hf_cont hx.ne').symm
  have hx_top := tendsto_xOfU_atTop hf hf_cont hF_top
  have hquo := (hu_div.comp hx_top).div ((htend.comp hx_top).const_mul 2) (by positivity)
  rw [sqrt_div_self_eq (by positivity : 0 < 2 * A)] at hquo
  refine hquo.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hx_ne : xOfU f u ≠ 0 := ((xOfU_pos_iff hf hf_cont hF_top u).mpr hu).ne'
  simp only [Pi.div_apply, Function.comp_def, uCoord_xOfU hf hf_cont hF_top u]
  field_simp [hx_ne]

/-- Differentiability at `v = 0` and derivative limit `y_v(0) = lim_{v → 0} y_v(v) = 1 / √b`. -/
theorem hasDerivAt_yOfV_zero_of_tendsto {g : ℝ → ℝ} {b : ℝ}
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop)
    (hb : 0 < b) (htend : Tendsto (fun y ↦ g y / y) (𝓝[≠] 0) (𝓝 b)) :
    HasDerivAt (yOfV g) (1 / Real.sqrt b) 0 ∧
      Tendsto (fun v ↦ v / g (yOfV g v)) (𝓝[≠] 0) (𝓝 (1 / Real.sqrt b)) := by
  have h := hasDerivAt_xOfU_zero_of_tendsto (oddSignCond_div_two hg) (hg_cont.div_const 2)
    (tendsto_hamPotential_div_two_atTop hG_top) (half_pos hb)
    (by simpa only [div_right_comm] using htend.div_const 2)
  simpa only [funext (yOfV_eq_xOfU g), mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h

/-- Asymptotic derivative limit `lim_{v → +∞} y_v(v) = 1 / √B`. -/
theorem tendsto_yOfV_deriv_atTop {g : ℝ → ℝ} {B : ℝ}
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop)
    (hB : 0 < B) (htend : Tendsto (fun y ↦ g y / y) atTop (𝓝 B)) :
    Tendsto (fun v ↦ v / g (yOfV g v)) atTop (𝓝 (1 / Real.sqrt B)) := by
  have h := tendsto_xOfU_deriv_atTop (oddSignCond_div_two hg) (hg_cont.div_const 2)
    (tendsto_hamPotential_div_two_atTop hG_top) (half_pos hB)
    (by simpa only [div_right_comm] using htend.div_const 2)
  simpa only [funext (yOfV_eq_xOfU g), mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h

private lemma tendsto_real_of_ereal {φ : ℝ → ℝ} {F : Filter ℝ} {c : EReal}
    (hc0 : (0 : EReal) < c) (hcT : c < ⊤)
    (h : Tendsto (fun x ↦ (φ x : EReal)) F (𝓝 c)) : Tendsto φ F (𝓝 c.toReal) := by
  rw [← EReal.coe_toReal hcT.ne (ne_of_gt (lt_trans EReal.bot_lt_zero hc0))] at h
  exact EReal.tendsto_coe.mp h

private lemma toReal_pos_of_ereal {c : EReal} (hc0 : (0 : EReal) < c) (hcT : c < ⊤) :
    0 < c.toReal := by
  have h := hc0
  rw [← EReal.coe_toReal hcT.ne (ne_of_gt (lt_trans EReal.bot_lt_zero hc0))] at h
  exact EReal.coe_lt_coe_iff.mp h

/-- Section 4, Lemma 8 (`main.tex:468-483`): under `(H1)`
and `(H2)` with `(f1-3)` and `(g1-3)`, finite positive limits `a, b ∈ (0, ∞)` imply `x` and `y`
are differentiable at `0` with `x_u(0) = lim_{u → 0} x_u(u) = 1 / √(2a)` and
`y_v(0) = lim_{v → 0} y_v(v) = 1 / √b`, while finite positive limits `A, B ∈ (0, ∞)` imply
`lim_{u → ∞} x_u(u) = 1 / √(2A)` and `lim_{v → ∞} y_v(v) = 1 / √B`. -/
theorem section4_lemma1 {f g : ℝ → ℝ} {a A b B : EReal}
    (hf : OddSignCond f Set.univ) (hf_cont : Continuous f)
    (hF_top : Tendsto (hamPotential f) atTop atTop)
    (hg : OddSignCond g Set.univ) (hg_cont : Continuous g)
    (hG_top : Tendsto (hamPotential g) atTop atTop)
    (ha_lim : Tendsto (fun x ↦ (f x / x : EReal)) (𝓝[≠] 0) (𝓝 a))
    (hA_lim : Tendsto (fun x ↦ (f x / x : EReal)) atTop (𝓝 A))
    (hb_lim : Tendsto (fun y ↦ (g y / y : EReal)) (𝓝[≠] 0) (𝓝 b))
    (hB_lim : Tendsto (fun y ↦ (g y / y : EReal)) atTop (𝓝 B)) :
    ((0 : EReal) < a ∧ a < ⊤ → (0 : EReal) < b ∧ b < ⊤ →
      HasDerivAt (xOfU f) (1 / Real.sqrt (2 * a.toReal)) 0 ∧
        Tendsto (deriv (xOfU f)) (𝓝[≠] 0) (𝓝 (1 / Real.sqrt (2 * a.toReal))) ∧
        Tendsto (fun u ↦ u / (2 * f (xOfU f u))) (𝓝[≠] 0)
          (𝓝 (1 / Real.sqrt (2 * a.toReal))) ∧
      HasDerivAt (yOfV g) (1 / Real.sqrt b.toReal) 0 ∧
        Tendsto (deriv (yOfV g)) (𝓝[≠] 0) (𝓝 (1 / Real.sqrt b.toReal)) ∧
        Tendsto (fun v ↦ v / g (yOfV g v)) (𝓝[≠] 0) (𝓝 (1 / Real.sqrt b.toReal))) ∧
    ((0 : EReal) < A ∧ A < ⊤ → (0 : EReal) < B ∧ B < ⊤ →
      Tendsto (deriv (xOfU f)) atTop (𝓝 (1 / Real.sqrt (2 * A.toReal))) ∧
        Tendsto (fun u ↦ u / (2 * f (xOfU f u))) atTop
          (𝓝 (1 / Real.sqrt (2 * A.toReal))) ∧
      Tendsto (deriv (yOfV g)) atTop (𝓝 (1 / Real.sqrt B.toReal)) ∧
        Tendsto (fun v ↦ v / g (yOfV g v)) atTop (𝓝 (1 / Real.sqrt B.toReal))) := by
  constructor
  · rintro ⟨ha0, haT⟩ ⟨hb0, hbT⟩
    obtain ⟨hx_d0, hx_lim0⟩ := hasDerivAt_xOfU_zero_of_tendsto hf hf_cont hF_top
      (toReal_pos_of_ereal ha0 haT) (tendsto_real_of_ereal ha0 haT ha_lim)
    obtain ⟨hy_d0, hy_lim0⟩ := hasDerivAt_yOfV_zero_of_tendsto hg hg_cont hG_top
      (toReal_pos_of_ereal hb0 hbT) (tendsto_real_of_ereal hb0 hbT hb_lim)
    have hx_dlim : Tendsto (deriv (xOfU f)) (𝓝[≠] 0)
        (𝓝 (1 / Real.sqrt (2 * a.toReal))) := by
      refine hx_lim0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (deriv_xOfU_eq hf hf_cont hF_top hu).symm
    have hy_dlim : Tendsto (deriv (yOfV g)) (𝓝[≠] 0) (𝓝 (1 / Real.sqrt b.toReal)) := by
      refine hy_lim0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (deriv_yOfV_eq hg hg_cont hG_top hv).symm
    exact ⟨hx_d0, hx_dlim, hx_lim0, hy_d0, hy_dlim, hy_lim0⟩
  · rintro ⟨hA0, hAT⟩ ⟨hB0, hBT⟩
    have hx_top := tendsto_xOfU_deriv_atTop hf hf_cont hF_top
      (toReal_pos_of_ereal hA0 hAT) (tendsto_real_of_ereal hA0 hAT hA_lim)
    have hy_top := tendsto_yOfV_deriv_atTop hg hg_cont hG_top
      (toReal_pos_of_ereal hB0 hBT) (tendsto_real_of_ereal hB0 hBT hB_lim)
    have hx_dtop : Tendsto (deriv (xOfU f)) atTop (𝓝 (1 / Real.sqrt (2 * A.toReal))) := by
      refine hx_top.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact (deriv_xOfU_eq hf hf_cont hF_top hu.ne').symm
    have hy_dtop : Tendsto (deriv (yOfV g)) atTop (𝓝 (1 / Real.sqrt B.toReal)) := by
      refine hy_top.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
      exact (deriv_yOfV_eq hg hg_cont hG_top hv.ne').symm
    exact ⟨hx_dtop, hx_top, hy_dtop, hy_top⟩

/-! ### 4. Non-Vacuity Witness (`f = g = id`) -/

/-- For `f = id`, `hamPotential id x = x ^ 2 / 2`. -/
theorem hamPotential_id (x : ℝ) : hamPotential id x = x ^ 2 / 2 := by
  rw [hamPotential_def]
  change ∫ ξ in (0 : ℝ)..x, ξ = x ^ 2 / 2
  rw [integral_id, zero_pow two_ne_zero, sub_zero]

/-- For `f = id`, `hamPotential id x → +∞` as `x → +∞`. -/
theorem tendsto_hamPotential_id_atTop : Tendsto (hamPotential id) atTop atTop := by
  rw [show hamPotential id = fun x : ℝ ↦ x ^ 2 / 2 from funext hamPotential_id]
  exact (tendsto_pow_atTop two_ne_zero).atTop_div_const zero_lt_two

/-- Explicit linear witness `uCoord id x = √2 * x`. -/
theorem uCoord_id (x : ℝ) : uCoord id x = Real.sqrt 2 * x := by
  rw [uCoord_def, hamPotential_id, two_mul_sqrt_half (x ^ 2),
    Real.sqrt_mul zero_le_two (x ^ 2), Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 x with hx | hx
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, one_mul, abs_of_nonneg hx]
  · rw [ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hx) h).elim, abs_of_neg hx]; ring

/-- Explicit linear inverse witness `xOfU id u = u / √2`. -/
theorem xOfU_id (u : ℝ) : xOfU id u = u / Real.sqrt 2 := by
  apply (strictMono_uCoord oddSignCond_id continuous_id).injective
  rw [uCoord_xOfU oddSignCond_id continuous_id tendsto_hamPotential_id_atTop u, uCoord_id]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']

/-- Explicit linear witness `vCoord id y = y`. -/
theorem vCoord_id (y : ℝ) : vCoord id y = y := by
  rw [vCoord_def, hamPotential_id, show 2 * (y ^ 2 / 2) = y ^ 2 by ring, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 y with hy | hy
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hy).elim, one_mul, abs_of_nonneg hy]
  · rw [ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hy) h).elim, abs_of_neg hy]; ring

/-- Explicit linear inverse witness `yOfV id v = v`. -/
theorem yOfV_id (v : ℝ) : yOfV id v = v := by
  apply (strictMono_vCoord oddSignCond_id continuous_id).injective
  rw [vCoord_yOfV oddSignCond_id continuous_id tendsto_hamPotential_id_atTop v, vCoord_id]

/-- Joint non-vacuity witness for Section 4, Lemma 8 (`f = g = id`, `a = A = b = B = 1`). -/
theorem section4_lemma1_linear_witness :
    OddSignCond id Set.univ ∧ Continuous (id : ℝ → ℝ) ∧
      Tendsto (hamPotential id) atTop atTop ∧
      Tendsto (fun x : ℝ ↦ ((id x / x : ℝ) : EReal)) (𝓝[≠] 0) (𝓝 (1 : EReal)) ∧
      Tendsto (fun x : ℝ ↦ ((id x / x : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) ∧
      HasDerivAt (xOfU id) (1 / Real.sqrt 2) 0 ∧
      HasDerivAt (yOfV id) 1 0 := by
  have hlim0 : Tendsto (fun x : ℝ ↦ ((id x / x : ℝ) : EReal)) (𝓝[≠] 0) (𝓝 (1 : EReal)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [id_eq, div_self hx, EReal.coe_one]
  have hlimTop : Tendsto (fun x : ℝ ↦ ((id x / x : ℝ) : EReal)) atTop (𝓝 (1 : EReal)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [id_eq, div_self hx.ne', EReal.coe_one]
  obtain ⟨hleft, -⟩ := section4_lemma1 oddSignCond_id continuous_id tendsto_hamPotential_id_atTop
    oddSignCond_id continuous_id tendsto_hamPotential_id_atTop hlim0 hlimTop hlim0 hlimTop
  obtain ⟨hx0, -, -, hy0, -, -⟩ :=
    hleft ⟨EReal.coe_lt_coe_iff.mpr zero_lt_one, EReal.coe_lt_top 1⟩
      ⟨EReal.coe_lt_coe_iff.mpr zero_lt_one, EReal.coe_lt_top 1⟩
  simp only [EReal.toReal_one, mul_one, Real.sqrt_one, div_one] at hx0 hy0
  exact ⟨oddSignCond_id, continuous_id, tendsto_hamPotential_id_atTop, hlim0, hlimTop, hx0, hy0⟩

end Papers.arxiv_2207_13615

end
