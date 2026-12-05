module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

import PaperLib.Probability.MarkovProcess.FellerSemigroup
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Example B Carrier: Compact Interval `[0, r]` and `C²[0, r]` Calculus

State-space carrier `IntervalI r := Set.Icc (0 : ℝ) r` and `C²[0, r]` calculus infrastructure for
Section 6.2 (, `konkusarchiv.tex`, ll. 885–910) of Adam Bobrowski,
*Concatenation of dishonest Feller processes, exit laws, and limit theorems on graphs*,
`arXiv:2204.09354`:

* `IntervalI`, endpoints `intervalZero` and `intervalRight`, clamped extension `intervalExtend`.
* One-sided/within-interval derivatives `intervalDeriv` and `intervalDeriv2`, `C²[0, r]` predicate
  `HasContinuousSecondDeriv`, linearity, and `hasContinuousSecondDeriv_of_hasDerivAt`.
* Endpoint and interior maximum-principle derivative bounds, affine characterization of
  `f'' = 0`, and smooth cubic collar bump functions `collarLeft` and `collarRight`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2204_09354

section IntervalCalculus

/-- The compact interval `[0, r]` for `r > 0`. -/
abbrev IntervalI (r : ℝ) : Type := Set.Icc (0 : ℝ) r

/-- The left endpoint `0` of `[0, r]`. -/
def intervalZero (r : ℝ) (hr : 0 < r) : IntervalI r := ⟨0, left_mem_Icc.mpr hr.le⟩

/-- Coercion of `intervalZero` to `ℝ`. -/
@[simp] theorem intervalZero_coe (r : ℝ) (hr : 0 < r) : (intervalZero r hr : ℝ) = 0 := rfl

/-- The right endpoint `r` of `[0, r]`. -/
def intervalRight (r : ℝ) (hr : 0 < r) : IntervalI r := ⟨r, right_mem_Icc.mpr hr.le⟩

/-- Coercion of `intervalRight` to `ℝ`. -/
@[simp] theorem intervalRight_coe (r : ℝ) (hr : 0 < r) : (intervalRight r hr : ℝ) = r := rfl

/-- Clamped continuous extension of `f : C(IntervalI r, ℝ)` to `ℝ`. -/
def intervalExtend (r : ℝ) (hr : 0 < r) (f : C(IntervalI r, ℝ)) (y : ℝ) : ℝ :=
  f (Set.projIcc 0 r hr.le y)

/-- Definitional unfolding of `intervalExtend`. -/
theorem intervalExtend_def (r : ℝ) (hr : 0 < r) (f : C(IntervalI r, ℝ)) (y : ℝ) :
    intervalExtend r hr f y = f (Set.projIcc 0 r hr.le y) := rfl

/-- Evaluation of `intervalExtend` on `[0, r]`. -/
@[simp] theorem intervalExtend_of_mem (r : ℝ) (hr : 0 < r) (f : C(IntervalI r, ℝ))
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) r) : intervalExtend r hr f y = f ⟨y, hy⟩ := by
  rw [intervalExtend_def, Set.projIcc_of_mem hr.le hy]

/-- Evaluation of `intervalExtend` at a subtype point `x : IntervalI r`. -/
theorem intervalExtend_coe (r : ℝ) (hr : 0 < r) (f : C(IntervalI r, ℝ)) (x : IntervalI r) :
    intervalExtend r hr f (x : ℝ) = f x := intervalExtend_of_mem r hr f x.2

/-- Continuity of `intervalExtend r hr f` on `ℝ`. -/
theorem continuous_intervalExtend (r : ℝ) (hr : 0 < r) (f : C(IntervalI r, ℝ)) :
    Continuous (intervalExtend r hr f) := f.continuous.comp continuous_projIcc

@[simp] theorem intervalExtend_add (r : ℝ) (hr : 0 < r) (f g : C(IntervalI r, ℝ)) (y : ℝ) :
    intervalExtend r hr (f + g) y = intervalExtend r hr f y + intervalExtend r hr g y := rfl

@[simp] theorem intervalExtend_smul (r : ℝ) (hr : 0 < r) (c : ℝ)
    (f : C(IntervalI r, ℝ)) (y : ℝ) :
    intervalExtend r hr (c • f) y = c * intervalExtend r hr f y := rfl

/-- Supremum-norm bound for `intervalExtend`. -/
theorem abs_intervalExtend_le (r : ℝ) (hr : 0 < r) (f : C(IntervalI r, ℝ)) (y : ℝ) :
    |intervalExtend r hr f y| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs, intervalExtend_def] using
    f.norm_coe_le_norm (Set.projIcc 0 r hr.le y)

/-- First derivative within `[0, r]` of `f : C(IntervalI r, ℝ)`. -/
def intervalDeriv (r : ℝ) (hr : 0 < r) (f : C(IntervalI r, ℝ)) (x : IntervalI r) : ℝ :=
  derivWithin (intervalExtend r hr f) (Set.Icc (0 : ℝ) r) (x : ℝ)

theorem intervalDeriv_def (r : ℝ) (hr : 0 < r) (f : C(IntervalI r, ℝ)) (x : IntervalI r) :
    intervalDeriv r hr f x =
      derivWithin (intervalExtend r hr f) (Set.Icc (0 : ℝ) r) (x : ℝ) := rfl

/-- Second derivative within `[0, r]` of `f : C(IntervalI r, ℝ)`. -/
def intervalDeriv2 (r : ℝ) (hr : 0 < r) (f : C(IntervalI r, ℝ)) (x : IntervalI r) : ℝ :=
  derivWithin (fun y : ℝ ↦ intervalDeriv r hr f (Set.projIcc 0 r hr.le y))
    (Set.Icc (0 : ℝ) r) (x : ℝ)

theorem intervalDeriv2_def (r : ℝ) (hr : 0 < r) (f : C(IntervalI r, ℝ)) (x : IntervalI r) :
    intervalDeriv2 r hr f x =
      derivWithin (fun y : ℝ ↦ intervalDeriv r hr f (Set.projIcc 0 r hr.le y))
        (Set.Icc (0 : ℝ) r) (x : ℝ) := rfl

/-- Predicate expressing that `f : C(IntervalI r, ℝ)` belongs to `C^2[0, r]`. -/
def HasContinuousSecondDeriv (r : ℝ) (hr : 0 < r) (f : C(IntervalI r, ℝ)) : Prop :=
  ∃ f' f'' : C(IntervalI r, ℝ), ∀ x : IntervalI r,
    HasDerivWithinAt (intervalExtend r hr f) (f' x) (Set.Icc (0 : ℝ) r) (x : ℝ) ∧
      HasDerivWithinAt (intervalExtend r hr f') (f'' x) (Set.Icc (0 : ℝ) r) (x : ℝ)

theorem hasContinuousSecondDeriv_def (r : ℝ) (hr : 0 < r) (f : C(IntervalI r, ℝ)) :
    HasContinuousSecondDeriv r hr f =
      (∃ f' f'' : C(IntervalI r, ℝ), ∀ x : IntervalI r,
        HasDerivWithinAt (intervalExtend r hr f) (f' x) (Set.Icc (0 : ℝ) r) (x : ℝ) ∧
          HasDerivWithinAt (intervalExtend r hr f') (f'' x) (Set.Icc (0 : ℝ) r) (x : ℝ)) := rfl

@[simp, grind =] theorem hasContinuousSecondDeriv_iff {r : ℝ} {hr : 0 < r}
    {f : C(IntervalI r, ℝ)} : HasContinuousSecondDeriv r hr f ↔
      ∃ f' f'' : C(IntervalI r, ℝ), ∀ x : IntervalI r,
        HasDerivWithinAt (intervalExtend r hr f) (f' x) (Set.Icc (0 : ℝ) r) (x : ℝ) ∧
          HasDerivWithinAt (intervalExtend r hr f') (f'' x) (Set.Icc (0 : ℝ) r) (x : ℝ) :=
  Iff.rfl

lemma intervalDeriv_eq_of_hasDerivWithinAt {r : ℝ} {hr : 0 < r} {f g : C(IntervalI r, ℝ)}
    (hg : ∀ x : IntervalI r,
      HasDerivWithinAt (intervalExtend r hr f) (g x) (Set.Icc (0 : ℝ) r) (x : ℝ))
    (x : IntervalI r) : intervalDeriv r hr f x = g x :=
  (hg x).derivWithin (uniqueDiffOn_Icc hr (x : ℝ) x.2)

lemma intervalDeriv2_eq_of_hasDerivWithinAt {r : ℝ} {hr : 0 < r}
    {f g h : C(IntervalI r, ℝ)}
    (hg : ∀ x : IntervalI r,
      HasDerivWithinAt (intervalExtend r hr f) (g x) (Set.Icc (0 : ℝ) r) (x : ℝ))
    (hh : ∀ x : IntervalI r,
      HasDerivWithinAt (intervalExtend r hr g) (h x) (Set.Icc (0 : ℝ) r) (x : ℝ))
    (x : IntervalI r) : intervalDeriv2 r hr f x = h x := by
  have heq : EqOn (fun y : ℝ ↦ intervalDeriv r hr f (Set.projIcc 0 r hr.le y))
      (intervalExtend r hr g) (Set.Icc (0 : ℝ) r) := fun y hy ↦ by
    dsimp only; rw [intervalExtend_of_mem r hr g hy, Set.projIcc_of_mem hr.le hy]
    exact intervalDeriv_eq_of_hasDerivWithinAt hg ⟨y, hy⟩
  rw [intervalDeriv2_def]
  exact ((hh x).congr heq (heq x.2)).derivWithin (uniqueDiffOn_Icc hr (x : ℝ) x.2)

lemma hasDerivWithinAt_intervalDeriv {r : ℝ} {hr : 0 < r}
    {f : C(IntervalI r, ℝ)} (hf : HasContinuousSecondDeriv r hr f) :
    (∀ x : IntervalI r, HasDerivWithinAt (intervalExtend r hr f)
        (intervalDeriv r hr f x) (Set.Icc (0 : ℝ) r) (x : ℝ)) ∧
      (∀ x : IntervalI r, HasDerivWithinAt
        (fun y : ℝ ↦ intervalDeriv r hr f (Set.projIcc 0 r hr.le y))
        (intervalDeriv2 r hr f x) (Set.Icc (0 : ℝ) r) (x : ℝ)) := by
  obtain ⟨g, h, hgh⟩ := hf
  have hfg : ∀ x, intervalDeriv r hr f x = g x :=
    fun x ↦ intervalDeriv_eq_of_hasDerivWithinAt (fun y ↦ (hgh y).1) x
  have hfh : ∀ x, intervalDeriv2 r hr f x = h x :=
    fun x ↦ intervalDeriv2_eq_of_hasDerivWithinAt (fun y ↦ (hgh y).1) (fun y ↦ (hgh y).2) x
  have heq : EqOn (fun y : ℝ ↦ intervalDeriv r hr f (Set.projIcc 0 r hr.le y))
      (intervalExtend r hr g) (Set.Icc (0 : ℝ) r) := fun y hy ↦ by
    dsimp only; rw [intervalExtend_of_mem r hr g hy, Set.projIcc_of_mem hr.le hy, hfg ⟨y, hy⟩]
  exact ⟨fun x ↦ by rw [hfg x]; exact (hgh x).1,
    fun x ↦ by rw [hfh x]; exact (hgh x).2.congr heq (heq x.2)⟩

lemma hasContinuousSecondDeriv_of_hasDerivAt {r : ℝ} {hr : 0 < r}
    {F F' F'' : ℝ → ℝ} (hF : ∀ x : ℝ, HasDerivAt F (F' x) x)
    (hF' : ∀ x : ℝ, HasDerivAt F' (F'' x) x) (hF'' : Continuous F'') :
    let f : C(IntervalI r, ℝ) := ⟨fun x ↦ F x,
      (Differentiable.continuous fun x ↦ (hF x).differentiableAt).comp continuous_subtype_val⟩
    HasContinuousSecondDeriv r hr f ∧
      (∀ x : IntervalI r, intervalDeriv r hr f x = F' x) ∧
      (∀ x : IntervalI r, intervalDeriv2 r hr f x = F'' x) := by
  intro f
  let g : C(IntervalI r, ℝ) := ⟨fun x ↦ F' x,
    (Differentiable.continuous fun x ↦ (hF' x).differentiableAt).comp continuous_subtype_val⟩
  let h : C(IntervalI r, ℝ) := ⟨fun x ↦ F'' x, hF''.comp continuous_subtype_val⟩
  have hf_eq : EqOn F (intervalExtend r hr f) (Set.Icc (0 : ℝ) r) := fun y hy ↦ by
    rw [intervalExtend_of_mem r hr f hy]; rfl
  have hg_eq : EqOn F' (intervalExtend r hr g) (Set.Icc (0 : ℝ) r) := fun y hy ↦ by
    rw [intervalExtend_of_mem r hr g hy]; rfl
  have h1 : ∀ x : IntervalI r,
      HasDerivWithinAt (intervalExtend r hr f) (g x) (Set.Icc (0 : ℝ) r) (x : ℝ) := fun x ↦
    ((hF (x : ℝ)).hasDerivWithinAt).congr hf_eq.symm (hf_eq x.2).symm
  have h2 : ∀ x : IntervalI r,
      HasDerivWithinAt (intervalExtend r hr g) (h x) (Set.Icc (0 : ℝ) r) (x : ℝ) := fun x ↦
    ((hF' (x : ℝ)).hasDerivWithinAt).congr hg_eq.symm (hg_eq x.2).symm
  exact ⟨⟨g, h, fun x ↦ ⟨h1 x, h2 x⟩⟩,
    fun x ↦ intervalDeriv_eq_of_hasDerivWithinAt h1 x,
    fun x ↦ intervalDeriv2_eq_of_hasDerivWithinAt h1 h2 x⟩

theorem hasContinuousSecondDeriv_zero (r : ℝ) (hr : 0 < r) : HasContinuousSecondDeriv r hr 0 :=
  ⟨0, 0, fun x ↦ ⟨hasDerivWithinAt_const (x : ℝ) (Set.Icc (0 : ℝ) r) 0,
    hasDerivWithinAt_const (x : ℝ) (Set.Icc (0 : ℝ) r) 0⟩⟩

theorem intervalDeriv_zero (r : ℝ) (hr : 0 < r) (x : IntervalI r) :
    intervalDeriv r hr 0 x = 0 :=
  intervalDeriv_eq_of_hasDerivWithinAt (g := (0 : C(IntervalI r, ℝ)))
    (fun y ↦ hasDerivWithinAt_const (y : ℝ) (Set.Icc (0 : ℝ) r) 0) x

theorem intervalDeriv2_zero (r : ℝ) (hr : 0 < r) (x : IntervalI r) :
    intervalDeriv2 r hr 0 x = 0 :=
  intervalDeriv2_eq_of_hasDerivWithinAt (g := (0 : C(IntervalI r, ℝ)))
    (h := (0 : C(IntervalI r, ℝ)))
    (fun y ↦ hasDerivWithinAt_const (y : ℝ) (Set.Icc (0 : ℝ) r) 0)
    (fun y ↦ hasDerivWithinAt_const (y : ℝ) (Set.Icc (0 : ℝ) r) 0) x

theorem hasContinuousSecondDeriv_add {r : ℝ} {hr : 0 < r} {f g : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f) (hg : HasContinuousSecondDeriv r hr g) :
    HasContinuousSecondDeriv r hr (f + g) := by
  obtain ⟨f', f'', hf⟩ := hf; obtain ⟨g', g'', hg⟩ := hg
  exact ⟨f' + g', f'' + g'', fun x ↦ ⟨(hf x).1.add (hg x).1, (hf x).2.add (hg x).2⟩⟩

theorem hasContinuousSecondDeriv_smul {r : ℝ} {hr : 0 < r} (c : ℝ) {f : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f) : HasContinuousSecondDeriv r hr (c • f) := by
  obtain ⟨f', f'', hf⟩ := hf
  exact ⟨c • f', c • f'', fun x ↦ ⟨(hf x).1.const_smul c, (hf x).2.const_smul c⟩⟩

theorem hasContinuousSecondDeriv_sub {r : ℝ} {hr : 0 < r} {f g : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f) (hg : HasContinuousSecondDeriv r hr g) :
    HasContinuousSecondDeriv r hr (f - g) := by
  simpa only [sub_eq_add_neg, ← neg_one_smul ℝ g] using
    hasContinuousSecondDeriv_add hf (hasContinuousSecondDeriv_smul (-1) hg)

theorem continuous_intervalDeriv2 {r : ℝ} {hr : 0 < r} {f : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f) : Continuous (intervalDeriv2 r hr f) := by
  obtain ⟨_, f'', h⟩ := hf
  rw [show intervalDeriv2 r hr f = f'' from funext fun x ↦
    intervalDeriv2_eq_of_hasDerivWithinAt (fun y ↦ (h y).1) (fun y ↦ (h y).2) x]
  exact f''.continuous

theorem intervalDeriv_add {r : ℝ} {hr : 0 < r} {f g : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f) (hg : HasContinuousSecondDeriv r hr g)
    (x : IntervalI r) :
    intervalDeriv r hr (f + g) x = intervalDeriv r hr f x + intervalDeriv r hr g x := by
  obtain ⟨f', _, hf⟩ := hf; obtain ⟨g', _, hg⟩ := hg
  have h1 : ∀ y : IntervalI r,
      HasDerivWithinAt (intervalExtend r hr (f + g)) ((f' + g') y)
        (Set.Icc (0 : ℝ) r) (y : ℝ) := fun y ↦ (hf y).1.add (hg y).1
  rw [intervalDeriv_eq_of_hasDerivWithinAt h1 x,
    intervalDeriv_eq_of_hasDerivWithinAt (fun y ↦ (hf y).1) x,
    intervalDeriv_eq_of_hasDerivWithinAt (fun y ↦ (hg y).1) x]; rfl

theorem intervalDeriv2_add {r : ℝ} {hr : 0 < r} {f g : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f) (hg : HasContinuousSecondDeriv r hr g)
    (x : IntervalI r) :
    intervalDeriv2 r hr (f + g) x = intervalDeriv2 r hr f x + intervalDeriv2 r hr g x := by
  obtain ⟨f', f'', hf⟩ := hf; obtain ⟨g', g'', hg⟩ := hg
  have h1 : ∀ y : IntervalI r,
      HasDerivWithinAt (intervalExtend r hr (f + g)) ((f' + g') y)
        (Set.Icc (0 : ℝ) r) (y : ℝ) := fun y ↦ (hf y).1.add (hg y).1
  have h2 : ∀ y : IntervalI r,
      HasDerivWithinAt (intervalExtend r hr (f' + g')) ((f'' + g'') y)
        (Set.Icc (0 : ℝ) r) (y : ℝ) := fun y ↦ (hf y).2.add (hg y).2
  rw [intervalDeriv2_eq_of_hasDerivWithinAt h1 h2 x,
    intervalDeriv2_eq_of_hasDerivWithinAt (fun y ↦ (hf y).1) (fun y ↦ (hf y).2) x,
    intervalDeriv2_eq_of_hasDerivWithinAt (fun y ↦ (hg y).1) (fun y ↦ (hg y).2) x]; rfl

theorem intervalDeriv_smul {r : ℝ} {hr : 0 < r} (c : ℝ) {f : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f) (x : IntervalI r) :
    intervalDeriv r hr (c • f) x = c * intervalDeriv r hr f x := by
  obtain ⟨f', _, hf⟩ := hf
  have h1 : ∀ y : IntervalI r,
      HasDerivWithinAt (intervalExtend r hr (c • f)) ((c • f') y)
        (Set.Icc (0 : ℝ) r) (y : ℝ) := fun y ↦ (hf y).1.const_smul c
  rw [intervalDeriv_eq_of_hasDerivWithinAt h1 x,
    intervalDeriv_eq_of_hasDerivWithinAt (fun y ↦ (hf y).1) x]; rfl

theorem intervalDeriv2_smul {r : ℝ} {hr : 0 < r} (c : ℝ) {f : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f) (x : IntervalI r) :
    intervalDeriv2 r hr (c • f) x = c * intervalDeriv2 r hr f x := by
  obtain ⟨f', f'', hf⟩ := hf
  have h1 : ∀ y : IntervalI r,
      HasDerivWithinAt (intervalExtend r hr (c • f)) ((c • f') y)
        (Set.Icc (0 : ℝ) r) (y : ℝ) := fun y ↦ (hf y).1.const_smul c
  have h2 : ∀ y : IntervalI r,
      HasDerivWithinAt (intervalExtend r hr (c • f')) ((c • f'') y)
        (Set.Icc (0 : ℝ) r) (y : ℝ) := fun y ↦ (hf y).2.const_smul c
  rw [intervalDeriv2_eq_of_hasDerivWithinAt h1 h2 x,
    intervalDeriv2_eq_of_hasDerivWithinAt (fun y ↦ (hf y).1) (fun y ↦ (hf y).2) x]; rfl

theorem intervalDeriv_sub {r : ℝ} {hr : 0 < r} {f g : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f) (hg : HasContinuousSecondDeriv r hr g)
    (x : IntervalI r) :
    intervalDeriv r hr (f - g) x = intervalDeriv r hr f x - intervalDeriv r hr g x := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g,
    intervalDeriv_add hf (hasContinuousSecondDeriv_smul (-1) hg) x,
    intervalDeriv_smul (-1) hg x]; ring

theorem intervalDeriv2_sub {r : ℝ} {hr : 0 < r} {f g : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f) (hg : HasContinuousSecondDeriv r hr g)
    (x : IntervalI r) :
    intervalDeriv2 r hr (f - g) x = intervalDeriv2 r hr f x - intervalDeriv2 r hr g x := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g,
    intervalDeriv2_add hf (hasContinuousSecondDeriv_smul (-1) hg) x,
    intervalDeriv2_smul (-1) hg x]; ring

lemma mvt_Icc_of_hasDerivWithinAt {r : ℝ} {F G : ℝ → ℝ}
    (hF : ∀ x : IntervalI r, HasDerivWithinAt F (G (x : ℝ)) (Set.Icc (0 : ℝ) r) (x : ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ r) :
    ∃ ξ ∈ Set.Ioo a b, G ξ = (F b - F a) / (b - a) := by
  have hcont : ContinuousOn F (Set.Icc a b) := fun y hy ↦
    ((hF ⟨y, ha.trans hy.1, hy.2.trans hb⟩).continuousWithinAt).mono (Set.Icc_subset_Icc ha hb)
  have hdiff : ∀ y ∈ Set.Ioo a b, HasDerivAt F (G y) y := fun y hy ↦
    (hF ⟨y, ha.trans hy.1.le, hy.2.le.trans hb⟩).hasDerivAt
      (Icc_mem_nhds (ha.trans_lt hy.1) (hy.2.trans_le hb))
  exact exists_hasDerivAt_eq_slope F G hab hcont hdiff

lemma intervalDeriv_nonpos_of_isMax_zero {r : ℝ} {hr : 0 < r} {f : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f)
    (hmax : ∀ x : IntervalI r, f x ≤ f (intervalZero r hr)) :
    intervalDeriv r hr f (intervalZero r hr) ≤ 0 := by
  have hd := (hasDerivWithinAt_intervalDeriv hf).1 (intervalZero r hr)
  have ht0 : Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht : Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 1)) atTop (𝓝[Set.Icc 0 r \ {0}] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, Filter.Eventually.of_forall fun n ↦ by
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
      have hp : 0 < r / ((n : ℝ) + 1) := div_pos hr (by positivity)
      exact ⟨⟨hp.le, div_le_self hr.le hn⟩, hp.ne'⟩⟩
  refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hd).comp ht)
    (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def]; simp only [slope_def_field, intervalZero]
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hp : 0 < r / ((n : ℝ) + 1) := div_pos hr (by positivity)
  have hle : r / ((n : ℝ) + 1) ≤ r := div_le_self hr.le hn
  rw [intervalExtend_of_mem r hr f ⟨hp.le, hle⟩, intervalExtend_of_mem r hr f ⟨le_rfl, hr.le⟩]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hmax ⟨_, hp.le, hle⟩)) (sub_nonneg.mpr hp.le)

lemma intervalDeriv_nonneg_of_isMax_right {r : ℝ} {hr : 0 < r} {f : C(IntervalI r, ℝ)}
    (hf : HasContinuousSecondDeriv r hr f)
    (hmax : ∀ x : IntervalI r, f x ≤ f (intervalRight r hr)) :
    0 ≤ intervalDeriv r hr f (intervalRight r hr) := by
  have hd := (hasDerivWithinAt_intervalDeriv hf).1 (intervalRight r hr)
  rw [intervalRight_coe] at hd
  have ht0 : Tendsto (fun n : ℕ ↦ r - r / ((n : ℝ) + 2)) atTop (𝓝 r) := by
    have h0 : Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have ht : Tendsto (fun n : ℕ ↦ r - r / ((n : ℝ) + 2)) atTop (𝓝[Set.Icc 0 r \ {r}] r) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, Filter.Eventually.of_forall fun n ↦ by
      have hn : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hp : 0 < r / ((n : ℝ) + 2) := div_pos hr (by positivity)
      have hle : r / ((n : ℝ) + 2) ≤ r := div_le_self hr.le hn
      exact ⟨⟨sub_nonneg.mpr hle, sub_le_self r hp.le⟩, ne_of_lt (sub_lt_self r hp)⟩⟩
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hd).comp ht)
    (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def]; simp only [slope_def_field]
  have hn : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : 0 < r / ((n : ℝ) + 2) := div_pos hr (by positivity)
  have hle : r / ((n : ℝ) + 2) ≤ r := div_le_self hr.le hn
  rw [intervalExtend_of_mem r hr f ⟨sub_nonneg.mpr hle, sub_le_self r hp.le⟩,
    intervalExtend_of_mem r hr f ⟨hr.le, le_rfl⟩]
  exact div_nonneg_of_nonpos
    (sub_nonpos.mpr (hmax ⟨_, sub_nonneg.mpr hle, sub_le_self r hp.le⟩))
    (sub_nonpos.mpr (sub_le_self r hp.le))

lemma intervalDeriv2_nonpos_of_isMax_right_step {r : ℝ} {hr : 0 < r}
    {f : C(IntervalI r, ℝ)} (hf : HasContinuousSecondDeriv r hr f)
    {x₀ : IntervalI r} (hx₀ : (x₀ : ℝ) < r) (hmax : ∀ x : IntervalI r, f x ≤ f x₀)
    (hderiv : 0 ≤ intervalDeriv r hr f x₀) : intervalDeriv2 r hr f x₀ ≤ 0 := by
  by_contra hpos; push Not at hpos
  obtain ⟨δ, hδ, hδ_pos⟩ := Metric.continuousAt_iff.mp
    (continuous_intervalDeriv2 hf).continuousAt (intervalDeriv2 r hr f x₀ / 2) (by linarith)
  let b : IntervalI r := ⟨min r ((x₀ : ℝ) + δ / 2),
    le_min hr.le (by linarith [x₀.2.1]), min_le_left _ _⟩
  have hxb : (x₀ : ℝ) < (b : ℝ) := lt_min hx₀ (by linarith)
  have hd := hasDerivWithinAt_intervalDeriv hf
  have hpos_on : ∀ y : IntervalI r, (x₀ : ℝ) ≤ (y : ℝ) → (y : ℝ) ≤ (b : ℝ) →
      0 < intervalDeriv2 r hr f y := fun y hy1 hy2 ↦ by
    have hdist : dist y x₀ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy1)]
      exact (sub_le_sub_right (hy2.trans (min_le_right _ _)) _).trans_lt (by linarith)
    linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hδ_pos hdist)).1]
  have hderiv_pos : ∀ y : IntervalI r, (x₀ : ℝ) < (y : ℝ) → (y : ℝ) ≤ (b : ℝ) →
      0 < intervalDeriv r hr f y := fun y hy1 hy2 ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := mvt_Icc_of_hasDerivWithinAt
      (G := fun z ↦ intervalDeriv2 r hr f (Set.projIcc 0 r hr.le z))
      (fun z ↦ by simpa [Set.projIcc_val] using hd.2 z) x₀.2.1 hy1 y.2.2
    let ξI : IntervalI r := ⟨ξ, x₀.2.1.trans hξ.1.le, hξ.2.le.trans y.2.2⟩
    have hξ_pos : 0 < intervalDeriv2 r hr f ξI := hpos_on ξI hξ.1.le (hξ.2.le.trans hy2)
    rw [Set.projIcc_of_mem hr.le ξI.2, Set.projIcc_val, Set.projIcc_val] at hslope
    have hmul := (lt_div_iff₀ (sub_pos.mpr hy1)).mp (hslope ▸ hξ_pos)
    linarith
  obtain ⟨η, hη, hslope⟩ := mvt_Icc_of_hasDerivWithinAt
    (G := fun z ↦ intervalDeriv r hr f (Set.projIcc 0 r hr.le z))
    (fun z ↦ by simpa [Set.projIcc_val] using hd.1 z) x₀.2.1 hxb b.2.2
  let ηI : IntervalI r := ⟨η, x₀.2.1.trans hη.1.le, hη.2.le.trans b.2.2⟩
  rw [Set.projIcc_of_mem hr.le ηI.2, intervalExtend_coe, intervalExtend_coe] at hslope
  have hmul := (lt_div_iff₀ (sub_pos.mpr hxb)).mp (hslope ▸ hderiv_pos ηI hη.1 hη.2.le)
  exact absurd (hmax b) (not_le.mpr (by linarith))

lemma intervalDeriv2_nonpos_of_isMax_left_step {r : ℝ} {hr : 0 < r}
    {f : C(IntervalI r, ℝ)} (hf : HasContinuousSecondDeriv r hr f)
    {x₀ : IntervalI r} (hx₀ : 0 < (x₀ : ℝ)) (hmax : ∀ x : IntervalI r, f x ≤ f x₀)
    (hderiv : intervalDeriv r hr f x₀ ≤ 0) : intervalDeriv2 r hr f x₀ ≤ 0 := by
  by_contra hpos; push Not at hpos
  obtain ⟨δ, hδ, hδ_pos⟩ := Metric.continuousAt_iff.mp
    (continuous_intervalDeriv2 hf).continuousAt (intervalDeriv2 r hr f x₀ / 2) (by linarith)
  let a : IntervalI r := ⟨max 0 ((x₀ : ℝ) - δ / 2),
    le_max_left _ _, max_le hr.le (by linarith [x₀.2.2])⟩
  have hax : (a : ℝ) < (x₀ : ℝ) := max_lt hx₀ (by linarith)
  have hd := hasDerivWithinAt_intervalDeriv hf
  have hpos_on : ∀ y : IntervalI r, (a : ℝ) ≤ (y : ℝ) → (y : ℝ) ≤ (x₀ : ℝ) →
      0 < intervalDeriv2 r hr f y := fun y hy1 hy2 ↦ by
    have hdist : dist y x₀ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy2), neg_sub]
      exact (sub_le_sub_left ((le_max_right _ _).trans hy1) _).trans_lt (by linarith)
    linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hδ_pos hdist)).1]
  have hderiv_neg : ∀ y : IntervalI r, (a : ℝ) ≤ (y : ℝ) → (y : ℝ) < (x₀ : ℝ) →
      intervalDeriv r hr f y < 0 := fun y hy1 hy2 ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := mvt_Icc_of_hasDerivWithinAt
      (G := fun z ↦ intervalDeriv2 r hr f (Set.projIcc 0 r hr.le z))
      (fun z ↦ by simpa [Set.projIcc_val] using hd.2 z) y.2.1 hy2 x₀.2.2
    let ξI : IntervalI r := ⟨ξ, y.2.1.trans hξ.1.le, hξ.2.le.trans x₀.2.2⟩
    have hξ_pos : 0 < intervalDeriv2 r hr f ξI := hpos_on ξI (hy1.trans hξ.1.le) hξ.2.le
    rw [Set.projIcc_of_mem hr.le ξI.2, Set.projIcc_val, Set.projIcc_val] at hslope
    have hmul := (lt_div_iff₀ (sub_pos.mpr hy2)).mp (hslope ▸ hξ_pos)
    linarith
  obtain ⟨η, hη, hslope⟩ := mvt_Icc_of_hasDerivWithinAt
    (G := fun z ↦ intervalDeriv r hr f (Set.projIcc 0 r hr.le z))
    (fun z ↦ by simpa [Set.projIcc_val] using hd.1 z) a.2.1 hax x₀.2.2
  let ηI : IntervalI r := ⟨η, a.2.1.trans hη.1.le, hη.2.le.trans x₀.2.2⟩
  rw [Set.projIcc_of_mem hr.le ηI.2, intervalExtend_coe, intervalExtend_coe] at hslope
  have hmul := (div_lt_iff₀ (sub_pos.mpr hax)).mp (hslope ▸ hderiv_neg ηI hη.1.le hη.2)
  exact absurd (hmax a) (not_le.mpr (by linarith))

lemma intervalDeriv_eq_zero_and_deriv2_nonpos_of_isMax_interior {r : ℝ} {hr : 0 < r}
    {f : C(IntervalI r, ℝ)} (hf : HasContinuousSecondDeriv r hr f)
    {x₀ : IntervalI r} (hx0 : 0 < (x₀ : ℝ)) (hxr : (x₀ : ℝ) < r)
    (hmax : ∀ x : IntervalI r, f x ≤ f x₀) :
    intervalDeriv r hr f x₀ = 0 ∧ intervalDeriv2 r hr f x₀ ≤ 0 := by
  have hd_at : HasDerivAt (intervalExtend r hr f) (intervalDeriv r hr f x₀) (x₀ : ℝ) :=
    ((hasDerivWithinAt_intervalDeriv hf).1 x₀).hasDerivAt (Icc_mem_nhds hx0 hxr)
  have hlmax : IsLocalMax (intervalExtend r hr f) (x₀ : ℝ) :=
    Filter.Eventually.mono (Icc_mem_nhds hx0 hxr) fun y hy ↦ by
      rw [intervalExtend_of_mem r hr f hy, intervalExtend_coe]; exact hmax ⟨y, hy⟩
  have h0 : intervalDeriv r hr f x₀ = 0 := hlmax.hasDerivAt_eq_zero hd_at
  exact ⟨h0, intervalDeriv2_nonpos_of_isMax_right_step hf hxr hmax h0.ge⟩

lemma eq_affine_of_intervalDeriv2_eq_zero {r : ℝ} {hr : 0 < r}
    {f : C(IntervalI r, ℝ)} (hf : HasContinuousSecondDeriv r hr f)
    (hf'' : ∀ x : IntervalI r, intervalDeriv2 r hr f x = 0) (x : IntervalI r) :
    f x = f (intervalZero r hr) + intervalDeriv r hr f (intervalZero r hr) * (x : ℝ) := by
  have hd := hasDerivWithinAt_intervalDeriv hf
  have hderiv_const : ∀ y : IntervalI r,
      intervalDeriv r hr f y = intervalDeriv r hr f (intervalZero r hr) := fun y ↦ by
    rcases (y.2.1 : 0 ≤ (y : ℝ)).eq_or_lt with hy0 | hy0
    · rw [show y = intervalZero r hr from Subtype.ext hy0.symm]
    · obtain ⟨ξ, hξ, hslope⟩ := mvt_Icc_of_hasDerivWithinAt
        (G := fun z ↦ intervalDeriv2 r hr f (Set.projIcc 0 r hr.le z))
        (fun z ↦ by simpa [Set.projIcc_val] using hd.2 z) le_rfl hy0 y.2.2
      let ξI : IntervalI r := ⟨ξ, hξ.1.le, hξ.2.le.trans y.2.2⟩
      rw [Set.projIcc_of_mem hr.le ξI.2, hf'' ξI, Set.projIcc_val] at hslope
      have hsub := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hy0.ne')
      have h0 : (Set.projIcc 0 r hr.le 0) = intervalZero r hr := by
        rw [Set.projIcc_of_mem hr.le ⟨le_rfl, hr.le⟩]; rfl
      rw [h0] at hsub
      exact sub_eq_zero.mp hsub
  rcases (x.2.1 : 0 ≤ (x : ℝ)).eq_or_lt with hx0 | hx0
  · simp [show x = intervalZero r hr from Subtype.ext hx0.symm]
  · obtain ⟨η, hη, hslope⟩ := mvt_Icc_of_hasDerivWithinAt
      (G := fun z ↦ intervalDeriv r hr f (Set.projIcc 0 r hr.le z))
      (fun z ↦ by simpa [Set.projIcc_val] using hd.1 z) le_rfl hx0 x.2.2
    let ηI : IntervalI r := ⟨η, hη.1.le, hη.2.le.trans x.2.2⟩
    rw [Set.projIcc_of_mem hr.le ηI.2, hderiv_const ηI, intervalExtend_coe,
      intervalExtend_of_mem r hr f ⟨le_rfl, hr.le⟩] at hslope
    rw [show (⟨0, ⟨le_rfl, hr.le⟩⟩ : IntervalI r) = intervalZero r hr from rfl] at hslope
    have hmul : f x - f (intervalZero r hr) =
        intervalDeriv r hr f (intervalZero r hr) * ((x : ℝ) - 0) :=
      (div_eq_iff (by linarith : (x : ℝ) - 0 ≠ 0)).mp hslope.symm
    linarith

private lemma hasDerivAt_max_zero_cube (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ 3) (3 * (max 0 u) ^ 2) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have heq : (fun t : ℝ ↦ (max 0 t) ^ 3) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with t ht; simp [max_eq_left (le_of_lt ht)]
    rw [max_eq_left hu.le]; simpa using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq
  · simp only [max_self]; norm_num
    rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rw [slope_def_field, Real.norm_eq_abs, max_self, zero_pow (by norm_num), sub_zero, sub_zero,
      abs_div, abs_pow]
    have hmax : |max (0 : ℝ) t| ≤ |t| := by
      rw [abs_of_nonneg (le_max_left _ _)]; exact max_le (abs_nonneg _) (le_abs_self _)
    have hdiv :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hmax 3) (abs_nonneg t)
    simpa [show |t| ^ 3 / |t| = t ^ 2 by rw [← sq_abs]; field_simp [abs_ne_zero.mpr ht]]
      using hdiv
  · have heq : (fun t : ℝ ↦ (max 0 t) ^ 3) =ᶠ[𝓝 u] fun t ↦ t ^ 3 := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht; simp [max_eq_right (le_of_lt ht)]
    rw [max_eq_right hu.le]; simpa using (hasDerivAt_pow 3 u).congr_of_eventuallyEq heq

private lemma hasDerivAt_three_mul_max_zero_sq (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 3 * (max 0 t) ^ 2) (6 * max 0 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have heq : (fun t : ℝ ↦ 3 * (max 0 t) ^ 2) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with t ht; simp [max_eq_left (le_of_lt ht)]
    rw [max_eq_left hu.le]; simpa using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq
  · simp only [max_self]; norm_num
    rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦ (3 : ℝ) * |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦ (3 : ℝ) * |t|).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rw [slope_def_field, Real.norm_eq_abs, max_self, zero_pow (by norm_num), mul_zero,
      sub_zero, sub_zero, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
    have hmax : |max (0 : ℝ) t| ≤ |t| := by
      rw [abs_of_nonneg (le_max_left _ _)]; exact max_le (abs_nonneg _) (le_abs_self _)
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hmax 2)
      (by norm_num : (0 : ℝ) ≤ 3)
    have hdiv := div_le_div_of_nonneg_right hpow (abs_nonneg t)
    exact hdiv.trans_eq (by field_simp [abs_ne_zero.mpr ht])
  · have heq : (fun t : ℝ ↦ 3 * (max 0 t) ^ 2) =ᶠ[𝓝 u] fun t ↦ 3 * t ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht; simp [max_eq_right (le_of_lt ht)]
    rw [max_eq_right hu.le]
    exact (((hasDerivAt_pow 2 u).const_mul 3).congr_of_eventuallyEq heq).congr_deriv (by ring)

/-- Smooth cubic collar bump supported near the left endpoint `0` of `[0, r]`. -/
def collarLeft (r δ : ℝ) : C(IntervalI r, ℝ) :=
  ⟨fun x ↦ (max 0 (1 - (x : ℝ) / δ)) ^ 3, by fun_prop⟩

/-- Smooth cubic collar bump supported near the right endpoint `r` of `[0, r]`. -/
def collarRight (r δ : ℝ) : C(IntervalI r, ℝ) :=
  ⟨fun x ↦ (max 0 (1 - (r - (x : ℝ)) / δ)) ^ 3, by fun_prop⟩

lemma collar_spec {r : ℝ} (hr : 0 < r) {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ r / 2) :
    HasContinuousSecondDeriv r hr (collarLeft r δ) ∧ ‖collarLeft r δ‖ ≤ 1 ∧
      collarLeft r δ (intervalZero r hr) = 1 ∧
      intervalDeriv r hr (collarLeft r δ) (intervalZero r hr) = -(3 / δ) ∧
      intervalDeriv2 r hr (collarLeft r δ) (intervalZero r hr) = 6 / δ ^ 2 ∧
      collarLeft r δ (intervalRight r hr) = 0 ∧
      intervalDeriv r hr (collarLeft r δ) (intervalRight r hr) = 0 ∧
      intervalDeriv2 r hr (collarLeft r δ) (intervalRight r hr) = 0 ∧
    HasContinuousSecondDeriv r hr (collarRight r δ) ∧ ‖collarRight r δ‖ ≤ 1 ∧
      collarRight r δ (intervalZero r hr) = 0 ∧
      intervalDeriv r hr (collarRight r δ) (intervalZero r hr) = 0 ∧
      intervalDeriv2 r hr (collarRight r δ) (intervalZero r hr) = 0 ∧
      collarRight r δ (intervalRight r hr) = 1 ∧
      intervalDeriv r hr (collarRight r δ) (intervalRight r hr) = 3 / δ ∧
      intervalDeriv2 r hr (collarRight r δ) (intervalRight r hr) = 6 / δ ^ 2 := by
  let FL : ℝ → ℝ := fun x ↦ (max 0 (1 - x / δ)) ^ 3
  let FL' : ℝ → ℝ := fun x ↦ -(3 / δ) * (max 0 (1 - x / δ)) ^ 2
  let FL'' : ℝ → ℝ := fun x ↦ (6 / δ ^ 2) * max 0 (1 - x / δ)
  have haL : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 1 - y / δ) (-δ⁻¹) x := fun x ↦ by
    simpa using ((hasDerivAt_id x).div_const δ).const_sub (1 : ℝ)
  have hL :=
    hasContinuousSecondDeriv_of_hasDerivAt (hr := hr) (F := FL) (F' := FL') (F'' := FL'')
      (fun x ↦ ((hasDerivAt_max_zero_cube _).comp x (haL x)).congr_deriv (by ring))
      (fun x ↦ by
        have hc := ((hasDerivAt_three_mul_max_zero_sq _).comp x (haL x)).const_mul (-δ⁻¹)
        exact (hc.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by dsimp [FL']; ring)).congr_deriv (by ring))
      (by fun_prop)
  have hL_eq :
      (⟨fun x : IntervalI r ↦ FL (x : ℝ), _⟩ : C(IntervalI r, ℝ)) = collarLeft r δ := rfl
  let FR : ℝ → ℝ := fun x ↦ (max 0 (1 - (r - x) / δ)) ^ 3
  let FR' : ℝ → ℝ := fun x ↦ (3 / δ) * (max 0 (1 - (r - x) / δ)) ^ 2
  let FR'' : ℝ → ℝ := fun x ↦ (6 / δ ^ 2) * max 0 (1 - (r - x) / δ)
  have haR : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 1 - (r - y) / δ) δ⁻¹ x := fun x ↦
    ((((hasDerivAt_id x).const_sub r).div_const δ).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hR :=
    hasContinuousSecondDeriv_of_hasDerivAt (hr := hr) (F := FR) (F' := FR') (F'' := FR'')
      (fun x ↦ ((hasDerivAt_max_zero_cube _).comp x (haR x)).congr_deriv (by ring))
      (fun x ↦ by
        have hc := ((hasDerivAt_three_mul_max_zero_sq _).comp x (haR x)).const_mul δ⁻¹
        exact (hc.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by dsimp [FR']; ring)).congr_deriv (by ring))
      (by fun_prop)
  have hR_eq :
      (⟨fun x : IntervalI r ↦ FR (x : ℝ), _⟩ : C(IntervalI r, ℝ)) = collarRight r δ := rfl
  have hneg : 1 - r / δ ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hδ0]; linarith
  have hL_norm : ‖collarLeft r δ‖ ≤ 1 :=
    (ContinuousMap.norm_le_iff_abs_le zero_le_one).mpr fun x ↦ by
      change |(max 0 (1 - (x : ℝ) / δ)) ^ 3| ≤ 1
      rw [abs_of_nonneg (pow_nonneg (le_max_left _ _) 3)]
      exact pow_le_one₀ (le_max_left _ _)
        (max_le zero_le_one (sub_le_self _ (div_nonneg x.2.1 hδ0.le)))
  have hR_norm : ‖collarRight r δ‖ ≤ 1 :=
    (ContinuousMap.norm_le_iff_abs_le zero_le_one).mpr fun x ↦ by
      change |(max 0 (1 - (r - (x : ℝ)) / δ)) ^ 3| ≤ 1
      rw [abs_of_nonneg (pow_nonneg (le_max_left _ _) 3)]
      exact pow_le_one₀ (le_max_left _ _)
        (max_le zero_le_one (sub_le_self _ (div_nonneg (sub_nonneg.mpr x.2.2) hδ0.le)))
  exact ⟨hL_eq ▸ hL.1, hL_norm, by simp [collarLeft],
    by simpa [FL', hL_eq] using hL.2.1 (intervalZero r hr),
    by simpa [FL'', hL_eq] using hL.2.2 (intervalZero r hr),
    by simp [collarLeft, max_eq_left hneg],
    by simpa [FL', max_eq_left hneg, hL_eq] using hL.2.1 (intervalRight r hr),
    by simpa [FL'', max_eq_left hneg, hL_eq] using hL.2.2 (intervalRight r hr),
    hR_eq ▸ hR.1, hR_norm, by simp [collarRight, max_eq_left hneg],
    by simpa [FR', max_eq_left hneg, hR_eq] using hR.2.1 (intervalZero r hr),
    by simpa [FR'', max_eq_left hneg, hR_eq] using hR.2.2 (intervalZero r hr),
    by simp [collarRight],
    by simpa [FR', hR_eq] using hR.2.1 (intervalRight r hr),
    by simpa [FR'', hR_eq] using hR.2.2 (intervalRight r hr)⟩

end IntervalCalculus

end Papers.arxiv_2204_09354

end
