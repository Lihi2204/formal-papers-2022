module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Blaschke, Ondřej Nicolas Karpíšek,
   "Mechanization of scalar field theory in 1+1 dimensions", arXiv:2202.05675 (v1),
   https://arxiv.org/abs/2202.05675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2202_05675.MechField

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuum Exhaustiveness of Mech-Field Approximations

This module formalizes the `N → ∞` continuum limit (exhaustiveness) of piecewise-linear
mech-field approximations from Section II.B of Filip Blaschke and Ondřej Nicolas Karpíšek,
*Mechanization of scalar field theory in 1+1 dimensions* (`arXiv:2202.05675v1`):

* **Uniform-grid mechanization (`uniformGrid`, `uniformSample`, `mechInterpolant`)**: sampling a
  field `f : ℝ → ℝ` on an `N`-segment uniform partition `x_a = aL + (aR - aL) * a / N` of `[aL, aR]`
  with constant left/right vacuum tails `f aL` and `f aR`.
* **Sharp `O(1 / N^2)` uniform approximation error**: for any `C²` field `f` with constant tails
  outside `[aL, aR]` and second derivative bounded by `M₂` on `[aL, aR]`,
  `|mechInterpolant N aL aR f z - f z| ≤ M₂ * (aR - aL)^2 / (8 * N^2)` for all `N ≥ 1` and
  `z : ℝ`, yielding uniform convergence as `N → ∞`.
* **`O(1 / N)` derivative bound and `L²` gradient convergence**: away from the `N + 1` grid nodes,
  `|mechFieldDeriv ... z - deriv f z| ≤ M₂ * (aR - aL) / N` on `[aL, aR]` and vanishes outside,
  so `∫ z, (deriv (mechInterpolant N aL aR f) z - deriv f z)^2 ≤ M₂^2 * (aR - aL)^3 / N^2` and
  `eLpNorm (deriv (mechInterpolant N aL aR f) - deriv f) 2 volume → 0` as `N → ∞`.

## Main declarations

* `uniformGrid`, `uniformSample`, `mechInterpolant`
* `uniformGrid_strictMono`, `segWidth_uniformGrid`, `jointPhi_uniformSample`,
  `mechInterpolant_eq_left_of_le`, `mechInterpolant_eq_right_of_le`, `mechInterpolant_eq_on_segment`
* `abs_mechInterpolant_sub_le`, `tendsto_uniform_mechInterpolant`
* `abs_mechFieldDeriv_uniform_sub_le`, `tendsto_integral_deriv_mechInterpolant_sub_sq`,
  `tendsto_eLpNorm_deriv_mechInterpolant_sub`

## Source correspondence

* `master2.tex` (`arXiv:2202.05675v1`), Section II.B (continuum
  limit `N → ∞` of `φ_M(x)` to `φ(x)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_05675

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-! ### 1. Uniform-Mesh Mechanization Operator -/

section UniformMesh

/-- Uniform partition `x_i = aL + (aR - aL) * i / N` of `[aL, aR]` into `N` segments. -/
def uniformGrid (N : ℕ) (aL aR : ℝ) (i : Fin (N + 1)) : ℝ :=
  aL + (aR - aL) * (i.1 : ℝ) / (N : ℝ)

theorem uniformGrid_def (N : ℕ) (aL aR : ℝ) (i : Fin (N + 1)) :
    uniformGrid N aL aR i = aL + (aR - aL) * (i.1 : ℝ) / (N : ℝ) := rfl

theorem uniformGrid_apply (N : ℕ) (aL aR : ℝ) (i : Fin (N + 1)) :
    uniformGrid N aL aR i = aL + (aR - aL) * (i.1 : ℝ) / (N : ℝ) := rfl

@[simp]
theorem uniformGrid_zero (N : ℕ) (aL aR : ℝ) :
    uniformGrid N aL aR 0 = aL := by
  simp [uniformGrid]

@[simp]
theorem uniformGrid_last {N : ℕ} (hN : 1 ≤ N) (aL aR : ℝ) :
    uniformGrid N aL aR ⟨N, Nat.lt_succ_self N⟩ = aR := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [uniformGrid, hN0]

theorem uniformGrid_strictMono {N : ℕ} (hN : 1 ≤ N) {aL aR : ℝ} (ha : aL < aR) :
    StrictMono (uniformGrid N aL aR) := by
  intro i j hij
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : 0 < aR - aL := sub_pos.mpr ha
  have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
  simp only [uniformGrid_apply]
  gcongr

theorem segWidth_uniformGrid (N : ℕ) (aL aR : ℝ) (a : Fin N) :
    segWidth (uniformGrid N aL aR) a = (aR - aL) / (N : ℝ) := by
  rw [segWidth_apply, uniformGrid_apply, uniformGrid_apply, Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

/-- Interior joint field samples `φ_a = f(x_{a+1})` on the uniform partition. -/
def uniformSample (N : ℕ) (aL aR : ℝ) (f : ℝ → ℝ) (a : Fin (N - 1)) : ℝ :=
  f (uniformGrid N aL aR ⟨a.1 + 1, by omega⟩)

theorem uniformSample_def (N : ℕ) (aL aR : ℝ) (f : ℝ → ℝ) (a : Fin (N - 1)) :
    uniformSample N aL aR f a = f (uniformGrid N aL aR ⟨a.1 + 1, by omega⟩) := rfl

@[simp]
theorem uniformSample_apply (N : ℕ) (aL aR : ℝ) (f : ℝ → ℝ) (a : Fin (N - 1)) :
    uniformSample N aL aR f a = f (uniformGrid N aL aR ⟨a.1 + 1, by omega⟩) := rfl

@[simp]
theorem jointPhi_uniformSample {N : ℕ} (hN : 1 ≤ N) (aL aR : ℝ) (f : ℝ → ℝ)
    (i : Fin (N + 1)) :
    jointPhi N (f aL) (f aR) (uniformSample N aL aR f) i = f (uniformGrid N aL aR i) := by
  rw [jointPhi_def]
  split_ifs with h0 hlt
  · have hi0 : i = 0 := Fin.ext h0
    rw [hi0, uniformGrid_zero]
  · refine congrArg (fun k ↦ f (uniformGrid N aL aR k)) (Fin.ext ?_)
    simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
  · have hiN : i = ⟨N, Nat.lt_succ_self N⟩ := by
      ext
      exact Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (not_lt.mp hlt)
    rw [hiN, uniformGrid_last hN]

/-- Piecewise-linear mech-field interpolant of `f : ℝ → ℝ` on an `N`-segment uniform grid
over `[aL, aR]`. -/
def mechInterpolant (N : ℕ) (aL aR : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  mechField (f aL) (f aR) (uniformGrid N aL aR) (uniformSample N aL aR f) z

theorem mechInterpolant_def (N : ℕ) (aL aR : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    mechInterpolant N aL aR f z =
      mechField (f aL) (f aR) (uniformGrid N aL aR) (uniformSample N aL aR f) z := rfl

@[simp]
theorem mechInterpolant_apply (N : ℕ) (aL aR : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    mechInterpolant N aL aR f z =
      mechField (f aL) (f aR) (uniformGrid N aL aR) (uniformSample N aL aR f) z := rfl

theorem continuous_mechInterpolant (N : ℕ) (aL aR : ℝ) (f : ℝ → ℝ) :
    Continuous (mechInterpolant N aL aR f) :=
  continuous_mechField (f aL) (f aR) (uniformGrid N aL aR) (uniformSample N aL aR f)

theorem mechInterpolant_eq_left_of_le {N : ℕ} (hN : 1 ≤ N) {aL aR : ℝ} (ha : aL < aR)
    (f : ℝ → ℝ) {z : ℝ} (hz : z ≤ aL) :
    mechInterpolant N aL aR f z = f aL := by
  rw [mechInterpolant_def]
  exact mechField_eq_left_of_le_of_strictMono hN (f aL) (f aR) (uniformGrid N aL aR)
    (uniformSample N aL aR f) (uniformGrid_strictMono hN ha)
    (hz.trans_eq (uniformGrid_zero N aL aR).symm)

theorem mechInterpolant_eq_right_of_le {N : ℕ} (hN : 1 ≤ N) {aL aR : ℝ} (ha : aL < aR)
    (f : ℝ → ℝ) {z : ℝ} (hz : aR ≤ z) :
    mechInterpolant N aL aR f z = f aR := by
  rw [mechInterpolant_def]
  exact mechField_eq_right_of_le_of_strictMono hN (f aL) (f aR) (uniformGrid N aL aR)
    (uniformSample N aL aR f) (uniformGrid_strictMono hN ha)
    ((uniformGrid_last hN aL aR).symm ▸ hz)

theorem mechInterpolant_eq_on_segment {N : ℕ} (hN : 1 ≤ N) {aL aR : ℝ} (ha : aL < aR)
    (f : ℝ → ℝ) (a : Fin N) {z : ℝ}
    (hzL : uniformGrid N aL aR a.castSucc ≤ z) (hzR : z ≤ uniformGrid N aL aR a.succ) :
    mechInterpolant N aL aR f z =
      ((uniformGrid N aL aR a.succ - z) / ((aR - aL) / (N : ℝ))) *
          f (uniformGrid N aL aR a.castSucc) +
        ((z - uniformGrid N aL aR a.castSucc) / ((aR - aL) / (N : ℝ))) *
          f (uniformGrid N aL aR a.succ) := by
  rw [mechInterpolant_def, mechField_eq_on_segment_of_strictMono hN (f aL) (f aR)
    (uniformGrid N aL aR) (uniformSample N aL aR f) (uniformGrid_strictMono hN ha) a hzL hzR]
  rw [segSlope_apply, segJump_apply, jointPhi_uniformSample hN, jointPhi_uniformSample hN,
    segWidth_uniformGrid N]
  have hw : (aR - aL) / (N : ℝ) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr (by omega))
  have hdiff : uniformGrid N aL aR a.succ - uniformGrid N aL aR a.castSucc =
      (aR - aL) / (N : ℝ) := by
    simpa [segWidth_apply] using segWidth_uniformGrid N aL aR a
  rw [← hdiff]
  have hw' : uniformGrid N aL aR a.succ - uniformGrid N aL aR a.castSucc ≠ 0 :=
    hdiff ▸ hw
  field_simp [hw']
  ring

end UniformMesh

/-! ### 2. Error Estimates & Convergence as `N → ∞` -/

section ContinuumExhaustiveness

private lemma linear_interp_error_exact {f f' f'' : ℝ → ℝ} {u v z : ℝ}
    (huv : u < v) (hzu : u < z) (hzv : z < v)
    (hf' : ∀ y ∈ Icc u v, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Ioo u v, HasDerivAt f' (f'' y) y) :
    ∃ ξ ∈ Ioo u v,
      ((v - z) / (v - u)) * f u + ((z - u) / (v - u)) * f v - f z =
        (1 / 2 : ℝ) * f'' ξ * (z - u) * (v - z) := by
  have huv0 : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
  have hzu0 : z - u ≠ 0 := sub_ne_zero.mpr hzu.ne'
  have hzv0 : v - z ≠ 0 := sub_ne_zero.mpr hzv.ne'
  let L : ℝ → ℝ := fun y ↦ ((v - y) / (v - u)) * f u + ((y - u) / (v - u)) * f v
  let K : ℝ := (f z - L z) / ((z - u) * (v - z))
  let g : ℝ → ℝ := fun y ↦ f y - L y - K * (y - u) * (v - y)
  let g' : ℝ → ℝ := fun y ↦
    f' y - (f v - f u) / (v - u) - K * (u + v - 2 * y)
  let g'' : ℝ → ℝ := fun y ↦ f'' y + 2 * K
  have hL : ∀ y : ℝ, HasDerivAt L ((f v - f u) / (v - u)) y := fun y ↦ by
    have h1 := (((hasDerivAt_const y v).sub (hasDerivAt_id' y)).div_const (v - u)).mul_const (f u)
    have h2 := (((hasDerivAt_id' y).sub_const u).div_const (v - u)).mul_const (f v)
    refine (h1.add h2).congr_deriv ?_
    field_simp [huv0]
    ring
  have hQ : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ K * (t - u) * (v - t)) (K * (u + v - 2 * y)) y :=
    fun y ↦ by
      have h1 := ((hasDerivAt_id' y).sub_const u).const_mul K
      have h2 : HasDerivAt (fun t : ℝ ↦ v - t) (0 - 1) y :=
        (hasDerivAt_const y v).sub (hasDerivAt_id' y)
      exact (h1.mul h2).congr_deriv (by ring)
  have hg_deriv : ∀ y ∈ Icc u v, HasDerivAt g (g' y) y := fun y hy ↦
    ((hf' y hy).sub (hL y)).sub (hQ y)
  have hg_cont : ContinuousOn g (Icc u v) := fun y hy ↦
    (hg_deriv y hy).continuousAt.continuousWithinAt
  have hgu : g u = 0 := by
    simp only [g, L, sub_self, zero_div, zero_mul, mul_zero, add_zero]
    rw [div_self huv0, one_mul]
    ring
  have hgv : g v = 0 := by
    simp only [g, L, sub_self, zero_div, zero_mul, mul_zero, zero_add]
    rw [div_self huv0, one_mul]
    ring
  have hgz : g z = 0 := by
    dsimp [g, K]
    field_simp [hzu0, hzv0]
    ring
  obtain ⟨c₁, hc₁, hgc₁⟩ := exists_hasDerivAt_eq_zero hzu
    (hg_cont.mono (Icc_subset_Icc_right hzv.le)) (hgu.trans hgz.symm)
    (fun y hy ↦ hg_deriv y (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hzv.le) hy))
  obtain ⟨c₂, hc₂, hgc₂⟩ := exists_hasDerivAt_eq_zero hzv
    (hg_cont.mono (Icc_subset_Icc_left hzu.le)) (hgz.trans hgv.symm)
    (fun y hy ↦ hg_deriv y (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hzu.le) hy))
  have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hc_sub : Icc c₁ c₂ ⊆ Ioo u v := Icc_subset_Ioo hc₁.1 hc₂.2
  have hg'_deriv : ∀ y ∈ Ioo c₁ c₂, HasDerivAt g' (g'' y) y := fun y hy ↦ by
    have hy' : y ∈ Ioo u v := hc_sub (Ioo_subset_Icc_self hy)
    have hlin : HasDerivAt
        (fun t : ℝ ↦ (f v - f u) / (v - u) + K * (u + v - 2 * t)) (0 + K * (0 - 2 * 1)) y :=
      (hasDerivAt_const y _).add
        (((hasDerivAt_const y (u + v)).sub ((hasDerivAt_id' y).const_mul 2)).const_mul K)
    have hfold : (fun t : ℝ ↦ f' t - ((f v - f u) / (v - u) + K * (u + v - 2 * t))) = g' :=
      funext fun t ↦ by dsimp [g']; ring
    rw [← hfold]
    exact ((hf'' y hy').sub hlin).congr_deriv (by dsimp [g'']; ring)
  have hg'_cont : ContinuousOn g' (Icc c₁ c₂) := fun y hy ↦ by
    have hy' : y ∈ Ioo u v := hc_sub hy
    have hlin : ContinuousAt
        (fun t : ℝ ↦ (f v - f u) / (v - u) + K * (u + v - 2 * t)) y := by
      fun_prop
    have hfold : (fun t : ℝ ↦ f' t - ((f v - f u) / (v - u) + K * (u + v - 2 * t))) = g' :=
      funext fun t ↦ by dsimp [g']; ring
    rw [← hfold]
    exact ((hf'' y hy').continuousAt.sub hlin).continuousWithinAt
  obtain ⟨ξ, hξ, hg''ξ⟩ := exists_hasDerivAt_eq_zero hc₁₂ hg'_cont
    (hgc₁.trans hgc₂.symm) hg'_deriv
  refine ⟨ξ, hc_sub (Ioo_subset_Icc_self hξ), ?_⟩
  have hK : f'' ξ + 2 * K = 0 := hg''ξ
  have h1 : f z - L z = K * (z - u) * (v - z) := by
    dsimp [K]
    field_simp [hzu0, hzv0]
  have hLz : L z - f z = (1 / 2 : ℝ) * f'' ξ * (z - u) * (v - z) := by
    calc L z - f z
        = -(f z - L z) := by ring
      _ = -(K * (z - u) * (v - z)) := by rw [h1]
      _ = (1 / 2 : ℝ) * f'' ξ * (z - u) * (v - z) -
            (1 / 2 : ℝ) * (f'' ξ + 2 * K) * (z - u) * (v - z) := by ring
      _ = (1 / 2 : ℝ) * f'' ξ * (z - u) * (v - z) := by rw [hK]; ring
  simpa [L] using hLz

private lemma abs_linear_interp_sub_le {f f' f'' : ℝ → ℝ} {u v z M₂ : ℝ}
    (huv : u < v) (hzu : u ≤ z) (hzv : z ≤ v) (hM₂ : 0 ≤ M₂)
    (hf' : ∀ y ∈ Icc u v, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Ioo u v, HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Ioo u v, |f'' y| ≤ M₂) :
    |((v - z) / (v - u)) * f u + ((z - u) / (v - u)) * f v - f z| ≤
      M₂ * (v - u) ^ 2 / 8 := by
  have huv0 : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
  rcases eq_or_lt_of_le hzu with rfl | hzu'
  · simp only [sub_self, zero_div, zero_mul, add_zero]
    rw [div_self huv0, one_mul, sub_self, abs_zero]
    positivity
  · rcases eq_or_lt_of_le hzv with rfl | hzv'
    · simp only [sub_self, zero_div, zero_mul, zero_add]
      rw [div_self huv0, one_mul, sub_self, abs_zero]
      positivity
    · obtain ⟨ξ, hξ, hex⟩ := linear_interp_error_exact huv hzu' hzv' hf' hf''
      rw [hex, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (sub_pos.mpr hzu'), abs_of_pos (sub_pos.mpr hzv')]
      have hprod : (z - u) * (v - z) ≤ (v - u) ^ 2 / 4 := by
        nlinarith [sq_nonneg ((z - u) - (v - z))]
      calc (1 / 2 : ℝ) * |f'' ξ| * (z - u) * (v - z)
          = (1 / 2 : ℝ) * |f'' ξ| * ((z - u) * (v - z)) := by ring
        _ ≤ (1 / 2 : ℝ) * M₂ * ((v - u) ^ 2 / 4) := by
            gcongr
            exact hbound ξ hξ
        _ = M₂ * (v - u) ^ 2 / 8 := by ring

private lemma exists_seg_Icc {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {z : ℝ} (hzL : x 0 ≤ z) (hzR : z ≤ x ⟨N, Nat.lt_succ_self N⟩) :
    ∃ a : Fin N, x a.castSucc ≤ z ∧ z ≤ x a.succ := by
  by_cases hz : z ∈ Set.range x
  · obtain ⟨i, rfl⟩ := hz
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
    · let a0 : Fin N := ⟨0, hN⟩
      have h0 : (0 : Fin (N + 1)) = a0.castSucc := rfl
      refine ⟨a0, ?_, ?_⟩
      · rw [h0]
      · rw [h0]; exact (hx a0.castSucc_lt_succ).le
    · exact ⟨a, (hx a.castSucc_lt_succ).le, le_rfl⟩
  · have hzL' : x 0 < z := lt_of_le_of_ne hzL (fun h ↦ hz ⟨0, h⟩)
    have hzR' : z < x ⟨N, Nat.lt_succ_self N⟩ :=
      lt_of_le_of_ne hzR (fun h ↦ hz ⟨⟨N, Nat.lt_succ_self N⟩, h.symm⟩)
    by_contra hnone
    push Not at hnone
    have hind : ∀ k : ℕ, (hk : k ≤ N) → x ⟨k, Nat.lt_succ_of_le hk⟩ < z := by
      intro k hk
      induction k with
      | zero => exact hzL'
      | succ m ih =>
          have hm : m < N := hk
          have hlt : x (⟨m, hm⟩ : Fin N).castSucc < z := ih (Nat.le_of_lt hm)
          exact hnone ⟨m, hm⟩ hlt.le
    exact absurd (hind N le_rfl) (not_lt.mpr hzR'.le)

/-- **Sharp `O(1 / N^2)` uniform error bound for uniform-mesh mech-field interpolation**:
for any `C²` field `f : ℝ → ℝ` with constant tails outside `[aL, aR]` and second derivative
bounded by `M₂` on `[aL, aR]`, the `N`-segment uniform-grid interpolant satisfies
`|mechInterpolant N aL aR f z - f z| ≤ M₂ * (aR - aL)^2 / (8 * N^2)` for every `N ≥ 1`
and `z : ℝ`. -/
theorem abs_mechInterpolant_sub_le {N : ℕ} (hN : 1 ≤ N) {aL aR M₂ : ℝ} (ha : aL < aR)
    (hM₂ : 0 ≤ M₂) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hbound : ∀ z ∈ Icc aL aR, |iteratedDeriv 2 f z| ≤ M₂)
    (hL : ∀ z ≤ aL, f z = f aL) (hR : ∀ z ≥ aR, f z = f aR) (z : ℝ) :
    |mechInterpolant N aL aR f z - f z| ≤ M₂ * (aR - aL) ^ 2 / (8 * (N : ℝ) ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases le_or_gt z aL with hzL | hzL
  · rw [mechInterpolant_eq_left_of_le hN ha f hzL, hL z hzL, sub_self, abs_zero]
    positivity
  · rcases le_or_gt aR z with hzR | hzR
    · rw [mechInterpolant_eq_right_of_le hN ha f hzR, hR z hzR, sub_self, abs_zero]
      positivity
    · have hx := uniformGrid_strictMono hN ha
      obtain ⟨a, haL, haR⟩ := exists_seg_Icc hN hx
        ((uniformGrid_zero N aL aR).symm ▸ hzL.le)
        ((uniformGrid_last hN aL aR).symm ▸ hzR.le)
      rw [mechInterpolant_eq_on_segment hN ha f a haL haR]
      have hw : uniformGrid N aL aR a.succ - uniformGrid N aL aR a.castSucc =
          (aR - aL) / (N : ℝ) := by
        simpa [segWidth_apply] using segWidth_uniformGrid N aL aR a
      have hf1 : ∀ y : ℝ, HasDerivAt f (deriv f y) y := fun y ↦
        (hf.differentiable (by norm_num) y).hasDerivAt
      have hd1 : Differentiable ℝ (deriv f) := by
        simpa [iteratedDeriv_one] using hf.differentiable_iteratedDeriv' 1
      have hf2 : ∀ y : ℝ, HasDerivAt (deriv f) (iteratedDeriv 2 f y) y := fun y ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hd1 y).hasDerivAt
      have hseg_sub : Ioo (uniformGrid N aL aR a.castSucc) (uniformGrid N aL aR a.succ) ⊆
          Icc aL aR := fun y hy ↦ by
        have h0 : aL ≤ uniformGrid N aL aR a.castSucc :=
          (uniformGrid_zero N aL aR).symm.trans_le (hx.monotone (Fin.zero_le a.castSucc))
        have hN' : uniformGrid N aL aR a.succ ≤ aR :=
          (hx.monotone (Fin.le_last a.succ)).trans_eq (uniformGrid_last hN aL aR)
        exact ⟨h0.trans hy.1.le, hy.2.le.trans hN'⟩
      have hle := abs_linear_interp_sub_le (hx a.castSucc_lt_succ) haL haR hM₂
        (fun y _ ↦ hf1 y) (fun y _ ↦ hf2 y) (fun y hy ↦ hbound y (hseg_sub hy))
      rw [hw] at hle
      calc |((uniformGrid N aL aR a.succ - z) / ((aR - aL) / (N : ℝ))) *
              f (uniformGrid N aL aR a.castSucc) +
            ((z - uniformGrid N aL aR a.castSucc) / ((aR - aL) / (N : ℝ))) *
              f (uniformGrid N aL aR a.succ) - f z|
          ≤ M₂ * ((aR - aL) / (N : ℝ)) ^ 2 / 8 := hle
        _ = M₂ * (aR - aL) ^ 2 / (8 * (N : ℝ) ^ 2) := by ring

/-- **Uniform convergence (`L^∞` exhaustiveness) as `N → ∞`**:
`mechInterpolant N aL aR f` converges uniformly on `ℝ` to `f` as `N → ∞`. -/
theorem tendsto_uniform_mechInterpolant {aL aR M₂ : ℝ} (ha : aL < aR) (hM₂ : 0 ≤ M₂)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hbound : ∀ z ∈ Icc aL aR, |iteratedDeriv 2 f z| ≤ M₂)
    (hL : ∀ z ≤ aL, f z = f aL) (hR : ∀ z ≥ aR, f z = f aR) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ z : ℝ, |mechInterpolant N aL aR f z - f z| < ε := by
  intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦ M₂ * (aR - aL) ^ 2 / (8 * (N : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.inv_tendsto_atTop
    have hsq : Tendsto (fun N : ℕ ↦ (M₂ * (aR - aL) ^ 2 / 8) * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹))
        atTop (𝓝 ((M₂ * (aR - aL) ^ 2 / 8) * (0 * 0))) :=
      tendsto_const_nhds.mul (hinv.mul hinv)
    simp only [mul_zero] at hsq
    refine hsq.congr (fun N ↦ ?_)
    ring
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨max N₁ 1, fun N hN z ↦ ?_⟩
  have h1 : 1 ≤ N := le_trans (le_max_right N₁ 1) hN
  have h2 : N₁ ≤ N := le_trans (le_max_left N₁ 1) hN
  have hb := abs_mechInterpolant_sub_le h1 ha hM₂ hf hbound hL hR z
  have hdist := hN₁ N h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  exact hb.trans_lt hdist

/-- **`O(1 / N)` pointwise derivative error bound away from grid nodes**:
for `z ∉ Set.range (uniformGrid N aL aR)`, the piecewise slope `mechFieldDeriv` approximates
`deriv f z` within `M₂ * (aR - aL) / N` on `[aL, aR]`, and agrees with `deriv f z = 0` outside. -/
theorem abs_mechFieldDeriv_uniform_sub_le {N : ℕ} (hN : 1 ≤ N) {aL aR M₂ : ℝ} (ha : aL < aR)
    (hM₂ : 0 ≤ M₂) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hbound : ∀ z ∈ Icc aL aR, |iteratedDeriv 2 f z| ≤ M₂)
    (hL : ∀ z ≤ aL, f z = f aL) (hR : ∀ z ≥ aR, f z = f aR)
    {z : ℝ} (hz : z ∉ Set.range (uniformGrid N aL aR)) :
    |mechFieldDeriv (f aL) (f aR) (uniformGrid N aL aR) (uniformSample N aL aR f) z -
        deriv f z| ≤
      if z ∈ Ioo aL aR then M₂ * (aR - aL) / (N : ℝ) else 0 := by
  have hx := uniformGrid_strictMono hN ha
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases lt_or_ge z aL with hzL | hzL
  · have hnot : z ∉ Ioo aL aR := fun h ↦ absurd hzL (not_lt.mpr h.1.le)
    have hmd : mechFieldDeriv (f aL) (f aR) (uniformGrid N aL aR) (uniformSample N aL aR f) z = 0 :=
      mechFieldDeriv_eq_zero_of_lt hx.monotone ((uniformGrid_zero N aL aR).symm ▸ hzL)
    have hdf : deriv f z = 0 := by
      have hev : f =ᶠ[𝓝 z] fun _ ↦ f aL := by
        filter_upwards [Iio_mem_nhds hzL] with y hy
        exact hL y (le_of_lt hy)
      simpa using hev.deriv_eq
    split_ifs
    simp [hmd, hdf]
  · have hzL' : aL < z := lt_of_le_of_ne hzL (fun h ↦ hz ⟨0, (uniformGrid_zero N aL aR).trans h⟩)
    rcases lt_or_ge aR z with hzR | hzR
    · have hnot : z ∉ Ioo aL aR := fun h ↦ absurd hzR (not_lt.mpr h.2.le)
      have hmd : mechFieldDeriv (f aL) (f aR) (uniformGrid N aL aR) (uniformSample N aL aR f) z =
          0 :=
        mechFieldDeriv_eq_zero_of_gt hx.monotone ((uniformGrid_last hN aL aR).symm ▸ hzR)
      have hdf : deriv f z = 0 := by
        have hev : f =ᶠ[𝓝 z] fun _ ↦ f aR := by
          filter_upwards [Ioi_mem_nhds hzR] with y hy
          exact hR y (le_of_lt hy)
        simpa using hev.deriv_eq
      split_ifs
      simp [hmd, hdf]
    · have hzR' : z < aR := lt_of_le_of_ne hzR
        (fun h ↦ hz ⟨⟨N, Nat.lt_succ_self N⟩, (uniformGrid_last hN aL aR).trans h.symm⟩)
      have hin : z ∈ Ioo aL aR := ⟨hzL', hzR'⟩
      obtain ⟨a, haL, haR⟩ := exists_seg_Icc hN hx
        ((uniformGrid_zero N aL aR).symm ▸ hzL'.le)
        ((uniformGrid_last hN aL aR).symm ▸ hzR'.le)
      have haL' : uniformGrid N aL aR a.castSucc < z :=
        lt_of_le_of_ne haL (fun h ↦ hz ⟨a.castSucc, h⟩)
      have haR' : z < uniformGrid N aL aR a.succ :=
        lt_of_le_of_ne haR (fun h ↦ hz ⟨a.succ, h.symm⟩)
      rw [mechFieldDeriv_eq_on_Ioo hx.monotone a haL' haR', segSlope_apply, segJump_apply,
        jointPhi_uniformSample hN, jointPhi_uniformSample hN, segWidth_apply]
      have hf1 : ∀ y : ℝ, HasDerivAt f (deriv f y) y := fun y ↦
        (hf.differentiable (by norm_num) y).hasDerivAt
      obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) (hx a.castSucc_lt_succ)
        (fun y _ ↦ (hf1 y).continuousAt.continuousWithinAt) (fun y _ ↦ hf1 y)
      rw [← hslope]
      have hd1 : Differentiable ℝ (deriv f) := by
        simpa [iteratedDeriv_one] using hf.differentiable_iteratedDeriv' 1
      have hf2 : ∀ y : ℝ, HasDerivAt (deriv f) (iteratedDeriv 2 f y) y := fun y ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hd1 y).hasDerivAt
      have hseg_sub : Icc (uniformGrid N aL aR a.castSucc) (uniformGrid N aL aR a.succ) ⊆
          Icc aL aR := fun y hy ↦ by
        have h0 : aL ≤ uniformGrid N aL aR a.castSucc :=
          (uniformGrid_zero N aL aR).symm.trans_le (hx.monotone (Fin.zero_le a.castSucc))
        have hN' : uniformGrid N aL aR a.succ ≤ aR :=
          (hx.monotone (Fin.le_last a.succ)).trans_eq (uniformGrid_last hN aL aR)
        exact ⟨h0.trans hy.1, hy.2.trans hN'⟩
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := deriv f) (f' := iteratedDeriv 2 f)
        (fun y _ ↦ (hf2 y).hasDerivWithinAt)
        (fun y hy ↦ by simpa [Real.norm_eq_abs] using hbound y (hseg_sub hy))
        (convex_Icc _ _) (Ioo_subset_Icc_self hη) ⟨haL, haR⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have hdist : |η - z| ≤ (aR - aL) / (N : ℝ) := by
        rw [abs_sub_le_iff]
        have hw : uniformGrid N aL aR a.succ - uniformGrid N aL aR a.castSucc =
            (aR - aL) / (N : ℝ) := by
          simpa [segWidth_apply] using segWidth_uniformGrid N aL aR a
        constructor <;> linarith [hη.1, hη.2, haL, haR]
      split_ifs
      rw [abs_sub_comm (deriv f η) (deriv f z)]
      rw [abs_sub_comm z η] at hmvt
      calc |deriv f z - deriv f η|
          ≤ M₂ * |η - z| := hmvt
        _ ≤ M₂ * ((aR - aL) / (N : ℝ)) := mul_le_mul_of_nonneg_left hdist hM₂
        _ = M₂ * (aR - aL) / (N : ℝ) := by ring

private lemma ae_deriv_mechInterpolant_sub_bound {N : ℕ} (hN : 1 ≤ N) {aL aR M₂ : ℝ}
    (ha : aL < aR) (hM₂ : 0 ≤ M₂) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hbound : ∀ z ∈ Icc aL aR, |iteratedDeriv 2 f z| ≤ M₂)
    (hL : ∀ z ≤ aL, f z = f aL) (hR : ∀ z ≥ aR, f z = f aR) :
    ∀ᵐ z ∂volume,
      ‖deriv (mechInterpolant N aL aR f) z - deriv f z‖ ≤
        (Ioo aL aR).indicator (fun _ : ℝ ↦ M₂ * (aR - aL) / (N : ℝ)) z := by
  have hx := uniformGrid_strictMono hN ha
  have hcompat : ∀ a : Fin N,
      segWidth (uniformGrid N aL aR) a = 0 →
        segJump (f aL) (f aR) (uniformSample N aL aR f) a = 0 :=
    fun a hw ↦ absurd hw (segWidth_pos_of_strictMono hx a).ne'
  have hae_deriv := deriv_mechField_ae hN (f aL) (f aR) (uniformGrid N aL aR)
    (uniformSample N aL aR f) hx.monotone hcompat
  have hnull : volume (Set.range (uniformGrid N aL aR)) = 0 :=
    (Set.finite_range (uniformGrid N aL aR)).countable.measure_zero volume
  filter_upwards [hae_deriv, compl_mem_ae_iff.mpr hnull] with z hdz hz
  have hbd := abs_mechFieldDeriv_uniform_sub_le hN ha hM₂ hf hbound hL hR hz
  change ‖deriv (mechField (f aL) (f aR) (uniformGrid N aL aR) (uniformSample N aL aR f)) z -
      deriv f z‖ ≤ _
  rw [hdz, Real.norm_eq_abs]
  split_ifs at hbd with hin
  · rw [indicator_of_mem hin]; exact hbd
  · rw [indicator_of_notMem hin]; exact hbd

/-- **`L²`-gradient integral convergence as `N → ∞`**:
`∫ z, (deriv (mechInterpolant N aL aR f) z - deriv f z)^2 ≤ M₂^2 * (aR - aL)^3 / N^2` for all
`N ≥ 1`, and converges to `0` as `N → ∞`. -/
theorem tendsto_integral_deriv_mechInterpolant_sub_sq {aL aR M₂ : ℝ} (ha : aL < aR)
    (hM₂ : 0 ≤ M₂) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hbound : ∀ z ∈ Icc aL aR, |iteratedDeriv 2 f z| ≤ M₂)
    (hL : ∀ z ≤ aL, f z = f aL) (hR : ∀ z ≥ aR, f z = f aR) :
    Tendsto
      (fun N : ℕ ↦ ∫ z : ℝ, (deriv (mechInterpolant N aL aR f) z - deriv f z) ^ 2)
      atTop (𝓝 0) := by
  have hbd_ev : ∀ᶠ N : ℕ in atTop,
      (∫ z : ℝ, (deriv (mechInterpolant N aL aR f) z - deriv f z) ^ 2) ≤
        M₂ ^ 2 * (aR - aL) ^ 3 / (N : ℝ) ^ 2 := by
    rw [eventually_atTop]
    refine ⟨1, fun N hN ↦ ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let C : ℝ := M₂ * (aR - aL) / (N : ℝ)
    have hC : 0 ≤ C := by positivity
    have hae := ae_deriv_mechInterpolant_sub_bound hN ha hM₂ hf hbound hL hR
    have hsq_ae : ∀ᵐ z ∂volume,
        (deriv (mechInterpolant N aL aR f) z - deriv f z) ^ 2 ≤
          (Ioo aL aR).indicator (fun _ : ℝ ↦ C ^ 2) z := by
      filter_upwards [hae] with z hz
      rw [Real.norm_eq_abs] at hz
      by_cases hin : z ∈ Ioo aL aR
      · simp only [indicator_of_mem hin] at hz ⊢
        calc (deriv (mechInterpolant N aL aR f) z - deriv f z) ^ 2
            = |deriv (mechInterpolant N aL aR f) z - deriv f z| ^ 2 := (sq_abs _).symm
          _ ≤ C ^ 2 := sq_le_sq' ((neg_nonpos.mpr hC).trans (abs_nonneg _)) hz
      · simp only [indicator_of_notMem hin] at hz ⊢
        have hz0 : deriv (mechInterpolant N aL aR f) z - deriv f z = 0 :=
          abs_nonpos_iff.mp hz
        simp [hz0]
    have hint_dom : Integrable ((Ioo aL aR).indicator (fun _ : ℝ ↦ C ^ 2)) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    have haesm : AEStronglyMeasurable
        (fun z : ℝ ↦ (deriv (mechInterpolant N aL aR f) z - deriv f z) ^ 2) volume :=
      ((aestronglyMeasurable_deriv _ volume).sub (aestronglyMeasurable_deriv _ volume)).pow 2
    have hint_g : Integrable
        (fun z : ℝ ↦ (deriv (mechInterpolant N aL aR f) z - deriv f z) ^ 2) := by
      refine hint_dom.mono haesm ?_
      filter_upwards [hsq_ae] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg]
      · exact hz
      · by_cases hin : z ∈ Ioo aL aR <;> simp [hin, sq_nonneg]
    have hint_le : (∫ z : ℝ, (deriv (mechInterpolant N aL aR f) z - deriv f z) ^ 2) ≤
        ∫ z : ℝ, (Ioo aL aR).indicator (fun _ : ℝ ↦ C ^ 2) z :=
      integral_mono_ae hint_g hint_dom hsq_ae
    have hint_eq : (∫ z : ℝ, (Ioo aL aR).indicator (fun _ : ℝ ↦ C ^ 2) z) =
        M₂ ^ 2 * (aR - aL) ^ 3 / (N : ℝ) ^ 2 := by
      rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le ha.le]
      dsimp [C]
      ring
    exact hint_le.trans_eq hint_eq
  have hlim : Tendsto (fun N : ℕ ↦ M₂ ^ 2 * (aR - aL) ^ 3 / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.inv_tendsto_atTop
    have hsq : Tendsto (fun N : ℕ ↦ (M₂ ^ 2 * (aR - aL) ^ 3) * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹))
        atTop (𝓝 ((M₂ ^ 2 * (aR - aL) ^ 3) * (0 * 0))) :=
      tendsto_const_nhds.mul (hinv.mul hinv)
    simp only [mul_zero] at hsq
    refine hsq.congr (fun N ↦ ?_)
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbd_ev

/-- **`L²` `eLpNorm` gradient convergence as `N → ∞`**:
`eLpNorm (fun z ↦ deriv (mechInterpolant N aL aR f) z - deriv f z) 2 volume → 0` as `N → ∞`. -/
theorem tendsto_eLpNorm_deriv_mechInterpolant_sub {aL aR M₂ : ℝ} (ha : aL < aR)
    (hM₂ : 0 ≤ M₂) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hbound : ∀ z ∈ Icc aL aR, |iteratedDeriv 2 f z| ≤ M₂)
    (hL : ∀ z ≤ aL, f z = f aL) (hR : ∀ z ≥ aR, f z = f aR) :
    Tendsto
      (fun N : ℕ ↦ eLpNorm (fun z : ℝ ↦ deriv (mechInterpolant N aL aR f) z - deriv f z) 2 volume)
      atTop (𝓝 0) := by
  have hbd_ev : ∀ᶠ N : ℕ in atTop,
      eLpNorm (fun z : ℝ ↦ deriv (mechInterpolant N aL aR f) z - deriv f z) 2 volume ≤
        ENNReal.ofReal ((M₂ * (aR - aL) / (N : ℝ)) * Real.sqrt (aR - aL)) := by
    rw [eventually_atTop]
    refine ⟨1, fun N hN ↦ ?_⟩
    have haesm : AEStronglyMeasurable
        (fun z : ℝ ↦ deriv (mechInterpolant N aL aR f) z - deriv f z) volume :=
      (aestronglyMeasurable_deriv _ volume).sub (aestronglyMeasurable_deriv _ volume)
    have hae := ae_deriv_mechInterpolant_sub_bound hN ha hM₂ hf hbound hL hR
    have hmono :
        eLpNorm (fun z : ℝ ↦ deriv (mechInterpolant N aL aR f) z - deriv f z) 2 volume ≤
          eLpNorm ((Ioo aL aR).indicator (fun _ : ℝ ↦ M₂ * (aR - aL) / (N : ℝ))) 2 volume :=
      eLpNorm_mono_ae_real haesm hae
    have hconst :
        eLpNorm ((Ioo aL aR).indicator (fun _ : ℝ ↦ M₂ * (aR - aL) / (N : ℝ))) 2 volume =
          ENNReal.ofReal ((M₂ * (aR - aL) / (N : ℝ)) * Real.sqrt (aR - aL)) := by
      rw [eLpNorm_indicator_const
        (measurableSet_Ioo (a := aL) (b := aR)).nullMeasurableSet (by norm_num) (by norm_num)]
      rw [Real.volume_Ioo, Real.eNorm_of_nonneg (by positivity)]
      have htwo : (1 / ENNReal.toReal 2 : ℝ) = 1 / 2 := by norm_num
      rw [htwo, ENNReal.ofReal_rpow_of_pos (sub_pos.mpr ha), ← Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_mul (by positivity)]
    exact hmono.trans_eq hconst
  have hlim_real :
      Tendsto (fun N : ℕ ↦ (M₂ * (aR - aL) / (N : ℝ)) * Real.sqrt (aR - aL)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.inv_tendsto_atTop
    have hmul : Tendsto (fun N : ℕ ↦ (M₂ * (aR - aL) * Real.sqrt (aR - aL)) * (N : ℝ)⁻¹)
        atTop (𝓝 ((M₂ * (aR - aL) * Real.sqrt (aR - aL)) * 0)) :=
      tendsto_const_nhds.mul hinv
    simp only [mul_zero] at hmul
    refine hmul.congr (fun N ↦ ?_)
    ring
  have hlim_enn :
      Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((M₂ * (aR - aL) / (N : ℝ)) * Real.sqrt (aR - aL)))
        atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hlim_real
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_enn
    (Eventually.of_forall fun _ ↦ bot_le) hbd_ev

end ContinuumExhaustiveness

end
end Papers.arxiv_2202_05675
