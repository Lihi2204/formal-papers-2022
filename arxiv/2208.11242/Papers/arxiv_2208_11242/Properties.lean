module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Bor, Connor Jackman, Serge Tabachnikov,
   "Bicycling geodesics are Kirchhoff rods", arXiv:2208.11242, https://arxiv.org/abs/2208.11242,
   DOI: https://doi.org/10.1088/1361-6544/acd613. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11242.Defs
public import Papers.arxiv_2208_11242.KirchhoffMagnetic
public import Papers.arxiv_2208_11242.MainTheorem

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Geometric Properties of Bicycle Geodesic Front and Back Tracks (§3.1–3.4)

Formalization of Sections 3.1–3.4 of Gil Bor, Connor Jackman, and Serge Tabachnikov,
*"Bicycling geodesics are Kirchhoff rods"* (`arXiv:2208.11242`,
`DOI: 10.1088/1361-6544/acd613`), under standard Lean axioms:
* `bikeGeodesicODE_eq_kbounds` (`eq:kbounds`) and repaired `prop:range`
  (`bikeGeodesicODE_bounds_repaired`), with genuine-carrier counterexamples
  `not_verbatim_prop_range_i` and `not_verbatim_prop_range_ii`.
* `cor_range_a_ode`, `cor_range_a`, `cor_range_b`, `cor_range_e` (`cor:range`; parts (c)–(d)
  follow from `prop:exp` in `AppendixElliptic.lean`).
* `prop_planar_a`, `prop_planar_b` (`prop:planar`, `eq:inf`), `prop_closed` (`prop:closed`), and
  `prop_bt` / `prop_bt_min` (`prop:bt`, Remark L994).
* Rescaling Lemma L1020 (`kirchhoffRodODE_scale`, `not_bikeGeodesicODE_scale_of_b_ne_zero`),
  repaired `prop:inv` (`bikeGeodesicODE_inv_torsionShift`,
  `bikeGeodesicODE_inv_torsionShift_neg_b`), and counterexample `not_verbatim_prop_inv`.
-/

namespace Papers.arxiv_2208_11242

open Filter MeasureTheory Set InnerProductGeometry
open scoped ContDiff EuclideanSpace RealInnerProductSpace Topology

public section

private lemma eq_const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ t : ℝ, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t 0

private lemma dense_eq_const_on {f : ℝ → ℝ} {S : Set ℝ} {c : ℝ}
    (hf : Continuous f) (hd : Dense S) (heq : EqOn f (fun _ ↦ c) S) : ∀ t : ℝ, f t = c := by
  intro t
  by_contra hne
  have hev : ∀ᶠ y in 𝓝 t, f y ≠ c := hf.continuousAt.eventually_ne hne
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  obtain ⟨y, hyB, hyS⟩ := Metric.dense_iff.mp hd t r hr
  exact hball hyB (heq hyS)

/-! ### 1. Curvature/Torsion Ranges (`prop:range`, `cor:range`, Errata) -/

section Ranges

/-- **Equation `eq:kbounds` (`main.tex:818`)**: along any solution `(κ, τ)` of `bikeGeodesicODE`
with parameters `(a, b)`, `u := κ²` satisfies `(u')² = (u + b²)((1 + a)² - u)(u - (1 - a)²)`. -/
theorem bikeGeodesicODE_eq_kbounds {κ τ : ℝ → ℝ} {a b : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (h : bikeGeodesicODE κ τ a b s) :
    ∀ t ∈ s,
      deriv (fun u ↦ κ u ^ 2) t ^ 2 =
        (κ t ^ 2 + b ^ 2) * ((1 + a) ^ 2 - κ t ^ 2) * (κ t ^ 2 - (1 - a) ^ 2) := by
  obtain ⟨hκ, _, hode⟩ := bikeGeodesicODE_iff.mp h
  intro t ht
  obtain ⟨_, h2, h3⟩ := hode t ht
  have hdk : HasDerivAt (fun u ↦ κ u ^ 2) (2 * κ t * deriv κ t) t :=
    ((((hκ.contDiffAt (hs.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt.pow 2
      ).congr_deriv (by ring))
  rw [hdk.deriv]
  have hsq2 : 4 * κ t ^ 4 * (τ t - b) ^ 2 = (b * (a ^ 2 - 1) - b * κ t ^ 2) ^ 2 := by
    calc 4 * κ t ^ 4 * (τ t - b) ^ 2
        = (κ t ^ 2 * (2 * τ t - b) - b * κ t ^ 2) ^ 2 := by ring
      _ = (b * (a ^ 2 - 1) - b * κ t ^ 2) ^ 2 := by rw [h2]
  linear_combination 4 * κ t ^ 2 * h3 - hsq2

private lemma sign_const_of_ne_zero {f : ℝ → ℝ} (hf : Continuous f) (hne : ∀ t : ℝ, f t ≠ 0) :
    (∀ t : ℝ, 0 < f t) ∨ (∀ t : ℝ, f t < 0) := by
  rcases lt_trichotomy (f 0) 0 with h0 | h0 | h0
  · right; intro t
    by_contra hge; rw [not_lt] at hge
    obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hf.continuousOn
      (show (0 : ℝ) ∈ uIcc (f 0) (f t) by
        rw [Set.uIcc_of_le (h0.le.trans hge)]; exact ⟨h0.le, hge⟩)
    exact hne s hs
  · exact absurd h0 (hne 0)
  · left; intro t
    by_contra hle; rw [not_lt] at hle
    obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hf.continuousOn
      (show (0 : ℝ) ∈ uIcc (f t) (f 0) by
        rw [Set.uIcc_of_le (hle.trans h0.le)]; exact ⟨hle, h0.le⟩)
    exact hne s hs

/-- **Repaired Proposition `prop:range` (`main.tex:802-810`)**: along any global solution
`(κ, τ)` of `bikeGeodesicODE κ τ a b univ` with `0 ≤ a` and `0 ≤ b`:
- For all `t`, `(1 - a)² ≤ κ(t)² ≤ (1 + a)²`.
- `(i)` For `0 ≤ a < 1`, `-a b / (1 - a) ≤ τ(t) ≤ a b / (1 + a)`, and `κ` stays in `[1 - a, 1 + a]`
  or `[-(1 + a), -(1 - a)]`.
- `(ii)` For `a > 1`, `a b / (1 + a) ≤ τ(t) ≤ a b / (a - 1)`, and `κ` stays in `[a - 1, a + 1]`
  or `[-(a + 1), -(a - 1)]`.
- `(iii)` For `a = 1`, `-2 ≤ κ(t) ≤ 2`, and if `{t | κ t ≠ 0}` is dense then `τ(t) = b / 2`. -/
theorem bikeGeodesicODE_bounds_repaired {κ τ : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : bikeGeodesicODE κ τ a b univ) :
    (∀ t : ℝ, (1 - a) ^ 2 ≤ κ t ^ 2 ∧ κ t ^ 2 ≤ (1 + a) ^ 2) ∧
      ((a < 1 →
        (∀ t : ℝ, -a * b / (1 - a) ≤ τ t ∧ τ t ≤ a * b / (1 + a)) ∧
        ((∀ t : ℝ, 1 - a ≤ κ t ∧ κ t ≤ 1 + a) ∨
          (∀ t : ℝ, -(1 + a) ≤ κ t ∧ κ t ≤ -(1 - a)))) ∧
       (1 < a →
        (∀ t : ℝ, a * b / (1 + a) ≤ τ t ∧ τ t ≤ a * b / (a - 1)) ∧
        ((∀ t : ℝ, a - 1 ≤ κ t ∧ κ t ≤ a + 1) ∨
          (∀ t : ℝ, -(a + 1) ≤ κ t ∧ κ t ≤ -(a - 1)))) ∧
       (a = 1 →
        (∀ t : ℝ, -2 ≤ κ t ∧ κ t ≤ 2) ∧
        (Dense {t : ℝ | κ t ≠ 0} → ∀ t : ℝ, τ t = b / 2))) := by
  obtain ⟨hκ, hτ, hode⟩ := bikeGeodesicODE_iff.mp h
  have hkb := bikeGeodesicODE_eq_kbounds isOpen_univ h
  have hκ_sq_bd : ∀ t : ℝ, (1 - a) ^ 2 ≤ κ t ^ 2 ∧ κ t ^ 2 ≤ (1 + a) ^ 2 := fun t ↦ by
    have ht := hkb t (mem_univ t)
    have hsq_nn : 0 ≤ (κ t ^ 2 + b ^ 2) * ((1 + a) ^ 2 - κ t ^ 2) * (κ t ^ 2 - (1 - a) ^ 2) := by
      rw [← ht]; exact sq_nonneg _
    by_cases hκ0 : κ t ^ 2 + b ^ 2 = 0
    · have hk0 : κ t = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (κ t), sq_nonneg b])
      have hb0 : b = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (κ t), sq_nonneg b])
      obtain ⟨_, _, h3⟩ := hode t (mem_univ t)
      rw [hk0, hb0] at h3
      have h1a : a = 1 := by
        have hsq : (1 - a ^ 2) ^ 2 + 4 * deriv κ t ^ 2 = 0 := by linarith
        have hsq0 : 1 - a ^ 2 = 0 := by nlinarith [sq_nonneg (1 - a ^ 2), sq_nonneg (deriv κ t)]
        have ha2 : a ^ 2 = 1 := by linarith
        nlinarith [sq_eq_one_iff.mp ha2]
      rw [hk0, h1a]; norm_num
    · have hpos : 0 < κ t ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hκ0)
      have hprod : 0 ≤ ((1 + a) ^ 2 - κ t ^ 2) * (κ t ^ 2 - (1 - a) ^ 2) := by nlinarith
      have hord : (1 - a) ^ 2 ≤ (1 + a) ^ 2 := by nlinarith
      constructor <;> by_contra hbad <;> rw [not_le] at hbad
      · have : ((1 + a) ^ 2 - κ t ^ 2) * (κ t ^ 2 - (1 - a) ^ 2) < 0 :=
          mul_neg_of_pos_of_neg (by linarith) (by linarith)
        linarith
      · have : ((1 + a) ^ 2 - κ t ^ 2) * (κ t ^ 2 - (1 - a) ^ 2) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) (by linarith)
        linarith
  refine ⟨hκ_sq_bd, ⟨fun ha1 ↦ ?_, fun ha1 ↦ ?_, fun ha1 ↦ ?_⟩⟩
  · have hτ_bd : ∀ t : ℝ, -a * b / (1 - a) ≤ τ t ∧ τ t ≤ a * b / (1 + a) := fun t ↦ by
      obtain ⟨_, h2, _⟩ := hode t (mem_univ t)
      obtain ⟨hl, hu⟩ := hκ_sq_bd t
      have h1ma : 0 < 1 - a := sub_pos.mpr ha1
      have h1pa : 0 < 1 + a := by linarith
      have hk_pos : 0 < κ t ^ 2 := lt_of_lt_of_le (sq_pos_of_pos h1ma) hl
      have hle0 : κ t ^ 2 * (2 * τ t - b) ≤ 0 := by
        rw [h2]; exact mul_nonpos_of_nonneg_of_nonpos hb (by nlinarith)
      have h2tb : 2 * τ t - b ≤ 0 := by
        by_contra hgt; rw [not_le] at hgt
        linarith [mul_pos hk_pos hgt]
      constructor
      · rw [div_le_iff₀ h1ma]
        have hmul : (κ t ^ 2 - (1 - a) ^ 2) * (2 * τ t - b) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) h2tb
        have h' : -(2 * a * b) ≤ (1 - a) * (2 * τ t) := by
          have hκ_le : -(b * (1 - a) * (1 + a)) ≤ (1 - a) ^ 2 * (2 * τ t - b) := by
            nlinarith [h2, hmul]
          nlinarith
        linarith
      · rw [le_div_iff₀ h1pa]
        have hmul : ((1 + a) ^ 2 - κ t ^ 2) * (2 * τ t - b) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) h2tb
        have h' : (1 + a) * (2 * τ t) ≤ 2 * a * b := by
          have hκ_le : (1 + a) ^ 2 * (2 * τ t - b) ≤ -(b * (1 - a) * (1 + a)) := by
            nlinarith [h2, hmul]
          nlinarith
        linarith
    have hne : ∀ t : ℝ, κ t ≠ 0 := fun t h0 ↦ by
      have h1 := (hκ_sq_bd t).1; rw [h0, zero_pow two_ne_zero] at h1
      linarith [sq_pos_of_pos (sub_pos.mpr ha1)]
    refine ⟨hτ_bd, ?_⟩
    rcases sign_const_of_ne_zero (contDiffOn_univ.mp hκ |>.continuous) hne with hp | hn
    · left; intro t; obtain ⟨hl, hu⟩ := hκ_sq_bd t
      exact ⟨by nlinarith [hp t, sub_pos.mpr ha1], by nlinarith [hp t]⟩
    · right; intro t; obtain ⟨hl, hu⟩ := hκ_sq_bd t
      exact ⟨by nlinarith [hn t], by nlinarith [hn t, sub_pos.mpr ha1]⟩
  · have hτ_bd : ∀ t : ℝ, a * b / (1 + a) ≤ τ t ∧ τ t ≤ a * b / (a - 1) := fun t ↦ by
      obtain ⟨_, h2, _⟩ := hode t (mem_univ t)
      obtain ⟨hl, hu⟩ := hκ_sq_bd t
      have ham1 : 0 < a - 1 := sub_pos.mpr ha1
      have h1pa : 0 < 1 + a := by linarith
      have hk_pos : 0 < κ t ^ 2 := lt_of_lt_of_le (sq_pos_of_pos ham1) (by linarith)
      have hge0 : 0 ≤ κ t ^ 2 * (2 * τ t - b) := by rw [h2]; nlinarith
      have h2tb : 0 ≤ 2 * τ t - b := by
        by_contra hlt; rw [not_le] at hlt
        linarith [mul_neg_of_pos_of_neg hk_pos hlt]
      constructor
      · rw [div_le_iff₀ h1pa]
        have hmul : 0 ≤ ((1 + a) ^ 2 - κ t ^ 2) * (2 * τ t - b) :=
          mul_nonneg (sub_nonneg.mpr hu) h2tb
        have : b * (a - 1) * (1 + a) ≤ (1 + a) ^ 2 * (2 * τ t - b) := by linarith [h2]
        nlinarith
      · rw [le_div_iff₀ ham1]
        have hmul : 0 ≤ (κ t ^ 2 - (1 - a) ^ 2) * (2 * τ t - b) :=
          mul_nonneg (sub_nonneg.mpr hl) h2tb
        have : (a - 1) ^ 2 * (2 * τ t - b) ≤ b * (a - 1) * (1 + a) := by linarith [h2]
        nlinarith
    have hne : ∀ t : ℝ, κ t ≠ 0 := fun t h0 ↦ by
      have h1 := (hκ_sq_bd t).1; rw [h0, zero_pow two_ne_zero] at h1
      nlinarith [sub_pos.mpr ha1]
    refine ⟨hτ_bd, ?_⟩
    rcases sign_const_of_ne_zero (contDiffOn_univ.mp hκ |>.continuous) hne with hp | hn
    · left; intro t; obtain ⟨hl, hu⟩ := hκ_sq_bd t
      exact ⟨by nlinarith [hp t, sub_pos.mpr ha1], by nlinarith [hp t]⟩
    · right; intro t; obtain ⟨hl, hu⟩ := hκ_sq_bd t
      exact ⟨by nlinarith [hn t], by nlinarith [hn t, sub_pos.mpr ha1]⟩
  · subst ha1
    refine ⟨fun t ↦ ?_, fun hdense t ↦ ?_⟩
    · have h2 := (hκ_sq_bd t).2
      have hsq : κ t ^ 2 ≤ 2 ^ 2 := by linarith
      exact abs_le_of_sq_le_sq' hsq (by norm_num)
    · have hτ_c : Continuous τ := contDiffOn_univ.mp hτ |>.continuous
      have heq : EqOn τ (fun _ ↦ b / 2) {s : ℝ | κ s ≠ 0} := fun s hs ↦ by
        obtain ⟨_, h2, _⟩ := hode s (mem_univ s)
        have h2' : κ s ^ 2 * (2 * τ s - b) = 0 := by linarith
        have h0 := (mul_eq_zero.mp h2').resolve_left (pow_ne_zero 2 hs)
        linarith
      exact dense_eq_const_on hτ_c hdense heq t

/-- **Erratum witness for `main.tex:806` (`prop:range (i)`)**: genuine unit-speed normal
bicycle geodesic at `(a = 1/2, b = 1)` having `τ(0) = -1 < -1/3 = -a b / (1 + a)`,
disproving the printed lower bound `-a b / (1 + a)` in `main.tex:806`. -/
theorem not_verbatim_prop_range_i :
    ∃ x : ℝ → EuclideanR3, ∃ v : ℝ → BikeSphere 3, ∃ p r N B : ℝ → EuclideanR3,
      ∃ κ τ : ℝ → ℝ,
      IsNormalBikeHam x (fun t ↦ (v t : EuclideanR3)) p r ∧
      IsUnitSpeedBicyclePath x v ∧ IsBicycleGeodesic x v ∧ IsNonLinearCurve x ∧
      IsSignedFrenetFrame x (deriv x) N B κ τ ∧
      bikeGeodesicODE κ τ (1 / 2) 1 univ ∧
      τ 0 < -((1 / 2 : ℝ) * 1) / (1 + 1 / 2) := by
  obtain ⟨x, v, p, r, N, B, κ, τ, hham, hunit, hgeo, hnl, _, _, _, _, hf, hode, _, _, hκ0⟩ :=
    exists_nonLinear_bikeGeodesic_with_params (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
  have hκ0' : κ 0 ^ 2 = 1 / 4 := by norm_num at hκ0; exact hκ0
  have h2 := ((bikeGeodesicODE_iff.mp hode).2.2 0 (mem_univ 0)).2.1
  rw [hκ0'] at h2
  exact ⟨x, v, p, r, N, B, κ, τ, hham, hunit, hgeo, hnl, hf, hode, by linarith⟩

/-- **Erratum witness for `main.tex:807` (`prop:range (ii)`)**: genuine unit-speed normal
bicycle geodesic at `(a = 2, b = 1)` having `τ(0) = 2 > -2/3 = -a b / (1 + a)`, disproving
the printed interval `[a b / (1 - a), -a b / (1 + a)]` in `main.tex:807`. -/
theorem not_verbatim_prop_range_ii :
    ∃ x : ℝ → EuclideanR3, ∃ v : ℝ → BikeSphere 3, ∃ p r N B : ℝ → EuclideanR3,
      ∃ κ τ : ℝ → ℝ,
      IsNormalBikeHam x (fun t ↦ (v t : EuclideanR3)) p r ∧
      IsUnitSpeedBicyclePath x v ∧ IsBicycleGeodesic x v ∧ IsNonLinearCurve x ∧
      IsSignedFrenetFrame x (deriv x) N B κ τ ∧
      bikeGeodesicODE κ τ 2 1 univ ∧
      -((2 : ℝ) * 1) / (1 + 2) < τ 0 := by
  obtain ⟨x, v, p, r, N, B, κ, τ, hham, hunit, hgeo, hnl, _, _, _, _, hf, hode, _, _, hκ0⟩ :=
    exists_nonLinear_bikeGeodesic_with_params (a := 2) (b := 1) (by norm_num) (by norm_num)
  have hκ0' : κ 0 ^ 2 = 1 := by rw [hκ0]; norm_num
  have h2 := ((bikeGeodesicODE_iff.mp hode).2.2 0 (mem_univ 0)).2.1
  rw [hκ0'] at h2
  exact ⟨x, v, p, r, N, B, κ, τ, hham, hunit, hgeo, hnl, hf, hode, by linarith⟩

/-- **Corollary `cor:range (a)` (ODE form, `main.tex:858`)**: any non-vanishing constant-`κ`
solution of `bikeGeodesicODE κ τ a b univ` with `0 ≤ a` has `a = 0`, `κ² = 1`, and `τ ≡ 0`. -/
theorem cor_range_a_ode {κ τ : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hode : bikeGeodesicODE κ τ a b univ) (hconst : ∀ t : ℝ, κ t = κ 0) (hk_ne : κ 0 ≠ 0) :
    a = 0 ∧ κ 0 ^ 2 = 1 ∧ ∀ t : ℝ, τ t = 0 := by
  have hkb := bikeGeodesicODE_eq_kbounds isOpen_univ hode 0 (mem_univ 0)
  have hκ_eq : κ = fun _ ↦ κ 0 := funext hconst
  have hd0 : deriv (fun u ↦ κ u ^ 2) 0 = 0 := by
    rw [show (fun u ↦ κ u ^ 2) = fun _ ↦ κ 0 ^ 2 from funext fun u ↦ by rw [hconst u],
      deriv_const]
  rw [hd0, zero_pow two_ne_zero] at hkb
  have hpos : 0 < κ 0 ^ 2 + b ^ 2 := by positivity
  have hprod : ((1 + a) ^ 2 - κ 0 ^ 2) * (κ 0 ^ 2 - (1 - a) ^ 2) = 0 := by nlinarith
  obtain ⟨h1, h2, _⟩ := (bikeGeodesicODE_iff.mp hode).2.2 0 (mem_univ 0)
  have hddk : deriv (deriv κ) 0 = 0 := by
    rw [show deriv κ = fun _ ↦ (0 : ℝ) from funext fun s ↦ by rw [hκ_eq, deriv_const], deriv_const]
  have h1' : τ 0 * (τ 0 - b) + (1 + a ^ 2 - κ 0 ^ 2) / 2 = 0 := by
    rw [hddk] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hk_ne
  have ha0 : a = 0 := by
    rcases mul_eq_zero.mp hprod with hmax | hmin
    · have hk2 : κ 0 ^ 2 = (1 + a) ^ 2 := by linarith
      rw [hk2] at h2 h1'
      have h2' : (1 + a) * ((1 + a) * (2 * τ 0 - b) - b * (a - 1)) = 0 := by linarith
      have h1pa : 1 + a ≠ 0 := by linarith
      have hlin : (1 + a) * (2 * τ 0 - b) = b * (a - 1) := by
        linarith [(mul_eq_zero.mp h2').resolve_left h1pa]
      have hsq : ((1 + a) * (2 * τ 0 - b)) ^ 2 = (b * (a - 1)) ^ 2 := by rw [hlin]
      have hzero : 4 * a * (b ^ 2 + (1 + a) ^ 2) = 0 := by
        linear_combination -(4 * (1 + a) ^ 2) * h1' + hsq
      have ha4 : 4 * a = 0 := (mul_eq_zero.mp hzero).resolve_right (by positivity)
      linarith
    · have hk2 : κ 0 ^ 2 = (1 - a) ^ 2 := by linarith
      have h1ma : 1 - a ≠ 0 := fun h0 ↦ hk_ne (by
        have : κ 0 ^ 2 = 0 := by rw [hk2, h0, zero_pow two_ne_zero]
        exact sq_eq_zero_iff.mp this)
      rw [hk2] at h2 h1'
      have h2' : (1 - a) * ((1 - a) * (2 * τ 0 - b) + b * (1 + a)) = 0 := by linarith
      have hlin : (1 - a) * (2 * τ 0 - b) = -(b * (1 + a)) := by
        linarith [(mul_eq_zero.mp h2').resolve_left h1ma]
      have hsq : ((1 - a) * (2 * τ 0 - b)) ^ 2 = (-(b * (1 + a))) ^ 2 := by rw [hlin]
      have hzero : 4 * a * (b ^ 2 + (1 - a) ^ 2) = 0 := by
        linear_combination 4 * (1 - a) ^ 2 * h1' - hsq
      have ha4 : 4 * a = 0 := (mul_eq_zero.mp hzero).resolve_right (by positivity)
      linarith
  have hk2_1 : κ 0 ^ 2 = 1 := by
    have : ((1 + a) ^ 2 - κ 0 ^ 2) * (κ 0 ^ 2 - (1 - a) ^ 2) = 0 := hprod
    rw [ha0] at this
    have hsq0 : (κ 0 ^ 2 - 1) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hsq0]
  refine ⟨ha0, hk2_1, fun t ↦ ?_⟩
  have h2t := ((bikeGeodesicODE_iff.mp hode).2.2 t (mem_univ t)).2.1
  have hkt2 : κ t ^ 2 = 1 := by rw [hconst t, hk2_1]
  rw [ha0, hkt2] at h2t
  linarith

private lemma kappa_zero_ne_zero_of_const_nonLinear {x : ℝ → EuclideanR3}
    {N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} (hx : ContDiff ℝ 1 x) (hnl : IsNonLinearCurve x)
    (hf : IsSignedFrenetFrame x (deriv x) N B κ τ) (hconst : ∀ t : ℝ, κ t = κ 0) : κ 0 ≠ 0 := by
  intro h0
  rw [isNonLinearCurve_iff] at hnl
  apply hnl
  refine ⟨x 0, deriv x 0, fun t ↦ ⟨t, ?_⟩⟩
  have hdx_const : ∀ s : ℝ, deriv x s = deriv x 0 := fun s ↦ eq_const_of_hasDerivAt_zero (fun u ↦ by
    have hfu := isSignedFrenetFrame_iff.mp hf u
    simpa [hconst u, h0, zero_smul] using hfu.2.2.1) s
  have hsub := eq_const_of_hasDerivAt_zero (fun u ↦ by
    have hx_u : HasDerivAt (fun s ↦ x s - (x 0 + s • deriv x 0)) 0 u := by
      have hx0 := (hx.differentiable one_ne_zero u).hasDerivAt
      rw [hdx_const u] at hx0
      have hl := (hasDerivAt_const u (x 0)).fun_add ((hasDerivAt_id u).smul_const (deriv x 0))
      exact (hx0.fun_sub hl).congr_deriv (by simp)
    exact hx_u) t
  simp only [zero_smul, add_zero, sub_self] at hsub
  exact sub_eq_zero.mp hsub

/-- **Corollary `cor:range (a)` (`main.tex:858`)**: non-linear geodesic front tracks with constant
curvature satisfy `a = 0`, `κ² = 1`, `τ ≡ 0`, and are unit circles (`IsUnitCircleTrack`). -/
theorem cor_range_a {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hnl : IsNonLinearCurve x) (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    (hode : bikeGeodesicODE κ τ a b univ)
    (ha_eq : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2)
    (hconst : ∀ t : ℝ, κ t = κ 0) :
    a = 0 ∧ κ 0 ^ 2 = 1 ∧ (∀ t : ℝ, τ t = 0) ∧ IsUnitCircleTrack x (x 0 - v 0) := by
  have hk_ne := kappa_zero_ne_zero_of_const_nonLinear (isNormalBikeHam_contDiff h).1 hnl hf hconst
  obtain ⟨ha0, hk1, hτ0⟩ := cor_range_a_ode ha hode hconst hk_ne
  have h1 := abs_b_eq_norm_p_iff_isUnitCircleTrack h hspd
  have hnorm_eq : |tripleProduct3 (p 0) (v 0) (deriv x 0)| = ‖p 0‖ := by
    have hsq : tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2 = ‖p 0‖ ^ 2 := by
      have := ha_eq; rw [ha0, zero_pow two_ne_zero] at this; linarith
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (tripleProduct3 (p 0) (v 0) (deriv x 0)), norm_nonneg (p 0)]
  exact ⟨ha0, hk1, hτ0, (h1.mp hnorm_eq).1⟩

/-- **Corollary `cor:range (b)` (`main.tex:860`)**: non-linear geodesic front tracks with
constant nonzero torsion `τ ≡ τ₀ ≠ 0` satisfy `a = 1` and `b = 2 * τ₀`. -/
theorem cor_range_b {x : ℝ → EuclideanR3} {N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ}
    {a b τ₀ : ℝ} (ha : 0 ≤ a) (hx : ContDiff ℝ 1 x) (hnl : IsNonLinearCurve x)
    (hf : IsSignedFrenetFrame x (deriv x) N B κ τ) (hode : bikeGeodesicODE κ τ a b univ)
    (hτ : ∀ t : ℝ, τ t = τ₀) (hτ₀ : τ₀ ≠ 0) :
    a = 1 ∧ b = 2 * τ₀ := by
  have hnc : ∃ t : ℝ, κ t ^ 2 ≠ κ 0 ^ 2 := by
    by_contra hcon; push Not at hcon
    have hκ_c : Continuous κ := contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hode).1 |>.continuous
    have hconst : ∀ t : ℝ, κ t = κ 0 := by
      by_cases hk0 : κ 0 = 0
      · intro t
        exact (sq_eq_zero_iff.mp (by rw [hcon t, hk0, zero_pow two_ne_zero])).trans hk0.symm
      · have hne : ∀ t : ℝ, κ t ≠ 0 := fun t ht ↦ hk0 (by
          have h1 := hcon t; rw [ht, zero_pow two_ne_zero] at h1; exact sq_eq_zero_iff.mp h1.symm)
        rcases sign_const_of_ne_zero hκ_c hne with hp | hn <;> intro t
        · nlinarith [hcon t, hp t, hp 0]
        · nlinarith [hcon t, hn t, hn 0]
    have hk_ne := kappa_zero_ne_zero_of_const_nonLinear hx hnl hf hconst
    obtain ⟨_, _, h0⟩ := cor_range_a_ode ha hode hconst hk_ne
    exact hτ₀ ((hτ 0).symm.trans (h0 0))
  obtain ⟨t₁, ht₁⟩ := hnc
  have h2_0 := ((bikeGeodesicODE_iff.mp hode).2.2 0 (mem_univ 0)).2.1
  have h2_1 := ((bikeGeodesicODE_iff.mp hode).2.2 t₁ (mem_univ t₁)).2.1
  rw [hτ 0] at h2_0; rw [hτ t₁] at h2_1
  have hdiff : (κ t₁ ^ 2 - κ 0 ^ 2) * (2 * τ₀ - b) = 0 := by linarith
  have hb_eq : b = 2 * τ₀ := by
    linarith [(mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr ht₁)]
  rw [hb_eq] at h2_0
  have ha2 : (2 * τ₀) * (a ^ 2 - 1) = 0 := by linarith
  have ha1 : a ^ 2 = 1 := by
    linarith [(mul_eq_zero.mp ha2).resolve_left (mul_ne_zero two_ne_zero hτ₀)]
  exact ⟨by nlinarith [sq_eq_one_iff.mp ha1], hb_eq⟩

/-- **Corollary `cor:range (e)` (`main.tex:866`)**: elastic geodesic front tracks (`b = 0`) with
`a ≠ 1` (or dense nonvanishing `κ`) have `τ ≡ 0` and are planar curves (`IsPlanarCurve x`). -/
theorem cor_range_e {x : ℝ → EuclideanR3} {N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    (hode : bikeGeodesicODE κ τ a 0 univ) (hdense : a ≠ 1 ∨ Dense {t : ℝ | κ t ≠ 0}) :
    (∀ t : ℝ, τ t = 0) ∧ IsPlanarCurve x := by
  have hτ0 : ∀ t : ℝ, τ t = 0 := by
    have hbd := bikeGeodesicODE_bounds_repaired ha le_rfl hode
    rcases lt_trichotomy a 1 with ha1 | ha1 | ha1
    · intro t; have h := (hbd.2.1 ha1).1 t; norm_num at h; linarith
    · have hd : Dense {t : ℝ | κ t ≠ 0} := hdense.resolve_left (by simp [ha1])
      intro t; simpa using (hbd.2.2.2 ha1).2 hd t
    · intro t; have h := (hbd.2.2.1 ha1).1 t; norm_num at h; linarith
  have hBc : ∀ t : ℝ, B t = B 0 := fun t ↦ eq_const_of_hasDerivAt_zero (fun s ↦ by
    have hfs := isSignedFrenetFrame_iff.mp hf s
    simpa [hτ0 s, zero_smul] using hfs.2.2.2.2) t
  have hplan : ∀ t : ℝ, ⟪x t - x 0, B 0⟫ = 0 := fun t ↦ by
    have hc := eq_const_of_hasDerivAt_zero (fun s ↦ by
      have hfs := isSignedFrenetFrame_iff.mp hf s
      refine ((hfs.2.1.sub_const (x 0)).inner ℝ (hasDerivAt_const s (B 0))).congr_deriv ?_
      simp [← hBc s, hfs.1.inner_t_b]) t
    simpa using hc
  exact ⟨hτ0, isPlanarCurve_iff.mpr ⟨x 0, B 0,
    fun h0 ↦ by have h := (isSignedFrenetFrame_iff.mp hf 0).1.norm_b; simp [h0] at h, hplan⟩⟩

end Ranges

/-! ### 2. Planar, Closed, and Back-Track Properties (`prop:planar`, `prop:closed`, `prop:bt`) -/

section PlanarClosedBack

/-- **Proposition `prop:planar (a)` (`main.tex:876`)**: non-linear planar geodesic front tracks
have `τ ≡ 0`, hence `a = 0` or `b = 0`, satisfy the non-inflectional elastica equation
`(κ')² + (1 + a² - κ²)² / 4 = a²`, and when `b = 0` with non-zero curvature the plane of motion
is parallel to `p 0` (`⟪p 0, n⟫ = 0`). -/
theorem prop_planar_a {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hnl : IsNonLinearCurve x) (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    (hode : bikeGeodesicODE κ τ a b univ)
    (ha_eq : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2)
    (hb_eq : b = tripleProduct3 (p 0) (v 0) (deriv x 0))
    (hplan : IsPlanarCurve x) :
    (∃ x₀ n : EuclideanR3, n ≠ 0 ∧ (∀ t : ℝ, ⟪x t - x₀, n⟫ = 0) ∧
      (∀ t : ℝ, κ t ≠ 0 → τ t = 0 ∧ ⟪N t, n⟫ = 0) ∧
      (b = 0 → ⟪p 0, n⟫ = 0)) ∧
    (a = 0 ∨ b = 0) ∧
    (b = 0 → ∀ t : ℝ, deriv κ t ^ 2 + (1 + a ^ 2 - κ t ^ 2) ^ 2 / 4 = a ^ 2) := by
  obtain ⟨x₀, n, hn_ne, hxn⟩ := isPlanarCurve_iff.mp hplan
  have hx_an := (isNormalBikeHam_analytic h).1
  have hTn : ∀ t : ℝ, ⟪deriv x t, n⟫ = 0 := fun t ↦ by
    have hd := ((hx_an t (mem_univ t)).differentiableAt.hasDerivAt.sub_const x₀).inner ℝ
      (hasDerivAt_const t n)
    have h0 := hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall hxn))
    simpa using h0
  have hNn : ∀ t : ℝ, κ t * ⟪N t, n⟫ = 0 := fun t ↦ by
    have hft := isSignedFrenetFrame_iff.mp hf t
    have hd := hft.2.2.1.inner ℝ (hasDerivAt_const t n)
    have h0 := hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall hTn))
    simpa [real_inner_smul_left] using h0
  have hκ_dense : Dense {t : ℝ | κ t ≠ 0} := by
    have hκ_an : AnalyticOnNhd ℝ κ univ := (analyticOnNhd_of_isSignedFrenetFrameOn isOpen_univ
      hx_an hspd hnl (isSignedFrenetFrame_iff_on_univ.mp hf)).2.2.1
    by_contra hnd
    have hnot : ∃ t₀ : ℝ, ∀ᶠ t in 𝓝 t₀, κ t = 0 := by
      rw [Metric.dense_iff] at hnd
      push Not at hnd
      obtain ⟨t₀, r, hr, hsub⟩ := hnd
      refine ⟨t₀, Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hr) fun t ht ↦ ?_⟩
      by_contra hne
      have hmem : t ∈ Metric.ball t₀ r ∩ {t | κ t ≠ 0} := ⟨ht, hne⟩
      rw [hsub] at hmem
      exact hmem
    obtain ⟨t₀, ht₀⟩ := hnot
    have hzero : ∀ t : ℝ, κ t = 0 := fun t ↦
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hκ_an isPreconnected_univ
        (mem_univ t₀) ht₀ (mem_univ t)
    rw [isNonLinearCurve_iff] at hnl
    apply hnl; refine ⟨x 0, deriv x 0, fun t ↦ ⟨t, ?_⟩⟩
    have hc : ∀ s : ℝ, deriv x s = deriv x 0 := fun s ↦ eq_const_of_hasDerivAt_zero (fun u ↦ by
      have hfu := isSignedFrenetFrame_iff.mp hf u
      simpa [hzero u, zero_smul] using hfu.2.2.1) s
    have hsub := eq_const_of_hasDerivAt_zero (fun u ↦ by
      have hx_u : HasDerivAt (fun s ↦ x s - (x 0 + s • deriv x 0)) 0 u := by
        have hu := (hx_an u (mem_univ u)).differentiableAt.hasDerivAt
        rw [hc u] at hu
        have hl := (hasDerivAt_const u (x 0)).fun_add ((hasDerivAt_id u).smul_const (deriv x 0))
        exact (hu.fun_sub hl).congr_deriv (by simp)
      exact hx_u) t
    simp only [zero_smul, add_zero, sub_self] at hsub
    exact sub_eq_zero.mp hsub
  have hτ_on : ∀ t : ℝ, κ t ≠ 0 → τ t = 0 ∧ ⟪N t, n⟫ = 0 := fun t ht ↦ by
    have hNn_t : ⟪N t, n⟫ = 0 := (mul_eq_zero.mp (hNn t)).resolve_left ht
    have hft := isSignedFrenetFrame_iff.mp hf t
    have hdN := hft.2.2.2.1.inner ℝ (hasDerivAt_const t n)
    have hκ_c : Continuous κ := contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hode).1 |>.continuous
    have hev : ∀ᶠ u in 𝓝 t, ⟪N u, n⟫ = 0 := (hκ_c.continuousAt.eventually_ne ht).mono fun u hu ↦
      (mul_eq_zero.mp (hNn u)).resolve_left hu
    have h0 := hdN.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
    simp only [inner_add_left, real_inner_smul_left, hTn t, mul_zero, zero_add,
      inner_zero_right] at h0
    have hBn_ne : ⟪B t, n⟫ ≠ 0 := fun hBn0 ↦ hn_ne <| by
      rw [hft.1.eq_inner_smul_add n, hTn t, hNn_t, hBn0]
      simp
    exact ⟨(mul_eq_zero.mp h0).resolve_right hBn_ne, hNn_t⟩
  have hτ_all : ∀ t : ℝ, τ t = 0 := fun t ↦
    dense_eq_const_on (contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hode).2.1 |>.continuous)
      hκ_dense (fun s hs ↦ (hτ_on s hs).1) t
  have hpn : b = 0 → ⟪p 0, n⟫ = 0 := fun hb0 ↦ by
    obtain ⟨t, hkt, _⟩ := hκ_dense.exists_mem_open isOpen_univ univ_nonempty
    have hp := p_eq_frenet_combo h hspd hf ha_eq t
    rw [← hb_eq, hb0, hτ_all t] at hp
    simp only [mul_zero, zero_smul, sub_zero] at hp
    rw [hp, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hTn t, (hτ_on t hkt).2]
    ring
  have hab_or : a = 0 ∨ b = 0 := by
    by_contra hne; push Not at hne
    rcases ne_iff_lt_or_gt.mp hne.1 with ha_lt | ha_gt
    · linarith
    · have h2 : ∀ t : ℝ, b * (κ t ^ 2 + a ^ 2 - 1) = 0 := fun t ↦ by
        have h2t := ((bikeGeodesicODE_iff.mp hode).2.2 t (mem_univ t)).2.1
        rw [hτ_all t] at h2t; linarith
      have hsq_const : ∀ t : ℝ, κ t ^ 2 = 1 - a ^ 2 := fun t ↦
        by linarith [(mul_eq_zero.mp (h2 t)).resolve_left hne.2]
      have hconst : ∀ t : ℝ, κ t = κ 0 := by
        have hκ_c : Continuous κ := contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hode).1 |>.continuous
        by_cases hk0 : κ 0 = 0
        · intro t
          exact (sq_eq_zero_iff.mp (by rw [hsq_const t, ← hsq_const 0, hk0,
            zero_pow two_ne_zero])).trans hk0.symm
        · have hne0 : ∀ t : ℝ, κ t ≠ 0 := fun t ht ↦ hk0 (by
            have : κ 0 ^ 2 = κ t ^ 2 := by rw [hsq_const 0, hsq_const t]
            rw [ht, zero_pow two_ne_zero] at this; exact sq_eq_zero_iff.mp this)
          rcases sign_const_of_ne_zero hκ_c hne0 with hp | hn <;> intro t
          · nlinarith [hsq_const t, hsq_const 0, hp t, hp 0]
          · nlinarith [hsq_const t, hsq_const 0, hn t, hn 0]
      obtain ⟨t₁, ht₁⟩ := hκ_dense.exists_mem_open isOpen_univ univ_nonempty
      have hk0_ne : κ 0 ≠ 0 := fun h0 ↦ ht₁.1 (by rw [hconst t₁, h0])
      exact hne.1 (cor_range_a_ode ha hode hconst hk0_ne).1
  refine ⟨⟨x₀, n, hn_ne, hxn, hτ_on, hpn⟩, hab_or, fun hb0 t ↦ ?_⟩
  have h3 := ((bikeGeodesicODE_iff.mp hode).2.2 t (mem_univ t)).2.2
  rw [hb0, hτ_all t] at h3
  linarith

/-- **Proposition `prop:planar (b)` (`main.tex:877, 890-894`)**: for non-planar constant-torsion
front tracks (`a = 1`, `b > 0`), `τ ≡ b / 2` and `κ` satisfies the inflectional planar elastica
equations `eq:inf` with `A = b² / 4 - 1`. -/
theorem prop_planar_b {κ τ : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hode : bikeGeodesicODE κ τ 1 b univ) :
    let A : ℝ := b ^ 2 / 4 - 1
    (∀ t : ℝ, τ t = b / 2) ∧
    (∀ t : ℝ, deriv (deriv κ) t + κ t ^ 3 / 2 + A * κ t = 0) ∧
    (∀ t : ℝ, deriv κ t ^ 2 + (κ t ^ 2 / 2 + A) ^ 2 = A ^ 2 + b ^ 2) := by
  intro A
  have hdense : Dense {t : ℝ | κ t ≠ 0} := by
    by_contra hnd
    rw [Metric.dense_iff] at hnd
    push Not at hnd
    obtain ⟨t₀, r, hr, hsub⟩ := hnd
    have hev : κ =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hr) fun t ht ↦ by
        by_contra hne
        have hmem : t ∈ Metric.ball t₀ r ∩ {t | κ t ≠ 0} := ⟨ht, hne⟩
        rw [hsub] at hmem
        exact hmem
    have hκ0 : κ t₀ = 0 := hev.eq_of_nhds
    have hdk0 : deriv κ t₀ = 0 := ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    have h3 := ((bikeGeodesicODE_iff.mp hode).2.2 t₀ (mem_univ t₀)).2.2
    rw [hκ0, hdk0] at h3
    nlinarith
  have hτ : ∀ t : ℝ, τ t = b / 2 := ((bikeGeodesicODE_bounds_repaired zero_le_one hb.le hode).2.2.2
    rfl).2 hdense
  refine ⟨hτ, fun t ↦ ?_, fun t ↦ ?_⟩
  · have h1 := ((bikeGeodesicODE_iff.mp hode).2.2 t (mem_univ t)).1
    rw [hτ t] at h1
    dsimp [A]; linear_combination h1
  · have h3 := ((bikeGeodesicODE_iff.mp hode).2.2 t (mem_univ t)).2.2
    rw [hτ t] at h3
    dsimp [A]; linear_combination h3

/-- **Proposition `prop:closed` (`main.tex:908-922`)**: the only periodic (closed) unit-speed
bicycle geodesics in `ℝ³` have `a = 0` (`|b| = ‖p₀‖`) and circular front tracks
`IsUnitCircleTrack x (x 0 - v 0)`. -/
theorem prop_closed {x : ℝ → EuclideanR3} {v : ℝ → BikeSphere 3}
    (hunit : IsUnitSpeedBicyclePath x v) (hgeo : IsBicycleGeodesic x v)
    {T : ℝ} (hT : 0 < T) (hper : ∀ t : ℝ, x (t + T) = x t ∧ v (t + T) = v t) :
    IsUnitCircleTrack x (x 0 - v 0) ∧ ∀ t : ℝ, x t - (v t : EuclideanR3) = x 0 - v 0 := by
  obtain ⟨p, r, hham⟩ := all_bicycle_geodesics_are_normal (by omega) hunit hgeo
  have hspd := (isUnitSpeedBicyclePath_iff.mp hunit).2
  have hp_c := isNormalBikeHam_p_const hham
  have hdx := isNormalBikeHam_deriv_x hham
  have hham' := isNormalBikeHam_iff.mp hham
  have hder_pv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ ⟪p 0, (v s : EuclideanR3)⟫ - ⟪p 0, x s⟫)
        (-(⟪p 0, (v t : EuclideanR3)⟫ ^ 2)) t := fun t ↦ by
    have hv_d := (hham'.2.2.2.2 t).2.2.2.1
    have hx_d := (hham'.2.2.2.2 t).2.2.1
    refine (((hasDerivAt_const t (p 0)).inner ℝ hv_d).sub
      ((hasDerivAt_const t (p 0)).inner ℝ hx_d)).congr_deriv ?_
    simp only [inner_zero_left, inner_sub_right, real_inner_smul_right, hp_c t,
      real_inner_comm (p 0) (v t : EuclideanR3)]
    ring
  have hcont : Continuous (fun t ↦ ⟪p 0, (v t : EuclideanR3)⟫ ^ 2) :=
    ((continuous_const.inner hham'.2.1.continuous).pow 2)
  have hint_zero : ∫ t in (0 : ℝ)..T, ⟪p 0, (v t : EuclideanR3)⟫ ^ 2 = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (((continuous_const.inner hham'.2.1.continuous).sub
        (continuous_const.inner hham'.1.continuous)).continuousOn)
      (fun t _ ↦ hder_pv t) (hcont.intervalIntegrable 0 T).neg
    have hper0 : (⟪p 0, (v (0 + T) : EuclideanR3)⟫ - ⟪p 0, x (0 + T)⟫) =
        ⟪p 0, (v 0 : EuclideanR3)⟫ - ⟪p 0, x 0⟫ := by
      rw [(hper 0).1, (hper 0).2]
    rw [zero_add] at hper0
    rw [hper0, sub_self] at hftc
    rw [intervalIntegral.integral_neg] at hftc
    linarith
  have hpv : ∀ t : ℝ, ⟪p 0, (v t : EuclideanR3)⟫ = 0 := fun t ↦ by
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · by_contra hne
      have hpos := intervalIntegral.integral_pos hT hcont.continuousOn (fun _ _ ↦ sq_nonneg _)
        ⟨t, ht, sq_pos_iff.mpr hne⟩
      linarith
    · have hk : ∃ k : ℤ, t - k • T ∈ Icc (0 : ℝ) T := by
        refine ⟨⌊t / T⌋, ?_⟩
        have hfl := Int.floor_le (t / T)
        have hlt := Int.lt_floor_add_one (t / T)
        rw [zsmul_eq_mul]
        constructor
        · have : (⌊t / T⌋ : ℝ) * T ≤ t := (le_div_iff₀ hT).mp hfl
          linarith
        · have : t < ((⌊t / T⌋ : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hlt
          linarith
      obtain ⟨k, hk_mem⟩ := hk
      have hv_add : ∀ m : ℤ, v (t + (m : ℝ) * T) = v t := fun m ↦ by
        induction m using Int.induction_on with
        | zero => simp
        | succ n ih =>
          have h1 := (hper (t + (n : ℝ) * T)).2
          push_cast
          rw [show t + ((n : ℝ) + 1) * T = t + (n : ℝ) * T + T by ring, h1]
          exact ih
        | pred n ih =>
          have h1 := (hper (t + ((-n - 1 : ℤ) : ℝ) * T)).2
          rw [show t + ((-n - 1 : ℤ) : ℝ) * T + T = t + ((-n : ℤ) : ℝ) * T by push_cast; ring] at h1
          exact h1.symm.trans ih
      have hv_sub : v (t - k • T) = v t := by
        rw [sub_eq_add_neg, zsmul_eq_mul, ← neg_mul, ← Int.cast_neg]
        exact hv_add (-k)
      have hs0 : ⟪p 0, (v (t - k • T) : EuclideanR3)⟫ = 0 := by
        by_contra hne
        have hpos := intervalIntegral.integral_pos hT hcont.continuousOn (fun _ _ ↦ sq_nonneg _)
          ⟨t - k • T, hk_mem, sq_pos_iff.mpr hne⟩
        linarith
      rwa [hv_sub] at hs0
  have hpx' : ∀ t : ℝ, ⟪p 0, deriv x t⟫ = 0 := fun t ↦ by
    have h0 : HasDerivAt (fun s ↦ ⟪p 0, x s⟫) 0 t :=
      ((hder_pv t).neg.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [Pi.neg_apply, hpv s, zero_sub, neg_neg])).congr_deriv (by rw [hpv t]; ring)
    have heq := h0.unique ((hasDerivAt_const t (p 0)).inner ℝ
      (hham'.1.differentiable one_ne_zero t).hasDerivAt)
    simpa using heq.symm
  have hxv : ⟪deriv x 0, (v 0 : EuclideanR3)⟫ = 0 := by
    have hvp0 : ⟪p 0, (v 0 : EuclideanR3)⟫ = 0 := hpv 0
    have hvr0 : ⟪r 0, (v 0 : EuclideanR3)⟫ = 0 := (hham'.2.2.2.2 0).2.1
    rw [hdx 0, hp_c 0, inner_add_left, hvp0, hvr0, add_zero]
  have hb_eq : |tripleProduct3 (p 0) (v 0 : EuclideanR3) (deriv x 0)| = ‖p 0‖ := by
    have hf0 := (isRightHandedFrame3_iff (v 0 : EuclideanR3) (deriv x 0)
      (cross3 (v 0 : EuclideanR3) (deriv x 0))).mpr ⟨(hham'.2.2.2.2 0).1, hspd 0,
        (real_inner_comm (deriv x 0) (v 0 : EuclideanR3)).symm ▸ hxv, rfl⟩
    have hvp0 : ⟪(v 0 : EuclideanR3), p 0⟫ = 0 :=
      (real_inner_comm (p 0) (v 0 : EuclideanR3)).trans (hpv 0)
    have hxp0 : ⟪deriv x 0, p 0⟫ = 0 := (real_inner_comm (p 0) (deriv x 0)).trans (hpx' 0)
    have hexp := hf0.eq_inner_smul_add (p 0)
    rw [hvp0, hxp0, zero_smul, zero_smul, zero_add, zero_add] at hexp
    rw [tripleProduct3_def]
    conv_rhs => rw [hexp, norm_smul, hf0.norm_b, mul_one, Real.norm_eq_abs]
    rw [real_inner_comm (cross3 (v 0 : EuclideanR3) (deriv x 0)) (p 0)]
  exact (abs_b_eq_norm_p_iff_isUnitCircleTrack hham hspd).mp hb_eq

private lemma prop_bt_core {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {a : ℝ}
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    (ha_eq : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2)
    {t : ℝ} (hF : ⟪v t, deriv x t⟫ = 0) :
    let G := ⟪p 0, deriv x t⟫
    deriv (deriv x) t = (G - 1) • v t ∧
      2 * G = 1 + a ^ 2 - κ t ^ 2 := by
  intro G
  have hham' := isNormalBikeHam_iff.mp h
  have hdx := isNormalBikeHam_deriv_x h
  have hp_c := isNormalBikeHam_p_const h
  have hp_f := p_eq_frenet_combo h hspd hf ha_eq
  have h2G : 2 * G = 1 + a ^ 2 - κ t ^ 2 := by
    dsimp [G]
    rw [hp_f t, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
    have hfs := isSignedFrenetFrame_iff.mp hf t
    rw [real_inner_self_eq_norm_sq, hspd t, one_pow, hfs.1.inner_n_t, hfs.1.inner_b_t]
    ring
  have hvp : ⟪v t, p t⟫ = 0 := by
    have hrv : ⟪v t, r t⟫ = 0 := (real_inner_comm (r t) (v t)).trans (hham'.2.2.2.2 t).2.1
    rw [← hF, hdx t, inner_add_right, hrv, add_zero]
  have hr_dx : r t = deriv x t - p 0 := by rw [hdx t, hp_c t]; abel
  have hrrp : ⟪r t, r t + p t⟫ = 1 - G := by
    dsimp [G]
    rw [hp_c t, add_comm (r t) (p 0), show p 0 + r t = deriv x t by rw [← hp_c t, hdx t],
      hr_dx, inner_sub_left, real_inner_self_eq_norm_sq, hspd t, one_pow,
      real_inner_comm (deriv x t) (p 0)]
  have hddx : deriv (deriv x) t = deriv r t := by
    rw [show deriv x = fun s ↦ p 0 + r s from funext fun s ↦ by rw [hdx s, hp_c s],
      deriv_const_add]
  rw [hddx, (hham'.2.2.2.2 t).2.2.2.2.2.deriv, hvp, zero_smul, zero_sub, hrrp]
  refine ⟨?_, h2G⟩
  rw [← neg_smul, show -(1 - G) = G - 1 by ring]

private lemma prop_bt_F_eq_zero {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {a : ℝ}
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    (ha_eq : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2)
    {t : ℝ} (hκ_crit : deriv κ t = 0)
    (hne : 2 * ⟪p 0, deriv x t⟫ - ‖p 0‖ ^ 2 - 1 ≠ 0) :
    ⟪v t, deriv x t⟫ = 0 := by
  let F : ℝ → ℝ := fun s ↦ ⟪v s, deriv x s⟫
  let G : ℝ → ℝ := fun s ↦ ⟪p 0, deriv x s⟫
  have hp_f := p_eq_frenet_combo h hspd hf ha_eq
  have hham' := isNormalBikeHam_iff.mp h
  have hdx := isNormalBikeHam_deriv_x h
  have hp_c := isNormalBikeHam_p_const h
  have hx_an := (isNormalBikeHam_analytic h).1
  have h2G : ∀ s : ℝ, 2 * G s = 1 + a ^ 2 - κ s ^ 2 := fun s ↦ by
    dsimp [G]
    rw [hp_f s, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
    have hfs := isSignedFrenetFrame_iff.mp hf s
    rw [real_inner_self_eq_norm_sq, hspd s, one_pow, hfs.1.inner_n_t, hfs.1.inner_b_t]
    ring
  have hκ_eq : κ = fun s ↦ ⟪deriv (deriv x) s, N s⟫ := funext fun s ↦ by
    have hfs := isSignedFrenetFrame_iff.mp hf s
    rw [hfs.2.2.1.deriv, real_inner_smul_left, hfs.1.inner_n_n, mul_one]
  have hκ_diff : DifferentiableAt ℝ κ t := by
    rw [hκ_eq]
    exact ((hx_an.deriv.deriv t (mem_univ t)).differentiableAt).inner ℝ
      (isSignedFrenetFrame_iff.mp hf t).2.2.2.1.differentiableAt
  have hG_eq : G = fun s ↦ (1 + a ^ 2 - κ s ^ 2) / 2 := funext fun s ↦ by linarith [h2G s]
  have hG_der1 : HasDerivAt G (-κ t * deriv κ t) t := by
    rw [hG_eq]
    exact (((hasDerivAt_const t (1 + a ^ 2)).sub (hκ_diff.hasDerivAt.pow 2)).div_const 2
      ).congr_deriv (by ring)
  have hG_der2 : HasDerivAt G (F t * (2 * G t - ‖p 0‖ ^ 2 - 1)) t := by
    have hdx_d : HasDerivAt (deriv x) (⟪v t, p t⟫ • r t - ⟪r t, r t + p t⟫ • v t) t :=
      (((hasDerivAt_const t (p 0)).fun_add (hham'.2.2.2.2 t).2.2.2.2.2).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; rw [hdx s, hp_c s])).congr_deriv (by simp)
    have hr_dx : r t = deriv x t - p 0 := by rw [hdx t, hp_c t]; abel
    have hvp : ⟪v t, p t⟫ = F t := by
      have hrv : ⟪v t, r t⟫ = 0 := (real_inner_comm (r t) (v t)).trans (hham'.2.2.2.2 t).2.1
      dsimp [F]; rw [hdx t, inner_add_right, hrv, add_zero]
    have hpr : ⟪p 0, r t⟫ = G t - ‖p 0‖ ^ 2 := by
      dsimp [G]; rw [hr_dx, inner_sub_right, real_inner_self_eq_norm_sq]
    have hpv : ⟪p 0, v t⟫ = F t := by rw [real_inner_comm (v t) (p 0), ← hvp, hp_c t]
    have hrrp : ⟪r t, r t + p t⟫ = 1 - G t := by
      dsimp [G]
      rw [hp_c t, add_comm (r t) (p 0), show p 0 + r t = deriv x t by rw [← hp_c t, hdx t],
        hr_dx, inner_sub_left, real_inner_self_eq_norm_sq, hspd t, one_pow,
        real_inner_comm (deriv x t) (p 0)]
    refine ((hasDerivAt_const t (p 0)).inner ℝ hdx_d).congr_deriv ?_
    simp only [inner_zero_left, inner_sub_right, real_inner_smul_right, hvp, hpr, hpv, hrrp]
    ring
  have heq := hG_der1.unique hG_der2
  rw [hκ_crit, mul_zero] at heq
  exact (mul_eq_zero.mp heq.symm).resolve_right hne

private lemma isNonLinearCurve_of_kappa_ne_zero {x N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ}
    (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1) (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    {t : ℝ} (hκ : κ t ≠ 0) : IsNonLinearCurve x := by
  rw [isNonLinearCurve_iff]
  rintro ⟨x₀, u, hlin⟩
  have hdx_ne : deriv x t ≠ 0 := fun h0 ↦ by
    have := hspd t; rw [h0, norm_zero] at this; norm_num at this
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hx_c : ∀ s : ℝ, x s = x₀ := fun s ↦ by
      obtain ⟨r, hr⟩ := hlin s; simpa [hu0] using hr
    have h0 : deriv x t = 0 :=
      ((hasDerivAt_const t x₀).congr_of_eventuallyEq (Eventually.of_forall hx_c)).deriv
    exact hdx_ne h0
  let w : EuclideanR3 := ‖u‖⁻¹ • u
  have hw : ‖w‖ = 1 := by
    dsimp [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
  have hx_proj : ∀ s : ℝ, x s = x₀ + ⟪x s - x₀, w⟫ • w := fun s ↦ by
    obtain ⟨r, hr⟩ := hlin s
    rw [hr, add_sub_cancel_left]
    have hru : r • u = (r * ‖u‖) • w := by
      dsimp [w]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu_ne), mul_one]
    rw [hru, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
  have hdx_proj : ∀ s : ℝ, deriv x s = ⟪deriv x s, w⟫ • w := fun s ↦ by
    have hfs := isSignedFrenetFrame_iff.mp hf s
    have hd1 : HasDerivAt (fun r ↦ x₀ + ⟪x r - x₀, w⟫ • w) (⟪deriv x s, w⟫ • w) s := by
      have hsub := hfs.2.1.sub_const x₀
      have hinn := hsub.inner ℝ (hasDerivAt_const s w)
      simpa using (hinn.smul_const w).const_add x₀
    have hd2 : HasDerivAt x (⟪deriv x s, w⟫ • w) s :=
      hd1.congr_of_eventuallyEq (Eventually.of_forall hx_proj)
    exact (hd2.unique hfs.2.1).symm
  have hsq1 : ∀ s : ℝ, ⟪deriv x s, w⟫ ^ 2 = 1 := fun s ↦ by
    have hn := congrArg norm (hdx_proj s)
    rw [hspd s, norm_smul, hw, mul_one, Real.norm_eq_abs] at hn
    rw [← sq_abs, ← hn, one_pow]
  have hc_inn : Continuous (fun s ↦ ⟪deriv x s, w⟫) :=
    Continuous.inner
      (continuous_iff_continuousAt.mpr fun s ↦ (isSignedFrenetFrame_iff.mp hf s).2.2.1.continuousAt)
      continuous_const
  have hne_inn : ∀ s : ℝ, ⟪deriv x s, w⟫ ≠ 0 := fun s h0 ↦ by
    have := hsq1 s; rw [h0] at this; norm_num at this
  have hdx_const : ∀ s : ℝ, deriv x s = deriv x t := by
    rcases sign_const_of_ne_zero hc_inn hne_inn with hp | hn
    · intro s
      have hs1 : ⟪deriv x s, w⟫ = 1 := by nlinarith [hsq1 s, hp s]
      have ht1 : ⟪deriv x t, w⟫ = 1 := by nlinarith [hsq1 t, hp t]
      rw [hdx_proj s, hdx_proj t, hs1, ht1]
    · intro s
      have hs1 : ⟪deriv x s, w⟫ = -1 := by nlinarith [hsq1 s, hn s]
      have ht1 : ⟪deriv x t, w⟫ = -1 := by nlinarith [hsq1 t, hn t]
      rw [hdx_proj s, hdx_proj t, hs1, ht1]
  have hddx0 : HasDerivAt (deriv x) 0 t :=
    (hasDerivAt_const t (deriv x t)).congr_of_eventuallyEq (Eventually.of_forall hdx_const)
  have hft := isSignedFrenetFrame_iff.mp hf t
  have hkn0 : κ t • N t = 0 := hft.2.2.1.unique hddx0
  have hn0 := congrArg norm hkn0
  rw [norm_smul, hft.1.norm_n, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero] at hn0
  exact hκ hn0

/-- **Proposition `prop:bt` (`main.tex:962-992`)**: at any point `t` of a unit-speed normal
bicycle geodesic where `κ(t)² = (1 + a)²`, the bicycle frame is orthogonal to the front tangent
(`⟪v t, deriv x t⟫ = 0`) and satisfies `x''(t) = -(1 + a) v(t)`. -/
theorem prop_bt {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    (ha_eq : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2)
    {t : ℝ} (hκ_max : κ t ^ 2 = (1 + a) ^ 2) :
    deriv (deriv x) t = -(1 + a) • v t ∧ ⟪v t, deriv x t⟫ = 0 := by
  have hκ_ne : κ t ≠ 0 := fun hz ↦ by rw [hz] at hκ_max; nlinarith
  have hnl : IsNonLinearCurve x := isNonLinearCurve_of_kappa_ne_zero hspd hf hκ_ne
  have hode := bikeGeodesicODE_of_isSignedFrenetFrame h hspd hnl hf ha_eq
  have hκ_crit : deriv κ t = 0 := by
    have hkb := bikeGeodesicODE_eq_kbounds isOpen_univ hode t (mem_univ t)
    rw [hκ_max] at hkb
    have h1 : deriv (fun s ↦ κ s ^ 2) t = 2 * κ t * deriv κ t :=
      (((contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hode).1).differentiable
        (by norm_num) t).hasDerivAt.pow 2).congr_deriv (by ring) |>.deriv
    have h2k : 2 * κ t * deriv κ t = 0 := sq_eq_zero_iff.mp (by rw [← h1, hkb]; ring)
    exact (mul_eq_zero.mp h2k).resolve_left (mul_ne_zero two_ne_zero hκ_ne)
  have hp_f := p_eq_frenet_combo h hspd hf ha_eq t
  have h2G : 2 * ⟪p 0, deriv x t⟫ = 1 + a ^ 2 - κ t ^ 2 := by
    rw [hp_f, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
    have hfs := isSignedFrenetFrame_iff.mp hf t
    rw [real_inner_self_eq_norm_sq, hspd t, one_pow, hfs.1.inner_n_t, hfs.1.inner_b_t]
    ring
  have hGt : ⟪p 0, deriv x t⟫ = -a := by linarith [h2G, hκ_max]
  have hne : 2 * ⟪p 0, deriv x t⟫ - ‖p 0‖ ^ 2 - 1 ≠ 0 := by
    have hnorm : ‖p 0‖ ^ 2 = a ^ 2 + tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2 := by linarith
    rw [hGt, hnorm]
    nlinarith [sq_nonneg (tripleProduct3 (p 0) (v 0) (deriv x 0))]
  have hF := prop_bt_F_eq_zero h hspd hf ha_eq hκ_crit hne
  have hc := prop_bt_core h hspd hf ha_eq hF
  exact ⟨by rw [hc.1, hGt, show -a - 1 = -(1 + a) by ring], hF⟩

/-- **Remark L994 (minimum curvature)**: for `a ≠ 1`, at any point `t` where `κ(t)² = (1 - a)²`,
we have `x''(t) = (a - 1) v(t)` and `⟪v t, deriv x t⟫ = 0`. (The remaining `a = 1`, `κ = -2`
minimum-curvature case is covered directly by `prop_bt` since `(-2)² = (1 + 1)²`.) -/
theorem prop_bt_min {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {a : ℝ}
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    (ha_eq : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2)
    (ha1 : a ≠ 1) {t : ℝ} (hκ_min : κ t ^ 2 = (1 - a) ^ 2) :
    deriv (deriv x) t = (a - 1) • v t ∧ ⟪v t, deriv x t⟫ = 0 := by
  have hκ_ne : κ t ≠ 0 := fun hz ↦ by
    rw [hz, zero_pow two_ne_zero] at hκ_min
    exact ha1 (by nlinarith [sq_eq_zero_iff.mp hκ_min.symm])
  have hnl : IsNonLinearCurve x := isNonLinearCurve_of_kappa_ne_zero hspd hf hκ_ne
  have hode := bikeGeodesicODE_of_isSignedFrenetFrame h hspd hnl hf ha_eq
  have hκ_crit : deriv κ t = 0 := by
    have hkb := bikeGeodesicODE_eq_kbounds isOpen_univ hode t (mem_univ t)
    rw [hκ_min] at hkb
    have h1 : deriv (fun s ↦ κ s ^ 2) t = 2 * κ t * deriv κ t :=
      (((contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hode).1).differentiable
        (by norm_num) t).hasDerivAt.pow 2).congr_deriv (by ring) |>.deriv
    have h2k : 2 * κ t * deriv κ t = 0 := sq_eq_zero_iff.mp (by rw [← h1, hkb]; ring)
    exact (mul_eq_zero.mp h2k).resolve_left (mul_ne_zero two_ne_zero hκ_ne)
  have hp_f := p_eq_frenet_combo h hspd hf ha_eq t
  have h2G : 2 * ⟪p 0, deriv x t⟫ = 1 + a ^ 2 - κ t ^ 2 := by
    rw [hp_f, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
    have hfs := isSignedFrenetFrame_iff.mp hf t
    rw [real_inner_self_eq_norm_sq, hspd t, one_pow, hfs.1.inner_n_t, hfs.1.inner_b_t]
    ring
  have hGt : ⟪p 0, deriv x t⟫ = a := by linarith [h2G, hκ_min]
  have hne : 2 * ⟪p 0, deriv x t⟫ - ‖p 0‖ ^ 2 - 1 ≠ 0 := by
    have hnorm : ‖p 0‖ ^ 2 = a ^ 2 + tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2 := by linarith
    rw [hGt, hnorm, show 2 * a - (a ^ 2 + tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2) - 1 =
      -((1 - a) ^ 2 + tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2) by ring, neg_ne_zero]
    exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ha1)))
      (sq_nonneg _))
  have hF := prop_bt_F_eq_zero h hspd hf ha_eq hκ_crit hne
  have hc := prop_bt_core h hspd hf ha_eq hF
  exact ⟨by rw [hc.1, hGt], hF⟩

/-- **Remark L994 (inflection point, `a = 1`, `b ≠ 0`)**: at any inflection point `t` where
`κ(t) = 0` (`a = 1, b ≠ 0`), `x''(t) = 0`, `x'''(t) ≠ 0`, and `v(t) = ± B(t)`. -/
theorem prop_bt_inflection {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ}
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hnl : IsNonLinearCurve x) (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    (ha_eq : 1 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2)
    (hb_ne : tripleProduct3 (p 0) (v 0) (deriv x 0) ≠ 0)
    {t : ℝ} (hκ0 : κ t = 0) :
    deriv (deriv x) t = 0 ∧ deriv (deriv (deriv x)) t ≠ 0 ∧ (v t = B t ∨ v t = -B t) := by
  have hham' := isNormalBikeHam_iff.mp h
  have hdx := isNormalBikeHam_deriv_x h
  have hp_c := isNormalBikeHam_p_const h
  have hode := bikeGeodesicODE_of_isSignedFrenetFrame h hspd hnl hf
    (by simpa [one_pow] using ha_eq : (1 : ℝ) ^ 2 = _)
  have hfs := isSignedFrenetFrame_iff.mp hf t
  have hddx : deriv (deriv x) t = 0 := by rw [hfs.2.2.1.deriv, hκ0, zero_smul]
  have hdk_sq : deriv κ t ^ 2 = tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2 := by
    have h3 := ((bikeGeodesicODE_iff.mp hode).2.2 t (mem_univ t)).2.2
    rw [hκ0] at h3; linarith
  have hdk_ne : deriv κ t ≠ 0 := fun hz ↦ hb_ne (sq_eq_zero_iff.mp (by rw [← hdk_sq, hz]; norm_num))
  have hdddx : deriv (deriv (deriv x)) t = deriv κ t • N t := by
    have hκ_eq : κ = fun s ↦ ⟪deriv (deriv x) s, N s⟫ := funext fun s ↦ by
      have hs := isSignedFrenetFrame_iff.mp hf s
      rw [hs.2.2.1.deriv, real_inner_smul_left, hs.1.inner_n_n, mul_one]
    have hx_an := (isNormalBikeHam_analytic h).1
    have hκ_diff : DifferentiableAt ℝ κ t := by
      rw [hκ_eq]
      exact ((hx_an.deriv.deriv t (mem_univ t)).differentiableAt).inner ℝ
        hfs.2.2.2.1.differentiableAt
    have hdT2 : HasDerivAt (deriv (deriv x)) (deriv κ t • N t) t := by
      have hprod := hκ_diff.hasDerivAt.fun_smul hfs.2.2.2.1
      have hcon : deriv (deriv x) = fun s ↦ κ s • N s :=
        funext fun s ↦ (isSignedFrenetFrame_iff.mp hf s).2.2.1.deriv
      simpa [hκ0, zero_smul, add_zero, hcon] using hprod
    exact hdT2.deriv
  have hdddx_ne : deriv (deriv (deriv x)) t ≠ 0 := fun h0 ↦ hdk_ne (by
    have hn := congrArg norm h0
    rw [hdddx, norm_smul, hfs.1.norm_n, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero] at hn
    exact hn)
  have hp_t := p_eq_frenet_combo h hspd hf (by simpa [one_pow] using ha_eq : (1 : ℝ) ^ 2 = _) t
  rw [hκ0, zero_pow two_ne_zero, zero_mul, zero_smul, sub_zero] at hp_t
  have hr_eq : r t = deriv κ t • N t := by
    have h1 : p 0 + r t = deriv x t := by rw [← hp_c t, hdx t]
    have h2 : p 0 = deriv x t - deriv κ t • N t := by
      rw [hp_t]; norm_num
    rw [h2] at h1
    have hsub := congrArg (· - (deriv x t - deriv κ t • N t)) h1
    simpa [sub_sub_cancel] using hsub
  have hrv : ⟪r t, v t⟫ = 0 := (hham'.2.2.2.2 t).2.1
  have hNv : ⟪N t, v t⟫ = 0 := by
    rw [hr_eq, real_inner_smul_left] at hrv
    exact (mul_eq_zero.mp hrv).resolve_left hdk_ne
  have hr_deriv : deriv r t = 0 := by
    have h1 : deriv (deriv x) t = deriv r t := by
      rw [show deriv x = fun s ↦ p 0 + r s from funext fun s ↦ by rw [hdx s, hp_c s],
        deriv_const_add]
    rw [← h1, hddx]
  have hr_ode := (hham'.2.2.2.2 t).2.2.2.2.2.deriv
  rw [hr_deriv] at hr_ode
  have hrrp : ⟪r t, r t + p t⟫ = 0 := by
    rw [hp_c t, add_comm (r t) (p 0), show p 0 + r t = deriv x t by rw [← hp_c t, hdx t],
      hr_eq, real_inner_smul_left, real_inner_comm (deriv x t) (N t), hfs.1.inner_t_n, mul_zero]
  rw [hrrp, zero_smul, sub_zero] at hr_ode
  have hr_ne : r t ≠ 0 := by
    rw [hr_eq]; exact smul_ne_zero hdk_ne (fun hN0 ↦ by have := hfs.1.norm_n; simp [hN0] at this)
  have hvp : ⟪v t, p t⟫ = 0 := (smul_eq_zero.mp hr_ode.symm).resolve_right hr_ne
  have hTv : ⟪deriv x t, v t⟫ = 0 := by
    rw [hdx t, inner_add_left, real_inner_comm (v t) (p t), hvp, hrv, add_zero]
  have hv_exp := hfs.1.eq_inner_smul_add (v t)
  rw [hTv, zero_smul, zero_add, hNv, zero_smul, zero_add] at hv_exp
  have hBsq : ⟪B t, v t⟫ ^ 2 = 1 := by
    have hn := congrArg norm hv_exp
    rw [(hham'.2.2.2.2 t).1, norm_smul, hfs.1.norm_b, mul_one, Real.norm_eq_abs] at hn
    rw [← sq_abs, ← hn, one_pow]
  rcases sq_eq_one_iff.mp hBsq with h1 | h1
  · exact ⟨hddx, hdddx_ne, Or.inl (by simpa [h1] using hv_exp)⟩
  · exact ⟨hddx, hdddx_ne, Or.inr (by simpa [h1] using hv_exp)⟩

/-- Uniqueness for the no-skid ODE: if two `C¹` bicycle paths `(x, v₁)` and `(x, v₂)` share
the same front track `x` and agree at `t₀`, then `v₁ = v₂` everywhere. -/
theorem isBicyclePath_frame_unique {n : ℕ} {x : ℝ → BikeSpace n} {v₁ v₂ : ℝ → BikeSphere n}
    (h₁ : IsBicyclePath x v₁) (h₂ : IsBicyclePath x v₂) {t₀ : ℝ} (hinit : v₁ t₀ = v₂ t₀) :
    ∀ t : ℝ, v₁ t = v₂ t := by
  have hb₁ := isBicyclePath_iff.mp h₁
  have hb₂ := isBicyclePath_iff.mp h₂
  let z : ℝ → BikeSpace n := fun s ↦ (v₁ s : BikeSpace n) - (v₂ s : BikeSpace n)
  intro t
  have hcont_dx : Continuous (fun s ↦ ‖deriv x s‖) :=
    (hb₁.1.continuous_deriv le_rfl).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := min t₀ t) (b := max t₀ t)).bddAbove_image
    hcont_dx.continuousOn
  let K : ℝ := 2 * max M 0
  have hzd : ∀ s : ℝ, HasDerivAt z
      (-(⟪deriv x s, z s⟫ • (v₁ s : BikeSpace n) + ⟪deriv x s, (v₂ s : BikeSpace n)⟫ • z s)) s :=
    fun s ↦ by
      have hd₁ := (hb₁.2.1.differentiable one_ne_zero s).hasDerivAt
      have hd₂ := (hb₂.2.1.differentiable one_ne_zero s).hasDerivAt
      rw [hb₁.2.2 s] at hd₁; rw [hb₂.2.2 s] at hd₂
      refine (hd₁.fun_sub hd₂).congr_deriv ?_
      simp only [z, inner_sub_right, sub_smul, smul_sub]
      abel
  have hzt := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (K := K)
    (a := min t₀ t) (b := max t₀ t) (c := t₀) (fun s _ ↦ (hzd s).hasDerivWithinAt)
    (fun s hs ↦ by
      have hsM : ‖deriv x s‖ ≤ M := hM ⟨s, hs, rfl⟩
      have h1 : ‖⟪deriv x s, z s⟫ • (v₁ s : BikeSpace n)‖ ≤ max M 0 * ‖z s‖ := by
        rw [norm_smul, Real.norm_eq_abs, norm_bikeSphere_coe, mul_one]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hsM.trans (le_max_left _ _)) (norm_nonneg _))
      have h2 : ‖⟪deriv x s, (v₂ s : BikeSpace n)⟫ • z s‖ ≤ max M 0 * ‖z s‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |⟪deriv x s, (v₂ s : BikeSpace n)⟫| * ‖z s‖
            ≤ (‖deriv x s‖ * ‖(v₂ s : BikeSpace n)‖) * ‖z s‖ :=
              mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
          _ = ‖deriv x s‖ * ‖z s‖ := by rw [norm_bikeSphere_coe, mul_one]
          _ ≤ max M 0 * ‖z s‖ :=
              mul_le_mul_of_nonneg_right (hsM.trans (le_max_left _ _)) (norm_nonneg _)
      calc ‖-(⟪deriv x s, z s⟫ • (v₁ s : BikeSpace n) +
            ⟪deriv x s, (v₂ s : BikeSpace n)⟫ • z s)‖
          = ‖⟪deriv x s, z s⟫ • (v₁ s : BikeSpace n) +
              ⟪deriv x s, (v₂ s : BikeSpace n)⟫ • z s‖ := norm_neg _
        _ ≤ ‖⟪deriv x s, z s⟫ • (v₁ s : BikeSpace n)‖ +
              ‖⟪deriv x s, (v₂ s : BikeSpace n)⟫ • z s‖ := norm_add_le _ _
        _ ≤ K * ‖z s‖ := by dsimp [K]; linarith)
    ⟨min_le_left _ _, le_max_left _ _⟩ (by simp [z, hinit]) t ⟨min_le_right _ _, le_max_right _ _⟩
  exact Subtype.ext (sub_eq_zero.mp hzt)

end PlanarClosedBack

/-! ### 3. Rescaling and Torsion-Shift Involution (`eq:scale`, L1020, `prop:inv`, Erratum) -/

section RescalingAndInvolution

private lemma scaled_comp_deriv1 {κ : ℝ → ℝ} (hκ : ContDiff ℝ 2 κ) {lam : ℝ} (_hlam : lam ≠ 0) :
    ∀ t : ℝ, deriv (fun s ↦ (1 / lam) * κ (s / lam)) t = (1 / lam ^ 2) * deriv κ (t / lam) :=
  fun t ↦ by
    have hdt := (((hκ.differentiable (by norm_num) (t / lam)).hasDerivAt.scomp t
      ((hasDerivAt_id t).div_const lam)).const_mul (1 / lam)).deriv
    have hsub : (fun y ↦ 1 / lam * (κ ∘ fun x ↦ id x / lam) y) =
        fun s ↦ 1 / lam * κ (s / lam) := rfl
    rw [hsub] at hdt
    rw [hdt, smul_eq_mul]
    ring

private lemma scaled_comp_deriv2 {κ : ℝ → ℝ} (hκ : ContDiff ℝ 2 κ) {lam : ℝ} (hlam : lam ≠ 0) :
    ∀ t : ℝ, deriv (deriv (fun s ↦ (1 / lam) * κ (s / lam))) t =
      (1 / lam ^ 3) * deriv (deriv κ) (t / lam) := fun t ↦ by
  rw [funext (scaled_comp_deriv1 hκ hlam)]
  have hdk : ContDiff ℝ 1 (deriv κ) := ContDiff.deriv' (n := 1) hκ
  have hdt := (((hdk.differentiable one_ne_zero (t / lam)).hasDerivAt.scomp t
    ((hasDerivAt_id t).div_const lam)).const_mul (1 / lam ^ 2)).deriv
  have hsub : (fun y ↦ 1 / lam ^ 2 * (deriv κ ∘ fun x ↦ id x / lam) y) =
      fun s ↦ 1 / lam ^ 2 * deriv κ (s / lam) := rfl
  rw [hsub] at hdt
  rw [hdt, smul_eq_mul]
  ring

/-- **Equation `eq:scale` (`main.tex:1002-1010`)**: rescaling a Kirchhoff rod by `lam ≠ 0`
(`κ̃(t) = κ(t/lam) / lam`, `τ̃(t) = τ(t/lam) / lam`) solves `kirchhoffRodODE` with parameters
`(a₁/lam², a₂/lam, a₃/lam³, a₄/lam²)`. -/
theorem kirchhoffRodODE_scale {κ τ : ℝ → ℝ} {a₁ a₂ a₃ a₄ lam : ℝ} (hlam : lam ≠ 0)
    (h : kirchhoffRodODE κ τ a₁ a₂ a₃ a₄ univ) :
    kirchhoffRodODE (fun t ↦ (1 / lam) * κ (t / lam)) (fun t ↦ (1 / lam) * τ (t / lam))
      (a₁ / lam ^ 2) (a₂ / lam) (a₃ / lam ^ 3) (a₄ / lam ^ 2) univ := by
  obtain ⟨hκ, hτ, hode⟩ := kirchhoffRodODE_iff.mp h
  have hκ' : ContDiff ℝ 2 κ := contDiffOn_univ.mp hκ
  have hτ' : ContDiff ℝ 1 τ := contDiffOn_univ.mp hτ
  have hκs : ContDiff ℝ 2 (fun t ↦ (1 / lam) * κ (t / lam)) :=
    contDiff_const.mul (hκ'.comp (contDiff_id.div_const lam))
  have hτs : ContDiff ℝ 1 (fun t ↦ (1 / lam) * τ (t / lam)) :=
    contDiff_const.mul (hτ'.comp (contDiff_id.div_const lam))
  refine kirchhoffRodODE_iff.mpr ⟨hκs.contDiffOn, hτs.contDiffOn, fun t _ ↦ ?_⟩
  obtain ⟨e1, e2, e3⟩ := hode (t / lam) (mem_univ _)
  refine ⟨?_, ?_, ?_⟩
  · rw [scaled_comp_deriv2 hκ' hlam t, e1]; field_simp [hlam]
  · calc ((1 / lam) * κ (t / lam)) ^ 2 * (2 * ((1 / lam) * τ (t / lam)) - a₂ / lam)
        = (κ (t / lam) ^ 2 * (2 * τ (t / lam) - a₂)) / lam ^ 3 := by field_simp [hlam]
      _ = a₃ / lam ^ 3 := by rw [e2]
  · rw [scaled_comp_deriv1 hκ' hlam t]
    calc ((1 / lam ^ 2) * deriv κ (t / lam)) ^ 2 +
          (((1 / lam) * κ (t / lam)) ^ 2 - 2 * (a₁ / lam ^ 2)) ^ 2 / 4 +
          ((1 / lam) * κ (t / lam)) ^ 2 * ((1 / lam) * τ (t / lam) - a₂ / lam) ^ 2
        = ((deriv κ (t / lam)) ^ 2 + (κ (t / lam) ^ 2 - 2 * a₁) ^ 2 / 4 +
            κ (t / lam) ^ 2 * (τ (t / lam) - a₂) ^ 2) / lam ^ 4 := by field_simp [hlam]
      _ = (a₄ / lam ^ 2) ^ 2 := by rw [e3]; field_simp [hlam]

/-- **Proposition L1020 (`main.tex:1020-1030`)**: a non-planar bicycle geodesic front track
(`b ≠ 0`) cannot be non-trivially rescaled (`lam > 0`, `lam ≠ 1`) within the bicycle geodesic
family `bikeGeodesicODE`. -/
theorem not_bikeGeodesicODE_scale_of_b_ne_zero {κ τ : ℝ → ℝ} {a b lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1) (hb : b ≠ 0)
    (hode : bikeGeodesicODE κ τ a b univ) :
    ¬ ∃ a' b' : ℝ, bikeGeodesicODE (fun t ↦ (1 / lam) * κ (t / lam))
      (fun t ↦ (1 / lam) * τ (t / lam)) a' b' univ := by
  rintro ⟨a', b', hode'⟩
  let κs : ℝ → ℝ := fun t ↦ (1 / lam) * κ (t / lam)
  let τs : ℝ → ℝ := fun t ↦ (1 / lam) * τ (t / lam)
  have hkr := kirchhoffRodODE_scale hlam_pos.ne'
    ((bikeGeodesicODE_iff_kirchhoffRodODE κ τ a b univ).mp hode)
  obtain ⟨_, _, hks⟩ := kirchhoffRodODE_iff.mp hkr
  obtain ⟨_, _, hbs'⟩ := bikeGeodesicODE_iff.mp hode'
  have hκ_c : Continuous κ := contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hode).1 |>.continuous
  by_cases hconst : ∀ t : ℝ, κ t ^ 2 = κ 0 ^ 2
  · have hconst_κ : ∀ t : ℝ, κ t = κ 0 := by
      by_cases hk0 : κ 0 = 0
      · intro t
        exact (sq_eq_zero_iff.mp (by rw [hconst t, hk0, zero_pow two_ne_zero])).trans hk0.symm
      · have hne : ∀ t : ℝ, κ t ≠ 0 := fun t ht ↦ hk0 (by
          have h1 := hconst t; rw [ht, zero_pow two_ne_zero] at h1; exact sq_eq_zero_iff.mp h1.symm)
        rcases sign_const_of_ne_zero hκ_c hne with hp | hn <;> intro t
        · nlinarith [hconst t, hp t, hp 0]
        · nlinarith [hconst t, hn t, hn 0]
    by_cases hk0 : κ 0 = 0
    · obtain ⟨_, e2, e3⟩ := (bikeGeodesicODE_iff.mp hode).2.2 0 (mem_univ 0)
      rw [hk0, zero_pow two_ne_zero, zero_mul] at e2
      have ha2 : a ^ 2 = 1 := by
        linarith [(mul_eq_zero.mp e2.symm).resolve_left hb]
      have hd0 : deriv κ 0 = 0 := by
        rw [show κ = fun _ ↦ (0 : ℝ) from funext fun s ↦ by rw [hconst_κ s, hk0], deriv_const]
      rw [hd0, hk0, ha2] at e3
      norm_num at e3
      exact hb e3
    · have hconst_s : ∀ t : ℝ, κs t = κs 0 := fun t ↦ by simp [κs, hconst_κ (t / lam)]
      have hk0_s : κs 0 ≠ 0 := by
        simpa [κs] using mul_ne_zero (one_div_ne_zero hlam_pos.ne') hk0
      have hode_abs : bikeGeodesicODE κ τ |a| b univ := by
        obtain ⟨h1, h2, h3⟩ := bikeGeodesicODE_iff.mp hode
        refine bikeGeodesicODE_iff.mpr ⟨h1, h2, fun t ht ↦ ?_⟩
        simpa [sq_abs] using h3 t ht
      have hode_abs' : bikeGeodesicODE κs τs |a'| b' univ := by
        obtain ⟨h1, h2, h3⟩ := bikeGeodesicODE_iff.mp hode'
        refine bikeGeodesicODE_iff.mpr ⟨h1, h2, fun t ht ↦ ?_⟩
        simpa [κs, τs, sq_abs] using h3 t ht
      have hk1 := (cor_range_a_ode (abs_nonneg a) hode_abs hconst_κ hk0).2.1
      have hk1' := (cor_range_a_ode (abs_nonneg a') hode_abs' hconst_s hk0_s).2.1
      dsimp [κs] at hk1'
      rw [mul_pow, zero_div, hk1, mul_one, one_div, inv_pow, inv_eq_one] at hk1'
      exact hlam_ne (by nlinarith [sq_eq_one_iff.mp hk1'])
  · push Not at hconst
    obtain ⟨t₁, ht₁⟩ := hconst
    have ht1s : κs (lam * t₁) ^ 2 ≠ κs 0 ^ 2 := by
      dsimp [κs]; rw [mul_div_cancel_left₀ _ hlam_pos.ne', zero_div]
      intro heq; apply ht₁
      have : (1 / lam) ^ 2 * (κ t₁ ^ 2 - κ 0 ^ 2) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 (one_div_ne_zero hlam_pos.ne'))
      linarith
    have e2_0 := (hks 0 (mem_univ 0)).2.1
    have e2_1 := (hks (lam * t₁) (mem_univ _)).2.1
    have b2_0 := (hbs' 0 (mem_univ 0)).2.1
    have b2_1 := (hbs' (lam * t₁) (mem_univ _)).2.1
    rw [kirchhoffRodParams_def] at e2_0 e2_1
    have hdiff_2 : (κs (lam * t₁) ^ 2 - κs 0 ^ 2) * (b / lam - b') = 0 := by linarith
    have hb'_eq : b' = b / lam := by
      linarith [(mul_eq_zero.mp hdiff_2).resolve_left (sub_ne_zero.mpr ht1s)]
    rw [hb'_eq] at b2_0 b2_1
    have hba'_eq : (b / lam) * (a' ^ 2 - 1) = (b * (a ^ 2 - 1)) / lam ^ 3 := by linarith
    have ha'_eq : a' ^ 2 - 1 = (a ^ 2 - 1) / lam ^ 2 := by
      have h1 := congrArg (· * lam / b) hba'_eq
      field_simp [hlam_pos.ne', hb] at h1 ⊢
      exact h1
    have hc_diff : (1 + a' ^ 2) - (1 + a ^ 2) / lam ^ 2 = 2 * (1 - 1 / lam ^ 2) := by
      field_simp [hlam_pos.ne'] at ha'_eq ⊢
      linarith
    have hc_ne : (1 + a' ^ 2) - (1 + a ^ 2) / lam ^ 2 ≠ 0 := by
      rw [hc_diff]
      intro h0
      have hlam2 : lam ^ 2 = 1 := by field_simp [hlam_pos.ne'] at h0; linarith
      have : lam = 1 := by nlinarith [sq_eq_one_iff.mp hlam2]
      exact hlam_ne this
    have e3_0 := (hks 0 (mem_univ 0)).2.2
    have e3_1 := (hks (lam * t₁) (mem_univ _)).2.2
    have b3_0 := (hbs' 0 (mem_univ 0)).2.2
    have b3_1 := (hbs' (lam * t₁) (mem_univ _)).2.2
    rw [kirchhoffRodParams_def] at e3_0 e3_1
    rw [hb'_eq] at b3_0 b3_1
    have hsub1 : ((1 + a' ^ 2 - κs (lam * t₁) ^ 2) ^ 2 - (1 + a' ^ 2 - κs 0 ^ 2) ^ 2) / 4 -
        (((1 + a ^ 2) / 2 / lam ^ 2 * 2 - κs (lam * t₁) ^ 2) ^ 2 -
          ((1 + a ^ 2) / 2 / lam ^ 2 * 2 - κs 0 ^ 2) ^ 2) / 4 = 0 := by
      linear_combination (b3_1 - b3_0) - (e3_1 - e3_0)
    have hfac : (1 + a' ^ 2 - (1 + a ^ 2) / lam ^ 2) * (κs (lam * t₁) ^ 2 - κs 0 ^ 2) = 0 := by
      linear_combination -2 * hsub1
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact hc_ne h0
    · exact ht1s (sub_eq_zero.mp h0)

/-- **Repaired Proposition `prop:inv` (`main.tex:1036-1047`)**: for `a > 0`, transforming
`(κ, τ)` by torsion shift + reflection + rescaling `lam = a`,
`κ̃(t) = κ(t/a) / a` and `τ̃(t) = -τ(t/a) / a + b / a`, yields a solution of `bikeGeodesicODE`
at the new parameters `(ã, b̃) = (1/a, b/a)`. -/
theorem bikeGeodesicODE_inv_torsionShift {κ τ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (h : bikeGeodesicODE κ τ a b univ) :
    bikeGeodesicODE (fun t ↦ (1 / a) * κ (t / a)) (fun t ↦ -(1 / a) * τ (t / a) + b / a)
      (1 / a) (b / a) univ := by
  obtain ⟨hκ, hτ, hode⟩ := bikeGeodesicODE_iff.mp h
  have hκ' : ContDiff ℝ 2 κ := contDiffOn_univ.mp hκ
  have hτ' : ContDiff ℝ 1 τ := contDiffOn_univ.mp hτ
  have hκs : ContDiff ℝ 2 (fun t ↦ (1 / a) * κ (t / a)) :=
    contDiff_const.mul (hκ'.comp (contDiff_id.div_const a))
  have hτs : ContDiff ℝ 1 (fun t ↦ -(1 / a) * τ (t / a) + b / a) :=
    (contDiff_const.mul (hτ'.comp (contDiff_id.div_const a))).add contDiff_const
  refine bikeGeodesicODE_iff.mpr ⟨hκs.contDiffOn, hτs.contDiffOn, fun t _ ↦ ?_⟩
  obtain ⟨e1, e2, e3⟩ := hode (t / a) (mem_univ _)
  refine ⟨?_, ?_, ?_⟩
  · rw [scaled_comp_deriv2 hκ' ha.ne' t, e1]; field_simp [ha.ne']; ring
  · calc ((1 / a) * κ (t / a)) ^ 2 * (2 * (-(1 / a) * τ (t / a) + b / a) - b / a)
        = -(κ (t / a) ^ 2 * (2 * τ (t / a) - b)) / a ^ 3 := by field_simp [ha.ne']; ring
      _ = (b / a) * ((1 / a) ^ 2 - 1) := by rw [e2]; field_simp [ha.ne']; ring
  · rw [scaled_comp_deriv1 hκ' ha.ne' t]
    have key : (deriv κ (t / a)) ^ 2 + (1 + a ^ 2 - κ (t / a) ^ 2) ^ 2 / 4 +
        κ (t / a) ^ 2 * (τ (t / a) - b) ^ 2 + b * (κ (t / a) ^ 2 * (2 * τ (t / a) - b)) =
        (a ^ 2 + b ^ 2) + b * (b * (a ^ 2 - 1)) := by rw [e3, e2]
    field_simp [ha.ne'] at key ⊢
    linear_combination key

/-- **Companion identity for `prop:inv` (`main.tex:1043`)**: keeping the printed torsion formula
`τ̃(t) = (1/a) τ(t/a) - b/a` produces a solution of `bikeGeodesicODE` at `(1/a, -b/a)`. -/
theorem bikeGeodesicODE_inv_torsionShift_neg_b {κ τ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (h : bikeGeodesicODE κ τ a b univ) :
    bikeGeodesicODE (fun t ↦ (1 / a) * κ (t / a)) (fun t ↦ (1 / a) * τ (t / a) - b / a)
      (1 / a) (-b / a) univ := by
  have h1 := bikeGeodesicODE_inv_torsionShift ha h
  obtain ⟨hκ, _, hode⟩ := bikeGeodesicODE_iff.mp h1
  have hτs : ContDiff ℝ 1 (fun t ↦ (1 / a) * τ (t / a) - b / a) :=
    (contDiff_const.mul ((contDiffOn_univ.mp (bikeGeodesicODE_iff.mp h).2.1).comp
      (contDiff_id.div_const a))).sub contDiff_const
  refine bikeGeodesicODE_iff.mpr ⟨hκ, hτs.contDiffOn, fun t _ ↦ ?_⟩
  obtain ⟨e1, e2, e3⟩ := hode t (mem_univ t)
  refine ⟨?_, ?_, ?_⟩
  · convert e1 using 1; ring
  · convert congrArg Neg.neg e2 using 1 <;> ring
  · linear_combination e3

/-- **Erratum witness for `main.tex:1038-1046` (`prop:inv`)**: starting from the genuine
unit-speed normal bicycle geodesic at `(a = 2, b = 1)`, the printed transform
`(κ̃(t) = κ(t/a)/a, τ̃(t) = τ(t/a)/a - b/a)` fails Equation `eq:geods2` for `(1/a, b/a)` at
`t = 0`. -/
theorem not_verbatim_prop_inv :
    ∃ x : ℝ → EuclideanR3, ∃ v : ℝ → BikeSphere 3, ∃ p r N B : ℝ → EuclideanR3,
      ∃ κ τ : ℝ → ℝ,
      IsNormalBikeHam x (fun t ↦ (v t : EuclideanR3)) p r ∧
      IsUnitSpeedBicyclePath x v ∧ IsBicycleGeodesic x v ∧ IsNonLinearCurve x ∧
      IsSignedFrenetFrame x (deriv x) N B κ τ ∧
      bikeGeodesicODE κ τ 2 1 univ ∧
      ¬ bikeGeodesicODE (fun t ↦ (1 / 2 : ℝ) * κ (t / 2))
        (fun t ↦ (1 / 2 : ℝ) * τ (t / 2) - 1 / 2) (1 / 2) (1 / 2) univ := by
  obtain ⟨x, v, p, r, N, B, κ, τ, hham, hunit, hgeo, hnl, _, _, _, _, hf, hode, _, _, hκ0⟩ :=
    exists_nonLinear_bikeGeodesic_with_params (a := 2) (b := 1) (by norm_num) (by norm_num)
  have hκ0' : κ 0 ^ 2 = 1 := by rw [hκ0]; norm_num
  have h2 := ((bikeGeodesicODE_iff.mp hode).2.2 0 (mem_univ 0)).2.1
  rw [hκ0'] at h2
  have hτ0 : τ 0 = 2 := by linarith
  refine ⟨x, v, p, r, N, B, κ, τ, hham, hunit, hgeo, hnl, hf, hode, fun hbad ↦ ?_⟩
  have h2' := ((bikeGeodesicODE_iff.mp hbad).2.2 0 (mem_univ 0)).2.1
  simp only [zero_div, hτ0] at h2'
  have hsq : ((1 / 2 : ℝ) * κ 0) ^ 2 = 1 / 4 := by rw [mul_pow, hκ0']; norm_num
  rw [hsq] at h2'
  norm_num at h2'

end RescalingAndInvolution

end
end Papers.arxiv_2208_11242
