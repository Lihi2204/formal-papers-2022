module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the behavior of
   multidimensional axisymmetric solutions of the repulsive Euler-Poisson equations",
   arXiv:2201.11099, https://arxiv.org/abs/2201.11099, DOI:
   https://doi.org/10.1016/j.physd.2022.133578. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.PlanarHamiltonian.Quadrature
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Characteristic Planar ODE, First Integrals, and Newtonian Oscillator Conjugation

Foundational characteristic system `G' = F - d F G`, `F' = -F ^ 2 - G` along radial
characteristics of the multidimensional repulsive Euler–Poisson system (`arXiv:2201.11099v2`,
Section 2), exact first integrals (`\eqref{fiRad2}`, `\eqref{fiRad3}`), characteristic radius
invariant `\eqref{rG}`, Newtonian oscillator conjugation `s = (1 - d G) ^ (-1 / d)`, and
Lemma 1 (`\label{P1}`).

The global smooth trajectory flow `charTraj`, Lemma 2 (`\label{P2}`), and Lemma 3 (`\label{P3}`)
are developed in `Papers.«arxiv-2201.11099».Characteristics`.

## Main declarations

* `charVecField`, `IsCharSolOn`, `IsCharSol`.
* `one_sub_mul_G_eq_exp`, `charRadius_eq_exp`, `pow_mul_one_sub_mul_G_eq`,
  `lt_inv_dim_iff_of_isCharSolOn`, `eq_inv_dim_iff_of_isCharSolOn`,
  `gt_inv_dim_iff_of_isCharSolOn`.
* `phaseConst2`, `phaseConstGen`, `phaseConst2_eq_of_isCharSolOn`, `two_mul_sq_eq_phaseConst2`,
  `phaseConstGen_eq_of_isCharSolOn`, `sq_eq_phaseConstGen`.
* `newtonCoord`, `invNewtonCoord`, `newtonPotential`, `newtonForceNeg`, `charEnergy`,
  `hasDerivAt_newtonPotential`, `newton_of_isCharSolOn`, `isCharSolOn_of_newton`,
  `isCharSol_iff_newton`, `charEnergy_eq_of_isCharSolOn`.
* `lt_inv_dim_of_pos_density_profile`, `lt_inv_dim_of_pos_density`.

## Source correspondence

Corresponds to `Radial_EP_5.tex` (`arXiv:2201.11099v2`): Section 2 characteristic ODE system
(`\eqref{GF}`, lines 307–311), first integrals (`\eqref{fiRad2}`, `\eqref{fiRad3}`, lines
318–329), characteristic radius invariant (`\eqref{rG}`, lines 338–341), and Lemma 1
(`\label{P1}`, lines 332–354).

## Formalization Notes

None.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

public section

namespace Papers.arxiv_2201_11099

/-! ### 1. Characteristic Planar ODE and Radius Invariant -/

/-- Autonomous planar vector field `(G, F) ↦ (F - d * F * G, -F ^ 2 - G)` governing `(G, F)` along
radial characteristics of the `d`-dimensional repulsive Euler–Poisson system. -/
def charVecField (d : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 - (d : ℝ) * p.2 * p.1, -p.2 ^ 2 - p.1)

theorem charVecField_def (d : ℕ) (p : ℝ × ℝ) :
    charVecField d p = (p.2 - (d : ℝ) * p.2 * p.1, -p.2 ^ 2 - p.1) := by rfl

@[simp, grind =]
theorem charVecField_fst (d : ℕ) (p : ℝ × ℝ) :
    (charVecField d p).1 = p.2 - (d : ℝ) * p.2 * p.1 := by rfl

@[simp, grind =]
theorem charVecField_snd (d : ℕ) (p : ℝ × ℝ) : (charVecField d p).2 = -p.2 ^ 2 - p.1 := by rfl

@[simp, grind =]
theorem charVecField_zero (d : ℕ) : charVecField d (0, 0) = (0, 0) := by
  ext <;> simp [charVecField]

/-- On the `(G, F)` phase plane, the origin `(0, 0)` is the unique equilibrium of `charVecField d`
in every dimension `d`. -/
@[simp, grind =]
theorem charVecField_eq_zero_iff (d : ℕ) (p : ℝ × ℝ) :
    charVecField d p = (0, 0) ↔ p = (0, 0) := by
  rcases p with ⟨G, F⟩
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, charVecField_zero]⟩
  have h1 : F - (d : ℝ) * F * G = 0 := congrArg Prod.fst h
  have hG : G = -F ^ 2 := by linarith [show -F ^ 2 - G = 0 from congrArg Prod.snd h]
  have hpos : 0 < 1 - (d : ℝ) * G := by
    rw [hG]; linarith [show 0 ≤ (d : ℝ) * F ^ 2 by positivity]
  have hF0 : F = 0 := (mul_eq_zero.mp (by linear_combination h1 : F * (1 - (d : ℝ) * G) = 0))
    |>.resolve_right hpos.ne'
  exact Prod.ext (by rw [hG, hF0]; ring) hF0

theorem contDiff_charVecField (d : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (charVecField d) :=
  (contDiff_snd.sub ((contDiff_const.mul contDiff_snd).mul contDiff_fst)).prodMk
    ((contDiff_snd.pow 2).neg.sub contDiff_fst)

/-- Predicate that `(G, F)` solves the characteristic ODE system `G' = F - d F G`,
`F' = -F ^ 2 - G` within a time set `I ⊆ ℝ`. -/
def IsCharSolOn (d : ℕ) (I : Set ℝ) (G F : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt G (F t - (d : ℝ) * F t * G t) I t ∧
    HasDerivWithinAt F (-F t ^ 2 - G t) I t

theorem isCharSolOn_def (d : ℕ) (I : Set ℝ) (G F : ℝ → ℝ) :
    IsCharSolOn d I G F = (∀ t ∈ I, HasDerivWithinAt G (F t - (d : ℝ) * F t * G t) I t ∧
      HasDerivWithinAt F (-F t ^ 2 - G t) I t) := by rfl

@[simp, grind =]
theorem isCharSolOn_iff (d : ℕ) (I : Set ℝ) (G F : ℝ → ℝ) :
    IsCharSolOn d I G F ↔ ∀ t ∈ I, HasDerivWithinAt G (F t - (d : ℝ) * F t * G t) I t ∧
      HasDerivWithinAt F (-F t ^ 2 - G t) I t := by rfl

theorem IsCharSolOn.mono {d : ℕ} {I J : Set ℝ} {G F : ℝ → ℝ}
    (h : IsCharSolOn d J G F) (hIJ : I ⊆ J) : IsCharSolOn d I G F :=
  fun t ht ↦ ⟨(h t (hIJ ht)).1.mono hIJ, (h t (hIJ ht)).2.mono hIJ⟩

theorem IsCharSolOn.continuousOn_G {d : ℕ} {I : Set ℝ} {G F : ℝ → ℝ}
    (h : IsCharSolOn d I G F) : ContinuousOn G I := fun t ht ↦ (h t ht).1.continuousWithinAt

theorem IsCharSolOn.continuousOn_F {d : ℕ} {I : Set ℝ} {G F : ℝ → ℝ}
    (h : IsCharSolOn d I G F) : ContinuousOn F I := fun t ht ↦ (h t ht).2.continuousWithinAt

/-- Predicate that `(G, F)` solves the characteristic ODE system `G' = F - d F G`,
`F' = -F ^ 2 - G` globally on all of `ℝ`. -/
def IsCharSol (d : ℕ) (G F : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt G (F t - (d : ℝ) * F t * G t) t ∧ HasDerivAt F (-F t ^ 2 - G t) t

theorem isCharSol_def (d : ℕ) (G F : ℝ → ℝ) :
    IsCharSol d G F =
      (∀ t, HasDerivAt G (F t - (d : ℝ) * F t * G t) t ∧ HasDerivAt F (-F t ^ 2 - G t) t) := by rfl

@[simp, grind =]
theorem isCharSol_iff (d : ℕ) (G F : ℝ → ℝ) :
    IsCharSol d G F ↔
      ∀ t, HasDerivAt G (F t - (d : ℝ) * F t * G t) t ∧ HasDerivAt F (-F t ^ 2 - G t) t := by rfl

theorem IsCharSol.isCharSolOn {d : ℕ} {G F : ℝ → ℝ} (h : IsCharSol d G F) (I : Set ℝ) :
    IsCharSolOn d I G F := fun t _ ↦ ⟨(h t).1.hasDerivWithinAt, (h t).2.hasDerivWithinAt⟩

@[grind =]
theorem isCharSolOn_univ_iff (d : ℕ) (G F : ℝ → ℝ) :
    IsCharSolOn d univ G F ↔ IsCharSol d G F := by simp [IsCharSolOn, IsCharSol]

theorem IsCharSol.continuous_G {d : ℕ} {G F : ℝ → ℝ} (h : IsCharSol d G F) : Continuous G :=
  continuous_iff_continuousAt.mpr fun t ↦ (h t).1.continuousAt

theorem IsCharSol.continuous_F {d : ℕ} {G F : ℝ → ℝ} (h : IsCharSol d G F) : Continuous F :=
  continuous_iff_continuousAt.mpr fun t ↦ (h t).2.continuousAt

theorem IsCharSol.comp_add {d : ℕ} {G F : ℝ → ℝ} (h : IsCharSol d G F) (s : ℝ) :
    IsCharSol d (fun t ↦ G (t + s)) (fun t ↦ F (t + s)) := fun t ↦ by
  have htr : HasDerivAt (fun u ↦ u + s) 1 t := (hasDerivAt_id t).add_const s
  exact ⟨((h (t + s)).1.comp t htr).congr_deriv (mul_one _),
    ((h (t + s)).2.comp t htr).congr_deriv (mul_one _)⟩

/-- Time-reversal symmetry `(G(-t), -F(-t))` of the characteristic ODE system, reflecting phase
curves across the axis `F = 0`. -/
theorem IsCharSol.reflect {d : ℕ} {G F : ℝ → ℝ} (h : IsCharSol d G F) :
    IsCharSol d (fun t ↦ G (-t)) (fun t ↦ -F (-t)) := fun t ↦
  ⟨((h (-t)).1.comp t (hasDerivAt_neg t)).congr_deriv (by ring),
    (((h (-t)).2.comp t (hasDerivAt_neg t)).fun_neg).congr_deriv (by ring)⟩

private lemma eq_of_continuousOn_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (uIcc a b))
    (hd : ∀ s ∈ Ioo (min a b) (max a b), HasDerivAt f 0 s) : f b = f a := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [uIcc_of_le hlt.le] at hc; rw [min_eq_left hlt.le, max_eq_right hlt.le] at hd
    obtain ⟨_, _, hξ⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hc hd
    linarith [(div_eq_zero_iff.mp hξ.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]
  · rfl
  · rw [uIcc_of_ge hgt.le] at hc; rw [min_eq_right hgt.le, max_eq_left hgt.le] at hd
    obtain ⟨_, _, hξ⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hgt hc hd
    linarith [(div_eq_zero_iff.mp hξ.symm).resolve_right (sub_ne_zero.mpr hgt.ne')]

private lemma linear_damping_exp_eq {I : Set ℝ} (hI : Convex ℝ I) {y f : ℝ → ℝ} {c t₀ t : ℝ}
    (hy_cont : ContinuousOn y I) (hf_cont : ContinuousOn f I)
    (hy_deriv : ∀ s ∈ Ioo (min t₀ t) (max t₀ t), HasDerivAt y (-c * f s * y s) s)
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    y t = y t₀ * Real.exp (-c * ∫ s in t₀..t, f s) := by
  have hsub : uIcc t₀ t ⊆ I := hI.ordConnected.uIcc_subset ht₀ ht
  let a := min t₀ t; let b := max t₀ t
  have hf_Icc : ContinuousOn f (Icc a b) := hf_cont.mono hsub
  let g : ℝ → ℝ := fun s ↦ f (projIcc a b min_le_max s)
  have hg_cont : Continuous g :=
    hf_Icc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (projIcc a b min_le_max s).2
  have hg_eq : ∀ s ∈ uIcc t₀ t, g s = f s := fun s hs ↦ by
    dsimp [g]; rw [projIcc_of_mem min_le_max hs]
  let P : ℝ → ℝ := fun s ↦ ∫ τ in t₀..s, g τ
  have hP_cont : Continuous P :=
    intervalIntegral.continuous_primitive (fun u v ↦ hg_cont.intervalIntegrable u v) t₀
  let Φ : ℝ → ℝ := fun s ↦ y s * Real.exp (c * P s)
  have hΦ_cont : ContinuousOn Φ (uIcc t₀ t) :=
    (hy_cont.mono hsub).mul (Real.continuous_exp.comp (continuous_const.mul hP_cont)).continuousOn
  have hΦ_deriv : ∀ s ∈ Ioo (min t₀ t) (max t₀ t), HasDerivAt Φ 0 s := fun s hs ↦ by
    have hP_d : HasDerivAt P (f s) s := by
      rw [← hg_eq s (Ioo_subset_Icc_self hs)]
      exact intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable t₀ s)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hg_cont.continuousAt
    exact ((hy_deriv s hs).mul (hP_d.const_mul c).exp).congr_deriv (by ring)
  have heq : Φ t = y t₀ :=
    (eq_of_continuousOn_hasDerivAt_zero hΦ_cont hΦ_deriv).trans (by simp [Φ, P])
  have hint_eq : (∫ s in t₀..t, g s) = ∫ s in t₀..t, f s :=
    intervalIntegral.integral_congr fun s hs ↦ hg_eq s hs
  calc y t = Φ t * Real.exp (-(c * P t)) := by
        dsimp only [Φ]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = y t₀ * Real.exp (-c * ∫ s in t₀..t, f s) := by rw [heq, neg_mul, ← hint_eq]

private lemma mem_nhds_of_convex_Ioo {I : Set ℝ} (hI : Convex ℝ I) {t₀ t s : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hs : s ∈ Ioo (min t₀ t) (max t₀ t)) : I ∈ 𝓝 s :=
  Filter.mem_of_superset (Icc_mem_nhds hs.1 hs.2) (hI.ordConnected.uIcc_subset ht₀ ht)

/-- Exponential evolution of `1 - d * G t` along any characteristic solution on a convex interval
`I`. -/
theorem one_sub_mul_G_eq_exp {d : ℕ} {I : Set ℝ} (hI : Convex ℝ I) {G F : ℝ → ℝ}
    (hsol : IsCharSolOn d I G F) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    1 - (d : ℝ) * G t = (1 - (d : ℝ) * G t₀) * Real.exp (-(d : ℝ) * ∫ s in t₀..t, F s) := by
  refine linear_damping_exp_eq hI
    (continuousOn_const.sub (continuousOn_const.mul hsol.continuousOn_G))
    hsol.continuousOn_F (fun s hs ↦ ?_) ht₀ ht
  have hsI : s ∈ I := hI.ordConnected.uIcc_subset ht₀ ht (Ioo_subset_Icc_self hs)
  have hGs := (hsol s hsI).1.hasDerivAt (mem_nhds_of_convex_Ioo hI ht₀ ht hs)
  exact ((hasDerivAt_const s (1 : ℝ)).fun_sub (hGs.const_mul (d : ℝ))).congr_deriv
    (by dsimp; ring)

/-- Exponential evolution of the characteristic radius `r'(t) = F(t) r(t)` on a convex interval
`I`. -/
theorem charRadius_eq_exp {I : Set ℝ} (hI : Convex ℝ I) {r F : ℝ → ℝ}
    (hr : ∀ t ∈ I, HasDerivWithinAt r (F t * r t) I t) (hF : ContinuousOn F I)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    r t = r t₀ * Real.exp (∫ s in t₀..t, F s) := by
  simpa using linear_damping_exp_eq (c := -1) hI (fun s hs ↦ (hr s hs).continuousWithinAt) hF
    (fun s hs ↦ ((hr s (hI.ordConnected.uIcc_subset ht₀ ht (Ioo_subset_Icc_self hs))).hasDerivAt
      (mem_nhds_of_convex_Ioo hI ht₀ ht hs)).congr_deriv (by ring)) ht₀ ht

/-- Conservation of the characteristic invariant `r(t) ^ d * (1 - d * G(t))` along any radial
characteristic `r'(t) = F(t) * r(t)` coupled to `(G, F)` on a convex interval `I`. -/
theorem pow_mul_one_sub_mul_G_eq {d : ℕ} {I : Set ℝ} (hI : Convex ℝ I) {G F r : ℝ → ℝ}
    (hsol : IsCharSolOn d I G F) (hr : ∀ t ∈ I, HasDerivWithinAt r (F t * r t) I t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    r t ^ d * (1 - (d : ℝ) * G t) = r t₀ ^ d * (1 - (d : ℝ) * G t₀) := by
  rw [charRadius_eq_exp hI hr hsol.continuousOn_F ht₀ ht, one_sub_mul_G_eq_exp hI hsol ht₀ ht,
    mul_pow, ← Real.exp_nat_mul]
  calc r t₀ ^ d * Real.exp ((d : ℝ) * ∫ s in t₀..t, F s) *
        ((1 - (d : ℝ) * G t₀) * Real.exp (-(d : ℝ) * ∫ s in t₀..t, F s))
      = r t₀ ^ d * (1 - (d : ℝ) * G t₀) *
          (Real.exp ((d : ℝ) * ∫ s in t₀..t, F s) *
            Real.exp (-(d : ℝ) * ∫ s in t₀..t, F s)) := by ring
    _ = r t₀ ^ d * (1 - (d : ℝ) * G t₀) := by
        rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

/-- Strict separation of the subcritical half-plane `G < 1 / d` along `IsCharSolOn` on any convex
time set `I` for `1 ≤ d`. -/
theorem lt_inv_dim_iff_of_isCharSolOn {d : ℕ} (hd : 1 ≤ d) {I : Set ℝ} (hI : Convex ℝ I)
    {G F : ℝ → ℝ} (hsol : IsCharSolOn d I G F) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    G t < 1 / (d : ℝ) ↔ G t₀ < 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h1 : ∀ x : ℝ, x < 1 / (d : ℝ) ↔ 0 < 1 - (d : ℝ) * x := fun x ↦ by
    rw [lt_div_iff₀ hd_pos, mul_comm, sub_pos]
  rw [h1, h1, one_sub_mul_G_eq_exp hI hsol ht₀ ht, mul_pos_iff_of_pos_right (Real.exp_pos _)]

/-- Invariance of the critical line `G = 1 / d` along `IsCharSolOn` on any convex time set `I` for
`1 ≤ d`. -/
theorem eq_inv_dim_iff_of_isCharSolOn {d : ℕ} (hd : 1 ≤ d) {I : Set ℝ} (hI : Convex ℝ I)
    {G F : ℝ → ℝ} (hsol : IsCharSolOn d I G F) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    G t = 1 / (d : ℝ) ↔ G t₀ = 1 / (d : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∀ x : ℝ, x = 1 / (d : ℝ) ↔ 1 - (d : ℝ) * x = 0 := fun x ↦ by
    rw [eq_div_iff hd_ne, mul_comm, sub_eq_zero, eq_comm]
  rw [h1, h1, one_sub_mul_G_eq_exp hI hsol ht₀ ht, mul_eq_zero, or_iff_left (Real.exp_pos _).ne']

/-- Strict separation of the supercritical half-plane `1 / d < G` along `IsCharSolOn` on any convex
time set `I` for `1 ≤ d`. -/
theorem gt_inv_dim_iff_of_isCharSolOn {d : ℕ} (hd : 1 ≤ d) {I : Set ℝ} (hI : Convex ℝ I)
    {G F : ℝ → ℝ} (hsol : IsCharSolOn d I G F) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    1 / (d : ℝ) < G t ↔ 1 / (d : ℝ) < G t₀ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h1 : ∀ x : ℝ, 1 / (d : ℝ) < x ↔ 1 - (d : ℝ) * x < 0 := fun x ↦ by
    rw [div_lt_iff₀ hd_pos, mul_comm, sub_neg]
  rw [h1, h1, one_sub_mul_G_eq_exp hI hsol ht₀ ht]
  have hexp := Real.exp_pos (-(d : ℝ) * ∫ s in t₀..t, F s)
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos h hexp⟩

/-! ### 2. Exact Phase-Plane First Integrals -/

/-- Exact phase-plane integration constant `C₂ = (1 + 2 F₀ ^ 2) / (2 G₀ - 1) - log |1 - 2 G₀|`
in spatial dimension `d = 2`. -/
noncomputable def phaseConst2 (G₀ F₀ : ℝ) : ℝ :=
  (1 + 2 * F₀ ^ 2) / (2 * G₀ - 1) - Real.log |1 - 2 * G₀|

theorem phaseConst2_def (G₀ F₀ : ℝ) :
    phaseConst2 G₀ F₀ = (1 + 2 * F₀ ^ 2) / (2 * G₀ - 1) - Real.log |1 - 2 * G₀| := by rfl

@[simp, grind =]
theorem phaseConst2_zero : phaseConst2 0 0 = -1 := by norm_num [phaseConst2]

@[simp, grind =]
theorem phaseConst2_neg_snd (G₀ F₀ : ℝ) : phaseConst2 G₀ (-F₀) = phaseConst2 G₀ F₀ := by
  simp [phaseConst2]

/-- Conservation of `phaseConst2` along any `2`-dimensional characteristic trajectory on a convex
interval `I` away from the critical line `G = 1 / 2`. -/
theorem phaseConst2_eq_of_isCharSolOn {I : Set ℝ} (hI : Convex ℝ I) {G F : ℝ → ℝ}
    (hsol : IsCharSolOn 2 I G F) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    (hne : G t₀ ≠ 1 / 2) :
    phaseConst2 (G t) (F t) = phaseConst2 (G t₀) (F t₀) := by
  have hne_all : ∀ s ∈ I, 2 * G s - 1 ≠ 0 := fun s hs h0 ↦ by
    have hGs : G s = (1 : ℝ) / 2 := by linarith
    have := (eq_inv_dim_iff_of_isCharSolOn (d := 2) (by omega) hI hsol ht₀ hs).mp
      (by norm_num at hGs ⊢; exact hGs)
    exact hne (by norm_num at this ⊢; exact this)
  have hsub : uIcc t₀ t ⊆ I := hI.ordConnected.uIcc_subset ht₀ ht
  let Φ : ℝ → ℝ := fun s ↦ phaseConst2 (G s) (F s)
  have hΦ_cont : ContinuousOn Φ (uIcc t₀ t) := by
    have hG := hsol.continuousOn_G.mono hsub; have hF := hsol.continuousOn_F.mono hsub
    have hu : ContinuousOn (fun s ↦ 2 * G s - 1) (uIcc t₀ t) :=
      (continuousOn_const.mul hG).sub continuousOn_const
    have hlog : ContinuousOn (fun s ↦ Real.log |1 - 2 * G s|) (uIcc t₀ t) :=
      ((continuousOn_const.sub (continuousOn_const.mul hG)).abs).log fun s hs ↦
        abs_ne_zero.mpr fun h0 : 1 - 2 * G s = 0 ↦ hne_all s (hsub hs) (by linarith)
    exact ((continuousOn_const.add (continuousOn_const.mul (hF.pow 2))).div hu
      fun s hs ↦ hne_all s (hsub hs)).sub hlog
  have hΦ_deriv : ∀ s ∈ Ioo (min t₀ t) (max t₀ t), HasDerivAt Φ 0 s := fun s hs ↦ by
    have hsI : s ∈ I := hsub (Ioo_subset_Icc_self hs)
    have hnhds := mem_nhds_of_convex_Ioo hI ht₀ ht hs
    have hGd : HasDerivAt G (F s - 2 * F s * G s) s := by
      simpa using (hsol s hsI).1.hasDerivAt hnhds
    have hFd : HasDerivAt F (-F s ^ 2 - G s) s := (hsol s hsI).2.hasDerivAt hnhds
    have hu_ne : 2 * G s - 1 ≠ 0 := hne_all s hsI
    have h1_ne : 1 - 2 * G s ≠ 0 := fun h0 ↦ hu_ne (by linarith)
    have hnum : HasDerivAt (fun τ ↦ 1 + 2 * F τ ^ 2) (4 * F s * (-F s ^ 2 - G s)) s :=
      (((hFd.pow 2).const_mul 2).const_add 1).congr_deriv (by ring)
    have hden : HasDerivAt (fun τ ↦ 2 * G τ - 1) (2 * (F s - 2 * F s * G s)) s :=
      ((hGd.const_mul 2).sub_const 1).congr_deriv (by ring)
    have hlog : HasDerivAt (fun τ ↦ Real.log |1 - 2 * G τ|) (-2 * F s) s := by
      have h1 : (fun τ ↦ Real.log |1 - 2 * G τ|) = (fun τ ↦ Real.log (1 - 2 * G τ)) :=
        funext fun _ ↦ Real.log_abs _
      rw [h1]
      exact (((hasDerivAt_const s (1 : ℝ)).fun_sub (hGd.const_mul 2)).log h1_ne).congr_deriv
        (by field_simp [h1_ne]; ring)
    refine ((hnum.fun_div hden hu_ne).fun_sub hlog).congr_deriv ?_
    rw [div_sub' (pow_ne_zero 2 hu_ne), div_eq_zero_iff]
    left; ring
  exact eq_of_continuousOn_hasDerivAt_zero hΦ_cont hΦ_deriv

/-- Exact `d = 2` phase-plane relation `2 F(t) ^ 2 = (2 G(t) - 1) log |1 - 2 G(t)| + C₂ (2 G(t) - 1)
- 1` along any characteristic solution away from `G = 1 / 2`. -/
theorem two_mul_sq_eq_phaseConst2 {I : Set ℝ} (hI : Convex ℝ I) {G F : ℝ → ℝ}
    (hsol : IsCharSolOn 2 I G F) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    (hne : G t₀ ≠ 1 / 2) :
    2 * F t ^ 2 = (2 * G t - 1) * Real.log |1 - 2 * G t| +
      phaseConst2 (G t₀) (F t₀) * (2 * G t - 1) - 1 := by
  have heq := phaseConst2_eq_of_isCharSolOn hI hsol ht₀ ht hne
  have hne_t : 2 * G t - 1 ≠ 0 := fun h0 ↦ by
    have hGt : G t = (1 : ℝ) / 2 := by linarith
    have := (eq_inv_dim_iff_of_isCharSolOn (d := 2) (by omega) hI hsol ht₀ ht).mp
      (by norm_num at hGt ⊢; exact hGt)
    exact hne (by norm_num at this ⊢; exact this)
  rw [← heq, phaseConst2_def]; field_simp [hne_t]; ring

/-- Exact phase-plane integration constant
`C_d = (1 - 2 G₀ + (d - 2) F₀ ^ 2) / ((d - 2) |1 - d G₀| ^ (2 / d))` for `d ≠ 2`. -/
noncomputable def phaseConstGen (d : ℕ) (G₀ F₀ : ℝ) : ℝ :=
  (1 - 2 * G₀ + ((d : ℝ) - 2) * F₀ ^ 2) /
    (((d : ℝ) - 2) * |1 - (d : ℝ) * G₀| ^ (2 / (d : ℝ)))

theorem phaseConstGen_def (d : ℕ) (G₀ F₀ : ℝ) :
    phaseConstGen d G₀ F₀ = (1 - 2 * G₀ + ((d : ℝ) - 2) * F₀ ^ 2) /
      (((d : ℝ) - 2) * |1 - (d : ℝ) * G₀| ^ (2 / (d : ℝ))) := by rfl

@[simp, grind =]
theorem phaseConstGen_zero (d : ℕ) : phaseConstGen d 0 0 = 1 / ((d : ℝ) - 2) := by
  simp [phaseConstGen]

@[simp, grind =]
theorem phaseConstGen_neg_snd (d : ℕ) (G₀ F₀ : ℝ) :
    phaseConstGen d G₀ (-F₀) = phaseConstGen d G₀ F₀ := by simp [phaseConstGen]

/-- Conservation of `phaseConstGen d` along any characteristic trajectory in dimension `1 ≤ d`
on a convex interval `I`. -/
theorem phaseConstGen_eq_of_isCharSolOn {d : ℕ} (hd : 1 ≤ d) {I : Set ℝ}
    (hI : Convex ℝ I) {G F : ℝ → ℝ} (hsol : IsCharSolOn d I G F)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    phaseConstGen d (G t) (F t) = phaseConstGen d (G t₀) (F t₀) := by
  let N : ℝ → ℝ := fun s ↦ 1 - 2 * G s + ((d : ℝ) - 2) * F s ^ 2
  have hN_exp : N t = N t₀ * Real.exp (-2 * ∫ s in t₀..t, F s) := by
    refine linear_damping_exp_eq hI
      ((continuousOn_const.sub (continuousOn_const.mul hsol.continuousOn_G)).add
        (continuousOn_const.mul (hsol.continuousOn_F.pow 2)))
      hsol.continuousOn_F (fun s hs ↦ ?_) ht₀ ht
    have hsI : s ∈ I := hI.ordConnected.uIcc_subset ht₀ ht (Ioo_subset_Icc_self hs)
    have hnhds := mem_nhds_of_convex_Ioo hI ht₀ ht hs
    exact (((hasDerivAt_const s (1 : ℝ)).fun_sub
      (((hsol s hsI).1.hasDerivAt hnhds).const_mul 2)).fun_add
      ((((hsol s hsI).2.hasDerivAt hnhds).pow 2).const_mul ((d : ℝ) - 2))).congr_deriv (by ring)
  have hG_exp := one_sub_mul_G_eq_exp hI hsol ht₀ ht
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have habs_rpow : |1 - (d : ℝ) * G t| ^ (2 / (d : ℝ)) =
      |1 - (d : ℝ) * G t₀| ^ (2 / (d : ℝ)) * Real.exp (-2 * ∫ s in t₀..t, F s) := by
    rw [hG_exp, abs_mul, abs_of_pos (Real.exp_pos _),
      Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; field_simp [hd_ne]
  rw [phaseConstGen_def, phaseConstGen_def]
  change N t / (((d : ℝ) - 2) * |1 - (d : ℝ) * G t| ^ (2 / (d : ℝ))) =
    N t₀ / (((d : ℝ) - 2) * |1 - (d : ℝ) * G t₀| ^ (2 / (d : ℝ)))
  rw [hN_exp, habs_rpow, show ((d : ℝ) - 2) * (|1 - (d : ℝ) * G t₀| ^ (2 / (d : ℝ)) *
      Real.exp (-2 * ∫ s in t₀..t, F s)) =
    (((d : ℝ) - 2) * |1 - (d : ℝ) * G t₀| ^ (2 / (d : ℝ))) *
      Real.exp (-2 * ∫ s in t₀..t, F s) by ring]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

/-- Exact general-dimension (`1 ≤ d`, `d ≠ 2`) phase-plane relation
`F(t) ^ 2 = (2 G(t) - 1) / (d - 2) + C_d |1 - d G(t)| ^ (2 / d)` along any characteristic solution
away from `G = 1 / d`. -/
theorem sq_eq_phaseConstGen {d : ℕ} (hd : 1 ≤ d) (hd2 : d ≠ 2) {I : Set ℝ}
    (hI : Convex ℝ I) {G F : ℝ → ℝ} (hsol : IsCharSolOn d I G F)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hne : G t₀ ≠ 1 / (d : ℝ)) :
    F t ^ 2 = (2 * G t - 1) / ((d : ℝ) - 2) +
      phaseConstGen d (G t₀) (F t₀) * |1 - (d : ℝ) * G t| ^ (2 / (d : ℝ)) := by
  have heq := phaseConstGen_eq_of_isCharSolOn hd hI hsol ht₀ ht
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2_ne : (d : ℝ) - 2 ≠ 0 := fun h0 ↦ hd2 (by exact_mod_cast (by linarith : (d : ℝ) = 2))
  have hGt_ne : 1 - (d : ℝ) * G t ≠ 0 := fun h0 ↦
    hne ((eq_inv_dim_iff_of_isCharSolOn hd hI hsol ht₀ ht).mp (by field_simp [hd_ne]; linarith))
  set w := |1 - (d : ℝ) * G t| ^ (2 / (d : ℝ))
  have hw_ne : w ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hGt_ne) _).ne'
  rw [← heq, phaseConstGen_def]
  change F t ^ 2 = (2 * G t - 1) / ((d : ℝ) - 2) +
    ((1 - 2 * G t + ((d : ℝ) - 2) * F t ^ 2) / (((d : ℝ) - 2) * w)) * w
  field_simp [hd2_ne, hw_ne]; ring

/-! ### 3. Newtonian Oscillator Conjugation and Potential Well -/

/-- Newtonian spatial coordinate `s = (1 - d * G) ^ (-1 / d)` conjugating `{G < 1 / d}` onto
`(0, ∞)`. -/
noncomputable def newtonCoord (d : ℕ) (G : ℝ) : ℝ := (1 - (d : ℝ) * G) ^ (-1 / (d : ℝ))

theorem newtonCoord_def (d : ℕ) (G : ℝ) :
    newtonCoord d G = (1 - (d : ℝ) * G) ^ (-1 / (d : ℝ)) := by rfl

@[simp, grind =]
theorem newtonCoord_zero (d : ℕ) : newtonCoord d 0 = 1 := by simp [newtonCoord]

/-- Inverse coordinate map `G = (1 - s ^ (-d)) / d` sending `s ∈ (0, ∞)` onto `(-∞, 1 / d)`. -/
noncomputable def invNewtonCoord (d : ℕ) (s : ℝ) : ℝ := (1 - s ^ (-(d : ℤ))) / (d : ℝ)

theorem invNewtonCoord_def (d : ℕ) (s : ℝ) :
    invNewtonCoord d s = (1 - s ^ (-(d : ℤ))) / (d : ℝ) := by rfl

@[simp, grind =]
theorem invNewtonCoord_one (d : ℕ) : invNewtonCoord d 1 = 0 := by simp [invNewtonCoord]

private lemma one_sub_mul_pos_iff {d : ℕ} (hd : 1 ≤ d) {G : ℝ} :
    0 < 1 - (d : ℝ) * G ↔ G < 1 / (d : ℝ) := by
  rw [lt_div_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm, sub_pos]

theorem newtonCoord_pos {d : ℕ} (hd : 1 ≤ d) {G : ℝ} (hG : G < 1 / (d : ℝ)) :
    0 < newtonCoord d G := Real.rpow_pos_of_pos ((one_sub_mul_pos_iff hd).mpr hG) _

theorem invNewtonCoord_lt_inv_dim {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    invNewtonCoord d s < 1 / (d : ℝ) := by
  rw [invNewtonCoord_def, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (by omega))]
  linarith [zpow_pos hs (-(d : ℤ))]

@[grind =]
theorem invNewtonCoord_newtonCoord {d : ℕ} (hd : 1 ≤ d) {G : ℝ} (hG : G < 1 / (d : ℝ)) :
    invNewtonCoord d (newtonCoord d G) = G := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpos : 0 < 1 - (d : ℝ) * G := (one_sub_mul_pos_iff hd).mpr hG
  rw [invNewtonCoord_def, newtonCoord_def, ← Real.rpow_intCast, ← Real.rpow_mul hpos.le,
    show (-1 / (d : ℝ)) * ((-(d : ℤ) : ℤ) : ℝ) = 1 by push_cast; field_simp [hd_ne], Real.rpow_one]
  field_simp [hd_ne]; ring

@[simp, grind =]
theorem newtonCoord_invNewtonCoord {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    newtonCoord d (invNewtonCoord d s) = s := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [newtonCoord_def, invNewtonCoord_def,
    show 1 - (d : ℝ) * ((1 - s ^ (-(d : ℤ))) / (d : ℝ)) = s ^ (-(d : ℤ)) by
      field_simp [hd_ne]; ring,
    ← Real.rpow_intCast, ← Real.rpow_mul hs.le,
    show ((-(d : ℤ) : ℤ) : ℝ) * (-1 / (d : ℝ)) = 1 by push_cast; field_simp [hd_ne], Real.rpow_one]

theorem strictMonoOn_newtonCoord {d : ℕ} (hd : 1 ≤ d) :
    StrictMonoOn (newtonCoord d) {G : ℝ | G < 1 / (d : ℝ)} := fun _ hG₁ _ hG₂ hlt ↦
  Real.rpow_lt_rpow_of_neg ((one_sub_mul_pos_iff hd).mpr hG₂)
    (by have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); nlinarith)
    (div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))

theorem strictMonoOn_invNewtonCoord {d : ℕ} (hd : 1 ≤ d) :
    StrictMonoOn (invNewtonCoord d) (Ioi 0) := fun s₁ hs₁ s₂ _ hlt ↦ by
  rw [invNewtonCoord_def, invNewtonCoord_def,
    div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (by omega))]
  have hz : s₂ ^ (-(d : ℤ)) < s₁ ^ (-(d : ℤ)) := by
    simp only [zpow_neg, zpow_natCast]
    exact inv_strictAnti₀ (pow_pos hs₁ d) (pow_lt_pow_left₀ hlt hs₁.le (by omega))
  linarith

theorem newtonCoord_lt_one_iff {d : ℕ} (hd : 1 ≤ d) {G : ℝ} (hG : G < 1 / (d : ℝ)) :
    newtonCoord d G < 1 ↔ G < 0 := by
  rw [← newtonCoord_zero d]
  have h0 : (0 : ℝ) < 1 / (d : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))
  exact (strictMonoOn_newtonCoord hd).lt_iff_lt hG h0

theorem one_lt_newtonCoord_iff {d : ℕ} (hd : 1 ≤ d) {G : ℝ} (hG : G < 1 / (d : ℝ)) :
    1 < newtonCoord d G ↔ 0 < G := by
  rw [← newtonCoord_zero d]
  have h0 : (0 : ℝ) < 1 / (d : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))
  exact (strictMonoOn_newtonCoord hd).lt_iff_lt h0 hG

/-- Conservative potential `newtonPotential d s` on `(0, ∞)` for the conjugated oscillator
`s'' + (newtonPotential d)'(s) = 0`, normalized so `newtonPotential d 1 = 0`. -/
noncomputable def newtonPotential (d : ℕ) (s : ℝ) : ℝ :=
  if d = 2 then (s ^ 2 - 1) / 4 - (1 / 2) * Real.log s
  else (s ^ 2 - 1) / (2 * (d : ℝ)) + (s ^ (2 - (d : ℤ)) - 1) / ((d : ℝ) * ((d : ℝ) - 2))

theorem newtonPotential_def (d : ℕ) (s : ℝ) :
    newtonPotential d s =
      if d = 2 then (s ^ 2 - 1) / 4 - (1 / 2) * Real.log s
      else (s ^ 2 - 1) / (2 * (d : ℝ)) + (s ^ (2 - (d : ℤ)) - 1) / ((d : ℝ) * ((d : ℝ) - 2)) := by
  rfl

theorem newtonPotential_two (s : ℝ) :
    newtonPotential 2 s = (s ^ 2 - 1) / 4 - (1 / 2) * Real.log s := by rfl

theorem newtonPotential_of_ne_two {d : ℕ} (hd2 : d ≠ 2) (s : ℝ) :
    newtonPotential d s =
      (s ^ 2 - 1) / (2 * (d : ℝ)) + (s ^ (2 - (d : ℤ)) - 1) / ((d : ℝ) * ((d : ℝ) - 2)) := by
  simp [newtonPotential, hd2]

@[simp, grind =]
theorem newtonPotential_one (d : ℕ) : newtonPotential d 1 = 0 := by
  by_cases hd2 : d = 2 <;> simp [newtonPotential, hd2]

/-- Restoring force `(s - s ^ (1 - d)) / d = (newtonPotential d)'(s)`, holding uniformly across all
dimensions `1 ≤ d` (including `d = 2`). -/
noncomputable def newtonForceNeg (d : ℕ) (s : ℝ) : ℝ := (s - s ^ (1 - (d : ℤ))) / (d : ℝ)

theorem newtonForceNeg_def (d : ℕ) (s : ℝ) :
    newtonForceNeg d s = (s - s ^ (1 - (d : ℤ))) / (d : ℝ) := by rfl

@[simp, grind =]
theorem newtonForceNeg_one (d : ℕ) : newtonForceNeg d 1 = 0 := by simp [newtonForceNeg]

/-- Uniform derivative `HasDerivAt (newtonPotential d) (newtonForceNeg d s) s` for all `1 ≤ d`
and `0 < s`. -/
theorem hasDerivAt_newtonPotential {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (newtonPotential d) (newtonForceNeg d s) s := by
  by_cases hd2 : d = 2
  · subst hd2
    have h1 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 1) / 4) (2 * s / 4) s :=
      (((hasDerivAt_pow 2 s).sub_const 1).div_const 4).congr_deriv (by ring)
    refine (h1.fun_sub ((Real.hasDerivAt_log hs.ne').const_mul (1 / 2))).congr_deriv ?_
    rw [newtonForceNeg_def]; norm_num; ring
  · have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd2_ne : (d : ℝ) - 2 ≠ 0 := fun h0 ↦ hd2 (by exact_mod_cast (by linarith : (d : ℝ) = 2))
    rw [show newtonPotential d = fun x ↦ (x ^ 2 - 1) / (2 * (d : ℝ)) +
      (x ^ (2 - (d : ℤ)) - 1) / ((d : ℝ) * ((d : ℝ) - 2)) from
        funext (newtonPotential_of_ne_two hd2)]
    have h1 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 1) / (2 * (d : ℝ))) (s / (d : ℝ)) s :=
      (((hasDerivAt_pow 2 s).sub_const 1).div_const (2 * (d : ℝ))).congr_deriv
        (by field_simp [hd_ne]; ring)
    have hz := ((hasDerivAt_zpow (2 - (d : ℤ)) s (Or.inl hs.ne')).sub_const 1).div_const
      ((d : ℝ) * ((d : ℝ) - 2))
    refine (h1.fun_add hz).congr_deriv ?_
    rw [newtonForceNeg_def, show (2 - (d : ℤ) - 1 : ℤ) = 1 - (d : ℤ) by omega]
    push_cast; field_simp [hd_ne, hd2_ne]; ring

theorem continuousOn_newtonPotential {d : ℕ} (hd : 1 ≤ d) :
    ContinuousOn (newtonPotential d) (Ioi 0) :=
  fun _ hs ↦ (hasDerivAt_newtonPotential hd hs).continuousAt.continuousWithinAt

theorem newtonForceNeg_neg_of_lt_one {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    newtonForceNeg d s < 0 := by
  rw [newtonForceNeg_def, div_neg_iff]
  right; refine ⟨?_, Nat.cast_pos.mpr (by omega)⟩
  rw [show s - s ^ (1 - (d : ℤ)) = s ^ (1 - (d : ℤ)) * (s ^ d - 1) by
    rw [mul_sub, mul_one, ← zpow_natCast, ← zpow_add₀ hs0.ne',
      show 1 - (d : ℤ) + (d : ℤ) = 1 by omega, zpow_one]]
  exact mul_neg_of_pos_of_neg (zpow_pos hs0 _) (sub_neg.mpr (pow_lt_one₀ hs0.le hs1 (by omega)))

theorem newtonForceNeg_pos_of_one_lt {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs1 : 1 < s) :
    0 < newtonForceNeg d s := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  rw [newtonForceNeg_def]
  refine div_pos ?_ (Nat.cast_pos.mpr (by omega))
  rw [show s - s ^ (1 - (d : ℤ)) = s ^ (1 - (d : ℤ)) * (s ^ d - 1) by
    rw [mul_sub, mul_one, ← zpow_natCast, ← zpow_add₀ hs0.ne',
      show 1 - (d : ℤ) + (d : ℤ) = 1 by omega, zpow_one]]
  exact mul_pos (zpow_pos hs0 _) (sub_pos.mpr (one_lt_pow₀ hs1 (by omega)))

/-- `newtonPotential d` is strictly decreasing on `(0, 1]` for all `1 ≤ d`. -/
theorem strictAntiOn_newtonPotential_Ioc {d : ℕ} (hd : 1 ≤ d) :
    StrictAntiOn (newtonPotential d) (Ioc 0 1) :=
  strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    ((continuousOn_newtonPotential hd).mono Ioc_subset_Ioi_self) fun s hs ↦ by
      rw [interior_Ioc] at hs; rw [(hasDerivAt_newtonPotential hd hs.1).deriv]
      exact newtonForceNeg_neg_of_lt_one hd hs.1 hs.2

/-- `newtonPotential d` is strictly increasing on `[1, ∞)` for all `1 ≤ d`. -/
theorem strictMonoOn_newtonPotential_Ici {d : ℕ} (hd : 1 ≤ d) :
    StrictMonoOn (newtonPotential d) (Ici 1) :=
  strictMonoOn_of_deriv_pos (convex_Ici 1)
    ((continuousOn_newtonPotential hd).mono (Ici_subset_Ioi.mpr zero_lt_one)) fun s hs ↦ by
      rw [interior_Ici] at hs; rw [(hasDerivAt_newtonPotential hd (zero_lt_one.trans hs)).deriv]
      exact newtonForceNeg_pos_of_one_lt hd hs

theorem newtonPotential_nonneg {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    0 ≤ newtonPotential d s := by
  rw [← newtonPotential_one d]
  rcases le_total s 1 with hle | hge
  · exact (strictAntiOn_newtonPotential_Ioc hd).antitoneOn ⟨hs, hle⟩ ⟨zero_lt_one, le_rfl⟩ hle
  · exact (strictMonoOn_newtonPotential_Ici hd).monotoneOn le_rfl hge hge

theorem newtonPotential_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    newtonPotential d s = 0 ↔ s = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ h1 ▸ newtonPotential_one d⟩
  rcases lt_trichotomy s 1 with hlt | rfl | hgt
  · have hlt' := strictAntiOn_newtonPotential_Ioc hd ⟨hs, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt
    rw [h0, newtonPotential_one] at hlt'
    exact False.elim (lt_irrefl (0 : ℝ) hlt')
  · rfl
  · have hgt' := strictMonoOn_newtonPotential_Ici hd le_rfl hgt.le hgt
    rw [h0, newtonPotential_one] at hgt'
    exact False.elim (lt_irrefl (0 : ℝ) hgt')

private lemma newtonPotential_two_ge_sq_div_four {s : ℝ} (hs : 0 < s) :
    (s - 1) ^ 2 / 4 ≤ newtonPotential 2 s := by
  rw [newtonPotential_two]; linarith [Real.log_le_sub_one_of_pos hs]

private lemma newtonPotential_ge_of_three_le {d : ℕ} (hd : 3 ≤ d) (s : ℝ) :
    s ^ 2 / (2 * (d : ℝ)) + (s⁻¹) ^ (d - 2) / ((d : ℝ) * ((d : ℝ) - 2)) - 1 / 2 ≤
      newtonPotential d s := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd2_ge : (1 : ℝ) ≤ (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [newtonPotential_of_ne_two (by omega), show s ^ (2 - (d : ℤ)) = (s⁻¹) ^ (d - 2) by
    rw [show (2 - (d : ℤ)) = -((d - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]]
  have hconst : 1 / (2 * (d : ℝ)) + 1 / ((d : ℝ) * ((d : ℝ) - 2)) ≤ 1 / 2 := by
    rw [show 1 / (2 * (d : ℝ)) + 1 / ((d : ℝ) * ((d : ℝ) - 2)) = 1 / (2 * ((d : ℝ) - 2)) by
      field_simp [hd_pos.ne', (zero_lt_one.trans_le hd2_ge).ne']; ring]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith [show (s ^ 2 - 1) / (2 * (d : ℝ)) + ((s⁻¹) ^ (d - 2) - 1) / ((d : ℝ) * ((d : ℝ) - 2)) =
    s ^ 2 / (2 * (d : ℝ)) + (s⁻¹) ^ (d - 2) / ((d : ℝ) * ((d : ℝ) - 2)) -
      (1 / (2 * (d : ℝ)) + 1 / ((d : ℝ) * ((d : ℝ) - 2))) by ring]

/-- For `2 ≤ d`, `newtonPotential d s → +∞` as `s → 0⁺`. -/
theorem tendsto_newtonPotential_zero {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (newtonPotential d) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]; intro B
  by_cases hd2 : d = 2
  · subst hd2; let M := max B 0 + 1
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr (Real.exp_pos (2 * M + 1)))] with s hs
    have hlog : 2 * M + 1 ≤ Real.log (s⁻¹) := by
      rw [← Real.log_exp (2 * M + 1)]
      exact Real.log_le_log (Real.exp_pos _) (lt_inv_of_lt_inv₀ hs.1 hs.2).le
    rw [Real.log_inv] at hlog; rw [newtonPotential_two]
    linarith [sq_nonneg s, le_max_left B 0]
  · have hd3 : 3 ≤ d := by omega
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      linarith
    let C := (d : ℝ) * ((d : ℝ) - 2) * (max B 0 + 1) + 1
    have hC1 : 1 ≤ C := by
      have hnn : 0 ≤ (d : ℝ) * ((d : ℝ) - 2) * (max B 0 + 1) :=
        mul_nonneg (mul_nonneg hd_pos.le hd2_pos.le) (by linarith [le_max_right B 0])
      dsimp [C]; linarith
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr (zero_lt_one.trans_le hC1))] with s hs
    have hsinv : C < s⁻¹ := lt_inv_of_lt_inv₀ hs.1 hs.2
    have hpow : s⁻¹ ≤ (s⁻¹) ^ (d - 2) := le_self_pow₀ (hC1.trans hsinv.le) (by omega)
    have hterm : max B 0 + 1 ≤ (s⁻¹) ^ (d - 2) / ((d : ℝ) * ((d : ℝ) - 2)) := by
      rw [le_div_iff₀ (mul_pos hd_pos hd2_pos), mul_comm]; dsimp [C] at hsinv; linarith
    linarith [newtonPotential_ge_of_three_le hd3 s,
      show 0 ≤ s ^ 2 / (2 * (d : ℝ)) by positivity, le_max_left B 0]

/-- For `2 ≤ d`, `newtonPotential d s → +∞` as `s → +∞`. -/
theorem tendsto_newtonPotential_atTop {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (newtonPotential d) atTop atTop := by
  rw [tendsto_atTop]; intro B
  by_cases hd2 : d = 2
  · subst hd2; let M := max B 0 + 1
    filter_upwards [Filter.eventually_ge_atTop (2 * M + 1)] with s hs
    have hM : 1 ≤ M := by dsimp [M]; linarith [le_max_right B 0]
    have hge := newtonPotential_two_ge_sq_div_four (by linarith : 0 < s)
    have hsq : 4 * M ≤ (s - 1) ^ 2 := by nlinarith
    linarith [le_max_left B 0]
  · have hd3 : 3 ≤ d := by omega
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    let M := max B 0 + 1
    filter_upwards [Filter.eventually_ge_atTop (2 * (d : ℝ) * M + 1)] with s hs
    have hM : 1 ≤ M := by dsimp [M]; linarith [le_max_right B 0]
    have hs1 : 1 ≤ s := by nlinarith
    have hs2 : 2 * (d : ℝ) * M ≤ s ^ 2 := by nlinarith
    have hdiv : M ≤ s ^ 2 / (2 * (d : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hnn : 0 ≤ (s⁻¹) ^ (d - 2) / ((d : ℝ) * ((d : ℝ) - 2)) := by
      have : (0 : ℝ) < (d : ℝ) - 2 := by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
        linarith
      have : 0 < s := zero_lt_one.trans_le hs1
      positivity
    linarith [newtonPotential_ge_of_three_le hd3 s, le_max_left B 0]

/-- Total mechanical energy `E(G, F) = (1 / 2) (F * newtonCoord d G) ^ 2 +
newtonPotential d (newtonCoord d G)` of the characteristic system on `{G < 1 / d}`. -/
noncomputable def charEnergy (d : ℕ) (G F : ℝ) : ℝ :=
  (1 / 2) * (F * newtonCoord d G) ^ 2 + newtonPotential d (newtonCoord d G)

theorem charEnergy_def (d : ℕ) (G F : ℝ) :
    charEnergy d G F =
      (1 / 2) * (F * newtonCoord d G) ^ 2 + newtonPotential d (newtonCoord d G) := by rfl

@[simp, grind =]
theorem charEnergy_zero (d : ℕ) : charEnergy d 0 0 = 0 := by simp [charEnergy]

@[simp, grind =]
theorem charEnergy_neg_snd (d : ℕ) (G F : ℝ) : charEnergy d G (-F) = charEnergy d G F := by
  simp [charEnergy]

theorem charEnergy_nonneg {d : ℕ} (hd : 1 ≤ d) {G : ℝ} (hG : G < 1 / (d : ℝ)) (F : ℝ) :
    0 ≤ charEnergy d G F :=
  add_nonneg (by positivity) (newtonPotential_nonneg hd (newtonCoord_pos hd hG))

theorem charEnergy_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) {G : ℝ} (hG : G < 1 / (d : ℝ)) {F : ℝ} :
    charEnergy d G F = 0 ↔ G = 0 ∧ F = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hG0, hF0⟩ ↦ by rw [hG0, hF0, charEnergy_zero]⟩
  have hs : 0 < newtonCoord d G := newtonCoord_pos hd hG
  have h1 : 0 ≤ (1 / 2 : ℝ) * (F * newtonCoord d G) ^ 2 := by positivity
  have h2 : 0 ≤ newtonPotential d (newtonCoord d G) := newtonPotential_nonneg hd hs
  rw [charEnergy_def] at h0
  have hs1 : newtonCoord d G = 1 := (newtonPotential_eq_zero_iff hd hs).mp (by linarith)
  have hG0 : G = 0 := by
    have := congrArg (invNewtonCoord d) hs1
    rwa [invNewtonCoord_newtonCoord hd hG, invNewtonCoord_one] at this
  exact ⟨hG0, by simpa using sq_eq_zero_iff.mp (show (F * 1) ^ 2 = 0 by rw [← hs1]; linarith)⟩

/-- Exact affine identity `charEnergy 2 G F = -(1 / 4) * (phaseConst2 G F + 1)` on `{G < 1 / 2}`. -/
theorem charEnergy_two_eq_phaseConst2 {G : ℝ} (hG : G < 1 / 2) (F : ℝ) :
    charEnergy 2 G F = -(1 / 4) * (phaseConst2 G F + 1) := by
  have hp : 0 < 1 - 2 * G := by linarith
  have hs2 : newtonCoord 2 G ^ 2 = (1 - 2 * G)⁻¹ := by
    rw [newtonCoord_def]; push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num [Real.rpow_neg_one]
  have hlog : Real.log (newtonCoord 2 G) = -(1 / 2) * Real.log |1 - 2 * G| := by
    rw [newtonCoord_def]; push_cast; rw [Real.log_rpow hp, abs_of_pos hp]; ring
  rw [charEnergy_def, newtonPotential_two, phaseConst2_def, mul_pow, hs2, hlog]
  field_simp [hp.ne', (by linarith : 2 * G - 1 ≠ 0)]; ring

/-- Exact affine identity `charEnergy d G F = (1 / 2) * phaseConstGen d G F - 1 / (2 * (d - 2))`
on `{G < 1 / d}` for `1 ≤ d`, `d ≠ 2`. -/
theorem charEnergy_eq_phaseConstGen {d : ℕ} (hd : 1 ≤ d) (hd2 : d ≠ 2) {G : ℝ}
    (hG : G < 1 / (d : ℝ)) (F : ℝ) :
    charEnergy d G F = (1 / 2) * phaseConstGen d G F - 1 / (2 * ((d : ℝ) - 2)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2_ne : (d : ℝ) - 2 ≠ 0 := fun h0 ↦ hd2 (by exact_mod_cast (by linarith : (d : ℝ) = 2))
  have hp : 0 < 1 - (d : ℝ) * G := (one_sub_mul_pos_iff hd).mpr hG
  set w := (1 - (d : ℝ) * G) ^ (2 / (d : ℝ))
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hp _
  have hs2 : newtonCoord d G ^ 2 = w⁻¹ := by
    dsimp [w]
    rw [newtonCoord_def, ← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_neg hp.le]
    congr 1; push_cast; ring
  have hzd : newtonCoord d G ^ (2 - (d : ℤ)) = (1 - (d : ℝ) * G) * w⁻¹ := by
    have hs_pos : 0 < newtonCoord d G := newtonCoord_pos hd hG
    rw [show (2 - (d : ℤ)) = (2 : ℤ) + (-(d : ℤ)) by ring, zpow_add₀ hs_pos.ne', zpow_two,
      ← sq, hs2]
    have hnd : newtonCoord d G ^ (-(d : ℤ)) = 1 - (d : ℝ) * G := by
      have h := invNewtonCoord_newtonCoord hd hG; rw [invNewtonCoord_def] at h
      field_simp [hd_ne] at h; linarith
    rw [hnd, mul_comm]
  rw [charEnergy_def, newtonPotential_of_ne_two hd2, phaseConstGen_def, abs_of_pos hp,
    mul_pow, hs2, hzd]
  change (1 / 2) * (F ^ 2 * w⁻¹) +
      ((w⁻¹ - 1) / (2 * (d : ℝ)) +
        ((1 - (d : ℝ) * G) * w⁻¹ - 1) / ((d : ℝ) * ((d : ℝ) - 2))) =
    (1 / 2) * ((1 - 2 * G + ((d : ℝ) - 2) * F ^ 2) / (((d : ℝ) - 2) * w)) -
      1 / (2 * ((d : ℝ) - 2))
  field_simp [hd_ne, hd2_ne, hw_pos.ne']; ring

theorem continuousOn_charEnergy {d : ℕ} (hd : 1 ≤ d) :
    ContinuousOn (fun p : ℝ × ℝ ↦ charEnergy d p.1 p.2) {p : ℝ × ℝ | p.1 < 1 / (d : ℝ)} := by
  have hs_cont : ContinuousOn (fun p : ℝ × ℝ ↦ newtonCoord d p.1)
      {p : ℝ × ℝ | p.1 < 1 / (d : ℝ)} :=
    ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_const.mul continuousOn_fst))
      fun p hp ↦ Or.inl ((one_sub_mul_pos_iff hd).mpr hp).ne'
  exact (continuousOn_const.mul ((continuousOn_snd.mul hs_cont).pow 2)).add
    ((continuousOn_newtonPotential hd).comp hs_cont fun _ hp ↦ newtonCoord_pos hd hp)

/-- Forward Newtonian conjugation: every characteristic solution `(G, F)` on `I` staying in
`{G < 1 / d}` maps via `s = newtonCoord d ∘ G` and `v = F * s` to a positive solution of the
second-order Newton system `s' = v`, `v' = -newtonForceNeg d s`. -/
theorem newton_of_isCharSolOn {d : ℕ} (hd : 1 ≤ d) {I : Set ℝ} {G F : ℝ → ℝ}
    (hsol : IsCharSolOn d I G F) (hG : ∀ t ∈ I, G t < 1 / (d : ℝ)) :
    ∀ t ∈ I,
      0 < newtonCoord d (G t) ∧
      HasDerivWithinAt (fun τ ↦ newtonCoord d (G τ)) (F t * newtonCoord d (G t)) I t ∧
      HasDerivWithinAt (fun τ ↦ F τ * newtonCoord d (G τ))
        (-newtonForceNeg d (newtonCoord d (G t))) I t := by
  intro t ht
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp : 0 < 1 - (d : ℝ) * G t := (one_sub_mul_pos_iff hd).mpr (hG t ht)
  have hs_pos : 0 < newtonCoord d (G t) := newtonCoord_pos hd (hG t ht)
  have h1d : HasDerivWithinAt (fun τ ↦ 1 - (d : ℝ) * G τ)
      (-(d : ℝ) * (F t - (d : ℝ) * F t * G t)) I t :=
    ((hasDerivWithinAt_const t I (1 : ℝ)).fun_sub ((hsol t ht).1.const_mul (d : ℝ))).congr_deriv
      (by ring)
  have hs_d : HasDerivWithinAt (fun τ ↦ newtonCoord d (G τ)) (F t * newtonCoord d (G t)) I t := by
    refine (h1d.rpow_const (p := -1 / (d : ℝ)) (Or.inl hp.ne')).congr_deriv ?_
    have hmul : (1 - (d : ℝ) * G t) ^ (-1 / (d : ℝ) - 1) * (1 - (d : ℝ) * G t) =
        newtonCoord d (G t) := by rw [newtonCoord_def, ← Real.rpow_add_one hp.ne', sub_add_cancel]
    calc (-(d : ℝ) * (F t - (d : ℝ) * F t * G t)) * (-1 / (d : ℝ)) *
          (1 - (d : ℝ) * G t) ^ (-1 / (d : ℝ) - 1)
        = F t * ((1 - (d : ℝ) * G t) ^ (-1 / (d : ℝ) - 1) * (1 - (d : ℝ) * G t)) := by
            field_simp [hd_ne]
      _ = F t * newtonCoord d (G t) := by rw [hmul]
  refine ⟨hs_pos, hs_d, ((hsol t ht).2.mul hs_d).congr_deriv ?_⟩
  set st := newtonCoord d (G t)
  have hGs : G t = invNewtonCoord d st := (invNewtonCoord_newtonCoord hd (hG t ht)).symm
  have hz : st ^ (-(d : ℤ)) * st = st ^ (1 - (d : ℤ)) := by
    rw [← zpow_add_one₀ hs_pos.ne', show -(d : ℤ) + 1 = 1 - (d : ℤ) by ring]
  calc (-F t ^ 2 - G t) * st + F t * (F t * st)
      = -(invNewtonCoord d st) * st := by rw [hGs]; ring
    _ = -(st - st ^ (-(d : ℤ)) * st) / (d : ℝ) := by rw [invNewtonCoord_def]; ring
    _ = -newtonForceNeg d st := by rw [hz, newtonForceNeg_def]; ring

/-- Inverse Newtonian conjugation: every positive solution `(s, v)` of `s' = v`,
`v' = -newtonForceNeg d s` on `I` maps via `G = invNewtonCoord d ∘ s` and `F = v / s` to a
characteristic solution `IsCharSolOn d I G F` with `G < 1 / d`. -/
theorem isCharSolOn_of_newton {d : ℕ} (hd : 1 ≤ d) {I : Set ℝ} {s v : ℝ → ℝ}
    (hs_pos : ∀ t ∈ I, 0 < s t)
    (hs_d : ∀ t ∈ I, HasDerivWithinAt s (v t) I t)
    (hv_d : ∀ t ∈ I, HasDerivWithinAt v (-newtonForceNeg d (s t)) I t) :
    IsCharSolOn d I (fun t ↦ invNewtonCoord d (s t)) (fun t ↦ v t / s t) ∧
      ∀ t ∈ I, invNewtonCoord d (s t) < 1 / (d : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ invNewtonCoord_lt_inv_dim hd (hs_pos t ht)⟩
  have hst : 0 < s t := hs_pos t ht
  have hz : HasDerivWithinAt (fun τ ↦ s τ ^ (-(d : ℤ)))
      (-(d : ℝ) * s t ^ (-(d : ℤ) - 1) * v t) I t :=
    ((hasDerivAt_zpow (-(d : ℤ)) (s t) (Or.inl hst.ne')).comp_hasDerivWithinAt t
      (hs_d t ht)).congr_deriv (by push_cast; ring)
  refine ⟨(((hasDerivWithinAt_const t I (1 : ℝ)).fun_sub hz).div_const (d : ℝ)).congr_deriv ?_,
    ((hv_d t ht).fun_div (hs_d t ht) hst.ne').congr_deriv ?_⟩
  · dsimp only; rw [invNewtonCoord_def, zpow_sub_one₀ hst.ne']; field_simp [hd_ne, hst.ne']; ring
  · dsimp only
    rw [newtonForceNeg_def, invNewtonCoord_def,
      show s t ^ (1 - (d : ℤ)) = s t * s t ^ (-(d : ℤ)) by
        rw [show (1 - (d : ℤ)) = 1 + -(d : ℤ) by ring, zpow_add₀ hst.ne', zpow_one]]
    field_simp [hd_ne, hst.ne']; ring

/-- Exact global equivalence between `IsCharSol d G F` with `G < 1 / d` and global positive
solutions `s > 0` of the Newtonian oscillator `s' = F * s`, `(F * s)' = -newtonForceNeg d s`. -/
theorem isCharSol_iff_newton {d : ℕ} (hd : 1 ≤ d) {G F : ℝ → ℝ} :
    (IsCharSol d G F ∧ ∀ t, G t < 1 / (d : ℝ)) ↔
      ∃ s v : ℝ → ℝ, (∀ t, 0 < s t) ∧
        (∀ t, G t = invNewtonCoord d (s t) ∧ F t = v t / s t) ∧
        (∀ t, HasDerivAt s (v t) t ∧ HasDerivAt v (-newtonForceNeg d (s t)) t) := by
  refine ⟨fun ⟨hsol, hG⟩ ↦ ?_, fun ⟨s, v, hs_pos, hGF, hsv⟩ ↦ ?_⟩
  · have hn := newton_of_isCharSolOn hd (hsol.isCharSolOn univ) (fun t _ ↦ hG t)
    exact ⟨fun t ↦ newtonCoord d (G t), fun t ↦ F t * newtonCoord d (G t),
      fun t ↦ (hn t trivial).1,
      fun t ↦ ⟨(invNewtonCoord_newtonCoord hd (hG t)).symm,
        (mul_div_cancel_right₀ (F t) (newtonCoord_pos hd (hG t)).ne').symm⟩,
      fun t ↦ ⟨by simpa using (hn t trivial).2.1, by simpa using (hn t trivial).2.2⟩⟩
  · obtain ⟨hsol_u, hlt⟩ := isCharSolOn_of_newton hd (I := univ) (fun t _ ↦ hs_pos t)
      (fun t _ ↦ (hsv t).1.hasDerivWithinAt) (fun t _ ↦ (hsv t).2.hasDerivWithinAt)
    rw [show G = fun t ↦ invNewtonCoord d (s t) from funext fun t ↦ (hGF t).1,
      show F = fun t ↦ v t / s t from funext fun t ↦ (hGF t).2]
    exact ⟨(isCharSolOn_univ_iff d _ _).mp hsol_u, fun t ↦ hlt t trivial⟩

/-- Conservation of `charEnergy d` along any characteristic trajectory in `{G < 1 / d}` on a convex
interval `I`. -/
theorem charEnergy_eq_of_isCharSolOn {d : ℕ} (hd : 1 ≤ d) {I : Set ℝ} (hI : Convex ℝ I)
    {G F : ℝ → ℝ} (hsol : IsCharSolOn d I G F) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    (hG₀ : G t₀ < 1 / (d : ℝ)) :
    charEnergy d (G t) (F t) = charEnergy d (G t₀) (F t₀) := by
  by_cases hd2 : d = 2
  · subst hd2
    have hG_t : G t < 1 / 2 := by
      have := (lt_inv_dim_iff_of_isCharSolOn (d := 2) (by omega) hI hsol ht₀ ht).mpr
        (by norm_num at hG₀ ⊢; exact hG₀)
      norm_num at this ⊢; exact this
    rw [charEnergy_two_eq_phaseConst2 hG_t, charEnergy_two_eq_phaseConst2 hG₀,
      phaseConst2_eq_of_isCharSolOn hI hsol ht₀ ht hG₀.ne]
  · have hG_t := (lt_inv_dim_iff_of_isCharSolOn hd hI hsol ht₀ ht).mpr hG₀
    rw [charEnergy_eq_phaseConstGen hd hd2 hG_t, charEnergy_eq_phaseConstGen hd hd2 hG₀,
      phaseConstGen_eq_of_isCharSolOn hd hI hsol ht₀ ht]

/-! ### 4. Density Positivity Implies `G < 1 / d` (Lemma 1) -/

/-- Profile version of Lemma 1: for `1 ≤ d` and a `C¹` radial profile `G` on `[0, ∞)`, if the
radial density `1 - (d * G r + r * derivWithin G (Ici 0) r)` is strictly positive for all `r ≥ 0`,
then `G r < 1 / d` for all `r ≥ 0`. -/
theorem lt_inv_dim_of_pos_density_profile {d : ℕ} (hd : 1 ≤ d) {G : ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Ici 0))
    (hn : ∀ r ≥ 0, 0 < 1 - ((d : ℝ) * G r + r * derivWithin G (Ici 0) r)) :
    ∀ r ≥ 0, G r < 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  intro r hr
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · exact (one_sub_mul_pos_iff hd).mp (by simpa using hn 0 le_rfl)
  · let φ : ℝ → ℝ := fun s ↦ s ^ d * ((d : ℝ) * G s - 1)
    have hφ0 : φ 0 = 0 := by simp [φ, zero_pow (by omega : d ≠ 0)]
    have hφ_cont : ContinuousOn φ (Icc 0 r) :=
      (continuousOn_pow d).mul
        ((continuousOn_const.mul (hG.continuousOn.mono Icc_subset_Ici_self)).sub continuousOn_const)
    have hφ_deriv : ∀ s ∈ Ioo 0 r,
        HasDerivAt φ ((d : ℝ) * s ^ (d - 1) *
          (((d : ℝ) * G s + s * derivWithin G (Ici 0) s) - 1)) s := fun s hs ↦ by
      have hGd : HasDerivAt G (derivWithin G (Ici 0) s) s :=
        ((hG.differentiableOn one_ne_zero s hs.1.le).hasDerivWithinAt).hasDerivAt
          (Ici_mem_nhds hs.1)
      have h2 : HasDerivAt (fun u : ℝ ↦ (d : ℝ) * G u - 1)
          ((d : ℝ) * derivWithin G (Ici 0) s) s :=
        ((hGd.const_mul (d : ℝ)).sub_const 1).congr_deriv (by ring)
      refine ((hasDerivAt_pow d s).mul h2).congr_deriv ?_
      have hpow : s ^ d = s ^ (d - 1) * s := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      rw [hpow]; ring
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hr_pos hφ_cont hφ_deriv
    have hneg_deriv : (d : ℝ) * ξ ^ (d - 1) *
        (((d : ℝ) * G ξ + ξ * derivWithin G (Ici 0) ξ) - 1) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hd_pos (pow_pos hξ.1 _)) (by linarith [hn ξ hξ.1.le])
    rw [hslope, hφ0, sub_zero, sub_zero, div_neg_iff] at hneg_deriv
    have hφr_neg : φ r < 0 := (hneg_deriv.resolve_left fun ⟨_, h⟩ ↦ hr_pos.not_gt h).1
    have hsub_neg : (d : ℝ) * G r - 1 < 0 := by
      by_contra hge; push Not at hge
      exact hφr_neg.not_ge (mul_nonneg (pow_pos hr_pos d).le hge)
    exact (one_sub_mul_pos_iff hd).mp (by linarith)

/-- Space-time version of Lemma 1 (`\label{P1}`): for `1 ≤ d` and `G : ℝ × ℝ → ℝ` that is `C¹` on
`I ×ˢ [0, ∞)`, strict positivity of the density `1 - (d * G(t, r) + r * ∂_r G(t, r)) > 0` implies
`G(t, r) < 1 / d` everywhere on `I ×ˢ [0, ∞)`. -/
theorem lt_inv_dim_of_pos_density {d : ℕ} (hd : 1 ≤ d) {I : Set ℝ} {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (I ×ˢ Ici 0))
    (hn : ∀ t ∈ I, ∀ r ≥ 0,
      0 < 1 - ((d : ℝ) * G (t, r) + r * derivWithin (fun s ↦ G (t, s)) (Ici 0) r)) :
    ∀ t ∈ I, ∀ r ≥ 0, G (t, r) < 1 / (d : ℝ) := fun t ht ↦
  lt_inv_dim_of_pos_density_profile hd
    (hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hr ↦ ⟨ht, hr⟩) (hn t ht)

end Papers.arxiv_2201_11099
