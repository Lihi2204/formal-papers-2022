module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, Sanjay Kumar Pant, "A note on
   squeezing function and its generalizations", arXiv:2211.14971,
   https://arxiv.org/abs/2211.14971. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14971.CaratheodoryBharali
public import Papers.arxiv_2211_14971.HolomorphicInverse
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Convex $d$-Balanced Support Domains and Cauchy–Fourier Helpers

Support-domain constructor (`supportDomain`) and Cauchy–Fourier / Taylor helpers for Section 3
counterexamples in Naveen Gupta and Sanjay Kumar Pant, *A note on squeezing function and its
generalizations* (`arXiv:2211.14971`).

## Main declarations

* `supportFun`, `supportDomain`, `supportDomain_isOpen`, `supportDomain_convex`,
  `supportDomain_isBounded`, `supportDomain_isDBalanced`, `le_innerBoundaryDist_supportDomain`,
  `halfDiam_supportDomain_le`, `schwarz_fderiv_le`, `circle_fourier_parseval_two_modes`,
  `iteratedDeriv_eq_zero_of_norm_le_pow`, `differentiableOn_fderiv_lipschitz_estimate`,
  `norm_le_pow_of_iteratedDeriv_eq_zero`.

## Source correspondence & formalization notes

Supports Section 3 (`main.tex` lines 304–354; used in `ErrataSec3.lean`); see
`Papers/arxiv_2211_14971/README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2211_14971

variable {n : ℕ} {ι : Type*}

/-- Support function of $\overline{\mathbb{B}^n}(0, \alpha_0)$ and circular $d$-orbits of `g`. -/
noncomputable def supportFun (α₀ : ℝ) (d : Fin n → ℕ)
    (g : ι → EuclideanSpace ℂ (Fin n)) (ξ : EuclideanSpace ℂ (Fin n)) : ℝ :=
  max (α₀ * ‖ξ‖) (⨆ (m : ι) (θ : ℝ),
    inner ℝ (dBalancedDilate d (Complex.exp (Complex.I * (θ : ℂ))) (g m)) ξ)

/-- Definitional unfolding of `supportFun`. -/
lemma supportFun_def (α₀ : ℝ) (d : Fin n → ℕ) (g : ι → EuclideanSpace ℂ (Fin n)) :
    supportFun α₀ d g = fun ξ ↦ max (α₀ * ‖ξ‖) (⨆ (m : ι) (θ : ℝ),
      inner ℝ (dBalancedDilate d (Complex.exp (Complex.I * (θ : ℂ))) (g m)) ξ) := by rfl

/-- Applied evaluation of `supportFun`. -/
@[simp] lemma supportFun_apply (α₀ : ℝ) (d : Fin n → ℕ) (g : ι → EuclideanSpace ℂ (Fin n))
    (ξ : EuclideanSpace ℂ (Fin n)) :
    supportFun α₀ d g ξ = max (α₀ * ‖ξ‖) (⨆ (m : ι) (θ : ℝ),
      inner ℝ (dBalancedDilate d (Complex.exp (Complex.I * (θ : ℂ))) (g m)) ξ) := by rfl

/-- Sublevel set defined by strict support inequalities on $S^{2n-1}$ against
$\overline{\mathbb{B}^n}(0, \alpha_0)$ and circular $d$-orbits of `g`. -/
def supportDomain (α₀ : ℝ) (d : Fin n → ℕ) (g : ι → EuclideanSpace ℂ (Fin n)) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  {z | ∀ ξ ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1, inner ℝ z ξ < supportFun α₀ d g ξ}

/-- Definitional unfolding of `supportDomain`. -/
lemma supportDomain_def (α₀ : ℝ) (d : Fin n → ℕ) (g : ι → EuclideanSpace ℂ (Fin n)) :
    supportDomain α₀ d g = {z | ∀ ξ ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      inner ℝ z ξ < supportFun α₀ d g ξ} := by rfl

/-- Membership characterization for `supportDomain`. -/
@[simp, grind =] lemma mem_supportDomain_iff {α₀ : ℝ} {d : Fin n → ℕ}
    {g : ι → EuclideanSpace ℂ (Fin n)} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ supportDomain α₀ d g ↔
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1, inner ℝ z ξ < supportFun α₀ d g ξ := Iff.rfl

/-- Norm invariance of `dBalancedDilate` under unit-modulus scalars. -/
theorem norm_dBalancedDilate_of_norm_eq_one (d : Fin n → ℕ) {u : ℂ} (hu : ‖u‖ = 1)
    (z : EuclideanSpace ℂ (Fin n)) : ‖dBalancedDilate d u z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dBalancedDilate_apply, norm_mul, norm_pow, hu, one_pow, one_mul]

private lemma norm_exp_I_mul (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma real_inner_dBalancedDilate_left (d : Fin n → ℕ) (c : ℂ)
    (z ξ : EuclideanSpace ℂ (Fin n)) :
    inner ℝ (dBalancedDilate d c z) ξ = inner ℝ z (dBalancedDilate d (starRingEnd ℂ c) ξ) := by
  simp only [PiLp.inner_apply, Complex.inner, dBalancedDilate_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, map_pow]; congr 1; ring

private lemma bddAbove_orbit_theta (d : Fin n → ℕ) (v ξ : EuclideanSpace ℂ (Fin n)) :
    BddAbove (range fun θ : ℝ ↦
      inner ℝ (dBalancedDilate d (Complex.exp (Complex.I * (θ : ℂ))) v) ξ) :=
  ⟨‖v‖ * ‖ξ‖, fun _ ⟨θ, hθ⟩ ↦ hθ ▸ (real_inner_le_norm _ _).trans
    (by rw [norm_dBalancedDilate_of_norm_eq_one d (norm_exp_I_mul θ)])⟩

private lemma bddAbove_orbit_all [Finite ι] (d : Fin n → ℕ)
    (g : ι → EuclideanSpace ℂ (Fin n)) (ξ : EuclideanSpace ℂ (Fin n)) :
    BddAbove (range fun m : ι ↦ ⨆ θ : ℝ,
      inner ℝ (dBalancedDilate d (Complex.exp (Complex.I * (θ : ℂ))) (g m)) ξ) :=
  (Set.finite_range _).bddAbove

/-- Global continuity of `supportFun α₀ d g`. -/
theorem continuous_supportFun [Finite ι] [Nonempty ι] (α₀ : ℝ) (d : Fin n → ℕ)
    (g : ι → EuclideanSpace ℂ (Fin n)) : Continuous (supportFun α₀ d g) := by
  have hS : BddAbove (range fun m : ι ↦ ‖g m‖) := (Set.finite_range _).bddAbove
  let M : ℝ := max |α₀| (sSup (range fun m : ι ↦ ‖g m‖))
  have hM : 0 ≤ M := (abs_nonneg α₀).trans (le_max_left _ _)
  have hb (x y : EuclideanSpace ℂ (Fin n)) :
      supportFun α₀ d g x - supportFun α₀ d g y ≤ M * ‖x - y‖ := by
    rw [supportFun_apply, supportFun_apply, sub_le_iff_le_add]
    refine max_le ?_ (ciSup_le fun m ↦ ciSup_le fun θ ↦ ?_)
    · have ht := mul_le_mul (le_max_left |α₀| _) (abs_norm_sub_norm_le x y) (abs_nonneg _) hM
      rw [← abs_mul, mul_sub] at ht
      exact (show α₀ * ‖x‖ ≤ M * ‖x - y‖ + α₀ * ‖y‖ by linarith [(abs_le.mp ht).2]).trans
        (add_le_add_right (le_max_left _ _) _)
    · have h1 := (le_ciSup_of_le (bddAbove_orbit_all d g y) m
        (le_ciSup (bddAbove_orbit_theta d (g m) y) θ)).trans (le_max_right (α₀ * ‖y‖) _)
      let v := dBalancedDilate d (Complex.exp (Complex.I * (θ : ℂ))) (g m)
      have h2 : inner ℝ v (x - y) ≤ M * ‖x - y‖ := (real_inner_le_norm _ _).trans <| by
        rw [norm_dBalancedDilate_of_norm_eq_one d (norm_exp_I_mul θ)]
        exact mul_le_mul_of_nonneg_right
          ((le_csSup hS (mem_range_self m)).trans (le_max_right _ _)) (norm_nonneg _)
      have hs := inner_add_right (𝕜 := ℝ) v y (x - y); rw [add_sub_cancel] at hs; linarith
  refine (LipschitzWith.of_dist_le_mul (K := ⟨M, hM⟩) fun ξ₁ ξ₂ ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  change |supportFun α₀ d g ξ₁ - supportFun α₀ d g ξ₂| ≤ M * ‖ξ₁ - ξ₂‖
  rw [abs_le]
  exact ⟨by have h2 := hb ξ₂ ξ₁; rw [norm_sub_rev] at h2; linarith, hb ξ₁ ξ₂⟩

/-- `supportDomain α₀ d g` is open. -/
theorem supportDomain_isOpen [Finite ι] [Nonempty ι] (α₀ : ℝ) (d : Fin n → ℕ)
    (g : ι → EuclideanSpace ℂ (Fin n)) : IsOpen (supportDomain α₀ d g) := by
  rcases (sphere (0 : EuclideanSpace ℂ (Fin n)) 1).eq_empty_or_nonempty with hemp | hne
  · rw [eq_univ_of_forall (s := supportDomain α₀ d g) fun _ ξ hξ ↦
      absurd (hemp ▸ hξ) (notMem_empty ξ)]; exact isOpen_univ
  · rw [Metric.isOpen_iff]; intro z hz
    obtain ⟨ξ₀, _, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).exists_isMinOn
      hne ((continuous_supportFun α₀ d g).sub (continuous_const.inner continuous_id)).continuousOn
    refine ⟨supportFun α₀ d g ξ₀ - inner ℝ z ξ₀, sub_pos.mpr (hz ξ₀ ‹_›), fun w hw ξ hξ ↦ ?_⟩
    have hdiff : inner ℝ (w - z) ξ ≤ ‖w - z‖ := by
      simpa [mem_sphere_zero_iff_norm.mp hξ] using real_inner_le_norm (w - z) ξ
    have hrew := inner_add_left (𝕜 := ℝ) z (w - z) ξ; rw [add_sub_cancel] at hrew
    have hle := hmin hξ; dsimp at hle
    linarith [show ‖w - z‖ < supportFun α₀ d g ξ₀ - inner ℝ z ξ₀ by simpa [dist_eq_norm] using hw]

/-- `supportDomain α₀ d g` is convex over `ℝ`. -/
theorem supportDomain_convex (α₀ : ℝ) (d : Fin n → ℕ)
    (g : ι → EuclideanSpace ℂ (Fin n)) : Convex ℝ (supportDomain α₀ d g) :=
  fun _ hx _ hy a b ha hb hab ξ hξ ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using hy ξ hξ
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simpa [show a = 1 by linarith] using hx ξ hξ
      · have := mul_lt_mul_of_pos_left (hx ξ hξ) ha_pos
        have := mul_lt_mul_of_pos_left (hy ξ hξ) hb_pos
        linarith [show (a + b) * supportFun α₀ d g ξ = supportFun α₀ d g ξ by rw [hab, one_mul]]

/-- The Euclidean ball `ball 0 α₀` is contained in `supportDomain α₀ d g`. -/
theorem ball_subset_supportDomain (α₀ : ℝ) (d : Fin n → ℕ) (g : ι → EuclideanSpace ℂ (Fin n)) :
    ball (0 : EuclideanSpace ℂ (Fin n)) α₀ ⊆ supportDomain α₀ d g := fun z hz ξ hξ ↦ by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  exact (by simpa [hξn] using real_inner_le_norm z ξ : inner ℝ z ξ ≤ ‖z‖).trans_lt
    (by simpa [hξn] using (mem_ball_zero_iff.mp hz).trans_le (le_max_left _ _))

/-- When `0 < α₀`, the origin `0` belongs to `supportDomain α₀ d g`. -/
theorem zero_mem_supportDomain {α₀ : ℝ} (hα₀ : 0 < α₀) (d : Fin n → ℕ)
    (g : ι → EuclideanSpace ℂ (Fin n)) : (0 : EuclideanSpace ℂ (Fin n)) ∈ supportDomain α₀ d g :=
  ball_subset_supportDomain α₀ d g (mem_ball_self hα₀)

/-- When `0 < α₀`, `supportDomain α₀ d g` is nonempty. -/
theorem supportDomain_nonempty {α₀ : ℝ} (hα₀ : 0 < α₀) (d : Fin n → ℕ)
    (g : ι → EuclideanSpace ℂ (Fin n)) : (supportDomain α₀ d g).Nonempty :=
  ⟨0, zero_mem_supportDomain hα₀ d g⟩

/-- Inradius lower bound $\alpha_0 \le \alpha(\text{supportDomain})$. -/
theorem le_innerBoundaryDist_supportDomain [NeZero n] [Finite ι] [Nonempty ι] {α₀ : ℝ}
    (hα₀ : 0 < α₀) (d : Fin n → ℕ) (g : ι → EuclideanSpace ℂ (Fin n))
    (hbdd : Bornology.IsBounded (supportDomain α₀ d g)) :
    α₀ ≤ innerBoundaryDist (supportDomain α₀ d g) := by
  rw [innerBoundaryDist_def]; refine (Metric.le_infDist (frontier_nonempty_of_isOpen_isBounded
    (supportDomain_isOpen α₀ d g) hbdd (zero_mem_supportDomain hα₀ d g))).mpr fun w hw ↦ ?_
  rw [dist_zero_left]; by_contra hlt; push Not at hlt
  exact ((supportDomain_isOpen α₀ d g).interior_eq ▸ hw.2)
    (ball_subset_supportDomain α₀ d g (mem_ball_zero_iff.mpr hlt))

/-- Support-function diameter bound from finite orbit distances. -/
theorem supportFun_add_neg_le_of [Nonempty ι] {α₀ D_ub : ℝ}
    (d : Fin n → ℕ) (g : ι → EuclideanSpace ℂ (Fin n)) (hdub_alpha : 2 * α₀ ≤ D_ub)
    (hdub_g : ∀ m : ι, α₀ + ‖g m‖ ≤ D_ub)
    (hdub_diff : ∀ m₁ m₂ : ι, ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 →
      ‖dBalancedDilate d u (g m₁) - dBalancedDilate d v (g m₂)‖ ≤ D_ub) :
    ∀ ξ ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      supportFun α₀ d g ξ + supportFun α₀ d g (-ξ) ≤ D_ub := by
  intro ξ hξ; have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hneg : ‖-ξ‖ = 1 := by simpa [norm_neg] using hξn
  let orb (η : EuclideanSpace ℂ (Fin n)) (m : ι) (θ : ℝ) :=
    inner ℝ (dBalancedDilate d (Complex.exp (Complex.I * (θ : ℂ))) (g m)) η
  let S (η : EuclideanSpace ℂ (Fin n)) := ⨆ (m : ι) (θ : ℝ), orb η m θ
  have hSle (η : EuclideanSpace ℂ (Fin n)) (hη : ‖η‖ = 1) : α₀ + S η ≤ D_ub := by
    rw [← le_sub_iff_add_le']; refine ciSup_le fun m ↦ ciSup_le fun θ ↦ ?_
    have := (real_inner_le_norm (dBalancedDilate d (Complex.exp (Complex.I * (θ : ℂ))) (g m))
      η).trans <| by rw [norm_dBalancedDilate_of_norm_eq_one d (norm_exp_I_mul θ), hη, mul_one]
    linarith [hdub_g m]
  rw [supportFun_apply, hξn, mul_one, supportFun_apply, hneg, mul_one]
  change max α₀ (S ξ) + max α₀ (S (-ξ)) ≤ D_ub
  rcases max_choice α₀ (S ξ) with h1 | h1 <;> rcases max_choice α₀ (S (-ξ)) with h2 | h2 <;>
    rw [h1, h2]
  all_goals try linarith [hSle (-ξ) hneg, hSle ξ hξn]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨m₁, hm₁⟩ := exists_lt_of_lt_ciSup (show S ξ - ε / 2 < S ξ by linarith)
  obtain ⟨θ₁, _⟩ := exists_lt_of_lt_ciSup hm₁
  obtain ⟨m₂, hm₂⟩ := exists_lt_of_lt_ciSup (show S (-ξ) - ε / 2 < S (-ξ) by linarith)
  obtain ⟨θ₂, _⟩ := exists_lt_of_lt_ciSup hm₂
  have hsum : orb ξ m₁ θ₁ + orb (-ξ) m₂ θ₂ ≤ D_ub := by
    rw [show orb ξ m₁ θ₁ + orb (-ξ) m₂ θ₂ = inner ℝ (dBalancedDilate d
        (Complex.exp (Complex.I * (θ₁ : ℂ))) (g m₁) - dBalancedDilate d
        (Complex.exp (Complex.I * (θ₂ : ℂ))) (g m₂)) ξ by simp [orb, inner_sub_left]; ring]
    exact (real_inner_le_norm _ _).trans <| by
      rw [hξn, mul_one]; exact hdub_diff m₁ m₂ _ _ (norm_exp_I_mul θ₁) (norm_exp_I_mul θ₂)
  linarith

private lemma dist_le_of_supportFun_add_neg {α₀ D_ub : ℝ} (hD_nn : 0 ≤ D_ub) (d : Fin n → ℕ)
    (g : ι → EuclideanSpace ℂ (Fin n)) (hsum : ∀ ξ ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      supportFun α₀ d g ξ + supportFun α₀ d g (-ξ) ≤ D_ub)
    {z₁ z₂ : EuclideanSpace ℂ (Fin n)} (hz₁ : z₁ ∈ supportDomain α₀ d g)
    (hz₂ : z₂ ∈ supportDomain α₀ d g) : dist z₁ z₂ ≤ D_ub := by
  rcases eq_or_ne z₁ z₂ with rfl | hEq
  · simp [hD_nn]
  · have hpos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
    let ξ : EuclideanSpace ℂ (Fin n) := (‖z₁ - z₂‖⁻¹ : ℝ) • (z₁ - z₂)
    have hξn : ‖ξ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hdist_eq : dist z₁ z₂ = inner ℝ z₁ ξ + inner ℝ z₂ (-ξ) := by
      rw [dist_eq_norm, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
      conv_rhs => rw [show z₁ - z₂ = ‖z₁ - z₂‖ • ξ by
        dsimp [ξ]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hξn]; ring
    have hξs : ξ ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := mem_sphere_zero_iff_norm.mpr hξn
    linarith [hz₁ ξ hξs, hz₂ (-ξ) (by simpa [mem_sphere_zero_iff_norm, norm_neg] using hξn),
      hsum ξ hξs]

/-- Boundedness of `supportDomain α₀ d g` from antipodal support bounds. -/
theorem supportDomain_isBounded {α₀ D_ub : ℝ} (hD_nn : 0 ≤ D_ub) (d : Fin n → ℕ)
    (g : ι → EuclideanSpace ℂ (Fin n)) (hsum : ∀ ξ ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      supportFun α₀ d g ξ + supportFun α₀ d g (-ξ) ≤ D_ub) :
    Bornology.IsBounded (supportDomain α₀ d g) := Metric.isBounded_iff.mpr
  ⟨D_ub, fun _ hx _ hy ↦ dist_le_of_supportFun_add_neg hD_nn d g hsum hx hy⟩

/-- Half-diameter bound on `supportDomain α₀ d g`. -/
theorem halfDiam_supportDomain_le {α₀ D_ub : ℝ} (hD_nn : 0 ≤ D_ub) (d : Fin n → ℕ)
    (g : ι → EuclideanSpace ℂ (Fin n)) (hsum : ∀ ξ ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      supportFun α₀ d g ξ + supportFun α₀ d g (-ξ) ≤ D_ub) :
    halfDiam (supportDomain α₀ d g) ≤ D_ub / 2 := by
  rw [halfDiam_def]; linarith [Metric.diam_le_of_forall_dist_le hD_nn fun _ hx _ hy ↦
    dist_le_of_supportFun_add_neg hD_nn d g hsum hx hy]

private noncomputable def orbitExp (d : Fin n → ℕ) (v ξ : EuclideanSpace ℂ (Fin n)) (w : ℂ) : ℂ :=
  Complex.exp (∑ i : Fin n, starRingEnd ℂ (ξ i) * (w ^ d i * v i))

private lemma orbitExp_norm (d : Fin n → ℕ) (v ξ : EuclideanSpace ℂ (Fin n)) (w : ℂ) :
    ‖orbitExp d v ξ w‖ = Real.exp (inner ℝ (dBalancedDilate d w v) ξ) := by
  rw [orbitExp, Complex.norm_exp, Complex.re_sum, PiLp.inner_apply]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Complex.inner, dBalancedDilate_apply, ← Complex.conj_re]; congr 1; simp

private lemma differentiable_orbitExp (d : Fin n → ℕ) (v ξ : EuclideanSpace ℂ (Fin n)) :
    Differentiable ℂ (orbitExp d v ξ) :=
  Complex.differentiable_exp.comp (Differentiable.fun_sum fun _ _ ↦ by fun_prop)

private lemma orbit_inner_le_of_closedBall [Finite ι] {α₀ : ℝ} (d : Fin n → ℕ)
    (g : ι → EuclideanSpace ℂ (Fin n)) (ξ : EuclideanSpace ℂ (Fin n)) (m : ι)
    {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) 1) :
    inner ℝ (dBalancedDilate d u (g m)) ξ ≤ supportFun α₀ d g ξ := by
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    (C := Real.exp (supportFun α₀ d g ξ)) (isBounded_ball (x := (0 : ℂ)) (r := 1))
    (differentiable_orbitExp d (g m) ξ).diffContOnCl (fun w hw ↦ by
      rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
      have hw_eq : w = Complex.exp (Complex.I * (w.arg : ℂ)) := by
        have h := Complex.norm_mul_exp_arg_mul_I w
        rw [hw, Complex.ofReal_one, one_mul, mul_comm (w.arg : ℂ) Complex.I] at h; exact h.symm
      rw [orbitExp_norm, hw_eq]; exact Real.exp_le_exp.mpr ((le_ciSup_of_le
        (bddAbove_orbit_all d g ξ) m (le_ciSup (bddAbove_orbit_theta d (g m) ξ) w.arg)).trans
        (le_max_right _ _))) (z := u) (closure_ball (0 : ℂ) one_ne_zero ▸ hu)
  rw [orbitExp_norm] at hmax; exact Real.exp_le_exp.mp hmax

private lemma norm_dBalancedDilate_le_of_norm_le_one (d : Fin n → ℕ) {c : ℂ} (hc : ‖c‖ ≤ 1)
    (ξ : EuclideanSpace ℂ (Fin n)) : ‖dBalancedDilate d c ξ‖ ≤ ‖ξ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [dBalancedDilate_apply, norm_mul, norm_pow]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg c) hc)) 2

/-- `supportDomain α₀ d g` is $d$-balanced whenever `0 < α₀`. -/
theorem supportDomain_isDBalanced [Finite ι] [Nonempty ι] {α₀ : ℝ} (hα₀ : 0 < α₀)
    (d : Fin n → ℕ) (g : ι → EuclideanSpace ℂ (Fin n)) :
    IsDBalanced d (supportDomain α₀ d g) := by
  intro z hz c hc ξ hξ; have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  let ξ' := dBalancedDilate d (starRingEnd ℂ c) ξ
  rw [real_inner_dBalancedDilate_left d c z ξ]; change inner ℝ z ξ' < supportFun α₀ d g ξ
  by_cases hξ'0 : ξ' = 0
  · rw [hξ'0, inner_zero_right]; exact lt_of_lt_of_le (by simp [hξn, hα₀]) (le_max_left _ _)
  · have hr_pos : 0 < ‖ξ'‖ := norm_pos_iff.mpr hξ'0
    have hr_le : ‖ξ'‖ ≤ 1 :=
      (norm_dBalancedDilate_le_of_norm_le_one d (by simpa using hc) ξ).trans_eq hξn
    let η := (‖ξ'‖⁻¹ : ℝ) • ξ'; have hηn : ‖η‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
    have hsupp : supportFun α₀ d g η ≤ ‖ξ'‖⁻¹ * supportFun α₀ d g ξ := by
      rw [supportFun_apply]; refine max_le ?_ (ciSup_le fun m ↦ ciSup_le fun θ ↦ ?_)
      · rw [hηn, mul_one]; have : 1 ≤ ‖ξ'‖⁻¹ := (one_le_inv₀ hr_pos).mpr hr_le
        exact (by nlinarith : α₀ ≤ ‖ξ'‖⁻¹ * α₀).trans (mul_le_mul_of_nonneg_left
          (by simp [supportFun_apply, hξn]) (inv_nonneg.mpr hr_pos.le))
      · rw [show inner ℝ (dBalancedDilate d (Complex.exp (Complex.I * (θ : ℂ))) (g m)) η =
            ‖ξ'‖⁻¹ * inner ℝ (dBalancedDilate d (c * Complex.exp (Complex.I * (θ : ℂ)))
              (g m)) ξ by dsimp [η]; rw [real_inner_smul_right,
            ← real_inner_dBalancedDilate_left, dBalancedDilate_mul]]
        exact mul_le_mul_of_nonneg_left (orbit_inner_le_of_closedBall d g ξ m (by
          rw [mem_closedBall_zero_iff, norm_mul, norm_exp_I_mul, mul_one]; exact hc))
          (inv_nonneg.mpr hr_pos.le)
    have hη_eq : inner ℝ z ξ' = ‖ξ'‖ * inner ℝ z η := by
      nth_rw 1 [show ξ' = ‖ξ'‖ • η by
        dsimp [η]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]]
      rw [real_inner_smul_right]
    have hlt := mul_lt_mul_of_pos_left (hz η (mem_sphere_zero_iff_norm.mpr hηn)) hr_pos
    have hle := mul_le_mul_of_nonneg_left hsupp hr_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hle; linarith

/-- Every open $d$-orbit point $\delta_c^d(g_m)$ with `‖c‖ < 1` belongs to `supportDomain`. -/
theorem mem_supportDomain_dBalancedDilate_of_norm_lt_one [Finite ι]
    {α₀ : ℝ} (hα₀ : 0 < α₀) {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    (g : ι → EuclideanSpace ℂ (Fin n)) {c : ℂ} (hc : ‖c‖ < 1) (m : ι) :
    dBalancedDilate d c (g m) ∈ supportDomain α₀ d g := by
  intro ξ hξ; have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  refine lt_of_le_of_ne
    (orbit_inner_le_of_closedBall d g ξ m (mem_closedBall_zero_iff.mpr hc.le)) fun heq ↦ ?_
  have hF0 := congrArg norm (Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
    (differentiable_orbitExp d (g m) ξ).differentiableOn (mem_ball_zero_iff.mpr hc)
    (fun w hw ↦ by
      change ‖orbitExp d (g m) ξ w‖ ≤ ‖orbitExp d (g m) ξ c‖; rw [orbitExp_norm, orbitExp_norm]
      exact Real.exp_le_exp.mpr
        (heq ▸ orbit_inner_le_of_closedBall d g ξ m (ball_subset_closedBall hw)))
    (mem_ball_self zero_lt_one))
  simp only [Function.const_apply, orbitExp_norm, dBalancedDilate_zero_scalar hd,
    inner_zero_left, Real.exp_zero, heq] at hF0
  have hgt : 1 < Real.exp (supportFun α₀ d g ξ) :=
    Real.exp_zero ▸ Real.exp_lt_exp.mpr (lt_of_lt_of_le hα₀ (by simp [supportFun_apply, hξn]))
  linarith

/-- Coordinate bound on `supportDomain`: if `∀ m, ‖g m i‖ ≤ α₀`, then `‖w i‖ < α₀`. -/
theorem norm_coord_lt_of_mem_supportDomain [Nonempty ι] {α₀ : ℝ} (hα₀ : 0 < α₀)
    (d : Fin n → ℕ) (g : ι → EuclideanSpace ℂ (Fin n)) (i : Fin n) (hg : ∀ m : ι, ‖g m i‖ ≤ α₀)
    {w : EuclideanSpace ℂ (Fin n)} (hw : w ∈ supportDomain α₀ d g) : ‖w i‖ < α₀ := by
  by_cases hwi : w i = 0
  · simpa [hwi] using hα₀
  · have hpos : 0 < ‖w i‖ := norm_pos_iff.mpr hwi
    let u : ℂ := w i / (‖w i‖ : ℂ); have hun : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
    let ξ : EuclideanSpace ℂ (Fin n) := u • EuclideanSpace.single i 1
    have hξn : ‖ξ‖ = 1 := by simp [ξ, norm_smul, hun]
    have hinv (v : EuclideanSpace ℂ (Fin n)) : inner ℝ v ξ = (u * starRingEnd ℂ (v i)).re := by
      rw [PiLp.inner_apply, Finset.sum_eq_single i (fun _ _ hji ↦ by simp [ξ, hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [ξ, Complex.inner]
    have hinw : inner ℝ w ξ = ‖w i‖ := by
      rw [hinv w, show u * starRingEnd ℂ (w i) = (‖w i‖ : ℂ) by dsimp [u]; rw [div_mul_eq_mul_div,
        Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_div, sq,
        mul_div_cancel_right₀ _ hpos.ne'], Complex.ofReal_re]
    have hsupp : supportFun α₀ d g ξ ≤ α₀ := by
      rw [supportFun_apply, hξn, mul_one]
      refine max_le le_rfl (ciSup_le fun m ↦ ciSup_le fun θ ↦ ?_)
      rw [hinv]; refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, hun, one_mul, Complex.norm_conj, dBalancedDilate_apply, norm_mul, norm_pow,
        norm_exp_I_mul, one_pow, one_mul]; exact hg m
    exact hinw ▸ (hw ξ (mem_sphere_zero_iff_norm.mpr hξn)).trans_le hsupp

/-! ### Schwarz Derivative Bounds and Two-Mode Cauchy–Fourier Parseval Helpers -/

/-- Schwarz derivative bound on `ball (0 : E) r`. -/
theorem schwarz_fderiv_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {r M : ℝ} (hr : 0 < r)
    {f : E → F} (hf : DifferentiableOn ℂ f (ball 0 r)) (hf0 : f 0 = 0)
    (hbound : ∀ z ∈ ball (0 : E) r, ‖f z‖ ≤ M) (v : E) : ‖fderiv ℂ f 0 v‖ ≤ (M / r) * ‖v‖ :=
  (fderiv ℂ f 0).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right
    (Complex.norm_fderiv_le_div_of_mapsTo_ball hf
      (fun z hz ↦ by rw [hf0, mem_closedBall_zero_iff]; exact hbound z hz) hr) (norm_nonneg v))

/-- Chain rule for coordinate evaluation `(fderiv ℂ f 0 v) j` on `EuclideanSpace ℂ`. -/
theorem fderiv_coord_apply {n m : ℕ} {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)}
    {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (v : EuclideanSpace ℂ (Fin n)) (j : Fin m) :
    fderiv ℂ (fun z ↦ f z j) 0 v = (fderiv ℂ f 0 v) j := by
  have hcomp := (EuclideanSpace.proj (𝕜 := ℂ) j).hasFDerivAt.comp 0
    (hf.differentiableAt (ball_mem_nhds 0 hr)).hasFDerivAt
  rw [show (fun z ↦ f z j) = (EuclideanSpace.proj (𝕜 := ℂ) j) ∘ f from rfl, hcomp.fderiv]; rfl

private noncomputable def fourierCoeffCircle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (s : ℝ) (k : ℕ) (φ : ℂ → E) : E :=
  ((2 * Real.pi : ℂ)⁻¹) • ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (-Complex.I * ((k : ℂ) * (θ : ℂ))) •
      φ ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))

private lemma ii {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) :
    IntervalIntegrable f volume 0 (2 * Real.pi) := hf.intervalIntegrable _ _

private lemma fourierCoeffCircle_eq_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {φ : ℂ → E} {r : ℝ} (hφ : DifferentiableOn ℂ φ (ball 0 r))
    {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < r) (k : ℕ) :
    fourierCoeffCircle s k φ = (s : ℂ) ^ k • ((k.factorial : ℂ)⁻¹ • iteratedDeriv k φ 0) := by
  have hc := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hs_pos k
    (hφ.mono (closedBall_subset_ball hs_lt))
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hcirc : ∮ z in C(0, s), (1 / (z - 0) ^ (k + 1)) • φ z = (Complex.I * ((s : ℂ) ^ k)⁻¹) •
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * ((k : ℂ) * (θ : ℂ))) •
        φ ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    rw [circleIntegral, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [deriv_circleMap, circleMap_zero, sub_zero, smul_smul, smul_smul, mul_comm (θ : ℂ)]
    congr 1
    rw [show Complex.exp (-Complex.I * ((k : ℂ) * (θ : ℂ))) =
        (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ ^ k by
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; ring, pow_succ, mul_pow, inv_pow]
    field_simp [hs_ne, Complex.exp_ne_zero (Complex.I * (θ : ℂ))]
  have hsc := congrArg (((2 * Real.pi * Complex.I : ℂ)⁻¹ * (s : ℂ) ^ k) • ·) (hcirc.symm.trans hc)
  simp only [smul_smul] at hsc
  rw [show ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (s : ℂ) ^ k) * (Complex.I * ((s : ℂ) ^ k)⁻¹) =
      ((2 * Real.pi : ℂ)⁻¹) by
        field_simp [hs_ne, show (2 * Real.pi * Complex.I : ℂ) ≠ 0 by simp [Real.pi_ne_zero]],
    show ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (s : ℂ) ^ k) *
        (2 * ↑Real.pi * Complex.I / (k.factorial : ℂ)) = (s : ℂ) ^ k * ((k.factorial : ℂ)⁻¹) by
      field_simp [show (2 * Real.pi * Complex.I : ℂ) ≠ 0 by simp [Real.pi_ne_zero],
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]] at hsc
  simpa [fourierCoeffCircle, smul_smul] using hsc

private lemma bessel_two_modes_on_circle {n : ℕ} {φ : ℂ → EuclideanSpace ℂ (Fin n)}
    {s : ℝ} (hs_pos : 0 < s) (hφ_cont : ContinuousOn φ (sphere 0 s))
    (hφ_norm : ∀ z ∈ sphere (0 : ℂ) s, ‖φ z‖ ≤ 1) {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    ‖fourierCoeffCircle s k₁ φ‖ ^ 2 + ‖fourierCoeffCircle s k₂ φ‖ ^ 2 ≤ 1 := by
  let u (θ : ℝ) := φ ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
  let e (k : ℕ) (θ : ℝ) := Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ)))
  let a₁ := fourierCoeffCircle s k₁ φ; let a₂ := fourierCoeffCircle s k₂ φ
  have hu_mem (θ : ℝ) : (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ sphere (0 : ℂ) s := by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
      norm_exp_I_mul, mul_one]
  have hu_cont : Continuous u := hφ_cont.comp_continuous (by fun_prop) hu_mem
  have he_norm (k : ℕ) (θ : ℝ) : ‖e k θ‖ = 1 := by
    dsimp [e]; rw [show Complex.I * ((k : ℂ) * (θ : ℂ)) =
      Complex.I * (((k : ℝ) * θ : ℝ) : ℂ) by push_cast; ring, norm_exp_I_mul]
  have hconj (k : ℕ) (θ : ℝ) : starRingEnd ℂ (e k θ) =
      Complex.exp (-Complex.I * ((k : ℂ) * (θ : ℂ))) := by
    dsimp [e]; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
  have hint_a (k : ℕ) : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (⟪u θ, e k θ • fourierCoeffCircle s k φ⟫_ℂ).re =
      2 * Real.pi * ‖fourierCoeffCircle s k φ‖ ^ 2 := by
    let a := fourierCoeffCircle s k φ
    change ∫ θ in (0 : ℝ)..(2 * Real.pi), (⟪u θ, e k θ • a⟫_ℂ).re = 2 * Real.pi * ‖a‖ ^ 2
    simp_rw [show ∀ θ : ℝ, (⟪u θ, e k θ • a⟫_ℂ).re = Complex.reCLM ((innerSL ℂ a)
        (Complex.exp (-Complex.I * ((k : ℂ) * (θ : ℂ))) • u θ)) from fun θ ↦ by
      rw [Complex.reCLM_apply, ← Complex.conj_re, inner_conj_symm, inner_smul_left, hconj,
        map_smul, smul_eq_mul]; rfl]
    rw [Complex.reCLM.intervalIntegral_comp_comm (ii (by fun_prop)),
      (innerSL ℂ a).intervalIntegral_comp_comm (ii (by fun_prop)),
      show ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * ((k : ℂ) * (θ : ℂ))) • u θ =
        (2 * (Real.pi : ℂ)) • a by dsimp [a, fourierCoeffCircle, u]; rw [smul_smul,
          mul_inv_cancel₀ (by simp [Real.pi_ne_zero]), one_smul],
      map_smul, smul_eq_mul, Complex.reCLM_apply,
      show (2 * (Real.pi : ℂ)) * (innerSL ℂ a) a = ((2 * Real.pi : ℝ) : ℂ) * ⟪a, a⟫_ℂ by
        push_cast; rfl, Complex.re_ofReal_mul]
    exact congrArg (2 * Real.pi * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) a)
  have hint_cross : ∫ θ in (0 : ℝ)..(2 * Real.pi), (⟪e k₁ θ • a₁, e k₂ θ • a₂⟫_ℂ).re = 0 := by
    let c : ℂ := Complex.I * ((k₂ : ℂ) - (k₁ : ℂ))
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero
      (sub_ne_zero.mpr fun h ↦ hk (Nat.cast_inj.mp h).symm)
    have h2pi : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show c * ((2 * Real.pi : ℝ) : ℂ) = ((k₂ : ℤ) - (k₁ : ℤ) : ℤ) * (2 * Real.pi * Complex.I)
        by dsimp [c]; push_cast; ring, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have hint_c : ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (c * (θ : ℂ)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ by
        simpa [Function.comp_def, mul_div_cancel_right₀ _ hc] using
          ((Complex.hasDerivAt_exp _).comp θ (Complex.ofRealCLM.hasDerivAt.const_mul c)).div_const
            c) (ii (by fun_prop)),
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, h2pi, sub_self]
    simp_rw [show ∀ θ : ℝ, (⟪e k₁ θ • a₁, e k₂ θ • a₂⟫_ℂ).re = Complex.reCLM
        (Complex.exp (c * (θ : ℂ)) * ⟪a₁, a₂⟫_ℂ) from fun θ ↦ by
      rw [Complex.reCLM_apply, inner_smul_left, inner_smul_right, hconj, ← mul_assoc]
      congr 2; dsimp [e, c]; rw [← Complex.exp_add]; congr 1; ring]
    rw [Complex.reCLM.intervalIntegral_comp_comm (ii (by fun_prop)),
      intervalIntegral.integral_mul_const, hint_c, zero_mul, Complex.reCLM_apply, Complex.zero_re]
  have hint_u_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖u θ‖ ^ 2 ≤ 2 * Real.pi :=
    (intervalIntegral.integral_mono_on Real.two_pi_pos.le (ii (by fun_prop))
      intervalIntegrable_const fun θ _ ↦ by
        have := hφ_norm _ (hu_mem θ); nlinarith [norm_nonneg (u θ)]).trans_eq
      (by simp : ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) = 2 * Real.pi)
  have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖u θ - (e k₁ θ • a₁ + e k₂ θ • a₂)‖ ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have hexp (θ : ℝ) : ‖u θ - (e k₁ θ • a₁ + e k₂ θ • a₂)‖ ^ 2 = (‖u θ‖ ^ 2 - 2 *
      ((⟪u θ, e k₁ θ • a₁⟫_ℂ).re + (⟪u θ, e k₂ θ • a₂⟫_ℂ).re)) + ((‖a₁‖ ^ 2 + ‖a₂‖ ^ 2) +
      2 * (⟪e k₁ θ • a₁, e k₂ θ • a₂⟫_ℂ).re) := by
    rw [norm_sub_sq (𝕜 := ℂ), inner_add_right, norm_add_sq (𝕜 := ℂ), norm_smul, he_norm,
      one_mul, norm_smul, he_norm, one_mul]
    simp only [RCLike.re_to_complex, Complex.add_re]; ring
  simp_rw [hexp] at hint_nn
  rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add (ii (by fun_prop))
    (ii (by fun_prop)), hint_a k₁, hint_a k₂, intervalIntegral.integral_add
    intervalIntegrable_const (ii (by fun_prop)), intervalIntegral.integral_const_mul,
    hint_cross, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_nn
  have := Real.two_pi_pos; nlinarith

/-- Two-mode Bessel/Parseval inequality for holomorphic self-maps of the unit ball. -/
theorem circle_fourier_parseval_two_modes {n : ℕ} {φ : ℂ → EuclideanSpace ℂ (Fin n)}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : EuclideanSpace ℂ (Fin n)) 1))
    {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    ‖((k₁.factorial : ℂ)⁻¹ • iteratedDeriv k₁ φ 0)‖ ^ 2 +
      ‖((k₂.factorial : ℂ)⁻¹ • iteratedDeriv k₂ φ 0)‖ ^ 2 ≤ 1 := by
  let a₁ := (k₁.factorial : ℂ)⁻¹ • iteratedDeriv k₁ φ 0
  let a₂ := (k₂.factorial : ℂ)⁻¹ • iteratedDeriv k₂ φ 0
  let s : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hbound (m : ℕ) : (s m) ^ (2 * k₁) * ‖a₁‖ ^ 2 + (s m) ^ (2 * k₂) * ‖a₂‖ ^ 2 ≤ 1 := by
    have hs_pos : 0 < s m := by
      dsimp [s]; linarith [one_div_le_one_div_of_le (by norm_num) (by linarith : (2 : ℝ) ≤ m + 2)]
    have hs_lt : s m < 1 := by dsimp [s]; linarith [show 0 < 1 / ((m : ℝ) + 2) by positivity]
    have hsub : sphere (0 : ℂ) (s m) ⊆ ball 0 1 :=
      sphere_subset_closedBall.trans (closedBall_subset_ball hs_lt)
    have hbes := bessel_two_modes_on_circle hs_pos (hφ.continuousOn.mono hsub)
      (fun z hz ↦ (mem_ball_zero_iff.mp (hmaps (hsub hz))).le) hk
    rw [fourierCoeffCircle_eq_taylor hφ hs_pos hs_lt k₁,
      fourierCoeffCircle_eq_taylor hφ hs_pos hs_lt k₂] at hbes
    have hn (k : ℕ) (a : EuclideanSpace ℂ (Fin n)) : ‖(s m : ℂ) ^ k • a‖ ^ 2 =
        (s m) ^ (2 * k) * ‖a‖ ^ 2 := by rw [norm_smul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le, mul_pow, ← pow_mul, mul_comm k 2]
    rwa [hn k₁ a₁, hn k₂ a₂] at hbes
  have hs_lim : Tendsto s atTop (𝓝 1) := by
    simpa [s] using tendsto_const_nhds.sub (((tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by simp; ring)
  exact le_of_tendsto (by simpa using (((hs_lim.pow (2 * k₁)).mul tendsto_const_nhds).add
    ((hs_lim.pow (2 * k₂)).mul tendsto_const_nhds))) (Eventually.of_forall hbound)

/-- Vanishing of `iteratedDeriv k H 0` from a local $O(|\zeta|^{k+1})$ bound. -/
theorem iteratedDeriv_eq_zero_of_norm_le_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {H : ℂ → E} {r : ℝ} (hr : 0 < r)
    (hH : DifferentiableOn ℂ H (ball 0 r)) (k : ℕ)
    (hO : ∃ C : ℝ, ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖H ζ‖ ≤ C * ‖ζ‖ ^ (k + 1)) :
    iteratedDeriv k H 0 = 0 := by
  classical
  obtain ⟨C, hC⟩ := hO; let Q : ℂ → E := fun ζ ↦ if ζ = 0 then 0 else (ζ ^ k)⁻¹ • H ζ
  have hQ0 : Q 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hQ_diff : DifferentiableOn ℂ Q (ball 0 r) := by
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_ball.mem_nhds (mem_ball_self hr))]
    have hpow : DifferentiableOn ℂ (fun ζ : ℂ ↦ (ζ ^ k)⁻¹) (ball 0 r \ {0}) := fun _ hζ ↦
      ((differentiableAt_id.pow k).inv (pow_ne_zero k hζ.2)).differentiableWithinAt
    refine ⟨(hpow.smul (hH.mono sdiff_subset)).congr
      (fun ζ hζ ↦ by dsimp [Q]; split_ifs with h <;> [exact absurd h hζ.2; rfl]), ?_⟩
    rw [ContinuousAt, hQ0]; refine squeeze_zero_norm' (hC.mono fun ζ hζ ↦ ?_)
      (by simpa using ((continuousAt_id (x := (0 : ℂ))).norm.const_mul (max C 0)).tendsto)
    by_cases hζ0 : ζ = 0
    · simp [Q, hζ0]
    · rw [show Q ζ = (ζ ^ k)⁻¹ • H ζ from ite_eq_right_iff.mpr fun h ↦ absurd h hζ0,
        norm_smul, norm_inv, norm_pow]
      have hp : 0 < ‖ζ‖ ^ k := pow_pos (norm_pos_iff.mpr hζ0) k
      have h1 := mul_le_mul_of_nonneg_left
        (show ‖H ζ‖ ≤ C * (‖ζ‖ ^ k * ‖ζ‖) by rw [← pow_succ]; exact hζ) (inv_nonneg.mpr hp.le)
      rw [show (‖ζ‖ ^ k)⁻¹ * (C * (‖ζ‖ ^ k * ‖ζ‖)) = C * ‖ζ‖ by field_simp [hp.ne']] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let s := r / 2; have hs_pos : 0 < s := half_pos hr; have hs_lt : s < r := half_lt_self hr
  have h1 := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hs_pos k
    (hH.mono (closedBall_subset_ball hs_lt))
  have h2 := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hs_pos 0
    (hQ_diff.mono (closedBall_subset_ball hs_lt))
  have hcongr : (∮ z in C(0, s), (1 / (z - 0) ^ (k + 1)) • H z) =
      ∮ z in C(0, s), (1 / (z - 0) ^ (0 + 1)) • Q z :=
    circleIntegral.integral_congr hs_pos.le fun z hz ↦ by
      have hz_ne : z ≠ 0 := fun h0 ↦ by
        rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
      rw [show Q z = (z ^ k)⁻¹ • H z from ite_eq_right_iff.mpr fun h ↦ absurd h hz_ne,
        sub_zero, zero_add, smul_smul, pow_succ]
      congr 1; field_simp [hz_ne, pow_ne_zero k hz_ne]
  rw [hcongr, h2, iteratedDeriv_zero, hQ0, smul_zero] at h1
  exact (smul_eq_zero_iff_right (by simp [Real.pi_ne_zero, Complex.I_ne_zero,
    Nat.factorial_ne_zero])).mp h1.symm

/-- Local Lipschitz bound on `fderiv ℂ f` and quadratic Taylor remainder on a ball around `0`. -/
theorem differentiableOn_fderiv_lipschitz_estimate {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : E → F} {δ : ℝ} (hδ : 0 < δ) (hf : DifferentiableOn ℂ f (ball 0 δ)) :
    ∃ r₀ ∈ Ioo 0 δ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ ball (0 : E) r₀, ∀ y ∈ ball (0 : E) r₀,
      ‖f y - f x - fderiv ℂ f x (y - x)‖ ≤ K * ‖y - x‖ ^ 2 ∧
      ‖fderiv ℂ f x - fderiv ℂ f 0‖ ≤ K * ‖x‖ := by
  have hC1 : ContDiffOn ℂ 1 (fderiv ℂ f) (ball 0 δ) :=
    (hf.contDiffOn_of_finiteDimensional isOpen_ball (n := 2)).fderiv_of_isOpen isOpen_ball
      (by norm_num)
  let r₀ := δ / 2; have hr₀ : r₀ ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  have hcl : closedBall (0 : E) r₀ ⊆ ball (0 : E) δ := closedBall_subset_ball hr₀.2
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : E) r₀).exists_isMaxOn
    ⟨0, mem_closedBall_self hr₀.1.le⟩
    (((hC1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hcl).norm)
  let K := ‖fderiv ℂ (fderiv ℂ f) x₀‖; have hK_nn : 0 ≤ K := norm_nonneg _
  have hlip (x : E) (hx : x ∈ ball (0 : E) r₀) (y : E) (hy : y ∈ ball (0 : E) r₀) :
      ‖fderiv ℂ f y - fderiv ℂ f x‖ ≤ K * ‖y - x‖ := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun _ hz ↦ (hC1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds (hcl (ball_subset_closedBall hz))))
    (fun _ hz ↦ hx₀ (ball_subset_closedBall hz)) (convex_ball 0 r₀) hx hy
  refine ⟨r₀, hr₀, K, hK_nn, fun x hx y hy ↦
    ⟨?_, (hlip 0 (mem_ball_self hr₀.1) x hx).trans (by rw [sub_zero])⟩⟩
  let g : E → F := fun t ↦ f t - fderiv ℂ f x t
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := g) (s := segment ℝ x y)
    (fun t ht ↦ (hf.differentiableAt (isOpen_ball.mem_nhds (hcl (ball_subset_closedBall
      ((convex_ball (0 : E) r₀).segment_subset hx hy ht))))).sub (fderiv ℂ f x).differentiableAt)
    (fun t ht ↦ by
      have ht_b := (convex_ball (0 : E) r₀).segment_subset hx hy ht
      rw [show fderiv ℂ g t = fderiv ℂ f t - fderiv ℂ f x from ((hf.differentiableAt
        (isOpen_ball.mem_nhds (hcl (ball_subset_closedBall ht_b)))).hasFDerivAt.sub
        (fderiv ℂ f x).hasFDerivAt).fderiv]
      have htx : ‖t - x‖ ≤ ‖y - x‖ := by
        obtain ⟨a, b, _, hb, _, rfl⟩ := ht
        rw [show (a • x + b • y) - x = b • (y - x) by rw [show a = 1 - b by linarith]; module,
          norm_smul, Real.norm_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      exact (hlip x hx t ht_b).trans (mul_le_mul_of_nonneg_left htx hK_nn))
    (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [show g y - g x = f y - f x - fderiv ℂ f x (y - x) by dsimp [g]; rw [map_sub]; abel] at hmvt
  nlinarith [norm_nonneg (y - x)]

/-- Local $O(|\zeta|^m)$ bound from vanishing of the first `m` Taylor coefficients at `0`. -/
theorem norm_le_pow_of_iteratedDeriv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (m : ℕ) {G : ℂ → E} {r : ℝ} (hr : 0 < r)
    (hG : DifferentiableOn ℂ G (ball 0 r)) (hzero : ∀ j < m, iteratedDeriv j G 0 = 0) :
    ∃ r₀ ∈ Ioo 0 r, ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ ball (0 : ℂ) r₀, ‖G ζ‖ ≤ C * ‖ζ‖ ^ m := by
  induction m generalizing G with
  | zero =>
    obtain ⟨w, -, hw⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_isMaxOn
      ⟨0, mem_closedBall_self (half_pos hr).le⟩
      ((hG.continuousOn.mono (closedBall_subset_ball (half_lt_self hr))).norm)
    exact ⟨r / 2, ⟨half_pos hr, half_lt_self hr⟩, ‖G w‖, norm_nonneg _,
      fun ζ hζ ↦ by simpa using hw (ball_subset_closedBall hζ)⟩
  | succ m ih =>
    obtain ⟨r₀, ⟨hr₀_pos, hr₀_lt⟩, C, hC_nn, hbound⟩ := ih (hG.deriv isOpen_ball) fun j hj ↦ by
      rw [← iteratedDeriv_succ']; exact hzero (j + 1) (Nat.succ_lt_succ hj)
    refine ⟨r₀, ⟨hr₀_pos, hr₀_lt⟩, C, hC_nn, fun ζ hζ ↦ ?_⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := G) (s := segment ℝ 0 ζ)
      (fun w hw ↦ hG.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hr₀_lt.le
        ((convex_ball (0 : ℂ) r₀).segment_subset (mem_ball_self hr₀_pos) hζ hw))))
      (fun w hw ↦ by
        have hw_b := (convex_ball (0 : ℂ) r₀).segment_subset (mem_ball_self hr₀_pos) hζ hw
        have hw_n : ‖w‖ ≤ ‖ζ‖ := by
          obtain ⟨a, b, _, hb, _, rfl⟩ := hw
          simpa [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb] using
            mul_le_of_le_one_left (norm_nonneg ζ) (by linarith)
        rw [← norm_deriv_eq_norm_fderiv]
        exact (hbound w hw_b).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_n m) hC_nn))
      (convex_segment 0 ζ) (left_mem_segment ℝ 0 ζ) (right_mem_segment ℝ 0 ζ)
    rw [show G 0 = 0 by simpa using hzero 0 (Nat.zero_lt_succ m), sub_zero, sub_zero] at hmvt
    rw [pow_succ]; linarith

/-- Odd-order iterated derivatives of an even holomorphic function vanish at `0`. -/
theorem iteratedDeriv_odd_of_even_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : ℂ → E} {r : ℝ} (hr : 0 < r) (heven : ∀ ζ ∈ ball (0 : ℂ) r, φ (-ζ) = φ ζ)
    {k : ℕ} (hk : Odd k) : iteratedDeriv k φ 0 = 0 := by
  have hev : (fun ζ ↦ φ (-ζ)) =ᶠ[𝓝 0] φ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) heven
  have h1 := (hev.iteratedDeriv_eq k).symm
  rw [iteratedDeriv_comp_neg k φ 0, neg_zero] at h1; obtain ⟨m, rfl⟩ := hk
  rw [show (-1 : ℂ) ^ (2 * m + 1) = -1 by rw [pow_add, pow_mul]; simp, neg_one_smul] at h1
  exact (smul_eq_zero_iff_right (by norm_num : (2 : ℂ) ≠ 0)).mp
    (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h1)

/-- `k`-th iterated derivative at `0` of `ζ ↦ ζ ^ k • v`. -/
theorem iteratedDeriv_pow_smul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : ℕ) (v : E) : iteratedDeriv k (fun ζ : ℂ ↦ ζ ^ k • v) 0 = (k.factorial : ℂ) • v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    have hd : deriv (fun ζ : ℂ ↦ ζ ^ (k + 1) • v) = fun ζ : ℂ ↦ ζ ^ k • ((k + 1 : ℂ) • v) := by
      ext ζ; rw [((hasDerivAt_pow (k + 1) ζ).smul_const v).deriv]; simp [smul_smul, mul_comm]
    rw [iteratedDeriv_succ', hd, ih ((k + 1 : ℂ) • v), smul_smul, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm (k + 1 : ℂ)]

end Papers.arxiv_2211_14971
