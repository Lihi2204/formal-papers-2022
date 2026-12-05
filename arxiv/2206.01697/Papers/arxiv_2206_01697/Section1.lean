module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Alexander
   Stokolos, "Koebe's theorem for trinomials with fold symmetry", arXiv:2206.01697v1,
   https://arxiv.org/abs/2206.01697. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.Sqrt

/-!
# Section 1 Preliminaries: Fold Symmetry, Koebe Functions, and Chebyshev Candidates

This module introduces the preliminary definitions and extremal candidate polynomials for the
Koebe problem on real univalent polynomials and $T$-fold symmetric functions, formalized under
standard Lean axioms.

## Main declarations

* Fold symmetry, Koebe domain, and family Koebe radius: `IsFoldSymmetric`, `koebeDomain`,
  `familyKoebeRadius`, `le_familyKoebeRadius_iff_ball_subset`.
* Classical $T$-fold Koebe functions: `foldKoebeSeriesCoeff`, `foldKoebeFun`,
  `foldKoebeFun_one`, `foldKoebeFun_two`, `isSchlicht_oddKoebeFun`, `koebeRadius_oddKoebeFun`.
* Real schlicht polynomial classes and extremal candidate polynomials: `realSchlichtPolyClass`,
  `foldRealSchlichtPolyClass`, `derivative_U_eval_cos`, `chebyshevExtremalPolyQN`,
  `oddExtremalPolyF0`, `foldExtremalPolyBT`, `chebyshevExtremalPolyQN_eval_neg_one`,
  `foldExtremalPolyBT_one`, `foldExtremalPolyBT_two`.

## Source correspondence

Formalizes the definitions, Chebyshev derivative identity, extremal candidate polynomials, and
specializations in Section 1 of `koebe.tex`.

## Formalization Notes

* In Section 1, the odd-polynomial candidate formula prints `U'_{N+2-j}` instead of
  `U'_{N+3-2j} = U'_{2(n-j+1)}`; `oddExtremalPolyF0_three_ne_literal` records an explicit
  discrepancy at `n = 3`.
-/

public section

open Filter Metric Set
open scoped Polynomial Real Topology

namespace Papers.arxiv_2206_01697

/-! ### Section 1: Fold Symmetry, Family Koebe Radius, and Classical Koebe Functions -/

/-- `T`-fold rotational symmetry on `Metric.ball (0 : ℂ) 1`. -/
def IsFoldSymmetric (T : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ : ℂ, ζ ^ T = 1 → f (ζ * z) = ζ * f z

/-- Definitional characterization of `IsFoldSymmetric`. -/
@[simp, grind =] theorem isFoldSymmetric_iff {T : ℕ} {f : ℂ → ℂ} :
    IsFoldSymmetric T f ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ : ℂ, ζ ^ T = 1 → f (ζ * z) = ζ * f z := by rfl

/-- Definitional unfolding of `IsFoldSymmetric`. -/
theorem isFoldSymmetric_def (T : ℕ) (f : ℂ → ℂ) :
    IsFoldSymmetric T f =
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ : ℂ, ζ ^ T = 1 → f (ζ * z) = ζ * f z) := by rfl

/-- Every function `ℂ → ℂ` is `1`-fold symmetric. -/
theorem isFoldSymmetric_one (f : ℂ → ℂ) : IsFoldSymmetric 1 f := fun _ _ ζ hζ ↦ by
  rw [pow_one] at hζ; simp [hζ]

/-- The identity map is `T`-fold symmetric for every `T : ℕ`. -/
theorem isFoldSymmetric_id (T : ℕ) : IsFoldSymmetric T id := fun _ _ _ _ ↦ rfl

private lemma norm_eq_one_of_pow_eq_one {T : ℕ} (hT : 1 ≤ T) {ζ : ℂ} (hζ : ζ ^ T = 1) :
    ‖ζ‖ = 1 := by
  have hpow : ‖ζ‖ ^ T = 1 := by rw [← norm_pow, hζ, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hpow.not_lt (pow_lt_one₀ (norm_nonneg ζ) hlt (by omega))
  · exact hpow.not_gt (one_lt_pow₀ hgt (by omega))

/-- For `1 ≤ T`, `IsFoldSymmetric T` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsFoldSymmetric.congr {T : ℕ} (hT : 1 ≤ T) {f₁ f₂ : ℂ → ℂ} (hf : IsFoldSymmetric T f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsFoldSymmetric T f₂ := fun z hz ζ hζ ↦ by
  have hζz : ζ * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_eq_one_of_pow_eq_one hT hζ, one_mul]
    exact mem_ball_zero_iff.mp hz
  rw [← heq hζz, ← heq hz, hf z hz ζ hζ]

/-- Rotation equivariance by `exp (2 * π * I / T)` for `T`-fold symmetric functions (`1 ≤ T`). -/
theorem IsFoldSymmetric.apply_exp_two_pi_div_mul {T : ℕ} (hT : 1 ≤ T) {f : ℂ → ℂ}
    (hf : IsFoldSymmetric T f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    f (Complex.exp (2 * Real.pi * Complex.I / (T : ℂ)) * z) =
      Complex.exp (2 * Real.pi * Complex.I / (T : ℂ)) * f z := by
  refine hf z hz _ ?_
  have hT0 : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.exp_nat_mul, show (T : ℂ) * (2 * Real.pi * Complex.I / (T : ℂ)) =
    2 * Real.pi * Complex.I by field_simp [hT0], Complex.exp_two_pi_mul_I]

/-- Every `2`-fold symmetric function is odd on `Metric.ball (0 : ℂ) 1`. -/
theorem IsFoldSymmetric.apply_neg_of_two {f : ℂ → ℂ} (hf : IsFoldSymmetric 2 f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : f (-z) = -f z := by
  simpa using hf z hz (-1) (by norm_num)

/-- Every `T`-fold symmetric function with `2 ≤ T` vanishes at `0`. -/
theorem IsFoldSymmetric.map_zero_of_two_le {T : ℕ} (hT : 2 ≤ T) {f : ℂ → ℂ}
    (hf : IsFoldSymmetric T f) : f 0 = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (T : ℂ))
  have hrot : f 0 = ζ * f 0 := by
    simpa [mul_zero] using hf.apply_exp_two_pi_div_mul (by omega : 1 ≤ T) (mem_ball_self one_pos)
  have hne : ζ ≠ 1 := by
    intro h1; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hre := congrArg Complex.im hk
    have h1' : (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ)).im = 2 * Real.pi / T := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I / (T : ℂ) =
        ((2 * Real.pi / T : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp
    have h2' : ((k : ℂ) * (2 * Real.pi * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
      rw [show (k : ℂ) * (2 * Real.pi * Complex.I) =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp
    rw [h1', h2'] at hre
    have hk1 : 1 / (T : ℝ) = (k : ℝ) := by
      field_simp [Real.pi_ne_zero, hT_pos.ne'] at hre ⊢; linarith
    have hk_int : (0 : ℤ) < k ∧ k < 1 :=
      ⟨by exact_mod_cast (by rw [← hk1]; positivity : (0 : ℝ) < k),
       by exact_mod_cast (by rw [← hk1, div_lt_one hT_pos]; exact_mod_cast hT : (k : ℝ) < 1)⟩
    omega
  exact (mul_eq_zero.mp (show (1 - ζ) * f 0 = 0 by linear_combination hrot)).resolve_left
    (sub_ne_zero.mpr hne.symm)

/-- The Koebe domain of `Ω`: `interior (⋂ f ∈ Ω, f '' Metric.ball 0 1)`. -/
noncomputable def koebeDomain (Ω : Set (ℂ → ℂ)) : Set ℂ :=
  interior (⋂ f ∈ Ω, f '' Metric.ball 0 1)

/-- Definitional unfolding of `koebeDomain`. -/
theorem koebeDomain_def (Ω : Set (ℂ → ℂ)) :
    koebeDomain Ω = interior (⋂ f ∈ Ω, f '' Metric.ball 0 1) := by rfl

/-- `koebeDomain Ω` is open. -/
theorem isOpen_koebeDomain (Ω : Set (ℂ → ℂ)) : IsOpen (koebeDomain Ω) := isOpen_interior

/-- For every `f ∈ Ω`, `koebeDomain Ω ⊆ f '' Metric.ball (0 : ℂ) 1`. -/
theorem koebeDomain_subset_image {Ω : Set (ℂ → ℂ)} {f : ℂ → ℂ} (hf : f ∈ Ω) :
    koebeDomain Ω ⊆ f '' Metric.ball 0 1 :=
  interior_subset.trans (Set.biInter_subset_of_mem hf)

/-- Any open set contained in every `f '' Metric.ball 0 1` (`f ∈ Ω`) lies in `koebeDomain Ω`. -/
theorem subset_koebeDomain_of_isOpen {Ω : Set (ℂ → ℂ)} {U : Set ℂ} (hU : IsOpen U)
    (hsub : ∀ f ∈ Ω, U ⊆ f '' Metric.ball 0 1) : U ⊆ koebeDomain Ω :=
  interior_maximal (Set.subset_iInter₂ hsub) hU

/-- The Koebe radius of a family `Ω`. -/
noncomputable def familyKoebeRadius (Ω : Set (ℂ → ℂ)) : ℝ :=
  sInf ((fun f ↦ Complex.koebeRadius (f '' Metric.ball 0 1)) '' Ω)

/-- Definitional unfolding of `familyKoebeRadius`. -/
theorem familyKoebeRadius_def (Ω : Set (ℂ → ℂ)) :
    familyKoebeRadius Ω = sInf ((fun f ↦ Complex.koebeRadius (f '' Metric.ball 0 1)) '' Ω) := by rfl

/-- The Koebe radius of any family is nonnegative. -/
theorem familyKoebeRadius_nonneg (Ω : Set (ℂ → ℂ)) : 0 ≤ familyKoebeRadius Ω := by
  rw [familyKoebeRadius_def]
  rcases Set.eq_empty_or_nonempty Ω with rfl | hΩ
  · simp
  · refine le_csInf (hΩ.image _) ?_; rintro _ ⟨f, _, rfl⟩; exact Complex.koebeRadius_nonneg _

/-- For any `f ∈ Ω`, `familyKoebeRadius Ω ≤ Complex.koebeRadius (f '' Metric.ball 0 1)`. -/
theorem familyKoebeRadius_le_of_mem {Ω : Set (ℂ → ℂ)} {f : ℂ → ℂ} (hf : f ∈ Ω) :
    familyKoebeRadius Ω ≤ Complex.koebeRadius (f '' Metric.ball 0 1) := by
  refine csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ hf)
  rintro _ ⟨g, _, rfl⟩; exact Complex.koebeRadius_nonneg _

/-- Lower bound characterization for `familyKoebeRadius` on nonempty families. -/
theorem le_familyKoebeRadius_of_forall {Ω : Set (ℂ → ℂ)} (hΩ : Ω.Nonempty) {r : ℝ}
    (hr : ∀ f ∈ Ω, r ≤ Complex.koebeRadius (f '' Metric.ball 0 1)) :
    r ≤ familyKoebeRadius Ω := by
  refine le_csInf (hΩ.image _) ?_; rintro _ ⟨f, hf, rfl⟩; exact hr f hf

/-- Characterization of `r ≤ familyKoebeRadius Ω` via inscribed open disks. -/
theorem le_familyKoebeRadius_iff_ball_subset {Ω : Set (ℂ → ℂ)} (hΩ : Ω.Nonempty)
    (hS : ∀ f ∈ Ω, Complex.IsSchlicht f) {r : ℝ} :
    r ≤ familyKoebeRadius Ω ↔ ∀ f ∈ Ω, Metric.ball (0 : ℂ) r ⊆ f '' Metric.ball (0 : ℂ) 1 :=
  ⟨fun hr f hf ↦ (Complex.le_koebeRadius_iff_ball_subset
      (Complex.nonempty_compl_image_ball_of_isSchlicht (hS f hf))).mp
      (hr.trans (familyKoebeRadius_le_of_mem hf)),
   fun hsub ↦ le_familyKoebeRadius_of_forall hΩ fun f hf ↦ (Complex.le_koebeRadius_iff_ball_subset
      (Complex.nonempty_compl_image_ball_of_isSchlicht (hS f hf))).mpr (hsub f hf)⟩

/-- On a nonempty family of schlicht functions, `familyKoebeRadius Ω = koebeRadius (koebeDomain Ω)`.
-/
theorem familyKoebeRadius_eq_koebeRadius_koebeDomain {Ω : Set (ℂ → ℂ)} (hΩ : Ω.Nonempty)
    (hS : ∀ f ∈ Ω, Complex.IsSchlicht f) :
    familyKoebeRadius Ω = Complex.koebeRadius (koebeDomain Ω) := by
  have ⟨f₀, hf₀⟩ := hΩ
  have hc : (koebeDomain Ω)ᶜ.Nonempty :=
    (Complex.nonempty_compl_image_ball_of_isSchlicht (hS f₀ hf₀)).mono
      (Set.compl_subset_compl.mpr (koebeDomain_subset_image hf₀))
  refine le_antisymm ?_ ?_
  · rw [Complex.le_koebeRadius_iff_ball_subset hc]
    exact subset_koebeDomain_of_isOpen Metric.isOpen_ball
      ((le_familyKoebeRadius_iff_ball_subset hΩ hS).mp le_rfl)
  · rw [le_familyKoebeRadius_iff_ball_subset hΩ hS]
    exact fun f hf ↦ ((Complex.le_koebeRadius_iff_ball_subset hc).mp le_rfl).trans
      (koebeDomain_subset_image hf)

/-- Koebe's quarter bound for any nonempty family of normalized schlicht functions. -/
theorem quarter_le_familyKoebeRadius {Ω : Set (ℂ → ℂ)} (hΩ : Ω.Nonempty)
    (hS : ∀ f ∈ Ω, Complex.IsSchlicht f) : (1 / 4 : ℝ) ≤ familyKoebeRadius Ω :=
  le_familyKoebeRadius_of_forall hΩ fun f hf ↦
    Complex.quarter_le_koebeRadius_of_isSchlicht (hS f hf)

/-- Series coefficient of `z ^ (1 + (j - 1) * T)` in `K^{(T)}(z) = z / (1 - z^T)^{2/T}`. -/
noncomputable def foldKoebeSeriesCoeff (T j : ℕ) : ℝ :=
  if j = 0 then 0 else ∏ s ∈ Finset.Ico 1 j, ((s : ℝ) + 2 / (T : ℝ) - 1) / (s : ℝ)

/-- Definitional unfolding of `foldKoebeSeriesCoeff`. -/
theorem foldKoebeSeriesCoeff_def (T j : ℕ) :
    foldKoebeSeriesCoeff T j =
      if j = 0 then 0 else ∏ s ∈ Finset.Ico 1 j, ((s : ℝ) + 2 / (T : ℝ) - 1) / (s : ℝ) := by rfl

/-- At `j = 1`, `foldKoebeSeriesCoeff T 1 = 1`. -/
@[simp] theorem foldKoebeSeriesCoeff_one_idx (T : ℕ) : foldKoebeSeriesCoeff T 1 = 1 := by
  simp [foldKoebeSeriesCoeff_def]

/-- For `T = 1` and `1 ≤ j`, `foldKoebeSeriesCoeff 1 j = j`. -/
theorem foldKoebeSeriesCoeff_one {j : ℕ} (hj : 1 ≤ j) : foldKoebeSeriesCoeff 1 j = (j : ℝ) := by
  rw [foldKoebeSeriesCoeff_def, ite_eq_right (by omega)]
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.prod_Ico_succ_top hk, ih]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hk0]; ring

/-- For `T = 2` and `1 ≤ j`, `foldKoebeSeriesCoeff 2 j = 1`. -/
theorem foldKoebeSeriesCoeff_two {j : ℕ} (hj : 1 ≤ j) : foldKoebeSeriesCoeff 2 j = 1 := by
  rw [foldKoebeSeriesCoeff_def, ite_eq_right (by omega)]
  refine Finset.prod_eq_one fun s hs ↦ ?_
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ico.mp hs).1; omega)
  push_cast; field_simp [hs0]; ring

/-- The `T`-fold symmetric Koebe function `K^{(T)}(z) = z * (1 - z ^ T) ^ (-(2 / T))`. -/
noncomputable def foldKoebeFun (T : ℕ) (z : ℂ) : ℂ :=
  z * (1 - z ^ T) ^ ((-(2 / (T : ℝ)) : ℝ) : ℂ)

/-- Definitional formula for `foldKoebeFun T`. -/
theorem foldKoebeFun_def (T : ℕ) :
    foldKoebeFun T = fun z : ℂ ↦ z * (1 - z ^ T) ^ ((-(2 / (T : ℝ)) : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation formula for `foldKoebeFun`. -/
@[simp, grind =] theorem foldKoebeFun_apply (T : ℕ) (z : ℂ) :
    foldKoebeFun T z = z * (1 - z ^ T) ^ ((-(2 / (T : ℝ)) : ℝ) : ℂ) := by rfl

/-- Every `foldKoebeFun` vanishes at `0`. -/
theorem foldKoebeFun_zero (T : ℕ) : foldKoebeFun T 0 = 0 := by simp

/-- At `T = 1`, `foldKoebeFun 1` agrees with `Complex.koebeFun`. -/
theorem foldKoebeFun_one (z : ℂ) : foldKoebeFun 1 z = Complex.koebeFun z := by
  rw [foldKoebeFun_apply, Complex.koebeFun_apply, pow_one,
    show ((-(2 / ((1 : ℕ) : ℝ)) : ℝ) : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast,
    show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- At `T = 2`, `foldKoebeFun 2 z = z / (1 - z ^ 2)`. -/
theorem foldKoebeFun_two (z : ℂ) : foldKoebeFun 2 z = z / (1 - z ^ 2) := by
  rw [foldKoebeFun_apply, show ((-(2 / ((2 : ℕ) : ℝ)) : ℝ) : ℂ) = ((-1 : ℤ) : ℂ) by norm_num,
    Complex.cpow_intCast, zpow_neg_one, div_eq_mul_inv]

/-- `foldKoebeFun T` is `T`-fold symmetric on `Metric.ball (0 : ℂ) 1`. -/
theorem isFoldSymmetric_foldKoebeFun (T : ℕ) : IsFoldSymmetric T (foldKoebeFun T) := by
  intro z _ ζ hζ; simp only [foldKoebeFun_apply, mul_pow, hζ, one_mul]; ring

/-- The odd Koebe function `K^{(2)}(z) = z / (1 - z ^ 2)` belongs to `Complex.IsSchlicht`. -/
theorem isSchlicht_oddKoebeFun : Complex.IsSchlicht (foldKoebeFun 2) := by
  rw [show foldKoebeFun 2 = fun z : ℂ ↦ z / (1 - z ^ 2) from funext foldKoebeFun_two]
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ^ 2 ≠ 0 := fun z hz h1 ↦ by
    have hnorm : ‖z ^ 2‖ = 1 := by rw [← sub_eq_zero.mp h1, norm_one]
    rw [norm_pow] at hnorm; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hderiv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w : ℂ ↦ w / (1 - w ^ 2)) ((1 + z ^ 2) / (1 - z ^ 2) ^ 2) z := fun z hz ↦ by
    have d2 : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * z ^ 1)) z := by
      simpa using (hasDerivAt_pow 2 z).const_sub 1
    exact ((hasDerivAt_id z).div d2 (hne z hz)).congr_deriv
      (by simp only [id_eq]; field_simp [hne z hz]; ring)
  refine Complex.isSchlicht_iff.mpr
    ⟨fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt, ?_, by simp, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [div_eq_div_iff (hne z₁ hz₁) (hne z₂ hz₂)] at heq
    rcases mul_eq_zero.mp (show (z₁ - z₂) * (1 + z₁ * z₂) = 0 by linear_combination heq) with
      hsub | hprod
    · exact sub_eq_zero.mp hsub
    · exfalso
      have hn : ‖z₁ * z₂‖ = 1 := by
        rw [show z₁ * z₂ = -1 by linear_combination hprod, norm_neg, norm_one]
      rw [norm_mul] at hn
      nlinarith [mem_ball_zero_iff.mp hz₁, mem_ball_zero_iff.mp hz₂, norm_nonneg z₁, norm_nonneg z₂]
  · simp [(hderiv 0 (mem_ball_self one_pos)).deriv]

/-- The odd Koebe function omits `I / 2` on `Metric.ball (0 : ℂ) 1`. -/
theorem i_div_two_notMem_image_oddKoebeFun :
    Complex.I / 2 ∉ foldKoebeFun 2 '' Metric.ball (0 : ℂ) 1 := by
  rintro ⟨z, hz, heq⟩; rw [foldKoebeFun_two] at heq
  have hden : 1 - z ^ 2 ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero] at heq; exact absurd heq.symm (by simp [Complex.ext_iff])
  have hmul : 2 * z = Complex.I * (1 - z ^ 2) := by
    field_simp [hden] at heq; linear_combination heq
  have h2 : Complex.I * (2 * z) = -(1 - z ^ 2) := by
    rw [hmul, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hsq : (z - Complex.I) ^ 2 = 0 := by rw [sub_sq, Complex.I_sq]; linear_combination -h2
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq), Complex.norm_I] at hz1; linarith

/-- The odd Koebe function omits `-I / 2` on `Metric.ball (0 : ℂ) 1`. -/
theorem neg_i_div_two_notMem_image_oddKoebeFun :
    -(Complex.I / 2) ∉ foldKoebeFun 2 '' Metric.ball (0 : ℂ) 1 := by
  rintro ⟨z, hz, heq⟩
  refine i_div_two_notMem_image_oddKoebeFun
    ⟨-z, by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hz, ?_⟩
  rw [(isFoldSymmetric_foldKoebeFun 2).apply_neg_of_two hz, heq, neg_neg]

/-- The Koebe in-radius of `K^{(2)}(z) = z / (1 - z ^ 2)` equals `1 / 2`. -/
theorem koebeRadius_oddKoebeFun :
    Complex.koebeRadius (foldKoebeFun 2 '' Metric.ball 0 1) = 1 / 2 := by
  have hcomp : (foldKoebeFun 2 '' Metric.ball (0 : ℂ) 1)ᶜ.Nonempty :=
    ⟨Complex.I / 2, i_div_two_notMem_image_oddKoebeFun⟩
  refine le_antisymm ?_ ?_
  · have hle := Metric.infDist_le_dist_of_mem (x := (0 : ℂ))
      (mem_compl i_div_two_notMem_image_oddKoebeFun)
    rw [← Complex.koebeRadius_def] at hle
    simpa [dist_zero_left, norm_div, Complex.norm_I] using hle
  · rw [Complex.le_koebeRadius_iff_ball_subset hcomp]; intro w hw; rw [mem_ball_zero_iff] at hw
    by_cases hw0 : w = 0
    · subst hw0; exact ⟨0, mem_ball_self one_pos, foldKoebeFun_zero 2⟩
    · let d : ℂ := Complex.sqrt (1 + 4 * w ^ 2)
      have hd : d ^ 2 = 1 + 4 * w ^ 2 := Complex.sq_sqrt (1 + 4 * w ^ 2)
      let z₁ : ℂ := (-1 + d) / (2 * w); let z₂ : ℂ := (-1 - d) / (2 * w)
      have hw2 : 2 * w ≠ 0 := mul_ne_zero two_ne_zero hw0
      have hw4 : (4 : ℂ) * w ≠ 0 := mul_ne_zero (by norm_num) hw0
      have hroot : ∀ z : ℂ, z = z₁ ∨ z = z₂ → w * z ^ 2 + z - w = 0 := fun z hz ↦ by
        apply mul_left_cancel₀ hw4
        rw [mul_zero, show 4 * w * (w * z ^ 2 + z - w) = (2 * w * z) ^ 2 + 2 * (2 * w * z) -
          4 * w ^ 2 by ring]
        rcases hz with rfl | rfl <;> (rw [mul_div_cancel₀ _ hw2]; linear_combination hd)
      have hval : ∀ z : ℂ, w * z ^ 2 + z - w = 0 → foldKoebeFun 2 z = w := fun z hqz ↦ by
        have hden : 1 - z ^ 2 ≠ 0 := fun h0 ↦ by
          have hz2 : z ^ 2 = 1 := (sub_eq_zero.mp h0).symm
          have hz0 : z = 0 := by linear_combination hqz - w * hz2
          rw [hz0, zero_pow two_ne_zero] at hz2; norm_num at hz2
        rw [foldKoebeFun_two, div_eq_iff hden]; linear_combination hqz
      have hnot_one : ∀ z : ℂ, w * z ^ 2 + z - w = 0 → ‖z‖ ≠ 1 := fun z hqz hz1 ↦ by
        have hden : 1 - z ^ 2 ≠ 0 := fun h0 ↦ by
          have hz2 : z ^ 2 = 1 := (sub_eq_zero.mp h0).symm
          have hz0 : z = 0 := by linear_combination hqz - w * hz2
          rw [hz0, norm_zero] at hz1; norm_num at hz1
        have hnorm_den : ‖1 - z ^ 2‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by simp [norm_pow, hz1]; norm_num)
        have hwnorm : 1 / 2 ≤ ‖w‖ := by
          rw [← hval z hqz, foldKoebeFun_two, norm_div, hz1, one_div ‖1 - z ^ 2‖, one_div 2]
          exact inv_anti₀ (norm_pos_iff.mpr hden) hnorm_den
        linarith
      have hprod : z₁ * z₂ = -1 := by
        apply mul_left_cancel₀ (mul_ne_zero hw2 hw2)
        calc (2 * w * (2 * w)) * (z₁ * z₂) = (2 * w * z₁) * (2 * w * z₂) := by ring
          _ = (-1 + d) * (-1 - d) := by
            dsimp [z₁, z₂]; rw [mul_div_cancel₀ _ hw2, mul_div_cancel₀ _ hw2]
          _ = (2 * w * (2 * w)) * (-1) := by linear_combination -hd
      have hnorm_prod : ‖z₁‖ * ‖z₂‖ = 1 := by rw [← norm_mul, hprod, norm_neg, norm_one]
      rcases lt_or_gt_of_ne (hnot_one z₁ (hroot z₁ (Or.inl rfl))) with hlt | hgt
      · exact ⟨z₁, mem_ball_zero_iff.mpr hlt, hval z₁ (hroot z₁ (Or.inl rfl))⟩
      · exact ⟨z₂, mem_ball_zero_iff.mpr (by nlinarith [norm_nonneg z₁, norm_nonneg z₂]),
          hval z₂ (hroot z₂ (Or.inr rfl))⟩

/-! ### Section 2: Real Schlicht Polynomial Classes and Extremal Candidates -/

/-- The class `S^{(N)}` of real polynomials of degree `≤ N` schlicht on `Metric.ball 0 1`. -/
def realSchlichtPolyClass (N : ℕ) : Set ℝ[X] :=
  {p : ℝ[X] | p.natDegree ≤ N ∧ Complex.IsSchlicht (fun z : ℂ ↦ Polynomial.aeval z p)}

theorem realSchlichtPolyClass_def (N : ℕ) :
    realSchlichtPolyClass N =
      {p : ℝ[X] | p.natDegree ≤ N ∧ Complex.IsSchlicht (fun z : ℂ ↦ Polynomial.aeval z p)} := by
  rfl

@[simp, grind =] theorem mem_realSchlichtPolyClass_iff {N : ℕ} {p : ℝ[X]} :
    p ∈ realSchlichtPolyClass N ↔
      p.natDegree ≤ N ∧ Complex.IsSchlicht (fun z : ℂ ↦ Polynomial.aeval z p) := by rfl

/-- Any polynomial in `realSchlichtPolyClass N` has constant coefficient `0`. -/
theorem realSchlichtPolyClass.coeff_zero {N : ℕ} {p : ℝ[X]} (hp : p ∈ realSchlichtPolyClass N) :
    p.coeff 0 = 0 := by
  have h0 : Polynomial.aeval (0 : ℂ) p = 0 := hp.2.map_zero
  simp only [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Complex.coe_algebraMap] at h0
  exact Complex.ofReal_eq_zero.mp h0

/-- Any polynomial in `realSchlichtPolyClass N` has linear coefficient `1`. -/
theorem realSchlichtPolyClass.coeff_one {N : ℕ} {p : ℝ[X]} (hp : p ∈ realSchlichtPolyClass N) :
    p.coeff 1 = 1 := by
  have hfun : (fun z : ℂ ↦ Polynomial.aeval z p) =
      fun z : ℂ ↦ (p.map (algebraMap ℝ ℂ)).eval z :=
    funext fun z ↦ by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hd : deriv (fun z : ℂ ↦ (p.map (algebraMap ℝ ℂ)).eval z) 0 = 1 := hfun ▸ hp.2.deriv_zero
  rw [(p.map (algebraMap ℝ ℂ)).hasDerivAt 0 |>.deriv, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_derivative, Polynomial.coeff_map, Complex.coe_algebraMap] at hd
  simpa using Complex.ofReal_eq_one.mp (by simpa using hd)

private lemma isSchlicht_aeval_X :
    Complex.IsSchlicht (fun z : ℂ ↦ Polynomial.aeval z (Polynomial.X : ℝ[X])) := by
  simp only [Polynomial.aeval_X]
  exact Complex.isSchlicht_iff.mpr
    ⟨differentiableOn_id, Function.injective_id.injOn, rfl, deriv_id 0⟩

/-- For `1 ≤ N`, `X ∈ realSchlichtPolyClass N`. -/
theorem X_mem_realSchlichtPolyClass {N : ℕ} (hN : 1 ≤ N) :
    (Polynomial.X : ℝ[X]) ∈ realSchlichtPolyClass N :=
  ⟨by simpa using hN, isSchlicht_aeval_X⟩

/-- Normalized `T`-fold symmetric real univalent polynomials of degree `≤ 1 + T * (n - 1)`. -/
def foldRealSchlichtPolyClass (T n : ℕ) : Set ℝ[X] :=
  {p : ℝ[X] |
    (∃ a : ℕ → ℝ, p = Polynomial.X +
      ∑ j ∈ Finset.Icc 2 n, Polynomial.C (a j) * Polynomial.X ^ (1 + T * (j - 1))) ∧
      Complex.IsSchlicht (fun z : ℂ ↦ Polynomial.aeval z p)}

theorem foldRealSchlichtPolyClass_def (T n : ℕ) :
    foldRealSchlichtPolyClass T n =
      {p : ℝ[X] |
        (∃ a : ℕ → ℝ, p = Polynomial.X +
          ∑ j ∈ Finset.Icc 2 n, Polynomial.C (a j) * Polynomial.X ^ (1 + T * (j - 1))) ∧
          Complex.IsSchlicht (fun z : ℂ ↦ Polynomial.aeval z p)} := by rfl

@[simp, grind =] theorem mem_foldRealSchlichtPolyClass_iff {T n : ℕ} {p : ℝ[X]} :
    p ∈ foldRealSchlichtPolyClass T n ↔
      (∃ a : ℕ → ℝ, p = Polynomial.X +
        ∑ j ∈ Finset.Icc 2 n, Polynomial.C (a j) * Polynomial.X ^ (1 + T * (j - 1))) ∧
        Complex.IsSchlicht (fun z : ℂ ↦ Polynomial.aeval z p) := by rfl

/-- `X ∈ foldRealSchlichtPolyClass T n` for all `T, n : ℕ`. -/
theorem X_mem_foldRealSchlichtPolyClass (T n : ℕ) :
    (Polynomial.X : ℝ[X]) ∈ foldRealSchlichtPolyClass T n :=
  ⟨⟨fun _ ↦ 0, by simp⟩, isSchlicht_aeval_X⟩

/-- `foldRealSchlichtPolyClass T n ⊆ realSchlichtPolyClass (1 + T * (n - 1))`. -/
theorem foldRealSchlichtPolyClass_subset_realSchlichtPolyClass (T n : ℕ) :
    foldRealSchlichtPolyClass T n ⊆ realSchlichtPolyClass (1 + T * (n - 1)) := by
  rintro p ⟨⟨a, rfl⟩, hS⟩
  refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_), hS⟩
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left T (Nat.sub_le_sub_right (Finset.mem_Icc.mp hj).2 1))
        1)

/-- Every polynomial in `foldRealSchlichtPolyClass T n` evaluates to a `T`-fold symmetric function.
-/
theorem isFoldSymmetric_of_mem_foldRealSchlichtPolyClass {T n : ℕ} {p : ℝ[X]}
    (hp : p ∈ foldRealSchlichtPolyClass T n) :
    IsFoldSymmetric T (fun z : ℂ ↦ Polynomial.aeval z p) := by
  rcases hp with ⟨⟨a, rfl⟩, _⟩; intro z _ ζ hζ
  simp only [map_add, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C, map_pow]
  rw [mul_add, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, pow_add, pow_one, pow_mul, hζ, one_pow, mul_one]; ring

/-- Derivative of `Polynomial.Chebyshev.U ℝ k` at `Real.cos θ` for `Real.sin θ ≠ 0`. -/
theorem derivative_U_eval_cos {k : ℕ} {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    (Polynomial.Chebyshev.U ℝ (k : ℤ)).derivative.eval (Real.cos θ) =
      (((k : ℝ) + 2) * Real.sin ((k : ℝ) * θ) - (k : ℝ) * Real.sin (((k : ℝ) + 2) * θ)) /
        (2 * Real.sin θ ^ 3) := by
  have hpoly := congrArg (Polynomial.eval (Real.cos θ))
    (Polynomial.Chebyshev.add_one_mul_T_eq_poly_in_U (R := ℝ) (k : ℤ))
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_natCast, Polynomial.eval_one,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.Chebyshev.T_real_cos,
    Int.cast_natCast] at hpoly
  have h1 : (1 - Real.cos θ ^ 2) = Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hU := Polynomial.Chebyshev.U_real_cos θ (k : ℤ); push_cast at hU
  have hmul : (((k : ℝ) + 1) * Real.cos (((k : ℝ) + 1) * θ)) * Real.sin θ =
      Real.cos θ * Real.sin (((k : ℝ) + 1) * θ) -
        Real.sin θ ^ 3 * (Polynomial.Chebyshev.U ℝ (k : ℤ)).derivative.eval (Real.cos θ) := by
    rw [h1] at hpoly
    have hpoly' : (((k : ℝ) + 1) * Real.cos (((k : ℝ) + 1) * θ)) * Real.sin θ =
        (Real.cos θ * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) -
          Real.sin θ ^ 2 * (Polynomial.Chebyshev.U ℝ (k : ℤ)).derivative.eval (Real.cos θ)) *
          Real.sin θ := by
      rw [show ((k : ℝ) + 1) * θ = ((k : ℤ) + 1 : ℤ) * θ by push_cast; ring, ← hpoly]
    rw [hpoly']; linear_combination Real.cos θ * hU
  have hsin_add : Real.sin (((k : ℝ) + 2) * θ) =
      Real.sin (((k : ℝ) + 1) * θ) * Real.cos θ + Real.cos (((k : ℝ) + 1) * θ) * Real.sin θ := by
    rw [show ((k : ℝ) + 2) * θ = ((k : ℝ) + 1) * θ + θ by ring, Real.sin_add]
  have hsin_sub : Real.sin ((k : ℝ) * θ) =
      Real.sin (((k : ℝ) + 1) * θ) * Real.cos θ - Real.cos (((k : ℝ) + 1) * θ) * Real.sin θ := by
    rw [show (k : ℝ) * θ = ((k : ℝ) + 1) * θ - θ by ring, Real.sin_sub]
  rw [eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 3 hsin))]
  linear_combination 2 * hmul + (k : ℝ) * hsin_add - ((k : ℝ) + 2) * hsin_sub

private lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma U_eval_cos_eq_div {θ : ℝ} (hsin : Real.sin θ ≠ 0) (k : ℕ) :
    (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) =
      Real.sin (((k : ℝ) + 1) * θ) / Real.sin θ := by
  have hU := Polynomial.Chebyshev.U_real_cos θ (k : ℤ); rw [Int.cast_natCast] at hU
  exact eq_div_of_mul_eq hsin hU

/-- Extremal polynomial candidate `Q_N(z) = z + ∑_{j=2}^N B_j z^j` for real schlicht polynomials.
-/
noncomputable def chebyshevExtremalPolyQN (N : ℕ) : ℝ[X] :=
  Polynomial.X + ∑ j ∈ Finset.Icc 2 N,
    Polynomial.C
      ((Polynomial.Chebyshev.U ℝ ((N - j + 1 : ℕ) : ℤ)).derivative.eval
          (Real.cos (Real.pi / (N + 2))) /
        (Polynomial.Chebyshev.U ℝ (N : ℤ)).derivative.eval
          (Real.cos (Real.pi / (N + 2))) *
        (Polynomial.Chebyshev.U ℝ ((j - 1 : ℕ) : ℤ)).eval (Real.cos (Real.pi / (N + 2)))) *
      Polynomial.X ^ j

theorem chebyshevExtremalPolyQN_def (N : ℕ) :
    chebyshevExtremalPolyQN N = Polynomial.X + ∑ j ∈ Finset.Icc 2 N,
      Polynomial.C
        ((Polynomial.Chebyshev.U ℝ ((N - j + 1 : ℕ) : ℤ)).derivative.eval
            (Real.cos (Real.pi / (N + 2))) /
          (Polynomial.Chebyshev.U ℝ (N : ℤ)).derivative.eval
            (Real.cos (Real.pi / (N + 2))) *
          (Polynomial.Chebyshev.U ℝ ((j - 1 : ℕ) : ℤ)).eval (Real.cos (Real.pi / (N + 2)))) *
        Polynomial.X ^ j := by rfl

/-- Trigonometric formula for the coefficients of `chebyshevExtremalPolyQN` (`1 ≤ N`, `2 ≤ j ≤ N`).
-/
theorem chebyshevExtremalPolyQN_coeff_trig {N j : ℕ} (hN : 1 ≤ N) (hj : j ∈ Finset.Icc 2 N) :
    (chebyshevExtremalPolyQN N).coeff j =
      1 / (((N : ℝ) + 2) * Real.sin (2 * Real.pi / ((N : ℝ) + 2))) *
        (((N : ℝ) - j + 3) * Real.sin (Real.pi * ((j : ℝ) + 1) / ((N : ℝ) + 2)) -
          ((N : ℝ) - j + 1) * Real.sin (Real.pi * ((j : ℝ) - 1) / ((N : ℝ) + 2))) *
        (Real.sin (Real.pi * (j : ℝ) / ((N : ℝ) + 2)) / Real.sin (Real.pi / ((N : ℝ) + 2))) := by
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1; have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
  let θ : ℝ := Real.pi / ((N : ℝ) + 2)
  have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos
    (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN])
  have h2θ_lt : 2 * θ < Real.pi := by
    dsimp [θ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, show (1 : ℝ) ≤ N by exact_mod_cast hN]
  have hsinθ : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity)) hθ_lt).ne'
  have hsin2θ : Real.sin (2 * θ) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity) h2θ_lt).ne'
  have hcoeff_val : (chebyshevExtremalPolyQN N).coeff j =
      (Polynomial.Chebyshev.U ℝ ((N - j + 1 : ℕ) : ℤ)).derivative.eval (Real.cos θ) /
        (Polynomial.Chebyshev.U ℝ (N : ℤ)).derivative.eval (Real.cos θ) *
        (Polynomial.Chebyshev.U ℝ ((j - 1 : ℕ) : ℤ)).eval (Real.cos θ) := by
    rw [chebyshevExtremalPolyQN_def, Polynomial.coeff_add, Polynomial.coeff_X,
      ite_eq_right (by omega), zero_add, coeff_finset_sum_poly (Finset.Icc 2 N),
      Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro k _ hk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hk.symm, mul_zero]
    · intro hnot; exact absurd hj hnot
  rw [hcoeff_val, derivative_U_eval_cos hsinθ, derivative_U_eval_cos hsinθ,
    U_eval_cos_eq_div hsinθ (j - 1),
    show (((j - 1 : ℕ) : ℝ) + 1) = (j : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ j)]; push_cast; ring]
  have hN_sin1 : Real.sin (((N : ℝ) + 2) * θ) = 0 := by
    have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
    rw [show ((N : ℝ) + 2) * θ = Real.pi by dsimp [θ]; field_simp [hN2], Real.sin_pi]
  have hN_sin2 : Real.sin ((N : ℝ) * θ) = Real.sin (2 * θ) := by
    rw [show (N : ℝ) * θ = Real.pi - 2 * θ by dsimp [θ]; field_simp; ring, Real.sin_pi_sub]
  have hk_cast1 : ((N - j + 1 : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hjN]; norm_num
  have hk_sin1 : Real.sin (((N - j + 1 : ℕ) : ℝ) * θ) = Real.sin (((j : ℝ) + 1) * θ) := by
    rw [hk_cast1, show ((N : ℝ) - j + 1) * θ = Real.pi - ((j : ℝ) + 1) * θ by
      dsimp [θ]; field_simp; ring, Real.sin_pi_sub]
  have hk_sin2 : Real.sin ((((N - j + 1 : ℕ) : ℝ) + 2) * θ) = Real.sin (((j : ℝ) - 1) * θ) := by
    rw [hk_cast1, show ((N : ℝ) - j + 1 + 2) * θ = Real.pi - ((j : ℝ) - 1) * θ by
      dsimp [θ]; field_simp; ring, Real.sin_pi_sub]
  rw [hN_sin1, hN_sin2, hk_sin1, hk_sin2, hk_cast1,
    show 2 * Real.pi / ((N : ℝ) + 2) = 2 * θ by dsimp [θ]; ring,
    show Real.pi * ((j : ℝ) + 1) / ((N : ℝ) + 2) = ((j : ℝ) + 1) * θ by dsimp [θ]; ring,
    show Real.pi * ((j : ℝ) - 1) / ((N : ℝ) + 2) = ((j : ℝ) - 1) * θ by dsimp [θ]; ring,
    show Real.pi * (j : ℝ) / ((N : ℝ) + 2) = (j : ℝ) * θ by dsimp [θ]; ring,
    show Real.pi / ((N : ℝ) + 2) = θ by rfl]
  have hsin_pow : 2 * Real.sin θ ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 hsinθ)
  have hN2 : ((N : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hsin_pow, hsinθ, hsin2θ, hN2]; ring

private lemma sum_Icc_sub (f : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (f j - f (j - 1)) = f N - f 0 := by
  induction N with
  | zero => simp
  | succ M ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos M), ih]; simp

private lemma neg_one_pow_sub_one {j : ℕ} (hj : 1 ≤ j) : (-1 : ℝ) ^ (j - 1) = -((-1 : ℝ) ^ j) := by
  have : (-1 : ℝ) ^ j = (-1 : ℝ) ^ (j - 1) * (-1) := by rw [← pow_succ, Nat.sub_add_cancel hj]
  linarith

/-- Evaluation of `chebyshevExtremalPolyQN N` at `-1` for `1 ≤ N`. -/
theorem chebyshevExtremalPolyQN_eval_neg_one {N : ℕ} (hN : 1 ≤ N) :
    (chebyshevExtremalPolyQN N).eval (-1) =
      -(1 / 4 : ℝ) / Real.cos (Real.pi / ((N : ℝ) + 2)) ^ 2 := by
  let θ : ℝ := Real.pi / ((N : ℝ) + 2)
  have hθ_lt_half : θ < Real.pi / 2 := by
    dsimp [θ]; rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos, show (1 : ℝ) ≤ N by exact_mod_cast hN]
  have hsinθ : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
    (hθ_lt_half.trans (half_lt_self Real.pi_pos))).ne'
  have hcosθ : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, show 0 < θ from div_pos Real.pi_pos (by positivity)],
      hθ_lt_half⟩).ne'
  have hsin2θ : Real.sin (2 * θ) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).ne'
  have hN2 : ((N : ℝ) + 2) ≠ 0 := by positivity
  let term : ℕ → ℝ := fun j ↦ 1 / (((N : ℝ) + 2) * Real.sin (2 * θ)) *
    (((N : ℝ) - j + 3) * Real.sin (((j : ℝ) + 1) * θ) -
      ((N : ℝ) - j + 1) * Real.sin (((j : ℝ) - 1) * θ)) * (Real.sin ((j : ℝ) * θ) / Real.sin θ)
  have hterm1 : term 1 = 1 := by
    dsimp [term]
    simp only [Nat.cast_one, sub_self, mul_zero, Real.sin_zero, zero_mul, sub_zero, one_mul]
    rw [show (1 + 1 : ℝ) * θ = 2 * θ by ring]; field_simp [hN2, hsin2θ, hsinθ]; ring
  have heval : (chebyshevExtremalPolyQN N).eval (-1) =
      ∑ j ∈ Finset.Icc 1 N, (-1 : ℝ) ^ j * term j := by
    have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), pow_one, hterm1, neg_one_mul,
      chebyshevExtremalPolyQN_def, Polynomial.eval_add, Polynomial.eval_X,
      eval_finset_sum_poly (Finset.Icc 2 N)]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hcoeff_eq : (chebyshevExtremalPolyQN N).coeff j = term j := by
      rw [chebyshevExtremalPolyQN_coeff_trig hN hj]; dsimp [term, θ]
      rw [show 2 * Real.pi / ((N : ℝ) + 2) = 2 * (Real.pi / ((N : ℝ) + 2)) by ring,
        show Real.pi * ((j : ℝ) + 1) / ((N : ℝ) + 2) =
            ((j : ℝ) + 1) * (Real.pi / ((N : ℝ) + 2)) by ring,
        show Real.pi * ((j : ℝ) - 1) / ((N : ℝ) + 2) =
            ((j : ℝ) - 1) * (Real.pi / ((N : ℝ) + 2)) by ring,
        show Real.pi * (j : ℝ) / ((N : ℝ) + 2) = (j : ℝ) * (Real.pi / ((N : ℝ) + 2)) by ring]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm,
      ← hcoeff_eq, chebyshevExtremalPolyQN_def, Polynomial.coeff_add, Polynomial.coeff_X,
      ite_eq_right (by omega), zero_add, coeff_finset_sum_poly (Finset.Icc 2 N) _ j,
      Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro k _ hk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hk.symm, mul_zero]
    · intro hnot; exact absurd hj hnot
  let P : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (((N : ℝ) - j + 3) * Real.sin (((j : ℝ) + 1) * θ) ^ 2 -
    ((N : ℝ) - j) * Real.sin ((j : ℝ) * θ) ^ 2)
  let A : ℕ → ℝ := fun j ↦ ((-1 : ℝ) ^ j - 1) / 2
  let C : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * Real.cos ((2 * (j : ℝ) + 1) * θ)
  have hP_diff : ∀ j ∈ Finset.Icc 1 N,
      2 * Real.cos θ * (((N : ℝ) + 2) * Real.sin (2 * θ) * Real.sin θ * ((-1 : ℝ) ^ j * term j)) =
        (P j - P (j - 1)) - ((-1 : ℝ) ^ j * (2 - Real.cos (2 * θ)) -
          (-1 : ℝ) ^ j * Real.cos (2 * (j : ℝ) * θ)) := fun j hj ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hsin_p : Real.sin (((j : ℝ) + 1) * θ) =
        Real.sin ((j : ℝ) * θ) * Real.cos θ + Real.cos ((j : ℝ) * θ) * Real.sin θ := by
      rw [show ((j : ℝ) + 1) * θ = (j : ℝ) * θ + θ by ring, Real.sin_add]
    have hsin_m : Real.sin (((j : ℝ) - 1) * θ) =
        Real.sin ((j : ℝ) * θ) * Real.cos θ - Real.cos ((j : ℝ) * θ) * Real.sin θ := by
      rw [show ((j : ℝ) - 1) * θ = (j : ℝ) * θ - θ by ring, Real.sin_sub]
    have h2j : 2 * Real.sin ((j : ℝ) * θ) ^ 2 = 1 - Real.cos (2 * (j : ℝ) * θ) := by
      rw [show 2 * (j : ℝ) * θ = 2 * ((j : ℝ) * θ) by ring, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq ((j : ℝ) * θ)]
    have h21 : 2 * Real.sin θ ^ 2 = 1 - Real.cos (2 * θ) := by
      rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq θ]
    have hterm_simp : ((N : ℝ) + 2) * Real.sin (2 * θ) * Real.sin θ * term j =
        (((N : ℝ) - j + 3) * Real.sin (((j : ℝ) + 1) * θ) -
          ((N : ℝ) - j + 1) * Real.sin (((j : ℝ) - 1) * θ)) * Real.sin ((j : ℝ) * θ) := by
      dsimp [term]; field_simp [hN2, hsin2θ, hsinθ]
    have hcass : Real.sin (((j : ℝ) + 1) * θ) * Real.sin (((j : ℝ) - 1) * θ) =
        Real.sin ((j : ℝ) * θ) ^ 2 - Real.sin θ ^ 2 := by
      rw [hsin_p, hsin_m]
      nlinarith [Real.sin_sq_add_cos_sq ((j : ℝ) * θ), Real.sin_sq_add_cos_sq θ]
    have hLHS : 2 * Real.cos θ * (((N : ℝ) + 2) * Real.sin (2 * θ) * Real.sin θ *
        ((-1 : ℝ) ^ j * term j)) = (-1 : ℝ) ^ j * (((N : ℝ) - j + 3) *
        Real.sin (((j : ℝ) + 1) * θ) ^ 2 + 2 * (Real.sin ((j : ℝ) * θ) ^ 2 - Real.sin θ ^ 2) -
        ((N : ℝ) - j + 1) * Real.sin (((j : ℝ) - 1) * θ) ^ 2) := by
      rw [show 2 * Real.cos θ * (((N : ℝ) + 2) * Real.sin (2 * θ) * Real.sin θ *
          ((-1 : ℝ) ^ j * term j)) = (-1 : ℝ) ^ j * (((N : ℝ) + 2) * Real.sin (2 * θ) *
          Real.sin θ * term j) * (2 * Real.cos θ) by ring, hterm_simp]
      calc (-1 : ℝ) ^ j * ((((N : ℝ) - j + 3) * Real.sin (((j : ℝ) + 1) * θ) -
            ((N : ℝ) - j + 1) * Real.sin (((j : ℝ) - 1) * θ)) * Real.sin ((j : ℝ) * θ)) *
            (2 * Real.cos θ)
          = (-1 : ℝ) ^ j * ((((N : ℝ) - j + 3) * Real.sin (((j : ℝ) + 1) * θ) -
            ((N : ℝ) - j + 1) * Real.sin (((j : ℝ) - 1) * θ)) *
            (Real.sin (((j : ℝ) + 1) * θ) + Real.sin (((j : ℝ) - 1) * θ))) := by
              rw [hsin_p, hsin_m]; ring
        _ = _ := by linear_combination 2 * (-1 : ℝ) ^ j * hcass
    rw [hLHS]; dsimp [P]; rw [Nat.cast_sub hj1, neg_one_pow_sub_one hj1]
    push_cast; rw [show (((j : ℝ) - 1 + 1) * θ) = (j : ℝ) * θ by ring]
    linear_combination (-1 : ℝ) ^ j * (-(h2j + h21))
  have hsum_A : ∑ j ∈ Finset.Icc 1 N, (-1 : ℝ) ^ j = A N - A 0 := by
    rw [← sum_Icc_sub A N]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    dsimp [A]; rw [neg_one_pow_sub_one (Finset.mem_Icc.mp hj).1]; ring
  have hsum_C : 2 * Real.cos θ * ∑ j ∈ Finset.Icc 1 N, (-1 : ℝ) ^ j * Real.cos (2 * (j : ℝ) * θ) =
      C N - C 0 := by
    rw [← sum_Icc_sub C N, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    dsimp [C]; rw [Nat.cast_sub hj1, neg_one_pow_sub_one hj1]; push_cast
    have hadd := Real.cos_add (2 * (j : ℝ) * θ) θ
    have hsub := Real.cos_sub (2 * (j : ℝ) * θ) θ
    rw [show 2 * (j : ℝ) * θ + θ = (2 * (j : ℝ) + 1) * θ by ring] at hadd
    rw [show 2 * (j : ℝ) * θ - θ = (2 * ((j : ℝ) - 1) + 1) * θ by ring] at hsub
    linear_combination (-1 : ℝ) ^ j * (-hadd - hsub)
  have hPN : P N - P 0 = (3 * (-1 : ℝ) ^ N - ((N : ℝ) + 3)) * Real.sin θ ^ 2 := by
    dsimp [P]; rw [show ((N : ℝ) + 1) * θ = Real.pi - θ by dsimp [θ]; field_simp; ring,
      Real.sin_pi_sub]; simp; ring
  have hCN : C N - C 0 = ((-1 : ℝ) ^ N * (1 - 4 * Real.sin θ ^ 2) - 1) * Real.cos θ := by
    dsimp [C]; rw [show (2 * (N : ℝ) + 1) * θ = 2 * Real.pi - 3 * θ by dsimp [θ]; field_simp; ring,
      Real.cos_two_pi_sub, show (3 : ℝ) * θ = 2 * θ + θ by ring, Real.cos_add, Real.cos_two_mul,
      Real.sin_two_mul]
    have hsq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, pow_zero]
    rw [show (2 * Real.cos θ ^ 2 - 1) * Real.cos θ - 2 * Real.sin θ * Real.cos θ * Real.sin θ =
      (1 - 4 * Real.sin θ ^ 2) * Real.cos θ by rw [hsq]; ring]; ring
  have hAN : A N - A 0 = ((-1 : ℝ) ^ N - 1) / 2 := by dsimp [A]; simp
  have hcos2 : 2 - Real.cos (2 * θ) = 1 + 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hbig : 2 * Real.cos θ * (((N : ℝ) + 2) * Real.sin (2 * θ) * Real.sin θ *
      (chebyshevExtremalPolyQN N).eval (-1)) = -((N : ℝ) + 2) * Real.sin θ ^ 2 := by
    rw [heval, Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl hP_diff,
      Finset.sum_sub_distrib, sum_Icc_sub P N, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_A,
      hAN, hcos2]
    have hC_div : ∑ j ∈ Finset.Icc 1 N, (-1 : ℝ) ^ j * Real.cos (2 * (j : ℝ) * θ) =
        ((-1 : ℝ) ^ N * (1 - 4 * Real.sin θ ^ 2) - 1) / 2 := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hcosθ); rw [hsum_C, hCN]; ring
    rw [hC_div, hPN]; ring
  rw [Real.sin_two_mul] at hbig
  change (chebyshevExtremalPolyQN N).eval (-1) = -(1 / 4 : ℝ) / Real.cos θ ^ 2
  rw [eq_div_iff (pow_ne_zero 2 hcosθ)]
  apply mul_left_cancel₀ (mul_ne_zero hN2 (pow_ne_zero 2 hsinθ))
  linear_combination hbig / 4

/-- Special case `N = 3`: `Q_3(-1) = -(1 / 4) / Real.cos (Real.pi / 5) ^ 2`. -/
theorem chebyshevExtremalPolyQN_eval_neg_one_three :
    (chebyshevExtremalPolyQN 3).eval (-1) = -(1 / 4 : ℝ) / Real.cos (Real.pi / 5) ^ 2 := by
  convert chebyshevExtremalPolyQN_eval_neg_one (N := 3) (by decide) using 3; norm_num

/-- The odd-polynomial extremal candidate `F^{(0)}(z)` of degree `2n - 1`. -/
noncomputable def oddExtremalPolyF0 (n : ℕ) : ℝ[X] :=
  Polynomial.X + ∑ j ∈ Finset.Icc 2 n,
    Polynomial.C
      ((Polynomial.Chebyshev.U ℝ ((2 * (n - j + 1) : ℕ) : ℤ)).derivative.eval
          (Real.cos (Real.pi / (2 * (n : ℝ) + 2))) /
        (Polynomial.Chebyshev.U ℝ ((2 * n : ℕ) : ℤ)).derivative.eval
          (Real.cos (Real.pi / (2 * (n : ℝ) + 2)))) *
      Polynomial.X ^ (2 * j - 1)

theorem oddExtremalPolyF0_def (n : ℕ) :
    oddExtremalPolyF0 n = Polynomial.X + ∑ j ∈ Finset.Icc 2 n,
      Polynomial.C
        ((Polynomial.Chebyshev.U ℝ ((2 * (n - j + 1) : ℕ) : ℤ)).derivative.eval
            (Real.cos (Real.pi / (2 * (n : ℝ) + 2))) /
          (Polynomial.Chebyshev.U ℝ ((2 * n : ℕ) : ℤ)).derivative.eval
            (Real.cos (Real.pi / (2 * (n : ℝ) + 2)))) *
        Polynomial.X ^ (2 * j - 1) := by rfl

/-- Literal odd-polynomial expression with index `N + 2 - j` (`N = 2n - 1`) for comparison. -/
noncomputable def oddExtremalPolyF0Literal (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.Icc 1 n,
    Polynomial.C
      ((Polynomial.Chebyshev.U ℝ (((2 * n - 1) + 2 - j : ℕ) : ℤ)).derivative.eval
          (Real.cos (Real.pi / ((2 * n - 1 : ℕ) + 3 : ℕ))) /
        (Polynomial.Chebyshev.U ℝ (((2 * n - 1) + 1 : ℕ) : ℤ)).derivative.eval
          (Real.cos (Real.pi / ((2 * n - 1 : ℕ) + 3 : ℕ)))) *
      Polynomial.X ^ (2 * j - 1)

theorem oddExtremalPolyF0Literal_def (n : ℕ) :
    oddExtremalPolyF0Literal n = ∑ j ∈ Finset.Icc 1 n,
      Polynomial.C
        ((Polynomial.Chebyshev.U ℝ (((2 * n - 1) + 2 - j : ℕ) : ℤ)).derivative.eval
            (Real.cos (Real.pi / ((2 * n - 1 : ℕ) + 3 : ℕ))) /
          (Polynomial.Chebyshev.U ℝ (((2 * n - 1) + 1 : ℕ) : ℤ)).derivative.eval
            (Real.cos (Real.pi / ((2 * n - 1 : ℕ) + 3 : ℕ)))) *
        Polynomial.X ^ (2 * j - 1) := by rfl

/-- At `n = 3` (`N = 5`), `oddExtremalPolyF0 3 ≠ oddExtremalPolyF0Literal 3`. -/
theorem oddExtremalPolyF0_three_ne_literal : oddExtremalPolyF0 3 ≠ oddExtremalPolyF0Literal 3 := by
  intro heq; have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff 5) heq
  have hc_lhs : (oddExtremalPolyF0 3).coeff 5 =
      (Polynomial.Chebyshev.U ℝ 2).derivative.eval (Real.cos (Real.pi / 8)) /
        (Polynomial.Chebyshev.U ℝ 6).derivative.eval (Real.cos (Real.pi / 8)) := by
    rw [oddExtremalPolyF0_def, Polynomial.coeff_add, Polynomial.coeff_X, ite_eq_right (by decide),
      zero_add, coeff_finset_sum_poly, show Finset.Icc 2 3 = {2, 3} by decide,
      Finset.sum_pair (by decide)]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    norm_num
  have hc_rhs : (oddExtremalPolyF0Literal 3).coeff 5 =
      (Polynomial.Chebyshev.U ℝ 4).derivative.eval (Real.cos (Real.pi / 8)) /
        (Polynomial.Chebyshev.U ℝ 6).derivative.eval (Real.cos (Real.pi / 8)) := by
    rw [oddExtremalPolyF0Literal, coeff_finset_sum_poly, show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    norm_num
  have hden_ne : (Polynomial.Chebyshev.U ℝ 6).derivative.eval (Real.cos (Real.pi / 8)) ≠ 0 := by
    have hsin : Real.sin (Real.pi / 8) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
    have hdu := derivative_U_eval_cos (k := 6) hsin
    have hsin8 : Real.sin ((((6 : ℕ) : ℝ) + 2) * (Real.pi / 8)) = 0 := by
      rw [show (((6 : ℕ) : ℝ) + 2) * (Real.pi / 8) = Real.pi by ring, Real.sin_pi]
    have hsin6 : 0 < Real.sin (((6 : ℕ) : ℝ) * (Real.pi / 8)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by norm_num; linarith [Real.pi_pos])
    change (Polynomial.Chebyshev.U ℝ ((6 : ℕ) : ℤ)).derivative.eval (Real.cos (Real.pi / 8)) ≠ 0
    rw [hdu, hsin8, mul_zero, sub_zero]; positivity
  rw [hc_lhs, hc_rhs, div_left_inj₀ hden_ne] at hcoeff
  have hU2 : Polynomial.Chebyshev.U ℝ 2 = 4 * Polynomial.X ^ 2 - 1 := Polynomial.Chebyshev.U_two ℝ
  have hU3 : Polynomial.Chebyshev.U ℝ 3 = 8 * Polynomial.X ^ 3 - 4 * Polynomial.X := by
    have h := Polynomial.Chebyshev.U_add_two ℝ 1
    rw [show (1 : ℤ) + 2 = 3 by rfl, show (1 : ℤ) + 1 = 2 by rfl, hU2,
      Polynomial.Chebyshev.U_one] at h; linear_combination h
  have hU4 : Polynomial.Chebyshev.U ℝ 4 = 16 * Polynomial.X ^ 4 - 12 * Polynomial.X ^ 2 + 1 := by
    have h := Polynomial.Chebyshev.U_add_two ℝ 2
    rw [show (2 : ℤ) + 2 = 4 by rfl, show (2 : ℤ) + 1 = 3 by rfl, hU3, hU2] at h
    linear_combination h
  have hU2' : ∀ x : ℝ, (Polynomial.Chebyshev.U ℝ 2).derivative.eval x = 8 * x := fun x ↦ by
    rw [hU2]; simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_one, sub_zero, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X]; norm_num; ring
  have hU4' : ∀ x : ℝ, (Polynomial.Chebyshev.U ℝ 4).derivative.eval x = 64 * x ^ 3 - 24 * x :=
    fun x ↦ by
      rw [hU4]; simp only [Polynomial.derivative_add, Polynomial.derivative_sub,
        Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
        Polynomial.derivative_X_pow, Polynomial.derivative_one, add_zero, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
        Polynomial.eval_X]; norm_num; ring
  rw [hU2', hU4'] at hcoeff
  have hdiff : 32 * Real.cos (Real.pi / 8) * (2 * Real.cos (Real.pi / 8) ^ 2 - 1) = 0 := by
    linear_combination -hcoeff
  rw [← Real.cos_two_mul, show 2 * (Real.pi / 8) = Real.pi / 4 by ring] at hdiff
  have hcos8 : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos4 : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  nlinarith

/-- Product factor `γ_j` in `B^{(T)}`. -/
noncomputable def foldExtremalGamma (T n j : ℕ) : ℝ :=
  ∏ s ∈ Finset.Ico 1 j,
    (Polynomial.Chebyshev.U ℝ ((n - s : ℕ) : ℤ)).eval (Real.cos (Real.pi / (n + 2 / (T : ℝ)))) /
      (Polynomial.Chebyshev.U ℝ ((s - 1 : ℕ) : ℤ)).eval
        (Real.cos (Real.pi / (n + 2 / (T : ℝ))))

theorem foldExtremalGamma_def (T n j : ℕ) :
    foldExtremalGamma T n j = ∏ s ∈ Finset.Ico 1 j,
      (Polynomial.Chebyshev.U ℝ ((n - s : ℕ) : ℤ)).eval
          (Real.cos (Real.pi / (n + 2 / (T : ℝ)))) /
        (Polynomial.Chebyshev.U ℝ ((s - 1 : ℕ) : ℤ)).eval
          (Real.cos (Real.pi / (n + 2 / (T : ℝ)))) := by rfl

/-- Derivative-ratio factor `b_j` in `B^{(T)}`. -/
noncomputable def foldExtremalBeta (T n j : ℕ) : ℝ :=
  (Polynomial.Chebyshev.U ℝ ((T * (n - j + 1) : ℕ) : ℤ)).derivative.eval
      (Real.cos (Real.pi / ((T : ℝ) * n + 2))) /
    (Polynomial.Chebyshev.U ℝ ((T * n : ℕ) : ℤ)).derivative.eval
      (Real.cos (Real.pi / ((T : ℝ) * n + 2)))

theorem foldExtremalBeta_def (T n j : ℕ) :
    foldExtremalBeta T n j =
      (Polynomial.Chebyshev.U ℝ ((T * (n - j + 1) : ℕ) : ℤ)).derivative.eval
          (Real.cos (Real.pi / ((T : ℝ) * n + 2))) /
        (Polynomial.Chebyshev.U ℝ ((T * n : ℕ) : ℤ)).derivative.eval
          (Real.cos (Real.pi / ((T : ℝ) * n + 2))) := by rfl

/-- General `n`-term `T`-fold symmetric extremal candidate polynomial `B^{(T)}(z)`. -/
noncomputable def foldExtremalPolyBT (T n : ℕ) : ℝ[X] :=
  Polynomial.X + ∑ j ∈ Finset.Icc 2 n,
    Polynomial.C (foldExtremalBeta T n j * foldExtremalGamma T n j) *
      Polynomial.X ^ (1 + (j - 1) * T)

theorem foldExtremalPolyBT_def (T n : ℕ) :
    foldExtremalPolyBT T n = Polynomial.X + ∑ j ∈ Finset.Icc 2 n,
      Polynomial.C (foldExtremalBeta T n j * foldExtremalGamma T n j) *
        Polynomial.X ^ (1 + (j - 1) * T) := by rfl

/-- Trigonometric product formula for `foldExtremalGamma` when `1 ≤ T`, `2 ≤ n`, `j ≤ n`. -/
theorem foldExtremalGamma_eq_sin_div {T n j : ℕ} (hT : 1 ≤ T) (hn : 2 ≤ n) (hj : j ≤ n) :
    foldExtremalGamma T n j = ∏ s ∈ Finset.Ico 1 j,
      Real.sin (Real.pi * ((s : ℝ) + 2 / (T : ℝ) - 1) / ((n : ℝ) + 2 / (T : ℝ))) /
        Real.sin (Real.pi * (s : ℝ) / ((n : ℝ) + 2 / (T : ℝ))) := by
  rw [foldExtremalGamma_def]; refine Finset.prod_congr rfl fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
  have hs_lt : s < j := (Finset.mem_Ico.mp hs).2
  let θ : ℝ := Real.pi / ((n : ℝ) + 2 / (T : ℝ))
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hden_pos : (0 : ℝ) < (n : ℝ) + 2 / (T : ℝ) := by positivity
  have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos
    (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn, div_pos two_pos hT_pos])
  have hsinθ : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hden_pos) hθ_lt).ne'
  have h1 : (Polynomial.Chebyshev.U ℝ ((n - s : ℕ) : ℤ)).eval (Real.cos θ) =
      Real.sin (((n : ℝ) - s + 1) * θ) / Real.sin θ := by
    rw [U_eval_cos_eq_div hsinθ, Nat.cast_sub (by omega : s ≤ n)]
  have h2 : (Polynomial.Chebyshev.U ℝ ((s - 1 : ℕ) : ℤ)).eval (Real.cos θ) =
      Real.sin ((s : ℝ) * θ) / Real.sin θ := by
    rw [U_eval_cos_eq_div hsinθ, Nat.cast_sub hs1]
    rw [show (((s : ℝ) - (1 : ℕ) + 1) * θ) = (s : ℝ) * θ by push_cast; ring]
  have hsin_pi : Real.sin (((n : ℝ) - s + 1) * θ) =
      Real.sin (Real.pi * ((s : ℝ) + 2 / (T : ℝ) - 1) / ((n : ℝ) + 2 / (T : ℝ))) := by
    rw [show ((n : ℝ) - s + 1) * θ = Real.pi - Real.pi * ((s : ℝ) + 2 / (T : ℝ) - 1) /
      ((n : ℝ) + 2 / (T : ℝ)) by dsimp [θ]; field_simp [hden_pos.ne', hT_pos.ne']; ring,
      Real.sin_pi_sub]
  rw [h1, h2, hsin_pi, div_div_div_cancel_right₀ hsinθ]; congr 2; dsimp [θ]; ring

private lemma prod_Ico_sin_ratio (θ : ℝ) (h1 : Real.sin θ ≠ 0) {j : ℕ} (hj : 1 ≤ j)
    (hne : ∀ s ∈ Finset.Ico 1 j, Real.sin ((s : ℝ) * θ) ≠ 0) :
    ∏ s ∈ Finset.Ico 1 j, Real.sin (((s + 1 : ℕ) : ℝ) * θ) / Real.sin ((s : ℝ) * θ) =
      Real.sin ((j : ℝ) * θ) / Real.sin θ := by
  induction j, hj using Nat.le_induction with
  | base => simp [div_self h1]
  | succ k hk ih =>
    rw [Finset.prod_Ico_succ_top hk, ih fun s hs ↦ hne s (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hs).1, (Finset.mem_Ico.mp hs).2.trans (Nat.lt_succ_self k)⟩)]
    have hk_ne : Real.sin ((k : ℝ) * θ) ≠ 0 := hne k (Finset.mem_Ico.mpr ⟨hk, Nat.lt_succ_self k⟩)
    push_cast; field_simp [hk_ne, h1]

/-- At `T = 1`, `foldExtremalPolyBT 1 n` coincides with `chebyshevExtremalPolyQN n`. -/
theorem foldExtremalPolyBT_one (n : ℕ) : foldExtremalPolyBT 1 n = chebyshevExtremalPolyQN n := by
  rw [foldExtremalPolyBT_def, chebyshevExtremalPolyQN_def]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1; have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
  rw [show 1 + (j - 1) * 1 = j by omega]
  have hb : foldExtremalBeta 1 n j =
      (Polynomial.Chebyshev.U ℝ ((n - j + 1 : ℕ) : ℤ)).derivative.eval
          (Real.cos (Real.pi / (n + 2))) /
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).derivative.eval (Real.cos (Real.pi / (n + 2))) := by
    rw [foldExtremalBeta_def]; simp [one_mul, Nat.cast_one]
  have hg : foldExtremalGamma 1 n j =
      (Polynomial.Chebyshev.U ℝ ((j - 1 : ℕ) : ℤ)).eval (Real.cos (Real.pi / (n + 2))) := by
    rw [foldExtremalGamma_eq_sin_div (by omega) (hj2.trans hj_le) hj_le]
    let θ : ℝ := Real.pi / ((n : ℝ) + 2)
    have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
    have hsinθ : Real.sin θ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hθ_pos (div_lt_self Real.pi_pos (by linarith))).ne'
    have hprod_eq : ∏ s ∈ Finset.Ico 1 j,
          Real.sin (Real.pi * ((s : ℝ) + 2 / ((1 : ℕ) : ℝ) - 1) / ((n : ℝ) + 2 / ((1 : ℕ) : ℝ))) /
            Real.sin (Real.pi * (s : ℝ) / ((n : ℝ) + 2 / ((1 : ℕ) : ℝ))) =
        ∏ s ∈ Finset.Ico 1 j, Real.sin (((s + 1 : ℕ) : ℝ) * θ) / Real.sin ((s : ℝ) * θ) := by
      refine Finset.prod_congr rfl fun s _ ↦ ?_; dsimp [θ]; push_cast
      rw [show Real.pi * ((s : ℝ) + 2 / 1 - 1) / ((n : ℝ) + 2 / 1) =
          ((s : ℝ) + 1) * (Real.pi / ((n : ℝ) + 2)) by ring,
        show Real.pi * (s : ℝ) / ((n : ℝ) + 2 / 1) = (s : ℝ) * (Real.pi / ((n : ℝ) + 2)) by ring]
    rw [hprod_eq, prod_Ico_sin_ratio θ hsinθ (by omega) fun s hs ↦ (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos (by exact_mod_cast (by have := (Finset.mem_Ico.mp hs).1; omega : 0 < s)) hθ_pos)
      (by dsimp [θ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [Real.pi_pos, show (s : ℝ) < (n : ℝ) by
            exact_mod_cast (Finset.mem_Ico.mp hs).2.trans_le hj_le])).ne']
    rw [U_eval_cos_eq_div hsinθ (j - 1), Nat.cast_sub (by omega : 1 ≤ j)]
    rw [show (((j : ℝ) - (1 : ℕ) + 1) * θ) = (j : ℝ) * θ by push_cast; ring]
  rw [hb, hg]

/-- At `T = 2`, `foldExtremalPolyBT 2 n` coincides with `oddExtremalPolyF0 n`. -/
theorem foldExtremalPolyBT_two (n : ℕ) : foldExtremalPolyBT 2 n = oddExtremalPolyF0 n := by
  rw [foldExtremalPolyBT_def, oddExtremalPolyF0_def]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1; have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hg : foldExtremalGamma 2 n j = 1 := by
    rw [foldExtremalGamma_eq_sin_div (by omega) (hj2.trans hj_le) hj_le]
    refine Finset.prod_eq_one fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
    have hs_lt : s < n := (Finset.mem_Ico.mp hs).2.trans_le hj_le
    rw [show (s : ℝ) + 2 / ((2 : ℕ) : ℝ) - 1 = (s : ℝ) by norm_num, div_self]
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, show (s : ℝ) < (n : ℝ) by exact_mod_cast hs_lt]
  have hb : foldExtremalBeta 2 n j =
      (Polynomial.Chebyshev.U ℝ ((2 * (n - j + 1) : ℕ) : ℤ)).derivative.eval
          (Real.cos (Real.pi / (2 * (n : ℝ) + 2))) /
        (Polynomial.Chebyshev.U ℝ ((2 * n : ℕ) : ℤ)).derivative.eval
          (Real.cos (Real.pi / (2 * (n : ℝ) + 2))) := by
    rw [foldExtremalBeta_def]; simp [mul_comm]
  rw [show 1 + (j - 1) * 2 = 2 * j - 1 by omega, hg, mul_one, hb]

end Papers.arxiv_2206_01697
