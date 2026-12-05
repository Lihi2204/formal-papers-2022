module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Bisecting horn angles",
   arXiv:2206.09499 (v1), https://arxiv.org/abs/2206.09499, DOI:
   https://doi.org/10.1080/07468342.2020.1700745. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09499.KasnerInvariant.ConformalLaws

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Non-Degenerate Concrete Witnesses for Kasner's Conformal Invariant

This module provides explicit, non-degenerate witnesses instantiating all main invariance theorems
for Kasner's conformal invariant (`main.tex`, Section 3,
, line 224) on the horn angle formed at `t₀ = 0` by `γ₁(t) = (t, t ^ 3 / 6)`
(`κ₁(0) = 0`, `κ̇₁(0) = 1`) and `γ₂(t) = (t, t ^ 2 / 2)` (`κ₂(0) = 1`, `κ̇₂(0) = 0`):

- `Papers.arxiv_2206_09499.kasnerConformalInvariant_nonvacuous_witness`: instantiates
  `kasnerConformalInvariant_holomorphic_comp` under `f(z) = z ^ 2 + z`.
- `Papers.arxiv_2206_09499.kasnerConformalInvariant_nonvacuous_shift_witness`: instantiates both
  `kasnerConformalInvariant_holomorphic_comp` and `kasnerConformalInvariant_antiholomorphic_comp`
  under `g(z) = Complex.I * z ^ 2 + 2 * z`, explicitly verifying nontrivial curvature and
  arclength-derivative shifts.
- `Papers.arxiv_2206_09499.kasnerConformalInvariant_conformalAt_nonvacuous_witness`: instantiates
  `conformalAt_preserves_angle`, `kasnerConformalInvariant_conformalAt_of_orientPres`,
  `kasnerConformalInvariant_conformalAt_of_orientRev`, and
  `abs_kasnerConformalInvariant_conformalAt_comp` both on a non-linear orientation-preserving planar
  conformal map and directly on circle inversion `EuclideanGeometry.inversion c R` (`c = (0, -1)`,
  `R = 2`).

## Source correspondence

- `main.tex` (`arXiv:2206.09499`), Section 3 (,
  line 224). All declarations are proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_09499

open EuclideanGeometry Filter Topology
open scoped Real InnerProductSpace EuclideanSpace

section NonvacuousWitness

private lemma hasDerivAt_toLp_fin2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f s, g s]) (WithLp.toLp 2 ![f', g']) t := by
  have hfun : (fun s ↦ WithLp.toLp 2 ![f s, g s]) =
      fun s ↦ f s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hval : WithLp.toLp 2 ![f', g'] =
      f' • EuclideanSpace.basisFun (Fin 2) ℝ 0 + g' • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun, hval]
  exact (hf.smul_const _).add (hg.smul_const _)

private lemma contDiff_toLp_fin2 {f g : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun s ↦ WithLp.toLp 2 ![f s, g s]) := by
  have hfun : (fun s ↦ WithLp.toLp 2 ![f s, g s]) =
      fun s ↦ f s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun]
  exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

private lemma norm_sq_toLp_fin2 (x y : ℝ) :
    ‖WithLp.toLp 2 ![x, y]‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq]

private lemma arclengthDerivCurvature_zero_of_unit_speed
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {c' : ℝ}
    (hnorm0 : ‖deriv γ 0‖ = 1)
    (hcross : HasDerivAt (fun t ↦ planarCross (deriv γ t) (deriv (deriv γ) t)) c' 0)
    (hsq : HasDerivAt (fun t ↦ ‖deriv γ t‖ ^ 2) 0 0) :
    arclengthDerivCurvature γ 0 = c' := by
  rw [arclengthDerivCurvature_of_norm_deriv_eq_one hnorm0]
  have hsqrt : HasDerivAt (fun t ↦ ‖deriv γ t‖) 0 0 := by
    have h1 :=
      (Real.hasDerivAt_sqrt (by rw [hnorm0]; norm_num : ‖deriv γ 0‖ ^ 2 ≠ 0)).comp 0 hsq
    convert h1 using 1
    · ext t; rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
    · ring
  have hnorm3 : HasDerivAt (fun t ↦ ‖deriv γ t‖ ^ 3) 0 0 := by
    convert hsqrt.pow 3 using 1
    rw [hnorm0]; ring
  have hdiv := hcross.div hnorm3 (by rw [hnorm0]; norm_num)
  have hcurv : planarSignedCurvature γ =
      (fun t ↦ planarCross (deriv γ t) (deriv (deriv γ) t)) / fun t ↦ ‖deriv γ t‖ ^ 3 :=
    funext (planarSignedCurvature_def γ)
  rw [hcurv, hdiv.deriv, hnorm0]
  norm_num

private lemma stdHornAngle_props :
    let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, t ^ 3 / 6]
    let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, t ^ 2 / 2]
    let t₀ : ℝ := 0
    ContDiffAt ℝ 3 γ₁ t₀ ∧ ContDiffAt ℝ 3 γ₂ t₀ ∧ γ₁ t₀ = γ₂ t₀ ∧
      deriv γ₁ t₀ ≠ 0 ∧ deriv γ₂ t₀ ≠ 0 ∧ planarUnitTangent γ₁ t₀ = planarUnitTangent γ₂ t₀ ∧
      planarSignedCurvature γ₁ t₀ = 0 ∧ arclengthDerivCurvature γ₁ t₀ = 1 ∧
      planarSignedCurvature γ₂ t₀ = 1 ∧ arclengthDerivCurvature γ₂ t₀ = 0 ∧
      arclengthDerivCurvature γ₁ t₀ ≠ arclengthDerivCurvature γ₂ t₀ ∧
      kasnerConformalInvariant γ₁ γ₂ t₀ = 1 ∧
      planeToComplex (planarUnitTangent γ₁ t₀) = 1 ∧
      planeToComplex (γ₁ t₀) = 0 := by
  intro γ₁ γ₂ t₀
  have hγ₁_c3 : ContDiffAt ℝ 3 γ₁ t₀ :=
    (contDiff_toLp_fin2 contDiff_id ((contDiff_id.pow 3).div_const 6)).contDiffAt.of_le
      (by norm_num)
  have hγ₂_c3 : ContDiffAt ℝ 3 γ₂ t₀ :=
    (contDiff_toLp_fin2 contDiff_id ((contDiff_id.pow 2).div_const 2)).contDiffAt.of_le
      (by norm_num)
  have hpt : γ₁ t₀ = γ₂ t₀ := by ext i; fin_cases i <;> simp [γ₁, γ₂, t₀]
  have hd1_γ₁ : deriv γ₁ = fun t ↦ WithLp.toLp 2 ![1, t ^ 2 / 2] := funext fun t ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
      convert (hasDerivAt_pow 3 t).div_const (6 : ℝ) using 1; ring
    exact (hasDerivAt_toLp_fin2 (hasDerivAt_id t) h2).deriv
  have hd1_γ₂ : deriv γ₂ = fun t ↦ WithLp.toLp 2 ![1, t] := funext fun t ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
    exact (hasDerivAt_toLp_fin2 (hasDerivAt_id t) h2).deriv
  have hd2_γ₁ : deriv (deriv γ₁) = fun t ↦ WithLp.toLp 2 ![0, t] := funext fun t ↦ by
    rw [hd1_γ₁]
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
    exact (hasDerivAt_toLp_fin2 (hasDerivAt_const t (1 : ℝ)) h2).deriv
  have hd2_γ₂ : deriv (deriv γ₂) = fun _ ↦ WithLp.toLp 2 ![0, 1] := funext fun t ↦ by
    rw [hd1_γ₂]
    exact (hasDerivAt_toLp_fin2 (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id t)).deriv
  have hnorm1_0 : ‖deriv γ₁ t₀‖ = 1 := by
    have hsq : ‖deriv γ₁ t₀‖ ^ 2 = 1 := by rw [hd1_γ₁, norm_sq_toLp_fin2]; simp [t₀]
    nlinarith [norm_nonneg (deriv γ₁ t₀)]
  have hnorm2_0 : ‖deriv γ₂ t₀‖ = 1 := by
    have hsq : ‖deriv γ₂ t₀‖ ^ 2 = 1 := by rw [hd1_γ₂, norm_sq_toLp_fin2]; simp [t₀]
    nlinarith [norm_nonneg (deriv γ₂ t₀)]
  have hγ₁' : deriv γ₁ t₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm1_0]; exact one_ne_zero)
  have hγ₂' : deriv γ₂ t₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm2_0]; exact one_ne_zero)
  have htan : planarUnitTangent γ₁ t₀ = planarUnitTangent γ₂ t₀ := by
    rw [planarUnitTangent_of_norm_deriv_eq_one hnorm1_0,
      planarUnitTangent_of_norm_deriv_eq_one hnorm2_0, hd1_γ₁, hd1_γ₂]
    ext i; fin_cases i <;> simp [t₀]
  have hT₁_eq : planeToComplex (planarUnitTangent γ₁ t₀) = 1 := by
    rw [planarUnitTangent_of_norm_deriv_eq_one hnorm1_0, hd1_γ₁]
    apply Complex.ext <;> simp [t₀]
  have hz0_eq : planeToComplex (γ₁ t₀) = 0 := by apply Complex.ext <;> simp [γ₁, t₀]
  have hκ₁_0 : planarSignedCurvature γ₁ t₀ = 0 := by
    rw [planarSignedCurvature_of_norm_deriv_eq_one hnorm1_0, hd2_γ₁, hd1_γ₁, planarCross_def]
    simp [t₀]
  have hκ₂_0 : planarSignedCurvature γ₂ t₀ = 1 := by
    rw [planarSignedCurvature_of_norm_deriv_eq_one hnorm2_0, hd2_γ₂, hd1_γ₂, planarCross_def]
    simp [t₀]
  have hκ₁_dot : arclengthDerivCurvature γ₁ t₀ = 1 := by
    refine arclengthDerivCurvature_zero_of_unit_speed hnorm1_0 ?_ ?_
    · have heq : (fun t ↦ planarCross (deriv γ₁ t) (deriv (deriv γ₁) t)) = id :=
        funext fun t ↦ by rw [hd2_γ₁, hd1_γ₁, planarCross_def]; simp
      exact heq ▸ hasDerivAt_id 0
    · have heq : (fun t ↦ ‖deriv γ₁ t‖ ^ 2) = fun t ↦ 1 + (t ^ 2 / 2) ^ 2 :=
        funext fun t ↦ by rw [hd1_γ₁, norm_sq_toLp_fin2, one_pow]
      rw [heq]
      have hsub : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) 0 0 := by
        convert (hasDerivAt_pow 2 (0 : ℝ)).div_const (2 : ℝ) using 1; simp
      simpa using (hsub.pow 2).const_add (1 : ℝ)
  have hκ₂_dot : arclengthDerivCurvature γ₂ t₀ = 0 := by
    refine arclengthDerivCurvature_zero_of_unit_speed hnorm2_0 ?_ ?_
    · have heq : (fun t ↦ planarCross (deriv γ₂ t) (deriv (deriv γ₂) t)) = fun _ ↦ 1 :=
        funext fun t ↦ by rw [hd2_γ₂, hd1_γ₂, planarCross_def]; simp
      exact heq ▸ hasDerivAt_const 0 (1 : ℝ)
    · have heq : (fun t ↦ ‖deriv γ₂ t‖ ^ 2) = fun t ↦ 1 + t ^ 2 :=
        funext fun t ↦ by rw [hd1_γ₂, norm_sq_toLp_fin2, one_pow]
      rw [heq]
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add (1 : ℝ)
  have hden : arclengthDerivCurvature γ₁ t₀ ≠ arclengthDerivCurvature γ₂ t₀ := by
    rw [hκ₁_dot, hκ₂_dot]; norm_num
  have hkasner : kasnerConformalInvariant γ₁ γ₂ t₀ = 1 := by
    rw [kasnerConformalInvariant_def, hκ₁_0, hκ₂_0, hκ₁_dot, hκ₂_dot]; norm_num
  exact ⟨hγ₁_c3, hγ₂_c3, hpt, hγ₁', hγ₂', htan, hκ₁_0, hκ₁_dot, hκ₂_0, hκ₂_dot, hden, hkasner,
    hT₁_eq, hz0_eq⟩

/-- **Non-degenerate concrete witness (`main.tex` line 224)**: instantiates
`kasnerConformalInvariant_holomorphic_comp` on the horn angle formed at `t₀ = 0` by
`γ₁(t) = (t, t ^ 3 / 6)` (`κ₁(0) = 0`, `κ̇₁(0) = 1`) and `γ₂(t) = (t, t ^ 2 / 2)`
(`κ₂(0) = 1`, `κ̇₂(0) = 0`) under the genuinely non-linear holomorphic map `f(z) = z ^ 2 + z`
(`f'(0) = 1 ≠ 0`, `f''(0) = 2 ≠ 0`), verifying all regularity, tangency, non-vanishing
denominator (`1 ≠ 0`), and conformal invariance (`kasnerConformalInvariant = 1`) conditions. -/
theorem kasnerConformalInvariant_nonvacuous_witness :
    let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, t ^ 3 / 6]
    let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, t ^ 2 / 2]
    let t₀ : ℝ := 0
    let f : ℂ → ℂ := fun z ↦ z ^ 2 + z
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ planeToComplex.symm (f (planeToComplex p))
    ContDiffAt ℝ 3 γ₁ t₀ ∧ ContDiffAt ℝ 3 γ₂ t₀ ∧ γ₁ t₀ = γ₂ t₀ ∧
      deriv γ₁ t₀ ≠ 0 ∧ deriv γ₂ t₀ ≠ 0 ∧ planarUnitTangent γ₁ t₀ = planarUnitTangent γ₂ t₀ ∧
      AnalyticAt ℂ f (planeToComplex (γ₁ t₀)) ∧ deriv f (planeToComplex (γ₁ t₀)) ≠ 0 ∧
      deriv (deriv f) (planeToComplex (γ₁ t₀)) ≠ 0 ∧
      planarSignedCurvature γ₁ t₀ = 0 ∧ arclengthDerivCurvature γ₁ t₀ = 1 ∧
      planarSignedCurvature γ₂ t₀ = 1 ∧ arclengthDerivCurvature γ₂ t₀ = 0 ∧
      arclengthDerivCurvature γ₁ t₀ ≠ arclengthDerivCurvature γ₂ t₀ ∧
      kasnerConformalInvariant γ₁ γ₂ t₀ = 1 ∧
      kasnerConformalInvariant (F ∘ γ₁) (F ∘ γ₂) t₀ = 1 := by
  intro γ₁ γ₂ t₀ f F
  obtain ⟨hγ₁_c3, hγ₂_c3, hpt, hγ₁', hγ₂', htan, hκ₁_0, hκ₁_dot, hκ₂_0, hκ₂_dot, hden, hkasner,
    _, hz0_eq⟩ := stdHornAngle_props
  have hf_an : AnalyticAt ℂ f (planeToComplex (γ₁ t₀)) :=
    (analyticAt_id.pow 2).add analyticAt_id
  have hdf_eq : deriv f = fun z : ℂ ↦ 2 * z + 1 := funext fun z ↦ by
    have h : HasDerivAt f (2 * z + 1) z := by
      convert (hasDerivAt_pow 2 z).add (hasDerivAt_id z) using 1 <;> [rfl; ring]
    exact h.deriv
  have hf' : deriv f (planeToComplex (γ₁ t₀)) ≠ 0 := by rw [hdf_eq, hz0_eq]; simp
  have hf'' : deriv (deriv f) (planeToComplex (γ₁ t₀)) ≠ 0 := by
    have hd2f : HasDerivAt (deriv f) 2 (planeToComplex (γ₁ t₀)) := by
      rw [hdf_eq]
      simpa using ((hasDerivAt_id (planeToComplex (γ₁ t₀))).const_mul (2 : ℂ)).add_const (1 : ℂ)
    rw [hd2f.deriv]; norm_num
  have hkasner_F : kasnerConformalInvariant (F ∘ γ₁) (F ∘ γ₂) t₀ = 1 :=
    (kasnerConformalInvariant_holomorphic_comp hγ₁_c3 hγ₂_c3 hpt hγ₁' hγ₂' htan hf_an hf'
      hden).trans hkasner
  exact ⟨hγ₁_c3, hγ₂_c3, hpt, hγ₁', hγ₂', htan, hf_an, hf', hf'',
    hκ₁_0, hκ₁_dot, hκ₂_0, hκ₂_dot, hden, hkasner, hkasner_F⟩

/-- **Non-degenerate shifting witness (`main.tex` line 224)**: instantiates both
`kasnerConformalInvariant_holomorphic_comp` and `kasnerConformalInvariant_antiholomorphic_comp`
on `γ₁(t) = (t, t ^ 3 / 6)` and `γ₂(t) = (t, t ^ 2 / 2)` at `t₀ = 0` with
`g(z) = Complex.I * z ^ 2 + 2 * z` (`‖g'(0)‖ = 2 ≠ 1`, `g''(0) = 2 * I`), verifying explicitly
that signed curvatures shift (`0 ↦ 1 / 2` and `1 ↦ 1` under `G`; `0 ↦ 1 / 2` and `1 ↦ 0`
under `H`) and arclength curvature derivatives shift (`1 ↦ 1 / 4` and `0 ↦ 0` under `G`;
`1 ↦ -(1 / 4)` and `0 ↦ 0` under `H`), while `kasnerConformalInvariant` is preserved (`= 1` for
holomorphic `G`, `= -1` and `|...| = 1` for anti-holomorphic `H`). -/
theorem kasnerConformalInvariant_nonvacuous_shift_witness :
    let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, t ^ 3 / 6]
    let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, t ^ 2 / 2]
    let t₀ : ℝ := 0
    let g : ℂ → ℂ := fun z ↦ Complex.I * z ^ 2 + 2 * z
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ planeToComplex.symm (g (planeToComplex p))
    let H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ planeToComplex.symm (g (star (planeToComplex p)))
    ContDiffAt ℝ 3 γ₁ t₀ ∧ ContDiffAt ℝ 3 γ₂ t₀ ∧ γ₁ t₀ = γ₂ t₀ ∧
      deriv γ₁ t₀ ≠ 0 ∧ deriv γ₂ t₀ ≠ 0 ∧ planarUnitTangent γ₁ t₀ = planarUnitTangent γ₂ t₀ ∧
      AnalyticAt ℂ g (planeToComplex (γ₁ t₀)) ∧
      AnalyticAt ℂ g (star (planeToComplex (γ₁ t₀))) ∧
      ‖deriv g (planeToComplex (γ₁ t₀))‖ = 2 ∧
      ‖deriv g (planeToComplex (γ₁ t₀))‖ ≠ 1 ∧
      deriv g (planeToComplex (γ₁ t₀)) ≠ 0 ∧
      deriv g (star (planeToComplex (γ₁ t₀))) ≠ 0 ∧
      deriv (deriv g) (planeToComplex (γ₁ t₀)) = 2 * Complex.I ∧
      planarSignedCurvature γ₁ t₀ = 0 ∧ arclengthDerivCurvature γ₁ t₀ = 1 ∧
      planarSignedCurvature γ₂ t₀ = 1 ∧ arclengthDerivCurvature γ₂ t₀ = 0 ∧
      arclengthDerivCurvature γ₁ t₀ ≠ arclengthDerivCurvature γ₂ t₀ ∧
      planarSignedCurvature (G ∘ γ₁) t₀ = 1 / 2 ∧
      planarSignedCurvature (G ∘ γ₂) t₀ = 1 ∧
      planarSignedCurvature (G ∘ γ₁) t₀ ≠ planarSignedCurvature γ₁ t₀ ∧
      arclengthDerivCurvature (G ∘ γ₁) t₀ = 1 / 4 ∧
      arclengthDerivCurvature (G ∘ γ₂) t₀ = 0 ∧
      arclengthDerivCurvature (G ∘ γ₁) t₀ ≠ arclengthDerivCurvature γ₁ t₀ ∧
      planarSignedCurvature (H ∘ γ₁) t₀ = 1 / 2 ∧
      planarSignedCurvature (H ∘ γ₂) t₀ = 0 ∧
      planarSignedCurvature (H ∘ γ₁) t₀ ≠ planarSignedCurvature γ₁ t₀ ∧
      planarSignedCurvature (H ∘ γ₂) t₀ ≠ planarSignedCurvature γ₂ t₀ ∧
      arclengthDerivCurvature (H ∘ γ₁) t₀ = -(1 / 4) ∧
      arclengthDerivCurvature (H ∘ γ₂) t₀ = 0 ∧
      arclengthDerivCurvature (H ∘ γ₁) t₀ ≠ arclengthDerivCurvature γ₁ t₀ ∧
      kasnerConformalInvariant γ₁ γ₂ t₀ = 1 ∧
      kasnerConformalInvariant (G ∘ γ₁) (G ∘ γ₂) t₀ = 1 ∧
      kasnerConformalInvariant (H ∘ γ₁) (H ∘ γ₂) t₀ = -1 ∧
      |kasnerConformalInvariant (H ∘ γ₁) (H ∘ γ₂) t₀| = 1 := by
  intro γ₁ γ₂ t₀ g G H
  obtain ⟨hγ₁_c3, hγ₂_c3, hpt, hγ₁', hγ₂', htan, hκ₁_0, hκ₁_dot, hκ₂_0, hκ₂_dot, hden, hkasner,
    hT₁_eq, hz0_eq⟩ := stdHornAngle_props
  have hz0_star : star (planeToComplex (γ₁ t₀)) = 0 := by rw [hz0_eq, star_zero]
  have hz2_eq : planeToComplex (γ₂ t₀) = 0 := by apply Complex.ext <;> simp [γ₂, t₀]
  have hz2_star : star (planeToComplex (γ₂ t₀)) = 0 := by rw [hz2_eq, star_zero]
  have hg_an : AnalyticAt ℂ g (planeToComplex (γ₁ t₀)) :=
    ((analyticAt_const.mul (analyticAt_id.pow 2)).add (analyticAt_const.mul analyticAt_id))
  have hg_an_star : AnalyticAt ℂ g (star (planeToComplex (γ₁ t₀))) := by
    rw [hz0_star]; exact hz0_eq ▸ hg_an
  have hdg_eq : deriv g = fun z : ℂ ↦ 2 * Complex.I * z + 2 := funext fun z ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ Complex.I * w ^ 2) (Complex.I * (2 * z ^ (2 - 1))) z :=
      (hasDerivAt_pow 2 z).const_mul Complex.I
    have h2 : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) * w) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
    have h : HasDerivAt g (2 * Complex.I * z + 2) z := by
      convert h1.add h2 using 1
      ring
    exact h.deriv
  have hd2g_eq : deriv (deriv g) = fun _ : ℂ ↦ 2 * Complex.I := funext fun z ↦ by
    rw [hdg_eq]
    have h : HasDerivAt (fun w : ℂ ↦ 2 * Complex.I * w + 2) (2 * Complex.I) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * Complex.I)).add_const (2 : ℂ)
    exact h.deriv
  have hg'_val : deriv g (planeToComplex (γ₁ t₀)) = 2 := by rw [hdg_eq, hz0_eq]; ring
  have hg'_norm : ‖deriv g (planeToComplex (γ₁ t₀))‖ = 2 := by rw [hg'_val]; norm_num
  have hg'_norm_ne : ‖deriv g (planeToComplex (γ₁ t₀))‖ ≠ 1 := by rw [hg'_norm]; norm_num
  have hg' : deriv g (planeToComplex (γ₁ t₀)) ≠ 0 := by rw [hg'_val]; norm_num
  have hg'_star : deriv g (star (planeToComplex (γ₁ t₀))) ≠ 0 := by
    rw [hz0_star, hdg_eq]; norm_num
  have hg'' : deriv (deriv g) (planeToComplex (γ₁ t₀)) = 2 * Complex.I := by rw [hd2g_eq]
  have hg'_val0 : deriv g 0 = 2 := by rw [hdg_eq]; ring
  have hg'_norm0 : ‖deriv g 0‖ = 2 := by rw [hg'_val0]; norm_num
  have hg''_0 : deriv (deriv g) 0 = 2 * Complex.I := by rw [hd2g_eq]
  have hg_an2 : AnalyticAt ℂ g (planeToComplex (γ₂ t₀)) := by
    rw [hz2_eq]; exact hz0_eq ▸ hg_an
  have hg'2 : deriv g (planeToComplex (γ₂ t₀)) ≠ 0 := by rw [hz2_eq, hdg_eq]; norm_num
  have hg_an_star2 : AnalyticAt ℂ g (star (planeToComplex (γ₂ t₀))) := by
    rw [hz2_star]; exact hz0_eq ▸ hg_an
  have hg'_star2 : deriv g (star (planeToComplex (γ₂ t₀))) ≠ 0 := by
    rw [hz2_star, hdg_eq]; norm_num
  have hlog_deriv : deriv (fun z ↦ deriv (deriv g) z / deriv g z) 0 = 1 := by
    have heq : (fun z ↦ deriv (deriv g) z / deriv g z) =
        fun z : ℂ ↦ (2 * Complex.I) * (2 * Complex.I * z + 2)⁻¹ :=
      funext fun z ↦ by rw [hd2g_eq, hdg_eq, div_eq_mul_inv]
    have hlin : HasDerivAt (fun z : ℂ ↦ 2 * Complex.I * z + 2) (2 * Complex.I) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * Complex.I)).add_const (2 : ℂ)
    have hinv : HasDerivAt (fun z : ℂ ↦ (2 * Complex.I) * (2 * Complex.I * z + 2)⁻¹)
        ((2 * Complex.I) * (-(2 * Complex.I) / (2 * Complex.I * 0 + 2) ^ 2)) 0 :=
      (hlin.inv (by norm_num)).const_mul (2 * Complex.I)
    rw [heq, hinv.deriv]
    apply Complex.ext <;> simp <;> norm_num
  have him : ((2 * Complex.I / (2 : ℂ)) * 1).im = 1 := by ring_nf; simp
  have hκ_G1 : planarSignedCurvature (G ∘ γ₁) t₀ = 1 / 2 := by
    change planarSignedCurvature (fun t ↦ planeToComplex.symm (g (planeToComplex (γ₁ t)))) t₀ =
      1 / 2
    rw [planarSignedCurvature_holomorphic_comp (hγ₁_c3.of_le (by norm_num)) hγ₁' hg_an hg',
      hg'_norm, hκ₁_0, hg'', hg'_val, hT₁_eq, him]
    norm_num
  have hκ_G2 : planarSignedCurvature (G ∘ γ₂) t₀ = 1 := by
    change planarSignedCurvature (fun t ↦ planeToComplex.symm (g (planeToComplex (γ₂ t)))) t₀ = 1
    have h2 := planarSignedCurvature_holomorphic_comp (γ := γ₂) (t₀ := t₀)
      (hγ₂_c3.of_le (by norm_num)) hγ₂' hg_an2 hg'2
    rw [h2, hz2_eq, hg'_norm0, hκ₂_0, hg''_0, hg'_val0, ← htan, hT₁_eq, him]
    norm_num
  have hκ_G1_ne : planarSignedCurvature (G ∘ γ₁) t₀ ≠ planarSignedCurvature γ₁ t₀ := by
    rw [hκ_G1, hκ₁_0]; norm_num
  have hκdot_G1 : arclengthDerivCurvature (G ∘ γ₁) t₀ = 1 / 4 := by
    change arclengthDerivCurvature
      (fun t ↦ planeToComplex.symm (g (planeToComplex (γ₁ t)))) t₀ = 1 / 4
    rw [arclengthDerivCurvature_holomorphic_comp hγ₁_c3 hγ₁' hg_an hg', hg'_norm, hκ₁_dot,
      hz0_eq, hlog_deriv, hd2g_eq, hdg_eq, hT₁_eq]
    norm_num [Complex.div_im, Complex.div_re]
  have hκdot_G2 : arclengthDerivCurvature (G ∘ γ₂) t₀ = 0 := by
    change arclengthDerivCurvature
      (fun t ↦ planeToComplex.symm (g (planeToComplex (γ₂ t)))) t₀ = 0
    have h2 := arclengthDerivCurvature_holomorphic_comp (γ := γ₂) (t₀ := t₀)
      hγ₂_c3 hγ₂' hg_an2 hg'2
    rw [h2, hz2_eq, hg'_norm0, hκ₂_dot, hlog_deriv, hd2g_eq, hdg_eq, ← htan, hT₁_eq]
    norm_num [Complex.div_im, Complex.div_re]
  have hκdot_G1_ne : arclengthDerivCurvature (G ∘ γ₁) t₀ ≠ arclengthDerivCurvature γ₁ t₀ := by
    rw [hκdot_G1, hκ₁_dot]; norm_num
  have hκ_H1 : planarSignedCurvature (H ∘ γ₁) t₀ = 1 / 2 := by
    change planarSignedCurvature
      (fun t ↦ planeToComplex.symm (g (star (planeToComplex (γ₁ t))))) t₀ = 1 / 2
    rw [planarSignedCurvature_antiholomorphic_comp (hγ₁_c3.of_le (by norm_num)) hγ₁'
        hg_an_star hg'_star, hz0_star, ← hz0_eq, hg'_norm, hκ₁_0, hg'', hg'_val, hT₁_eq,
      star_one, him]
    norm_num
  have hκ_H2 : planarSignedCurvature (H ∘ γ₂) t₀ = 0 := by
    change planarSignedCurvature
      (fun t ↦ planeToComplex.symm (g (star (planeToComplex (γ₂ t))))) t₀ = 0
    have h2 := planarSignedCurvature_antiholomorphic_comp (γ := γ₂) (t₀ := t₀)
      (hγ₂_c3.of_le (by norm_num)) hγ₂' hg_an_star2 hg'_star2
    rw [h2, hz2_star, hg'_norm0, hκ₂_0, hg''_0, hg'_val0, ← htan, hT₁_eq, star_one, him]
    norm_num
  have hκ_H1_ne : planarSignedCurvature (H ∘ γ₁) t₀ ≠ planarSignedCurvature γ₁ t₀ := by
    rw [hκ_H1, hκ₁_0]; norm_num
  have hκ_H2_ne : planarSignedCurvature (H ∘ γ₂) t₀ ≠ planarSignedCurvature γ₂ t₀ := by
    rw [hκ_H2, hκ₂_0]; norm_num
  have hκdot_H1 : arclengthDerivCurvature (H ∘ γ₁) t₀ = -(1 / 4) := by
    change arclengthDerivCurvature
      (fun t ↦ planeToComplex.symm (g (star (planeToComplex (γ₁ t))))) t₀ = -(1 / 4)
    rw [arclengthDerivCurvature_antiholomorphic_comp hγ₁_c3 hγ₁' hg_an_star hg'_star,
      hz0_star, ← hz0_eq, hg'_norm, hκ₁_dot, hz0_eq, hlog_deriv, hd2g_eq, hdg_eq, hT₁_eq,
      star_one]
    norm_num [Complex.div_im, Complex.div_re]
  have hκdot_H2 : arclengthDerivCurvature (H ∘ γ₂) t₀ = 0 := by
    change arclengthDerivCurvature
      (fun t ↦ planeToComplex.symm (g (star (planeToComplex (γ₂ t))))) t₀ = 0
    have h2 := arclengthDerivCurvature_antiholomorphic_comp (γ := γ₂) (t₀ := t₀)
      hγ₂_c3 hγ₂' hg_an_star2 hg'_star2
    rw [h2, hz2_star, hg'_norm0, hκ₂_dot, hlog_deriv, hd2g_eq, hdg_eq, ← htan, hT₁_eq, star_one]
    norm_num [Complex.div_im, Complex.div_re]
  have hκdot_H1_ne : arclengthDerivCurvature (H ∘ γ₁) t₀ ≠ arclengthDerivCurvature γ₁ t₀ := by
    rw [hκdot_H1, hκ₁_dot]; norm_num
  have hkasner_G : kasnerConformalInvariant (G ∘ γ₁) (G ∘ γ₂) t₀ = 1 :=
    (kasnerConformalInvariant_holomorphic_comp hγ₁_c3 hγ₂_c3 hpt hγ₁' hγ₂' htan hg_an hg'
      hden).trans hkasner
  have hkasner_H : kasnerConformalInvariant (H ∘ γ₁) (H ∘ γ₂) t₀ = -1 :=
    (kasnerConformalInvariant_antiholomorphic_comp hγ₁_c3 hγ₂_c3 hpt hγ₁' hγ₂' htan hg_an_star
      hg'_star hden).trans (by rw [hkasner])
  have habs_kasner_H : |kasnerConformalInvariant (H ∘ γ₁) (H ∘ γ₂) t₀| = 1 :=
    (abs_kasnerConformalInvariant_antiholomorphic_comp hγ₁_c3 hγ₂_c3 hpt hγ₁' hγ₂' htan
      hg_an_star hg'_star hden).trans (by rw [hkasner, abs_one])
  exact ⟨hγ₁_c3, hγ₂_c3, hpt, hγ₁', hγ₂', htan, hg_an, hg_an_star, hg'_norm, hg'_norm_ne, hg',
    hg'_star, hg'', hκ₁_0, hκ₁_dot, hκ₂_0, hκ₂_dot, hden, hκ_G1, hκ_G2, hκ_G1_ne, hκdot_G1,
    hκdot_G2, hκdot_G1_ne, hκ_H1, hκ_H2, hκ_H1_ne, hκ_H2_ne, hκdot_H1, hκdot_H2, hκdot_H1_ne,
    hkasner, hkasner_G, hkasner_H, habs_kasner_H⟩

/-- **Non-degenerate geometric `ConformalAt` and circle-inversion witness (`main.tex` line 224)**:
witnesses `conformalAt_preserves_angle`, `kasnerConformalInvariant_conformalAt_of_orientPres`,
`kasnerConformalInvariant_conformalAt_of_orientRev`, and
`abs_kasnerConformalInvariant_conformalAt_comp` on `γ₁(t) = (t, t ^ 3 / 6)` and
`γ₂(t) = (t, t ^ 2 / 2)` at `t₀ = 0`, both for the genuinely non-linear orientation-preserving
conformal map `F(p) = planeToComplex.symm (Complex.I * planeToComplex p ^ 2 + 2 * planeToComplex p)`
and directly for the orientation-reversing circle inversion `EuclideanGeometry.inversion c R` with
`c = WithLp.toLp 2 ![0, -1]` and `R = 2`. -/
theorem kasnerConformalInvariant_conformalAt_nonvacuous_witness :
    let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, t ^ 3 / 6]
    let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, t ^ 2 / 2]
    let t₀ : ℝ := 0
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ planeToComplex.symm (Complex.I * planeToComplex p ^ 2 + 2 * planeToComplex p)
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    let R : ℝ := 2
    let invMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      EuclideanGeometry.inversion c R
    ContDiffAt ℝ 3 γ₁ t₀ ∧ ContDiffAt ℝ 3 γ₂ t₀ ∧ γ₁ t₀ = γ₂ t₀ ∧
      deriv γ₁ t₀ ≠ 0 ∧ deriv γ₂ t₀ ≠ 0 ∧ planarUnitTangent γ₁ t₀ = planarUnitTangent γ₂ t₀ ∧
      arclengthDerivCurvature γ₁ t₀ ≠ arclengthDerivCurvature γ₂ t₀ ∧
      kasnerConformalInvariant γ₁ γ₂ t₀ = 1 ∧
      ContDiffAt ℝ 1 F (γ₁ t₀) ∧ (∀ᶠ p in 𝓝 (γ₁ t₀), ConformalAt F p) ∧
      fderiv ℝ F (γ₁ t₀) ≠ 0 ∧
      (∀ v w : EuclideanSpace ℝ (Fin 2),
        InnerProductGeometry.angle (fderiv ℝ F (γ₁ t₀) v) (fderiv ℝ F (γ₁ t₀) w) =
          InnerProductGeometry.angle v w) ∧
      0 < planarCross (fderiv ℝ F (γ₁ t₀) e₀) (fderiv ℝ F (γ₁ t₀) (rot90 e₀)) ∧
      fderiv ℝ F e₀ ≠ fderiv ℝ F (γ₁ t₀) ∧
      kasnerConformalInvariant (F ∘ γ₁) (F ∘ γ₂) t₀ = 1 ∧
      |kasnerConformalInvariant (F ∘ γ₁) (F ∘ γ₂) t₀| = 1 ∧
      R ≠ 0 ∧ γ₁ t₀ ≠ c ∧
      ContDiffAt ℝ 1 invMap (γ₁ t₀) ∧ (∀ᶠ p in 𝓝 (γ₁ t₀), ConformalAt invMap p) ∧
      fderiv ℝ invMap (γ₁ t₀) ≠ 0 ∧
      (∀ v w : EuclideanSpace ℝ (Fin 2),
        InnerProductGeometry.angle (fderiv ℝ invMap (γ₁ t₀) v) (fderiv ℝ invMap (γ₁ t₀) w) =
          InnerProductGeometry.angle v w) ∧
      planarCross (fderiv ℝ invMap (γ₁ t₀) e₀) (fderiv ℝ invMap (γ₁ t₀) (rot90 e₀)) < 0 ∧
      kasnerConformalInvariant (invMap ∘ γ₁) (invMap ∘ γ₂) t₀ = -1 ∧
      |kasnerConformalInvariant (invMap ∘ γ₁) (invMap ∘ γ₂) t₀| = 1 := by
  intro γ₁ γ₂ t₀ e₀ F c R invMap
  obtain ⟨hγ₁_c3, hγ₂_c3, hpt, hγ₁', hγ₂', htan, _, _, _, _, hden, hkasner, _, hz0_eq⟩ :=
    stdHornAngle_props
  let g : ℂ → ℂ := fun z ↦ Complex.I * z ^ 2 + 2 * z
  have hg_c : ContDiff ℝ ⊤ g :=
    (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)
  have hF_c : ContDiff ℝ ⊤ F :=
    planeToComplex.symm.toContinuousLinearMap.contDiff.comp
      (hg_c.comp planeToComplex.toContinuousLinearMap.contDiff)
  have hFc1 : ContDiffAt ℝ 1 F (γ₁ t₀) := hF_c.contDiffAt.of_le (by norm_num)
  have hg_hasDeriv : ∀ z : ℂ, HasDerivAt g (2 * Complex.I * z + 2) z := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ Complex.I * w ^ 2) (Complex.I * (2 * z ^ (2 - 1))) z :=
      (hasDerivAt_pow 2 z).const_mul Complex.I
    have h2 : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) * w) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
    convert h1.add h2 using 1
    ring
  have hF_fd : ∀ p v : EuclideanSpace ℝ (Fin 2),
      planeToComplex (fderiv ℝ F p v) = (2 * Complex.I * planeToComplex p + 2) *
        planeToComplex v := fun p v ↦ by
    have h1 := ((hg_hasDeriv (planeToComplex p)).hasFDerivAt.restrictScalars ℝ).comp p
      planeToComplex.toContinuousLinearMap.hasFDerivAt
    have h2 : HasFDerivAt F ((planeToComplex.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ
          (2 * Complex.I * planeToComplex p + 2)).restrictScalars ℝ)).comp
        planeToComplex.toContinuousLinearMap) p :=
      planeToComplex.symm.toContinuousLinearMap.hasFDerivAt.comp p h1
    rw [h2.fderiv]
    simp only [LinearIsometryEquiv.toLinearEquiv_symm, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_symm_toLinearEquiv,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, planeToComplex.apply_symm_apply]
    ring
  have hg_conf_ev : ∀ᶠ z in 𝓝 (planeToComplex (γ₁ t₀)), ConformalAt g z := by
    have hne_ev : ∀ᶠ z in 𝓝 (planeToComplex (γ₁ t₀)), 2 * Complex.I * z + 2 ≠ 0 := by
      refine ContinuousAt.eventually_ne ?_ ?_
      · exact ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
      · rw [hz0_eq]; norm_num
    refine hne_ev.mono fun z hz_ne ↦ ?_
    let L : ℂ →L[ℂ] ℂ := ContinuousLinearMap.toSpanSingleton ℂ (2 * Complex.I * z + 2)
    have hL_ne : L ≠ 0 := fun h0 ↦ hz_ne (by simpa [L] using DFunLike.congr_fun h0 1)
    have hfd : fderiv ℝ g z = L.restrictScalars ℝ :=
      ((hg_hasDeriv z).hasFDerivAt.restrictScalars ℝ).fderiv
    rw [conformalAt_iff_isConformalMap_fderiv, hfd]
    exact isConformalMap_complex_linear hL_ne
  have hFconf : ∀ᶠ p in 𝓝 (γ₁ t₀), ConformalAt F p := by
    have h_symm_conf : ∀ w : ℂ, ConformalAt planeToComplex.symm w := fun w ↦ by
      have hd : HasFDerivAt (fun x : ℂ ↦ planeToComplex.symm x)
          planeToComplex.symm.toContinuousLinearMap w :=
        planeToComplex.symm.toContinuousLinearMap.hasFDerivAt
      rw [conformalAt_iff_isConformalMap_fderiv, hd.fderiv]
      exact planeToComplex.symm.toLinearIsometry.isConformalMap
    have h_coe_conf : ∀ q : EuclideanSpace ℝ (Fin 2), ConformalAt planeToComplex q := fun q ↦ by
      have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ planeToComplex x)
          planeToComplex.toContinuousLinearMap q :=
        planeToComplex.toContinuousLinearMap.hasFDerivAt
      rw [conformalAt_iff_isConformalMap_fderiv, hd.fderiv]
      exact planeToComplex.toLinearIsometry.isConformalMap
    filter_upwards [planeToComplex.continuous.continuousAt.eventually hg_conf_ev] with p hp
    exact (h_symm_conf (g (planeToComplex p))).comp p (hp.comp p (h_coe_conf p))
  have hFconf0 : ConformalAt F (γ₁ t₀) := hFconf.self_of_nhds
  obtain ⟨hF_fd_ne, hF_angle⟩ := conformalAt_preserves_angle hFconf0
  have he0_ne : e₀ ≠ 0 := by
    intro h0
    have h1 : e₀ 0 = 0 := by rw [h0]; rfl
    simp [e₀] at h1
  have hF_at0 : ∀ v : EuclideanSpace ℝ (Fin 2), fderiv ℝ F (γ₁ t₀) v = (2 : ℝ) • v := fun v ↦ by
    apply planeToComplex.injective
    rw [hF_fd, hz0_eq, map_smul, Complex.real_smul]
    norm_num
  have hForient : 0 < planarCross (fderiv ℝ F (γ₁ t₀) e₀) (fderiv ℝ F (γ₁ t₀) (rot90 e₀)) := by
    rw [hF_at0 e₀, hF_at0 (rot90 e₀), planarCross_smul_left, planarCross_smul_right,
      planarCross_self_rot90]
    have hpos : 0 < ‖e₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he0_ne)
    positivity
  have hF_nonlin : fderiv ℝ F e₀ ≠ fderiv ℝ F (γ₁ t₀) := by
    intro heq
    have h1 := congrArg planeToComplex (DFunLike.congr_fun heq e₀)
    rw [hF_fd e₀ e₀, hF_fd (γ₁ t₀) e₀, hz0_eq] at h1
    have he0_c : planeToComplex e₀ = 1 := by apply Complex.ext <;> simp [e₀]
    rw [he0_c] at h1
    simp at h1
  have hkasner_F : kasnerConformalInvariant (F ∘ γ₁) (F ∘ γ₂) t₀ = 1 :=
    (kasnerConformalInvariant_conformalAt_of_orientPres hγ₁_c3 hγ₂_c3 hpt hγ₁' hγ₂' htan
      hFc1 hFconf hForient hden).trans hkasner
  have habs_kasner_F : |kasnerConformalInvariant (F ∘ γ₁) (F ∘ γ₂) t₀| = 1 :=
    (abs_kasnerConformalInvariant_conformalAt_comp hγ₁_c3 hγ₂_c3 hpt hγ₁' hγ₂' htan
      hFc1 hFconf hden).trans (by rw [hkasner, abs_one])
  have hR_ne : R ≠ 0 := by norm_num [R]
  have hx_ne : γ₁ t₀ ≠ c := by
    intro h0
    have h1 : γ₁ t₀ 1 = c 1 := congrArg (fun v ↦ v 1) h0
    simp [γ₁, t₀, c] at h1
  have hIc1 : ContDiffAt ℝ 1 invMap (γ₁ t₀) :=
    EuclideanGeometry.contDiffAt_inversion hx_ne
  have hIconf : ∀ᶠ p in 𝓝 (γ₁ t₀), ConformalAt invMap p := by
    filter_upwards [continuousAt_id.eventually_ne hx_ne] with p hp
    exact (conformalAt_inversion hR_ne hp).1
  obtain ⟨hIconf0, hIorient_all⟩ := conformalAt_inversion hR_ne hx_ne
  obtain ⟨hI_fd_ne, hI_angle⟩ := conformalAt_preserves_angle hIconf0
  have hIorient : planarCross (fderiv ℝ invMap (γ₁ t₀) e₀)
      (fderiv ℝ invMap (γ₁ t₀) (rot90 e₀)) < 0 := hIorient_all e₀ he0_ne
  have hkasner_I : kasnerConformalInvariant (invMap ∘ γ₁) (invMap ∘ γ₂) t₀ = -1 :=
    (kasnerConformalInvariant_conformalAt_of_orientRev hγ₁_c3 hγ₂_c3 hpt hγ₁' hγ₂' htan
      hIc1 hIconf hIorient hden).trans (by rw [hkasner])
  have habs_kasner_I : |kasnerConformalInvariant (invMap ∘ γ₁) (invMap ∘ γ₂) t₀| = 1 :=
    (abs_kasnerConformalInvariant_conformalAt_comp hγ₁_c3 hγ₂_c3 hpt hγ₁' hγ₂' htan
      hIc1 hIconf hden).trans (by rw [hkasner, abs_one])
  exact ⟨hγ₁_c3, hγ₂_c3, hpt, hγ₁', hγ₂', htan, hden, hkasner,
    hFc1, hFconf, hF_fd_ne, hF_angle, hForient, hF_nonlin, hkasner_F, habs_kasner_F,
    hR_ne, hx_ne, hIc1, hIconf, hI_fd_ne, hI_angle, hIorient, hkasner_I, habs_kasner_I⟩

end NonvacuousWitness

end Papers.arxiv_2206_09499
