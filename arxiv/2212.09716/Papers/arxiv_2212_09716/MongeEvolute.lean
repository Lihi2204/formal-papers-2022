module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Ivan Izmestiev, Matteo
   Raffaelli, Gudrun Szewieczek, Serge Tabachnikov, "Differential geometry of space curves:
   Forgotten chapters", arXiv:2212.09716v1, https://arxiv.org/abs/2212.09716v1, DOI:
   https://doi.org/10.1007/s00283-023-10280-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.BonnetTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_09716.Evolute
public import Papers.arxiv_2212_09716.PseudoEvolute

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Monge Evolutes, Monge Involutes, and Planar Cylinder Geodesics

First half of Section 5 (`\label{sect:Monge}`, `evolutes8.tex`,
lines 601–695) of D. Fuchs, I. Izmestiev, M. Raffaelli, G. Szewieczek, and S. Tabachnikov,
*Differential geometry of space curves: forgotten chapters* (`arXiv:2212.09716v1`). Polar lines,
the normal-developable foliation, the envelope theorem, and the pseudo-evolute of a Monge involute
live in `Papers.arxiv_2212_09716.MongeDuality`. Covers: (1) Monge involutes, velocity,
string orthogonality, and cusp criteria; (2) Monge evolutes, characterization via `α' = τ`, and
the constant viewing angle corollary; (3) planar curves (`τ = 0`) and spatial Monge evolutes as
constant-slope geodesics on the flat cylinder over `planeEvolute3D`; (4) distance, speed, cusps,
escapes to infinity, and the unsigned-speed counterexample; and (5) closed Monge evolutes,
central symmetry, and closed signed-speed Monge involutes (witnessed on the astroid).

## Main declarations

- `mongeInvolute`, `mongeInvolute_def`, `mongeInvolute_self`, `hasDerivAt_mongeInvolute`,
  `deriv_mongeInvolute`, `inner_deriv_mongeInvolute_string`, `deriv_mongeInvolute_eq_zero_iff`,
  `deriv_mongeInvolute_eq_zero_iff_eq`.
- `IsMongeEvoluteOn`, `isMongeEvoluteOn_def`, `isMongeEvoluteOn_iff`, `mongeEvolute`,
  `mongeEvolute_def`, `mongeEvolute_mem_normalPlane`, `hasDerivAt_mongeEvolute`,
  `deriv_mongeEvolute`, `isMongeEvoluteOn_mongeEvolute`,
  `exists_phase_eq_mongeEvolute_of_isMongeEvoluteOn`, `angle_mongeEvolute_const`.
- `planeEvolute3D`, `planeEvolute3D_def`, `evoluteCylinder`, `evoluteCylinder_def`,
  `mongeEvolute_planeCurve_geodesic_on_evoluteCylinder`.
- `norm_mongeEvolute_sub`, `norm_deriv_mongeEvolute`, `norm_deriv_mongeEvolute_abs`,
  `circularHelix_mongeEvolute_speed_neg_deriv_counterexample`, `deriv_mongeEvolute_eq_zero_iff`,
  `tendsto_norm_mongeEvolute_atTop`, `tendsto_norm_mongeEvolute_atTop_of_curvature_eq_zero`.
- `mongeEvolute_periodic_iff`, `mongeEvolute_periodic_forall_iff`,
  `frenetTorsion_centrallySymmetric`, `integral_frenetTorsion_centrallySymmetric`,
  `mongeEvolute_periodic_of_centrallySymmetric`, `signedMongeInvolute`, `signedMongeInvolute_def`,
  `hasDerivAt_signedMongeInvolute`, `signedMongeInvolute_periodic_iff`,
  `not_mongeInvolute_periodic_of_unitSpeed`, `astroid_closed_signedMongeInvolute`.

## Source correspondence

- `evolutes8.tex`, Section 5 `\label{sect:Monge}`:
  - Monge involutes (`\eqref{eqn:StringInvolute}`, `\eqref{eqn:XiPrime}`, lines 603–617):
    `mongeInvolute`, `hasDerivAt_mongeInvolute`, `deriv_mongeInvolute`,
    `inner_deriv_mongeInvolute_string`, `deriv_mongeInvolute_eq_zero_iff`,
    `deriv_mongeInvolute_eq_zero_iff_eq`.
  - Monge evolutes (Proposition `\label{prp:StringEvolute}`, lines 618–647): `IsMongeEvoluteOn`,
    `mongeEvolute`, `hasDerivAt_mongeEvolute`, `isMongeEvoluteOn_mongeEvolute`,
    `exists_phase_eq_mongeEvolute_of_isMongeEvoluteOn`.
  - Plane-curve cylinder geodesics (line 648): `planeEvolute3D`, `evoluteCylinder`,
    `mongeEvolute_planeCurve_geodesic_on_evoluteCylinder`.
  - Constant viewing angle (Corollary, lines 650–652): `angle_mongeEvolute_const`.
  - Distance, speed, cusps, and escapes to infinity (lines 654–673): `norm_mongeEvolute_sub`,
    `norm_deriv_mongeEvolute`, `norm_deriv_mongeEvolute_abs`,
    `circularHelix_mongeEvolute_speed_neg_deriv_counterexample`, `deriv_mongeEvolute_eq_zero_iff`,
    `tendsto_norm_mongeEvolute_atTop`, `tendsto_norm_mongeEvolute_atTop_of_curvature_eq_zero`.
  - Closed Monge evolutes & central symmetry (Proposition, lines 674–683):
    `mongeEvolute_periodic_iff`, `mongeEvolute_periodic_forall_iff`,
    `frenetTorsion_centrallySymmetric`, `integral_frenetTorsion_centrallySymmetric`,
    `mongeEvolute_periodic_of_centrallySymmetric`.
  - Closed Monge involutes (Proposition, lines 690–694): `signedMongeInvolute`,
    `hasDerivAt_signedMongeInvolute`, `signedMongeInvolute_periodic_iff`,
    `not_mongeInvolute_periodic_of_unitSpeed`, `astroid_closed_signedMongeInvolute`.

## Formalization Notes

1. **Line 666 (omitted absolute value)**: the exact speed identity is
   $\|\eta'\| = |(1 / (\kappa |\cos \alpha|))'|$; the unsigned formula
   $(1 / (\kappa |\cos \alpha|))'$ can be negative, witnessed on
   `circularHelix (3 / 5) (4 / 5)` with $\alpha(t) = (4 / 5) t - 1 / 2$ at $t = 0$
   (`circularHelix_mongeEvolute_speed_neg_deriv_counterexample`).
-/

public section

namespace Papers.arxiv_2212_09716

open Filter InnerProductGeometry MeasureTheory Set Topology WithLp
open scoped ContDiff EuclideanSpace RealInnerProductSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Shared Private Helpers -/

private lemma apply_eq_of_hasDerivAt_zero_Ioo {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {a b : ℝ} {f : ℝ → G} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]; ext; simp [(hf s hs).deriv]

private lemma norm_sub_tan_smul_binormal {ξ : ℝ → ℝ³} {t θ : ℝ}
    (hκ : 0 < frenetCurvature ξ t) (hcos : Real.cos θ ≠ 0) :
    ‖principalNormal ξ t - Real.tan θ • curveBinormal ξ t‖ = 1 / |Real.cos θ| := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hf.inner_n_n, hf.inner_b_b, hf.inner_n_b, hf.inner_b_n, Real.tan_eq_sin_div_cos, div_pow,
    one_pow, sq_abs]
  field_simp [hcos]; linarith [Real.sin_sq_add_cos_sq θ]

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> assumption

private lemma norm_sq_toLp_vec3 (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    ofLp_toLp, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]; ring

/-! ### Section 1: Monge Involutes -/

section MongeInvolutes

/-- The **Monge involute** (string involute) of a unit-speed space curve $\eta : \mathbb{R} \to
\mathbb{R}^3$ with initial string length $\ell$: $\xi(t) = \eta(t) + (\ell - t) T_\eta(t)$. -/
noncomputable def mongeInvolute (η : ℝ → ℝ³) (ℓ t : ℝ) : ℝ³ :=
  η t + (ℓ - t) • curveTangent η t

/-- Definitional unfolding of `mongeInvolute`. -/
lemma mongeInvolute_def (η : ℝ → ℝ³) (ℓ t : ℝ) :
    mongeInvolute η ℓ t = η t + (ℓ - t) • curveTangent η t := by rfl

@[simp, grind =] lemma mongeInvolute_self (η : ℝ → ℝ³) (ℓ : ℝ) :
    mongeInvolute η ℓ ℓ = η ℓ := by simp [mongeInvolute_def]

/-- **Derivative of a Monge involute**: for a $C^2$ unit-speed curve $\eta$,
$\xi'(t) = (\ell - t) \kappa_\eta(t) N_\eta(t)$. -/
theorem hasDerivAt_mongeInvolute {η : ℝ → ℝ³} {ℓ t : ℝ}
    (hη : ContDiffAt ℝ 2 η t) (hunit : ‖deriv η t‖ = 1) :
    HasDerivAt (mongeInvolute η ℓ) (((ℓ - t) * frenetCurvature η t) • principalNormal η t) t := by
  rw [funext (mongeInvolute_def η ℓ)]
  have hη_has : HasDerivAt η (curveTangent η t) t :=
    curveTangent_of_unitSpeed hunit ▸ (hη.differentiableAt (by norm_num)).hasDerivAt
  have hlen : HasDerivAt (fun s : ℝ ↦ ℓ - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub ℓ
  refine (hη_has.add (hlen.smul (hasDerivAt_curveTangent_of_unitSpeed hη hunit))).congr_deriv ?_
  simp only [smul_smul, neg_one_smul]; module

/-- **Derivative of a Monge involute** (`deriv` form). -/
theorem deriv_mongeInvolute {η : ℝ → ℝ³} {ℓ t : ℝ}
    (hη : ContDiffAt ℝ 2 η t) (hunit : ‖deriv η t‖ = 1) :
    deriv (mongeInvolute η ℓ) t = ((ℓ - t) * frenetCurvature η t) • principalNormal η t :=
  (hasDerivAt_mongeInvolute hη hunit).deriv

/-- The velocity of the free end of the string is always orthogonal to the taut string
$\xi(t) - \eta(t)$. -/
theorem inner_deriv_mongeInvolute_string {η : ℝ → ℝ³} {ℓ t : ℝ}
    (hη : ContDiffAt ℝ 2 η t) (hunit : ‖deriv η t‖ = 1) :
    ⟪deriv (mongeInvolute η ℓ) t, mongeInvolute η ℓ t - η t⟫ = 0 := by
  rw [deriv_mongeInvolute hη hunit, mongeInvolute_def, add_sub_cancel_left, real_inner_smul_left,
    real_inner_smul_right, inner_principalNormal_curveTangent]; ring

/-- When $\kappa_\eta(t) > 0$, the Monge involute has a cusp ($\xi'(t) = 0$) iff $t = \ell$. -/
theorem deriv_mongeInvolute_eq_zero_iff {η : ℝ → ℝ³} {ℓ t : ℝ}
    (hη : ContDiffAt ℝ 2 η t) (hunit : ‖deriv η t‖ = 1) (hκ : 0 < frenetCurvature η t) :
    deriv (mongeInvolute η ℓ) t = 0 ↔ t = ℓ := by
  have hN : principalNormal η t ≠ 0 := norm_ne_zero_iff.mp <| by
    rw [norm_principalNormal (frenetCurvature_pos_iff.mp hκ).2]; exact one_ne_zero
  rw [deriv_mongeInvolute hη hunit, smul_eq_zero, mul_eq_zero]
  simp only [hN, or_false, hκ.ne', sub_eq_zero, eq_comm]

/-- Equivalently, when $\kappa_\eta(t) > 0$, cusps of a Monge involute lie on $\eta$:
$\xi'(t) = 0 \leftrightarrow \xi(t) = \eta(t)$. -/
theorem deriv_mongeInvolute_eq_zero_iff_eq {η : ℝ → ℝ³} {ℓ t : ℝ}
    (hη : ContDiffAt ℝ 2 η t) (hunit : ‖deriv η t‖ = 1) (hκ : 0 < frenetCurvature η t) :
    deriv (mongeInvolute η ℓ) t = 0 ↔ mongeInvolute η ℓ t = η t := by
  rw [deriv_mongeInvolute_eq_zero_iff hη hunit hκ, mongeInvolute_def, add_eq_left, smul_eq_zero]
  have hT : curveTangent η t ≠ 0 := norm_ne_zero_iff.mp <| by
    rw [norm_curveTangent (norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero))]
    exact one_ne_zero
  simp only [hT, or_false, sub_eq_zero, eq_comm]

end MongeInvolutes

/-! ### Section 2: Monge Evolutes -/

section MongeEvolutes

/-- Geometric characterization of a **Monge evolute** on $s \subseteq \mathbb{R}$: $\eta(t)$ lies in
the normal plane of $\xi$ at $t$ and $\eta'(t)$ is parallel to $\eta(t) - \xi(t)$ on $s$. -/
def IsMongeEvoluteOn (ξ η : ℝ → ℝ³) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, η t ∈ normalPlane ξ t ∧ ∃ μ : ℝ, deriv η t = μ • (η t - ξ t)

/-- Definitional unfolding of `IsMongeEvoluteOn`. -/
lemma isMongeEvoluteOn_def (ξ η : ℝ → ℝ³) (s : Set ℝ) :
    IsMongeEvoluteOn ξ η s =
      (∀ t ∈ s, η t ∈ normalPlane ξ t ∧ ∃ μ : ℝ, deriv η t = μ • (η t - ξ t)) := by rfl
@[simp, grind =] lemma isMongeEvoluteOn_iff {ξ η : ℝ → ℝ³} {s : Set ℝ} :
    IsMongeEvoluteOn ξ η s ↔
      ∀ t ∈ s, η t ∈ normalPlane ξ t ∧ ∃ μ : ℝ, deriv η t = μ • (η t - ξ t) := by rfl

/-- The explicit **Monge evolute** of $\xi$ with phase $\alpha$:
$\eta(t) = \xi(t) + r_\xi(t) N_\xi(t) - (r_\xi(t) \tan \alpha(t)) B_\xi(t)$. -/
noncomputable def mongeEvolute (ξ : ℝ → ℝ³) (α : ℝ → ℝ) (t : ℝ) : ℝ³ :=
  ξ t + curvatureRadius ξ t • principalNormal ξ t -
    (curvatureRadius ξ t * Real.tan (α t)) • curveBinormal ξ t

/-- Definitional unfolding of `mongeEvolute`. -/
lemma mongeEvolute_def (ξ : ℝ → ℝ³) (α : ℝ → ℝ) (t : ℝ) :
    mongeEvolute ξ α t =
      ξ t + curvatureRadius ξ t • principalNormal ξ t -
        (curvatureRadius ξ t * Real.tan (α t)) • curveBinormal ξ t := by rfl

private lemma mongeEvolute_sub_eq (ξ : ℝ → ℝ³) (α : ℝ → ℝ) (t : ℝ) :
    mongeEvolute ξ α t - ξ t =
      curvatureRadius ξ t • (principalNormal ξ t - Real.tan (α t) • curveBinormal ξ t) := by
  rw [mongeEvolute_def, smul_sub, smul_smul]; abel

/-- Every point of `mongeEvolute ξ α` lies in the normal plane of $\xi$. -/
theorem mongeEvolute_mem_normalPlane (ξ : ℝ → ℝ³) (α : ℝ → ℝ) (t : ℝ) :
    mongeEvolute ξ α t ∈ normalPlane ξ t := by
  rw [mem_normalPlane_iff, mongeEvolute_sub_eq, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, inner_principalNormal_curveTangent, inner_curveBinormal_curveTangent]
  ring

/-- **Velocity of a Monge evolute**: for a $C^3$ unit-speed curve $\xi$ with $\kappa_\xi(t) > 0$,
$\alpha'(t) = \tau_\xi(t)$, and $\cos \alpha(t) \neq 0$,
$\eta'(t) = (r'_\xi(t) + r_\xi(t) \tau_\xi(t) \tan \alpha(t)) (N_\xi(t) - \tan \alpha(t) B_\xi(t))$.
-/
theorem hasDerivAt_mongeEvolute {ξ : ℝ → ℝ³} {α : ℝ → ℝ} {t : ℝ}
    (hξ : ContDiffAt ℝ 3 ξ t) (hunit : ‖deriv ξ t‖ = 1) (hκ : 0 < frenetCurvature ξ t)
    (hα : HasDerivAt α (frenetTorsion ξ t) t) (hcos : Real.cos (α t) ≠ 0) :
    HasDerivAt (mongeEvolute ξ α)
      ((deriv (curvatureRadius ξ) t +
          curvatureRadius ξ t * frenetTorsion ξ t * Real.tan (α t)) •
        (principalNormal ξ t - Real.tan (α t) • curveBinormal ξ t)) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hd0 : HasDerivAt ξ (curveTangent ξ t) t :=
    curveTangent_of_unitSpeed hunit ▸ (hξ.differentiableAt (by norm_num)).hasDerivAt
  have hr_has : HasDerivAt (curvatureRadius ξ) (deriv (curvatureRadius ξ) t) t :=
    ((contDiffAt_curvatureRadius (n := 1) hξ hreg hacc).differentiableAt one_ne_zero).hasDerivAt
  have htan : HasDerivAt (fun s ↦ Real.tan (α s))
      (frenetTorsion ξ t * (1 + Real.tan (α t) ^ 2)) t := by
    refine ((Real.hasDerivAt_tan hcos).comp t hα).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hcos]
    linear_combination -frenetTorsion ξ t * Real.sin_sq_add_cos_sq (α t)
  rw [funext (mongeEvolute_def ξ α)]
  refine ((hd0.add (hr_has.smul (hasDerivAt_principalNormal_of_unitSpeed hξ hunit hκ))).sub
    ((hr_has.fun_mul htan).smul (hasDerivAt_curveBinormal_of_unitSpeed hξ hunit hκ))).congr_deriv ?_
  have hkr := curvatureRadius_mul_frenetCurvature hκ.ne'
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul, hkr, one_smul]; module

/-- **Velocity of a Monge evolute** (`deriv` form). -/
theorem deriv_mongeEvolute {ξ : ℝ → ℝ³} {α : ℝ → ℝ} {t : ℝ}
    (hξ : ContDiffAt ℝ 3 ξ t) (hunit : ‖deriv ξ t‖ = 1) (hκ : 0 < frenetCurvature ξ t)
    (hα : HasDerivAt α (frenetTorsion ξ t) t) (hcos : Real.cos (α t) ≠ 0) :
    deriv (mongeEvolute ξ α) t =
      (deriv (curvatureRadius ξ) t +
          curvatureRadius ξ t * frenetTorsion ξ t * Real.tan (α t)) •
        (principalNormal ξ t - Real.tan (α t) • curveBinormal ξ t) :=
  (hasDerivAt_mongeEvolute hξ hunit hκ hα hcos).deriv

/-- **Characterization of Monge evolutes (sufficiency)**: if $\alpha' = \tau_\xi$ and
$\cos \alpha \neq 0$ on $(a, b)$, then `mongeEvolute ξ α` is a Monge evolute of $\xi$ on $(a, b)$.
-/
theorem isMongeEvoluteOn_mongeEvolute {ξ : ℝ → ℝ³} {α : ℝ → ℝ} {a b : ℝ}
    (hξ : ContDiffOn ℝ 3 ξ (Ioo a b)) (hunit : ∀ t ∈ Ioo a b, ‖deriv ξ t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature ξ t)
    (hα : ∀ t ∈ Ioo a b, HasDerivAt α (frenetTorsion ξ t) t)
    (hcos : ∀ t ∈ Ioo a b, Real.cos (α t) ≠ 0) :
    IsMongeEvoluteOn ξ (mongeEvolute ξ α) (Ioo a b) := fun t ht ↦ by
  refine ⟨mongeEvolute_mem_normalPlane ξ α t,
    (deriv (curvatureRadius ξ) t + curvatureRadius ξ t * frenetTorsion ξ t * Real.tan (α t)) /
      curvatureRadius ξ t, ?_⟩
  rw [deriv_mongeEvolute (hξ.contDiffAt (isOpen_Ioo.mem_nhds ht)) (hunit t ht) (hκ t ht) (hα t ht)
    (hcos t ht), mongeEvolute_sub_eq, smul_smul,
    div_mul_cancel₀ _ (curvatureRadius_ne_zero (hκ t ht).ne')]

/-- **Characterization of Monge evolutes (necessity / converse)**: any $C^1$ Monge evolute
$\eta$ of a $C^3$ unit-speed space curve $\xi$ with $\kappa_\xi > 0$ on $(a, b)$ has the form
$\eta = \mathrm{mongeEvolute}\,\xi\,\alpha$ on $(a, b)$ for
$\alpha(t) = -\arctan(\langle \eta(t) - \xi(t), B_\xi(t) \rangle / r_\xi(t))$, which satisfies
$\cos \alpha(t) \neq 0$ and $\alpha'(t) = \tau_\xi(t)$ on $(a, b)$. -/
theorem exists_phase_eq_mongeEvolute_of_isMongeEvoluteOn {ξ η : ℝ → ℝ³} {a b : ℝ}
    (hξ : ContDiffOn ℝ 3 ξ (Ioo a b)) (hunit : ∀ t ∈ Ioo a b, ‖deriv ξ t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature ξ t) (hη : ContDiffOn ℝ 1 η (Ioo a b))
    (hmonge : IsMongeEvoluteOn ξ η (Ioo a b)) :
    ∃ α : ℝ → ℝ, (∀ t ∈ Ioo a b, Real.cos (α t) ≠ 0) ∧
      (∀ t ∈ Ioo a b, HasDerivAt α (frenetTorsion ξ t) t) ∧
      ∀ t ∈ Ioo a b, η t = mongeEvolute ξ α t := by
  let y : ℝ → ℝ := fun t ↦ ⟪η t - ξ t, principalNormal ξ t⟫
  let z : ℝ → ℝ := fun t ↦ ⟪η t - ξ t, curveBinormal ξ t⟫
  let α : ℝ → ℝ := fun t ↦ -Real.arctan (z t / curvatureRadius ξ t)
  have hdiff_has : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ η s - ξ s) (deriv η t - curveTangent ξ t) t := fun t ht ↦ by
    have hnhds := isOpen_Ioo.mem_nhds ht
    rw [curveTangent_of_unitSpeed (hunit t ht)]
    exact ((hη.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt.sub
      ((hξ.contDiffAt hnhds).differentiableAt (by norm_num)).hasDerivAt
  have hy_eq : ∀ t ∈ Ioo a b, y t = curvatureRadius ξ t := fun t ht ↦ by
    have hnhds := isOpen_Ioo.mem_nhds ht
    obtain ⟨hmem, μ, hμ⟩ := hmonge t ht
    obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
    have hval := ((hdiff_has t ht).inner ℝ (hasDerivAt_curveTangent_of_unitSpeed
      ((hξ.contDiffAt hnhds).of_le (by norm_num)) (hunit t ht))).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem hnhds fun s hs ↦ mem_normalPlane_iff.mp (hmonge s hs).1))
    rw [hμ, inner_sub_left (μ • _), real_inner_smul_left, mem_normalPlane_iff.mp hmem,
      real_inner_self_eq_norm_sq, norm_curveTangent hreg, real_inner_smul_right] at hval
    rw [curvatureRadius_def]; exact eq_inv_of_mul_eq_one_right (by dsimp [y]; linarith)
  refine ⟨α, fun t _ ↦ by dsimp [α]; rw [Real.cos_neg]; exact (Real.cos_arctan_pos _).ne',
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hnhds := isOpen_Ioo.mem_nhds ht; have hξt := hξ.contDiffAt hnhds
    obtain ⟨hmem, μ, hμ⟩ := hmonge t ht
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
    have hf := isRightHandedFrame3_frenetFrame hreg hacc
    have hy_has : HasDerivAt y (μ * y t + frenetTorsion ξ t * z t) t := by
      refine ((hdiff_has t ht).inner ℝ
        (hasDerivAt_principalNormal_of_unitSpeed hξt (hunit t ht) (hκ t ht))).congr_deriv ?_
      rw [hμ, inner_sub_left (μ • _), real_inner_smul_left, hf.inner_t_n, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, mem_normalPlane_iff.mp hmem]
      dsimp [y, z]; ring
    have hz_has : HasDerivAt z (μ * z t - frenetTorsion ξ t * y t) t := by
      refine ((hdiff_has t ht).inner ℝ
        (hasDerivAt_curveBinormal_of_unitSpeed hξt (hunit t ht) (hκ t ht))).congr_deriv ?_
      rw [hμ, inner_sub_left (μ • _), real_inner_smul_left, hf.inner_t_b, real_inner_smul_right]
      dsimp [y, z]; ring
    have hyt_pos : 0 < y t := hy_eq t ht ▸ curvatureRadius_pos (hκ t ht)
    have hq_has : HasDerivAt (fun s ↦ z s / curvatureRadius ξ s)
        (-frenetTorsion ξ t * (1 + (z t / curvatureRadius ξ t) ^ 2)) t := by
      rw [← hy_eq t ht]
      refine ((hz_has.fun_div hy_has hyt_pos.ne').congr_of_eventuallyEq
        (eventually_of_mem hnhds fun s hs ↦ by dsimp only; rw [hy_eq s hs])).congr_deriv ?_
      field_simp [hyt_pos.ne']; ring
    refine (((Real.hasDerivAt_arctan (z t / curvatureRadius ξ t)).comp t hq_has).neg).congr_deriv ?_
    have hden : (1 : ℝ) + (z t / curvatureRadius ξ t) ^ 2 ≠ 0 := by positivity
    field_simp [hden]
  · obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
    have hexp := (isRightHandedFrame3_frenetFrame hreg hacc).eq_inner_smul_add (η t - ξ t)
    have hB0 : ⟪curveBinormal ξ t, η t - ξ t⟫ = -(curvatureRadius ξ t * Real.tan (α t)) := by
      rw [real_inner_comm]; dsimp only [α, z]
      rw [Real.tan_neg, Real.tan_arctan, mul_neg, neg_neg,
        mul_div_cancel₀ _ (curvatureRadius_ne_zero (hκ t ht).ne')]
    rw [real_inner_comm, mem_normalPlane_iff.mp (hmonge t ht).1, zero_smul, zero_add,
      real_inner_comm, show ⟪η t - ξ t, principalNormal ξ t⟫ = y t from rfl,
      hy_eq t ht, hB0] at hexp
    rw [← add_sub_cancel (ξ t) (η t), hexp, mongeEvolute_def, neg_smul]; abel

end MongeEvolutes

/-! ### Section 3: Constant Viewing Angle Between Two Monge Evolutes -/

section ConstantViewingAngle

/-- **Constant viewing angle**: for two Monge evolutes of $\xi$ with phases $\alpha_1, \alpha_2$
satisfying $\alpha_i' = \tau_\xi$ and $\cos \alpha_i \neq 0$ on $(a, b)$ ($a < b$), the phase
difference $\alpha_2 - \alpha_1$ is a constant $c$, the cosine of the viewing angle equals
$\frac{\cos \alpha_1 \cos \alpha_2}{|\cos \alpha_1 \cos \alpha_2|} \cos c$, and the viewing angle
`InnerProductGeometry.angle (mongeEvolute ξ α₁ t - ξ t) (mongeEvolute ξ α₂ t - ξ t)` is constant on
$(a, b)$. -/
theorem angle_mongeEvolute_const {ξ : ℝ → ℝ³} {α₁ α₂ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature ξ t)
    (hα₁ : ∀ t ∈ Ioo a b, HasDerivAt α₁ (frenetTorsion ξ t) t)
    (hα₂ : ∀ t ∈ Ioo a b, HasDerivAt α₂ (frenetTorsion ξ t) t)
    (hcos₁ : ∀ t ∈ Ioo a b, Real.cos (α₁ t) ≠ 0)
    (hcos₂ : ∀ t ∈ Ioo a b, Real.cos (α₂ t) ≠ 0) :
    ∃ c : ℝ, (∀ t ∈ Ioo a b, α₂ t - α₁ t = c) ∧
      (∀ t ∈ Ioo a b,
        ⟪mongeEvolute ξ α₁ t - ξ t, mongeEvolute ξ α₂ t - ξ t⟫ /
          (‖mongeEvolute ξ α₁ t - ξ t‖ * ‖mongeEvolute ξ α₂ t - ξ t‖) =
          (Real.cos (α₁ t) * Real.cos (α₂ t) / |Real.cos (α₁ t) * Real.cos (α₂ t)|) * Real.cos c) ∧
      ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b,
        InnerProductGeometry.angle (mongeEvolute ξ α₁ t₁ - ξ t₁) (mongeEvolute ξ α₂ t₁ - ξ t₁) =
          InnerProductGeometry.angle (mongeEvolute ξ α₁ t₂ - ξ t₂) (mongeEvolute ξ α₂ t₂ - ξ t₂)
    := by
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  let c : ℝ := α₂ t₀ - α₁ t₀
  have hdiff_const : ∀ t ∈ Ioo a b, α₂ t - α₁ t = c := fun t ht ↦
    apply_eq_of_hasDerivAt_zero_Ioo
      (fun s hs ↦ by simpa using (hα₂ s hs).sub (hα₁ s hs)) ht ht₀
  have hcos_formula : ∀ t ∈ Ioo a b,
      ⟪mongeEvolute ξ α₁ t - ξ t, mongeEvolute ξ α₂ t - ξ t⟫ /
        (‖mongeEvolute ξ α₁ t - ξ t‖ * ‖mongeEvolute ξ α₂ t - ξ t‖) =
        (Real.cos (α₁ t) * Real.cos (α₂ t) / |Real.cos (α₁ t) * Real.cos (α₂ t)|) * Real.cos c :=
    fun t ht ↦ by
      obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
      have hf := isRightHandedFrame3_frenetFrame hreg hacc
      have hr : 0 < curvatureRadius ξ t := curvatureRadius_pos (hκ t ht)
      have hc1 := hcos₁ t ht; have hc2 := hcos₂ t ht
      have hin : ⟪mongeEvolute ξ α₁ t - ξ t, mongeEvolute ξ α₂ t - ξ t⟫ =
          curvatureRadius ξ t ^ 2 * Real.cos c / (Real.cos (α₁ t) * Real.cos (α₂ t)) := by
        rw [mongeEvolute_sub_eq, mongeEvolute_sub_eq]
        simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
          hf.inner_n_n, hf.inner_b_b, hf.inner_n_b, hf.inner_b_n]
        rw [← hdiff_const t ht, Real.cos_sub, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
        field_simp [hc1, hc2]; ring
      have hn (β : ℝ → ℝ) (hc : Real.cos (β t) ≠ 0) :
          ‖mongeEvolute ξ β t - ξ t‖ = curvatureRadius ξ t / |Real.cos (β t)| := by
        rw [mongeEvolute_sub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
          norm_sub_tan_smul_binormal (hκ t ht) hc, mul_one_div]
      rw [hin, hn α₁ hc1, hn α₂ hc2, div_mul_div_comm, ← abs_mul]
      have habs : |Real.cos (α₁ t) * Real.cos (α₂ t)| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero hc1 hc2)
      field_simp [hr.ne', hc1, hc2, habs]; rw [sq_abs]; ring
  refine ⟨c, hdiff_const, hcos_formula, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ Real.cos (α₁ t) * Real.cos (α₂ t)
  have hg_cont : ContinuousOn g (Ioo a b) := fun s hs ↦
    ((Real.continuous_cos.continuousAt.comp (hα₁ s hs).continuousAt).mul
      (Real.continuous_cos.continuousAt.comp (hα₂ s hs).continuousAt)).continuousWithinAt
  have hg_ne : ∀ s ∈ Ioo a b, g s ≠ 0 := fun s hs ↦ mul_ne_zero (hcos₁ s hs) (hcos₂ s hs)
  have hsame : 0 < g t₁ * g t₂ := by
    by_contra hle; push Not at hle
    have hsub := (convex_Ioo a b).ordConnected.uIcc_subset ht₁ ht₂
    have h0mem : (0 : ℝ) ∈ uIcc (g t₁) (g t₂) := by
      rw [mem_uIcc]
      rcases lt_or_gt_of_ne (hg_ne t₁ ht₁) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (hg_ne t₂ ht₂) with h2 | h2
      · nlinarith
      · exact Or.inl ⟨h1.le, h2.le⟩
      · exact Or.inr ⟨h2.le, h1.le⟩
      · nlinarith
    obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc (hg_cont.mono hsub) h0mem
    exact hg_ne s (hsub hs) hs0
  have hsign : g t₁ / |g t₁| = g t₂ / |g t₂| := by
    rcases lt_or_gt_of_ne (hg_ne t₁ ht₁) with h1 | h1
    · have h2 : g t₂ < 0 := by nlinarith
      rw [abs_of_neg h1, abs_of_neg h2, div_neg_self h1.ne, div_neg_self h2.ne]
    · have h2 : 0 < g t₂ := by nlinarith
      rw [abs_of_pos h1, abs_of_pos h2, div_self h1.ne', div_self h2.ne']
  refine Real.injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ?_
  rw [cos_angle, cos_angle, hcos_formula t₁ ht₁, hcos_formula t₂ ht₂]
  exact congrArg (· * Real.cos c) hsign

end ConstantViewingAngle

/-! ### Section 3b: Planar Curves and Geodesics on the Evolute Cylinder -/

section PlaneCurveCylinderGeodesic

/-- The **3D planar evolute** $\xi(t) + r_\xi(t) N_\xi(t)$ lying in the osculating plane of
$\xi : \mathbb{R} \to \mathbb{R}^3$. -/
noncomputable def planeEvolute3D (ξ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  ξ t + curvatureRadius ξ t • principalNormal ξ t

/-- Definitional unfolding of `planeEvolute3D`. -/
lemma planeEvolute3D_def (ξ : ℝ → ℝ³) (t : ℝ) :
    planeEvolute3D ξ t = ξ t + curvatureRadius ξ t • principalNormal ξ t := by rfl

/-- The **evolute cylinder** over the planar evolute `planeEvolute3D ξ` along direction `b₀`,
parametrized by $\sigma(t, v) = \mathrm{planeEvolute3D}\,\xi\,t + v \, b_0$. -/
noncomputable def evoluteCylinder (ξ : ℝ → ℝ³) (b₀ : ℝ³) (p : ℝ²) : ℝ³ :=
  planeEvolute3D ξ (p 0) + p 1 • b₀

/-- Definitional unfolding of `evoluteCylinder`. -/
lemma evoluteCylinder_def (ξ : ℝ → ℝ³) (b₀ : ℝ³) (p : ℝ²) :
    evoluteCylinder ξ b₀ p = planeEvolute3D ξ (p 0) + p 1 • b₀ := by rfl

private lemma hasDerivAt_planeEvolute3D_of_torsion_zero {ξ : ℝ → ℝ³} {t : ℝ}
    (hξ : ContDiffAt ℝ 3 ξ t) (hunit : ‖deriv ξ t‖ = 1) (hκ : 0 < frenetCurvature ξ t)
    (hτ : frenetTorsion ξ t = 0) :
    HasDerivAt (planeEvolute3D ξ) (deriv (curvatureRadius ξ) t • principalNormal ξ t) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hd0 : HasDerivAt ξ (curveTangent ξ t) t :=
    curveTangent_of_unitSpeed hunit ▸ (hξ.differentiableAt (by norm_num)).hasDerivAt
  have hr_has : HasDerivAt (curvatureRadius ξ) (deriv (curvatureRadius ξ) t) t :=
    ((contDiffAt_curvatureRadius (n := 1) hξ hreg hacc).differentiableAt one_ne_zero).hasDerivAt
  rw [funext (planeEvolute3D_def ξ)]
  refine (hd0.add (hr_has.smul (hasDerivAt_principalNormal_of_unitSpeed hξ hunit hκ))).congr_deriv
    ?_
  rw [hτ, zero_smul, add_zero, smul_smul, mul_neg, neg_smul,
    curvatureRadius_mul_frenetCurvature hκ.ne', one_smul]; abel

private lemma hasFDerivAt_evoluteCylinder {ξ : ℝ → ℝ³} {b₀ : ℝ³} {p : ℝ²}
    (hξ : ContDiffAt ℝ 3 ξ (p 0)) (hunit : ‖deriv ξ (p 0)‖ = 1)
    (hκ : 0 < frenetCurvature ξ (p 0)) (hτ : frenetTorsion ξ (p 0) = 0) :
    HasFDerivAt (evoluteCylinder ξ b₀)
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (deriv (curvatureRadius ξ) (p 0) • principalNormal ξ (p 0)) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight b₀) p := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have h1 : HasFDerivAt (fun q : ℝ² ↦ planeEvolute3D ξ (q 0))
      (P0.smulRight (deriv (curvatureRadius ξ) (p 0) • principalNormal ξ (p 0))) p :=
    (HasFDerivAt.comp p (g := planeEvolute3D ξ) (f := P0)
      (hasDerivAt_planeEvolute3D_of_torsion_zero hξ hunit hκ hτ).hasFDerivAt
      P0.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [P0])
  rw [funext (evoluteCylinder_def ξ b₀)]
  exact h1.add (by simpa only [P1, PiLp.proj_apply] using P1.hasFDerivAt.smul_const b₀)

private lemma gaussCurvature_evoluteCylinder {ξ : ℝ → ℝ³} {b₀ : ℝ³} {a b : ℝ} {p : ℝ²}
    (hp0 : p 0 ∈ Ioo a b) (hξ : ContDiffOn ℝ 3 ξ (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, ‖deriv ξ t‖ = 1) (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature ξ t)
    (hτ : ∀ t ∈ Ioo a b, frenetTorsion ξ t = 0) :
    ParametricSurface.gaussCurvature (evoluteCylinder ξ b₀) p = 0 := by
  by_cases hnc : ParametricSurface.normalCross (evoluteCylinder ξ b₀) p = 0
  · exact ParametricSurface.gaussCurvature_of_normalCross_eq_zero hnc
  · let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    have hev : (fun q ↦ ParametricSurface.paramTangent (evoluteCylinder ξ b₀) q 1) =ᶠ[𝓝 p]
        fun _ ↦ b₀ := by
      filter_upwards [P0.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds hp0)] with q hq
      rw [ParametricSurface.paramTangent_def,
        (hasFDerivAt_evoluteCylinder (hξ.contDiffAt (isOpen_Ioo.mem_nhds hq))
          (hunit _ hq) (hκ _ hq) (hτ _ hq)).fderiv]; simp
    have hfd : fderiv ℝ (fun q ↦ ParametricSurface.paramTangent (evoluteCylinder ξ b₀) q 1) p = 0 :=
      ((hasFDerivAt_const b₀ p).congr_of_eventuallyEq hev).fderiv
    have hII (i : Fin 2) : ParametricSurface.secondFundFormMat (evoluteCylinder ξ b₀) p i 1 = 0 :=
      by rw [ParametricSurface.secondFundFormMat_apply, ParametricSurface.paramSecondDeriv_def, hfd]
         simp
    rw [ParametricSurface.gaussCurvature_eq_det_div hnc, Matrix.det_fin_two, hII 0, hII 1]; simp

/-- **Spatial Monge evolutes of a planar curve as geodesics on the evolute cylinder**: for a $C^4$
unit-speed curve $\xi$ on $(a, b)$ ($a < b$) with $\kappa_\xi > 0$ and $\tau_\xi = 0$, and a phase
$\alpha$ with $\alpha' = \tau_\xi$ and $\cos \alpha \neq 0$ on $(a, b)$, there exist a constant
angle $\alpha_0 \in \mathbb{R}$ and a constant unit binormal vector $b_0 \in \mathbb{R}^3$ such
that for all $t \in (a, b)$:
1. $\alpha(t) = \alpha_0$ and $B_\xi(t) = b_0$;
2. `planeEvolute3D ξ t` lies in the fixed plane orthogonal to $b_0$ through $\xi(t_0)$ and
   `mongeEvolute ξ α t` lies on `evoluteCylinder ξ b₀` at $(t, -r_\xi(t) \tan \alpha_0)$;
3. `evoluteCylinder ξ b₀` is flat (Gaussian curvature $0$); and
4. at every non-cuspidal point ($r'_\xi(t) \neq 0$), the Monge evolute makes constant slope with
   the cylinder rulings $b_0$, has nonzero normal acceleration, and both its normal acceleration
   and principal normal are orthogonal to the two nondegenerate coordinate tangents
   $r'_\xi(t) N_\xi(t)$ and $b_0$ of `evoluteCylinder ξ b₀`. -/
theorem mongeEvolute_planeCurve_geodesic_on_evoluteCylinder {ξ : ℝ → ℝ³} {α : ℝ → ℝ}
    {a b : ℝ} (hab : a < b) (hξ : ContDiffOn ℝ 4 ξ (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, ‖deriv ξ t‖ = 1) (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature ξ t)
    (hτ : ∀ t ∈ Ioo a b, frenetTorsion ξ t = 0)
    (hα : ∀ t ∈ Ioo a b, HasDerivAt α (frenetTorsion ξ t) t)
    (hcos : ∀ t ∈ Ioo a b, Real.cos (α t) ≠ 0) :
    ∃ α₀ : ℝ, ∃ b₀ : ℝ³, ‖b₀‖ = 1 ∧ ∀ t ∈ Ioo a b,
      (α t = α₀ ∧ curveBinormal ξ t = b₀) ∧
      ((∀ t₀ ∈ Ioo a b, ⟪planeEvolute3D ξ t - ξ t₀, b₀⟫ = 0) ∧
        mongeEvolute ξ α t =
          evoluteCylinder ξ b₀ (toLp 2 ![t, -(curvatureRadius ξ t * Real.tan α₀)])) ∧
      (∀ v : ℝ, ParametricSurface.gaussCurvature (evoluteCylinder ξ b₀) (toLp 2 ![t, v]) = 0) ∧
      (deriv (curvatureRadius ξ) t ≠ 0 →
        let p : ℝ² := toLp 2 ![t, -(curvatureRadius ξ t * Real.tan α₀)]
        ParametricSurface.paramTangent (evoluteCylinder ξ b₀) p 0 =
            deriv (curvatureRadius ξ) t • principalNormal ξ t ∧
          ParametricSurface.paramTangent (evoluteCylinder ξ b₀) p 1 = b₀ ∧
          curveNormalAccel (mongeEvolute ξ α) t ≠ 0 ∧
          ⟪curveTangent (mongeEvolute ξ α) t, b₀⟫ =
            -(deriv (curvatureRadius ξ) t / |deriv (curvatureRadius ξ) t|) *
              (Real.cos α₀ / |Real.cos α₀|) * Real.sin α₀ ∧
          |⟪curveTangent (mongeEvolute ξ α) t, b₀⟫| = |Real.sin α₀| ∧
          (⟪curveNormalAccel (mongeEvolute ξ α) t,
              ParametricSurface.paramTangent (evoluteCylinder ξ b₀) p 0⟫ = 0 ∧
            ⟪curveNormalAccel (mongeEvolute ξ α) t,
              ParametricSurface.paramTangent (evoluteCylinder ξ b₀) p 1⟫ = 0) ∧
          (⟪principalNormal (mongeEvolute ξ α) t,
              ParametricSurface.paramTangent (evoluteCylinder ξ b₀) p 0⟫ = 0 ∧
            ⟪principalNormal (mongeEvolute ξ α) t,
              ParametricSurface.paramTangent (evoluteCylinder ξ b₀) p 1⟫ = 0)) := by
  let tmid : ℝ := (a + b) / 2
  have htmid : tmid ∈ Ioo a b := ⟨by dsimp [tmid]; linarith, by dsimp [tmid]; linarith⟩
  let α₀ : ℝ := α tmid; let b₀ : ℝ³ := curveBinormal ξ tmid
  obtain ⟨hreg_m, hacc_m⟩ := frenetCurvature_pos_iff.mp (hκ tmid htmid)
  have hα_const : ∀ t ∈ Ioo a b, α t = α₀ := fun t ht ↦
    apply_eq_of_hasDerivAt_zero_Ioo (fun s hs ↦ by simpa [hτ s hs] using hα s hs) ht htmid
  have hB_const : ∀ t ∈ Ioo a b, curveBinormal ξ t = b₀ := fun t ht ↦
    apply_eq_of_hasDerivAt_zero_Ioo (fun s hs ↦ by
      simpa [hτ s hs] using hasDerivAt_curveBinormal_of_unitSpeed
        ((hξ.contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by norm_num)) (hunit s hs) (hκ s hs))
      ht htmid
  have hξ_b₀ : ∀ t ∈ Ioo a b, ∀ t₀ ∈ Ioo a b, ⟪ξ t - ξ t₀, b₀⟫ = 0 := fun t ht t₀ ht₀ ↦ by
    have hd : ∀ s ∈ Ioo a b, HasDerivAt (fun u ↦ ⟪ξ u - ξ t₀, b₀⟫) 0 s := fun s hs ↦ by
      have hξs := (hξ.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
      refine ((hξs.hasDerivAt.sub_const (ξ t₀)).inner ℝ (hasDerivAt_const s b₀)).congr_deriv ?_
      rw [inner_zero_right, zero_add, ← curveTangent_of_unitSpeed (hunit s hs), ← hB_const s hs,
        inner_curveTangent_curveBinormal]
    simpa using apply_eq_of_hasDerivAt_zero_Ioo hd ht ht₀
  refine ⟨α₀, b₀, norm_curveBinormal hreg_m hacc_m, fun t ht ↦ ?_⟩
  have hnhds := isOpen_Ioo.mem_nhds ht; have hξ4 := hξ.contDiffAt hnhds
  have hξ3 : ContDiffAt ℝ 3 ξ t := hξ4.of_le (by norm_num)
  have hαt := hα_const t ht; have hBt := hB_const t ht
  have hcos₀ : Real.cos α₀ ≠ 0 := hαt ▸ hcos t ht
  have hplane : ∀ t₀ ∈ Ioo a b, ⟪planeEvolute3D ξ t - ξ t₀, b₀⟫ = 0 := fun t₀ ht₀ ↦ by
    rw [planeEvolute3D_def,
      show ξ t + curvatureRadius ξ t • principalNormal ξ t - ξ t₀ =
        (ξ t - ξ t₀) + curvatureRadius ξ t • principalNormal ξ t by abel,
      inner_add_left, real_inner_smul_left, hξ_b₀ t ht t₀ ht₀, ← hBt,
      inner_principalNormal_curveBinormal, mul_zero, zero_add]
  have hcyl : mongeEvolute ξ α t =
      evoluteCylinder ξ b₀ (toLp 2 ![t, -(curvatureRadius ξ t * Real.tan α₀)]) := by
    rw [mongeEvolute_def, evoluteCylinder_def, planeEvolute3D_def, hαt, hBt]
    simp [neg_smul, sub_eq_add_neg]
  refine ⟨⟨hαt, hBt⟩, ⟨hplane, hcyl⟩, fun v ↦ gaussCurvature_evoluteCylinder
    (hp0 := by simpa using ht) (hξ.of_le (by norm_num)) hunit hκ hτ, fun hr' ↦ ?_⟩
  intro p
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  let W : ℝ³ := principalNormal ξ t - Real.tan α₀ • b₀
  have hW_norm : ‖W‖ = 1 / |Real.cos α₀| := by
    simpa [W, hBt] using norm_sub_tan_smul_binormal (hκ t ht) hcos₀
  have hW_ne : W ≠ 0 :=
    norm_ne_zero_iff.mp (hW_norm ▸ div_ne_zero one_ne_zero (abs_ne_zero.mpr hcos₀))
  have hd1 : deriv (mongeEvolute ξ α) t = deriv (curvatureRadius ξ) t • W := by
    rw [deriv_mongeEvolute hξ3 (hunit t ht) (hκ t ht) (hα t ht) (hcos t ht), hτ t ht, mul_zero,
      zero_mul, add_zero, hαt, hBt]
  have hderiv_norm : ‖deriv (mongeEvolute ξ α) t‖ =
      |deriv (curvatureRadius ξ) t| / |Real.cos α₀| := by
    rw [hd1, norm_smul, Real.norm_eq_abs, hW_norm, mul_one_div]
  have hslope : ⟪curveTangent (mongeEvolute ξ α) t, b₀⟫ =
      -(deriv (curvatureRadius ξ) t / |deriv (curvatureRadius ξ) t|) *
        (Real.cos α₀ / |Real.cos α₀|) * Real.sin α₀ := by
    have hWb₀ : ⟪W, b₀⟫ = -Real.tan α₀ := by
      dsimp only [W]; rw [inner_sub_left, real_inner_smul_left, ← hBt, hf.inner_n_b, hf.inner_b_b]
      ring
    rw [curveTangent_def, hderiv_norm, hd1, smul_smul, real_inner_smul_left, hWb₀,
      Real.tan_eq_sin_div_cos]
    field_simp [abs_ne_zero.mpr hr', hcos₀, abs_ne_zero.mpr hcos₀]; rw [sq_abs]; ring
  have hslope_abs : |⟪curveTangent (mongeEvolute ξ α) t, b₀⟫| = |Real.sin α₀| := by
    rw [hslope, neg_mul, neg_mul, abs_neg, abs_mul, abs_mul, abs_div, abs_div, abs_abs, abs_abs,
      div_self (abs_ne_zero.mpr hr'), div_self (abs_ne_zero.mpr hcos₀), one_mul, one_mul]
  have hr'_has : HasDerivAt (deriv (curvatureRadius ξ)) (deriv (deriv (curvatureRadius ξ)) t) t :=
    (((contDiffAt_curvatureRadius (n := 2) hξ4 hreg hacc).derivWithin (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hW_has : HasDerivAt (fun s ↦ principalNormal ξ s - Real.tan α₀ • b₀)
      (-frenetCurvature ξ t • curveTangent ξ t) t := by
    simpa [hτ t ht] using
      (hasDerivAt_principalNormal_of_unitSpeed hξ3 (hunit t ht) (hκ t ht)).sub_const
        (Real.tan α₀ • b₀)
  have hev_d1 : deriv (mongeEvolute ξ α) =ᶠ[𝓝 t]
      fun s ↦ deriv (curvatureRadius ξ) s • (principalNormal ξ s - Real.tan α₀ • b₀) := by
    filter_upwards [hnhds] with s hs
    rw [deriv_mongeEvolute ((hξ.contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by norm_num))
      (hunit s hs) (hκ s hs) (hα s hs) (hcos s hs), hτ s hs, mul_zero, zero_mul, add_zero,
      hα_const s hs, hB_const s hs]
  have hd2 : deriv (deriv (mongeEvolute ξ α)) t =
      deriv (deriv (curvatureRadius ξ)) t • W +
        (-(deriv (curvatureRadius ξ) t * frenetCurvature ξ t)) • curveTangent ξ t := by
    rw [((hr'_has.smul hW_has).congr_of_eventuallyEq hev_d1).deriv, smul_smul, mul_neg, neg_smul]
    abel
  have hd1_dd2 : ⟪deriv (deriv (mongeEvolute ξ α)) t, deriv (mongeEvolute ξ α) t⟫ =
      deriv (deriv (curvatureRadius ξ)) t * deriv (curvatureRadius ξ) t * ‖W‖ ^ 2 := by
    have hTW : ⟪curveTangent ξ t, W⟫ = 0 := by
      dsimp only [W]; rw [inner_sub_right, real_inner_smul_right, hf.inner_t_n, ← hBt, hf.inner_t_b]
      ring
    rw [hd2, hd1, inner_add_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hTW]; ring
  have hna : curveNormalAccel (mongeEvolute ξ α) t =
      (-(deriv (curvatureRadius ξ) t * frenetCurvature ξ t)) • curveTangent ξ t := by
    rw [curveNormalAccel_def, hd1_dd2, hd2, hderiv_norm, hd1, smul_smul, smul_smul]
    have hcoeff : ((|deriv (curvatureRadius ξ) t| / |Real.cos α₀|) ^ 2)⁻¹ *
        (deriv (deriv (curvatureRadius ξ)) t * deriv (curvatureRadius ξ) t * ‖W‖ ^ 2) *
        deriv (curvatureRadius ξ) t = deriv (deriv (curvatureRadius ξ)) t := by
      rw [show (|deriv (curvatureRadius ξ) t| / |Real.cos α₀|) ^ 2 =
        deriv (curvatureRadius ξ) t ^ 2 * ‖W‖ ^ 2 by
        rw [hW_norm, div_pow, div_pow, one_pow, sq_abs, mul_one_div]]
      field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hW_ne), pow_ne_zero 2 hr']
    rw [hcoeff]; abel
  have hna_ne : curveNormalAccel (mongeEvolute ξ α) t ≠ 0 := hna ▸
    smul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hr' (hκ t ht).ne'))
      (norm_ne_zero_iff.mp (by rw [norm_curveTangent hreg]; exact one_ne_zero))
  have hp0 : p 0 = t := by simp [p]
  have hfd_cyl := (hasFDerivAt_evoluteCylinder (b₀ := b₀) (p := p)
    (hp0 ▸ hξ3) (hp0 ▸ hunit t ht) (hp0 ▸ hκ t ht) (hp0 ▸ hτ t ht)).fderiv
  have hpt0 : ParametricSurface.paramTangent (evoluteCylinder ξ b₀) p 0 =
      deriv (curvatureRadius ξ) t • principalNormal ξ t := by
    rw [ParametricSurface.paramTangent_def, hfd_cyl]; simp [hp0]
  have hpt1 : ParametricSurface.paramTangent (evoluteCylinder ξ b₀) p 1 = b₀ := by
    rw [ParametricSurface.paramTangent_def, hfd_cyl]; simp
  have hna0 : ⟪curveNormalAccel (mongeEvolute ξ α) t,
      ParametricSurface.paramTangent (evoluteCylinder ξ b₀) p 0⟫ = 0 := by
    rw [hna, hpt0, real_inner_smul_left, real_inner_smul_right, hf.inner_t_n]; ring
  have hna1 : ⟪curveNormalAccel (mongeEvolute ξ α) t,
      ParametricSurface.paramTangent (evoluteCylinder ξ b₀) p 1⟫ = 0 := by
    rw [hna, hpt1, real_inner_smul_left, ← hBt, hf.inner_t_b, mul_zero]
  exact ⟨hpt0, hpt1, hna_ne, hslope, hslope_abs, ⟨hna0, hna1⟩,
    ⟨by rw [principalNormal_def, real_inner_smul_left, hna0, mul_zero],
      by rw [principalNormal_def, real_inner_smul_left, hna1, mul_zero]⟩⟩

end PlaneCurveCylinderGeodesic

/-! ### Section 4: Distance, Speed, Cusps, and Escapes to Infinity -/

section DistanceSpeedCuspsAndInfinity

/-- Exact distance from $\xi(t)$ to its Monge evolute:
$\|\eta(t) - \xi(t)\| = 1 / (\kappa_\xi(t) |\cos \alpha(t)|)$. -/
theorem norm_mongeEvolute_sub {ξ : ℝ → ℝ³} {α : ℝ → ℝ} {t : ℝ}
    (hκ : 0 < frenetCurvature ξ t) (hcos : Real.cos (α t) ≠ 0) :
    ‖mongeEvolute ξ α t - ξ t‖ = 1 / (frenetCurvature ξ t * |Real.cos (α t)|) := by
  rw [mongeEvolute_sub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (curvatureRadius_pos hκ),
    norm_sub_tan_smul_binormal hκ hcos, curvatureRadius_def]
  field_simp [hκ.ne', abs_ne_zero.mpr hcos]

private lemma hasDerivAt_inv_curvature_mul_cos {ξ : ℝ → ℝ³} {α : ℝ → ℝ} {t : ℝ}
    (hξ : ContDiffAt ℝ 3 ξ t) (hκ : 0 < frenetCurvature ξ t)
    (hα : HasDerivAt α (frenetTorsion ξ t) t) (hcos : Real.cos (α t) ≠ 0) :
    HasDerivAt (fun s ↦ 1 / (frenetCurvature ξ s * Real.cos (α s)))
      ((deriv (curvatureRadius ξ) t + curvatureRadius ξ t * frenetTorsion ξ t * Real.tan (α t)) /
        Real.cos (α t)) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hκ_has :=
    ((contDiffAt_frenetCurvature (n := 1) hξ hreg hacc).differentiableAt one_ne_zero).hasDerivAt
  have hcos_has : HasDerivAt (fun s ↦ Real.cos (α s)) (-Real.sin (α t) * frenetTorsion ξ t) t :=
    (Real.hasDerivAt_cos (α t)).comp t hα
  refine ((hasDerivAt_const t (1 : ℝ)).fun_div (hκ_has.fun_mul hcos_has)
    (mul_ne_zero hκ.ne' hcos)).congr_deriv ?_
  rw [deriv_curvatureRadius hξ hreg hacc, curvatureRadius_def, Real.tan_eq_sin_div_cos]
  field_simp [hκ.ne', hcos]; ring

/-- **Speed of a Monge evolute**:
$\|\eta'(t)\| = \left|\left(\frac{1}{\kappa_\xi \cos \alpha}\right)'(t)\right|$. -/
theorem norm_deriv_mongeEvolute {ξ : ℝ → ℝ³} {α : ℝ → ℝ} {t : ℝ}
    (hξ : ContDiffAt ℝ 3 ξ t) (hunit : ‖deriv ξ t‖ = 1) (hκ : 0 < frenetCurvature ξ t)
    (hα : HasDerivAt α (frenetTorsion ξ t) t) (hcos : Real.cos (α t) ≠ 0) :
    ‖deriv (mongeEvolute ξ α) t‖ =
      |deriv (fun s ↦ 1 / (frenetCurvature ξ s * Real.cos (α s))) t| := by
  rw [deriv_mongeEvolute hξ hunit hκ hα hcos, norm_smul, Real.norm_eq_abs,
    norm_sub_tan_smul_binormal hκ hcos, (hasDerivAt_inv_curvature_mul_cos hξ hκ hα hcos).deriv,
    abs_div, mul_one_div]

/-- **Speed of a Monge evolute** in terms of $|\cos \alpha|$:
$\|\eta'(t)\| = \left|\left(\frac{1}{\kappa_\xi |\cos \alpha|}\right)'(t)\right|$. -/
theorem norm_deriv_mongeEvolute_abs {ξ : ℝ → ℝ³} {α : ℝ → ℝ} {t : ℝ}
    (hξ : ContDiffAt ℝ 3 ξ t) (hunit : ‖deriv ξ t‖ = 1) (hκ : 0 < frenetCurvature ξ t)
    (hα : HasDerivAt α (frenetTorsion ξ t) t) (hcos : Real.cos (α t) ≠ 0) :
    ‖deriv (mongeEvolute ξ α) t‖ =
      |deriv (fun s ↦ 1 / (frenetCurvature ξ s * |Real.cos (α s)|)) t| := by
  rw [norm_deriv_mongeEvolute hξ hunit hκ hα hcos]
  have hcont : ContinuousAt (fun s ↦ Real.cos (α s)) t :=
    Real.continuous_cos.continuousAt.comp hα.continuousAt
  rcases lt_or_gt_of_ne hcos with hneg | hpos
  · have hev : (fun s ↦ 1 / (frenetCurvature ξ s * |Real.cos (α s)|)) =ᶠ[𝓝 t]
        fun s ↦ -(1 / (frenetCurvature ξ s * Real.cos (α s))) := by
      filter_upwards [hcont.eventually (gt_mem_nhds hneg)] with s hs
      rw [abs_of_neg hs, mul_neg, div_neg]
    rw [hev.deriv_eq, deriv.fun_neg, abs_neg]
  · have hev : (fun s ↦ 1 / (frenetCurvature ξ s * |Real.cos (α s)|)) =ᶠ[𝓝 t]
        fun s ↦ 1 / (frenetCurvature ξ s * Real.cos (α s)) := by
      filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with s hs; rw [abs_of_pos hs]
    rw [hev.deriv_eq]

/-- **Counterexample to the unsigned Monge evolute speed formula**: on the unit-speed circular
helix `circularHelix (3 / 5) (4 / 5)` with phase $\alpha(t) = \frac{4}{5} t - \frac{1}{2}$, at
$t = 0$ one has $\left(\frac{1}{\kappa |\cos \alpha|}\right)'(0) < 0 < \|\eta'(0)\|$, refuting
the unsigned identity $\|\eta'\| = (1 / (\kappa |\cos \alpha|))'$. -/
theorem circularHelix_mongeEvolute_speed_neg_deriv_counterexample :
    let ξ := circularHelix (3 / 5) (4 / 5)
    let α : ℝ → ℝ := fun t ↦ (4 / 5 : ℝ) * t - 1 / 2
    (∀ t, ‖deriv ξ t‖ = 1) ∧
    (∀ t, HasDerivAt α (frenetTorsion ξ t) t) ∧
    deriv (fun s ↦ 1 / (frenetCurvature ξ s * |Real.cos (α s)|)) 0 < 0 ∧
    0 < ‖deriv (mongeEvolute ξ α) 0‖ ∧
    ‖deriv (mongeEvolute ξ α) 0‖ ≠
      deriv (fun s ↦ 1 / (frenetCurvature ξ s * |Real.cos (α s)|)) 0 := by
  intro ξ α
  have hbase := unitSpeed_circularHelix_three_fifths_four_fifths_exterior
  have hκ_val : ∀ t, frenetCurvature ξ t = 3 / 5 := fun t ↦ (hbase.2.1 t).1
  have hτ_val : ∀ t, frenetTorsion ξ t = 4 / 5 := fun t ↦ (hbase.2.1 t).2.1
  have hα : ∀ t, HasDerivAt α (frenetTorsion ξ t) t := fun t ↦ by
    rw [hτ_val t]
    simpa [α] using ((hasDerivAt_id t).const_mul (4 / 5 : ℝ)).sub_const (1 / 2 : ℝ)
  have h0 : α 0 = -(1 / 2 : ℝ) := by simp [α]
  have hcos_pos : 0 < Real.cos (α 0) := by
    rw [h0, Real.cos_neg]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsin_neg : Real.sin (α 0) < 0 := by
    rw [h0, Real.sin_neg]
    linarith [Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith [Real.pi_gt_three])]
  have hξ_cd : ContDiffAt ℝ 3 ξ 0 :=
    ((contDiff_circularHelix (3 / 5) (4 / 5)).contDiffAt).of_le (by exact_mod_cast le_top)
  have hκ0 : 0 < frenetCurvature ξ 0 := by rw [hκ_val 0]; norm_num
  have hderiv_neg : deriv (fun s ↦ 1 / (frenetCurvature ξ s * |Real.cos (α s)|)) 0 < 0 := by
    have hcont : ContinuousAt (fun s ↦ Real.cos (α s)) 0 :=
      Real.continuous_cos.continuousAt.comp (hα 0).continuousAt
    have hev : (fun s ↦ 1 / (frenetCurvature ξ s * |Real.cos (α s)|)) =ᶠ[𝓝 0]
        fun s ↦ 1 / (frenetCurvature ξ s * Real.cos (α s)) := by
      filter_upwards [hcont.eventually (lt_mem_nhds hcos_pos)] with s hs; rw [abs_of_pos hs]
    rw [hev.deriv_eq, (hasDerivAt_inv_curvature_mul_cos hξ_cd hκ0 (hα 0) hcos_pos.ne').deriv,
      show curvatureRadius ξ = fun _ ↦ (5 / 3 : ℝ) from funext fun s ↦ by
        rw [curvatureRadius_def, hκ_val s]; norm_num,
      deriv_const, zero_add, hτ_val 0, Real.tan_eq_sin_div_cos,
      show (5 / 3 : ℝ) * (4 / 5) * (Real.sin (α 0) / Real.cos (α 0)) / Real.cos (α 0) =
        (4 / 3 : ℝ) * Real.sin (α 0) / Real.cos (α 0) ^ 2 by field_simp [hcos_pos.ne']]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hsin_neg)
      (sq_pos_of_pos hcos_pos)
  have hnorm_pos : 0 < ‖deriv (mongeEvolute ξ α) 0‖ :=
    (norm_deriv_mongeEvolute_abs hξ_cd (hbase.1 0) hκ0 (hα 0) hcos_pos.ne').symm ▸
      abs_pos.mpr hderiv_neg.ne
  exact ⟨hbase.1, hα, hderiv_neg, hnorm_pos, by linarith⟩

/-- **Cusps of a Monge evolute**: at a $C^3$ unit-speed point with $\kappa_\xi(t) > 0$,
$\alpha'(t) = \tau_\xi(t)$, and $\cos \alpha(t) \neq 0$, a Monge evolute has a cusp iff
$(\kappa_\xi \cos \alpha)'(t) = 0$. -/
theorem deriv_mongeEvolute_eq_zero_iff {ξ : ℝ → ℝ³} {α : ℝ → ℝ} {t : ℝ}
    (hξ : ContDiffAt ℝ 3 ξ t) (hunit : ‖deriv ξ t‖ = 1) (hκ : 0 < frenetCurvature ξ t)
    (hα : HasDerivAt α (frenetTorsion ξ t) t) (hcos : Real.cos (α t) ≠ 0) :
    deriv (mongeEvolute ξ α) t = 0 ↔
      deriv (fun s ↦ frenetCurvature ξ s * Real.cos (α s)) t = 0 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hcos_has : HasDerivAt (fun s ↦ Real.cos (α s)) (-Real.sin (α t) * frenetTorsion ξ t) t :=
    (Real.hasDerivAt_cos (α t)).comp t hα
  have hprod := (((contDiffAt_frenetCurvature (n := 1) hξ hreg hacc).differentiableAt
    one_ne_zero).hasDerivAt).fun_mul hcos_has
  have hden := mul_ne_zero hκ.ne' hcos
  have hinv := (hasDerivAt_const t (1 : ℝ)).fun_div hprod hden
  rw [← norm_eq_zero, norm_deriv_mongeEvolute hξ hunit hκ hα hcos, abs_eq_zero, hinv.deriv,
    ← hprod.deriv]
  simp [pow_ne_zero 2 hden]

private lemma tendsto_norm_atTop_of_sub_ge {ξ η : ℝ → ℝ³} {g : ℝ → ℝ} {t₀ : ℝ}
    (hξ_cont : ContinuousAt ξ t₀) (hg : Tendsto g (𝓝[≠] t₀) atTop)
    (hle : ∀ᶠ t in 𝓝[≠] t₀, g t ≤ ‖η t - ξ t‖) :
    Tendsto (fun t ↦ ‖η t‖) (𝓝[≠] t₀) atTop := by
  refine tendsto_atTop_mono' _ ?_ (hg.atTop_add (tendsto_const_nhds (x := -(‖ξ t₀‖ + 1))))
  filter_upwards [hle, nhdsWithin_le_nhds
    (hξ_cont.norm.eventually (gt_mem_nhds (lt_add_one ‖ξ t₀‖)))] with t hgt hξt
  have htri := norm_sub_norm_le (η t - ξ t) (-ξ t)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri; linarith

/-- **Escape to infinity when $\cos \alpha(t_0) = 0$**: if $\kappa_\xi(t_0) > 0$,
$\cos \alpha(t_0) = 0$, and $\cos \alpha(t) \neq 0$ for $t \neq t_0$ near $t_0$, then
`‖mongeEvolute ξ α t‖ → ∞` as $t \to t_0$ ($t \neq t_0$). -/
theorem tendsto_norm_mongeEvolute_atTop {ξ : ℝ → ℝ³} {α : ℝ → ℝ} {t₀ : ℝ}
    (hξ : ContDiffAt ℝ 2 ξ t₀) (hκ : 0 < frenetCurvature ξ t₀) (hα : ContinuousAt α t₀)
    (hcos0 : Real.cos (α t₀) = 0) (hcos_ne : ∀ᶠ t in 𝓝[≠] t₀, Real.cos (α t) ≠ 0) :
    Tendsto (fun t ↦ ‖mongeEvolute ξ α t‖) (𝓝[≠] t₀) atTop := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hκ_cont := (contDiffAt_frenetCurvature (n := 0) hξ hreg hacc).continuousAt
  have hden : Tendsto (fun t ↦ frenetCurvature ξ t * |Real.cos (α t)|) (𝓝[≠] t₀) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by rw [show (0 : ℝ) = frenetCurvature ξ t₀ * |Real.cos (α t₀)| by simp [hcos0]]
          exact (hκ_cont.mul (Real.continuous_cos.continuousAt.comp hα).abs).tendsto.mono_left
            nhdsWithin_le_nhds)
      (by filter_upwards [nhdsWithin_le_nhds (hκ_cont.eventually (lt_mem_nhds hκ)), hcos_ne] with
            t hκt hct; exact mul_pos hκt (abs_pos.mpr hct))
  refine tendsto_norm_atTop_of_sub_ge hξ.continuousAt (tendsto_inv_nhdsGT_zero.comp hden) ?_
  filter_upwards [nhdsWithin_le_nhds (hκ_cont.eventually (lt_mem_nhds hκ)), hcos_ne] with t hκt hct
  rw [norm_mongeEvolute_sub hκt hct, one_div]
  exact le_rfl

/-- **Escape to infinity when $\kappa_\xi(t_0) = 0$**: if $\kappa_\xi(t_0) = 0$ with
$\kappa_\xi(t) > 0$ and $\cos \alpha(t) \neq 0$ for $t \neq t_0$ near $t_0$, then
`‖mongeEvolute ξ α t‖ → ∞` as $t \to t_0$ ($t \neq t_0$). -/
theorem tendsto_norm_mongeEvolute_atTop_of_curvature_eq_zero {ξ : ℝ → ℝ³} {α : ℝ → ℝ} {t₀ : ℝ}
    (hξ_cont : ContinuousAt ξ t₀) (hκ_cont : ContinuousAt (frenetCurvature ξ) t₀)
    (hκ0 : frenetCurvature ξ t₀ = 0) (hκ_pos : ∀ᶠ t in 𝓝[≠] t₀, 0 < frenetCurvature ξ t)
    (hcos_ne : ∀ᶠ t in 𝓝[≠] t₀, Real.cos (α t) ≠ 0) :
    Tendsto (fun t ↦ ‖mongeEvolute ξ α t‖) (𝓝[≠] t₀) atTop := by
  have hκ_tendsto : Tendsto (frenetCurvature ξ) (𝓝[≠] t₀) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by rw [← hκ0]; exact hκ_cont.tendsto.mono_left nhdsWithin_le_nhds) hκ_pos
  refine tendsto_norm_atTop_of_sub_ge hξ_cont (tendsto_inv_nhdsGT_zero.comp hκ_tendsto) ?_
  filter_upwards [hκ_pos, hcos_ne] with t hκt hct
  rw [norm_mongeEvolute_sub hκt hct, one_div]
  exact inv_anti₀ (mul_pos hκt (abs_pos.mpr hct))
    (by simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (α t)) hκt.le)

end DistanceSpeedCuspsAndInfinity

/-! ### Section 5: Closed Monge Evolutes and Centrally Symmetric Curves -/

section ClosedMongeEvolutes

private lemma deriv_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a t : ℝ) : deriv (fun s ↦ f (s + a)) t = deriv f (t + a) :=
  deriv_comp_add_const f a t
private lemma curveTangent_shift (ξ : ℝ → ℝ³) (a t : ℝ) :
    curveTangent (fun s ↦ ξ (s + a)) t = curveTangent ξ (t + a) := by
  rw [curveTangent_def, curveTangent_def, deriv_shift]
private lemma curveNormalAccel_shift (ξ : ℝ → ℝ³) (a t : ℝ) :
    curveNormalAccel (fun s ↦ ξ (s + a)) t = curveNormalAccel ξ (t + a) := by
  rw [curveNormalAccel_def, curveNormalAccel_def, show deriv (fun s ↦ ξ (s + a)) =
    fun s ↦ deriv ξ (s + a) from funext (deriv_shift ξ a), deriv_shift]
private lemma frenetCurvature_shift (ξ : ℝ → ℝ³) (a t : ℝ) :
    frenetCurvature (fun s ↦ ξ (s + a)) t = frenetCurvature ξ (t + a) := by
  rw [frenetCurvature_def, frenetCurvature_def, deriv_shift, curveNormalAccel_shift]
private lemma curvatureRadius_shift (ξ : ℝ → ℝ³) (a t : ℝ) :
    curvatureRadius (fun s ↦ ξ (s + a)) t = curvatureRadius ξ (t + a) := by
  rw [curvatureRadius_def, curvatureRadius_def, frenetCurvature_shift]
private lemma principalNormal_shift (ξ : ℝ → ℝ³) (a t : ℝ) :
    principalNormal (fun s ↦ ξ (s + a)) t = principalNormal ξ (t + a) := by
  rw [principalNormal_def, principalNormal_def, curveNormalAccel_shift]
private lemma curveBinormal_shift (ξ : ℝ → ℝ³) (a t : ℝ) :
    curveBinormal (fun s ↦ ξ (s + a)) t = curveBinormal ξ (t + a) := by
  rw [curveBinormal_eq_cross3, curveBinormal_eq_cross3, curveTangent_shift, principalNormal_shift]
private lemma frenetTorsion_shift (ξ : ℝ → ℝ³) (a t : ℝ) :
    frenetTorsion (fun s ↦ ξ (s + a)) t = frenetTorsion ξ (t + a) := by
  rw [frenetTorsion_def, frenetTorsion_def, deriv_shift, show curveBinormal (fun s ↦ ξ (s + a)) =
    fun s ↦ curveBinormal ξ (s + a) from funext (curveBinormal_shift ξ a), deriv_shift,
    principalNormal_shift]

private lemma cos_eq_zero_sep {x y : ℝ} (hx : Real.cos x = 0) (hy : Real.cos y = 0)
    (hlt : |x - y| < Real.pi) : x = y := by
  rw [Real.cos_eq_zero_iff] at hx hy
  rcases hx with ⟨k, rfl⟩; rcases hy with ⟨m, rfl⟩
  have hdiff : ((2 * (k : ℝ) + 1) * Real.pi / 2) - ((2 * (m : ℝ) + 1) * Real.pi / 2) =
      ((k - m : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [hdiff, abs_mul, abs_of_pos Real.pi_pos] at hlt
  have habs : |(k - m : ℤ)| < 1 := by
    have : (|(k - m : ℤ)| : ℝ) < 1 := lt_of_mul_lt_mul_right
      (by simpa [Int.cast_abs] using hlt : (|(k - m : ℤ)| : ℝ) * Real.pi < 1 * Real.pi)
      Real.pi_pos.le
    exact_mod_cast this
  rw [sub_eq_zero.mp (Int.abs_lt_one_iff.mp habs)]

private lemma exists_mem_Icc_cos_ne_zero_and_add {u v I : ℝ} (huv : u < v) :
    ∃ x ∈ Icc u v, Real.cos x ≠ 0 ∧ Real.cos (x + I) ≠ 0 := by
  let δ : ℝ := min (v - u) Real.pi / 4
  have hδ_pos : 0 < δ := by have := lt_min (sub_pos.mpr huv) Real.pi_pos; positivity
  have hδ_le_pi : 4 * δ ≤ Real.pi := by dsimp [δ]; linarith [min_le_right (v - u) Real.pi]
  have hδ_le_vu : 4 * δ ≤ v - u := by dsimp [δ]; linarith [min_le_left (v - u) Real.pi]
  by_contra hall
  push Not at hall
  have hdisj : ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      Real.cos (u + k * δ) = 0 ∨ Real.cos (u + k * δ + I) = 0 := fun k hk1 hk3 ↦ by
    have hmem : u + k * δ ∈ Icc u v :=
      ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k], by
        have hk3' : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
        nlinarith⟩
    by_cases h1 : Real.cos (u + k * δ) = 0
    · exact Or.inl h1
    · exact Or.inr (hall _ hmem h1)
  have h12 : |(u + 1 * δ) - (u + 2 * δ)| < Real.pi := by
    rw [show (u + 1 * δ) - (u + 2 * δ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]; linarith
  have h13 : |(u + 1 * δ) - (u + 3 * δ)| < Real.pi := by
    rw [show (u + 1 * δ) - (u + 3 * δ) = -(2 * δ) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  have h23 : |(u + 2 * δ) - (u + 3 * δ)| < Real.pi := by
    rw [show (u + 2 * δ) - (u + 3 * δ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]; linarith
  rcases hdisj 1 (by omega) (by omega) with c1 | d1 <;>
    rcases hdisj 2 (by omega) (by omega) with c2 | d2 <;>
    rcases hdisj 3 (by omega) (by omega) with c3 | d3 <;> simp only [Nat.cast_one,
      Nat.cast_ofNat] at *
  · linarith [cos_eq_zero_sep c1 c2 h12]
  · linarith [cos_eq_zero_sep c1 c2 h12]
  · linarith [cos_eq_zero_sep c1 c3 h13]
  · linarith [cos_eq_zero_sep d2 d3 (by simpa [add_sub_add_right_eq_sub] using h23)]
  · linarith [cos_eq_zero_sep c2 c3 h23]
  · linarith [cos_eq_zero_sep d1 d3 (by simpa [add_sub_add_right_eq_sub] using h13)]
  · linarith [cos_eq_zero_sep d1 d2 (by simpa [add_sub_add_right_eq_sub] using h12)]
  · linarith [cos_eq_zero_sep d1 d2 (by simpa [add_sub_add_right_eq_sub] using h12)]

private lemma mongeEvolute_periodic_of_int_mul_pi {ξ : ℝ → ℝ³} {L α₀ : ℝ}
    (hper : Function.Periodic ξ L) (hξ : ContDiff ℝ 3 ξ) (hκ : ∀ t, 0 < frenetCurvature ξ t)
    {m : ℤ} (hm : ∫ s in (0 : ℝ)..L, frenetTorsion ξ s = m * Real.pi) (t : ℝ) :
    let α : ℝ → ℝ := fun s ↦ α₀ + ∫ u in (0 : ℝ)..s, frenetTorsion ξ u
    mongeEvolute ξ α (t + L) = mongeEvolute ξ α t := by
  intro α
  have hshift : (fun s ↦ ξ (s + L)) = ξ := funext hper
  have hτ_per : Function.Periodic (frenetTorsion ξ) L := fun s ↦ by
    rw [← frenetTorsion_shift, hshift]
  have hτ_cont : Continuous (frenetTorsion ξ) := continuous_iff_continuousAt.mpr fun s ↦ by
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s)
    exact (contDiffAt_frenetTorsion (n := 0) hξ.contDiffAt hreg hacc).continuousAt
  have hα_shift : α (t + L) = α t + m * Real.pi := by
    dsimp only [α]
    rw [hτ_per.intervalIntegral_add_eq_add 0 t (fun a b ↦ hτ_cont.intervalIntegrable a b), zero_add,
      hm]; ring
  rw [mongeEvolute_def, mongeEvolute_def, hper t, ← curvatureRadius_shift ξ L t,
    ← principalNormal_shift ξ L t, ← curveBinormal_shift ξ L t, hshift, hα_shift,
    Real.tan_periodic.int_mul m (α t)]

/-- **Closed Monge evolutes**: for an $L$-periodic $C^3$ space curve $\xi$ with $\kappa_\xi > 0$
and $\alpha(t) = \alpha_0 + \int_0^t \tau_\xi(s)\,ds$, the Monge evolute `mongeEvolute ξ α` is
$L$-periodic (on its finite domain) iff $\int_0^L \tau_\xi(s)\,ds \in \pi \mathbb{Z}$. -/
theorem mongeEvolute_periodic_iff {ξ : ℝ → ℝ³} {L α₀ : ℝ}
    (hper : Function.Periodic ξ L) (hξ : ContDiff ℝ 3 ξ) (hκ : ∀ t, 0 < frenetCurvature ξ t) :
    let α : ℝ → ℝ := fun t ↦ α₀ + ∫ s in (0 : ℝ)..t, frenetTorsion ξ s
    (∀ t, Real.cos (α t) ≠ 0 → Real.cos (α (t + L)) ≠ 0 →
      mongeEvolute ξ α (t + L) = mongeEvolute ξ α t) ↔
      ∃ m : ℤ, ∫ s in (0 : ℝ)..L, frenetTorsion ξ s = m * Real.pi := by
  intro α
  refine ⟨fun hmonge ↦ ?_,
    fun ⟨_, hm⟩ t _ _ ↦ mongeEvolute_periodic_of_int_mul_pi hper hξ hκ hm t⟩
  have hshift : (fun s ↦ ξ (s + L)) = ξ := funext hper
  have hτ_per : Function.Periodic (frenetTorsion ξ) L := fun s ↦ by
    rw [← frenetTorsion_shift, hshift]
  have hτ_cont : Continuous (frenetTorsion ξ) := continuous_iff_continuousAt.mpr fun s ↦ by
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s)
    exact (contDiffAt_frenetTorsion (n := 0) hξ.contDiffAt hreg hacc).continuousAt
  have hα_shift : ∀ t : ℝ, α (t + L) = α t + ∫ s in (0 : ℝ)..L, frenetTorsion ξ s := fun t ↦ by
    dsimp only [α]
    rw [hτ_per.intervalIntegral_add_eq_add 0 t (fun a b ↦ hτ_cont.intervalIntegrable a b), zero_add]
    ring
  by_contra hnot
  let I : ℝ := ∫ s in (0 : ℝ)..L, frenetTorsion ξ s
  have hI_ne : I ≠ 0 := fun h0 ↦ hnot ⟨0, by simpa [I] using h0⟩
  have hα_cont : Continuous α := continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b ↦ hτ_cont.intervalIntegrable a b) 0)
  have hmin_lt : min (α 0) (α L) < max (α 0) (α L) := by
    have hαL : α L = α 0 + I := by simpa using hα_shift 0
    rw [hαL]; rcases lt_or_gt_of_ne hI_ne with h | h
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; linarith
  obtain ⟨x, hx_mem, hcx, hcxI⟩ := exists_mem_Icc_cos_ne_zero_and_add (I := I) hmin_lt
  obtain ⟨t, _, hαt⟩ := intermediate_value_uIcc hα_cont.continuousOn hx_mem
  have hc1 : Real.cos (α t) ≠ 0 := by rwa [hαt]
  have hc2 : Real.cos (α (t + L)) ≠ 0 := by rw [hα_shift t, hαt]; exact hcxI
  have heq := hmonge t hc1 hc2
  rw [mongeEvolute_def, mongeEvolute_def, hper t, ← curvatureRadius_shift ξ L t,
    ← principalNormal_shift ξ L t, ← curveBinormal_shift ξ L t, hshift] at heq
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ t)
  have hB_ne : curveBinormal ξ t ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_curveBinormal hreg hacc]; exact one_ne_zero)
  have htan : Real.tan (α (t + L)) = Real.tan (α t) :=
    mul_left_cancel₀ (curvatureRadius_ne_zero (hκ t).ne')
      (smul_left_injective ℝ hB_ne (sub_right_inj.mp heq))
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at htan
  have hsin0 : Real.sin I = 0 := by
    have hsubI : α (t + L) - α t = I := by rw [hα_shift t]; ring
    rw [← hsubI, Real.sin_sub]
    linarith [(div_eq_div_iff hc2 hc1).mp htan]
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin0
  exact hnot ⟨m, hm.symm⟩

/-- Unconditional form of `mongeEvolute_periodic_iff`: `mongeEvolute ξ α` is globally $L$-periodic
iff $\int_0^L \tau_\xi(s)\,ds \in \pi \mathbb{Z}$. -/
theorem mongeEvolute_periodic_forall_iff {ξ : ℝ → ℝ³} {L α₀ : ℝ}
    (hper : Function.Periodic ξ L) (hξ : ContDiff ℝ 3 ξ) (hκ : ∀ t, 0 < frenetCurvature ξ t) :
    let α : ℝ → ℝ := fun t ↦ α₀ + ∫ s in (0 : ℝ)..t, frenetTorsion ξ s
    (∀ t, mongeEvolute ξ α (t + L) = mongeEvolute ξ α t) ↔
      ∃ m : ℤ, ∫ s in (0 : ℝ)..L, frenetTorsion ξ s = m * Real.pi :=
  ⟨fun h ↦ (mongeEvolute_periodic_iff (α₀ := α₀) hper hξ hκ).mp fun t _ _ ↦ h t,
    fun ⟨_, hm⟩ ↦ mongeEvolute_periodic_of_int_mul_pi hper hξ hκ hm⟩

private noncomputable def negLinearIsometry3 : ℝ³ →ₗᵢ[ℝ] ℝ³ where
  toFun u := -u
  map_add' u v := neg_add u v
  map_smul' c u := (smul_neg c u).symm
  norm_map' u := norm_neg u

private lemma isIndirectIsometry3_negLinearIsometry3 : IsIndirectIsometry3 negLinearIsometry3 := by
  rw [isIndirectIsometry3_iff]
  intro u v
  change -(cross3 u v) = -cross3 (-u) (-v)
  rw [cross3_neg_left, cross3_neg_right, neg_neg]

/-- **Central symmetry reverses the sign of torsion**: if $\xi(t + L/2) = 2c - \xi(t)$
for all $t$, then $\tau_\xi(t + L/2) = -\tau_\xi(t)$ for all $t$. -/
theorem frenetTorsion_centrallySymmetric {ξ : ℝ → ℝ³} {L : ℝ} {c : ℝ³}
    (hsym : ∀ t, ξ (t + L / 2) = (2 : ℝ) • c - ξ t) (t : ℝ) :
    frenetTorsion ξ (t + L / 2) = -frenetTorsion ξ t := by
  have heq : (fun s ↦ ξ (s + L / 2)) = fun s ↦ negLinearIsometry3 (ξ s) + (2 : ℝ) • c :=
    funext fun s ↦ by rw [hsym s]; change (2 : ℝ) • c - ξ s = -ξ s + (2 : ℝ) • c; abel
  rw [← frenetTorsion_shift, heq,
    isIndirectIsometry3_negLinearIsometry3.frenetTorsion_rigidMotion]

/-- The total torsion of any centrally symmetric $C^3$ closed space curve with $\kappa_\xi > 0$
vanishes: $\int_0^L \tau_\xi(s)\,ds = 0$. -/
theorem integral_frenetTorsion_centrallySymmetric {ξ : ℝ → ℝ³} {L : ℝ} {c : ℝ³}
    (hsym : ∀ t, ξ (t + L / 2) = (2 : ℝ) • c - ξ t) (hξ : ContDiff ℝ 3 ξ)
    (hκ : ∀ t, 0 < frenetCurvature ξ t) :
    ∫ s in (0 : ℝ)..L, frenetTorsion ξ s = 0 := by
  have hτ_cont : Continuous (frenetTorsion ξ) := continuous_iff_continuousAt.mpr fun t ↦ by
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ t)
    exact (contDiffAt_frenetTorsion (n := 0) hξ.contDiffAt hreg hacc).continuousAt
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hτ_cont.intervalIntegrable 0 (L / 2)) (hτ_cont.intervalIntegrable (L / 2) L)]
  have hcomp : ∫ s in (L / 2)..L, frenetTorsion ξ s =
      ∫ u in (0 : ℝ)..(L / 2), frenetTorsion ξ (u + L / 2) := by
    have h := (intervalIntegral.integral_comp_add_right (frenetTorsion ξ) (L / 2)
      (a := (0 : ℝ)) (b := L / 2)).symm
    rwa [zero_add, add_halves] at h
  rw [hcomp]
  simp_rw [frenetTorsion_centrallySymmetric hsym]
  rw [intervalIntegral.integral_neg, add_neg_cancel]

/-- **Centrally symmetric closed curves**: every Monge evolute of a centrally symmetric $C^3$
closed space curve ($\kappa_\xi > 0$) is closed ($L$-periodic). -/
theorem mongeEvolute_periodic_of_centrallySymmetric {ξ : ℝ → ℝ³} {L α₀ : ℝ} {c : ℝ³}
    (hsym : ∀ t, ξ (t + L / 2) = (2 : ℝ) • c - ξ t) (hξ : ContDiff ℝ 3 ξ)
    (hκ : ∀ t, 0 < frenetCurvature ξ t) :
    let α : ℝ → ℝ := fun t ↦ α₀ + ∫ s in (0 : ℝ)..t, frenetTorsion ξ s
    ∀ t, mongeEvolute ξ α (t + L) = mongeEvolute ξ α t := by
  have hper : Function.Periodic ξ L := fun t ↦ by
    rw [show t + L = (t + L / 2) + L / 2 by ring, hsym (t + L / 2), hsym t]; abel
  exact (mongeEvolute_periodic_forall_iff (α₀ := α₀) hper hξ hκ).mpr
    ⟨0, by simp [integral_frenetTorsion_centrallySymmetric hsym hξ hκ]⟩

end ClosedMongeEvolutes

/-! ### Section 6: Closed Monge Involutes -/

section ClosedMongeInvolutes

/-- The **signed-speed Monge involute** of a curve $\eta$ with unit tangent frame $T$ and signed
speed $v$ (changing sign at cusps):
$\xi(t) = \eta(t) + \left(\ell - \int_0^t v(s)\,ds\right) T(t)$. -/
noncomputable def signedMongeInvolute (η T : ℝ → ℝ³) (v : ℝ → ℝ) (ℓ t : ℝ) : ℝ³ :=
  η t + (ℓ - ∫ s in (0 : ℝ)..t, v s) • T t

/-- Definitional unfolding of `signedMongeInvolute`. -/
lemma signedMongeInvolute_def (η T : ℝ → ℝ³) (v : ℝ → ℝ) (ℓ t : ℝ) :
    signedMongeInvolute η T v ℓ t = η t + (ℓ - ∫ s in (0 : ℝ)..t, v s) • T t := by rfl

/-- Velocity of `signedMongeInvolute` when $\eta'(t) = v(t) T(t)$ and $v$ is continuous:
$\xi'(t) = \left(\ell - \int_0^t v\right) T'(t)$. -/
theorem hasDerivAt_signedMongeInvolute {η T : ℝ → ℝ³} {v : ℝ → ℝ} {ℓ t : ℝ}
    (hv : Continuous v) (hη : HasDerivAt η (v t • T t) t) (hT : DifferentiableAt ℝ T t) :
    HasDerivAt (signedMongeInvolute η T v ℓ)
      ((ℓ - ∫ s in (0 : ℝ)..t, v s) • deriv T t) t := by
  rw [funext (signedMongeInvolute_def η T v ℓ)]
  have hint : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, v u) (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
      (hv.stronglyMeasurableAtFilter volume (𝓝 t)) hv.continuousAt
  refine (hη.add ((hint.const_sub ℓ).smul hT.hasDerivAt)).congr_deriv ?_
  simp only [neg_smul]; module

/-- **Closed Monge involutes**: for an $L$-periodic curve $\eta$ with $L$-periodic unit tangent
field $T$ and continuous $L$-periodic signed speed $v$, the signed-speed Monge involute is
$L$-periodic if and only if $\int_0^L v(s)\,ds = 0$. -/
theorem signedMongeInvolute_periodic_iff {η T : ℝ → ℝ³} {v : ℝ → ℝ} {L ℓ : ℝ}
    (hη_per : Function.Periodic η L) (hT_per : Function.Periodic T L)
    (hv_per : Function.Periodic v L) (hv_cont : Continuous v) (hT_unit : ∀ t, ‖T t‖ = 1) :
    (∀ t, signedMongeInvolute η T v ℓ (t + L) = signedMongeInvolute η T v ℓ t) ↔
      ∫ s in (0 : ℝ)..L, v s = 0 := by
  have hint_shift : ∀ t : ℝ, ∫ s in (0 : ℝ)..(t + L), v s =
      (∫ s in (0 : ℝ)..t, v s) + ∫ s in (0 : ℝ)..L, v s := fun t ↦ by
    simpa [zero_add] using hv_per.intervalIntegral_add_eq_add 0 t
      (fun a b ↦ hv_cont.intervalIntegrable a b)
  refine ⟨fun h ↦ ?_, fun h0 t ↦ by
    rw [signedMongeInvolute_def, signedMongeInvolute_def, hη_per t, hT_per t, hint_shift t, h0,
      add_zero]⟩
  have h0 := h 0
  rw [signedMongeInvolute_def, signedMongeInvolute_def, hη_per 0, hT_per 0, hint_shift 0] at h0
  have hT0 : T 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hT_unit 0]; exact one_ne_zero)
  linarith [smul_left_injective ℝ hT0 (add_left_cancel h0)]

/-- For a regular unit-speed $L$-periodic curve ($L > 0$), no Monge involute is closed. -/
theorem not_mongeInvolute_periodic_of_unitSpeed {η : ℝ → ℝ³} {L ℓ : ℝ} (hL : 0 < L)
    (hη_per : Function.Periodic η L) (hunit : ∀ t, ‖deriv η t‖ = 1) :
    ¬ ∀ t, mongeInvolute η ℓ (t + L) = mongeInvolute η ℓ t := by
  intro h
  have h0 := h 0
  have hT_per : curveTangent η (0 + L) = curveTangent η 0 := by
    rw [← curveTangent_shift, show (fun s ↦ η (s + L)) = η from funext hη_per]
  rw [mongeInvolute_def, mongeInvolute_def, hη_per 0, hT_per] at h0
  have hreg : deriv η 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit 0]; exact one_ne_zero)
  have hT0 : curveTangent η 0 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_curveTangent hreg]; exact one_ne_zero)
  linarith [smul_left_injective ℝ hT0 (add_left_cancel h0)]

/-- **Concrete cusp-curve witness (the astroid)**: $\eta(t) = (\cos^3 t, \sin^3 t, 0)$ with
unit tangent $T(t) = (-\cos t, \sin t, 0)$ and signed speed $v(t) = 3 \sin t \cos t$ (changing sign
at its four cusps) has zero total signed length over $[0, 2\pi]$, so every Monge involute of the
astroid is $2\pi$-periodic (closed). -/
theorem astroid_closed_signedMongeInvolute :
    let η : ℝ → ℝ³ := fun t ↦ toLp 2 ![Real.cos t ^ 3, Real.sin t ^ 3, 0]
    let T : ℝ → ℝ³ := fun t ↦ toLp 2 ![-Real.cos t, Real.sin t, 0]
    let v : ℝ → ℝ := fun t ↦ 3 * Real.sin t * Real.cos t
    Function.Periodic η (2 * Real.pi) ∧ Function.Periodic T (2 * Real.pi) ∧
    Function.Periodic v (2 * Real.pi) ∧ (∀ t, ‖T t‖ = 1) ∧
    (∀ t, HasDerivAt η (v t • T t) t) ∧
    (0 < v (Real.pi / 4) ∧ v (3 * Real.pi / 4) < 0) ∧
    (∫ s in (0 : ℝ)..(2 * Real.pi), v s = 0) ∧
    (∀ ℓ t, signedMongeInvolute η T v ℓ (t + 2 * Real.pi) = signedMongeInvolute η T v ℓ t) := by
  intro η T v
  have hη_per : Function.Periodic η (2 * Real.pi) := fun t ↦ by
    dsimp only [η]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hT_per : Function.Periodic T (2 * Real.pi) := fun t ↦ by
    dsimp only [T]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hv_per : Function.Periodic v (2 * Real.pi) := fun t ↦ by
    dsimp only [v]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hv_cont : Continuous v := by fun_prop
  have hT_unit : ∀ t, ‖T t‖ = 1 := fun t ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [one_pow, norm_sq_toLp_vec3]; linear_combination Real.sin_sq_add_cos_sq t
  have hη_has : ∀ t, HasDerivAt η (v t • T t) t := fun t ↦ by
    refine (hasDerivAt_vec3 ((Real.hasDerivAt_cos t).pow 3) ((Real.hasDerivAt_sin t).pow 3)
      (hasDerivAt_const t (0 : ℝ))).congr_deriv ?_
    ext i; fin_cases i <;> simp [v, T] <;> ring
  have hsign : 0 < v (Real.pi / 4) ∧ v (3 * Real.pi / 4) < 0 := by
    have h1 : v (Real.pi / 4) = 3 / 2 := by
      dsimp only [v]; rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; ring_nf; norm_num
    have h2 : v (3 * Real.pi / 4) = -(3 / 2) := by
      dsimp only [v]
      rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.cos_pi_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
      ring_nf; norm_num
    rw [h1, h2]; constructor <;> norm_num
  have hint0 : ∫ s in (0 : ℝ)..(2 * Real.pi), v s = 0 := by
    have hF : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun u ↦ (3 / 2 : ℝ) * Real.sin u ^ 2) (v s) s := fun s _ ↦
      (((Real.hasDerivAt_sin s).pow 2).const_mul (3 / 2 : ℝ)).congr_deriv (by dsimp [v]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hv_cont.intervalIntegrable _ _)]
    simp [Real.sin_two_pi]
  exact ⟨hη_per, hT_per, hv_per, hT_unit, hη_has, hsign, hint0,
    fun ℓ ↦ (signedMongeInvolute_periodic_iff hη_per hT_per hv_per hv_cont hT_unit).mpr hint0⟩

end ClosedMongeInvolutes

end Papers.arxiv_2212_09716
