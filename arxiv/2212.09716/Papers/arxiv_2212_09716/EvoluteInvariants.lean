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

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Evolute Invariants and Curves Congruent to Their Evolutes

Section 3 results on the Frenet invariants of space evolutes and curves congruent to their
evolutes from D. Fuchs, I. Izmestiev, M. Raffaelli, G. Szewieczek, and S. Tabachnikov,
*Differential geometry of space curves: forgotten chapters* (`arXiv:2212.09716v1`,
`evolutes8.tex`, lines 281–354):

1. **Derivatives, Frenet frame, curvature, and torsion of the evolute**: second and third
   derivatives of `spaceEvolute`, its Frenet frame $(\pm B, \pm N, \pm T)$, and
   `frenetCurvature_spaceEvolute` ($k_e = |\tau| / |\sigma|$), `frenetTorsion_spaceEvolute`
   ($\tau_e = k / \sigma$).
2. **Total curvature and total torsion of the evolute**: `totalCurvature_spaceEvolute` and
   `totalTorsion_spaceEvolute` equating the total curvature of $e_\gamma$ to $\int_a^b |\tau|$ and
   its total torsion to $\int_a^b \mathrm{sgn}(\sigma) k$.
3. **Curves congruent to their evolutes**: characterizations of direct congruence
   (`AreDirectCongruentOn`) and ambient Euclidean congruence (`AreCongruentOn`) between $\gamma$
   and `spaceEvolute γ`, the explicit generalized-cylinder curve `congruentEvoluteCurve`, and a
   Bonnet-realized indirect-congruence family with $r^2 = 1 - 2 t^2$.

Results on the second evolute (`secondSpaceEvolute`, its Frenet invariants, congruence
characterization, and constant-curvature theorem) live in
`Papers.arxiv_2212_09716.SecondEvolute`.

## Main declarations

- `norm_deriv_spaceEvolute`, `hasDerivAt_deriv_spaceEvolute`, `deriv2_spaceEvolute`,
  `hasDerivAt_deriv2_spaceEvolute`, `deriv3_spaceEvolute`, `curveNormalAccel_spaceEvolute`,
  `curveTangent_spaceEvolute`, `principalNormal_spaceEvolute`, `curveBinormal_spaceEvolute`,
  `frenetCurvature_spaceEvolute`, `frenetTorsion_spaceEvolute`: derivatives and Frenet apparatus
  of the space evolute.
- `totalCurvature_spaceEvolute`, `totalTorsion_spaceEvolute`,
  `totalTorsion_spaceEvolute_of_pos`, `totalTorsion_spaceEvolute_of_neg`: total curvature and
  total torsion identities on $[a, b]$.
- `areDirectCongruentOn_spaceEvolute_Ioo_iff`,
  `areDirectCongruentOn_spaceEvolute_Ioo_classification`, `areCongruentOn_spaceEvolute_Ioo_iff`,
  `exists_curve_congruent_spaceEvolute_not_helix_not_inv_sqrt`: classifications of curves
  directly and generally congruent to their evolutes, plus the indirect-congruence witness.
- `congruentEvoluteCurve`, `contDiffOn_congruentEvoluteCurve`,
  `norm_deriv_congruentEvoluteCurve`, `frenetCurvature_congruentEvoluteCurve`,
  `frenetTorsion_congruentEvoluteCurve`, `areDirectCongruentOn_congruentEvoluteCurve_Ioi`:
  explicit constant-slope curve on the cylinder over a circle involute.

## Source correspondence

- `evolutes8.tex` (`arXiv:2212.09716v1`), Section 3, Proposition
  `\label{prp:CurvTorsEvol}` (lines 281–297): `norm_deriv_spaceEvolute`,
  `hasDerivAt_deriv_spaceEvolute`, `deriv2_spaceEvolute`, `hasDerivAt_deriv2_spaceEvolute`,
  `deriv3_spaceEvolute`, `curveNormalAccel_spaceEvolute`, `curveTangent_spaceEvolute`,
  `principalNormal_spaceEvolute`, `curveBinormal_spaceEvolute`, `frenetCurvature_spaceEvolute`,
  `frenetTorsion_spaceEvolute`.
- `evolutes8.tex`, Section 3, Corollary `\label{cor:TotalCurvTors}`
  (lines 298–310): `totalCurvature_spaceEvolute`, `totalTorsion_spaceEvolute`,
  `totalTorsion_spaceEvolute_of_pos`, `totalTorsion_spaceEvolute_of_neg`.
- `evolutes8.tex`, Section 3, Proposition on curves congruent to
  their evolutes (lines 311–337): `areDirectCongruentOn_spaceEvolute_Ioo_iff`,
  `areDirectCongruentOn_spaceEvolute_Ioo_classification`, `areCongruentOn_spaceEvolute_Ioo_iff`,
  `exists_curve_congruent_spaceEvolute_not_helix_not_inv_sqrt`.
- `evolutes8.tex`, Section 3, explicit cylinder curve and Figure
  `\label{spirals}` (lines 339–353): `congruentEvoluteCurve`, `contDiffOn_congruentEvoluteCurve`,
  `norm_deriv_congruentEvoluteCurve`, `frenetCurvature_congruentEvoluteCurve`,
  `frenetTorsion_congruentEvoluteCurve`, `areDirectCongruentOn_congruentEvoluteCurve_Ioi`.

## Formalization Notes

In `evolutes8.tex` (`arXiv:2212.09716v1`, Section 3, lines
314–337), the classification of curves congruent to their evolutes lists only circular helices
with $k = \pm \tau$ and curves with $k = \pm \tau = c |t - t_0|^{-1/2}$ ($c > 0$). Allowing
orientation-reversing Euclidean congruences (`AreCongruentOn`) introduces the indirect-congruence
branch $\sigma = -1$, $k = \tau$ (or $\sigma = 1$, $k = -\tau$), giving $(r^2/2)'' = -2$ and
$r^2(t) = c^2 - 2(t - t_0)^2$. This third family is classified in
`areCongruentOn_spaceEvolute_Ioo_iff` and witnessed by
`exists_curve_congruent_spaceEvolute_not_helix_not_inv_sqrt`.
-/

public section

namespace Papers.arxiv_2212_09716

open Filter InnerProductGeometry MeasureTheory Set Topology WithLp
open scoped ContDiff EuclideanSpace RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Derivatives, Frenet Frame, Curvature, and Torsion of the Evolute -/

section EvoluteFrenetInvariants

/-- Speed of the space evolute: $\|e'_\gamma(t)\| = |\sigma_\gamma(t)|$ for a $C^4$ curve with
$\|\gamma'(t)\| = 1$, $\kappa_\gamma(t) > 0$, and $\tau_\gamma(t) \neq 0$. -/
theorem norm_deriv_spaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ‖deriv γ t‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    ‖deriv (spaceEvolute γ) t‖ = |evoluteSpeedFactor γ t| := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [deriv_spaceEvolute hγ hunit hκ hτ, norm_smul, norm_curveBinormal hreg hacc, mul_one,
    Real.norm_eq_abs]

/-- **Second derivative of `spaceEvolute`** (`HasDerivAt` form):
$e''_\gamma(t) = \sigma'_\gamma(t) B_\gamma(t) - (\sigma_\gamma(t) \tau_\gamma(t)) N_\gamma(t)$. -/
theorem hasDerivAt_deriv_spaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 5 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    HasDerivAt (deriv (spaceEvolute γ))
      (deriv (evoluteSpeedFactor γ) t • curveBinormal γ t -
        (evoluteSpeedFactor γ t * frenetTorsion γ t) • principalNormal γ t) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hκ_cont : ContinuousAt (frenetCurvature γ) t :=
    (contDiffAt_frenetCurvature (n := 0) (hγ.of_le (by norm_num)) hreg hacc).continuousAt
  have hτ_cont : ContinuousAt (frenetTorsion γ) t :=
    (contDiffAt_frenetTorsion (n := 0) (hγ.of_le (by norm_num)) hreg hacc).continuousAt
  have hev : deriv (spaceEvolute γ) =ᶠ[𝓝 t]
      fun s ↦ evoluteSpeedFactor γ s • curveBinormal γ s := by
    filter_upwards [hγ.eventually (by simp), hunit, hκ_cont.eventually (lt_mem_nhds hκ),
      hτ_cont.eventually (isOpen_ne.mem_nhds hτ)] with s hs5 hs_u hs_κ hs_τ
    exact deriv_spaceEvolute (hs5.of_le (by norm_num)) hs_u hs_κ hs_τ
  have hσ_has : HasDerivAt (evoluteSpeedFactor γ) (deriv (evoluteSpeedFactor γ) t) t :=
    ((contDiffAt_evoluteSpeedFactor (n := 1) hγ hκ hτ).differentiableAt one_ne_zero).hasDerivAt
  have hB_has := hasDerivAt_curveBinormal_of_unitSpeed (hγ.of_le (by norm_num))
    hunit.self_of_nhds hκ
  refine ((hσ_has.smul hB_has).congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [smul_neg, neg_smul, smul_smul]; abel

/-- **Second derivative of `spaceEvolute`**:
$e''_\gamma(t) = \sigma'_\gamma(t) B_\gamma(t) - (\sigma_\gamma(t) \tau_\gamma(t)) N_\gamma(t)$. -/
theorem deriv2_spaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 5 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    deriv (deriv (spaceEvolute γ)) t =
      deriv (evoluteSpeedFactor γ) t • curveBinormal γ t -
        (evoluteSpeedFactor γ t * frenetTorsion γ t) • principalNormal γ t :=
  (hasDerivAt_deriv_spaceEvolute hγ hunit hκ hτ).deriv

/-- **Third derivative of `spaceEvolute`** (`HasDerivAt` form):
$e'''_\gamma = (\sigma \kappa \tau) T_\gamma - (2 \sigma' \tau + \sigma \tau') N_\gamma +
(\sigma'' - \sigma \tau^2) B_\gamma$. -/
theorem hasDerivAt_deriv2_spaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 6 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    HasDerivAt (deriv (deriv (spaceEvolute γ)))
      ((evoluteSpeedFactor γ t * frenetCurvature γ t * frenetTorsion γ t) • curveTangent γ t -
        (2 * deriv (evoluteSpeedFactor γ) t * frenetTorsion γ t +
          evoluteSpeedFactor γ t * deriv (frenetTorsion γ) t) • principalNormal γ t +
        (deriv (deriv (evoluteSpeedFactor γ)) t -
          evoluteSpeedFactor γ t * frenetTorsion γ t ^ 2) • curveBinormal γ t) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hγ3 : ContDiffAt ℝ 3 γ t := hγ.of_le (by norm_num)
  have hκ_cont : ContinuousAt (frenetCurvature γ) t :=
    (contDiffAt_frenetCurvature (n := 0) (hγ.of_le (by norm_num)) hreg hacc).continuousAt
  have hτ_c1 : ContDiffAt ℝ 1 (frenetTorsion γ) t :=
    contDiffAt_frenetTorsion (n := 1) (hγ.of_le (by norm_num)) hreg hacc
  have hσ_c2 : ContDiffAt ℝ 2 (evoluteSpeedFactor γ) t :=
    contDiffAt_evoluteSpeedFactor (n := 2) hγ hκ hτ
  have hev : deriv (deriv (spaceEvolute γ)) =ᶠ[𝓝 t] fun s ↦
      deriv (evoluteSpeedFactor γ) s • curveBinormal γ s -
        (evoluteSpeedFactor γ s * frenetTorsion γ s) • principalNormal γ s := by
    filter_upwards [hγ.eventually (by simp), hunit.eventually_nhds,
      hκ_cont.eventually (lt_mem_nhds hκ),
      hτ_c1.continuousAt.eventually (isOpen_ne.mem_nhds hτ)] with s hs6 hs_u hs_κ hs_τ
    exact deriv2_spaceEvolute (hs6.of_le (by norm_num)) hs_u hs_κ hs_τ
  have hσ_has := (hσ_c2.differentiableAt (by norm_num)).hasDerivAt
  have hdσ_has := ((hσ_c2.derivWithin (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasDerivAt
  have hτ_has := (hτ_c1.differentiableAt one_ne_zero).hasDerivAt
  have hN_has := hasDerivAt_principalNormal_of_unitSpeed hγ3 hunit.self_of_nhds hκ
  have hB_has := hasDerivAt_curveBinormal_of_unitSpeed hγ3 hunit.self_of_nhds hκ
  refine (((hdσ_has.smul hB_has).sub ((hσ_has.mul hτ_has).smul hN_has)).congr_of_eventuallyEq
    hev).congr_deriv ?_
  simp only [Pi.mul_apply, smul_add, smul_neg, neg_smul, smul_smul]
  module

/-- **Third derivative of `spaceEvolute`**:
$e'''_\gamma = (\sigma \kappa \tau) T_\gamma - (2 \sigma' \tau + \sigma \tau') N_\gamma +
(\sigma'' - \sigma \tau^2) B_\gamma$. -/
theorem deriv3_spaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 6 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    deriv (deriv (deriv (spaceEvolute γ))) t =
      (evoluteSpeedFactor γ t * frenetCurvature γ t * frenetTorsion γ t) • curveTangent γ t -
        (2 * deriv (evoluteSpeedFactor γ) t * frenetTorsion γ t +
          evoluteSpeedFactor γ t * deriv (frenetTorsion γ) t) • principalNormal γ t +
        (deriv (deriv (evoluteSpeedFactor γ)) t -
          evoluteSpeedFactor γ t * frenetTorsion γ t ^ 2) • curveBinormal γ t :=
  (hasDerivAt_deriv2_spaceEvolute hγ hunit hκ hτ).deriv

/-- Normal acceleration of `spaceEvolute γ`:
$(e''_\gamma)^\perp(t) = -(\sigma_\gamma(t) \tau_\gamma(t)) N_\gamma(t)$ when
$\sigma_\gamma(t) \neq 0$. -/
theorem curveNormalAccel_spaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 5 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (hσ : evoluteSpeedFactor γ t ≠ 0) :
    curveNormalAccel (spaceEvolute γ) t =
      -(evoluteSpeedFactor γ t * frenetTorsion γ t) • principalNormal γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hγ4 : ContDiffAt ℝ 4 γ t := hγ.of_le (by norm_num)
  rw [curveNormalAccel_def, norm_deriv_spaceEvolute hγ4 hunit.self_of_nhds hκ hτ,
    deriv2_spaceEvolute hγ hunit hκ hτ, deriv_spaceEvolute hγ4 hunit.self_of_nhds hκ hτ, sq_abs]
  simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right, hf.inner_b_b,
    hf.inner_n_b, mul_one, mul_zero, sub_zero, smul_smul]
  have hcancel : (evoluteSpeedFactor γ t ^ 2)⁻¹ *
      (evoluteSpeedFactor γ t * deriv (evoluteSpeedFactor γ) t * evoluteSpeedFactor γ t) =
      deriv (evoluteSpeedFactor γ) t := by
    field_simp [hσ]
  rw [hcancel, sub_sub_cancel_left, neg_smul]

/-- **Unit tangent of `spaceEvolute γ`**:
$T_{e_\gamma}(t) = (\sigma_\gamma(t) / |\sigma_\gamma(t)|) B_\gamma(t)$. -/
theorem curveTangent_spaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t) (hunit : ‖deriv γ t‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    curveTangent (spaceEvolute γ) t =
      (evoluteSpeedFactor γ t / |evoluteSpeedFactor γ t|) • curveBinormal γ t := by
  rw [curveTangent_def, norm_deriv_spaceEvolute hγ hunit hκ hτ,
    deriv_spaceEvolute hγ hunit hκ hτ, smul_smul, inv_mul_eq_div]

/-- **Principal normal of `spaceEvolute γ`**:
$N_{e_\gamma}(t) = -((\sigma_\gamma(t) \tau_\gamma(t)) / |\sigma_\gamma(t) \tau_\gamma(t)|)
N_\gamma(t)$. -/
theorem principalNormal_spaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 5 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (hσ : evoluteSpeedFactor γ t ≠ 0) :
    principalNormal (spaceEvolute γ) t =
      -((evoluteSpeedFactor γ t * frenetTorsion γ t) /
          |evoluteSpeedFactor γ t * frenetTorsion γ t|) • principalNormal γ t := by
  obtain ⟨_, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [principalNormal_def, curveNormalAccel_spaceEvolute hγ hunit hκ hτ hσ, norm_smul,
    norm_principalNormal hacc, mul_one, Real.norm_eq_abs, abs_neg, smul_smul,
    mul_neg, inv_mul_eq_div]

/-- **Binormal of `spaceEvolute γ`**:
$B_{e_\gamma}(t) = (\tau_\gamma(t) / |\tau_\gamma(t)|) T_\gamma(t)$. -/
theorem curveBinormal_spaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 5 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (hσ : evoluteSpeedFactor γ t ≠ 0) :
    curveBinormal (spaceEvolute γ) t =
      (frenetTorsion γ t / |frenetTorsion γ t|) • curveTangent γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  rw [curveBinormal_eq_cross3, curveTangent_spaceEvolute (hγ.of_le (by norm_num))
    hunit.self_of_nhds hκ hτ, principalNormal_spaceEvolute hγ hunit hκ hτ hσ,
    cross3_smul_left, cross3_smul_right, hf.cross3_b_n, smul_neg, abs_mul]
  have hvec : -(-(evoluteSpeedFactor γ t * frenetTorsion γ t /
        (|evoluteSpeedFactor γ t| * |frenetTorsion γ t|)) • curveTangent γ t) =
      ((evoluteSpeedFactor γ t * frenetTorsion γ t) /
        (|evoluteSpeedFactor γ t| * |frenetTorsion γ t|)) • curveTangent γ t := by
    rw [neg_smul, neg_neg]
  rw [hvec, smul_smul]
  congr 1
  have hσa : |evoluteSpeedFactor γ t| ≠ 0 := abs_ne_zero.mpr hσ
  have hτa : |frenetTorsion γ t| ≠ 0 := abs_ne_zero.mpr hτ
  have hsq : |evoluteSpeedFactor γ t| ^ 2 = evoluteSpeedFactor γ t ^ 2 := sq_abs _
  field_simp [hσa, hτa]
  rw [hsq]

/-- **Curvature of the space evolute**:
$\kappa_{e_\gamma}(t) = |\tau_\gamma(t)| / |\sigma_\gamma(t)|$. -/
theorem frenetCurvature_spaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 5 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (hσ : evoluteSpeedFactor γ t ≠ 0) :
    frenetCurvature (spaceEvolute γ) t =
      |frenetTorsion γ t| / |evoluteSpeedFactor γ t| := by
  obtain ⟨_, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [frenetCurvature_def, norm_deriv_spaceEvolute (hγ.of_le (by norm_num))
    hunit.self_of_nhds hκ hτ, curveNormalAccel_spaceEvolute hγ hunit hκ hτ hσ, norm_smul,
    norm_principalNormal hacc, mul_one, Real.norm_eq_abs, abs_neg, abs_mul]
  have hσa : |evoluteSpeedFactor γ t| ≠ 0 := abs_ne_zero.mpr hσ
  field_simp [hσa]

/-- **Torsion of the space evolute**:
$\tau_{e_\gamma}(t) = \kappa_\gamma(t) / \sigma_\gamma(t)$. -/
theorem frenetTorsion_spaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 6 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (hσ : evoluteSpeedFactor γ t ≠ 0) :
    frenetTorsion (spaceEvolute γ) t = frenetCurvature γ t / evoluteSpeedFactor γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have he_c3 : ContDiffAt ℝ 3 (spaceEvolute γ) t := contDiffAt_spaceEvolute (n := 3) hγ hκ hτ
  have he_reg : deriv (spaceEvolute γ) t ≠ 0 := norm_ne_zero_iff.mp <| by
    rw [norm_deriv_spaceEvolute (hγ.of_le (by norm_num)) hunit.self_of_nhds hκ hτ]
    exact abs_ne_zero.mpr hσ
  have he_acc : curveNormalAccel (spaceEvolute γ) t ≠ 0 := by
    rw [curveNormalAccel_spaceEvolute (hγ.of_le (by norm_num)) hunit hκ hτ hσ, smul_ne_zero_iff]
    exact ⟨neg_ne_zero.mpr (mul_ne_zero hσ hτ),
      norm_ne_zero_iff.mp (by rw [hf.norm_n]; exact one_ne_zero)⟩
  rw [frenetTorsion_eq_tripleProduct3_div_norm_cross3_sq he_c3 he_reg he_acc,
    tripleProduct3_eq_inner_cross3_left]
  have hcr : cross3 (deriv (spaceEvolute γ) t) (deriv (deriv (spaceEvolute γ)) t) =
      (evoluteSpeedFactor γ t ^ 2 * frenetTorsion γ t) • curveTangent γ t := by
    rw [deriv_spaceEvolute (hγ.of_le (by norm_num)) hunit.self_of_nhds hκ hτ,
      deriv2_spaceEvolute (hγ.of_le (by norm_num)) hunit hκ hτ, cross3_sub_right,
      cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, smul_zero, zero_sub,
      cross3_smul_left, cross3_smul_right, hf.cross3_b_n, smul_neg, smul_neg, neg_neg, smul_smul]
    congr 1; ring
  rw [hcr, deriv3_spaceEvolute hγ hunit hκ hτ, norm_smul, hf.norm_t, mul_one, Real.norm_eq_abs,
    sq_abs]
  simp only [inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hf.inner_t_t, hf.inner_t_n, hf.inner_t_b, mul_one, mul_zero, sub_zero, add_zero]
  field_simp [hσ, hτ]

end EvoluteFrenetInvariants

/-! ### Section 2: Total Curvature and Total Torsion of the Evolute -/

section EvoluteTotalInvariants

/-- **Total curvature of the evolute**: on $[a, b]$ ($a \le b$), if $\gamma$ is $C^5$ with unit
speed near each $t \in [a, b]$ and $\kappa > 0$, $\tau \neq 0$, $\sigma \neq 0$ on $[a, b]$, then
$\int_a^b \kappa_{e_\gamma}(t) \|e'_\gamma(t)\|\,dt = \int_a^b |\tau_\gamma(t)|\,dt$. -/
theorem totalCurvature_spaceEvolute {γ : ℝ → ℝ³} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Icc a b, ContDiffAt ℝ 5 γ t)
    (hunit : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : ∀ t ∈ Icc a b, 0 < frenetCurvature γ t)
    (hτ : ∀ t ∈ Icc a b, frenetTorsion γ t ≠ 0)
    (hσ : ∀ t ∈ Icc a b, evoluteSpeedFactor γ t ≠ 0) :
    ∫ t in a..b, frenetCurvature (spaceEvolute γ) t * ‖deriv (spaceEvolute γ) t‖ =
      ∫ t in a..b, |frenetTorsion γ t| := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  rw [frenetCurvature_spaceEvolute (hγ t ht) (hunit t ht) (hκ t ht) (hτ t ht) (hσ t ht),
    norm_deriv_spaceEvolute ((hγ t ht).of_le (by norm_num)) (hunit t ht).self_of_nhds (hκ t ht)
      (hτ t ht),
    div_mul_cancel₀ _ (abs_ne_zero.mpr (hσ t ht))]

/-- **Total torsion of the evolute**: on $[a, b]$ ($a \le b$), if $\gamma$ is $C^6$ with unit
speed near each $t \in [a, b]$ and $\kappa > 0$, $\tau \neq 0$, $\sigma \neq 0$ on $[a, b]$, then
$\int_a^b \tau_{e_\gamma}(t) \|e'_\gamma(t)\|\,dt =
\int_a^b \mathrm{sgn}(\sigma_\gamma(t)) \kappa_\gamma(t)\,dt$. -/
theorem totalTorsion_spaceEvolute {γ : ℝ → ℝ³} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Icc a b, ContDiffAt ℝ 6 γ t)
    (hunit : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : ∀ t ∈ Icc a b, 0 < frenetCurvature γ t)
    (hτ : ∀ t ∈ Icc a b, frenetTorsion γ t ≠ 0)
    (hσ : ∀ t ∈ Icc a b, evoluteSpeedFactor γ t ≠ 0) :
    ∫ t in a..b, frenetTorsion (spaceEvolute γ) t * ‖deriv (spaceEvolute γ) t‖ =
      ∫ t in a..b, (if 0 < evoluteSpeedFactor γ t then 1 else -1) * frenetCurvature γ t := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  have hσt := hσ t ht
  rw [frenetTorsion_spaceEvolute (hγ t ht) (hunit t ht) (hκ t ht) (hτ t ht) hσt,
    norm_deriv_spaceEvolute ((hγ t ht).of_le (by norm_num)) (hunit t ht).self_of_nhds (hκ t ht)
      (hτ t ht)]
  split_ifs with hpos
  · rw [abs_of_pos hpos, one_mul, div_mul_cancel₀ _ hσt]
  · have hneg : evoluteSpeedFactor γ t < 0 := lt_of_le_of_ne (not_lt.mp hpos) hσt
    rw [abs_of_neg hneg, mul_neg, div_mul_cancel₀ _ hσt, neg_one_mul]

/-- When $\sigma_\gamma > 0$ on $[a, b]$, the total torsion of `spaceEvolute γ` equals the total
curvature $\int_a^b \kappa_\gamma(t)\,dt$ of $\gamma$. -/
theorem totalTorsion_spaceEvolute_of_pos {γ : ℝ → ℝ³} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Icc a b, ContDiffAt ℝ 6 γ t)
    (hunit : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : ∀ t ∈ Icc a b, 0 < frenetCurvature γ t)
    (hτ : ∀ t ∈ Icc a b, frenetTorsion γ t ≠ 0)
    (hσ : ∀ t ∈ Icc a b, 0 < evoluteSpeedFactor γ t) :
    ∫ t in a..b, frenetTorsion (spaceEvolute γ) t * ‖deriv (spaceEvolute γ) t‖ =
      ∫ t in a..b, frenetCurvature γ t := by
  rw [totalTorsion_spaceEvolute hab hγ hunit hκ hτ (fun t ht ↦ (hσ t ht).ne')]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  simp [hσ t ht]

/-- When $\sigma_\gamma < 0$ on $[a, b]$, the total torsion of `spaceEvolute γ` equals minus the
total curvature $-\int_a^b \kappa_\gamma(t)\,dt$ of $\gamma$. -/
theorem totalTorsion_spaceEvolute_of_neg {γ : ℝ → ℝ³} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Icc a b, ContDiffAt ℝ 6 γ t)
    (hunit : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : ∀ t ∈ Icc a b, 0 < frenetCurvature γ t)
    (hτ : ∀ t ∈ Icc a b, frenetTorsion γ t ≠ 0)
    (hσ : ∀ t ∈ Icc a b, evoluteSpeedFactor γ t < 0) :
    ∫ t in a..b, frenetTorsion (spaceEvolute γ) t * ‖deriv (spaceEvolute γ) t‖ =
      -(∫ t in a..b, frenetCurvature γ t) := by
  rw [totalTorsion_spaceEvolute hab hγ hunit hκ hτ (fun t ht ↦ (hσ t ht).ne),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  simp [not_lt.mpr (hσ t ht).le]

end EvoluteTotalInvariants

/-! ### Section 3: Curves Congruent to Their Evolutes -/

section CongruentToEvolute

private lemma apply_eq_of_hasDerivAt_zero_Ioo {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ} {f : ℝ → G} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]; ext; simp [(hf s hs).deriv]

private lemma eq_or_eq_neg_of_abs_eq_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Ioo a b)) (hg_pos : ∀ t ∈ Ioo a b, 0 < g t)
    (habs : ∀ t ∈ Ioo a b, |f t| = g t) :
    (∀ t ∈ Ioo a b, f t = g t) ∨ (∀ t ∈ Ioo a b, f t = -g t) := by
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hno_opp : ∀ t ∈ Ioo a b, ¬ (0 < f t ∧ f t₀ < 0 ∨ f t < 0 ∧ 0 < f t₀) := by
    intro t ht hsign
    have huIcc_sub : uIcc t t₀ ⊆ Ioo a b := fun u hu ↦ by
      rcases mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, ht₀.2]⟩
    have h0_mem : (0 : ℝ) ∈ uIcc (f t) (f t₀) := mem_uIcc.mpr <| by
      rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2.le, h1.le⟩
      · exact Or.inl ⟨h1.le, h2.le⟩
    obtain ⟨c, hc, hfc⟩ := intermediate_value_uIcc (hf.mono huIcc_sub) h0_mem
    have := habs c (huIcc_sub hc)
    rw [hfc, abs_zero] at this
    linarith [hg_pos c (huIcc_sub hc)]
  rcases abs_eq (hg_pos t₀ ht₀).le |>.mp (habs t₀ ht₀) with hpos₀ | hneg₀
  · refine Or.inl fun t ht ↦
      (abs_eq (hg_pos t ht).le |>.mp (habs t ht)).resolve_right fun hnt ↦
        hno_opp t ht (Or.inr ⟨by linarith [hg_pos t ht], by linarith [hg_pos t₀ ht₀]⟩)
  · refine Or.inr fun t ht ↦
      (abs_eq (hg_pos t ht).le |>.mp (habs t ht)).resolve_left fun hpt ↦
        hno_opp t ht (Or.inl ⟨by linarith [hg_pos t ht], by linarith [hg_pos t₀ ht₀]⟩)

private lemma deriv_eq_of_eqOn_rigidMotion_Ioo {γ₁ γ₂ : ℝ → ℝ³} {a b : ℝ}
    {Q : ℝ³ →ₗᵢ[ℝ] ℝ³} {v : ℝ³} (hv : ∀ t ∈ Ioo a b, γ₂ t = Q (γ₁ t) + v)
    {t : ℝ} (ht : t ∈ Ioo a b) (hdiff : DifferentiableAt ℝ γ₁ t) :
    deriv γ₂ t = Q (deriv γ₁ t) := by
  have hev : γ₂ =ᶠ[𝓝 t] fun s ↦ Q (γ₁ s) + v := eventually_of_mem (isOpen_Ioo.mem_nhds ht) hv
  exact (((Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).add_const
    v).congr_of_eventuallyEq hev).deriv

private lemma deriv2_eq_two_mul_iff_quadratic_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) (C : ℝ) :
    (∀ t ∈ Ioo a b, deriv (deriv f) t = 2 * C) ↔
      ∃ A B : ℝ, ∀ t ∈ Ioo a b, f t = C * t ^ 2 + A * t + B := by
  refine ⟨fun hd2 ↦ ?_, fun ⟨A, B, hAB⟩ t ht ↦ ?_⟩
  · let t₀ : ℝ := (a + b) / 2
    have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    let A : ℝ := deriv f t₀ - 2 * C * t₀
    let B : ℝ := f t₀ - C * t₀ ^ 2 - A * t₀
    refine ⟨A, B, fun t ht ↦ ?_⟩
    have hg1_deriv : ∀ s ∈ Ioo a b, HasDerivAt (fun u ↦ deriv f u - (2 * C * u + A)) 0 s :=
      fun s hs ↦ by
        have hfc2 := hf.contDiffAt (isOpen_Ioo.mem_nhds hs)
        have hdf := ((hfc2.derivWithin (m := 1) (by norm_num)).differentiableAt
          one_ne_zero).hasDerivAt
        have hlin : HasDerivAt (fun u ↦ 2 * C * u + A) (2 * C) s :=
          (((hasDerivAt_id s).const_mul (2 * C)).add_const A).congr_deriv (by ring)
        exact (hdf.sub hlin).congr_deriv (by rw [hd2 s hs, sub_self])
    have hg1_eq : ∀ s ∈ Ioo a b, deriv f s = 2 * C * s + A := fun s hs ↦ by
      have h0 := apply_eq_of_hasDerivAt_zero_Ioo hg1_deriv hs ht₀
      dsimp only [A] at h0 ⊢; linarith
    have hg0_deriv : ∀ s ∈ Ioo a b, HasDerivAt (fun u ↦ f u - (C * u ^ 2 + A * u + B)) 0 s :=
      fun s hs ↦ by
        have hdf := ((hf.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
          (by norm_num)).hasDerivAt
        have hquad : HasDerivAt (fun u ↦ C * u ^ 2 + A * u + B) (2 * C * s + A) s :=
          ((((hasDerivAt_pow 2 s).const_mul C).add
            ((hasDerivAt_id s).const_mul A)).add_const B).congr_deriv (by ring)
        exact (hdf.sub hquad).congr_deriv (by rw [hg1_eq s hs, sub_self])
    have h0 := apply_eq_of_hasDerivAt_zero_Ioo hg0_deriv ht ht₀
    dsimp only [B] at h0 ⊢; linarith
  · have hev0 : f =ᶠ[𝓝 t] fun s ↦ C * s ^ 2 + A * s + B :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) hAB
    have hev1 : deriv f =ᶠ[𝓝 t] fun s ↦ 2 * C * s + A := by
      filter_upwards [hev0.deriv] with s hs
      have hquad : HasDerivAt (fun u ↦ C * u ^ 2 + A * u + B) (2 * C * s + A) s :=
        ((((hasDerivAt_pow 2 s).const_mul C).add
          ((hasDerivAt_id s).const_mul A)).add_const B).congr_deriv (by ring)
      rw [hs, hquad.deriv]
    have hlin : HasDerivAt (fun s ↦ 2 * C * s + A) (2 * C) t :=
      (((hasDerivAt_id t).const_mul (2 * C)).add_const A).congr_deriv (by ring)
    exact (hlin.congr_of_eventuallyEq hev1).deriv

private lemma evoluteSpeedFactor_of_torsion_eq_mul_curvature {γ : ℝ → ℝ³} {a b ε : ℝ}
    (hγ : ContDiffOn ℝ 6 γ (Ioo a b)) (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hε : ε = 1 ∨ ε = -1)
    (hτ_eq : ∀ t ∈ Ioo a b, frenetTorsion γ t = ε * frenetCurvature γ t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    evoluteSpeedFactor γ t =
      ε * (1 + (1 / 2) * deriv (deriv (fun s ↦ curvatureRadius γ s ^ 2)) t) := by
  have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hev : (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s) =ᶠ[𝓝 t]
      fun s ↦ (ε / 2) * deriv (fun u ↦ curvatureRadius γ u ^ 2) s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    have hr_c4 := contDiffAt_curvatureRadius (n := 4)
      (hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)) hregs haccs
    have hr_has := (hr_c4.differentiableAt (by norm_num)).hasDerivAt
    have hsq_deriv : deriv (fun u ↦ curvatureRadius γ u ^ 2) s =
        2 * curvatureRadius γ s * deriv (curvatureRadius γ) s :=
      ((hr_has.pow 2).congr_deriv (by simp)).deriv
    rw [hsq_deriv, hτ_eq s hs, curvatureRadius_def]
    have hκs : frenetCurvature γ s ≠ 0 := (hκ s hs).ne'
    field_simp [hκs, hε_ne]
    linear_combination -deriv (curvatureRadius γ) s * hε_sq
  rw [evoluteSpeedFactor_def, hev.deriv.self_of_nhds, deriv_const_mul_field, hτ_eq t ht]
  have hkr := curvatureRadius_mul_frenetCurvature (hκ t ht).ne'
  calc
    curvatureRadius γ t * (ε * frenetCurvature γ t) +
        ε / 2 * deriv (deriv (fun u ↦ curvatureRadius γ u ^ 2)) t
      = ε * (curvatureRadius γ t * frenetCurvature γ t) +
          ε / 2 * deriv (deriv (fun u ↦ curvatureRadius γ u ^ 2)) t := by ring
    _ = ε * (1 + 1 / 2 * deriv (deriv (fun s ↦ curvatureRadius γ s ^ 2)) t) := by rw [hkr]; ring

private lemma contDiffOn_curvatureRadius_sq {γ : ℝ → ℝ³} {a b : ℝ}
    (hγ : ContDiffOn ℝ 6 γ (Ioo a b)) (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t) :
    ContDiffOn ℝ 2 (fun s ↦ curvatureRadius γ s ^ 2) (Ioo a b) := fun t ht ↦ by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
  exact ((contDiffAt_curvatureRadius (n := 4)
    (hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)) hreg hacc).of_le
      (by norm_num)).pow 2 |>.contDiffWithinAt

private lemma spaceEvolute_unitSpeed_of_areCongruentOn {γ : ℝ → ℝ³} {a b : ℝ}
    (hγ : ContDiffOn ℝ 6 γ (Ioo a b)) (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t ≠ 0)
    (hcong : AreCongruentOn γ (spaceEvolute γ) (Ioo a b)) :
    (∀ t ∈ Ioo a b, ‖deriv (spaceEvolute γ) t‖ = 1) ∧
      (∀ t ∈ Ioo a b, |evoluteSpeedFactor γ t| = 1) ∧
      ContDiffOn ℝ 3 (spaceEvolute γ) (Ioo a b) := by
  rcases areCongruentOn_iff.mp hcong with ⟨Q, v, hv⟩
  have he_unit : ∀ t ∈ Ioo a b, ‖deriv (spaceEvolute γ) t‖ = 1 := fun t ht ↦ by
    have hdiff := ((hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num))
    rw [deriv_eq_of_eqOn_rigidMotion_Ioo hv ht hdiff, Q.norm_map, hunit t ht]
  have hσ_abs : ∀ t ∈ Ioo a b, |evoluteSpeedFactor γ t| = 1 := fun t ht ↦ by
    rw [← norm_deriv_spaceEvolute
      ((hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by norm_num))
      (hunit t ht) (hκ t ht) (hτ t ht), he_unit t ht]
  have he_cd : ContDiffOn ℝ 3 (spaceEvolute γ) (Ioo a b) := fun t ht ↦
    (contDiffAt_spaceEvolute (n := 3) (hγ.contDiffAt (isOpen_Ioo.mem_nhds ht))
      (hκ t ht) (hτ t ht)).contDiffWithinAt
  exact ⟨he_unit, hσ_abs, he_cd⟩

private lemma torsion_pm_and_quad_of_evolute_invariants {γ : ℝ → ℝ³} {a b δ : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 6 γ (Ioo a b)) (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t ≠ 0)
    (hσ_abs : ∀ t ∈ Ioo a b, |evoluteSpeedFactor γ t| = 1)
    (hδ : δ = 1 ∨ δ = -1)
    (hκ_eq : ∀ t ∈ Ioo a b, frenetCurvature γ t = frenetCurvature (spaceEvolute γ) t)
    (hτ_eq : ∀ t ∈ Ioo a b, frenetTorsion (spaceEvolute γ) t = δ * frenetTorsion γ t) :
    ((∀ t ∈ Ioo a b, frenetTorsion γ t = frenetCurvature γ t) ∨
        (∀ t ∈ Ioo a b, frenetTorsion γ t = -frenetCurvature γ t)) ∧
      ∃ A B : ℝ, ∀ t ∈ Ioo a b,
        curvatureRadius γ t ^ 2 = (δ - 1) * t ^ 2 + A * t + B := by
  have hσ_ne : ∀ t ∈ Ioo a b, evoluteSpeedFactor γ t ≠ 0 :=
    fun t ht ↦ abs_ne_zero.mp (by rw [hσ_abs t ht]; exact one_ne_zero)
  have habs_τ : ∀ t ∈ Ioo a b, |frenetTorsion γ t| = frenetCurvature γ t := fun t ht ↦ by
    have hc := hκ_eq t ht
    rw [frenetCurvature_spaceEvolute
      ((hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by norm_num))
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) hunit) (hκ t ht) (hτ t ht) (hσ_ne t ht),
      hσ_abs t ht, div_one] at hc
    exact hc.symm
  have hτ_cont : ContinuousOn (frenetTorsion γ) (Ioo a b) := fun t ht ↦ by
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
    exact (contDiffAt_frenetTorsion (n := 0)
      ((hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by norm_num))
      hreg hacc).continuousAt.continuousWithinAt
  have hτ_pm := eq_or_eq_neg_of_abs_eq_Ioo hab hτ_cont hκ habs_τ
  refine ⟨hτ_pm, ?_⟩
  have hd2 : ∀ t ∈ Ioo a b,
      deriv (deriv (fun s ↦ curvatureRadius γ s ^ 2)) t = 2 * (δ - 1) := by
    intro t ht
    have hte := hτ_eq t ht
    rw [frenetTorsion_spaceEvolute (hγ.contDiffAt (isOpen_Ioo.mem_nhds ht))
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) hunit)
      (hκ t ht) (hτ t ht) (hσ_ne t ht)] at hte
    have hk_ne := (hκ t ht).ne'
    have hσt := hσ_ne t ht
    rcases hτ_pm with hpos | hneg
    · have hσ_val : evoluteSpeedFactor γ t = δ := by
        rw [hpos t ht] at hte; field_simp [hσt] at hte
        rcases hδ with rfl | rfl <;> nlinarith
      have hform := evoluteSpeedFactor_of_torsion_eq_mul_curvature hγ hκ (Or.inl rfl)
        (fun s hs ↦ by simp [hpos s hs]) ht
      linarith
    · have hσ_val : evoluteSpeedFactor γ t = -δ := by
        rw [hneg t ht] at hte; field_simp [hσt] at hte
        rcases hδ with rfl | rfl <;> nlinarith
      have hform := evoluteSpeedFactor_of_torsion_eq_mul_curvature hγ hκ (Or.inr rfl)
        (fun s hs ↦ by simp [hneg s hs]) ht
      linarith
  exact (deriv2_eq_two_mul_iff_quadratic_Ioo hab
    (contDiffOn_curvatureRadius_sq hγ hκ) (δ - 1)).mp hd2

private lemma evolute_invariants_of_torsion_pm_and_quad {γ : ℝ → ℝ³} {a b C : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 6 γ (Ioo a b)) (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t ≠ 0) (hC : C = 0 ∨ C = -2)
    (hτk : (∀ t ∈ Ioo a b, frenetTorsion γ t = frenetCurvature γ t) ∨
      (∀ t ∈ Ioo a b, frenetTorsion γ t = -frenetCurvature γ t))
    (hquad : ∃ A B : ℝ, ∀ t ∈ Ioo a b, curvatureRadius γ t ^ 2 = C * t ^ 2 + A * t + B) :
    ContDiffOn ℝ 3 (spaceEvolute γ) (Ioo a b) ∧
      (∀ t ∈ Ioo a b, ‖deriv (spaceEvolute γ) t‖ = 1) ∧
      (∀ t ∈ Ioo a b, frenetCurvature (spaceEvolute γ) t = frenetCurvature γ t) ∧
      (∀ t ∈ Ioo a b, frenetTorsion (spaceEvolute γ) t = (1 + C) * frenetTorsion γ t) := by
  have hd2 := (deriv2_eq_two_mul_iff_quadratic_Ioo hab
    (contDiffOn_curvatureRadius_sq hγ hκ) C).mpr hquad
  obtain ⟨ε, hε, hτ_eps⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ t ∈ Ioo a b, frenetTorsion γ t = ε * frenetCurvature γ t := by
    rcases hτk with hp | hn
    · exact ⟨1, Or.inl rfl, fun t ht ↦ by simp [hp t ht]⟩
    · exact ⟨-1, Or.inr rfl, fun t ht ↦ by simp [hn t ht]⟩
  have hσ_eq : ∀ t ∈ Ioo a b, evoluteSpeedFactor γ t = ε * (1 + C) := fun t ht ↦ by
    rw [evoluteSpeedFactor_of_torsion_eq_mul_curvature hγ hκ hε hτ_eps ht, hd2 t ht]; ring
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hC_abs : |1 + C| = 1 := by rcases hC with rfl | rfl <;> norm_num
  have hσ_abs : ∀ t ∈ Ioo a b, |evoluteSpeedFactor γ t| = 1 := fun t ht ↦ by
    rw [hσ_eq t ht, abs_mul, hε_abs, hC_abs, one_mul]
  have hσ_ne : ∀ t ∈ Ioo a b, evoluteSpeedFactor γ t ≠ 0 :=
    fun t ht ↦ abs_ne_zero.mp (by rw [hσ_abs t ht]; exact one_ne_zero)
  refine ⟨fun t ht ↦ (contDiffAt_spaceEvolute (n := 3) (hγ.contDiffAt (isOpen_Ioo.mem_nhds ht))
      (hκ t ht) (hτ t ht)).contDiffWithinAt,
    fun t ht ↦ by rw [norm_deriv_spaceEvolute
      ((hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by norm_num))
      (hunit t ht) (hκ t ht) (hτ t ht), hσ_abs t ht],
    fun t ht ↦ by rw [frenetCurvature_spaceEvolute
      ((hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by norm_num))
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) hunit) (hκ t ht) (hτ t ht) (hσ_ne t ht),
      hτ_eps t ht, abs_mul, hε_abs, one_mul, hσ_abs t ht, div_one, abs_of_pos (hκ t ht)],
    fun t ht ↦ ?_⟩
  rw [frenetTorsion_spaceEvolute (hγ.contDiffAt (isOpen_Ioo.mem_nhds ht))
    (eventually_of_mem (isOpen_Ioo.mem_nhds ht) hunit) (hκ t ht) (hτ t ht) (hσ_ne t ht),
    hσ_eq t ht, hτ_eps t ht]
  rcases hε with rfl | rfl <;> rcases hC with rfl | rfl <;> ring

/-- **Characterization of curves directly congruent to their evolutes**: on a nonempty open interval
$(a, b)$, a $C^6$ unit-speed space curve $\gamma$ with $\kappa_\gamma > 0$ and
$\tau_\gamma \neq 0$ is directly congruent to `spaceEvolute γ` on $(a, b)$ if and only if
$\tau_\gamma = \pm \kappa_\gamma$ on $(a, b)$ and $r_\gamma(t)^2 = A t + B$ is affine on $(a, b)$.
-/
theorem areDirectCongruentOn_spaceEvolute_Ioo_iff {γ : ℝ → ℝ³} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 6 γ (Ioo a b)) (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t ≠ 0) :
    AreDirectCongruentOn γ (spaceEvolute γ) (Ioo a b) ↔
      ((∀ t ∈ Ioo a b, frenetTorsion γ t = frenetCurvature γ t) ∨
        (∀ t ∈ Ioo a b, frenetTorsion γ t = -frenetCurvature γ t)) ∧
      ∃ A B : ℝ, ∀ t ∈ Ioo a b, curvatureRadius γ t ^ 2 = A * t + B := by
  refine ⟨fun hdir ↦ ?_, fun ⟨hτk, A, B, hAB⟩ ↦ ?_⟩
  · obtain ⟨he_unit, hσ_abs, he_cd⟩ :=
      spaceEvolute_unitSpeed_of_areCongruentOn hγ hunit hκ hτ hdir.areCongruentOn
    obtain ⟨hκ_eq, hτ_eq⟩ := (areDirectCongruentOn_Ioo_iff (hγ.of_le (by norm_num))
      he_cd hunit he_unit hκ).mp hdir
    obtain ⟨hpm, A, B, hAB⟩ := torsion_pm_and_quad_of_evolute_invariants hab hγ hunit hκ hτ
      hσ_abs (Or.inl rfl) hκ_eq fun t ht ↦ by simp [hτ_eq t ht]
    exact ⟨hpm, A, B, fun t ht ↦ by simpa using hAB t ht⟩
  · obtain ⟨he_cd, he_unit, hκ_eq, hτ_eq⟩ := evolute_invariants_of_torsion_pm_and_quad hab hγ
      hunit hκ hτ (Or.inl rfl) hτk ⟨A, B, fun t ht ↦ by simpa using hAB t ht⟩
    exact (areDirectCongruentOn_Ioo_iff (hγ.of_le (by norm_num)) he_cd hunit he_unit hκ).mpr
      ⟨fun t ht ↦ (hκ_eq t ht).symm, fun t ht ↦ by simpa using (hτ_eq t ht).symm⟩

/-- **Explicit classification of curves directly congruent to their evolutes**: either constant
curvature $\kappa = \pm \tau = k_0 > 0$ (circular helix) or $\kappa = \pm \tau = c / \sqrt{t - t_0}$
($t_0 \le a$) or $\kappa = \pm \tau = c / \sqrt{t_0 - t}$ ($t_0 \ge b$) with $c > 0$. -/
theorem areDirectCongruentOn_spaceEvolute_Ioo_classification {γ : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 6 γ (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t ≠ 0) :
    AreDirectCongruentOn γ (spaceEvolute γ) (Ioo a b) ↔
      ((∀ t ∈ Ioo a b, frenetTorsion γ t = frenetCurvature γ t) ∨
        (∀ t ∈ Ioo a b, frenetTorsion γ t = -frenetCurvature γ t)) ∧
      ((∃ k₀ > 0, ∀ t ∈ Ioo a b, frenetCurvature γ t = k₀) ∨
        (∃ c > 0, ∃ t₀ ≤ a,
          ∀ t ∈ Ioo a b, frenetCurvature γ t = c / Real.sqrt (t - t₀)) ∨
        (∃ c > 0, ∃ t₀ ≥ b,
          ∀ t ∈ Ioo a b, frenetCurvature γ t = c / Real.sqrt (t₀ - t))) := by
  rw [areDirectCongruentOn_spaceEvolute_Ioo_iff hab hγ hunit hκ hτ]
  refine and_congr_right fun _ ↦ ⟨fun ⟨A, B, hAB⟩ ↦ ?_, fun hcases ↦ ?_⟩
  · rcases lt_trichotomy A 0 with hA_neg | rfl | hA_pos
    · right; right
      let t₀ : ℝ := -B / A
      have hsub_pos : ∀ t ∈ Ioo a b, 0 < t₀ - t := fun t ht ↦ by
        have hr_pos : 0 < curvatureRadius γ t ^ 2 := sq_pos_of_pos (curvatureRadius_pos (hκ t ht))
        rw [hAB t ht, show A * t + B = (-A) * (t₀ - t) by dsimp [t₀]; field_simp [hA_neg.ne]; ring]
          at hr_pos
        exact (mul_pos_iff_of_pos_left (neg_pos.mpr hA_neg)).mp hr_pos
      have ht₀_ge : b ≤ t₀ := by
        by_contra hlt; have hlt' : t₀ < b := lt_of_not_ge hlt
        let m : ℝ := (max a t₀ + b) / 2
        have hm_pos := hsub_pos m ⟨by dsimp [m]; linarith [le_max_left a t₀],
          by dsimp [m]; linarith [max_lt hab hlt']⟩
        dsimp only [m] at hm_pos; linarith [hm_pos, le_max_right a t₀]
      refine ⟨(Real.sqrt (-A))⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hA_neg)), t₀,
        ht₀_ge, fun t ht ↦ ?_⟩
      have hrt : curvatureRadius γ t = Real.sqrt ((-A) * (t₀ - t)) := by
        rw [← Real.sqrt_sq (curvatureRadius_nonneg γ t), hAB t ht]
        congr 1; dsimp [t₀]; field_simp [hA_neg.ne]; ring
      rw [show frenetCurvature γ t = (curvatureRadius γ t)⁻¹ by rw [curvatureRadius_def, inv_inv],
        hrt, Real.sqrt_mul (by linarith : 0 ≤ -A), mul_inv, div_eq_mul_inv]
    · left
      let m : ℝ := (a + b) / 2
      have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      refine ⟨frenetCurvature γ m, hκ m hm, fun t ht ↦ ?_⟩
      have hr_eq := (sq_eq_sq₀ (curvatureRadius_nonneg γ t) (curvatureRadius_nonneg γ m)).mp
        (by rw [hAB t ht, hAB m hm]; ring)
      rw [curvatureRadius_def, curvatureRadius_def] at hr_eq
      exact inv_injective hr_eq
    · right; left
      let t₀ : ℝ := -B / A
      have hsub_pos : ∀ t ∈ Ioo a b, 0 < t - t₀ := fun t ht ↦ by
        have hr_pos : 0 < curvatureRadius γ t ^ 2 := sq_pos_of_pos (curvatureRadius_pos (hκ t ht))
        rw [hAB t ht, show A * t + B = A * (t - t₀) by dsimp [t₀]; field_simp [hA_pos.ne']; ring]
          at hr_pos
        exact (mul_pos_iff_of_pos_left hA_pos).mp hr_pos
      have ht₀_le : t₀ ≤ a := by
        by_contra hgt; have hgt' : a < t₀ := lt_of_not_ge hgt
        let m : ℝ := (a + min b t₀) / 2
        have hm_pos := hsub_pos m ⟨by dsimp [m]; linarith [lt_min hab hgt'],
          by dsimp [m]; linarith [min_le_left b t₀]⟩
        dsimp only [m] at hm_pos; linarith [hm_pos, min_le_right b t₀]
      refine ⟨(Real.sqrt A)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hA_pos), t₀, ht₀_le, fun t ht ↦ ?_⟩
      have hrt : curvatureRadius γ t = Real.sqrt (A * (t - t₀)) := by
        rw [← Real.sqrt_sq (curvatureRadius_nonneg γ t), hAB t ht]
        congr 1; dsimp [t₀]; field_simp [hA_pos.ne']; ring
      rw [show frenetCurvature γ t = (curvatureRadius γ t)⁻¹ by rw [curvatureRadius_def, inv_inv],
        hrt, Real.sqrt_mul hA_pos.le, mul_inv, div_eq_mul_inv]
  · rcases hcases with ⟨k₀, _, hk₀⟩ | ⟨c, _, t₀, _, hct⟩ | ⟨c, _, t₀, _, hct⟩
    · exact ⟨0, k₀⁻¹ ^ 2, fun t ht ↦ by rw [curvatureRadius_def, hk₀ t ht]; ring⟩
    · refine ⟨(c ^ 2)⁻¹, -t₀ * (c ^ 2)⁻¹, fun t ht ↦ ?_⟩
      rw [curvatureRadius_def, hct t ht, inv_div, div_pow, Real.sq_sqrt (by linarith [ht.1])]; ring
    · refine ⟨-(c ^ 2)⁻¹, t₀ * (c ^ 2)⁻¹, fun t ht ↦ ?_⟩
      rw [curvatureRadius_def, hct t ht, inv_div, div_pow, Real.sq_sqrt (by linarith [ht.2])]; ring

/-- **Complete three-family classification of curves congruent to their evolutes**: under ambient
Euclidean rigid motions (`AreCongruentOn`, allowing reflections), a $C^6$ unit-speed space curve
with $\kappa > 0$ and $\tau \neq 0$ on $(a, b)$ is congruent to `spaceEvolute γ` if and only if
$\tau = \pm \kappa$ and either $r^2 = A t + B$ (direct congruence) or $r^2 = -2 t^2 + A t + B$
(indirect congruence). -/
theorem areCongruentOn_spaceEvolute_Ioo_iff {γ : ℝ → ℝ³} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 6 γ (Ioo a b)) (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t ≠ 0) :
    AreCongruentOn γ (spaceEvolute γ) (Ioo a b) ↔
      ((∀ t ∈ Ioo a b, frenetTorsion γ t = frenetCurvature γ t) ∨
        (∀ t ∈ Ioo a b, frenetTorsion γ t = -frenetCurvature γ t)) ∧
      ((∃ A B : ℝ, ∀ t ∈ Ioo a b, curvatureRadius γ t ^ 2 = A * t + B) ∨
        (∃ A B : ℝ, ∀ t ∈ Ioo a b, curvatureRadius γ t ^ 2 = -2 * t ^ 2 + A * t + B)) := by
  refine ⟨fun hcong ↦ ?_, fun ⟨hτk, hquad⟩ ↦ ?_⟩
  · obtain ⟨he_unit, hσ_abs, he_cd⟩ :=
      spaceEvolute_unitSpeed_of_areCongruentOn hγ hunit hκ hτ hcong
    obtain ⟨hκ_eq, hτ_or⟩ := (areCongruentOn_Ioo_iff (hγ.of_le (by norm_num))
      he_cd hunit he_unit hκ).mp hcong
    rcases hτ_or with hτ_same | hτ_opp
    · obtain ⟨hpm, A, B, hAB⟩ := torsion_pm_and_quad_of_evolute_invariants hab hγ hunit hκ hτ
        hσ_abs (Or.inl rfl) hκ_eq fun t ht ↦ by simp [hτ_same t ht]
      exact ⟨hpm, Or.inl ⟨A, B, fun t ht ↦ by simpa using hAB t ht⟩⟩
    · obtain ⟨hpm, A, B, hAB⟩ := torsion_pm_and_quad_of_evolute_invariants hab hγ hunit hκ hτ
        hσ_abs (Or.inr rfl) hκ_eq fun t ht ↦ by simp [hτ_opp t ht]
      exact ⟨hpm, Or.inr ⟨A, B, fun t ht ↦ by have := hAB t ht; linarith⟩⟩
  · rcases hquad with haff | hq
    · exact ((areDirectCongruentOn_spaceEvolute_Ioo_iff hab hγ hunit hκ hτ).mpr
        ⟨hτk, haff⟩).areCongruentOn
    · obtain ⟨he_cd, he_unit, hκ_eq, hτ_eq⟩ :=
        evolute_invariants_of_torsion_pm_and_quad hab hγ hunit hκ hτ (Or.inr rfl) hτk hq
      exact (areCongruentOn_Ioo_iff (hγ.of_le (by norm_num)) he_cd hunit he_unit hκ).mpr
        ⟨fun t ht ↦ (hκ_eq t ht).symm,
          Or.inr fun t ht ↦ by simpa [show (1 : ℝ) + -2 = -1 by ring] using hτ_eq t ht⟩

/-- **Indirect-congruence counterexample to the two-family evolute congruence list**: on
$(-1/2, 1/2)$, there exists a $C^\infty$ unit-speed space curve $\gamma$ with
$\kappa_\gamma(t) = (1 - 2 t^2)^{-1/2} > 0$, $\tau_\gamma(t) = -(1 - 2 t^2)^{-1/2} < 0$, and
$\sigma_\gamma(t) = 1$ everywhere that is congruent to `spaceEvolute γ` on $(-1/2, 1/2)$ (via an
orientation-reversing rigid motion), yet $r_\gamma(t)^2 = 1 - 2 t^2$ is not affine on
$(-1/2, 1/2)$ (so $\gamma$ is neither a helix nor of the form $\kappa = c / \sqrt{\pm(t - t_0)}$).
-/
theorem exists_curve_congruent_spaceEvolute_not_helix_not_inv_sqrt :
    ∃ γ : ℝ → ℝ³, ContDiffOn ℝ ∞ γ (Ioo (-1 / 2) (1 / 2)) ∧
      (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), ‖deriv γ t‖ = 1) ∧
      (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), 0 < frenetCurvature γ t) ∧
      (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), frenetTorsion γ t ≠ 0) ∧
      (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), evoluteSpeedFactor γ t = 1) ∧
      AreCongruentOn γ (spaceEvolute γ) (Ioo (-1 / 2) (1 / 2)) ∧
      ¬ AreDirectCongruentOn γ (spaceEvolute γ) (Ioo (-1 / 2) (1 / 2)) ∧
      ¬ ∃ A B : ℝ, ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), curvatureRadius γ t ^ 2 = A * t + B := by
  let U : Set ℝ := Ioo (-1 / 2) (1 / 2)
  have hq_pos : ∀ t ∈ U, 0 < 1 - 2 * t ^ 2 := fun t ht ↦ by nlinarith [ht.1, ht.2]
  let κ : ℝ → ℝ := fun t ↦ (Real.sqrt (1 - 2 * t ^ 2))⁻¹
  have hκ_pos : ∀ t ∈ U, 0 < κ t := fun t ht ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hq_pos t ht))
  have hκ_cd : ContDiffOn ℝ ∞ κ U :=
    (((contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).contDiffOn.sqrt
      fun t ht ↦ (hq_pos t ht).ne').inv fun t ht ↦ (Real.sqrt_pos.mpr (hq_pos t ht)).ne')
  obtain ⟨γ, hγ_cd, hunit, hγ_κ, hγ_τ, _, _, _, _⟩ :=
    exists_smooth_unitSpeed_curve_on_Ioo (κ := κ) (τ := fun t ↦ -κ t) (t₀ := 0)
      ⟨by norm_num, by norm_num⟩ hκ_cd hκ_cd.neg hκ_pos 0 isRightHandedFrame3_basisFun
  have hγ6 : ContDiffOn ℝ 6 γ U := hγ_cd.of_le (by simp)
  have hκ_γ : ∀ t ∈ U, 0 < frenetCurvature γ t := fun t ht ↦ by rw [hγ_κ t ht]; exact hκ_pos t ht
  have hτ_γ : ∀ t ∈ U, frenetTorsion γ t ≠ 0 := fun t ht ↦ by
    rw [hγ_τ t ht]; exact neg_ne_zero.mpr (hκ_pos t ht).ne'
  have hr2 : ∀ t ∈ U, curvatureRadius γ t ^ 2 = -2 * t ^ 2 + 0 * t + 1 := fun t ht ↦ by
    rw [curvatureRadius_def, hγ_κ t ht, inv_inv, Real.sq_sqrt (hq_pos t ht).le]; ring
  have hσ_1 : ∀ t ∈ U, evoluteSpeedFactor γ t = 1 := fun t ht ↦ by
    have hd2 := (deriv2_eq_two_mul_iff_quadratic_Ioo (by norm_num : (-1 / 2 : ℝ) < 1 / 2)
      (contDiffOn_curvatureRadius_sq hγ6 hκ_γ) (-2)).mpr ⟨0, 1, hr2⟩ t ht
    rw [evoluteSpeedFactor_of_torsion_eq_mul_curvature hγ6 hκ_γ (Or.inr rfl)
      (fun s hs ↦ by rw [hγ_τ s hs, hγ_κ s hs]; ring) ht, hd2]; ring
  have hnot_aff : ¬ ∃ A B : ℝ, ∀ t ∈ U, curvatureRadius γ t ^ 2 = A * t + B := by
    rintro ⟨A, B, hAB⟩
    linarith [(hr2 0 ⟨by norm_num, by norm_num⟩).symm.trans (hAB 0 ⟨by norm_num, by norm_num⟩),
      (hr2 (1 / 4) ⟨by norm_num, by norm_num⟩).symm.trans (hAB (1 / 4) ⟨by norm_num, by norm_num⟩),
      (hr2 (-1 / 4) ⟨by norm_num, by norm_num⟩).symm.trans
        (hAB (-1 / 4) ⟨by norm_num, by norm_num⟩)]
  exact ⟨γ, hγ_cd, hunit, hκ_γ, hτ_γ, hσ_1,
    (areCongruentOn_spaceEvolute_Ioo_iff (by norm_num) hγ6 hunit hκ_γ hτ_γ).mpr
      ⟨Or.inr fun t ht ↦ by rw [hγ_τ t ht, hγ_κ t ht], Or.inr ⟨0, 1, hr2⟩⟩,
    fun hdir ↦ hnot_aff ((areDirectCongruentOn_spaceEvolute_Ioo_iff
      (by norm_num) hγ6 hunit hκ_γ hτ_γ).mp hdir).2,
    hnot_aff⟩

/-! #### Explicit Cylinder Curve Over the Circle Involute -/

/-- Explicit constant-slope space curve on the generalized cylinder over a circle involute,
parametrized with $\kappa(t) = \tau(t) = c / \sqrt{t}$ for $c > 0$ and $t > 0$, directly congruent
to its own space evolute. -/
noncomputable def congruentEvoluteCurve (c t : ℝ) : ℝ³ :=
  let z := 2 * c * Real.sqrt (2 * t)
  let fac := (4 * Real.sqrt 2 * c ^ 2)⁻¹
  toLp 2 ![fac * (Real.cos z + z * Real.sin z),
    fac * (Real.sin z - z * Real.cos z), t / Real.sqrt 2]

lemma congruentEvoluteCurve_def (c t : ℝ) :
    congruentEvoluteCurve c t =
      let z := 2 * c * Real.sqrt (2 * t)
      let fac := (4 * Real.sqrt 2 * c ^ 2)⁻¹
      toLp 2 ![fac * (Real.cos z + z * Real.sin z),
        fac * (Real.sin z - z * Real.cos z), t / Real.sqrt 2] := by rfl

@[simp] lemma congruentEvoluteCurve_apply_zero (c t : ℝ) :
    (congruentEvoluteCurve c t).ofLp 0 =
      (4 * Real.sqrt 2 * c ^ 2)⁻¹ *
        (Real.cos (2 * c * Real.sqrt (2 * t)) +
          2 * c * Real.sqrt (2 * t) * Real.sin (2 * c * Real.sqrt (2 * t))) := by rfl

@[simp] lemma congruentEvoluteCurve_apply_one (c t : ℝ) :
    (congruentEvoluteCurve c t).ofLp 1 =
      (4 * Real.sqrt 2 * c ^ 2)⁻¹ *
        (Real.sin (2 * c * Real.sqrt (2 * t)) -
          2 * c * Real.sqrt (2 * t) * Real.cos (2 * c * Real.sqrt (2 * t))) := by rfl

@[simp] lemma congruentEvoluteCurve_apply_two (c t : ℝ) :
    (congruentEvoluteCurve c t).ofLp 2 = t / Real.sqrt 2 := by rfl

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private lemma norm_sq_toLp_vec3 (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    ofLp_toLp, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]; ring

private lemma hasDerivAt_congruentPhase {c t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ 2 * c * Real.sqrt (2 * s))
      (Real.sqrt 2 * c / Real.sqrt t) t := by
  have h2t : 2 * t ≠ 0 := by positivity
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have hs := ((Real.hasDerivAt_sqrt h2t).comp t hlin).const_mul (2 * c)
  refine hs.congr_deriv ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) t]
  have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hr2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hrt, hr2]
  linear_combination -c * hsq2

private lemma hasDerivAt_congruentEvoluteCurve {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    let z := 2 * c * Real.sqrt (2 * t)
    HasDerivAt (congruentEvoluteCurve c)
      (toLp 2 ![Real.cos z / Real.sqrt 2, Real.sin z / Real.sqrt 2, 1 / Real.sqrt 2]) t := by
  intro z
  have hz := hasDerivAt_congruentPhase (c := c) ht
  let fac : ℝ := (4 * Real.sqrt 2 * c ^ 2)⁻¹
  have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hr2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hc_ne : c ≠ 0 := hc.ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hzz' : fac * (z * (Real.sqrt 2 * c / Real.sqrt t)) = 1 / Real.sqrt 2 := by
    dsimp only [fac, z]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) t]
    field_simp [hrt, hr2, hc_ne]
    linear_combination 2 * hsq2
  have h0 : HasDerivAt (fun s ↦ fac * (Real.cos (2 * c * Real.sqrt (2 * s)) +
      2 * c * Real.sqrt (2 * s) * Real.sin (2 * c * Real.sqrt (2 * s))))
      (Real.cos z / Real.sqrt 2) t := by
    refine (((Real.hasDerivAt_cos z).comp t hz |>.add
      (hz.mul ((Real.hasDerivAt_sin z).comp t hz))).const_mul fac).congr_deriv ?_
    change fac * (-Real.sin z * (Real.sqrt 2 * c / Real.sqrt t) +
      ((Real.sqrt 2 * c / Real.sqrt t) * Real.sin z +
        z * (Real.cos z * (Real.sqrt 2 * c / Real.sqrt t)))) = Real.cos z / Real.sqrt 2
    linear_combination Real.cos z * hzz'
  have h1 : HasDerivAt (fun s ↦ fac * (Real.sin (2 * c * Real.sqrt (2 * s)) -
      2 * c * Real.sqrt (2 * s) * Real.cos (2 * c * Real.sqrt (2 * s))))
      (Real.sin z / Real.sqrt 2) t := by
    refine (((Real.hasDerivAt_sin z).comp t hz |>.sub
      (hz.mul ((Real.hasDerivAt_cos z).comp t hz))).const_mul fac).congr_deriv ?_
    change fac * (Real.cos z * (Real.sqrt 2 * c / Real.sqrt t) -
      ((Real.sqrt 2 * c / Real.sqrt t) * Real.cos z +
        z * (-Real.sin z * (Real.sqrt 2 * c / Real.sqrt t)))) = Real.sin z / Real.sqrt 2
    linear_combination Real.sin z * hzz'
  have h2 : HasDerivAt (fun s ↦ s / Real.sqrt 2) (1 / Real.sqrt 2) t :=
    ((hasDerivAt_id t).div_const (Real.sqrt 2)).congr_deriv rfl
  rw [funext (congruentEvoluteCurve_def c)]
  exact hasDerivAt_vec3 h0 h1 h2

/-- `congruentEvoluteCurve c` is $C^\infty$ on $(0, \infty)$. -/
theorem contDiffOn_congruentEvoluteCurve (c : ℝ) :
    ContDiffOn ℝ ∞ (congruentEvoluteCurve c) (Ioi 0) := by
  have hz : ContDiffOn ℝ ∞ (fun s : ℝ ↦ 2 * c * Real.sqrt (2 * s)) (Ioi 0) :=
    contDiffOn_const.mul ((contDiff_const.mul contDiff_id).contDiffOn.sqrt
      fun s hs ↦ mul_ne_zero two_ne_zero (ne_of_gt (mem_Ioi.mp hs)))
  refine contDiffOn_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · exact contDiffOn_const.mul ((Real.contDiff_cos.comp_contDiffOn hz).add
      (hz.mul (Real.contDiff_sin.comp_contDiffOn hz)))
  · exact contDiffOn_const.mul ((Real.contDiff_sin.comp_contDiffOn hz).sub
      (hz.mul (Real.contDiff_cos.comp_contDiffOn hz)))
  · exact contDiffOn_id.div_const _

/-- For $c > 0$ and $t > 0$, `congruentEvoluteCurve c` has unit speed. -/
theorem norm_deriv_congruentEvoluteCurve {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    ‖deriv (congruentEvoluteCurve c) t‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, (hasDerivAt_congruentEvoluteCurve hc ht).deriv, norm_sq_toLp_vec3]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hcs := Real.sin_sq_add_cos_sq (2 * c * Real.sqrt (2 * t))
  field_simp [hr2]
  linear_combination hcs - hsq2

private lemma hasDerivAt_congruentTrig {c t : ℝ} (ht : 0 < t) :
    let z := 2 * c * Real.sqrt (2 * t)
    HasDerivAt (fun s ↦ Real.cos (2 * c * Real.sqrt (2 * s)) / Real.sqrt 2)
      (-(c / Real.sqrt t) * Real.sin z) t ∧
    HasDerivAt (fun s ↦ Real.sin (2 * c * Real.sqrt (2 * s)) / Real.sqrt 2)
      ((c / Real.sqrt t) * Real.cos z) t := by
  intro z
  have hz := hasDerivAt_congruentPhase (c := c) ht
  have hr2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  refine ⟨(hz.cos.div_const (Real.sqrt 2)).congr_deriv ?_,
    (hz.sin.div_const (Real.sqrt 2)).congr_deriv ?_⟩
  · field_simp [hr2, hrt]; rfl
  · field_simp [hr2, hrt]; rfl

private lemma deriv2_congruentEvoluteCurve {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    let z := 2 * c * Real.sqrt (2 * t)
    deriv (deriv (congruentEvoluteCurve c)) t =
      toLp 2 ![-(c / Real.sqrt t) * Real.sin z, (c / Real.sqrt t) * Real.cos z, 0] := by
  have hev : deriv (congruentEvoluteCurve c) =ᶠ[𝓝 t] fun s ↦
      toLp 2 ![Real.cos (2 * c * Real.sqrt (2 * s)) / Real.sqrt 2,
        Real.sin (2 * c * Real.sqrt (2 * s)) / Real.sqrt 2, 1 / Real.sqrt 2] := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (hasDerivAt_congruentEvoluteCurve hc hs).deriv
  obtain ⟨h0, h1⟩ := hasDerivAt_congruentTrig (c := c) ht
  exact ((hasDerivAt_vec3 h0 h1 (hasDerivAt_const t _)).congr_of_eventuallyEq hev).deriv

private lemma contDiffAt2_and_unit_congruentEvoluteCurve {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    ContDiffAt ℝ 2 (congruentEvoluteCurve c) t ∧
      ∀ᶠ s in 𝓝 t, ‖deriv (congruentEvoluteCurve c) s‖ = 1 :=
  ⟨((contDiffOn_congruentEvoluteCurve c).contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by simp),
    by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact norm_deriv_congruentEvoluteCurve hc hs⟩

/-- For $c > 0$ and $t > 0$, `congruentEvoluteCurve c` has curvature $\kappa(t) = c / \sqrt{t}$. -/
theorem frenetCurvature_congruentEvoluteCurve {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    frenetCurvature (congruentEvoluteCurve c) t = c / Real.sqrt t := by
  obtain ⟨hc2, hunit⟩ := contDiffAt2_and_unit_congruentEvoluteCurve hc ht
  rw [frenetCurvature_of_unitSpeed hc2 hunit]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [deriv2_congruentEvoluteCurve hc ht, norm_sq_toLp_vec3]
  linear_combination (c / Real.sqrt t) ^ 2 * Real.sin_sq_add_cos_sq (2 * c * Real.sqrt (2 * t))

private lemma principalNormal_congruentEvoluteCurve {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    let z := 2 * c * Real.sqrt (2 * t)
    principalNormal (congruentEvoluteCurve c) t = toLp 2 ![-Real.sin z, Real.cos z, 0] := by
  obtain ⟨hc2, hunit⟩ := contDiffAt2_and_unit_congruentEvoluteCurve hc ht
  have hnorm : ‖curveNormalAccel (congruentEvoluteCurve c) t‖ = c / Real.sqrt t := by
    have hk := frenetCurvature_congruentEvoluteCurve hc ht
    rwa [frenetCurvature_def, norm_deriv_congruentEvoluteCurve hc ht, one_pow, inv_one,
      one_mul] at hk
  rw [principalNormal_def, hnorm, curveNormalAccel_of_unitSpeed hc2 hunit,
    deriv2_congruentEvoluteCurve hc ht]
  have hc_ne : c ≠ 0 := hc.ne'
  have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    field_simp [hc_ne, hrt]
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    field_simp [hc_ne, hrt]
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val,
      mul_zero]

private lemma curveBinormal_congruentEvoluteCurve {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    let z := 2 * c * Real.sqrt (2 * t)
    curveBinormal (congruentEvoluteCurve c) t =
      toLp 2 ![-Real.cos z / Real.sqrt 2, -Real.sin z / Real.sqrt 2, 1 / Real.sqrt 2] := by
  intro z
  rw [curveBinormal_eq_cross3, curveTangent_of_unitSpeed (norm_deriv_congruentEvoluteCurve hc ht),
    (hasDerivAt_congruentEvoluteCurve hc ht).deriv, principalNormal_congruentEvoluteCurve hc ht]
  have hcs := Real.sin_sq_add_cos_sq z
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cross3_apply_zero, Matrix.cons_val]; ring
  · simp only [Fin.mk_one, Fin.isValue, cross3_apply_one, Matrix.cons_val]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, cross3_apply_two, Matrix.cons_val]
    have hr2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hr2]; linear_combination hcs

/-- For $c > 0$ and $t > 0$, `congruentEvoluteCurve c` has torsion $\tau(t) = c / \sqrt{t}$. -/
theorem frenetTorsion_congruentEvoluteCurve {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    frenetTorsion (congruentEvoluteCurve c) t = c / Real.sqrt t := by
  have hev : curveBinormal (congruentEvoluteCurve c) =ᶠ[𝓝 t] fun s ↦
      toLp 2 ![-(Real.cos (2 * c * Real.sqrt (2 * s)) / Real.sqrt 2),
        -(Real.sin (2 * c * Real.sqrt (2 * s)) / Real.sqrt 2), 1 / Real.sqrt 2] := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    simpa [neg_div] using curveBinormal_congruentEvoluteCurve hc hs
  obtain ⟨h0, h1⟩ := hasDerivAt_congruentTrig (c := c) ht
  have hdB := ((hasDerivAt_vec3 h0.fun_neg h1.fun_neg (hasDerivAt_const t _)).congr_of_eventuallyEq
    hev).deriv
  rw [frenetTorsion_def, norm_deriv_congruentEvoluteCurve hc ht, hdB,
    principalNormal_congruentEvoluteCurve hc ht, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, ofLp_toLp, ofLp_toLp, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]
  linear_combination (c / Real.sqrt t) * Real.sin_sq_add_cos_sq (2 * c * Real.sqrt (2 * t))

private noncomputable def halfTurnZ : ℝ³ →ₗᵢ[ℝ] ℝ³ where
  toFun u := toLp 2 ![-u.ofLp 0, -u.ofLp 1, u.ofLp 2]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r u := by ext i; fin_cases i <;> simp
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_sq_toLp_vec3, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_three, dotProduct]; ring

private lemma isDirectIsometry3_halfTurnZ : IsDirectIsometry3 halfTurnZ := by
  rw [isDirectIsometry3_iff]; intro u v; ext i
  fin_cases i <;> simp [halfTurnZ, cross3_apply_zero, cross3_apply_one, cross3_apply_two] <;> ring

/-- **Explicit screw-motion formula and direct congruence of `congruentEvoluteCurve` to its
evolute** on the entire positive half-line $(0, \infty)$. -/
theorem areDirectCongruentOn_congruentEvoluteCurve_Ioi {c : ℝ} (hc : 0 < c) :
    AreDirectCongruentOn (congruentEvoluteCurve c)
      (spaceEvolute (congruentEvoluteCurve c)) (Ioi 0) := by
  rw [areDirectCongruentOn_iff]
  refine ⟨halfTurnZ, isDirectIsometry3_halfTurnZ,
    toLp 2 ![0, 0, (2 * Real.sqrt 2 * c ^ 2)⁻¹], fun t ht ↦ ?_⟩
  have hr_ev : curvatureRadius (congruentEvoluteCurve c) =ᶠ[𝓝 t]
      fun s ↦ Real.sqrt s / c := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    rw [curvatureRadius_def, frenetCurvature_congruentEvoluteCurve hc hs, inv_div]
  have hdr : deriv (curvatureRadius (congruentEvoluteCurve c)) t =
      1 / (2 * c * Real.sqrt t) := by
    have hs := ((Real.hasDerivAt_sqrt (ne_of_gt ht)).div_const c).congr_of_eventuallyEq hr_ev
    rw [hs.deriv]; ring
  rw [spaceEvolute_def, hr_ev.self_of_nhds, hdr, frenetTorsion_congruentEvoluteCurve hc ht,
    principalNormal_congruentEvoluteCurve hc ht, curveBinormal_congruentEvoluteCurve hc ht]
  have hc_ne : c ≠ 0 := hc.ne'
  have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hr2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hz_eq : 2 * c * Real.sqrt (2 * t) = 2 * Real.sqrt 2 * c * Real.sqrt t := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) t]; ring
  ext i; fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, congruentEvoluteCurve_apply_zero,
      congruentEvoluteCurve_apply_one, congruentEvoluteCurve_apply_two, halfTurnZ,
      LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val, hz_eq]
    field_simp [hc_ne, hrt, hr2]; ring

end CongruentToEvolute

end Papers.arxiv_2212_09716
