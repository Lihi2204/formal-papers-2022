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

public import Papers.arxiv_2212_09716.EvoluteInvariants

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Second Space Evolute, Frenet Densities, and Self-Congruence

Section 3 results on the second space evolute from D. Fuchs, I. Izmestiev, M. Raffaelli,
G. Szewieczek, and S. Tabachnikov, *Differential geometry of space curves: forgotten chapters*
(`arXiv:2212.09716v1`, `evolutes8.tex`, lines 355–371):

1. **Second space evolute and velocity factor**: `secondSpaceEvolute` as the regression edge of the
   normal-plane family of `spaceEvolute γ`, its scalar Combescure speed factor
   `secondEvoluteSpeedFactor` ($\mu = 1 + \frac{1}{r\tau}(r'/\tau)' + (r(\sigma/\tau)')'$),
   and parallel velocity $e'_{2,\gamma}(t) = \mu_\gamma(t) T_\gamma(t)$.
2. **Frenet frame, curvature, torsion, and densities of `secondSpaceEvolute`**: for $\mu(t) \neq 0$,
   $T_{e_2} = \mathrm{sgn}(\mu) T$, $N_{e_2} = \mathrm{sgn}(\mu) N$, $B_{e_2} = B$,
   $\kappa_{e_2} = \kappa / |\mu|$, $\tau_{e_2} = \tau / \mu$, curvature density
   $\kappa_{e_2} \|e'_2\| = \kappa$, and torsion density
   $\tau_{e_2} \|e'_2\| = \mathrm{sgn}(\mu) \tau$.
3. **Congruence and constant curvature**: unit-speed characterization of `secondSpaceEvolute` on
   an open interval $(a, b)$, full biconditional `areCongruentOn_secondSpaceEvolute_Ioo_iff`
   ($\gamma$ and $e_{2,\gamma}$ are congruent iff $e_{2,\gamma}$ has unit speed), and the
   constant-curvature fixed-point theorem `secondSpaceEvolute_eq_self_of_frenetCurvature_const`.
4. **Open-interval counterexample to the printed second-evolute ODE**: Bonnet-realized smooth
   unit-speed curve on $(-1/2, 1/2)$ with $\kappa = \tau = (1 - 2 t^2)^{-1/2}$ satisfying
   $\sigma = -1$, unit-speed `secondSpaceEvolute`, and direct congruence `e₂ = γ` everywhere on
   $(-1/2, 1/2)$, while the printed ODE evaluates to $-4 \neq 0$ throughout $(-1/2, 1/2)$.

## Main declarations

- `secondSpaceEvolute`, `secondEvoluteSpeedFactor`,
  `isOnRegressionEdge_normalPlaneFamily_spaceEvolute_iff`, `hasDerivAt_secondSpaceEvolute`,
  `deriv_secondSpaceEvolute`, `deriv_secondSpaceEvolute_parallel_curveTangent`,
  `norm_deriv_secondSpaceEvolute`: second evolute definition, regression-edge characterization,
  and Combescure velocity identities.
- `curveTangent_secondSpaceEvolute`, `principalNormal_secondSpaceEvolute`,
  `curveBinormal_secondSpaceEvolute`, `frenetCurvature_secondSpaceEvolute`,
  `curvatureDensity_secondSpaceEvolute`, `frenetTorsion_secondSpaceEvolute`,
  `torsionDensity_secondSpaceEvolute`: Frenet apparatus, curvature, torsion, and density
  identities of `secondSpaceEvolute`.
- `norm_deriv_secondSpaceEvolute_eq_one_on_Ioo_iff`,
  `areCongruentOn_secondSpaceEvolute_of_norm_deriv_eq_one`,
  `areCongruentOn_secondSpaceEvolute_Ioo_iff`,
  `secondSpaceEvolute_eq_self_of_frenetCurvature_const`: unit-speed, congruence, and
  constant-curvature theorems.
- `exists_curve_secondEvolute_unitSpeed_on_Ioo_ne_eq2ndEvolute`: open-interval counterexample
  distinguishing the exact unit-speed ODE from the printed equation.

## Source correspondence

- `evolutes8.tex` (`arXiv:2212.09716v1`), Section 3, second
  evolute definition, Combescure remark, and Frenet densities (lines 355–361):
  `secondSpaceEvolute`, `secondEvoluteSpeedFactor`,
  `isOnRegressionEdge_normalPlaneFamily_spaceEvolute_iff`, `hasDerivAt_secondSpaceEvolute`,
  `deriv_secondSpaceEvolute`, `deriv_secondSpaceEvolute_parallel_curveTangent`,
  `curveTangent_secondSpaceEvolute`, `principalNormal_secondSpaceEvolute`,
  `curveBinormal_secondSpaceEvolute`, `frenetCurvature_secondSpaceEvolute`,
  `curvatureDensity_secondSpaceEvolute`, `frenetTorsion_secondSpaceEvolute`,
  `torsionDensity_secondSpaceEvolute`.
- `evolutes8.tex`, Section 3, unit-speed congruence equivalence
  and `\eqref{eqn:2ndEvolute}` (lines 363–368):
  `norm_deriv_secondSpaceEvolute_eq_one_on_Ioo_iff`,
  `areCongruentOn_secondSpaceEvolute_of_norm_deriv_eq_one`,
  `areCongruentOn_secondSpaceEvolute_Ioo_iff`,
  `exists_curve_secondEvolute_unitSpeed_on_Ioo_ne_eq2ndEvolute`.
- `evolutes8.tex`, Section 3, constant-curvature second evolute
  (line 370): `secondSpaceEvolute_eq_self_of_frenetCurvature_const`.

## Formalization Notes

In `evolutes8.tex` (`arXiv:2212.09716v1`, Section 3,
`\eqref{eqn:2ndEvolute}`, lines 363–368), the unit-speed condition for $e_2$ is written as
$\frac{1}{r\tau}(r'/\tau)' + \left(\frac{1}{\sigma\tau}(\sigma/\tau)'\right)' = 0$. Differentiating
`secondSpaceEvolute` gives
$\mu_\gamma(t) = 1 + \frac{1}{r\tau}(r'/\tau)' + (r(\sigma/\tau)')'$ with
$e'_{2,\gamma} = \mu_\gamma T_\gamma$, so $\|e'_{2,\gamma}\| = 1$ on $(a, b)$ holds iff
$\mu_\gamma = 1$ or $\mu_\gamma = -1$ (i.e.
$\frac{1}{r\tau}(r'/\tau)' + (r(\sigma/\tau)')' \in \{0, -2\}$, with $r$ in place of
$1/(\sigma\tau)$). On $(-1/2, 1/2)$, the Bonnet-realized curve with
$\kappa(t) = \tau(t) = (1 - 2 t^2)^{-1/2}$ has $\sigma = -1$, unit-speed second evolute
(direct congruence to $\gamma$), and printed left-hand side equal to $-4 \neq 0$ everywhere
(`exists_curve_secondEvolute_unitSpeed_on_Ioo_ne_eq2ndEvolute`).
-/

public section

namespace Papers.arxiv_2212_09716

open Filter InnerProductGeometry Set Topology WithLp
open scoped ContDiff EuclideanSpace RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Second Evolute, Velocity Factor, and Regression Edge -/

section SecondEvoluteDefinitions

/-- The **second space evolute** of a space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$,
$e_{2,\gamma}(t) = e_\gamma(t) - (\sigma_\gamma(t)/\tau_\gamma(t)) N_\gamma(t) +
r_\gamma(t) (\sigma_\gamma/\tau_\gamma)'(t) T_\gamma(t)$,
the regression edge of the family of normal planes to $e_\gamma$. -/
noncomputable def secondSpaceEvolute (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  spaceEvolute γ t - (evoluteSpeedFactor γ t / frenetTorsion γ t) • principalNormal γ t +
    (curvatureRadius γ t *
      deriv (fun s ↦ evoluteSpeedFactor γ s / frenetTorsion γ s) t) • curveTangent γ t

lemma secondSpaceEvolute_def (γ : ℝ → ℝ³) (t : ℝ) :
    secondSpaceEvolute γ t =
      spaceEvolute γ t - (evoluteSpeedFactor γ t / frenetTorsion γ t) • principalNormal γ t +
        (curvatureRadius γ t *
          deriv (fun s ↦ evoluteSpeedFactor γ s / frenetTorsion γ s) t) • curveTangent γ t := by
  rfl

/-- The scalar **second-evolute speed factor**
$\mu_\gamma(t) = 1 + \frac{1}{r_\gamma(t) \tau_\gamma(t)} (r'_\gamma / \tau_\gamma)'(t) +
(r_\gamma (\sigma_\gamma / \tau_\gamma)')'(t)$,
satisfying $e'_{2,\gamma}(t) = \mu_\gamma(t) T_\gamma(t)$ for unit-speed space curves. -/
noncomputable def secondEvoluteSpeedFactor (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  1 + (1 / (curvatureRadius γ t * frenetTorsion γ t)) *
      deriv (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s) t +
    deriv (fun s ↦ curvatureRadius γ s *
      deriv (fun u ↦ evoluteSpeedFactor γ u / frenetTorsion γ u) s) t

lemma secondEvoluteSpeedFactor_def (γ : ℝ → ℝ³) (t : ℝ) :
    secondEvoluteSpeedFactor γ t =
      1 + (1 / (curvatureRadius γ t * frenetTorsion γ t)) *
          deriv (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s) t +
        deriv (fun s ↦ curvatureRadius γ s *
          deriv (fun u ↦ evoluteSpeedFactor γ u / frenetTorsion γ u) s) t := by
  rfl

/-- **Regularity of `secondEvoluteSpeedFactor`**: if $\gamma$ is $C^{n+7}$ at $t$ with
$\kappa_\gamma(t) > 0$ and $\tau_\gamma(t) \neq 0$, then `secondEvoluteSpeedFactor γ` is $C^n$
at $t$. -/
theorem contDiffAt_secondEvoluteSpeedFactor {n : ℕ∞ω} {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ (n + 7) γ t) (hκ : 0 < frenetCurvature γ t)
    (hτ : frenetTorsion γ t ≠ 0) :
    ContDiffAt ℝ n (secondEvoluteSpeedFactor γ) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hγ52 : ContDiffAt ℝ ((n + 5) + 2) γ t := by rwa [add_assoc]
  have hγ43 : ContDiffAt ℝ ((n + 4) + 3) γ t := by rwa [add_assoc]
  have hγ34 : ContDiffAt ℝ ((n + 3) + 4) γ t := by rwa [add_assoc]
  have hr5 := contDiffAt_curvatureRadius hγ52 hreg hacc
  have hτ4 := contDiffAt_frenetTorsion hγ43 hreg hacc
  have hσ3 := contDiffAt_evoluteSpeedFactor hγ34 hκ hτ
  have hdr_quot : ContDiffAt ℝ (n + 4)
      (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s) t :=
    (hr5.derivWithin (by rw [add_assoc]; exact le_refl _)).div hτ4 hτ
  have hdr_quot' : ContDiffAt ℝ (n + 3)
      (deriv (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s)) t :=
    hdr_quot.derivWithin (by rw [add_assoc]; exact le_refl _)
  have hτ3' : ContDiffAt ℝ (n + 3) (frenetTorsion γ) t :=
    hτ4.of_le (add_le_add_right (by norm_num : (3 : ℕ∞ω) ≤ 4) n)
  have hq1 : ContDiffAt ℝ (n + 3)
      (fun s ↦ evoluteSpeedFactor γ s / frenetTorsion γ s) t :=
    hσ3.div hτ3' hτ
  have hdq1 : ContDiffAt ℝ (n + 2)
      (deriv (fun s ↦ evoluteSpeedFactor γ s / frenetTorsion γ s)) t :=
    hq1.derivWithin (by rw [add_assoc]; exact le_refl _)
  have hr2' : ContDiffAt ℝ (n + 2) (curvatureRadius γ) t :=
    hr5.of_le (add_le_add_right (by norm_num : (2 : ℕ∞ω) ≤ 5) n)
  have hprod : ContDiffAt ℝ (n + 2) (fun s ↦ curvatureRadius γ s *
      deriv (fun u ↦ evoluteSpeedFactor γ u / frenetTorsion γ u) s) t :=
    hr2'.mul hdq1
  have hprod_d : ContDiffAt ℝ (n + 1) (deriv (fun s ↦ curvatureRadius γ s *
      deriv (fun u ↦ evoluteSpeedFactor γ u / frenetTorsion γ u) s)) t :=
    hprod.derivWithin (by rw [add_assoc]; exact le_refl _)
  have hinv_den : ContDiffAt ℝ (n + 4)
      (fun s ↦ 1 / (curvatureRadius γ s * frenetTorsion γ s)) t :=
    contDiffAt_const.div
      ((hr5.of_le (add_le_add_right (by norm_num : (4 : ℕ∞ω) ≤ 5) n)).mul hτ4)
      (mul_ne_zero (curvatureRadius_pos hκ).ne' hτ)
  have hinv_den3 : ContDiffAt ℝ (n + 3)
      (fun s ↦ 1 / (curvatureRadius γ s * frenetTorsion γ s)) t :=
    hinv_den.of_le (add_le_add_right (by norm_num : (3 : ℕ∞ω) ≤ 4) n)
  rw [funext (secondEvoluteSpeedFactor_def γ)]
  exact (contDiffAt_const.add ((hinv_den3.mul hdr_quot').of_le le_self_add)).add
    (hprod_d.of_le le_self_add)

/-- **Regularity of `secondSpaceEvolute`**: if $\gamma$ is $C^{n+6}$ at $t$ with
$\kappa_\gamma(t) > 0$ and $\tau_\gamma(t) \neq 0$, then `secondSpaceEvolute γ` is $C^n$ at $t$. -/
theorem contDiffAt_secondSpaceEvolute {n : ℕ∞ω} {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ (n + 6) γ t) (hκ : 0 < frenetCurvature γ t)
    (hτ : frenetTorsion γ t ≠ 0) :
    ContDiffAt ℝ n (secondSpaceEvolute γ) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hγ33 : ContDiffAt ℝ ((n + 3) + 3) γ t := by rwa [add_assoc]
  have hγ42 : ContDiffAt ℝ ((n + 4) + 2) γ t := by rwa [add_assoc]
  have hγ24 : ContDiffAt ℝ ((n + 2) + 4) γ t := by rwa [add_assoc]
  have hγ51 : ContDiffAt ℝ ((n + 5) + 1) γ t := by rwa [add_assoc]
  have he := contDiffAt_spaceEvolute hγ33 hκ hτ
  have hσ2 := contDiffAt_evoluteSpeedFactor hγ24 hκ hτ
  have hτ3 := contDiffAt_frenetTorsion hγ33 hreg hacc
  have hτ2 : ContDiffAt ℝ (n + 2) (frenetTorsion γ) t :=
    hτ3.of_le (add_le_add_right (by norm_num : (2 : ℕ∞ω) ≤ 3) n)
  have hq : ContDiffAt ℝ (n + 2) (fun s ↦ evoluteSpeedFactor γ s / frenetTorsion γ s) t :=
    hσ2.div hτ2 hτ
  have hdq : ContDiffAt ℝ (n + 1)
      (deriv (fun s ↦ evoluteSpeedFactor γ s / frenetTorsion γ s)) t :=
    hq.derivWithin (by rw [add_assoc]; exact le_refl _)
  have hr4 := contDiffAt_curvatureRadius hγ42 hreg hacc
  have hN4 := contDiffAt_principalNormal hγ42 hreg hacc
  have hT5 := contDiffAt_curveTangent hγ51 hreg
  have hr1 : ContDiffAt ℝ (n + 1) (curvatureRadius γ) t :=
    hr4.of_le (add_le_add_right (by norm_num : (1 : ℕ∞ω) ≤ 4) n)
  rw [funext (secondSpaceEvolute_def γ)]
  exact ((he.of_le le_self_add).sub
    ((hq.of_le le_self_add).smul (hN4.of_le le_self_add))).add
    (((hr1.mul hdq).of_le le_self_add).smul (hT5.of_le le_self_add))

/-- **Regression edge of the normal planes to the evolute**: for a $C^6$ unit-speed space curve
$\gamma$ with $\kappa_\gamma(t) > 0$, $\tau_\gamma(t) \neq 0$, and $\sigma_\gamma(t) \neq 0$,
$P \in \mathbb{R}^3$ lies on the regression edge of `normalPlaneFamily (spaceEvolute γ)` at $t$
if and only if $P = \mathrm{secondSpaceEvolute}\,\gamma\,t$. -/
theorem isOnRegressionEdge_normalPlaneFamily_spaceEvolute_iff {γ : ℝ → ℝ³} {P : ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 6 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (hσ : evoluteSpeedFactor γ t ≠ 0) :
    IsOnRegressionEdge (normalPlaneFamily (spaceEvolute γ)) P t ↔
      P = secondSpaceEvolute γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have he_c3 : ContDiffAt ℝ 3 (spaceEvolute γ) t := contDiffAt_spaceEvolute (n := 3) hγ hκ hτ
  have hd1 := deriv_spaceEvolute (hγ.of_le (by norm_num)) hunit.self_of_nhds hκ hτ
  have hd2 := deriv2_spaceEvolute (hγ.of_le (by norm_num)) hunit hκ hτ
  have hd3 := deriv3_spaceEvolute hγ hunit hκ hτ
  have hσ_c2 : ContDiffAt ℝ 2 (evoluteSpeedFactor γ) t :=
    contDiffAt_evoluteSpeedFactor (n := 2) hγ hκ hτ
  have hτ_c1 : ContDiffAt ℝ 1 (frenetTorsion γ) t :=
    contDiffAt_frenetTorsion (n := 1) (hγ.of_le (by norm_num)) hreg hacc
  have hq_deriv : deriv (fun s ↦ evoluteSpeedFactor γ s / frenetTorsion γ s) t =
      (deriv (evoluteSpeedFactor γ) t * frenetTorsion γ t -
        evoluteSpeedFactor γ t * deriv (frenetTorsion γ) t) / frenetTorsion γ t ^ 2 :=
    (((hσ_c2.differentiableAt (by norm_num)).hasDerivAt).div
      ((hτ_c1.differentiableAt one_ne_zero).hasDerivAt) hτ).deriv
  rw [isOnRegressionEdge_iff, normalPlaneFamily_def,
    (hasDerivAt_normalPlaneFamily P (he_c3.of_le (by norm_num))).deriv,
    (hasDerivAt_deriv_normalPlaneFamily P he_c3).deriv, hd1, hd2, hd3]
  set Q : ℝ³ := P - spaceEvolute γ t
  have h1_simp : ⟪deriv (evoluteSpeedFactor γ) t • curveBinormal γ t -
      (evoluteSpeedFactor γ t * frenetTorsion γ t) • principalNormal γ t, Q⟫ -
      ‖evoluteSpeedFactor γ t • curveBinormal γ t‖ ^ 2 =
      deriv (evoluteSpeedFactor γ) t * ⟪curveBinormal γ t, Q⟫ -
        evoluteSpeedFactor γ t * frenetTorsion γ t * ⟪principalNormal γ t, Q⟫ -
        evoluteSpeedFactor γ t ^ 2 := by
    rw [norm_smul, hf.norm_b, mul_one, Real.norm_eq_abs, sq_abs]
    simp only [inner_sub_left, real_inner_smul_left]
  have h2_simp : ⟪(evoluteSpeedFactor γ t * frenetCurvature γ t * frenetTorsion γ t) •
      curveTangent γ t -
      (2 * deriv (evoluteSpeedFactor γ) t * frenetTorsion γ t +
        evoluteSpeedFactor γ t * deriv (frenetTorsion γ) t) • principalNormal γ t +
      (deriv (deriv (evoluteSpeedFactor γ)) t -
        evoluteSpeedFactor γ t * frenetTorsion γ t ^ 2) • curveBinormal γ t, Q⟫ -
      3 * ⟪deriv (evoluteSpeedFactor γ) t • curveBinormal γ t -
        (evoluteSpeedFactor γ t * frenetTorsion γ t) • principalNormal γ t,
        evoluteSpeedFactor γ t • curveBinormal γ t⟫ =
      evoluteSpeedFactor γ t * frenetCurvature γ t * frenetTorsion γ t * ⟪curveTangent γ t, Q⟫ -
        (2 * deriv (evoluteSpeedFactor γ) t * frenetTorsion γ t +
          evoluteSpeedFactor γ t * deriv (frenetTorsion γ) t) * ⟪principalNormal γ t, Q⟫ +
        (deriv (deriv (evoluteSpeedFactor γ)) t -
          evoluteSpeedFactor γ t * frenetTorsion γ t ^ 2) * ⟪curveBinormal γ t, Q⟫ -
        3 * evoluteSpeedFactor γ t * deriv (evoluteSpeedFactor γ) t := by
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right, hf.inner_b_b, hf.inner_n_b, mul_one, mul_zero, sub_zero]; ring
  rw [real_inner_smul_left, h1_simp, h2_simp, sub_eq_zero, sub_eq_zero]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ?_, fun hP ↦ ?_⟩
  · have hBQ : ⟪curveBinormal γ t, Q⟫ = 0 := (mul_eq_zero.mp h0).resolve_left hσ
    rw [hBQ, mul_zero, zero_sub] at h1
    have hNQ : ⟪principalNormal γ t, Q⟫ = -(evoluteSpeedFactor γ t / frenetTorsion γ t) := by
      field_simp [hσ, hτ] at h1 ⊢; linarith
    rw [hBQ, hNQ, mul_zero, add_zero] at h2
    have hTQ : ⟪curveTangent γ t, Q⟫ =
        curvatureRadius γ t * deriv (fun s ↦ evoluteSpeedFactor γ s / frenetTorsion γ s) t := by
      rw [hq_deriv, curvatureRadius_def]; have hκ_ne := hκ.ne'
      field_simp [hσ, hτ, hκ_ne] at h2 ⊢; linarith
    have hexp := hf.eq_inner_smul_add Q
    rw [hTQ, hNQ, hBQ, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg] at hexp
    rw [secondSpaceEvolute_def]
    calc
      P = spaceEvolute γ t + Q := (add_sub_cancel _ _).symm
      _ = _ := by rw [hexp]; abel
  · have hQ_eq : Q = -(evoluteSpeedFactor γ t / frenetTorsion γ t) • principalNormal γ t +
        (curvatureRadius γ t *
          deriv (fun s ↦ evoluteSpeedFactor γ s / frenetTorsion γ s) t) • curveTangent γ t := by
      dsimp only [Q]; rw [hP, secondSpaceEvolute_def]; module
    have hTQ : ⟪curveTangent γ t, Q⟫ =
        curvatureRadius γ t * deriv (fun s ↦ evoluteSpeedFactor γ s / frenetTorsion γ s) t := by
      rw [hQ_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hf.inner_t_n, hf.inner_t_t]; ring
    have hNQ : ⟪principalNormal γ t, Q⟫ = -(evoluteSpeedFactor γ t / frenetTorsion γ t) := by
      rw [hQ_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hf.inner_n_n, hf.inner_n_t]; ring
    have hBQ : ⟪curveBinormal γ t, Q⟫ = 0 := by
      rw [hQ_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hf.inner_b_n, hf.inner_b_t]; ring
    refine ⟨by rw [hBQ, mul_zero], ?_, ?_⟩
    · rw [hBQ, hNQ]; field_simp [hτ]; ring
    · rw [hBQ, hNQ, hTQ, hq_deriv, curvatureRadius_def]; have hκ_ne := hκ.ne'
      field_simp [hκ_ne, hτ]; ring

/-- **Velocity of the second space evolute** (`HasDerivAt` form): for a $C^7$ unit-speed space
curve $\gamma$ with $\kappa_\gamma(t) > 0$ and $\tau_\gamma(t) \neq 0$,
$e'_{2,\gamma}(t) = \mu_\gamma(t) T_\gamma(t)$. -/
theorem hasDerivAt_secondSpaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 7 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    HasDerivAt (secondSpaceEvolute γ)
      (secondEvoluteSpeedFactor γ t • curveTangent γ t) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hr_c5 : ContDiffAt ℝ 5 (curvatureRadius γ) t := contDiffAt_curvatureRadius hγ hreg hacc
  have hτ_c4 : ContDiffAt ℝ 4 (frenetTorsion γ) t := contDiffAt_frenetTorsion hγ hreg hacc
  have hσ_c3 : ContDiffAt ℝ 3 (evoluteSpeedFactor γ) t := contDiffAt_evoluteSpeedFactor hγ hκ hτ
  have hq1_c2 : ContDiffAt ℝ 2 (fun s ↦ evoluteSpeedFactor γ s / frenetTorsion γ s) t :=
    (hσ_c3.of_le (by norm_num)).div (hτ_c4.of_le (by norm_num)) hτ
  have hq1_has := (hq1_c2.differentiableAt (by norm_num)).hasDerivAt
  have hp_c1 : ContDiffAt ℝ 1 (fun s ↦ curvatureRadius γ s *
      deriv (fun u ↦ evoluteSpeedFactor γ u / frenetTorsion γ u) s) t :=
    (hr_c5.of_le (by norm_num)).mul (hq1_c2.derivWithin (m := 1) (by norm_num))
  have hp_has := (hp_c1.differentiableAt one_ne_zero).hasDerivAt
  have he_has := hasDerivAt_spaceEvolute (hγ.of_le (by norm_num)) hunit.self_of_nhds hκ hτ
  have hT_has := hasDerivAt_curveTangent_of_unitSpeed (hγ.of_le (by norm_num)) hunit.self_of_nhds
  have hN_has := hasDerivAt_principalNormal_of_unitSpeed (hγ.of_le (by norm_num))
    hunit.self_of_nhds hκ
  rw [funext (secondSpaceEvolute_def γ), secondEvoluteSpeedFactor_def]
  refine ((he_has.sub (hq1_has.smul hN_has)).add (hp_has.smul hT_has)).congr_deriv ?_
  have hkr := curvatureRadius_mul_frenetCurvature hκ.ne'
  have hκ_ne := hκ.ne'
  have hN_coeff : curvatureRadius γ t *
      deriv (fun s ↦ evoluteSpeedFactor γ s / frenetTorsion γ s) t * frenetCurvature γ t =
      deriv (fun s ↦ evoluteSpeedFactor γ s / frenetTorsion γ s) t := by
    rw [mul_right_comm, hkr, one_mul]
  have hB_eq : evoluteSpeedFactor γ t / frenetTorsion γ t * frenetTorsion γ t =
      evoluteSpeedFactor γ t := div_mul_cancel₀ _ hτ
  have hT_id : (evoluteSpeedFactor γ t / frenetTorsion γ t) * frenetCurvature γ t =
      1 + (1 / (curvatureRadius γ t * frenetTorsion γ t)) *
        deriv (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s) t := by
    rw [evoluteSpeedFactor_def, curvatureRadius_def]; field_simp [hτ, hκ_ne]
  simp only [smul_add, smul_neg, neg_smul, smul_smul, add_smul, one_smul, hN_coeff, hB_eq, hT_id]
  module

/-- **Velocity of the second space evolute**: $e'_{2,\gamma}(t) = \mu_\gamma(t) T_\gamma(t)$. -/
theorem deriv_secondSpaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 7 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    deriv (secondSpaceEvolute γ) t = secondEvoluteSpeedFactor γ t • curveTangent γ t :=
  (hasDerivAt_secondSpaceEvolute hγ hunit hκ hτ).deriv

/-- **Combescure transformation property**: `secondSpaceEvolute γ` and $\gamma$ have parallel
tangents at corresponding parameters. -/
theorem deriv_secondSpaceEvolute_parallel_curveTangent {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 7 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    ∃ μ : ℝ, deriv (secondSpaceEvolute γ) t = μ • curveTangent γ t :=
  ⟨secondEvoluteSpeedFactor γ t, deriv_secondSpaceEvolute hγ hunit hκ hτ⟩

/-- Speed of the second space evolute: $\|e'_{2,\gamma}(t)\| = |\mu_\gamma(t)|$. -/
theorem norm_deriv_secondSpaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 7 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    ‖deriv (secondSpaceEvolute γ) t‖ = |secondEvoluteSpeedFactor γ t| := by
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκ
  rw [deriv_secondSpaceEvolute hγ hunit hκ hτ, norm_smul, norm_curveTangent hreg, mul_one,
    Real.norm_eq_abs]

end SecondEvoluteDefinitions

/-! ### Section 2: Frenet Frame, Curvature, Torsion, and Densities of `secondSpaceEvolute` -/

section SecondEvoluteFrenetInvariants

private lemma hasDerivAt_deriv_secondSpaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 8 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    HasDerivAt (deriv (secondSpaceEvolute γ))
      (deriv (secondEvoluteSpeedFactor γ) t • curveTangent γ t +
        (secondEvoluteSpeedFactor γ t * frenetCurvature γ t) • principalNormal γ t) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hκ_cont : ContinuousAt (frenetCurvature γ) t :=
    (contDiffAt_frenetCurvature (n := 0) (hγ.of_le (by norm_num)) hreg hacc).continuousAt
  have hτ_cont : ContinuousAt (frenetTorsion γ) t :=
    (contDiffAt_frenetTorsion (n := 0) (hγ.of_le (by norm_num)) hreg hacc).continuousAt
  have hev : deriv (secondSpaceEvolute γ) =ᶠ[𝓝 t]
      fun s ↦ secondEvoluteSpeedFactor γ s • curveTangent γ s := by
    filter_upwards [hγ.eventually (by simp), hunit.eventually_nhds,
      hκ_cont.eventually (lt_mem_nhds hκ),
      hτ_cont.eventually (isOpen_ne.mem_nhds hτ)] with s hs8 hs_u hs_κ hs_τ
    exact deriv_secondSpaceEvolute (hs8.of_le (by norm_num)) hs_u hs_κ hs_τ
  have hμ_has : HasDerivAt (secondEvoluteSpeedFactor γ)
      (deriv (secondEvoluteSpeedFactor γ) t) t :=
    ((contDiffAt_secondEvoluteSpeedFactor (n := 1) hγ hκ hτ).differentiableAt
      one_ne_zero).hasDerivAt
  have hT_has := hasDerivAt_curveTangent_of_unitSpeed (hγ.of_le (by norm_num)) hunit.self_of_nhds
  refine ((hμ_has.smul hT_has).congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [smul_smul]; rw [add_comm]

private lemma deriv2_secondSpaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 8 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    deriv (deriv (secondSpaceEvolute γ)) t =
      deriv (secondEvoluteSpeedFactor γ) t • curveTangent γ t +
        (secondEvoluteSpeedFactor γ t * frenetCurvature γ t) • principalNormal γ t :=
  (hasDerivAt_deriv_secondSpaceEvolute hγ hunit hκ hτ).deriv

private lemma deriv3_secondSpaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 9 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    deriv (deriv (deriv (secondSpaceEvolute γ))) t =
      (deriv (deriv (secondEvoluteSpeedFactor γ)) t -
          secondEvoluteSpeedFactor γ t * frenetCurvature γ t ^ 2) • curveTangent γ t +
        (2 * deriv (secondEvoluteSpeedFactor γ) t * frenetCurvature γ t +
          secondEvoluteSpeedFactor γ t * deriv (frenetCurvature γ) t) • principalNormal γ t +
        (secondEvoluteSpeedFactor γ t * frenetCurvature γ t * frenetTorsion γ t) •
          curveBinormal γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hγ3 : ContDiffAt ℝ 3 γ t := hγ.of_le (by norm_num)
  have hκ_c1 : ContDiffAt ℝ 1 (frenetCurvature γ) t :=
    contDiffAt_frenetCurvature (n := 1) (hγ.of_le (by norm_num)) hreg hacc
  have hτ_cont : ContinuousAt (frenetTorsion γ) t :=
    (contDiffAt_frenetTorsion (n := 0) (hγ.of_le (by norm_num)) hreg hacc).continuousAt
  have hμ_c2 : ContDiffAt ℝ 2 (secondEvoluteSpeedFactor γ) t :=
    contDiffAt_secondEvoluteSpeedFactor (n := 2) hγ hκ hτ
  have hev : deriv (deriv (secondSpaceEvolute γ)) =ᶠ[𝓝 t] fun s ↦
      deriv (secondEvoluteSpeedFactor γ) s • curveTangent γ s +
        (secondEvoluteSpeedFactor γ s * frenetCurvature γ s) • principalNormal γ s := by
    filter_upwards [hγ.eventually (by simp), hunit.eventually_nhds,
      hκ_c1.continuousAt.eventually (lt_mem_nhds hκ),
      hτ_cont.eventually (isOpen_ne.mem_nhds hτ)] with s hs9 hs_u hs_κ hs_τ
    exact deriv2_secondSpaceEvolute (hs9.of_le (by norm_num)) hs_u hs_κ hs_τ
  have hμ_has := (hμ_c2.differentiableAt (by norm_num)).hasDerivAt
  have hdμ_has := ((hμ_c2.derivWithin (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasDerivAt
  have hκ_has := (hκ_c1.differentiableAt one_ne_zero).hasDerivAt
  have hT_has := hasDerivAt_curveTangent_of_unitSpeed (hγ.of_le (by norm_num)) hunit.self_of_nhds
  have hN_has := hasDerivAt_principalNormal_of_unitSpeed hγ3 hunit.self_of_nhds hκ
  refine (((hdμ_has.smul hT_has).add ((hμ_has.mul hκ_has).smul hN_has)).congr_of_eventuallyEq
    hev |>.congr_deriv ?_).deriv
  simp only [Pi.mul_apply, smul_add, smul_neg, neg_smul, smul_smul]
  module

/-- Normal acceleration of `secondSpaceEvolute γ`:
$(e''_{2,\gamma})^\perp(t) = (\mu_\gamma(t) \kappa_\gamma(t)) N_\gamma(t)$ when
$\mu_\gamma(t) \neq 0$. -/
theorem curveNormalAccel_secondSpaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 8 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (hμ : secondEvoluteSpeedFactor γ t ≠ 0) :
    curveNormalAccel (secondSpaceEvolute γ) t =
      (secondEvoluteSpeedFactor γ t * frenetCurvature γ t) • principalNormal γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hγ7 : ContDiffAt ℝ 7 γ t := hγ.of_le (by norm_num)
  rw [curveNormalAccel_def, norm_deriv_secondSpaceEvolute hγ7 hunit hκ hτ,
    deriv2_secondSpaceEvolute hγ hunit hκ hτ, deriv_secondSpaceEvolute hγ7 hunit hκ hτ, sq_abs]
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hf.inner_t_t,
    hf.inner_n_t, mul_one, mul_zero, add_zero, smul_smul]
  have hcancel : (secondEvoluteSpeedFactor γ t ^ 2)⁻¹ *
      (secondEvoluteSpeedFactor γ t * deriv (secondEvoluteSpeedFactor γ) t *
        secondEvoluteSpeedFactor γ t) = deriv (secondEvoluteSpeedFactor γ) t := by
    field_simp [hμ]
  rw [hcancel, add_sub_cancel_left]

/-- **Unit tangent of `secondSpaceEvolute γ`**:
$T_{e_{2,\gamma}}(t) = (\mu_\gamma(t) / |\mu_\gamma(t)|) T_\gamma(t)$. -/
theorem curveTangent_secondSpaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 7 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    curveTangent (secondSpaceEvolute γ) t =
      (secondEvoluteSpeedFactor γ t / |secondEvoluteSpeedFactor γ t|) • curveTangent γ t := by
  rw [curveTangent_def, norm_deriv_secondSpaceEvolute hγ hunit hκ hτ,
    deriv_secondSpaceEvolute hγ hunit hκ hτ, smul_smul, inv_mul_eq_div]

/-- **Principal normal of `secondSpaceEvolute γ`**: when $\mu_\gamma(t) \neq 0$,
$N_{e_{2,\gamma}}(t) = (\mu_\gamma(t) / |\mu_\gamma(t)|) N_\gamma(t)$. -/
theorem principalNormal_secondSpaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 8 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (hμ : secondEvoluteSpeedFactor γ t ≠ 0) :
    principalNormal (secondSpaceEvolute γ) t =
      (secondEvoluteSpeedFactor γ t / |secondEvoluteSpeedFactor γ t|) • principalNormal γ t := by
  obtain ⟨_, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [principalNormal_def, curveNormalAccel_secondSpaceEvolute hγ hunit hκ hτ hμ, norm_smul,
    norm_principalNormal hacc, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hκ, smul_smul]
  congr 1
  have hκ_ne : frenetCurvature γ t ≠ 0 := hκ.ne'
  have hμa : |secondEvoluteSpeedFactor γ t| ≠ 0 := abs_ne_zero.mpr hμ
  field_simp [hκ_ne, hμa]

/-- **Binormal of `secondSpaceEvolute γ`**: $B_{e_{2,\gamma}}(t) = B_\gamma(t)$. -/
theorem curveBinormal_secondSpaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 8 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (hμ : secondEvoluteSpeedFactor γ t ≠ 0) :
    curveBinormal (secondSpaceEvolute γ) t = curveBinormal γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  rw [curveBinormal_eq_cross3, curveTangent_secondSpaceEvolute (hγ.of_le (by norm_num)) hunit hκ hτ,
    principalNormal_secondSpaceEvolute hγ hunit hκ hτ hμ, cross3_smul_left, cross3_smul_right,
    hf.cross3_t_n, smul_smul]
  have hμa : |secondEvoluteSpeedFactor γ t| ≠ 0 := abs_ne_zero.mpr hμ
  have hsq : |secondEvoluteSpeedFactor γ t| ^ 2 = secondEvoluteSpeedFactor γ t ^ 2 := sq_abs _
  have hone : secondEvoluteSpeedFactor γ t / |secondEvoluteSpeedFactor γ t| *
      (secondEvoluteSpeedFactor γ t / |secondEvoluteSpeedFactor γ t|) = 1 := by
    field_simp [hμa]; exact hsq.symm
  rw [hone, one_smul]

/-- **Curvature of the second space evolute**:
$\kappa_{e_{2,\gamma}}(t) = \kappa_\gamma(t) / |\mu_\gamma(t)|$. -/
theorem frenetCurvature_secondSpaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 8 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (hμ : secondEvoluteSpeedFactor γ t ≠ 0) :
    frenetCurvature (secondSpaceEvolute γ) t =
      frenetCurvature γ t / |secondEvoluteSpeedFactor γ t| := by
  obtain ⟨_, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [frenetCurvature_def, norm_deriv_secondSpaceEvolute (hγ.of_le (by norm_num)) hunit hκ hτ,
    curveNormalAccel_secondSpaceEvolute hγ hunit hκ hτ hμ, norm_smul, norm_principalNormal hacc,
    mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hκ]
  have hμa : |secondEvoluteSpeedFactor γ t| ≠ 0 := abs_ne_zero.mpr hμ
  field_simp [hμa]

/-- **Curvature density of the second space evolute**:
$\kappa_{e_{2,\gamma}}(t) \|e'_{2,\gamma}(t)\| = \kappa_\gamma(t)$. -/
theorem curvatureDensity_secondSpaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 8 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (hμ : secondEvoluteSpeedFactor γ t ≠ 0) :
    frenetCurvature (secondSpaceEvolute γ) t * ‖deriv (secondSpaceEvolute γ) t‖ =
      frenetCurvature γ t := by
  rw [frenetCurvature_secondSpaceEvolute hγ hunit hκ hτ hμ,
    norm_deriv_secondSpaceEvolute (hγ.of_le (by norm_num)) hunit hκ hτ,
    div_mul_cancel₀ _ (abs_ne_zero.mpr hμ)]

/-- **Torsion of the second space evolute**:
$\tau_{e_{2,\gamma}}(t) = \tau_\gamma(t) / \mu_\gamma(t)$. -/
theorem frenetTorsion_secondSpaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 9 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (hμ : secondEvoluteSpeedFactor γ t ≠ 0) :
    frenetTorsion (secondSpaceEvolute γ) t =
      frenetTorsion γ t / secondEvoluteSpeedFactor γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have he2_c3 : ContDiffAt ℝ 3 (secondSpaceEvolute γ) t :=
    contDiffAt_secondSpaceEvolute (n := 3) hγ hκ hτ
  have he2_reg : deriv (secondSpaceEvolute γ) t ≠ 0 := norm_ne_zero_iff.mp <| by
    rw [norm_deriv_secondSpaceEvolute (hγ.of_le (by norm_num)) hunit hκ hτ]
    exact abs_ne_zero.mpr hμ
  have he2_acc : curveNormalAccel (secondSpaceEvolute γ) t ≠ 0 := by
    rw [curveNormalAccel_secondSpaceEvolute (hγ.of_le (by norm_num)) hunit hκ hτ hμ,
      smul_ne_zero_iff]
    exact ⟨mul_ne_zero hμ hκ.ne',
      norm_ne_zero_iff.mp (by rw [hf.norm_n]; exact one_ne_zero)⟩
  rw [frenetTorsion_eq_tripleProduct3_div_norm_cross3_sq he2_c3 he2_reg he2_acc,
    tripleProduct3_eq_inner_cross3_left]
  have hcr : cross3 (deriv (secondSpaceEvolute γ) t)
      (deriv (deriv (secondSpaceEvolute γ)) t) =
      (secondEvoluteSpeedFactor γ t ^ 2 * frenetCurvature γ t) • curveBinormal γ t := by
    rw [deriv_secondSpaceEvolute (hγ.of_le (by norm_num)) hunit hκ hτ,
      deriv2_secondSpaceEvolute (hγ.of_le (by norm_num)) hunit hκ hτ, cross3_add_right,
      cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, smul_zero, zero_add,
      cross3_smul_left, cross3_smul_right, hf.cross3_t_n, smul_smul]
    congr 1; ring
  rw [hcr, deriv3_secondSpaceEvolute hγ hunit hκ hτ, norm_smul, hf.norm_b, mul_one,
    Real.norm_eq_abs, sq_abs]
  simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hf.inner_b_t, hf.inner_b_n, hf.inner_b_b, mul_one, mul_zero, add_zero, zero_add]
  have hκ_ne : frenetCurvature γ t ≠ 0 := hκ.ne'
  field_simp [hμ, hκ_ne]

/-- **Torsion density of the second space evolute**:
$\tau_{e_{2,\gamma}}(t) \|e'_{2,\gamma}(t)\| = (\mu_\gamma(t) / |\mu_\gamma(t)|)
\tau_\gamma(t)$. -/
theorem torsionDensity_secondSpaceEvolute {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 9 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1)
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (hμ : secondEvoluteSpeedFactor γ t ≠ 0) :
    frenetTorsion (secondSpaceEvolute γ) t * ‖deriv (secondSpaceEvolute γ) t‖ =
      (secondEvoluteSpeedFactor γ t / |secondEvoluteSpeedFactor γ t|) * frenetTorsion γ t := by
  rw [frenetTorsion_secondSpaceEvolute hγ hunit hκ hτ hμ,
    norm_deriv_secondSpaceEvolute (hγ.of_le (by norm_num)) hunit hκ hτ]
  have hμa : |secondEvoluteSpeedFactor γ t| ≠ 0 := abs_ne_zero.mpr hμ
  have hsq : |secondEvoluteSpeedFactor γ t| ^ 2 = secondEvoluteSpeedFactor γ t ^ 2 := sq_abs _
  field_simp [hμ, hμa]
  rw [sq_abs]

end SecondEvoluteFrenetInvariants

/-! ### Section 3: Congruence and Constant-Curvature Theorems -/

section SecondEvoluteCongruence

private lemma apply_eq_of_hasDerivAt_zero_Ioo {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ} {f : ℝ → G} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  have hle : ‖f t₁ - f t₂‖ ≤ (0 : ℝ) * ‖t₁ - t₂‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hf s hs).hasDerivWithinAt) (fun _ _ ↦ by simp) (convex_Ioo a b) ht₂ ht₁
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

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

/-- **Unit-speed characterization of `secondSpaceEvolute`**: on a nonempty open interval $(a, b)$,
$\|e'_{2,\gamma}(t)\| = 1$ for all $t \in (a, b)$ if and only if the exact scalar factor equals
$+1$ or $-1$ throughout $(a, b)$, i.e.
$\frac{1}{r\tau}(r'/\tau)' + (r(\sigma/\tau)')' = 0$ or
$2 + \frac{1}{r\tau}(r'/\tau)' + (r(\sigma/\tau)')' = 0$ on $(a, b)$. -/
theorem norm_deriv_secondSpaceEvolute_eq_one_on_Ioo_iff {γ : ℝ → ℝ³} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 7 γ (Ioo a b)) (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t ≠ 0) :
    (∀ t ∈ Ioo a b, ‖deriv (secondSpaceEvolute γ) t‖ = 1) ↔
      ((∀ t ∈ Ioo a b,
          (1 / (curvatureRadius γ t * frenetTorsion γ t)) *
            deriv (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s) t +
          deriv (fun s ↦ curvatureRadius γ s *
            deriv (fun u ↦ evoluteSpeedFactor γ u / frenetTorsion γ u) s) t = 0) ∨
        (∀ t ∈ Ioo a b,
          2 + (1 / (curvatureRadius γ t * frenetTorsion γ t)) *
            deriv (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s) t +
          deriv (fun s ↦ curvatureRadius γ s *
            deriv (fun u ↦ evoluteSpeedFactor γ u / frenetTorsion γ u) s) t = 0)) := by
  have hμ_abs_iff : ∀ t ∈ Ioo a b,
      ‖deriv (secondSpaceEvolute γ) t‖ = 1 ↔ |secondEvoluteSpeedFactor γ t| = 1 := fun t ht ↦ by
    rw [norm_deriv_secondSpaceEvolute (hγ.contDiffAt (isOpen_Ioo.mem_nhds ht))
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) hunit) (hκ t ht) (hτ t ht)]
  have hμ_cont : ContinuousOn (secondEvoluteSpeedFactor γ) (Ioo a b) := fun t ht ↦
    (contDiffAt_secondEvoluteSpeedFactor (n := 0) (hγ.contDiffAt (isOpen_Ioo.mem_nhds ht))
      (hκ t ht) (hτ t ht)).continuousAt.continuousWithinAt
  refine ⟨fun h1 ↦ ?_, fun hor t ht ↦ ?_⟩
  · rcases eq_or_eq_neg_of_abs_eq_Ioo hab hμ_cont (fun _ _ ↦ zero_lt_one)
      (fun t ht ↦ (hμ_abs_iff t ht).mp (h1 t ht)) with hp | hn
    · exact Or.inl fun t ht ↦ by
        have h := hp t ht; rw [secondEvoluteSpeedFactor_def] at h; linarith
    · exact Or.inr fun t ht ↦ by
        have h := hn t ht; rw [secondEvoluteSpeedFactor_def] at h; linarith
  · rw [hμ_abs_iff t ht]
    rcases hor with h0 | h2
    · rw [show secondEvoluteSpeedFactor γ t = 1 by
        rw [secondEvoluteSpeedFactor_def]; linarith [h0 t ht], abs_one]
    · rw [show secondEvoluteSpeedFactor γ t = -1 by
        rw [secondEvoluteSpeedFactor_def]; linarith [h2 t ht], abs_neg, abs_one]

private noncomputable def negLinearIsometry : ℝ³ →ₗᵢ[ℝ] ℝ³ where
  toFun := Neg.neg
  map_add' := neg_add
  map_smul' r x := by simp [smul_neg]
  norm_map' := norm_neg

/-- When `secondSpaceEvolute γ` has unit speed on $(a, b)$, `secondSpaceEvolute γ` is either a pure
translation $\gamma + c$ (directly congruent) or a central inversion $-\gamma + c$ (indirectly
congruent). -/
theorem areCongruentOn_secondSpaceEvolute_of_norm_deriv_eq_one {γ : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 7 γ (Ioo a b)) (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t ≠ 0)
    (h1 : ∀ t ∈ Ioo a b, ‖deriv (secondSpaceEvolute γ) t‖ = 1) :
    ((∃ c : ℝ³, ∀ t ∈ Ioo a b, secondSpaceEvolute γ t = γ t + c) ∨
        (∃ c : ℝ³, ∀ t ∈ Ioo a b, secondSpaceEvolute γ t = -γ t + c)) ∧
      AreCongruentOn γ (secondSpaceEvolute γ) (Ioo a b) := by
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hhd_e2 : ∀ t ∈ Ioo a b, HasDerivAt (secondSpaceEvolute γ)
      (secondEvoluteSpeedFactor γ t • deriv γ t) t := fun t ht ↦ by
    rw [← curveTangent_of_unitSpeed (hunit t ht)]
    exact hasDerivAt_secondSpaceEvolute (hγ.contDiffAt (isOpen_Ioo.mem_nhds ht))
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) hunit) (hκ t ht) (hτ t ht)
  have hhd_γ : ∀ t ∈ Ioo a b, HasDerivAt γ (deriv γ t) t := fun t ht ↦
    ((hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  rcases (norm_deriv_secondSpaceEvolute_eq_one_on_Ioo_iff hab hγ hunit hκ hτ).mp h1 with h0 | h2
  · have htr : ∀ t ∈ Ioo a b,
        secondSpaceEvolute γ t = γ t + (secondSpaceEvolute γ t₀ - γ t₀) := fun t ht ↦ by
      have hconst : secondSpaceEvolute γ t - γ t = secondSpaceEvolute γ t₀ - γ t₀ :=
        apply_eq_of_hasDerivAt_zero_Ioo (fun s hs ↦ ((hhd_e2 s hs).sub
          (hhd_γ s hs)).congr_deriv (by
            have hs1 := h0 s hs
            have hμ1 : secondEvoluteSpeedFactor γ s = 1 := by
              rw [secondEvoluteSpeedFactor_def]; linarith
            rw [hμ1, one_smul, sub_self])) ht ht₀
      calc
        secondSpaceEvolute γ t = γ t + (secondSpaceEvolute γ t - γ t) := (add_sub_cancel _ _).symm
        _ = γ t + (secondSpaceEvolute γ t₀ - γ t₀) := by rw [hconst]
    exact ⟨Or.inl ⟨_, htr⟩, areCongruentOn_iff.mpr ⟨LinearIsometry.id, _, htr⟩⟩
  · have hinv : ∀ t ∈ Ioo a b,
        secondSpaceEvolute γ t = -γ t + (secondSpaceEvolute γ t₀ + γ t₀) := fun t ht ↦ by
      have hconst : secondSpaceEvolute γ t + γ t = secondSpaceEvolute γ t₀ + γ t₀ :=
        apply_eq_of_hasDerivAt_zero_Ioo (fun s hs ↦ ((hhd_e2 s hs).add
          (hhd_γ s hs)).congr_deriv (by
            have hs2 := h2 s hs
            have hμneg1 : secondEvoluteSpeedFactor γ s = -1 := by
              rw [secondEvoluteSpeedFactor_def]; linarith
            rw [hμneg1, neg_one_smul, neg_add_cancel])) ht ht₀
      calc
        secondSpaceEvolute γ t = -γ t + (secondSpaceEvolute γ t + γ t) := by abel
        _ = -γ t + (secondSpaceEvolute γ t₀ + γ t₀) := by rw [hconst]
    exact ⟨Or.inr ⟨_, hinv⟩, areCongruentOn_iff.mpr ⟨negLinearIsometry, _, hinv⟩⟩

/-- **Full congruence characterization for the second evolute**: a $C^7$ unit-speed space curve
$\gamma$ on $(a, b)$ with $\kappa > 0$ and $\tau \neq 0$ is congruent to `secondSpaceEvolute γ`
on $(a, b)$ if and only if $t$ is an arclength parameter for `secondSpaceEvolute γ` on $(a, b)$.
-/
theorem areCongruentOn_secondSpaceEvolute_Ioo_iff {γ : ℝ → ℝ³} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 7 γ (Ioo a b)) (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo a b, 0 < frenetCurvature γ t)
    (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t ≠ 0) :
    AreCongruentOn γ (secondSpaceEvolute γ) (Ioo a b) ↔
      ∀ t ∈ Ioo a b, ‖deriv (secondSpaceEvolute γ) t‖ = 1 := by
  refine ⟨fun hcong t ht ↦ ?_, fun h1 ↦
    (areCongruentOn_secondSpaceEvolute_of_norm_deriv_eq_one hab hγ hunit hκ hτ h1).2⟩
  rcases areCongruentOn_iff.mp hcong with ⟨Q, v, hv⟩
  have hev : secondSpaceEvolute γ =ᶠ[𝓝 t] fun s ↦ Q (γ s) + v :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ht) hv
  have hdiff := (hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)
  have hd : deriv (secondSpaceEvolute γ) t = Q (deriv γ t) :=
    (((Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).add_const
      v).congr_of_eventuallyEq hev).deriv
  rw [hd, Q.norm_map, hunit t ht]

/-- **Constant-curvature second evolute theorem**: if $\kappa_\gamma(t) = k_0 > 0$ and
$\tau_\gamma(t) \neq 0$ on $(a, b)$, then $\sigma_\gamma(t) = k_0^{-1} \tau_\gamma(t) \neq 0$
(so the first evolute is regular / cusp-free) and `secondSpaceEvolute γ t = γ t` everywhere on
$(a, b)$ (so $\gamma$ is directly congruent to `secondSpaceEvolute γ` on $(a, b)$). -/
theorem secondSpaceEvolute_eq_self_of_frenetCurvature_const {γ : ℝ → ℝ³} {a b k₀ : ℝ}
    (hk₀ : 0 < k₀) (hκ : ∀ t ∈ Ioo a b, frenetCurvature γ t = k₀)
    (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t ≠ 0) :
    (∀ t ∈ Ioo a b, evoluteSpeedFactor γ t = k₀⁻¹ * frenetTorsion γ t) ∧
      (∀ t ∈ Ioo a b, evoluteSpeedFactor γ t ≠ 0) ∧
      (∀ t ∈ Ioo a b, secondSpaceEvolute γ t = γ t) ∧
      AreDirectCongruentOn γ (secondSpaceEvolute γ) (Ioo a b) := by
  have hr_ev : ∀ t ∈ Ioo a b, curvatureRadius γ =ᶠ[𝓝 t] fun _ ↦ k₀⁻¹ := fun t ht ↦ by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; rw [curvatureRadius_def, hκ s hs]
  have hdr_ev : ∀ t ∈ Ioo a b, deriv (curvatureRadius γ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := fun t ht ↦ by
    filter_upwards [(hr_ev t ht).deriv] with s hs; rw [hs, deriv_const]
  have hσ_ev : ∀ t ∈ Ioo a b, evoluteSpeedFactor γ =ᶠ[𝓝 t] fun s ↦ k₀⁻¹ * frenetTorsion γ s := by
    intro t ht
    filter_upwards [isOpen_Ioo.mem_nhds ht, hr_ev t ht, hdr_ev t ht] with s hs hrs hdrs
    have hq_ev : (fun u ↦ deriv (curvatureRadius γ) u / frenetTorsion γ u) =ᶠ[𝓝 s]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hdr_ev s hs] with u hdru; rw [hdru, zero_div]
    rw [evoluteSpeedFactor_def, hrs, hq_ev.deriv.self_of_nhds, deriv_const, add_zero]
  have hσ : ∀ t ∈ Ioo a b, evoluteSpeedFactor γ t = k₀⁻¹ * frenetTorsion γ t :=
    fun t ht ↦ (hσ_ev t ht).self_of_nhds
  have hσ_ne : ∀ t ∈ Ioo a b, evoluteSpeedFactor γ t ≠ 0 := fun t ht ↦ by
    rw [hσ t ht]
    exact mul_ne_zero (inv_ne_zero hk₀.ne') (hτ t ht)
  have he2 : ∀ t ∈ Ioo a b, secondSpaceEvolute γ t = γ t := fun t ht ↦ by
    have hq2_ev : (fun s ↦ evoluteSpeedFactor γ s / frenetTorsion γ s) =ᶠ[𝓝 t] fun _ ↦ k₀⁻¹ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht, hσ_ev t ht] with s hs hσs
      rw [hσs, mul_div_cancel_right₀ _ (hτ s hs)]
    rw [secondSpaceEvolute_def, spaceEvolute_def, (hr_ev t ht).self_of_nhds,
      (hdr_ev t ht).self_of_nhds, zero_div, zero_smul, add_zero, hσ t ht,
      mul_div_cancel_right₀ _ (hτ t ht), hq2_ev.deriv.self_of_nhds, deriv_const, mul_zero,
      zero_smul, add_zero, add_sub_cancel_right]
  rw [areDirectCongruentOn_iff]
  exact ⟨hσ, hσ_ne, he2,
    ⟨LinearIsometry.id, isDirectIsometry3_id, 0, fun t ht ↦ by simp [he2 t ht]⟩⟩

end SecondEvoluteCongruence

/-! ### Section 4: Open-Interval Counterexample Distinguishing the Printed ODE -/

section SecondEvoluteCounterexample

/-- **Open-interval counterexample distinguishing the exact second-evolute unit-speed ODE from the
printed ODE**: on $(-1/2, 1/2)$, the Bonnet-realized $C^\infty$ unit-speed space curve $\gamma$
with $\kappa_\gamma(t) = \tau_\gamma(t) = (1 - 2 t^2)^{-1/2} > 0$ has
$\sigma_\gamma(t) = -1$ everywhere, unit-speed second evolute ($\|e'_{2,\gamma}(t)\| = 1$
everywhere on $(-1/2, 1/2)$), and direct congruence $e_{2,\gamma}$ to $\gamma$ on $(-1/2, 1/2)$,
whereas $\frac{1}{r\tau}(r'/\tau)' + \left(\frac{1}{\sigma\tau}(\sigma/\tau)'\right)' = -4 \neq 0$
everywhere on $(-1/2, 1/2)$. -/
theorem exists_curve_secondEvolute_unitSpeed_on_Ioo_ne_eq2ndEvolute :
    ∃ γ : ℝ → ℝ³, ContDiffOn ℝ ∞ γ (Ioo (-1 / 2) (1 / 2)) ∧
      (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), ‖deriv γ t‖ = 1) ∧
      (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), 0 < frenetCurvature γ t ∧ 0 < frenetTorsion γ t) ∧
      (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), evoluteSpeedFactor γ t = -1) ∧
      (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), ‖deriv (secondSpaceEvolute γ) t‖ = 1) ∧
      AreDirectCongruentOn γ (secondSpaceEvolute γ) (Ioo (-1 / 2) (1 / 2)) ∧
      (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
        (1 / (curvatureRadius γ t * frenetTorsion γ t)) *
          deriv (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s) t +
        deriv (fun s ↦ (1 / (evoluteSpeedFactor γ s * frenetTorsion γ s)) *
          deriv (fun u ↦ evoluteSpeedFactor γ u / frenetTorsion γ u) s) t = -4) := by
  let U : Set ℝ := Ioo (-1 / 2) (1 / 2)
  have hq_pos : ∀ t ∈ U, 0 < 1 - 2 * t ^ 2 := fun t ht ↦ by nlinarith [ht.1, ht.2]
  let κ : ℝ → ℝ := fun t ↦ (Real.sqrt (1 - 2 * t ^ 2))⁻¹
  have hκ_pos : ∀ t ∈ U, 0 < κ t := fun t ht ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hq_pos t ht))
  have hκ_cd : ContDiffOn ℝ ∞ κ U :=
    (((contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).contDiffOn.sqrt
      fun t ht ↦ (hq_pos t ht).ne').inv fun t ht ↦ (Real.sqrt_pos.mpr (hq_pos t ht)).ne')
  obtain ⟨γ, hγ_cd, hunit, hγ_κ, hγ_τ, _, _, _, _⟩ :=
    exists_smooth_unitSpeed_curve_on_Ioo (κ := κ) (τ := κ) (t₀ := 0)
      ⟨by norm_num, by norm_num⟩ hκ_cd hκ_cd hκ_pos 0 isRightHandedFrame3_basisFun
  have hγ7 : ContDiffOn ℝ 7 γ U := hγ_cd.of_le (by simp)
  have hκ_γ : ∀ t ∈ U, 0 < frenetCurvature γ t := fun t ht ↦ by rw [hγ_κ t ht]; exact hκ_pos t ht
  have hτ_γ : ∀ t ∈ U, 0 < frenetTorsion γ t := fun t ht ↦ by rw [hγ_τ t ht]; exact hκ_pos t ht
  have hr_eq : ∀ t ∈ U, curvatureRadius γ t = Real.sqrt (1 - 2 * t ^ 2) := fun t ht ↦ by
    rw [curvatureRadius_def, hγ_κ t ht, inv_inv]
  have hq_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 1 - 2 * s ^ 2) (-4 * t) t := fun t ↦
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul 2)).congr_deriv (by ring)
  have hr_has : ∀ t ∈ U, HasDerivAt (curvatureRadius γ)
      (-2 * t / Real.sqrt (1 - 2 * t ^ 2)) t := fun t ht ↦ by
    have hd := ((Real.hasDerivAt_sqrt (hq_pos t ht).ne').comp t (hq_deriv t)).congr_deriv (by
      change 1 / (2 * Real.sqrt (1 - 2 * t ^ 2)) * (-4 * t) = -2 * t / Real.sqrt (1 - 2 * t ^ 2)
      ring)
    exact hd.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds ht) hr_eq)
  have hdr_div_τ : ∀ t ∈ U,
      deriv (curvatureRadius γ) t / frenetTorsion γ t = -2 * t := fun t ht ↦ by
    rw [(hr_has t ht).deriv, hγ_τ t ht]
    dsimp only [κ]
    have hsq_ne : Real.sqrt (1 - 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hq_pos t ht)).ne'
    field_simp [hsq_ne]
  have hd_hdr_div_τ : ∀ t ∈ U,
      deriv (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s) t = -2 := fun t ht ↦ by
    have hev : (fun s ↦ deriv (curvatureRadius γ) s / frenetTorsion γ s) =ᶠ[𝓝 t]
        fun s ↦ -2 * s :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) hdr_div_τ
    exact (((hasDerivAt_id t).const_mul (-2)).congr_deriv (by ring)
      |>.congr_of_eventuallyEq hev).deriv
  have hσ_eq : ∀ t ∈ U, evoluteSpeedFactor γ t = -1 := fun t ht ↦ by
    rw [evoluteSpeedFactor_def, hd_hdr_div_τ t ht, hr_eq t ht, hγ_τ t ht]
    dsimp only [κ]
    rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hq_pos t ht)).ne']; ring
  have hσ_div_τ : ∀ t ∈ U,
      evoluteSpeedFactor γ t / frenetTorsion γ t = -Real.sqrt (1 - 2 * t ^ 2) := fun t ht ↦ by
    rw [hσ_eq t ht, hγ_τ t ht]; dsimp only [κ]; rw [neg_div, div_inv_eq_mul, one_mul]
  have hd_σ_div_τ : ∀ t ∈ U,
      deriv (fun s ↦ evoluteSpeedFactor γ s / frenetTorsion γ s) t =
        2 * t / Real.sqrt (1 - 2 * t ^ 2) := fun t ht ↦ by
    have hev : (fun s ↦ evoluteSpeedFactor γ s / frenetTorsion γ s) =ᶠ[𝓝 t]
        fun s ↦ -Real.sqrt (1 - 2 * s ^ 2) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) hσ_div_τ
    have hd := (((Real.hasDerivAt_sqrt (hq_pos t ht).ne').comp t (hq_deriv t)).neg).congr_deriv (by
      change -(1 / (2 * Real.sqrt (1 - 2 * t ^ 2)) * (-4 * t)) = 2 * t / Real.sqrt (1 - 2 * t ^ 2)
      ring)
    exact (hd.congr_of_eventuallyEq hev).deriv
  have hsecond_term_eq : ∀ t ∈ U,
      curvatureRadius γ t * deriv (fun u ↦ evoluteSpeedFactor γ u / frenetTorsion γ u) t =
        2 * t := fun t ht ↦ by
    rw [hr_eq t ht, hd_σ_div_τ t ht]
    field_simp [(Real.sqrt_pos.mpr (hq_pos t ht)).ne']
  have hd_second_term : ∀ t ∈ U,
      deriv (fun s ↦ curvatureRadius γ s *
        deriv (fun u ↦ evoluteSpeedFactor γ u / frenetTorsion γ u) s) t = 2 := fun t ht ↦ by
    have hev : (fun s ↦ curvatureRadius γ s *
        deriv (fun u ↦ evoluteSpeedFactor γ u / frenetTorsion γ u) s) =ᶠ[𝓝 t]
        fun s ↦ 2 * s :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) hsecond_term_eq
    exact (((hasDerivAt_id t).const_mul 2).congr_deriv (by ring)
      |>.congr_of_eventuallyEq hev).deriv
  have hμ_eq : ∀ t ∈ U, secondEvoluteSpeedFactor γ t = 1 := fun t ht ↦ by
    rw [secondEvoluteSpeedFactor_def, hr_eq t ht, hγ_τ t ht, hd_hdr_div_τ t ht,
      hd_second_term t ht]
    dsimp only [κ]
    rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hq_pos t ht)).ne']; ring
  have he2_unit : ∀ t ∈ U, ‖deriv (secondSpaceEvolute γ) t‖ = 1 := fun t ht ↦ by
    rw [norm_deriv_secondSpaceEvolute (hγ7.contDiffAt (isOpen_Ioo.mem_nhds ht))
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) hunit) (hκ_γ t ht) (hτ_γ t ht).ne',
      hμ_eq t ht, abs_one]
  have he2_dir : AreDirectCongruentOn γ (secondSpaceEvolute γ) U := by
    let t₀ : ℝ := 0
    have ht₀ : t₀ ∈ U := ⟨by norm_num, by norm_num⟩
    have hhd_e2 : ∀ t ∈ U, HasDerivAt (secondSpaceEvolute γ) (deriv γ t) t := fun t ht ↦ by
      have hhd := hasDerivAt_secondSpaceEvolute (hγ7.contDiffAt (isOpen_Ioo.mem_nhds ht))
        (eventually_of_mem (isOpen_Ioo.mem_nhds ht) hunit) (hκ_γ t ht) (hτ_γ t ht).ne'
      rwa [hμ_eq t ht, one_smul, curveTangent_of_unitSpeed (hunit t ht)] at hhd
    have hhd_γ : ∀ t ∈ U, HasDerivAt γ (deriv γ t) t := fun t ht ↦
      ((hγ_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
    have htr : ∀ t ∈ U, secondSpaceEvolute γ t = γ t + (secondSpaceEvolute γ t₀ - γ t₀) :=
      fun t ht ↦ by
        have hconst : secondSpaceEvolute γ t - γ t = secondSpaceEvolute γ t₀ - γ t₀ :=
          apply_eq_of_hasDerivAt_zero_Ioo (fun s hs ↦ ((hhd_e2 s hs).sub
            (hhd_γ s hs)).congr_deriv (sub_self _)) ht ht₀
        calc
          secondSpaceEvolute γ t = γ t + (secondSpaceEvolute γ t - γ t) :=
            (add_sub_cancel _ _).symm
          _ = γ t + (secondSpaceEvolute γ t₀ - γ t₀) := by rw [hconst]
    exact areDirectCongruentOn_iff.mpr ⟨LinearIsometry.id, isDirectIsometry3_id, _, htr⟩
  have hpaper_term : ∀ t ∈ U,
      (1 / (evoluteSpeedFactor γ t * frenetTorsion γ t)) *
        deriv (fun u ↦ evoluteSpeedFactor γ u / frenetTorsion γ u) t = -2 * t := fun t ht ↦ by
    rw [hσ_eq t ht, hγ_τ t ht, hd_σ_div_τ t ht]
    dsimp only [κ]
    have hsq_ne : Real.sqrt (1 - 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hq_pos t ht)).ne'
    field_simp [hsq_ne]
  have hpaper_deriv : ∀ t ∈ U,
      deriv (fun s ↦ (1 / (evoluteSpeedFactor γ s * frenetTorsion γ s)) *
        deriv (fun u ↦ evoluteSpeedFactor γ u / frenetTorsion γ u) s) t = -2 := fun t ht ↦ by
    have hev : (fun s ↦ (1 / (evoluteSpeedFactor γ s * frenetTorsion γ s)) *
        deriv (fun u ↦ evoluteSpeedFactor γ u / frenetTorsion γ u) s) =ᶠ[𝓝 t]
        fun s ↦ -2 * s :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) hpaper_term
    exact (((hasDerivAt_id t).const_mul (-2)).congr_deriv (by ring)
      |>.congr_of_eventuallyEq hev).deriv
  refine ⟨γ, hγ_cd, hunit, fun t ht ↦ ⟨hκ_γ t ht, hτ_γ t ht⟩, hσ_eq, he2_unit, he2_dir,
    fun t ht ↦ ?_⟩
  rw [hr_eq t ht, hγ_τ t ht, hd_hdr_div_τ t ht, hpaper_deriv t ht]
  dsimp only [κ]
  rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hq_pos t ht)).ne']
  ring

end SecondEvoluteCounterexample

end Papers.arxiv_2212_09716
