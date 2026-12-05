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

public import Papers.arxiv_2212_09716.MongeEvolute

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polar Lines, Normal-Developable Foliation, and Evolutes of Monge Involutes

Second half of Section 5 (`\label{sect:Monge}`, `evolutes8.tex`,
lines 696–736) of D. Fuchs, I. Izmestiev, M. Raffaelli, G. Szewieczek, and S. Tabachnikov,
*Differential geometry of space curves: forgotten chapters* (`arXiv:2212.09716v1`):

1. **Polar lines, foliation, and envelope**: `polarLine` through $\xi(t) + r_\xi(t) N_\xi(t)$ in
   direction $B_\xi(t)$, containment of `spaceEvolute ξ t`, orthogonality to `osculatingPlane ξ t`,
   tangency to `spaceEvolute ξ`, foliation of `polarLine ξ t` by `mongeEvolute ξ α t` for
   $\theta \in (-\pi/2, \pi/2)$, the exact meeting criterion $r'_\xi = -r_\xi \tau_\xi \tan \alpha$,
   the two-parameter family `mongeFamily`, its discriminant locus coinciding with cusps and
   `spaceEvolute ξ`, second-derivative behavior at meeting points, and the Bonnet counterexample.
2. **Pseudo-evolute as evolute of any Monge involute**: proportionality of `normalPlaneFamily` of
   `mongeInvolute η ℓ` and `rectifyingPlaneFamily η`, coincidence of `normalPlane` and
   `rectifyingPlane`, equivalence of regression edges (`pseudoEvolute η t`), and characterization of
   `IsOsculatingSphere (mongeInvolute η ℓ) t`.

## Main declarations

- `polarLine`, `polarLine_def`, `mem_polarLine_iff`, `spaceEvolute_mem_polarLine`,
  `polarLine_direction_eq_span_curveBinormal`, `polarLine_orthogonal_osculatingPlane`,
  `deriv_spaceEvolute_mem_polarLine_direction`, `mongeEvolute_mem_polarLine`,
  `existsUnique_angle_of_mem_polarLine`, `mongeEvolute_eq_spaceEvolute_iff`.
- `mongeFamily`, `mongeFamily_def`, `hasDerivAt_mongeFamily_param`, `cross3_deriv_mongeFamily`,
  `cross3_deriv_mongeFamily_eq_zero_iff`, `deriv2_mongeEvolute_at_spaceEvolute`,
  `exists_mongeEvolute_meeting_spaceEvolute_counterexample`.
- `normalPlaneFamily_mongeInvolute_eq`, `normalPlane_mongeInvolute_eq_rectifyingPlane`,
  `isOnRegressionEdge_normalPlaneFamily_mongeInvolute_iff_rectifying`,
  `isOnRegressionEdge_normalPlaneFamily_mongeInvolute_iff`, `isOsculatingSphere_mongeInvolute_iff`.

## Source correspondence

- `evolutes8.tex`, Section 5 `\paragraph{Interrelations between
  the evolutes.}` (lines 696–716):
  - Polar lines and osculating-sphere centers (lines 698–703): `polarLine`,
    `spaceEvolute_mem_polarLine`, `polarLine_direction_eq_span_curveBinormal`,
    `polarLine_orthogonal_osculatingPlane`, `deriv_spaceEvolute_mem_polarLine_direction`.
  - Foliation of polar lines by Monge evolutes (lines 705–706): `mongeEvolute_mem_polarLine`,
    `existsUnique_angle_of_mem_polarLine`, `mongeFamily`, `hasDerivAt_mongeFamily_param`.
  - Meeting condition and envelope Proposition (lines 708–715): `mongeEvolute_eq_spaceEvolute_iff`,
    `cross3_deriv_mongeFamily`, `cross3_deriv_mongeFamily_eq_zero_iff`,
    `deriv2_mongeEvolute_at_spaceEvolute`,
    `exists_mongeEvolute_meeting_spaceEvolute_counterexample`.
- `evolutes8.tex`, Section 5 Proposition & osculating-sphere remark
  (lines 725–736): `normalPlaneFamily_mongeInvolute_eq`,
  `normalPlane_mongeInvolute_eq_rectifyingPlane`,
  `isOnRegressionEdge_normalPlaneFamily_mongeInvolute_iff_rectifying`,
  `isOnRegressionEdge_normalPlaneFamily_mongeInvolute_iff`,
  `isOsculatingSphere_mongeInvolute_iff`.

## Formalization Notes

1. **Lines 708–710 (sign discrepancy & binormal-tangency claim)**: a Monge evolute meets
   `spaceEvolute ξ t` if and only if $r'_\xi = -r_\xi \tau_\xi \tan \alpha$ (opposite sign to
   $r' = r \tau \tan \alpha$), at which point $\eta'(t) = 0$ and generically $\eta''(t)$ is a
   nonzero multiple of $N_\xi(t) - \tan \alpha(t)\, B_\xi(t) \nparallel B_\xi(t)$; witnessed via
   Bonnet's theorem with $\kappa(t) = (1 + t)^{-1}$, $\tau(t) = 1$, $\alpha(t) = t - \pi/4$ at
   $t = 0$ (`exists_mongeEvolute_meeting_spaceEvolute_counterexample`).
2. **Lines 730 & 736 (minor wording slip)**: the proof prose and closing remark interchange "Monge
   evolute" and "Monge involute" (and $\eta$/$\xi$) relative to Proposition line 726 and
   `\eqref{eqn:XiPrime}`.
-/

public section

namespace Papers.arxiv_2212_09716

open Filter InnerProductGeometry Set Topology
open scoped ContDiff EuclideanSpace RealInnerProductSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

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

/-! ### Polar Lines, Foliation, and Envelope Theorem -/

section PolarLinesAndEnvelope

/-- The **polar line** of a space curve $\xi : \mathbb{R} \to \mathbb{R}^3$ at $t$:
$\{\xi(t) + r_\xi(t) N_\xi(t) + \lambda B_\xi(t) \mid \lambda \in \mathbb{R}\}$. -/
noncomputable def polarLine (ξ : ℝ → ℝ³) (t : ℝ) : AffineSubspace ℝ ℝ³ :=
  AffineSubspace.mk' (ξ t + curvatureRadius ξ t • principalNormal ξ t)
    (Submodule.span ℝ {curveBinormal ξ t})

/-- Definitional unfolding of `polarLine`. -/
lemma polarLine_def (ξ : ℝ → ℝ³) (t : ℝ) :
    polarLine ξ t = AffineSubspace.mk' (ξ t + curvatureRadius ξ t • principalNormal ξ t)
      (Submodule.span ℝ {curveBinormal ξ t}) := by rfl

@[simp, grind =] theorem mem_polarLine_iff {ξ : ℝ → ℝ³} {t : ℝ} {P : ℝ³} :
    P ∈ polarLine ξ t ↔
      ∃ lam : ℝ, P = ξ t + curvatureRadius ξ t • principalNormal ξ t + lam • curveBinormal ξ t := by
  rw [polarLine_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  exact ⟨fun ⟨lam, h⟩ ↦ ⟨lam, eq_add_of_sub_eq' (by rw [sub_eq_add_neg]; exact h.symm)⟩,
    fun ⟨lam, h⟩ ↦ ⟨lam, by rw [h, add_sub_cancel_left]⟩⟩

/-- The center of the osculating sphere `spaceEvolute ξ t` lies on `polarLine ξ t`. -/
theorem spaceEvolute_mem_polarLine (ξ : ℝ → ℝ³) (t : ℝ) : spaceEvolute ξ t ∈ polarLine ξ t :=
  mem_polarLine_iff.mpr ⟨deriv (curvatureRadius ξ) t / frenetTorsion ξ t, spaceEvolute_def ξ t⟩

/-- The direction submodule of `polarLine ξ t` is the span of `curveBinormal ξ t`. -/
theorem polarLine_direction_eq_span_curveBinormal (ξ : ℝ → ℝ³) (t : ℝ) :
    (polarLine ξ t).direction = Submodule.span ℝ {curveBinormal ξ t} := by
  rw [polarLine_def, AffineSubspace.direction_mk']

/-- The polar line at $t$ is orthogonal to the osculating plane of $\xi$ at $t$. -/
theorem polarLine_orthogonal_osculatingPlane (ξ : ℝ → ℝ³) (t : ℝ) :
    (osculatingPlane ξ t).direction = (polarLine ξ t).directionᗮ ∧
      ∀ u ∈ (polarLine ξ t).direction, ∀ v ∈ (osculatingPlane ξ t).direction, ⟪u, v⟫ = 0 := by
  have hdir : (osculatingPlane ξ t).direction = (polarLine ξ t).directionᗮ := by
    rw [osculatingPlane_def, AffineSubspace.direction_mk',
      polarLine_direction_eq_span_curveBinormal]
  exact ⟨hdir, fun u hu v hv ↦ (Submodule.mem_orthogonal _ _).mp (hdir ▸ hv) u hu⟩

/-- Because $e'_\xi(t) = \sigma_\xi(t) B_\xi(t)$, `polarLine ξ t` is tangent to `spaceEvolute ξ`. -/
theorem deriv_spaceEvolute_mem_polarLine_direction {ξ : ℝ → ℝ³} {t : ℝ}
    (hξ : ContDiffAt ℝ 4 ξ t) (hunit : ‖deriv ξ t‖ = 1) (hκ : 0 < frenetCurvature ξ t)
    (hτ : frenetTorsion ξ t ≠ 0) :
    deriv (spaceEvolute ξ) t ∈ (polarLine ξ t).direction := by
  rw [polarLine_direction_eq_span_curveBinormal, deriv_spaceEvolute hξ hunit hκ hτ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- Every point of any Monge evolute lies on the corresponding polar line. -/
theorem mongeEvolute_mem_polarLine (ξ : ℝ → ℝ³) (α : ℝ → ℝ) (t : ℝ) :
    mongeEvolute ξ α t ∈ polarLine ξ t :=
  mem_polarLine_iff.mpr ⟨-(curvatureRadius ξ t * Real.tan (α t)), by
    rw [mongeEvolute_def, neg_smul, sub_eq_add_neg]⟩

/-- **Foliation of polar lines by Monge evolutes**: when $\kappa_\xi(t) > 0$, every
$P \in \mathrm{polarLine}\,\xi\,t$ determines a unique $\theta \in (-\pi/2, \pi/2)$ with
$P = \xi(t) + r_\xi(t) N_\xi(t) - (r_\xi(t) \tan \theta) B_\xi(t)$. -/
theorem existsUnique_angle_of_mem_polarLine {ξ : ℝ → ℝ³} {t : ℝ} {P : ℝ³}
    (hκ : 0 < frenetCurvature ξ t) (hP : P ∈ polarLine ξ t) :
    ∃! θ : ℝ, θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      P = ξ t + curvatureRadius ξ t • principalNormal ξ t -
        (curvatureRadius ξ t * Real.tan θ) • curveBinormal ξ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hr : curvatureRadius ξ t ≠ 0 := curvatureRadius_ne_zero hκ.ne'
  have hB : curveBinormal ξ t ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_curveBinormal hreg hacc]; exact one_ne_zero)
  obtain ⟨lam, hlam⟩ := mem_polarLine_iff.mp hP
  let θ₀ : ℝ := -Real.arctan (lam / curvatureRadius ξ t)
  have hmem0 : θ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨neg_lt_neg (Real.arctan_lt_pi_div_two _), neg_lt.mp (Real.neg_pi_div_two_lt_arctan _)⟩
  have htan0 : curvatureRadius ξ t * Real.tan θ₀ = -lam := by
    dsimp [θ₀]; rw [Real.tan_neg, Real.tan_arctan, mul_neg, mul_div_cancel₀ _ hr]
  refine ⟨θ₀, ⟨hmem0, by rw [htan0, neg_smul, sub_neg_eq_add, hlam]⟩, fun θ ⟨hθ_mem, hθ_eq⟩ ↦ ?_⟩
  have h1 := hlam.symm.trans hθ_eq
  rw [sub_eq_add_neg, ← neg_smul] at h1
  have h2 : -(curvatureRadius ξ t * Real.tan θ) = lam :=
    smul_left_injective ℝ hB (add_left_cancel h1).symm
  have htan : Real.tan θ = Real.tan θ₀ :=
    mul_left_cancel₀ hr (by rw [htan0]; linarith)
  exact Real.strictMonoOn_tan.injOn hθ_mem hmem0 htan

/-- **Exact meeting criterion between a Monge evolute and the space evolute**: when
$\kappa_\xi(t) > 0$ and $\tau_\xi(t) \neq 0$,
`mongeEvolute ξ α t = spaceEvolute ξ t ↔ r' = -(r τ tan α)`. -/
theorem mongeEvolute_eq_spaceEvolute_iff {ξ : ℝ → ℝ³} {α : ℝ → ℝ} {t : ℝ}
    (hκ : 0 < frenetCurvature ξ t) (hτ : frenetTorsion ξ t ≠ 0) :
    mongeEvolute ξ α t = spaceEvolute ξ t ↔
      deriv (curvatureRadius ξ) t =
        -(curvatureRadius ξ t * frenetTorsion ξ t * Real.tan (α t)) := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hB : curveBinormal ξ t ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_curveBinormal hreg hacc]; exact one_ne_zero)
  rw [mongeEvolute_def, spaceEvolute_def, sub_eq_add_neg, ← neg_smul, add_right_inj,
    (smul_left_injective ℝ hB).eq_iff]
  exact ⟨fun h ↦ by linarith [(eq_div_iff hτ).mp h], fun h ↦ by rw [h]; field_simp [hτ]⟩

/-- The two-parameter family of Monge evolutes $(t, c) \mapsto \mathrm{mongeEvolute}\,\xi\,
(\alpha_0 + c)\,t$ foliating the normal developable surface. -/
noncomputable def mongeFamily (ξ : ℝ → ℝ³) (α₀ : ℝ → ℝ) (p : ℝ²) : ℝ³ :=
  mongeEvolute ξ (fun s ↦ α₀ s + p 1) (p 0)

/-- Definitional unfolding of `mongeFamily`. -/
lemma mongeFamily_def (ξ : ℝ → ℝ³) (α₀ : ℝ → ℝ) (p : ℝ²) :
    mongeFamily ξ α₀ p = mongeEvolute ξ (fun s ↦ α₀ s + p 1) (p 0) := by rfl

/-- Parameter derivative of the Monge evolute family with respect to the phase shift $c$:
$\partial_c \eta(t, c) = -(r_\xi(t) / \cos^2(\alpha_0(t) + c)) B_\xi(t)$. -/
theorem hasDerivAt_mongeFamily_param {ξ : ℝ → ℝ³} {α₀ : ℝ → ℝ} {t c : ℝ}
    (hcos : Real.cos (α₀ t + c) ≠ 0) :
    HasDerivAt (fun c' ↦ mongeEvolute ξ (fun u ↦ α₀ u + c') t)
      (-(curvatureRadius ξ t / Real.cos (α₀ t + c) ^ 2) • curveBinormal ξ t) c := by
  have htan : HasDerivAt (fun c' ↦ Real.tan (α₀ t + c')) (1 / Real.cos (α₀ t + c) ^ 2) c := by
    refine ((Real.hasDerivAt_tan hcos).comp c ((hasDerivAt_id c).const_add (α₀ t))).congr_deriv ?_
    ring
  have hsc : HasDerivAt (fun c' ↦ curvatureRadius ξ t * Real.tan (α₀ t + c'))
      (curvatureRadius ξ t / Real.cos (α₀ t + c) ^ 2) c :=
    (htan.const_mul (curvatureRadius ξ t)).congr_deriv (by ring)
  simp only [mongeEvolute_def]
  exact ((hasDerivAt_const c _).sub (hsc.smul_const (curveBinormal ξ t))).congr_deriv
    (by rw [zero_sub, neg_smul])

/-- Cross product of the $t$- and $c$-partial derivatives of `mongeFamily`:
$\partial_t \eta \times \partial_c \eta = -\frac{(r' + r \tau \tan(\alpha_0 + c)) r}
{\cos^2(\alpha_0 + c)} T_\xi(t)$. -/
theorem cross3_deriv_mongeFamily {ξ : ℝ → ℝ³} {α₀ : ℝ → ℝ} {t c : ℝ}
    (hξ : ContDiffAt ℝ 3 ξ t) (hunit : ‖deriv ξ t‖ = 1) (hκ : 0 < frenetCurvature ξ t)
    (hα₀ : HasDerivAt α₀ (frenetTorsion ξ t) t) (hcos : Real.cos (α₀ t + c) ≠ 0) :
    cross3 (deriv (fun s ↦ mongeEvolute ξ (fun u ↦ α₀ u + c) s) t)
        (deriv (fun c' ↦ mongeEvolute ξ (fun u ↦ α₀ u + c') t) c) =
      -(((deriv (curvatureRadius ξ) t +
            curvatureRadius ξ t * frenetTorsion ξ t * Real.tan (α₀ t + c)) *
          curvatureRadius ξ t) / Real.cos (α₀ t + c) ^ 2) • curveTangent ξ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  rw [deriv_mongeEvolute hξ hunit hκ (hα₀.add_const c) hcos,
    (hasDerivAt_mongeFamily_param hcos).deriv, cross3_smul_left, cross3_smul_right,
    cross3_sub_left, cross3_smul_left, cross3_self, smul_zero, sub_zero, hf.cross3_n_b, smul_smul]
  congr 1; ring

/-- **Envelope / discriminant characterization**: the discriminant locus
$\partial_t \eta \times \partial_c \eta = 0$ of the Monge evolute family coincides with the cusp
locus $\partial_t \eta = 0$ and with the space evolute `spaceEvolute ξ`. -/
theorem cross3_deriv_mongeFamily_eq_zero_iff {ξ : ℝ → ℝ³} {α₀ : ℝ → ℝ} {t c : ℝ}
    (hξ : ContDiffAt ℝ 3 ξ t) (hunit : ‖deriv ξ t‖ = 1) (hκ : 0 < frenetCurvature ξ t)
    (hτ : frenetTorsion ξ t ≠ 0) (hα₀ : HasDerivAt α₀ (frenetTorsion ξ t) t)
    (hcos : Real.cos (α₀ t + c) ≠ 0) :
    (cross3 (deriv (fun s ↦ mongeEvolute ξ (fun u ↦ α₀ u + c) s) t)
        (deriv (fun c' ↦ mongeEvolute ξ (fun u ↦ α₀ u + c') t) c) = 0 ↔
      deriv (fun s ↦ mongeEvolute ξ (fun u ↦ α₀ u + c) s) t = 0) ∧
    (deriv (fun s ↦ mongeEvolute ξ (fun u ↦ α₀ u + c) s) t = 0 ↔
      mongeEvolute ξ (fun u ↦ α₀ u + c) t = spaceEvolute ξ t) := by
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκ
  have hT : curveTangent ξ t ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_curveTangent hreg]; exact one_ne_zero)
  have hW : principalNormal ξ t - Real.tan (α₀ t + c) • curveBinormal ξ t ≠ 0 :=
    norm_ne_zero_iff.mp (by
      rw [norm_sub_tan_smul_binormal hκ hcos]; exact div_ne_zero one_ne_zero (abs_ne_zero.mpr hcos))
  have h1 : deriv (fun s ↦ mongeEvolute ξ (fun u ↦ α₀ u + c) s) t = 0 ↔
      deriv (curvatureRadius ξ) t +
        curvatureRadius ξ t * frenetTorsion ξ t * Real.tan (α₀ t + c) = 0 := by
    rw [deriv_mongeEvolute hξ hunit hκ (hα₀.add_const c) hcos, smul_eq_zero]; simp [hW]
  have h2 : cross3 (deriv (fun s ↦ mongeEvolute ξ (fun u ↦ α₀ u + c) s) t)
        (deriv (fun c' ↦ mongeEvolute ξ (fun u ↦ α₀ u + c') t) c) = 0 ↔
      deriv (curvatureRadius ξ) t +
        curvatureRadius ξ t * frenetTorsion ξ t * Real.tan (α₀ t + c) = 0 := by
    rw [cross3_deriv_mongeFamily hξ hunit hκ hα₀ hcos, smul_eq_zero, neg_eq_zero, div_eq_zero_iff,
      mul_eq_zero]
    simp [hT, curvatureRadius_ne_zero hκ.ne', pow_ne_zero 2 hcos]
  refine ⟨h2.trans h1.symm, h1.trans ?_⟩
  rw [mongeEvolute_eq_spaceEvolute_iff hκ hτ, add_eq_zero_iff_eq_neg]

/-- **Cusp and non-binormal second derivative at meeting points**: at every point where a Monge
evolute meets the space evolute, $\eta'(t) = 0$ and
$\eta''(t) = \psi'(t) (N_\xi(t) - \tan \alpha(t) B_\xi(t))$ for
$\psi = r'_\xi + r_\xi \tau_\xi \tan \alpha$. Thus whenever $\psi'(t) \neq 0$, $\eta''(t)$ has
nonzero $N_\xi(t)$-component and is **not** parallel to $B_\xi(t)$. -/
theorem deriv2_mongeEvolute_at_spaceEvolute {ξ : ℝ → ℝ³} {α : ℝ → ℝ} {t : ℝ}
    (hξ : ContDiffAt ℝ 4 ξ t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv ξ s‖ = 1)
    (hκ : 0 < frenetCurvature ξ t) (hτ : frenetTorsion ξ t ≠ 0)
    (hα : ∀ᶠ s in 𝓝 t, HasDerivAt α (frenetTorsion ξ s) s) (hcos : Real.cos (α t) ≠ 0)
    (hmeet : mongeEvolute ξ α t = spaceEvolute ξ t) :
    let ψ : ℝ → ℝ := fun s ↦
      deriv (curvatureRadius ξ) s + curvatureRadius ξ s * frenetTorsion ξ s * Real.tan (α s)
    deriv (mongeEvolute ξ α) t = 0 ∧
    deriv (deriv (mongeEvolute ξ α)) t =
      deriv ψ t • (principalNormal ξ t - Real.tan (α t) • curveBinormal ξ t) ∧
    (deriv ψ t ≠ 0 →
      ⟪deriv (deriv (mongeEvolute ξ α)) t, principalNormal ξ t⟫ ≠ 0 ∧
      ¬ ∃ lam : ℝ, deriv (deriv (mongeEvolute ξ α)) t = lam • curveBinormal ξ t) := by
  intro ψ
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hψ0 : ψ t = 0 := by
    dsimp only [ψ]; rw [(mongeEvolute_eq_spaceEvolute_iff hκ hτ).mp hmeet, neg_add_cancel]
  have hd1 : deriv (mongeEvolute ξ α) t = 0 := by
    rw [deriv_mongeEvolute (hξ.of_le (by norm_num)) hunit.self_of_nhds hκ hα.self_of_nhds hcos]
    change ψ t • _ = 0; rw [hψ0, zero_smul]
  have hκ_cont : ContinuousAt (frenetCurvature ξ) t :=
    (contDiffAt_frenetCurvature (n := 2) hξ hreg hacc).continuousAt
  have hcos_cont : ContinuousAt (fun s ↦ Real.cos (α s)) t :=
    Real.continuous_cos.continuousAt.comp hα.self_of_nhds.continuousAt
  have hev : deriv (mongeEvolute ξ α) =ᶠ[𝓝 t]
      fun s ↦ ψ s • (principalNormal ξ s - Real.tan (α s) • curveBinormal ξ s) := by
    filter_upwards [hξ.eventually (by simp), hunit, hκ_cont.eventually (lt_mem_nhds hκ), hα,
      hcos_cont.eventually (isOpen_ne.mem_nhds hcos)] with s hξs hus hκs hαs hcs
    exact deriv_mongeEvolute (hξs.of_le (by norm_num)) hus hκs hαs hcs
  have hr_c2 : ContDiffAt ℝ 2 (curvatureRadius ξ) t := contDiffAt_curvatureRadius hξ hreg hacc
  have htan_diff : DifferentiableAt ℝ (fun s ↦ Real.tan (α s)) t :=
    ((Real.hasDerivAt_tan hcos).comp t hα.self_of_nhds).differentiableAt
  have hψ_diff : DifferentiableAt ℝ ψ t :=
    ((hr_c2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).add
      (((hr_c2.differentiableAt (by norm_num)).mul
        ((contDiffAt_frenetTorsion (n := 1) hξ hreg hacc).differentiableAt one_ne_zero)).mul
        htan_diff)
  have hW_diff : DifferentiableAt ℝ
      (fun s ↦ principalNormal ξ s - Real.tan (α s) • curveBinormal ξ s) t :=
    (hasDerivAt_principalNormal_of_unitSpeed (hξ.of_le (by norm_num)) hunit.self_of_nhds
      hκ).differentiableAt.sub
      (htan_diff.smul (hasDerivAt_curveBinormal_of_unitSpeed (hξ.of_le (by norm_num))
        hunit.self_of_nhds hκ).differentiableAt)
  have hd2 : deriv (deriv (mongeEvolute ξ α)) t =
      deriv ψ t • (principalNormal ξ t - Real.tan (α t) • curveBinormal ξ t) := by
    have hhas := (hψ_diff.hasDerivAt.smul hW_diff.hasDerivAt).congr_of_eventuallyEq hev
    rw [hψ0, zero_smul, zero_add] at hhas; exact hhas.deriv
  refine ⟨hd1, hd2, fun hne ↦ ?_⟩
  have hin : ⟪deriv (deriv (mongeEvolute ξ α)) t, principalNormal ξ t⟫ = deriv ψ t := by
    rw [hd2, real_inner_smul_left, inner_sub_left, real_inner_smul_left, hf.inner_n_n, hf.inner_b_n]
    ring
  refine ⟨by rw [hin]; exact hne, fun ⟨lam, hlam⟩ ↦ ?_⟩
  rw [hlam, real_inner_smul_left, hf.inner_b_n, mul_zero] at hin; exact hne hin.symm

/-- **Bonnet counterexample at meeting points of Monge evolutes and the space evolute**: on
$(-1/2, 1/2)$, the smooth unit-speed curve with $\kappa(t) = (1 + t)^{-1}$ and $\tau(t) = 1$,
paired with phase $\alpha(t) = t - \pi/4$, satisfies at $t = 0$:
(i) `mongeEvolute ξ α 0 = spaceEvolute ξ 0`, while $r'(0) = 1 \neq -1 = r(0)\tau(0)\tan\alpha(0)$
    (refuting the unsigned meeting condition), and
(ii) $\eta'(0) = 0$ and $\eta''(0)$ is not parallel to $B_\xi(0)$ (refuting binormal tangency at
    meeting points). -/
theorem exists_mongeEvolute_meeting_spaceEvolute_counterexample :
    ∃ ξ : ℝ → ℝ³, ContDiffOn ℝ ∞ ξ (Ioo (-(1 / 2 : ℝ)) (1 / 2)) ∧
      (∀ t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2), ‖deriv ξ t‖ = 1) ∧
      (∀ t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2), frenetCurvature ξ t = (1 + t)⁻¹) ∧
      (∀ t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2), frenetTorsion ξ t = 1) ∧
      let α : ℝ → ℝ := fun t ↦ t - Real.pi / 4
      mongeEvolute ξ α 0 = spaceEvolute ξ 0 ∧
      deriv (curvatureRadius ξ) 0 ≠
        curvatureRadius ξ 0 * frenetTorsion ξ 0 * Real.tan (α 0) ∧
      deriv (mongeEvolute ξ α) 0 = 0 ∧
      ¬ ∃ lam : ℝ, deriv (deriv (mongeEvolute ξ α)) 0 = lam • curveBinormal ξ 0 := by
  let U : Set ℝ := Ioo (-(1 / 2 : ℝ)) (1 / 2)
  have h0U : (0 : ℝ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hκ_cd : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (1 + t)⁻¹) U :=
    (contDiffOn_const.add contDiffOn_id).inv fun t ht ↦
      ne_of_gt (by simp only [id]; linarith [ht.1])
  obtain ⟨ξ, hcd, hunit, hκ, hτ, _, _, _, _⟩ :=
    exists_smooth_unitSpeed_curve_on_Ioo (κ := fun t : ℝ ↦ (1 + t)⁻¹) (τ := fun _ ↦ 1) h0U
      hκ_cd contDiffOn_const (fun t ht ↦ inv_pos.mpr (by linarith [ht.1])) 0
      isRightHandedFrame3_basisFun
  let α : ℝ → ℝ := fun t ↦ t - Real.pi / 4
  have hnhds : U ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h0U
  have hr_ev : curvatureRadius ξ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ 1 + t := by
    filter_upwards [hnhds] with s hs; rw [curvatureRadius_def, hκ s hs, inv_inv]
  have hdr_ev : deriv (curvatureRadius ξ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hr_ev.deriv] with s hs
    rw [hs]; exact ((hasDerivAt_id s).const_add (1 : ℝ)).deriv
  have hr0 : curvatureRadius ξ 0 = 1 := by simpa using hr_ev.self_of_nhds
  have hdr0 : deriv (curvatureRadius ξ) 0 = 1 := hdr_ev.self_of_nhds
  have hτ0 : frenetTorsion ξ 0 = 1 := hτ 0 h0U
  have hκ0 : 0 < frenetCurvature ξ 0 := by rw [hκ 0 h0U]; norm_num
  have hcos0 : Real.cos (α 0) ≠ 0 := by
    rw [show α 0 = -(Real.pi / 4) by simp [α], Real.cos_neg, Real.cos_pi_div_four]; positivity
  have htan0 : Real.tan (α 0) = -1 := by
    rw [show α 0 = -(Real.pi / 4) by simp [α], Real.tan_neg, Real.tan_pi_div_four]
  have hmeet : mongeEvolute ξ α 0 = spaceEvolute ξ 0 :=
    (mongeEvolute_eq_spaceEvolute_iff hκ0 (by rw [hτ0]; exact one_ne_zero)).mpr
      (by rw [hdr0, hr0, hτ0, htan0]; norm_num)
  have hsign_fail : deriv (curvatureRadius ξ) 0 ≠
      curvatureRadius ξ 0 * frenetTorsion ξ 0 * Real.tan (α 0) := by
    rw [hdr0, hr0, hτ0, htan0]; norm_num
  have hα_ev : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt α (frenetTorsion ξ s) s := by
    filter_upwards [hnhds] with s hs
    rw [hτ s hs]; simpa [α] using (hasDerivAt_id s).sub_const (Real.pi / 4)
  have hderiv2 := deriv2_mongeEvolute_at_spaceEvolute
    ((hcd.contDiffAt hnhds).of_le (by simp)) (eventually_of_mem hnhds hunit) hκ0
    (by rw [hτ0]; exact one_ne_zero) hα_ev hcos0 hmeet
  have hψ_ev : (fun s ↦ deriv (curvatureRadius ξ) s +
      curvatureRadius ξ s * frenetTorsion ξ s * Real.tan (α s)) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ 1 + (1 + s) * Real.tan (s - Real.pi / 4) := by
    filter_upwards [hnhds, hr_ev, hdr_ev] with s hs hrs hdrs; rw [hdrs, hrs, hτ s hs, mul_one]
  have hψ'_val : deriv (fun s ↦ deriv (curvatureRadius ξ) s +
      curvatureRadius ξ s * frenetTorsion ξ s * Real.tan (α s)) 0 = 1 := by
    have htan_has : HasDerivAt (fun s ↦ Real.tan (s - Real.pi / 4))
        (1 / Real.cos (0 - Real.pi / 4) ^ 2) 0 :=
      ((Real.hasDerivAt_tan hcos0).comp 0 ((hasDerivAt_id 0).sub_const (Real.pi / 4))).congr_deriv
        (by ring)
    have hmul_has := (((hasDerivAt_id' (0 : ℝ)).const_add 1).fun_mul htan_has).const_add 1
    rw [hψ_ev.deriv_eq, hmul_has.deriv]
    have hsq : Real.cos (0 - Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [zero_sub, Real.cos_neg, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsq, show Real.tan (0 - Real.pi / 4) = -1 from htan0]; norm_num
  exact ⟨ξ, hcd, hunit, hκ, hτ, hmeet, hsign_fail, hderiv2.1,
    (hderiv2.2.2 (by rw [hψ'_val]; exact one_ne_zero)).2⟩

end PolarLinesAndEnvelope

/-! ### Pseudo-Evolute as the Evolute of Any Monge Involute -/

section PseudoEvoluteOfMongeInvolute

/-- **Proportionality of plane families**: the normal-plane family of any Monge involute
`mongeInvolute η ℓ` equals `(ℓ - t) κ_η(t)` times the rectifying-plane family of `η`. -/
theorem normalPlaneFamily_mongeInvolute_eq {η : ℝ → ℝ³} {ℓ t : ℝ} (P : ℝ³)
    (hη : ContDiffAt ℝ 2 η t) (hunit : ‖deriv η t‖ = 1) :
    normalPlaneFamily (mongeInvolute η ℓ) P t =
      ((ℓ - t) * frenetCurvature η t) * rectifyingPlaneFamily η P t := by
  rw [normalPlaneFamily_def, rectifyingPlaneFamily_def, deriv_mongeInvolute hη hunit,
    mongeInvolute_def, real_inner_smul_left,
    show P - (η t + (ℓ - t) • curveTangent η t) = (P - η t) - (ℓ - t) • curveTangent η t by abel,
    inner_sub_right, real_inner_smul_right, inner_principalNormal_curveTangent, mul_zero, sub_zero]

/-- **Coincidence of normal and rectifying planes**: at any non-cuspidal point ($t \neq \ell$,
$\kappa_\eta(t) > 0$), the normal plane of `mongeInvolute η ℓ` at $t$ equals the rectifying plane
of $\eta$ at $t$. -/
theorem normalPlane_mongeInvolute_eq_rectifyingPlane {η : ℝ → ℝ³} {ℓ t : ℝ}
    (hη : ContDiffAt ℝ 2 η t) (hunit : ‖deriv η t‖ = 1) (hκ : 0 < frenetCurvature η t)
    (htℓ : t ≠ ℓ) :
    normalPlane (mongeInvolute η ℓ) t = rectifyingPlane η t := by
  have hreg : deriv (mongeInvolute η ℓ) t ≠ 0 := by
    rw [ne_eq, deriv_mongeInvolute_eq_zero_iff hη hunit hκ]; exact htℓ
  have hfac : (ℓ - t) * frenetCurvature η t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr htℓ.symm) hκ.ne'
  ext P
  rw [← normalPlaneFamily_eq_zero_iff hreg, ← rectifyingPlaneFamily_eq_zero_iff,
    normalPlaneFamily_mongeInvolute_eq P hη hunit, mul_eq_zero]
  simp [hfac]

private lemma isOnRegressionEdge_mul_iff {g F : ℝ → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ 2 g t) (hF : ContDiffAt ℝ 2 F t) (hg0 : g t ≠ 0) :
    (g t * F t = 0 ∧ deriv (fun s ↦ g s * F s) t = 0 ∧
      deriv (deriv (fun s ↦ g s * F s)) t = 0) ↔
      (F t = 0 ∧ deriv F t = 0 ∧ deriv (deriv F) t = 0) := by
  have hg1 : HasDerivAt g (deriv g t) t := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hF1 : HasDerivAt F (deriv F t) t := (hF.differentiableAt (by norm_num)).hasDerivAt
  have hd1 : deriv (fun s ↦ g s * F s) t = deriv g t * F t + g t * deriv F t :=
    (hg1.fun_mul hF1).deriv
  have hev : deriv (fun s ↦ g s * F s) =ᶠ[𝓝 t] fun s ↦ deriv g s * F s + g s * deriv F s := by
    filter_upwards [hg.eventually (by simp), hF.eventually (by simp)] with s hgs hFs
    exact ((hgs.differentiableAt (by norm_num)).hasDerivAt.fun_mul
      (hFs.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hg2 : HasDerivAt (deriv g) (deriv (deriv g) t) t :=
    ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hF2 : HasDerivAt (deriv F) (deriv (deriv F) t) t :=
    ((hF.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hd2 : deriv (deriv (fun s ↦ g s * F s)) t =
      deriv (deriv g) t * F t + 2 * deriv g t * deriv F t + g t * deriv (deriv F) t :=
    (((hg2.fun_mul hF1).add (hg1.fun_mul hF2)).congr_of_eventuallyEq hev).congr_deriv (by ring)
      |>.deriv
  rw [hd1, hd2]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ by simp [h0, h1, h2]⟩
  have hF0 : F t = 0 := (mul_eq_zero.mp h0).resolve_left hg0
  rw [hF0, mul_zero, zero_add] at h1
  have hF1' : deriv F t = 0 := (mul_eq_zero.mp h1).resolve_left hg0
  rw [hF0, hF1', mul_zero, mul_zero, add_zero, zero_add] at h2
  exact ⟨hF0, hF1', (mul_eq_zero.mp h2).resolve_left hg0⟩

/-- Equivalence of the normal-plane regression edge of `mongeInvolute η ℓ` and the rectifying-plane
regression edge of `η`. -/
theorem isOnRegressionEdge_normalPlaneFamily_mongeInvolute_iff_rectifying
    {η : ℝ → ℝ³} {ℓ t : ℝ} {P : ℝ³}
    (hη : ContDiffAt ℝ 4 η t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv η s‖ = 1)
    (hκ : 0 < frenetCurvature η t) (htℓ : t ≠ ℓ) :
    IsOnRegressionEdge (normalPlaneFamily (mongeInvolute η ℓ)) P t ↔
      IsOnRegressionEdge (rectifyingPlaneFamily η) P t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hg_cd : ContDiffAt ℝ 2 (fun s ↦ (ℓ - s) * frenetCurvature η s) t :=
    (contDiffAt_const.sub contDiffAt_id).mul (contDiffAt_frenetCurvature (n := 2) hη hreg hacc)
  have hF_cd : ContDiffAt ℝ 2 (rectifyingPlaneFamily η P) t := by
    rw [funext (rectifyingPlaneFamily_def η P)]
    exact (contDiffAt_principalNormal (n := 2) hη hreg hacc).inner ℝ
      (contDiffAt_const.sub (hη.of_le (by norm_num)))
  have hev : normalPlaneFamily (mongeInvolute η ℓ) P =ᶠ[𝓝 t]
      fun s ↦ ((ℓ - s) * frenetCurvature η s) * rectifyingPlaneFamily η P s := by
    filter_upwards [hη.eventually (by simp), hunit] with s hηs hus
    exact normalPlaneFamily_mongeInvolute_eq P (hηs.of_le (by norm_num)) hus
  rw [isOnRegressionEdge_iff, isOnRegressionEdge_iff, hev.self_of_nhds, hev.deriv_eq,
    hev.deriv.deriv_eq]
  exact isOnRegressionEdge_mul_iff hg_cd hF_cd (mul_ne_zero (sub_ne_zero.mpr htℓ.symm) hκ.ne')

/-- **The pseudo-evolute is the evolute of any Monge involute**: for a $C^4$ unit-speed space
curve $\eta$ with $\kappa_\eta(t) > 0$, $t \neq \ell$, and
$\kappa'_\eta(t) \tau_\eta(t) - \kappa_\eta(t) \tau'_\eta(t) \neq 0$, a point $P \in \mathbb{R}^3$
lies on the regression edge of the normal planes of `mongeInvolute η ℓ` at $t$ if and only if
$P = \mathrm{pseudoEvolute}\,\eta\,t$. -/
theorem isOnRegressionEdge_normalPlaneFamily_mongeInvolute_iff
    {η : ℝ → ℝ³} {ℓ t : ℝ} {P : ℝ³}
    (hη : ContDiffAt ℝ 4 η t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv η s‖ = 1)
    (hκ : 0 < frenetCurvature η t) (htℓ : t ≠ ℓ)
    (hΔ : deriv (frenetCurvature η) t * frenetTorsion η t -
      frenetCurvature η t * deriv (frenetTorsion η) t ≠ 0) :
    IsOnRegressionEdge (normalPlaneFamily (mongeInvolute η ℓ)) P t ↔ P = pseudoEvolute η t :=
  (isOnRegressionEdge_normalPlaneFamily_mongeInvolute_iff_rectifying hη hunit hκ htℓ).trans
    (isOnRegressionEdge_rectifyingPlaneFamily_iff_eq_pseudoEvolute hη hunit hκ hΔ)

/-- **Osculating sphere characterization of the pseudo-evolute**: a sphere $S$ is the osculating
sphere of `mongeInvolute η ℓ` at $t$ if and only if $S$ is centered at `pseudoEvolute η t` with
radius `‖mongeInvolute η ℓ t - pseudoEvolute η t‖`. -/
theorem isOsculatingSphere_mongeInvolute_iff {η : ℝ → ℝ³} {ℓ t : ℝ}
    {S : EuclideanGeometry.Sphere ℝ³}
    (hη : ContDiffAt ℝ 4 η t) (hunit : ∀ᶠ s in 𝓝 t, ‖deriv η s‖ = 1)
    (hκ : 0 < frenetCurvature η t) (htℓ : t ≠ ℓ)
    (hΔ : deriv (frenetCurvature η) t * frenetTorsion η t -
      frenetCurvature η t * deriv (frenetTorsion η) t ≠ 0) :
    IsOsculatingSphere (mongeInvolute η ℓ) t S ↔
      S = ⟨pseudoEvolute η t, ‖mongeInvolute η ℓ t - pseudoEvolute η t‖⟩ := by
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκ
  have hξ_cd : ContDiffAt ℝ 3 (mongeInvolute η ℓ) t := by
    rw [funext (mongeInvolute_def η ℓ)]
    exact (hη.of_le (by norm_num)).add
      ((contDiffAt_const.sub contDiffAt_id).smul (contDiffAt_curveTangent (n := 3) hη hreg))
  let f : ℝ → ℝ := fun s ↦ ‖mongeInvolute η ℓ s - S.center‖ ^ 2
  have hev1 : deriv f =ᶠ[𝓝 t] fun s ↦ -2 * normalPlaneFamily (mongeInvolute η ℓ) S.center s := by
    filter_upwards [hξ_cd.eventually (by simp)] with s hs
    refine (((hs.differentiableAt (by norm_num)).hasDerivAt.sub_const S.center).norm_sq.congr_deriv
      ?_).deriv
    rw [normalPlaneFamily_def, real_inner_comm (deriv (mongeInvolute η ℓ) s),
      ← neg_sub (mongeInvolute η ℓ s) S.center, inner_neg_right]; ring
  have hev2 : deriv (deriv f) =ᶠ[𝓝 t]
      fun s ↦ -2 * deriv (normalPlaneFamily (mongeInvolute η ℓ) S.center) s := by
    filter_upwards [hev1.deriv] with s hs; rw [hs, deriv_const_mul_field]
  have hd3 : deriv (deriv (deriv f)) t =
      -2 * deriv (deriv (normalPlaneFamily (mongeInvolute η ℓ) S.center)) t := by
    rw [hev2.deriv.self_of_nhds, deriv_const_mul_field]
  have h2 : (-2 : ℝ) ≠ 0 := by norm_num
  rw [isOsculatingSphere_iff]
  change 0 ≤ S.radius ∧ ‖mongeInvolute η ℓ t - S.center‖ ^ 2 = S.radius ^ 2 ∧
      deriv f t = 0 ∧ deriv (deriv f) t = 0 ∧ deriv (deriv (deriv f)) t = 0 ↔ _
  rw [hev1.self_of_nhds, hev2.self_of_nhds, hd3]
  simp only [mul_eq_zero, h2, false_or]
  have hreg_iff : normalPlaneFamily (mongeInvolute η ℓ) S.center t = 0 ∧
      deriv (normalPlaneFamily (mongeInvolute η ℓ) S.center) t = 0 ∧
      deriv (deriv (normalPlaneFamily (mongeInvolute η ℓ) S.center)) t = 0 ↔
      S.center = pseudoEvolute η t := by
    rw [← isOnRegressionEdge_iff]
    exact isOnRegressionEdge_normalPlaneFamily_mongeInvolute_iff hη hunit hκ htℓ hΔ
  refine ⟨fun ⟨hR0, hsq, hF⟩ ↦ ?_,
    fun hS ↦ by subst hS; exact ⟨norm_nonneg _, rfl, hreg_iff.mpr rfl⟩⟩
  have hC : S.center = pseudoEvolute η t := hreg_iff.mp hF
  rw [hC] at hsq
  exact EuclideanGeometry.Sphere.ext hC ((sq_eq_sq₀ (norm_nonneg _) hR0).mp hsq).symm

end PseudoEvoluteOfMongeInvolute

end Papers.arxiv_2212_09716
