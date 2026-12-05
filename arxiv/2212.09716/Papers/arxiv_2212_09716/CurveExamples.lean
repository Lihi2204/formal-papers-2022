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

public import Papers.arxiv_2212_09716.Evolute
public import Papers.arxiv_2212_09716.PseudoEvolute

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Set.Card

/-!
# Concrete Space-Curve Examples for Evolutes and Pseudo-Evolutes

Formalization of the three concrete space-curve examples in Sections 3 and 4 of D. Fuchs,
I. Izmestiev, M. Raffaelli, G. Szewieczek, and S. Tabachnikov, *Differential geometry of space
curves: forgotten chapters* (`arXiv:2212.09716v1`, `evolutes8.tex`):

1. **Normal-plane cusp criterion**: Cramer solution
   `isOnRegressionEdge_normalPlaneFamily_iff_cramer` and determinant characterization
   `exists_isEnvelopeCusp_normalPlaneFamily_iff` via `normalPlaneCuspDet`.
2. **Closed $(1, 5)$-torus knot** (Section 3, `Torus.pdf`): `torusKnot15` ($2\pi$-periodic,
   smooth, $\kappa > 0$, $\tau > 0$) with strictly negative `normalPlaneCuspDet` and cusp-free
   evolute (`torusKnot15_evolute_cuspFree`).
3. **Elliptical helix** (Section 3, `FiguretwoR.pdf`): `ellipticalHelix` ($\kappa > 0$,
   $\tau > 0$ for $0 < b < a$, $c > 0$), closed-form `normalPlaneCuspDet`, exact $4$-element cusp
   set per turn for $c^2 < 3(a^2 - b^2)$, and $4$ non-cuspidal curvature-radius extrema.
4. **Closed saddle-circle curve** (Section 4, `closed.pdf`): `saddleCircle` ($2\pi$-periodic,
   smooth, $\kappa > 0$), closed forms for $\tau/\kappa$ and its first two arclength derivatives,
   $4$ escapes to infinity $\{0, \pi/2, \pi, 3\pi/2\}$ with no finite regression-edge point, and
   exact $12$-element pseudo-evolute cusp set in $[0, 2\pi)$.

## Main declarations

- `normalPlaneCuspDet`, `isOnRegressionEdge_normalPlaneFamily_iff_cramer`,
  `exists_isEnvelopeCusp_normalPlaneFamily_iff`.
- `torusKnot15`, `torusKnot15_periodic`, `contDiff_torusKnot15`,
  `frenetCurvature_torusKnot15_pos`, `frenetTorsion_torusKnot15_pos`,
  `normalPlaneCuspDet_torusKnot15_neg`, `torusKnot15_evolute_cuspFree`.
- `ellipticalHelix`, `contDiff_ellipticalHelix`, `frenetCurvature_ellipticalHelix_pos`,
  `frenetTorsion_ellipticalHelix_pos`, `normalPlaneCuspDet_ellipticalHelix`,
  `ellipticalHelix_cuspSet_eq`, `ellipticalHelix_cuspSet_ncard`,
  `ellipticalHelix_curvatureRadius_extrema_noncusp`.
- `saddleCircle`, `saddleCircle_periodic`, `contDiff_saddleCircle`,
  `frenetCurvature_saddleCircle_pos`, `frenetTorsion_div_frenetCurvature_saddleCircle`,
  `arclengthDeriv_torsion_div_curvature_saddleCircle`,
  `arclengthDeriv2_torsion_div_curvature_saddleCircle`,
  `saddleCircle_escapeSet_eq`, `saddleCircle_escapeSet_ncard`, `saddleCircle_escape_no_finite_edge`,
  `saddleCircle_cuspSet_eq`, `saddleCircle_cuspSet_ncard`,
  `saddleCircle_cuspSet_disjoint_escapeSet`.

## Source correspondence

- `evolutes8.tex`, Section 3 (`Torus.pdf`, `arXiv:2212.09716v1`):
  `torusKnot15` through `torusKnot15_evolute_cuspFree`.
- `evolutes8.tex`, Section 3 (`FiguretwoR.pdf`,
  `arXiv:2212.09716v1`): `ellipticalHelix` through
  `ellipticalHelix_curvatureRadius_extrema_noncusp`.
- `evolutes8.tex`, Section 4 (`closed.pdf`, `arXiv:2212.09716v1`):
  `saddleCircle` through `saddleCircle_cuspSet_disjoint_escapeSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_09716

open Filter InnerProductGeometry Set Topology WithLp
open scoped ContDiff EuclideanSpace Matrix Real RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 0: Coordinate, Derivative, and Trigonometric Helpers -/

section Helpers

private lemma inner_toLp_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp_vec3 (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_vec3]; ring

private lemma cross3_toLp_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    cross3 (toLp 2 ![a₀, a₁, a₂]) (toLp 2 ![b₀, b₁, b₂]) =
      toLp 2 ![a₁ * b₂ - a₂ * b₁, a₂ * b₀ - a₀ * b₂, a₀ * b₁ - a₁ * b₀] := by
  ext i; fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]

private lemma tripleProduct3_toLp_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℝ) :
    tripleProduct3 (toLp 2 ![a₀, a₁, a₂]) (toLp 2 ![b₀, b₁, b₂]) (toLp 2 ![c₀, c₁, c₂]) =
      a₀ * (b₁ * c₂ - b₂ * c₁) + a₁ * (b₂ * c₀ - b₀ * c₂) + a₂ * (b₀ * c₁ - b₁ * c₀) := by
  rw [tripleProduct3_def, cross3_toLp_vec3, inner_toLp_vec3]

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> assumption

private lemma contDiff_vec3 {f₀ f₁ f₂ : ℝ → ℝ}
    (h₀ : ContDiff ℝ ⊤ f₀) (h₁ : ContDiff ℝ ⊤ f₁) (h₂ : ContDiff ℝ ⊤ f₂) :
    ContDiff ℝ ⊤ (fun t ↦ (toLp 2 ![f₀ t, f₁ t, f₂ t] : ℝ³)) := by
  rw [contDiff_euclidean]; intro i; fin_cases i <;> assumption

private lemma hasDerivAt_cos_mul (k t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (k * s)) (-k * Real.sin (k * t)) t := by
  have hc := (Real.hasDerivAt_cos (k * t)).comp t ((hasDerivAt_id t).const_mul k)
  exact (show HasDerivAt (fun s ↦ Real.cos (k * s)) _ t from hc).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (k t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (k * s)) (k * Real.cos (k * t)) t := by
  have hs := (Real.hasDerivAt_sin (k * t)).comp t ((hasDerivAt_id t).const_mul k)
  exact (show HasDerivAt (fun s ↦ Real.sin (k * s)) _ t from hs).congr_deriv (by ring)

private lemma frenetCurvature_pos_of_sq_pos {γ : ℝ → ℝ³} {t : ℝ}
    (h1 : 0 < ‖deriv γ t‖ ^ 2)
    (h2 : 0 < ‖cross3 (deriv γ t) (deriv (deriv γ) t)‖ ^ 2) :
    0 < frenetCurvature γ t := by
  rw [frenetCurvature_eq_norm_cross3_div]
  have hcr : 0 < ‖cross3 (deriv γ t) (deriv (deriv γ) t)‖ := by
    nlinarith [norm_nonneg (cross3 (deriv γ t) (deriv (deriv γ) t))]
  exact div_pos hcr (pow_pos (by nlinarith [norm_nonneg (deriv γ t)]) 3)

private lemma frenetTorsion_pos_of_tripleProduct3_pos {γ : ℝ → ℝ³} {t : ℝ}
    (h3 : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t)
    (htp : 0 < tripleProduct3 (deriv γ t) (deriv^[2] γ t) (deriv^[3] γ t)) :
    0 < frenetTorsion γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [frenetTorsion_eq_tripleProduct3_div_norm_cross3_sq h3 hreg hacc]
  have hcr : cross3 (deriv γ t) (deriv (deriv γ) t) ≠ 0 := by
    rw [cross3_def]; exact (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  exact div_pos htp (pow_pos (norm_pos_iff.mpr hcr) 2)

private lemma cos_two_mul_eq_Ico_iff {c t : ℝ} (hc1 : -1 < c) (hc2 : c < 1) :
    (t ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.cos (2 * t) = c) ↔
      t = Real.arccos c / 2 ∨ t = Real.pi - Real.arccos c / 2 ∨
        t = Real.pi + Real.arccos c / 2 ∨ t = 2 * Real.pi - Real.arccos c / 2 := by
  have ha0 : 0 < Real.arccos c := Real.arccos_pos.mpr hc2
  have hapi : Real.arccos c < Real.pi := Real.arccos_lt_pi.mpr hc1
  nth_rw 1 [← Real.cos_arccos hc1.le hc2.le]
  rw [eq_comm, Real.cos_eq_cos_iff]
  constructor
  · rintro ⟨ht, ⟨k, hk | hk⟩⟩
    · have hk0 : (0 : ℤ) ≤ k := by
        by_contra h; have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        nlinarith [Real.pi_pos, ht.1]
      have hk1 : k ≤ 1 := by
        by_contra h; have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
        nlinarith [Real.pi_pos, ht.2]
      interval_cases k <;> push_cast at hk
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · have hk1 : (1 : ℤ) ≤ k := by
        by_contra h; have : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
        nlinarith [Real.pi_pos, ht.1]
      have hk2 : k ≤ 2 := by
        by_contra h; have : (3 : ℝ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
        nlinarith [Real.pi_pos, ht.2]
      interval_cases k <;> push_cast at hk
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨by linarith, by linarith⟩, ⟨0, Or.inl (by push_cast; ring)⟩⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨1, Or.inr (by push_cast; ring)⟩⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨1, Or.inl (by push_cast; ring)⟩⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨2, Or.inr (by push_cast; ring)⟩⟩

private lemma sin_two_mul_eq_zero_Ico_iff {t : ℝ} :
    (t ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.sin (2 * t) = 0) ↔
      t = 0 ∨ t = Real.pi / 2 ∨ t = Real.pi ∨ t = 3 * Real.pi / 2 := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨ht, ⟨n, hn⟩⟩
    have hn0 : (0 : ℤ) ≤ n := by
      by_contra h; have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      nlinarith [Real.pi_pos, ht.1]
    have hn3 : n ≤ 3 := by
      by_contra h; have : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
      nlinarith [Real.pi_pos, ht.2]
    interval_cases n <;> push_cast at hn
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨le_refl 0, by positivity [Real.pi_pos]⟩, ⟨0, by ring⟩⟩
    · exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ⟨1, by push_cast; ring⟩⟩
    · exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ⟨2, by push_cast; ring⟩⟩
    · exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ⟨3, by push_cast; ring⟩⟩

private lemma ncard_four {a b c d : ℝ} (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    ({a, b, c, d} : Set ℝ).ncard = 4 := by
  have hn1 : a ∉ ({b, c, d} : Set ℝ) := by
    simp only [mem_insert_iff, mem_singleton_iff]; rintro (rfl | rfl | rfl) <;> linarith
  have hn2 : b ∉ ({c, d} : Set ℝ) := by
    simp only [mem_insert_iff, mem_singleton_iff]; rintro (rfl | rfl) <;> linarith
  rw [Set.ncard_insert_of_notMem hn1, Set.ncard_insert_of_notMem hn2, Set.ncard_pair h3.ne]

end Helpers

/-! ### Section 1: General-Speed Normal-Plane Regression Edge and Cusp Characterization -/

section NormalPlaneCuspCriterion

/-- Normal-plane envelope cusp determinant for an arbitrary-speed $C^4$ curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ at $t \in \mathbb{R}$:
$D(t) = \|\gamma'\|^2 [\gamma'''', \gamma''', \gamma'] +
3 \langle \gamma', \gamma'' \rangle [\gamma'''', \gamma', \gamma''] -
(4 \langle \gamma', \gamma''' \rangle + 3 \|\gamma''\|^2) [\gamma', \gamma'', \gamma''']$. -/
noncomputable def normalPlaneCuspDet (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  ‖deriv γ t‖ ^ 2 * tripleProduct3 (deriv^[4] γ t) (deriv^[3] γ t) (deriv γ t) +
    3 * ⟪deriv γ t, deriv^[2] γ t⟫ *
      tripleProduct3 (deriv^[4] γ t) (deriv γ t) (deriv^[2] γ t) -
    (4 * ⟪deriv γ t, deriv^[3] γ t⟫ + 3 * ‖deriv^[2] γ t‖ ^ 2) *
      tripleProduct3 (deriv γ t) (deriv^[2] γ t) (deriv^[3] γ t)

lemma normalPlaneCuspDet_def (γ : ℝ → ℝ³) (t : ℝ) :
    normalPlaneCuspDet γ t =
      ‖deriv γ t‖ ^ 2 * tripleProduct3 (deriv^[4] γ t) (deriv^[3] γ t) (deriv γ t) +
        3 * ⟪deriv γ t, deriv^[2] γ t⟫ *
          tripleProduct3 (deriv^[4] γ t) (deriv γ t) (deriv^[2] γ t) -
        (4 * ⟪deriv γ t, deriv^[3] γ t⟫ + 3 * ‖deriv^[2] γ t‖ ^ 2) *
          tripleProduct3 (deriv γ t) (deriv^[2] γ t) (deriv^[3] γ t) := by rfl

private lemma cramer_expand_vec3 (u₁ u₂ u₃ w : ℝ³) :
    tripleProduct3 u₁ u₂ u₃ • w =
      ⟪u₁, w⟫ • cross3 u₂ u₃ + ⟪u₂, w⟫ • cross3 u₃ u₁ + ⟪u₃, w⟫ • cross3 u₁ u₂ := by
  ext i
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, tripleProduct3_def, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm, Matrix.vec3_dotProduct, cross3_apply_zero, cross3_apply_one,
      cross3_apply_two]
    ring

private lemma cramer_solve_vec3 {u₁ u₂ u₃ : ℝ³} (hdet : tripleProduct3 u₁ u₂ u₃ ≠ 0)
    (b₁ b₂ b₃ : ℝ) (w : ℝ³) :
    (⟪u₁, w⟫ = b₁ ∧ ⟪u₂, w⟫ = b₂ ∧ ⟪u₃, w⟫ = b₃) ↔
      w = (tripleProduct3 u₁ u₂ u₃)⁻¹ •
        (b₁ • cross3 u₂ u₃ + b₂ • cross3 u₃ u₁ + b₃ • cross3 u₁ u₂) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hexp := cramer_expand_vec3 u₁ u₂ u₃ w
    rw [h1, h2, h3] at hexp
    rw [← one_smul ℝ w, ← inv_mul_cancel₀ hdet, mul_smul, hexp]
  · rintro rfl
    have h123 : ⟪u₁, cross3 u₂ u₃⟫ = tripleProduct3 u₁ u₂ u₃ := (tripleProduct3_def u₁ u₂ u₃).symm
    have h231 : ⟪u₂, cross3 u₃ u₁⟫ = tripleProduct3 u₁ u₂ u₃ := by
      rw [← tripleProduct3_def, ← tripleProduct3_cyclic]
    have h312 : ⟪u₃, cross3 u₁ u₂⟫ = tripleProduct3 u₁ u₂ u₃ := by
      rw [← tripleProduct3_def, tripleProduct3_cyclic]
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [real_inner_smul_right, inner_add_right, h123, h231, h312, inner_cross3_self,
        inner_self_cross3, mul_zero, add_zero, zero_add]
      rw [mul_comm _ (tripleProduct3 u₁ u₂ u₃), inv_mul_cancel_left₀ hdet]

/-- **General-speed Cramer characterization of the normal-plane regression edge**: for a $C^3$
curve $\gamma$ at $t$ with $[\gamma'(t), \gamma''(t), \gamma'''(t)] \neq 0$, a point $P \in
\mathbb{R}^3$ lies on the regression edge of `normalPlaneFamily γ` at $t$ if and only if
$P = \gamma(t) + [\gamma', \gamma'', \gamma''']^{-1} (\|\gamma'\|^2 (\gamma''' \times \gamma') +
3 \langle \gamma', \gamma'' \rangle (\gamma' \times \gamma''))$. -/
theorem isOnRegressionEdge_normalPlaneFamily_iff_cramer {γ : ℝ → ℝ³} {P : ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t)
    (hdet : tripleProduct3 (deriv γ t) (deriv^[2] γ t) (deriv^[3] γ t) ≠ 0) :
    IsOnRegressionEdge (normalPlaneFamily γ) P t ↔
      P = γ t + (tripleProduct3 (deriv γ t) (deriv^[2] γ t) (deriv^[3] γ t))⁻¹ •
        (‖deriv γ t‖ ^ 2 • cross3 (deriv^[3] γ t) (deriv γ t) +
          (3 * ⟪deriv γ t, deriv^[2] γ t⟫) • cross3 (deriv γ t) (deriv^[2] γ t)) := by
  rw [isOnRegressionEdge_iff, normalPlaneFamily_def,
    deriv_normalPlaneFamily P (hγ.of_le (by norm_num)),
    deriv2_normalPlaneFamily P hγ, sub_eq_zero, sub_eq_zero]
  change (⟪deriv γ t, P - γ t⟫ = 0 ∧ ⟪deriv^[2] γ t, P - γ t⟫ = ‖deriv γ t‖ ^ 2 ∧
      ⟪deriv^[3] γ t, P - γ t⟫ = 3 * ⟪deriv^[2] γ t, deriv γ t⟫) ↔ _
  have h12 : ⟪deriv^[2] γ t, deriv γ t⟫ = ⟪deriv γ t, deriv^[2] γ t⟫ := real_inner_comm _ _
  rw [h12, cramer_solve_vec3 hdet 0 (‖deriv γ t‖ ^ 2) (3 * ⟪deriv γ t, deriv^[2] γ t⟫) (P - γ t)]
  simp only [zero_smul, zero_add, sub_eq_iff_eq_add', add_comm (γ t)]

/-- **General-speed normal-plane envelope cusp characterization**: for a $C^4$ curve $\gamma$ at
$t$ with $[\gamma'(t), \gamma''(t), \gamma'''(t)] \neq 0$, there exists $P \in \mathbb{R}^3$
forming an envelope cusp of `normalPlaneFamily γ` at $t$ if and only if
`normalPlaneCuspDet γ t = 0`. -/
theorem exists_isEnvelopeCusp_normalPlaneFamily_iff {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 4 γ t)
    (hdet : tripleProduct3 (deriv γ t) (deriv^[2] γ t) (deriv^[3] γ t) ≠ 0) :
    (∃ P : ℝ³, IsEnvelopeCusp (normalPlaneFamily γ) P t) ↔ normalPlaneCuspDet γ t = 0 := by
  have h3 : ContDiffAt ℝ 3 γ t := hγ.of_le (by norm_num)
  let P₀ : ℝ³ := γ t + (tripleProduct3 (deriv γ t) (deriv^[2] γ t) (deriv^[3] γ t))⁻¹ •
    (‖deriv γ t‖ ^ 2 • cross3 (deriv^[3] γ t) (deriv γ t) +
      (3 * ⟪deriv γ t, deriv^[2] γ t⟫) • cross3 (deriv γ t) (deriv^[2] γ t))
  have hF3_eq : deriv (deriv (deriv (normalPlaneFamily γ P₀))) t *
      tripleProduct3 (deriv γ t) (deriv^[2] γ t) (deriv^[3] γ t) = normalPlaneCuspDet γ t := by
    rw [deriv3_normalPlaneFamily P₀ hγ, normalPlaneCuspDet_def]
    change (⟪deriv^[4] γ t, P₀ - γ t⟫ - 4 * ⟪deriv^[3] γ t, deriv γ t⟫ -
      3 * ‖deriv^[2] γ t‖ ^ 2) * _ = _
    dsimp only [P₀]
    rw [add_sub_cancel_left, real_inner_smul_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, ← tripleProduct3_def, ← tripleProduct3_def,
      real_inner_comm (deriv^[3] γ t) (deriv γ t)]
    field_simp [hdet]; ring
  have hF3_iff : deriv (deriv (deriv (normalPlaneFamily γ P₀))) t = 0 ↔
      normalPlaneCuspDet γ t = 0 := by
    rw [← hF3_eq, mul_eq_zero]; simp only [hdet, or_false]
  constructor
  · rintro ⟨P, hP⟩
    rw [isEnvelopeCusp_iff] at hP
    have hPeq : P = P₀ := (isOnRegressionEdge_normalPlaneFamily_iff_cramer h3 hdet).mp
      (isOnRegressionEdge_iff.mpr ⟨hP.1, hP.2.1, hP.2.2.1⟩)
    rw [← hF3_iff, ← hPeq]; exact hP.2.2.2
  · intro h0
    have hreg := isOnRegressionEdge_iff.mp
      ((isOnRegressionEdge_normalPlaneFamily_iff_cramer h3 hdet).mpr (rfl : P₀ = _))
    exact ⟨P₀, isEnvelopeCusp_iff.mpr ⟨hreg.1, hreg.2.1, hreg.2.2, hF3_iff.mpr h0⟩⟩

end NormalPlaneCuspCriterion

/-! ### Section 2: Example 1 — Closed $(1, 5)$-Torus Knot with Cusp-Free Evolute -/

section TorusKnot15

/-- The $(1, 5)$-torus knot on the torus of major radius $1$ and minor radius $3/20$:
$\gamma(t) = ((1 + \frac{3}{20} \cos 5t) \cos t, (1 + \frac{3}{20} \cos 5t) \sin t,
-\frac{3}{20} \sin 5t)$. -/
noncomputable def torusKnot15 (t : ℝ) : ℝ³ :=
  toLp 2 ![(1 + (3 / 20 : ℝ) * Real.cos (5 * t)) * Real.cos t,
    (1 + (3 / 20 : ℝ) * Real.cos (5 * t)) * Real.sin t,
    -(3 / 20 : ℝ) * Real.sin (5 * t)]

lemma torusKnot15_def (t : ℝ) :
    torusKnot15 t = toLp 2 ![(1 + (3 / 20 : ℝ) * Real.cos (5 * t)) * Real.cos t,
      (1 + (3 / 20 : ℝ) * Real.cos (5 * t)) * Real.sin t,
      -(3 / 20 : ℝ) * Real.sin (5 * t)] := by rfl

@[simp, grind =] lemma torusKnot15_apply_zero (t : ℝ) :
    (torusKnot15 t).ofLp 0 = (1 + (3 / 20 : ℝ) * Real.cos (5 * t)) * Real.cos t := by rfl
@[simp, grind =] lemma torusKnot15_apply_one (t : ℝ) :
    (torusKnot15 t).ofLp 1 = (1 + (3 / 20 : ℝ) * Real.cos (5 * t)) * Real.sin t := by rfl
@[simp, grind =] lemma torusKnot15_apply_two (t : ℝ) :
    (torusKnot15 t).ofLp 2 = -(3 / 20 : ℝ) * Real.sin (5 * t) := by rfl

/-- The $(1, 5)$-torus knot is $2\pi$-periodic. -/
theorem torusKnot15_periodic : Function.Periodic torusKnot15 (2 * Real.pi) := by
  intro t; rw [torusKnot15_def, torusKnot15_def]
  have h5 : 5 * (t + 2 * Real.pi) = 5 * t + ((5 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [h5, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The $(1, 5)$-torus knot is $C^\infty$ smooth everywhere. -/
theorem contDiff_torusKnot15 : ContDiff ℝ ⊤ torusKnot15 := by
  rw [funext torusKnot15_def]
  have hr : ContDiff ℝ ⊤ (fun t ↦ 1 + (3 / 20 : ℝ) * Real.cos (5 * t)) :=
    contDiff_const.add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  exact contDiff_vec3 (hr.mul Real.contDiff_cos) (hr.mul Real.contDiff_sin)
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

private noncomputable def rotZ (t : ℝ) (p : ℝ³) : ℝ³ :=
  toLp 2 ![Real.cos t * p.ofLp 0 - Real.sin t * p.ofLp 1,
    Real.sin t * p.ofLp 0 + Real.cos t * p.ofLp 1, p.ofLp 2]

private lemma inner_rotZ (t : ℝ) (p q : ℝ³) : ⟪rotZ t p, rotZ t q⟫ = ⟪p, q⟫ := by
  rw [rotZ, rotZ, inner_toLp_vec3, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm, Matrix.vec3_dotProduct]
  linear_combination (p.ofLp 0 * q.ofLp 0 + p.ofLp 1 * q.ofLp 1) * Real.sin_sq_add_cos_sq t

private lemma norm_sq_rotZ (t : ℝ) (p : ℝ³) : ‖rotZ t p‖ ^ 2 = ‖p‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_rotZ]

private lemma cross3_rotZ (t : ℝ) (p q : ℝ³) :
    cross3 (rotZ t p) (rotZ t q) = rotZ t (cross3 p q) := by
  rw [rotZ, rotZ, rotZ, cross3_toLp_vec3]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cross3_apply_zero, cross3_apply_one, cross3_apply_two,
      Matrix.cons_val_zero]; ring
  · simp only [Fin.mk_one, Fin.isValue, cross3_apply_zero, cross3_apply_one, cross3_apply_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, cross3_apply_zero, cross3_apply_one, cross3_apply_two,
      Matrix.cons_val]
    linear_combination (p.ofLp 0 * q.ofLp 1 - p.ofLp 1 * q.ofLp 0) * Real.sin_sq_add_cos_sq t

private lemma tripleProduct3_rotZ (t : ℝ) (p q r : ℝ³) :
    tripleProduct3 (rotZ t p) (rotZ t q) (rotZ t r) = tripleProduct3 p q r := by
  rw [tripleProduct3_def, cross3_rotZ, inner_rotZ, ← tripleProduct3_def]

private lemma deriv_rotZ {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    deriv (fun s ↦ rotZ s (toLp 2 ![f₀ s, f₁ s, f₂ s])) t =
      rotZ t (toLp 2 ![a₀ - f₁ t, a₁ + f₀ t, a₂]) := by
  have h0' : HasDerivAt (fun s ↦ Real.cos s * f₀ s - Real.sin s * f₁ s)
      (Real.cos t * (a₀ - f₁ t) - Real.sin t * (a₁ + f₀ t)) t :=
    (((Real.hasDerivAt_cos t).mul h₀).sub ((Real.hasDerivAt_sin t).mul h₁)).congr_deriv (by ring)
  have h1' : HasDerivAt (fun s ↦ Real.sin s * f₀ s + Real.cos s * f₁ s)
      (Real.sin t * (a₀ - f₁ t) + Real.cos t * (a₁ + f₀ t)) t :=
    (((Real.hasDerivAt_sin t).mul h₀).add ((Real.hasDerivAt_cos t).mul h₁)).congr_deriv (by ring)
  simpa [rotZ] using (hasDerivAt_vec3 h0' h1' h₂).deriv

private noncomputable def tkV1 (t : ℝ) : ℝ³ :=
  toLp 2 ![-(3 / 4 : ℝ) * Real.sin (5 * t), 1 + (3 / 20 : ℝ) * Real.cos (5 * t),
    -(3 / 4 : ℝ) * Real.cos (5 * t)]
private noncomputable def tkV2 (t : ℝ) : ℝ³ :=
  toLp 2 ![-1 - (39 / 10 : ℝ) * Real.cos (5 * t), -(3 / 2 : ℝ) * Real.sin (5 * t),
    (15 / 4 : ℝ) * Real.sin (5 * t)]
private noncomputable def tkV3 (t : ℝ) : ℝ³ :=
  toLp 2 ![21 * Real.sin (5 * t), -1 - (57 / 5 : ℝ) * Real.cos (5 * t),
    (75 / 4 : ℝ) * Real.cos (5 * t)]
private noncomputable def tkV4 (t : ℝ) : ℝ³ :=
  toLp 2 ![1 + (582 / 5 : ℝ) * Real.cos (5 * t), 78 * Real.sin (5 * t),
    -(375 / 4 : ℝ) * Real.sin (5 * t)]

private lemma deriv1_torusKnot15 (t : ℝ) : deriv torusKnot15 t = rotZ t (tkV1 t) := by
  rw [show torusKnot15 = fun s ↦ rotZ s
      (toLp 2 ![1 + (3 / 20 : ℝ) * Real.cos (5 * s), 0, -(3 / 20 : ℝ) * Real.sin (5 * s)]) by
    ext s i; fin_cases i <;> simp [torusKnot15_def, rotZ] <;> ring]
  refine (deriv_rotZ
    ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_cos_mul 5 t).const_mul (3 / 20)))
    (hasDerivAt_const t (0 : ℝ)) ((hasDerivAt_sin_mul 5 t).const_mul (-(3 / 20)))).trans ?_
  congr 1; ext i; fin_cases i <;> simp [tkV1] <;> ring

private lemma deriv2_torusKnot15 (t : ℝ) : deriv^[2] torusKnot15 t = rotZ t (tkV2 t) := by
  change deriv (deriv torusKnot15) t = _; rw [funext deriv1_torusKnot15]
  refine (deriv_rotZ ((hasDerivAt_sin_mul 5 t).const_mul (-(3 / 4)))
    ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_cos_mul 5 t).const_mul (3 / 20)))
    ((hasDerivAt_cos_mul 5 t).const_mul (-(3 / 4)))).trans ?_
  congr 1; ext i; fin_cases i <;> simp [tkV2] <;> ring

private lemma deriv3_torusKnot15 (t : ℝ) : deriv^[3] torusKnot15 t = rotZ t (tkV3 t) := by
  change deriv (deriv^[2] torusKnot15) t = _; rw [funext deriv2_torusKnot15]
  refine (deriv_rotZ
    ((hasDerivAt_const t (-1 : ℝ)).sub ((hasDerivAt_cos_mul 5 t).const_mul (39 / 10)))
    ((hasDerivAt_sin_mul 5 t).const_mul (-(3 / 2)))
    ((hasDerivAt_sin_mul 5 t).const_mul (15 / 4))).trans ?_
  congr 1; ext i; fin_cases i <;> simp [tkV3] <;> ring

private lemma deriv4_torusKnot15 (t : ℝ) : deriv^[4] torusKnot15 t = rotZ t (tkV4 t) := by
  change deriv (deriv^[3] torusKnot15) t = _; rw [funext deriv3_torusKnot15]
  refine (deriv_rotZ ((hasDerivAt_sin_mul 5 t).const_mul 21)
    ((hasDerivAt_const t (-1 : ℝ)).sub ((hasDerivAt_cos_mul 5 t).const_mul (57 / 5)))
    ((hasDerivAt_cos_mul 5 t).const_mul (75 / 4))).trans ?_
  congr 1; ext i; fin_cases i <;> simp [tkV4] <;> ring

private lemma norm_sq_deriv_torusKnot15 (t : ℝ) :
    ‖deriv torusKnot15 t‖ ^ 2 =
      25 / 16 + (3 / 10) * Real.cos (5 * t) + (9 / 400) * Real.cos (5 * t) ^ 2 := by
  rw [deriv1_torusKnot15, norm_sq_rotZ, tkV1, norm_sq_toLp_vec3]
  linear_combination (9 / 16 : ℝ) * Real.sin_sq_add_cos_sq (5 * t)

private lemma norm_sq_cross3_torusKnot15 (t : ℝ) :
    ‖cross3 (deriv torusKnot15 t) (deriv (deriv torusKnot15) t)‖ ^ 2 =
      6781 / 256 + (1377 / 80) * Real.cos (5 * t) + (9963 / 6400) * Real.cos (5 * t) ^ 2 +
        (27 / 2000) * Real.cos (5 * t) ^ 3 - (243 / 20000) * Real.cos (5 * t) ^ 4 := by
  change ‖cross3 (deriv torusKnot15 t) (deriv^[2] torusKnot15 t)‖ ^ 2 = _
  rw [deriv1_torusKnot15, deriv2_torusKnot15, cross3_rotZ, norm_sq_rotZ, tkV1, tkV2,
    cross3_toLp_vec3, norm_sq_toLp_vec3]
  set u := Real.cos (5 * t); set v := Real.sin (5 * t)
  have hs2 : v ^ 2 = 1 - u ^ 2 := Real.sin_sq (5 * t)
  have hs4 : v ^ 4 = (1 - u ^ 2) ^ 2 := by rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hs2]
  ring_nf; rw [hs2, hs4]; ring

private lemma tripleProduct3_torusKnot15_pos (t : ℝ) :
    0 < tripleProduct3 (deriv torusKnot15 t) (deriv^[2] torusKnot15 t)
      (deriv^[3] torusKnot15 t) := by
  have heq : tripleProduct3 (deriv torusKnot15 t) (deriv^[2] torusKnot15 t)
      (deriv^[3] torusKnot15 t) =
      1215 / 16 - (153 / 32) * Real.cos (5 * t) - (459 / 40) * Real.cos (5 * t) ^ 2 +
        (81 / 200) * Real.cos (5 * t) ^ 3 := by
    rw [deriv1_torusKnot15, deriv2_torusKnot15, deriv3_torusKnot15, tripleProduct3_rotZ,
      tkV1, tkV2, tkV3, tripleProduct3_toLp_vec3]
    set u := Real.cos (5 * t); set v := Real.sin (5 * t)
    have hs2 : v ^ 2 = 1 - u ^ 2 := Real.sin_sq (5 * t)
    ring_nf; rw [hs2]; ring
  rw [heq]
  have hsq : Real.cos (5 * t) ^ 2 ≤ 1 := by
    nlinarith [Real.neg_one_le_cos (5 * t), Real.cos_le_one (5 * t)]
  nlinarith [Real.neg_one_le_cos (5 * t), Real.cos_le_one (5 * t)]

/-- The $(1, 5)$-torus knot has strictly positive Frenet curvature everywhere. -/
theorem frenetCurvature_torusKnot15_pos (t : ℝ) : 0 < frenetCurvature torusKnot15 t := by
  have hlo := Real.neg_one_le_cos (5 * t); have hhi := Real.cos_le_one (5 * t)
  have hsq : Real.cos (5 * t) ^ 2 ≤ 1 := by nlinarith
  have h4 : Real.cos (5 * t) ^ 4 ≤ 1 := by nlinarith
  refine frenetCurvature_pos_of_sq_pos ?_ ?_
  · rw [norm_sq_deriv_torusKnot15]; nlinarith [sq_nonneg (Real.cos (5 * t))]
  · rw [norm_sq_cross3_torusKnot15]
    nlinarith [sq_nonneg (Real.cos (5 * t)), sq_nonneg (Real.cos (5 * t) ^ 2)]

/-- The $(1, 5)$-torus knot has strictly positive Frenet torsion everywhere. -/
theorem frenetTorsion_torusKnot15_pos (t : ℝ) : 0 < frenetTorsion torusKnot15 t :=
  frenetTorsion_pos_of_tripleProduct3_pos ((contDiff_torusKnot15.contDiffAt).of_le le_top)
    (frenetCurvature_torusKnot15_pos t) (tripleProduct3_torusKnot15_pos t)

/-- Closed-form normal-plane cusp determinant of the $(1, 5)$-torus knot, showing $D(t) < 0$
everywhere. -/
theorem normalPlaneCuspDet_torusKnot15_neg (t : ℝ) :
    normalPlaneCuspDet torusKnot15 t =
      -(240165 / 128 : ℝ) + (14337 / 8 : ℝ) * Real.cos (5 * t) -
        (24057 / 160 : ℝ) * Real.cos (5 * t) ^ 2 ∧
      normalPlaneCuspDet torusKnot15 t < 0 := by
  have hdet_eq : normalPlaneCuspDet torusKnot15 t =
      -(240165 / 128 : ℝ) + (14337 / 8 : ℝ) * Real.cos (5 * t) -
        (24057 / 160 : ℝ) * Real.cos (5 * t) ^ 2 := by
    rw [normalPlaneCuspDet_def, deriv1_torusKnot15, deriv2_torusKnot15, deriv3_torusKnot15,
      deriv4_torusKnot15, norm_sq_rotZ, norm_sq_rotZ, inner_rotZ, inner_rotZ, tripleProduct3_rotZ,
      tripleProduct3_rotZ, tripleProduct3_rotZ, tkV1, tkV2, tkV3, tkV4, norm_sq_toLp_vec3,
      norm_sq_toLp_vec3, inner_toLp_vec3, inner_toLp_vec3, tripleProduct3_toLp_vec3,
      tripleProduct3_toLp_vec3, tripleProduct3_toLp_vec3]
    set u := Real.cos (5 * t); set v := Real.sin (5 * t)
    have hs2 : v ^ 2 = 1 - u ^ 2 := Real.sin_sq (5 * t)
    have hs4 : v ^ 4 = (1 - u ^ 2) ^ 2 := by rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hs2]
    ring_nf; rw [hs2, hs4]; ring
  exact ⟨hdet_eq, by
    rw [hdet_eq]; nlinarith [Real.cos_le_one (5 * t), sq_nonneg (Real.cos (5 * t))]⟩

/-- **Example 1: the evolute of the $(1, 5)$-torus knot has no cusps**: no point
$P \in \mathbb{R}^3$ forms an envelope cusp of `normalPlaneFamily torusKnot15` at any $t$. -/
theorem torusKnot15_evolute_cuspFree (t : ℝ) (P : ℝ³) :
    ¬ IsEnvelopeCusp (normalPlaneFamily torusKnot15) P t := by
  intro hcusp
  have h0 := (exists_isEnvelopeCusp_normalPlaneFamily_iff
    ((contDiff_torusKnot15.contDiffAt).of_le le_top)
    (tripleProduct3_torusKnot15_pos t).ne').mp ⟨P, hcusp⟩
  linarith [(normalPlaneCuspDet_torusKnot15_neg t).2]

end TorusKnot15

/-! ### Section 3: Example 2 — Elliptical Helix $(a \cos t, b \sin t, c t)$ -/

section EllipticalHelix

/-- The **elliptical helix** $\gamma(t) = (a \cos t, b \sin t, c t)$. -/
noncomputable def ellipticalHelix (a b c t : ℝ) : ℝ³ :=
  toLp 2 ![a * Real.cos t, b * Real.sin t, c * t]

lemma ellipticalHelix_def (a b c t : ℝ) :
    ellipticalHelix a b c t = toLp 2 ![a * Real.cos t, b * Real.sin t, c * t] := by rfl

@[simp, grind =] lemma ellipticalHelix_apply_zero (a b c t : ℝ) :
    (ellipticalHelix a b c t).ofLp 0 = a * Real.cos t := by rfl
@[simp, grind =] lemma ellipticalHelix_apply_one (a b c t : ℝ) :
    (ellipticalHelix a b c t).ofLp 1 = b * Real.sin t := by rfl
@[simp, grind =] lemma ellipticalHelix_apply_two (a b c t : ℝ) :
    (ellipticalHelix a b c t).ofLp 2 = c * t := by rfl

/-- The elliptical helix is $C^\infty$ smooth everywhere. -/
theorem contDiff_ellipticalHelix (a b c : ℝ) : ContDiff ℝ ⊤ (ellipticalHelix a b c) := by
  rw [funext (ellipticalHelix_def a b c)]
  exact contDiff_vec3 (contDiff_const.mul Real.contDiff_cos)
    (contDiff_const.mul Real.contDiff_sin) (contDiff_const.mul contDiff_id)

private lemma deriv1_ellipticalHelix (a b c t : ℝ) :
    deriv (ellipticalHelix a b c) t = toLp 2 ![-a * Real.sin t, b * Real.cos t, c] := by
  rw [funext (ellipticalHelix_def a b c)]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_cos t).const_mul a).congr_deriv (by ring))
    (((Real.hasDerivAt_sin t).const_mul b).congr_deriv (by ring))
    (((hasDerivAt_id t).const_mul c).congr_deriv (by ring))).deriv

private lemma deriv2_ellipticalHelix (a b c t : ℝ) :
    deriv^[2] (ellipticalHelix a b c) t = toLp 2 ![-a * Real.cos t, -b * Real.sin t, 0] := by
  change deriv (deriv (ellipticalHelix a b c)) t = _; rw [funext (deriv1_ellipticalHelix a b c)]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_sin t).const_mul (-a)).congr_deriv (by ring))
    (((Real.hasDerivAt_cos t).const_mul b).congr_deriv (by ring)) (hasDerivAt_const t c)).deriv

private lemma deriv3_ellipticalHelix (a b c t : ℝ) :
    deriv^[3] (ellipticalHelix a b c) t = toLp 2 ![a * Real.sin t, -b * Real.cos t, 0] := by
  change deriv (deriv^[2] (ellipticalHelix a b c)) t = _; rw [funext (deriv2_ellipticalHelix a b c)]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_cos t).const_mul (-a)).congr_deriv (by ring))
    (((Real.hasDerivAt_sin t).const_mul (-b)).congr_deriv (by ring)) (hasDerivAt_const t 0)).deriv

private lemma deriv4_ellipticalHelix (a b c t : ℝ) :
    deriv^[4] (ellipticalHelix a b c) t = toLp 2 ![a * Real.cos t, b * Real.sin t, 0] := by
  change deriv (deriv^[3] (ellipticalHelix a b c)) t = _; rw [funext (deriv3_ellipticalHelix a b c)]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_sin t).const_mul a).congr_deriv (by ring))
    (((Real.hasDerivAt_cos t).const_mul (-b)).congr_deriv (by ring)) (hasDerivAt_const t 0)).deriv

private lemma norm_sq_deriv_ellipticalHelix (a b c t : ℝ) :
    ‖deriv (ellipticalHelix a b c) t‖ ^ 2 =
      a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2 + c ^ 2 := by
  rw [deriv1_ellipticalHelix, norm_sq_toLp_vec3]; ring

private lemma norm_sq_cross3_ellipticalHelix (a b c t : ℝ) :
    ‖cross3 (deriv (ellipticalHelix a b c) t) (deriv (deriv (ellipticalHelix a b c)) t)‖ ^ 2 =
      b ^ 2 * c ^ 2 * Real.sin t ^ 2 + a ^ 2 * c ^ 2 * Real.cos t ^ 2 + a ^ 2 * b ^ 2 := by
  change ‖cross3 (deriv (ellipticalHelix a b c) t) (deriv^[2] (ellipticalHelix a b c) t)‖ ^ 2 = _
  rw [deriv1_ellipticalHelix, deriv2_ellipticalHelix, cross3_toLp_vec3, norm_sq_toLp_vec3]
  linear_combination a ^ 2 * b ^ 2 * (by rw [Real.sin_sq_add_cos_sq t, one_pow] :
    (Real.sin t ^ 2 + Real.cos t ^ 2) ^ 2 = 1)

private lemma tripleProduct3_ellipticalHelix (a b c t : ℝ) :
    tripleProduct3 (deriv (ellipticalHelix a b c) t) (deriv^[2] (ellipticalHelix a b c) t)
      (deriv^[3] (ellipticalHelix a b c) t) = a * b * c := by
  rw [deriv1_ellipticalHelix, deriv2_ellipticalHelix, deriv3_ellipticalHelix,
    tripleProduct3_toLp_vec3]
  linear_combination a * b * c * Real.sin_sq_add_cos_sq t

private lemma eh_v_pos {a b c : ℝ} (hc : 0 < c) (t : ℝ) :
    0 < a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a * Real.sin t), sq_nonneg (b * Real.cos t), sq_pos_of_pos hc]

private lemma eh_w_pos {a b c : ℝ} (hb : 0 < b) (hba : b < a) (t : ℝ) :
    0 < b ^ 2 * c ^ 2 * Real.sin t ^ 2 + a ^ 2 * c ^ 2 * Real.cos t ^ 2 + a ^ 2 * b ^ 2 := by
  have ha : 0 < a := lt_trans hb hba
  nlinarith [sq_nonneg (b * c * Real.sin t), sq_nonneg (a * c * Real.cos t),
    (by positivity : 0 < a ^ 2 * b ^ 2)]

/-- For $0 < b < a$ and $c > 0$, the elliptical helix has strictly positive Frenet curvature
everywhere. -/
theorem frenetCurvature_ellipticalHelix_pos {a b c : ℝ} (hb : 0 < b) (hba : b < a) (hc : 0 < c)
    (t : ℝ) : 0 < frenetCurvature (ellipticalHelix a b c) t :=
  frenetCurvature_pos_of_sq_pos
    (by rw [norm_sq_deriv_ellipticalHelix]; exact eh_v_pos hc t)
    (by rw [norm_sq_cross3_ellipticalHelix]; exact eh_w_pos hb hba t)

/-- For $0 < b < a$ and $c > 0$, the elliptical helix has strictly positive Frenet torsion
everywhere. -/
theorem frenetTorsion_ellipticalHelix_pos {a b c : ℝ} (hb : 0 < b) (hba : b < a) (hc : 0 < c)
    (t : ℝ) : 0 < frenetTorsion (ellipticalHelix a b c) t := by
  have ha : 0 < a := lt_trans hb hba
  exact frenetTorsion_pos_of_tripleProduct3_pos
    (((contDiff_ellipticalHelix a b c).contDiffAt).of_le le_top)
    (frenetCurvature_ellipticalHelix_pos hb hba hc t)
    (by rw [tripleProduct3_ellipticalHelix]; positivity)

/-- Closed-form normal-plane cusp determinant of the elliptical helix:
$D(t) = a b c (-3 (a^2 - b^2) \cos(2t) - c^2)$. -/
theorem normalPlaneCuspDet_ellipticalHelix (a b c t : ℝ) :
    normalPlaneCuspDet (ellipticalHelix a b c) t =
      a * b * c * (-3 * (a ^ 2 - b ^ 2) * Real.cos (2 * t) - c ^ 2) := by
  rw [normalPlaneCuspDet_def, deriv1_ellipticalHelix, deriv2_ellipticalHelix,
    deriv3_ellipticalHelix, deriv4_ellipticalHelix, norm_sq_toLp_vec3, norm_sq_toLp_vec3,
    inner_toLp_vec3, inner_toLp_vec3, tripleProduct3_toLp_vec3, tripleProduct3_toLp_vec3,
    tripleProduct3_toLp_vec3]
  set u := Real.cos t; set v := Real.sin t
  have hs2 : v ^ 2 = 1 - u ^ 2 := Real.sin_sq t
  have hs4 : v ^ 4 = (1 - u ^ 2) ^ 2 := by rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hs2]
  rw [Real.cos_two_mul t]; ring_nf; rw [hs2, hs4]; ring

private lemma ellipticalHelix_exists_cusp_iff {a b c t : ℝ} (hb : 0 < b) (hba : b < a)
    (hc : 0 < c) :
    (∃ P : ℝ³, IsEnvelopeCusp (normalPlaneFamily (ellipticalHelix a b c)) P t) ↔
      Real.cos (2 * t) = -(c ^ 2) / (3 * (a ^ 2 - b ^ 2)) := by
  have ha : 0 < a := lt_trans hb hba
  have hdet : tripleProduct3 (deriv (ellipticalHelix a b c) t)
      (deriv^[2] (ellipticalHelix a b c) t) (deriv^[3] (ellipticalHelix a b c) t) ≠ 0 := by
    rw [tripleProduct3_ellipticalHelix]; positivity
  rw [exists_isEnvelopeCusp_normalPlaneFamily_iff
      (((contDiff_ellipticalHelix a b c).contDiffAt).of_le le_top) hdet,
    normalPlaneCuspDet_ellipticalHelix, mul_eq_zero]
  have habc : a * b * c ≠ 0 := by positivity
  simp only [habc, false_or, eq_div_iff (by nlinarith : 3 * (a ^ 2 - b ^ 2) ≠ 0)]
  constructor <;> intro h <;> linarith

/-- **Example 2 (exact 4 cusps per turn)**: when $0 < b < a$, $c > 0$, and
$c^2 < 3 (a^2 - b^2)$, the set of cusp parameters in $[0, 2\pi)$ for `ellipticalHelix a b c` is
precisely $\{\theta_0, \pi - \theta_0, \pi + \theta_0, 2\pi - \theta_0\}$ where
$\theta_0 = \frac{1}{2} \arccos(-c^2 / (3(a^2 - b^2))) \in (\pi/4, \pi/2)$. -/
theorem ellipticalHelix_cuspSet_eq {a b c : ℝ} (hb : 0 < b) (hba : b < a) (hc : 0 < c)
    (hcond : c ^ 2 < 3 * (a ^ 2 - b ^ 2)) :
    let θ₀ : ℝ := Real.arccos (-(c ^ 2) / (3 * (a ^ 2 - b ^ 2))) / 2
    {t ∈ Set.Ico 0 (2 * Real.pi) |
      ∃ P : ℝ³, IsEnvelopeCusp (normalPlaneFamily (ellipticalHelix a b c)) P t} =
      {θ₀, Real.pi - θ₀, Real.pi + θ₀, 2 * Real.pi - θ₀} := by
  intro θ₀
  have hden : 0 < 3 * (a ^ 2 - b ^ 2) := by nlinarith
  have hr_neg : -(c ^ 2) / (3 * (a ^ 2 - b ^ 2)) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hc)) hden
  have hr_gt : -1 < -(c ^ 2) / (3 * (a ^ 2 - b ^ 2)) := by rw [lt_div_iff₀ hden]; linarith
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    ellipticalHelix_exists_cusp_iff hb hba hc]
  exact cos_two_mul_eq_Ico_iff hr_gt (lt_trans hr_neg zero_lt_one)

/-- The elliptical helix evolute has **exactly $4$ cusps per turn** when $0 < b < a$, $c > 0$,
and $c^2 < 3 (a^2 - b^2)$. -/
theorem ellipticalHelix_cuspSet_ncard {a b c : ℝ} (hb : 0 < b) (hba : b < a) (hc : 0 < c)
    (hcond : c ^ 2 < 3 * (a ^ 2 - b ^ 2)) :
    {t ∈ Set.Ico 0 (2 * Real.pi) |
      ∃ P : ℝ³, IsEnvelopeCusp (normalPlaneFamily (ellipticalHelix a b c)) P t}.ncard = 4 := by
  rw [ellipticalHelix_cuspSet_eq hb hba hc hcond]
  have hden : 0 < 3 * (a ^ 2 - b ^ 2) := by nlinarith
  have hr_neg : -(c ^ 2) / (3 * (a ^ 2 - b ^ 2)) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hc)) hden
  have hr_gt : -1 < -(c ^ 2) / (3 * (a ^ 2 - b ^ 2)) := by rw [lt_div_iff₀ hden]; linarith
  have hθ_lo := Real.pi_div_two_lt_arccos.mpr hr_neg
  have hθ_hi := Real.arccos_lt_pi.mpr hr_gt
  exact ncard_four (by linarith) (by linarith) (by linarith)

/-- **Example 2 (4 non-cuspidal extrema of curvature radius)**: for $0 < b < a$, $c > 0$, and
$c^2 < 3(a^2 - b^2)$, at each of $t \in \{0, \pi/2, \pi, 3\pi/2\}$ the curvature radius of
`ellipticalHelix a b c` has vanishing derivative ($r'(t) = 0$) and the evolute has no cusp. -/
theorem ellipticalHelix_curvatureRadius_extrema_noncusp {a b c : ℝ} (hb : 0 < b) (hba : b < a)
    (hc : 0 < c) (hcond : c ^ 2 < 3 * (a ^ 2 - b ^ 2))
    {t : ℝ} (ht : t ∈ ({0, Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ)) :
    deriv (curvatureRadius (ellipticalHelix a b c)) t = 0 ∧
      ∀ P : ℝ³, ¬ IsEnvelopeCusp (normalPlaneFamily (ellipticalHelix a b c)) P t := by
  let v : ℝ → ℝ := fun s ↦ a ^ 2 * Real.sin s ^ 2 + b ^ 2 * Real.cos s ^ 2 + c ^ 2
  let w : ℝ → ℝ := fun s ↦
    b ^ 2 * c ^ 2 * Real.sin s ^ 2 + a ^ 2 * c ^ 2 * Real.cos s ^ 2 + a ^ 2 * b ^ 2
  have hr_eq : curvatureRadius (ellipticalHelix a b c) =
      fun s ↦ Real.sqrt (v s) ^ 3 / Real.sqrt (w s) := by
    ext s
    rw [curvatureRadius_def, frenetCurvature_eq_norm_cross3_div, inv_div,
      ← Real.sqrt_sq (norm_nonneg (deriv (ellipticalHelix a b c) s)),
      norm_sq_deriv_ellipticalHelix,
      ← Real.sqrt_sq (norm_nonneg (cross3 (deriv (ellipticalHelix a b c) s) _)),
      norm_sq_cross3_ellipticalHelix]
  have hsin2t : Real.sin (2 * t) = 0 :=
    (sin_two_mul_eq_zero_Ico_iff.mpr (by simpa [mem_insert_iff, mem_singleton_iff] using ht)).2
  have hdr : deriv (curvatureRadius (ellipticalHelix a b c)) t = 0 := by
    have hv_has : HasDerivAt v ((a ^ 2 - b ^ 2) * Real.sin (2 * t)) t :=
      (((((Real.hasDerivAt_sin t).pow 2).const_mul (a ^ 2)).add
        (((Real.hasDerivAt_cos t).pow 2).const_mul (b ^ 2))).add_const (c ^ 2)).congr_deriv
        (by rw [Real.sin_two_mul]; ring)
    have hw_has : HasDerivAt w (-(a ^ 2 - b ^ 2) * c ^ 2 * Real.sin (2 * t)) t :=
      (((((Real.hasDerivAt_sin t).pow 2).const_mul (b ^ 2 * c ^ 2)).add
        (((Real.hasDerivAt_cos t).pow 2).const_mul (a ^ 2 * c ^ 2))).add_const
        (a ^ 2 * b ^ 2)).congr_deriv (by rw [Real.sin_two_mul]; ring)
    have hq_has : HasDerivAt (fun s ↦ Real.sqrt (v s) ^ 3 / Real.sqrt (w s)) 0 t :=
      (((hv_has.sqrt (eh_v_pos hc t).ne').pow 3).div
        (hw_has.sqrt (eh_w_pos hb hba t).ne')
        (Real.sqrt_pos.mpr (eh_w_pos hb hba t)).ne').congr_deriv (by simp [hsin2t])
    rw [hr_eq]; exact hq_has.deriv
  refine ⟨hdr, fun P hcusp ↦ ?_⟩
  have hcos := (ellipticalHelix_exists_cusp_iff hb hba hc).mp ⟨P, hcusp⟩
  have hcos2t : Real.cos (2 * t) = 1 ∨ Real.cos (2 * t) = -1 := by
    have h1 := Real.sin_sq_add_cos_sq (2 * t); rw [hsin2t] at h1
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : Real.cos (2 * t) ^ 2 = 1 ^ 2)
  rw [eq_div_iff (by nlinarith : 3 * (a ^ 2 - b ^ 2) ≠ 0)] at hcos
  rcases hcos2t with hc2 | hc2 <;> rw [hc2] at hcos <;> nlinarith [sq_pos_of_pos hc]

end EllipticalHelix

/-! ### Section 4: Example 3 — Closed Saddle-Circle Curve $(\cos t, \sin t, \frac{1}{2}\sin(2t))$ -/

section SaddleCircle

/-- The closed saddle-circle curve $\gamma(t) = (\cos t, \sin t, \frac{1}{2}\sin(2t))$. -/
noncomputable def saddleCircle (t : ℝ) : ℝ³ :=
  toLp 2 ![Real.cos t, Real.sin t, (1 / 2 : ℝ) * Real.sin (2 * t)]

lemma saddleCircle_def (t : ℝ) :
    saddleCircle t = toLp 2 ![Real.cos t, Real.sin t, (1 / 2 : ℝ) * Real.sin (2 * t)] := by rfl

@[simp, grind =] lemma saddleCircle_apply_zero (t : ℝ) :
    (saddleCircle t).ofLp 0 = Real.cos t := by rfl
@[simp, grind =] lemma saddleCircle_apply_one (t : ℝ) :
    (saddleCircle t).ofLp 1 = Real.sin t := by rfl
@[simp, grind =] lemma saddleCircle_apply_two (t : ℝ) :
    (saddleCircle t).ofLp 2 = (1 / 2 : ℝ) * Real.sin (2 * t) := by rfl

/-- The saddle-circle curve is $2\pi$-periodic. -/
theorem saddleCircle_periodic : Function.Periodic saddleCircle (2 * Real.pi) := by
  intro t; rw [saddleCircle_def, saddleCircle_def]
  have h2 : 2 * (t + 2 * Real.pi) = 2 * t + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi, h2, Real.sin_add_nat_mul_two_pi]

/-- The saddle-circle curve is $C^\infty$ smooth everywhere. -/
theorem contDiff_saddleCircle : ContDiff ℝ ⊤ saddleCircle := by
  rw [funext saddleCircle_def]
  exact contDiff_vec3 Real.contDiff_cos Real.contDiff_sin
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

private lemma deriv1_saddleCircle (t : ℝ) :
    deriv saddleCircle t = toLp 2 ![-Real.sin t, Real.cos t, Real.cos (2 * t)] := by
  rw [funext saddleCircle_def]
  exact (hasDerivAt_vec3 (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
    (((hasDerivAt_sin_mul 2 t).const_mul (1 / 2)).congr_deriv (by ring))).deriv

private lemma deriv2_saddleCircle (t : ℝ) :
    deriv^[2] saddleCircle t = toLp 2 ![-Real.cos t, -Real.sin t, -2 * Real.sin (2 * t)] := by
  change deriv (deriv saddleCircle) t = _; rw [funext deriv1_saddleCircle]
  exact (hasDerivAt_vec3 (Real.hasDerivAt_sin t).neg (Real.hasDerivAt_cos t)
    (hasDerivAt_cos_mul 2 t)).deriv

private lemma deriv3_saddleCircle (t : ℝ) :
    deriv^[3] saddleCircle t = toLp 2 ![Real.sin t, -Real.cos t, -4 * Real.cos (2 * t)] := by
  change deriv (deriv^[2] saddleCircle) t = _; rw [funext deriv2_saddleCircle]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_cos t).neg).congr_deriv (by ring))
    (Real.hasDerivAt_sin t).neg
    (((hasDerivAt_sin_mul 2 t).const_mul (-2)).congr_deriv (by ring))).deriv

private lemma norm_sq_deriv_saddleCircle (t : ℝ) :
    ‖deriv saddleCircle t‖ ^ 2 = 1 + Real.cos (2 * t) ^ 2 := by
  rw [deriv1_saddleCircle, norm_sq_toLp_vec3]; linear_combination Real.sin_sq_add_cos_sq t

private lemma norm_sq_cross3_saddleCircle (t : ℝ) :
    ‖cross3 (deriv saddleCircle t) (deriv (deriv saddleCircle) t)‖ ^ 2 =
      5 - 3 * Real.cos (2 * t) ^ 2 := by
  change ‖cross3 (deriv saddleCircle t) (deriv^[2] saddleCircle t)‖ ^ 2 = _
  rw [deriv1_saddleCircle, deriv2_saddleCircle, cross3_toLp_vec3, norm_sq_toLp_vec3]
  set c := Real.cos t; set s := Real.sin t; set w := Real.cos (2 * t); set sw := Real.sin (2 * t)
  have hs1 : s ^ 2 = 1 - c ^ 2 := Real.sin_sq t
  have hs4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs1]
  have hsw : sw ^ 2 = 1 - w ^ 2 := Real.sin_sq (2 * t)
  ring_nf; rw [hs1, hs4, hsw]; ring

private lemma tripleProduct3_saddleCircle (t : ℝ) :
    tripleProduct3 (deriv saddleCircle t) (deriv^[2] saddleCircle t) (deriv^[3] saddleCircle t) =
      -3 * Real.cos (2 * t) := by
  rw [deriv1_saddleCircle, deriv2_saddleCircle, deriv3_saddleCircle, tripleProduct3_toLp_vec3]
  linear_combination (-3 * Real.cos (2 * t)) * Real.sin_sq_add_cos_sq t

private lemma sc_one_add_sq_pos (t : ℝ) : 0 < 1 + Real.cos (2 * t) ^ 2 := by positivity
private lemma sc_five_sub_three_sq_pos (t : ℝ) : 0 < 5 - 3 * Real.cos (2 * t) ^ 2 := by
  nlinarith [Real.neg_one_le_cos (2 * t), Real.cos_le_one (2 * t)]

/-- The saddle-circle curve has strictly positive Frenet curvature everywhere. -/
theorem frenetCurvature_saddleCircle_pos (t : ℝ) : 0 < frenetCurvature saddleCircle t :=
  frenetCurvature_pos_of_sq_pos
    (by rw [norm_sq_deriv_saddleCircle]; exact sc_one_add_sq_pos t)
    (by rw [norm_sq_cross3_saddleCircle]; exact sc_five_sub_three_sq_pos t)

/-- Exact closed form for the torsion-to-curvature ratio of `saddleCircle`:
$\frac{\tau}{\kappa}(t) = -3 \cos(2t) \left(\frac{\sqrt{1 + \cos(2t)^2}}{\sqrt{5 - 3\cos(2t)^2}}
\right)^3$. -/
theorem frenetTorsion_div_frenetCurvature_saddleCircle (t : ℝ) :
    frenetTorsion saddleCircle t / frenetCurvature saddleCircle t =
      -3 * Real.cos (2 * t) *
        (Real.sqrt (1 + Real.cos (2 * t) ^ 2) / Real.sqrt (5 - 3 * Real.cos (2 * t) ^ 2)) ^ 3 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (frenetCurvature_saddleCircle_pos t)
  rw [frenetTorsion_eq_tripleProduct3_div_norm_cross3_sq
      ((contDiff_saddleCircle.contDiffAt).of_le le_top) hreg hacc,
    frenetCurvature_eq_norm_cross3_div]
  have hnorm : ‖deriv saddleCircle t‖ = Real.sqrt (1 + Real.cos (2 * t) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_deriv_saddleCircle]
  have hcr : ‖cross3 (deriv saddleCircle t) (deriv (deriv saddleCircle) t)‖ =
      Real.sqrt (5 - 3 * Real.cos (2 * t) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_cross3_saddleCircle]
  have htp : tripleProduct3 (deriv saddleCircle t) (deriv (deriv saddleCircle) t)
      (deriv (deriv (deriv saddleCircle)) t) = -3 * Real.cos (2 * t) :=
    tripleProduct3_saddleCircle t
  have hs1 := (Real.sqrt_pos.mpr (sc_one_add_sq_pos t)).ne'
  have hs2 := (Real.sqrt_pos.mpr (sc_five_sub_three_sq_pos t)).ne'
  rw [htp, hnorm, hcr, div_pow]; field_simp [hs1, hs2]

/-- Exact first arclength derivative of $\tau/\kappa$ for `saddleCircle`:
$\frac{1}{\|\gamma'(t)\|} \left(\frac{\tau}{\kappa}\right)'(t) =
\frac{6 \sin(2t) (5 + 26 \cos^2(2t) - 3 \cos^4(2t))}{(5 - 3 \cos^2(2t))^{5/2}}$. -/
theorem arclengthDeriv_torsion_div_curvature_saddleCircle (t : ℝ) :
    deriv (fun s ↦ frenetTorsion saddleCircle s / frenetCurvature saddleCircle s) t /
        ‖deriv saddleCircle t‖ =
      6 * Real.sin (2 * t) *
        (5 + 26 * Real.cos (2 * t) ^ 2 - 3 * Real.cos (2 * t) ^ 4) /
        Real.sqrt (5 - 3 * Real.cos (2 * t) ^ 2) ^ 5 := by
  rw [show (fun s ↦ frenetTorsion saddleCircle s / frenetCurvature saddleCircle s) = fun s ↦
      -3 * Real.cos (2 * s) *
        (Real.sqrt (1 + Real.cos (2 * s) ^ 2) / Real.sqrt (5 - 3 * Real.cos (2 * s) ^ 2)) ^ 3
    from funext frenetTorsion_div_frenetCurvature_saddleCircle]
  set w := Real.cos (2 * t); set sw := Real.sin (2 * t)
  set sa := Real.sqrt (1 + w ^ 2); set sb := Real.sqrt (5 - 3 * w ^ 2)
  have ha_pos := sc_one_add_sq_pos t; have hb_pos := sc_five_sub_three_sq_pos t
  have hsa0 : sa ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
  have hsb0 : sb ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
  have hw_has : HasDerivAt (fun s ↦ Real.cos (2 * s)) (-2 * sw) t := hasDerivAt_cos_mul 2 t
  have ha_has : HasDerivAt (fun s ↦ 1 + Real.cos (2 * s) ^ 2) (-4 * sw * w) t :=
    ((hasDerivAt_const t (1 : ℝ)).add (hw_has.pow 2)).congr_deriv (by ring)
  have hb_has : HasDerivAt (fun s ↦ 5 - 3 * Real.cos (2 * s) ^ 2) (12 * sw * w) t :=
    ((hasDerivAt_const t (5 : ℝ)).sub ((hw_has.pow 2).const_mul 3)).congr_deriv (by ring)
  have hfull : HasDerivAt (fun s ↦ -3 * Real.cos (2 * s) *
      (Real.sqrt (1 + Real.cos (2 * s) ^ 2) / Real.sqrt (5 - 3 * Real.cos (2 * s) ^ 2)) ^ 3)
      ((-3 * (-2 * sw)) * (sa / sb) ^ 3 + (-3 * w) * (3 * (sa / sb) ^ 2 *
        (((-4 * sw * w) / (2 * sa) * sb - sa * ((12 * sw * w) / (2 * sb))) / sb ^ 2))) t := by
    refine ((hw_has.const_mul (-3)).mul
      (((ha_has.sqrt ha_pos.ne').div (hb_has.sqrt hb_pos.ne') hsb0).pow 3)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Pi.div_apply, Pi.pow_apply]
    dsimp only [sa, sb, w, sw]
  rw [hfull.deriv, show ‖deriv saddleCircle t‖ = sa by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_deriv_saddleCircle]]
  field_simp [hsa0, hsb0]
  rw [Real.sq_sqrt ha_pos.le, Real.sq_sqrt hb_pos.le]; ring

/-- Exact second arclength derivative of $\tau/\kappa$ for `saddleCircle`:
$\frac{1}{\|\gamma'(t)\|} \left(\frac{1}{\|\gamma'\|} \left(\frac{\tau}{\kappa}\right)'\right)'(t)
= \frac{24 \cos(2t) (45 \cos^4(2t) + 138 \cos^2(2t) - 155)}
{\sqrt{1 + \cos^2(2t)} \, \sqrt{5 - 3 \cos^2(2t)}^7}$. -/
theorem arclengthDeriv2_torsion_div_curvature_saddleCircle (t : ℝ) :
    deriv (fun s ↦ deriv (fun u ↦ frenetTorsion saddleCircle u / frenetCurvature saddleCircle u) s /
        ‖deriv saddleCircle s‖) t / ‖deriv saddleCircle t‖ =
      24 * Real.cos (2 * t) *
        (45 * Real.cos (2 * t) ^ 4 + 138 * Real.cos (2 * t) ^ 2 - 155) /
        (Real.sqrt (1 + Real.cos (2 * t) ^ 2) * Real.sqrt (5 - 3 * Real.cos (2 * t) ^ 2) ^ 7) := by
  rw [show (fun s ↦ deriv (fun u ↦ frenetTorsion saddleCircle u /
        frenetCurvature saddleCircle u) s / ‖deriv saddleCircle s‖) = fun s ↦
      6 * Real.sin (2 * s) * (5 + 26 * Real.cos (2 * s) ^ 2 - 3 * Real.cos (2 * s) ^ 4) /
        Real.sqrt (5 - 3 * Real.cos (2 * s) ^ 2) ^ 5
    from funext arclengthDeriv_torsion_div_curvature_saddleCircle]
  set w := Real.cos (2 * t); set sw := Real.sin (2 * t)
  set sa := Real.sqrt (1 + w ^ 2); set sb := Real.sqrt (5 - 3 * w ^ 2)
  have ha_pos := sc_one_add_sq_pos t; have hb_pos := sc_five_sub_three_sq_pos t
  have hsa0 : sa ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
  have hsb0 : sb ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
  have hw_has : HasDerivAt (fun s ↦ Real.cos (2 * s)) (-2 * sw) t := hasDerivAt_cos_mul 2 t
  have hsw_has : HasDerivAt (fun s ↦ Real.sin (2 * s)) (2 * w) t := hasDerivAt_sin_mul 2 t
  have hpoly_has : HasDerivAt (fun s ↦ 5 + 26 * Real.cos (2 * s) ^ 2 - 3 * Real.cos (2 * s) ^ 4)
      (-104 * sw * w + 24 * sw * w ^ 3) t :=
    (((hasDerivAt_const t (5 : ℝ)).add ((hw_has.pow 2).const_mul 26)).sub
      ((hw_has.pow 4).const_mul 3)).congr_deriv (by ring)
  have hb_has : HasDerivAt (fun s ↦ 5 - 3 * Real.cos (2 * s) ^ 2) (12 * sw * w) t :=
    ((hasDerivAt_const t (5 : ℝ)).sub ((hw_has.pow 2).const_mul 3)).congr_deriv (by ring)
  have hfull : HasDerivAt (fun s ↦ 6 * Real.sin (2 * s) *
        (5 + 26 * Real.cos (2 * s) ^ 2 - 3 * Real.cos (2 * s) ^ 4) /
        Real.sqrt (5 - 3 * Real.cos (2 * s) ^ 2) ^ 5)
      (((6 * (2 * w) * (5 + 26 * w ^ 2 - 3 * w ^ 4) +
          6 * sw * (-104 * sw * w + 24 * sw * w ^ 3)) * sb ^ 5 -
        6 * sw * (5 + 26 * w ^ 2 - 3 * w ^ 4) * (5 * sb ^ 4 * (12 * sw * w / (2 * sb)))) /
        (sb ^ 5) ^ 2) t := by
    refine (((hsw_has.const_mul 6).mul hpoly_has).div
      ((hb_has.sqrt hb_pos.ne').pow 5) (pow_ne_zero 5 hsb0)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Pi.mul_apply, Pi.pow_apply]
    dsimp only [sa, sb, w, sw]
  rw [hfull.deriv, show ‖deriv saddleCircle t‖ = sa by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_deriv_saddleCircle]]
  have hsw2 : sw ^ 2 = 1 - w ^ 2 := Real.sin_sq (2 * t)
  field_simp [hsa0, hsb0]
  rw [Real.sq_sqrt hb_pos.le, hsw2]; ring

private lemma deriv_ratio_saddleCircle_eq_zero_iff (t : ℝ) :
    deriv (fun s ↦ frenetTorsion saddleCircle s / frenetCurvature saddleCircle s) t = 0 ↔
      Real.sin (2 * t) = 0 := by
  have hnorm : 0 < ‖deriv saddleCircle t‖ := by
    have h1 : 0 < ‖deriv saddleCircle t‖ ^ 2 := by
      rw [norm_sq_deriv_saddleCircle]; exact sc_one_add_sq_pos t
    nlinarith [norm_nonneg (deriv saddleCircle t)]
  have hden := pow_pos (Real.sqrt_pos.mpr (sc_five_sub_three_sq_pos t)) 5
  have hp : 0 < 5 + 26 * Real.cos (2 * t) ^ 2 - 3 * Real.cos (2 * t) ^ 4 := by
    have hsq : Real.cos (2 * t) ^ 2 ≤ 1 := by
      nlinarith [Real.neg_one_le_cos (2 * t), Real.cos_le_one (2 * t)]
    nlinarith [sq_nonneg (Real.cos (2 * t))]
  rw [show (deriv (fun s ↦ frenetTorsion saddleCircle s / frenetCurvature saddleCircle s) t = 0) ↔
      (deriv (fun s ↦ frenetTorsion saddleCircle s / frenetCurvature saddleCircle s) t /
        ‖deriv saddleCircle t‖ = 0) by rw [div_eq_zero_iff]; simp [hnorm.ne'],
    arclengthDeriv_torsion_div_curvature_saddleCircle, div_eq_zero_iff]
  simp only [hden.ne', or_false, mul_eq_zero, hp.ne', OfNat.ofNat_ne_zero, false_or]

/-- **Example 3 (4 escapes to infinity)**: the set of parameter values in $[0, 2\pi)$ where
$(\tau/\kappa)'(t) = 0$ for `saddleCircle` is precisely $\{0, \pi/2, \pi, 3\pi/2\}$. -/
theorem saddleCircle_escapeSet_eq :
    {t ∈ Set.Ico 0 (2 * Real.pi) |
      deriv (fun s ↦ frenetTorsion saddleCircle s / frenetCurvature saddleCircle s) t = 0} =
      {0, Real.pi / 2, Real.pi, 3 * Real.pi / 2} := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    deriv_ratio_saddleCircle_eq_zero_iff]
  exact sin_two_mul_eq_zero_Ico_iff

/-- The pseudo-evolute of `saddleCircle` escapes to infinity **exactly $4$ times** on
$[0, 2\pi)$. -/
theorem saddleCircle_escapeSet_ncard :
    {t ∈ Set.Ico 0 (2 * Real.pi) |
      deriv (fun s ↦ frenetTorsion saddleCircle s / frenetCurvature saddleCircle s) t = 0}.ncard =
      4 := by
  rw [saddleCircle_escapeSet_eq]
  exact ncard_four (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])

/-- At each of the $4$ escape parameters $t \in \{0, \pi/2, \pi, 3\pi/2\}$, no point
$P \in \mathbb{R}^3$ lies on the regression edge of `rectifyingPlaneFamily saddleCircle`. -/
theorem saddleCircle_escape_no_finite_edge {t : ℝ}
    (ht : t ∈ ({0, Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ)) (P : ℝ³) :
    ¬ IsOnRegressionEdge (rectifyingPlaneFamily saddleCircle) P t := by
  intro hP
  have hκ := frenetCurvature_saddleCircle_pos t
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have h3 : ContDiffAt ℝ 3 saddleCircle t := (contDiff_saddleCircle.contDiffAt).of_le le_top
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hsin2t : Real.sin (2 * t) = 0 :=
    (sin_two_mul_eq_zero_Ico_iff.mpr (by simpa [mem_insert_iff, mem_singleton_iff] using ht)).2
  have hw0 : HasDerivAt (fun s ↦ Real.cos (2 * s)) 0 t :=
    (hasDerivAt_cos_mul 2 t).congr_deriv (by simp [hsin2t])
  have ha0 : HasDerivAt (fun s ↦ 1 + Real.cos (2 * s) ^ 2) 0 t :=
    ((hasDerivAt_const t (1 : ℝ)).add (hw0.pow 2)).congr_deriv (by ring)
  have hb0 : HasDerivAt (fun s ↦ 5 - 3 * Real.cos (2 * s) ^ 2) 0 t :=
    ((hasDerivAt_const t (5 : ℝ)).sub ((hw0.pow 2).const_mul 3)).congr_deriv (by ring)
  have hsa0 : HasDerivAt (fun s ↦ Real.sqrt (1 + Real.cos (2 * s) ^ 2)) 0 t :=
    (ha0.sqrt (sc_one_add_sq_pos t).ne').congr_deriv (by simp)
  have hsb0 : HasDerivAt (fun s ↦ Real.sqrt (5 - 3 * Real.cos (2 * s) ^ 2)) 0 t :=
    (hb0.sqrt (sc_five_sub_three_sq_pos t).ne').congr_deriv (by simp)
  have hv_has : HasDerivAt (fun s ↦ ‖deriv saddleCircle s‖) 0 t := by
    rwa [show (fun s ↦ Real.sqrt (1 + Real.cos (2 * s) ^ 2)) = fun s ↦ ‖deriv saddleCircle s‖ by
      ext s; rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_deriv_saddleCircle]] at hsa0
  have hκ_has : HasDerivAt (frenetCurvature saddleCircle) 0 t := by
    have h : HasDerivAt (fun s ↦ Real.sqrt (5 - 3 * Real.cos (2 * s) ^ 2) /
        Real.sqrt (1 + Real.cos (2 * s) ^ 2) ^ 3) 0 t :=
      (hsb0.div (hsa0.pow 3)
        (pow_ne_zero 3 (Real.sqrt_pos.mpr (sc_one_add_sq_pos t)).ne')).congr_deriv (by simp)
    rwa [show (fun s ↦ Real.sqrt (5 - 3 * Real.cos (2 * s) ^ 2) /
        Real.sqrt (1 + Real.cos (2 * s) ^ 2) ^ 3) = frenetCurvature saddleCircle by
      ext s; rw [frenetCurvature_eq_norm_cross3_div, ← Real.sqrt_sq (norm_nonneg _),
        norm_sq_cross3_saddleCircle, ← Real.sqrt_sq (norm_nonneg (deriv saddleCircle s)),
        norm_sq_deriv_saddleCircle]] at h
  have hτ_has : HasDerivAt (frenetTorsion saddleCircle) 0 t := by
    have h : HasDerivAt (fun s ↦ -3 * Real.cos (2 * s) / (5 - 3 * Real.cos (2 * s) ^ 2)) 0 t :=
      ((hw0.const_mul (-3)).div hb0 (sc_five_sub_three_sq_pos t).ne').congr_deriv (by simp)
    rwa [show (fun s ↦ -3 * Real.cos (2 * s) / (5 - 3 * Real.cos (2 * s) ^ 2)) =
        frenetTorsion saddleCircle by
      ext s
      obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (frenetCurvature_saddleCircle_pos s)
      rw [frenetTorsion_eq_tripleProduct3_div_norm_cross3_sq
          ((contDiff_saddleCircle.contDiffAt).of_le le_top) hregs haccs,
        show tripleProduct3 (deriv saddleCircle s) (deriv (deriv saddleCircle) s)
          (deriv (deriv (deriv saddleCircle)) s) = -3 * Real.cos (2 * s) from
          tripleProduct3_saddleCircle s, norm_sq_cross3_saddleCircle]] at h
  have hev_d1 : deriv (rectifyingPlaneFamily saddleCircle P) =ᶠ[𝓝 t] fun s ↦
      ‖deriv saddleCircle s‖ * ⟪-frenetCurvature saddleCircle s • curveTangent saddleCircle s +
        frenetTorsion saddleCircle s • curveBinormal saddleCircle s, P - saddleCircle s⟫ := by
    filter_upwards with s
    obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (frenetCurvature_saddleCircle_pos s)
    exact (hasDerivAt_rectifyingPlaneFamily P
      ((contDiff_saddleCircle.contDiffAt).of_le le_top) hregs haccs).deriv
  have hvec_has :=
    ((hκ_has.fun_neg.smul (hasDerivAt_curveTangent (h3.of_le (by norm_num)) hreg)).add
      (hτ_has.smul (hasDerivAt_curveBinormal h3 hreg hacc))).congr_deriv
    (by simp only [zero_smul, neg_zero, add_zero] : _ =
      -frenetCurvature saddleCircle t • ((‖deriv saddleCircle t‖ * frenetCurvature saddleCircle t) •
          principalNormal saddleCircle t) +
        frenetTorsion saddleCircle t • (-(‖deriv saddleCircle t‖ * frenetTorsion saddleCircle t) •
          principalNormal saddleCircle t))
  have hprod_has := hv_has.mul
    (hvec_has.inner ℝ ((h3.differentiableAt (by norm_num)).hasDerivAt.const_sub P))
  rw [isOnRegressionEdge_iff, rectifyingPlaneFamily_def,
    (hasDerivAt_rectifyingPlaneFamily P h3 hreg hacc).deriv,
    (hprod_has.congr_of_eventuallyEq hev_d1).deriv] at hP
  rcases hP with ⟨h0, _, h2⟩
  rw [zero_mul, zero_add, mul_eq_zero] at h2
  have h2' := h2.resolve_left (norm_ne_zero_iff.mpr hreg)
  have hneg : -deriv saddleCircle t = -(‖deriv saddleCircle t‖ • curveTangent saddleCircle t) := by
    rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]
  rw [hneg] at h2'
  simp only [Pi.add_apply, Pi.smul_apply', inner_add_left, real_inner_smul_left, h0, mul_zero,
    add_zero, inner_neg_right, inner_smul_right, hf.inner_t_t, hf.inner_b_t, mul_one] at h2'
  nlinarith [norm_pos_iff.mpr hreg, hκ]

private noncomputable def scX0 : ℝ := (-69 + Real.sqrt 11736) / 45
private noncomputable def scAlpha : ℝ := Real.arccos (Real.sqrt scX0) / 2

private lemma scX0_mem_Ioo : scX0 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hlo : 69 < Real.sqrt 11736 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 11736 < 114 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by dsimp [scX0]; linarith, by dsimp [scX0]; linarith⟩

private lemma sc_poly2_eq_zero_iff {y : ℝ} (hy0 : 0 ≤ y) :
    45 * y ^ 2 + 138 * y - 155 = 0 ↔ y = scX0 := by
  have hx0 : 45 * scX0 ^ 2 + 138 * scX0 - 155 = 0 := by
    dsimp [scX0]; linear_combination (1 / 45 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11736)
  constructor
  · intro h
    rcases mul_eq_zero.mp (by linarith : 45 * (y - scX0) * (y + scX0 + 138 / 45) = 0) with h1 | h2
    · linarith
    · linarith [scX0_mem_Ioo.1]
  · rintro rfl; exact hx0

private lemma scAlpha_mem_Ioo : scAlpha ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) := by
  have hs0 := Real.sqrt_pos.mpr scX0_mem_Ioo.1
  have hs1 : Real.sqrt scX0 < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by linarith [scX0_mem_Ioo.2])
  exact ⟨by dsimp [scAlpha]; linarith [Real.arccos_pos.mpr hs1],
    by dsimp [scAlpha]; linarith [Real.arccos_lt_pi_div_two.mpr hs0]⟩

private lemma arclengthDeriv2_saddleCircle_eq_zero_iff (t : ℝ) :
    deriv (fun s ↦ deriv (fun u ↦ frenetTorsion saddleCircle u / frenetCurvature saddleCircle u) s /
        ‖deriv saddleCircle s‖) t = 0 ↔
      Real.cos (2 * t) = 0 ∨ Real.cos (2 * t) = Real.sqrt scX0 ∨
        Real.cos (2 * t) = -Real.sqrt scX0 := by
  have hnorm : 0 < ‖deriv saddleCircle t‖ := by
    have h1 : 0 < ‖deriv saddleCircle t‖ ^ 2 := by
      rw [norm_sq_deriv_saddleCircle]; exact sc_one_add_sq_pos t
    nlinarith [norm_nonneg (deriv saddleCircle t)]
  have hden := mul_pos (Real.sqrt_pos.mpr (sc_one_add_sq_pos t))
    (pow_pos (Real.sqrt_pos.mpr (sc_five_sub_three_sq_pos t)) 7)
  rw [show (deriv (fun s ↦ deriv (fun u ↦ frenetTorsion saddleCircle u /
        frenetCurvature saddleCircle u) s / ‖deriv saddleCircle s‖) t = 0) ↔
      (deriv (fun s ↦ deriv (fun u ↦ frenetTorsion saddleCircle u /
        frenetCurvature saddleCircle u) s / ‖deriv saddleCircle s‖) t /
        ‖deriv saddleCircle t‖ = 0) by rw [div_eq_zero_iff]; simp [hnorm.ne'],
    arclengthDeriv2_torsion_div_curvature_saddleCircle, div_eq_zero_iff]
  simp only [hden.ne', or_false, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [show Real.cos (2 * t) ^ 4 = (Real.cos (2 * t) ^ 2) ^ 2 by ring,
    sc_poly2_eq_zero_iff (sq_nonneg _)]
  nth_rw 1 [← Real.sq_sqrt scX0_mem_Ioo.1.le]
  rw [sq_eq_sq_iff_eq_or_eq_neg]

/-- **Example 3 (exact 12 pseudo-evolute cusps)**: the set of parameter values in $[0, 2\pi)$ where
the arclength derivative of $\frac{1}{\|\gamma'\|}(\tau/\kappa)'$ vanishes for `saddleCircle`
equals the explicit $12$-element set
$\{\pi/4, 3\pi/4, 5\pi/4, 7\pi/4, \alpha, \pi/2-\alpha, \pi/2+\alpha, \pi-\alpha, \pi+\alpha,
3\pi/2-\alpha, 3\pi/2+\alpha, 2\pi-\alpha\}$ where $\alpha = \frac{1}{2}\arccos(\sqrt{x_0})$
and $x_0 = (-69 + \sqrt{11736})/45$. -/
theorem saddleCircle_cuspSet_eq :
    let x₀ : ℝ := (-69 + Real.sqrt 11736) / 45
    let α : ℝ := Real.arccos (Real.sqrt x₀) / 2
    {t ∈ Set.Ico 0 (2 * Real.pi) |
      deriv (fun s ↦ deriv (fun u ↦ frenetTorsion saddleCircle u /
        frenetCurvature saddleCircle u) s / ‖deriv saddleCircle s‖) t = 0} =
      {Real.pi / 4, 3 * Real.pi / 4, 5 * Real.pi / 4, 7 * Real.pi / 4,
        α, Real.pi / 2 - α, Real.pi / 2 + α, Real.pi - α,
        Real.pi + α, 3 * Real.pi / 2 - α, 3 * Real.pi / 2 + α, 2 * Real.pi - α} := by
  intro x₀ α
  have hs0 := Real.sqrt_pos.mpr scX0_mem_Ioo.1
  have hs1 : Real.sqrt scX0 < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by linarith [scX0_mem_Ioo.2])
  have hneg : Real.arccos (-Real.sqrt scX0) / 2 = Real.pi / 2 - scAlpha := by
    rw [Real.arccos_neg]; dsimp [scAlpha]; ring
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    arclengthDeriv2_saddleCircle_eq_zero_iff]
  rw [and_or_left, and_or_left,
    cos_two_mul_eq_Ico_iff (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1),
    cos_two_mul_eq_Ico_iff (by linarith : -1 < Real.sqrt scX0) hs1,
    cos_two_mul_eq_Ico_iff (by linarith : -1 < -Real.sqrt scX0) (by linarith : -Real.sqrt scX0 < 1),
    Real.arccos_zero, hneg,
    show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    show Real.pi - Real.pi / 4 = 3 * Real.pi / 4 by ring,
    show Real.pi + Real.pi / 4 = 5 * Real.pi / 4 by ring,
    show 2 * Real.pi - Real.pi / 4 = 7 * Real.pi / 4 by ring,
    show Real.pi - (Real.pi / 2 - scAlpha) = Real.pi / 2 + scAlpha by ring,
    show Real.pi + (Real.pi / 2 - scAlpha) = 3 * Real.pi / 2 - scAlpha by ring,
    show 2 * Real.pi - (Real.pi / 2 - scAlpha) = 3 * Real.pi / 2 + scAlpha by ring]
  change _ ↔ t = Real.pi / 4 ∨ t = 3 * Real.pi / 4 ∨ t = 5 * Real.pi / 4 ∨ t = 7 * Real.pi / 4 ∨
    t = scAlpha ∨ t = Real.pi / 2 - scAlpha ∨ t = Real.pi / 2 + scAlpha ∨ t = Real.pi - scAlpha ∨
    t = Real.pi + scAlpha ∨ t = 3 * Real.pi / 2 - scAlpha ∨ t = 3 * Real.pi / 2 + scAlpha ∨
    t = 2 * Real.pi - scAlpha
  dsimp only [scAlpha]; tauto

/-- The pseudo-evolute of `saddleCircle` has **exactly $12$ cusps** on $[0, 2\pi)$. -/
theorem saddleCircle_cuspSet_ncard :
    {t ∈ Set.Ico 0 (2 * Real.pi) |
      deriv (fun s ↦ deriv (fun u ↦ frenetTorsion saddleCircle u /
        frenetCurvature saddleCircle u) s / ‖deriv saddleCircle s‖) t = 0}.ncard = 12 := by
  rw [saddleCircle_cuspSet_eq]
  have h1 := scAlpha_mem_Ioo.1; have h2 := scAlpha_mem_Ioo.2; have hpi := Real.pi_pos
  let A : Set ℝ := {Real.pi / 4, 3 * Real.pi / 4, 5 * Real.pi / 4, 7 * Real.pi / 4}
  let B : Set ℝ := {scAlpha, Real.pi - scAlpha, Real.pi + scAlpha, 2 * Real.pi - scAlpha}
  let C : Set ℝ := {Real.pi / 2 - scAlpha, Real.pi / 2 + scAlpha,
    3 * Real.pi / 2 - scAlpha, 3 * Real.pi / 2 + scAlpha}
  have hunion : ({Real.pi / 4, 3 * Real.pi / 4, 5 * Real.pi / 4, 7 * Real.pi / 4,
      scAlpha, Real.pi / 2 - scAlpha, Real.pi / 2 + scAlpha, Real.pi - scAlpha,
      Real.pi + scAlpha, 3 * Real.pi / 2 - scAlpha, 3 * Real.pi / 2 + scAlpha,
      2 * Real.pi - scAlpha} : Set ℝ) = A ∪ (B ∪ C) := by
    ext t; simp only [A, B, C, mem_union, mem_insert_iff, mem_singleton_iff]; tauto
  refine (congrArg Set.ncard hunion).trans ?_
  have hBC : Disjoint B C := by
    simp only [B, C, disjoint_left, mem_insert_iff, mem_singleton_iff]
    rintro _ (rfl | rfl | rfl | rfl) (h | h | h | h) <;> linarith
  have hABC : Disjoint A (B ∪ C) := by
    simp only [A, B, C, disjoint_left, mem_union, mem_insert_iff, mem_singleton_iff]
    rintro _ (rfl | rfl | rfl | rfl) ((h | h | h | h) | (h | h | h | h)) <;> linarith
  rw [Set.ncard_union_eq hABC (Set.toFinite A) (Set.toFinite (B ∪ C)),
    Set.ncard_union_eq hBC (Set.toFinite B) (Set.toFinite C),
    ncard_four (by linarith) (by linarith) (by linarith) (a := Real.pi / 4),
    ncard_four (by linarith) (by linarith) (by linarith) (a := scAlpha),
    ncard_four (by linarith) (by linarith) (by linarith) (a := Real.pi / 2 - scAlpha)]

/-- All $12$ pseudo-evolute cusp parameters of `saddleCircle` are disjoint from the $4$ escape
parameters $\{0, \pi/2, \pi, 3\pi/2\}$. -/
theorem saddleCircle_cuspSet_disjoint_escapeSet :
    Disjoint
      {t ∈ Set.Ico 0 (2 * Real.pi) |
        deriv (fun s ↦ deriv (fun u ↦ frenetTorsion saddleCircle u /
          frenetCurvature saddleCircle u) s / ‖deriv saddleCircle s‖) t = 0}
      {t ∈ Set.Ico 0 (2 * Real.pi) |
        deriv (fun s ↦ frenetTorsion saddleCircle s / frenetCurvature saddleCircle s) t = 0} := by
  rw [saddleCircle_cuspSet_eq, saddleCircle_escapeSet_eq, Set.disjoint_iff]
  change ∀ t, t ∈ ({Real.pi / 4, 3 * Real.pi / 4, 5 * Real.pi / 4, 7 * Real.pi / 4,
    scAlpha, Real.pi / 2 - scAlpha, Real.pi / 2 + scAlpha, Real.pi - scAlpha,
    Real.pi + scAlpha, 3 * Real.pi / 2 - scAlpha, 3 * Real.pi / 2 + scAlpha,
    2 * Real.pi - scAlpha} : Set ℝ) ∩ ({0, Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ) → False
  have h1 := scAlpha_mem_Ioo.1; have h2 := scAlpha_mem_Ioo.2; have hpi := Real.pi_pos
  intro t ⟨hc, he⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc he
  rcases he with rfl | rfl | rfl | rfl <;>
    rcases hc with h | h | h | h | h | h | h | h | h | h | h | h <;> linarith

end SaddleCircle

end Papers.arxiv_2212_09716
