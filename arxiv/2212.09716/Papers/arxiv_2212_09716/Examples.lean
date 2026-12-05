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

public import Papers.arxiv_2212_09716.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Evolute and Pseudo-Evolute of the Cuspidal Space Curve $(t^2, t^3, t^4)$

Formalization of the explicit cuspidal space-curve examples in Sections 3 and 4 of D. Fuchs,
I. Izmestiev, M. Raffaelli, G. Szewieczek, and S. Tabachnikov, *Differential geometry of space
curves: forgotten chapters* (`arXiv:2212.09716v1`, `evolutes8.tex`,
lines 250–254 and 568–586):

1. **Evolute of the curve with a cusp $(t^2, t^3, t^4)$** (Section 3, lines 250–254):
   `cuspCurve` and `cuspCurveEvolute`, proving that for every $t \neq 0$, a point $P \in
   \mathbb{R}^3$ lies on the regression edge of `normalPlaneFamily cuspCurve` at $t$ if and only if
   $P = \mathrm{cuspCurveEvolute}(t)$, and establishing the cuspidal basepoint values at $t = 0$.
2. **Pseudo-evolute of the curve with a cusp $(t^2, t^3, t^4)$** (Section 4,
   lines 568–586): the principal-normal direction identity `cross3_deriv_cross3_cuspCurve`, the
   desingularized rectifying plane family `cuspReducedRectifyingFamily` and its expanded polynomial
   form `cuspReducedRectifyingFamily_eq_expanded`, the exact rational parametrization
   `cuspPseudoEvolute` solving the regression-edge system for $t \neq 0$ and $1 - 4 t^4 \neq 0$,
   the degenerate-cusp linear relation $16 z - 9 x$, and the singular point at $t = 0$.

## Main declarations

- `cuspCurve`, `cuspCurveEvolute`, `isOnRegressionEdge_normalPlaneFamily_cuspCurve_iff`,
  `cuspCurve_zero`.
- `cross3_deriv_cross3_cuspCurve`, `cuspReducedRectifyingFamily`,
  `cuspReducedRectifyingFamily_eq_expanded`, `cuspReducedRectifyingFamily_source_first_line_ne`.
- `cuspPseudoEvolute`, `cuspPseudoEvolute_solves_reduced_envelope`,
  `cuspPseudoEvolute_linear_relation`, `cuspPseudoEvolute_zero`,
  `cuspPseudoEvolute_source_z_typo_fails`.

## Source correspondence

- `evolutes8.tex`, Section 3 *Examples* (`Evolute of a curve with a
  cusp`, lines 250–254, `arXiv:2212.09716v1`): `cuspCurve`, `cuspCurveEvolute`,
  `isOnRegressionEdge_normalPlaneFamily_cuspCurve_iff`, `cuspCurve_zero`.
- `evolutes8.tex`, Section 4 *Pseudo-evolute of a curve with a cusp*
  (lines 568–586, `arXiv:2212.09716v1`): `cross3_deriv_cross3_cuspCurve`,
  `cuspReducedRectifyingFamily`, `cuspReducedRectifyingFamily_eq_expanded`,
  `cuspReducedRectifyingFamily_source_first_line_ne`, `cuspPseudoEvolute`,
  `cuspPseudoEvolute_solves_reduced_envelope`, `cuspPseudoEvolute_linear_relation`,
  `cuspPseudoEvolute_zero`, `cuspPseudoEvolute_source_z_typo_fails`.

## Formalization Notes

- Line 253 (`arXiv:2212.09716v1`): the prose states that the evolute of $(t^2, t^3, t^4)$ has a
  cusp at $(1/2, 0, 0)$, whereas evaluating the displayed evolute formula on line 252 at $t = 0$
  gives $(0, 0, 1/2)$ (`cuspCurve_zero`).
- Line 574 (`arXiv:2212.09716v1`): the first line of the displayed rectifying-plane equation writes
  $-(16 t + 18 t^3)(z - t^2)$ in place of $-(16 t + 18 t^3)(z - t^4)$; the second line on line 574
  expands the intended $(z - t^4)$ expression (`cuspReducedRectifyingFamily_eq_expanded`,
  `cuspReducedRectifyingFamily_source_first_line_ne`).
- Equation `\label{monster}`, line 581 (`arXiv:2212.09716v1`): the leading numerator term of $z(t)$
  is printed as $460 t^{10}$ instead of $4608 t^{10}$; only $4608 t^{10}$ solves the regression-edge
  system and satisfies the $16 z - 9 x$ relation on line 585
  (`cuspPseudoEvolute_solves_reduced_envelope`, `cuspPseudoEvolute_linear_relation`,
  `cuspPseudoEvolute_source_z_typo_fails`).
- Line 585 (`arXiv:2212.09716v1`): the singular point at $t = 0$ in $\mathbb{R}^3$ is printed with
  two coordinates as $\frac{3}{350}(16, 9)$ instead of $\frac{3}{350}(16, 0, 9)$
  (`cuspPseudoEvolute_zero`).
-/

public section

namespace Papers.arxiv_2212_09716

open Filter InnerProductGeometry Set Topology WithLp
open scoped ContDiff EuclideanSpace Matrix RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Coordinate Helpers on `EuclideanSpace ℝ (Fin 3)` -/

section Helpers

private lemma inner_toLp_vec3_right (a₀ a₁ a₂ : ℝ) (v : ℝ³) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), v⟫ = a₀ * v.ofLp 0 + a₁ * v.ofLp 1 + a₂ * v.ofLp 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp,
    Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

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
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private lemma eq_toLp_vec3_iff {P : ℝ³} {a₀ a₁ a₂ : ℝ} :
    P = toLp 2 ![a₀, a₁, a₂] ↔ P.ofLp 0 = a₀ ∧ P.ofLp 1 = a₁ ∧ P.ofLp 2 = a₂ := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩, fun ⟨h₀, h₁, h₂⟩ ↦ ?_⟩
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

end Helpers

/-! ### Section 2: Cuspidal Space Curve $(t^2, t^3, t^4)$ and Its Evolute -/

section CuspCurveEvolute

/-- The cuspidal space curve $\gamma_{\mathrm{cusp}}(t) = (t^2, t^3, t^4) \in \mathbb{R}^3$. -/
noncomputable def cuspCurve (t : ℝ) : ℝ³ := toLp 2 ![t ^ 2, t ^ 3, t ^ 4]

lemma cuspCurve_def (t : ℝ) : cuspCurve t = toLp 2 ![t ^ 2, t ^ 3, t ^ 4] := by rfl

@[simp, grind =]
lemma cuspCurve_apply_zero (t : ℝ) : (cuspCurve t).ofLp 0 = t ^ 2 := by rfl

@[simp, grind =]
lemma cuspCurve_apply_one (t : ℝ) : (cuspCurve t).ofLp 1 = t ^ 3 := by rfl

@[simp, grind =]
lemma cuspCurve_apply_two (t : ℝ) : (cuspCurve t).ofLp 2 = t ^ 4 := by rfl

/-- The evolute of $\gamma_{\mathrm{cusp}}(t) = (t^2, t^3, t^4)$, given by
$\bigl(\frac{9}{2} t^4 + 20 t^6,\; -8 t^3 - 32 t^5,\; \frac{1}{2} + \frac{9}{2} t^2 + 15 t^4\bigr)
\in \mathbb{R}^3$. -/
noncomputable def cuspCurveEvolute (t : ℝ) : ℝ³ :=
  toLp 2 ![9 / 2 * t ^ 4 + 20 * t ^ 6, -8 * t ^ 3 - 32 * t ^ 5,
    1 / 2 + 9 / 2 * t ^ 2 + 15 * t ^ 4]

lemma cuspCurveEvolute_def (t : ℝ) :
    cuspCurveEvolute t = toLp 2 ![9 / 2 * t ^ 4 + 20 * t ^ 6, -8 * t ^ 3 - 32 * t ^ 5,
      1 / 2 + 9 / 2 * t ^ 2 + 15 * t ^ 4] := by rfl

@[simp, grind =]
lemma cuspCurveEvolute_apply_zero (t : ℝ) :
    (cuspCurveEvolute t).ofLp 0 = 9 / 2 * t ^ 4 + 20 * t ^ 6 := by rfl

@[simp, grind =]
lemma cuspCurveEvolute_apply_one (t : ℝ) :
    (cuspCurveEvolute t).ofLp 1 = -8 * t ^ 3 - 32 * t ^ 5 := by rfl

@[simp, grind =]
lemma cuspCurveEvolute_apply_two (t : ℝ) :
    (cuspCurveEvolute t).ofLp 2 = 1 / 2 + 9 / 2 * t ^ 2 + 15 * t ^ 4 := by rfl

private lemma hasDerivAt_cuspCurve (t : ℝ) :
    HasDerivAt cuspCurve (toLp 2 ![2 * t, 3 * t ^ 2, 4 * t ^ 3]) t := by
  rw [funext cuspCurve_def]
  exact hasDerivAt_vec3
    ((hasDerivAt_pow 2 t).congr_deriv (by ring))
    ((hasDerivAt_pow 3 t).congr_deriv (by ring))
    ((hasDerivAt_pow 4 t).congr_deriv (by ring))

private lemma deriv_cuspCurve (t : ℝ) :
    deriv cuspCurve t = toLp 2 ![2 * t, 3 * t ^ 2, 4 * t ^ 3] :=
  (hasDerivAt_cuspCurve t).deriv

private lemma deriv_deriv_cuspCurve (t : ℝ) :
    deriv (deriv cuspCurve) t = toLp 2 ![2, 6 * t, 12 * t ^ 2] := by
  rw [funext deriv_cuspCurve]
  exact (hasDerivAt_vec3
    (((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring))
    (((hasDerivAt_pow 2 t).const_mul 3).congr_deriv (by ring))
    (((hasDerivAt_pow 3 t).const_mul 4).congr_deriv (by ring))).deriv

private lemma normalPlaneFamily_cuspCurve_eq (P : ℝ³) (t : ℝ) :
    normalPlaneFamily cuspCurve P t =
      2 * t * (P.ofLp 0 - t ^ 2) + 3 * t ^ 2 * (P.ofLp 1 - t ^ 3) +
        4 * t ^ 3 * (P.ofLp 2 - t ^ 4) := by
  rw [normalPlaneFamily_def, deriv_cuspCurve, inner_toLp_vec3_right]
  simp only [PiLp.sub_apply, cuspCurve_apply_zero, cuspCurve_apply_one, cuspCurve_apply_two]

private lemma deriv_normalPlaneFamily_cuspCurve_eq (P : ℝ³) (t : ℝ) :
    deriv (normalPlaneFamily cuspCurve P) t =
      2 * P.ofLp 0 + 6 * t * P.ofLp 1 + 12 * t ^ 2 * P.ofLp 2 -
        (6 * t ^ 2 + 15 * t ^ 4 + 28 * t ^ 6) := by
  have hfun : normalPlaneFamily cuspCurve P = fun s ↦
      2 * P.ofLp 0 * s + 3 * P.ofLp 1 * s ^ 2 + 4 * P.ofLp 2 * s ^ 3 -
        (2 * s ^ 3 + 3 * s ^ 5 + 4 * s ^ 7) := by
    ext s; rw [normalPlaneFamily_cuspCurve_eq]; ring
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ ↦
      2 * P.ofLp 0 * s + 3 * P.ofLp 1 * s ^ 2 + 4 * P.ofLp 2 * s ^ 3 -
        (2 * s ^ 3 + 3 * s ^ 5 + 4 * s ^ 7))
      (2 * P.ofLp 0 + 6 * t * P.ofLp 1 + 12 * t ^ 2 * P.ofLp 2 -
        (6 * t ^ 2 + 15 * t ^ 4 + 28 * t ^ 6)) t := by
    have h1 := (hasDerivAt_id' t).const_mul (2 * P.ofLp 0)
    have h2 := (hasDerivAt_pow 2 t).const_mul (3 * P.ofLp 1)
    have h3 := (hasDerivAt_pow 3 t).const_mul (4 * P.ofLp 2)
    have h4 := (hasDerivAt_pow 3 t).const_mul 2
    have h5 := (hasDerivAt_pow 5 t).const_mul 3
    have h6 := (hasDerivAt_pow 7 t).const_mul 4
    exact (((h1.add h2).add h3).sub ((h4.add h5).add h6)).congr_deriv (by ring)
  exact hd.deriv

private lemma deriv2_normalPlaneFamily_cuspCurve_eq (P : ℝ³) (t : ℝ) :
    deriv (deriv (normalPlaneFamily cuspCurve P)) t =
      6 * P.ofLp 1 + 24 * t * P.ofLp 2 - (12 * t + 60 * t ^ 3 + 168 * t ^ 5) := by
  rw [funext (deriv_normalPlaneFamily_cuspCurve_eq P)]
  have hd : HasDerivAt (fun s : ℝ ↦
      2 * P.ofLp 0 + 6 * s * P.ofLp 1 + 12 * s ^ 2 * P.ofLp 2 -
        (6 * s ^ 2 + 15 * s ^ 4 + 28 * s ^ 6))
      (6 * P.ofLp 1 + 24 * t * P.ofLp 2 - (12 * t + 60 * t ^ 3 + 168 * t ^ 5)) t := by
    have h0 := hasDerivAt_const t (2 * P.ofLp 0)
    have h1 := ((hasDerivAt_id' t).const_mul 6).mul_const (P.ofLp 1)
    have h2 := ((hasDerivAt_pow 2 t).const_mul 12).mul_const (P.ofLp 2)
    have h3 := (hasDerivAt_pow 2 t).const_mul 6
    have h4 := (hasDerivAt_pow 4 t).const_mul 15
    have h5 := (hasDerivAt_pow 6 t).const_mul 28
    exact (((h0.add h1).add h2).sub ((h3.add h4).add h5)).congr_deriv (by ring)
  exact hd.deriv

/-- **Evolute of the cuspidal curve $(t^2, t^3, t^4)$**: for every $t \neq 0$, a point
$P \in \mathbb{R}^3$ lies on the regression edge of `normalPlaneFamily cuspCurve` at $t$ if and
only if $P = \mathrm{cuspCurveEvolute}(t)$. -/
theorem isOnRegressionEdge_normalPlaneFamily_cuspCurve_iff {P : ℝ³} {t : ℝ} (ht : t ≠ 0) :
    IsOnRegressionEdge (normalPlaneFamily cuspCurve) P t ↔ P = cuspCurveEvolute t := by
  rw [isOnRegressionEdge_iff, normalPlaneFamily_cuspCurve_eq,
    deriv_normalPlaneFamily_cuspCurve_eq, deriv2_normalPlaneFamily_cuspCurve_eq,
    cuspCurveEvolute_def, eq_toLp_vec3_iff]
  refine ⟨fun ⟨he₀, he₁, he₂⟩ ↦ ?_, fun ⟨hx, hy, hz⟩ ↦ ?_⟩
  · have ht3 : 48 * t ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ht)
    refine ⟨?_, ?_, ?_⟩
    · refine mul_left_cancel₀ ht3 ?_
      linear_combination 72 * t ^ 2 * he₀ - 48 * t ^ 3 * he₁ + 12 * t ^ 4 * he₂
    · refine mul_left_cancel₀ ht3 ?_
      linear_combination -48 * t * he₀ + 48 * t ^ 2 * he₁ - 16 * t ^ 3 * he₂
    · refine mul_left_cancel₀ ht3 ?_
      linear_combination 12 * he₀ - 12 * t * he₁ + 6 * t ^ 2 * he₂
  · rw [hx, hy, hz]
    exact ⟨by ring, by ring, by ring⟩

/-- **Cuspidal basepoint properties at $t = 0$**: $\gamma_{\mathrm{cusp}}(0) = 0$ with
$\gamma'_{\mathrm{cusp}}(0) = 0$, while its evolute has $\mathrm{cuspCurveEvolute}'(0) = 0$ at
$\mathrm{cuspCurveEvolute}(0) = (0, 0, 1/2) \neq (1/2, 0, 0)$. -/
theorem cuspCurve_zero :
    cuspCurve 0 = 0 ∧
      deriv cuspCurve 0 = 0 ∧
      deriv cuspCurveEvolute 0 = 0 ∧
      cuspCurveEvolute 0 = toLp 2 ![0, 0, 1 / 2] ∧
      cuspCurveEvolute 0 ≠ toLp 2 ![1 / 2, 0, 0] := by
  have hc0 : cuspCurve 0 = 0 := by
    ext i; fin_cases i <;> simp [cuspCurve_def]
  have hdc0 : deriv cuspCurve 0 = 0 := by
    rw [deriv_cuspCurve]; ext i; fin_cases i <;> simp
  have hde0 : deriv cuspCurveEvolute 0 = 0 := by
    have hd : HasDerivAt cuspCurveEvolute (toLp 2 ![0, 0, 0]) 0 := by
      rw [funext cuspCurveEvolute_def]
      exact hasDerivAt_vec3
        ((((hasDerivAt_pow 4 (0 : ℝ)).const_mul (9 / 2)).add
          ((hasDerivAt_pow 6 (0 : ℝ)).const_mul 20)).congr_deriv (by norm_num))
        ((((hasDerivAt_pow 3 (0 : ℝ)).const_mul (-8)).sub
          ((hasDerivAt_pow 5 (0 : ℝ)).const_mul 32)).congr_deriv (by norm_num))
        ((((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).add
          ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (9 / 2))).add
          ((hasDerivAt_pow 4 (0 : ℝ)).const_mul 15)).congr_deriv (by norm_num))
    rw [hd.deriv]; ext i; fin_cases i <;> simp
  have he0 : cuspCurveEvolute 0 = toLp 2 ![0, 0, 1 / 2] := by
    ext i; fin_cases i <;> norm_num [cuspCurveEvolute_def]
  have hne : cuspCurveEvolute 0 ≠ toLp 2 ![1 / 2, 0, 0] := by
    intro h
    have h0 := congrArg (fun v : ℝ³ ↦ v.ofLp 0) h
    norm_num [cuspCurveEvolute_apply_zero] at h0
  exact ⟨hc0, hdc0, hde0, he0, hne⟩

end CuspCurveEvolute

/-! ### Section 3: Pseudo-Evolute of the Cuspidal Space Curve $(t^2, t^3, t^4)$ -/

section CuspPseudoEvolute

/-- **Principal-normal direction vector of $\gamma_{\mathrm{cusp}}(t) = (t^2, t^3, t^4)$**:
$\gamma'_{\mathrm{cusp}}(t) \times (\gamma'_{\mathrm{cusp}}(t) \times \gamma''_{\mathrm{cusp}}(t))
= 2 t^3 (9 t + 32 t^3,\; 24 t^4 - 6,\; -(16 t + 18 t^3))$. -/
theorem cross3_deriv_cross3_cuspCurve (t : ℝ) :
    cross3 (deriv cuspCurve t) (cross3 (deriv cuspCurve t) (deriv (deriv cuspCurve) t)) =
      (2 * t ^ 3) • toLp 2 ![9 * t + 32 * t ^ 3, 24 * t ^ 4 - 6, -(16 * t + 18 * t ^ 3)] := by
  rw [deriv_cuspCurve, deriv_deriv_cuspCurve]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cross3_apply_zero, cross3_apply_one, cross3_apply_two,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    ring
  · simp only [Fin.mk_one, Fin.isValue, cross3_apply_zero, cross3_apply_one, cross3_apply_two,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, cross3_apply_zero, cross3_apply_one, cross3_apply_two,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    ring

/-- Desingularized rectifying plane family of $\gamma_{\mathrm{cusp}}(t) = (t^2, t^3, t^4)$:
$F(P, t) = (9 t + 32 t^3)(x - t^2) + (24 t^4 - 6)(y - t^3) - (16 t + 18 t^3)(z - t^4)$. -/
noncomputable def cuspReducedRectifyingFamily (P : ℝ³) (t : ℝ) : ℝ :=
  (9 * t + 32 * t ^ 3) * (P.ofLp 0 - t ^ 2) + (24 * t ^ 4 - 6) * (P.ofLp 1 - t ^ 3) -
    (16 * t + 18 * t ^ 3) * (P.ofLp 2 - t ^ 4)

lemma cuspReducedRectifyingFamily_def (P : ℝ³) (t : ℝ) :
    cuspReducedRectifyingFamily P t =
      (9 * t + 32 * t ^ 3) * (P.ofLp 0 - t ^ 2) + (24 * t ^ 4 - 6) * (P.ofLp 1 - t ^ 3) -
        (16 * t + 18 * t ^ 3) * (P.ofLp 2 - t ^ 4) := by rfl

/-- **Expanded polynomial form of `cuspReducedRectifyingFamily`**:
$F(P, t) = (9 t + 32 t^3) x + (24 t^4 - 6) y - (16 t + 18 t^3) z - (6 t^7 + 16 t^5 + 3 t^3)$. -/
theorem cuspReducedRectifyingFamily_eq_expanded (P : ℝ³) (t : ℝ) :
    cuspReducedRectifyingFamily P t =
      (9 * t + 32 * t ^ 3) * P.ofLp 0 + (24 * t ^ 4 - 6) * P.ofLp 1 -
        (16 * t + 18 * t ^ 3) * P.ofLp 2 - (6 * t ^ 7 + 16 * t ^ 5 + 3 * t ^ 3) := by
  rw [cuspReducedRectifyingFamily_def]
  ring

/-- The polynomial $(9 t + 32 t^3)(x - t^2) + (24 t^4 - 6)(y - t^3) -
(16 t + 18 t^3)(z - t^2)$ differs from `cuspReducedRectifyingFamily P t` at $t = 2$. -/
theorem cuspReducedRectifyingFamily_source_first_line_ne (P : ℝ³) :
    (9 * (2 : ℝ) + 32 * 2 ^ 3) * (P.ofLp 0 - 2 ^ 2) +
        (24 * 2 ^ 4 - 6) * (P.ofLp 1 - 2 ^ 3) -
        (16 * 2 + 18 * 2 ^ 3) * (P.ofLp 2 - 2 ^ 2) ≠
      cuspReducedRectifyingFamily P 2 := by
  rw [cuspReducedRectifyingFamily_eq_expanded]
  intro h
  linarith

/-- Rational parametrization of the pseudo-evolute of $\gamma_{\mathrm{cusp}}(t) =
(t^2, t^3, t^4)$ away from the poles $1 - 4 t^4 = 0$. -/
noncomputable def cuspPseudoEvolute (t : ℝ) : ℝ³ :=
  toLp 2 ![4 * (324 * t ^ 10 + 1440 * t ^ 8 + 1335 * t ^ 6 + 720 * t ^ 4 + 320 * t ^ 2 + 18) /
      (525 * (1 - 4 * t ^ 4)),
    -(8 * t ^ 5 * (9 * t ^ 2 + 8)) / (9 * (1 - 4 * t ^ 4)),
    (4608 * t ^ 10 + 7880 * t ^ 8 + 11520 * t ^ 6 + 8490 * t ^ 4 + 1440 * t ^ 2 + 81) /
      (1050 * (1 - 4 * t ^ 4))]

lemma cuspPseudoEvolute_def (t : ℝ) :
    cuspPseudoEvolute t =
      toLp 2 ![4 * (324 * t ^ 10 + 1440 * t ^ 8 + 1335 * t ^ 6 + 720 * t ^ 4 + 320 * t ^ 2 + 18) /
          (525 * (1 - 4 * t ^ 4)),
        -(8 * t ^ 5 * (9 * t ^ 2 + 8)) / (9 * (1 - 4 * t ^ 4)),
        (4608 * t ^ 10 + 7880 * t ^ 8 + 11520 * t ^ 6 + 8490 * t ^ 4 + 1440 * t ^ 2 + 81) /
          (1050 * (1 - 4 * t ^ 4))] := by rfl

@[simp, grind =]
lemma cuspPseudoEvolute_apply_zero (t : ℝ) :
    (cuspPseudoEvolute t).ofLp 0 =
      4 * (324 * t ^ 10 + 1440 * t ^ 8 + 1335 * t ^ 6 + 720 * t ^ 4 + 320 * t ^ 2 + 18) /
        (525 * (1 - 4 * t ^ 4)) := by rfl

@[simp, grind =]
lemma cuspPseudoEvolute_apply_one (t : ℝ) :
    (cuspPseudoEvolute t).ofLp 1 = -(8 * t ^ 5 * (9 * t ^ 2 + 8)) / (9 * (1 - 4 * t ^ 4)) := by
  rfl

@[simp, grind =]
lemma cuspPseudoEvolute_apply_two (t : ℝ) :
    (cuspPseudoEvolute t).ofLp 2 =
      (4608 * t ^ 10 + 7880 * t ^ 8 + 11520 * t ^ 6 + 8490 * t ^ 4 + 1440 * t ^ 2 + 81) /
        (1050 * (1 - 4 * t ^ 4)) := by rfl

private lemma deriv_cuspReducedRectifyingFamily_eq (P : ℝ³) (t : ℝ) :
    deriv (cuspReducedRectifyingFamily P) t =
      (9 + 96 * t ^ 2) * P.ofLp 0 + 96 * t ^ 3 * P.ofLp 1 -
        (16 + 54 * t ^ 2) * P.ofLp 2 - (42 * t ^ 6 + 80 * t ^ 4 + 9 * t ^ 2) := by
  rw [funext (cuspReducedRectifyingFamily_eq_expanded P)]
  have hd : HasDerivAt (fun s : ℝ ↦
      (9 * s + 32 * s ^ 3) * P.ofLp 0 + (24 * s ^ 4 - 6) * P.ofLp 1 -
        (16 * s + 18 * s ^ 3) * P.ofLp 2 - (6 * s ^ 7 + 16 * s ^ 5 + 3 * s ^ 3))
      ((9 + 96 * t ^ 2) * P.ofLp 0 + 96 * t ^ 3 * P.ofLp 1 -
        (16 + 54 * t ^ 2) * P.ofLp 2 - (42 * t ^ 6 + 80 * t ^ 4 + 9 * t ^ 2)) t := by
    have hx := (((hasDerivAt_id' t).const_mul 9).add
      ((hasDerivAt_pow 3 t).const_mul 32)).mul_const (P.ofLp 0)
    have hy := (((hasDerivAt_pow 4 t).const_mul 24).sub
      (hasDerivAt_const t (6 : ℝ))).mul_const (P.ofLp 1)
    have hz := (((hasDerivAt_id' t).const_mul 16).add
      ((hasDerivAt_pow 3 t).const_mul 18)).mul_const (P.ofLp 2)
    have hc := (((hasDerivAt_pow 7 t).const_mul 6).add
      ((hasDerivAt_pow 5 t).const_mul 16)).add ((hasDerivAt_pow 3 t).const_mul 3)
    exact (((hx.add hy).sub hz).sub hc).congr_deriv (by ring)
  exact hd.deriv

private lemma deriv2_cuspReducedRectifyingFamily_eq (P : ℝ³) (t : ℝ) :
    deriv (deriv (cuspReducedRectifyingFamily P)) t =
      192 * t * P.ofLp 0 + 288 * t ^ 2 * P.ofLp 1 - 108 * t * P.ofLp 2 -
        (252 * t ^ 5 + 320 * t ^ 3 + 18 * t) := by
  rw [funext (deriv_cuspReducedRectifyingFamily_eq P)]
  have hd : HasDerivAt (fun s : ℝ ↦
      (9 + 96 * s ^ 2) * P.ofLp 0 + 96 * s ^ 3 * P.ofLp 1 -
        (16 + 54 * s ^ 2) * P.ofLp 2 - (42 * s ^ 6 + 80 * s ^ 4 + 9 * s ^ 2))
      (192 * t * P.ofLp 0 + 288 * t ^ 2 * P.ofLp 1 - 108 * t * P.ofLp 2 -
        (252 * t ^ 5 + 320 * t ^ 3 + 18 * t)) t := by
    have hx := ((hasDerivAt_const t (9 : ℝ)).add
      ((hasDerivAt_pow 2 t).const_mul 96)).mul_const (P.ofLp 0)
    have hy := ((hasDerivAt_pow 3 t).const_mul 96).mul_const (P.ofLp 1)
    have hz := ((hasDerivAt_const t (16 : ℝ)).add
      ((hasDerivAt_pow 2 t).const_mul 54)).mul_const (P.ofLp 2)
    have hc := (((hasDerivAt_pow 6 t).const_mul 42).add
      ((hasDerivAt_pow 4 t).const_mul 80)).add ((hasDerivAt_pow 2 t).const_mul 9)
    exact (((hx.add hy).sub hz).sub hc).congr_deriv (by ring)
  exact hd.deriv

/-- **Regression-edge characterization of `cuspPseudoEvolute`**: for every $t \in \mathbb{R}$ with
$t \neq 0$ and $1 - 4 t^4 \neq 0$, a point $P \in \mathbb{R}^3$ lies on the regression edge of
`cuspReducedRectifyingFamily` at $t$ if and only if $P = \mathrm{cuspPseudoEvolute}(t)$. -/
theorem cuspPseudoEvolute_solves_reduced_envelope {P : ℝ³} {t : ℝ}
    (ht : t ≠ 0) (hd : 1 - 4 * t ^ 4 ≠ 0) :
    IsOnRegressionEdge cuspReducedRectifyingFamily P t ↔ P = cuspPseudoEvolute t := by
  rw [isOnRegressionEdge_iff, cuspReducedRectifyingFamily_eq_expanded,
    deriv_cuspReducedRectifyingFamily_eq, deriv2_cuspReducedRectifyingFamily_eq,
    cuspPseudoEvolute_def, eq_toLp_vec3_iff]
  have h525 : (525 : ℝ) * (1 - 4 * t ^ 4) ≠ 0 := mul_ne_zero (by norm_num) hd
  have h9 : (9 : ℝ) * (1 - 4 * t ^ 4) ≠ 0 := mul_ne_zero (by norm_num) hd
  have h1050 : (1050 : ℝ) * (1 - 4 * t ^ 4) ≠ 0 := mul_ne_zero (by norm_num) hd
  refine ⟨fun ⟨hr₀, hr₁, hr₂⟩ ↦ ?_, fun ⟨hx, hy, hz⟩ ↦ ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [eq_div_iff h525]
      refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (24 : ℝ) ≠ 0) ht) ?_
      linear_combination (4608 * t ^ 2 + 5184 * t ^ 4) * hr₀ -
        (648 * t + 4608 * t ^ 3 + 2592 * t ^ 5) * hr₁ +
        (96 + 324 * t ^ 2 + 1152 * t ^ 4 + 432 * t ^ 6) * hr₂
    · rw [eq_div_iff h9]
      refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (1400 : ℝ) ≠ 0) ht) ?_
      linear_combination -2100 * t * hr₀ + 2100 * t ^ 2 * hr₁ - 700 * t ^ 3 * hr₂
    · rw [eq_div_iff h1050]
      refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (12 : ℝ) ≠ 0) ht) ?_
      linear_combination (2592 * t ^ 2 + 9216 * t ^ 4) * hr₀ -
        (1152 * t + 2592 * t ^ 3 + 4608 * t ^ 5) * hr₁ +
        (54 + 576 * t ^ 2 + 648 * t ^ 4 + 768 * t ^ 6) * hr₂
  · rw [hx, hy, hz]
    have hD : (3150 : ℝ) * (1 - 4 * t ^ 4) ≠ 0 := mul_ne_zero (by norm_num) hd
    have hc1 : ∀ a b : ℝ,
        3150 * (1 - 4 * t ^ 4) * (b * (a / (525 * (1 - 4 * t ^ 4)))) = b * (6 * a) :=
      fun a b ↦ by
        rw [mul_left_comm, show (3150 : ℝ) * (1 - 4 * t ^ 4) = 6 * (525 * (1 - 4 * t ^ 4)) by ring,
          mul_assoc, mul_div_cancel₀ _ h525]
    have hc2 : ∀ a b : ℝ,
        3150 * (1 - 4 * t ^ 4) * (b * (a / (9 * (1 - 4 * t ^ 4)))) = b * (350 * a) :=
      fun a b ↦ by
        rw [mul_left_comm, show (3150 : ℝ) * (1 - 4 * t ^ 4) = 350 * (9 * (1 - 4 * t ^ 4)) by ring,
          mul_assoc, mul_div_cancel₀ _ h9]
    have hc3 : ∀ a b : ℝ,
        3150 * (1 - 4 * t ^ 4) * (b * (a / (1050 * (1 - 4 * t ^ 4)))) = b * (3 * a) :=
      fun a b ↦ by
        rw [mul_left_comm,
          show (3150 : ℝ) * (1 - 4 * t ^ 4) = 3 * (1050 * (1 - 4 * t ^ 4)) by ring,
          mul_assoc, mul_div_cancel₀ _ h1050]
    refine ⟨mul_left_cancel₀ hD ?_, mul_left_cancel₀ hD ?_, mul_left_cancel₀ hD ?_⟩ <;>
      · rw [mul_zero, mul_sub, mul_sub, mul_add, hc1, hc2, hc3]
        ring

/-- **Degenerate-cusp linear relation**: whenever $1 - 4 t^4 \neq 0$,
$16 z(t) - 9 x(t) = \dfrac{4 (36 t^{10} + 16 t^8 + 63 t^6 + 60 t^4)}{3 (1 - 4 t^4)}$ along
`cuspPseudoEvolute`. -/
theorem cuspPseudoEvolute_linear_relation {t : ℝ} (hd : 1 - 4 * t ^ 4 ≠ 0) :
    16 * (cuspPseudoEvolute t).ofLp 2 - 9 * (cuspPseudoEvolute t).ofLp 0 =
      4 * (36 * t ^ 10 + 16 * t ^ 8 + 63 * t ^ 6 + 60 * t ^ 4) / (3 * (1 - 4 * t ^ 4)) := by
  have h525 : (525 : ℝ) * (1 - 4 * t ^ 4) ≠ 0 := mul_ne_zero (by norm_num) hd
  have h1050 : (1050 : ℝ) * (1 - 4 * t ^ 4) ≠ 0 := mul_ne_zero (by norm_num) hd
  have h3 : (3 : ℝ) * (1 - 4 * t ^ 4) ≠ 0 := mul_ne_zero (by norm_num) hd
  rw [cuspPseudoEvolute_apply_zero, cuspPseudoEvolute_apply_two]
  refine mul_left_cancel₀ h1050 ?_
  rw [mul_sub, mul_left_comm _ (16 : ℝ), mul_div_cancel₀ _ h1050, mul_left_comm _ (9 : ℝ),
    show (1050 : ℝ) * (1 - 4 * t ^ 4) = 2 * (525 * (1 - 4 * t ^ 4)) by ring, mul_assoc,
    mul_div_cancel₀ _ h525,
    show (2 : ℝ) * (525 * (1 - 4 * t ^ 4)) = 350 * (3 * (1 - 4 * t ^ 4)) by ring, mul_assoc,
    mul_div_cancel₀ _ h3]
  ring

/-- **Singular point of `cuspPseudoEvolute` at $t = 0$**:
$\mathrm{cuspPseudoEvolute}(0) = \frac{3}{350}(16, 0, 9) \in \mathbb{R}^3$. -/
theorem cuspPseudoEvolute_zero :
    cuspPseudoEvolute 0 = (3 / 350 : ℝ) • toLp 2 ![16, 0, 9] := by
  ext i
  fin_cases i <;> norm_num [cuspPseudoEvolute_def]

/-- **Counterexample for the $460 t^{10}$ numerator variant**: at $t = 1$ (where $t \neq 0$ and
$1 - 4 t^4 = -3 \neq 0$), replacing $4608 t^{10}$ by $460 t^{10}$ in the $z$-coordinate yields a
point that violates both `cuspReducedRectifyingFamily P 1 = 0` and the linear relation in
$16 z - 9 x$. -/
theorem cuspPseudoEvolute_source_z_typo_fails :
    let P_printed : ℝ³ :=
      toLp 2 ![4 * (324 * 1 ^ 10 + 1440 * 1 ^ 8 + 1335 * 1 ^ 6 + 720 * 1 ^ 4 + 320 * 1 ^ 2 + 18) /
          (525 * (1 - 4 * 1 ^ 4)),
        -(8 * 1 ^ 5 * (9 * 1 ^ 2 + 8)) / (9 * (1 - 4 * 1 ^ 4)),
        (460 * 1 ^ 10 + 7880 * 1 ^ 8 + 11520 * 1 ^ 6 + 8490 * 1 ^ 4 + 1440 * 1 ^ 2 + 81) /
          (1050 * (1 - 4 * 1 ^ 4))]
    cuspReducedRectifyingFamily P_printed 1 ≠ 0 ∧
      16 * P_printed.ofLp 2 - 9 * P_printed.ofLp 0 ≠
        4 * (36 * (1 : ℝ) ^ 10 + 16 * 1 ^ 8 + 63 * 1 ^ 6 + 60 * 1 ^ 4) / (3 * (1 - 4 * 1 ^ 4)) := by
  dsimp only
  rw [cuspReducedRectifyingFamily_def]
  simp only [Matrix.cons_val]
  constructor <;> norm_num

end CuspPseudoEvolute

end Papers.arxiv_2212_09716
