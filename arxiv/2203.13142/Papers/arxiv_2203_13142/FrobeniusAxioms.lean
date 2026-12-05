module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carlet, Francisco Hernández Iglesias,
   "Infinite-dimensional Dubrovin-Frobenius manifolds and the Stokes phenomenon",
   arXiv:2203.13142 (v1), https://arxiv.org/abs/2203.13142. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13142.FrobeniusManifold

/-!
# Full Dubrovin-Frobenius Manifold Axioms for 2D Toda

This module proves the remaining tensorial Dubrovin-Frobenius manifold axioms at charge `d = 1`
in `w`-coordinates under standard Lean axioms and assembles the strengthened
`IsTodaFrobeniusStructure` package (Theorem 2.5, `Stokes2DToda-20220324f.tex` lines 264–266):

* Euler-unit bracket `[E, e] = -e` (`lieBracket_eulerField_todaUnit`).
* Flatness of `∇E = 1/2 - 𝒱`: `∇(∇E) = 0` (`todaLeviCivita_nablaEuler_zero`).
* Degree-1 homogeneity of the product along `E`: `L_E(·) = ·` (`lieDeriv_eulerField_todaMul`).
* Potentiality (total symmetry of `∇c`): `(∇_W c)(X, Y, Z) = (∇_X c)(W, Y, Z)` (`nablaC_symm`).

## Main declarations

* `Papers.arxiv_2203_13142.lieBracket_eulerField_todaUnit`: `[E, e] = -e`.
* `Papers.arxiv_2203_13142.nablaEuler`,
  `Papers.arxiv_2203_13142.wDirDerivNablaEuler`,
  `Papers.arxiv_2203_13142.todaLeviCivita_nablaEuler_zero`: `∇E` and `∇(∇E) = 0`.
* `Papers.arxiv_2203_13142.wDirDerivMul`,
  `Papers.arxiv_2203_13142.lieDeriv_eulerField_todaMul`: directional derivative of `todaMul`
  and `L_E(·) = ·`.
* `Papers.arxiv_2203_13142.wDirDerivC`, `Papers.arxiv_2203_13142.nablaC`,
  `Papers.arxiv_2203_13142.nablaC_symm`: covariant derivative of the cubic tensor
  `c(X, Y, Z) = η(X · Y, Z)` and its symmetry.
* `Papers.arxiv_2203_13142.IsTodaFrobeniusStructure`,
  `Papers.arxiv_2203_13142.todaFrobenius_structure`: full `w`-coordinate Dubrovin-Frobenius
  manifold structure of charge `d = 1`.

## Source correspondence

* `Stokes2DToda-20220324f.tex` (`arXiv:2203.13142v1`), §2.5–§2.6 (lines 245–292,
  `eq:protan`, Theorem 2.5, `eqn:mathcalVdefn`).

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2203_13142

open Complex Filter Metric Set TauCeti Topology TopologicalSpace
open scoped Real

/-! ### Private `HolomorphicCircle` and Laurent-calculus helpers -/

private lemma nonvanishing_coordZ : IsNonvanishingOnCircle coordZ :=
  isNonvanishingOnCircle_iff.mpr fun w hw ↦ by
    rw [evalCircle_coordZ hw]; exact ne_zero_of_mem_unitCircle hw

private lemma nonvanishing_mul {f g : HolomorphicCircle}
    (hf : IsNonvanishingOnCircle f) (hg : IsNonvanishingOnCircle g) :
    IsNonvanishingOnCircle (f * g) :=
  isNonvanishingOnCircle_iff.mpr fun w hw ↦ by
    rw [evalCircle_mul]
    exact mul_ne_zero (isNonvanishingOnCircle_iff.mp hf w hw)
      (isNonvanishingOnCircle_iff.mp hg w hw)

private lemma nonvanishing_pow {f : HolomorphicCircle}
    (hf : IsNonvanishingOnCircle f) (n : ℕ) : IsNonvanishingOnCircle (f ^ n) :=
  isNonvanishingOnCircle_iff.mpr fun w hw ↦ by
    rw [evalCircle_pow _ _ hw]
    exact pow_ne_zero n (isNonvanishingOnCircle_iff.mp hf w hw)

private lemma projLe_zero_add_projGe_one (f : HolomorphicCircle) :
    projLe 0 f + projGe 1 f = f := by
  have h := projGe_add_projLe_sub_one 1 f; simp only [sub_self] at h; linear_combination h

private lemma projLe_neg_one_add_projGe_zero (f : HolomorphicCircle) :
    projLe (-1) f + projGe 0 f = f := by
  have h := projGe_add_projLe_sub_one 0 f; norm_num at h; linear_combination h

private lemma laurentCoeff_zero_zDeriv (f : HolomorphicCircle) :
    laurentCoeff 0 (coordZ * derivCircle f) = 0 := by
  rw [laurentCoeff_coordZ_mul_derivCircle]; simp

private lemma laurentCoeff_zero_mul_zDeriv (f g : HolomorphicCircle) :
    laurentCoeff 0 (f * (coordZ * derivCircle g)) =
      -laurentCoeff 0 (coordZ * derivCircle f * g) := by
  have h0 := laurentCoeff_zero_zDeriv (f * g)
  rw [derivCircle_mul, mul_add, map_add] at h0
  have h1 : coordZ * (f * derivCircle g) = f * (coordZ * derivCircle g) := by ring
  have h2 : coordZ * (g * derivCircle f) = coordZ * derivCircle f * g := by ring
  rw [h1, h2] at h0
  exact eq_neg_of_add_eq_zero_left h0

private lemma laurentCoeff_zero_projLe_neg_one_mul (f g : HolomorphicCircle) :
    laurentCoeff 0 (projLe (-1) f * g) = laurentCoeff 0 (f * projGe 1 g) := by
  have h1 : laurentCoeff 0 (projLe (-1) f * g) = laurentCoeff 0 (projLe (-1) f * projGe 1 g) := by
    conv_lhs => rw [← projLe_zero_add_projGe_one g]
    rw [mul_add, map_add, laurentCoeff_projLe_mul_projLe_eq_zero (by omega), zero_add]
  have h2 : laurentCoeff 0 (f * projGe 1 g) = laurentCoeff 0 (projLe (-1) f * projGe 1 g) := by
    conv_lhs => rw [← projLe_neg_one_add_projGe_zero f]
    rw [add_mul, map_add, laurentCoeff_projGe_mul_projGe_eq_zero (by omega), add_zero]
  exact h1.trans h2.symm

private lemma laurentCoeff_zero_projGe_zero_mul (f g : HolomorphicCircle) :
    laurentCoeff 0 (projGe 0 f * g) = laurentCoeff 0 (f * projLe 0 g) := by
  have h1 : laurentCoeff 0 (projGe 0 f * g) = laurentCoeff 0 (projGe 0 f * projLe 0 g) := by
    conv_lhs => rw [← projLe_zero_add_projGe_one g]
    rw [mul_add, map_add, laurentCoeff_projGe_mul_projGe_eq_zero (by omega), add_zero]
  have h2 : laurentCoeff 0 (f * projLe 0 g) = laurentCoeff 0 (projGe 0 f * projLe 0 g) := by
    conv_lhs => rw [← projLe_neg_one_add_projGe_zero f]
    rw [add_mul, map_add, laurentCoeff_projLe_mul_projLe_eq_zero (by omega), zero_add]
  exact h1.trans h2.symm

private lemma laurentCoeff_zero_zDeriv_mul_projGe_sub (u v : HolomorphicCircle) :
    laurentCoeff 0 (coordZ * derivCircle u * projGe 1 v) -
        laurentCoeff 0 (coordZ * derivCircle v * projGe 1 u) =
      laurentCoeff 0 (coordZ * derivCircle u * v) := by
  have h1 : laurentCoeff 0 (coordZ * derivCircle u * projGe 1 v) =
      laurentCoeff 0 (projLe (-1) (coordZ * derivCircle u) * v) :=
    (laurentCoeff_zero_projLe_neg_one_mul _ _).symm
  have h2 : laurentCoeff 0 (coordZ * derivCircle v * projGe 1 u) =
      -laurentCoeff 0 (projGe 1 (coordZ * derivCircle u) * v) := by
    rw [mul_comm (coordZ * derivCircle v) (projGe 1 u),
      laurentCoeff_zero_mul_zDeriv (projGe 1 u) v, coordZ_mul_derivCircle_projGe 1 u]
  have hsum : projLe (-1) (coordZ * derivCircle u) + projGe 1 (coordZ * derivCircle u) =
      coordZ * derivCircle u := laurentCoeff_ext fun k ↦ by
    simp only [map_add, laurentCoeff_projLe, laurentCoeff_projGe]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · split_ifs <;> first | omega | ring
  rw [h1, h2, sub_neg_eq_add, ← map_add, ← add_mul, hsum]

private lemma sub_divCircle (f₁ f₂ g : HolomorphicCircle) :
    divCircle (f₁ - f₂) g = divCircle f₁ g - divCircle f₂ g := by
  simp [divCircle_def, sub_mul]

private lemma derivCircle_sq (f : HolomorphicCircle) :
    derivCircle (f ^ 2) = (2 : ℂ) • (f * derivCircle f) := by
  rw [sq, derivCircle_mul, ← two_smul ℂ]

private lemma derivCircle_cube (f : HolomorphicCircle) :
    derivCircle (f ^ 3) = (3 : ℂ) • (f ^ 2 * derivCircle f) := by
  rw [show f ^ 3 = f * f ^ 2 by ring, derivCircle_mul, derivCircle_sq]
  refine evalCircle_ext fun z hz ↦ ?_
  simp only [evalCircle_add, evalCircle_mul, evalCircle_smul, evalCircle_pow _ _ hz]; ring

private lemma todaMetric_eq_laurentCoeff_zero (pt : WCoordM0) (X Y : TodaWTangent) :
    todaMetric pt X Y =
      laurentCoeff 0 (divCircle (X.1 * Y.1) (coordZ * derivCircle pt.w)) +
        X.2.1 * Y.2.2 + X.2.2 * Y.2.1 := by
  rw [todaMetric_apply, circleInt_eq_laurentCoeff_neg_one]
  congr 2
  have hdiv : divCircle (X.1 * Y.1) (coordZ ^ 2 * derivCircle pt.w) =
      coordZInv * divCircle (X.1 * Y.1) (coordZ * derivCircle pt.w) := evalCircle_ext fun z hz ↦ by
    simp only [evalCircle_divCircle _ (coordZ_sq_mul_derivW_nonvanishing pt) hz,
      evalCircle_divCircle _ (coordZ_mul_derivW_nonvanishing pt) hz, evalCircle_mul,
      evalCircle_coordZInv hz, evalCircle_pow _ _ hz, evalCircle_coordZ hz]
    field_simp [ne_zero_of_mem_unitCircle hz,
      isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) z hz]
  rw [hdiv, laurentCoeff_coordZInv_mul, show (-1 : ℤ) + 1 = 0 by omega]

private lemma wDirDerivMetric_eq_laurentCoeff_zero (pt : WCoordM0) (W X Y : TodaWTangent) :
    wDirDerivMetric pt W X Y =
      -laurentCoeff 0 (divCircle (coordZ * derivCircle W.1 * X.1 * Y.1)
        ((coordZ * derivCircle pt.w) ^ 2)) := by
  rw [wDirDerivMetric_def, circleInt_eq_laurentCoeff_neg_one]; congr 1
  have hw0 := derivW_nonvanishing pt
  have hz2w2 := nonvanishing_mul (nonvanishing_pow nonvanishing_coordZ 2) (nonvanishing_pow hw0 2)
  have hp2 := nonvanishing_pow (coordZ_mul_derivW_nonvanishing pt) 2
  have hdiv : divCircle (derivCircle W.1 * X.1 * Y.1) (coordZ ^ 2 * derivCircle pt.w ^ 2) =
      coordZInv * divCircle (coordZ * derivCircle W.1 * X.1 * Y.1)
        ((coordZ * derivCircle pt.w) ^ 2) := evalCircle_ext fun z hz ↦ by
    simp only [evalCircle_divCircle _ hz2w2 hz, evalCircle_divCircle _ hp2 hz, evalCircle_mul,
      evalCircle_coordZInv hz, evalCircle_pow _ _ hz, evalCircle_coordZ hz]
    field_simp [ne_zero_of_mem_unitCircle hz, isNonvanishingOnCircle_iff.mp hw0 z hz]
  rw [hdiv, laurentCoeff_coordZInv_mul, show (-1 : ℤ) + 1 = 0 by omega]

private lemma wDirDerivMetric_symm (pt : WCoordM0) (W X Y : TodaWTangent) :
    wDirDerivMetric pt W X Y = wDirDerivMetric pt W Y X := by
  rw [wDirDerivMetric_def, wDirDerivMetric_def,
    show derivCircle W.1 * X.1 * Y.1 = derivCircle W.1 * Y.1 * X.1 by ring]

private lemma todaLeviCivita_metric_compat (pt : WCoordM0) (W X Y : TodaWTangent) :
    wDirDerivMetric pt W X Y =
      todaMetric pt (todaLeviCivita pt W X) Y + todaMetric pt X (todaLeviCivita pt W Y) := by
  have h1 := todaLeviCivita_koszul pt W X Y
  have h2 := todaLeviCivita_koszul pt W Y X
  rw [todaMetric_symm pt (todaLeviCivita pt W Y) X, wDirDerivMetric_symm pt W Y X] at h2
  linear_combination -(h1 + h2) / 2

/-! ### Axiom 1: `[E, e] = -e` -/

/-- The directional derivative of the Euler vector field along `e` satisfies `D_e E = e`. -/
theorem wDirDerivEuler_todaUnit (pt : WCoordM0) :
    wDirDerivEuler pt todaUnit = todaUnit := by
  rw [wDirDerivEuler_apply, todaUnit_def]
  simp

/-- In constant `w`-coordinate fields, `[E, e] = -D_e E = -e`. -/
theorem lieBracket_eulerField_todaUnit (pt : WCoordM0) :
    -wDirDerivEuler pt todaUnit = -todaUnit := by
  rw [wDirDerivEuler_todaUnit]

/-! ### Axiom 2: Flatness of `∇E` (`∇(∇E) = 0`) -/

/-- The `(1, 1)`-tensor `∇E = (1/2) I - 𝒱` on `TodaWTangent`. -/
def nablaEuler (pt : WCoordM0) : TodaWTangent →ₗ[ℂ] TodaWTangent :=
  (2⁻¹ : ℂ) • LinearMap.id - opV pt

theorem nablaEuler_def (pt : WCoordM0) :
    nablaEuler pt = (2⁻¹ : ℂ) • LinearMap.id - opV pt := (rfl)

@[simp] theorem nablaEuler_apply (pt : WCoordM0) (X : TodaWTangent) :
    nablaEuler pt X = (2⁻¹ : ℂ) • X - opV pt X := (rfl)

/-- Identification of `nablaEuler` with the covariant derivative `∇_X E = D_X E + ∇_X E`. -/
theorem nablaEuler_eq_todaLeviCivita (pt : WCoordM0) (X : TodaWTangent) :
    nablaEuler pt X = wDirDerivEuler pt X + todaLeviCivita pt X (eulerField pt) :=
  (todaLeviCivita_eulerField pt X).symm

/-- Directional derivative `D_X (∇E)(Y)` of the `(1, 1)`-tensor `∇E` in constant `w`-coordinates. -/
def wDirDerivNablaEuler (pt : WCoordM0) (X Y : TodaWTangent) : TodaWTangent :=
  (-coordZ * derivCircle (Y.1 * (divCircle X.1 (coordZ * derivCircle pt.w) -
    divCircle (pt.w * derivCircle X.1) (coordZ * derivCircle pt.w ^ 2))), 0, 0)

theorem wDirDerivNablaEuler_def (pt : WCoordM0) (X Y : TodaWTangent) :
    wDirDerivNablaEuler pt X Y =
      (-coordZ * derivCircle (Y.1 * (divCircle X.1 (coordZ * derivCircle pt.w) -
        divCircle (pt.w * derivCircle X.1) (coordZ * derivCircle pt.w ^ 2))), 0, 0) := (rfl)

/-- Flatness of the endomorphism `∇E`: `(∇_X (∇E))(Y) = 0` for all `X, Y`. -/
theorem todaLeviCivita_nablaEuler_zero (pt : WCoordM0) (X Y : TodaWTangent) :
    wDirDerivNablaEuler pt X Y + todaLeviCivita pt X (nablaEuler pt Y) -
      nablaEuler pt (todaLeviCivita pt X Y) = 0 := by
  have hne : ∀ Z : TodaWTangent,
      nablaEuler pt Z =
        (Z.1 - coordZ * derivCircle (Z.1 * divCircle pt.w (coordZ * derivCircle pt.w)),
          Z.2.1, 0) := fun Z ↦ by
    rw [nablaEuler_apply, opV_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_sub, Prod.smul_fst]; module
    · simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; ring
    · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring
  have hw0 := derivW_nonvanishing pt
  have hzw0 := coordZ_mul_derivW_nonvanishing pt
  have hzw2 := nonvanishing_mul nonvanishing_coordZ (nonvanishing_pow hw0 2)
  have hp2 := nonvanishing_pow hzw0 2
  rw [wDirDerivNablaEuler_def, hne Y, todaLeviCivita_apply, todaLeviCivita_apply, hne]
  refine Prod.ext ?_ (Prod.ext (by simp) (by simp))
  simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_zero]
  have hcomb : ∀ a b c : HolomorphicCircle,
      -coordZ * derivCircle a + -coordZ * derivCircle b -
        (-coordZ * derivCircle c - coordZ * derivCircle
          ((-coordZ * derivCircle c) * divCircle pt.w (coordZ * derivCircle pt.w))) =
      -coordZ * derivCircle (a + b - c +
        coordZ * derivCircle c * divCircle pt.w (coordZ * derivCircle pt.w)) := fun a b c ↦ by
    simp only [map_sub, map_add, neg_mul, mul_neg, map_neg]; ring
  rw [hcomb]
  suffices hzero :
      Y.1 * (divCircle X.1 (coordZ * derivCircle pt.w) -
        divCircle (pt.w * derivCircle X.1) (coordZ * derivCircle pt.w ^ 2)) +
      divCircle (X.1 * (Y.1 -
        coordZ * derivCircle (Y.1 * divCircle pt.w (coordZ * derivCircle pt.w))))
        (coordZ * derivCircle pt.w) -
      divCircle (X.1 * Y.1) (coordZ * derivCircle pt.w) +
      coordZ * derivCircle (divCircle (X.1 * Y.1) (coordZ * derivCircle pt.w)) *
        divCircle pt.w (coordZ * derivCircle pt.w) = 0 by
    rw [hzero, map_zero, mul_zero]
  rw [derivCircle_mul Y.1, derivCircle_divCircle pt.w hzw0, derivCircle_divCircle (X.1 * Y.1) hzw0,
    derivCircle_mul X.1 Y.1, derivCircle_mul coordZ (derivCircle pt.w), derivCircle_coordZ, mul_one]
  refine evalCircle_ext fun z hz ↦ ?_
  simp only [evalCircle_sub, evalCircle_add, evalCircle_mul, evalCircle_zero,
    evalCircle_divCircle _ hzw0 hz, evalCircle_divCircle _ hzw2 hz, evalCircle_divCircle _ hp2 hz,
    evalCircle_pow _ _ hz, evalCircle_coordZ hz]
  field_simp [ne_zero_of_mem_unitCircle hz, isNonvanishingOnCircle_iff.mp hw0 z hz]; ring

/-! ### Axiom 3: Homogeneity of the product (`L_E(·) = ·`) -/

/-- Directional derivative `D_W (X · Y)` of the tangent product `todaMul` in constant
`w`-coordinate vector fields, obtained by differentiating every factor of `todaMul_apply` along
`W = (W_w, W_v, W_u)`. -/
def wDirDerivMul (pt : WCoordM0) (W X Y : TodaWTangent) : TodaWTangent :=
  let zw' := coordZ * derivCircle pt.w
  let dZw' := coordZ * derivCircle W.1
  let qY := divCircle Y.1 zw'
  let dqY := -divCircle (Y.1 * dZw') (zw' ^ 2)
  (X.1 * (-projGe 1 dZw' * qY - projGe 1 zw' * dqY + coordZ * dqY +
      ((Complex.exp pt.u * W.2.2) • coordZInv) * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
      (Complex.exp pt.u • coordZInv) * dqY) +
    dZw' * (projLe (-1) (projGe 1 X.1 * qY) - projGe 0 (projLe 0 X.1 * qY) +
      ((Complex.exp pt.u * X.2.2) • coordZInv) * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
      X.2.1 • qY) +
    zw' * (projLe (-1) (projGe 1 X.1 * dqY) - projGe 0 (projLe 0 X.1 * dqY) +
      ((Complex.exp pt.u * W.2.2 * X.2.2) • coordZInv) *
        (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
      ((Complex.exp pt.u * X.2.2) • coordZInv) * dqY + X.2.1 • dqY),
   laurentCoeff 1 ((Complex.exp pt.u * W.2.2) • ((X.1 + X.2.2 • zw') *
        (qY + algebraMap ℂ HolomorphicCircle Y.2.2)) +
      Complex.exp pt.u • ((X.2.2 • dZw') * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
        (X.1 + X.2.2 • zw') * dqY)) -
    Complex.exp pt.u * W.2.2 * X.2.2 * Y.2.2,
   laurentCoeff 0 (X.1 * dqY))

theorem wDirDerivMul_def (pt : WCoordM0) (W X Y : TodaWTangent) :
    wDirDerivMul pt W X Y =
      let zw' := coordZ * derivCircle pt.w
      let dZw' := coordZ * derivCircle W.1
      let qY := divCircle Y.1 zw'
      let dqY := -divCircle (Y.1 * dZw') (zw' ^ 2)
      (X.1 * (-projGe 1 dZw' * qY - projGe 1 zw' * dqY + coordZ * dqY +
          ((Complex.exp pt.u * W.2.2) • coordZInv) *
            (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
          (Complex.exp pt.u • coordZInv) * dqY) +
        dZw' * (projLe (-1) (projGe 1 X.1 * qY) - projGe 0 (projLe 0 X.1 * qY) +
          ((Complex.exp pt.u * X.2.2) • coordZInv) *
            (qY + algebraMap ℂ HolomorphicCircle Y.2.2) + X.2.1 • qY) +
        zw' * (projLe (-1) (projGe 1 X.1 * dqY) - projGe 0 (projLe 0 X.1 * dqY) +
          ((Complex.exp pt.u * W.2.2 * X.2.2) • coordZInv) *
            (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
          ((Complex.exp pt.u * X.2.2) • coordZInv) * dqY + X.2.1 • dqY),
       laurentCoeff 1 ((Complex.exp pt.u * W.2.2) • ((X.1 + X.2.2 • zw') *
            (qY + algebraMap ℂ HolomorphicCircle Y.2.2)) +
          Complex.exp pt.u • ((X.2.2 • dZw') * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
            (X.1 + X.2.2 • zw') * dqY)) -
        Complex.exp pt.u * W.2.2 * X.2.2 * Y.2.2,
       laurentCoeff 0 (X.1 * dqY)) := (rfl)

/-- Consistency of `wDirDerivMul` with `wDirDerivMetric` under `du(X · Y) = η(X, Y)`. -/
theorem dCoordU_wDirDerivMul (pt : WCoordM0) (W X Y : TodaWTangent) :
    dCoordU (wDirDerivMul pt W X Y) = wDirDerivMetric pt W X Y := by
  rw [dCoordU_apply, wDirDerivMul_def, wDirDerivMetric_eq_laurentCoeff_zero]; dsimp only
  rw [mul_neg, map_neg]; congr 1
  have hp2 := nonvanishing_pow (coordZ_mul_derivW_nonvanishing pt) 2
  congr 1; exact evalCircle_ext fun z hz ↦ by
    simp only [evalCircle_mul, evalCircle_divCircle _ hp2 hz]; ring

private lemma dZw_euler_add_zDeriv (pt : WCoordM0) :
    let zw' := coordZ * derivCircle pt.w
    coordZ * derivCircle (eulerField pt).1 + coordZ * derivCircle zw' = zw' := by
  dsimp only; rw [eulerField_def, map_sub, mul_sub]; ring

private lemma dqY_euler_add_zDeriv (pt : WCoordM0) (Y : TodaWTangent) :
    let zw' := coordZ * derivCircle pt.w
    let qY := divCircle Y.1 zw'
    let dqY := -divCircle (Y.1 * (coordZ * derivCircle (eulerField pt).1)) (zw' ^ 2)
    dqY + coordZ * derivCircle qY = divCircle (coordZ * derivCircle Y.1) zw' - qY := by
  dsimp only
  have hzw0 := coordZ_mul_derivW_nonvanishing pt
  have hp2 := nonvanishing_pow hzw0 2
  have hdE := congrArg (fun f ↦ f) (dZw_euler_add_zDeriv pt)
  rw [derivCircle_divCircle Y.1 hzw0]
  refine evalCircle_ext fun z hz ↦ ?_
  have hdEz := congrArg (fun f ↦ evalCircle f z) hdE
  simp only [evalCircle_add, evalCircle_mul, evalCircle_coordZ hz] at hdEz
  simp only [evalCircle_add, evalCircle_sub, evalCircle_neg, evalCircle_mul,
    evalCircle_divCircle _ hzw0 hz, evalCircle_divCircle _ hp2 hz, evalCircle_pow _ _ hz,
    evalCircle_coordZ hz]
  have hz0 := ne_zero_of_mem_unitCircle hz
  have hwz := isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) z hz
  have h1 : z * evalCircle (derivCircle (eulerField pt).1) z =
      z * evalCircle (derivCircle pt.w) z -
        z * evalCircle (derivCircle (coordZ * derivCircle pt.w)) z :=
    eq_sub_of_add_eq hdEz
  rw [h1]; field_simp [hz0, hwz]; ring

private lemma lieDeriv_eulerField_todaMul_fst (pt : WCoordM0) (X Y : TodaWTangent) :
    let δX : TodaWTangent := (coordZ * derivCircle X.1, 0, X.2.2)
    let δY : TodaWTangent := (coordZ * derivCircle Y.1, 0, Y.2.2)
    (wDirDerivMul pt (eulerField pt) X Y).1 + coordZ * derivCircle (todaMul pt X Y).1 =
      (todaMul pt δX Y).1 + (todaMul pt X δY).1 := by
  dsimp only
  set zw' := coordZ * derivCircle pt.w
  set dZw' := coordZ * derivCircle (eulerField pt).1
  set qY := divCircle Y.1 zw'
  set dqY := -divCircle (Y.1 * dZw') (zw' ^ 2)
  set qDY := divCircle (coordZ * derivCircle Y.1) zw'
  have hzw0 := coordZ_mul_derivW_nonvanishing pt
  have hw0 := derivW_nonvanishing pt
  have hp2 := nonvanishing_pow hzw0 2
  have hdp : dZw' + coordZ * derivCircle zw' = zw' := dZw_euler_add_zDeriv pt
  have hdq : dqY + coordZ * derivCircle qY = qDY - qY := dqY_euler_add_zDeriv pt Y
  have hdp_proj : projGe 1 dZw' + coordZ * derivCircle (projGe 1 zw') = projGe 1 zw' := by
    rw [coordZ_mul_derivCircle_projGe 1 zw', ← map_add, hdp]
  have hz_qY : divCircle Y.1 (derivCircle pt.w) = coordZ * qY := evalCircle_ext fun z hz ↦ by
    simp only [qY, zw', evalCircle_divCircle _ hw0 hz, evalCircle_divCircle _ hzw0 hz,
      evalCircle_mul, evalCircle_coordZ hz]
    field_simp [ne_zero_of_mem_unitCircle hz, isNonvanishingOnCircle_iff.mp hw0 z hz]
  have hz_qDY : divCircle (coordZ * derivCircle Y.1) (derivCircle pt.w) = coordZ * qDY :=
    evalCircle_ext fun z hz ↦ by
      simp only [qDY, zw', evalCircle_divCircle _ hw0 hz, evalCircle_divCircle _ hzw0 hz,
        evalCircle_mul, evalCircle_coordZ hz]
      field_simp [ne_zero_of_mem_unitCircle hz, isNonvanishingOnCircle_iff.mp hw0 z hz]
  have hz_zinv : coordZ * derivCircle coordZInv = -coordZInv := evalCircle_ext fun z hz ↦ by
    simp only [derivCircle_coordZInv, evalCircle_mul, evalCircle_neg, evalCircle_pow _ _ hz,
      evalCircle_coordZ hz, evalCircle_coordZInv hz]
    field_simp [ne_zero_of_mem_unitCircle hz]
  have hE_u : (eulerField pt).2.2 = 2 := by rw [eulerField_def]
  have hpart1 :
      coordZ * derivCircle (projGe 1 Y.1 - projGe 1 zw' * qY + coordZ * qY +
          (Complex.exp pt.u • coordZInv) * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
          algebraMap ℂ HolomorphicCircle Y.2.1) +
        (-projGe 1 dZw' * qY - projGe 1 zw' * dqY + coordZ * dqY +
          ((Complex.exp pt.u * 2) • coordZInv) * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
          (Complex.exp pt.u • coordZInv) * dqY) =
      projGe 1 (coordZ * derivCircle Y.1) - projGe 1 zw' * qDY + coordZ * qDY +
        (Complex.exp pt.u • coordZInv) * (qDY + algebraMap ℂ HolomorphicCircle Y.2.2) := by
    simp only [map_add, map_sub, derivCircle_mul, derivCircle_algebraMap, derivCircle.map_smul,
      derivCircle_coordZ, mul_one, add_zero]
    rw [mul_add, mul_add, mul_sub,
      show coordZ * derivCircle (projGe 1 Y.1) = projGe 1 (coordZ * derivCircle Y.1) from
        coordZ_mul_derivCircle_projGe 1 Y.1]
    have hD1 : coordZ * (projGe 1 zw' * derivCircle qY + qY * derivCircle (projGe 1 zw')) =
        projGe 1 zw' * (coordZ * derivCircle qY) + qY * (coordZ * derivCircle (projGe 1 zw')) := by
      ring
    have hD2 : coordZ * (coordZ * derivCircle qY + qY) =
        coordZ * (coordZ * derivCircle qY) + coordZ * qY := by ring
    have hD3 : coordZ * (Complex.exp pt.u • coordZInv * derivCircle qY +
        (qY + algebraMap ℂ HolomorphicCircle Y.2.2) * (Complex.exp pt.u • derivCircle coordZInv)) =
        (Complex.exp pt.u • coordZInv) * (coordZ * derivCircle qY) +
        (qY + algebraMap ℂ HolomorphicCircle Y.2.2) *
          (Complex.exp pt.u • (coordZ * derivCircle coordZInv)) := by
      refine evalCircle_ext fun z _ ↦ ?_
      simp only [evalCircle_add, evalCircle_mul, evalCircle_smul]; ring
    rw [hD1, hD2, hD3, hz_zinv]
    refine evalCircle_ext fun z hz ↦ ?_
    have hdpz := congrArg (fun f ↦ evalCircle f z) hdp_proj
    have hdqz := congrArg (fun f ↦ evalCircle f z) hdq
    simp only [evalCircle_add, evalCircle_sub, evalCircle_mul] at hdpz hdqz
    simp only [evalCircle_add, evalCircle_sub, evalCircle_neg, evalCircle_mul, evalCircle_smul,
      evalCircle_algebraMap _ hz]
    linear_combination -evalCircle qY z * hdpz - evalCircle (projGe 1 zw') z * hdqz +
      evalCircle coordZ z * hdqz + Complex.exp pt.u * evalCircle coordZInv z * hdqz
  have hpart2 :
      coordZ * derivCircle (projLe (-1) (projGe 1 X.1 * qY) - projGe 0 (projLe 0 X.1 * qY) +
          ((Complex.exp pt.u * X.2.2) • coordZInv) *
            (qY + algebraMap ℂ HolomorphicCircle Y.2.2) + X.2.1 • qY) +
        (projLe (-1) (projGe 1 X.1 * dqY) - projGe 0 (projLe 0 X.1 * dqY) +
          ((Complex.exp pt.u * 2 * X.2.2) • coordZInv) *
            (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
          ((Complex.exp pt.u * X.2.2) • coordZInv) * dqY + X.2.1 • dqY) +
        (projLe (-1) (projGe 1 X.1 * qY) - projGe 0 (projLe 0 X.1 * qY) +
          ((Complex.exp pt.u * X.2.2) • coordZInv) *
            (qY + algebraMap ℂ HolomorphicCircle Y.2.2) + X.2.1 • qY) =
      (projLe (-1) (projGe 1 (coordZ * derivCircle X.1) * qY) -
          projGe 0 (projLe 0 (coordZ * derivCircle X.1) * qY) +
          ((Complex.exp pt.u * X.2.2) • coordZInv) *
            (qY + algebraMap ℂ HolomorphicCircle Y.2.2)) +
        (projLe (-1) (projGe 1 X.1 * qDY) - projGe 0 (projLe 0 X.1 * qDY) +
          ((Complex.exp pt.u * X.2.2) • coordZInv) *
            (qDY + algebraMap ℂ HolomorphicCircle Y.2.2) + X.2.1 • qDY) := by
    have hL1 : coordZ * derivCircle (projLe (-1) (projGe 1 X.1 * qY)) +
          projLe (-1) (projGe 1 X.1 * dqY) + projLe (-1) (projGe 1 X.1 * qY) =
        projLe (-1) (projGe 1 (coordZ * derivCircle X.1) * qY) +
          projLe (-1) (projGe 1 X.1 * qDY) := by
      rw [coordZ_mul_derivCircle_projLe (-1), derivCircle_mul, ← map_add, ← map_add, ← map_add]
      congr 1
      have h1 : coordZ * (projGe 1 X.1 * derivCircle qY + qY * derivCircle (projGe 1 X.1)) =
          projGe 1 X.1 * (coordZ * derivCircle qY) +
            (coordZ * derivCircle (projGe 1 X.1)) * qY := by ring
      rw [h1, coordZ_mul_derivCircle_projGe 1 X.1]
      linear_combination projGe 1 X.1 * hdq
    have hL2 : coordZ * derivCircle (projGe 0 (projLe 0 X.1 * qY)) +
          projGe 0 (projLe 0 X.1 * dqY) + projGe 0 (projLe 0 X.1 * qY) =
        projGe 0 (projLe 0 (coordZ * derivCircle X.1) * qY) +
          projGe 0 (projLe 0 X.1 * qDY) := by
      rw [coordZ_mul_derivCircle_projGe 0, derivCircle_mul, ← map_add, ← map_add, ← map_add]
      congr 1
      have h1 : coordZ * (projLe 0 X.1 * derivCircle qY + qY * derivCircle (projLe 0 X.1)) =
          projLe 0 X.1 * (coordZ * derivCircle qY) +
            (coordZ * derivCircle (projLe 0 X.1)) * qY := by ring
      rw [h1, coordZ_mul_derivCircle_projLe 0 X.1]
      linear_combination projLe 0 X.1 * hdq
    have hL3 : coordZ * derivCircle (((Complex.exp pt.u * X.2.2) • coordZInv) *
            (qY + algebraMap ℂ HolomorphicCircle Y.2.2) + X.2.1 • qY) +
          (((Complex.exp pt.u * 2 * X.2.2) • coordZInv) *
            (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
            ((Complex.exp pt.u * X.2.2) • coordZInv) * dqY + X.2.1 • dqY) +
          (((Complex.exp pt.u * X.2.2) • coordZInv) *
            (qY + algebraMap ℂ HolomorphicCircle Y.2.2) + X.2.1 • qY) =
        ((Complex.exp pt.u * X.2.2) • coordZInv) * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
          ((Complex.exp pt.u * X.2.2) • coordZInv) * (qDY + algebraMap ℂ HolomorphicCircle Y.2.2) +
          X.2.1 • qDY := by
      simp only [map_add, derivCircle_mul, derivCircle_algebraMap, derivCircle.map_smul, add_zero]
      have h3a : coordZ * ((Complex.exp pt.u * X.2.2) • coordZInv * derivCircle qY +
          (qY + algebraMap ℂ HolomorphicCircle Y.2.2) *
            ((Complex.exp pt.u * X.2.2) • derivCircle coordZInv) + X.2.1 • derivCircle qY) =
          ((Complex.exp pt.u * X.2.2) • coordZInv) * (coordZ * derivCircle qY) +
          (qY + algebraMap ℂ HolomorphicCircle Y.2.2) *
            ((Complex.exp pt.u * X.2.2) • (coordZ * derivCircle coordZInv)) +
          X.2.1 • (coordZ * derivCircle qY) := evalCircle_ext fun z _ ↦ by
        simp only [evalCircle_add, evalCircle_mul, evalCircle_smul]; ring
      rw [h3a, hz_zinv]
      refine evalCircle_ext fun z hz ↦ ?_
      have hdqz := congrArg (fun f ↦ evalCircle f z) hdq
      simp only [evalCircle_add, evalCircle_sub, evalCircle_mul] at hdqz
      simp only [evalCircle_add, evalCircle_neg, evalCircle_mul, evalCircle_smul,
        evalCircle_algebraMap _ hz]
      linear_combination (Complex.exp pt.u * X.2.2 * evalCircle coordZInv z + X.2.1) * hdqz
    rw [show projLe (-1) (projGe 1 X.1 * qY) - projGe 0 (projLe 0 X.1 * qY) +
          ((Complex.exp pt.u * X.2.2) • coordZInv) *
            (qY + algebraMap ℂ HolomorphicCircle Y.2.2) + X.2.1 • qY =
        (projLe (-1) (projGe 1 X.1 * qY) - projGe 0 (projLe 0 X.1 * qY)) +
          (((Complex.exp pt.u * X.2.2) • coordZInv) *
            (qY + algebraMap ℂ HolomorphicCircle Y.2.2) + X.2.1 • qY) by ring,
      map_add, map_sub, mul_add, mul_sub]
    linear_combination hL1 - hL2 + hL3
  rw [wDirDerivMul_def, todaMul_apply, todaMul_apply, todaMul_apply]
  dsimp only
  rw [hE_u, hz_qY, hz_qDY]
  set A := projGe 1 Y.1 - projGe 1 zw' * qY + coordZ * qY +
    (Complex.exp pt.u • coordZInv) * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
    algebraMap ℂ HolomorphicCircle Y.2.1
  set B := projLe (-1) (projGe 1 X.1 * qY) - projGe 0 (projLe 0 X.1 * qY) +
    ((Complex.exp pt.u * X.2.2) • coordZInv) * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
    X.2.1 • qY
  rw [map_add, derivCircle_mul X.1 A, derivCircle_mul zw' B]
  have hLHS :
      coordZ * (X.1 * derivCircle A + A * derivCircle X.1 +
        (zw' * derivCircle B + B * derivCircle zw')) =
      (coordZ * derivCircle X.1) * A + X.1 * (coordZ * derivCircle A) +
        (coordZ * derivCircle zw') * B + zw' * (coordZ * derivCircle B) := by ring
  rw [hLHS]
  simp only [map_zero, add_zero, zero_smul]
  linear_combination X.1 * hpart1 + zw' * hpart2 + hdp * B

private lemma lieDeriv_eulerField_todaMul_snd (pt : WCoordM0) (X Y : TodaWTangent) :
    let δX : TodaWTangent := (coordZ * derivCircle X.1, 0, X.2.2)
    let δY : TodaWTangent := (coordZ * derivCircle Y.1, 0, Y.2.2)
    (wDirDerivMul pt (eulerField pt) X Y).2.1 =
      (todaMul pt δX Y).2.1 + (todaMul pt X δY).2.1 := by
  dsimp only
  set zw' := coordZ * derivCircle pt.w
  set dZw' := coordZ * derivCircle (eulerField pt).1
  set qY := divCircle Y.1 zw'
  set dqY := -divCircle (Y.1 * dZw') (zw' ^ 2)
  set qDY := divCircle (coordZ * derivCircle Y.1) zw'
  have hdp : dZw' + coordZ * derivCircle zw' = zw' := dZw_euler_add_zDeriv pt
  have hdq : dqY + coordZ * derivCircle qY = qDY - qY := dqY_euler_add_zDeriv pt Y
  set F : HolomorphicCircle :=
    (X.1 + X.2.2 • zw') * (qY + algebraMap ℂ HolomorphicCircle Y.2.2)
  have hF1 : laurentCoeff 1 (coordZ * derivCircle F) = laurentCoeff 1 F := by
    rw [laurentCoeff_coordZ_mul_derivCircle]; simp
  have hE_u : (eulerField pt).2.2 = 2 := by rw [eulerField_def]
  have hid :
      (Complex.exp pt.u * 2) • F +
        Complex.exp pt.u • ((X.2.2 • dZw') * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
          (X.1 + X.2.2 • zw') * dqY) +
        Complex.exp pt.u • (coordZ * derivCircle F) =
      Complex.exp pt.u • F +
        Complex.exp pt.u • ((coordZ * derivCircle X.1 + X.2.2 • zw') *
          (qY + algebraMap ℂ HolomorphicCircle Y.2.2)) +
        Complex.exp pt.u • ((X.1 + X.2.2 • zw') *
          (qDY + algebraMap ℂ HolomorphicCircle Y.2.2)) := by
    have hdF : coordZ * derivCircle F =
        (coordZ * derivCircle X.1 + X.2.2 • (coordZ * derivCircle zw')) *
          (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
        (X.1 + X.2.2 • zw') * (coordZ * derivCircle qY) := by
      dsimp only [F]
      simp only [derivCircle_mul, map_add, derivCircle.map_smul, derivCircle_algebraMap, add_zero]
      refine evalCircle_ext fun z _ ↦ ?_
      simp only [evalCircle_add, evalCircle_mul, evalCircle_smul]; ring
    rw [hdF]
    refine evalCircle_ext fun z hz ↦ ?_
    have hdpz := congrArg (fun f ↦ evalCircle f z) hdp
    have hdqz := congrArg (fun f ↦ evalCircle f z) hdq
    simp only [evalCircle_add, evalCircle_sub, evalCircle_mul] at hdpz hdqz
    simp only [F, evalCircle_add, evalCircle_mul, evalCircle_smul, evalCircle_algebraMap _ hz]
    linear_combination
      Complex.exp pt.u * X.2.2 * (evalCircle qY z + Y.2.2) * hdpz +
      Complex.exp pt.u * (evalCircle X.1 z + X.2.2 * evalCircle zw' z) * hdqz
  have hlc := congrArg (laurentCoeff 1) hid
  simp only [map_add, map_smul, hF1] at hlc
  rw [wDirDerivMul_def, todaMul_apply, todaMul_apply]; dsimp only
  rw [hE_u]
  change laurentCoeff 1 ((Complex.exp pt.u * 2) • F +
      Complex.exp pt.u • ((X.2.2 • dZw') * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
        (X.1 + X.2.2 • zw') * dqY)) - Complex.exp pt.u * 2 * X.2.2 * Y.2.2 = _
  simp only [map_add, map_smul, smul_eq_mul] at hlc ⊢
  linear_combination hlc

private lemma lieDeriv_eulerField_todaMul_thd (pt : WCoordM0) (X Y : TodaWTangent) :
    let δX : TodaWTangent := (coordZ * derivCircle X.1, 0, X.2.2)
    let δY : TodaWTangent := (coordZ * derivCircle Y.1, 0, Y.2.2)
    (wDirDerivMul pt (eulerField pt) X Y).2.2 + (todaMul pt X Y).2.2 =
      (todaMul pt δX Y).2.2 + (todaMul pt X δY).2.2 := by
  dsimp only
  have hdq := dqY_euler_add_zDeriv pt Y; dsimp only at hdq
  have h0 := laurentCoeff_zero_zDeriv (X.1 * divCircle Y.1 (coordZ * derivCircle pt.w))
  have hid :
      X.1 * -divCircle (Y.1 * (coordZ * derivCircle (eulerField pt).1))
          ((coordZ * derivCircle pt.w) ^ 2) +
        X.1 * divCircle Y.1 (coordZ * derivCircle pt.w) +
        coordZ * derivCircle (X.1 * divCircle Y.1 (coordZ * derivCircle pt.w)) =
      coordZ * derivCircle X.1 * divCircle Y.1 (coordZ * derivCircle pt.w) +
        X.1 * divCircle (coordZ * derivCircle Y.1) (coordZ * derivCircle pt.w) := by
    rw [derivCircle_mul]
    have h1 : coordZ * (X.1 * derivCircle (divCircle Y.1 (coordZ * derivCircle pt.w)) +
          divCircle Y.1 (coordZ * derivCircle pt.w) * derivCircle X.1) =
        X.1 * (coordZ * derivCircle (divCircle Y.1 (coordZ * derivCircle pt.w))) +
          coordZ * derivCircle X.1 * divCircle Y.1 (coordZ * derivCircle pt.w) := by ring
    rw [h1]; linear_combination X.1 * hdq
  have hlc := congrArg (laurentCoeff 0) hid
  simp only [map_add, h0, add_zero] at hlc
  rw [wDirDerivMul_def, todaMul_apply, todaMul_apply, todaMul_apply]; dsimp only
  linear_combination hlc

/-- Degree-1 homogeneity of `todaMul` along the Euler vector field: `L_E(·) = ·`. -/
theorem lieDeriv_eulerField_todaMul (pt : WCoordM0) (X Y : TodaWTangent) :
    wDirDerivMul pt (eulerField pt) X Y - wDirDerivEuler pt (todaMul pt X Y) +
      todaMul pt (wDirDerivEuler pt X) Y + todaMul pt X (wDirDerivEuler pt Y) =
      todaMul pt X Y := by
  let δ : TodaWTangent → TodaWTangent := fun Z ↦ (coordZ * derivCircle Z.1, 0, Z.2.2)
  have hδ : ∀ Z : TodaWTangent, wDirDerivEuler pt Z = Z - δ Z := fun Z ↦
    Prod.ext (by simp [wDirDerivEuler_apply, δ])
      (Prod.ext (by simp [wDirDerivEuler_apply, δ]) (by simp [wDirDerivEuler_apply, δ]))
  rw [hδ (todaMul pt X Y), hδ X, hδ Y, map_sub, LinearMap.sub_apply, map_sub]
  have hred : wDirDerivMul pt (eulerField pt) X Y - (todaMul pt X Y - δ (todaMul pt X Y)) +
      (todaMul pt X Y - todaMul pt (δ X) Y) + (todaMul pt X Y - todaMul pt X (δ Y)) =
      todaMul pt X Y ↔
      wDirDerivMul pt (eulerField pt) X Y + δ (todaMul pt X Y) =
        todaMul pt (δ X) Y + todaMul pt X (δ Y) := by
    constructor <;> intro h
    · linear_combination h
    · linear_combination h
  rw [hred]
  exact Prod.ext (lieDeriv_eulerField_todaMul_fst pt X Y)
    (Prod.ext (by simpa [δ] using lieDeriv_eulerField_todaMul_snd pt X Y)
      (by simpa [δ] using lieDeriv_eulerField_todaMul_thd pt X Y))

/-! ### Axiom 4: Potentiality / total symmetry of `∇c` -/

/-- Directional derivative `D_W c(X, Y, Z)` of the cubic tensor `c(X, Y, Z) = η(X · Y, Z)` in
constant `w`-coordinate vector fields. -/
def wDirDerivC (pt : WCoordM0) (W X Y Z : TodaWTangent) : ℂ :=
  wDirDerivMetric pt W (todaMul pt X Y) Z + todaMetric pt (wDirDerivMul pt W X Y) Z

theorem wDirDerivC_def (pt : WCoordM0) (W X Y Z : TodaWTangent) :
    wDirDerivC pt W X Y Z =
      wDirDerivMetric pt W (todaMul pt X Y) Z + todaMetric pt (wDirDerivMul pt W X Y) Z := (rfl)

/-- Covariant derivative `(∇_W c)(X, Y, Z)` of the cubic tensor `c(X, Y, Z) = η(X · Y, Z)`. -/
def nablaC (pt : WCoordM0) (W X Y Z : TodaWTangent) : ℂ :=
  wDirDerivC pt W X Y Z -
    todaMetric pt (todaMul pt (todaLeviCivita pt W X) Y) Z -
    todaMetric pt (todaMul pt X (todaLeviCivita pt W Y)) Z -
    todaMetric pt (todaMul pt X Y) (todaLeviCivita pt W Z)

theorem nablaC_def (pt : WCoordM0) (W X Y Z : TodaWTangent) :
    nablaC pt W X Y Z =
      wDirDerivC pt W X Y Z -
        todaMetric pt (todaMul pt (todaLeviCivita pt W X) Y) Z -
        todaMetric pt (todaMul pt X (todaLeviCivita pt W Y)) Z -
        todaMetric pt (todaMul pt X Y) (todaLeviCivita pt W Z) := (rfl)

private def symProjNum (a b c : HolomorphicCircle) : HolomorphicCircle :=
  a * projGe 1 b * c + projGe 1 a * b * projGe 1 c - projLe 0 a * b * projLe 0 c

private lemma symProjNum_eq (a b c : HolomorphicCircle) :
    symProjNum a b c =
      (2 : ℂ) • (projGe 1 a * projGe 1 b * projGe 1 c) +
        projGe 1 a * projGe 1 b * projLe 0 c + projGe 1 a * projLe 0 b * projGe 1 c +
        projLe 0 a * projGe 1 b * projGe 1 c - projLe 0 a * projLe 0 b * projLe 0 c := by
  dsimp only [symProjNum]
  set ap := projGe 1 a; set am := projLe 0 a
  set bp := projGe 1 b; set bm := projLe 0 b
  set cp := projGe 1 c; set cm := projLe 0 c
  have ha : a = am + ap := (projLe_zero_add_projGe_one a).symm
  have hb : b = bm + bp := (projLe_zero_add_projGe_one b).symm
  have hc : c = cm + cp := (projLe_zero_add_projGe_one c).symm
  rw [ha, hb, hc, two_smul]; ring

private lemma symProjNum_swap12 (a b c : HolomorphicCircle) :
    symProjNum a b c = symProjNum b a c := by
  rw [symProjNum_eq, symProjNum_eq, two_smul, two_smul]; ring

private lemma symProjNum_swap23 (a b c : HolomorphicCircle) :
    symProjNum a b c = symProjNum a c b := by
  rw [symProjNum_eq, symProjNum_eq, two_smul, two_smul]; ring

private def cubicV (pt : WCoordM0) (X Y Z : TodaWTangent) : ℂ :=
  X.2.1 * todaMetric pt Y Z + Y.2.1 * todaMetric pt X Z + Z.2.1 * todaMetric pt X Y -
    (X.2.1 * Y.2.1 * Z.2.2 + X.2.1 * Z.2.1 * Y.2.2 + Y.2.1 * Z.2.1 * X.2.2)

private def cubicEu (pt : WCoordM0) (X Y Z : TodaWTangent) : ℂ :=
  let p := coordZ * derivCircle pt.w
  let aX := divCircle X.1 p + algebraMap ℂ HolomorphicCircle X.2.2
  let aY := divCircle Y.1 p + algebraMap ℂ HolomorphicCircle Y.2.2
  let aZ := divCircle Z.1 p + algebraMap ℂ HolomorphicCircle Z.2.2
  Complex.exp pt.u * (laurentCoeff 0 (derivCircle pt.w * aX * aY * aZ) - X.2.2 * Y.2.2 * Z.2.2)

private def cubicZ (pt : WCoordM0) (X Y Z : TodaWTangent) : ℂ :=
  laurentCoeff 0 (divCircle (coordZ * X.1 * Y.1 * Z.1) ((coordZ * derivCircle pt.w) ^ 2))

private def cubicProj (pt : WCoordM0) (X Y Z : TodaWTangent) : ℂ :=
  let p := coordZ * derivCircle pt.w
  laurentCoeff 0 (divCircle (symProjNum X.1 Y.1 Z.1) p -
    divCircle (projGe 1 p * X.1 * Y.1 * Z.1) (p ^ 2))

private lemma cubic_decomp (pt : WCoordM0) (X Y Z : TodaWTangent) :
    todaMetric pt (todaMul pt X Y) Z =
      cubicV pt X Y Z + cubicEu pt X Y Z + cubicZ pt X Y Z + cubicProj pt X Y Z := by
  set p := coordZ * derivCircle pt.w
  set qY := divCircle Y.1 p
  have hw0 := derivW_nonvanishing pt
  have hp0 : IsNonvanishingOnCircle p := coordZ_mul_derivW_nonvanishing pt
  have hp2 : IsNonvanishingOnCircle (p ^ 2) := nonvanishing_pow hp0 2
  rw [todaMetric_eq_laurentCoeff_zero, todaMul_apply]; dsimp only
  have hsplit : divCircle ((X.1 * (projGe 1 Y.1 - projGe 1 p * qY +
        divCircle Y.1 (derivCircle pt.w) +
        (Complex.exp pt.u • coordZInv) * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
        algebraMap ℂ HolomorphicCircle Y.2.1) +
      p * (projLe (-1) (projGe 1 X.1 * qY) - projGe 0 (projLe 0 X.1 * qY) +
        ((Complex.exp pt.u * X.2.2) • coordZInv) * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) +
        X.2.1 • qY)) * Z.1) p =
      (divCircle (X.1 * projGe 1 Y.1 * Z.1) p - divCircle (projGe 1 p * X.1 * Y.1 * Z.1) (p ^ 2)) +
      (projLe (-1) (projGe 1 X.1 * qY) * Z.1 - projGe 0 (projLe 0 X.1 * qY) * Z.1) +
      divCircle (coordZ * X.1 * Y.1 * Z.1) (p ^ 2) +
      Complex.exp pt.u • (derivCircle pt.w * (divCircle X.1 p +
        algebraMap ℂ HolomorphicCircle X.2.2) * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) *
        divCircle Z.1 p) +
      (Y.2.1 • divCircle (X.1 * Z.1) p + X.2.1 • divCircle (Y.1 * Z.1) p) := by
    refine evalCircle_ext fun z hz ↦ ?_
    simp only [qY, evalCircle_add, evalCircle_sub, evalCircle_mul, evalCircle_smul,
      evalCircle_divCircle _ hp0 hz, evalCircle_divCircle _ hw0 hz, evalCircle_divCircle _ hp2 hz,
      evalCircle_pow _ _ hz, evalCircle_coordZ hz, evalCircle_coordZInv hz,
      evalCircle_algebraMap _ hz, p]
    field_simp [ne_zero_of_mem_unitCircle hz, isNonvanishingOnCircle_iff.mp hw0 z hz]; ring
  rw [hsplit]
  simp only [map_add, map_sub, map_smul, smul_eq_mul]
  have hp1 : laurentCoeff 0 (projLe (-1) (projGe 1 X.1 * qY) * Z.1) =
      laurentCoeff 0 (divCircle (projGe 1 X.1 * Y.1 * projGe 1 Z.1) p) := by
    rw [laurentCoeff_zero_projLe_neg_one_mul]
    congr 1; exact evalCircle_ext fun z hz ↦ by
      simp only [qY, evalCircle_mul, evalCircle_divCircle _ hp0 hz]; ring
  have hp2' : laurentCoeff 0 (projGe 0 (projLe 0 X.1 * qY) * Z.1) =
      laurentCoeff 0 (divCircle (projLe 0 X.1 * Y.1 * projLe 0 Z.1) p) := by
    rw [laurentCoeff_zero_projGe_zero_mul]
    congr 1; exact evalCircle_ext fun z hz ↦ by
      simp only [qY, evalCircle_mul, evalCircle_divCircle _ hp0 hz]; ring
  have hlc1 : Complex.exp pt.u * laurentCoeff 1 ((X.1 + X.2.2 • p) *
        (qY + algebraMap ℂ HolomorphicCircle Y.2.2)) * Z.2.2 =
      Complex.exp pt.u * laurentCoeff 0 (derivCircle pt.w *
        (divCircle X.1 p + algebraMap ℂ HolomorphicCircle X.2.2) *
        (qY + algebraMap ℂ HolomorphicCircle Y.2.2) *
        algebraMap ℂ HolomorphicCircle Z.2.2) := by
    have h1 : coordZInv * ((X.1 + X.2.2 • p) * (qY + algebraMap ℂ HolomorphicCircle Y.2.2)) *
          algebraMap ℂ HolomorphicCircle Z.2.2 =
        derivCircle pt.w * (divCircle X.1 p + algebraMap ℂ HolomorphicCircle X.2.2) *
          (qY + algebraMap ℂ HolomorphicCircle Y.2.2) * algebraMap ℂ HolomorphicCircle Z.2.2 :=
      evalCircle_ext fun z hz ↦ by
        simp only [evalCircle_mul, evalCircle_add, evalCircle_smul, evalCircle_coordZInv hz,
          evalCircle_coordZ hz, evalCircle_divCircle _ hp0 hz, evalCircle_algebraMap _ hz, p]
        field_simp [ne_zero_of_mem_unitCircle hz, isNonvanishingOnCircle_iff.mp hw0 z hz]
    rw [← h1]
    have hsm : coordZInv * ((X.1 + X.2.2 • p) * (qY + algebraMap ℂ HolomorphicCircle Y.2.2)) *
          algebraMap ℂ HolomorphicCircle Z.2.2 =
        Z.2.2 • (coordZInv * ((X.1 + X.2.2 • p) * (qY + algebraMap ℂ HolomorphicCircle Y.2.2))) :=
      evalCircle_ext fun z hz ↦ by
        simp only [evalCircle_mul, evalCircle_smul, evalCircle_algebraMap _ hz]; ring
    rw [hsm, map_smul, laurentCoeff_coordZInv_mul, show (0 : ℤ) + 1 = 1 by omega, smul_eq_mul]
    ring
  have hXY0 : laurentCoeff 0 (X.1 * qY) = laurentCoeff 0 (divCircle (X.1 * Y.1) p) := by
    congr 1; exact evalCircle_ext fun z hz ↦ by
      simp only [qY, evalCircle_mul, evalCircle_divCircle _ hp0 hz]; ring
  rw [hp1, hp2', hXY0]
  dsimp only [cubicV, cubicEu, cubicZ, cubicProj, symProjNum]
  simp only [todaMetric_eq_laurentCoeff_zero, add_divCircle, sub_divCircle, map_add, map_sub]
  have heu_split : laurentCoeff 0 (derivCircle pt.w *
        (divCircle X.1 p + algebraMap ℂ HolomorphicCircle X.2.2) *
        (qY + algebraMap ℂ HolomorphicCircle Y.2.2) *
        (divCircle Z.1 p + algebraMap ℂ HolomorphicCircle Z.2.2)) =
      laurentCoeff 0 (derivCircle pt.w *
        (divCircle X.1 p + algebraMap ℂ HolomorphicCircle X.2.2) *
        (qY + algebraMap ℂ HolomorphicCircle Y.2.2) * divCircle Z.1 p) +
      laurentCoeff 0 (derivCircle pt.w *
        (divCircle X.1 p + algebraMap ℂ HolomorphicCircle X.2.2) *
        (qY + algebraMap ℂ HolomorphicCircle Y.2.2) * algebraMap ℂ HolomorphicCircle Z.2.2) := by
    rw [mul_add, map_add]
  rw [heu_split]
  linear_combination hlc1

private def dCubicV (pt : WCoordM0) (W X Y Z : TodaWTangent) : ℂ :=
  X.2.1 * wDirDerivMetric pt W Y Z + Y.2.1 * wDirDerivMetric pt W X Z +
    Z.2.1 * wDirDerivMetric pt W X Y

private def dCubicEu (pt : WCoordM0) (W X Y Z : TodaWTangent) : ℂ :=
  let p := coordZ * derivCircle pt.w
  let dp := coordZ * derivCircle W.1
  let aX := divCircle X.1 p + algebraMap ℂ HolomorphicCircle X.2.2
  let aY := divCircle Y.1 p + algebraMap ℂ HolomorphicCircle Y.2.2
  let aZ := divCircle Z.1 p + algebraMap ℂ HolomorphicCircle Z.2.2
  let daX := -divCircle (X.1 * dp) (p ^ 2)
  let daY := -divCircle (Y.1 * dp) (p ^ 2)
  let daZ := -divCircle (Z.1 * dp) (p ^ 2)
  Complex.exp pt.u * W.2.2 *
      (laurentCoeff 0 (derivCircle pt.w * aX * aY * aZ) - X.2.2 * Y.2.2 * Z.2.2) +
    Complex.exp pt.u * laurentCoeff 0 (derivCircle W.1 * aX * aY * aZ +
      derivCircle pt.w * (daX * aY * aZ + aX * daY * aZ + aX * aY * daZ))

private def dCubicZ (pt : WCoordM0) (W X Y Z : TodaWTangent) : ℂ :=
  let p := coordZ * derivCircle pt.w
  let dp := coordZ * derivCircle W.1
  laurentCoeff 0 ((-2 : ℂ) • divCircle (coordZ * dp * X.1 * Y.1 * Z.1) (p ^ 3))

private def dCubicProj (pt : WCoordM0) (W X Y Z : TodaWTangent) : ℂ :=
  let p := coordZ * derivCircle pt.w
  let dp := coordZ * derivCircle W.1
  laurentCoeff 0 (-divCircle (symProjNum X.1 Y.1 Z.1 * dp) (p ^ 2) -
    divCircle (projGe 1 dp * X.1 * Y.1 * Z.1) (p ^ 2) +
    (2 : ℂ) • divCircle (projGe 1 p * dp * X.1 * Y.1 * Z.1) (p ^ 3))

private lemma wDirDerivC_decomp (pt : WCoordM0) (W X Y Z : TodaWTangent) :
    wDirDerivC pt W X Y Z =
      dCubicV pt W X Y Z + dCubicEu pt W X Y Z + dCubicZ pt W X Y Z + dCubicProj pt W X Y Z := by
  set p := coordZ * derivCircle pt.w
  set dp := coordZ * derivCircle W.1
  set qY := divCircle Y.1 p
  set dqY := -divCircle (Y.1 * dp) (p ^ 2)
  set aX := divCircle X.1 p + algebraMap ℂ HolomorphicCircle X.2.2
  set aY := qY + algebraMap ℂ HolomorphicCircle Y.2.2
  set daX := -divCircle (X.1 * dp) (p ^ 2)
  set daZ := -divCircle (Z.1 * dp) (p ^ 2)
  have hw0 := derivW_nonvanishing pt
  have hp0 : IsNonvanishingOnCircle p := coordZ_mul_derivW_nonvanishing pt
  have hp2 : IsNonvanishingOnCircle (p ^ 2) := nonvanishing_pow hp0 2
  have hp3 : IsNonvanishingOnCircle (p ^ 3) := nonvanishing_pow hp0 3
  rw [wDirDerivC_def, wDirDerivMetric_eq_laurentCoeff_zero, todaMetric_eq_laurentCoeff_zero,
    todaMul_apply, wDirDerivMul_def]; dsimp only
  have hpair :
      -divCircle (dp * (X.1 * (projGe 1 Y.1 - projGe 1 p * qY + divCircle Y.1 (derivCircle pt.w) +
          (Complex.exp pt.u • coordZInv) * aY + algebraMap ℂ HolomorphicCircle Y.2.1) +
        p * (projLe (-1) (projGe 1 X.1 * qY) - projGe 0 (projLe 0 X.1 * qY) +
          ((Complex.exp pt.u * X.2.2) • coordZInv) * aY + X.2.1 • qY)) * Z.1) (p ^ 2) +
      divCircle ((X.1 * (-projGe 1 dp * qY - projGe 1 p * dqY + coordZ * dqY +
          ((Complex.exp pt.u * W.2.2) • coordZInv) * aY +
          (Complex.exp pt.u • coordZInv) * dqY) +
        dp * (projLe (-1) (projGe 1 X.1 * qY) - projGe 0 (projLe 0 X.1 * qY) +
          ((Complex.exp pt.u * X.2.2) • coordZInv) * aY + X.2.1 • qY) +
        p * (projLe (-1) (projGe 1 X.1 * dqY) - projGe 0 (projLe 0 X.1 * dqY) +
          ((Complex.exp pt.u * W.2.2 * X.2.2) • coordZInv) * aY +
          ((Complex.exp pt.u * X.2.2) • coordZInv) * dqY + X.2.1 • dqY)) * Z.1) p =
      (-divCircle (X.1 * projGe 1 Y.1 * Z.1 * dp) (p ^ 2) -
        divCircle (projGe 1 dp * X.1 * Y.1 * Z.1) (p ^ 2) +
        (2 : ℂ) • divCircle (projGe 1 p * dp * X.1 * Y.1 * Z.1) (p ^ 3)) +
      (projLe (-1) (projGe 1 X.1 * dqY) * Z.1 - projGe 0 (projLe 0 X.1 * dqY) * Z.1) +
      (-2 : ℂ) • divCircle (coordZ * dp * X.1 * Y.1 * Z.1) (p ^ 3) +
      (Complex.exp pt.u * W.2.2) • (derivCircle pt.w * aX * aY * divCircle Z.1 p) +
      Complex.exp pt.u • (derivCircle W.1 * aX * aY * divCircle Z.1 p +
        derivCircle pt.w * (daX * aY * divCircle Z.1 p + aX * dqY * divCircle Z.1 p +
          aX * aY * daZ)) -
      (X.2.1 • divCircle (dp * Y.1 * Z.1) (p ^ 2) + Y.2.1 • divCircle (dp * X.1 * Z.1) (p ^ 2)) :=
    evalCircle_ext fun z hz ↦ by
      simp only [aX, aY, daX, daZ, dqY, qY, evalCircle_add, evalCircle_sub, evalCircle_neg,
        evalCircle_mul, evalCircle_smul, evalCircle_divCircle _ hp0 hz,
        evalCircle_divCircle _ hw0 hz, evalCircle_divCircle _ hp2 hz, evalCircle_divCircle _ hp3 hz,
        evalCircle_pow _ _ hz, evalCircle_coordZ hz, evalCircle_coordZInv hz,
        evalCircle_algebraMap _ hz, dp, p]
      field_simp [ne_zero_of_mem_unitCircle hz, isNonvanishingOnCircle_iff.mp hw0 z hz]; ring
  have hcomb := congrArg (laurentCoeff 0) hpair
  rw [map_add, map_neg] at hcomb
  have hp1 : laurentCoeff 0 (projLe (-1) (projGe 1 X.1 * dqY) * Z.1) =
      -laurentCoeff 0 (divCircle (projGe 1 X.1 * Y.1 * projGe 1 Z.1 * dp) (p ^ 2)) := by
    rw [laurentCoeff_zero_projLe_neg_one_mul, ← map_neg]
    congr 1; exact evalCircle_ext fun z hz ↦ by
      simp only [dqY, evalCircle_mul, evalCircle_neg, evalCircle_divCircle _ hp2 hz]; ring
  have hp2' : laurentCoeff 0 (projGe 0 (projLe 0 X.1 * dqY) * Z.1) =
      -laurentCoeff 0 (divCircle (projLe 0 X.1 * Y.1 * projLe 0 Z.1 * dp) (p ^ 2)) := by
    rw [laurentCoeff_zero_projGe_zero_mul, ← map_neg]
    congr 1; exact evalCircle_ext fun z hz ↦ by
      simp only [dqY, evalCircle_mul, evalCircle_neg, evalCircle_divCircle _ hp2 hz]; ring
  have hlc1 :
      laurentCoeff 1 ((Complex.exp pt.u * W.2.2) • ((X.1 + X.2.2 • p) * aY) +
        Complex.exp pt.u • ((X.2.2 • dp) * aY + (X.1 + X.2.2 • p) * dqY)) * Z.2.2 =
      Complex.exp pt.u * W.2.2 * laurentCoeff 0 (derivCircle pt.w * aX * aY *
        algebraMap ℂ HolomorphicCircle Z.2.2) +
      Complex.exp pt.u * laurentCoeff 0 (derivCircle W.1 * aX * aY *
          algebraMap ℂ HolomorphicCircle Z.2.2 +
        derivCircle pt.w * (daX * aY * algebraMap ℂ HolomorphicCircle Z.2.2 +
          aX * dqY * algebraMap ℂ HolomorphicCircle Z.2.2)) := by
    have h1 : coordZInv * ((X.1 + X.2.2 • p) * aY) * algebraMap ℂ HolomorphicCircle Z.2.2 =
        derivCircle pt.w * aX * aY * algebraMap ℂ HolomorphicCircle Z.2.2 :=
      evalCircle_ext fun z hz ↦ by
        simp only [aX, evalCircle_mul, evalCircle_add, evalCircle_smul, evalCircle_coordZInv hz,
          evalCircle_coordZ hz, evalCircle_divCircle _ hp0 hz, evalCircle_algebraMap _ hz, p]
        field_simp [ne_zero_of_mem_unitCircle hz, isNonvanishingOnCircle_iff.mp hw0 z hz]
    have h2 : coordZInv * ((X.2.2 • dp) * aY + (X.1 + X.2.2 • p) * dqY) *
          algebraMap ℂ HolomorphicCircle Z.2.2 =
        derivCircle W.1 * aX * aY * algebraMap ℂ HolomorphicCircle Z.2.2 +
          derivCircle pt.w * (daX * aY * algebraMap ℂ HolomorphicCircle Z.2.2 +
            aX * dqY * algebraMap ℂ HolomorphicCircle Z.2.2) :=
      evalCircle_ext fun z hz ↦ by
        simp only [aX, daX, dqY, evalCircle_mul, evalCircle_add, evalCircle_neg,
          evalCircle_smul, evalCircle_coordZInv hz, evalCircle_coordZ hz,
          evalCircle_divCircle _ hp0 hz, evalCircle_divCircle _ hp2 hz, evalCircle_pow _ _ hz,
          evalCircle_algebraMap _ hz, dp, p]
        field_simp [ne_zero_of_mem_unitCircle hz, isNonvanishingOnCircle_iff.mp hw0 z hz]; ring
    have hlift : ∀ f : HolomorphicCircle,
        laurentCoeff 1 f * Z.2.2 = laurentCoeff 0 (coordZInv * f *
          algebraMap ℂ HolomorphicCircle Z.2.2) := fun f ↦ by
      have hsm : coordZInv * f * algebraMap ℂ HolomorphicCircle Z.2.2 = Z.2.2 • (coordZInv * f) :=
        evalCircle_ext fun z hz ↦ by
          simp only [evalCircle_mul, evalCircle_smul, evalCircle_algebraMap _ hz]; ring
      rw [hsm, map_smul, laurentCoeff_coordZInv_mul, show (0 : ℤ) + 1 = 1 by omega, smul_eq_mul,
        mul_comm]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← h1, ← h2]
    linear_combination (Complex.exp pt.u * W.2.2) * hlift ((X.1 + X.2.2 • p) * aY) +
      Complex.exp pt.u * hlift ((X.2.2 • dp) * aY + (X.1 + X.2.2 • p) * dqY)
  have hXd : laurentCoeff 0 (X.1 * dqY) = -laurentCoeff 0 (divCircle (dp * X.1 * Y.1) (p ^ 2)) := by
    rw [← map_neg]; congr 1; exact evalCircle_ext fun z hz ↦ by
      simp only [dqY, evalCircle_mul, evalCircle_neg, evalCircle_divCircle _ hp2 hz]; ring
  have hsplit_eu1 :
      laurentCoeff 0 (derivCircle pt.w * aX * aY *
        (divCircle Z.1 p + algebraMap ℂ HolomorphicCircle Z.2.2)) =
      laurentCoeff 0 (derivCircle pt.w * aX * aY * divCircle Z.1 p) +
      laurentCoeff 0 (derivCircle pt.w * aX * aY * algebraMap ℂ HolomorphicCircle Z.2.2) := by
    rw [mul_add, map_add]
  have hsplit_eu2 :
      laurentCoeff 0 (derivCircle W.1 * aX * aY *
          (divCircle Z.1 p + algebraMap ℂ HolomorphicCircle Z.2.2) +
        derivCircle pt.w * (daX * aY * (divCircle Z.1 p + algebraMap ℂ HolomorphicCircle Z.2.2) +
          aX * dqY * (divCircle Z.1 p + algebraMap ℂ HolomorphicCircle Z.2.2) +
          aX * aY * daZ)) =
      laurentCoeff 0 (derivCircle W.1 * aX * aY * divCircle Z.1 p +
        derivCircle pt.w * (daX * aY * divCircle Z.1 p + aX * dqY * divCircle Z.1 p +
          aX * aY * daZ)) +
      laurentCoeff 0 (derivCircle W.1 * aX * aY * algebraMap ℂ HolomorphicCircle Z.2.2 +
        derivCircle pt.w * (daX * aY * algebraMap ℂ HolomorphicCircle Z.2.2 +
          aX * dqY * algebraMap ℂ HolomorphicCircle Z.2.2)) := by
    rw [← map_add]; congr 1; ring
  have hsym_proj :
      laurentCoeff 0 (-divCircle (symProjNum X.1 Y.1 Z.1 * dp) (p ^ 2) -
        divCircle (projGe 1 dp * X.1 * Y.1 * Z.1) (p ^ 2) +
        (2 : ℂ) • divCircle (projGe 1 p * dp * X.1 * Y.1 * Z.1) (p ^ 3)) =
      -laurentCoeff 0 (divCircle (X.1 * projGe 1 Y.1 * Z.1 * dp) (p ^ 2)) -
        laurentCoeff 0 (divCircle (projGe 1 dp * X.1 * Y.1 * Z.1) (p ^ 2)) +
        2 * laurentCoeff 0 (divCircle (projGe 1 p * dp * X.1 * Y.1 * Z.1) (p ^ 3)) -
        laurentCoeff 0 (divCircle (projGe 1 X.1 * Y.1 * projGe 1 Z.1 * dp) (p ^ 2)) +
        laurentCoeff 0 (divCircle (projLe 0 X.1 * Y.1 * projLe 0 Z.1 * dp) (p ^ 2)) := by
    simp only [symProjNum, add_mul, sub_mul, add_divCircle, sub_divCircle, map_add, map_sub,
      map_neg, map_smul, smul_eq_mul]
    ring
  dsimp only [dCubicV, dCubicEu, dCubicZ, dCubicProj]
  simp only [wDirDerivMetric_eq_laurentCoeff_zero]
  rw [hsplit_eu1, hsplit_eu2, hsym_proj]
  simp only [map_sub, map_add, map_neg, map_smul, smul_eq_mul, hp1, hp2'] at hcomb hlc1 ⊢
  linear_combination hcomb + hlc1 + hXd * Z.2.1

private lemma nablaCubicV_eq_zero (pt : WCoordM0) (W X Y Z : TodaWTangent) :
    dCubicV pt W X Y Z - cubicV pt (todaLeviCivita pt W X) Y Z -
      cubicV pt X (todaLeviCivita pt W Y) Z - cubicV pt X Y (todaLeviCivita pt W Z) = 0 := by
  have hlc : ∀ A B : TodaWTangent,
      (todaLeviCivita pt A B).2.1 = 0 ∧ (todaLeviCivita pt A B).2.2 = 0 :=
    fun _ _ ↦ by rw [todaLeviCivita_apply]; exact ⟨rfl, rfl⟩
  dsimp only [dCubicV, cubicV]
  rw [(hlc W X).1, (hlc W X).2, (hlc W Y).1, (hlc W Y).2, (hlc W Z).1, (hlc W Z).2]
  rw [todaLeviCivita_metric_compat pt W Y Z, todaLeviCivita_metric_compat pt W X Z,
    todaLeviCivita_metric_compat pt W X Y]
  ring

private lemma nablaCubicEu_eq (pt : WCoordM0) (W X Y Z : TodaWTangent) :
    dCubicEu pt W X Y Z - cubicEu pt (todaLeviCivita pt W X) Y Z -
      cubicEu pt X (todaLeviCivita pt W Y) Z - cubicEu pt X Y (todaLeviCivita pt W Z) =
    let p := coordZ * derivCircle pt.w
    let aW := divCircle W.1 p + algebraMap ℂ HolomorphicCircle W.2.2
    let aX := divCircle X.1 p + algebraMap ℂ HolomorphicCircle X.2.2
    let aY := divCircle Y.1 p + algebraMap ℂ HolomorphicCircle Y.2.2
    let aZ := divCircle Z.1 p + algebraMap ℂ HolomorphicCircle Z.2.2
    Complex.exp pt.u * (laurentCoeff 0 (derivCircle pt.w * aW * aX * aY * aZ) -
      W.2.2 * X.2.2 * Y.2.2 * Z.2.2) := by
  set p := coordZ * derivCircle pt.w
  set dp := coordZ * derivCircle W.1
  set aW := divCircle W.1 p + algebraMap ℂ HolomorphicCircle W.2.2
  set aX := divCircle X.1 p + algebraMap ℂ HolomorphicCircle X.2.2
  set aY := divCircle Y.1 p + algebraMap ℂ HolomorphicCircle Y.2.2
  set aZ := divCircle Z.1 p + algebraMap ℂ HolomorphicCircle Z.2.2
  set daX := -divCircle (X.1 * dp) (p ^ 2)
  set daY := -divCircle (Y.1 * dp) (p ^ 2)
  set daZ := -divCircle (Z.1 * dp) (p ^ 2)
  have hw0 := derivW_nonvanishing pt
  have hp0 : IsNonvanishingOnCircle p := coordZ_mul_derivW_nonvanishing pt
  have hp2 : IsNonvanishingOnCircle (p ^ 2) := nonvanishing_pow hp0 2
  have hlc : ∀ A : TodaWTangent,
      (todaLeviCivita pt W A).1 = -coordZ * derivCircle (divCircle (W.1 * A.1) p) ∧
      (todaLeviCivita pt W A).2.2 = 0 := fun _ ↦ by rw [todaLeviCivita_apply]; exact ⟨rfl, rfl⟩
  have htot :
      W.2.2 • (derivCircle pt.w * aX * aY * aZ) +
        (derivCircle W.1 * aX * aY * aZ +
          derivCircle pt.w * (daX * aY * aZ + aX * daY * aZ + aX * aY * daZ)) +
        derivCircle pt.w * divCircle (coordZ * derivCircle (divCircle (W.1 * X.1) p)) p * aY * aZ +
        derivCircle pt.w * aX * divCircle (coordZ * derivCircle (divCircle (W.1 * Y.1) p)) p * aZ +
        derivCircle pt.w * aX * aY * divCircle (coordZ * derivCircle (divCircle (W.1 * Z.1) p)) p -
        derivCircle pt.w * aW * aX * aY * aZ =
      coordZ * derivCircle (coordZInv * W.1 * aX * aY * aZ) := by
    rw [derivCircle_divCircle (W.1 * X.1) hp0, derivCircle_divCircle (W.1 * Y.1) hp0,
      derivCircle_divCircle (W.1 * Z.1) hp0, derivCircle_mul W.1 X.1, derivCircle_mul W.1 Y.1,
      derivCircle_mul W.1 Z.1, derivCircle_mul (coordZInv * W.1 * aX * aY) aZ,
      derivCircle_mul (coordZInv * W.1 * aX) aY, derivCircle_mul (coordZInv * W.1) aX,
      derivCircle_mul coordZInv W.1, derivCircle_coordZInv]
    have hda : ∀ A : TodaWTangent,
        derivCircle (divCircle A.1 p + algebraMap ℂ HolomorphicCircle A.2.2) =
          divCircle (derivCircle A.1 * p - A.1 * derivCircle p) (p ^ 2) := fun A ↦ by
      rw [map_add, derivCircle_algebraMap, add_zero, derivCircle_divCircle A.1 hp0]
    rw [hda X, hda Y, hda Z]
    refine evalCircle_ext fun z hz ↦ ?_
    simp only [aW, aX, aY, aZ, daX, daY, daZ, evalCircle_add, evalCircle_sub, evalCircle_neg,
      evalCircle_mul, evalCircle_smul, evalCircle_divCircle _ hp0 hz,
      evalCircle_divCircle _ hp2 hz, evalCircle_pow _ _ hz, evalCircle_coordZ hz,
      evalCircle_coordZInv hz, evalCircle_algebraMap _ hz, dp, p]
    field_simp [ne_zero_of_mem_unitCircle hz, isNonvanishingOnCircle_iff.mp hw0 z hz]; ring
  have hlc0 := congrArg (laurentCoeff 0) htot
  rw [laurentCoeff_zero_zDeriv] at hlc0
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at hlc0
  have hlc_div : ∀ A : TodaWTangent,
      divCircle (todaLeviCivita pt W A).1 p +
          algebraMap ℂ HolomorphicCircle (todaLeviCivita pt W A).2.2 =
        -divCircle (coordZ * derivCircle (divCircle (W.1 * A.1) p)) p := fun A ↦ by
    rw [(hlc A).1, (hlc A).2, map_zero, add_zero,
      show -coordZ * derivCircle (divCircle (W.1 * A.1) p) =
        -(coordZ * derivCircle (divCircle (W.1 * A.1) p)) by ring]
    simp [divCircle_def]
  have hcu1 : cubicEu pt (todaLeviCivita pt W X) Y Z =
      -Complex.exp pt.u * laurentCoeff 0 (derivCircle pt.w *
        divCircle (coordZ * derivCircle (divCircle (W.1 * X.1) p)) p * aY * aZ) := by
    dsimp only [cubicEu]; rw [hlc_div X, (hlc X).2]
    simp only [zero_mul, sub_zero, mul_neg, neg_mul, map_neg]; ring
  have hcu2 : cubicEu pt X (todaLeviCivita pt W Y) Z =
      -Complex.exp pt.u * laurentCoeff 0 (derivCircle pt.w * aX *
        divCircle (coordZ * derivCircle (divCircle (W.1 * Y.1) p)) p * aZ) := by
    dsimp only [cubicEu]; rw [hlc_div Y, (hlc Y).2]
    simp only [mul_zero, zero_mul, sub_zero, mul_neg, neg_mul, map_neg]; ring
  have hcu3 : cubicEu pt X Y (todaLeviCivita pt W Z) =
      -Complex.exp pt.u * laurentCoeff 0 (derivCircle pt.w * aX * aY *
        divCircle (coordZ * derivCircle (divCircle (W.1 * Z.1) p)) p) := by
    dsimp only [cubicEu]; rw [hlc_div Z, (hlc Z).2]
    simp only [mul_zero, sub_zero, mul_neg, map_neg]; ring
  rw [hcu1, hcu2, hcu3]
  dsimp only [dCubicEu]
  rw [map_add]
  linear_combination Complex.exp pt.u * hlc0

private lemma nablaCubicZ_eq (pt : WCoordM0) (W X Y Z : TodaWTangent) :
    dCubicZ pt W X Y Z - cubicZ pt (todaLeviCivita pt W X) Y Z -
      cubicZ pt X (todaLeviCivita pt W Y) Z - cubicZ pt X Y (todaLeviCivita pt W Z) =
    -laurentCoeff 0 (divCircle (coordZ * W.1 * X.1 * Y.1 * Z.1)
      ((coordZ * derivCircle pt.w) ^ 3)) := by
  set p := coordZ * derivCircle pt.w
  set dp := coordZ * derivCircle W.1
  have hw0 := derivW_nonvanishing pt
  have hp0 : IsNonvanishingOnCircle p := coordZ_mul_derivW_nonvanishing pt
  have hp2 : IsNonvanishingOnCircle (p ^ 2) := nonvanishing_pow hp0 2
  have hp3 : IsNonvanishingOnCircle (p ^ 3) := nonvanishing_pow hp0 3
  have htot :
      (-2 : ℂ) • divCircle (coordZ * dp * X.1 * Y.1 * Z.1) (p ^ 3) +
        divCircle (coordZ * (coordZ * derivCircle (divCircle (W.1 * X.1) p)) * Y.1 * Z.1) (p ^ 2) +
        divCircle (coordZ * X.1 * (coordZ * derivCircle (divCircle (W.1 * Y.1) p)) * Z.1) (p ^ 2) +
        divCircle (coordZ * X.1 * Y.1 * (coordZ * derivCircle (divCircle (W.1 * Z.1) p))) (p ^ 2) +
        divCircle (coordZ * W.1 * X.1 * Y.1 * Z.1) (p ^ 3) =
      coordZ * derivCircle (divCircle (coordZ * W.1 * X.1 * Y.1 * Z.1) (p ^ 3)) := by
    rw [derivCircle_divCircle (W.1 * X.1) hp0, derivCircle_divCircle (W.1 * Y.1) hp0,
      derivCircle_divCircle (W.1 * Z.1) hp0, derivCircle_divCircle _ hp3,
      derivCircle_mul W.1 X.1, derivCircle_mul W.1 Y.1, derivCircle_mul W.1 Z.1,
      derivCircle_mul (coordZ * W.1 * X.1 * Y.1) Z.1, derivCircle_mul (coordZ * W.1 * X.1) Y.1,
      derivCircle_mul (coordZ * W.1) X.1, derivCircle_mul coordZ W.1, derivCircle_coordZ,
      derivCircle_cube p]
    refine evalCircle_ext fun z hz ↦ ?_
    simp only [evalCircle_add, evalCircle_sub, evalCircle_mul, evalCircle_smul, evalCircle_one hz,
      evalCircle_divCircle _ hp2 hz, evalCircle_divCircle _ hp3 hz,
      evalCircle_divCircle _ (nonvanishing_pow hp3 2) hz, evalCircle_pow _ _ hz,
      evalCircle_coordZ hz, dp, p]
    field_simp [ne_zero_of_mem_unitCircle hz, isNonvanishingOnCircle_iff.mp hw0 z hz]; ring
  have hlc0 := congrArg (laurentCoeff 0) htot
  rw [laurentCoeff_zero_zDeriv] at hlc0
  simp only [map_add] at hlc0
  dsimp only [dCubicZ, cubicZ]
  rw [todaLeviCivita_apply, todaLeviCivita_apply, todaLeviCivita_apply]; dsimp only
  have hneg : ∀ f : HolomorphicCircle, divCircle (-f) (p ^ 2) = -divCircle f (p ^ 2) :=
    fun f ↦ by simp [divCircle_def]
  rw [show coordZ * (-coordZ * derivCircle (divCircle (W.1 * X.1) p)) * Y.1 * Z.1 =
      -(coordZ * (coordZ * derivCircle (divCircle (W.1 * X.1) p)) * Y.1 * Z.1) by ring,
    show coordZ * X.1 * (-coordZ * derivCircle (divCircle (W.1 * Y.1) p)) * Z.1 =
      -(coordZ * X.1 * (coordZ * derivCircle (divCircle (W.1 * Y.1) p)) * Z.1) by ring,
    show coordZ * X.1 * Y.1 * (-coordZ * derivCircle (divCircle (W.1 * Z.1) p)) =
      -(coordZ * X.1 * Y.1 * (coordZ * derivCircle (divCircle (W.1 * Z.1) p))) by ring,
    hneg, hneg, hneg, map_neg, map_neg, map_neg]
  linear_combination hlc0

private lemma nablaCubicProj_p_part (pt : WCoordM0) (w x y z : HolomorphicCircle) :
    let p := coordZ * derivCircle pt.w
    let dw := coordZ * derivCircle w
    laurentCoeff 0 (-divCircle (projGe 1 dw * x * y * z) (p ^ 2) +
        (2 : ℂ) • divCircle (projGe 1 p * dw * x * y * z) (p ^ 3)) -
      laurentCoeff 0 (divCircle (projGe 1 p * (coordZ * derivCircle (divCircle (w * x) p)) *
          y * z) (p ^ 2)) -
      laurentCoeff 0 (divCircle (projGe 1 p * x * (coordZ * derivCircle (divCircle (w * y) p)) *
          z) (p ^ 2)) -
      laurentCoeff 0 (divCircle (projGe 1 p * x * y *
          (coordZ * derivCircle (divCircle (w * z) p))) (p ^ 2)) =
    laurentCoeff 0 (-divCircle (projGe 1 dw * x * y * z) (p ^ 2) +
      divCircle (projGe 1 (coordZ * derivCircle p) * w * x * y * z) (p ^ 3)) := by
  set p := coordZ * derivCircle pt.w
  set dw := coordZ * derivCircle w
  have hw0 := derivW_nonvanishing pt
  have hp0 : IsNonvanishingOnCircle p := coordZ_mul_derivW_nonvanishing pt
  have hp2 : IsNonvanishingOnCircle (p ^ 2) := nonvanishing_pow hp0 2
  have hp3 : IsNonvanishingOnCircle (p ^ 3) := nonvanishing_pow hp0 3
  have hibp : laurentCoeff 0 (projGe 1 p *
        (coordZ * derivCircle (divCircle (w * x * y * z) (p ^ 3)))) =
      -laurentCoeff 0 (divCircle (projGe 1 (coordZ * derivCircle p) * w * x * y * z) (p ^ 3)) := by
    rw [laurentCoeff_zero_mul_zDeriv, coordZ_mul_derivCircle_projGe 1 p]
    congr 2; exact evalCircle_ext fun t ht ↦ by
      simp only [evalCircle_mul, evalCircle_divCircle _ hp3 ht]; ring
  have halg :
      (2 : ℂ) • divCircle (projGe 1 p * dw * x * y * z) (p ^ 3) -
        divCircle (projGe 1 p * (coordZ * derivCircle (divCircle (w * x) p)) * y * z) (p ^ 2) -
        divCircle (projGe 1 p * x * (coordZ * derivCircle (divCircle (w * y) p)) * z) (p ^ 2) -
        divCircle (projGe 1 p * x * y * (coordZ * derivCircle (divCircle (w * z) p))) (p ^ 2) =
      -(projGe 1 p * (coordZ * derivCircle (divCircle (w * x * y * z) (p ^ 3)))) := by
    rw [derivCircle_divCircle (w * x) hp0, derivCircle_divCircle (w * y) hp0,
      derivCircle_divCircle (w * z) hp0, derivCircle_divCircle (w * x * y * z) hp3,
      derivCircle_mul (w * x * y) z, derivCircle_mul (w * x) y,
      derivCircle_mul w x, derivCircle_mul w y, derivCircle_mul w z, derivCircle_cube p]
    refine evalCircle_ext fun t ht ↦ ?_
    simp only [evalCircle_add, evalCircle_sub, evalCircle_neg, evalCircle_mul,
      evalCircle_smul, evalCircle_divCircle _ hp2 ht, evalCircle_divCircle _ hp3 ht,
      evalCircle_divCircle _ (nonvanishing_pow hp3 2) ht, evalCircle_pow _ _ ht,
      evalCircle_coordZ ht, dw, p]
    field_simp [ne_zero_of_mem_unitCircle ht, isNonvanishingOnCircle_iff.mp hw0 t ht]; ring
  have hlc := congrArg (laurentCoeff 0) halg
  simp only [map_sub, map_neg] at hlc
  simp only [map_add]
  linear_combination hlc - hibp

private lemma nablaCubicProj_partA_sub (pt : WCoordM0) (w x y z : HolomorphicCircle) :
    let p := coordZ * derivCircle pt.w
    let partA := fun a b ↦
      laurentCoeff 0 (divCircle (b * projGe 1 (coordZ * derivCircle (divCircle (a * y) p)) * z) p) +
      laurentCoeff 0 (divCircle (b * projGe 1 (coordZ * derivCircle (divCircle (a * z) p)) * y) p)
    partA w x - partA x w =
      laurentCoeff 0 (divCircle ((coordZ * derivCircle w * x -
        w * (coordZ * derivCircle x)) * y * z) (p ^ 2)) := by
  set p := coordZ * derivCircle pt.w
  have hw0 := derivW_nonvanishing pt
  have hp0 : IsNonvanishingOnCircle p := coordZ_mul_derivW_nonvanishing pt
  have hp2 : IsNonvanishingOnCircle (p ^ 2) := nonvanishing_pow hp0 2
  have hterm : ∀ a b c d : HolomorphicCircle,
      laurentCoeff 0 (divCircle (b * projGe 1 (coordZ * derivCircle (divCircle (a * c) p)) * d) p) =
      -laurentCoeff 0 (coordZ * derivCircle (divCircle (b * d) p) *
        projGe 1 (divCircle (a * c) p)) := fun a b c d ↦ by
    rw [← coordZ_mul_derivCircle_projGe 1]
    have h1 : divCircle (b * (coordZ * derivCircle (projGe 1 (divCircle (a * c) p))) * d) p =
        divCircle (b * d) p * (coordZ * derivCircle (projGe 1 (divCircle (a * c) p))) :=
      evalCircle_ext fun t ht ↦ by
        simp only [evalCircle_mul, evalCircle_divCircle _ hp0 ht]; ring
    rw [h1, laurentCoeff_zero_mul_zDeriv]
  have hsub1 :
      -laurentCoeff 0 (coordZ * derivCircle (divCircle (x * z) p) *
          projGe 1 (divCircle (w * y) p)) +
        laurentCoeff 0 (coordZ * derivCircle (divCircle (w * y) p) *
          projGe 1 (divCircle (x * z) p)) =
      -laurentCoeff 0 (coordZ * derivCircle (divCircle (x * z) p) * divCircle (w * y) p) := by
    linear_combination -(laurentCoeff_zero_zDeriv_mul_projGe_sub
      (divCircle (x * z) p) (divCircle (w * y) p))
  have hsub2 :
      -laurentCoeff 0 (coordZ * derivCircle (divCircle (x * y) p) *
          projGe 1 (divCircle (w * z) p)) +
        laurentCoeff 0 (coordZ * derivCircle (divCircle (w * z) p) *
          projGe 1 (divCircle (x * y) p)) =
      -laurentCoeff 0 (coordZ * derivCircle (divCircle (x * y) p) * divCircle (w * z) p) := by
    linear_combination -(laurentCoeff_zero_zDeriv_mul_projGe_sub
      (divCircle (x * y) p) (divCircle (w * z) p))
  have hcomb :
      coordZ * derivCircle (divCircle (x * z) p) * divCircle (w * y) p +
        coordZ * derivCircle (divCircle (x * y) p) * divCircle (w * z) p =
      divCircle (w * (coordZ * derivCircle x) * y * z) (p ^ 2) +
        w * (coordZ * derivCircle (divCircle (x * y * z) (p ^ 2))) := by
    rw [derivCircle_divCircle (x * z) hp0, derivCircle_divCircle (x * y) hp0,
      derivCircle_divCircle (x * y * z) hp2, derivCircle_mul (x * y) z,
      derivCircle_mul x z, derivCircle_mul x y, derivCircle_sq p]
    refine evalCircle_ext fun t ht ↦ ?_
    simp only [evalCircle_add, evalCircle_sub, evalCircle_mul, evalCircle_smul,
      evalCircle_divCircle _ hp0 ht, evalCircle_divCircle _ hp2 ht,
      evalCircle_divCircle _ (nonvanishing_pow hp2 2) ht, evalCircle_pow _ _ ht,
      evalCircle_coordZ ht, p]
    field_simp [ne_zero_of_mem_unitCircle ht, isNonvanishingOnCircle_iff.mp hw0 t ht]; ring
  have hlc := congrArg (laurentCoeff 0) hcomb
  rw [map_add, map_add, laurentCoeff_zero_mul_zDeriv] at hlc
  have hlast :
      -laurentCoeff 0 (divCircle (w * (coordZ * derivCircle x) * y * z) (p ^ 2)) +
        laurentCoeff 0 (coordZ * derivCircle w * divCircle (x * y * z) (p ^ 2)) =
      laurentCoeff 0 (divCircle ((coordZ * derivCircle w * x -
        w * (coordZ * derivCircle x)) * y * z) (p ^ 2)) := by
    rw [← map_neg, ← map_add]
    congr 1; exact evalCircle_ext fun t ht ↦ by
      simp only [evalCircle_add, evalCircle_sub, evalCircle_neg, evalCircle_mul,
        evalCircle_divCircle _ hp2 ht]; ring
  dsimp only
  rw [hterm w x y z, hterm w x z y, hterm x w y z, hterm x w z y]
  linear_combination hsub1 + hsub2 - hlc + hlast

private lemma nablaCubicProj_symm (pt : WCoordM0) (W X Y Z : TodaWTangent) :
    dCubicProj pt W X Y Z - cubicProj pt (todaLeviCivita pt W X) Y Z -
      cubicProj pt X (todaLeviCivita pt W Y) Z - cubicProj pt X Y (todaLeviCivita pt W Z) =
    dCubicProj pt X W Y Z - cubicProj pt (todaLeviCivita pt X W) Y Z -
      cubicProj pt W (todaLeviCivita pt X Y) Z - cubicProj pt W Y (todaLeviCivita pt X Z) := by
  set p := coordZ * derivCircle pt.w
  set w := W.1; set x := X.1; set y := Y.1; set z := Z.1
  have hw0 := derivW_nonvanishing pt
  have hp0 : IsNonvanishingOnCircle p := coordZ_mul_derivW_nonvanishing pt
  have hp2 : IsNonvanishingOnCircle (p ^ 2) := nonvanishing_pow hp0 2
  have hsplit : ∀ A B : TodaWTangent,
      dCubicProj pt A B Y Z - cubicProj pt (todaLeviCivita pt A B) Y Z -
        cubicProj pt B (todaLeviCivita pt A Y) Z - cubicProj pt B Y (todaLeviCivita pt A Z) =
      laurentCoeff 0 (-divCircle (symProjNum B.1 y z * (coordZ * derivCircle A.1)) (p ^ 2) -
          divCircle (projGe 1 (coordZ * derivCircle A.1) * B.1 * y * z) (p ^ 2)) +
        laurentCoeff 0 (divCircle (projGe 1 (coordZ * derivCircle p) * A.1 * B.1 * y * z)
          (p ^ 3)) +
        laurentCoeff 0 (divCircle (symProjNum (coordZ * derivCircle (divCircle (A.1 * B.1) p))
          y z) p) +
        laurentCoeff 0 (divCircle (symProjNum B.1 (coordZ * derivCircle (divCircle (A.1 * y) p))
          z) p) +
        laurentCoeff 0 (divCircle (symProjNum B.1 y
          (coordZ * derivCircle (divCircle (A.1 * z) p))) p) := fun A B ↦ by
    have hpp := nablaCubicProj_p_part pt A.1 B.1 y z
    have hsym_neg : ∀ u v t : HolomorphicCircle, symProjNum (-u) v t = -symProjNum u v t :=
      fun u v t ↦ by simp only [symProjNum, map_neg]; ring
    have hsym_neg2 : ∀ u v t : HolomorphicCircle, symProjNum u (-v) t = -symProjNum u v t :=
      fun u v t ↦ by rw [symProjNum_swap12, hsym_neg, symProjNum_swap12]
    have hsym_neg3 : ∀ u v t : HolomorphicCircle, symProjNum u v (-t) = -symProjNum u v t :=
      fun u v t ↦ by rw [symProjNum_swap23, hsym_neg2, symProjNum_swap23]
    have hdiv_neg : ∀ f g : HolomorphicCircle, divCircle (-f) g = -divCircle f g :=
      fun f g ↦ by simp [divCircle_def]
    dsimp only [dCubicProj, cubicProj]
    rw [todaLeviCivita_apply, todaLeviCivita_apply, todaLeviCivita_apply]; dsimp only
    rw [show -coordZ * derivCircle (divCircle (A.1 * B.1) p) =
        -(coordZ * derivCircle (divCircle (A.1 * B.1) p)) by ring,
      show -coordZ * derivCircle (divCircle (A.1 * y) p) =
        -(coordZ * derivCircle (divCircle (A.1 * y) p)) by ring,
      show -coordZ * derivCircle (divCircle (A.1 * z) p) =
        -(coordZ * derivCircle (divCircle (A.1 * z) p)) by ring,
      hsym_neg, hsym_neg2, hsym_neg3, hdiv_neg, hdiv_neg, hdiv_neg]
    rw [show projGe 1 p * -(coordZ * derivCircle (divCircle (A.1 * B.1) p)) * y * z =
        -(projGe 1 p * (coordZ * derivCircle (divCircle (A.1 * B.1) p)) * y * z) by ring,
      show projGe 1 p * B.1 * -(coordZ * derivCircle (divCircle (A.1 * y) p)) * z =
        -(projGe 1 p * B.1 * (coordZ * derivCircle (divCircle (A.1 * y) p)) * z) by ring,
      show projGe 1 p * B.1 * y * -(coordZ * derivCircle (divCircle (A.1 * z) p)) =
        -(projGe 1 p * B.1 * y * (coordZ * derivCircle (divCircle (A.1 * z) p))) by ring,
      hdiv_neg, hdiv_neg, hdiv_neg]
    simp only [map_add, map_sub, map_neg] at hpp ⊢
    linear_combination hpp
  rw [hsplit W X, hsplit X W, mul_comm W.1 X.1,
    show projGe 1 (coordZ * derivCircle p) * X.1 * W.1 =
      projGe 1 (coordZ * derivCircle p) * W.1 * X.1 by ring]
  have hS_split : ∀ b u c : HolomorphicCircle,
      laurentCoeff 0 (divCircle (symProjNum b u c) p) =
      laurentCoeff 0 (divCircle (b * projGe 1 u * c) p) +
      laurentCoeff 0 (divCircle ((projGe 1 b * projGe 1 c - projLe 0 b * projLe 0 c) * u) p) :=
    fun b u c ↦ by
      rw [← map_add]; congr 1
      refine evalCircle_ext fun t ht ↦ ?_
      simp only [symProjNum, evalCircle_add, evalCircle_sub, evalCircle_mul,
        evalCircle_divCircle _ hp0 ht]; ring
  rw [hS_split x (coordZ * derivCircle (divCircle (w * y) p)) z,
    symProjNum_swap23 x y (coordZ * derivCircle (divCircle (w * z) p)),
    hS_split x (coordZ * derivCircle (divCircle (w * z) p)) y,
    hS_split w (coordZ * derivCircle (divCircle (x * y) p)) z,
    symProjNum_swap23 w y (coordZ * derivCircle (divCircle (x * z) p)),
    hS_split w (coordZ * derivCircle (divCircle (x * z) p)) y]
  have hA := nablaCubicProj_partA_sub pt w x y z
  dsimp only at hA
  set g : HolomorphicCircle := y * z * (projLe 0 w * projGe 1 x - projGe 1 w * projLe 0 x)
  have hrem :
      divCircle ((coordZ * derivCircle w * x - w * (coordZ * derivCircle x)) * y * z) (p ^ 2) +
        (-divCircle (symProjNum x y z * (coordZ * derivCircle w)) (p ^ 2) -
          divCircle (projGe 1 (coordZ * derivCircle w) * x * y * z) (p ^ 2)) -
        (-divCircle (symProjNum w y z * (coordZ * derivCircle x)) (p ^ 2) -
          divCircle (projGe 1 (coordZ * derivCircle x) * w * y * z) (p ^ 2)) +
        divCircle ((projGe 1 x * projGe 1 z - projLe 0 x * projLe 0 z) *
          (coordZ * derivCircle (divCircle (w * y) p))) p +
        divCircle ((projGe 1 x * projGe 1 y - projLe 0 x * projLe 0 y) *
          (coordZ * derivCircle (divCircle (w * z) p))) p -
        divCircle ((projGe 1 w * projGe 1 z - projLe 0 w * projLe 0 z) *
          (coordZ * derivCircle (divCircle (x * y) p))) p -
        divCircle ((projGe 1 w * projGe 1 y - projLe 0 w * projLe 0 y) *
          (coordZ * derivCircle (divCircle (x * z) p))) p =
      coordZ * derivCircle (divCircle g (p ^ 2)) := by
    rw [derivCircle_divCircle (w * y) hp0, derivCircle_divCircle (w * z) hp0,
      derivCircle_divCircle (x * y) hp0, derivCircle_divCircle (x * z) hp0,
      derivCircle_divCircle g hp2, derivCircle_mul w y, derivCircle_mul w z,
      derivCircle_mul x y, derivCircle_mul x z, derivCircle_sq p]
    have hdg : coordZ * derivCircle g =
        (coordZ * derivCircle y * z + y * (coordZ * derivCircle z)) *
          (projLe 0 w * projGe 1 x - projGe 1 w * projLe 0 x) +
        y * z * (projLe 0 (coordZ * derivCircle w) * projGe 1 x +
          projLe 0 w * projGe 1 (coordZ * derivCircle x) -
          projGe 1 (coordZ * derivCircle w) * projLe 0 x -
          projGe 1 w * projLe 0 (coordZ * derivCircle x)) := by
      dsimp only [g]
      rw [derivCircle_mul (y * z), derivCircle_mul y z, map_sub, derivCircle_mul (projLe 0 w),
        derivCircle_mul (projGe 1 w)]
      have h1 := coordZ_mul_derivCircle_projLe 0 w
      have h2 := coordZ_mul_derivCircle_projGe 1 w
      have h3 := coordZ_mul_derivCircle_projLe 0 x
      have h4 := coordZ_mul_derivCircle_projGe 1 x
      refine evalCircle_ext fun t _ ↦ ?_
      have e1 := congrArg (fun f ↦ evalCircle f t) h1
      have e2 := congrArg (fun f ↦ evalCircle f t) h2
      have e3 := congrArg (fun f ↦ evalCircle f t) h3
      have e4 := congrArg (fun f ↦ evalCircle f t) h4
      simp only [evalCircle_mul] at e1 e2 e3 e4
      simp only [evalCircle_add, evalCircle_sub, evalCircle_mul]
      linear_combination evalCircle y t * evalCircle z t *
        (evalCircle (projGe 1 x) t * e1 + evalCircle (projLe 0 w) t * e4 -
          evalCircle (projLe 0 x) t * e2 - evalCircle (projGe 1 w) t * e3)
    have hsplit_all : ∀ f : HolomorphicCircle,
        coordZ * derivCircle f =
          projLe 0 (coordZ * derivCircle f) + projGe 1 (coordZ * derivCircle f) :=
      fun f ↦ (projLe_zero_add_projGe_one _).symm
    refine evalCircle_ext fun t ht ↦ ?_
    have ew := congrArg (fun f ↦ evalCircle f t) (projLe_zero_add_projGe_one w).symm
    have ex := congrArg (fun f ↦ evalCircle f t) (projLe_zero_add_projGe_one x).symm
    have ey := congrArg (fun f ↦ evalCircle f t) (projLe_zero_add_projGe_one y).symm
    have ez := congrArg (fun f ↦ evalCircle f t) (projLe_zero_add_projGe_one z).symm
    have edw := congrArg (fun f ↦ evalCircle f t) (hsplit_all w)
    have edx := congrArg (fun f ↦ evalCircle f t) (hsplit_all x)
    have edg := congrArg (fun f ↦ evalCircle f t) hdg
    simp only [evalCircle_add, evalCircle_sub, evalCircle_mul, evalCircle_coordZ ht]
      at ew ex ey ez edw edx edg
    simp only [symProjNum, g, evalCircle_add, evalCircle_sub, evalCircle_neg, evalCircle_mul,
      evalCircle_smul, evalCircle_divCircle _ hp0 ht, evalCircle_divCircle _ hp2 ht,
      evalCircle_divCircle _ (nonvanishing_pow hp2 2) ht, evalCircle_pow _ _ ht,
      evalCircle_coordZ ht, p]
    have ht0 := ne_zero_of_mem_unitCircle ht
    have hwt := isNonvanishingOnCircle_iff.mp hw0 t ht
    have hdg_sub : evalCircle (derivCircle g) t =
        (t * evalCircle (derivCircle g) t) / t := by field_simp [ht0]
    rw [hdg_sub, edg]
    have hdw' : evalCircle (derivCircle w) t =
        (evalCircle (projLe 0 (coordZ * derivCircle w)) t +
          evalCircle (projGe 1 (coordZ * derivCircle w)) t) / t := by
      rw [← edw]; field_simp [ht0]
    have hdx' : evalCircle (derivCircle x) t =
        (evalCircle (projLe 0 (coordZ * derivCircle x)) t +
          evalCircle (projGe 1 (coordZ * derivCircle x)) t) / t := by
      rw [← edx]; field_simp [ht0]
    rw [hdw', hdx', ew, ex, ey, ez]
    field_simp [ht0, hwt]; ring
  have hlc0 := congrArg (laurentCoeff 0) hrem
  rw [laurentCoeff_zero_zDeriv] at hlc0
  simp only [map_add, map_sub] at hlc0 ⊢
  linear_combination hlc0 + hA

/-- Potentiality (total symmetry of `∇c`): `(∇_W c)(X, Y, Z) = (∇_X c)(W, Y, Z)`. -/
theorem nablaC_symm (pt : WCoordM0) (W X Y Z : TodaWTangent) :
    nablaC pt W X Y Z = nablaC pt X W Y Z := by
  have hdecomp : ∀ A B : TodaWTangent,
      nablaC pt A B Y Z =
        (dCubicV pt A B Y Z - cubicV pt (todaLeviCivita pt A B) Y Z -
          cubicV pt B (todaLeviCivita pt A Y) Z - cubicV pt B Y (todaLeviCivita pt A Z)) +
        (dCubicEu pt A B Y Z - cubicEu pt (todaLeviCivita pt A B) Y Z -
          cubicEu pt B (todaLeviCivita pt A Y) Z - cubicEu pt B Y (todaLeviCivita pt A Z)) +
        (dCubicZ pt A B Y Z - cubicZ pt (todaLeviCivita pt A B) Y Z -
          cubicZ pt B (todaLeviCivita pt A Y) Z - cubicZ pt B Y (todaLeviCivita pt A Z)) +
        (dCubicProj pt A B Y Z - cubicProj pt (todaLeviCivita pt A B) Y Z -
          cubicProj pt B (todaLeviCivita pt A Y) Z - cubicProj pt B Y (todaLeviCivita pt A Z)) :=
    fun A B ↦ by
      rw [nablaC_def, wDirDerivC_decomp, cubic_decomp, cubic_decomp, cubic_decomp]; ring
  rw [hdecomp W X, hdecomp X W, nablaCubicV_eq_zero, nablaCubicV_eq_zero,
    nablaCubicEu_eq, nablaCubicEu_eq, nablaCubicZ_eq, nablaCubicZ_eq, nablaCubicProj_symm]
  have heu_symm :
      let p := coordZ * derivCircle pt.w
      derivCircle pt.w * (divCircle W.1 p + algebraMap ℂ HolomorphicCircle W.2.2) *
          (divCircle X.1 p + algebraMap ℂ HolomorphicCircle X.2.2) =
        derivCircle pt.w * (divCircle X.1 p + algebraMap ℂ HolomorphicCircle X.2.2) *
          (divCircle W.1 p + algebraMap ℂ HolomorphicCircle W.2.2) := by ring
  have hz_symm : coordZ * W.1 * X.1 * Y.1 * Z.1 = coordZ * X.1 * W.1 * Y.1 * Z.1 := by ring
  dsimp only
  rw [heu_symm, hz_symm]
  ring

/-! ### Strengthened Dubrovin-Frobenius manifold structure package -/

/-- Full local `w`-coordinate Dubrovin-Frobenius manifold structure of charge `d = 1` at
`pt : WCoordM0`: symmetric non-degenerate flat metric, commutative associative unital Frobenius
algebra, flat unit field, Euler-unit bracket `[E, e] = -e`, flat grading endomorphism
`∇(∇E) = 0`, degree-1 homogeneity `L_E(·) = ·`, and potentiality `(∇_W c)(X, Y, Z) =
  (∇_X c)(W, Y, Z)`. -/
structure IsTodaFrobeniusStructure (pt : WCoordM0) : Prop where
  metric_symm : ∀ X Y, todaMetric pt X Y = todaMetric pt Y X
  metric_nondeg : ∀ X, (∀ Y, todaMetric pt X Y = 0) → X = 0
  mul_comm : ∀ X Y, todaMul pt X Y = todaMul pt Y X
  mul_assoc : ∀ X Y Z, todaMul pt (todaMul pt X Y) Z = todaMul pt X (todaMul pt Y Z)
  unit_mul : ∀ X, todaMul pt todaUnit X = X
  mul_unit : ∀ X, todaMul pt X todaUnit = X
  metric_mul : ∀ X Y Z, todaMetric pt (todaMul pt X Y) Z = todaMetric pt X (todaMul pt Y Z)
  leviCivita_symm : ∀ X Y, todaLeviCivita pt X Y = todaLeviCivita pt Y X
  leviCivita_koszul : ∀ X Y Z, 2 * todaMetric pt (todaLeviCivita pt X Y) Z =
    wDirDerivMetric pt X Y Z + wDirDerivMetric pt Y X Z - wDirDerivMetric pt Z X Y
  leviCivita_curvature_zero : ∀ X Y Z,
    wDirDerivLeviCivita pt X Y Z + todaLeviCivita pt X (todaLeviCivita pt Y Z) =
      wDirDerivLeviCivita pt Y X Z + todaLeviCivita pt Y (todaLeviCivita pt X Z)
  leviCivita_unit : ∀ X, todaLeviCivita pt X todaUnit = 0
  euler_opV : ∀ X, wDirDerivEuler pt X + todaLeviCivita pt X (eulerField pt) =
    (2⁻¹ : ℂ) • X - opV pt X
  charge_one : ∀ X Y, todaMetric pt ((2⁻¹ : ℂ) • X - opV pt X) Y +
    todaMetric pt X ((2⁻¹ : ℂ) • Y - opV pt Y) = todaMetric pt X Y
  lieBracket_euler_unit : -wDirDerivEuler pt todaUnit = -todaUnit
  nabla_euler_flat : ∀ X Y,
    wDirDerivNablaEuler pt X Y + todaLeviCivita pt X (nablaEuler pt Y) -
      nablaEuler pt (todaLeviCivita pt X Y) = 0
  lieDeriv_euler_mul : ∀ X Y,
    wDirDerivMul pt (eulerField pt) X Y - wDirDerivEuler pt (todaMul pt X Y) +
      todaMul pt (wDirDerivEuler pt X) Y + todaMul pt X (wDirDerivEuler pt Y) =
      todaMul pt X Y
  potentiality_symm : ∀ W X Y Z, nablaC pt W X Y Z = nablaC pt X W Y Z

/-- Every point `pt : WCoordM0` carries the full `w`-coordinate Dubrovin-Frobenius manifold
structure of charge `d = 1`. -/
theorem todaFrobenius_structure (pt : WCoordM0) : IsTodaFrobeniusStructure pt where
  metric_symm := todaMetric_symm pt
  metric_nondeg _ := todaMetric_nondegenerate pt
  mul_comm := todaMul_comm pt
  mul_assoc := todaMul_assoc pt
  unit_mul := todaUnit_todaMul pt
  mul_unit := todaMul_todaUnit pt
  metric_mul := todaMetric_todaMul pt
  leviCivita_symm := todaLeviCivita_symm pt
  leviCivita_koszul := todaLeviCivita_koszul pt
  leviCivita_curvature_zero := todaLeviCivita_curvature_zero pt
  leviCivita_unit := todaLeviCivita_todaUnit pt
  euler_opV := todaLeviCivita_eulerField pt
  charge_one := todaMetric_charge_one pt
  lieBracket_euler_unit := lieBracket_eulerField_todaUnit pt
  nabla_euler_flat := todaLeviCivita_nablaEuler_zero pt
  lieDeriv_euler_mul := lieDeriv_eulerField_todaMul pt
  potentiality_symm := nablaC_symm pt

end Papers.arxiv_2203_13142
