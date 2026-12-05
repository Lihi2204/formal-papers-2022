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

public import Papers.arxiv_2203_13142.Defs
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Dubrovin-Frobenius Manifold Structure and Dubrovin Equation for 2D Toda

This module formalizes the splitting formula and Frobenius algebra properties of the tangent
product `todaMul`, the symmetry and antisymmetry of `𝒰` and `𝒱`, the `w`-coordinate Levi-Civita
connection `∇` and its flatness, and the generalized and representable forms of the Dubrovin
equation under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_13142.pairToWTangentEquiv_symm_todaMul_fst`,
  `Papers.arxiv_2203_13142.pairToWTangentEquiv_symm_todaMul_snd`,
  `Papers.arxiv_2203_13142.todaMul_comm`, `Papers.arxiv_2203_13142.todaMul_assoc`,
  `Papers.arxiv_2203_13142.todaMetric_todaMul`:
  pair-coordinate factorization of `todaMul` and the commutative, associative, Frobenius algebra
  identities.
* `Papers.arxiv_2203_13142.dCanonicalCoord_todaMul`,
  `Papers.arxiv_2203_13142.dLambda_todaMul_of_deriv_eq_zero`,
  `Papers.arxiv_2203_13142.dBarLambda_todaMul_of_deriv_eq_zero`:
  multiplicativity of canonical-coordinate and critical-point evaluation differentials.
* `Papers.arxiv_2203_13142.opU_symm`, `Papers.arxiv_2203_13142.opV_antisymm`,
  `Papers.arxiv_2203_13142.todaLeviCivita`, `Papers.arxiv_2203_13142.todaLeviCivita_koszul`,
  `Papers.arxiv_2203_13142.todaLeviCivita_curvature_zero`:
  Levi-Civita connection, flatness, `𝒱 = 1/2 - ∇E`, and the charge-1 metric identity.
* `Papers.arxiv_2203_13142.IsGeneralizedDubrovinSol`,
  `Papers.arxiv_2203_13142.IsRepDubrovinSol`,
  `Papers.arxiv_2203_13142.isGeneralizedDubrovinSol_metricToCotangent_iff`,
  `Papers.arxiv_2203_13142.isRepDubrovinSol_of_componentwise`:
  generalized and representable Dubrovin equations and their equivalence for representable curves.

## Source correspondence

* `Stokes2DToda-20220324f.tex` (`arXiv:2203.13142v1`), §2.5–§2.6 (lines 245–292,
  `eq:protan`, `eqn:mathcalVdefn`).
* `Stokes2DToda-20220324f.tex` (`arXiv:2203.13142v1`), §4 (lines 890–935,
  `eqn:generalizedDubrovin`, `eqn:repDub`).

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2203_13142

open Complex Filter Metric Set TauCeti Topology TopologicalSpace MeasureTheory
open scoped Real ENNReal Interval

/-! ### §2.5 Splitting formula for `todaMul` and Frobenius algebra axioms -/

/-- Lower splitting factor in the pair-coordinate factorization of `todaMul`. -/
def todaMulSplit0 (pt : WCoordM0) (X Y : TodaWTangent) : HolomorphicCircle :=
  projLe 0 (divCircle (X.1 * Y.1) (derivCircle pt.w)) +
    algebraMap ℂ HolomorphicCircle (Complex.exp pt.u * X.2.2 * Y.2.2)

theorem todaMulSplit0_def (pt : WCoordM0) (X Y : TodaWTangent) :
    todaMulSplit0 pt X Y = projLe 0 (divCircle (X.1 * Y.1) (derivCircle pt.w)) +
      algebraMap ℂ HolomorphicCircle (Complex.exp pt.u * X.2.2 * Y.2.2) := (rfl)

/-- Upper splitting factor in the pair-coordinate factorization of `todaMul`. -/
def todaMulSplit1 (pt : WCoordM0) (X Y : TodaWTangent) : HolomorphicCircle :=
  -projGe 1 (divCircle (X.1 * Y.1) (derivCircle pt.w)) +
    algebraMap ℂ HolomorphicCircle (Complex.exp pt.u * X.2.2 * Y.2.2)

theorem todaMulSplit1_def (pt : WCoordM0) (X Y : TodaWTangent) :
    todaMulSplit1 pt X Y = -projGe 1 (divCircle (X.1 * Y.1) (derivCircle pt.w)) +
      algebraMap ℂ HolomorphicCircle (Complex.exp pt.u * X.2.2 * Y.2.2) := (rfl)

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

private lemma coordZInv_sq_eq : coordZInv ^ 2 = coordZPow (-2) :=
  evalCircle_ext fun w hw ↦ by
    rw [evalCircle_pow _ _ hw, evalCircle_coordZInv hw, evalCircle_coordZPow _ hw,
      show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow]

private lemma projGe_one_coordZ_mul (f : HolomorphicCircle) :
    projGe 1 (coordZ * f) = coordZ * projGe 0 f :=
  laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_projGe, laurentCoeff_coordZ_mul]
    split_ifs <;> first | omega | rfl

private lemma projLe_zero_coordZ_mul (f : HolomorphicCircle) :
    projLe 0 (coordZ * f) = coordZ * projLe (-1) f :=
  laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_projLe, laurentCoeff_coordZ_mul]
    split_ifs <;> first | omega | rfl

private lemma projLe_zero_add_projGe_one (f : HolomorphicCircle) :
    projLe 0 f + projGe 1 f = f := by
  have h := projGe_add_projLe_sub_one 1 f; simp only [sub_self] at h; linear_combination h

private lemma derivCircle_wCoordLambda_mem (pt : WCoordM0) :
    derivCircle (wCoordLambda pt.toWCoordPoint) ∈ holomorphicDInftySubmodule := by
  rw [mem_holomorphicDInftySubmodule_iff]; intro k hk
  rw [wCoordLambda_def, laurentCoeff_derivCircle]
  simp [show ¬ (k + 1 ≤ 0) by omega, hk.ne', show k + 1 ≠ 0 by omega, show k + 1 ≠ -1 by omega]

private lemma derivCircle_projGe_one_sub_one_mem_D0 (f : HolomorphicCircle) :
    derivCircle (projGe 1 f) - 1 ∈ holomorphicD0Submodule := by
  rw [mem_holomorphicD0Submodule_iff]; intro k hk
  simp [show ¬ (1 ≤ k + 1) by omega, hk.ne]

private lemma derivCircle_wCoordBarLambda_eq (pt : WCoordM0) :
    derivCircle (wCoordBarLambda pt.toWCoordPoint) =
      (derivCircle (projGe 1 pt.w) - 1) - Complex.exp pt.u • coordZPow (-2) := by
  rw [wCoordBarLambda_def, map_add, map_add, map_sub, derivCircle_coordZ, derivCircle_algebraMap,
    derivCircle.map_smul, derivCircle_coordZInv, coordZInv_sq_eq, smul_neg]
  ring

private lemma wCoordLambda_add_wCoordBarLambda (p : WCoordPoint) :
    wCoordLambda p + wCoordBarLambda p = p.w := by
  have h := todaW_wCoordToManifold p
  rwa [todaW_def, todaLambda_wCoordToManifold, todaBarLambda_wCoordToManifold] at h

private lemma laurentCoeff_le_zero_of_mem_D0 {a b : HolomorphicCircle}
    (ha : a ∈ holomorphicD0Submodule) (hb : b ∈ holomorphicD0Submodule) {k : ℤ} (hk : k ≤ 0) :
    laurentCoeff k (a * b) = if k = 0 then laurentCoeff 0 a * laurentCoeff 0 b else 0 := by
  have ha0 : projGe 0 a = a := mem_holomorphicD0Submodule_iff_projGe_eq.mp ha
  have hb0 : projGe 0 b = b := mem_holomorphicD0Submodule_iff_projGe_eq.mp hb
  have hsplit : a = laurentCoeff 0 a • 1 + projGe 1 a := by
    have h := projGe_sub_projGe_add_one 0 a; rw [zero_add, ha0, coordZPow_zero] at h
    rw [← h]; abel
  rw [hsplit, add_mul, smul_mul_assoc, one_mul, map_add, map_smul, smul_eq_mul, ← hb0,
    laurentCoeff_projGe_mul_projGe_eq_zero (by omega), add_zero, hb0]
  rcases eq_or_lt_of_le hk with rfl | hneg
  · simp
  · simp [hneg.ne, (mem_holomorphicD0Submodule_iff.mp hb) k hneg]

private lemma laurentCoeff_poleD0_mul_lt_neg_one {a b : HolomorphicCircle}
    (ha : a ∈ poleD0Submodule) (hb : b ∈ poleD0Submodule) {k : ℤ} (hk : k < -1) :
    laurentCoeff k (a * b) = if k = -2 then laurentCoeff (-1) a * laurentCoeff (-1) b else 0 := by
  have hz : coordZPow 2 * (a * b) = (coordZ * a) * (coordZ * b) := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, coordZPow_natCast]; ring
  have h := laurentCoeff_le_zero_of_mem_D0 (mem_poleD0Submodule_iff_coordZ_mul.mp ha)
    (mem_poleD0Submodule_iff_coordZ_mul.mp hb) (by omega : k + 2 ≤ 0)
  rw [← hz, laurentCoeff_coordZPow_mul, show k + 2 - 2 = k by omega, laurentCoeff_coordZ_mul,
    laurentCoeff_coordZ_mul, show (0 : ℤ) - 1 = -1 by omega] at h
  simpa [show k + 2 = 0 ↔ k = -2 by omega] using h

private lemma poleD0_decompose {a : HolomorphicCircle} (ha : a ∈ poleD0Submodule) :
    a = projGe 1 a + laurentCoeff 0 a • 1 + laurentCoeff (-1) a • coordZPow (-1) := by
  have h1 : a = projGe (-1) a := laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_projGe]; split_ifs with hk
    · rfl
    · exact mem_poleD0Submodule_iff.mp ha k (by omega)
  have h2 := projGe_sub_projGe_add_one (-1) a
  have h3 := projGe_sub_projGe_add_one 0 a
  rw [show (-1 : ℤ) + 1 = 0 by omega] at h2
  rw [zero_add, coordZPow_zero] at h3
  rw [← h2, ← h3, ← h1]; abel

private lemma laurentCoeff_poleD0_mul_neg_one {a b : HolomorphicCircle}
    (ha : a ∈ poleD0Submodule) (hb : b ∈ poleD0Submodule) :
    laurentCoeff (-1) (a * b) =
      laurentCoeff 0 a * laurentCoeff (-1) b + laurentCoeff (-1) a * laurentCoeff 0 b := by
  conv_lhs => rw [poleD0_decompose ha, poleD0_decompose hb]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_add, map_smul,
    smul_eq_mul]
  rw [laurentCoeff_projGe_mul_projGe_eq_zero (by omega),
    show laurentCoeff (-1) (projGe 1 a * coordZPow (-1)) = 0 by
      rw [mul_comm, laurentCoeff_coordZPow_mul, laurentCoeff_projGe]; simp,
    show laurentCoeff (-1) (coordZPow (-1) * projGe 1 b) = 0 by
      rw [laurentCoeff_coordZPow_mul, laurentCoeff_projGe]; simp,
    show laurentCoeff (-1) (coordZPow (-1) * coordZPow (-1)) = 0 by
      rw [← coordZPow_add, laurentCoeff_coordZPow]; simp]
  simp [laurentCoeff_projGe]; ring

private lemma laurentCoeff_poleD0_mul_zero {a b : HolomorphicCircle}
    (ha : a ∈ poleD0Submodule) (hb : b ∈ poleD0Submodule) :
    laurentCoeff 0 (a * b) = laurentCoeff 0 a * laurentCoeff 0 b +
      laurentCoeff 1 a * laurentCoeff (-1) b + laurentCoeff (-1) a * laurentCoeff 1 b := by
  conv_lhs => rw [poleD0_decompose ha, poleD0_decompose hb]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_add, map_smul,
    smul_eq_mul]
  rw [laurentCoeff_projGe_mul_projGe_eq_zero (by omega),
    show laurentCoeff 0 (projGe 1 a * coordZPow (-1)) = laurentCoeff 1 a by
      rw [mul_comm, laurentCoeff_coordZPow_mul, laurentCoeff_projGe]; simp,
    show laurentCoeff 0 (coordZPow (-1) * projGe 1 b) = laurentCoeff 1 b by
      rw [laurentCoeff_coordZPow_mul, laurentCoeff_projGe]; simp,
    show laurentCoeff 0 (coordZPow (-1) * coordZPow (-1)) = 0 by
      rw [← coordZPow_add, laurentCoeff_coordZPow]; simp]
  simp [laurentCoeff_projGe]; ring

private lemma todaMulSplit0_mem_DInfty (pt : WCoordM0) (X Y : TodaWTangent) :
    todaMulSplit0 pt X Y ∈ holomorphicDInftySubmodule := by
  rw [mem_holomorphicDInftySubmodule_iff, todaMulSplit0_def]; intro k hk
  simp only [map_add, laurentCoeff_projLe, laurentCoeff_algebraMap, show ¬ k ≤ 0 by omega,
    ↓reduceIte, hk.ne', add_zero]

private lemma todaMulSplit1_mem_D0 (pt : WCoordM0) (X Y : TodaWTangent) :
    todaMulSplit1 pt X Y ∈ holomorphicD0Submodule := by
  rw [mem_holomorphicD0Submodule_iff, todaMulSplit1_def]; intro k hk
  simp only [map_add, map_neg, laurentCoeff_projGe, laurentCoeff_algebraMap,
    show ¬ 1 ≤ k by omega, ↓reduceIte, hk.ne, neg_zero, add_zero]

private lemma pairToWTangentEquiv_symm_fst_add_snd (u : ℂ) (X : TodaWTangent) :
    ((pairToWTangentEquiv u).symm X).1.1 + ((pairToWTangentEquiv u).symm X).2.1 = X.1 := by
  rw [pairToWTangentEquiv_symm_fst, pairToWTangentEquiv_symm_snd]
  have h := projLe_zero_add_projGe_one X.1; linear_combination h

private lemma pairToWTangentEquiv_symm_snd_laurent_zero (u : ℂ) (Z : TodaWTangent) :
    laurentCoeff 0 ((pairToWTangentEquiv u).symm Z).2.1 = Z.2.1 := by
  rw [pairToWTangentEquiv_symm_snd, map_add, map_add, laurentCoeff_projGe,
    ite_eq_right (by omega), laurentCoeff_algebraMap, ite_eq_left rfl, map_smul,
    laurentCoeff_coordZInv, ite_eq_right (by omega), smul_zero, add_zero, zero_add]

private lemma pairToWTangentEquiv_symm_snd_laurent_one (u : ℂ) (Z : TodaWTangent) :
    laurentCoeff 1 ((pairToWTangentEquiv u).symm Z).2.1 = laurentCoeff 1 Z.1 := by
  rw [pairToWTangentEquiv_symm_snd, map_add, map_add, laurentCoeff_projGe,
    ite_eq_left (by omega), laurentCoeff_algebraMap, ite_eq_right (by omega), map_smul,
    laurentCoeff_coordZInv, ite_eq_right (by omega), smul_zero, add_zero, add_zero]

private lemma pairToWTangentEquiv_symm_snd_laurent_neg_one (u : ℂ) (Z : TodaWTangent) :
    laurentCoeff (-1) ((pairToWTangentEquiv u).symm Z).2.1 = Complex.exp u * Z.2.2 := by
  rw [pairToWTangentEquiv_symm_snd, map_add, map_add, laurentCoeff_projGe,
    ite_eq_right (by omega), laurentCoeff_algebraMap, ite_eq_right (by omega), map_smul,
    laurentCoeff_coordZInv, ite_eq_left rfl, smul_eq_mul, mul_one, add_zero, zero_add]

private lemma todaMulSplit1_eq_alt (pt : WCoordM0) (X Y : TodaWTangent) :
    todaMulSplit1 pt X Y =
      -coordZ * projGe 0 (X.1 * divCircle Y.1 (coordZ * derivCircle pt.w)) +
        algebraMap ℂ HolomorphicCircle (Complex.exp pt.u * X.2.2 * Y.2.2) := by
  have hw0 := derivW_nonvanishing pt; have hzw0 := coordZ_mul_derivW_nonvanishing pt
  rw [todaMulSplit1_def, neg_mul, ← projGe_one_coordZ_mul]
  congr 3; exact evalCircle_ext fun z hz ↦ by
    simp only [evalCircle_divCircle _ hw0 hz, evalCircle_mul, evalCircle_coordZ hz,
      evalCircle_divCircle _ hzw0 hz]
    field_simp [ne_zero_of_mem_unitCircle hz, isNonvanishingOnCircle_iff.mp hw0 z hz]

private lemma pairToWTangentEquiv_symm_todaMul_comp1 (pt : WCoordM0) (X Y : TodaWTangent) :
    let Xm := ((pairToWTangentEquiv pt.u).symm X).1.1
    let Xp := ((pairToWTangentEquiv pt.u).symm X).2.1
    let Ym := ((pairToWTangentEquiv pt.u).symm Y).1.1
    let Yp := ((pairToWTangentEquiv pt.u).symm Y).2.1
    let lam' := derivCircle (wCoordLambda pt.toWCoordPoint)
    let blam' := derivCircle (wCoordBarLambda pt.toWCoordPoint)
    let Q0 := todaMulSplit0 pt X Y
    let Q1 := todaMulSplit1 pt X Y
    (-Xm * Ym + lam' * Q0) + (Xp * Yp + blam' * Q1) = (todaMul pt X Y).1 := by
  intro Xm Xp Ym Yp lam' blam' Q0 Q1
  let zw' := coordZ * derivCircle pt.w; let qY := divCircle Y.1 zw'
  have hw0 := derivW_nonvanishing pt; have hzw0 := coordZ_mul_derivW_nonvanishing pt
  have hQ0_alt : Q0 = coordZ * projLe (-1) (X.1 * qY) +
      algebraMap ℂ HolomorphicCircle (Complex.exp pt.u * X.2.2 * Y.2.2) := by
    rw [show Q0 = todaMulSplit0 pt X Y from rfl, todaMulSplit0_def, ← projLe_zero_coordZ_mul]
    congr 2; exact evalCircle_ext fun z hz ↦ by
      simp only [evalCircle_divCircle _ hw0 hz, evalCircle_mul, evalCircle_coordZ hz, qY, zw',
        evalCircle_divCircle _ hzw0 hz]
      field_simp [ne_zero_of_mem_unitCircle hz, isNonvanishingOnCircle_iff.mp hw0 z hz]
  have hQ1_alt : Q1 = -coordZ * projGe 0 (X.1 * qY) +
      algebraMap ℂ HolomorphicCircle (Complex.exp pt.u * X.2.2 * Y.2.2) :=
    todaMulSplit1_eq_alt pt X Y
  have hzblam : coordZ * blam' = projGe 1 zw' - coordZ - Complex.exp pt.u • coordZInv := by
    change coordZ * derivCircle (wCoordBarLambda pt.toWCoordPoint) = _
    rw [derivCircle_wCoordBarLambda_eq, mul_sub, mul_sub, mul_one,
      coordZ_mul_derivCircle_projGe 1 pt.w, mul_smul_comm, ← coordZPow_one, ← coordZPow_add,
      show (1 : ℤ) + (-2) = -1 by omega, coordZPow_neg_one, coordZPow_one]
  have hXsum : Xm + Xp = X.1 := pairToWTangentEquiv_symm_fst_add_snd pt.u X
  have hYsum : Ym + Yp = Y.1 := pairToWTangentEquiv_symm_fst_add_snd pt.u Y
  have hsum_lam : lam' + blam' = derivCircle pt.w := by
    change derivCircle (wCoordLambda pt.toWCoordPoint) +
      derivCircle (wCoordBarLambda pt.toWCoordPoint) = derivCircle pt.w
    rw [← map_add, wCoordLambda_add_wCoordBarLambda]
  have hsplit : (-Xm * Ym + lam' * Q0) + (Xp * Yp + blam' * Q1) =
      -X.1 * Y.1 + X.1 * Yp + Y.1 * Xp + (lam' * Q0 + blam' * Q1) := by
    rw [← hXsum, ← hYsum]; ring
  have hq_lam : lam' * Q0 + blam' * Q1 = zw' * projLe (-1) (X.1 * qY) -
      projGe 1 zw' * (X.1 * qY) + (coordZ + Complex.exp pt.u • coordZInv) * (X.1 * qY) +
      derivCircle pt.w * algebraMap ℂ HolomorphicCircle (Complex.exp pt.u * X.2.2 * Y.2.2) := by
    have hlam : lam' = derivCircle pt.w - blam' := eq_sub_of_add_eq hsum_lam
    have hproj : projLe (-1) (X.1 * qY) + projGe 0 (X.1 * qY) = X.1 * qY := by
      have h := projGe_add_projLe_sub_one 0 (X.1 * qY); norm_num at h; linear_combination h
    calc lam' * Q0 + blam' * Q1
        = derivCircle pt.w * (coordZ * projLe (-1) (X.1 * qY)) - blam' * (coordZ *
            (projLe (-1) (X.1 * qY) + projGe 0 (X.1 * qY))) + derivCircle pt.w *
            algebraMap ℂ HolomorphicCircle (Complex.exp pt.u * X.2.2 * Y.2.2) := by
          rw [hQ0_alt, hQ1_alt, hlam]; ring
      _ = zw' * projLe (-1) (X.1 * qY) - (coordZ * blam') * (X.1 * qY) + derivCircle pt.w *
            algebraMap ℂ HolomorphicCircle (Complex.exp pt.u * X.2.2 * Y.2.2) := by
          rw [hproj]; dsimp only [zw']; ring
      _ = _ := by rw [hzblam]; ring
  have hX_proj : projLe (-1) (X.1 * qY) - projLe 0 X.1 * qY =
      projLe (-1) (projGe 1 X.1 * qY) - projGe 0 (projLe 0 X.1 * qY) := by
    have hX : projLe 0 X.1 * qY + projGe 1 X.1 * qY = X.1 * qY := by
      rw [← add_mul, projLe_zero_add_projGe_one]
    have hP := projGe_add_projLe_sub_one 0 (projLe 0 X.1 * qY); norm_num at hP
    rw [← hX, map_add]; linear_combination hP
  rw [hsplit, hq_lam, todaMul_apply]; dsimp only; refine evalCircle_ext fun z hz ↦ ?_
  have hz0 := ne_zero_of_mem_unitCircle hz
  have hwz := isNonvanishingOnCircle_iff.mp hw0 z hz
  have hqY_ev : evalCircle qY z = evalCircle Y.1 z / (z * evalCircle (derivCircle pt.w) z) := by
    rw [show qY = divCircle Y.1 zw' from rfl, evalCircle_divCircle _ hzw0 hz, evalCircle_mul,
      evalCircle_coordZ hz]
  have hX_sp := congrArg (fun f ↦ evalCircle f z) (projLe_zero_add_projGe_one X.1)
  have hXp_ev := congrArg (fun f ↦ evalCircle f z) hX_proj
  simp only [evalCircle_add, evalCircle_sub, evalCircle_mul] at hX_sp hXp_ev
  simp only [Xp, Yp, pairToWTangentEquiv_symm_snd, evalCircle_add, evalCircle_sub, evalCircle_neg,
    evalCircle_mul, evalCircle_smul, evalCircle_algebraMap _ hz, evalCircle_coordZ hz,
    evalCircle_coordZInv hz, evalCircle_divCircle _ hw0 hz, zw']
  have hlamQ : evalCircle (projLe (-1) (X.1 * qY)) z =
      (evalCircle X.1 z - evalCircle (projGe 1 X.1) z) * evalCircle qY z +
        evalCircle (projLe (-1) (projGe 1 X.1 * qY)) z -
        evalCircle (projGe 0 (projLe 0 X.1 * qY)) z := by
    have h1 := eq_sub_of_add_eq hX_sp
    linear_combination hXp_ev + evalCircle qY z * h1
  rw [hlamQ, hqY_ev]; field_simp [hz0, hwz]; ring

private lemma pairToWTangentEquiv_symm_todaMul_comp2 (pt : WCoordM0) (X Y : TodaWTangent) :
    let Xp := ((pairToWTangentEquiv pt.u).symm X).2.1
    let Yp := ((pairToWTangentEquiv pt.u).symm Y).2.1
    let blam' := derivCircle (wCoordBarLambda pt.toWCoordPoint)
    let Q1 := todaMulSplit1 pt X Y
    laurentCoeff 0 (Xp * Yp + blam' * Q1) = (todaMul pt X Y).2.1 := by
  intro Xp Yp blam' Q1
  let zw' := coordZ * derivCircle pt.w; let qY := divCircle Y.1 zw'
  have hzw0 := coordZ_mul_derivW_nonvanishing pt
  have hD := derivCircle_projGe_one_sub_one_mem_D0 pt.w
  have hQ1 := todaMulSplit1_mem_D0 pt X Y
  have hD0 : laurentCoeff 0 (derivCircle (projGe 1 pt.w) - 1) = laurentCoeff 1 pt.w - 1 := by
    rw [map_sub, laurentCoeff_derivCircle, laurentCoeff_projGe, ite_eq_left (by omega),
      laurentCoeff_one, ite_eq_left rfl, show (0 : ℤ) + 1 = 1 by omega]; norm_num
  have hzw1 : laurentCoeff 1 zw' = laurentCoeff 1 pt.w := by
    dsimp only [zw']; rw [laurentCoeff_coordZ_mul, sub_self, laurentCoeff_derivCircle,
      show (0 : ℤ) + 1 = 1 by omega]; norm_num
  have hQ1_0 : laurentCoeff 0 Q1 = Complex.exp pt.u * X.2.2 * Y.2.2 := by
    dsimp only [Q1]; rw [todaMulSplit1_def, map_add, map_neg, laurentCoeff_projGe,
      ite_eq_right (by omega), laurentCoeff_algebraMap, ite_eq_left rfl, neg_zero, zero_add]
  have hQ1_2 : laurentCoeff 2 Q1 = -laurentCoeff 1 (X.1 * qY) := by
    dsimp only [Q1]; rw [todaMulSplit1_eq_alt, neg_mul, map_add, map_neg,
      laurentCoeff_coordZ_mul, laurentCoeff_projGe, ite_eq_left (by omega),
      show (2 : ℤ) - 1 = 1 by omega, laurentCoeff_algebraMap, ite_eq_right (by omega), add_zero]
  have hmulV : (X.1 + X.2.2 • zw') * (qY + algebraMap ℂ HolomorphicCircle Y.2.2) =
      X.1 * qY + Y.2.2 • X.1 + X.2.2 • Y.1 + (X.2.2 * Y.2.2) • zw' :=
    evalCircle_ext fun z hz ↦ by
      have hz' := congrArg (fun f ↦ evalCircle f z) (mul_divCircle_cancel Y.1 hzw0)
      dsimp only [zw', qY] at hz' ⊢
      simp only [evalCircle_mul, evalCircle_smul, evalCircle_add, evalCircle_algebraMap _ hz]
        at hz' ⊢
      linear_combination X.2.2 * hz'
  have hR : laurentCoeff 1 ((X.1 + X.2.2 • zw') *
        (qY + algebraMap ℂ HolomorphicCircle Y.2.2)) =
      laurentCoeff 1 (X.1 * qY) + Y.2.2 * laurentCoeff 1 X.1 + X.2.2 * laurentCoeff 1 Y.1 +
        X.2.2 * Y.2.2 * laurentCoeff 1 pt.w := by
    rw [hmulV, map_add, map_add, map_add, map_smul, map_smul, map_smul, hzw1]
    simp only [smul_eq_mul]
  rw [todaMul_apply]; dsimp only
  rw [map_add, laurentCoeff_poleD0_mul_zero ((pairToWTangentEquiv pt.u).symm X).2.2
      ((pairToWTangentEquiv pt.u).symm Y).2.2]
  change _ + laurentCoeff 0 (derivCircle (wCoordBarLambda pt.toWCoordPoint) * Q1) = _
  rw [derivCircle_wCoordBarLambda_eq, sub_mul, map_sub,
    laurentCoeff_le_zero_of_mem_D0 hD hQ1 le_rfl, ite_eq_left rfl, smul_mul_assoc, map_smul,
    laurentCoeff_coordZPow_mul, show (0 : ℤ) - -2 = 2 by omega, smul_eq_mul]
  rw [pairToWTangentEquiv_symm_snd_laurent_zero, pairToWTangentEquiv_symm_snd_laurent_zero,
    pairToWTangentEquiv_symm_snd_laurent_one, pairToWTangentEquiv_symm_snd_laurent_one,
    pairToWTangentEquiv_symm_snd_laurent_neg_one, pairToWTangentEquiv_symm_snd_laurent_neg_one,
    hD0, hQ1_0, hQ1_2, map_smul, smul_eq_mul]
  change _ = Complex.exp pt.u * laurentCoeff 1 ((X.1 + X.2.2 • zw') *
    (qY + algebraMap ℂ HolomorphicCircle Y.2.2)) - Complex.exp pt.u * X.2.2 * Y.2.2 +
    X.2.1 * Y.2.1
  rw [hR]; ring

private lemma pairToWTangentEquiv_symm_todaMul_comp3 (pt : WCoordM0) (X Y : TodaWTangent) :
    let Xp := ((pairToWTangentEquiv pt.u).symm X).2.1
    let Yp := ((pairToWTangentEquiv pt.u).symm Y).2.1
    let blam' := derivCircle (wCoordBarLambda pt.toWCoordPoint)
    let Q1 := todaMulSplit1 pt X Y
    Complex.exp (-pt.u) * laurentCoeff (-1) (Xp * Yp + blam' * Q1) = (todaMul pt X Y).2.2 := by
  intro Xp Yp blam' Q1
  have hD := derivCircle_projGe_one_sub_one_mem_D0 pt.w
  have hQ1 := todaMulSplit1_mem_D0 pt X Y
  have hQ1_1 : laurentCoeff 1 Q1 = -laurentCoeff 0
      (X.1 * divCircle Y.1 (coordZ * derivCircle pt.w)) := by
    dsimp only [Q1]; rw [todaMulSplit1_eq_alt, neg_mul, map_add, map_neg,
      laurentCoeff_coordZ_mul, laurentCoeff_projGe, ite_eq_left (by omega),
      show (1 : ℤ) - 1 = 0 by omega, laurentCoeff_algebraMap, ite_eq_right (by omega), add_zero]
  have hexp : Complex.exp (-pt.u) * Complex.exp pt.u = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [todaMul_apply]; dsimp only
  rw [map_add, laurentCoeff_poleD0_mul_neg_one ((pairToWTangentEquiv pt.u).symm X).2.2
      ((pairToWTangentEquiv pt.u).symm Y).2.2]
  change _ * (_ + laurentCoeff (-1) (derivCircle (wCoordBarLambda pt.toWCoordPoint) * Q1)) = _
  rw [derivCircle_wCoordBarLambda_eq, sub_mul, map_sub,
    laurentCoeff_le_zero_of_mem_D0 hD hQ1 (by omega), ite_eq_right (by omega), zero_sub,
    smul_mul_assoc, map_smul, laurentCoeff_coordZPow_mul, show (-1 : ℤ) - -2 = 1 by omega,
    smul_eq_mul]
  rw [pairToWTangentEquiv_symm_snd_laurent_zero, pairToWTangentEquiv_symm_snd_laurent_zero,
    pairToWTangentEquiv_symm_snd_laurent_neg_one, pairToWTangentEquiv_symm_snd_laurent_neg_one,
    hQ1_1]
  linear_combination (laurentCoeff 0 (X.1 * divCircle Y.1 (coordZ * derivCircle pt.w)) +
    X.2.2 * Y.2.1 + X.2.1 * Y.2.2) * hexp

private lemma pairToWTangentEquiv_symm_todaMul_aux (pt : WCoordM0) (X Y : TodaWTangent) :
    pairToWTangentEquiv pt.u
      (⟨-((pairToWTangentEquiv pt.u).symm X).1.1 * ((pairToWTangentEquiv pt.u).symm Y).1.1 +
          derivCircle (wCoordLambda pt.toWCoordPoint) * todaMulSplit0 pt X Y,
        by
          rw [neg_mul]
          exact Subalgebra.add_mem _ (Subalgebra.neg_mem _ (Subalgebra.mul_mem _
              ((pairToWTangentEquiv pt.u).symm X).1.2 ((pairToWTangentEquiv pt.u).symm Y).1.2))
            (Subalgebra.mul_mem _ (derivCircle_wCoordLambda_mem pt)
              (todaMulSplit0_mem_DInfty pt X Y))⟩,
       ⟨((pairToWTangentEquiv pt.u).symm X).2.1 * ((pairToWTangentEquiv pt.u).symm Y).2.1 +
          derivCircle (wCoordBarLambda pt.toWCoordPoint) * todaMulSplit1 pt X Y,
        by
          rw [mem_poleD0Submodule_iff]; intro k hk
          have hQ := todaMulSplit1_mem_D0 pt X Y
          rw [map_add, laurentCoeff_poleD0_mul_lt_neg_one
              ((pairToWTangentEquiv pt.u).symm X).2.2 ((pairToWTangentEquiv pt.u).symm Y).2.2 hk,
            derivCircle_wCoordBarLambda_eq, sub_mul, map_sub,
            laurentCoeff_le_zero_of_mem_D0 (derivCircle_projGe_one_sub_one_mem_D0 pt.w) hQ
              (by omega)]
          simp only [show k ≠ 0 by omega, ↓reduceIte, zero_sub, smul_mul_assoc, map_smul,
            laurentCoeff_coordZPow_mul, smul_eq_mul]
          split_ifs with hk2
          · subst hk2
            have hq0 : laurentCoeff 0 (todaMulSplit1 pt X Y) = Complex.exp pt.u * X.2.2 * Y.2.2 :=
              by rw [todaMulSplit1_def, map_add, map_neg, laurentCoeff_projGe,
                   ite_eq_right (by omega), laurentCoeff_algebraMap, ite_eq_left rfl, neg_zero,
                   zero_add]
            simp [hq0]; ring
          · rw [(mem_holomorphicD0Submodule_iff.mp hQ) (k - -2) (by omega), mul_zero, neg_zero,
              add_zero]⟩) = todaMul pt X Y := by
  rw [pairToWTangentEquiv_apply]
  exact Prod.ext (pairToWTangentEquiv_symm_todaMul_comp1 pt X Y)
    (Prod.ext (pairToWTangentEquiv_symm_todaMul_comp2 pt X Y)
      (pairToWTangentEquiv_symm_todaMul_comp3 pt X Y))

/-- First pair-coordinate factorization of `todaMul pt X Y` along `ℋ(D_∞)`. -/
theorem pairToWTangentEquiv_symm_todaMul_fst (pt : WCoordM0) (X Y : TodaWTangent) :
    ((pairToWTangentEquiv pt.u).symm (todaMul pt X Y)).1.1 =
      -((pairToWTangentEquiv pt.u).symm X).1.1 * ((pairToWTangentEquiv pt.u).symm Y).1.1 +
        derivCircle (wCoordLambda pt.toWCoordPoint) * todaMulSplit0 pt X Y := by
  have h := congrArg (fun W ↦ ((pairToWTangentEquiv pt.u).symm W).1.1)
    (pairToWTangentEquiv_symm_todaMul_aux pt X Y)
  rw [LinearEquiv.symm_apply_apply] at h; exact h.symm

/-- Second pair-coordinate factorization of `todaMul pt X Y` along `z⁻¹ ℋ(D₀)`. -/
theorem pairToWTangentEquiv_symm_todaMul_snd (pt : WCoordM0) (X Y : TodaWTangent) :
    ((pairToWTangentEquiv pt.u).symm (todaMul pt X Y)).2.1 =
      ((pairToWTangentEquiv pt.u).symm X).2.1 * ((pairToWTangentEquiv pt.u).symm Y).2.1 +
        derivCircle (wCoordBarLambda pt.toWCoordPoint) * todaMulSplit1 pt X Y := by
  have h := congrArg (fun W ↦ ((pairToWTangentEquiv pt.u).symm W).2.1)
    (pairToWTangentEquiv_symm_todaMul_aux pt X Y)
  rw [LinearEquiv.symm_apply_apply] at h; exact h.symm

/-- Commutativity of the tangent-space product `todaMul`. -/
theorem todaMul_comm (pt : WCoordM0) (X Y : TodaWTangent) :
    todaMul pt X Y = todaMul pt Y X := by
  apply (pairToWTangentEquiv pt.u).symm.injective
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [pairToWTangentEquiv_symm_todaMul_fst, pairToWTangentEquiv_symm_todaMul_fst,
      todaMulSplit0_def, todaMulSplit0_def, mul_comm X.1 Y.1,
      show Complex.exp pt.u * X.2.2 * Y.2.2 = Complex.exp pt.u * Y.2.2 * X.2.2 by ring]
    ring
  · rw [pairToWTangentEquiv_symm_todaMul_snd, pairToWTangentEquiv_symm_todaMul_snd,
      todaMulSplit1_def, todaMulSplit1_def, mul_comm X.1 Y.1,
      show Complex.exp pt.u * X.2.2 * Y.2.2 = Complex.exp pt.u * Y.2.2 * X.2.2 by ring]
    ring

/-- Splitting identity for `dLambdaSigma` on `todaMul` modulo `λ_σ'(p)` along `unitCircle`. -/
theorem dLambdaSigma_todaMul_sub_mul (pt : WCoordM0) (σ : ℂ) {p : ℂ} (hp : p ∈ unitCircle)
    (X Y : TodaWTangent) :
    dLambdaSigma pt.u σ p hp (todaMul pt X Y) -
        dLambdaSigma pt.u σ p hp X * dLambdaSigma pt.u σ p hp Y =
      evalCircle (derivCircle (lambdaSigma pt σ)) p *
        (evalCircle (todaMulSplit1 pt X Y) p -
          (σ - 1) * evalCircle (divCircle (X.1 * Y.1) (derivCircle pt.w)) p) := by
  have hdls : ∀ W : TodaWTangent, dLambdaSigma pt.u σ p hp W =
      (σ - 1) * evalCircle ((pairToWTangentEquiv pt.u).symm W).1.1 p +
        σ * evalCircle ((pairToWTangentEquiv pt.u).symm W).2.1 p := fun W ↦ by
    rw [dLambdaSigma_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, dLambda_apply, dBarLambda_apply, evalHolomorphicDInfty_apply,
      evalSimplePoleDInftyFun_eq_evalCircle _ hp, evalPoleD0_apply,
      evalPoleD0Fun_eq_evalCircle _ hp]
  have hsum : ∀ W : TodaWTangent, evalCircle ((pairToWTangentEquiv pt.u).symm W).1.1 p +
      evalCircle ((pairToWTangentEquiv pt.u).symm W).2.1 p = evalCircle W.1 p := fun W ↦ by
    have h := congrArg (fun f ↦ evalCircle f p) (pairToWTangentEquiv_symm_fst_add_snd pt.u W)
    simpa [evalCircle_add] using h
  have hQdiff : evalCircle (todaMulSplit0 pt X Y) p = evalCircle (todaMulSplit1 pt X Y) p +
      evalCircle (divCircle (X.1 * Y.1) (derivCircle pt.w)) p := by
    have h := congrArg (fun f ↦ evalCircle f p) (projLe_zero_add_projGe_one
      (divCircle (X.1 * Y.1) (derivCircle pt.w)))
    simp only [todaMulSplit0_def, todaMulSplit1_def, evalCircle_add, evalCircle_neg] at h ⊢
    linear_combination h
  have hls' : evalCircle (derivCircle (lambdaSigma pt σ)) p =
      (σ - 1) * evalCircle (derivCircle (wCoordLambda pt.toWCoordPoint)) p +
        σ * evalCircle (derivCircle (wCoordBarLambda pt.toWCoordPoint)) p := by
    rw [lambdaSigma_def, map_add, derivCircle.map_smul, derivCircle.map_smul, evalCircle_add,
      evalCircle_smul, evalCircle_smul]; ring
  have hw_sum : evalCircle (derivCircle (wCoordLambda pt.toWCoordPoint)) p +
      evalCircle (derivCircle (wCoordBarLambda pt.toWCoordPoint)) p =
      evalCircle (derivCircle pt.w) p := by
    have h := congrArg (fun f ↦ evalCircle (derivCircle f) p)
      (wCoordLambda_add_wCoordBarLambda pt.toWCoordPoint)
    simpa [map_add, evalCircle_add] using h
  have hdiv : evalCircle X.1 p * evalCircle Y.1 p =
      evalCircle (divCircle (X.1 * Y.1) (derivCircle pt.w)) p *
        evalCircle (derivCircle pt.w) p := by
    have h := congrArg (fun f ↦ evalCircle f p)
      (mul_divCircle_cancel (X.1 * Y.1) (derivW_nonvanishing pt))
    simpa [evalCircle_mul, mul_comm] using h.symm
  have hXY : (evalCircle ((pairToWTangentEquiv pt.u).symm X).1.1 p +
        evalCircle ((pairToWTangentEquiv pt.u).symm X).2.1 p) *
      (evalCircle ((pairToWTangentEquiv pt.u).symm Y).1.1 p +
        evalCircle ((pairToWTangentEquiv pt.u).symm Y).2.1 p) =
      evalCircle (divCircle (X.1 * Y.1) (derivCircle pt.w)) p *
        (evalCircle (derivCircle (wCoordLambda pt.toWCoordPoint)) p +
          evalCircle (derivCircle (wCoordBarLambda pt.toWCoordPoint)) p) := by
    rw [hsum X, hsum Y, hw_sum, ← hdiv]
  rw [hdls (todaMul pt X Y), hdls X, hdls Y, pairToWTangentEquiv_symm_todaMul_fst,
    pairToWTangentEquiv_symm_todaMul_snd]
  simp only [evalCircle_add, neg_mul, evalCircle_neg, evalCircle_mul]
  rw [hls', hQdiff]
  linear_combination -(σ * (σ - 1)) * hXY

/-- Multiplicativity of the canonical-coordinate differential `du_p` on `todaMul`. -/
theorem dCanonicalCoord_todaMul (pt : WCoordM0) {p : ℂ} (hp : p ∈ unitCircle)
    (X Y : TodaWTangent) :
    dCanonicalCoord pt p hp (todaMul pt X Y) =
      dCanonicalCoord pt p hp X * dCanonicalCoord pt p hp Y := by
  have hw0 := derivW_nonvanishing pt
  have hzero : evalCircle (derivCircle (lambdaSigma pt (evalCircle (wCoordSigma pt) p))) p = 0 := by
    have hlam : evalCircle (derivCircle (wCoordLambda pt.toWCoordPoint)) p +
        evalCircle (derivCircle (wCoordBarLambda pt.toWCoordPoint)) p =
        evalCircle (derivCircle pt.w) p := by
      have h := congrArg (fun f ↦ evalCircle (derivCircle f) p)
        (wCoordLambda_add_wCoordBarLambda pt.toWCoordPoint)
      simpa [map_add, evalCircle_add] using h
    have hsig : evalCircle (wCoordSigma pt) p * evalCircle (derivCircle pt.w) p =
        evalCircle (derivCircle (wCoordLambda pt.toWCoordPoint)) p := by
      rw [wCoordSigma_def, todaSigma_def, todaLambda_wCoordToManifold, todaW_wCoordToManifold,
        evalCircle_divCircle _ hw0 hp]
      exact div_mul_cancel₀ _ (isNonvanishingOnCircle_iff.mp hw0 p hp)
    have hblam : evalCircle (derivCircle (wCoordBarLambda pt.toWCoordPoint)) p =
        evalCircle (derivCircle pt.w) p -
          evalCircle (derivCircle (wCoordLambda pt.toWCoordPoint)) p := eq_sub_of_add_eq' hlam
    rw [lambdaSigma_def, map_add, derivCircle.map_smul, derivCircle.map_smul, evalCircle_add,
      evalCircle_smul, evalCircle_smul, hblam, ← hsig]
    ring
  have h := dLambdaSigma_todaMul_sub_mul pt (evalCircle (wCoordSigma pt) p) hp X Y
  rw [hzero, zero_mul, sub_eq_zero] at h
  simpa [dCanonicalCoord_def] using h

private lemma isPreconnected_polar (I : Set ℝ) (hI : Convex ℝ I) :
    IsPreconnected ((fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
      (I ×ˢ Set.univ)) := by
  have hc : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by fun_prop
  exact (hI.prod convex_univ).isPreconnected.image _ hc.continuousOn

private lemma isPreconnected_outerUnitDisc : IsPreconnected {w : ℂ | 1 ≤ ‖w‖} := by
  have heq : {w : ℂ | 1 ≤ ‖w‖} =
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Set.Ici 1 ×ˢ Set.univ) := by
    ext w; refine ⟨fun hw ↦ ⟨⟨‖w‖, Complex.arg w⟩, ⟨hw, trivial⟩,
      Complex.norm_mul_exp_arg_mul_I w⟩, ?_⟩
    rintro ⟨⟨r, θ⟩, ⟨hr, _⟩, rfl⟩
    rw [mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr),
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr
  rw [heq]; exact isPreconnected_polar (Set.Ici 1) (convex_Ici 1)

private lemma isPreconnected_puncturedClosedUnitDisc : IsPreconnected (closedUnitDisc \ {0}) := by
  have heq : closedUnitDisc \ {0} =
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
        (Set.Ioc 0 1 ×ˢ Set.univ) := by
    ext w; refine ⟨fun ⟨hw1, hw0⟩ ↦ ⟨⟨‖w‖, Complex.arg w⟩,
      ⟨⟨norm_pos_iff.mpr hw0, mem_closedUnitDisc_iff.mp hw1⟩, trivial⟩,
      Complex.norm_mul_exp_arg_mul_I w⟩, ?_⟩
    rintro ⟨⟨r, θ⟩, ⟨⟨hr0, hr1⟩, _⟩, rfl⟩
    refine ⟨mem_closedUnitDisc_iff.mpr ?_, mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne')
      (Complex.exp_ne_zero _)⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
  rw [heq]; exact isPreconnected_polar (Set.Ioc 0 1) (convex_Ioc 0 1)

private lemma analyticOnNhd_deriv {s : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f s) :
    AnalyticOnNhd ℂ (deriv f) s := by
  have ho : IsOpen {z : ℂ | AnalyticAt ℂ f z} := isOpen_analyticAt ℂ f
  have hd : DifferentiableOn ℂ f {z : ℂ | AnalyticAt ℂ f z} :=
    fun _ hz ↦ hz.differentiableAt.differentiableWithinAt
  exact ((hd.deriv ho).analyticOnNhd ho).mono hf

private lemma frequently_unitCircle_nhdsWithin_one : ∃ᶠ z in 𝓝[≠] (1 : ℂ), z ∈ unitCircle := by
  rw [Filter.frequently_iff]; intro U hU
  obtain ⟨V, hVo, h1V, hVU⟩ := mem_nhdsWithin.mp hU
  have hc : ContinuousAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) 0 := by fun_prop
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds
    ((show Complex.exp ((0 : ℝ) * Complex.I) = 1 by simp) ▸ hVo.mem_nhds h1V))
  let t : ℝ := min (δ / 2) (Real.pi / 2)
  have ht0 : 0 < t := lt_min (half_pos hδ) (half_pos Real.pi_pos)
  refine ⟨Complex.exp ((t : ℂ) * Complex.I), hVU ⟨hb (mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ))), fun heq ↦ ?_⟩, ?_⟩
  · have him := congrArg Complex.im heq
    rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    exact (Real.sin_pos_of_pos_of_lt_pi ht0 ((min_le_right _ _).trans_lt
      (half_lt_self Real.pi_pos))).ne' him
  · rw [mem_unitCircle_iff, Complex.norm_exp_ofReal_mul_I]

/-- Multiplicativity of `dLambda` at critical points of `λ(z)` on `{1 ≤ ‖z‖}`. -/
theorem dLambda_todaMul_of_deriv_eq_zero (pt : WCoordM0) {z : ℂ} (hz : 1 ≤ ‖z‖)
    (hcrit : deriv (evalSimplePoleDInftyFun
      ⟨wCoordLambda pt.toWCoordPoint, wCoordLambda_mem_simplePoleDInfty pt.toWCoordPoint⟩) z = 0)
    (X Y : TodaWTangent) :
    dLambda pt.u z hz (todaMul pt X Y) = -(dLambda pt.u z hz X * dLambda pt.u z hz Y) := by
  let lift : holomorphicDInftySubmodule → simplePoleDInftySubmodule :=
    fun f ↦ ⟨f.1, holomorphicDInftySubmodule_le_simplePoleDInftySubmodule f.2⟩
  let Wm := lift ((pairToWTangentEquiv pt.u).symm (todaMul pt X Y)).1
  let Xm := lift ((pairToWTangentEquiv pt.u).symm X).1
  let Ym := lift ((pairToWTangentEquiv pt.u).symm Y).1
  let lam : simplePoleDInftySubmodule :=
    ⟨wCoordLambda pt.toWCoordPoint, wCoordLambda_mem_simplePoleDInfty pt.toWCoordPoint⟩
  let Q0 : simplePoleDInftySubmodule :=
    ⟨todaMulSplit0 pt X Y,
      holomorphicDInftySubmodule_le_simplePoleDInftySubmodule (todaMulSplit0_mem_DInfty pt X Y)⟩
  let φ₁ : ℂ → ℂ := evalSimplePoleDInftyFun Wm
  let φ₂ : ℂ → ℂ := fun w ↦ -(evalSimplePoleDInftyFun Xm w * evalSimplePoleDInftyFun Ym w) +
    deriv (evalSimplePoleDInftyFun lam) w * evalSimplePoleDInftyFun Q0 w
  have hφ₁ : AnalyticOnNhd ℂ φ₁ {w : ℂ | 1 ≤ ‖w‖} := analyticOnNhd_evalSimplePoleDInftyFun Wm
  have hφ₂ : AnalyticOnNhd ℂ φ₂ {w : ℂ | 1 ≤ ‖w‖} :=
    ((analyticOnNhd_evalSimplePoleDInftyFun Xm).mul
      (analyticOnNhd_evalSimplePoleDInftyFun Ym)).neg.add
      ((analyticOnNhd_deriv (analyticOnNhd_evalSimplePoleDInftyFun lam)).mul
        (analyticOnNhd_evalSimplePoleDInftyFun Q0))
  have hS1 : ∀ w ∈ unitCircle, φ₁ w = φ₂ w := fun w hw ↦ by
    have hfac := congrArg (fun f ↦ evalCircle f w) (pairToWTangentEquiv_symm_todaMul_fst pt X Y)
    dsimp only [φ₁, φ₂, Wm, Xm, Ym, lam, Q0, lift]
    rw [evalSimplePoleDInftyFun_eq_evalCircle _ hw, evalSimplePoleDInftyFun_eq_evalCircle _ hw,
      evalSimplePoleDInftyFun_eq_evalCircle _ hw, deriv_evalSimplePoleDInftyFun_eq_evalCircle _ hw,
      evalSimplePoleDInftyFun_eq_evalCircle _ hw]
    rw [evalCircle_add, evalCircle_mul, evalCircle_neg, neg_mul, evalCircle_mul] at hfac
    exact hfac
  have hev : φ₁ =ᶠ[𝓝 (1 : ℂ)] φ₂ :=
    AnalyticAt.frequently_eq_iff_eventually_eq (hφ₁ 1 (by simp)) (hφ₂ 1 (by simp)) |>.mp
      (frequently_unitCircle_nhdsWithin_one.mono hS1)
  have heq := hφ₁.eqOn_of_preconnected_of_eventuallyEq hφ₂ isPreconnected_outerUnitDisc
    (by simp) hev hz
  simp only [dLambda_apply, evalHolomorphicDInfty_apply]
  change φ₁ z = -(evalSimplePoleDInftyFun Xm z * evalSimplePoleDInftyFun Ym z)
  rw [heq]; dsimp only [φ₂]; rw [hcrit, zero_mul, add_zero]

/-- Multiplicativity of `dBarLambda` at critical points of `λ̄(z)` on `{z ≠ 0 ∧ ‖z‖ ≤ 1}`. -/
theorem dBarLambda_todaMul_of_deriv_eq_zero (pt : WCoordM0) {z : ℂ} (hz : z ≠ 0 ∧ ‖z‖ ≤ 1)
    (hcrit : deriv (evalPoleD0Fun
      ⟨wCoordBarLambda pt.toWCoordPoint, wCoordBarLambda_mem_poleD0 pt.toWCoordPoint⟩) z = 0)
    (X Y : TodaWTangent) :
    dBarLambda pt.u z hz (todaMul pt X Y) = dBarLambda pt.u z hz X * dBarLambda pt.u z hz Y := by
  let Wm := ((pairToWTangentEquiv pt.u).symm (todaMul pt X Y)).2
  let Xm := ((pairToWTangentEquiv pt.u).symm X).2
  let Ym := ((pairToWTangentEquiv pt.u).symm Y).2
  let blam : poleD0Submodule :=
    ⟨wCoordBarLambda pt.toWCoordPoint, wCoordBarLambda_mem_poleD0 pt.toWCoordPoint⟩
  let Q1 : poleD0Submodule := ⟨todaMulSplit1 pt X Y, mem_poleD0Submodule_iff.mpr fun k hk ↦
    (mem_holomorphicD0Submodule_iff.mp (todaMulSplit1_mem_D0 pt X Y)) k (by omega)⟩
  let ψ₁ : ℂ → ℂ := evalPoleD0Fun Wm
  let ψ₂ : ℂ → ℂ := fun w ↦ evalPoleD0Fun Xm w * evalPoleD0Fun Ym w +
    deriv (evalPoleD0Fun blam) w * evalPoleD0Fun Q1 w
  have hψ₁ : AnalyticOnNhd ℂ ψ₁ (closedUnitDisc \ {0}) := analyticOnNhd_evalPoleD0Fun Wm
  have hψ₂ : AnalyticOnNhd ℂ ψ₂ (closedUnitDisc \ {0}) :=
    ((analyticOnNhd_evalPoleD0Fun Xm).mul (analyticOnNhd_evalPoleD0Fun Ym)).add
      ((analyticOnNhd_deriv (analyticOnNhd_evalPoleD0Fun blam)).mul
        (analyticOnNhd_evalPoleD0Fun Q1))
  have hS1 : ∀ w ∈ unitCircle, ψ₁ w = ψ₂ w := fun w hw ↦ by
    have hfac := congrArg (fun f ↦ evalCircle f w) (pairToWTangentEquiv_symm_todaMul_snd pt X Y)
    dsimp only [ψ₁, ψ₂, Wm, Xm, Ym, blam, Q1]
    rw [evalPoleD0Fun_eq_evalCircle _ hw, evalPoleD0Fun_eq_evalCircle _ hw,
      evalPoleD0Fun_eq_evalCircle _ hw, deriv_evalPoleD0Fun_eq_evalCircle _ hw,
      evalPoleD0Fun_eq_evalCircle _ hw]
    rw [evalCircle_add, evalCircle_mul, evalCircle_mul] at hfac
    exact hfac
  have h1 : (1 : ℂ) ∈ closedUnitDisc \ {0} := ⟨mem_closedUnitDisc_iff.mpr (by simp), one_ne_zero⟩
  have hev : ψ₁ =ᶠ[𝓝 (1 : ℂ)] ψ₂ :=
    AnalyticAt.frequently_eq_iff_eventually_eq (hψ₁ 1 h1) (hψ₂ 1 h1) |>.mp
      (frequently_unitCircle_nhdsWithin_one.mono hS1)
  have heq := hψ₁.eqOn_of_preconnected_of_eventuallyEq hψ₂ isPreconnected_puncturedClosedUnitDisc
    h1 hev ⟨mem_closedUnitDisc_iff.mpr hz.2, hz.1⟩
  simp only [dBarLambda_apply, evalPoleD0_apply]
  change ψ₁ z = evalPoleD0Fun Xm z * evalPoleD0Fun Ym z
  rw [heq]; dsimp only [ψ₂]; rw [hcrit, zero_mul, add_zero]

/-- Associativity of `todaMul` on `TodaWTangent` at every point `pt : WCoordM0`. -/
theorem todaMul_assoc (pt : WCoordM0) (X Y Z : TodaWTangent) :
    todaMul pt (todaMul pt X Y) Z = todaMul pt X (todaMul pt Y Z) := by
  let W := todaMul pt (todaMul pt X Y) Z - todaMul pt X (todaMul pt Y Z)
  have hcomm : todaMul pt X (todaMul pt Y Z) = todaMul pt (todaMul pt Y Z) X := todaMul_comm _ _ _
  let Xm := ((pairToWTangentEquiv pt.u).symm X).1.1
  let Zm := ((pairToWTangentEquiv pt.u).symm Z).1.1
  let Xp := ((pairToWTangentEquiv pt.u).symm X).2.1
  let Zp := ((pairToWTangentEquiv pt.u).symm Z).2.1
  let lam' := derivCircle (wCoordLambda pt.toWCoordPoint)
  let blam' := derivCircle (wCoordBarLambda pt.toWCoordPoint)
  let Q0 := todaMulSplit0 pt (todaMul pt X Y) Z - todaMulSplit0 pt X Y * Zm -
    (todaMulSplit0 pt (todaMul pt Y Z) X - todaMulSplit0 pt Y Z * Xm)
  let Q1 := todaMulSplit1 pt (todaMul pt X Y) Z + todaMulSplit1 pt X Y * Zp -
    (todaMulSplit1 pt (todaMul pt Y Z) X + todaMulSplit1 pt Y Z * Xp)
  have hWm : ((pairToWTangentEquiv pt.u).symm W).1.1 = lam' * Q0 := by
    dsimp only [W]
    rw [map_sub, Prod.fst_sub, Submodule.coe_sub, hcomm, pairToWTangentEquiv_symm_todaMul_fst,
      pairToWTangentEquiv_symm_todaMul_fst, pairToWTangentEquiv_symm_todaMul_fst,
      pairToWTangentEquiv_symm_todaMul_fst]
    dsimp only [Xm, Zm, lam', Q0]; ring
  have hWp : ((pairToWTangentEquiv pt.u).symm W).2.1 = blam' * Q1 := by
    dsimp only [W]
    rw [map_sub, Prod.snd_sub, Submodule.coe_sub, hcomm, pairToWTangentEquiv_symm_todaMul_snd,
      pairToWTangentEquiv_symm_todaMul_snd, pairToWTangentEquiv_symm_todaMul_snd,
      pairToWTangentEquiv_symm_todaMul_snd]
    dsimp only [Xp, Zp, blam', Q1]; ring
  have hQ0_mem : Q0 ∈ holomorphicDInftySubmodule := Submodule.sub_mem _
    (Submodule.sub_mem _ (todaMulSplit0_mem_DInfty pt (todaMul pt X Y) Z)
      (Subalgebra.mul_mem holomorphicDInftySubalgebra (todaMulSplit0_mem_DInfty pt X Y)
        ((pairToWTangentEquiv pt.u).symm Z).1.2))
    (Submodule.sub_mem _ (todaMulSplit0_mem_DInfty pt (todaMul pt Y Z) X)
      (Subalgebra.mul_mem holomorphicDInftySubalgebra (todaMulSplit0_mem_DInfty pt Y Z)
        ((pairToWTangentEquiv pt.u).symm X).1.2))
  have hQ1_mem : Q1 ∈ poleD0Submodule := by
    have hmul_mem : ∀ U V T : TodaWTangent,
        todaMulSplit1 pt U V * ((pairToWTangentEquiv pt.u).symm T).2.1 ∈ poleD0Submodule := by
      intro U V T; rw [mem_poleD0Submodule_iff_coordZ_mul,
        show coordZ * (todaMulSplit1 pt U V * ((pairToWTangentEquiv pt.u).symm T).2.1) =
          todaMulSplit1 pt U V * (coordZ * ((pairToWTangentEquiv pt.u).symm T).2.1) by ring]
      exact Subalgebra.mul_mem holomorphicD0Subalgebra (todaMulSplit1_mem_D0 pt U V)
        (mem_poleD0Submodule_iff_coordZ_mul.mp ((pairToWTangentEquiv pt.u).symm T).2.2)
    exact Submodule.sub_mem _
      (Submodule.add_mem _ (mem_poleD0Submodule_iff.mpr fun k hk ↦
        (mem_holomorphicD0Submodule_iff.mp (todaMulSplit1_mem_D0 pt (todaMul pt X Y) Z)) k
          (by omega)) (hmul_mem X Y Z))
      (Submodule.add_mem _ (mem_poleD0Submodule_iff.mpr fun k hk ↦
        (mem_holomorphicD0Submodule_iff.mp (todaMulSplit1_mem_D0 pt (todaMul pt Y Z) X)) k
          (by omega)) (hmul_mem Y Z X))
  have hQ_eq : Q0 = Q1 := evalCircle_ext fun p hp ↦ by
    have h5 := condT5_iff.mp (isInM0_iff.mp pt.isInM0).2.2.2.2 p hp
    rw [todaLambda_wCoordToManifold, todaBarLambda_wCoordToManifold] at h5
    have hsig : evalCircle (wCoordSigma pt) p * evalCircle (derivCircle pt.w) p =
        evalCircle lam' p := by
      rw [wCoordSigma_def, todaSigma_def, todaLambda_wCoordToManifold, todaW_wCoordToManifold,
        evalCircle_divCircle _ (derivW_nonvanishing pt) hp]
      exact div_mul_cancel₀ _ (isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) p hp)
    have hlam_sum : evalCircle lam' p + evalCircle blam' p = evalCircle (derivCircle pt.w) p := by
      have h := congrArg (fun f ↦ evalCircle (derivCircle f) p)
        (wCoordLambda_add_wCoordBarLambda pt.toWCoordPoint)
      simpa [map_add, evalCircle_add] using h
    have hdu : dCanonicalCoord pt p hp W = 0 := by
      simp only [W, map_sub, dCanonicalCoord_todaMul]; ring
    have hd : dCanonicalCoord pt p hp W =
        (evalCircle (wCoordSigma pt) p - 1) * evalCircle ((pairToWTangentEquiv pt.u).symm W).1.1 p +
          evalCircle (wCoordSigma pt) p * evalCircle ((pairToWTangentEquiv pt.u).symm W).2.1 p := by
      rw [dCanonicalCoord_def, dLambdaSigma_def, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, dLambda_apply, dBarLambda_apply,
        evalHolomorphicDInfty_apply, evalSimplePoleDInftyFun_eq_evalCircle _ hp,
        evalPoleD0_apply, evalPoleD0Fun_eq_evalCircle _ hp]
    rw [hdu, hWm, hWp, evalCircle_mul, evalCircle_mul] at hd
    have h1 : (evalCircle (wCoordSigma pt) p - 1) * evalCircle (derivCircle pt.w) p =
        -evalCircle blam' p := by
      rw [sub_mul, one_mul, hsig]; exact eq_neg_of_add_eq_zero_left (by rw [← hlam_sum]; ring)
    have hd' := congrArg (· * evalCircle (derivCircle pt.w) p) hd.symm
    rw [zero_mul] at hd'
    have hprod : evalCircle lam' p * evalCircle blam' p * (evalCircle Q1 p - evalCircle Q0 p) = 0 :=
      calc evalCircle lam' p * evalCircle blam' p * (evalCircle Q1 p - evalCircle Q0 p)
          = (evalCircle (wCoordSigma pt) p * evalCircle (derivCircle pt.w) p) *
              (evalCircle blam' p * evalCircle Q1 p) +
            ((evalCircle (wCoordSigma pt) p - 1) * evalCircle (derivCircle pt.w) p) *
              (evalCircle lam' p * evalCircle Q0 p) := by
            rw [hsig, h1]; ring
        _ = ((evalCircle (wCoordSigma pt) p - 1) * (evalCircle lam' p * evalCircle Q0 p) +
              evalCircle (wCoordSigma pt) p * (evalCircle blam' p * evalCircle Q1 p)) *
              evalCircle (derivCircle pt.w) p := by ring
        _ = 0 := hd'
    exact ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero h5.1 h5.2) |> sub_eq_zero.mp).symm
  have hQ1_form : Q1 = laurentCoeff 0 Q1 • 1 + laurentCoeff (-1) Q1 • coordZPow (-1) :=
    laurentCoeff_ext fun k ↦ by
      simp only [map_add, map_smul, laurentCoeff_one, laurentCoeff_coordZPow, smul_eq_mul]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hkm1 : k = -1
        · subst hkm1; simp
        · simp only [hk0, ↓reduceIte, mul_zero, hkm1, add_zero]
          rcases lt_or_gt_of_ne hk0 with hlt | hgt
          · exact mem_poleD0Submodule_iff.mp hQ1_mem k (by omega)
          · rw [← hQ_eq]; exact mem_holomorphicDInftySubmodule_iff.mp hQ0_mem k hgt
  have hWp_mem : blam' * Q1 ∈ poleD0Submodule := by
    rw [← hWp]; exact ((pairToWTangentEquiv pt.u).symm W).2.2
  have hcoeff_kill : ∀ k : ℤ, k < -1 → Complex.exp pt.u * laurentCoeff (k + 2) Q1 = 0 := by
    intro k hk
    have hk_mem := mem_poleD0Submodule_iff.mp hWp_mem k hk
    rw [show blam' = derivCircle (wCoordBarLambda pt.toWCoordPoint) from rfl,
      derivCircle_wCoordBarLambda_eq, sub_mul, map_sub] at hk_mem
    have hD := derivCircle_projGe_one_sub_one_mem_D0 pt.w
    have hDQ : laurentCoeff k ((derivCircle (projGe 1 pt.w) - 1) * Q1) = 0 := by
      rw [hQ1_form, mul_add, map_add, mul_smul_comm, map_smul, mul_one,
        mem_holomorphicD0Submodule_iff.mp hD k (by omega), smul_zero, zero_add, mul_smul_comm,
        map_smul, mul_comm _ (coordZPow (-1)), laurentCoeff_coordZPow_mul,
        mem_holomorphicD0Submodule_iff.mp hD (k - -1) (by omega), smul_zero]
    rw [hDQ, zero_sub, smul_mul_assoc, map_smul, laurentCoeff_coordZPow_mul,
      show k - -2 = k + 2 by omega, smul_eq_mul, neg_eq_zero] at hk_mem
    exact hk_mem
  have hb0 : laurentCoeff (-1) Q1 = 0 :=
    (mul_eq_zero.mp (by simpa using hcoeff_kill (-3) (by omega))).resolve_left
      (Complex.exp_ne_zero pt.u)
  have ha0 : laurentCoeff 0 Q1 = 0 :=
    (mul_eq_zero.mp (by simpa using hcoeff_kill (-2) (by omega))).resolve_left
      (Complex.exp_ne_zero pt.u)
  have hQ1_0 : Q1 = 0 := by rw [hQ1_form, ha0, hb0]; simp
  have hW0 : (pairToWTangentEquiv pt.u).symm W = 0 :=
    Prod.ext (Subtype.ext (by rw [hWm, hQ_eq, hQ1_0, mul_zero]; rfl))
      (Subtype.ext (by rw [hWp, hQ1_0, mul_zero]; rfl))
  exact sub_eq_zero.mp ((pairToWTangentEquiv pt.u).symm.injective (hW0.trans (map_zero _).symm))

/-- Metric-unit relation `η(X, Y) = du(X · Y)` (`Stokes2DToda` §2.5). -/
theorem todaMetric_eq_dCoordU_todaMul (pt : WCoordM0) (X Y : TodaWTangent) :
    todaMetric pt X Y = dCoordU (todaMul pt X Y) := by
  rw [todaMetric_apply, dCoordU_apply, todaMul_apply]; dsimp only
  have hdiv : divCircle (X.1 * Y.1) (coordZ ^ 2 * derivCircle pt.w) =
      coordZInv * (X.1 * divCircle Y.1 (coordZ * derivCircle pt.w)) :=
    evalCircle_ext fun z hz ↦ by
      simp only [evalCircle_divCircle _ (coordZ_sq_mul_derivW_nonvanishing pt) hz,
        evalCircle_divCircle _ (coordZ_mul_derivW_nonvanishing pt) hz, evalCircle_mul,
        evalCircle_coordZInv hz, evalCircle_pow _ _ hz, evalCircle_coordZ hz]
      field_simp [ne_zero_of_mem_unitCircle hz,
        isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) z hz]
  rw [hdiv, circleInt_eq_laurentCoeff_neg_one, laurentCoeff_coordZInv_mul,
    show (-1 : ℤ) + 1 = 0 by omega]; ring

/-- Frobenius invariance `η(X · Y, Z) = η(X, Y · Z)`. -/
theorem todaMetric_todaMul (pt : WCoordM0) (X Y Z : TodaWTangent) :
    todaMetric pt (todaMul pt X Y) Z = todaMetric pt X (todaMul pt Y Z) := by
  rw [todaMetric_eq_dCoordU_todaMul, todaMul_assoc, ← todaMetric_eq_dCoordU_todaMul]

/-! ### §2.5–§2.6 Operators `𝒰`, `𝒱`, and the Levi-Civita connection `∇` -/

/-- Symmetry of the multiplication operator `𝒰` with respect to `η`. -/
theorem opU_symm (pt : WCoordM0) (X Y : TodaWTangent) :
    todaMetric pt (opU pt X) Y = todaMetric pt X (opU pt Y) := by
  rw [opU_def, todaMul_comm pt (eulerField pt) X, todaMetric_todaMul]

/-- Antisymmetry of the grading operator `𝒱` with respect to `η`. -/
theorem opV_antisymm (pt : WCoordM0) (X Y : TodaWTangent) :
    todaMetric pt (opV pt X) Y + todaMetric pt X (opV pt Y) = 0 := by
  let zw' := coordZ * derivCircle pt.w
  let A := divCircle X.1 zw'; let B := divCircle Y.1 zw'
  have hzw0 := coordZ_mul_derivW_nonvanishing pt; have hzw2 := coordZ_sq_mul_derivW_nonvanishing pt
  have hXw : X.1 * divCircle pt.w zw' = A * pt.w := evalCircle_ext fun z hz ↦ by
    dsimp only [zw', A]
    simp only [evalCircle_mul, evalCircle_divCircle _ hzw0 hz]; ring
  have hYw : Y.1 * divCircle pt.w zw' = B * pt.w := evalCircle_ext fun z hz ↦ by
    dsimp only [zw', B]
    simp only [evalCircle_mul, evalCircle_divCircle _ hzw0 hz]; ring
  have hint : divCircle ((-(2⁻¹ : ℂ) • X.1 + coordZ * derivCircle (X.1 * divCircle pt.w zw')) *
        Y.1) (coordZ ^ 2 * derivCircle pt.w) +
      divCircle (X.1 * (-(2⁻¹ : ℂ) • Y.1 + coordZ * derivCircle (Y.1 * divCircle pt.w zw')))
        (coordZ ^ 2 * derivCircle pt.w) = derivCircle (A * B * pt.w) := by
    rw [hXw, hYw, derivCircle_mul A pt.w, derivCircle_mul B pt.w, derivCircle_mul (A * B) pt.w,
      derivCircle_mul A B]
    refine evalCircle_ext fun z hz ↦ ?_
    have hX := congrArg (fun f ↦ evalCircle f z) (mul_divCircle_cancel X.1 hzw0).symm
    have hY := congrArg (fun f ↦ evalCircle f z) (mul_divCircle_cancel Y.1 hzw0).symm
    simp only [evalCircle_mul, evalCircle_coordZ hz] at hX hY
    simp only [evalCircle_add, evalCircle_divCircle _ hzw2 hz, evalCircle_mul, evalCircle_smul,
      evalCircle_pow _ _ hz, evalCircle_coordZ hz, hX, hY]
    field_simp [ne_zero_of_mem_unitCircle hz,
      isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) z hz]; ring
  simp only [todaMetric_apply, opV_apply]
  have hci : circleInt (divCircle ((-(2⁻¹ : ℂ) • X.1 + coordZ *
        derivCircle (X.1 * divCircle pt.w zw')) * Y.1) (coordZ ^ 2 * derivCircle pt.w)) +
      circleInt (divCircle (X.1 * (-(2⁻¹ : ℂ) • Y.1 + coordZ *
        derivCircle (Y.1 * divCircle pt.w zw'))) (coordZ ^ 2 * derivCircle pt.w)) = 0 := by
    rw [← map_add, hint, circleInt_derivCircle]
  linear_combination hci

/-- Action of `𝒱` on the unit vector field `e`: `𝒱(e) = -1/2 e`. -/
theorem opV_todaUnit (pt : WCoordM0) : opV pt todaUnit = -(2⁻¹ : ℂ) • todaUnit := by
  rw [opV_apply, todaUnit_def]; refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))

/-- Charge-`1` condition `η((1/2 - 𝒱)X, Y) + η(X, (1/2 - 𝒱)Y) = η(X, Y)`. -/
theorem todaMetric_charge_one (pt : WCoordM0) (X Y : TodaWTangent) :
    todaMetric pt ((2⁻¹ : ℂ) • X - opV pt X) Y +
      todaMetric pt X ((2⁻¹ : ℂ) • Y - opV pt Y) = todaMetric pt X Y := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  linear_combination -(opV_antisymm pt X Y)

/-- Directional derivative `D_X η(Y, Z)` in constant `w`-coordinate vector fields. -/
def wDirDerivMetric (pt : WCoordM0) (X Y Z : TodaWTangent) : ℂ :=
  -circleInt (divCircle (derivCircle X.1 * Y.1 * Z.1) (coordZ ^ 2 * derivCircle pt.w ^ 2))

theorem wDirDerivMetric_def (pt : WCoordM0) (X Y Z : TodaWTangent) :
    wDirDerivMetric pt X Y Z =
      -circleInt (divCircle (derivCircle X.1 * Y.1 * Z.1) (coordZ ^ 2 * derivCircle pt.w ^ 2)) :=
  (rfl)

/-- The `w`-coordinate Levi-Civita connection `∇_X Y` of the metric `η`. -/
def todaLeviCivita (pt : WCoordM0) : TodaWTangent →ₗ[ℂ] TodaWTangent →ₗ[ℂ] TodaWTangent where
  toFun X :=
    { toFun := fun Y ↦
        (-coordZ * derivCircle (divCircle (X.1 * Y.1) (coordZ * derivCircle pt.w)), 0, 0)
      map_add' := fun _ _ ↦ Prod.ext (by
        simp only [Prod.fst_add, mul_add, add_divCircle, map_add, neg_mul])
        (Prod.ext (by simp) (by simp))
      map_smul' := fun _ _ ↦ Prod.ext (by
        simp only [RingHom.id_apply, Prod.smul_fst, mul_smul_comm, smul_divCircle,
          derivCircle.map_smul, neg_mul])
        (Prod.ext (by simp) (by simp)) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, add_mul,
      add_divCircle, map_add, neg_mul]; ring)
    (Prod.ext (by simp) (by simp))
  map_smul' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      Prod.smul_fst, smul_mul_assoc, smul_divCircle, derivCircle.map_smul, mul_smul_comm,
      neg_mul])
    (Prod.ext (by simp) (by simp))

@[simp] theorem todaLeviCivita_apply (pt : WCoordM0) (X Y : TodaWTangent) :
    todaLeviCivita pt X Y =
      (-coordZ * derivCircle (divCircle (X.1 * Y.1) (coordZ * derivCircle pt.w)), 0, 0) := (rfl)

/-- Explicit Christoffel formula for `todaLeviCivita pt X Y` in `w`-coordinates. -/
theorem todaLeviCivita_eq_explicit (pt : WCoordM0) (X Y : TodaWTangent) :
    todaLeviCivita pt X Y =
      (-divCircle (derivCircle X.1 * Y.1 + X.1 * derivCircle Y.1 -
        divCircle (X.1 * Y.1) coordZ -
        divCircle (X.1 * Y.1 * derivCircle (derivCircle pt.w)) (derivCircle pt.w))
          (derivCircle pt.w), 0, 0) := by
  rw [todaLeviCivita_apply]; refine Prod.ext ?_ rfl
  have hw0 := derivW_nonvanishing pt
  have hzw2 := nonvanishing_pow (coordZ_mul_derivW_nonvanishing pt) 2
  rw [derivCircle_divCircle _ (coordZ_mul_derivW_nonvanishing pt), derivCircle_mul, derivCircle_mul,
    derivCircle_coordZ, mul_one]
  refine evalCircle_ext fun z hz ↦ ?_
  simp only [evalCircle_neg, evalCircle_mul, evalCircle_sub, evalCircle_add,
    evalCircle_divCircle _ hzw2 hz, evalCircle_divCircle _ hw0 hz,
    evalCircle_divCircle _ nonvanishing_coordZ hz, evalCircle_pow _ _ hz, evalCircle_coordZ hz]
  field_simp [ne_zero_of_mem_unitCircle hz, isNonvanishingOnCircle_iff.mp hw0 z hz]; ring

/-- Symmetry (torsion-freeness) of `todaLeviCivita` for constant `w`-coordinate vector fields. -/
theorem todaLeviCivita_symm (pt : WCoordM0) (X Y : TodaWTangent) :
    todaLeviCivita pt X Y = todaLeviCivita pt Y X := by
  rw [todaLeviCivita_apply, todaLeviCivita_apply, mul_comm X.1 Y.1]

/-- Koszul metric-compatibility identity for `todaLeviCivita`. -/
theorem todaLeviCivita_koszul (pt : WCoordM0) (X Y Z : TodaWTangent) :
    2 * todaMetric pt (todaLeviCivita pt X Y) Z =
      wDirDerivMetric pt X Y Z + wDirDerivMetric pt Y X Z - wDirDerivMetric pt Z X Y := by
  have hw0 := derivW_nonvanishing pt
  have hzw0 := coordZ_mul_derivW_nonvanishing pt
  have hzw2 := coordZ_sq_mul_derivW_nonvanishing pt
  have hz2w2 := nonvanishing_mul (nonvanishing_pow nonvanishing_coordZ 2) (nonvanishing_pow hw0 2)
  have hzw4 := nonvanishing_pow hz2w2 2
  have hzw'2 := nonvanishing_pow hzw0 2
  have hint : (2 : ℂ) • divCircle
      ((-coordZ * derivCircle (divCircle (X.1 * Y.1) (coordZ * derivCircle pt.w))) * Z.1)
      (coordZ ^ 2 * derivCircle pt.w) +
      divCircle (derivCircle X.1 * Y.1 * Z.1) (coordZ ^ 2 * derivCircle pt.w ^ 2) +
      divCircle (derivCircle Y.1 * X.1 * Z.1) (coordZ ^ 2 * derivCircle pt.w ^ 2) -
      divCircle (derivCircle Z.1 * X.1 * Y.1) (coordZ ^ 2 * derivCircle pt.w ^ 2) =
      -derivCircle (divCircle (X.1 * Y.1 * Z.1) (coordZ ^ 2 * derivCircle pt.w ^ 2)) := by
    rw [derivCircle_divCircle _ hzw0, derivCircle_divCircle _ hz2w2, derivCircle_mul,
      derivCircle_mul, derivCircle_mul, derivCircle_mul, derivCircle_coordZ, mul_one,
      derivCircle_mul (coordZ ^ 2)]
    rw [show derivCircle (coordZ ^ 2) = (2 : ℂ) • coordZ by
        rw [sq, derivCircle_mul, derivCircle_coordZ, mul_one, ← two_smul ℂ coordZ],
      show derivCircle (derivCircle pt.w ^ 2) =
        (2 : ℂ) • (derivCircle pt.w * derivCircle (derivCircle pt.w)) by
        rw [sq, derivCircle_mul, ← two_smul ℂ _] ]
    refine evalCircle_ext fun z hz ↦ ?_
    simp only [evalCircle_add, evalCircle_sub, evalCircle_neg, evalCircle_smul, evalCircle_mul,
      evalCircle_divCircle _ hzw2 hz, evalCircle_divCircle _ hz2w2 hz,
      evalCircle_divCircle _ hzw4 hz, evalCircle_divCircle _ hzw'2 hz,
      evalCircle_pow _ _ hz, evalCircle_coordZ hz]
    field_simp [ne_zero_of_mem_unitCircle hz, isNonvanishingOnCircle_iff.mp hw0 z hz]; ring
  have hci := congrArg circleInt hint
  rw [map_sub, map_add, map_add, map_smul, map_neg, circleInt_derivCircle, neg_zero] at hci
  simp only [todaMetric_apply, todaLeviCivita_apply, wDirDerivMetric_def, zero_mul, add_zero]
  linear_combination hci

/-- Parallelism of the unit vector field: `∇_X e = 0`. -/
theorem todaLeviCivita_todaUnit (pt : WCoordM0) (X : TodaWTangent) :
    todaLeviCivita pt X todaUnit = 0 := by
  rw [todaLeviCivita_apply, todaUnit_def]; simp

/-- Directional derivative `D_X E` of the Euler vector field in `w`-coordinates. -/
def wDirDerivEuler (_pt : WCoordM0) : TodaWTangent →ₗ[ℂ] TodaWTangent where
  toFun X := (X.1 - coordZ * derivCircle X.1, X.2.1, 0)
  map_add' _ _ := Prod.ext (by simp only [Prod.fst_add, map_add, mul_add]; abel)
    (Prod.ext rfl (by simp))
  map_smul' _ _ := Prod.ext (by
    simp only [RingHom.id_apply, Prod.smul_fst, derivCircle.map_smul, mul_smul_comm, smul_sub])
    (Prod.ext (by simp) (by simp))

@[simp] theorem wDirDerivEuler_apply (pt : WCoordM0) (X : TodaWTangent) :
    wDirDerivEuler pt X = (X.1 - coordZ * derivCircle X.1, X.2.1, 0) := (rfl)

/-- Verification of Eq. (2.15): `𝒱 = 1/2 - ∇E` (`D_X E + ∇_X E = 1/2 X - 𝒱 X`). -/
theorem todaLeviCivita_eulerField (pt : WCoordM0) (X : TodaWTangent) :
    wDirDerivEuler pt X + todaLeviCivita pt X (eulerField pt) = (2⁻¹ : ℂ) • X - opV pt X := by
  have hq : divCircle (X.1 * (pt.w - coordZ * derivCircle pt.w)) (coordZ * derivCircle pt.w) =
      X.1 * divCircle pt.w (coordZ * derivCircle pt.w) - X.1 := evalCircle_ext fun z hz ↦ by
    simp only [evalCircle_sub, evalCircle_mul, evalCircle_coordZ hz,
      evalCircle_divCircle _ (coordZ_mul_derivW_nonvanishing pt) hz]
    field_simp [ne_zero_of_mem_unitCircle hz,
      isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) z hz]
  have heul1 : (eulerField pt).1 = pt.w - coordZ * derivCircle pt.w :=
    congrArg Prod.fst (eulerField_def pt)
  rw [wDirDerivEuler_apply, todaLeviCivita_apply, opV_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst]
    rw [heul1, hq, map_sub, neg_mul, mul_sub]; module
  · simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sub, Prod.fst_sub, Prod.smul_snd,
      Prod.smul_fst, smul_eq_mul]; ring
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring

/-- Directional derivative `D_X (∇_Y Z)` of the Levi-Civita connection in `w`-coordinates. -/
def wDirDerivLeviCivita (pt : WCoordM0) (X Y Z : TodaWTangent) : TodaWTangent :=
  (coordZ * derivCircle (divCircle (derivCircle X.1 * Y.1 * Z.1)
    (coordZ * derivCircle pt.w ^ 2)), 0, 0)

theorem wDirDerivLeviCivita_def (pt : WCoordM0) (X Y Z : TodaWTangent) :
    wDirDerivLeviCivita pt X Y Z =
      (coordZ * derivCircle (divCircle (derivCircle X.1 * Y.1 * Z.1)
        (coordZ * derivCircle pt.w ^ 2)), 0, 0) := (rfl)

/-- Zero-curvature (flatness) identity `R(X, Y) Z = 0` for constant `w`-coordinate fields. -/
theorem todaLeviCivita_curvature_zero (pt : WCoordM0) (X Y Z : TodaWTangent) :
    wDirDerivLeviCivita pt X Y Z + todaLeviCivita pt X (todaLeviCivita pt Y Z) =
      wDirDerivLeviCivita pt Y X Z + todaLeviCivita pt Y (todaLeviCivita pt X Z) := by
  have hsym : ∀ U V : TodaWTangent,
      divCircle (derivCircle U.1 * V.1 * Z.1) (coordZ * derivCircle pt.w ^ 2) -
        divCircle (U.1 * (-coordZ * derivCircle (divCircle (V.1 * Z.1)
          (coordZ * derivCircle pt.w)))) (coordZ * derivCircle pt.w) =
      divCircle (derivCircle (U.1 * V.1 * Z.1)) (coordZ * derivCircle pt.w ^ 2) -
        divCircle (U.1 * V.1 * Z.1) (coordZ ^ 2 * derivCircle pt.w ^ 2) -
        divCircle (U.1 * V.1 * Z.1 * derivCircle (derivCircle pt.w))
          (coordZ * derivCircle pt.w ^ 3) := fun U V ↦ by
    have hw0 := derivW_nonvanishing pt; have hzw0 := coordZ_mul_derivW_nonvanishing pt
    have hzw2 := nonvanishing_pow hzw0 2
    have hzw2' := nonvanishing_mul nonvanishing_coordZ (nonvanishing_pow hw0 2)
    have hz2w2 := nonvanishing_mul (nonvanishing_pow nonvanishing_coordZ 2) (nonvanishing_pow hw0 2)
    have hzw3 := nonvanishing_mul nonvanishing_coordZ (nonvanishing_pow hw0 3)
    rw [derivCircle_divCircle _ hzw0, derivCircle_mul, derivCircle_mul, derivCircle_mul,
      derivCircle_mul, derivCircle_coordZ, mul_one]
    refine evalCircle_ext fun z hz ↦ ?_
    simp only [evalCircle_add, evalCircle_sub, evalCircle_neg, evalCircle_mul,
      evalCircle_divCircle _ hzw0 hz, evalCircle_divCircle _ hzw2 hz,
      evalCircle_divCircle _ hzw2' hz, evalCircle_divCircle _ hz2w2 hz,
      evalCircle_divCircle _ hzw3 hz, evalCircle_pow _ _ hz, evalCircle_coordZ hz]
    field_simp [ne_zero_of_mem_unitCircle hz, isNonvanishingOnCircle_iff.mp hw0 z hz]; ring
  have hcomb : ∀ a b : HolomorphicCircle,
      coordZ * derivCircle a + -coordZ * derivCircle b = coordZ * derivCircle (a - b) :=
    fun a b ↦ by rw [map_sub, mul_sub, neg_mul, sub_eq_add_neg]
  rw [wDirDerivLeviCivita_def, wDirDerivLeviCivita_def, todaLeviCivita_apply, todaLeviCivita_apply,
    todaLeviCivita_apply, todaLeviCivita_apply]
  refine Prod.ext ?_ rfl; simp only [Prod.fst_add]
  rw [hcomb, hcomb, hsym X Y, hsym Y X, mul_comm X.1 Y.1]

/-! ### §4 Generalized and representable Dubrovin equation -/

/-- Dual (transpose) operator `𝒰^*` on `TodaCotangent`. -/
def opU_dual (pt : WCoordM0) : TodaCotangent →ₗ[ℂ] TodaCotangent := LinearMap.dualMap (opU pt)
theorem opU_dual_def (pt : WCoordM0) : opU_dual pt = LinearMap.dualMap (opU pt) := (rfl)
@[simp] theorem opU_dual_apply (pt : WCoordM0) (ξ : TodaCotangent) (X : TodaWTangent) :
    opU_dual pt ξ X = ξ (opU pt X) := (rfl)

/-- Dual (transpose) operator `𝒱^*` on `TodaCotangent`. -/
def opV_dual (pt : WCoordM0) : TodaCotangent →ₗ[ℂ] TodaCotangent := LinearMap.dualMap (opV pt)
theorem opV_dual_def (pt : WCoordM0) : opV_dual pt = LinearMap.dualMap (opV pt) := (rfl)
@[simp] theorem opV_dual_apply (pt : WCoordM0) (ξ : TodaCotangent) (X : TodaWTangent) :
    opV_dual pt ξ X = ξ (opV pt X) := (rfl)

/-- Generalized Dubrovin equation `∂_ζ ⟨α, X⟩ = ⟨(𝒰^* - ζ⁻¹ 𝒱^*) α, X⟩` on `S ⊆ ℂ^*`. -/
def IsGeneralizedDubrovinSol (pt : WCoordM0) (α : ℂ → TodaCotangent) (S : Set ℂ) : Prop :=
  (0 : ℂ) ∉ S ∧ ∀ ζ ∈ S, ∀ X : TodaWTangent,
    HasDerivAt (fun z ↦ α z X) ((opU_dual pt (α ζ) - ζ⁻¹ • opV_dual pt (α ζ)) X) ζ

theorem isGeneralizedDubrovinSol_iff (pt : WCoordM0) (α : ℂ → TodaCotangent) (S : Set ℂ) :
    IsGeneralizedDubrovinSol pt α S ↔ (0 : ℂ) ∉ S ∧ ∀ ζ ∈ S, ∀ X : TodaWTangent,
      HasDerivAt (fun z ↦ α z X) ((opU_dual pt (α ζ) - ζ⁻¹ • opV_dual pt (α ζ)) X) ζ :=
  Iff.rfl

/-- Weak/representable Dubrovin equation `∂_ζ η(Z(ζ), X) = η((𝒰 + ζ⁻¹ 𝒱) Z(ζ), X)` on
`S ⊆ ℂ^*`. -/
def IsRepDubrovinSol (pt : WCoordM0) (Z : ℂ → TodaWTangent) (S : Set ℂ) : Prop :=
  (0 : ℂ) ∉ S ∧ ∀ ζ ∈ S, ∀ X : TodaWTangent,
    HasDerivAt (fun z ↦ todaMetric pt (Z z) X)
      (todaMetric pt (opU pt (Z ζ) + ζ⁻¹ • opV pt (Z ζ)) X) ζ

theorem isRepDubrovinSol_iff (pt : WCoordM0) (Z : ℂ → TodaWTangent) (S : Set ℂ) :
    IsRepDubrovinSol pt Z S ↔ (0 : ℂ) ∉ S ∧ ∀ ζ ∈ S, ∀ X : TodaWTangent,
      HasDerivAt (fun z ↦ todaMetric pt (Z z) X)
        (todaMetric pt (opU pt (Z ζ) + ζ⁻¹ • opV pt (Z ζ)) X) ζ :=
  Iff.rfl

/-- Equivalence between the generalized Dubrovin equation for `η_* Z(ζ)` and the representable
Dubrovin equation for `Z(ζ)` (`Stokes2DToda` §4). -/
theorem isGeneralizedDubrovinSol_metricToCotangent_iff (pt : WCoordM0) (Z : ℂ → TodaWTangent)
    (S : Set ℂ) :
    IsGeneralizedDubrovinSol pt (fun ζ ↦ metricToCotangent pt (Z ζ)) S ↔
      IsRepDubrovinSol pt Z S := by
  rw [isGeneralizedDubrovinSol_iff, isRepDubrovinSol_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun ζ _ ↦ forall_congr' fun X ↦ ?_
  simp_rw [metricToCotangent_def]
  have hrhs : (opU_dual pt (todaMetric pt (Z ζ)) -
      ζ⁻¹ • opV_dual pt (todaMetric pt (Z ζ))) X =
      todaMetric pt (opU pt (Z ζ) + ζ⁻¹ • opV pt (Z ζ)) X := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, opU_dual_apply, opV_dual_apply,
      smul_eq_mul, map_add, map_smul, LinearMap.add_apply]
    rw [opU_symm]; linear_combination -ζ⁻¹ * opV_antisymm pt (Z ζ) X
  rw [hrhs]

/-- Strong (componentwise) Dubrovin equation `∂_ζ Z = 𝒰 Z + ζ⁻¹ 𝒱 Z` on `S ⊆ ℂ^*` with
locally bounded pointwise derivatives along `unitCircle`. -/
def IsStrongRepDubrovinSol (pt : WCoordM0) (Z : ℂ → TodaWTangent) (S : Set ℂ) : Prop :=
  (0 : ℂ) ∉ S ∧ ∀ ζ ∈ S,
    HasDerivAt (fun z ↦ (Z z).2.1) (opU pt (Z ζ) + ζ⁻¹ • opV pt (Z ζ)).2.1 ζ ∧
    HasDerivAt (fun z ↦ (Z z).2.2) (opU pt (Z ζ) + ζ⁻¹ • opV pt (Z ζ)).2.2 ζ ∧
    (∀ p ∈ unitCircle,
      HasDerivAt (fun z ↦ evalCircle (Z z).1 p)
        (evalCircle (opU pt (Z ζ) + ζ⁻¹ • opV pt (Z ζ)).1 p) ζ) ∧
    ∃ (N : Set ℂ) (C : ℝ), N ∈ 𝓝 ζ ∧
      ∀ w ∈ N, ∀ p ∈ unitCircle,
        ∃ d : ℂ, HasDerivAt (fun z ↦ evalCircle (Z z).1 p) d w ∧ ‖d‖ ≤ C

theorem isStrongRepDubrovinSol_iff (pt : WCoordM0) (Z : ℂ → TodaWTangent) (S : Set ℂ) :
    IsStrongRepDubrovinSol pt Z S ↔ (0 : ℂ) ∉ S ∧ ∀ ζ ∈ S,
      HasDerivAt (fun z ↦ (Z z).2.1) (opU pt (Z ζ) + ζ⁻¹ • opV pt (Z ζ)).2.1 ζ ∧
      HasDerivAt (fun z ↦ (Z z).2.2) (opU pt (Z ζ) + ζ⁻¹ • opV pt (Z ζ)).2.2 ζ ∧
      (∀ p ∈ unitCircle,
        HasDerivAt (fun z ↦ evalCircle (Z z).1 p)
          (evalCircle (opU pt (Z ζ) + ζ⁻¹ • opV pt (Z ζ)).1 p) ζ) ∧
      ∃ (N : Set ℂ) (C : ℝ), N ∈ 𝓝 ζ ∧
        ∀ w ∈ N, ∀ p ∈ unitCircle,
          ∃ d : ℂ, HasDerivAt (fun z ↦ evalCircle (Z z).1 p) d w ∧ ‖d‖ ≤ C :=
  Iff.rfl

private lemma continuous_evalCircle_circleMap (f : HolomorphicCircle) :
    Continuous (fun θ : ℝ ↦ evalCircle f (circleMap 0 1 θ)) := by
  obtain ⟨_, _, φ, hφ, _, _, _, rfl, _⟩ := exists_annulus_hasLaurentSeries f
  refine continuous_iff_continuousAt.mpr fun θ ↦
    ((hφ _ (circleMap_mem_unitCircle θ)).continuousAt.comp
      (continuous_circleMap 0 1).continuousAt).congr (Filter.Eventually.of_forall fun t ↦
      (evalCircle_ofFunCircle φ hφ (circleMap_mem_unitCircle t)).symm)

private lemma circleInt_mul_eq (f g : HolomorphicCircle) :
    circleInt (f * g) = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap 0 1) θ • (evalCircle f (circleMap 0 1 θ) *
          evalCircle g (circleMap 0 1 θ)) := by
  rw [circleInt_eq_laurentCoeff_neg_one, laurentCoeff_def]
  congr 1; simp only [circleIntegral]
  exact intervalIntegral.integral_congr fun θ _ ↦ by simp [evalCircle_mul]

/-- A strong componentwise solution `∂_ζ Z = 𝒰 Z + ζ⁻¹ 𝒱 Z` solves the weak/representable
Dubrovin equation `IsRepDubrovinSol`. -/
theorem isRepDubrovinSol_of_componentwise (pt : WCoordM0) (Z : ℂ → TodaWTangent) (S : Set ℂ)
    (hZ : IsStrongRepDubrovinSol pt Z S) : IsRepDubrovinSol pt Z S := by
  classical
  refine ⟨hZ.1, fun ζ hζ X ↦ ?_⟩
  obtain ⟨hv, hu, hS1, N, C, hN, hbound⟩ := ((isStrongRepDubrovinSol_iff pt Z S).mp hZ).2 ζ hζ
  let W := opU pt (Z ζ) + ζ⁻¹ • opV pt (Z ζ)
  let B := divCircle X.1 (coordZ ^ 2 * derivCircle pt.w)
  let D : ℂ → ℂ → ℂ := fun w p ↦ if w = ζ then evalCircle W.1 p else
    if hw : w ∈ N then if hp : p ∈ unitCircle then (hbound w hw p hp).choose else 0 else 0
  let F : ℂ → ℝ → ℂ := fun z θ ↦
    deriv (circleMap 0 1) θ •
      (evalCircle (Z z).1 (circleMap 0 1 θ) * evalCircle B (circleMap 0 1 θ))
  let F' : ℂ → ℝ → ℂ := fun w θ ↦
    deriv (circleMap 0 1) θ • (D w (circleMap 0 1 θ) * evalCircle B (circleMap 0 1 θ))
  let bound : ℝ → ℝ := fun θ ↦
    max ‖evalCircle W.1 (circleMap 0 1 θ)‖ C * ‖evalCircle B (circleMap 0 1 θ)‖
  have hcF : ∀ z : ℂ, Continuous (F z) := fun z ↦ (Complex.continuous_deriv_circleMap 0 1).smul
    ((continuous_evalCircle_circleMap (Z z).1).mul (continuous_evalCircle_circleMap B))
  have hcF'0 : Continuous (F' ζ) := by
    have heq : F' ζ = fun θ ↦ deriv (circleMap 0 1) θ •
        (evalCircle W.1 (circleMap 0 1 θ) * evalCircle B (circleMap 0 1 θ)) :=
      funext fun θ ↦ by simp [F', D]
    rw [heq]; exact (Complex.continuous_deriv_circleMap 0 1).smul
      ((continuous_evalCircle_circleMap W.1).mul (continuous_evalCircle_circleMap B))
  have hcbound : Continuous bound := ((continuous_evalCircle_circleMap W.1).norm.max
    continuous_const).mul (continuous_evalCircle_circleMap B).norm
  have hint := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi) hN
    (Filter.Eventually.of_forall fun z ↦ (hcF z).aestronglyMeasurable)
    ((hcF ζ).intervalIntegrable 0 (2 * Real.pi)) hcF'0.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ _ w hw ↦ by
      have hd_norm : ‖deriv (circleMap 0 1) θ‖ = 1 := by
        rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one,
          mem_unitCircle_iff.mp (circleMap_mem_unitCircle θ)]
      have hD_norm : ‖D w (circleMap 0 1 θ)‖ ≤ max ‖evalCircle W.1 (circleMap 0 1 θ)‖ C := by
        by_cases hwζ : w = ζ
        · subst hwζ; simp [D]
        · have hp := circleMap_mem_unitCircle θ
          simp only [D, hwζ, ↓reduceIte, hw, hp]
          exact (hbound w hw _ hp).choose_spec.2.trans (le_max_right _ _)
      dsimp only [F', bound]; rw [norm_smul, hd_norm, one_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right hD_norm (norm_nonneg _))
    (hcbound.intervalIntegrable 0 (2 * Real.pi))
    (Filter.Eventually.of_forall fun θ _ w hw ↦ by
      have hp := circleMap_mem_unitCircle θ
      have hd_ev : HasDerivAt (fun x ↦ evalCircle (Z x).1 (circleMap 0 1 θ))
          (D w (circleMap 0 1 θ)) w := by
        by_cases hwζ : w = ζ
        · subst hwζ; simp only [D, ↓reduceIte]; exact hS1 _ hp
        · simp only [D, hwζ, ↓reduceIte, hw, hp]; exact (hbound w hw _ hp).choose_spec.1
      dsimp only [F, F']
      exact (hd_ev.mul_const (evalCircle B (circleMap 0 1 θ))).const_smul
        (deriv (circleMap 0 1) θ))
  have hc_int : HasDerivAt
      (fun z ↦ circleInt (divCircle ((Z z).1 * X.1) (coordZ ^ 2 * derivCircle pt.w)))
      (circleInt (divCircle (W.1 * X.1) (coordZ ^ 2 * derivCircle pt.w))) ζ := by
    have h1 : ∀ f : HolomorphicCircle,
        circleInt (divCircle (f * X.1) (coordZ ^ 2 * derivCircle pt.w)) = circleInt (f * B) :=
      fun f ↦ by simp only [B, divCircle_def, mul_assoc]
    simp_rw [h1, circleInt_mul_eq]
    have hF'0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), F' ζ θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap 0 1) θ •
          (evalCircle W.1 (circleMap 0 1 θ) * evalCircle B (circleMap 0 1 θ)) :=
      intervalIntegral.integral_congr fun θ _ ↦ by simp [F', D]
    rw [← hF'0]
    exact hint.2.const_mul (2 * Real.pi * Complex.I : ℂ)⁻¹
  have hmet : ∀ Y : TodaWTangent, todaMetric pt Y X =
      circleInt (divCircle (Y.1 * X.1) (coordZ ^ 2 * derivCircle pt.w)) +
        Y.2.1 * X.2.2 + Y.2.2 * X.2.1 := fun Y ↦ todaMetric_apply pt Y X
  simp_rw [hmet]; exact (hc_int.add (hv.mul_const X.2.2)).add (hu.mul_const X.2.1)

/-- Canonical `ℂ`-linear stage map from `H^∞(U)` into `HolomorphicCircle` for `unitCircle ⊆ U`. -/
def banachStageToCircle (U : {U : Opens ℂ // unitCircle ⊆ U}) :
    boundedHolomorphicFunctions ℂ U.1 →ₗ[ℂ] HolomorphicCircle where
  toFun f := ofFunCircle (BoundedHolomorphicFunctions.extend f)
    (((BoundedHolomorphicFunctions.differentiableOn_extend f).analyticOnNhd U.1.isOpen).mono U.2)
  map_add' f g := evalCircle_ext fun z hz ↦ by
    simp [evalCircle_ofFunCircle _ _ hz, BoundedHolomorphicFunctions.extend_apply _ ⟨z, U.2 hz⟩]
  map_smul' c f := evalCircle_ext fun z hz ↦ by
    simp [evalCircle_ofFunCircle _ _ hz, BoundedHolomorphicFunctions.extend_apply _ ⟨z, U.2 hz⟩]

theorem banachStageToCircle_apply (U : {U : Opens ℂ // unitCircle ⊆ U})
    (f : boundedHolomorphicFunctions ℂ U.1) :
    banachStageToCircle U f = ofFunCircle (BoundedHolomorphicFunctions.extend f)
      (((BoundedHolomorphicFunctions.differentiableOn_extend f).analyticOnNhd U.1.isOpen).mono
        U.2) :=
  (rfl)

@[simp] theorem evalCircle_banachStageToCircle (U : {U : Opens ℂ // unitCircle ⊆ U})
    (f : boundedHolomorphicFunctions ℂ U.1) {p : ℂ} (hp : p ∈ unitCircle) :
    evalCircle (banachStageToCircle U f) p = BoundedHolomorphicFunctions.extend f p := by
  rw [banachStageToCircle_apply, evalCircle_ofFunCircle _ _ hp]

/-- Sufficient condition via a Banach stage `H^∞(U) × ℂ²` for `IsStrongRepDubrovinSol` and
`IsRepDubrovinSol`. -/
theorem isStrongRepDubrovinSol_of_banachStage (pt : WCoordM0)
    (U : {U : Opens ℂ // unitCircle ⊆ U})
    (g g' : ℂ → boundedHolomorphicFunctions ℂ U.1) (v u : ℂ → ℂ) (S : Set ℂ)
    (hS0 : (0 : ℂ) ∉ S)
    (hg : ∀ ζ ∈ S, ∃ N ∈ 𝓝 ζ, ∃ C : ℝ, ∀ w ∈ N, HasDerivAt g (g' w) w ∧ ‖g' w‖ ≤ C)
    (hode : ∀ ζ ∈ S,
      let Z : ℂ → TodaWTangent := fun z ↦ (banachStageToCircle U (g z), v z, u z)
      (banachStageToCircle U (g' ζ) = (opU pt (Z ζ) + ζ⁻¹ • opV pt (Z ζ)).1) ∧
        HasDerivAt v (opU pt (Z ζ) + ζ⁻¹ • opV pt (Z ζ)).2.1 ζ ∧
        HasDerivAt u (opU pt (Z ζ) + ζ⁻¹ • opV pt (Z ζ)).2.2 ζ) :
    let Z : ℂ → TodaWTangent := fun z ↦ (banachStageToCircle U (g z), v z, u z)
    IsStrongRepDubrovinSol pt Z S ∧ IsRepDubrovinSol pt Z S := by
  dsimp only
  have hstrong : IsStrongRepDubrovinSol pt
      (fun z ↦ (banachStageToCircle U (g z), v z, u z)) S := by
    refine ⟨hS0, fun ζ hζ ↦ ?_⟩
    obtain ⟨N, hN, C, hNC⟩ := hg ζ hζ
    obtain ⟨h1, hv, hu⟩ := hode ζ hζ
    let L : ∀ p ∈ unitCircle, boundedHolomorphicFunctions ℂ U.1 →L[ℂ] ℂ := fun p hp ↦
      LinearMap.mkContinuous
        { toFun := fun f ↦ evalCircle (banachStageToCircle U f) p
          map_add' := fun f₁ f₂ ↦ by rw [map_add, evalCircle_add]
          map_smul' := fun c f ↦ by rw [map_smul, evalCircle_smul, smul_eq_mul, RingHom.id_apply] }
        1 fun f ↦ by
          rw [one_mul]
          change ‖evalCircle (banachStageToCircle U f) p‖ ≤ ‖f‖
          rw [evalCircle_banachStageToCircle U f hp]
          exact BoundedHolomorphicFunctions.norm_extend_apply_le f p
    have hLnorm : ∀ p (hp : p ∈ unitCircle), ‖L p hp‖ ≤ 1 := fun p hp ↦
      LinearMap.mkContinuous_norm_le _ zero_le_one _
    refine ⟨hv, hu, fun p hp ↦ ?_, N, max C 0, hN, fun w hw p hp ↦ ?_⟩
    · have hd := (L p hp).hasFDerivAt.comp_hasDerivAt ζ (hNC ζ (mem_of_mem_nhds hN)).1
      simpa [Function.comp_def, L, h1] using hd
    · have hd := (L p hp).hasFDerivAt.comp_hasDerivAt w (hNC w hw).1
      refine ⟨L p hp (g' w), hd, ((L p hp).le_opNorm (g' w)).trans ?_⟩
      exact (mul_le_mul_of_nonneg_right (hLnorm p hp) (norm_nonneg _)).trans
        (by simpa using (hNC w hw).2.trans (le_max_left C 0))
  exact ⟨hstrong, isRepDubrovinSol_of_componentwise pt _ S hstrong⟩

end Papers.arxiv_2203_13142
