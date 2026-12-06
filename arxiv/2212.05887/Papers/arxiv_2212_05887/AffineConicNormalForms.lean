module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Péter Nagy, "Thin Sidon sets and the
   nonlinearity of vectorial Boolean functions", arXiv:2212.05887v1,
   https://arxiv.org/abs/2212.05887. Copyright © 2022 Gábor Péter Nagy, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2212_05887.AffineConics
public import Papers.arxiv_2212_05887.Completeness
public import Papers.arxiv_2212_05887.SidonCodes

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases

/-!
# Affine Normal Forms, Cyclic Stabilizers, and Frame-Invariant Conic Sidon Theorems

Formalizes the affine normal-form classification of conics in $AG(2, q)$ ($q = 2^m$), the
coordinate-free cyclic stabilizer and level-set orbit decomposition (Lemma `lm:groups`), the
$\mathbb{F}_q$-linear bijection $\Delta : \mathbb{F}_q^2 \xrightarrow{\sim} \mathbb{F}_{q^2}$
(Remark `rem:ellipse` (a)), the affine equivalence between binary Goppa Sidon sets and affine
ellipses (Remark `rem:ellipse` (b)), and the frame-invariant forms of Proposition `pr:conicsidon`,
Proposition `pr:completeness`, and Theorem 2 (`thm:conics`) from `arXiv:2212.05887v1`
(Sections 1, 5, 6, and 7).

## Main declarations

* `Papers.arxiv_2212_05887.exists_affineEquiv_hyperbolaSet`,
  `Papers.arxiv_2212_05887.exists_affineEquiv_parabolaSet`,
  `Papers.arxiv_2212_05887.exists_affineEquiv_ellipseSet`: `AG(2, F)` affine normal-form
  reductions to `hyperbolaSet F`, `parabolaSet F`, and `ellipseSet γ`.
* `Papers.arxiv_2212_05887.ncard_conicZeroSet_of_isHyperbolaPoly`,
  `Papers.arxiv_2212_05887.ncard_conicZeroSet_of_isParabolaPoly`,
  `Papers.arxiv_2212_05887.ncard_conicZeroSet_of_isEllipsePoly`,
  `Papers.arxiv_2212_05887.not_addEquiv_across_conic_types`,
  `Papers.arxiv_2212_05887.not_affineEquiv_across_conic_types`: exact point counts
  $q - 1$, $q$, $q + 1$ and non-equivalence across conic types under affine or additive
  automorphisms.
* `Papers.arxiv_2212_05887.ellipseQuadEquiv`,
  `Papers.arxiv_2212_05887.ellipseQuadEquiv_apply`: the `F`-linear equivalence
  `(F × F) ≃ₗ[F] AdjoinRoot (X ^ 2 + C γ * X + 1)` agreeing with `ellipseSetToQuadExt`.
* `Papers.arxiv_2212_05887.exists_cyclic_stabilizer_of_centralConic`: coordinate-free
  Lemma `lm:groups` (cyclic affine stabilizer $G$ preserving $N$, acting regularly on $C$,
  acting transitively on every non-nucleus level set, and decomposing the nucleus level set into
  $\{N\}$ for ellipses and $\{N\}$ plus two regular punctured asymptotes for hyperbolas).
* `Papers.arxiv_2212_05887.exists_conicLevelSet_zero_ne_singleton_nucleus`: counterexample
  witnessing the constant-term shift in Lemma `lm:groups` (`Q = 0` vs `Q_0 = 1`).
* `Papers.arxiv_2212_05887.goppaConicPoly`,
  `Papers.arxiv_2212_05887.conicZeroSet_goppaConicPoly`,
  `Papers.arxiv_2212_05887.isEllipsePoly_goppaConicPoly`,
  `Papers.arxiv_2212_05887.exists_affineEquiv_ellipseSet_goppa`: binary Goppa Sidon set
  identified as an affine ellipse in `AG(2, F)` (Remark `rem:ellipse` (b)).
* `Papers.arxiv_2212_05887.isSidonSet_conicZeroSet`,
  `Papers.arxiv_2212_05887.isSidonSet_insert_conicNucleus_iff`,
  `Papers.arxiv_2212_05887.conicZeroSet_not_isSidonSet_insert`,
  `Papers.arxiv_2212_05887.isCompleteSidonSet_conicZeroSet`,
  `Papers.arxiv_2212_05887.isCompleteSidonSet_insert_conicNucleus`: coordinate-free `AG(2, q)`
  statements of Proposition `pr:conicsidon`, Proposition `pr:completeness`, and
  Theorem `thm:conics`.

## Source correspondence

* Section 5 conic normal forms, cardinalities, and non-equivalence (`apn_sidon_dist5.tex`,
  lines 339–350): `exists_affineEquiv_hyperbolaSet`, `exists_affineEquiv_parabolaSet`,
  `exists_affineEquiv_ellipseSet`, `ncard_conicZeroSet_of_isHyperbolaPoly`,
  `ncard_conicZeroSet_of_isParabolaPoly`, `ncard_conicZeroSet_of_isEllipsePoly`,
  `not_addEquiv_across_conic_types`, `not_affineEquiv_across_conic_types`.
* Lemma `lm:groups` (`apn_sidon_dist5.tex`, lines 355–372):
  `exists_cyclic_stabilizer_of_centralConic`, `exists_conicLevelSet_zero_ne_singleton_nucleus`.
* Proposition `pr:conicsidon` (`apn_sidon_dist5.tex`, lines 375–392): `isSidonSet_conicZeroSet`,
  `isSidonSet_insert_conicNucleus_iff`.
* Remark `rem:ellipse` (a)–(b) (`apn_sidon_dist5.tex`, lines 399–403): `ellipseQuadEquiv`,
  `ellipseQuadEquiv_apply`, `goppaConicPoly`, `conicZeroSet_goppaConicPoly`,
  `isEllipsePoly_goppaConicPoly`, `exists_affineEquiv_ellipseSet_goppa`.
* Proposition `pr:completeness` (`apn_sidon_dist5.tex`, lines 474–476):
  `conicZeroSet_not_isSidonSet_insert`.
* Theorem `thm:conics` (`apn_sidon_dist5.tex`, lines 148–154, 537–539):
  `isCompleteSidonSet_conicZeroSet`, `isCompleteSidonSet_insert_conicNucleus`.

## Formalization Notes

* In Lemma `lm:groups` (`apn_sidon_dist5.tex`, lines 356–364), the conic is written as
  $C : Q(X, Y) = 0$ while the level sets are written $\mathcal{D}_s = \{(x, y) \mid Q(x, y) = s\}$
  with $\mathcal{D}_0 = \{N\}$ for ellipses and $\mathcal{D}_0$ equal to the asymptote union for
  hyperbolas. Under $C : Q(X, Y) = 0$, $\mathcal{D}_0$ is $C$ itself rather than $\{N\}$ (witnessed
  by `exists_conicLevelSet_zero_ne_singleton_nucleus`); the stated orbit decomposition holds for
  level sets shifted by $Q(N)$, i.e., `conicLevelSet Q (aeval ![N.1, N.2] Q + s)` (`s ≠ 0`) vs.
  `conicLevelSet Q (aeval ![N.1, N.2] Q)` (equivalently when $C$ is written $Q_0(X, Y) = 1$ as on
  line 478 of `pr:completeness`).
-/

public section

namespace Papers.arxiv_2212_05887

open MvPolynomial Function

/-! ### Full `AG(2, F)` affine normal-form equivalences and point counts -/

section AffineNormalForms

private noncomputable def mkPairLinearEquiv {F : Type*} [Field F]
    (m00 m01 m10 m11 : F) (hdet : m00 * m11 - m01 * m10 ≠ 0) :
    (F × F) ≃ₗ[F] (F × F) := by
  let d := m00 * m11 - m01 * m10
  have hd : d ≠ 0 := hdet
  refine
    { toFun := fun p ↦ (m00 * p.1 + m01 * p.2, m10 * p.1 + m11 * p.2)
      map_add' := fun p q ↦ by
        ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := fun r p ↦ by
        ext <;> dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring
      invFun := fun q ↦ ((m11 * q.1 - m01 * q.2) / d, (-m10 * q.1 + m00 * q.2) / d)
      left_inv := fun p ↦ by
        ext <;> dsimp only
        · calc (m11 * (m00 * p.1 + m01 * p.2) - m01 * (m10 * p.1 + m11 * p.2)) / d
              = (d * p.1) / d := by dsimp only [d]; ring_nf
            _ = p.1 := mul_div_cancel_left₀ p.1 hd
        · calc (-m10 * (m00 * p.1 + m01 * p.2) + m00 * (m10 * p.1 + m11 * p.2)) / d
              = (d * p.2) / d := by dsimp only [d]; ring_nf
            _ = p.2 := mul_div_cancel_left₀ p.2 hd
      right_inv := fun q ↦ by
        ext <;> dsimp only
        · field_simp [hd]
          dsimp only [d]; ring
        · field_simp [hd]
          dsimp only [d]; ring }

private noncomputable def affineEquivOfLinearAndCenter {F : Type*} [Field F]
    (L : (F × F) ≃ₗ[F] (F × F)) (N : F × F) :
    (F × F) ≃ᵃ[F] (F × F) where
  toEquiv :=
    { toFun := fun u ↦ L.symm u + N
      invFun := fun p ↦ L (p - N)
      left_inv := fun u ↦ by simp
      right_inv := fun p ↦ by simp }
  linear := L.symm
  map_vadd' p v := by
    change L.symm (v + p) + N = L.symm v + (L.symm p + N)
    rw [map_add, add_assoc]

@[simp]
private lemma affineEquivOfLinearAndCenter_zero {F : Type*} [Field F]
    (L : (F × F) ≃ₗ[F] (F × F)) (N : F × F) :
    affineEquivOfLinearAndCenter L N (0, 0) = N := by
  change L.symm 0 + N = N
  simp

@[simp]
private lemma affineEquivOfLinearAndCenter_symm_apply {F : Type*} [Field F]
    (L : (F × F) ≃ₗ[F] (F × F)) (N p : F × F) :
    (affineEquivOfLinearAndCenter L N).symm p = L (p - N) := rfl

/-- **Affine normal form of a hyperbola in $AG(2, F)$**: over any finite field `F` of
characteristic `2`, every `Q` satisfying `IsHyperbolaPoly Q` admits an invertible `F`-affine
equivalence `φ : (F × F) ≃ᵃ[F] (F × F)` and scalar `u : Fˣ` such that `φ (0, 0) = conicNucleus Q`,
`conicZeroSet Q = φ '' hyperbolaSet F`, and `Q(p) = u * ((φ⁻¹ p).1 * (φ⁻¹ p).2 + 1)` for all
`p : F × F`. -/
theorem exists_affineEquiv_hyperbolaSet {F : Type*} [Field F] [Finite F] [CharP F 2]
    {Q : MvPolynomial (Fin 2) F} (hH : IsHyperbolaPoly Q) :
    ∃ (φ : (F × F) ≃ᵃ[F] (F × F)) (u : Fˣ),
      φ (0, 0) = conicNucleus Q ∧
      conicZeroSet Q = φ '' hyperbolaSet F ∧
      ∀ p : F × F, aeval ![p.1, p.2] Q = (u : F) * ((φ.symm p).1 * (φ.symm p).2 + 1) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hH' := isHyperbolaPoly_iff.mp hH
  have hdeg2 : Q.totalDegree = 2 := (isAffineConicPoly_iff.mp hH'.1).1
  have hdisc : conicDiscriminant Q ≠ 0 :=
    (isAffineConicPoly_iff_conicDiscriminant_ne_zero.mp hH'.1).2
  have hb0 : Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ≠ 0 :=
    coeff_xy_ne_zero_of_hyperbola_or_ellipse (Or.inl hH)
  set a := Q.coeff (Finsupp.single 0 2)
  set b := Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  set c := Q.coeff (Finsupp.single 1 2)
  let N := conicNucleus Q
  let qN : F := conicDiscriminant Q / b ^ 2
  have hqN_ne : qN ≠ 0 := div_ne_zero hdisc (pow_ne_zero 2 hb0)
  have hQ_shift : ∀ p : F × F,
      aeval ![p.1, p.2] Q =
        a * (p.1 - N.1) ^ 2 + b * (p.1 - N.1) * (p.2 - N.2) + c * (p.2 - N.2) ^ 2 + qN :=
    fun p ↦ aeval_shift_conicNucleus hdeg2.le hb0 p
  obtain ⟨_, p₁, p₂, hdet_p, hp1, _⟩ := hH'
  have hp1_ne : p₁ ≠ (0, 0) := fun h ↦ hdet_p (by simp [h])
  rw [homogeneousComponent_two Q] at hp1
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hp1
  have hp1_eval : a * p₁.1 ^ 2 + b * p₁.1 * p₁.2 + c * p₁.2 ^ 2 = 0 := by simpa using hp1
  have hfactors : ∃ m00 m01 m10 m11 : F,
      m00 * m11 - m01 * m10 ≠ 0 ∧
      ∀ x y : F, a * x ^ 2 + b * x * y + c * y ^ 2 =
        qN * ((m00 * x + m01 * y) * (m10 * x + m11 * y)) := by
    by_cases hp12 : p₁.2 = 0
    · have hp11 : p₁.1 ≠ 0 := fun h ↦ hp1_ne (Prod.ext h hp12)
      have ha0 : a = 0 := by
        simpa [hp12, pow_ne_zero 2 hp11] using hp1_eval
      refine ⟨0, qN⁻¹, b, c, ?_, fun x y ↦ ?_⟩
      · rw [zero_mul, zero_sub, neg_ne_zero]; exact mul_ne_zero (inv_ne_zero hqN_ne) hb0
      · rw [ha0, zero_mul, zero_add]
        calc b * x * y + c * y ^ 2 = y * (b * x + c * y) := by ring
          _ = qN * ((0 * x + qN⁻¹ * y) * (b * x + c * y)) := by
              rw [zero_mul, zero_add]; field_simp [hqN_ne]
    · have hc_eq : c = - (a * (p₁.1 / p₁.2) ^ 2 + b * (p₁.1 / p₁.2)) := by
        have hmul : (a * (p₁.1 / p₁.2) ^ 2 + b * (p₁.1 / p₁.2) + c) * p₁.2 ^ 2 =
            a * p₁.1 ^ 2 + b * p₁.1 * p₁.2 + c * p₁.2 ^ 2 := by
          field_simp [hp12]
        rw [hp1_eval] at hmul
        have hsum0 := (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hp12)
        have hid_neg : a * (p₁.1 / p₁.2) ^ 2 + b * (p₁.1 / p₁.2) -
            -(a * (p₁.1 / p₁.2) ^ 2 + b * (p₁.1 / p₁.2)) =
            2 * (a * (p₁.1 / p₁.2) ^ 2 + b * (p₁.1 / p₁.2)) := by ring
        have hneg := sub_eq_zero.mp (hid_neg.trans (by rw [h2, zero_mul]))
        rw [← hneg]
        exact (CharTwo.add_eq_zero.mp hsum0).symm
      let r : F := p₁.1 / p₁.2
      have hc_eq' : c = a * r ^ 2 + b * r := by
        rw [hc_eq]
        linear_combination -(a * r ^ 2 + b * r) * h2
      refine ⟨qN⁻¹, qN⁻¹ * r, a, a * r + b, ?_, fun x y ↦ ?_⟩
      · have hdet1 : qN⁻¹ * (a * r + b) - (qN⁻¹ * r) * a = qN⁻¹ * b := by ring
        rw [hdet1]; exact mul_ne_zero (inv_ne_zero hqN_ne) hb0
      · have hmul : (x + r * y) * (a * x + (a * r + b) * y) =
            a * x ^ 2 + b * x * y + (a * r ^ 2 + b * r) * y ^ 2 + 2 * (a * r * x * y) := by ring
        rw [← hc_eq', h2, zero_mul, add_zero] at hmul
        calc a * x ^ 2 + b * x * y + c * y ^ 2
            = (x + r * y) * (a * x + (a * r + b) * y) := hmul.symm
          _ = qN * (qN⁻¹ * ((x + r * y) * (a * x + (a * r + b) * y))) := by
                rw [mul_inv_cancel_left₀ hqN_ne]
          _ = qN * ((qN⁻¹ * x + qN⁻¹ * r * y) * (a * x + (a * r + b) * y)) := by ring
  obtain ⟨m00, m01, m10, m11, hdet_m, hfac⟩ := hfactors
  let L := mkPairLinearEquiv m00 m01 m10 m11 hdet_m
  let φ := affineEquivOfLinearAndCenter L N
  have hQ_eq : ∀ p : F × F, aeval ![p.1, p.2] Q = qN * ((φ.symm p).1 * (φ.symm p).2 + 1) := by
    intro p
    rw [hQ_shift p, hfac (p.1 - N.1) (p.2 - N.2)]
    change qN * ((m00 * (p.1 - N.1) + m01 * (p.2 - N.2)) *
      (m10 * (p.1 - N.1) + m11 * (p.2 - N.2))) + qN =
      qN * ((m00 * (p.1 - N.1) + m01 * (p.2 - N.2)) *
        (m10 * (p.1 - N.1) + m11 * (p.2 - N.2)) + 1)
    ring
  refine ⟨φ, Units.mk0 qN hqN_ne, affineEquivOfLinearAndCenter_zero L N, ?_, hQ_eq⟩
  ext p
  rw [mem_conicZeroSet_iff, hQ_eq p, mul_eq_zero, or_iff_right hqN_ne]
  constructor
  · intro hp
    refine ⟨φ.symm p, ?_, φ.apply_symm_apply p⟩
    rw [mem_hyperbolaSet_iff]
    exact CharTwo.add_eq_zero.mp hp
  · rintro ⟨q, hq, rfl⟩
    rw [φ.symm_apply_apply]
    rw [mem_hyperbolaSet_iff] at hq
    rw [hq, CharTwo.add_self_eq_zero]

/-- **Affine normal form of a parabola in $AG(2, F)$**: over any finite field `F` of
characteristic `2`, every `Q` satisfying `IsParabolaPoly Q` admits an invertible `F`-affine
equivalence `φ : (F × F) ≃ᵃ[F] (F × F)` and scalar `u : Fˣ` such that
`conicZeroSet Q = φ '' parabolaSet F` and `Q(p) = u * ((φ⁻¹ p).2 + (φ⁻¹ p).1 ^ 2)` for all
`p : F × F`. -/
theorem exists_affineEquiv_parabolaSet {F : Type*} [Field F] [Finite F] [CharP F 2]
    {Q : MvPolynomial (Fin 2) F} (hP : IsParabolaPoly Q) :
    ∃ (φ : (F × F) ≃ᵃ[F] (F × F)) (u : Fˣ),
      conicZeroSet Q = φ '' parabolaSet F ∧
      ∀ p : F × F, aeval ![p.1, p.2] Q = (u : F) * ((φ.symm p).2 + (φ.symm p).1 ^ 2) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hP' := isParabolaPoly_iff.mp hP
  have hdeg2 : Q.totalDegree = 2 := (isAffineConicPoly_iff.mp hP'.1).1
  have hdisc : conicDiscriminant Q ≠ 0 :=
    (isAffineConicPoly_iff_conicDiscriminant_ne_zero.mp hP'.1).2
  set a := Q.coeff (Finsupp.single 0 2)
  set b := Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  set c := Q.coeff (Finsupp.single 1 2)
  set d := Q.coeff (Finsupp.single 0 1)
  set e := Q.coeff (Finsupp.single 1 1)
  set f := Q.coeff 0
  have hb0 : b = 0 := by
    by_contra hb_ne
    obtain ⟨_, p₀, hp0_ne, hp0_iff⟩ := hP'
    rw [homogeneousComponent_two Q] at hp0_iff
    have heval_uv : ∀ u v : F, aeval ![u, v] (C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2) =
        a * u ^ 2 + b * u * v + c * v ^ 2 := fun u v ↦ by
      simp [map_add, map_mul, map_pow]
    have ha_ne : a ≠ 0 := by
      intro ha0
      have h10 : aeval ![(1 : F), 0] (C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2) = 0 := by
        rw [heval_uv, ha0]; ring
      have h1 := (hp0_iff 1 0).mp h10
      rw [one_mul, zero_mul] at h1
      have hp1_ne : p₀.1 ≠ 0 := fun h ↦ hp0_ne (Prod.ext h h1)
      have h0c : aeval ![c, b] (C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2) = 0 := by
        rw [heval_uv, ha0]
        calc 0 * c ^ 2 + b * c * b + c * b ^ 2 = 2 * (c * b ^ 2) := by ring
          _ = 0 := by rw [h2, zero_mul]
      have h2' := (hp0_iff c b).mp h0c
      rw [h1, mul_zero] at h2'
      exact hb_ne ((mul_eq_zero.mp h2'.symm).resolve_right hp1_ne)
    have hc_ne : c ≠ 0 := by
      intro hc0
      have h01 : aeval ![(0 : F), 1] (C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2) = 0 := by
        rw [heval_uv, hc0]; ring
      have h1 := (hp0_iff 0 1).mp h01
      rw [zero_mul, one_mul] at h1
      have hp2_ne : p₀.2 ≠ 0 := fun h ↦ hp0_ne (Prod.ext h1.symm h)
      have hba : aeval ![b, a] (C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2) = 0 := by
        rw [heval_uv, hc0]
        calc a * b ^ 2 + b * b * a + 0 * a ^ 2 = 2 * (a * b ^ 2) := by ring
          _ = 0 := by rw [h2, zero_mul]
      have h2' := (hp0_iff b a).mp hba
      rw [h1.symm, mul_zero] at h2'
      exact hb_ne ((mul_eq_zero.mp h2').resolve_right hp2_ne)
    have hp0_zero := (hp0_iff p₀.1 p₀.2).mpr (mul_comm _ _)
    rw [heval_uv] at hp0_zero
    have hp01 : p₀.1 ≠ 0 := fun h ↦ by
      rw [h] at hp0_zero
      have hp0_zero' : c * p₀.2 ^ 2 = 0 := by
        calc c * p₀.2 ^ 2 = a * 0 ^ 2 + b * 0 * p₀.2 + c * p₀.2 ^ 2 := by ring
          _ = 0 := hp0_zero
      have h2_0 : p₀.2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hp0_zero').resolve_left hc_ne)
      exact hp0_ne (Prod.ext h h2_0)
    have hp02 : p₀.2 ≠ 0 := fun h ↦ by
      rw [h] at hp0_zero
      have hp0_zero' : a * p₀.1 ^ 2 = 0 := by
        calc a * p₀.1 ^ 2 = a * p₀.1 ^ 2 + b * p₀.1 * 0 + c * 0 ^ 2 := by ring
          _ = 0 := hp0_zero
      have h1_0 : p₀.1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hp0_zero').resolve_left ha_ne)
      exact hp0_ne (Prod.ext h1_0 h)
    let p₁ : F × F := (c * p₀.2, a * p₀.1)
    have hp1_zero : a * p₁.1 ^ 2 + b * p₁.1 * p₁.2 + c * p₁.2 ^ 2 = 0 := by
      dsimp only [p₁]
      calc a * (c * p₀.2) ^ 2 + b * (c * p₀.2) * (a * p₀.1) + c * (a * p₀.1) ^ 2
          = a * c * (a * p₀.1 ^ 2 + b * p₀.1 * p₀.2 + c * p₀.2 ^ 2) := by ring
        _ = 0 := by rw [hp0_zero, mul_zero]
    have hprop := (hp0_iff p₁.1 p₁.2).mp ((heval_uv p₁.1 p₁.2).trans hp1_zero)
    have hp0_sq : c * p₀.2 ^ 2 = a * p₀.1 ^ 2 := by
      simpa [p₁, sq, mul_assoc] using hprop
    have hsum_eq : a * p₀.1 ^ 2 + c * p₀.2 ^ 2 = 0 := by
      rw [hp0_sq]; exact CharTwo.add_self_eq_zero _
    have hb_prod : b * p₀.1 * p₀.2 = 0 := by
      calc b * p₀.1 * p₀.2 = (a * p₀.1 ^ 2 + b * p₀.1 * p₀.2 + c * p₀.2 ^ 2) -
              (a * p₀.1 ^ 2 + c * p₀.2 ^ 2) := by ring
        _ = 0 := by rw [hp0_zero, hsum_eq, sub_zero]
    exact hb_ne ((mul_eq_zero.mp ((mul_eq_zero.mp hb_prod).resolve_right hp02)).resolve_right hp01)
  have hsurj : Surjective (frobenius F 2) :=
    Finite.surjective_of_injective (RingHom.injective (frobenius F 2))
  obtain ⟨α, hα⟩ := hsurj a
  obtain ⟨γ, hγ⟩ := hsurj c
  change α ^ 2 = a at hα
  change γ ^ 2 = c at hγ
  have hdisc0 : α * e + γ * d ≠ 0 := by
    intro h0
    apply hdisc
    rw [conicDiscriminant_def]
    change a * e ^ 2 + b * d * e + c * d ^ 2 + b ^ 2 * f = 0
    rw [hb0]
    calc a * e ^ 2 + 0 * d * e + c * d ^ 2 + 0 ^ 2 * f
        = (α * e + γ * d) ^ 2 - 2 * (α * e * γ * d) := by rw [← hα, ← hγ]; ring
      _ = 0 := by rw [h0, zero_pow (by decide), h2, zero_mul, sub_zero]
  have hQ_eq_sq : ∀ x y : F, aeval ![x, y] Q = (α * x + γ * y) ^ 2 + d * x + e * y + f := by
    intro x y
    rw [aeval_quadratic_of_totalDegree_le_two hdeg2.le]
    change a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f = _
    rw [hb0, ← hα, ← hγ]
    calc α ^ 2 * x ^ 2 + 0 * x * y + γ ^ 2 * y ^ 2 + d * x + e * y + f
        = (α * x + γ * y) ^ 2 - 2 * (α * x * γ * y) + d * x + e * y + f := by ring
      _ = (α * x + γ * y) ^ 2 + d * x + e * y + f := by rw [h2, zero_mul, sub_zero]
  let Δ : F := α * e + γ * d
  let m00 : F := α / Δ
  let m01 : F := γ / Δ
  let m10 : F := d / Δ ^ 2
  let m11 : F := e / Δ ^ 2
  have hdet_m : m00 * m11 - m01 * m10 ≠ 0 := by
    have hcalc' : m00 * m11 - m01 * m10 = 1 / Δ ^ 2 := by
      dsimp only [m00, m01, m10, m11, Δ]; field_simp [hdisc0]
      have hid : α * e - γ * d - (α * e + γ * d) = -2 * (γ * d) := by ring
      linear_combination hid - (γ * d) * h2
    rw [hcalc']
    exact one_div_ne_zero (pow_ne_zero 2 hdisc0)
  let L := mkPairLinearEquiv m00 m01 m10 m11 hdet_m
  let c₀ : F × F := (0, f / Δ ^ 2)
  let φ : (F × F) ≃ᵃ[F] (F × F) :=
    { toEquiv :=
        { toFun := fun uv ↦ L.symm (uv - c₀)
          invFun := fun p ↦ L p + c₀
          left_inv := fun uv ↦ by simp
          right_inv := fun p ↦ by simp }
      linear := L.symm
      map_vadd' := fun p v ↦ by
        change L.symm ((v + p) - c₀) = L.symm v + L.symm (p - c₀)
        rw [← map_add]; congr 1; abel }
  have hu : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hdisc0
  have hQ_eq : ∀ p : F × F, aeval ![p.1, p.2] Q = Δ ^ 2 * ((φ.symm p).2 + (φ.symm p).1 ^ 2) := by
    intro p
    rw [hQ_eq_sq p.1 p.2]
    have hsnd : (φ.symm p).2 = m10 * p.1 + m11 * p.2 + f / Δ ^ 2 := rfl
    have hfst : (φ.symm p).1 = m00 * p.1 + m01 * p.2 := by
      change (L p + c₀).1 = m00 * p.1 + m01 * p.2
      change (m00 * p.1 + m01 * p.2) + 0 = m00 * p.1 + m01 * p.2
      exact add_zero _
    rw [hsnd, hfst]
    dsimp only [m00, m01, m10, m11, Δ]
    field_simp [hdisc0]
    ring
  refine ⟨φ, Units.mk0 (Δ ^ 2) hu, ?_, hQ_eq⟩
  ext p
  rw [mem_conicZeroSet_iff, hQ_eq p, mul_eq_zero, or_iff_right hu]
  constructor
  · intro hp
    refine ⟨φ.symm p, ?_, φ.apply_symm_apply p⟩
    rw [mem_parabolaSet_iff]
    exact CharTwo.add_eq_zero.mp hp
  · rintro ⟨q, hq, rfl⟩
    rw [φ.symm_apply_apply]
    rw [mem_parabolaSet_iff] at hq
    rw [← hq, CharTwo.add_self_eq_zero]

/-- **Affine normal form of an ellipse in $AG(2, F)$**: over any finite field `F` of
characteristic `2`, every `Q` satisfying `IsEllipsePoly Q` admits `γ : F` with
`X ^ 2 + C γ * X + 1 : F[X]` irreducible, an invertible `F`-affine equivalence
`φ : (F × F) ≃ᵃ[F] (F × F)`, and `u : Fˣ` such that `φ (0, 0) = conicNucleus Q`,
`conicZeroSet Q = φ '' ellipseSet γ`, and
`Q(p) = u * ((φ⁻¹ p).1 ^ 2 + γ * (φ⁻¹ p).1 * (φ⁻¹ p).2 + (φ⁻¹ p).2 ^ 2 + 1)` for all `p : F × F`. -/
theorem exists_affineEquiv_ellipseSet {F : Type*} [Field F] [Finite F] [CharP F 2]
    {Q : MvPolynomial (Fin 2) F} (hE : IsEllipsePoly Q) :
    ∃ (γ : F) (_ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 :
        Polynomial F))
      (φ : (F × F) ≃ᵃ[F] (F × F)) (u : Fˣ),
      φ (0, 0) = conicNucleus Q ∧
      conicZeroSet Q = φ '' ellipseSet γ ∧
      ∀ p : F × F, aeval ![p.1, p.2] Q =
        (u : F) * ((φ.symm p).1 ^ 2 + γ * (φ.symm p).1 * (φ.symm p).2 + (φ.symm p).2 ^ 2 + 1) := by
  have hE' := isEllipsePoly_iff.mp hE
  have hdeg2 : Q.totalDegree = 2 := (isAffineConicPoly_iff.mp hE'.1).1
  have hdisc : conicDiscriminant Q ≠ 0 :=
    (isAffineConicPoly_iff_conicDiscriminant_ne_zero.mp hE'.1).2
  have hb0 : Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ≠ 0 :=
    coeff_xy_ne_zero_of_hyperbola_or_ellipse (Or.inr hE)
  set a := Q.coeff (Finsupp.single 0 2)
  set b := Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  set c := Q.coeff (Finsupp.single 1 2)
  let N := conicNucleus Q
  let qN : F := conicDiscriminant Q / b ^ 2
  have hqN_ne : qN ≠ 0 := div_ne_zero hdisc (pow_ne_zero 2 hb0)
  have hQ_shift : ∀ p : F × F,
      aeval ![p.1, p.2] Q =
        a * (p.1 - N.1) ^ 2 + b * (p.1 - N.1) * (p.2 - N.2) + c * (p.2 - N.2) ^ 2 + qN :=
    fun p ↦ aeval_shift_conicNucleus hdeg2.le hb0 p
  have ha0 : a ≠ 0 := by
    intro h0
    have h0' : aeval ![(1 : F), 0] (homogeneousComponent 2 Q) = 0 := by
      rw [homogeneousComponent_two Q]
      simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      change a * 1 ^ 2 + b * 1 * 0 + c * 0 ^ 2 = 0
      rw [h0]; ring
    obtain ⟨h10, _⟩ := hE'.2 1 0 h0'
    exact one_ne_zero h10
  have hc0 : c ≠ 0 := by
    intro h0
    have h0' : aeval ![(0 : F), 1] (homogeneousComponent 2 Q) = 0 := by
      rw [homogeneousComponent_two Q]
      simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      change a * 0 ^ 2 + b * 0 * 1 + c * 1 ^ 2 = 0
      rw [h0]; ring
    obtain ⟨_, h01⟩ := hE'.2 0 1 h0'
    exact one_ne_zero h01
  have hsurj : Surjective (frobenius F 2) :=
    Finite.surjective_of_injective (RingHom.injective (frobenius F 2))
  obtain ⟨α, hα⟩ := hsurj (a / qN)
  obtain ⟨β, hβ⟩ := hsurj (c / qN)
  change α ^ 2 = a / qN at hα
  change β ^ 2 = c / qN at hβ
  have hα0 : α ≠ 0 := fun h ↦ by
    rw [h, zero_pow (by decide), eq_comm, div_eq_zero_iff] at hα
    exact hα.elim ha0 hqN_ne
  have hβ0 : β ≠ 0 := fun h ↦ by
    rw [h, zero_pow (by decide), eq_comm, div_eq_zero_iff] at hβ
    exact hβ.elim hc0 hqN_ne
  let γ : F := b / (qN * α * β)
  have hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F) := by
    let p : Polynomial F := Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1
    have hp_deg : p.natDegree = 2 := by dsimp only [p]; compute_degree!
    have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
    have hno_root : ∀ t : F, t ^ 2 + γ * t + 1 ≠ 0 := fun t ht ↦ by
      have hev : aeval ![t / α, 1 / β] (homogeneousComponent 2 Q) = 0 := by
        rw [homogeneousComponent_two Q]
        simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have ha_eq : a = qN * α ^ 2 := by rw [hα]; field_simp [hqN_ne]
        have hc_eq : c = qN * β ^ 2 := by rw [hβ]; field_simp [hqN_ne]
        have hb_eq : b = qN * α * β * γ := by
          dsimp only [γ]; field_simp [hqN_ne, hα0, hβ0]
        change a * (t / α) ^ 2 + b * (t / α) * (1 / β) + c * (1 / β) ^ 2 = 0
        rw [ha_eq, hb_eq, hc_eq]
        calc (qN * α ^ 2) * (t / α) ^ 2 + (qN * α * β * γ) * (t / α) * (1 / β) +
              (qN * β ^ 2) * (1 / β) ^ 2
            = qN * (t ^ 2 + γ * t + 1) := by field_simp [hα0, hβ0]
          _ = 0 := by rw [ht, mul_zero]
      obtain ⟨_, h1β⟩ := hE'.2 (t / α) (1 / β) hev
      exact one_div_ne_zero hβ0 h1β
    refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun r s hrs ↦ ?_⟩
    · have hu0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      dsimp only [p] at hp_deg
      omega
    · have hr0 : r ≠ 0 := fun h0 ↦ hp_ne (by dsimp only [p]; rw [hrs, h0, zero_mul])
      have hs0 : s ≠ 0 := fun h0 ↦ hp_ne (by dsimp only [p]; rw [hrs, h0, mul_zero])
      have hdeg_sum : r.natDegree + s.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hr0 hs0, ← hrs]; exact hp_deg
      by_cases hr0d : r.natDegree = 0
      · obtain ⟨c₀, rfl⟩ := Polynomial.natDegree_eq_zero.mp hr0d
        have hc₀ : c₀ ≠ 0 := fun h0 ↦ hr0 (by simp [h0])
        exact Or.inl (Polynomial.isUnit_C.mpr hc₀.isUnit)
      · by_cases hs0d : s.natDegree = 0
        · obtain ⟨c₀, rfl⟩ := Polynomial.natDegree_eq_zero.mp hs0d
          have hc₀ : c₀ ≠ 0 := fun h0 ↦ hs0 (by simp [h0])
          exact Or.inr (Polynomial.isUnit_C.mpr hc₀.isUnit)
        · have hr1 : r.degree = 1 := by
            rw [Polynomial.degree_eq_natDegree hr0]
            have : r.natDegree = 1 := by omega
            simp [this]
          obtain ⟨t, ht⟩ := Polynomial.exists_root_of_degree_eq_one hr1
          have hpt : Polynomial.eval t p = 0 := by
            dsimp only [p]; rw [hrs, Polynomial.eval_mul, Polynomial.IsRoot.def.mp ht, zero_mul]
          exact (hno_root t (by simpa [p] using hpt)).elim
  have hdet_m : α * β - 0 * 0 ≠ 0 := by simp [hα0, hβ0]
  let L := mkPairLinearEquiv α 0 0 β hdet_m
  let φ := affineEquivOfLinearAndCenter L N
  have hQ_eq : ∀ p : F × F, aeval ![p.1, p.2] Q =
      qN * ((φ.symm p).1 ^ 2 + γ * (φ.symm p).1 * (φ.symm p).2 + (φ.symm p).2 ^ 2 + 1) := by
    intro p
    rw [hQ_shift p]
    have ha_eq : a = qN * α ^ 2 := by rw [hα]; field_simp [hqN_ne]
    have hc_eq : c = qN * β ^ 2 := by rw [hβ]; field_simp [hqN_ne]
    have hb_eq : b = qN * α * β * γ := by dsimp only [γ]; field_simp [hqN_ne, hα0, hβ0]
    change a * (p.1 - N.1) ^ 2 + b * (p.1 - N.1) * (p.2 - N.2) + c * (p.2 - N.2) ^ 2 + qN =
      qN * ((α * (p.1 - N.1) + 0 * (p.2 - N.2)) ^ 2 +
        γ * (α * (p.1 - N.1) + 0 * (p.2 - N.2)) * (0 * (p.1 - N.1) + β * (p.2 - N.2)) +
        (0 * (p.1 - N.1) + β * (p.2 - N.2)) ^ 2 + 1)
    rw [ha_eq, hb_eq, hc_eq]; ring
  refine ⟨γ, hγ, φ, Units.mk0 qN hqN_ne, affineEquivOfLinearAndCenter_zero L N, ?_, hQ_eq⟩
  ext p
  rw [mem_conicZeroSet_iff, hQ_eq p, mul_eq_zero, or_iff_right hqN_ne]
  constructor
  · intro hp
    refine ⟨φ.symm p, ?_, φ.apply_symm_apply p⟩
    rw [mem_ellipseSet_iff]
    exact CharTwo.add_eq_zero.mp hp
  · rintro ⟨q, hq, rfl⟩
    rw [φ.symm_apply_apply]
    rw [mem_ellipseSet_iff] at hq
    rw [hq, CharTwo.add_self_eq_zero]

/-- Cardinality of an arbitrary affine hyperbola in `AG(2, F)` is `Nat.card F - 1`. -/
theorem ncard_conicZeroSet_of_isHyperbolaPoly {F : Type*} [Field F] [Finite F] [CharP F 2]
    {Q : MvPolynomial (Fin 2) F} (hH : IsHyperbolaPoly Q) :
    (conicZeroSet Q).ncard = Nat.card F - 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨φ, _, _, himg, _⟩ := exists_affineEquiv_hyperbolaSet hH
  rw [himg, Set.ncard_image_of_injective _ φ.injective, ncard_hyperbolaSet,
    Nat.card_eq_fintype_card]

/-- Cardinality of an arbitrary affine parabola in `AG(2, F)` is `Nat.card F`. -/
theorem ncard_conicZeroSet_of_isParabolaPoly {F : Type*} [Field F] [Finite F] [CharP F 2]
    {Q : MvPolynomial (Fin 2) F} (hP : IsParabolaPoly Q) :
    (conicZeroSet Q).ncard = Nat.card F := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨φ, _, himg, _⟩ := exists_affineEquiv_parabolaSet hP
  rw [himg, Set.ncard_image_of_injective _ φ.injective, ncard_parabolaSet,
    Nat.card_eq_fintype_card]

/-- Cardinality of an arbitrary affine ellipse in `AG(2, F)` is `Nat.card F + 1`. -/
theorem ncard_conicZeroSet_of_isEllipsePoly {F : Type*} [Field F] [Finite F] [CharP F 2]
    {Q : MvPolynomial (Fin 2) F} (hE : IsEllipsePoly Q) :
    (conicZeroSet Q).ncard = Nat.card F + 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨γ, hγ, φ, _, _, himg, _⟩ := exists_affineEquiv_ellipseSet hE
  rw [himg, Set.ncard_image_of_injective _ φ.injective, ncard_ellipseSet hγ,
    Nat.card_eq_fintype_card]

private lemma conicZeroSet_ncard_ne_of_diff {F : Type*} [Field F] [Finite F] [CharP F 2]
    {Q₁ Q₂ : MvPolynomial (Fin 2) F}
    (hdiff : (IsHyperbolaPoly Q₁ ∧ (IsParabolaPoly Q₂ ∨ IsEllipsePoly Q₂)) ∨
      (IsParabolaPoly Q₁ ∧ (IsHyperbolaPoly Q₂ ∨ IsEllipsePoly Q₂)) ∨
      (IsEllipsePoly Q₁ ∧ (IsHyperbolaPoly Q₂ ∨ IsParabolaPoly Q₂))) :
    (conicZeroSet Q₁).ncard ≠ (conicZeroSet Q₂).ncard := by
  let _ : Fintype F := Fintype.ofFinite F
  have hq : 2 ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]; exact Nat.succ_le_of_lt Fintype.one_lt_card
  rcases hdiff with ⟨hh1, hp2 | he2⟩ | ⟨hp1, hh2 | he2⟩ | ⟨he1, hh2 | hp2⟩
  · have hq1 := ncard_conicZeroSet_of_isHyperbolaPoly hh1
    have hq2 := ncard_conicZeroSet_of_isParabolaPoly hp2; omega
  · have hq1 := ncard_conicZeroSet_of_isHyperbolaPoly hh1
    have hq2 := ncard_conicZeroSet_of_isEllipsePoly he2; omega
  · have hq1 := ncard_conicZeroSet_of_isParabolaPoly hp1
    have hq2 := ncard_conicZeroSet_of_isHyperbolaPoly hh2; omega
  · have hq1 := ncard_conicZeroSet_of_isParabolaPoly hp1
    have hq2 := ncard_conicZeroSet_of_isEllipsePoly he2; omega
  · have hq1 := ncard_conicZeroSet_of_isEllipsePoly he1
    have hq2 := ncard_conicZeroSet_of_isHyperbolaPoly hh2; omega
  · have hq1 := ncard_conicZeroSet_of_isEllipsePoly he1
    have hq2 := ncard_conicZeroSet_of_isParabolaPoly hp2; omega

/-- Non-equivalence of hyperbolas, parabolas, and ellipses under arbitrary additive group
automorphisms of `F × F` (Section 5, line 349). -/
theorem not_addEquiv_across_conic_types {F : Type*} [Field F] [Finite F] [CharP F 2]
    {Q₁ Q₂ : MvPolynomial (Fin 2) F}
    (hdiff : (IsHyperbolaPoly Q₁ ∧ (IsParabolaPoly Q₂ ∨ IsEllipsePoly Q₂)) ∨
      (IsParabolaPoly Q₁ ∧ (IsHyperbolaPoly Q₂ ∨ IsEllipsePoly Q₂)) ∨
      (IsEllipsePoly Q₁ ∧ (IsHyperbolaPoly Q₂ ∨ IsParabolaPoly Q₂))) :
    ¬ ∃ ψ : (F × F) ≃+ (F × F), ψ '' conicZeroSet Q₁ = conicZeroSet Q₂ := by
  rintro ⟨ψ, hψ⟩
  exact conicZeroSet_ncard_ne_of_diff hdiff
    (by rw [← hψ, Set.ncard_image_of_injective _ ψ.injective])

/-- Non-equivalence of hyperbolas, parabolas, and ellipses under arbitrary `F`-affine
equivalences of `F × F` (Section 5, line 349). -/
theorem not_affineEquiv_across_conic_types {F : Type*} [Field F] [Finite F] [CharP F 2]
    {Q₁ Q₂ : MvPolynomial (Fin 2) F}
    (hdiff : (IsHyperbolaPoly Q₁ ∧ (IsParabolaPoly Q₂ ∨ IsEllipsePoly Q₂)) ∨
      (IsParabolaPoly Q₁ ∧ (IsHyperbolaPoly Q₂ ∨ IsEllipsePoly Q₂)) ∨
      (IsEllipsePoly Q₁ ∧ (IsHyperbolaPoly Q₂ ∨ IsParabolaPoly Q₂))) :
    ¬ ∃ φ : (F × F) ≃ᵃ[F] (F × F), φ '' conicZeroSet Q₁ = conicZeroSet Q₂ := by
  rintro ⟨φ, hφ⟩
  exact conicZeroSet_ncard_ne_of_diff hdiff
    (by rw [← hφ, Set.ncard_image_of_injective _ φ.injective])

/-! ### Coordinate-free Lemma `lm:groups`: cyclic stabilizer and level-set orbits -/

private noncomputable def hyperbolaAffineHom (F : Type*) [Field F] :
    Fˣ →* ((F × F) ≃ᵃ[F] (F × F)) where
  toFun a :=
    (mkPairLinearEquiv (a : F) 0 0 (a⁻¹ : Fˣ) (by simp)).toAffineEquiv
  map_one' := by
    ext p <;> simp [mkPairLinearEquiv]
  map_mul' a b := by
    ext p <;> simp [mkPairLinearEquiv] <;> ring

private lemma hyperbolaAffineHom_apply {F : Type*} [Field F] (a : Fˣ) (p : F × F) :
    hyperbolaAffineHom F a p = hyperbolaAction a p := by
  ext <;> simp [hyperbolaAffineHom, mkPairLinearEquiv, hyperbolaAction_apply]

private lemma hyperbolaAffineHom_injective {F : Type*} [Field F] :
    Injective (hyperbolaAffineHom F) := by
  intro a b hab
  have h1 := congrArg (fun g : (F × F) ≃ᵃ[F] (F × F) ↦ (g (1, 1)).1) hab
  simp only [hyperbolaAffineHom_apply, hyperbolaAction_apply, mul_one] at h1
  exact Units.ext h1

/-- The `F`-linear equivalence `(F × F) ≃ₗ[F] AdjoinRoot (X ^ 2 + C γ * X + 1)` realizing the
Remark `rem:ellipse` (a) bijection $\Delta : \mathbb{F}_q^2 \xrightarrow{\sim} \mathbb{F}_{q^2}$,
`(x, y) ↦ x + y * δ`. -/
noncomputable def ellipseQuadEquiv {F : Type*} [Field F] (γ : F) :
    (F × F) ≃ₗ[F]
      AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F) :=
  let qf : Polynomial F := Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1
  have hmonic : qf.Monic := by
    dsimp only [qf]
    refine Polynomial.Monic.add_of_left ?_ ?_
    · refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2) ?_
      have h1 : (Polynomial.C γ * Polynomial.X : Polynomial F).degree ≤ 1 := by
        calc (Polynomial.C γ * Polynomial.X).degree
            ≤ (Polynomial.C γ).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ = 1 := by simp
      calc (Polynomial.C γ * Polynomial.X : Polynomial F).degree ≤ 1 := h1
        _ < (Polynomial.X ^ 2 : Polynomial F).degree := by simp
    · calc (1 : Polynomial F).degree ≤ 0 := Polynomial.degree_one_le
        _ < (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X : Polynomial F).degree := by
          have hd :
              (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X : Polynomial F).natDegree = 2 := by
            compute_degree!
          have hne : (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X : Polynomial F) ≠ 0 :=
            fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hd; omega
          rw [Polynomial.degree_eq_natDegree hne, hd]; decide
  have hdeg : qf.natDegree = 2 := by dsimp only [qf]; compute_degree!
  let pb := AdjoinRoot.powerBasis' hmonic
  let b : Module.Basis (Fin 2) F (AdjoinRoot qf) :=
    pb.basis.reindex (finCongr hdeg)
  let eProd : (F × F) ≃ₗ[F] (Fin 2 → F) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r p ↦ by ext i; fin_cases i <;> simp
      invFun := fun v ↦ (v 0, v 1)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp }
  eProd.trans b.equivFun.symm

/-- `ellipseQuadEquiv γ` agrees pointwise with `ellipseSetToQuadExt hγ`. -/
theorem ellipseQuadEquiv_apply {F : Type*} [Field F] {γ : F}
    (hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F))
    (p : F × F) :
    ellipseQuadEquiv γ p = ellipseSetToQuadExt hγ p := by
  dsimp only [ellipseQuadEquiv, LinearEquiv.trans_apply]
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, Module.Basis.reindex_apply, PowerBasis.coe_basis,
    AdjoinRoot.powerBasis'_gen, Algebra.smul_def]
  rw [ellipseSetToQuadExt_def]
  change algebraMap F _ p.1 * AdjoinRoot.root _ ^ 0 +
      algebraMap F _ p.2 * AdjoinRoot.root _ ^ 1 =
    algebraMap F _ p.1 + algebraMap F _ p.2 * AdjoinRoot.root _
  simp

private lemma ellipseQuadEquiv_mul {F : Type*} [Field F] [CharP F 2] {γ : F}
    (hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F))
    (g p : F × F) :
    ellipseQuadEquiv γ g * ellipseQuadEquiv γ p =
      ellipseQuadEquiv γ (ellipseAction γ g p) := by
  let qf : Polynomial F := Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1
  let K := AdjoinRoot qf
  let δ : K := AdjoinRoot.root qf
  have hδ_sq : δ ^ 2 = algebraMap F K γ * δ + 1 := by
    have hroot : Polynomial.aeval δ qf = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have h0 : δ ^ 2 + (algebraMap F K γ * δ + 1) = 0 := by simpa [qf, δ, add_assoc] using hroot
    let _ : Fact (Irreducible qf) := ⟨hγ⟩
    let _ : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
    exact CharTwo.add_eq_zero.mp h0
  rw [ellipseQuadEquiv_apply hγ, ellipseQuadEquiv_apply hγ, ellipseQuadEquiv_apply hγ,
    ellipseSetToQuadExt_def, ellipseSetToQuadExt_def, ellipseSetToQuadExt_def,
    ellipseAction_apply]
  change (algebraMap F K g.1 + algebraMap F K g.2 * δ) *
      (algebraMap F K p.1 + algebraMap F K p.2 * δ) =
    algebraMap F K (g.1 * p.1 + g.2 * p.2) +
      algebraMap F K (g.2 * p.1 + (g.1 + γ * g.2) * p.2) * δ
  simp only [map_add, map_mul]
  calc (algebraMap F K g.1 + algebraMap F K g.2 * δ) *
        (algebraMap F K p.1 + algebraMap F K p.2 * δ)
      = algebraMap F K g.1 * algebraMap F K p.1 +
          (algebraMap F K g.1 * algebraMap F K p.2 + algebraMap F K g.2 * algebraMap F K p.1) * δ +
          algebraMap F K g.2 * algebraMap F K p.2 * δ ^ 2 := by ring
    _ = algebraMap F K g.1 * algebraMap F K p.1 +
          (algebraMap F K g.1 * algebraMap F K p.2 + algebraMap F K g.2 * algebraMap F K p.1) * δ +
          algebraMap F K g.2 * algebraMap F K p.2 * (algebraMap F K γ * δ + 1) := by rw [hδ_sq]
    _ = algebraMap F K g.1 * algebraMap F K p.1 + algebraMap F K g.2 * algebraMap F K p.2 +
          (algebraMap F K g.2 * algebraMap F K p.1 +
            (algebraMap F K g.1 + algebraMap F K γ * algebraMap F K g.2) * algebraMap F K p.2) *
          δ := by ring

/-- **Coordinate-free Lemma `lm:groups`**: for any central affine conic `C = conicZeroSet Q`
(`IsHyperbolaPoly Q ∨ IsEllipsePoly Q`) with nucleus `N = conicNucleus Q` over a finite field `F`
of characteristic `2`, there exists a cyclic subgroup `G` of `AffineEquiv F (F × F) (F × F)` such
that:
* (i) `G` fixes `N`, explicitly leaves `C` invariant (`∀ g ∈ G, ∀ p ∈ C, g p ∈ C`), acts
  regularly on `C`, and (whenever `3 ≤ Nat.card F`, or unconditionally for ellipses) has `N` as its
  unique fixed point;
* (ii) for every `s ≠ 0`, the shifted level set `conicLevelSet Q (aeval ![N.1, N.2] Q + s)` is a
  single `G`-orbit;
* (iii) if `IsEllipsePoly Q`, then `conicLevelSet Q (aeval ![N.1, N.2] Q) = {N}`;
* (iv) if `IsHyperbolaPoly Q`, then `conicLevelSet Q (aeval ![N.1, N.2] Q)` decomposes into `{N}`
  and two disjoint `G`-orbits `A₁`, `A₂` of cardinality `Nat.card F - 1` (the punctured
  asymptotes). -/
theorem exists_cyclic_stabilizer_of_centralConic {F : Type*} [Field F] [Finite F] [CharP F 2]
    {Q : MvPolynomial (Fin 2) F} (hQ : IsHyperbolaPoly Q ∨ IsEllipsePoly Q) :
    let N := conicNucleus Q
    let qN := aeval ![N.1, N.2] Q
    ∃ G : Subgroup ((F × F) ≃ᵃ[F] (F × F)),
      IsCyclic G ∧
      (∀ g ∈ G, g N = N) ∧
      (∀ g ∈ G, ∀ p ∈ conicZeroSet Q, g p ∈ conicZeroSet Q) ∧
      (∀ p ∈ conicZeroSet Q, ∀ q ∈ conicZeroSet Q, ∃! g : G, g.1 p = q) ∧
      ((3 ≤ Nat.card F ∨ IsEllipsePoly Q) → ∀ p : F × F, (∀ g ∈ G, g p = p) → p = N) ∧
      (∀ s : F, s ≠ 0 →
        (conicLevelSet Q (qN + s)).Nonempty ∧
        (∀ g ∈ G, ∀ p ∈ conicLevelSet Q (qN + s), g p ∈ conicLevelSet Q (qN + s)) ∧
        (∀ p ∈ conicLevelSet Q (qN + s), ∀ q ∈ conicLevelSet Q (qN + s),
          ∃ g ∈ G, g p = q)) ∧
      (IsEllipsePoly Q → conicLevelSet Q qN = {N}) ∧
      (IsHyperbolaPoly Q → ∃ A₁ A₂ : Set (F × F),
        conicLevelSet Q qN = {N} ∪ A₁ ∪ A₂ ∧
        N ∉ A₁ ∧ N ∉ A₂ ∧ Disjoint A₁ A₂ ∧
        A₁.ncard = Nat.card F - 1 ∧ A₂.ncard = Nat.card F - 1 ∧
        (∀ g ∈ G, ∀ p ∈ A₁, g p ∈ A₁) ∧ (∀ p ∈ A₁, ∀ q ∈ A₁, ∃ g ∈ G, g p = q) ∧
        (∀ g ∈ G, ∀ p ∈ A₂, g p ∈ A₂) ∧ (∀ p ∈ A₂, ∀ q ∈ A₂, ∃ g ∈ G, g p = q)) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  intro N qN
  rcases hQ with hH | hE
  · obtain ⟨φ, u, hN, himg, hQ_eq⟩ := exists_affineEquiv_hyperbolaSet hH
    change φ (0, 0) = N at hN
    have hqN_eq : qN = (u : F) := by
      dsimp only [qN]
      rw [hQ_eq N, ← hN, φ.symm_apply_apply]
      simp
    let conjHom : ((F × F) ≃ᵃ[F] (F × F)) →* ((F × F) ≃ᵃ[F] (F × F)) :=
      (MulAut.conj φ).toMonoidHom
    let hom : Fˣ →* ((F × F) ≃ᵃ[F] (F × F)) := conjHom.comp (hyperbolaAffineHom F)
    have hhom_apply : ∀ (a : Fˣ) (p : F × F), hom a p = φ (hyperbolaAction a (φ.symm p)) := by
      intro a p
      change (φ * hyperbolaAffineHom F a * φ⁻¹) p = _
      change φ (hyperbolaAffineHom F a (φ.symm p)) = _
      rw [hyperbolaAffineHom_apply]
    have hhom_inj : Injective hom := (MulAut.conj φ).injective.comp hyperbolaAffineHom_injective
    refine ⟨hom.range, isCyclic_of_surjective hom.rangeRestrict hom.rangeRestrict_surjective,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      rw [hhom_apply, ← hN, φ.symm_apply_apply, hyperbolaAction_zero]
    · rintro _ ⟨a, rfl⟩ p hp
      rw [himg] at hp ⊢
      obtain ⟨p', hp', rfl⟩ := hp
      rw [mem_hyperbolaSet_iff] at hp'
      refine ⟨hyperbolaAction a p', ?_, by rw [hhom_apply, φ.symm_apply_apply]⟩
      rw [mem_hyperbolaSet_iff, hyperbolaAction_preserves_quad, hp']
    · intro p hp q hq
      rw [himg] at hp hq
      obtain ⟨p', hp', rfl⟩ := hp
      obtain ⟨q', hq', rfl⟩ := hq
      obtain ⟨a, ha, huniq⟩ := (hyperbolaGroup_acts_regularly (F := F)).2 p' hp' q' hq'
      refine ⟨⟨hom a, ⟨a, rfl⟩⟩, ?_, ?_⟩
      · change hom a (φ p') = φ q'
        rw [hhom_apply, φ.symm_apply_apply, ha]
      · rintro ⟨_, ⟨b, rfl⟩⟩ hb
        apply Subtype.ext
        change hom b = hom a
        congr 1
        apply huniq b
        have hb' : φ (hyperbolaAction b p') = φ q' := by
          simpa [hhom_apply, φ.symm_apply_apply] using hb
        exact φ.injective hb'
    · intro h3or p hfix
      have h3 : 3 ≤ Fintype.card F := by
        rcases h3or with h3 | hE'
        · rwa [← Nat.card_eq_fintype_card]
        · exact ((isAffineConicPoly_iff_trichotomy.mp (isHyperbolaPoly_iff.mp hH).1).2.2.1
            ⟨hH, hE'⟩).elim
      have hfix' : ∀ a : Fˣ, hyperbolaAction a (φ.symm p) = φ.symm p := fun a ↦ by
        apply φ.injective
        rw [← hhom_apply, hfix (hom a) ⟨a, rfl⟩, φ.apply_symm_apply]
      have h0 := hyperbolaGroup_unique_fixed_point h3 (φ.symm p) hfix'
      rw [← hN, ← h0, φ.apply_symm_apply]
    · intro s hs
      have hmem_iff : ∀ p : F × F,
          p ∈ conicLevelSet Q (qN + s) ↔ (φ.symm p).1 * (φ.symm p).2 = s / (u : F) := fun p ↦ by
        rw [mem_conicLevelSet_iff, hQ_eq p, hqN_eq, mul_add, mul_one, add_comm ((u : F) * _),
          add_left_cancel_iff, eq_div_iff u.ne_zero, mul_comm]
      have hsu : s / (u : F) ≠ 0 := div_ne_zero hs u.ne_zero
      refine ⟨⟨φ (1, s / (u : F)), (hmem_iff _).mpr (by simp)⟩, ?_, ?_⟩
      · rintro _ ⟨a, rfl⟩ p hp
        rw [hmem_iff] at hp ⊢
        rw [hhom_apply, φ.symm_apply_apply, hyperbolaAction_preserves_quad, hp]
      · intro p hp q hq
        rw [hmem_iff] at hp hq
        obtain ⟨a, ha⟩ := hyperbolaGroup_levelSet_orbit hsu (φ.symm p) hp (φ.symm q) hq
        refine ⟨hom a, ⟨a, rfl⟩, ?_⟩
        rw [hhom_apply, ha, φ.apply_symm_apply]
    · intro hE'
      exact ((isAffineConicPoly_iff_trichotomy.mp (isHyperbolaPoly_iff.mp hH).1).2.2.1
        ⟨hH, hE'⟩).elim
    · intro _
      let A₁ : Set (F × F) := φ '' {p : F × F | p.1 ≠ 0 ∧ p.2 = 0}
      let A₂ : Set (F × F) := φ '' {p : F × F | p.1 = 0 ∧ p.2 ≠ 0}
      have hmem0 : ∀ p : F × F, p ∈ conicLevelSet Q qN ↔ (φ.symm p).1 * (φ.symm p).2 = 0 :=
        fun p ↦ by
          rw [mem_conicLevelSet_iff, hQ_eq p, hqN_eq, mul_add, mul_one]
          constructor
          · intro h
            have h0 : (u : F) * ((φ.symm p).1 * (φ.symm p).2) = 0 := by
              have h1 : (u : F) * ((φ.symm p).1 * (φ.symm p).2) + (u : F) = 0 + (u : F) := by
                simpa using h
              exact add_right_cancel h1
            exact (mul_eq_zero.mp h0).resolve_left u.ne_zero
          · intro h; simp [h]
      have hcard_axis1 : ({p : F × F | p.1 ≠ 0 ∧ p.2 = 0}).ncard = Fintype.card F - 1 := by
        have hbij : Set.BijOn (fun x : Fˣ ↦ ((x : F), (0 : F))) Set.univ
            {p : F × F | p.1 ≠ 0 ∧ p.2 = 0} := by
          refine ⟨fun x _ ↦ ⟨x.ne_zero, rfl⟩, fun x _ y _ h ↦ Units.ext (congrArg Prod.fst h),
            fun p hp ↦ ⟨Units.mk0 p.1 hp.1, trivial, Prod.ext rfl hp.2.symm⟩⟩
        rw [← hbij.ncard_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_units]
      have hcard_axis2 : ({p : F × F | p.1 = 0 ∧ p.2 ≠ 0}).ncard = Fintype.card F - 1 := by
        have hbij : Set.BijOn (fun y : Fˣ ↦ ((0 : F), (y : F))) Set.univ
            {p : F × F | p.1 = 0 ∧ p.2 ≠ 0} := by
          refine ⟨fun y _ ↦ ⟨rfl, y.ne_zero⟩, fun x _ y _ h ↦ Units.ext (congrArg Prod.snd h),
            fun p hp ↦ ⟨Units.mk0 p.2 hp.2, trivial, Prod.ext hp.1.symm rfl⟩⟩
        rw [← hbij.ncard_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_units]
      refine ⟨A₁, A₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext p
        rw [hmem0 p, mul_eq_zero]
        simp only [Set.mem_union, Set.mem_singleton_iff, A₁, A₂, Set.mem_image,
          Set.mem_ofPred_eq]
        constructor
        · intro h
          by_cases h1 : (φ.symm p).1 = 0
          · by_cases h2 : (φ.symm p).2 = 0
            · left; left; rw [← hN]
              have hp0 : φ.symm p = (0, 0) := Prod.ext h1 h2
              exact φ.symm_apply_eq.mp hp0
            · right; exact ⟨φ.symm p, ⟨h1, h2⟩, φ.apply_symm_apply p⟩
          · have h2 : (φ.symm p).2 = 0 := h.resolve_left h1
            left; right; exact ⟨φ.symm p, ⟨h1, h2⟩, φ.apply_symm_apply p⟩
        · rintro ((rfl | ⟨q, ⟨_, hq2⟩, rfl⟩) | ⟨q, ⟨hq1, _⟩, rfl⟩)
          · rw [← hN, φ.symm_apply_apply]; exact Or.inl rfl
          · rw [φ.symm_apply_apply]; exact Or.inr hq2
          · rw [φ.symm_apply_apply]; exact Or.inl hq1
      · rintro ⟨q, ⟨hq1, _⟩, hqN⟩
        exact hq1 (congrArg Prod.fst (φ.injective (hqN.trans hN.symm)))
      · rintro ⟨q, ⟨_, hq2⟩, hqN⟩
        exact hq2 (congrArg Prod.snd (φ.injective (hqN.trans hN.symm)))
      · rw [Set.disjoint_left]
        rintro _ ⟨q₁, ⟨hq1, _⟩, rfl⟩ ⟨q₂, ⟨hq2, _⟩, heq⟩
        exact hq1 ((congrArg Prod.fst (φ.injective heq)).symm.trans hq2)
      · rw [Set.ncard_image_of_injective _ φ.injective, hcard_axis1, Nat.card_eq_fintype_card]
      · rw [Set.ncard_image_of_injective _ φ.injective, hcard_axis2, Nat.card_eq_fintype_card]
      · rintro _ ⟨a, rfl⟩ _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
        refine ⟨hyperbolaAction a p, ?_, by rw [hhom_apply, φ.symm_apply_apply]⟩
        simp [hyperbolaAction_apply, hp1, hp2, a.ne_zero]
      · rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩ _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
        obtain ⟨a, ha⟩ := (hyperbolaGroup_zeroLevel_orbits F).2.2 p q ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
        exact ⟨hom a, ⟨a, rfl⟩, by rw [hhom_apply, φ.symm_apply_apply, ha]⟩
      · rintro _ ⟨a, rfl⟩ _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
        refine ⟨hyperbolaAction a p, ?_, by rw [hhom_apply, φ.symm_apply_apply]⟩
        simp [hyperbolaAction_apply, hp1, hp2]
      · rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩ _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
        obtain ⟨a, ha⟩ := (hyperbolaGroup_zeroLevel_orbits F).2.1 p q ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
        exact ⟨hom a, ⟨a, rfl⟩, by rw [hhom_apply, φ.symm_apply_apply, ha]⟩
  · obtain ⟨γ, hγ, φ, u, hN, himg, hQ_eq⟩ := exists_affineEquiv_ellipseSet hE
    change φ (0, 0) = N at hN
    have hqN_eq : qN = (u : F) := by
      dsimp only [qN]
      rw [hQ_eq N, ← hN, φ.symm_apply_apply]
      simp
    let qf : Polynomial F := Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1
    let _ : Fact (Irreducible qf) := ⟨hγ⟩
    let K := AdjoinRoot qf
    let e := ellipseQuadEquiv γ
    have : Finite K := Finite.of_equiv (F × F) e.toEquiv
    let U : Subgroup Kˣ :=
      { carrier := {x : Kˣ | (x : K) ^ (Fintype.card F + 1) = 1}
        mul_mem' := fun hx hy ↦ by
          change ((_ : K) * _) ^ _ = 1
          rw [mul_pow, hx, hy, one_mul]
        one_mem' := by change (1 : K) ^ _ = 1; exact one_pow _
        inv_mem' := fun {x} hx ↦ by
          change ((x⁻¹ : Kˣ) : K) ^ _ = 1
          rw [Units.val_inv_eq_inv_val, inv_pow, hx, inv_one] }
    have : IsCyclic U := inferInstance
    let mulLeftK : Kˣ → (K ≃ₗ[F] K) := fun x ↦
      { toFun := fun z ↦ (x : K) * z
        map_add' := fun z₁ z₂ ↦ mul_add (x : K) z₁ z₂
        map_smul' := fun r z ↦ by
          simp only [RingHom.id_apply, Algebra.smul_def]
          ring
        invFun := fun z ↦ ((x⁻¹ : Kˣ) : K) * z
        left_inv := fun z ↦ by
          dsimp only
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        right_inv := fun z ↦ by
          dsimp only
          rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
    let mulLin : U →* ((F × F) ≃ᵃ[F] (F × F)) :=
      { toFun := fun x ↦ (e.trans ((mulLeftK x.1).trans e.symm)).toAffineEquiv
        map_one' := by
          ext p <;> simp [mulLeftK]
        map_mul' := fun x y ↦ by
          ext p <;> simp [mulLeftK, mul_assoc] }
    let conjHom : ((F × F) ≃ᵃ[F] (F × F)) →* ((F × F) ≃ᵃ[F] (F × F)) :=
      (MulAut.conj φ).toMonoidHom
    let hom : U →* ((F × F) ≃ᵃ[F] (F × F)) := conjHom.comp mulLin
    have hmem_e : ∀ x : U, e.symm (x.1 : K) ∈ ellipseSet γ := fun x ↦ by
      rw [← norm_ellipseSetToQuadExt_eq_one_iff hγ, ← ellipseQuadEquiv_apply hγ,
        e.apply_symm_apply]
      exact x.2
    have hmem_U : ∀ g ∈ ellipseSet γ, ∃ x : U, e.symm (x.1 : K) = g := fun g hg ↦ by
      have hpow1 : (e g) ^ (Fintype.card F + 1) = 1 := by
        rw [ellipseQuadEquiv_apply hγ]
        exact (norm_ellipseSetToQuadExt_eq_one_iff hγ g).mpr hg
      have hne0 : e g ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (Nat.succ_ne_zero _)] at hpow1
        exact zero_ne_one hpow1
      exact ⟨⟨Units.mk0 (e g) hne0, hpow1⟩, e.symm_apply_apply g⟩
    have hmulLin_apply : ∀ (x : U) (p : F × F),
        mulLin x p = ellipseAction γ (e.symm (x.1 : K)) p := fun x p ↦ by
      apply e.injective
      change e (e.symm ((x.1 : K) * e p)) = e (ellipseAction γ (e.symm (x.1 : K)) p)
      rw [e.apply_symm_apply, ← ellipseQuadEquiv_mul hγ, e.apply_symm_apply]
    have hhom_apply : ∀ (x : U) (p : F × F),
        hom x p = φ (ellipseAction γ (e.symm (x.1 : K)) (φ.symm p)) := fun x p ↦ by
      change (φ * mulLin x * φ⁻¹) p = _
      change φ (mulLin x (φ.symm p)) = _
      rw [hmulLin_apply]
    have hhom_inj : Injective hom := by
      intro x y hxy
      have h1 := congrArg (fun g : (F × F) ≃ᵃ[F] (F × F) ↦ φ.symm (g (φ (1, 0)))) hxy
      simp only [hhom_apply, φ.symm_apply_apply, ellipseAction_apply, mul_one, mul_zero,
        add_zero] at h1
      apply Subtype.ext
      apply Units.ext
      exact e.symm.injective h1
    refine ⟨hom.range, isCyclic_of_surjective hom.rangeRestrict hom.rangeRestrict_surjective,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      rw [hhom_apply, ← hN, φ.symm_apply_apply, ellipseAction_zero]
    · rintro _ ⟨x, rfl⟩ p hp
      rw [himg] at hp ⊢
      obtain ⟨p', hp', rfl⟩ := hp
      rw [mem_ellipseSet_iff] at hp'
      refine ⟨ellipseAction γ (e.symm (x.1 : K)) p', ?_,
        by rw [hhom_apply, φ.symm_apply_apply]⟩
      rw [mem_ellipseSet_iff]
      have hpres := ellipseAction_preserves_quad γ (hmem_e x) p'
      dsimp only at hpres
      rw [hpres, hp']
    · intro p hp q hq
      rw [himg] at hp hq
      obtain ⟨p', hp', rfl⟩ := hp
      obtain ⟨q', hq', rfl⟩ := hq
      obtain ⟨g, ⟨hgE, hgp⟩, huniq⟩ := (ellipseGroup_acts_regularly (γ := γ)).2 p' hp' q' hq'
      obtain ⟨x, hx⟩ := hmem_U g hgE
      refine ⟨⟨hom x, ⟨x, rfl⟩⟩, ?_, ?_⟩
      · change hom x (φ p') = φ q'
        rw [hhom_apply, φ.symm_apply_apply, hx, hgp]
      · rintro ⟨_, ⟨y, rfl⟩⟩ hy
        apply Subtype.ext
        change hom y = hom x
        congr 1
        apply Subtype.ext
        apply Units.ext
        apply e.symm.injective
        rw [hx]
        apply huniq (e.symm (y.1 : K))
        refine ⟨hmem_e y, ?_⟩
        have hy' : φ (ellipseAction γ (e.symm (y.1 : K)) p') = φ q' := by
          simpa [hhom_apply, φ.symm_apply_apply] using hy
        exact φ.injective hy'
    · intro _ p hfix
      have hfix' : ∀ g ∈ ellipseSet γ, ellipseAction γ g (φ.symm p) = φ.symm p := fun g hg ↦ by
        obtain ⟨x, hx⟩ := hmem_U g hg
        apply φ.injective
        rw [← hx, ← hhom_apply, hfix (hom x) ⟨x, rfl⟩, φ.apply_symm_apply]
      have h0 := ellipseGroup_unique_fixed_point hγ (φ.symm p) hfix'
      rw [← hN, ← h0, φ.apply_symm_apply]
    · intro s hs
      have hmem_iff : ∀ p : F × F,
          p ∈ conicLevelSet Q (qN + s) ↔
            (φ.symm p).1 ^ 2 + γ * (φ.symm p).1 * (φ.symm p).2 + (φ.symm p).2 ^ 2 = s / (u : F) :=
        fun p ↦ by
          rw [mem_conicLevelSet_iff, hQ_eq p, hqN_eq, mul_add, mul_one, add_comm ((u : F) * _),
            add_left_cancel_iff, eq_div_iff u.ne_zero, mul_comm]
      have hsu : s / (u : F) ≠ 0 := div_ne_zero hs u.ne_zero
      have hsurj : Surjective (frobenius F 2) :=
        Finite.surjective_of_injective (RingHom.injective (frobenius F 2))
      obtain ⟨r, hr⟩ := hsurj (s / (u : F))
      change r ^ 2 = s / (u : F) at hr
      refine ⟨⟨φ (r, 0), (hmem_iff _).mpr (by simp [hr])⟩, ?_, ?_⟩
      · rintro _ ⟨x, rfl⟩ p hp
        rw [hmem_iff] at hp ⊢
        rw [hhom_apply, φ.symm_apply_apply, ellipseAction_preserves_quad γ (hmem_e x), hp]
      · intro p hp q hq
        rw [hmem_iff] at hp hq
        obtain ⟨g, hgE, hgp⟩ :=
          ellipseGroup_levelSet_orbit (s / (u : F)) hsu (φ.symm p) (φ.symm q) hp hq
        obtain ⟨x, hx⟩ := hmem_U g hgE
        refine ⟨hom x, ⟨x, rfl⟩, ?_⟩
        rw [hhom_apply, hx, hgp, φ.apply_symm_apply]
    · intro _
      ext p
      rw [mem_conicLevelSet_iff, hQ_eq p, hqN_eq, mul_add, mul_one, Set.mem_singleton_iff]
      constructor
      · intro h
        have h0 : (u : F) *
            ((φ.symm p).1 ^ 2 + γ * (φ.symm p).1 * (φ.symm p).2 + (φ.symm p).2 ^ 2) = 0 := by
          have h1 : (u : F) *
              ((φ.symm p).1 ^ 2 + γ * (φ.symm p).1 * (φ.symm p).2 + (φ.symm p).2 ^ 2) + (u : F) =
              0 + (u : F) := by simpa using h
          exact add_right_cancel h1
        have hq0 : φ.symm p ∈ {q : F × F | q.1 ^ 2 + γ * q.1 * q.2 + q.2 ^ 2 = 0} :=
          (mul_eq_zero.mp h0).resolve_left u.ne_zero
        have hpair : φ.symm p = (0, 0) :=
          Set.mem_singleton_iff.mp (ellipseGroup_zeroLevel_eq_singleton hγ ▸ hq0)
        rw [← hN, ← hpair, φ.apply_symm_apply]
      · rintro rfl
        rw [← hN, φ.symm_apply_apply]; simp
    · intro hH'
      exact ((isAffineConicPoly_iff_trichotomy.mp (isEllipsePoly_iff.mp hE).1).2.2.1
        ⟨hH', hE⟩).elim

/-- Source clarification witness for Lemma `lm:groups` (`apn_sidon_dist5.tex`, lines 356–364): under
`C : Q(X, Y) = 0`, the level set `conicLevelSet Q 0` equals `C` (`q + 1` points for an ellipse,
not `{N}`). Here over `ZMod 2 × ZMod 2`, `Q(X, Y) = X^2 + X Y + Y^2 + 1` defines an ellipse whose
`0`-level set has size `3 ≠ 1`, while the level set `{Q = Q(N)}` equals `{N}`. -/
theorem exists_conicLevelSet_zero_ne_singleton_nucleus :
    let Q : MvPolynomial (Fin 2) (ZMod 2) := X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 + 1
    IsEllipsePoly Q ∧
      conicLevelSet Q 0 ≠ {conicNucleus Q} ∧
      conicLevelSet Q (aeval ![((conicNucleus Q).1), ((conicNucleus Q).2)] Q) =
        {conicNucleus Q} := by
  intro Q
  have hQ_eq : Q = C 1 * X 0 ^ 2 + C 1 * X 0 * X 1 + C 1 * X 1 ^ 2 +
      C 0 * X 0 + C 0 * X 1 + C 1 := by simp [Q]
  have hdeg_le : Q.totalDegree ≤ 2 := by
    rw [hQ_eq]
    have h1 := totalDegree_add (C (1 : ZMod 2) * X 0 ^ 2 + C 1 * X 0 * X 1 + C 1 * X 1 ^ 2 +
        C 0 * X 0 + C 0 * X 1) (C 1)
    have h2 : (C (1 : ZMod 2) * X 0 ^ 2 + C 1 * X 0 * X 1 + C 1 * X 1 ^ 2 +
        C 0 * X 0 + C 0 * X 1 + C 1 : MvPolynomial (Fin 2) (ZMod 2)).totalDegree ≤ 2 := by
      have : Q = X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 + 1 := rfl
      rw [← hQ_eq, this]
      refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (totalDegree_pow _ _).trans (by simp)
        · exact (totalDegree_mul _ _).trans (by simp)
      · exact (totalDegree_pow _ _).trans (by simp)
    exact h2
  have hcoeffs : Q.coeff (Finsupp.single 0 2) = 1 ∧
      Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 ∧
      Q.coeff (Finsupp.single 1 2) = 1 ∧
      Q.coeff (Finsupp.single 0 1) = 0 ∧
      Q.coeff (Finsupp.single 1 1) = 0 ∧
      Q.coeff 0 = 1 := by
    have hx0 : (X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) =
        monomial (Finsupp.single 0 2) 1 := by rw [X_pow_eq_monomial]
    have hx1 : (X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) =
        monomial (Finsupp.single 1 2) 1 := by rw [X_pow_eq_monomial]
    have hx01 : (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      simp [X, monomial_mul_monomial]
    have h1m : (1 : MvPolynomial (Fin 2) (ZMod 2)) = monomial 0 1 := by simp [monomial_zero']
    have hQ_m : Q = monomial (Finsupp.single 0 2) 1 +
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 +
        monomial (Finsupp.single 1 2) 1 + monomial 0 1 := by
      simp only [Q, hx0, hx01, hx1, h1m]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hQ_m]
      simp [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_one,
        Finsupp.ext_iff, Fin.forall_fin_two]
  have hdeg2 : Q.totalDegree = 2 := by
    refine le_antisymm hdeg_le ?_
    calc 2 = (Finsupp.single (0 : Fin 2) 2).sum (fun _ k ↦ k) := by simp
      _ ≤ Q.totalDegree := le_totalDegree (mem_support_iff.mpr (by rw [hcoeffs.1]; decide))
  have hdisc : conicDiscriminant Q ≠ 0 := by
    rw [conicDiscriminant_def, hcoeffs.1, hcoeffs.2.1, hcoeffs.2.2.1, hcoeffs.2.2.2.1,
      hcoeffs.2.2.2.2.1, hcoeffs.2.2.2.2.2]
    decide
  have hconic : IsAffineConicPoly Q :=
    isAffineConicPoly_iff_conicDiscriminant_ne_zero.mpr ⟨hdeg2, hdisc⟩
  have hE : IsEllipsePoly Q := by
    refine isEllipsePoly_iff.mpr ⟨hconic, fun u v huv ↦ ?_⟩
    rw [homogeneousComponent_two Q, hcoeffs.1, hcoeffs.2.1, hcoeffs.2.2.1] at huv
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one] at huv
    fin_cases u <;> fin_cases v
    · exact ⟨rfl, rfl⟩
    · exact False.elim (by revert huv; decide)
    · exact False.elim (by revert huv; decide)
    · exact False.elim (by revert huv; decide)
  have hN : conicNucleus Q = (0, 0) := by
    rw [conicNucleus_def, hcoeffs.2.1, hcoeffs.2.2.2.1, hcoeffs.2.2.2.2.1]; simp
  refine ⟨hE, ?_, ?_⟩
  · intro heq
    have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ∈ conicLevelSet Q 0 := by
      rw [mem_conicLevelSet_iff]
      simp only [Q, map_add, map_pow, map_mul, map_one, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      decide
    rw [heq, hN, Set.mem_singleton_iff] at h10
    exact one_ne_zero (congrArg Prod.fst h10)
  · rw [hN]
    ext ⟨x, y⟩
    simp only [conicLevelSet_def, Q, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq,
      map_add, map_pow, map_mul, map_one, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hval : ∀ a b : ZMod 2, a ^ 2 + a * b + b ^ 2 + 1 = 0 ^ 2 + 0 * 0 + 0 ^ 2 + 1 ↔
        a = 0 ∧ b = 0 := by decide
    exact hval x y

end AffineNormalForms

/-! ### Frame-invariant `AG(2, F)` Sidon theorems and binary Goppa equivalence -/

section FrameInvariantConicSidon

/-- **Proposition `pr:conicsidon` (i), general `AG(2, F)` form**: every affine ellipse or
hyperbola `C = conicZeroSet Q` in `AG(2, F)` (`q = 2^m`) is a Sidon set in `F × F`. -/
theorem isSidonSet_conicZeroSet {F : Type*} [Field F] [Finite F] [CharP F 2]
    {Q : MvPolynomial (Fin 2) F} (hQ : IsHyperbolaPoly Q ∨ IsEllipsePoly Q) :
    IsSidonSet (conicZeroSet Q) := by
  rcases hQ with hH | hE
  · obtain ⟨φ, _, _, himg, _⟩ := exists_affineEquiv_hyperbolaSet hH
    rw [himg, isSidonSet_image_affineEquiv_iff]
    exact isSidonSet_hyperbolaSet
  · obtain ⟨γ, hγ, φ, _, _, himg, _⟩ := exists_affineEquiv_ellipseSet hE
    rw [himg, isSidonSet_image_affineEquiv_iff]
    exact isSidonSet_ellipseSet hγ

/-- **Proposition `pr:conicsidon` (ii), general `AG(2, F)` form**: for any affine ellipse or
hyperbola `C = conicZeroSet Q` in `AG(2, F)` with nucleus `N = conicNucleus Q`,
`C ∪ {N}` is a Sidon set in `F × F` if and only if `¬ 3 ∣ (conicZeroSet Q).ncard`. -/
theorem isSidonSet_insert_conicNucleus_iff {F : Type*} [Field F] [Finite F] [CharP F 2]
    {Q : MvPolynomial (Fin 2) F} (hQ : IsHyperbolaPoly Q ∨ IsEllipsePoly Q) :
    IsSidonSet (insert (conicNucleus Q) (conicZeroSet Q)) ↔
      ¬ 3 ∣ (conicZeroSet Q).ncard := by
  let _ : Fintype F := Fintype.ofFinite F
  rcases hQ with hH | hE
  · obtain ⟨φ, _, hN, himg, _⟩ := exists_affineEquiv_hyperbolaSet hH
    rw [← hN, himg, ← Set.image_insert_eq, isSidonSet_image_affineEquiv_iff,
      Set.ncard_image_of_injective _ φ.injective]
    exact isSidonSet_insert_zero_hyperbolaSet_iff
  · obtain ⟨γ, hγ, φ, _, hN, himg, _⟩ := exists_affineEquiv_ellipseSet hE
    rw [← hN, himg, ← Set.image_insert_eq, isSidonSet_image_affineEquiv_iff,
      Set.ncard_image_of_injective _ φ.injective]
    exact isSidonSet_insert_zero_ellipseSet_iff hγ

/-- **Remark `rem:ellipse` (b), explicit affine equivalence**: for any irreducible quadratic
`g(X) = a X^2 + b X + c ∈ F[X]` over a finite field `F` of characteristic `2`, the conic
`Q_g(X, Y) = a Y^2 + b X Y + c X^2 + X` defines an affine ellipse in `AG(2, F)` whose zero locus
is precisely `{(0, 0)} ∪ {(1 / g(t), t / g(t)) | t ∈ F}` (the binary Goppa Sidon set `(C4)`) and
is affinely equivalent in `AG(2, F)` to a standard ellipse `ellipseSet γ`. -/
noncomputable def goppaConicPoly {F : Type*} [CommRing F] (g : Polynomial F) :
    MvPolynomial (Fin 2) F :=
  C (g.coeff 2) * X 1 ^ 2 + C (g.coeff 1) * X 0 * X 1 + C (g.coeff 0) * X 0 ^ 2 + X 0

/-- Definitional unfolding of `goppaConicPoly`. -/
theorem goppaConicPoly_def {F : Type*} [CommRing F] (g : Polynomial F) :
    goppaConicPoly g =
      C (g.coeff 2) * X 1 ^ 2 + C (g.coeff 1) * X 0 * X 1 + C (g.coeff 0) * X 0 ^ 2 + X 0 := by
  rfl

private lemma eq_quad_of_natDegree_two {F : Type*} [Semiring F] {g : Polynomial F}
    (hdeg : g.natDegree = 2) :
    g = Polynomial.C (g.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (g.coeff 1) * Polynomial.X + Polynomial.C (g.coeff 0) := by
  ext n
  rcases lt_or_ge n 3 with hn | hn
  · interval_cases n <;> simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n)]
    have h2 : n ≠ 2 := by omega
    have h1 : n ≠ 1 := by omega
    have h0 : n ≠ 0 := by omega
    simp [Polynomial.coeff_X_pow, h2, Polynomial.coeff_X_of_ne_one h1,
      Polynomial.coeff_C_of_ne_zero h0]

/-- The affine zero set `conicZeroSet (goppaConicPoly g)` equals the binary Goppa point set
`{(0, 0)} ∪ {(1 / g(t), t / g(t)) | t ∈ F}` whenever `g` is an irreducible quadratic over a field
`F` of characteristic `2`. -/
theorem conicZeroSet_goppaConicPoly {F : Type*} [Field F] [CharP F 2]
    {g : Polynomial F} (hirr : Irreducible g) (hdeg : g.natDegree = 2) :
    conicZeroSet (goppaConicPoly g) = insert (0, 0) (Set.range (goppaPoint g)) := by
  have hg_eq := eq_quad_of_natDegree_two hdeg
  have hroot : ∀ t : F, g.eval t ≠ 0 := fun t ht ↦ by
    have hdeg1 :=
      Polynomial.degree_eq_one_of_irreducible_of_root hirr (Polynomial.IsRoot.def.mpr ht)
    rw [Polynomial.degree_eq_natDegree hirr.ne_zero, hdeg] at hdeg1
    norm_num at hdeg1
  have hg_eval : ∀ t : F, g.eval t = g.coeff 2 * t ^ 2 + g.coeff 1 * t + g.coeff 0 := fun t ↦ by
    conv_lhs => rw [hg_eq]
    simp
  have hQ_eval : ∀ x y : F,
      aeval ![x, y] (goppaConicPoly g) =
        g.coeff 2 * y ^ 2 + g.coeff 1 * x * y + g.coeff 0 * x ^ 2 + x :=
    fun x y ↦ by simp [goppaConicPoly]
  ext ⟨x, y⟩
  simp only [mem_conicZeroSet_iff, hQ_eval, Set.mem_insert_iff, Prod.mk.injEq, Set.mem_range]
  constructor
  · intro hxy
    by_cases hx : x = 0
    · subst hx
      have hc2 : g.coeff 2 ≠ 0 := by
        have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
        rwa [Polynomial.leadingCoeff, hdeg] at hlc
      simp only [mul_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), mul_eq_zero,
        sq_eq_zero_iff] at hxy
      exact Or.inl ⟨rfl, hxy.resolve_left hc2⟩
    · refine Or.inr ⟨y / x, ?_⟩
      have hgt : g.eval (y / x) ≠ 0 := hroot (y / x)
      have hxg : x ^ 2 * g.eval (y / x) + x = 0 := by
        rw [hg_eval]
        calc x ^ 2 * (g.coeff 2 * (y / x) ^ 2 + g.coeff 1 * (y / x) + g.coeff 0) + x
            = g.coeff 2 * y ^ 2 + g.coeff 1 * x * y + g.coeff 0 * x ^ 2 + x := by field_simp [hx]
          _ = 0 := hxy
      have hx_eq : x = 1 / g.eval (y / x) := by
        have hmul : x * (x * g.eval (y / x) + 1) = 0 := by linear_combination hxg
        have h1 : x * g.eval (y / x) + 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hx
        rw [eq_div_iff hgt]
        exact CharTwo.add_eq_zero.mp h1
      rw [goppaPoint_def]
      refine Prod.ext hx_eq.symm ?_
      calc (y / x) / g.eval (y / x) = (y / x) * (1 / g.eval (y / x)) := by ring
        _ = (y / x) * x := by rw [← hx_eq]
        _ = y := div_mul_cancel₀ y hx
  · rintro (⟨rfl, rfl⟩ | ⟨t, ht⟩)
    · ring
    · have hgt : g.eval t ≠ 0 := hroot t
      rw [goppaPoint_def] at ht
      have hx_eq : x = 1 / g.eval t := (congrArg Prod.fst ht).symm
      have hy_eq : y = t / g.eval t := (congrArg Prod.snd ht).symm
      rw [hx_eq, hy_eq]
      have hval : g.coeff 2 * t ^ 2 + g.coeff 1 * t + g.coeff 0 = g.eval t := (hg_eval t).symm
      have hsum0 : g.coeff 2 * t ^ 2 + g.coeff 1 * t + g.coeff 0 + g.eval t = 0 := by
        rw [hval]; exact CharTwo.add_self_eq_zero _
      field_simp [hgt]
      linear_combination hsum0

/-- Every irreducible quadratic `g(X) ∈ F[X]` over a field `F` of characteristic `2` gives an
affine ellipse `goppaConicPoly g` in `AG(2, F)`. -/
theorem isEllipsePoly_goppaConicPoly {F : Type*} [Field F] [CharP F 2]
    {g : Polynomial F} (hirr : Irreducible g) (hdeg : g.natDegree = 2) :
    IsEllipsePoly (goppaConicPoly g) := by
  have hc2 : g.coeff 2 ≠ 0 := by
    have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
    rwa [Polynomial.leadingCoeff, hdeg] at hlc
  have hc0 : g.coeff 0 ≠ 0 := fun h0 ↦ by
    have hroot : g.IsRoot 0 := by
      rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, h0]
    have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr hroot
    rw [Polynomial.degree_eq_natDegree hirr.ne_zero, hdeg] at h1
    norm_num at h1
  have hQ_m : goppaConicPoly g =
      monomial (Finsupp.single 1 2) (g.coeff 2) +
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (g.coeff 1) +
      monomial (Finsupp.single 0 2) (g.coeff 0) +
      monomial (Finsupp.single 0 1) 1 := by
    rw [goppaConicPoly, X_pow_eq_monomial, X_pow_eq_monomial]
    simp only [X, C_mul_monomial, monomial_mul_monomial, mul_one]
  have hcoeffs : (goppaConicPoly g).coeff (Finsupp.single 0 2) = g.coeff 0 ∧
      (goppaConicPoly g).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = g.coeff 1 ∧
      (goppaConicPoly g).coeff (Finsupp.single 1 2) = g.coeff 2 ∧
      (goppaConicPoly g).coeff (Finsupp.single 0 1) = 1 ∧
      (goppaConicPoly g).coeff (Finsupp.single 1 1) = 0 ∧
      (goppaConicPoly g).coeff 0 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hQ_m]
      simp [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, Finsupp.ext_iff,
        Fin.forall_fin_two]
  have hdeg_le : (goppaConicPoly g).totalDegree ≤ 2 := by
    rw [goppaConicPoly_def]
    refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by
          simp [totalDegree_C])
      · rw [mul_assoc]
        exact (totalDegree_mul _ _).trans (by
          simpa [totalDegree_C] using (totalDegree_mul (X 0 : MvPolynomial (Fin 2) F) (X 1)).trans
            (by simp))
    · exact (totalDegree_mul _ _).trans (by
        simp [totalDegree_C])
  have hdeg2 : (goppaConicPoly g).totalDegree = 2 := by
    refine le_antisymm hdeg_le ?_
    calc 2 = (Finsupp.single (0 : Fin 2) 2).sum (fun _ k ↦ k) := by simp
      _ ≤ (goppaConicPoly g).totalDegree :=
        le_totalDegree (mem_support_iff.mpr (by rw [hcoeffs.1]; exact hc0))
  have hdisc : conicDiscriminant (goppaConicPoly g) ≠ 0 := by
    rw [conicDiscriminant_def, hcoeffs.1, hcoeffs.2.1, hcoeffs.2.2.1, hcoeffs.2.2.2.1,
      hcoeffs.2.2.2.2.1, hcoeffs.2.2.2.2.2]
    simpa using hc2
  have hconic : IsAffineConicPoly (goppaConicPoly g) :=
    isAffineConicPoly_iff_conicDiscriminant_ne_zero.mpr ⟨hdeg2, hdisc⟩
  refine isEllipsePoly_iff.mpr ⟨hconic, fun u v huv ↦ ?_⟩
  rw [homogeneousComponent_two (goppaConicPoly g), hcoeffs.1, hcoeffs.2.1, hcoeffs.2.2.1] at huv
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at huv
  by_cases hu : u = 0
  · subst hu
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add] at huv
    exact ⟨rfl, sq_eq_zero_iff.mp ((mul_eq_zero.mp huv).resolve_left hc2)⟩
  · exfalso
    have hrt : g.IsRoot (v / u) := by
      have hg_eq := eq_quad_of_natDegree_two hdeg
      rw [Polynomial.IsRoot.def]
      conv_lhs => rw [hg_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      have huv' : g.coeff 0 * u ^ 2 + g.coeff 1 * u * v + g.coeff 2 * v ^ 2 = 0 := by
        simpa using huv
      have hmul : u ^ 2 * (g.coeff 2 * (v / u) ^ 2 + g.coeff 1 * (v / u) + g.coeff 0) =
          g.coeff 0 * u ^ 2 + g.coeff 1 * u * v + g.coeff 2 * v ^ 2 := by
        field_simp [hu]; ring
      rw [huv'] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hu)
    have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr hrt
    rw [Polynomial.degree_eq_natDegree hirr.ne_zero, hdeg] at h1
    norm_num at h1

/-- **Remark `rem:ellipse` (b)**: over a finite field `F` of characteristic `2`, the binary Goppa
Sidon set `{(0, 0)} ∪ {(1 / g(t), t / g(t)) | t ∈ F}` of an irreducible quadratic `g` is the
image of a standard ellipse `ellipseSet γ` under an invertible affine equivalence in `AG(2, F)`
(and hence is itself a Sidon set of size `q + 1` in `F × F`). -/
theorem exists_affineEquiv_ellipseSet_goppa {F : Type*} [Field F] [Finite F] [CharP F 2]
    {g : Polynomial F} (hirr : Irreducible g) (hdeg : g.natDegree = 2) :
    ∃ (γ : F) (_ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 :
        Polynomial F))
      (φ : (F × F) ≃ᵃ[F] (F × F)),
      insert (0, 0) (Set.range (goppaPoint g)) = φ '' ellipseSet γ ∧
      IsSidonSet (insert (0, 0) (Set.range (goppaPoint g))) := by
  have hE := isEllipsePoly_goppaConicPoly hirr hdeg
  obtain ⟨γ, hγ, φ, _, _, himg, _⟩ := exists_affineEquiv_ellipseSet hE
  rw [conicZeroSet_goppaConicPoly hirr hdeg] at himg
  refine ⟨γ, hγ, φ, himg, ?_⟩
  rw [himg, isSidonSet_image_affineEquiv_iff]
  exact isSidonSet_ellipseSet hγ

/-- **Proposition `pr:completeness`, general `AG(2, F)` form**: for any finite field `F` of
characteristic `2` with `16 ≤ Nat.card F`, any affine ellipse or hyperbola `C = conicZeroSet Q`
with nucleus `N = conicNucleus Q`, and any point `P ∉ C ∪ {N}`, `C ∪ {P}` is not a Sidon set in
`F × F`. -/
theorem conicZeroSet_not_isSidonSet_insert {F : Type*} [Field F] [Finite F] [CharP F 2]
    (h16 : 16 ≤ Nat.card F) {Q : MvPolynomial (Fin 2) F}
    (hQ : IsHyperbolaPoly Q ∨ IsEllipsePoly Q) {p : F × F}
    (hp : p ∉ insert (conicNucleus Q) (conicZeroSet Q)) :
    ¬ IsSidonSet (insert p (conicZeroSet Q)) := by
  let _ : Fintype F := Fintype.ofFinite F
  have h16' : 16 ≤ Fintype.card F := by rwa [← Nat.card_eq_fintype_card]
  rcases hQ with hH | hE
  · obtain ⟨φ, _, hN, himg, _⟩ := exists_affineEquiv_hyperbolaSet hH
    let q := φ.symm p
    have hq : q ∉ insert (0 : F × F) (hyperbolaSet F) := by
      intro hmem
      apply hp
      rw [← hN, himg, ← Set.image_insert_eq]
      exact ⟨q, hmem, φ.apply_symm_apply p⟩
    have hins : insert p (conicZeroSet Q) = φ '' insert q (hyperbolaSet F) := by
      rw [Set.image_insert_eq, ← himg]; simp [q]
    rw [hins, isSidonSet_image_affineEquiv_iff]
    exact hyperbolaSet_not_isSidonSet_insert h16' hq
  · obtain ⟨γ, hγ, φ, _, hN, himg, _⟩ := exists_affineEquiv_ellipseSet hE
    let q := φ.symm p
    have hq : q ∉ insert (0 : F × F) (ellipseSet γ) := by
      intro hmem
      apply hp
      rw [← hN, himg, ← Set.image_insert_eq]
      exact ⟨q, hmem, φ.apply_symm_apply p⟩
    have hins : insert p (conicZeroSet Q) = φ '' insert q (ellipseSet γ) := by
      rw [Set.image_insert_eq, ← himg]; simp [q]
    rw [hins, isSidonSet_image_affineEquiv_iff]
    exact ellipseSet_not_isSidonSet_insert hγ hq

/-- **Theorem 2 (`thm:conics`) (i), general `AG(2, q)` form**: for `q = 2^m` with `4 ≤ m`,
every affine hyperbola (`Even m`) and every affine ellipse (`Odd m`) in `AG(2, q)` is a complete
Sidon set in `F × F`. -/
theorem isCompleteSidonSet_conicZeroSet {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m : ℕ} (hm4 : 4 ≤ m) (hcard : Nat.card F = 2 ^ m) {Q : MvPolynomial (Fin 2) F}
    (hQ : (IsHyperbolaPoly Q ∧ Even m) ∨ (IsEllipsePoly Q ∧ Odd m)) :
    IsCompleteSidonSet (conicZeroSet Q) := by
  let _ : Fintype F := Fintype.ofFinite F
  rcases hQ with ⟨hH, heven⟩ | ⟨hE, hodd⟩
  · obtain ⟨φ, _, _, himg, _⟩ := exists_affineEquiv_hyperbolaSet hH
    rw [himg, isCompleteSidonSet_image_affineEquiv_iff]
    exact isCompleteSidonSet_hyperbolaSet_of_even hm4 hcard heven
  · obtain ⟨γ, hγ, φ, _, _, himg, _⟩ := exists_affineEquiv_ellipseSet hE
    rw [himg, isCompleteSidonSet_image_affineEquiv_iff]
    exact isCompleteSidonSet_ellipseSet_of_odd hcard hodd hγ

/-- **Theorem 2 (`thm:conics`) (ii), general `AG(2, q)` form**: for `q = 2^m` with `4 ≤ m`,
for every affine hyperbola (`Odd m`) and every affine ellipse (`Even m`) in `AG(2, q)` with
nucleus `N = conicNucleus Q`, `C ∪ {N}` is a complete Sidon set in `F × F` (of size `q` or
`q + 2` respectively). -/
theorem isCompleteSidonSet_insert_conicNucleus {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m : ℕ} (hm4 : 4 ≤ m) (hcard : Nat.card F = 2 ^ m) {Q : MvPolynomial (Fin 2) F}
    (hQ : (IsHyperbolaPoly Q ∧ Odd m) ∨ (IsEllipsePoly Q ∧ Even m)) :
    IsCompleteSidonSet (insert (conicNucleus Q) (conicZeroSet Q)) := by
  let _ : Fintype F := Fintype.ofFinite F
  rcases hQ with ⟨hH, hodd⟩ | ⟨hE, heven⟩
  · obtain ⟨φ, _, hN, himg, _⟩ := exists_affineEquiv_hyperbolaSet hH
    rw [← hN, himg, ← Set.image_insert_eq, isCompleteSidonSet_image_affineEquiv_iff]
    exact (isCompleteSidonSet_insert_zero_hyperbolaSet_of_odd hm4 hcard hodd).1
  · obtain ⟨γ, hγ, φ, _, hN, himg, _⟩ := exists_affineEquiv_ellipseSet hE
    rw [← hN, himg, ← Set.image_insert_eq, isCompleteSidonSet_image_affineEquiv_iff]
    exact (isCompleteSidonSet_insert_zero_ellipseSet_of_even hcard heven hγ).1

end FrameInvariantConicSidon

end Papers.arxiv_2212_05887
