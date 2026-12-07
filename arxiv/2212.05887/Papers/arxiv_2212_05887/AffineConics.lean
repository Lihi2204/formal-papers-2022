module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Péter Nagy, "Thin Sidon sets and the
   nonlinearity of vectorial Boolean functions", arXiv:2212.05887v2,
   https://arxiv.org/abs/2212.05887. Copyright © 2022 Gábor Péter Nagy, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Papers.arxiv_2212_05887.SidonNonlinearity
public import TauCeti.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Fin.Two

/-!
# Intrinsic Conic Theory in $AG(2, q)$: Discriminant, Trichotomy, and Nucleus

Formalizes the coordinate-free algebraic theory of general affine conics $C : Q(X, Y) = 0$ in
$AG(2, F)$ over characteristic-two fields (`arXiv:2212.05887v2`, Sections 1 and 5):
* Intrinsic definition of nondegenerate affine conics (`IsAffineConicPoly`) as total-degree-$2$
  absolutely irreducible bivariate polynomials `Q : MvPolynomial (Fin 2) F`, characterized over
  characteristic-$2$ fields by nonvanishing of the Dickson–Pfaffian discriminant
  `conicDiscriminant Q = a * e ^ 2 + b * d * e + c * d ^ 2 + b ^ 2 * f`.
* Intrinsic projective-infinity trichotomy into `IsHyperbolaPoly` ($2$ rational points at infinity),
  `IsParabolaPoly` ($1$ rational point at infinity), and `IsEllipsePoly` ($0$ rational points at
  infinity), intrinsic nucleus `IsConicNucleus` / `conicNucleus`, and proof that every affine
  tangent line to a central conic passes through its nucleus (`tangentLine_mem_conicNucleus`).

## Main declarations

* `Papers.arxiv_2212_05887.isSidonSet_image_affineEquiv_iff`,
  `Papers.arxiv_2212_05887.isCompleteSidonSet_image_affineEquiv_iff`: affine-equivalence
  invariance of Sidon and complete Sidon sets.
* `Papers.arxiv_2212_05887.conicZeroSet`, `Papers.arxiv_2212_05887.conicLevelSet`,
  `Papers.arxiv_2212_05887.conicDiscriminant`, `Papers.arxiv_2212_05887.IsAffineConicPoly`,
  `Papers.arxiv_2212_05887.eq_quadratic_of_totalDegree_le_two`,
  `Papers.arxiv_2212_05887.isAffineConicPoly_iff_conicDiscriminant_ne_zero`: intrinsic conic
  zero/level sets, Dickson–Pfaffian discriminant, and absolute-irreducibility criterion.
* `Papers.arxiv_2212_05887.IsHyperbolaPoly`, `Papers.arxiv_2212_05887.IsParabolaPoly`,
  `Papers.arxiv_2212_05887.IsEllipsePoly`, `Papers.arxiv_2212_05887.IsConicNucleus`,
  `Papers.arxiv_2212_05887.conicNucleus`,
  `Papers.arxiv_2212_05887.isConicNucleus_iff_eq_conicNucleus`,
  `Papers.arxiv_2212_05887.tangentLine_mem_conicNucleus`,
  `Papers.arxiv_2212_05887.isAffineConicPoly_iff_trichotomy`: intrinsic conic classification,
  nucleus uniqueness, and tangent concurrency at the nucleus.

## Source correspondence

* Section 1 & Section 5 conic definitions, projective-infinity trichotomy, and nucleus concurrency
  (`apn_sidon_dist5.tex`, lines 146–147, 339–354): `IsAffineConicPoly`, `IsHyperbolaPoly`,
  `IsParabolaPoly`, `IsEllipsePoly`, `IsConicNucleus`, `conicNucleus`,
  `isConicNucleus_iff_eq_conicNucleus`, `tangentLine_mem_conicNucleus`,
  `isAffineConicPoly_iff_trichotomy`.

## Formalization Notes

None (normal-form reductions, cyclic-stabilizer level-set clarification witness, and frame-invariant
conic Sidon theorems live in `Papers.arxiv_2212_05887.AffineConicNormalForms`).
-/

public section

namespace Papers.arxiv_2212_05887

open scoped Affine
open Function MvPolynomial

/-! ### Affine equivalence invariance of Sidon and complete Sidon sets -/

section AffineSidonInvariance

variable {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

private lemma affineEquiv_apply_eq_linear_add (φ : V ≃ᵃ[k] V) (x : V) :
    φ x = φ.linear x + φ 0 := by
  simpa [vadd_eq_add] using φ.map_vadd 0 x

/-- `IsSidonSet` is preserved and reflected by any `k`-affine equivalence `φ : V ≃ᵃ[k] V`. -/
@[simp]
theorem isSidonSet_image_affineEquiv_iff (φ : V ≃ᵃ[k] V) (S : Set V) :
    IsSidonSet (φ '' S) ↔ IsSidonSet S := by
  have hsum_eq : ∀ x y z w : V, φ x + φ y = φ z + φ w ↔ x + y = z + w := fun x y z w ↦ by
    rw [affineEquiv_apply_eq_linear_add φ x, affineEquiv_apply_eq_linear_add φ y,
      affineEquiv_apply_eq_linear_add φ z, affineEquiv_apply_eq_linear_add φ w]
    have h1 : (φ.linear x + φ 0) + (φ.linear y + φ 0) = φ.linear (x + y) + (φ 0 + φ 0) := by
      rw [map_add]; abel
    have h2 : (φ.linear z + φ 0) + (φ.linear w + φ 0) = φ.linear (z + w) + (φ 0 + φ 0) := by
      rw [map_add]; abel
    rw [h1, h2, add_right_cancel_iff]
    exact φ.linear.injective.eq_iff
  have hcard_eq : ∀ x y z w : V,
      ({φ x, φ y, φ z, φ w} : Set V).ncard = ({x, y, z, w} : Set V).ncard := fun x y z w ↦ by
    have himg : ({φ x, φ y, φ z, φ w} : Set V) = φ '' ({x, y, z, w} : Set V) := by
      simp [Set.image_insert_eq]
    rw [himg, Set.ncard_image_of_injective _ φ.injective]
  constructor
  · rw [isSidonSet_def, isSidonSet_def]
    intro hφ x hx y hy z hz w hw hcard hsum
    exact hφ (Set.mem_image_of_mem φ hx) (Set.mem_image_of_mem φ hy)
      (Set.mem_image_of_mem φ hz) (Set.mem_image_of_mem φ hw)
      (by rwa [hcard_eq]) ((hsum_eq x y z w).mpr hsum)
  · rw [isSidonSet_def, isSidonSet_def]
    rintro hS _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hcard hsum
    exact hS hx hy hz hw (by rwa [← hcard_eq]) ((hsum_eq x y z w).mp hsum)

/-- `IsCompleteSidonSet` is preserved and reflected by any `k`-affine equivalence
`φ : V ≃ᵃ[k] V`. -/
@[simp]
theorem isCompleteSidonSet_image_affineEquiv_iff (φ : V ≃ᵃ[k] V) (S : Set V) :
    IsCompleteSidonSet (φ '' S) ↔ IsCompleteSidonSet S := by
  rw [isCompleteSidonSet_iff, isCompleteSidonSet_iff]
  constructor
  · rintro ⟨hS, hmax⟩
    refine ⟨(isSidonSet_image_affineEquiv_iff φ S).mp hS, fun a ha hains ↦ ?_⟩
    have ha' : φ a ∉ φ '' S := fun ⟨b, hb, hba⟩ ↦ ha (φ.injective hba ▸ hb)
    have himg : insert (φ a) (φ '' S) = φ '' (insert a S) := (Set.image_insert_eq).symm
    exact hmax (φ a) ha' (himg ▸ (isSidonSet_image_affineEquiv_iff φ (insert a S)).mpr hains)
  · rintro ⟨hS, hmax⟩
    refine ⟨(isSidonSet_image_affineEquiv_iff φ S).mpr hS, fun b hb hbins ↦ ?_⟩
    let a := φ.symm b
    have ha : a ∉ S := fun haS ↦ hb ⟨a, haS, by simp [a]⟩
    have himg : φ '' (insert a S) = insert b (φ '' S) := by
      rw [Set.image_insert_eq]; simp [a]
    exact hmax a ha ((isSidonSet_image_affineEquiv_iff φ (insert a S)).mp (himg ▸ hbins))

end AffineSidonInvariance

/-! ### Degree-two bivariate polynomials, discriminant, and absolute irreducibility -/

section QuadraticPolyAPI

/-- The affine zero locus `{(x, y) ∈ F × F | Q(x, y) = 0}` of `Q : MvPolynomial (Fin 2) F`. -/
def conicZeroSet {F : Type*} [CommSemiring F] (Q : MvPolynomial (Fin 2) F) : Set (F × F) :=
  {p : F × F | aeval ![p.1, p.2] Q = 0}

/-- Definitional unfolding of `conicZeroSet`. -/
theorem conicZeroSet_def {F : Type*} [CommSemiring F] (Q : MvPolynomial (Fin 2) F) :
    conicZeroSet Q = {p : F × F | aeval ![p.1, p.2] Q = 0} := by rfl

@[simp, grind =]
theorem mem_conicZeroSet_iff {F : Type*} [CommSemiring F] {Q : MvPolynomial (Fin 2) F}
    {p : F × F} :
    p ∈ conicZeroSet Q ↔ aeval ![p.1, p.2] Q = 0 := Iff.rfl

/-- The affine level set `D_s = {(x, y) ∈ F × F | Q(x, y) = s}` of `Q : MvPolynomial (Fin 2) F`. -/
def conicLevelSet {F : Type*} [CommSemiring F] (Q : MvPolynomial (Fin 2) F) (s : F) :
    Set (F × F) :=
  {p : F × F | aeval ![p.1, p.2] Q = s}

/-- Definitional unfolding of `conicLevelSet`. -/
theorem conicLevelSet_def {F : Type*} [CommSemiring F] (Q : MvPolynomial (Fin 2) F) (s : F) :
    conicLevelSet Q s = {p : F × F | aeval ![p.1, p.2] Q = s} := by rfl

@[simp, grind =]
theorem mem_conicLevelSet_iff {F : Type*} [CommSemiring F] {Q : MvPolynomial (Fin 2) F}
    {s : F} {p : F × F} :
    p ∈ conicLevelSet Q s ↔ aeval ![p.1, p.2] Q = s := Iff.rfl

/-- Dickson–Pfaffian discriminant `a e^2 + b d e + c d^2 + b^2 f` of
`Q(X, Y) = a X^2 + b X Y + c Y^2 + d X + e Y + f` in `MvPolynomial (Fin 2) F`. -/
noncomputable def conicDiscriminant {F : Type*} [CommSemiring F]
    (Q : MvPolynomial (Fin 2) F) : F :=
  let a := Q.coeff (Finsupp.single 0 2)
  let b := Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let c := Q.coeff (Finsupp.single 1 2)
  let d := Q.coeff (Finsupp.single 0 1)
  let e := Q.coeff (Finsupp.single 1 1)
  let f := Q.coeff 0
  a * e ^ 2 + b * d * e + c * d ^ 2 + b ^ 2 * f

/-- Definitional unfolding of `conicDiscriminant`. -/
theorem conicDiscriminant_def {F : Type*} [CommSemiring F] (Q : MvPolynomial (Fin 2) F) :
    conicDiscriminant Q =
      Q.coeff (Finsupp.single 0 2) * Q.coeff (Finsupp.single 1 1) ^ 2 +
      Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) *
        Q.coeff (Finsupp.single 0 1) * Q.coeff (Finsupp.single 1 1) +
      Q.coeff (Finsupp.single 1 2) * Q.coeff (Finsupp.single 0 1) ^ 2 +
      Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ^ 2 * Q.coeff 0 := by rfl

/-- A bivariate polynomial `Q : MvPolynomial (Fin 2) F` defines an affine conic in `AG(2, F)` if it
has total degree `2` and is absolutely irreducible (geometrically irreducible over `F`). -/
def IsAffineConicPoly {F : Type*} [Field F] (Q : MvPolynomial (Fin 2) F) : Prop :=
  Q.totalDegree = 2 ∧ Q.IsAbsolutelyIrreducible

/-- Definitional unfolding of `IsAffineConicPoly`. -/
theorem isAffineConicPoly_def {F : Type*} [Field F] (Q : MvPolynomial (Fin 2) F) :
    IsAffineConicPoly Q = (Q.totalDegree = 2 ∧ Q.IsAbsolutelyIrreducible) := by rfl

@[grind =]
theorem isAffineConicPoly_iff {F : Type*} [Field F] {Q : MvPolynomial (Fin 2) F} :
    IsAffineConicPoly Q ↔ Q.totalDegree = 2 ∧ Q.IsAbsolutelyIrreducible := Iff.rfl

private lemma fin2_finsupp_eq_of_vals (s : Fin 2 →₀ ℕ) :
    s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
  ext i; fin_cases i <;> simp

/-- Coefficient extraction for an explicit bivariate quadratic polynomial
`C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f`. -/
theorem coeff_quad_build {R : Type*} [CommSemiring R] (a b c d e f : R) :
    let P : MvPolynomial (Fin 2) R :=
      C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f
    P.coeff (Finsupp.single 0 2) = a ∧
    P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = b ∧
    P.coeff (Finsupp.single 1 2) = c ∧
    P.coeff (Finsupp.single 0 1) = d ∧
    P.coeff (Finsupp.single 1 1) = e ∧
    P.coeff 0 = f ∧
    (∀ s : Fin 2 →₀ ℕ, 2 < s 0 + s 1 → P.coeff s = 0) := by
  dsimp only
  have hterm : ∀ (r : R) (i j : ℕ) (s : Fin 2 →₀ ℕ),
      (C r * X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) R).coeff s =
        if i = s 0 ∧ j = s 1 then r else 0 := fun r i j s ↦ by
    rw [mul_assoc, coeff_C_mul]
    conv_lhs => rw [fin2_finsupp_eq_of_vals s, coeff_X_zero_pow_mul_X_one_pow]
    split_ifs <;> simp
  have hexpr : C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f =
      (C a * X 0 ^ 2 * X 1 ^ 0 + C b * X 0 ^ 1 * X 1 ^ 1 + C c * X 0 ^ 0 * X 1 ^ 2 +
        C d * X 0 ^ 1 * X 1 ^ 0 + C e * X 0 ^ 0 * X 1 ^ 1 +
        C f * X 0 ^ 0 * X 1 ^ 0 : MvPolynomial (Fin 2) R) := by ring
  rw [hexpr]
  have heval_s : ∀ s : Fin 2 →₀ ℕ,
      (C a * X 0 ^ 2 * X 1 ^ 0 + C b * X 0 ^ 1 * X 1 ^ 1 + C c * X 0 ^ 0 * X 1 ^ 2 +
        C d * X 0 ^ 1 * X 1 ^ 0 + C e * X 0 ^ 0 * X 1 ^ 1 +
        C f * X 0 ^ 0 * X 1 ^ 0 : MvPolynomial (Fin 2) R).coeff s =
      (if 2 = s 0 ∧ 0 = s 1 then a else 0) +
      (if 1 = s 0 ∧ 1 = s 1 then b else 0) +
      (if 0 = s 0 ∧ 2 = s 1 then c else 0) +
      (if 1 = s 0 ∧ 0 = s 1 then d else 0) +
      (if 0 = s 0 ∧ 1 = s 1 then e else 0) +
      (if 0 = s 0 ∧ 0 = s 1 then f else 0) := fun s ↦ by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hterm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heval_s]; simp
  · rw [heval_s]; simp
  · rw [heval_s]; simp
  · rw [heval_s]; simp
  · rw [heval_s]; simp
  · rw [heval_s]; simp
  · intro s hs; rw [heval_s]
    have h1 : ¬ (2 = s 0 ∧ 0 = s 1) := by omega
    have h2 : ¬ (1 = s 0 ∧ 1 = s 1) := by omega
    have h3 : ¬ (0 = s 0 ∧ 2 = s 1) := by omega
    have h4 : ¬ (1 = s 0 ∧ 0 = s 1) := by omega
    have h5 : ¬ (0 = s 0 ∧ 1 = s 1) := by omega
    have h6 : ¬ (0 = s 0 ∧ 0 = s 1) := by omega
    simp [h1, h2, h3, h4, h5, h6]

/-- Canonical six-term expansion of any bivariate polynomial `Q` of total degree at most `2`. -/
theorem eq_quadratic_of_totalDegree_le_two {R : Type*} [CommSemiring R]
    {Q : MvPolynomial (Fin 2) R} (hdeg : Q.totalDegree ≤ 2) :
    Q = C (Q.coeff (Finsupp.single 0 2)) * X 0 ^ 2 +
        C (Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * X 0 * X 1 +
        C (Q.coeff (Finsupp.single 1 2)) * X 1 ^ 2 +
        C (Q.coeff (Finsupp.single 0 1)) * X 0 +
        C (Q.coeff (Finsupp.single 1 1)) * X 1 +
        C (Q.coeff 0) := by
  have hc := coeff_quad_build
    (Q.coeff (Finsupp.single 0 2))
    (Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1))
    (Q.coeff (Finsupp.single 1 2))
    (Q.coeff (Finsupp.single 0 1))
    (Q.coeff (Finsupp.single 1 1))
    (Q.coeff 0)
  ext s
  by_cases hle : s 0 + s 1 ≤ 2
  · have hs0 : s 0 ≤ 2 := by omega
    have hs1 : s 1 ≤ 2 := by omega
    have heq := fin2_finsupp_eq_of_vals s
    interval_cases h0 : s 0 <;> interval_cases h1 : s 1
    · have hs : s = 0 := by rw [heq]; simp
      rw [hs, hc.2.2.2.2.2.1]
    · have hs : s = Finsupp.single 1 1 := by rw [heq]; simp
      rw [hs, hc.2.2.2.2.1]
    · have hs : s = Finsupp.single 1 2 := by rw [heq]; simp
      rw [hs, hc.2.2.1]
    · have hs : s = Finsupp.single 0 1 := by rw [heq]; simp
      rw [hs, hc.2.2.2.1]
    · have hs : s = Finsupp.single 0 1 + Finsupp.single 1 1 := heq
      rw [hs, hc.2.1]
    · omega
    · have hs : s = Finsupp.single 0 2 := by rw [heq]; simp
      rw [hs, hc.1]
    · omega
    · omega
  · have hgt : 2 < s 0 + s 1 := by omega
    have hQ0 : Q.coeff s = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      have hsum : s.sum (fun _ k ↦ k) = s 0 + s 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      change Q.totalDegree < s.sum (fun _ k ↦ k)
      omega
    rw [hQ0, hc.2.2.2.2.2.2 s hgt]

/-- Evaluation of any bivariate polynomial `Q` of total degree at most `2` in terms of its six
coefficients. -/
theorem aeval_quadratic_of_totalDegree_le_two {R : Type*} [CommSemiring R]
    {Q : MvPolynomial (Fin 2) R} (hdeg : Q.totalDegree ≤ 2) (x y : R) :
    aeval ![x, y] Q =
      Q.coeff (Finsupp.single 0 2) * x ^ 2 +
      Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * x * y +
      Q.coeff (Finsupp.single 1 2) * y ^ 2 +
      Q.coeff (Finsupp.single 0 1) * x +
      Q.coeff (Finsupp.single 1 1) * y +
      Q.coeff 0 := by
  conv_lhs => rw [eq_quadratic_of_totalDegree_le_two hdeg]
  simp

/-- Any explicit six-term bivariate quadratic polynomial has total degree at most `2`. -/
theorem totalDegree_quad_build_le_two {R : Type*} [CommSemiring R] (a b c d e f : R) :
    (C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 +
      C d * X 0 + C e * X 1 + C f : MvPolynomial (Fin 2) R).totalDegree ≤ 2 := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  have hne : (C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 +
      C d * X 0 + C e * X 1 + C f : MvPolynomial (Fin 2) R).coeff s ≠ 0 := mem_support_iff.mp hs
  have hsum : s.sum (fun _ k ↦ k) = s 0 + s 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  rw [hsum]
  by_contra! hgt
  exact hne ((coeff_quad_build a b c d e f).2.2.2.2.2.2 s hgt)

/-- A bivariate polynomial of total degree at most `2` has total degree `2` if and only if at least
one of its degree-`2` coefficients is nonzero. -/
theorem totalDegree_eq_two_iff_of_le_two {R : Type*} [CommSemiring R]
    {Q : MvPolynomial (Fin 2) R} (hdeg : Q.totalDegree ≤ 2) :
    Q.totalDegree = 2 ↔
      Q.coeff (Finsupp.single 0 2) ≠ 0 ∨
      Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ≠ 0 ∨
      Q.coeff (Finsupp.single 1 2) ≠ 0 := by
  classical
  constructor
  · intro h2
    have hne0 : Q ≠ 0 := fun h0 ↦ by simp [h0] at h2
    obtain ⟨s, hs, hsum⟩ := exists_mem_support_add_eq_totalDegree hne0
    rw [h2] at hsum
    have hcs : Q.coeff s ≠ 0 := mem_support_iff.mp hs
    have hs0 : s 0 ≤ 2 := by omega
    have heq := fin2_finsupp_eq_of_vals s
    interval_cases h0 : s 0
    · have h1 : s 1 = 2 := by omega
      exact Or.inr (Or.inr (by rwa [heq, h1, Finsupp.single_zero, zero_add] at hcs))
    · have h1 : s 1 = 1 := by omega
      exact Or.inr (Or.inl (by rwa [heq, h1] at hcs))
    · have h1 : s 1 = 0 := by omega
      exact Or.inl (by rwa [heq, h1, Finsupp.single_zero, add_zero] at hcs)
  · intro hor
    refine le_antisymm hdeg ?_
    rcases hor with ha | hb | hc
    · calc 2 = (Finsupp.single (0 : Fin 2) 2).sum (fun _ k ↦ k) := by simp
        _ ≤ Q.totalDegree := le_totalDegree (mem_support_iff.mpr ha)
    · calc 2 = (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).sum (fun _ k ↦ k) := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp
        _ ≤ Q.totalDegree := le_totalDegree (mem_support_iff.mpr hb)
    · calc 2 = (Finsupp.single (1 : Fin 2) 2).sum (fun _ k ↦ k) := by simp
        _ ≤ Q.totalDegree := le_totalDegree (mem_support_iff.mpr hc)

/-- Degree-`2` homogeneous component of any bivariate polynomial `Q : MvPolynomial (Fin 2) R`. -/
theorem homogeneousComponent_two {R : Type*} [CommRing R]
    (Q : MvPolynomial (Fin 2) R) :
    homogeneousComponent 2 Q =
      C (Q.coeff (Finsupp.single 0 2)) * X 0 ^ 2 +
      C (Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * X 0 * X 1 +
      C (Q.coeff (Finsupp.single 1 2)) * X 1 ^ 2 := by
  ext s
  rw [coeff_homogeneousComponent]
  have hc := coeff_quad_build
    (Q.coeff (Finsupp.single 0 2))
    (Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1))
    (Q.coeff (Finsupp.single 1 2)) 0 0 0
  have hrhs_eq :
      (C (Q.coeff (Finsupp.single 0 2)) * X 0 ^ 2 +
        C (Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * X 0 * X 1 +
        C (Q.coeff (Finsupp.single 1 2)) * X 1 ^ 2 : MvPolynomial (Fin 2) R) =
      C (Q.coeff (Finsupp.single 0 2)) * X 0 ^ 2 +
        C (Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * X 0 * X 1 +
        C (Q.coeff (Finsupp.single 1 2)) * X 1 ^ 2 + C 0 * X 0 + C 0 * X 1 + C 0 := by simp
  rw [hrhs_eq]
  have hdeg_s : s.degree = s 0 + s 1 := by
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Fin.sum_univ_two]
    simp
  rw [hdeg_s]
  have heq := fin2_finsupp_eq_of_vals s
  by_cases hs2 : s 0 + s 1 = 2
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hs2).elim]
    have hs0 : s 0 ≤ 2 := by omega
    interval_cases h0 : s 0
    · have h1 : s 1 = 2 := by omega
      have hs : s = Finsupp.single 1 2 := by rw [heq, h1]; simp
      rw [hs, hc.2.2.1]
    · have h1 : s 1 = 1 := by omega
      have hs : s = Finsupp.single 0 1 + Finsupp.single 1 1 := by rw [heq, h1]
      rw [hs, hc.2.1]
    · have h1 : s 1 = 0 := by omega
      have hs : s = Finsupp.single 0 2 := by rw [heq, h1]; simp
      rw [hs, hc.1]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hs2 h).elim]
    by_cases hgt : 2 < s 0 + s 1
    · exact (hc.2.2.2.2.2.2 s hgt).symm
    · have hs0 : s 0 ≤ 1 := by omega
      have hs1 : s 1 ≤ 1 := by omega
      interval_cases h0 : s 0 <;> interval_cases h1 : s 1
      · have hs : s = 0 := by rw [heq]; simp
        rw [hs, hc.2.2.2.2.2.1]
      · have hs : s = Finsupp.single 1 1 := by rw [heq]; simp
        rw [hs, hc.2.2.2.2.1]
      · have hs : s = Finsupp.single 0 1 := by rw [heq]; simp
        rw [hs, hc.2.2.2.1]
      · omega

private lemma pderiv_quadratic_char_two {F : Type*} [CommRing F] [CharP F 2]
    {Q : MvPolynomial (Fin 2) F} (hdeg : Q.totalDegree ≤ 2) :
    pderiv 0 Q = C (Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * X 1 +
        C (Q.coeff (Finsupp.single 0 1)) ∧
    pderiv 1 Q = C (Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) * X 0 +
        C (Q.coeff (Finsupp.single 1 1)) := by
  have h2 : (2 : MvPolynomial (Fin 2) F) = 0 := by
    have hC2 : C (2 : F) = (2 : MvPolynomial (Fin 2) F) := map_ofNat C 2
    have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
    rw [← hC2, h2F, map_zero]
  have hQ := eq_quadratic_of_totalDegree_le_two hdeg
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  constructor
  · conv_lhs => rw [hQ]
    simp only [map_add, Derivation.leibniz, pderiv_C, zero_mul, add_zero, pderiv_pow,
      pderiv_X_self, pderiv_X_of_ne h01.symm, mul_zero, mul_one, Nat.cast_ofNat, h2]
    ring
  · conv_lhs => rw [hQ]
    simp only [map_add, Derivation.leibniz, pderiv_C, zero_mul, add_zero, pderiv_pow,
      pderiv_X_self, pderiv_X_of_ne h01, mul_zero, mul_one, Nat.cast_ofNat, h2]
    ring

private lemma totalDegree_linear_fin2 {K : Type*} [Field K] {u v w : K} (huv : u ≠ 0 ∨ v ≠ 0) :
    (C u * X 0 + C v * X 1 + C w : MvPolynomial (Fin 2) K).totalDegree = 1 := by
  classical
  let L : MvPolynomial (Fin 2) K := C u * X 0 + C v * X 1 + C w
  have hc := coeff_quad_build 0 0 0 u v w
  have hL_eq : L = C 0 * X 0 ^ 2 + C 0 * X 0 * X 1 + C 0 * X 1 ^ 2 +
      C u * X 0 + C v * X 1 + C w := by simp [L]
  refine le_antisymm ?_ ?_
  · rw [totalDegree]
    refine Finset.sup_le fun s hs ↦ ?_
    have hne : L.coeff s ≠ 0 := mem_support_iff.mp hs
    rw [hL_eq] at hne
    have hsum : s.sum (fun _ k ↦ k) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    rw [hsum]
    by_contra! hgt
    by_cases hgt2 : 2 < s 0 + s 1
    · exact hne (hc.2.2.2.2.2.2 s hgt2)
    · have hs2 : s 0 + s 1 = 2 := by omega
      have hs0 : s 0 ≤ 2 := by omega
      have heq := fin2_finsupp_eq_of_vals s
      interval_cases h0 : s 0
      · have h1 : s 1 = 2 := by omega
        rw [heq, h1, Finsupp.single_zero, zero_add, hc.2.2.1] at hne; exact hne rfl
      · have h1 : s 1 = 1 := by omega
        rw [heq, h1, hc.2.1] at hne; exact hne rfl
      · have h1 : s 1 = 0 := by omega
        rw [heq, h1, Finsupp.single_zero, add_zero, hc.1] at hne; exact hne rfl
  · rcases huv with hu | hv
    · have hmem : Finsupp.single 0 1 ∈ L.support := by
        rw [mem_support_iff, hL_eq, hc.2.2.2.1]; exact hu
      calc 1 = (Finsupp.single (0 : Fin 2) 1).sum (fun _ k ↦ k) := by simp
        _ ≤ L.totalDegree := le_totalDegree hmem
    · have hmem : Finsupp.single 1 1 ∈ L.support := by
        rw [mem_support_iff, hL_eq, hc.2.2.2.2.1]; exact hv
      calc 1 = (Finsupp.single (1 : Fin 2) 1).sum (fun _ k ↦ k) := by simp
        _ ≤ L.totalDegree := le_totalDegree hmem

private lemma totalDegree_eq_zero_of_isUnit_mv {K : Type*} [Field K]
    {p : MvPolynomial (Fin 2) K} (hu : IsUnit p) : p.totalDegree = 0 := by
  obtain ⟨u, rfl⟩ := hu
  have hmul : (u : MvPolynomial (Fin 2) K).totalDegree +
      ((u⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K).totalDegree = 0 := by
    have h1 := MvPolynomial.totalDegree_mul_of_isDomain (f := (u : MvPolynomial (Fin 2) K))
      (g := ((u⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K)) u.ne_zero u⁻¹.ne_zero
    rw [Units.mul_inv, totalDegree_one] at h1
    exact h1.symm
  omega

private lemma not_irreducible_mul_linear_fin2 {K : Type*} [Field K]
    {u₁ v₁ w₁ u₂ v₂ w₂ : K} (h1 : u₁ ≠ 0 ∨ v₁ ≠ 0) (h2 : u₂ ≠ 0 ∨ v₂ ≠ 0) :
    ¬ Irreducible ((C u₁ * X 0 + C v₁ * X 1 + C w₁) *
        (C u₂ * X 0 + C v₂ * X 1 + C w₂) : MvPolynomial (Fin 2) K) := by
  set L₁ : MvPolynomial (Fin 2) K := C u₁ * X 0 + C v₁ * X 1 + C w₁
  set L₂ : MvPolynomial (Fin 2) K := C u₂ * X 0 + C v₂ * X 1 + C w₂
  have hd1 : L₁.totalDegree = 1 := totalDegree_linear_fin2 h1
  have hd2 : L₂.totalDegree = 1 := totalDegree_linear_fin2 h2
  intro hirr
  rcases hirr.isUnit_or_isUnit rfl with hu1 | hu2
  · have := totalDegree_eq_zero_of_isUnit_mv hu1; omega
  · have := totalDegree_eq_zero_of_isUnit_mv hu2; omega

private lemma algClosed_exists_sq_eq {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (x : Ω) :
    ∃ s : Ω, s ^ 2 = x := by
  let p : Polynomial Ω := Polynomial.X ^ 2 - Polynomial.C x
  have hdeg : p.degree = 2 := by dsimp only [p]; compute_degree!
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root p (by rw [hdeg]; decide)
  refine ⟨s, sub_eq_zero.mp ?_⟩
  simpa [p, Polynomial.IsRoot.def] using hs

private lemma algClosed_exists_quad_root {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    {a : Ω} (ha : a ≠ 0) (b c : Ω) :
    ∃ r : Ω, a * r ^ 2 + b * r + c = 0 := by
  let p : Polynomial Ω := Polynomial.C a * Polynomial.X ^ 2 +
    Polynomial.C b * Polynomial.X + Polynomial.C c
  have hdeg : p.degree = 2 := by dsimp only [p]; compute_degree!
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by rw [hdeg]; decide)
  exact ⟨r, by simpa [p, Polynomial.IsRoot.def] using hr⟩

/-- Over any field `F` of characteristic `2`, a bivariate polynomial `Q : MvPolynomial (Fin 2) F`
satisfies `IsAffineConicPoly Q` (`Q.totalDegree = 2 ∧ Q.IsAbsolutelyIrreducible`) if and only if
`Q.totalDegree = 2` and `conicDiscriminant Q ≠ 0`. -/
theorem isAffineConicPoly_iff_conicDiscriminant_ne_zero {F : Type*} [Field F] [CharP F 2]
    {Q : MvPolynomial (Fin 2) F} :
    IsAffineConicPoly Q ↔ Q.totalDegree = 2 ∧ conicDiscriminant Q ≠ 0 := by
  rw [isAffineConicPoly_iff]
  refine ⟨fun ⟨hdeg2, habs⟩ ↦ ⟨hdeg2, ?_⟩, fun ⟨hdeg2, hdisc⟩ ↦ ⟨hdeg2, ?_⟩⟩
  · -- Converse: if `conicDiscriminant Q = 0`, factor `Q` over `AlgebraicClosure F` into two lines.
    intro hdisc0
    let Ω := AlgebraicClosure F
    let ι : F →+* Ω := algebraMap F Ω
    let _ : CharP Ω 2 := charP_of_injective_algebraMap ι.injective 2
    have h2Ω : (2 : Ω) = 0 := CharP.cast_eq_zero Ω 2
    set a := ι (Q.coeff (Finsupp.single 0 2))
    set b := ι (Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1))
    set c := ι (Q.coeff (Finsupp.single 1 2))
    set d := ι (Q.coeff (Finsupp.single 0 1))
    set e := ι (Q.coeff (Finsupp.single 1 1))
    set f := ι (Q.coeff 0)
    have hQ_map : Q.map ι = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 +
        C d * X 0 + C e * X 1 + C f := by
      conv_lhs => rw [eq_quadratic_of_totalDegree_le_two hdeg2.le]
      simp [a, b, c, d, e, f]
    have habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
      rcases (totalDegree_eq_two_iff_of_le_two hdeg2.le).mp hdeg2 with ha | hb | hc
      · exact Or.inl ((map_ne_zero ι).mpr ha)
      · exact Or.inr (Or.inl ((map_ne_zero ι).mpr hb))
      · exact Or.inr (Or.inr ((map_ne_zero ι).mpr hc))
    have hΔ : a * e ^ 2 + b * d * e + c * d ^ 2 + b ^ 2 * f = 0 := by
      have := congrArg ι hdisc0
      simpa [conicDiscriminant_def, a, b, c, d, e, f] using this
    have hirr : Irreducible (Q.map ι) := habs.irreducible_map Ω
    have h2P : (2 : MvPolynomial (Fin 2) Ω) = 0 := by
      have hC2 : C (2 : Ω) = (2 : MvPolynomial (Fin 2) Ω) := map_ofNat C 2
      rw [← hC2, h2Ω, map_zero]
    by_cases hb0 : b = 0
    · have hΔ0 : a * e ^ 2 + c * d ^ 2 = 0 := by simpa [hb0] using hΔ
      have hac : a ≠ 0 ∨ c ≠ 0 := by
        rcases habc with ha | hb | hc
        · exact Or.inl ha
        · exact (hb hb0).elim
        · exact Or.inr hc
      obtain ⟨α, hα⟩ := algClosed_exists_sq_eq a
      obtain ⟨γ, hγ⟩ := algClosed_exists_sq_eq c
      have hαγ : α ≠ 0 ∨ γ ≠ 0 := by
        rcases hac with ha | hc
        · exact Or.inl (fun h ↦ ha (by rw [← hα, h, zero_pow (by decide)]))
        · exact Or.inr (fun h ↦ hc (by rw [← hγ, h, zero_pow (by decide)]))
      have hlin_rel : α * e + γ * d = 0 := by
        apply sq_eq_zero_iff.mp
        calc (α * e + γ * d) ^ 2 = α ^ 2 * e ^ 2 + γ ^ 2 * d ^ 2 + 2 * (α * e * γ * d) := by ring
          _ = a * e ^ 2 + c * d ^ 2 := by rw [hα, hγ, h2Ω, zero_mul, add_zero]
          _ = 0 := hΔ0
      by_cases hα0 : α = 0
      · have hγ0 : γ ≠ 0 := hαγ.resolve_left (not_not.mpr hα0)
        have hd0 : d = 0 :=
          (mul_eq_zero.mp (by simpa [hα0] using hlin_rel)).resolve_left hγ0
        obtain ⟨r, hr⟩ := algClosed_exists_quad_root (a := 1) one_ne_zero (e * γ⁻¹) f
        have hfac : Q.map ι = (C 0 * X 0 + C γ * X 1 + C r) *
            (C 0 * X 0 + C γ * X 1 + C (r + e * γ⁻¹)) := by
          rw [hQ_map, hb0, show a = 0 by simpa [hα0] using hα.symm, ← hγ, hd0]
          have hr' : C (r * (r + e * γ⁻¹)) = (C f : MvPolynomial (Fin 2) Ω) := by
            congr 1; apply CharTwo.add_eq_zero.mp
            calc r * (r + e * γ⁻¹) + f = 1 * r ^ 2 + (e * γ⁻¹) * r + f := by ring
              _ = 0 := hr
          calc (C 0 : MvPolynomial (Fin 2) Ω) * X 0 ^ 2 + C 0 * X 0 * X 1 + C (γ ^ 2) * X 1 ^ 2 +
                C 0 * X 0 + C e * X 1 + C f
              = C (γ ^ 2) * X 1 ^ 2 + C (e * γ⁻¹ * γ) * X 1 + C (r * (r + e * γ⁻¹)) := by
                rw [inv_mul_cancel_right₀ hγ0 e, ← hr']; simp
            _ = (C 0 * X 0 + C γ * X 1 + C r) * (C 0 * X 0 + C γ * X 1 + C (r + e * γ⁻¹)) -
                2 * (C γ * C r * X 1) := by simp only [C_add, C_mul, C_pow, C_0]; ring
            _ = (C 0 * X 0 + C γ * X 1 + C r) * (C 0 * X 0 + C γ * X 1 + C (r + e * γ⁻¹)) := by
                rw [h2P, zero_mul, sub_zero]
        exact not_irreducible_mul_linear_fin2 (Or.inr hγ0) (Or.inr hγ0) (hfac ▸ hirr)
      · have he_eq : e = d * α⁻¹ * γ := by
          have h1 : α * e = γ * d := CharTwo.add_eq_zero.mp hlin_rel
          calc e = α⁻¹ * (α * e) := (inv_mul_cancel_left₀ hα0 e).symm
            _ = α⁻¹ * (γ * d) := by rw [h1]
            _ = d * α⁻¹ * γ := by ring
        obtain ⟨r, hr⟩ := algClosed_exists_quad_root (a := 1) one_ne_zero (d * α⁻¹) f
        have hfac : Q.map ι = (C α * X 0 + C γ * X 1 + C r) *
            (C α * X 0 + C γ * X 1 + C (r + d * α⁻¹)) := by
          rw [hQ_map, hb0, ← hα, ← hγ, he_eq]
          have hr' : C (r * (r + d * α⁻¹)) = (C f : MvPolynomial (Fin 2) Ω) := by
            congr 1; apply CharTwo.add_eq_zero.mp
            calc r * (r + d * α⁻¹) + f = 1 * r ^ 2 + (d * α⁻¹) * r + f := by ring
              _ = 0 := hr
          calc (C (α ^ 2) : MvPolynomial (Fin 2) Ω) * X 0 ^ 2 + C 0 * X 0 * X 1 +
                C (γ ^ 2) * X 1 ^ 2 + C d * X 0 + C (d * α⁻¹ * γ) * X 1 + C f
              = C (α ^ 2) * X 0 ^ 2 + C (γ ^ 2) * X 1 ^ 2 +
                C (d * α⁻¹ * α) * X 0 + C (d * α⁻¹ * γ) * X 1 +
                C (r * (r + d * α⁻¹)) := by rw [inv_mul_cancel_right₀ hα0 d, ← hr']; simp
            _ = (C α * X 0 + C γ * X 1 + C r) * (C α * X 0 + C γ * X 1 + C (r + d * α⁻¹)) -
                2 * (C α * C γ * X 0 * X 1 + C α * C r * X 0 + C γ * C r * X 1) := by
                simp only [C_add, C_mul, C_pow]; ring
            _ = (C α * X 0 + C γ * X 1 + C r) * (C α * X 0 + C γ * X 1 + C (r + d * α⁻¹)) := by
                rw [h2P, zero_mul, sub_zero]
        exact not_irreducible_mul_linear_fin2 hαγ hαγ (hfac ▸ hirr)
    · -- Case `b ≠ 0`: `f = (a * e ^ 2 + b * d * e + c * d ^ 2) / b ^ 2`
      have hf_eq : f = a * (e * b⁻¹) ^ 2 + b * (e * b⁻¹) * (d * b⁻¹) + c * (d * b⁻¹) ^ 2 := by
        have h1 : b ^ 2 * f = a * e ^ 2 + b * d * e + c * d ^ 2 :=
          (CharTwo.add_eq_zero.mp hΔ).symm
        calc f = (b ^ 2)⁻¹ * (b ^ 2 * f) := (inv_mul_cancel_left₀ (pow_ne_zero 2 hb0) f).symm
          _ = (b ^ 2)⁻¹ * (a * e ^ 2 + b * d * e + c * d ^ 2) := by rw [h1]
          _ = a * (e * b⁻¹) ^ 2 + b * (e * b⁻¹) * (d * b⁻¹) + c * (d * b⁻¹) ^ 2 := by
              field_simp [hb0]
      set x₀ := e * b⁻¹
      set y₀ := d * b⁻¹
      by_cases ha0 : a = 0
      · have hfac : Q.map ι = (C 0 * X 0 + C 1 * X 1 + C y₀) *
            (C b * X 0 + C c * X 1 + C (b * x₀ + c * y₀)) := by
          rw [hQ_map, ha0, hf_eq, ha0]
          have hbx : b * x₀ = e := by simp only [x₀]; field_simp [hb0]
          have hby : b * y₀ = d := by simp only [y₀]; field_simp [hb0]
          calc (C 0 : MvPolynomial (Fin 2) Ω) * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 +
                C d * X 0 + C e * X 1 + C (0 * x₀ ^ 2 + b * x₀ * y₀ + c * y₀ ^ 2)
              = C b * X 0 * X 1 + C c * X 1 ^ 2 + C (b * y₀) * X 0 + C (b * x₀) * X 1 +
                C (b * x₀ * y₀ + c * y₀ ^ 2) := by rw [hbx, hby]; simp
            _ = (C 0 * X 0 + C 1 * X 1 + C y₀) *
                (C b * X 0 + C c * X 1 + C (b * x₀ + c * y₀)) -
                2 * (C c * C y₀ * X 1) := by simp only [C_add, C_mul, C_pow, C_0, C_1]; ring
            _ = (C 0 * X 0 + C 1 * X 1 + C y₀) *
                (C b * X 0 + C c * X 1 + C (b * x₀ + c * y₀)) := by
                rw [h2P, zero_mul, sub_zero]
        exact not_irreducible_mul_linear_fin2 (Or.inr one_ne_zero) (Or.inl hb0) (hfac ▸ hirr)
      · obtain ⟨r, hr⟩ := algClosed_exists_quad_root ha0 b c
        have hab : a * (b * a⁻¹) = b := by field_simp [ha0]
        have hrc : a * r * (r + b * a⁻¹) = c := by
          apply CharTwo.add_eq_zero.mp
          calc a * r * (r + b * a⁻¹) + c = a * r ^ 2 + r * (a * (b * a⁻¹)) + c := by ring
            _ = a * r ^ 2 + b * r + c := by rw [hab]; ring
            _ = 0 := hr
        have hfac : Q.map ι =
            (C a * X 0 + C (a * r) * X 1 + C (a * x₀ + a * r * y₀)) *
            (C 1 * X 0 + C (r + b * a⁻¹) * X 1 + C (x₀ + (r + b * a⁻¹) * y₀)) := by
          rw [hQ_map, hf_eq]
          have hbx : b * x₀ = e := by simp only [x₀]; field_simp [hb0]
          have hby : b * y₀ = d := by simp only [y₀]; field_simp [hb0]
          calc (C a : MvPolynomial (Fin 2) Ω) * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 +
                C d * X 0 + C e * X 1 + C (a * x₀ ^ 2 + b * x₀ * y₀ + c * y₀ ^ 2)
              = C a * X 0 ^ 2 + C (a * (b * a⁻¹)) * X 0 * X 1 +
                C (a * r * (r + b * a⁻¹)) * X 1 ^ 2 + C (a * (b * a⁻¹) * y₀) * X 0 +
                C (a * (b * a⁻¹) * x₀) * X 1 +
                C (a * x₀ ^ 2 + a * (b * a⁻¹) * x₀ * y₀ + a * r * (r + b * a⁻¹) * y₀ ^ 2) := by
                rw [hab, hrc, hbx, hby]
            _ = (C a * X 0 + C (a * r) * X 1 + C (a * x₀ + a * r * y₀)) *
                (C 1 * X 0 + C (r + b * a⁻¹) * X 1 + C (x₀ + (r + b * a⁻¹) * y₀)) -
                2 * (C a * C r * X 0 * X 1 + C a * C x₀ * X 0 +
                  C a * C r * C y₀ * X 0 + C a * C r * C x₀ * X 1 +
                  C a * C (r ^ 2) * C y₀ * X 1 + C a * C x₀ * C r * C y₀ +
                  C a * C b * C a⁻¹ * X 1 * C r * C y₀) := by
                simp only [C_add, C_mul, C_pow, C_1]; ring
            _ = (C a * X 0 + C (a * r) * X 1 + C (a * x₀ + a * r * y₀)) *
                (C 1 * X 0 + C (r + b * a⁻¹) * X 1 + C (x₀ + (r + b * a⁻¹) * y₀)) := by
                rw [h2P, zero_mul, sub_zero]
        exact not_irreducible_mul_linear_fin2 (Or.inl ha0) (Or.inl one_ne_zero) (hfac ▸ hirr)
  · -- Forward: if `conicDiscriminant Q ≠ 0`, homogenization `G` has a nonsingular cone.
    set a := Q.coeff (Finsupp.single 0 2)
    set b := Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
    set c := Q.coeff (Finsupp.single 1 2)
    set d := Q.coeff (Finsupp.single 0 1)
    set e := Q.coeff (Finsupp.single 1 1)
    set f := Q.coeff 0
    let G : MvPolynomial (Fin 3) F :=
      C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 +
      C d * X 0 * X 2 + C e * X 1 * X 2 + C f * X 2 ^ 2
    have hG_hom : G.IsHomogeneous 2 := by
      have hterm : ∀ (r : F) (i j : Fin 3),
          (C r * X i * X j : MvPolynomial (Fin 3) F).IsHomogeneous 2 := fun r i j ↦ by
        simpa [mul_assoc] using (isHomogeneous_C (Fin 3) r).mul
          ((isHomogeneous_X F i).mul (isHomogeneous_X F j))
      have hG_eq : G = C a * X 0 * X 0 + C b * X 0 * X 1 + C c * X 1 * X 1 +
          C d * X 0 * X 2 + C e * X 1 * X 2 + C f * X 2 * X 2 := by dsimp only [G]; ring
      rw [hG_eq]
      exact (((((hterm a 0 0).add (hterm b 0 1)).add (hterm c 1 1)).add
        (hterm d 0 2)).add (hterm e 1 2)).add (hterm f 2 2)
    have hdehom : TauCeti.dehomogenize 2 G = Q := by
      conv_rhs => rw [eq_quadratic_of_totalDegree_le_two hdeg2.le]
      have h0 : Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) F) 2 1 X 0 = X 0 := rfl
      have h1 : Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) F) 2 1 X 1 = X 1 := rfl
      simp [G, h0, h1, a, b, c, d, e, f]
    have hnot_dvd : ¬ X 2 ∣ G := by
      rintro ⟨H, hH⟩
      let φ : MvPolynomial (Fin 3) F →ₐ[F] MvPolynomial (Fin 2) F :=
        aeval ![X 0, X 1, (0 : MvPolynomial (Fin 2) F)]
      have hφG : φ G = 0 := by rw [hH, map_mul]; simp [φ]
      have hquad0 : (C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 +
          C 0 * X 0 + C 0 * X 1 + C 0 : MvPolynomial (Fin 2) F) = 0 := by
        have hφ_eval : φ G = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 := by
          simp [φ, G, C_eq_smul_one]
        simpa [hφ_eval] using hφG
      have hc := coeff_quad_build a b c 0 0 0
      rw [hquad0] at hc
      rcases (totalDegree_eq_two_iff_of_le_two hdeg2.le).mp hdeg2 with ha | hb | hc0
      · exact ha (by simpa using hc.1.symm)
      · exact hb (by simpa using hc.2.1.symm)
      · exact hc0 (by simpa using hc.2.2.1.symm)
    have h2P : (2 : MvPolynomial (Fin 3) F) = 0 := by
      have hC2 : C (2 : F) = (2 : MvPolynomial (Fin 3) F) := map_ofNat C 2
      have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
      rw [← hC2, h2F, map_zero]
    have hp0 : pderiv 0 G = C b * X 1 + C d * X 2 := by
      dsimp only [G]
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      simp only [map_add, Derivation.leibniz, pderiv_C, zero_mul, pderiv_pow,
        pderiv_X_self, pderiv_X_of_ne h01.symm, pderiv_X_of_ne h02.symm, mul_zero, mul_one,
        Nat.cast_ofNat, h2P]
      ring
    have hp1 : pderiv 1 G = C b * X 0 + C e * X 2 := by
      dsimp only [G]
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      simp only [map_add, Derivation.leibniz, pderiv_C, zero_mul, pderiv_pow,
        pderiv_X_self, pderiv_X_of_ne h01, pderiv_X_of_ne h12.symm, mul_zero, mul_one,
        Nat.cast_ofNat, h2P]
      ring
    have hp2 : pderiv 2 G = C d * X 0 + C e * X 1 := by
      dsimp only [G]
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      simp only [map_add, Derivation.leibniz, pderiv_C, zero_mul, pderiv_pow,
        pderiv_X_self, pderiv_X_of_ne h02, pderiv_X_of_ne h12, mul_zero, mul_one,
        Nat.cast_ofNat, h2P]
      ring
    have hcone : G.HasNonsingularCone := by
      refine ⟨fun Ω _ _ _ v hv hvG ↦ ?_⟩
      by_contra! hall
      let ι : F →+* Ω := algebraMap F Ω
      let _ : CharP Ω 2 := charP_of_injective_algebraMap ι.injective 2
      have h2Ω : (2 : Ω) = 0 := CharP.cast_eq_zero Ω 2
      have h0 := hall 0; rw [hp0] at h0; simp only [map_add, map_mul, aeval_C, aeval_X] at h0
      have h1 := hall 1; rw [hp1] at h1; simp only [map_add, map_mul, aeval_C, aeval_X] at h1
      have h2 := hall 2; rw [hp2] at h2; simp only [map_add, map_mul, aeval_C, aeval_X] at h2
      have hvG' : ι a * v 0 ^ 2 + ι b * v 0 * v 1 + ι c * v 1 ^ 2 +
          ι d * v 0 * v 2 + ι e * v 1 * v 2 + ι f * v 2 ^ 2 = 0 := by
        simpa [G] using hvG
      have hΔΩ : ι a * ι e ^ 2 + ι b * ι d * ι e + ι c * ι d ^ 2 + ι b ^ 2 * ι f ≠ 0 := by
        have hmap : ι (conicDiscriminant Q) ≠ 0 := (map_ne_zero ι).mpr hdisc
        simpa [conicDiscriminant_def, a, b, c, d, e, f] using hmap
      by_cases hb0 : b = 0
      · have hbΩ : ι b = 0 := by simp [hb0]
        rw [hbΩ, zero_mul, zero_add] at h0 h1
        have hde : ι d ≠ 0 ∨ ι e ≠ 0 := by
          by_contra! hboth
          apply hΔΩ; simp [hbΩ, hboth.1, hboth.2]
        have hv2 : v 2 = 0 := by
          rcases hde with hd0 | he0
          · exact (mul_eq_zero.mp h0).resolve_left hd0
          · exact (mul_eq_zero.mp h1).resolve_left he0
        have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
          by_contra! hboth
          apply hv; ext i; fin_cases i
          · exact hboth.1
          · exact hboth.2
          · exact hv2
        rcases hde with hd0 | he0
        · have hv0_eq : ι d * v 0 = ι e * v 1 := CharTwo.add_eq_zero.mp h2
          have hv1_ne : v 1 ≠ 0 := by
            rcases hv01 with hv0 | hv1
            · intro hv1; rw [hv1, mul_zero] at hv0_eq
              exact hv0 ((mul_eq_zero.mp hv0_eq).resolve_left hd0)
            · exact hv1
          have hmul : (ι a * ι e ^ 2 + ι c * ι d ^ 2) * v 1 ^ 2 = 0 := by
            calc (ι a * ι e ^ 2 + ι c * ι d ^ 2) * v 1 ^ 2
                = ι a * (ι e * v 1) ^ 2 + ι c * ι d ^ 2 * v 1 ^ 2 := by ring
              _ = ι a * (ι d * v 0) ^ 2 + ι c * ι d ^ 2 * v 1 ^ 2 := by rw [← hv0_eq]
              _ = ι d ^ 2 * (ι a * v 0 ^ 2 + ι b * v 0 * v 1 + ι c * v 1 ^ 2 +
                    ι d * v 0 * v 2 + ι e * v 1 * v 2 + ι f * v 2 ^ 2) := by
                  simp [hbΩ, hv2]; ring
              _ = 0 := by rw [hvG', mul_zero]
          have hΔ0 := (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hv1_ne)
          exact hΔΩ (by simpa [hbΩ] using hΔ0)
        · have hv1_eq : ι e * v 1 = ι d * v 0 := (CharTwo.add_eq_zero.mp h2).symm
          have hv0_ne : v 0 ≠ 0 := by
            rcases hv01 with hv0 | hv1
            · exact hv0
            · intro hv0; rw [hv0, mul_zero] at hv1_eq
              exact hv1 ((mul_eq_zero.mp hv1_eq).resolve_left he0)
          have hmul : (ι a * ι e ^ 2 + ι c * ι d ^ 2) * v 0 ^ 2 = 0 := by
            calc (ι a * ι e ^ 2 + ι c * ι d ^ 2) * v 0 ^ 2
                = ι a * ι e ^ 2 * v 0 ^ 2 + ι c * (ι d * v 0) ^ 2 := by ring
              _ = ι a * ι e ^ 2 * v 0 ^ 2 + ι c * (ι e * v 1) ^ 2 := by rw [← hv1_eq]
              _ = ι e ^ 2 * (ι a * v 0 ^ 2 + ι b * v 0 * v 1 + ι c * v 1 ^ 2 +
                    ι d * v 0 * v 2 + ι e * v 1 * v 2 + ι f * v 2 ^ 2) := by
                  simp [hbΩ, hv2]; ring
              _ = 0 := by rw [hvG', mul_zero]
          have hΔ0 := (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hv0_ne)
          exact hΔΩ (by simpa [hbΩ] using hΔ0)
      · have hbΩ : ι b ≠ 0 := (map_ne_zero ι).mpr hb0
        have hv1_eq : ι b * v 1 = ι d * v 2 := CharTwo.add_eq_zero.mp h0
        have hv0_eq : ι b * v 0 = ι e * v 2 := CharTwo.add_eq_zero.mp h1
        have hv2_ne : v 2 ≠ 0 := fun hv2 ↦ by
          rw [hv2, mul_zero] at hv0_eq hv1_eq
          apply hv; ext i; fin_cases i
          · exact (mul_eq_zero.mp hv0_eq).resolve_left hbΩ
          · exact (mul_eq_zero.mp hv1_eq).resolve_left hbΩ
          · exact hv2
        have hmul : (ι a * ι e ^ 2 + ι b * ι d * ι e + ι c * ι d ^ 2 + ι b ^ 2 * ι f) * v 2 ^ 2 =
            0 := by
          calc (ι a * ι e ^ 2 + ι b * ι d * ι e + ι c * ι d ^ 2 + ι b ^ 2 * ι f) * v 2 ^ 2
              = ι a * (ι e * v 2) ^ 2 + ι b * (ι e * v 2) * (ι d * v 2) +
                ι c * (ι d * v 2) ^ 2 + ι b * ι d * (ι e * v 2) * v 2 +
                ι b * ι e * (ι d * v 2) * v 2 + ι b ^ 2 * ι f * v 2 ^ 2 -
                2 * (ι b * ι d * ι e * v 2 ^ 2) := by ring
            _ = ι a * (ι b * v 0) ^ 2 + ι b * (ι b * v 0) * (ι b * v 1) +
                ι c * (ι b * v 1) ^ 2 + ι b * ι d * (ι b * v 0) * v 2 +
                ι b * ι e * (ι b * v 1) * v 2 + ι b ^ 2 * ι f * v 2 ^ 2 := by
                rw [← hv0_eq, ← hv1_eq, h2Ω, zero_mul, sub_zero]
            _ = ι b ^ 2 * (ι a * v 0 ^ 2 + ι b * v 0 * v 1 + ι c * v 1 ^ 2 +
                  ι d * v 0 * v 2 + ι e * v 1 * v 2 + ι f * v 2 ^ 2) := by ring
            _ = 0 := by rw [hvG', mul_zero]
        exact hΔΩ ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hv2_ne))
    have hG_abs : G.IsAbsolutelyIrreducible :=
      @HasNonsingularCone.isAbsolutelyIrreducible F 2 2 _ (by decide) (by decide) G hG_hom hcone
    exact hdehom ▸ (isAbsolutelyIrreducible_dehomogenize_iff hG_hom hnot_dvd).mpr hG_abs

end QuadraticPolyAPI

/-! ### Intrinsic classification (hyperbola / parabola / ellipse), nucleus, and tangent lines -/

section IntrinsicConicClassification

/-- `Q : MvPolynomial (Fin 2) F` defines an *affine hyperbola* in `AG(2, F)` if it is an affine
conic polynomial whose homogeneous degree-`2` part vanishes at two non-proportional vectors in
`F × F` (two distinct `F`-rational points on the line at infinity). -/
def IsHyperbolaPoly {F : Type*} [Field F] (Q : MvPolynomial (Fin 2) F) : Prop :=
  IsAffineConicPoly Q ∧
    ∃ p₁ p₂ : F × F, p₁.1 * p₂.2 ≠ p₁.2 * p₂.1 ∧
      aeval ![p₁.1, p₁.2] (homogeneousComponent 2 Q) = 0 ∧
      aeval ![p₂.1, p₂.2] (homogeneousComponent 2 Q) = 0

/-- Logical characterization of `IsHyperbolaPoly`. -/
theorem isHyperbolaPoly_iff {F : Type*} [Field F] {Q : MvPolynomial (Fin 2) F} :
    IsHyperbolaPoly Q ↔
      IsAffineConicPoly Q ∧
        ∃ p₁ p₂ : F × F, p₁.1 * p₂.2 ≠ p₁.2 * p₂.1 ∧
          aeval ![p₁.1, p₁.2] (homogeneousComponent 2 Q) = 0 ∧
          aeval ![p₂.1, p₂.2] (homogeneousComponent 2 Q) = 0 := Iff.rfl

/-- `Q : MvPolynomial (Fin 2) F` defines an *affine parabola* in `AG(2, F)` if it is an affine
conic polynomial whose homogeneous degree-`2` part has a unique projective `F`-rational zero on
the line at infinity. -/
def IsParabolaPoly {F : Type*} [Field F] (Q : MvPolynomial (Fin 2) F) : Prop :=
  IsAffineConicPoly Q ∧
    ∃ p₀ : F × F, p₀ ≠ (0, 0) ∧
      ∀ u v : F, aeval ![u, v] (homogeneousComponent 2 Q) = 0 ↔ u * p₀.2 = v * p₀.1

/-- Logical characterization of `IsParabolaPoly`. -/
theorem isParabolaPoly_iff {F : Type*} [Field F] {Q : MvPolynomial (Fin 2) F} :
    IsParabolaPoly Q ↔
      IsAffineConicPoly Q ∧
        ∃ p₀ : F × F, p₀ ≠ (0, 0) ∧
          ∀ u v : F, aeval ![u, v] (homogeneousComponent 2 Q) = 0 ↔ u * p₀.2 = v * p₀.1 :=
  Iff.rfl

/-- `Q : MvPolynomial (Fin 2) F` defines an *affine ellipse* in `AG(2, F)` if it is an affine
conic polynomial whose homogeneous degree-`2` part has no nonzero `F`-rational zeros (no
`F`-rational points on the line at infinity). -/
def IsEllipsePoly {F : Type*} [Field F] (Q : MvPolynomial (Fin 2) F) : Prop :=
  IsAffineConicPoly Q ∧
    ∀ u v : F, aeval ![u, v] (homogeneousComponent 2 Q) = 0 → u = 0 ∧ v = 0

/-- Logical characterization of `IsEllipsePoly`. -/
theorem isEllipsePoly_iff {F : Type*} [Field F] {Q : MvPolynomial (Fin 2) F} :
    IsEllipsePoly Q ↔
      IsAffineConicPoly Q ∧
        ∀ u v : F, aeval ![u, v] (homogeneousComponent 2 Q) = 0 → u = 0 ∧ v = 0 := Iff.rfl

/-- Intrinsic nucleus predicate: `N ∈ F × F` is a *nucleus* of `Q` if both partial derivatives
`∂Q/∂X_0` and `∂Q/∂X_1` vanish at `N` (equivalently in characteristic `2`, every affine tangent
line `(∂Q/∂X_0)(p)(X - p.1) + (∂Q/∂X_1)(p)(Y - p.2) = 0` to `Q = 0` passes through `N`). -/
def IsConicNucleus {F : Type*} [CommRing F] (Q : MvPolynomial (Fin 2) F) (N : F × F) : Prop :=
  aeval ![N.1, N.2] (pderiv 0 Q) = 0 ∧ aeval ![N.1, N.2] (pderiv 1 Q) = 0

/-- Explicit coordinate formula `(e / b, d / b)` for the affine nucleus of a central conic
`Q(X, Y) = a X^2 + b X Y + c Y^2 + d X + e Y + f` (`b ≠ 0`) in characteristic `2`. -/
noncomputable def conicNucleus {F : Type*} [Field F] (Q : MvPolynomial (Fin 2) F) : F × F :=
  let b := Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  (Q.coeff (Finsupp.single 1 1) / b, Q.coeff (Finsupp.single 0 1) / b)

/-- Definitional unfolding of `conicNucleus`. -/
theorem conicNucleus_def {F : Type*} [Field F] (Q : MvPolynomial (Fin 2) F) :
    conicNucleus Q =
      (Q.coeff (Finsupp.single 1 1) / Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1),
       Q.coeff (Finsupp.single 0 1) / Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) := by rfl

/-- In characteristic `2`, any affine hyperbola or ellipse over a finite field has nonzero
`X Y`-coefficient. -/
theorem coeff_xy_ne_zero_of_hyperbola_or_ellipse {F : Type*} [Field F] [Finite F]
    [CharP F 2] {Q : MvPolynomial (Fin 2) F}
    (hQ : IsHyperbolaPoly Q ∨ IsEllipsePoly Q) :
    Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ≠ 0 := by
  have hconic : IsAffineConicPoly Q := hQ.elim And.left And.left
  have hdeg2 : Q.totalDegree = 2 := hconic.1
  have hhom := homogeneousComponent_two Q
  intro hb0
  set a := Q.coeff (Finsupp.single 0 2)
  set c := Q.coeff (Finsupp.single 1 2)
  have hsurj : Surjective (frobenius F 2) :=
    Finite.surjective_of_injective (RingHom.injective (frobenius F 2))
  obtain ⟨α, hα⟩ := hsurj a
  obtain ⟨γ, hγ⟩ := hsurj c
  change α ^ 2 = a at hα
  change γ ^ 2 = c at hγ
  have hα_γ_ne : (γ, α) ≠ ((0 : F), (0 : F)) := by
    intro h0
    have hγ0 : γ = 0 := congrArg Prod.fst h0
    have hα0 : α = 0 := congrArg Prod.snd h0
    have ha0 : a = 0 := by rw [← hα, hα0, zero_pow (by decide)]
    have hc0 : c = 0 := by rw [← hγ, hγ0, zero_pow (by decide)]
    rcases (totalDegree_eq_two_iff_of_le_two hdeg2.le).mp hdeg2 with ha | hb | hc
    · exact ha ha0
    · exact hb hb0
    · exact hc hc0
  have heval : ∀ u v : F, aeval ![u, v] (homogeneousComponent 2 Q) = (α * u + γ * v) ^ 2 := by
    intro u v
    rw [hhom, hb0, CharTwo.add_sq, mul_pow, mul_pow, hα, hγ]
    simp
  rcases hQ with ⟨_, p₁, p₂, hdet, hp1, hp2⟩ | ⟨_, hell⟩
  · rw [heval, sq_eq_zero_iff] at hp1 hp2
    have h1 := CharTwo.add_eq_zero.mp hp1
    have h2 := CharTwo.add_eq_zero.mp hp2
    by_cases hα0 : α = 0
    · have hγ0 : γ ≠ 0 := fun h ↦ hα_γ_ne (Prod.ext h hα0)
      rw [hα0, zero_mul, zero_add] at hp1 hp2
      have hp1_2 : p₁.2 = 0 := (mul_eq_zero.mp hp1).resolve_left hγ0
      have hp2_2 : p₂.2 = 0 := (mul_eq_zero.mp hp2).resolve_left hγ0
      exact hdet (by simp [hp1_2, hp2_2])
    · apply hdet
      apply mul_left_cancel₀ hα0
      calc α * (p₁.1 * p₂.2) = (α * p₁.1) * p₂.2 := (mul_assoc _ _ _).symm
        _ = (γ * p₁.2) * p₂.2 := by rw [h1]
        _ = p₁.2 * (γ * p₂.2) := by ring
        _ = p₁.2 * (α * p₂.1) := by rw [← h2]
        _ = α * (p₁.2 * p₂.1) := by ring
  · obtain ⟨hγ0, hα0⟩ := hell γ α (by
      rw [heval, mul_comm α γ, CharTwo.add_self_eq_zero, zero_pow (by decide)])
    exact hα_γ_ne (Prod.ext hγ0 hα0)

/-- Centered Taylor expansion around the nucleus `N = conicNucleus Q` for any bivariate quadratic
`Q` in characteristic `2` with nonzero `X Y`-coefficient `b`. -/
theorem aeval_shift_conicNucleus {F : Type*} [Field F] [CharP F 2]
    {Q : MvPolynomial (Fin 2) F} (hdeg : Q.totalDegree ≤ 2)
    (hb0 : Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ≠ 0) (p : F × F) :
    let a := Q.coeff (Finsupp.single 0 2)
    let b := Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
    let c := Q.coeff (Finsupp.single 1 2)
    let N := conicNucleus Q
    aeval ![p.1, p.2] Q =
      a * (p.1 - N.1) ^ 2 + b * (p.1 - N.1) * (p.2 - N.2) + c * (p.2 - N.2) ^ 2 +
        conicDiscriminant Q / b ^ 2 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  dsimp only
  rw [aeval_quadratic_of_totalDegree_le_two hdeg, conicNucleus_def, conicDiscriminant_def]
  set a := Q.coeff (Finsupp.single 0 2)
  set b := Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  set c := Q.coeff (Finsupp.single 1 2)
  set d := Q.coeff (Finsupp.single 0 1)
  set e := Q.coeff (Finsupp.single 1 1)
  set f := Q.coeff 0
  have hid :
      (a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2 + d * p.1 + e * p.2 + f) -
      (a * (p.1 - e / b) ^ 2 + b * (p.1 - e / b) * (p.2 - d / b) + c * (p.2 - d / b) ^ 2 +
        (a * e ^ 2 + b * d * e + c * d ^ 2 + b ^ 2 * f) / b ^ 2) =
      2 * ((a * e * p.1 + c * d * p.2 - d * e + b * p.1 * d + b * p.2 * e -
        a * e ^ 2 / b - c * d ^ 2 / b) / b) := by
    field_simp [hb0]; ring
  linear_combination hid +
    ((a * e * p.1 + c * d * p.2 - d * e + b * p.1 * d + b * p.2 * e -
      a * e ^ 2 / b - c * d ^ 2 / b) / b) * h2

/-- Evaluation of `Q` at its nucleus equals `conicDiscriminant Q / b ^ 2`. -/
theorem aeval_conicNucleus {F : Type*} [Field F] [CharP F 2]
    {Q : MvPolynomial (Fin 2) F} (hdeg : Q.totalDegree ≤ 2)
    (hb0 : Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ≠ 0) :
    aeval ![(conicNucleus Q).1, (conicNucleus Q).2] Q =
      conicDiscriminant Q / Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ^ 2 := by
  have h := aeval_shift_conicNucleus hdeg hb0 (conicNucleus Q)
  simpa using h

/-- For any central conic (`IsHyperbolaPoly Q ∨ IsEllipsePoly Q`) over a finite field of
characteristic `2`, `conicNucleus Q` is the unique point `N ∈ F × F` satisfying
`IsConicNucleus Q N`. -/
theorem isConicNucleus_iff_eq_conicNucleus {F : Type*} [Field F] [Finite F] [CharP F 2]
    {Q : MvPolynomial (Fin 2) F} (hQ : IsHyperbolaPoly Q ∨ IsEllipsePoly Q) (N : F × F) :
    IsConicNucleus Q N ↔ N = conicNucleus Q := by
  have hdeg2 : Q.totalDegree = 2 := (hQ.elim And.left And.left).1
  have hb0 : Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ≠ 0 :=
    coeff_xy_ne_zero_of_hyperbola_or_ellipse hQ
  obtain ⟨hp0, hp1⟩ := pderiv_quadratic_char_two hdeg2.le
  rw [IsConicNucleus, hp0, hp1, conicNucleus_def]
  set b := Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  set d := Q.coeff (Finsupp.single 0 1)
  set e := Q.coeff (Finsupp.single 1 1)
  simp only [map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Algebra.algebraMap_self, RingHom.id_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine Prod.ext ?_ ?_
    · rw [eq_div_iff hb0, mul_comm]; exact CharTwo.add_eq_zero.mp h2
    · rw [eq_div_iff hb0, mul_comm]; exact CharTwo.add_eq_zero.mp h1
  · intro hN
    have h1 : N.1 = e / b := congrArg Prod.fst hN
    have h2 : N.2 = d / b := congrArg Prod.snd hN
    rw [h1, h2]
    exact ⟨by rw [mul_div_cancel₀ _ hb0, CharTwo.add_self_eq_zero],
      by rw [mul_div_cancel₀ _ hb0, CharTwo.add_self_eq_zero]⟩

/-- Every point `p ∈ conicZeroSet Q` of an affine conic in characteristic `2` is smooth (its
affine gradient `(∂Q/∂X_0(p), ∂Q/∂X_1(p))` is nonzero), and its tangent line
`(∂Q/∂X_0)(p) * (X - p.1) + (∂Q/∂X_1)(p) * (Y - p.2) = 0` passes through `conicNucleus Q` whenever
`Q` is a hyperbola or ellipse. -/
theorem tangentLine_mem_conicNucleus {F : Type*} [Field F] [Finite F] [CharP F 2]
    {Q : MvPolynomial (Fin 2) F} (hQ : IsHyperbolaPoly Q ∨ IsEllipsePoly Q)
    {p : F × F} (hp : p ∈ conicZeroSet Q) :
    (aeval ![p.1, p.2] (pderiv 0 Q) ≠ 0 ∨ aeval ![p.1, p.2] (pderiv 1 Q) ≠ 0) ∧
      aeval ![p.1, p.2] (pderiv 0 Q) * ((conicNucleus Q).1 - p.1) +
        aeval ![p.1, p.2] (pderiv 1 Q) * ((conicNucleus Q).2 - p.2) = 0 := by
  have hconic : IsAffineConicPoly Q := hQ.elim And.left And.left
  have hdeg2 : Q.totalDegree = 2 := hconic.1
  have hdisc : conicDiscriminant Q ≠ 0 :=
    ((isAffineConicPoly_iff_conicDiscriminant_ne_zero.mp hconic)).2
  have hb0 : Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ≠ 0 :=
    coeff_xy_ne_zero_of_hyperbola_or_ellipse hQ
  obtain ⟨hp0, hp1⟩ := pderiv_quadratic_char_two hdeg2.le
  refine ⟨?_, ?_⟩
  · by_contra! hboth
    have hN : p = conicNucleus Q := (isConicNucleus_iff_eq_conicNucleus hQ p).mp hboth
    rw [mem_conicZeroSet_iff, hN, aeval_conicNucleus hdeg2.le hb0] at hp
    exact div_ne_zero hdisc (pow_ne_zero 2 hb0) hp
  · rw [hp0, hp1, conicNucleus_def]
    set b := Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
    set d := Q.coeff (Finsupp.single 0 1)
    set e := Q.coeff (Finsupp.single 1 1)
    simp only [map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Algebra.algebraMap_self, RingHom.id_apply]
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have hid : b * ((b * p.2 + d) * (e / b - p.1) + (b * p.1 + e) * (d / b - p.2)) =
        2 * (d * e - b ^ 2 * p.1 * p.2) := by
      field_simp [hb0]; ring
    rw [h2, zero_mul] at hid
    exact (mul_eq_zero.mp hid).resolve_left hb0

/-- Over any field `F`, every affine conic polynomial satisfies
exactly one of `IsHyperbolaPoly Q`, `IsParabolaPoly Q`, or `IsEllipsePoly Q`. -/
theorem isAffineConicPoly_iff_trichotomy {F : Type*} [Field F]
    {Q : MvPolynomial (Fin 2) F} :
    IsAffineConicPoly Q ↔
      (IsHyperbolaPoly Q ∨ IsParabolaPoly Q ∨ IsEllipsePoly Q) ∧
      ¬ (IsHyperbolaPoly Q ∧ IsParabolaPoly Q) ∧
      ¬ (IsHyperbolaPoly Q ∧ IsEllipsePoly Q) ∧
      ¬ (IsParabolaPoly Q ∧ IsEllipsePoly Q) := by
  have hdisj1 : ¬ (IsHyperbolaPoly Q ∧ IsParabolaPoly Q) := by
    rintro ⟨⟨_, p₁, p₂, hdet, hp1, hp2⟩, ⟨_, p₀, hp0_ne, hp0_iff⟩⟩
    have h1 := (hp0_iff p₁.1 p₁.2).mp hp1
    have h2 := (hp0_iff p₂.1 p₂.2).mp hp2
    by_cases hp01 : p₀.1 = 0
    · have hp02 : p₀.2 ≠ 0 := fun h ↦ hp0_ne (Prod.ext hp01 h)
      rw [hp01, mul_zero] at h1 h2
      have u1 : p₁.1 = 0 := (mul_eq_zero.mp h1).resolve_right hp02
      have u2 : p₂.1 = 0 := (mul_eq_zero.mp h2).resolve_right hp02
      exact hdet (by simp [u1, u2])
    · apply hdet; apply mul_left_cancel₀ hp01
      calc p₀.1 * (p₁.1 * p₂.2) = p₁.1 * (p₂.2 * p₀.1) := by ring
        _ = p₁.1 * (p₂.1 * p₀.2) := by rw [← h2]
        _ = (p₁.1 * p₀.2) * p₂.1 := by ring
        _ = (p₁.2 * p₀.1) * p₂.1 := by rw [h1]
        _ = p₀.1 * (p₁.2 * p₂.1) := by ring
  have hdisj2 : ¬ (IsHyperbolaPoly Q ∧ IsEllipsePoly Q) := by
    rintro ⟨⟨_, p₁, p₂, hdet, hp1, _⟩, ⟨_, hell⟩⟩
    obtain ⟨hu, hv⟩ := hell p₁.1 p₁.2 hp1
    exact hdet (by simp [hu, hv])
  have hdisj3 : ¬ (IsParabolaPoly Q ∧ IsEllipsePoly Q) := by
    rintro ⟨⟨_, p₀, hp0_ne, hp0_iff⟩, ⟨_, hell⟩⟩
    obtain ⟨hu, hv⟩ := hell p₀.1 p₀.2 ((hp0_iff p₀.1 p₀.2).mpr (mul_comm _ _))
    exact hp0_ne (Prod.ext hu hv)
  refine ⟨fun hconic ↦ ⟨?_, hdisj1, hdisj2, hdisj3⟩, fun ⟨htri, _, _, _⟩ ↦ ?_⟩
  · classical
    by_cases hex : ∃ p₁ : F × F, p₁ ≠ (0, 0) ∧ aeval ![p₁.1, p₁.2] (homogeneousComponent 2 Q) = 0
    · obtain ⟨p₁, hp1_ne, hp1⟩ := hex
      by_cases hall : ∀ u v : F, aeval ![u, v] (homogeneousComponent 2 Q) = 0 → u * p₁.2 = v * p₁.1
      · refine Or.inr (Or.inl ⟨hconic, p₁, hp1_ne, fun u v ↦ ⟨hall u v, fun hprop ↦ ?_⟩⟩)
        have hhom := homogeneousComponent_two Q
        rw [hhom] at hp1 ⊢
        simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Algebra.algebraMap_self, RingHom.id_apply] at hp1 ⊢
        by_cases hp11 : p₁.1 = 0
        · have hp12 : p₁.2 ≠ 0 := fun h ↦ hp1_ne (Prod.ext hp11 h)
          rw [hp11, mul_zero] at hprop
          have hu0 : u = 0 := (mul_eq_zero.mp hprop).resolve_right hp12
          have hc0 : Q.coeff (Finsupp.single 1 2) = 0 := by
            simpa [hp11, pow_ne_zero 2 hp12] using hp1
          simp [hu0, hc0]
        · have hv_eq : v = u * p₁.2 / p₁.1 := by rw [eq_div_iff hp11, ← hprop, mul_comm]
          rw [hv_eq]
          have hscale : Q.coeff (Finsupp.single 0 2) * u ^ 2 +
              Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * u * (u * p₁.2 / p₁.1) +
              Q.coeff (Finsupp.single 1 2) * (u * p₁.2 / p₁.1) ^ 2 =
              (u / p₁.1) ^ 2 * (Q.coeff (Finsupp.single 0 2) * p₁.1 ^ 2 +
                Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * p₁.1 * p₁.2 +
                Q.coeff (Finsupp.single 1 2) * p₁.2 ^ 2) := by
            field_simp [hp11]
          rw [hscale, hp1, mul_zero]
      · push Not at hall
        obtain ⟨u, v, huv0, hnotprop⟩ := hall
        refine Or.inl ⟨hconic, p₁, (u, v), fun h ↦ hnotprop ?_, hp1, huv0⟩
        simpa [mul_comm] using h.symm
    · push Not at hex
      refine Or.inr (Or.inr ⟨hconic, fun u v huv ↦ ?_⟩)
      by_contra! hne
      exact hex (u, v) (fun h ↦ hne (congrArg Prod.fst h) (congrArg Prod.snd h)) huv
  · rcases htri with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h

end IntrinsicConicClassification

end Papers.arxiv_2212_05887
