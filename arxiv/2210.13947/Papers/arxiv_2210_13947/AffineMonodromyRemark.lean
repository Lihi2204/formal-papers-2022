module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Movasati, "Computing the lines of a
   smooth cubic surface", arXiv:2210.13947, https://arxiv.org/abs/2210.13947, DOI:
   https://doi.org/10.4310/arkiv.2025.v63.n2.a7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.BigOperators
public import Papers.arxiv_2210_13947.FermatSeries

/-!
# Characteristic Polynomial of Line Periods and Weighted Scaling on the Affine Chart

Formalization under standard Lean axioms of Remark 1 (`\label{clarakaren2019-lubo}`) of Movasati:
the degree-27 characteristic polynomial of line periods, its permutation invariance, the
10-parameter affine cubic surface family in the chart `x₀ = 1`, the `ℂˣ`-weighted scaling action
and surface isomorphism `X_{t • a} ≃ X_t`, differential-form and period scaling weights, the
discriminant and numerator polynomial degree formulas, and the Galois `ℚ[[t]]`-rationality and
real-locus conjugation invariance of the formal period characteristic polynomial.

## Main declarations

- **Characteristic polynomial of line periods**: `Papers.«arxiv-2210.13947».periodCharPoly`,
  `Papers.«arxiv-2210.13947».periodCharPoly_def`, `Papers.«arxiv-2210.13947».periodCharPoly_monic`,
  `Papers.«arxiv-2210.13947».periodCharPoly_natDegree`,
  `Papers.«arxiv-2210.13947».periodCharPoly_coeff_twentySeven`,
  `Papers.«arxiv-2210.13947».eval_periodCharPoly_eq_zero`,
  `Papers.«arxiv-2210.13947».periodCharPoly_perm_invariant`.
- **Affine cubic surface family (`x₀ = 1`)**: `Papers.«arxiv-2210.13947».AffineCubicExponent`,
  `Papers.«arxiv-2210.13947».mkAffineCubicExponent`,
  `Papers.«arxiv-2210.13947».affineCubicExponentEquivFin10`,
  `Papers.«arxiv-2210.13947».card_affineCubicExponent`, `Papers.«arxiv-2210.13947».affineCubicPoly`,
  `Papers.«arxiv-2210.13947».affineCubicZeroLocus`,
  `Papers.«arxiv-2210.13947».affineCubicSmoothLocus`, `Papers.«arxiv-2210.13947».fermatAffineParam`,
  `Papers.«arxiv-2210.13947».fermatAffineParam_mem_affineCubicSmoothLocus`.
- **Weighted `ℂˣ`-action, forms, and degrees**: `Papers.«arxiv-2210.13947».affineCoordScale`,
  `Papers.«arxiv-2210.13947».affineParamAct`, `Papers.«arxiv-2210.13947».affineParamAct_one`,
  `Papers.«arxiv-2210.13947».affineParamAct_mul`,
  `Papers.«arxiv-2210.13947».eval_affineCubicPoly_coordScale`,
  `Papers.«arxiv-2210.13947».affineCubicEquiv`, `Papers.«arxiv-2210.13947».formScaleWeight`,
  `Papers.«arxiv-2210.13947».periodScaleWeight`, `Papers.«arxiv-2210.13947».formScaleWeight_eq`,
  `Papers.«arxiv-2210.13947».formScaleWeight_mul_periodScaleWeight`,
  `Papers.«arxiv-2210.13947».fermatDiscriminantDegree`,
  `Papers.«arxiv-2210.13947».fermatDiscriminantDegree_two_three`,
  `Papers.«arxiv-2210.13947».numeratorPolyDegree`,
  `Papers.«arxiv-2210.13947».numeratorPolyDegree_sub_discriminant`.
- **Galois `ℚ[[t]]`-rationality and conjugation**: `Papers.«arxiv-2210.13947».formalPeriodCharPoly`,
  `Papers.«arxiv-2210.13947».formalPeriodCharPoly_monic`,
  `Papers.«arxiv-2210.13947».formalPeriodCharPoly_natDegree`,
  `Papers.«arxiv-2210.13947».galActCubeRootNegOne`,
  `Papers.«arxiv-2210.13947».galActFermatLineIndex`, `Papers.«arxiv-2210.13947».map_pCoeff_galAct`,
  `Papers.«arxiv-2210.13947».map_formalPeriodCharPoly_galois`,
  `Papers.«arxiv-2210.13947».mem_range_algebraMap_of_galois_fixed`,
  `Papers.«arxiv-2210.13947».coeff_formalPeriodCharPoly_mem_range_algebraMap`,
  `Papers.«arxiv-2210.13947».exists_rational_formalPeriodCharPoly`,
  `Papers.«arxiv-2210.13947».conjAut`, `Papers.«arxiv-2210.13947».conj_cyclotomic6ToComplex_zeta6`,
  `Papers.«arxiv-2210.13947».conj_pEval_ofReal`,
  `Papers.«arxiv-2210.13947».conj_coeff_periodCharPoly_ofReal`,
  `Papers.«arxiv-2210.13947».exists_real_periodCharPoly_on_ball`.

## Source correspondence

In `main.tex` (Remark 1, `\label{clarakaren2019-lubo}`,
lines 487--515):

- Lines 488--492: `periodCharPoly`, `periodCharPoly_monic`, `periodCharPoly_natDegree`,
  `eval_periodCharPoly_eq_zero`, `periodCharPoly_perm_invariant`, `formalPeriodCharPoly`,
  `formalPeriodCharPoly_monic`, `formalPeriodCharPoly_natDegree`, `galActCubeRootNegOne`,
  `galActFermatLineIndex`, `map_pCoeff_galAct`, `map_formalPeriodCharPoly_galois`,
  `mem_range_algebraMap_of_galois_fixed`, `coeff_formalPeriodCharPoly_mem_range_algebraMap`,
  `exists_rational_formalPeriodCharPoly`, `conjAut`, `conj_cyclotomic6ToComplex_zeta6`,
  `conj_pEval_ofReal`, `conj_coeff_periodCharPoly_ofReal`, `exists_real_periodCharPoly_on_ball`.
- Equation `\eqref{clarakaren2019-lubo}` (lines 493--497): `AffineCubicExponent`,
  `affineCubicExponentEquivFin10`, `card_affineCubicExponent`, `affineCubicPoly`,
  `affineCubicZeroLocus`, `affineCubicSmoothLocus`, `fermatAffineParam`,
  `fermatAffineParam_mem_affineCubicSmoothLocus`.
- Lines 498--510: `affineCoordScale`, `affineParamAct`, `affineParamAct_one`,
  `affineParamAct_mul`, `eval_affineCubicPoly_coordScale`, `affineCubicEquiv`,
  `formScaleWeight`, `periodScaleWeight`, `formScaleWeight_eq`,
  `formScaleWeight_mul_periodScaleWeight`.
- Lines 511--513: `fermatDiscriminantDegree`, `fermatDiscriminantDegree_two_three`,
  `numeratorPolyDegree`, `numeratorPolyDegree_sub_discriminant`.

## Formalization notes

In the affine chart
`x₀ = 1`, the Fermat cubic surface `1 + x₁³ + x₂³ + x₃³ = 0` corresponds to the constant-term
parameter `fermatAffineParam = Pi.single ⟨0, _⟩ (-1)` rather than `t = 0` (whose affine zero locus
`x₁³ + x₂³ + x₃³ = 0` has an isolated singularity at `(0, 0, 0)`).
-/

@[expose] public section

namespace Papers.arxiv_2210_13947

/-! ### Part 1: Degree-27 Characteristic Polynomial of Line Periods -/

section PeriodCharPoly

/-- Monic degree-27 characteristic polynomial
`P_{ij}(y) = \prod_{k \in \mathrm{FermatLineIndex}} (y - \lambda(k))` of a tuple of 27 line
periods `lam : FermatLineIndex → ℂ`. -/
noncomputable def periodCharPoly (lam : FermatLineIndex → ℂ) : Polynomial ℂ :=
  ∏ k : FermatLineIndex, (Polynomial.X - Polynomial.C (lam k))

/-- Definitional unfolding of `periodCharPoly`. -/
theorem periodCharPoly_def (lam : FermatLineIndex → ℂ) :
    periodCharPoly lam = ∏ k : FermatLineIndex, (Polynomial.X - Polynomial.C (lam k)) := by
  rfl

/-- `periodCharPoly lam` is a monic polynomial. -/
theorem periodCharPoly_monic (lam : FermatLineIndex → ℂ) : (periodCharPoly lam).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (lam k)

/-- `periodCharPoly lam` has natural degree `27`. -/
theorem periodCharPoly_natDegree (lam : FermatLineIndex → ℂ) :
    (periodCharPoly lam).natDegree = 27 := by
  rw [periodCharPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (lam k)]
  simp [card_fermatLineIndex]

/-- The degree-`27` coefficient of `periodCharPoly lam` is `1`. -/
@[simp, grind =]
theorem periodCharPoly_coeff_twentySeven (lam : FermatLineIndex → ℂ) :
    (periodCharPoly lam).coeff 27 = 1 := by
  rw [← periodCharPoly_natDegree lam]
  exact (periodCharPoly_monic lam).leadingCoeff

/-- Every period `lam k` is a root of `periodCharPoly lam`. -/
@[simp]
theorem eval_periodCharPoly_eq_zero (lam : FermatLineIndex → ℂ) (k : FermatLineIndex) :
    Polynomial.eval (lam k) (periodCharPoly lam) = 0 := by
  rw [periodCharPoly_def, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- `periodCharPoly` is invariant under arbitrary permutations of the `27` line indices. -/
theorem periodCharPoly_perm_invariant (lam : FermatLineIndex → ℂ)
    (σ : Equiv.Perm FermatLineIndex) :
    periodCharPoly (lam ∘ σ) = periodCharPoly lam := by
  rw [periodCharPoly_def, periodCharPoly_def]
  exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl

end PeriodCharPoly

/-! ### Part 2: Affine Cubic Surface Family in the Chart `x₀ = 1` -/

section AffineCubicFamily

/-- Monomial exponent vectors in three affine variables `x₁, x₂, x₃` of total degree `≤ 2`. -/
abbrev AffineCubicExponent : Type := { α : Fin 3 → ℕ // ∑ i, α i ≤ 2 }

/-- Smart constructor for `AffineCubicExponent` from three natural numbers summing to `≤ 2`. -/
def mkAffineCubicExponent (a b c : ℕ) (h : a + b + c ≤ 2) : AffineCubicExponent :=
  ⟨fun | 0 => a | 1 => b | 2 => c, by simpa [Fin.sum_univ_three] using h⟩

/-- Coordinate evaluation of `mkAffineCubicExponent` at `0, 1, 2`. -/
@[simp, grind =]
theorem mkAffineCubicExponent_val (a b c : ℕ) (h : a + b + c ≤ 2) :
    (mkAffineCubicExponent a b c h).1 = (fun | 0 => a | 1 => b | 2 => c) := by
  rfl

/-- Forward map `AffineCubicExponent → Fin 10` in graded lexicographic order. -/
def affineCubicExponentToFin10 (α : AffineCubicExponent) : Fin 10 :=
  match α.1 0, α.1 1, α.1 2 with
  | 0, 0, 0 => 0
  | 1, 0, 0 => 1
  | 0, 1, 0 => 2
  | 0, 0, 1 => 3
  | 2, 0, 0 => 4
  | 1, 1, 0 => 5
  | 1, 0, 1 => 6
  | 0, 2, 0 => 7
  | 0, 1, 1 => 8
  | 0, 0, 2 => 9
  | _, _, _ => 0

/-- Inverse map `Fin 10 → AffineCubicExponent`. -/
def fin10ToAffineCubicExponent (k : Fin 10) : AffineCubicExponent :=
  match k.1 with
  | 0 => mkAffineCubicExponent 0 0 0 (by decide)
  | 1 => mkAffineCubicExponent 1 0 0 (by decide)
  | 2 => mkAffineCubicExponent 0 1 0 (by decide)
  | 3 => mkAffineCubicExponent 0 0 1 (by decide)
  | 4 => mkAffineCubicExponent 2 0 0 (by decide)
  | 5 => mkAffineCubicExponent 1 1 0 (by decide)
  | 6 => mkAffineCubicExponent 1 0 1 (by decide)
  | 7 => mkAffineCubicExponent 0 2 0 (by decide)
  | 8 => mkAffineCubicExponent 0 1 1 (by decide)
  | _ => mkAffineCubicExponent 0 0 2 (by decide)

private lemma left_inv_affine_aux {a b c : ℕ} (h : a + b + c ≤ 2) :
    fin10ToAffineCubicExponent (affineCubicExponentToFin10 (mkAffineCubicExponent a b c h)) =
      mkAffineCubicExponent a b c h := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    (rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
      first | (exfalso; omega) |
        (rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
          first | (exfalso; omega) | rfl))

/-- Explicit bijection between `AffineCubicExponent` and `Fin 10`. -/
def affineCubicExponentEquivFin10 : AffineCubicExponent ≃ Fin 10 where
  toFun := affineCubicExponentToFin10
  invFun := fin10ToAffineCubicExponent
  left_inv α := by
    have hsum : α.1 0 + α.1 1 + α.1 2 ≤ 2 := by
      simpa [Fin.sum_univ_three] using α.2
    have hα : α = mkAffineCubicExponent (α.1 0) (α.1 1) (α.1 2) hsum :=
      Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
    conv_lhs => rw [hα]
    conv_rhs => rw [hα]
    exact left_inv_affine_aux hsum
  right_inv i := by fin_cases i <;> rfl

/-- Scoped `Fintype` instance on `AffineCubicExponent` via `affineCubicExponentEquivFin10`. -/
scoped instance : Fintype AffineCubicExponent :=
  Fintype.ofEquiv (Fin 10) affineCubicExponentEquivFin10.symm

/-- Scoped `Nonempty` instance on `AffineCubicExponent`. -/
scoped instance : Nonempty AffineCubicExponent :=
  ⟨affineCubicExponentEquivFin10.symm 0⟩

/-- There are `10` monomials of degree `≤ 2` in three affine variables. -/
theorem card_affineCubicExponent : Fintype.card AffineCubicExponent = 10 := by
  rw [Fintype.card_congr affineCubicExponentEquivFin10, Fintype.card_fin]

/-- Affine cubic polynomial `f_t(x₁, x₂, x₃) = x₁³ + x₂³ + x₃³ - ∑_{α} t_α x^α` in the chart
`x₀ = 1`. -/
noncomputable def affineCubicPoly {R : Type*} [CommRing R] (t : AffineCubicExponent → R) :
    MvPolynomial (Fin 3) R :=
  (∑ i : Fin 3, MvPolynomial.X i ^ 3) -
    ∑ α : AffineCubicExponent, MvPolynomial.C (t α) *
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) 1

/-- Definitional unfolding of `affineCubicPoly`. -/
theorem affineCubicPoly_def {R : Type*} [CommRing R] (t : AffineCubicExponent → R) :
    affineCubicPoly t = (∑ i : Fin 3, MvPolynomial.X i ^ 3) -
      ∑ α : AffineCubicExponent, MvPolynomial.C (t α) *
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) 1 := by
  rfl

/-- Evaluation of `affineCubicPoly t` at `x : Fin 3 → R`. -/
@[simp, grind =]
theorem eval_affineCubicPoly {R : Type*} [CommRing R] (t : AffineCubicExponent → R)
    (x : Fin 3 → R) :
    MvPolynomial.eval x (affineCubicPoly t) =
      (∑ i : Fin 3, x i ^ 3) - ∑ α : AffineCubicExponent, t α * ∏ i : Fin 3, x i ^ α.1 i := by
  rw [affineCubicPoly_def, map_sub, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ by simp
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_monomial, one_mul,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    rfl

/-- Affine zero locus `X_t = { (x₁, x₂, x₃) ∈ ℂ³ | f_t(x₁, x₂, x₃) = 0 }`. -/
def affineCubicZeroLocus (t : AffineCubicExponent → ℂ) : Set (Fin 3 → ℂ) :=
  { x | MvPolynomial.eval x (affineCubicPoly t) = 0 }

/-- Definitional unfolding of `affineCubicZeroLocus`. -/
theorem affineCubicZeroLocus_def (t : AffineCubicExponent → ℂ) :
    affineCubicZeroLocus t = { x | MvPolynomial.eval x (affineCubicPoly t) = 0 } := by
  rfl

/-- Membership characterization for `affineCubicZeroLocus`. -/
@[simp, grind =]
theorem mem_affineCubicZeroLocus_iff {t : AffineCubicExponent → ℂ} {x : Fin 3 → ℂ} :
    x ∈ affineCubicZeroLocus t ↔ MvPolynomial.eval x (affineCubicPoly t) = 0 :=
  Iff.rfl

/-- Nonsingular parameter locus `T ⊆ ℂ¹⁰` where `X_t` has nonvanishing gradient at every point. -/
def affineCubicSmoothLocus : Set (AffineCubicExponent → ℂ) :=
  { t | ∀ x ∈ affineCubicZeroLocus t,
      ∃ i : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv i (affineCubicPoly t)) ≠ 0 }

/-- Definitional unfolding of `affineCubicSmoothLocus`. -/
theorem affineCubicSmoothLocus_def :
    affineCubicSmoothLocus = { t | ∀ x ∈ affineCubicZeroLocus t,
      ∃ i : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv i (affineCubicPoly t)) ≠ 0 } := by
  rfl

/-- Membership characterization for `affineCubicSmoothLocus`. -/
@[simp, grind =]
theorem mem_affineCubicSmoothLocus_iff {t : AffineCubicExponent → ℂ} :
    t ∈ affineCubicSmoothLocus ↔ ∀ x ∈ affineCubicZeroLocus t,
      ∃ i : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv i (affineCubicPoly t)) ≠ 0 :=
  Iff.rfl

/-- Parameter `t_{(0,0,0)} = -1` (all other `t_α = 0`) corresponding to the Fermat cubic surface
`1 + x₁³ + x₂³ + x₃³ = 0` in the affine chart `x₀ = 1`. -/
noncomputable def fermatAffineParam : AffineCubicExponent → ℂ :=
  Pi.single (M := fun _ : AffineCubicExponent ↦ ℂ) (⟨0, by simp⟩ : AffineCubicExponent) (-1 : ℂ)

/-- Definitional unfolding of `fermatAffineParam`. -/
theorem fermatAffineParam_def :
    fermatAffineParam =
      Pi.single (M := fun _ : AffineCubicExponent ↦ ℂ) (⟨0, by simp⟩ : AffineCubicExponent)
        (-1 : ℂ) := by
  rfl

/-- `affineCubicPoly fermatAffineParam` equals `x₁³ + x₂³ + x₃³ + 1`. -/
@[simp, grind =]
theorem affineCubicPoly_fermatAffineParam :
    affineCubicPoly fermatAffineParam = (∑ i : Fin 3, MvPolynomial.X i ^ 3) + 1 := by
  rw [affineCubicPoly_def, fermatAffineParam_def]
  have hsum :
      (∑ α : AffineCubicExponent,
        MvPolynomial.C
          (Pi.single (M := fun _ : AffineCubicExponent ↦ ℂ)
            (⟨0, by simp⟩ : AffineCubicExponent) (-1 : ℂ) α) *
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) 1) =
      (-1 : MvPolynomial (Fin 3) ℂ) := by
    rw [Finset.sum_eq_single (⟨0, by simp⟩ : AffineCubicExponent)]
    · have h0 : (Finsupp.equivFunOnFinite.symm (0 : Fin 3 → ℕ)) = 0 := by ext i; simp
      simp [h0]
    · intro α _ hne
      simp [Pi.single_eq_of_ne hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsum, sub_neg_eq_add]

/-- The affine Fermat surface `1 + x₁³ + x₂³ + x₃³ = 0` lies in `affineCubicSmoothLocus`. -/
theorem fermatAffineParam_mem_affineCubicSmoothLocus :
    fermatAffineParam ∈ affineCubicSmoothLocus := by
  rw [mem_affineCubicSmoothLocus_iff]
  intro x hx
  rw [mem_affineCubicZeroLocus_iff, affineCubicPoly_fermatAffineParam, map_add, map_sum,
    map_one, Fin.sum_univ_three] at hx
  simp only [map_pow, MvPolynomial.eval_X] at hx
  have hpderiv (i : Fin 3) :
      MvPolynomial.eval x (MvPolynomial.pderiv i (affineCubicPoly fermatAffineParam)) =
        3 * x i ^ 2 := by
    rw [affineCubicPoly_fermatAffineParam, map_add, MvPolynomial.pderiv_one, add_zero,
      Fin.sum_univ_three, map_add, map_add]
    fin_cases i <;> simp
  by_contra! hall
  have hx0 : x 0 = 0 := by
    have h0 := hall 0
    rw [hpderiv 0] at h0
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (by norm_num))
  have hx1 : x 1 = 0 := by
    have h1 := hall 1
    rw [hpderiv 1] at h1
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))
  have hx2 : x 2 = 0 := by
    have h2 := hall 2
    rw [hpderiv 2] at h2
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  rw [hx0, hx1, hx2] at hx
  norm_num at hx

end AffineCubicFamily

/-! ### Part 3: Weighted `ℂˣ`-Action, Differential Forms, and Degree Formulas -/

section WeightedScaling

/-- Coordinate scaling `(x₁, x₂, x₃) ↦ (a⁻¹ x₁, a⁻¹ x₂, a⁻¹ x₃)` on `ℂ³` for `a ∈ ℂˣ`. -/
noncomputable def affineCoordScale (a : ℂˣ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  (a⁻¹ : ℂ) • x

/-- Definitional unfolding of `affineCoordScale`. -/
theorem affineCoordScale_def (a : ℂˣ) (x : Fin 3 → ℂ) :
    affineCoordScale a x = (a⁻¹ : ℂ) • x := by
  rfl

/-- Coordinate evaluation of `affineCoordScale`. -/
@[simp, grind =]
theorem affineCoordScale_apply (a : ℂˣ) (x : Fin 3 → ℂ) (i : Fin 3) :
    affineCoordScale a x i = (a : ℂ)⁻¹ * x i := by
  rfl

/-- Identity element acts trivially on `ℂ³`. -/
@[simp, grind =]
theorem affineCoordScale_one (x : Fin 3 → ℂ) : affineCoordScale 1 x = x := by
  ext i
  simp

/-- Multiplicativity of `affineCoordScale`. -/
theorem affineCoordScale_mul (a b : ℂˣ) (x : Fin 3 → ℂ) :
    affineCoordScale (a * b) x = affineCoordScale a (affineCoordScale b x) := by
  ext i
  simp
  ring

/-- Induced `ℂˣ`-action `(t • a)_α = t_α a^{3 - deg(x^α)}` on the parameter space `ℂ¹⁰`. -/
def affineParamAct (t : AffineCubicExponent → ℂ) (a : ℂˣ) : AffineCubicExponent → ℂ :=
  fun α ↦ t α * (a : ℂ) ^ (3 - ∑ i, α.1 i)

/-- Definitional unfolding of `affineParamAct`. -/
theorem affineParamAct_def (t : AffineCubicExponent → ℂ) (a : ℂˣ) :
    affineParamAct t a = fun α ↦ t α * (a : ℂ) ^ (3 - ∑ i, α.1 i) := by
  rfl

/-- Coordinate evaluation of `affineParamAct`. -/
@[simp, grind =]
theorem affineParamAct_apply (t : AffineCubicExponent → ℂ) (a : ℂˣ)
    (α : AffineCubicExponent) :
    affineParamAct t a α = t α * (a : ℂ) ^ (3 - ∑ i, α.1 i) := by
  rfl

/-- `1 ∈ ℂˣ` acts trivially on `AffineCubicExponent → ℂ`. -/
@[simp, grind =]
theorem affineParamAct_one (t : AffineCubicExponent → ℂ) : affineParamAct t 1 = t := by
  ext α
  simp

/-- Right-action associativity `(t • a) • b = t • (a * b)` on `AffineCubicExponent → ℂ`. -/
theorem affineParamAct_mul (t : AffineCubicExponent → ℂ) (a b : ℂˣ) :
    affineParamAct (affineParamAct t a) b = affineParamAct t (a * b) := by
  ext α
  simp [mul_pow, mul_assoc]

/-- Weighted homogeneity identity `f_t(a⁻¹ x) = a⁻³ f_{t • a}(x)` for `a ∈ ℂˣ`. -/
theorem eval_affineCubicPoly_coordScale (t : AffineCubicExponent → ℂ) (a : ℂˣ)
    (x : Fin 3 → ℂ) :
    MvPolynomial.eval (affineCoordScale a x) (affineCubicPoly t) =
      (a : ℂ)⁻¹ ^ 3 * MvPolynomial.eval x (affineCubicPoly (affineParamAct t a)) := by
  rw [eval_affineCubicPoly, eval_affineCubicPoly, mul_sub]
  congr 1
  · simp only [affineCoordScale_apply, mul_pow, ← Finset.mul_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hprod :
        (∏ i : Fin 3, (affineCoordScale a x i) ^ α.1 i) =
          (a : ℂ)⁻¹ ^ (∑ i : Fin 3, α.1 i) * ∏ i : Fin 3, x i ^ α.1 i := by
      simp only [affineCoordScale_apply, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
    have hdeg : (∑ i : Fin 3, α.1 i) + (3 - ∑ i : Fin 3, α.1 i) = 3 :=
      Nat.add_sub_of_le (le_trans α.2 (by decide))
    have hpow :
        (a : ℂ)⁻¹ ^ 3 * (a : ℂ) ^ (3 - ∑ i : Fin 3, α.1 i) =
          (a : ℂ)⁻¹ ^ (∑ i : Fin 3, α.1 i) := by
      calc
        (a : ℂ)⁻¹ ^ 3 * (a : ℂ) ^ (3 - ∑ i : Fin 3, α.1 i)
            = (a : ℂ)⁻¹ ^ ((∑ i : Fin 3, α.1 i) + (3 - ∑ i : Fin 3, α.1 i)) *
                (a : ℂ) ^ (3 - ∑ i : Fin 3, α.1 i) := by rw [hdeg]
        _ = (a : ℂ)⁻¹ ^ (∑ i : Fin 3, α.1 i) *
              (((a : ℂ)⁻¹ * (a : ℂ)) ^ (3 - ∑ i : Fin 3, α.1 i)) := by
            rw [pow_add, mul_assoc, ← mul_pow]
        _ = (a : ℂ)⁻¹ ^ (∑ i : Fin 3, α.1 i) := by
            rw [inv_mul_cancel₀ a.ne_zero, one_pow, mul_one]
    rw [hprod, affineParamAct_apply]
    calc
      t α * ((a : ℂ)⁻¹ ^ (∑ i : Fin 3, α.1 i) * ∏ i : Fin 3, x i ^ α.1 i)
          = (t α * ((a : ℂ)⁻¹ ^ 3 * (a : ℂ) ^ (3 - ∑ i : Fin 3, α.1 i))) *
              ∏ i : Fin 3, x i ^ α.1 i := by rw [hpow, mul_assoc]
      _ = (a : ℂ)⁻¹ ^ 3 * (t α * (a : ℂ) ^ (3 - ∑ i : Fin 3, α.1 i) *
            ∏ i : Fin 3, x i ^ α.1 i) := by ring

/-- Explicit bijection `h : X_{t • a} ≃ X_t` induced by
`(x₁, x₂, x₃) ↦ (a⁻¹ x₁, a⁻¹ x₂, a⁻¹ x₃)`. -/
noncomputable def affineCubicEquiv (t : AffineCubicExponent → ℂ) (a : ℂˣ) :
    affineCubicZeroLocus (affineParamAct t a) ≃ affineCubicZeroLocus t where
  toFun p :=
    ⟨affineCoordScale a p.1, by
      rw [mem_affineCubicZeroLocus_iff, eval_affineCubicPoly_coordScale,
        mem_affineCubicZeroLocus_iff.mp p.2, mul_zero]⟩
  invFun q :=
    ⟨affineCoordScale a⁻¹ q.1, by
      rw [mem_affineCubicZeroLocus_iff, eval_affineCubicPoly_coordScale,
        affineParamAct_mul, mul_inv_cancel, affineParamAct_one,
        mem_affineCubicZeroLocus_iff.mp q.2, mul_zero]⟩
  left_inv p := by
    ext i
    change (affineCoordScale a⁻¹ (affineCoordScale a p.1)) i = p.1 i
    rw [← affineCoordScale_mul, inv_mul_cancel, affineCoordScale_one]
  right_inv q := by
    ext i
    change (affineCoordScale a (affineCoordScale a⁻¹ q.1)) i = q.1 i
    rw [← affineCoordScale_mul, mul_inv_cancel, affineCoordScale_one]

/-- Forward application of `affineCubicEquiv`. -/
@[simp, grind =]
theorem affineCubicEquiv_apply (t : AffineCubicExponent → ℂ) (a : ℂˣ)
    (p : affineCubicZeroLocus (affineParamAct t a)) :
    (affineCubicEquiv t a p).1 = affineCoordScale a p.1 := by
  rfl

/-- Inverse application of `affineCubicEquiv`. -/
@[simp, grind =]
theorem affineCubicEquiv_symm_apply (t : AffineCubicExponent → ℂ) (a : ℂˣ)
    (q : affineCubicZeroLocus t) :
    ((affineCubicEquiv t a).symm q).1 = affineCoordScale a⁻¹ q.1 := by
  rfl

/-- Pullback scaling weight `a^{3 - deg(x^β)}` of `x^β dx / f_t^2` under `h : X_{t • a} → X_t`. -/
noncomputable def formScaleWeight (degBeta : ℕ) (a : ℂˣ) : ℂ :=
  (a : ℂ) ^ (3 - (degBeta : ℤ))

/-- Definitional unfolding of `formScaleWeight`. -/
theorem formScaleWeight_def (degBeta : ℕ) (a : ℂˣ) :
    formScaleWeight degBeta a = (a : ℂ) ^ (3 - (degBeta : ℤ)) := by
  rfl

/-- Period integral scaling weight `a^{deg(x^β) - 3}` under `t ↦ t • a`. -/
noncomputable def periodScaleWeight (degBeta : ℕ) (a : ℂˣ) : ℂ :=
  (a : ℂ) ^ ((degBeta : ℤ) - 3)

/-- Definitional unfolding of `periodScaleWeight`. -/
theorem periodScaleWeight_def (degBeta : ℕ) (a : ℂˣ) :
    periodScaleWeight degBeta a = (a : ℂ) ^ ((degBeta : ℤ) - 3) := by
  rfl

/-- Algebraic pullback factor `(a⁻¹)^{degBeta} * (a⁻¹)^3 * (((a⁻¹)^3)^2)⁻¹ = a^{3 - degBeta}` of
`x^β dx / f_t^2` under `(x₁, x₂, x₃) ↦ (a⁻¹ x₁, a⁻¹ x₂, a⁻¹ x₃)`. -/
theorem formScaleWeight_eq (degBeta : ℕ) (a : ℂˣ) :
    ((a : ℂ)⁻¹ ^ degBeta) * ((a : ℂ)⁻¹ ^ 3) * (((a : ℂ)⁻¹ ^ 3) ^ 2)⁻¹ =
      formScaleWeight degBeta a := by
  have ha : (a : ℂ) ≠ 0 := a.ne_zero
  rw [formScaleWeight_def]
  calc
    ((a : ℂ)⁻¹ ^ degBeta) * ((a : ℂ)⁻¹ ^ 3) * (((a : ℂ)⁻¹ ^ 3) ^ 2)⁻¹
        = (a : ℂ) ^ (-(degBeta : ℤ)) * (a : ℂ) ^ (-3 : ℤ) * (a : ℂ) ^ (6 : ℤ) := by
          simp [zpow_neg]
          ring
    _ = (a : ℂ) ^ (-(degBeta : ℤ) + (-3 : ℤ) + (6 : ℤ)) := by
          rw [← zpow_add₀ ha, ← zpow_add₀ ha]
    _ = (a : ℂ) ^ (3 - (degBeta : ℤ)) := by
          congr 1
          ring

/-- `formScaleWeight` and `periodScaleWeight` are multiplicative inverses. -/
@[simp, grind =]
theorem formScaleWeight_mul_periodScaleWeight (degBeta : ℕ) (a : ℂˣ) :
    formScaleWeight degBeta a * periodScaleWeight degBeta a = 1 := by
  rw [formScaleWeight_def, periodScaleWeight_def, ← zpow_add₀ a.ne_zero]
  have hexp : (3 - (degBeta : ℤ)) + ((degBeta : ℤ) - 3) = 0 := by ring
  rw [hexp, zpow_zero]

/-- Degree `(d - 1)^{n + 1} d` of the discriminant `Δ` of a degree-`d` hypersurface in `n + 1`
homogeneous variables. -/
def fermatDiscriminantDegree (n d : ℕ) : ℕ :=
  (d - 1) ^ (n + 1) * d

/-- Definitional unfolding of `fermatDiscriminantDegree`. -/
theorem fermatDiscriminantDegree_def (n d : ℕ) :
    fermatDiscriminantDegree n d = (d - 1) ^ (n + 1) * d := by
  rfl

/-- For cubic surfaces (`n = 2`, `d = 3`), the discriminant degree is `(3 - 1)^3 * 3 = 24`. -/
@[simp, grind =]
theorem fermatDiscriminantDegree_two_three : fermatDiscriminantDegree 2 3 = 24 := by
  decide

/-- Degree `(45 + deg(x^β)) * i` of the numerator polynomial `p_i` in
`\tilde p_i = p_i / Δ^{2i}`. -/
def numeratorPolyDegree (i degBeta : ℕ) : ℕ :=
  (45 + degBeta) * i

/-- Definitional unfolding of `numeratorPolyDegree`. -/
theorem numeratorPolyDegree_def (i degBeta : ℕ) :
    numeratorPolyDegree i degBeta = (45 + degBeta) * i := by
  rfl

/-- Weighted degree balance `deg(p_i) - 2 i deg(Δ) = i (deg(x^β) - 3)` for `deg(Δ) = 24`. -/
theorem numeratorPolyDegree_sub_discriminant (i degBeta : ℕ) :
    (numeratorPolyDegree i degBeta : ℤ) -
        2 * i * (fermatDiscriminantDegree 2 3 : ℤ) =
      i * ((degBeta : ℤ) - 3) := by
  simp only [numeratorPolyDegree_def, fermatDiscriminantDegree_two_three]
  push_cast
  ring

end WeightedScaling

/-! ### Part 4: Galois `ℚ[[t]]`-Rationality of the Characteristic Polynomial of Line Periods -/

section GaloisRationality

/-- Formal characteristic polynomial `\prod_k (X - p_{ij}(k, t))` over `ℚ(ζ₆)[[t]]`. -/
noncomputable def formalPeriodCharPoly (i j : Fin 4) :
    Polynomial (MvPowerSeries CubicExponent (CyclotomicField 6 ℚ)) :=
  ∏ k : FermatLineIndex, (Polynomial.X - Polynomial.C (pSeries k i j))

/-- Definitional unfolding of `formalPeriodCharPoly`. -/
theorem formalPeriodCharPoly_def (i j : Fin 4) : formalPeriodCharPoly i j =
    ∏ k : FermatLineIndex, (Polynomial.X - Polynomial.C (pSeries k i j)) := rfl

/-- `formalPeriodCharPoly i j` is a monic polynomial. -/
theorem formalPeriodCharPoly_monic (i j : Fin 4) : (formalPeriodCharPoly i j).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (pSeries k i j)

/-- `formalPeriodCharPoly i j` has natural degree `27`. -/
theorem formalPeriodCharPoly_natDegree (i j : Fin 4) :
    (formalPeriodCharPoly i j).natDegree = 27 := by
  rw [formalPeriodCharPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (pSeries k i j)]
  simp [card_fermatLineIndex]

private lemma cubeRootNegOne_symm (z : { z : CyclotomicField 6 ℚ // z ^ 3 = -1 }) :
    cubeRootNegOne (cubeRootNegOneEquiv.symm z) = z.1 :=
  congrArg Subtype.val (cubeRootNegOneEquiv.apply_symm_apply z)

/-- Permutation of `Fin 3` induced by `σ ∈ Gal(ℚ(ζ₆)/ℚ)` via `cubeRootNegOneEquiv`. -/
noncomputable def galActCubeRootNegOne
    (σ : CyclotomicField 6 ℚ ≃ₐ[ℚ] CyclotomicField 6 ℚ) : Equiv.Perm (Fin 3) where
  toFun u := cubeRootNegOneEquiv.symm
    ⟨σ (cubeRootNegOne u), by rw [← map_pow, cubeRootNegOne_pow_three, map_neg, map_one]⟩
  invFun u := cubeRootNegOneEquiv.symm
    ⟨σ.symm (cubeRootNegOne u), by rw [← map_pow, cubeRootNegOne_pow_three, map_neg, map_one]⟩
  left_inv u := injective_cubeRootNegOne <| by
    rw [cubeRootNegOne_symm]; change σ.symm (cubeRootNegOne (cubeRootNegOneEquiv.symm _)) = _
    rw [cubeRootNegOne_symm, σ.symm_apply_apply]
  right_inv u := injective_cubeRootNegOne <| by
    rw [cubeRootNegOne_symm]; change σ (cubeRootNegOne (cubeRootNegOneEquiv.symm _)) = _
    rw [cubeRootNegOne_symm, σ.apply_symm_apply]

@[simp, grind =] theorem cubeRootNegOne_galActCubeRootNegOne
    (σ : CyclotomicField 6 ℚ ≃ₐ[ℚ] CyclotomicField 6 ℚ) (u : Fin 3) :
    cubeRootNegOne (galActCubeRootNegOne σ u) = σ (cubeRootNegOne u) := cubeRootNegOne_symm _

/-- Galois permutation of `FermatLineIndex` fixing `partition` and acting on `(root₁, root₂)`. -/
noncomputable def galActFermatLineIndex
    (σ : CyclotomicField 6 ℚ ≃ₐ[ℚ] CyclotomicField 6 ℚ) : Equiv.Perm FermatLineIndex where
  toFun k := ⟨k.partition, galActCubeRootNegOne σ k.root₁, galActCubeRootNegOne σ k.root₂⟩
  invFun k :=
    ⟨k.partition, (galActCubeRootNegOne σ).symm k.root₁, (galActCubeRootNegOne σ).symm k.root₂⟩
  left_inv k := by cases k; simp
  right_inv k := by cases k; simp

@[simp, grind =] theorem galActFermatLineIndex_ζ₁
    (σ : CyclotomicField 6 ℚ ≃ₐ[ℚ] CyclotomicField 6 ℚ) (k : FermatLineIndex) :
    (galActFermatLineIndex σ k).ζ₁ = σ k.ζ₁ := cubeRootNegOne_galActCubeRootNegOne σ k.root₁
@[simp, grind =] theorem galActFermatLineIndex_ζ₂
    (σ : CyclotomicField 6 ℚ ≃ₐ[ℚ] CyclotomicField 6 ℚ) (k : FermatLineIndex) :
    (galActFermatLineIndex σ k).ζ₂ = σ k.ζ₂ := cubeRootNegOne_galActCubeRootNegOne σ k.root₂

/-- Every `ℚ`-automorphism `σ` permutes `pCoeff k i j a` via `galActFermatLineIndex σ`. -/
theorem map_pCoeff_galAct (σ : CyclotomicField 6 ℚ ≃ₐ[ℚ] CyclotomicField 6 ℚ)
    (k : FermatLineIndex) (i j : Fin 4) (a : CubicExponent →₀ ℕ) :
    σ (pCoeff k i j a) = pCoeff (galActFermatLineIndex σ k) i j a := by
  have hadm : IsAdmissibleExponent (galActFermatLineIndex σ k) i j a ↔
      IsAdmissibleExponent k i j a := Iff.rfl
  have hn : (galActFermatLineIndex σ k).nCoord = k.nCoord := rfl
  rw [pCoeff_def, pCoeff_def]; simp only [hadm, hn]; split_ifs with h
  · rw [map_mul, map_mul, map_pow, map_pow, σ.commutes, galActFermatLineIndex_ζ₁,
      galActFermatLineIndex_ζ₂]
  · exact map_zero σ

/-- `formalPeriodCharPoly i j` is invariant under every `ℚ`-automorphism of `ℚ(ζ₆)`. -/
theorem map_formalPeriodCharPoly_galois (σ : CyclotomicField 6 ℚ ≃ₐ[ℚ] CyclotomicField 6 ℚ)
    (i j : Fin 4) :
    (formalPeriodCharPoly i j).map (MvPowerSeries.map σ.toRingHom) = formalPeriodCharPoly i j := by
  have hmap (k : FermatLineIndex) :
      MvPowerSeries.map σ.toRingHom (pSeries k i j) = pSeries (galActFermatLineIndex σ k) i j :=
    MvPowerSeries.ext fun a ↦ map_pCoeff_galAct σ k i j a
  rw [formalPeriodCharPoly_def, ← Polynomial.coe_mapRingHom, map_prod]
  simp_rw [Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hmap]
  exact Fintype.prod_equiv (galActFermatLineIndex σ) _ _ fun _ ↦ rfl

/-- Any element of `CyclotomicField 6 ℚ` fixed by all `ℚ`-automorphisms lies in `ℚ`. -/
theorem mem_range_algebraMap_of_galois_fixed (x : CyclotomicField 6 ℚ)
    (hx : ∀ σ : CyclotomicField 6 ℚ ≃ₐ[ℚ] CyclotomicField 6 ℚ, σ x = x) :
    x ∈ Set.range (algebraMap ℚ (CyclotomicField 6 ℚ)) := by
  let : NeZero (6 : ℚ) := ⟨by norm_num⟩
  let : IsCyclotomicExtension {6} ℚ (CyclotomicField 6 ℚ) :=
    CyclotomicField.isCyclotomicExtension 6 ℚ
  have := IsCyclotomicExtension.isGalois {6} ℚ (CyclotomicField 6 ℚ)
  have := IsCyclotomicExtension.finiteDimensional {6} ℚ (CyclotomicField 6 ℚ)
  exact (IsGalois.mem_range_algebraMap_iff_fixed x).mpr hx

/-- Every Taylor coefficient of `(formalPeriodCharPoly i j).coeff d` lies in `ℚ`. -/
theorem coeff_formalPeriodCharPoly_mem_range_algebraMap (i j : Fin 4) (d : ℕ)
    (a : CubicExponent →₀ ℕ) : MvPowerSeries.coeff a ((formalPeriodCharPoly i j).coeff d) ∈
      Set.range (algebraMap ℚ (CyclotomicField 6 ℚ)) :=
  mem_range_algebraMap_of_galois_fixed _ fun σ ↦ by
    simpa [Polynomial.coeff_map, MvPowerSeries.coeff_map] using
      congrArg (fun Q ↦ MvPowerSeries.coeff a (Q.coeff d)) (map_formalPeriodCharPoly_galois σ i j)

private lemma exists_monic_map_eq_of_mem_range {R S : Type*} [CommRing R] [Nontrivial R]
    [CommRing S] {f : R →+* S} (hf : Function.Injective f) {Q : Polynomial S} (hmon : Q.Monic)
    (hdeg : Q.natDegree = 27) (hmem : ∀ d, Q.coeff d ∈ Set.range f) :
    ∃ P : Polynomial R, P.Monic ∧ P.natDegree = 27 ∧ P.map f = Q := by
  let c : ℕ → R := fun d ↦ (hmem d).choose
  have hc (d : ℕ) : f (c d) = Q.coeff d := (hmem d).choose_spec
  have hc27 : c 27 = 1 := hf (by rw [hc 27, ← hdeg, hmon.coeff_natDegree, map_one])
  let P : Polynomial R := ∑ d ∈ Finset.range 28, Polynomial.monomial d (c d)
  have hP (d : ℕ) : P.coeff d = if d < 28 then c d else 0 := by
    simp [P, Finsupp.single_apply]
  have hP27 : P.coeff 27 = 1 := by rw [hP, ite_eq_left (by decide), hc27]
  have hPdeg : P.natDegree = 27 := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ by rw [hP, ite_eq_right (by omega)])
    (Polynomial.le_natDegree_of_ne_zero (hP27.symm ▸ one_ne_zero))
  refine ⟨P, by rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hPdeg, hP27], hPdeg, ?_⟩
  ext d
  rw [Polynomial.coeff_map, hP]; split_ifs with hd
  · exact hc d
  · rw [map_zero, eq_comm]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- `formalPeriodCharPoly i j` descends to a monic degree-`27` polynomial over `ℚ[[t]]`. -/
theorem exists_rational_formalPeriodCharPoly (i j : Fin 4) :
    ∃ P : Polynomial (MvPowerSeries CubicExponent ℚ), P.Monic ∧ P.natDegree = 27 ∧
      P.map (MvPowerSeries.map (algebraMap ℚ (CyclotomicField 6 ℚ))) =
        formalPeriodCharPoly i j := by
  let ι := algebraMap ℚ (CyclotomicField 6 ℚ)
  have hinj : Function.Injective (MvPowerSeries.map (σ := CubicExponent) ι) := fun p q hpq ↦
    MvPowerSeries.ext fun a ↦ ι.injective (by simpa using congrArg (MvPowerSeries.coeff a) hpq)
  exact exists_monic_map_eq_of_mem_range hinj (formalPeriodCharPoly_monic i j)
    (formalPeriodCharPoly_natDegree i j) fun d ↦
      ⟨fun a ↦ (coeff_formalPeriodCharPoly_mem_range_algebraMap i j d a).choose,
        MvPowerSeries.ext fun a ↦
          (coeff_formalPeriodCharPoly_mem_range_algebraMap i j d a).choose_spec⟩

/-- The nontrivial `ℚ`-automorphism of `CyclotomicField 6 ℚ` sending `zeta6 ↦ zeta6 ^ 5`. -/
noncomputable def conjAut : CyclotomicField 6 ℚ ≃ₐ[ℚ] CyclotomicField 6 ℚ :=
  let : NeZero (6 : ℚ) := ⟨by norm_num⟩
  let : IsCyclotomicExtension {6} ℚ (CyclotomicField 6 ℚ) :=
    CyclotomicField.isCyclotomicExtension 6 ℚ
  (isPrimitiveRoot_zeta6.powerBasis ℚ).equivOfMinpoly
    ((isPrimitiveRoot_zeta6.pow_of_coprime 5 (by decide)).powerBasis ℚ) (by
      simp only [IsPrimitiveRoot.powerBasis_gen]
      exact (Polynomial.cyclotomic_eq_minpoly_rat isPrimitiveRoot_zeta6 (by norm_num)).symm.trans
        (Polynomial.cyclotomic_eq_minpoly_rat
          (isPrimitiveRoot_zeta6.pow_of_coprime 5 (by decide)) (by norm_num)))

@[simp, grind =] theorem conjAut_zeta6 : conjAut zeta6 = zeta6 ^ 5 := by
  let : NeZero (6 : ℚ) := ⟨by norm_num⟩
  let : IsCyclotomicExtension {6} ℚ (CyclotomicField 6 ℚ) :=
    CyclotomicField.isCyclotomicExtension 6 ℚ
  simpa [conjAut, IsPrimitiveRoot.powerBasis_gen] using
    (isPrimitiveRoot_zeta6.powerBasis ℚ).equivOfMinpoly_gen
      ((isPrimitiveRoot_zeta6.pow_of_coprime 5 (by decide)).powerBasis ℚ) _

/-- Complex conjugation maps `cyclotomic6ToComplex zeta6` to `cyclotomic6ToComplex (zeta6 ^ 5)`. -/
theorem conj_cyclotomic6ToComplex_zeta6 :
    starRingEnd ℂ (cyclotomic6ToComplex zeta6) = cyclotomic6ToComplex (zeta6 ^ 5) := by
  rw [← Complex.inv_eq_conj norm_cyclotomic6ToComplex_zeta6]
  exact inv_eq_of_mul_eq_one_right (by
    rw [← map_mul, show zeta6 * zeta6 ^ 5 = zeta6 ^ 6 by ring, isPrimitiveRoot_zeta6.pow_eq_one,
      map_one])

private lemma conj_cyclotomic6ToComplex (x : CyclotomicField 6 ℚ) :
    starRingEnd ℂ (cyclotomic6ToComplex x) = cyclotomic6ToComplex (conjAut x) := by
  let : NeZero (6 : ℚ) := ⟨by norm_num⟩
  let : IsCyclotomicExtension {6} ℚ (CyclotomicField 6 ℚ) :=
    CyclotomicField.isCyclotomicExtension 6 ℚ
  let f₁ : CyclotomicField 6 ℚ →ₐ[ℚ] ℂ :=
    { (starRingEnd ℂ).comp cyclotomic6ToComplex.toRingHom with commutes' := fun _ ↦ by simp }
  have hfg : f₁ = cyclotomic6ToComplex.comp conjAut.toAlgHom := by
    apply (isPrimitiveRoot_zeta6.powerBasis ℚ).algHom_ext
    change starRingEnd ℂ (cyclotomic6ToComplex (isPrimitiveRoot_zeta6.powerBasis ℚ).gen) =
      cyclotomic6ToComplex (conjAut (isPrimitiveRoot_zeta6.powerBasis ℚ).gen)
    rw [IsPrimitiveRoot.powerBasis_gen, conj_cyclotomic6ToComplex_zeta6, conjAut_zeta6]
  exact AlgHom.congr_fun hfg x

/-- At real `t`, complex conjugation permutes `pEval` via `galActFermatLineIndex conjAut`. -/
theorem conj_pEval_ofReal (k : FermatLineIndex) (i j : Fin 4) (t : CubicExponent → ℝ) :
    starRingEnd ℂ (pEval k i j (fun α ↦ (t α : ℂ))) =
      pEval (galActFermatLineIndex conjAut k) i j (fun α ↦ (t α : ℂ)) := by
  rw [pEval_def, pEval_def, Complex.conj_tsum]; congr 1; ext a
  rw [pTerm_def, pTerm_def, map_mul, conj_cyclotomic6ToComplex, map_pCoeff_galAct]; congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _), map_prod]
  exact Finset.prod_congr rfl fun α _ ↦ by rw [map_pow, Complex.conj_ofReal]

/-- Every coefficient of `periodCharPoly (fun k ↦ pEval k i j (fun α ↦ (t α : ℂ)))` is real. -/
theorem conj_coeff_periodCharPoly_ofReal (i j : Fin 4) (t : CubicExponent → ℝ) (d : ℕ) :
    starRingEnd ℂ ((periodCharPoly (fun k ↦ pEval k i j (fun α ↦ (t α : ℂ)))).coeff d) =
      (periodCharPoly (fun k ↦ pEval k i j (fun α ↦ (t α : ℂ)))).coeff d := by
  have hmap : (periodCharPoly (fun k ↦ pEval k i j (fun α ↦ (t α : ℂ)))).map (starRingEnd ℂ) =
      periodCharPoly (fun k ↦ pEval k i j (fun α ↦ (t α : ℂ))) := by
    rw [periodCharPoly_def, ← Polynomial.coe_mapRingHom, map_prod]
    simp_rw [Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      conj_pEval_ofReal]
    exact Fintype.prod_equiv (galActFermatLineIndex conjAut) _ _ fun _ ↦ rfl
  simpa [Polynomial.coeff_map] using congrArg (·.coeff d) hmap

/-- On `Metric.ball 0 (1 / 20)`, `pTerm` is summable and `periodCharPoly` descends to `ℝ[X]`. -/
theorem exists_real_periodCharPoly_on_ball (i j : Fin 4) {t : CubicExponent → ℝ}
    (ht : t ∈ Metric.ball (0 : CubicExponent → ℝ) (1 / 20)) :
    (∀ k : FermatLineIndex, Summable (pTerm k i j (fun α ↦ (t α : ℂ)))) ∧
      ∃ P : Polynomial ℝ, P.Monic ∧ P.natDegree = 27 ∧
        P.map (algebraMap ℝ ℂ) = periodCharPoly (fun k ↦ pEval k i j (fun α ↦ (t α : ℂ))) := by
  have ht_norm : ∀ α : CubicExponent, ‖(t α : ℂ)‖ < 1 / 20 := fun α ↦ by
    rw [Complex.norm_real]
    exact (norm_le_pi_norm t α).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  exact ⟨fun k ↦ summable_pEval k i j ht_norm,
    exists_monic_map_eq_of_mem_range Complex.ofReal_injective (periodCharPoly_monic _)
      (periodCharPoly_natDegree _) fun d ↦
        ⟨_, Complex.conj_eq_iff_re.mp (conj_coeff_periodCharPoly_ofReal i j t d)⟩⟩

end GaloisRationality

end Papers.arxiv_2210_13947
