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

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSplit
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The 27 Fermat Lines on the Fermat Cubic Surface and Smooth Cubic Family

Formalization under standard Lean axioms of the degree-3 monomial family of cubic surfaces around
the Fermat surface, the arithmetic operators from Section 1 (`modThree`, `intPart`, `fracPart`,
`fallingRatProd`), the 6th cyclotomic field embedding `cyclotomic6ToComplex : ℚ(ζ₆) →ₐ[ℚ] ℂ`,
and the 27 pairwise distinct Fermat lines lying on the Fermat cubic surface.

## Main declarations

- **Cubic surface family and smoothness**: `Papers.«arxiv-2210.13947».CubicExponent`,
  `Papers.«arxiv-2210.13947».mkCubicExponent`,
  `Papers.«arxiv-2210.13947».cubicExponentEquivFin20`,
  `Papers.«arxiv-2210.13947».card_cubicExponent`,
  `Papers.«arxiv-2210.13947».cubicFamilyPoly`,
  `Papers.«arxiv-2210.13947».isHomogeneous_cubicFamilyPoly`,
  `Papers.«arxiv-2210.13947».cubicSurface`,
  `Papers.«arxiv-2210.13947».cubicSurface_eq_complexProjectiveZeroLocus`,
  `Papers.«arxiv-2210.13947».cubicSmoothLocus`,
  `Papers.«arxiv-2210.13947».zero_mem_cubicSmoothLocus`,
  `Papers.«arxiv-2210.13947».isOpen_cubicSmoothLocus`.
- **Arithmetic operators**: `Papers.«arxiv-2210.13947».modThree`,
  `Papers.«arxiv-2210.13947».intPart`, `Papers.«arxiv-2210.13947».fracPart`,
  `Papers.«arxiv-2210.13947».fallingRatProd`,
  `Papers.«arxiv-2210.13947».fallingRatProd_lt_one`,
  `Papers.«arxiv-2210.13947».fallingRatProd_nat`,
  `Papers.«arxiv-2210.13947».fallingRatProd_add_div_three`.
- **The 27 Fermat lines over `ℚ(ζ₆)`**:
  `Papers.«arxiv-2210.13947».FermatLinePartition`,
  `Papers.«arxiv-2210.13947».zeta6`,
  `Papers.«arxiv-2210.13947».zeta6_pow_three`,
  `Papers.«arxiv-2210.13947».cubeRootNegOne`,
  `Papers.«arxiv-2210.13947».cubeRootNegOneEquiv`,
  `Papers.«arxiv-2210.13947».cyclotomic6ToComplex`,
  `Papers.«arxiv-2210.13947».FermatLineIndex`,
  `Papers.«arxiv-2210.13947».card_fermatLineIndex`,
  `Papers.«arxiv-2210.13947».fermatLineEq₁`,
  `Papers.«arxiv-2210.13947».fermatLineEq₂`,
  `Papers.«arxiv-2210.13947».fermatLine`,
  `Papers.«arxiv-2210.13947».fermatLine_subset_fermatSurface`,
  `Papers.«arxiv-2210.13947».injective_fermatLine`.

## Source correspondence

In `main.tex`:

- `\label{clarakaren2019}` (lines 335--340): `CubicExponent`, `cubicFamilyPoly`, `cubicSurface`,
  `cubicSmoothLocus`, `zero_mem_cubicSmoothLocus`, `isOpen_cubicSmoothLocus`.
- Lines 341--348: `modThree`, `intPart`, `fracPart`, `fallingRatProd`, `FermatLinePartition`,
  `zeta6`, `cubeRootNegOne`, `FermatLineIndex`.
- `\label{CarolinePilar}` (lines 461--471): `fermatLineEq₁`, `fermatLineEq₂`, `fermatLine`,
  `fermatLine_subset_fermatSurface`, `injective_fermatLine`.

## Formalization notes

See `Papers.«arxiv-2210.13947».FermatSeries` for compiling counterexamples to
`\label{CarolinePilar2022}` (hardcoded coordinate indices) and `\label{main}` (divergence on
`cubicSmoothLocus`).
-/

@[expose] public section

namespace Papers.arxiv_2210_13947

open scoped LinearAlgebra.Projectivization

/-! ### Part 1: Degree-3 Monomial Index Set and Cubic Surface Family -/

section CubicFamily

/-- Degree-3 monomial exponent vectors in 4 homogeneous variables `x₀, x₁, x₂, x₃`. -/
abbrev CubicExponent : Type := { α : Fin 4 → ℕ // ∑ i, α i = 3 }

/-- Smart constructor for `CubicExponent` from four natural numbers summing to `3`. -/
def mkCubicExponent (a b c d : ℕ) (h : a + b + c + d = 3) : CubicExponent :=
  ⟨fun | 0 => a | 1 => b | 2 => c | 3 => d, by simpa [Fin.sum_univ_four] using h⟩

/-- Coordinate evaluation of `mkCubicExponent` at `0, 1, 2, 3`. -/
@[simp, grind =]
theorem mkCubicExponent_val (a b c d : ℕ) (h : a + b + c + d = 3) :
    (mkCubicExponent a b c d h).1 = (fun | 0 => a | 1 => b | 2 => c | 3 => d) := by
  rfl

/-- Forward map `CubicExponent → Fin 20` in lexicographic order. -/
def cubicExponentToFin20 (α : CubicExponent) : Fin 20 :=
  match α.1 0, α.1 1, α.1 2, α.1 3 with
  | 3, 0, 0, 0 => 0
  | 2, 1, 0, 0 => 1
  | 2, 0, 1, 0 => 2
  | 2, 0, 0, 1 => 3
  | 1, 2, 0, 0 => 4
  | 1, 1, 1, 0 => 5
  | 1, 1, 0, 1 => 6
  | 1, 0, 2, 0 => 7
  | 1, 0, 1, 1 => 8
  | 1, 0, 0, 2 => 9
  | 0, 3, 0, 0 => 10
  | 0, 2, 1, 0 => 11
  | 0, 2, 0, 1 => 12
  | 0, 1, 2, 0 => 13
  | 0, 1, 1, 1 => 14
  | 0, 1, 0, 2 => 15
  | 0, 0, 3, 0 => 16
  | 0, 0, 2, 1 => 17
  | 0, 0, 1, 2 => 18
  | 0, 0, 0, 3 => 19
  | _, _, _, _ => 0

/-- Inverse map `Fin 20 → CubicExponent`. -/
def fin20ToCubicExponent (k : Fin 20) : CubicExponent :=
  match k.1 with
  | 0 => mkCubicExponent 3 0 0 0 rfl
  | 1 => mkCubicExponent 2 1 0 0 rfl
  | 2 => mkCubicExponent 2 0 1 0 rfl
  | 3 => mkCubicExponent 2 0 0 1 rfl
  | 4 => mkCubicExponent 1 2 0 0 rfl
  | 5 => mkCubicExponent 1 1 1 0 rfl
  | 6 => mkCubicExponent 1 1 0 1 rfl
  | 7 => mkCubicExponent 1 0 2 0 rfl
  | 8 => mkCubicExponent 1 0 1 1 rfl
  | 9 => mkCubicExponent 1 0 0 2 rfl
  | 10 => mkCubicExponent 0 3 0 0 rfl
  | 11 => mkCubicExponent 0 2 1 0 rfl
  | 12 => mkCubicExponent 0 2 0 1 rfl
  | 13 => mkCubicExponent 0 1 2 0 rfl
  | 14 => mkCubicExponent 0 1 1 1 rfl
  | 15 => mkCubicExponent 0 1 0 2 rfl
  | 16 => mkCubicExponent 0 0 3 0 rfl
  | 17 => mkCubicExponent 0 0 2 1 rfl
  | 18 => mkCubicExponent 0 0 1 2 rfl
  | _ => mkCubicExponent 0 0 0 3 rfl

private lemma left_inv_cubic_aux {a b c d : ℕ} (h : a + b + c + d = 3) :
    fin20ToCubicExponent (cubicExponentToFin20 (mkCubicExponent a b c d h)) =
      mkCubicExponent a b c d h := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
    (rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;>
      first | (exfalso; omega) |
        (rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
          first | (exfalso; omega) |
            (rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
              first | (exfalso; omega) | rfl)))

/-- Explicit bijection between `CubicExponent` and `Fin 20`. -/
def cubicExponentEquivFin20 : CubicExponent ≃ Fin 20 where
  toFun := cubicExponentToFin20
  invFun := fin20ToCubicExponent
  left_inv α := by
    have hsum : α.1 0 + α.1 1 + α.1 2 + α.1 3 = 3 := by
      simpa [Fin.sum_univ_four] using α.2
    have hα : α = mkCubicExponent (α.1 0) (α.1 1) (α.1 2) (α.1 3) hsum :=
      Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
    conv_lhs => rw [hα]
    conv_rhs => rw [hα]
    exact left_inv_cubic_aux hsum
  right_inv i := by fin_cases i <;> rfl

/-- Scoped `Fintype` instance on `CubicExponent` induced by `cubicExponentEquivFin20`. -/
scoped instance : Fintype CubicExponent :=
  Fintype.ofEquiv (Fin 20) cubicExponentEquivFin20.symm

/-- Scoped `Nonempty` instance on `CubicExponent`. -/
scoped instance : Nonempty CubicExponent :=
  ⟨cubicExponentEquivFin20.symm 0⟩

/-- There are exactly `20` degree-3 monomials in `4` variables. -/
theorem card_cubicExponent : Fintype.card CubicExponent = 20 := by
  rw [Fintype.card_congr cubicExponentEquivFin20, Fintype.card_fin]

/-- The universal family of cubic homogeneous forms around the Fermat cubic:
`F_t(x) = x₀³ + x₁³ + x₂³ + x₃³ - ∑ α, t_α x^α`. -/
noncomputable def cubicFamilyPoly {R : Type*} [CommRing R] (t : CubicExponent → R) :
    MvPolynomial (Fin 4) R :=
  MvPolynomial.fermatPoly 3 4 -
    ∑ α : CubicExponent, MvPolynomial.C (t α) *
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) 1

/-- Definitional unfolding of `cubicFamilyPoly`. -/
theorem cubicFamilyPoly_def {R : Type*} [CommRing R] (t : CubicExponent → R) :
    cubicFamilyPoly t = MvPolynomial.fermatPoly 3 4 -
      ∑ α : CubicExponent, MvPolynomial.C (t α) *
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) 1 := by
  rfl

/-- Every member of `cubicFamilyPoly` is homogeneous of degree `3`. -/
theorem isHomogeneous_cubicFamilyPoly {R : Type*} [CommRing R] (t : CubicExponent → R) :
    (cubicFamilyPoly t).IsHomogeneous 3 := by
  rw [cubicFamilyPoly_def]
  refine (MvPolynomial.isHomogeneous_fermatPoly 3 4).sub ?_
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ ↦ ?_
  have hdeg : (Finsupp.equivFunOnFinite.symm α.1).degree = 3 := by
    rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)]
    · simpa using α.2
    · intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi]
  have hm : (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) (1 : R)).IsHomogeneous 3 :=
    MvPolynomial.isHomogeneous_monomial (1 : R) hdeg
  simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (t α)).mul hm

/-- At `t = 0`, `cubicFamilyPoly 0` reduces to the Fermat cubic `MvPolynomial.fermatPoly 3 4`. -/
@[simp, grind =]
theorem cubicFamilyPoly_zero {R : Type*} [CommRing R] :
    cubicFamilyPoly (0 : CubicExponent → R) = MvPolynomial.fermatPoly 3 4 := by
  simp [cubicFamilyPoly_def]

/-- Evaluation of `cubicFamilyPoly t` at `v : Fin 4 → R`. -/
@[simp, grind =]
theorem eval_cubicFamilyPoly {R : Type*} [CommRing R] (t : CubicExponent → R) (v : Fin 4 → R) :
    MvPolynomial.eval v (cubicFamilyPoly t) =
      (∑ i : Fin 4, v i ^ 3) - ∑ α : CubicExponent, t α * ∏ i : Fin 4, v i ^ α.1 i := by
  rw [cubicFamilyPoly_def, map_sub, MvPolynomial.eval_fermatPoly, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  rfl

/-- Complex projective cubic surface `X_t ⊆ ℂℙ³` cut out by `cubicFamilyPoly t`. -/
noncomputable def cubicSurface (t : CubicExponent → ℂ) : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  (cubicFamilyPoly t).hypersurfaceLocus

/-- Definitional unfolding of `cubicSurface`. -/
theorem cubicSurface_def (t : CubicExponent → ℂ) :
    cubicSurface t = (cubicFamilyPoly t).hypersurfaceLocus := by
  rfl

/-- Membership characterization for `cubicSurface`. -/
@[simp, grind =]
theorem mem_cubicSurface_iff {t : CubicExponent → ℂ} {p : ℙ ℂ (Fin 4 → ℂ)} :
    p ∈ cubicSurface t ↔ ∀ v ∈ p.submodule, MvPolynomial.eval v (cubicFamilyPoly t) = 0 :=
  MvPolynomial.mem_hypersurfaceLocus_iff

/-- Homogeneous-coordinate membership characterization for `cubicSurface`. -/
theorem mk_mem_cubicSurface_iff (t : CubicExponent → ℂ) (v : Fin 4 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ cubicSurface t ↔ MvPolynomial.eval v (cubicFamilyPoly t) = 0 :=
  MvPolynomial.mk_mem_hypersurfaceLocus_iff (isHomogeneous_cubicFamilyPoly t) v hv

/-- `cubicSurface t` agrees with `TauCeti.complexProjectiveZeroLocus`. -/
theorem cubicSurface_eq_complexProjectiveZeroLocus (t : CubicExponent → ℂ) :
    cubicSurface t = TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ cubicFamilyPoly t) :=
  MvPolynomial.hypersurfaceLocus_eq_complexProjectiveZeroLocus (cubicFamilyPoly t)

/-- Smooth locus `\T ⊆ ℂ²⁰` of parameters `t` defining a smooth cubic surface. -/
def cubicSmoothLocus : Set (CubicExponent → ℂ) :=
  { t | MvPolynomial.IsSmoothHypersurfaceForm 3 (cubicFamilyPoly t) }

/-- Definitional unfolding of `cubicSmoothLocus`. -/
theorem cubicSmoothLocus_def :
    cubicSmoothLocus = { t | MvPolynomial.IsSmoothHypersurfaceForm 3 (cubicFamilyPoly t) } := by
  rfl

/-- Membership characterization for `cubicSmoothLocus`. -/
@[simp, grind =]
theorem mem_cubicSmoothLocus_iff {t : CubicExponent → ℂ} :
    t ∈ cubicSmoothLocus ↔ MvPolynomial.IsSmoothHypersurfaceForm 3 (cubicFamilyPoly t) := by
  rfl

/-- The Fermat parameter `t = 0` belongs to `cubicSmoothLocus`. -/
theorem zero_mem_cubicSmoothLocus : (0 : CubicExponent → ℂ) ∈ cubicSmoothLocus := by
  rw [mem_cubicSmoothLocus_iff, cubicFamilyPoly_zero]
  exact MvPolynomial.isSmoothHypersurfaceForm_fermatPoly (by norm_num : (3 : ℂ) ≠ 0)

private lemma continuous_eval_pderiv_cubicFamilyPoly (i : Fin 4) :
    Continuous fun p : (CubicExponent → ℂ) × (Fin 4 → ℂ) ↦
      MvPolynomial.eval p.2 (MvPolynomial.pderiv i (cubicFamilyPoly p.1)) := by
  have heq : (fun p : (CubicExponent → ℂ) × (Fin 4 → ℂ) ↦
      MvPolynomial.eval p.2 (MvPolynomial.pderiv i (cubicFamilyPoly p.1))) =
      fun p ↦ MvPolynomial.eval p.2 (MvPolynomial.pderiv i (MvPolynomial.fermatPoly 3 4)) -
        ∑ α : CubicExponent, p.1 α * MvPolynomial.eval p.2 (MvPolynomial.pderiv i
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) 1)) := by
    ext ⟨t, v⟩
    rw [cubicFamilyPoly_def, map_sub, map_sum, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C]
  rw [heq]
  refine Continuous.sub ((MvPolynomial.continuous_eval _).comp continuous_snd) ?_
  have hterm : ∀ α : CubicExponent,
      Continuous fun p : (CubicExponent → ℂ) × (Fin 4 → ℂ) ↦
        p.1 α * MvPolynomial.eval p.2 (MvPolynomial.pderiv i
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) 1)) := fun α ↦
    ((continuous_apply α).comp continuous_fst).mul
      ((MvPolynomial.continuous_eval _).comp continuous_snd)
  exact Finset.univ.induction_on (by simpa using continuous_const) fun α s hα ih ↦ by
    simp_rw [Finset.sum_insert hα]
    exact (hterm α).add ih

/-- The smooth locus `cubicSmoothLocus` is open in `CubicExponent → ℂ`. -/
theorem isOpen_cubicSmoothLocus : IsOpen cubicSmoothLocus := by
  let U : Set ((CubicExponent → ℂ) × (Fin 4 → ℂ)) :=
    { p | ∃ i : Fin 4, MvPolynomial.eval p.2 (MvPolynomial.pderiv i (cubicFamilyPoly p.1)) ≠ 0 }
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋃ i : Fin 4,
        (fun p : (CubicExponent → ℂ) × (Fin 4 → ℂ) ↦
          MvPolynomial.eval p.2 (MvPolynomial.pderiv i (cubicFamilyPoly p.1))) ⁻¹' ({0}ᶜ) := by
      ext p; simp [U]
    rw [hU_eq]
    exact isOpen_iUnion fun i ↦
      isClosed_singleton.isOpen_compl.preimage (continuous_eval_pderiv_cubicFamilyPoly i)
  have hmem_iff (t : CubicExponent → ℂ) :
      t ∈ cubicSmoothLocus ↔ ({t} ×ˢ Metric.sphere (0 : Fin 4 → ℂ) 1) ⊆ U := by
    rw [mem_cubicSmoothLocus_iff,
      MvPolynomial.isSmoothHypersurfaceForm_iff_forall_exists_pderiv_ne_zero
        (by norm_num : (3 : ℂ) ≠ 0)]
    refine ⟨fun ⟨_, hgrad⟩ p hp ↦ ?_, fun hsub ↦ ⟨isHomogeneous_cubicFamilyPoly t, fun v hv ↦ ?_⟩⟩
    · rcases hp with ⟨rfl, hv_sph⟩
      have hv_ne : p.2 ≠ 0 := fun h0 ↦ by
        have h1 : (1 : ℝ) = 0 := by simpa [h0] using (Metric.mem_sphere.mp hv_sph).symm
        norm_num at h1
      exact hgrad p.2 hv_ne
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let c : ℂ := ((‖v‖ : ℝ) : ℂ)⁻¹
      have hw_sph : c • v ∈ Metric.sphere (0 : Fin 4 → ℂ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
      obtain ⟨i, hi⟩ := hsub (Set.mk_mem_prod rfl hw_sph)
      refine ⟨i, fun h0 ↦ hi ?_⟩
      have hhom : (MvPolynomial.pderiv i (cubicFamilyPoly t)).IsHomogeneous 2 :=
        (isHomogeneous_cubicFamilyPoly t).pderiv
      rw [hhom.eval_smul, h0, mul_zero]
  rw [isOpen_iff_forall_mem_open]
  intro t ht
  obtain ⟨V, W, hV_open, _, htV, hW_sub, hVW_sub⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : Fin 4 → ℂ) 1) hU_open
      ((hmem_iff t).mp ht)
  refine ⟨V, fun t' ht' ↦ (hmem_iff t').mpr ?_, hV_open, Set.singleton_subset_iff.mp htV⟩
  exact (Set.prod_mono (Set.singleton_subset_iff.mpr ht') hW_sub).trans hVW_sub

end CubicFamily

/-! ### Part 2: Arithmetic Operators from Section 1 -/

section ArithmeticOperators

/-- Canonical residue modulo `3` in `{0, 1, 2}` (`\bar n` in the source). -/
def modThree (n : ℤ) : ℕ := (n % 3).toNat

/-- Definitional unfolding of `modThree`. -/
theorem modThree_def (n : ℤ) : modThree n = (n % 3).toNat := by rfl

@[simp] theorem modThree_zero : modThree 0 = 0 := rfl
@[simp] theorem modThree_one : modThree 1 = 1 := rfl
@[simp] theorem modThree_two : modThree 2 = 2 := rfl

/-- Integer cast of `modThree n` equals `n % 3` (guarding `Int.toNat` via `Int.emod_nonneg`). -/
@[simp, grind =]
theorem intCast_modThree (n : ℤ) : (modThree n : ℤ) = n % 3 :=
  Int.toNat_of_nonneg (Int.emod_nonneg n (by norm_num))

/-- `modThree` on a natural number reduces to `n % 3`. -/
@[simp, grind =]
theorem modThree_natCast (n : ℕ) : modThree (n : ℤ) = n % 3 := by
  rw [modThree_def, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← Int.natCast_mod, Int.toNat_natCast]

/-- `modThree n` is always at most `2`. -/
theorem modThree_le_two (n : ℤ) : modThree n ≤ 2 := by
  have h0 : 0 ≤ n % 3 := Int.emod_nonneg n (by norm_num)
  have h3 : n % 3 < 3 := Int.emod_lt_of_pos n (by norm_num)
  rw [modThree_def]
  omega

/-- `modThree n` is strictly less than `3`. -/
theorem modThree_lt_three (n : ℤ) : modThree n < 3 :=
  Nat.lt_succ_of_le (modThree_le_two n)

/-- `(modThree n : ℤ)` is congruent to `n` modulo `3`. -/
theorem intCast_modThree_modEq (n : ℤ) : (modThree n : ℤ) ≡ n [ZMOD 3] := by
  rw [intCast_modThree]
  exact Int.mod_modEq n 3

/-- Adding a multiple of `3` preserves `modThree`. -/
theorem modThree_add_mul_three (n k : ℤ) : modThree (n + 3 * k) = modThree n := by
  rw [modThree_def, Int.add_mul_emod_self_left, modThree_def]

/-- Integer part `[r]` of a rational number `r` (`Nat.floor r`). -/
def intPart (r : ℚ) : ℕ := Nat.floor r

/-- Definitional unfolding of `intPart`. -/
theorem intPart_def (r : ℚ) : intPart r = Nat.floor r := by rfl

/-- Fractional part `{r}` of a rational number `r` (`Int.fract r`). -/
def fracPart (r : ℚ) : ℚ := Int.fract r

/-- Definitional unfolding of `fracPart`. -/
theorem fracPart_def (r : ℚ) : fracPart r = Int.fract r := by rfl

/-- For `0 ≤ r`, `(intPart r : ℚ) ≤ r`. -/
theorem intPart_le {r : ℚ} (hr : 0 ≤ r) : (intPart r : ℚ) ≤ r :=
  Nat.floor_le hr

/-- For any `r : ℚ`, `r < intPart r + 1`. -/
theorem lt_intPart_add_one (r : ℚ) : r < (intPart r : ℚ) + 1 :=
  Nat.lt_floor_add_one r

private lemma intFloor_eq_natFloor {r : ℚ} (hr : 0 ≤ r) : ⌊r⌋ = (Nat.floor r : ℤ) :=
  Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hr, by exact_mod_cast Nat.lt_floor_add_one r⟩

/-- For `0 ≤ r`, `fracPart r = r - intPart r`. -/
theorem fracPart_eq_sub_intPart {r : ℚ} (hr : 0 ≤ r) : fracPart r = r - (intPart r : ℚ) := by
  rw [fracPart_def, intPart_def, Int.fract, intFloor_eq_natFloor hr, Int.cast_natCast]

/-- `0 ≤ fracPart r` for all `r : ℚ`. -/
theorem fracPart_nonneg (r : ℚ) : 0 ≤ fracPart r :=
  Int.fract_nonneg r

/-- `fracPart r < 1` for all `r : ℚ`. -/
theorem fracPart_lt_one (r : ℚ) : fracPart r < 1 :=
  Int.fract_lt_one r

/-- Exact integer part of `(3 * q + r) / 3` when `r < 3`. -/
theorem intPart_add_div_three {q r : ℕ} (hr : r < 3) :
    intPart (((3 * q + r : ℕ) : ℚ) / 3) = q := by
  rw [intPart_def, Nat.floor_eq_iff (by positivity)]
  have hr_q : (r : ℚ) < 3 := by exact_mod_cast hr
  push_cast
  constructor <;> linarith

/-- Exact fractional part of `(3 * q + r) / 3` when `r < 3`. -/
theorem fracPart_add_div_three {q r : ℕ} (hr : r < 3) :
    fracPart (((3 * q + r : ℕ) : ℚ) / 3) = (r : ℚ) / 3 := by
  rw [fracPart_eq_sub_intPart (by positivity), intPart_add_div_three hr]
  push_cast
  ring

/-- Falling rational product `\langle r \rangle = \prod_{s=1}^{[r]} (r - s)`. -/
def fallingRatProd (r : ℚ) : ℚ :=
  ∏ s ∈ Finset.Icc 1 (Nat.floor r), (r - (s : ℚ))

/-- Definitional unfolding of `fallingRatProd`. -/
theorem fallingRatProd_def (r : ℚ) :
    fallingRatProd r = ∏ s ∈ Finset.Icc 1 (Nat.floor r), (r - (s : ℚ)) := by
  rfl

/-- For `r < 1`, `fallingRatProd r = 1`. -/
theorem fallingRatProd_lt_one {r : ℚ} (hr₁ : r < 1) : fallingRatProd r = 1 := by
  have hfl : Nat.floor r = 0 := Nat.floor_eq_zero.mpr hr₁
  simp [fallingRatProd_def, hfl]

/-- For a positive integer `n ≥ 1`, `fallingRatProd (n : ℚ) = 0`. -/
theorem fallingRatProd_nat {n : ℕ} (hn : 1 ≤ n) : fallingRatProd (n : ℚ) = 0 := by
  rw [fallingRatProd_def, Nat.floor_natCast]
  exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) (by simp)

/-- One-step shift recurrence `fallingRatProd (r + 1) = r * fallingRatProd r` for `0 ≤ r`. -/
theorem fallingRatProd_add_one {r : ℚ} (hr : 0 ≤ r) :
    fallingRatProd (r + 1) = r * fallingRatProd r := by
  rw [fallingRatProd_def, fallingRatProd_def, Nat.floor_add_one hr]
  have hIcc : Finset.Icc 1 (Nat.floor r + 1) =
      insert 1 ((Finset.Icc 1 (Nat.floor r)).map ⟨Nat.succ, Nat.succ_injective⟩) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr ⟨s - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨t, ⟨ht1, ht2⟩, rfl⟩) <;> omega
  rw [hIcc, Finset.prod_insert]
  · simp only [Nat.cast_one, add_sub_cancel_right, Finset.prod_map, Function.Embedding.coeFn_mk]
    congr 1
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    push_cast
    ring
  · simp

/-- Key factorial bound: for `r ∈ {1, 2}` and `x = (3 * q + r) / 3`,
`0 < fallingRatProd x ≤ q!`. -/
theorem fallingRatProd_add_div_three (q : ℕ) {r : ℕ} (hr : r = 1 ∨ r = 2) :
    0 < fallingRatProd (((3 * q + r : ℕ) : ℚ) / 3) ∧
      fallingRatProd (((3 * q + r : ℕ) : ℚ) / 3) ≤ (q.factorial : ℚ) := by
  have hr_nat : 0 < r := by rcases hr with rfl | rfl <;> omega
  have hr_lt : (r : ℚ) / 3 < 1 := by rcases hr with rfl | rfl <;> norm_num
  induction q with
  | zero =>
    have hlt : ((3 * 0 + r : ℕ) : ℚ) / 3 < 1 := by simpa using hr_lt
    rw [fallingRatProd_lt_one hlt]
    norm_num
  | succ q ih =>
    have hstep : ((3 * (q + 1) + r : ℕ) : ℚ) / 3 = ((3 * q + r : ℕ) : ℚ) / 3 + 1 := by
      push_cast; ring
    rw [hstep, fallingRatProd_add_one (by positivity)]
    set y : ℚ := ((3 * q + r : ℕ) : ℚ) / 3
    have hy_pos : 0 < y := by dsimp [y]; positivity
    have hy_le : y ≤ ((q + 1 : ℕ) : ℚ) := by
      have hy_eq : y = (q : ℚ) + (r : ℚ) / 3 := by dsimp [y]; push_cast; ring
      push_cast
      linarith [hr_lt]
    refine ⟨mul_pos hy_pos ih.1, ?_⟩
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_le_mul hy_le ih.2 ih.1.le (by positivity)

end ArithmeticOperators

/-! ### Part 3: The 27 Fermat Line Indices, `ℚ(ζ₆)`, and the 27 Fermat Lines -/

section FermatLinesSection

/-- The three coordinate pairings `({\bf m}, {\bf n}, {\bf l}) ∈ {(1,2,3), (2,1,3), (3,1,2)}`
indexing the three families of 9 lines on the Fermat cubic surface. -/
inductive FermatLinePartition : Type
  | oneTwoThree
  | twoOneThree
  | threeOneTwo
  deriving DecidableEq

/-- Explicit equivalence `FermatLinePartition ≃ Fin 3`. -/
def FermatLinePartition.equivFin3 : FermatLinePartition ≃ Fin 3 where
  toFun
    | .oneTwoThree => 0
    | .twoOneThree => 1
    | .threeOneTwo => 2
  invFun
    | 0 => .oneTwoThree
    | 1 => .twoOneThree
    | 2 => .threeOneTwo
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype FermatLinePartition :=
  Fintype.ofEquiv (Fin 3) FermatLinePartition.equivFin3.symm

/-- There are `3` partition types for Fermat lines. -/
theorem card_fermatLinePartition : Fintype.card FermatLinePartition = 3 := by
  rw [Fintype.card_congr FermatLinePartition.equivFin3, Fintype.card_fin]

/-- The coordinate `{\bf m}` paired with `0` in `FermatLinePartition`. -/
def FermatLinePartition.mCoord : FermatLinePartition → Fin 4
  | .oneTwoThree => 1
  | .twoOneThree => 2
  | .threeOneTwo => 3

/-- The smaller coordinate `{\bf n}` of the complementary pair in `FermatLinePartition`. -/
def FermatLinePartition.nCoord : FermatLinePartition → Fin 4
  | .oneTwoThree => 2
  | .twoOneThree => 1
  | .threeOneTwo => 1

/-- The larger coordinate `{\bf l}` of the complementary pair in `FermatLinePartition`. -/
def FermatLinePartition.lCoord : FermatLinePartition → Fin 4
  | .oneTwoThree => 3
  | .twoOneThree => 3
  | .threeOneTwo => 2

@[simp] theorem FermatLinePartition.mCoord_oneTwoThree :
    FermatLinePartition.oneTwoThree.mCoord = 1 := rfl
@[simp] theorem FermatLinePartition.mCoord_twoOneThree :
    FermatLinePartition.twoOneThree.mCoord = 2 := rfl
@[simp] theorem FermatLinePartition.mCoord_threeOneTwo :
    FermatLinePartition.threeOneTwo.mCoord = 3 := rfl
@[simp] theorem FermatLinePartition.nCoord_oneTwoThree :
    FermatLinePartition.oneTwoThree.nCoord = 2 := rfl
@[simp] theorem FermatLinePartition.nCoord_twoOneThree :
    FermatLinePartition.twoOneThree.nCoord = 1 := rfl
@[simp] theorem FermatLinePartition.nCoord_threeOneTwo :
    FermatLinePartition.threeOneTwo.nCoord = 1 := rfl
@[simp] theorem FermatLinePartition.lCoord_oneTwoThree :
    FermatLinePartition.oneTwoThree.lCoord = 3 := rfl
@[simp] theorem FermatLinePartition.lCoord_twoOneThree :
    FermatLinePartition.twoOneThree.lCoord = 3 := rfl
@[simp] theorem FermatLinePartition.lCoord_threeOneTwo :
    FermatLinePartition.threeOneTwo.lCoord = 2 := rfl

/-- Permutation sending `(0, 1, 2, 3) ↦ (0, p.mCoord, p.nCoord, p.lCoord)`. -/
def FermatLinePartition.perm (p : FermatLinePartition) : Equiv.Perm (Fin 4) where
  toFun | 0 => 0 | 1 => p.mCoord | 2 => p.nCoord | 3 => p.lCoord
  invFun :=
    match p with
    | .oneTwoThree => id
    | .twoOneThree => fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
    | .threeOneTwo => fun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1
  left_inv i := by cases p <;> fin_cases i <;> rfl
  right_inv i := by cases p <;> fin_cases i <;> rfl

@[simp] theorem FermatLinePartition.perm_zero (p : FermatLinePartition) : p.perm 0 = 0 := rfl
@[simp] theorem FermatLinePartition.perm_one (p : FermatLinePartition) : p.perm 1 = p.mCoord := rfl
@[simp] theorem FermatLinePartition.perm_two (p : FermatLinePartition) : p.perm 2 = p.nCoord := rfl
@[simp]
theorem FermatLinePartition.perm_three (p : FermatLinePartition) : p.perm 3 = p.lCoord := rfl

/-- The coordinate `{\bf m}` determines `FermatLinePartition` uniquely. -/
theorem FermatLinePartition.mCoord_injective :
    Function.Injective FermatLinePartition.mCoord := by
  intro p₁ p₂ h; cases p₁ <;> cases p₂ <;> simp_all [FermatLinePartition.mCoord]

/-- `p.mCoord ≠ 0` for all `p : FermatLinePartition`. -/
theorem FermatLinePartition.mCoord_ne_zero (p : FermatLinePartition) : p.mCoord ≠ 0 := by
  cases p <;> decide

/-- `p.nCoord ≠ 0` for all `p : FermatLinePartition`. -/
theorem FermatLinePartition.nCoord_ne_zero (p : FermatLinePartition) : p.nCoord ≠ 0 := by
  cases p <;> decide

/-- `p.lCoord ≠ 0` for all `p : FermatLinePartition`. -/
theorem FermatLinePartition.lCoord_ne_zero (p : FermatLinePartition) : p.lCoord ≠ 0 := by
  cases p <;> decide

/-- `p.mCoord ≠ p.nCoord` for all `p : FermatLinePartition`. -/
theorem FermatLinePartition.mCoord_ne_nCoord (p : FermatLinePartition) : p.mCoord ≠ p.nCoord := by
  cases p <;> decide

/-- `p.mCoord ≠ p.lCoord` for all `p : FermatLinePartition`. -/
theorem FermatLinePartition.mCoord_ne_lCoord (p : FermatLinePartition) : p.mCoord ≠ p.lCoord := by
  cases p <;> decide

/-- `p.nCoord ≠ p.lCoord` for all `p : FermatLinePartition`. -/
theorem FermatLinePartition.nCoord_ne_lCoord (p : FermatLinePartition) : p.nCoord ≠ p.lCoord := by
  cases p <;> decide

/-- `p.nCoord < p.lCoord` for all `p : FermatLinePartition`. -/
theorem FermatLinePartition.nCoord_lt_lCoord (p : FermatLinePartition) : p.nCoord < p.lCoord := by
  cases p <;> decide

/-- Distinguished primitive 6th root of unity in `CyclotomicField 6 ℚ`. -/
noncomputable def zeta6 : CyclotomicField 6 ℚ :=
  let : NeZero (6 : ℚ) := ⟨by norm_num⟩
  let : IsCyclotomicExtension {6} ℚ (CyclotomicField 6 ℚ) :=
    CyclotomicField.isCyclotomicExtension 6 ℚ
  IsCyclotomicExtension.zeta 6 ℚ (CyclotomicField 6 ℚ)

/-- Definitional unfolding of `zeta6`. -/
theorem zeta6_def :
    zeta6 =
      @IsCyclotomicExtension.zeta 6 ⟨by decide⟩ ℚ (CyclotomicField 6 ℚ) _ _ _
        (@CyclotomicField.isCyclotomicExtension 6 ⟨by decide⟩ ℚ _ ⟨by norm_num⟩) := by
  rfl

/-- `zeta6` is a primitive 6th root of unity in `CyclotomicField 6 ℚ`. -/
theorem isPrimitiveRoot_zeta6 : IsPrimitiveRoot zeta6 6 := by
  let : NeZero (6 : ℚ) := ⟨by norm_num⟩
  let : IsCyclotomicExtension {6} ℚ (CyclotomicField 6 ℚ) :=
    CyclotomicField.isCyclotomicExtension 6 ℚ
  exact IsCyclotomicExtension.zeta_spec 6 ℚ (CyclotomicField 6 ℚ)

/-- `zeta6 ^ 3 = -1` in `CyclotomicField 6 ℚ`. -/
theorem zeta6_pow_three : zeta6 ^ 3 = -1 := by
  have h2 : IsPrimitiveRoot (zeta6 ^ 3) 2 := by
    have hp := isPrimitiveRoot_zeta6.pow_of_dvd (by norm_num : (3 : ℕ) ≠ 0) (by norm_num : 3 ∣ 6)
    simpa [show 6 / 3 = 2 from rfl] using hp
  exact h2.eq_neg_one_of_two_right

/-- The three cube roots of `-1` in `CyclotomicField 6 ℚ`, indexed by `u : Fin 3`. -/
noncomputable def cubeRootNegOne (u : Fin 3) : CyclotomicField 6 ℚ :=
  zeta6 ^ (2 * u.1 + 1)

/-- Definitional unfolding of `cubeRootNegOne`. -/
theorem cubeRootNegOne_def (u : Fin 3) : cubeRootNegOne u = zeta6 ^ (2 * u.1 + 1) := by rfl

/-- Every `cubeRootNegOne u` satisfies `z ^ 3 = -1`. -/
@[simp, grind =]
theorem cubeRootNegOne_pow_three (u : Fin 3) : cubeRootNegOne u ^ 3 = -1 := by
  rw [cubeRootNegOne_def, ← pow_mul, mul_comm (2 * u.1 + 1) 3, pow_mul, zeta6_pow_three]
  exact Odd.neg_one_pow ⟨u.1, rfl⟩

/-- `cubeRootNegOne` is injective on `Fin 3`. -/
theorem injective_cubeRootNegOne : Function.Injective cubeRootNegOne := by
  intro u v huv
  have hu : 2 * u.1 + 1 < 6 := by omega
  have hv : 2 * v.1 + 1 < 6 := by omega
  have heq : 2 * u.1 + 1 = 2 * v.1 + 1 := isPrimitiveRoot_zeta6.pow_inj hu hv huv
  exact Fin.ext (by omega)

/-- `cubeRootNegOne` gives a bijection `Fin 3 → { z : CyclotomicField 6 ℚ // z ^ 3 = -1 }`. -/
theorem bijective_cubeRootNegOne :
    Function.Bijective (fun u : Fin 3 ↦ (⟨cubeRootNegOne u, cubeRootNegOne_pow_three u⟩ :
      { z : CyclotomicField 6 ℚ // z ^ 3 = -1 })) := by
  refine ⟨fun u v h ↦ injective_cubeRootNegOne (congrArg Subtype.val h), ?_⟩
  rintro ⟨z, hz⟩
  have hz6 : z ^ 6 = 1 := by
    calc
      z ^ 6 = (z ^ 3) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hz]
      _ = 1 := by norm_num
  obtain ⟨k, hk6, rfl⟩ := isPrimitiveRoot_zeta6.eq_pow_of_pow_eq_one hz6
  have hneg : (-1 : CyclotomicField 6 ℚ) ^ k = -1 := by
    conv_lhs => rw [← zeta6_pow_three]
    rw [← pow_mul, mul_comm 3 k, pow_mul, hz]
  have hk_odd : Odd k := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    rw [heven.neg_one_pow] at hneg
    norm_num at hneg
  obtain ⟨m, rfl⟩ := hk_odd
  refine ⟨⟨m, by omega⟩, Subtype.ext ?_⟩
  simp [cubeRootNegOne_def]

/-- Explicit equivalence between `Fin 3` and the cube roots of `-1` in `CyclotomicField 6 ℚ`. -/
noncomputable def cubeRootNegOneEquiv : Fin 3 ≃ { z : CyclotomicField 6 ℚ // z ^ 3 = -1 } :=
  Equiv.ofBijective _ bijective_cubeRootNegOne

/-- Canonical `ℚ`-algebra embedding `CyclotomicField 6 ℚ →ₐ[ℚ] ℂ` sending
`zeta6 ↦ exp (π i / 3)`. -/
noncomputable def cyclotomic6ToComplex : CyclotomicField 6 ℚ →ₐ[ℚ] ℂ :=
  let : NeZero (6 : ℚ) := ⟨by norm_num⟩
  let : IsCyclotomicExtension {6} ℚ (CyclotomicField 6 ℚ) :=
    CyclotomicField.isCyclotomicExtension 6 ℚ
  (isPrimitiveRoot_zeta6.embeddingsEquivPrimitiveRoots ℂ
    (Polynomial.cyclotomic.irreducible_rat (by norm_num : 0 < 6))).symm
    ⟨Complex.exp (Real.pi * Complex.I / 3), by
      rw [mem_primitiveRoots (by norm_num : 0 < 6)]
      have harg : Real.pi * Complex.I / 3 = 2 * Real.pi * Complex.I / 6 := by ring
      rw [harg]
      exact Complex.isPrimitiveRoot_exp 6 (by norm_num)⟩

/-- `cyclotomic6ToComplex` maps `zeta6` to `Complex.exp (Real.pi * Complex.I / 3)`. -/
@[simp, grind =]
theorem cyclotomic6ToComplex_zeta6 :
    cyclotomic6ToComplex zeta6 = Complex.exp (Real.pi * Complex.I / 3) := by
  let : NeZero (6 : ℚ) := ⟨by norm_num⟩
  let : IsCyclotomicExtension {6} ℚ (CyclotomicField 6 ℚ) :=
    CyclotomicField.isCyclotomicExtension 6 ℚ
  have h := isPrimitiveRoot_zeta6.embeddingsEquivPrimitiveRoots_apply_coe ℂ
    (Polynomial.cyclotomic.irreducible_rat (by norm_num : 0 < 6)) cyclotomic6ToComplex
  rw [cyclotomic6ToComplex, Equiv.apply_symm_apply] at h
  exact h.symm

/-- `‖cyclotomic6ToComplex zeta6‖ = 1`. -/
@[grind =]
theorem norm_cyclotomic6ToComplex_zeta6 : ‖cyclotomic6ToComplex zeta6‖ = 1 := by
  rw [cyclotomic6ToComplex_zeta6,
    show (Real.pi : ℂ) * Complex.I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every `cyclotomic6ToComplex (cubeRootNegOne u)` has norm `1`. -/
@[simp, grind =]
theorem norm_cyclotomic6ToComplex_cubeRootNegOne (u : Fin 3) :
    ‖cyclotomic6ToComplex (cubeRootNegOne u)‖ = 1 := by
  rw [cubeRootNegOne_def, map_pow, norm_pow, norm_cyclotomic6ToComplex_zeta6, one_pow]

/-- Every `cyclotomic6ToComplex (cubeRootNegOne u)` satisfies `z ^ 3 = -1`. -/
@[simp, grind =]
theorem cyclotomic6ToComplex_cubeRootNegOne_pow_three (u : Fin 3) :
    cyclotomic6ToComplex (cubeRootNegOne u) ^ 3 = -1 := by
  rw [← map_pow, cubeRootNegOne_pow_three, map_neg, map_one]

/-- Index set of the 27 Fermat lines `k = ({\bf m}, {\bf n}, {\bf l}, \zeta_1, \zeta_2)`. -/
@[ext]
structure FermatLineIndex : Type where
  /-- Coordinate pairing `({\bf m}, {\bf n}, {\bf l})`. -/
  partition : FermatLinePartition
  /-- Choice of cube root `\zeta_1` of `-1`. -/
  root₁ : Fin 3
  /-- Choice of cube root `\zeta_2` of `-1`. -/
  root₂ : Fin 3
  deriving DecidableEq

/-- Explicit equivalence `FermatLineIndex ≃ FermatLinePartition × Fin 3 × Fin 3`. -/
def fermatLineIndexEquiv : FermatLineIndex ≃ FermatLinePartition × Fin 3 × Fin 3 where
  toFun k := (k.partition, k.root₁, k.root₂)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv k := by cases k; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

instance : Fintype FermatLineIndex :=
  Fintype.ofEquiv (FermatLinePartition × Fin 3 × Fin 3) fermatLineIndexEquiv.symm

/-- There are `27` Fermat line indices. -/
theorem card_fermatLineIndex : Fintype.card FermatLineIndex = 27 := by
  rw [Fintype.card_congr fermatLineIndexEquiv, Fintype.card_prod, Fintype.card_prod,
    card_fermatLinePartition, Fintype.card_fin]

/-- Coordinate `{\bf m}` of a Fermat line index. -/
def FermatLineIndex.mCoord (k : FermatLineIndex) : Fin 4 := k.partition.mCoord

/-- Coordinate `{\bf n}` of a Fermat line index. -/
def FermatLineIndex.nCoord (k : FermatLineIndex) : Fin 4 := k.partition.nCoord

/-- Coordinate `{\bf l}` of a Fermat line index. -/
def FermatLineIndex.lCoord (k : FermatLineIndex) : Fin 4 := k.partition.lCoord

/-- Coordinate permutation `(0, 1, 2, 3) ↦ (0, k.mCoord, k.nCoord, k.lCoord)`. -/
def FermatLineIndex.perm (k : FermatLineIndex) : Equiv.Perm (Fin 4) := k.partition.perm

/-- Definitional unfolding of `FermatLineIndex.mCoord`. -/
theorem FermatLineIndex.mCoord_def (k : FermatLineIndex) : k.mCoord = k.partition.mCoord := rfl
/-- Definitional unfolding of `FermatLineIndex.nCoord`. -/
theorem FermatLineIndex.nCoord_def (k : FermatLineIndex) : k.nCoord = k.partition.nCoord := rfl
/-- Definitional unfolding of `FermatLineIndex.lCoord`. -/
theorem FermatLineIndex.lCoord_def (k : FermatLineIndex) : k.lCoord = k.partition.lCoord := rfl
@[simp, grind =] theorem FermatLineIndex.perm_zero (k : FermatLineIndex) : k.perm 0 = 0 := rfl
@[simp, grind =] theorem FermatLineIndex.perm_one (k : FermatLineIndex) : k.perm 1 = k.mCoord := rfl
@[simp, grind =] theorem FermatLineIndex.perm_two (k : FermatLineIndex) : k.perm 2 = k.nCoord := rfl
@[simp, grind =]
theorem FermatLineIndex.perm_three (k : FermatLineIndex) : k.perm 3 = k.lCoord := rfl

/-- `k.mCoord ≠ 0` for all `k : FermatLineIndex`. -/
theorem FermatLineIndex.mCoord_ne_zero (k : FermatLineIndex) : k.mCoord ≠ 0 :=
  k.partition.mCoord_ne_zero
/-- `k.nCoord ≠ 0` for all `k : FermatLineIndex`. -/
theorem FermatLineIndex.nCoord_ne_zero (k : FermatLineIndex) : k.nCoord ≠ 0 :=
  k.partition.nCoord_ne_zero
/-- `k.lCoord ≠ 0` for all `k : FermatLineIndex`. -/
theorem FermatLineIndex.lCoord_ne_zero (k : FermatLineIndex) : k.lCoord ≠ 0 :=
  k.partition.lCoord_ne_zero
/-- `k.mCoord ≠ k.nCoord` for all `k : FermatLineIndex`. -/
theorem FermatLineIndex.mCoord_ne_nCoord (k : FermatLineIndex) : k.mCoord ≠ k.nCoord :=
  k.partition.mCoord_ne_nCoord
/-- `k.mCoord ≠ k.lCoord` for all `k : FermatLineIndex`. -/
theorem FermatLineIndex.mCoord_ne_lCoord (k : FermatLineIndex) : k.mCoord ≠ k.lCoord :=
  k.partition.mCoord_ne_lCoord
/-- `k.nCoord ≠ k.lCoord` for all `k : FermatLineIndex`. -/
theorem FermatLineIndex.nCoord_ne_lCoord (k : FermatLineIndex) : k.nCoord ≠ k.lCoord :=
  k.partition.nCoord_ne_lCoord

/-- Algebraic root `\zeta_1 ∈ ℚ(ζ₆)` of `k : FermatLineIndex`. -/
noncomputable def FermatLineIndex.ζ₁ (k : FermatLineIndex) : CyclotomicField 6 ℚ :=
  cubeRootNegOne k.root₁

/-- Algebraic root `\zeta_2 ∈ ℚ(ζ₆)` of `k : FermatLineIndex`. -/
noncomputable def FermatLineIndex.ζ₂ (k : FermatLineIndex) : CyclotomicField 6 ℚ :=
  cubeRootNegOne k.root₂

/-- Complex embedding of `k.ζ₁`. -/
noncomputable def FermatLineIndex.ζ₁C (k : FermatLineIndex) : ℂ :=
  cyclotomic6ToComplex k.ζ₁

/-- Complex embedding of `k.ζ₂`. -/
noncomputable def FermatLineIndex.ζ₂C (k : FermatLineIndex) : ℂ :=
  cyclotomic6ToComplex k.ζ₂

@[simp, grind =] theorem FermatLineIndex.ζ₁C_eq (k : FermatLineIndex) :
    cyclotomic6ToComplex k.ζ₁ = k.ζ₁C := rfl
@[simp, grind =] theorem FermatLineIndex.ζ₂C_eq (k : FermatLineIndex) :
    cyclotomic6ToComplex k.ζ₂ = k.ζ₂C := rfl
@[simp, grind =] theorem FermatLineIndex.ζ₁_pow_three (k : FermatLineIndex) : k.ζ₁ ^ 3 = -1 :=
  cubeRootNegOne_pow_three k.root₁
@[simp, grind =] theorem FermatLineIndex.ζ₂_pow_three (k : FermatLineIndex) : k.ζ₂ ^ 3 = -1 :=
  cubeRootNegOne_pow_three k.root₂
@[simp, grind =] theorem FermatLineIndex.ζ₁C_pow_three (k : FermatLineIndex) : k.ζ₁C ^ 3 = -1 :=
  cyclotomic6ToComplex_cubeRootNegOne_pow_three k.root₁
@[simp, grind =] theorem FermatLineIndex.ζ₂C_pow_three (k : FermatLineIndex) : k.ζ₂C ^ 3 = -1 :=
  cyclotomic6ToComplex_cubeRootNegOne_pow_three k.root₂
@[simp, grind =] theorem FermatLineIndex.norm_ζ₁C (k : FermatLineIndex) : ‖k.ζ₁C‖ = 1 :=
  norm_cyclotomic6ToComplex_cubeRootNegOne k.root₁
@[simp, grind =] theorem FermatLineIndex.norm_ζ₂C (k : FermatLineIndex) : ‖k.ζ₂C‖ = 1 :=
  norm_cyclotomic6ToComplex_cubeRootNegOne k.root₂

/-- `k.ζ₁ ≠ 0` in `CyclotomicField 6 ℚ`. -/
theorem FermatLineIndex.ζ₁_ne_zero (k : FermatLineIndex) : k.ζ₁ ≠ 0 := by
  intro h; have h3 := k.ζ₁_pow_three; rw [h, zero_pow (by norm_num)] at h3; norm_num at h3
/-- `k.ζ₂ ≠ 0` in `CyclotomicField 6 ℚ`. -/
theorem FermatLineIndex.ζ₂_ne_zero (k : FermatLineIndex) : k.ζ₂ ≠ 0 := by
  intro h; have h3 := k.ζ₂_pow_three; rw [h, zero_pow (by norm_num)] at h3; norm_num at h3
/-- `k.ζ₁C ≠ 0` in `ℂ`. -/
theorem FermatLineIndex.ζ₁C_ne_zero (k : FermatLineIndex) : k.ζ₁C ≠ 0 := by
  intro h; have h1 := k.norm_ζ₁C; rw [h, norm_zero] at h1; norm_num at h1
/-- `k.ζ₂C ≠ 0` in `ℂ`. -/
theorem FermatLineIndex.ζ₂C_ne_zero (k : FermatLineIndex) : k.ζ₂C ≠ 0 := by
  intro h; have h1 := k.norm_ζ₂C; rw [h, norm_zero] at h1; norm_num at h1

/-- First defining linear equation `x₀ - ζ₁ x_m` of the Fermat line `k`. -/
noncomputable def fermatLineEq₁ (k : FermatLineIndex) : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 0 - MvPolynomial.C k.ζ₁C * MvPolynomial.X k.mCoord

/-- Second defining linear equation `x_n - ζ₂ x_l` of the Fermat line `k`. -/
noncomputable def fermatLineEq₂ (k : FermatLineIndex) : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X k.nCoord - MvPolynomial.C k.ζ₂C * MvPolynomial.X k.lCoord

/-- `fermatLineEq₁ k` is homogeneous of degree `1`. -/
theorem isHomogeneous_fermatLineEq₁ (k : FermatLineIndex) :
    (fermatLineEq₁ k).IsHomogeneous 1 := by
  have hm : (MvPolynomial.C k.ζ₁C * MvPolynomial.X k.mCoord :
      MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 4) k.ζ₁C).mul (MvPolynomial.isHomogeneous_X ℂ _)
  exact (MvPolynomial.isHomogeneous_X ℂ 0).sub hm

/-- `fermatLineEq₂ k` is homogeneous of degree `1`. -/
theorem isHomogeneous_fermatLineEq₂ (k : FermatLineIndex) :
    (fermatLineEq₂ k).IsHomogeneous 1 := by
  have hm : (MvPolynomial.C k.ζ₂C * MvPolynomial.X k.lCoord :
      MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 4) k.ζ₂C).mul (MvPolynomial.isHomogeneous_X ℂ _)
  exact (MvPolynomial.isHomogeneous_X ℂ k.nCoord).sub hm

/-- Projective Fermat line `\P^1_{k, 0} ⊆ ℂℙ³` cut out by `fermatLineEq₁ k` and
`fermatLineEq₂ k`. -/
noncomputable def fermatLine (k : FermatLineIndex) : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  Projectivization.zeroLocus ![fermatLineEq₁ k, fermatLineEq₂ k]

/-- Definitional unfolding of `fermatLine`. -/
theorem fermatLine_def (k : FermatLineIndex) :
    fermatLine k = Projectivization.zeroLocus ![fermatLineEq₁ k, fermatLineEq₂ k] := by
  rfl

/-- Homogeneous-coordinate membership criterion for `fermatLine k`. -/
theorem mk_mem_fermatLine_iff (k : FermatLineIndex) (v : Fin 4 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ fermatLine k ↔
      v 0 = k.ζ₁C * v k.mCoord ∧ v k.nCoord = k.ζ₂C * v k.lCoord := by
  have hhom : ∀ i : Fin 2, (![fermatLineEq₁ k, fermatLineEq₂ k] i).IsHomogeneous 1 := fun i ↦ by
    fin_cases i
    · exact isHomogeneous_fermatLineEq₁ k
    · exact isHomogeneous_fermatLineEq₂ k
  rw [fermatLine_def, Projectivization.mk_mem_zeroLocus_iff hhom, Fin.forall_fin_two]
  simp [fermatLineEq₁, fermatLineEq₂, sub_eq_zero]

/-- Every Fermat line `\P^1_{k, 0}` lies on the Fermat cubic surface `X_0 = cubicSurface 0`. -/
theorem fermatLine_subset_fermatSurface (k : FermatLineIndex) :
    fermatLine k ⊆ cubicSurface 0 := by
  intro p hp
  rw [← p.mk_rep] at hp ⊢
  obtain ⟨h1, h2⟩ := (mk_mem_fermatLine_iff k p.rep p.rep_ne_zero).mp hp
  rw [mk_mem_cubicSurface_iff, eval_cubicFamilyPoly]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  rw [← Fintype.sum_equiv k.perm (fun i ↦ p.rep (k.perm i) ^ 3) (fun i ↦ p.rep i ^ 3)
    (fun _ ↦ rfl), Fin.sum_univ_four]
  simp only [FermatLineIndex.perm_zero, FermatLineIndex.perm_one, FermatLineIndex.perm_two,
    FermatLineIndex.perm_three]
  rw [h1, h2, mul_pow, mul_pow, k.ζ₁C_pow_three, k.ζ₂C_pow_three]
  ring

private def twoCoordVec (a b : Fin 4) (c : ℂ) : Fin 4 → ℂ :=
  c • Pi.single a 1 + Pi.single b 1

private lemma twoCoordVec_apply_eq {a b : Fin 4} {c : ℂ} (hab : a ≠ b) :
    twoCoordVec a b c a = c ∧ twoCoordVec a b c b = 1 := by
  exact ⟨by simp [twoCoordVec, Pi.single_eq_of_ne hab],
    by simp [twoCoordVec, Pi.single_eq_of_ne hab.symm]⟩

private lemma twoCoordVec_apply_zero {a b s : Fin 4} {c : ℂ} (hsa : s ≠ a) (hsb : s ≠ b) :
    twoCoordVec a b c s = 0 := by
  simp [twoCoordVec, Pi.single_eq_of_ne hsa, Pi.single_eq_of_ne hsb]

/-- The 27 Fermat lines `fermatLine k` (`k : FermatLineIndex`) are pairwise distinct. -/
theorem injective_fermatLine : Function.Injective fermatLine := by
  intro k₁ k₂ heq
  let u := twoCoordVec 0 k₁.mCoord k₁.ζ₁C
  have hu0 : u 0 = k₁.ζ₁C := (twoCoordVec_apply_eq k₁.mCoord_ne_zero.symm).1
  have hum : u k₁.mCoord = 1 := (twoCoordVec_apply_eq k₁.mCoord_ne_zero.symm).2
  have hun : u k₁.nCoord = 0 :=
    twoCoordVec_apply_zero k₁.nCoord_ne_zero k₁.mCoord_ne_nCoord.symm
  have hul : u k₁.lCoord = 0 :=
    twoCoordVec_apply_zero k₁.lCoord_ne_zero k₁.mCoord_ne_lCoord.symm
  have hu_ne : u ≠ 0 := fun h0 ↦ one_ne_zero (hum.symm.trans (congrFun h0 k₁.mCoord))
  have hu_mem₂ : Projectivization.mk ℂ u hu_ne ∈ fermatLine k₂ :=
    heq ▸ (mk_mem_fermatLine_iff k₁ u hu_ne).mpr
      ⟨by rw [hu0, hum, mul_one], by rw [hun, hul, mul_zero]⟩
  obtain ⟨hu_eq₁, _⟩ := (mk_mem_fermatLine_iff k₂ u hu_ne).mp hu_mem₂
  have hm_eq : k₁.mCoord = k₂.mCoord := by
    by_contra hne
    have h0 : u k₂.mCoord = 0 := twoCoordVec_apply_zero k₂.mCoord_ne_zero (Ne.symm hne)
    rw [hu0, h0, mul_zero] at hu_eq₁
    exact k₁.ζ₁C_ne_zero hu_eq₁
  have hpart : k₁.partition = k₂.partition := by
    apply FermatLinePartition.mCoord_injective
    simpa [FermatLineIndex.mCoord_def] using hm_eq
  have hζ₁C : k₁.ζ₁C = k₂.ζ₁C := by
    have hum₂ : u k₂.mCoord = 1 := by rw [← hm_eq, hum]
    rwa [hu0, hum₂, mul_one] at hu_eq₁
  let w := twoCoordVec k₁.nCoord k₁.lCoord k₁.ζ₂C
  have hwn : w k₁.nCoord = k₁.ζ₂C := (twoCoordVec_apply_eq k₁.nCoord_ne_lCoord).1
  have hwl : w k₁.lCoord = 1 := (twoCoordVec_apply_eq k₁.nCoord_ne_lCoord).2
  have hw0 : w 0 = 0 :=
    twoCoordVec_apply_zero k₁.nCoord_ne_zero.symm k₁.lCoord_ne_zero.symm
  have hwm : w k₁.mCoord = 0 :=
    twoCoordVec_apply_zero k₁.mCoord_ne_nCoord k₁.mCoord_ne_lCoord
  have hw_ne : w ≠ 0 := fun h0 ↦ one_ne_zero (hwl.symm.trans (congrFun h0 k₁.lCoord))
  have hw_mem₂ : Projectivization.mk ℂ w hw_ne ∈ fermatLine k₂ :=
    heq ▸ (mk_mem_fermatLine_iff k₁ w hw_ne).mpr
      ⟨by rw [hw0, hwm, mul_zero], by rw [hwn, hwl, mul_one]⟩
  obtain ⟨_, hw_eq₂⟩ := (mk_mem_fermatLine_iff k₂ w hw_ne).mp hw_mem₂
  have hζ₂C : k₁.ζ₂C = k₂.ζ₂C := by
    have hn_eq : k₁.nCoord = k₂.nCoord := by simp [FermatLineIndex.nCoord_def, hpart]
    have hl_eq : k₁.lCoord = k₂.lCoord := by simp [FermatLineIndex.lCoord_def, hpart]
    rwa [← hn_eq, ← hl_eq, hwn, hwl, mul_one] at hw_eq₂
  exact FermatLineIndex.ext hpart
    (injective_cubeRootNegOne (cyclotomic6ToComplex.injective hζ₁C))
    (injective_cubeRootNegOne (cyclotomic6ToComplex.injective hζ₂C))

end FermatLinesSection

end Papers.arxiv_2210_13947
