module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bitsch and Alexandru Constantinescu,
   "The first Cotangent Cohomology Module for Matroids", arXiv:2204.05777 (v1),
   https://arxiv.org/abs/2204.05777. Original paper copyright (c) 2022 William Bitsch and
   Alexandru Constantinescu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2204_05777.OpenSimplices
public import Papers.arxiv_2204_05777.SimplicialMatroids
public import PaperLib.RingTheory.StanleyReisner.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Multigraded First Cotangent Cohomology of Stanley–Reisner Rings

Formalizes Section 2.2 and Section 3 Eq. (3.1) of William Bitsch and Alexandru Constantinescu,
*The first Cotangent Cohomology Module for Matroids* (`arXiv:2204.05777v1`), together with the
combinatorial characterization of multigraded components `T^1_{a - b}(Δ)` due to Altmann and
Christophersen (`[AC00]`).

## Main definitions and results

- `posPart`, `negPart`, `degVec`, `indicatorFinsupp`: decomposition `c = a - b` of multidegrees
  `c : ι → ℤ` into disjointly supported nonnegative parts `a, b : ι →₀ ℕ`.
- `derToIdealHom`, `FirstCotangent`, `IsAlgebraicallyRigid`: the first cotangent cohomology module
  `T^1(Δ) = coker(Der_K(S, S) → Hom_S(I_Δ, K[Δ]))` and algebraic rigidity.
- `gradedDerivationSubmodule`, `gradedIdealHomSubmodule`, `gradedDerToIdealHom`,
  `gradedFirstCotangent`: multigraded pieces `T^1_c(Δ)` for `c : ι → ℤ`.
- `nDel`, `nDelRed`: the subcollections `N_b(Δ)` and `Ñ_b(Δ)` of `Δ`, with
  `nDel_eq_sdiff_star_of_mem` and `nDel_eq_sdiff_of_notMem` (Remark 2.4, repaired with
  disjointness `F ∩ b = ∅` when `b ∈ Δ`).
- `gradedIdealHomSubmodule_eq_bot_of_degenerate`, `gradedCotangentCohomologyObj`,
  `gradedCotangentCocycleObj`, and `gradedCotangentCohomologyEquivCocycle`.
-/

public section

open MvPolynomial

namespace Papers.arxiv_2204_05777

section Multidegree

variable {ι : Type*}

/-- Positive part `a ∈ ℕ^ι` of a multidegree `c : ι → ℤ`, defined pointwise by `(c i).toNat`. -/
@[nolint defsWithUnderscore]
noncomputable def posPart [Finite ι] (c : ι → ℤ) : ι →₀ ℕ :=
  have : Fintype ι := Fintype.ofFinite ι
  Finsupp.equivFunOnFinite.symm fun i ↦ (c i).toNat

/-- Negative part `b ∈ ℕ^ι` of a multidegree `c : ι → ℤ`, defined pointwise by `(-c i).toNat`. -/
@[nolint defsWithUnderscore]
noncomputable def negPart [Finite ι] (c : ι → ℤ) : ι →₀ ℕ :=
  have : Fintype ι := Fintype.ofFinite ι
  Finsupp.equivFunOnFinite.symm fun i ↦ (-c i).toNat

@[simp, grind =] lemma posPart_apply [Finite ι] (c : ι → ℤ) (i : ι) :
    posPart c i = (c i).toNat := by
  have : Fintype ι := Fintype.ofFinite ι
  simp [posPart]

@[simp, grind =] lemma negPart_apply [Finite ι] (c : ι → ℤ) (i : ι) :
    negPart c i = (-c i).toNat := by
  have : Fintype ι := Fintype.ofFinite ι
  simp [negPart]

lemma posPart_sub_negPart [Finite ι] (c : ι → ℤ) (i : ι) :
    (posPart c i : ℤ) - (negPart c i : ℤ) = c i := by
  simp only [posPart_apply, negPart_apply]
  omega

lemma disjoint_support_posPart_negPart [Finite ι] (c : ι → ℤ) :
    Disjoint (posPart c).support (negPart c).support := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [Finsupp.mem_support_iff, posPart_apply] at hi1
  rw [Finsupp.mem_support_iff, negPart_apply] at hi2
  omega

/-- Difference multidegree `a - b : ι → ℤ` of two exponent vectors `a, b : ι →₀ ℕ`. -/
@[expose, nolint defsWithUnderscore]
def degVec (a b : ι →₀ ℕ) : ι → ℤ := fun i ↦ (a i : ℤ) - (b i : ℤ)

@[simp, grind =] lemma degVec_apply (a b : ι →₀ ℕ) (i : ι) :
    degVec a b i = (a i : ℤ) - (b i : ℤ) := rfl

lemma posPart_degVec [Finite ι] {a b : ι →₀ ℕ} (hdisj : Disjoint a.support b.support) :
    posPart (degVec a b) = a := by
  ext i
  rw [posPart_apply, degVec_apply]
  by_cases ha : i ∈ a.support
  · have hb : b i = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj ha)
    omega
  · have ha0 : a i = 0 := Finsupp.notMem_support_iff.mp ha
    omega

lemma negPart_degVec [Finite ι] {a b : ι →₀ ℕ} (hdisj : Disjoint a.support b.support) :
    negPart (degVec a b) = b := by
  ext i
  rw [negPart_apply, degVec_apply]
  by_cases hb : i ∈ b.support
  · have ha : a i = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hb)
    omega
  · have hb0 : b i = 0 := Finsupp.notMem_support_iff.mp hb
    omega

lemma degVec_posPart_negPart [Finite ι] (c : ι → ℤ) :
    degVec (posPart c) (negPart c) = c :=
  funext fun i ↦ posPart_sub_negPart c i

/-- Zero-one exponent vector `∑ i ∈ B, single i 1` supported on `B : Finset ι`. -/
@[nolint defsWithUnderscore]
noncomputable def indicatorFinsupp (B : Finset ι) : ι →₀ ℕ :=
  B.sum fun i ↦ Finsupp.single i 1

@[simp, grind =] lemma indicatorFinsupp_apply [DecidableEq ι] (B : Finset ι) (i : ι) :
    indicatorFinsupp B i = if i ∈ B then 1 else 0 := by
  simp [indicatorFinsupp, Finsupp.single_apply]

@[simp, grind =] lemma support_indicatorFinsupp (B : Finset ι) :
    (indicatorFinsupp B).support = B := by
  classical
  ext i
  simp [Finsupp.mem_support_iff]

@[simp, grind =] lemma indicatorFinsupp_empty :
    indicatorFinsupp (∅ : Finset ι) = 0 := by
  ext i; simp [indicatorFinsupp]

lemma indicatorFinsupp_union_of_disjoint [DecidableEq ι] {B₁ B₂ : Finset ι} (h : Disjoint B₁ B₂) :
    indicatorFinsupp (B₁ ∪ B₂) = indicatorFinsupp B₁ + indicatorFinsupp B₂ := by
  ext i
  simp only [indicatorFinsupp_apply, Finsupp.add_apply, Finset.mem_union]
  by_cases h1 : i ∈ B₁
  · have h2 : i ∉ B₂ := Finset.disjoint_left.mp h h1
    simp [h1, h2]
  · simp [h1]

lemma indicatorFinsupp_sdiff_of_subset [DecidableEq ι] {B₁ B₂ : Finset ι} (h : B₁ ⊆ B₂) :
    indicatorFinsupp (B₂ \ B₁) + indicatorFinsupp B₁ = indicatorFinsupp B₂ := by
  rw [← indicatorFinsupp_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h]

lemma squarefreeMonomial_eq_monomial_indicatorFinsupp (R : Type*) [CommSemiring R] (B : Finset ι) :
    squarefreeMonomial R B = monomial (indicatorFinsupp B) (1 : R) := by
  classical
  rw [squarefreeMonomial_def, indicatorFinsupp]
  induction B using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]

end Multidegree

section CotangentDefinitions

variable {ι : Type*} (K : Type*) [Field K] (Δ : LowerSet (Finset ι))

/-- The natural `S`-linear map `Der_K(S, S) → Hom_S(I_Δ, K[Δ])` sending `D` to
`x ↦ (D x mod I_Δ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def derToIdealHom :
    Derivation K (MvPolynomial ι K) (MvPolynomial ι K) →ₗ[MvPolynomial ι K]
      ((stanleyReisnerIdeal K Δ.toSetLowerSet) →ₗ[MvPolynomial ι K]
        StanleyReisnerRing K Δ.toSetLowerSet) where
  toFun D :=
    { toFun := fun x ↦ stanleyReisnerMk K Δ.toSetLowerSet (D x.1)
      map_add' := fun x y ↦ by
        change stanleyReisnerMk K Δ.toSetLowerSet (D (x.1 + y.1)) = _
        rw [map_add, map_add]
      map_smul' := fun s x ↦ by
        change stanleyReisnerMk K Δ.toSetLowerSet (D (s * x.1)) =
          s • stanleyReisnerMk K Δ.toSetLowerSet (D x.1)
        rw [D.leibniz s x.1, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
        have hx0 : stanleyReisnerMk K Δ.toSetLowerSet x.1 = 0 := by
          rw [stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact x.2
        rw [hx0, zero_mul, add_zero, mul_comm, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
          stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk]
        exact mul_comm _ _ }
  map_add' D₁ D₂ := by
    ext x
    change stanleyReisnerMk K Δ.toSetLowerSet ((D₁ + D₂) x.1) =
      stanleyReisnerMk K Δ.toSetLowerSet (D₁ x.1) + stanleyReisnerMk K Δ.toSetLowerSet (D₂ x.1)
    simp [map_add]
  map_smul' s D := by
    ext x
    change stanleyReisnerMk K Δ.toSetLowerSet ((s • D) x.1) =
      s • stanleyReisnerMk K Δ.toSetLowerSet (D x.1)
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk]

@[simp] lemma derToIdealHom_apply (D : Derivation K (MvPolynomial ι K) (MvPolynomial ι K))
    (x : stanleyReisnerIdeal K Δ.toSetLowerSet) :
    derToIdealHom K Δ D x = stanleyReisnerMk K Δ.toSetLowerSet (D x.1) := rfl

/-- The first cotangent cohomology module `T^1(Δ) = coker(Der_K(S, S) → Hom_S(I_Δ, K[Δ]))`. -/
@[nolint defsWithUnderscore]
abbrev FirstCotangent : Type _ :=
  ((stanleyReisnerIdeal K Δ.toSetLowerSet) →ₗ[MvPolynomial ι K]
    StanleyReisnerRing K Δ.toSetLowerSet) ⧸ LinearMap.range (derToIdealHom K Δ)

/-- `Δ` is algebraically rigid over `K` if `T^1(Δ) = 0`. -/
@[expose, nolint defsWithUnderscore]
def IsAlgebraicallyRigid : Prop := Subsingleton (FirstCotangent K Δ)

/-- Definitional unfolding of `IsAlgebraicallyRigid`. -/
lemma isAlgebraicallyRigid_def :
    IsAlgebraicallyRigid K Δ ↔ Subsingleton (FirstCotangent K Δ) := Iff.rfl

/-- The `K`-submodule `Der_K(S, S)_c` of derivations homogeneous of multidegree `c : ι → ℤ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gradedDerivationSubmodule (c : ι → ℤ) :
    Submodule K (Derivation K (MvPolynomial ι K) (MvPolynomial ι K)) where
  carrier := {D | ∀ (m n : ι →₀ ℕ), (D (monomial m 1)).coeff n ≠ 0 →
    (fun i ↦ (n i : ℤ)) = fun i ↦ (m i : ℤ) + c i}
  zero_mem' m n h := by simp at h
  add_mem' {D₁ D₂} h₁ h₂ m n h := by
    rw [add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
    by_cases h1 : (D₁ (monomial m 1)).coeff n = 0
    · apply h₂ m n
      intro h2
      simp [h1, h2] at h
    · exact h₁ m n h1
  smul_mem' r {D} hD m n h := by
    rw [smul_apply, coeff_smul, smul_eq_mul] at h
    exact hD m n (right_ne_zero_of_mul h)

/-- The `K`-submodule `Hom_S(I_Δ, K[Δ])_c` of homomorphisms homogeneous of multidegree
`c : ι → ℤ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gradedIdealHomSubmodule (c : ι → ℤ) :
    Submodule K ((stanleyReisnerIdeal K Δ.toSetLowerSet) →ₗ[MvPolynomial ι K]
      StanleyReisnerRing K Δ.toSetLowerSet) where
  carrier := {φ | ∀ (m : ι →₀ ℕ) (hm : monomial m 1 ∈ stanleyReisnerIdeal K Δ.toSetLowerSet)
    (n : ι →₀ ℕ),
      ((stanleyReisnerLinearEquiv K Δ.toSetLowerSet (φ ⟨monomial m 1, hm⟩) :
        MvPolynomial ι K)).coeff n ≠ 0 →
      (fun i ↦ (n i : ℤ)) = fun i ↦ (m i : ℤ) + c i}
  zero_mem' m hm n h := by simp at h
  add_mem' {φ₁ φ₂} h₁ h₂ m hm n h := by
    simp only [LinearMap.add_apply, map_add, Submodule.coe_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply] at h
    by_cases h1 : ((stanleyReisnerLinearEquiv K Δ.toSetLowerSet (φ₁ ⟨monomial m 1, hm⟩) :
        MvPolynomial ι K)).coeff n = 0
    · apply h₂ m hm n
      intro h2
      simp [h1, h2] at h
    · exact h₁ m hm n h1
  smul_mem' r {φ} hφ m hm n h := by
    simp only [LinearMap.smul_apply, map_smul, Submodule.coe_smul, coeff_smul,
      smul_eq_mul] at h
    exact hφ m hm n (right_ne_zero_of_mul h)

/-- Restriction of `derToIdealHom K Δ` to multidegree `c : ι → ℤ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gradedDerToIdealHom (c : ι → ℤ) :
    gradedDerivationSubmodule K c →ₗ[K] gradedIdealHomSubmodule K Δ c where
  toFun D := ⟨derToIdealHom K Δ D.1, fun m _ n h ↦ by
    classical
    dsimp only [derToIdealHom, LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [coe_stanleyReisnerLinearEquiv_mk, coeff_faceTruncate] at h
    split_ifs at h with hn
    · exact D.2 m n h
    · exact absurd rfl h⟩
  map_add' D₁ D₂ := Subtype.ext ((derToIdealHom K Δ).map_add D₁.1 D₂.1)
  map_smul' r D := by
    ext ⟨x, hx⟩
    change stanleyReisnerMk K Δ.toSetLowerSet ((r • D.1) x) =
      r • stanleyReisnerMk K Δ.toSetLowerSet (D.1 x)
    rw [FunLike.coe_smul]
    exact map_smul (stanleyReisnerMk K Δ.toSetLowerSet) r (D.1 x)

/-- The `c`-graded component `T^1_c(Δ)` of the first cotangent cohomology module (`c : ι → ℤ`). -/
@[nolint defsWithUnderscore]
abbrev gradedFirstCotangent (c : ι → ℤ) : Type _ :=
  (gradedIdealHomSubmodule K Δ c) ⧸ LinearMap.range (gradedDerToIdealHom K Δ c)

/-- `Δ` is `∅`-rigid over `K` if `T^1_{-b}(Δ) = 0` for all `b : ι →₀ ℕ`. -/
@[expose, nolint defsWithUnderscore]
def IsEmptyRigid : Prop :=
  ∀ b : ι →₀ ℕ, Subsingleton (gradedFirstCotangent K Δ (degVec 0 b))

/-- Definitional unfolding of `IsEmptyRigid`. -/
lemma isEmptyRigid_def :
    IsEmptyRigid K Δ ↔ ∀ b : ι →₀ ℕ, Subsingleton (gradedFirstCotangent K Δ (degVec 0 b)) :=
  Iff.rfl

end CotangentDefinitions

section NDelAndRemark24

variable {ι : Type*} [DecidableEq ι]

/-- `N_b(Δ) = {F ∈ Δ | F ∩ b = ∅ ∧ F ∪ b ∉ Δ}` (Definition 2.3). -/
@[expose, nolint defsWithUnderscore]
def nDel (B : Finset ι) (Δ : LowerSet (Finset ι)) : Set (Finset ι) :=
  {F : Finset ι | F ∈ Δ ∧ Disjoint F B ∧ F ∪ B ∉ Δ}

/-- `Ñ_b(Δ) = {F ∈ N_b(Δ) | ∃ b' ⊂ b, F ∪ b' ∉ Δ}` (Definition 2.3). -/
@[expose, nolint defsWithUnderscore]
def nDelRed (B : Finset ι) (Δ : LowerSet (Finset ι)) : Set (Finset ι) :=
  {F : Finset ι | F ∈ nDel B Δ ∧ ∃ B' ⊂ B, F ∪ B' ∉ Δ}

@[simp, grind =] lemma mem_nDel_iff {B : Finset ι} {Δ : LowerSet (Finset ι)} {F : Finset ι} :
    F ∈ nDel B Δ ↔ F ∈ Δ ∧ Disjoint F B ∧ F ∪ B ∉ Δ := Iff.rfl

@[simp, grind =] lemma mem_nDelRed_iff {B : Finset ι} {Δ : LowerSet (Finset ι)} {F : Finset ι} :
    F ∈ nDelRed B Δ ↔ F ∈ nDel B Δ ∧ ∃ B' ⊂ B, F ∪ B' ∉ Δ := Iff.rfl

lemma nDelRed_subset_nDel (B : Finset ι) (Δ : LowerSet (Finset ι)) :
    nDelRed B Δ ⊆ nDel B Δ := fun _ h ↦ h.1

@[simp, grind =] lemma nDel_empty (Δ : LowerSet (Finset ι)) :
    nDel ∅ Δ = ∅ := by
  ext F
  simp [mem_nDel_iff]

@[simp, grind =] lemma nDelRed_singleton (v : ι) (Δ : LowerSet (Finset ι)) :
    nDelRed {v} Δ = ∅ := by
  ext F
  simp only [mem_nDelRed_iff, mem_nDel_iff, Set.mem_empty_iff_false, iff_false, not_and,
    not_exists]
  intro ⟨hF, _, _⟩ B' hB'
  rw [Finset.ssubset_singleton_iff] at hB'
  subst hB'
  simpa using hF

/-- **Remark 2.4 (Case 1, repaired)**: when `B ∈ Δ`, `N_B(Δ) = (Δ \ B) \ star_Δ B`.
(In `arXiv:2204.05777v1` Remark 2.4, the disjointness condition `F ∩ B = ∅` was omitted from
`Δ \ star_Δ B`; for `Δ = ⟨{1,2}, {2,3}⟩` and `B = {1,2}`, `{2,3} ∉ star_Δ B` yet
`{2,3} ∩ B ≠ ∅`.) -/
theorem nDel_eq_sdiff_star_of_mem {B : Finset ι} {Δ : LowerSet (Finset ι)} (_hB : B ∈ Δ) :
    nDel B Δ = (complexDelete Δ B : Set (Finset ι)) \ (complexStar Δ B : Set (Finset ι)) := by
  ext F
  simp only [mem_nDel_iff, Set.mem_sdiff, SetLike.mem_coe, mem_complexDelete_iff,
    mem_complexStar_iff, not_and]
  refine ⟨fun ⟨hF, hdisj, hFB⟩ ↦ ⟨⟨hF, hdisj⟩, fun _ hBF ↦ hFB (Finset.union_comm F B ▸ hBF)⟩,
    fun ⟨⟨hF, hdisj⟩, hnot⟩ ↦ ⟨hF, hdisj, fun hFB ↦ hnot hF (Finset.union_comm B F ▸ hFB)⟩⟩

/-- **Remark 2.4 (Case 2)**: when `B ∉ Δ`, `N_B(Δ) = Δ \ B`. -/
theorem nDel_eq_sdiff_of_notMem {B : Finset ι} {Δ : LowerSet (Finset ι)} (hB : B ∉ Δ) :
    nDel B Δ = (complexDelete Δ B : Set (Finset ι)) := by
  ext F
  simp only [mem_nDel_iff, SetLike.mem_coe, mem_complexDelete_iff]
  exact ⟨fun ⟨hF, hdisj, _⟩ ↦ ⟨hF, hdisj⟩,
    fun ⟨hF, hdisj⟩ ↦ ⟨hF, hdisj, fun hFB ↦ hB (Δ.lower Finset.subset_union_right hFB)⟩⟩

end NDelAndRemark24

section CohomologyCarriers

universe u

variable {ι : Type u} (K : Type u) [Field K] (Δ : LowerSet (Finset ι))

/-- Vanishing of `T^1_{a-b}(Δ)` when `b = 0`, `b` has a coordinate `≥ 2`, or `supp(a) ∉ Δ`. -/
theorem gradedIdealHomSubmodule_eq_bot_of_degenerate {a b : ι →₀ ℕ}
    (hdisj : Disjoint a.support b.support)
    (hdeg : b = 0 ∨ (∃ i, 2 ≤ b i) ∨ a.support ∉ Δ) :
    gradedIdealHomSubmodule K Δ (degVec a b) = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  ext ⟨f, hf⟩
  change φ ⟨f, hf⟩ = 0
  rw [stanleyReisnerIdeal_eq_span_isMinimalNonFace] at hf
  induction hf using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨C, hCmin, rfl⟩ := hp
    have hCnot : C ∉ Δ := fun hC ↦
      (LowerSet.isMinimalNonFace_iff.mp hCmin).1 (LowerSet.mem_toSetLowerSet_coe.mpr hC)
    have hm : monomial (indicatorFinsupp C) (1 : K) ∈ stanleyReisnerIdeal K Δ.toSetLowerSet := by
      rw [← squarefreeMonomial_eq_monomial_indicatorFinsupp,
        stanleyReisnerIdeal_eq_span_isMinimalNonFace]
      exact Ideal.subset_span (Set.mem_image_of_mem _ hCmin)
    have hsub_eq : (⟨squarefreeMonomial K C, hf⟩ : stanleyReisnerIdeal K Δ.toSetLowerSet) =
        ⟨monomial (indicatorFinsupp C) 1, hm⟩ :=
      Subtype.ext (squarefreeMonomial_eq_monomial_indicatorFinsupp K C)
    rw [hsub_eq]
    apply (stanleyReisnerLinearEquiv K Δ.toSetLowerSet).injective
    rw [map_zero]
    ext n
    rw [Submodule.coe_zero, AddMonoidAlgebra.coeff_zero]
    by_contra hn
    have hdeg_eq := hφ (indicatorFinsupp C) hm n hn
    have hn_mem : n.support ∈ Δ := by
      have hsupp := (mem_faceSupportedSubmodule_iff K).mp
        (stanleyReisnerLinearEquiv K Δ.toSetLowerSet (φ ⟨_, hm⟩)).2
      exact LowerSet.mem_toSetLowerSet_coe.mp (hsupp n (MvPolynomial.mem_support_iff.mpr hn))
    rcases hdeg with rfl | ⟨i, hbi⟩ | hA
    · have hneq : n = indicatorFinsupp C + a := by
        ext j
        have hj := congrFun hdeg_eq j
        simp only [degVec_apply, Finsupp.coe_zero, Pi.zero_apply] at hj
        simp only [Finsupp.add_apply]; omega
      have hCsub : C ⊆ n.support := by
        intro j hj
        rw [Finsupp.mem_support_iff, hneq, Finsupp.add_apply, indicatorFinsupp_apply]
        simp [hj]
      exact hCnot (Δ.lower hCsub hn_mem)
    · have hbi_supp : i ∈ b.support := by
        rw [Finsupp.mem_support_iff]; omega
      have hai : a i = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hbi_supp)
      have hi := congrFun hdeg_eq i
      rw [degVec_apply, indicatorFinsupp_apply, hai] at hi
      split_ifs at hi <;> omega
    · have hAsub : a.support ⊆ n.support := by
        intro j hj
        have hja : 1 ≤ a j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
        have hbj : b j = 0 :=
          Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hj)
        have hjj := congrFun hdeg_eq j
        rw [degVec_apply, hbj] at hjj
        rw [Finsupp.mem_support_iff]; omega
      exact hA (Δ.lower hAsub hn_mem)
  | zero => exact map_zero φ
  | add x y hx hy ihx ihy =>
    have hx' : x ∈ stanleyReisnerIdeal K Δ.toSetLowerSet := by
      rw [stanleyReisnerIdeal_eq_span_isMinimalNonFace]; exact hx
    have hy' : y ∈ stanleyReisnerIdeal K Δ.toSetLowerSet := by
      rw [stanleyReisnerIdeal_eq_span_isMinimalNonFace]; exact hy
    have hxy : (⟨x + y, Submodule.add_mem _ hx' hy'⟩ : stanleyReisnerIdeal K Δ.toSetLowerSet) =
        ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
    rw [hxy, map_add, ihx hx', ihy hy', add_zero]
  | smul s x hx ihx =>
    have hx' : x ∈ stanleyReisnerIdeal K Δ.toSetLowerSet := by
      rw [stanleyReisnerIdeal_eq_span_isMinimalNonFace]; exact hx
    have hsx : (⟨s • x, Ideal.mul_mem_left _ s hx'⟩ : stanleyReisnerIdeal K Δ.toSetLowerSet) =
        s • ⟨x, hx'⟩ := rfl
    rw [hsx, map_smul, ihx hx', smul_zero]

include Δ in
/-- The `ModuleCat K` cohomology carrier of `T^1_{a-b}(Δ)` for `A = supp(a) ∈ Δ` and
`B = supp(b) ≠ ∅`: `H⁰(⟨N_B(link_Δ A)⟩, ⟨Ñ_B(link_Δ A)⟩; K)` when `#B > 1`, and
`H̃⁰(⟨N_B(link_Δ A)⟩; K)` when `#B = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def gradedCotangentCohomologyObj [Fintype ι] [DecidableEq ι]
    (A B : Finset ι) : ModuleCat.{u} K :=
  if 1 < B.card then
    (openSimplexTopPair (nDelRed_subset_nDel B (complexLink Δ A))).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) 0
  else
    TopCat.reducedSingularCohomology
      (TopCat.of ↥(openSimplexRealization (nDel B (complexLink Δ A))))
      (ModuleCat.of K K) K (ModuleCat.of K K) 0

include Δ in
/-- The `ModuleCat K` combinatorial cocycle space corresponding to
`gradedCotangentCohomologyObj K Δ A B`: locally constant functions on `N_B(link_Δ A)` vanishing on
`Ñ_B(link_Δ A)` if `#B > 1`, or modulo constant functions if `#B = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def gradedCotangentCocycleObj [DecidableEq ι] (A B : Finset ι) : ModuleCat.{u} K :=
  if 1 < B.card then
    ModuleCat.of K (relativeSubsetLocallyConstantSubmodule K
      (nDel B (complexLink Δ A)) (nDelRed B (complexLink Δ A)))
  else
    ModuleCat.of K (subsetLocallyConstantSubmodule K (nDel B (complexLink Δ A)) ⧸
      LinearMap.range (subsetLocallyConstantConstMap K (nDel B (complexLink Δ A))))

/-- Definitional unfolding of `gradedCotangentCohomologyObj`. -/
lemma gradedCotangentCohomologyObj_def [Fintype ι] [DecidableEq ι] (A B : Finset ι) :
    gradedCotangentCohomologyObj K Δ A B =
      if 1 < B.card then
        (openSimplexTopPair (nDelRed_subset_nDel B (complexLink Δ A))).singularCohomology
          (ModuleCat.of K K) K (ModuleCat.of K K) 0
      else
        TopCat.reducedSingularCohomology
          (TopCat.of ↥(openSimplexRealization (nDel B (complexLink Δ A))))
          (ModuleCat.of K K) K (ModuleCat.of K K) 0 := (rfl)

/-- Definitional unfolding of `gradedCotangentCocycleObj`. -/
lemma gradedCotangentCocycleObj_def [DecidableEq ι] (A B : Finset ι) :
    gradedCotangentCocycleObj K Δ A B =
      if 1 < B.card then
        ModuleCat.of K (relativeSubsetLocallyConstantSubmodule K
          (nDel B (complexLink Δ A)) (nDelRed B (complexLink Δ A)))
      else
        ModuleCat.of K (subsetLocallyConstantSubmodule K (nDel B (complexLink Δ A)) ⧸
          LinearMap.range (subsetLocallyConstantConstMap K (nDel B (complexLink Δ A)))) := (rfl)

/-- Canonical `K`-linear equivalence induced by an equality of `ModuleCat.{u} K` objects. -/
@[nolint defsWithUnderscore]
noncomputable def moduleCatEqToLinearEquiv {X Y : ModuleCat.{u} K} (h : X = Y) :
    X ≃ₗ[K] Y :=
  (CategoryTheory.eqToIso h).toLinearEquiv

/-- Linear isomorphism between `gradedCotangentCohomologyObj K Δ A B` and
`gradedCotangentCocycleObj K Δ A B` induced by `OpenSimplices`. -/
@[nolint defsWithUnderscore]
noncomputable def gradedCotangentCohomologyEquivCocycle [Fintype ι] [DecidableEq ι]
    (A B : Finset ι) :
    gradedCotangentCohomologyObj K Δ A B ≃ₗ[K] gradedCotangentCocycleObj K Δ A B :=
  if hB : 1 < B.card then
    (moduleCatEqToLinearEquiv K (by
        dsimp only [gradedCotangentCohomologyObj]; exact ite_eq_left hB)).trans
      ((singularCohomologyZeroOpenSimplexPairEquiv K
        (nDelRed_subset_nDel B (complexLink Δ A))).trans
        (moduleCatEqToLinearEquiv K (X := ModuleCat.of K _) (by
          dsimp only [gradedCotangentCocycleObj]; exact (ite_eq_left hB).symm)))
  else
    (moduleCatEqToLinearEquiv K (by
        dsimp only [gradedCotangentCohomologyObj]; exact ite_eq_right hB)).trans
      ((reducedSingularCohomologyZeroOpenSimplexEquiv K (nDel B (complexLink Δ A))).trans
        (moduleCatEqToLinearEquiv K (X := ModuleCat.of K _) (by
          dsimp only [gradedCotangentCocycleObj]; exact (ite_eq_right hB).symm)))

end CohomologyCarriers

end Papers.arxiv_2204_05777
