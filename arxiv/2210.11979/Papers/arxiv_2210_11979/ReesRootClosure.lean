module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joey Forsman, "Root closure of ideals",
   arXiv:2210.11979, https://arxiv.org/abs/2210.11979. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11979.ClosureProperties
public import TauCeti.RingTheory.ReesAlgebra.Grading

import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Root Closure of the Rees Algebra

Formalization of Section 3 of Joey Forsman, *Root closure of ideals* (`arXiv:2210.11979`):
the `ℕ`-grading of `A[X]` by monomial degrees (`polyGrade`, `polyGradedAlgebra`), homogeneity of
`TauCeti.coeffSubalgebra` and `reesAlgebra I`, the containment `(I^n)^{#_ℓ} t^n ⊆ A[It]^{#_ℓ}`
(`lem_thm_containment`), Roitman's homogeneous root-closure criterion for `ℕ`-graded extensions
(`lem_thm_rev_containment`), and the main theorem identifying the root closure of `reesAlgebra I` in
`A[X]` with `⨁_{n ∈ ℕ} (I^n)^♮ t^n` (`reesAlgebra_rootClosureUnion_eq`,
`reesAlgebra_toSubring_rootClosureUnion_eq`, `reesAlgebra_rootClosure_eq`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_11979.polyGrade`, `Papers.arxiv_2210_11979.polyGradedAlgebra`:
  the standard `ℕ`-grading of `A[X]` by powers of `X`.
* `Papers.arxiv_2210_11979.isHomogeneous_coeffSubalgebra`,
  `Papers.arxiv_2210_11979.isHomogeneous_reesAlgebra`:
  homogeneity of coefficient subalgebras and Rees algebras in `A[X]`.
* `Papers.arxiv_2210_11979.lem_thm_containment`:
  `(I ^ n)^{#_ℓ} t^n ⊆ A[It]^{#_ℓ}` for all `ℓ ≥ 1` and `n : ℕ`.
* `Papers.arxiv_2210_11979.lem_thm_rev_containment`:
  Roitman's homogeneous root-closure characterization for `ℕ`-graded extensions.
* `Papers.arxiv_2210_11979.naturalClosureReesSubalgebra`,
  `Papers.arxiv_2210_11979.reesAlgebra_rootClosureUnion_eq`,
  `Papers.arxiv_2210_11979.reesAlgebra_toSubring_rootClosureUnion_eq`,
  `Papers.arxiv_2210_11979.reesAlgebra_rootClosure_eq`,
  `Papers.arxiv_2210_11979.reesAlgebra_rootClosure_eq_coeffSubalgebra`:
  identification of the root closure of `reesAlgebra I` in `A[X]` with
  `TauCeti.coeffSubalgebra (fun n ↦ idealNaturalClosure (I ^ n))`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.11979`, Section 3):
* : `polyGrade`, `polyGradedAlgebra`, `isHomogeneous_reesAlgebra`.
* : `lem_thm_containment`, `lem_thm_containment_subalgebra`.
* : `lem_thm_rev_containment`,
  `lem_thm_rev_containment_subalgebra`.
* : `naturalClosureGradedMonoid`, `naturalClosureReesSubalgebra`,
  `naturalClosureReesSubalgebra_le_reesRootClosure`,
  `reesRootClosure_le_naturalClosureReesSubalgebra`,
  `reesAlgebra_rootClosureUnion_eq`, `reesAlgebra_toSubring_rootClosureUnion_eq`,
  `reesAlgebra_rootClosure_eq`, `reesAlgebra_rootClosure_eq_coeffSubalgebra`,
  `mem_reesAlgebra_rootClosure_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_11979

open Polynomial DirectSum
open scoped DirectSum

section PolyGrading

/-- The degree-`n` graded piece of `A[X]`, consisting of monomials `a X^n` with `a : A`. -/
noncomputable def polyGrade (A : Type*) [CommRing A] (n : ℕ) : Submodule A A[X] :=
  LinearMap.range (Polynomial.monomial n : A →ₗ[A] A[X])

/-- Definitional unfolding of `polyGrade`. -/
lemma polyGrade_def (A : Type*) [CommRing A] (n : ℕ) :
    polyGrade A n = LinearMap.range (Polynomial.monomial n : A →ₗ[A] A[X]) := by rfl

/-- Membership characterization for `polyGrade`. -/
@[simp, grind =]
theorem mem_polyGrade_iff {A : Type*} [CommRing A] {n : ℕ} {f : A[X]} :
    f ∈ polyGrade A n ↔ ∃ a : A, Polynomial.monomial n a = f :=
  LinearMap.mem_range

/-- An element `f : A[X]` lies in `polyGrade A n` if and only if it equals `monomial n (f.coeff n)`.
-/
theorem mem_polyGrade_iff_monomial_coeff {A : Type*} [CommRing A] {n : ℕ} {f : A[X]} :
    f ∈ polyGrade A n ↔ Polynomial.monomial n (f.coeff n) = f := by
  refine ⟨fun hf ↦ ?_, fun h ↦ mem_polyGrade_iff.mpr ⟨_, h⟩⟩
  obtain ⟨a, rfl⟩ := mem_polyGrade_iff.mp hf
  rw [Polynomial.coeff_monomial_same]

/-- Every monomial `Polynomial.monomial n a` belongs to `polyGrade A n`. -/
theorem monomial_mem_polyGrade {A : Type*} [CommRing A] (n : ℕ) (a : A) :
    Polynomial.monomial n a ∈ polyGrade A n :=
  mem_polyGrade_iff.mpr ⟨a, rfl⟩

/-- Multiplicative grading monoid structure on `polyGrade A`. -/
scoped instance instGradedMonoidPolyGrade (A : Type*) [CommRing A] :
    SetLike.GradedMonoid (polyGrade A) where
  one_mem := mem_polyGrade_iff.mpr ⟨1, by simp [Polynomial.monomial_zero_left]⟩
  mul_mem _ _ _ _ hf hg := by
    obtain ⟨a, rfl⟩ := mem_polyGrade_iff.mp hf
    obtain ⟨b, rfl⟩ := mem_polyGrade_iff.mp hg
    exact mem_polyGrade_iff.mpr ⟨a * b, (Polynomial.monomial_mul_monomial _ _ _ _).symm⟩

/-- `A[X]` is the internal direct sum of the graded pieces `polyGrade A n`. -/
theorem isInternal_polyGrade (A : Type*) [CommRing A] : DirectSum.IsInternal (polyGrade A) := by
  let M : ℕ → Submodule A A := fun _ ↦ (⊤ : Ideal A)
  let : SetLike.GradedMonoid M :=
    { one_mem := Submodule.mem_top
      mul_mem := fun _ _ _ _ _ _ ↦ Submodule.mem_top }
  let S := TauCeti.coeffSubalgebra M
  have hsurj : Function.Surjective S.val :=
    fun p ↦ ⟨⟨p, TauCeti.mem_coeffSubalgebra_iff.mpr fun _ ↦ Submodule.mem_top⟩, rfl⟩
  have hker : (RingHom.ker S.val.toRingHom).IsHomogeneous (TauCeti.coeffSubalgebra.grade M) := by
    intro i x hx
    have hx0 : x = 0 := Subtype.ext (RingHom.mem_ker.mp hx)
    subst hx0
    rw [DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
    exact (RingHom.ker S.val.toRingHom).zero_mem
  have hint := TauCeti.GradedAlgebra.isInternal_map (TauCeti.coeffSubalgebra.grade M)
    S.val hsurj hker
  have hmap :
      (fun i ↦ (TauCeti.coeffSubalgebra.grade M i).map S.val.toLinearMap) = polyGrade A := by
    funext i
    ext f
    rw [Submodule.mem_map, mem_polyGrade_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨a, -, ha⟩ := TauCeti.coeffSubalgebra.mem_grade_iff.mp hg
      exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      exact ⟨TauCeti.coeffSubalgebra.monomial M i a Submodule.mem_top,
        TauCeti.coeffSubalgebra.monomial_mem_grade i a Submodule.mem_top,
        TauCeti.coeffSubalgebra.coe_monomial i a Submodule.mem_top⟩
  rwa [hmap] at hint

/-- The standard `ℕ`-grading of `A[X]` by powers of `X`. -/
noncomputable scoped instance polyGradedAlgebra (A : Type*) [CommRing A] :
    GradedAlgebra (polyGrade A) :=
  (isInternal_polyGrade A).gradedAlgebra

/-- An element of `A[X]` is homogeneous with respect to `polyGrade A` if and only if it is a
monomial `Polynomial.monomial n a`. -/
theorem isHomogeneousElem_polyGrade_iff {A : Type*} [CommRing A] {f : A[X]} :
    SetLike.IsHomogeneousElem (polyGrade A) f ↔ ∃ (n : ℕ) (a : A), Polynomial.monomial n a = f := by
  simp only [SetLike.IsHomogeneousElem, mem_polyGrade_iff]

/-- The degree-`n` homogeneous component of `f : A[X]` with respect to `polyGrade A` is
`Polynomial.monomial n (f.coeff n)`. -/
@[simp]
theorem coe_decompose_polyGrade_apply {A : Type*} [CommRing A] (f : A[X]) (n : ℕ) :
    (DirectSum.decompose (polyGrade A) f n : A[X]) = Polynomial.monomial n (f.coeff n) := by
  classical
  let d : ⨁ k, polyGrade A k :=
    ∑ k ∈ f.support,
      DirectSum.of (fun k ↦ polyGrade A k) k ⟨Polynomial.monomial k (f.coeff k),
        monomial_mem_polyGrade k _⟩
  have hcoe : DirectSum.coeAddMonoidHom (polyGrade A) d = f := by
    dsimp only [d]
    rw [map_sum]
    simp_rw [DirectSum.coeAddMonoidHom_of]
    exact f.as_sum_support.symm
  have hd : DirectSum.decompose (polyGrade A) f = d := by
    rw [← hcoe]
    exact (DirectSum.decompose (polyGrade A)).right_inv d
  rw [hd]
  dsimp only [d]
  rw [DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  simp_rw [DirectSum.of_apply]
  have hsum : (∑ k ∈ f.support,
      ((if h : k = n then h ▸ ⟨Polynomial.monomial k (f.coeff k),
          monomial_mem_polyGrade k _⟩ else 0 : polyGrade A n) : A[X])) =
      ∑ k ∈ f.support, (if k = n then Polynomial.monomial k (f.coeff k) else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · subst h; rfl
    · rfl
  rw [hsum, Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]

/-- For any graded family `M : ℕ → Submodule A A`, `TauCeti.coeffSubalgebra M` is a homogeneous
`A`-subalgebra of `A[X]` with respect to `polyGrade A`. -/
theorem isHomogeneous_coeffSubalgebra {A : Type*} [CommRing A] (M : ℕ → Submodule A A)
    [SetLike.GradedMonoid M] :
    DirectSum.SetLike.IsHomogeneous (polyGrade A) (TauCeti.coeffSubalgebra M) := by
  intro n f hf
  rw [coe_decompose_polyGrade_apply]
  exact TauCeti.monomial_mem_coeffSubalgebra_iff.mpr (TauCeti.mem_coeffSubalgebra_iff.mp hf n)

/-- For any graded family `M : ℕ → Submodule A A`, `(TauCeti.coeffSubalgebra M).toSubring` is a
homogeneous subring of `A[X]` with respect to `polyGrade A`. -/
theorem isHomogeneous_coeffSubalgebra_toSubring {A : Type*} [CommRing A] (M : ℕ → Submodule A A)
    [SetLike.GradedMonoid M] :
    DirectSum.SetLike.IsHomogeneous (polyGrade A) (TauCeti.coeffSubalgebra M).toSubring :=
  isHomogeneous_coeffSubalgebra M

/-- `reesAlgebra I` is a homogeneous `A`-subalgebra of `A[X]` with respect to `polyGrade A`. -/
theorem isHomogeneous_reesAlgebra {A : Type*} [CommRing A] (I : Ideal A) :
    DirectSum.SetLike.IsHomogeneous (polyGrade A) (reesAlgebra I) := by
  intro n f hf
  rw [coe_decompose_polyGrade_apply]
  exact reesAlgebra.monomial_mem.mpr ((mem_reesAlgebra_iff I f).mp hf n)

/-- `(reesAlgebra I).toSubring` is a homogeneous subring of `A[X]` with respect to `polyGrade A`.
-/
theorem isHomogeneous_reesAlgebra_toSubring {A : Type*} [CommRing A] (I : Ideal A) :
    DirectSum.SetLike.IsHomogeneous (polyGrade A) (reesAlgebra I).toSubring :=
  isHomogeneous_reesAlgebra I

end PolyGrading

section Section3ReesRootClosure

variable {A : Type*} [CommRing A]

private lemma monomial_mem_rootStep_of_mem_idealSharp {J : Ideal A} {T : Subring A[X]}
    (hC : ∀ r : A, Polynomial.C r ∈ T) {n : ℕ}
    (hgen : ∀ (x : A) (m : ℕ), 1 ≤ m → x ^ m ∈ J ^ m → (Polynomial.monomial n x) ^ m ∈ T)
    {a : A} (ha : a ∈ idealSharp J) :
    Polynomial.monomial n a ∈ T.rootStep := by
  rw [idealSharp_def] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, hxm⟩ := mem_idealSharpSet_iff.mp hx
    exact Subring.mem_rootStep_of_pow_mem hm (hgen x m hm hxm)
  | zero =>
    rw [map_zero]
    exact T.rootStep.zero_mem
  | add x y _ _ hx hy =>
    rw [map_add]
    exact T.rootStep.add_mem hx hy
  | smul r x _ hx =>
    rw [smul_eq_mul, ← Polynomial.C_mul_monomial]
    exact T.rootStep.mul_mem (T.le_rootStep (hC r)) hx

/-- For all `ℓ ≥ 1` and `n : ℕ`, `(I ^ n)^{#_ℓ} t^n ⊆ A[It]^{#_ℓ}` inside `A[X]`. -/
theorem lem_thm_containment (I : Ideal A) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) {a : A}
    (ha : a ∈ idealSharpIter (I ^ n) ℓ) :
    Polynomial.monomial n a ∈ (reesAlgebra I).toSubring.rootClosureIter ℓ := by
  induction ℓ, hℓ using Nat.le_induction generalizing n a with
  | base =>
    rw [idealSharpIter_one] at ha
    rw [Subring.rootClosureIter_one]
    refine monomial_mem_rootStep_of_mem_idealSharp
      (fun r ↦ (reesAlgebra I).algebraMap_mem r) (fun x m _ hxm ↦ ?_) ha
    rw [Polynomial.monomial_pow, Subalgebra.mem_toSubring, reesAlgebra.monomial_mem]
    rwa [← pow_mul] at hxm
  | succ ℓ hℓ ih =>
    rw [idealSharpIter_succ] at ha
    rw [Subring.rootClosureIter_succ]
    refine monomial_mem_rootStep_of_mem_idealSharp
      (fun r ↦ (reesAlgebra I).toSubring.le_rootClosureIter ℓ ((reesAlgebra I).algebraMap_mem r))
      (fun x m _ hxm ↦ ?_) ha
    rw [Polynomial.monomial_pow]
    have hxm' : x ^ m ∈ idealSharpIter (I ^ (n * m)) ℓ := by
      have hpow := idealSharpIter_pow_le (I ^ n) ℓ m hxm
      rwa [← pow_mul] at hpow
    exact ih (n * m) hxm'

/-- Subalgebra form of `lem_thm_containment`: for all `ℓ ≥ 1` and `n : ℕ`,
`(I ^ n)^{#_ℓ} t^n ⊆ A[It]^{#_ℓ}`. -/
theorem lem_thm_containment_subalgebra (I : Ideal A) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) {a : A}
    (ha : a ∈ idealSharpIter (I ^ n) ℓ) :
    Polynomial.monomial n a ∈ (reesAlgebra I).rootClosureIter ℓ := by
  rw [← Subalgebra.mem_toSubring, Subalgebra.toSubring_rootClosureIter]
  exact lem_thm_containment I hℓ n ha

/-- Roitman's homogeneous root-closure characterization for `ℕ`-graded ring extensions: for a
homogeneous subring `A` of an `ℕ`-graded commutative ring `B`, `A.rootClosureUnion` is the
smallest subring of `B` containing `A` that is closed under taking roots of homogeneous elements. -/
theorem lem_thm_rev_containment {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubmonoidClass σ B]
    (ℬ : ℕ → σ) [GradedRing ℬ] {A : Subring B} (hA : DirectSum.SetLike.IsHomogeneous ℬ A) :
    (A ≤ A.rootClosureUnion ∧
      ∀ ⦃x : B⦄ ⦃n : ℕ⦄, 1 ≤ n → SetLike.IsHomogeneousElem ℬ x →
        x ^ n ∈ A.rootClosureUnion → x ∈ A.rootClosureUnion) ∧
      A.rootClosureUnion =
        sInf {T : Subring B | A ≤ T ∧
          ∀ ⦃x : B⦄ ⦃n : ℕ⦄, 1 ≤ n → SetLike.IsHomogeneousElem ℬ x → x ^ n ∈ T → x ∈ T} :=
  ⟨⟨A.le_rootClosureUnion, fun _ _ hn _ hx ↦
      (Subring.isRootClosedIn_iff.mp A.isRootClosedIn_rootClosureUnion) hn hx⟩,
    Subring.rootClosureUnion_eq_sInf_homogeneous_root ℬ hA⟩

/-- Subalgebra form of Roitman's homogeneous root-closure characterization for `ℕ`-graded algebras.
-/
theorem lem_thm_rev_containment_subalgebra {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (ℬ : ℕ → Submodule R B) [GradedAlgebra ℬ] {A : Subalgebra R B}
    (hA : DirectSum.SetLike.IsHomogeneous ℬ A) :
    (A ≤ A.rootClosureUnion ∧
      ∀ ⦃x : B⦄ ⦃n : ℕ⦄, 1 ≤ n → SetLike.IsHomogeneousElem ℬ x →
        x ^ n ∈ A.rootClosureUnion → x ∈ A.rootClosureUnion) ∧
      A.rootClosureUnion =
        sInf {T : Subalgebra R B | A ≤ T ∧
          ∀ ⦃x : B⦄ ⦃n : ℕ⦄, 1 ≤ n → SetLike.IsHomogeneousElem ℬ x → x ^ n ∈ T → x ∈ T} :=
  ⟨⟨A.le_rootClosureUnion, fun _ _ hn _ hx ↦
      ((Subalgebra.isRootClosedIn_iff _).mp A.isRootClosedIn_rootClosureUnion) hn hx⟩,
    Subalgebra.rootClosureUnion_eq_sInf_homogeneous_root ℬ hA⟩

/-- The graded monoid structure on the family `n ↦ (I ^ n)^♮` of natural closures of powers of
`I`. -/
scoped instance naturalClosureGradedMonoid (I : Ideal A) :
    SetLike.GradedMonoid (fun n : ℕ ↦ idealNaturalClosure (I ^ n)) where
  one_mem := by
    rw [pow_zero, Ideal.one_eq_top]
    exact le_idealNaturalClosure (⊤ : Ideal A) Submodule.mem_top
  mul_mem _ _ _ _ hx hy := by
    rw [pow_add]
    exact idealNaturalClosure_mul_le _ _ (Ideal.mul_mem_mul hx hy)

/-- The graded subalgebra `S = ⨁_{n ∈ ℕ} (I ^ n)^♮ t^n` of `A[X]`. -/
noncomputable def naturalClosureReesSubalgebra (I : Ideal A) : Subalgebra A A[X] :=
  TauCeti.coeffSubalgebra (fun n : ℕ ↦ idealNaturalClosure (I ^ n))

/-- Definitional unfolding of `naturalClosureReesSubalgebra`. -/
lemma naturalClosureReesSubalgebra_def (I : Ideal A) :
    naturalClosureReesSubalgebra I =
      TauCeti.coeffSubalgebra (fun n : ℕ ↦ idealNaturalClosure (I ^ n)) := by rfl

/-- Membership characterization for `naturalClosureReesSubalgebra`. -/
theorem mem_naturalClosureReesSubalgebra_iff {I : Ideal A} {f : A[X]} :
    f ∈ naturalClosureReesSubalgebra I ↔ ∀ n : ℕ, f.coeff n ∈ idealNaturalClosure (I ^ n) :=
  TauCeti.mem_coeffSubalgebra_iff

/-- A monomial `a X^n` belongs to `naturalClosureReesSubalgebra I` if and only if
`a ∈ idealNaturalClosure (I ^ n)`. -/
theorem monomial_mem_naturalClosureReesSubalgebra_iff {I : Ideal A} {n : ℕ} {a : A} :
    Polynomial.monomial n a ∈ naturalClosureReesSubalgebra I ↔ a ∈ idealNaturalClosure (I ^ n) :=
  TauCeti.monomial_mem_coeffSubalgebra_iff

/-- `reesAlgebra I` is contained in `naturalClosureReesSubalgebra I`. -/
theorem reesAlgebra_le_naturalClosureReesSubalgebra (I : Ideal A) :
    reesAlgebra I ≤ naturalClosureReesSubalgebra I := fun _ hf ↦
  mem_naturalClosureReesSubalgebra_iff.mpr fun n ↦
    le_idealNaturalClosure (I ^ n) ((mem_reesAlgebra_iff I _).mp hf n)

/-- `naturalClosureReesSubalgebra I` is homogeneous with respect to `polyGrade A`. -/
theorem isHomogeneous_naturalClosureReesSubalgebra (I : Ideal A) :
    DirectSum.SetLike.IsHomogeneous (polyGrade A) (naturalClosureReesSubalgebra I) :=
  isHomogeneous_coeffSubalgebra (fun n : ℕ ↦ idealNaturalClosure (I ^ n))

/-- Forward containment: `naturalClosureReesSubalgebra I` is contained in the root closure of
`reesAlgebra I` in `A[X]`. -/
theorem naturalClosureReesSubalgebra_le_reesRootClosure (I : Ideal A) :
    naturalClosureReesSubalgebra I ≤ (reesAlgebra I).rootClosureUnion := by
  intro f hf
  rw [f.as_sum_support]
  refine Subalgebra.sum_mem _ fun n _ ↦ ?_
  have han : f.coeff n ∈ idealNaturalClosure (I ^ n) :=
    mem_naturalClosureReesSubalgebra_iff.mp hf n
  obtain ⟨m, hm, ham⟩ := mem_idealNaturalClosure_iff.mp han
  obtain ⟨ℓ, hℓ, haℓ⟩ := mem_idealBoxedSharp_iff_pos.mp ham
  rw [← pow_mul] at haℓ
  have hmon : (Polynomial.monomial n (f.coeff n)) ^ m ∈ (reesAlgebra I).rootClosureIter ℓ := by
    rw [Polynomial.monomial_pow]
    exact lem_thm_containment_subalgebra I hℓ (n * m) haℓ
  refine Subalgebra.rootClosureIter_le_rootClosureUnion _ (ℓ + 1) ?_
  rw [Subalgebra.rootClosureIter_succ]
  exact Subalgebra.mem_rootStep_of_pow_mem hm hmon

/-- `naturalClosureReesSubalgebra I` is closed under taking positive roots of homogeneous elements
of `A[X]`. -/
theorem homogeneous_root_mem_naturalClosureReesSubalgebra (I : Ideal A) :
    ∀ ⦃x : A[X]⦄ ⦃n : ℕ⦄, 1 ≤ n → SetLike.IsHomogeneousElem (polyGrade A) x →
      x ^ n ∈ naturalClosureReesSubalgebra I → x ∈ naturalClosureReesSubalgebra I := by
  intro x n hn hx hxpow
  obtain ⟨d, a, rfl⟩ := isHomogeneousElem_polyGrade_iff.mp hx
  rw [Polynomial.monomial_pow, monomial_mem_naturalClosureReesSubalgebra_iff] at hxpow
  obtain ⟨ℓ, hℓ, haℓ⟩ := mem_idealNaturalClosure_iff.mp hxpow
  rw [← pow_mul, ← pow_mul, mul_assoc] at haℓ
  rw [pow_mul] at haℓ
  exact monomial_mem_naturalClosureReesSubalgebra_iff.mpr
    (mem_idealNaturalClosure_iff.mpr ⟨n * ℓ, Nat.mul_pos hn hℓ, haℓ⟩)

/-- `naturalClosureReesSubalgebra I` is root closed in `A[X]`. -/
theorem isRootClosedIn_naturalClosureReesSubalgebra (I : Ideal A) :
    IsRootClosedIn (naturalClosureReesSubalgebra I) A[X] := by
  have hrc : (naturalClosureReesSubalgebra I).toSubring.rootClosureUnion =
      (naturalClosureReesSubalgebra I).toSubring := by
    refine le_antisymm ?_ (naturalClosureReesSubalgebra I).toSubring.le_rootClosureUnion
    rw [(lem_thm_rev_containment (polyGrade A)
      (isHomogeneous_naturalClosureReesSubalgebra I)).2]
    exact sInf_le ⟨le_rfl, homogeneous_root_mem_naturalClosureReesSubalgebra I⟩
  rw [Subalgebra.isRootClosedIn_iff]
  intro x n hn hx
  have hx' : x ^ n ∈ (naturalClosureReesSubalgebra I).toSubring.rootClosureUnion := by
    rwa [hrc, Subalgebra.mem_toSubring]
  rw [← Subalgebra.mem_toSubring, ← hrc]
  exact (Subring.isRootClosedIn_iff.mp
    (naturalClosureReesSubalgebra I).toSubring.isRootClosedIn_rootClosureUnion) hn hx'

/-- Reverse containment: the root closure of `reesAlgebra I` in `A[X]` is contained in
`naturalClosureReesSubalgebra I`. -/
theorem reesRootClosure_le_naturalClosureReesSubalgebra (I : Ideal A) :
    (reesAlgebra I).rootClosureUnion ≤ naturalClosureReesSubalgebra I := by
  rw [(lem_thm_rev_containment_subalgebra (polyGrade A) (isHomogeneous_reesAlgebra I)).2]
  exact sInf_le ⟨reesAlgebra_le_naturalClosureReesSubalgebra I,
    homogeneous_root_mem_naturalClosureReesSubalgebra I⟩

/-- The iterative root closure of `reesAlgebra I` in `A[X]` equals
`naturalClosureReesSubalgebra I`. -/
theorem reesAlgebra_rootClosureUnion_eq (I : Ideal A) :
    (reesAlgebra I).rootClosureUnion = naturalClosureReesSubalgebra I :=
  le_antisymm (reesRootClosure_le_naturalClosureReesSubalgebra I)
    (naturalClosureReesSubalgebra_le_reesRootClosure I)

/-- The subring iterative root closure of `(reesAlgebra I).toSubring` in `A[X]` equals
`(naturalClosureReesSubalgebra I).toSubring`. -/
theorem reesAlgebra_toSubring_rootClosureUnion_eq (I : Ideal A) :
    (reesAlgebra I).toSubring.rootClosureUnion = (naturalClosureReesSubalgebra I).toSubring := by
  rw [← Subalgebra.toSubring_rootClosureUnion, reesAlgebra_rootClosureUnion_eq]

private lemma bot_subalgebra_reesAlgebra_toSubring (I : Ideal A) :
    (⊥ : Subalgebra (reesAlgebra I) A[X]).toSubring = (reesAlgebra I).toSubring := by
  ext x
  change x ∈ (⊥ : Subalgebra (reesAlgebra I) A[X]) ↔ x ∈ reesAlgebra I
  rw [Algebra.mem_bot]
  exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ s.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- The root closure `rootClosure (reesAlgebra I) A[X]`, restricted to scalars `A`, equals
`naturalClosureReesSubalgebra I`. -/
theorem reesAlgebra_rootClosure_eq (I : Ideal A) :
    (rootClosure (reesAlgebra I) A[X]).restrictScalars A = naturalClosureReesSubalgebra I := by
  apply Subalgebra.toSubring_injective
  change (rootClosure (reesAlgebra I) A[X]).toSubring = (naturalClosureReesSubalgebra I).toSubring
  rw [← Subalgebra.bot_rootClosureUnion_eq_rootClosure, Subalgebra.toSubring_rootClosureUnion,
    bot_subalgebra_reesAlgebra_toSubring, reesAlgebra_toSubring_rootClosureUnion_eq]

/-- The root closure `rootClosure (reesAlgebra I) A[X]` restricted to `A` equals
`TauCeti.coeffSubalgebra (fun n ↦ idealNaturalClosure (I ^ n))`. -/
theorem reesAlgebra_rootClosure_eq_coeffSubalgebra (I : Ideal A) :
    (rootClosure (reesAlgebra I) A[X]).restrictScalars A =
      TauCeti.coeffSubalgebra (fun n : ℕ ↦ idealNaturalClosure (I ^ n)) :=
  reesAlgebra_rootClosure_eq I

/-- An element `f : A[X]` lies in the root closure of `reesAlgebra I` in `A[X]` if and only if
`f.coeff n ∈ idealNaturalClosure (I ^ n)` for all `n : ℕ`. -/
theorem mem_reesAlgebra_rootClosure_iff {I : Ideal A} {f : A[X]} :
    f ∈ rootClosure (reesAlgebra I) A[X] ↔ ∀ n : ℕ, f.coeff n ∈ idealNaturalClosure (I ^ n) := by
  have hmem : f ∈ rootClosure (reesAlgebra I) A[X] ↔
      f ∈ (rootClosure (reesAlgebra I) A[X]).restrictScalars A := Iff.rfl
  rw [hmem, reesAlgebra_rootClosure_eq, mem_naturalClosureReesSubalgebra_iff]

/-- An element `f : A[X]` lies in `(reesAlgebra I).rootClosureUnion` if and only if
`f.coeff n ∈ idealNaturalClosure (I ^ n)` for all `n : ℕ`. -/
theorem mem_reesAlgebra_rootClosureUnion_iff {I : Ideal A} {f : A[X]} :
    f ∈ (reesAlgebra I).rootClosureUnion ↔ ∀ n : ℕ, f.coeff n ∈ idealNaturalClosure (I ^ n) := by
  rw [reesAlgebra_rootClosureUnion_eq, mem_naturalClosureReesSubalgebra_iff]

end Section3ReesRootClosure

end Papers.arxiv_2210_11979
