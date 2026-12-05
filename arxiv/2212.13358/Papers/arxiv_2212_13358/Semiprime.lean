module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Panasenko, "On radicals of Novikov
   algebras", arXiv:2212.13358 (v1), https://arxiv.org/abs/2212.13358, DOI:
   https://doi.org/10.1080/00927872.2023.2235420. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13358.PanasenkoIdeals

/-!
# Semiprime and Prime Non-Associative Novikov Algebras

This module formalizes Section 2 of Panasenko's paper on radicals of left Novikov algebras over a
field `F` of characteristic not `2`:

1. **The ideals `P(I)` and `T(I)`**: polarization of `(a * j) * j` and `(i * j) * j` yields
   `(a * i) * j ∈ subspaceP I` (`mul_mem_subspaceP`) and `(i₁ * i₂) * j ∈ subspaceT I`
   (`mul_mem_subspaceT`), identifying `subspaceP I` and `subspaceT I` with the two-sided ideals
   `idealP hchar I = (⊤ * I) * I` and `idealT hchar I = (I * I) * I` satisfying
   `idealP hchar I * idealP hchar I ≤ idealT hchar I ≤ idealP hchar I` (`lemma1_idealP_idealT`).
2. **Non-triviality in semiprime algebras**: for every nonzero ideal `I` of a semiprime left
   Novikov algebra over a field of characteristic not `2`, `idealT hchar I ≠ ⊥` and
   `subspaceT I ≠ ⊥` (`lemma2_idealT_ne_bot`, `lemma2_subspaceT_ne_bot`).
3. **Associator annihilation of `T(I)`** (characteristic-free): if `(I, I, n) = 0`, then
   `(A, A, n) ⊆ Ann_l(T(I))` (`lemma3_associator_mul_mul_eq_zero`,
   `lemma3_associator_subset_leftAnnihilator_subspaceT`); if `n ∈ nucleus ↥I`, then
   `(A, n, A) = (n, A, A) ⊆ Ann_l(T(I))`
   (`lemma3_nucleus_associator_subset_leftAnnihilator_subspaceT`), together with `idealT` wrappers.
4. **Nonzero ideals of prime non-associative Novikov algebras**: every nonzero ideal `I` of a prime
   non-associative left Novikov algebra over a field of characteristic not `2` has trivial nucleus
   (`theorem1_nucleus_ideal_eq_bot`) and is itself prime and non-associative
   (`theorem1_prime_nonassociative_ideal`); in particular, the heart of any subdirectly irreducible
   non-associative left Novikov algebra with idempotent heart is prime and non-associative
   (`corollary1_heart_nonassociative`).

## Main declarations

- `mul_mem_subspaceP`, `subspaceP_eq_top_mul_mul`, `mul_mem_subspaceT`, `subspaceT_eq_mul_mul`,
  `idealP`, `idealT`, `lemma1_idealP_idealT`.
- `lemma2_idealT_ne_bot`, `lemma2_subspaceT_ne_bot`.
- `lemma3_associator_mul_mul_eq_zero`, `lemma3_associator_subset_leftAnnihilator_subspaceT`,
  `lemma3_nucleus_associator_subset_leftAnnihilator_subspaceT`,
  `lemma3_associator_subset_leftAnnihilator_idealT`,
  `lemma3_nucleus_associator_subset_leftAnnihilator_idealT`.
- `theorem1_nucleus_ideal_eq_bot`, `theorem1_prime_nonassociative_ideal`,
  `corollary1_heart_nonassociative`.

## Source correspondence

- `main.tex` (`arXiv:2212.13358v1`): lines 64–135 (Section 2,
  covering the subspaces/ideals `P(I)` and `T(I)`, Lemmas 1–3, Theorem 1, and the prime
  non-associative part of Corollary 1; combining with simplicity of the heart is done downstream).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13358

open NonAssocAlgebra NonAssocRing

/-! ### 1. Ideals `P(I)` and `T(I)` -/

section IdealsPT
variable {F A : Type*} [Field F] [LeftNovikovRing A] [LeftNovikovAlgebra F A]

/-- In a left Novikov algebra over a field of characteristic not `2`, `subspaceP I` contains
every product `(a * i) * j` with `a : A` and `i, j ∈ I`. -/
theorem mul_mem_subspaceP (hchar : (2 : F) ≠ 0) {I : AlgIdeal F A} (a : A)
    {i j : A} (hi : i ∈ I) (hj : j ∈ I) : (a * i) * j ∈ subspaceP I := by
  have hsum : (a * (i + j)) * (i + j) - (a * i) * i - (a * j) * j ∈ subspaceP I := by
    refine (subspaceP I).sub_mem ((subspaceP I).sub_mem ?_ ?_) ?_
    · exact mul_self_mem_subspaceP a (I.add_mem hi hj)
    · exact mul_self_mem_subspaceP a hi
    · exact mul_self_mem_subspaceP a hj
  have htwo : (a * (i + j)) * (i + j) - (a * i) * i - (a * j) * j =
      (2 : F) • ((a * i) * j) := by
    rw [mul_add, mul_add, add_mul, add_mul, LeftNovikovRing.mul_right_comm a j i, two_smul]
    abel
  rw [htwo] at hsum
  have h := (subspaceP I).smul_mem (2 : F)⁻¹ hsum
  rwa [inv_smul_smul₀ hchar] at h

/-- In a left Novikov algebra over a field of characteristic not `2`, `subspaceP I` coincides with
the underlying submodule of `(⊤ * I) * I`. -/
theorem subspaceP_eq_top_mul_mul (hchar : (2 : F) ≠ 0) (I : AlgIdeal F A) :
    subspaceP I = ((⊤ * I) * I).toSubmodule := by
  apply le_antisymm
  · rw [subspaceP_def, Submodule.span_le]
    rintro z ⟨a, j, hj, rfl⟩
    exact AlgIdeal.mul_mem_mul (AlgIdeal.mul_mem_mul (AlgIdeal.mem_top a) hj) hj
  · rw [AlgIdeal.toSubmodule_mul, mulSubmodule_def, Submodule.span_le]
    rintro z ⟨u, hu, j, hj, rfl⟩
    rw [AlgIdeal.toSubmodule_mul, mulSubmodule_def] at hu
    refine Submodule.span_induction (p := fun u _ ↦ u * j ∈ subspaceP I) ?_ ?_ ?_ ?_ hu
    · rintro w ⟨a, _, i, hi, rfl⟩
      exact mul_mem_subspaceP hchar a hi hj
    · rw [zero_mul]
      exact (subspaceP I).zero_mem
    · intro x y _ _ hx hy
      rw [add_mul]
      exact (subspaceP I).add_mem hx hy
    · intro r x _ hx
      rw [smul_mul_assoc]
      exact (subspaceP I).smul_mem r hx

/-- In a left Novikov algebra over a field of characteristic not `2`, `subspaceT I` contains
every product `(i₁ * i₂) * j` with `i₁, i₂, j ∈ I`. -/
theorem mul_mem_subspaceT (hchar : (2 : F) ≠ 0) {I : AlgIdeal F A}
    {i₁ i₂ j : A} (hi₁ : i₁ ∈ I) (hi₂ : i₂ ∈ I) (hj : j ∈ I) : (i₁ * i₂) * j ∈ subspaceT I := by
  have hsum : (i₁ * (i₂ + j)) * (i₂ + j) - (i₁ * i₂) * i₂ - (i₁ * j) * j ∈ subspaceT I := by
    refine (subspaceT I).sub_mem ((subspaceT I).sub_mem ?_ ?_) ?_
    · exact mul_self_mem_subspaceT hi₁ (I.add_mem hi₂ hj)
    · exact mul_self_mem_subspaceT hi₁ hi₂
    · exact mul_self_mem_subspaceT hi₁ hj
  have htwo : (i₁ * (i₂ + j)) * (i₂ + j) - (i₁ * i₂) * i₂ - (i₁ * j) * j =
      (2 : F) • ((i₁ * i₂) * j) := by
    rw [mul_add, mul_add, add_mul, add_mul, LeftNovikovRing.mul_right_comm i₁ j i₂, two_smul]
    abel
  rw [htwo] at hsum
  have h := (subspaceT I).smul_mem (2 : F)⁻¹ hsum
  rwa [inv_smul_smul₀ hchar] at h

/-- In a left Novikov algebra over a field of characteristic not `2`, `subspaceT I` coincides with
the underlying submodule of `(I * I) * I`. -/
theorem subspaceT_eq_mul_mul (hchar : (2 : F) ≠ 0) (I : AlgIdeal F A) :
    subspaceT I = ((I * I) * I).toSubmodule := by
  apply le_antisymm
  · rw [subspaceT_def, Submodule.span_le]
    rintro z ⟨i, hi, j, hj, rfl⟩
    exact AlgIdeal.mul_mem_mul (AlgIdeal.mul_mem_mul hi hj) hj
  · rw [AlgIdeal.toSubmodule_mul, mulSubmodule_def, Submodule.span_le]
    rintro z ⟨u, hu, j, hj, rfl⟩
    rw [AlgIdeal.toSubmodule_mul, mulSubmodule_def] at hu
    refine Submodule.span_induction (p := fun u _ ↦ u * j ∈ subspaceT I) ?_ ?_ ?_ ?_ hu
    · rintro w ⟨i₁, hi₁, i₂, hi₂, rfl⟩
      exact mul_mem_subspaceT hchar hi₁ hi₂ hj
    · rw [zero_mul]
      exact (subspaceT I).zero_mem
    · intro x y _ _ hx hy
      rw [add_mul]
      exact (subspaceT I).add_mem hx hy
    · intro r x _ hx
      rw [smul_mul_assoc]
      exact (subspaceT I).smul_mem r hx

/-- In a left Novikov algebra over a field of characteristic not `2`, `idealP hchar I` is the
two-sided ideal `P(I)` whose underlying submodule is `subspaceP I`, equal to `(⊤ * I) * I`. -/
def idealP (hchar : (2 : F) ≠ 0) (I : AlgIdeal F A) : AlgIdeal F A :=
  AlgIdeal.mkOfIsTwoSided (subspaceP I) (by
    rw [subspaceP_eq_top_mul_mul hchar I]
    exact ((⊤ * I) * I).isTwoSidedIdealSubmodule_toSubmodule)

/-- The underlying `F`-submodule of `idealP hchar I` is `subspaceP I`. -/
@[simp]
theorem toSubmodule_idealP (hchar : (2 : F) ≠ 0) (I : AlgIdeal F A) :
    (idealP hchar I).toSubmodule = subspaceP I :=
  AlgIdeal.toSubmodule_mkOfIsTwoSided _ _

/-- An element belongs to `idealP hchar I` if and only if it belongs to `subspaceP I`. -/
@[simp]
theorem mem_idealP {hchar : (2 : F) ≠ 0} {I : AlgIdeal F A} {x : A} :
    x ∈ idealP hchar I ↔ x ∈ subspaceP I :=
  AlgIdeal.mem_mkOfIsTwoSided

/-- Characterization of `idealP hchar I` as the ideal product `(⊤ * I) * I`. -/
theorem idealP_def (hchar : (2 : F) ≠ 0) (I : AlgIdeal F A) :
    idealP hchar I = (⊤ * I) * I := by
  rw [← AlgIdeal.toSubmodule_inj, toSubmodule_idealP, subspaceP_eq_top_mul_mul hchar I]

/-- The ideal `idealP hchar I` is contained in `I`. -/
theorem idealP_le (hchar : (2 : F) ≠ 0) (I : AlgIdeal F A) : idealP hchar I ≤ I := by
  rw [← AlgIdeal.toSubmodule_le_toSubmodule, toSubmodule_idealP]
  exact subspaceP_le I

/-- In a left Novikov algebra over a field of characteristic not `2`, `idealT hchar I` is the
two-sided ideal `T(I)` whose underlying submodule is `subspaceT I`, equal to `(I * I) * I`. -/
def idealT (hchar : (2 : F) ≠ 0) (I : AlgIdeal F A) : AlgIdeal F A :=
  AlgIdeal.mkOfIsTwoSided (subspaceT I) (by
    rw [subspaceT_eq_mul_mul hchar I]
    exact ((I * I) * I).isTwoSidedIdealSubmodule_toSubmodule)

/-- The underlying `F`-submodule of `idealT hchar I` is `subspaceT I`. -/
@[simp]
theorem toSubmodule_idealT (hchar : (2 : F) ≠ 0) (I : AlgIdeal F A) :
    (idealT hchar I).toSubmodule = subspaceT I :=
  AlgIdeal.toSubmodule_mkOfIsTwoSided _ _

/-- An element belongs to `idealT hchar I` if and only if it belongs to `subspaceT I`. -/
@[simp]
theorem mem_idealT {hchar : (2 : F) ≠ 0} {I : AlgIdeal F A} {x : A} :
    x ∈ idealT hchar I ↔ x ∈ subspaceT I :=
  AlgIdeal.mem_mkOfIsTwoSided

/-- Characterization of `idealT hchar I` as the ideal product `(I * I) * I`. -/
theorem idealT_def (hchar : (2 : F) ≠ 0) (I : AlgIdeal F A) :
    idealT hchar I = (I * I) * I := by
  rw [← AlgIdeal.toSubmodule_inj, toSubmodule_idealT, subspaceT_eq_mul_mul hchar I]

/-- The ideal `idealT hchar I` is contained in `I`. -/
theorem idealT_le (hchar : (2 : F) ≠ 0) (I : AlgIdeal F A) : idealT hchar I ≤ I := by
  rw [← AlgIdeal.toSubmodule_le_toSubmodule, toSubmodule_idealT]
  exact subspaceT_le I

/-- In a left Novikov algebra over a field of characteristic not `2`, for any two-sided ideal `I`,
the ideals `P(I)` and `T(I)` satisfy `P(I) = (⊤ * I) * I`, `T(I) = (I * I) * I`,
`P(I) * P(I) ≤ T(I)`, and `T(I) ≤ P(I)`. -/
theorem lemma1_idealP_idealT (hchar : (2 : F) ≠ 0) (I : AlgIdeal F A) :
    idealP hchar I = (⊤ * I) * I ∧
    idealT hchar I = (I * I) * I ∧
    idealP hchar I * idealP hchar I ≤ idealT hchar I ∧
    idealT hchar I ≤ idealP hchar I := by
  refine ⟨idealP_def hchar I, idealT_def hchar I, ?_, ?_⟩
  · rw [AlgIdeal.mul_le]
    intro x hx y hy
    have hyI : y ∈ I := idealP_le hchar I hy
    rw [mem_idealP, subspaceP_def] at hx
    refine Submodule.span_induction (p := fun x _ ↦ x * y ∈ idealT hchar I) ?_ ?_ ?_ ?_ hx
    · rintro z ⟨a, j, hj, rfl⟩
      rw [mem_idealT, LeftNovikovRing.mul_right_comm _ j y, LeftNovikovRing.mul_right_comm a j y]
      exact mul_self_mem_subspaceT (I.mul_mem_left a hyI) hj
    · rw [zero_mul]
      exact (idealT hchar I).zero_mem
    · intro x₁ x₂ _ _ hx₁ hx₂
      rw [add_mul]
      exact (idealT hchar I).add_mem hx₁ hx₂
    · intro r x₁ _ hx₁
      rw [smul_mul_assoc]
      exact (idealT hchar I).smul_mem r hx₁
  · rw [← AlgIdeal.toSubmodule_le_toSubmodule, toSubmodule_idealT, toSubmodule_idealP]
    exact subspaceT_le_subspaceP I

end IdealsPT

/-! ### 2. Non-triviality of `T(I)` in semiprime algebras -/

section SemiprimeNonzeroT
variable {F A : Type*} [Field F] [LeftNovikovRing A] [LeftNovikovAlgebra F A]

/-- In a semiprime left Novikov algebra over a field of characteristic not `2`, every nonzero
two-sided ideal `I` has nonzero ideal `T(I)`. -/
theorem lemma2_idealT_ne_bot (hchar : (2 : F) ≠ 0) (hsp : IsSemiprimeAlgebra F A)
    {I : AlgIdeal F A} (hI : I ≠ ⊥) : idealT hchar I ≠ ⊥ := by
  intro hT
  have h1 := lemma1_idealP_idealT hchar I
  have hP2_le : idealP hchar I * idealP hchar I ≤ ⊥ := hT ▸ h1.2.2.1
  have hP : idealP hchar I = ⊥ := (isSemiprimeAlgebra_iff.mp hsp) _ (le_bot_iff.mp hP2_le)
  have htopII : (⊤ * I) * I = ⊥ := h1.1.symm.trans hP
  have hII2_le : (I * I) * (I * I) ≤ (⊤ * I) * I :=
    AlgIdeal.mul_mono (AlgIdeal.mul_mono le_top le_rfl) AlgIdeal.mul_le_left
  have hII2 : (I * I) * (I * I) = ⊥ := le_bot_iff.mp (htopII ▸ hII2_le)
  have hII : I * I = ⊥ := (isSemiprimeAlgebra_iff.mp hsp) _ hII2
  exact hI ((isSemiprimeAlgebra_iff.mp hsp) I hII)

/-- In a semiprime left Novikov algebra over a field of characteristic not `2`, every nonzero
two-sided ideal `I` has nonzero subspace `T(I)`. -/
theorem lemma2_subspaceT_ne_bot (hchar : (2 : F) ≠ 0) (hsp : IsSemiprimeAlgebra F A)
    {I : AlgIdeal F A} (hI : I ≠ ⊥) : subspaceT I ≠ ⊥ := by
  intro h
  apply lemma2_idealT_ne_bot hchar hsp hI
  rw [← AlgIdeal.toSubmodule_inj, toSubmodule_idealT, AlgIdeal.toSubmodule_bot, h]

end SemiprimeNonzeroT

/-! ### 3. Associator annihilation of `T(I)` -/

section Lemma3
variable {F A : Type*} [CommRing F] [LeftNovikovRing A] [LeftNovikovAlgebra F A]

private theorem associator_mul_mem_eq_zero (I : AlgIdeal F A) {n : A}
    (hn : ∀ i ∈ I, ∀ j ∈ I, associator i j n = 0)
    {u v : A} (hu : u ∈ I) (hv : v ∈ I) (c : A) :
    associator (u * v) c n = 0 := by
  rw [associator_mul_left_eq_mul_right, ← associator_mul_mid_eq_mul_right]
  exact hn u hu (c * v) (I.mul_mem_left c hv)

/-- If `I` is a two-sided ideal in a left Novikov algebra `A` and `n : A` satisfies `(I, I, n) = 0`,
then every associator `(a, b, n)` left-annihilates all products `x * y` with `x, y ∈ I`. -/
theorem lemma3_associator_mul_mul_eq_zero (I : AlgIdeal F A) {n : A}
    (hn : ∀ i ∈ I, ∀ j ∈ I, associator i j n = 0)
    (a b : A) {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    associator a b n * (x * y) = 0 := by
  rw [← associator_mul_left_eq_mul_right]
  have hdecomp : a * (x * y) = (a * x) * y - (x * a) * y + x * (a * y) := by
    have hsym : associator a x y = associator x a y := LeftPreLieRing.assoc_symm a x y
    rw [associator_apply, associator_apply] at hsym
    rw [← sub_eq_zero]
    calc a * (x * y) - ((a * x) * y - (x * a) * y + x * (a * y))
        = -((a * x * y - a * (x * y)) - (x * a * y - x * (a * y))) := by abel
      _ = 0 := by rw [sub_eq_zero.mpr hsym, neg_zero]
  have h1 := associator_mul_mem_eq_zero I hn (I.mul_mem_left a hx) hy b
  have h2 := associator_mul_mem_eq_zero I hn (I.mul_mem_right a hx) hy b
  have h3 := associator_mul_mem_eq_zero I hn hx (I.mul_mem_left a hy) b
  rw [hdecomp]
  simp only [associator_apply, add_mul, sub_mul] at h1 h2 h3 ⊢
  calc a * x * y * b * n - x * a * y * b * n + x * (a * y) * b * n -
          (a * x * y * (b * n) - x * a * y * (b * n) + x * (a * y) * (b * n))
      = (a * x * y * b * n - a * x * y * (b * n)) -
          (x * a * y * b * n - x * a * y * (b * n)) +
          (x * (a * y) * b * n - x * (a * y) * (b * n)) := by abel
    _ = 0 := by rw [h1, h2, h3, sub_zero, add_zero]

/-- If `I` is a two-sided ideal in a left Novikov algebra `A` and `n : A` satisfies `(I, I, n) = 0`,
then `(a, b, n)` lies in the left annihilator of `subspaceT I` for all `a, b : A`. -/
theorem lemma3_associator_subset_leftAnnihilator_subspaceT (I : AlgIdeal F A) {n : A}
    (hn : ∀ i ∈ I, ∀ j ∈ I, associator i j n = 0) (a b : A) :
    associator a b n ∈ leftAnnihilator F (subspaceT I : Set A) := by
  rw [mem_leftAnnihilator_iff]
  intro m hm
  change m ∈ subspaceT I at hm
  rw [subspaceT_def] at hm
  refine Submodule.span_induction (p := fun m _ ↦ associator a b n * m = 0) ?_ ?_ ?_ ?_ hm
  · rintro z ⟨i, hi, j, hj, rfl⟩
    exact lemma3_associator_mul_mul_eq_zero I hn a b (I.mul_mem_right j hi) hj
  · rw [mul_zero]
  · intro x y _ _ hx hy
    rw [mul_add, hx, hy, add_zero]
  · intro r x _ hx
    rw [mul_smul_comm, hx, smul_zero]

private theorem nucleus_associator_mul_mul_eq_zero (I : AlgIdeal F A) {n : ↥I}
    (hn : n ∈ nucleus ↥I) (a b : A) {i j : A} (hi : i ∈ I) (hj : j ∈ I) :
    associator (n : A) a b * ((i * j) * j) = 0 := by
  have hN1 : ∀ {x y : A}, x ∈ I → y ∈ I → ((n : A) * x) * y = (n : A) * (x * y) := by
    intro x y hx hy
    have h := (mem_leftNucleus_iff_mul_assoc.mp (mem_nucleus_iff.mp hn).1) ⟨x, hx⟩ ⟨y, hy⟩
    simpa only [Subtype.ext_iff, AlgIdeal.coe_mul] using h
  have hN1_assoc : ∀ {x y : A}, x ∈ I → y ∈ I → associator (n : A) x y = 0 := by
    intro x y hx hy
    rw [associator_apply, hN1 hx hy, sub_self]
  have hxi : a * j ∈ I := I.mul_mem_left a hj
  have hbi : b * i ∈ I := I.mul_mem_left b hi
  have hxb : (a * j) * b ∈ I := I.mul_mem_right b hxi
  have hstep1 : associator (n : A) a b * ((i * j) * j) =
      (associator (n : A) (a * j) b * i) * j := by
    calc associator (n : A) a b * ((i * j) * j)
        = associator ((n : A) * ((i * j) * j)) a b :=
            (associator_mul_left_eq_mul_right _ _ _ _).symm
      _ = associator (((n : A) * (i * j)) * j) a b := by
            rw [hN1 (I.mul_mem_right j hi) hj]
      _ = associator ((n : A) * (i * j)) (a * j) b := by
            rw [associator_mul_left_eq_mul_right, ← associator_mul_mid_eq_mul_right]
      _ = associator (((n : A) * i) * j) (a * j) b := by
            rw [hN1 hi hj]
      _ = (associator (n : A) (a * j) b * i) * j := by
            rw [associator_mul_left_eq_mul_right, associator_mul_left_eq_mul_right]
  have h_assoc_nxb : (((n : A) * (a * j)) * b) * i = ((n : A) * (a * j)) * (b * i) := by
    have h0 : associator ((n : A) * (a * j)) b i = 0 := by
      rw [associator_mul_left_eq_mul_right, ← associator_mul_mid_eq_mul_right]
      exact hN1_assoc (I.mul_mem_left b hxi) hi
    rwa [associator_apply, sub_eq_zero] at h0
  have hstep2 : associator (n : A) (a * j) b * i =
      (n : A) * ((a * j) * (b * i) - ((a * j) * b) * i) := by
    rw [associator_apply, sub_mul, h_assoc_nxb, hN1 hxi hbi, hN1 hxb hi, mul_sub]
  have hstep3 : (a * j) * (b * i) - ((a * j) * b) * i = -(associator a b i * j) := by
    rw [LeftNovikovRing.mul_right_comm a j (b * i), LeftNovikovRing.mul_right_comm a j b,
      LeftNovikovRing.mul_right_comm (a * b) j i, ← sub_mul, associator_apply,
      ← neg_sub ((a * b) * i) (a * (b * i)), neg_mul]
  have habi : associator a b i ∈ I :=
    I.sub_mem (I.mul_mem_left (a * b) hi) (I.mul_mem_left a hbi)
  have h_ass_shift : (associator a b i * j) * j = associator (a * j) (b * j) i := by
    rw [← associator_mul_left_eq_mul_right, ← associator_mul_mid_eq_mul_right]
  rw [hstep1, hstep2, hstep3, mul_neg, neg_mul, hN1 (I.mul_mem_right j habi) hj, h_ass_shift,
    subalgebra_nucleus_mul_associator_eq_zero I hn hxi (I.mul_mem_left b hj) hi, neg_zero]

/-- If `I` is a two-sided ideal in a left Novikov algebra `A` and `n ∈ nucleus ↥I`, then all
associators `(a, n, b)` and `(n, a, b)` for `a, b : A` lie in the left annihilator of
`subspaceT I`. -/
theorem lemma3_nucleus_associator_subset_leftAnnihilator_subspaceT (I : AlgIdeal F A) {n : ↥I}
    (hn : n ∈ nucleus ↥I) :
    (∀ a b : A, associator a (n : A) b ∈ leftAnnihilator F (subspaceT I : Set A)) ∧
    (∀ a b : A, associator (n : A) a b ∈ leftAnnihilator F (subspaceT I : Set A)) := by
  have hright : ∀ a b : A, associator (n : A) a b ∈ leftAnnihilator F (subspaceT I : Set A) := by
    intro a b
    rw [mem_leftAnnihilator_iff]
    intro m hm
    change m ∈ subspaceT I at hm
    rw [subspaceT_def] at hm
    refine Submodule.span_induction (p := fun m _ ↦ associator (n : A) a b * m = 0) ?_ ?_ ?_ ?_ hm
    · rintro z ⟨i, hi, j, hj, rfl⟩
      exact nucleus_associator_mul_mul_eq_zero I hn a b hi hj
    · rw [mul_zero]
    · intro x y _ _ hx hy
      rw [mul_add, hx, hy, add_zero]
    · intro r x _ hx
      rw [mul_smul_comm, hx, smul_zero]
  refine ⟨fun a b ↦ ?_, hright⟩
  rw [LeftPreLieRing.assoc_symm]
  exact hright a b

end Lemma3

section Lemma3IdealT
variable {F A : Type*} [Field F] [LeftNovikovRing A] [LeftNovikovAlgebra F A]

/-- Wrapper of `lemma3_associator_subset_leftAnnihilator_subspaceT` expressed for `idealT`. -/
theorem lemma3_associator_subset_leftAnnihilator_idealT (hchar : (2 : F) ≠ 0)
    (I : AlgIdeal F A) {n : A} (hn : ∀ i ∈ I, ∀ j ∈ I, associator i j n = 0) (a b : A) :
    associator a b n ∈ leftAnnihilator F (idealT hchar I : Set A) := by
  have hsub : (idealT hchar I : Set A) = (subspaceT I : Set A) := by
    rw [← AlgIdeal.coe_toSubmodule, toSubmodule_idealT]
  rw [hsub]
  exact lemma3_associator_subset_leftAnnihilator_subspaceT I hn a b

/-- Wrapper of `lemma3_nucleus_associator_subset_leftAnnihilator_subspaceT` expressed for
`idealT`. -/
theorem lemma3_nucleus_associator_subset_leftAnnihilator_idealT (hchar : (2 : F) ≠ 0)
    (I : AlgIdeal F A) {n : ↥I} (hn : n ∈ nucleus ↥I) :
    (∀ a b : A, associator a (n : A) b ∈ leftAnnihilator F (idealT hchar I : Set A)) ∧
    (∀ a b : A, associator (n : A) a b ∈ leftAnnihilator F (idealT hchar I : Set A)) := by
  have hsub : (idealT hchar I : Set A) = (subspaceT I : Set A) := by
    rw [← AlgIdeal.coe_toSubmodule, toSubmodule_idealT]
  rw [hsub]
  exact lemma3_nucleus_associator_subset_leftAnnihilator_subspaceT I hn

end Lemma3IdealT

/-! ### 4. Prime non-associative ideals and the heart -/

section PrimeAndHeart
variable {F A : Type*} [Field F] [LeftNovikovRing A] [LeftNovikovAlgebra F A]

/-- In a prime non-associative left Novikov algebra over a field of characteristic not `2`,
every nonzero two-sided ideal has trivial nucleus. -/
theorem theorem1_nucleus_ideal_eq_bot (hchar : (2 : F) ≠ 0)
    (hA : IsPrimeAlgebra F A) (hNA : ¬ IsAssociativeAlgebra A)
    {I : AlgIdeal F A} (hI : I ≠ ⊥) : nucleus ↥I = ⊥ := by
  have hT_ne : idealT hchar I ≠ ⊥ := lemma2_idealT_ne_bot hchar hA.isSemiprimeAlgebra hI
  have hAnn_bot : leftAnnihilator F (idealT hchar I : Set A) = ⊥ :=
    leftAnnihilator_eq_bot_of_isPrime hA hT_ne
  have hN_bot : nucleus A = ⊥ := nucleus_eq_bot_of_isPrime_not_isAssociative hA hNA
  rw [eq_bot_iff]
  intro n hn
  have hnR : ∀ i ∈ I, ∀ j ∈ I, associator i j (n : A) = 0 := by
    intro i hi j hj
    have h0 := (mem_rightNucleus_iff.mp (mem_nucleus_iff.mp hn).2.2) ⟨i, hi⟩ ⟨j, hj⟩
    have hval := congrArg Subtype.val h0
    simpa only [AlgIdeal.coe_associator, ZeroMemClass.coe_zero] using hval
  have hL3R := lemma3_associator_subset_leftAnnihilator_idealT hchar I hnR
  have hL3LM := lemma3_nucleus_associator_subset_leftAnnihilator_idealT hchar I hn
  have hnA : (n : A) ∈ nucleus A := by
    refine mem_nucleus_iff.mpr ⟨mem_leftNucleus_iff.mpr ?_,
      mem_middleNucleus_iff.mpr ?_, mem_rightNucleus_iff.mpr ?_⟩
    · intro a b
      have hm := hL3LM.2 a b
      rwa [hAnn_bot, Submodule.mem_bot] at hm
    · intro a b
      have hm := hL3LM.1 a b
      rwa [hAnn_bot, Submodule.mem_bot] at hm
    · intro a b
      have hm := hL3R a b
      rwa [hAnn_bot, Submodule.mem_bot] at hm
  rw [hN_bot, NonUnitalSubring.mem_bot] at hnA
  rw [NonUnitalSubring.mem_bot]
  exact Subtype.ext hnA

/-- In a prime non-associative left Novikov algebra over a field of characteristic not `2`,
every nonzero two-sided ideal is itself a prime non-associative left Novikov algebra. -/
theorem theorem1_prime_nonassociative_ideal (hchar : (2 : F) ≠ 0)
    (hA : IsPrimeAlgebra F A) (hNA : ¬ IsAssociativeAlgebra A)
    {I : AlgIdeal F A} (hI : I ≠ ⊥) :
    IsPrimeAlgebra F ↥I ∧ ¬ IsAssociativeAlgebra ↥I := by
  have hI_prime : IsPrimeAlgebra F ↥I := isPrimeAlgebra_ideal hchar hA hI
  refine ⟨hI_prime, ?_⟩
  intro hAss
  have htop : nucleus ↥I = ⊤ := isAssociativeAlgebra_iff_nucleus_eq_top.mp hAss
  have hbot : nucleus ↥I = ⊥ := theorem1_nucleus_ideal_eq_bot hchar hA hNA hI
  obtain ⟨x, y, hxy⟩ := hI_prime.nontrivial
  have hx0 : x = 0 := by
    have hx : x ∈ (⊥ : NonUnitalSubring ↥I) := by
      rw [← hbot, htop]
      exact trivial
    exact NonUnitalSubring.mem_bot.mp hx
  have hy0 : y = 0 := by
    have hy : y ∈ (⊥ : NonUnitalSubring ↥I) := by
      rw [← hbot, htop]
      exact trivial
    exact NonUnitalSubring.mem_bot.mp hy
  exact hxy (hx0.trans hy0.symm)

/-- In a subdirectly irreducible non-associative left Novikov algebra with an idempotent heart
over a field of characteristic not `2`, the heart is a prime non-associative left Novikov
algebra. -/
theorem corollary1_heart_nonassociative (hchar : (2 : F) ≠ 0)
    (hB : InClassB F A) (hNA : ¬ IsAssociativeAlgebra A) :
    IsPrimeAlgebra F ↥(heart F A) ∧ ¬ IsAssociativeAlgebra ↥(heart F A) := by
  have hHeart : HasIdempotentHeart F A := inClassB_iff.mp hB
  have hne : heart F A ≠ ⊥ := isSubdirectlyIrreducible_iff.mp (hasIdempotentHeart_iff.mp hHeart).1
  exact theorem1_prime_nonassociative_ideal hchar hHeart.isPrimeAlgebra hNA hne

end PrimeAndHeart

end Papers.arxiv_2212_13358
