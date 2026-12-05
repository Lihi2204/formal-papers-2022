module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. G. Styrt, "Elements of a Lie algebra
   acting nilpotently in all its representations", arXiv:2209.13309,
   https://arxiv.org/abs/2209.13309. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import TauCeti.Algebra.Lie.Derivation.Basic

/-!
# Derivations and nilpotence of multiplication by root vectors

This module formalizes the derivation and generalized-eigenspace facts from §2 of
O. G. Styrt, *"Elements of a Lie algebra acting nilpotently in all its representations"*
(`arXiv:2209.13309`), working under standard Lean axioms over an arbitrary non-associative
algebra `A`.

## Main declarations

* `Papers.arxiv_2209_13309.mul_mem_eigenspace_add`: for any derivation `d` of `A`, the product
  of `λ`- and `μ`-eigenvectors lies in the `(λ + μ)`-eigenspace.
* `Papers.arxiv_2209_13309.mul_mem_maxGenEigenspace_add`: for any derivation `d` of `A`, the
  product of vectors in the `λ`- and `μ`-generalized eigenspaces (root subspaces) lies in the
  `(λ + μ)`-generalized eigenspace.
* `Papers.arxiv_2209_13309.isNilpotent_mul_of_mem_maxGenEigenspace` and
  `Papers.arxiv_2209_13309.isNilpotent_mulFlip_of_mem_maxGenEigenspace`: over an algebraically
  closed field whose characteristic is zero or strictly larger than `finrank k A`, the left and
  right multiplication operators by any vector in the `λ`-root subspace of a derivation (`λ ≠ 0`)
  are nilpotent (with power `finrank k A` equal to `0`).

## Source correspondence

* Section 2, eigenspace product property (`A_λ(d) * A_μ(d) ⊆ A_{λ + μ}(d)`):
  `mul_mem_eigenspace_add`, `mul_mem_maxGenEigenspace_add`.
* Section 2, Lemma 1: `mul_pow_finrank_eq_zero_of_mem_maxGenEigenspace`,
  `mulFlip_pow_finrank_eq_zero_of_mem_maxGenEigenspace`,
  `isNilpotent_mul_of_mem_maxGenEigenspace`, and `isNilpotent_mulFlip_of_mem_maxGenEigenspace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_13309

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Eigenspaces and generalized eigenspaces under derivations -/

section Derivations

variable {k : Type*} {A : Type*} [Field k] [NonUnitalNonAssocRing A]
  [Module k A] [SMulCommClass k A A] [IsScalarTower k A A]

private lemma deriv_sub_smul_one_mul (d : TauCeti.derivationLieAlgebra k A) (r s : k)
    (x y : A) :
    ((d : Module.End k A) - (r + s) • (1 : Module.End k A)) (x * y) =
      ((d : Module.End k A) - r • (1 : Module.End k A)) x * y +
        x * ((d : Module.End k A) - s • (1 : Module.End k A)) y := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self,
    TauCeti.derivationLieAlgebra.leibniz, add_smul, sub_mul, mul_sub]
  rw [smul_mul_assoc, mul_smul_comm]
  abel

private lemma deriv_sub_smul_one_pow_mul (d : TauCeti.derivationLieAlgebra k A) (r s : k) :
    ∀ (n : ℕ) (x y : A),
      (((d : Module.End k A) - (r + s) • (1 : Module.End k A)) ^ n) (x * y) =
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i) •
            ((((d : Module.End k A) - r • (1 : Module.End k A)) ^ i) x *
              (((d : Module.End k A) - s • (1 : Module.End k A)) ^ (n - i)) y)
  | 0, x, y => by simp
  | n + 1, x, y => by
    have ih := deriv_sub_smul_one_pow_mul d r s n
    let D : Module.End k A := (d : Module.End k A)
    let dr : Module.End k A := D - r • (1 : Module.End k A)
    let ds : Module.End k A := D - s • (1 : Module.End k A)
    let drs : Module.End k A := D - (r + s) • (1 : Module.End k A)
    have hsucc : (drs ^ (n + 1)) (x * y) = drs ((drs ^ n) (x * y)) := by
      rw [pow_succ', mul_apply_eq_comp]
    change (drs ^ (n + 1)) (x * y) =
      ∑ i ∈ Finset.range (n + 2),
        ((n + 1).choose i) • ((dr ^ i) x * (ds ^ (n + 1 - i)) y)
    rw [hsucc, ih x y, map_sum]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        drs ((n.choose i) • ((dr ^ i) x * (ds ^ (n - i)) y)) =
          (n.choose i) • ((dr ^ (i + 1)) x * (ds ^ (n - i)) y) +
            (n.choose i) • ((dr ^ i) x * (ds ^ (n + 1 - i)) y) := by
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_nsmul, deriv_sub_smul_one_mul, nsmul_add]
      have h1 : dr ((dr ^ i) x) = (dr ^ (i + 1)) x := by
        rw [pow_succ', mul_apply_eq_comp]
      have h2 : ds ((ds ^ (n - i)) y) = (ds ^ (n + 1 - i)) y := by
        rw [Nat.sub_add_comm hin, pow_succ', mul_apply_eq_comp]
      rw [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hleft :
        ∑ i ∈ Finset.range (n + 1),
            (n.choose i) • ((dr ^ (i + 1)) x * (ds ^ (n - i)) y) =
          ∑ i ∈ Finset.range (n + 2),
            (if i = 0 then 0 else (n.choose (i - 1)) • ((dr ^ i) x * (ds ^ (n + 1 - i)) y)) := by
      rw [Finset.sum_range_succ' (n := n + 1)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.succ_sub_succ_eq_sub,
        Nat.sub_zero, add_zero]
    have hright :
        ∑ i ∈ Finset.range (n + 1),
            (n.choose i) • ((dr ^ i) x * (ds ^ (n + 1 - i)) y) =
          ∑ i ∈ Finset.range (n + 2),
            (n.choose i) • ((dr ^ i) x * (ds ^ (n + 1 - i)) y) := by
      rw [Finset.sum_range_succ (n := n + 1), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
        zero_smul, add_zero]
    rw [hleft, hright, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases i with _ | i
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        ← add_nsmul, Nat.choose_succ_succ']

/-- For a derivation `d` of `A` and scalars `r, s : k`, the product of an `r`-eigenvector and
an `s`-eigenvector lies in the `(r + s)`-eigenspace of `d`. -/
theorem mul_mem_eigenspace_add {d : TauCeti.derivationLieAlgebra k A} {r s : k} {x y : A}
    (hx : x ∈ (d : Module.End k A).eigenspace r)
    (hy : y ∈ (d : Module.End k A).eigenspace s) :
    x * y ∈ (d : Module.End k A).eigenspace (r + s) := by
  rw [Module.End.mem_eigenspace_iff] at hx hy ⊢
  rw [add_smul, TauCeti.derivationLieAlgebra.leibniz, hx, hy, smul_mul_assoc, mul_smul_comm]

/-- For a derivation `d` of `A` and scalars `r, s : k`, the product of elements in the
generalized `r`-eigenspace and generalized `s`-eigenspace of `d` lies in the generalized
`(r + s)`-eigenspace of `d`. -/
theorem mul_mem_maxGenEigenspace_add {d : TauCeti.derivationLieAlgebra k A} {r s : k} {x y : A}
    (hx : x ∈ (d : Module.End k A).maxGenEigenspace r)
    (hy : y ∈ (d : Module.End k A).maxGenEigenspace s) :
    x * y ∈ (d : Module.End k A).maxGenEigenspace (r + s) := by
  rw [Module.End.mem_maxGenEigenspace] at hx hy ⊢
  obtain ⟨m, hm⟩ := hx
  obtain ⟨l, hl⟩ := hy
  refine ⟨m + l, ?_⟩
  rw [deriv_sub_smul_one_pow_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases him : m ≤ i
  · have hpow : (((d : Module.End k A) - r • (1 : Module.End k A)) ^ i) x = 0 :=
      Module.End.pow_map_zero_of_le him hm
    simp [hpow]
  · have hil : l ≤ m + l - i := by omega
    have hpow : (((d : Module.End k A) - s • (1 : Module.End k A)) ^ (m + l - i)) y = 0 :=
      Module.End.pow_map_zero_of_le hil hl
    simp [hpow]

private lemma mul_pow_mem_maxGenEigenspace {d : TauCeti.derivationLieAlgebra k A}
    {r μ : k} {a : A} (ha : a ∈ (d : Module.End k A).maxGenEigenspace r) :
    ∀ (m : ℕ) {y : A}, y ∈ (d : Module.End k A).maxGenEigenspace μ →
      ((LinearMap.mul k A a) ^ m) y ∈ (d : Module.End k A).maxGenEigenspace ((m : k) * r + μ)
  | 0, y, hy => by simpa using hy
  | m + 1, y, hy => by
    rw [pow_succ', mul_apply_eq_comp, LinearMap.mul_apply']
    have ih := mul_pow_mem_maxGenEigenspace ha m hy
    have hmem := mul_mem_maxGenEigenspace_add ha ih
    have hsc : r + ((m : k) * r + μ) = (((m + 1 : ℕ) : k) * r + μ) := by
      push_cast
      ring
    rwa [hsc] at hmem

private lemma mulFlip_pow_mem_maxGenEigenspace {d : TauCeti.derivationLieAlgebra k A}
    {r μ : k} {a : A} (ha : a ∈ (d : Module.End k A).maxGenEigenspace r) :
    ∀ (m : ℕ) {y : A}, y ∈ (d : Module.End k A).maxGenEigenspace μ →
      (((LinearMap.mul k A).flip a) ^ m) y ∈
        (d : Module.End k A).maxGenEigenspace ((m : k) * r + μ)
  | 0, y, hy => by simpa using hy
  | m + 1, y, hy => by
    rw [pow_succ', mul_apply_eq_comp, LinearMap.flip_apply, LinearMap.mul_apply']
    have ih := mulFlip_pow_mem_maxGenEigenspace ha m hy
    have hmem := mul_mem_maxGenEigenspace_add ih ha
    have hsc : ((m : k) * r + μ) + r = (((m + 1 : ℕ) : k) * r + μ) := by
      push_cast
      ring
    rwa [hsc] at hmem

end Derivations

/-! ### Lemma 1: Nilpotence of left and right multiplication by root vectors -/

section

variable {k : Type*} {A : Type*} [Field k] [AddCommGroup A] [Module k A] [FiniteDimensional k A]

private lemma exists_maxGenEigenspace_eq_bot_of_char
    (hchar : ringChar k = 0 ∨ Module.finrank k A < ringChar k)
    (T : Module.End k A) {r : k} (hr : r ≠ 0) (μ : k) :
    ∃ m : Fin (Module.finrank k A + 1), T.maxGenEigenspace ((m : k) * r + μ) = ⊥ := by
  let n : ℕ := Module.finrank k A
  let f : Fin (n + 1) → k := fun m => (m : k) * r + μ
  have hinj : Function.Injective f := by
    intro i j hij
    have hsub : ((i : ℕ) : k) * r = ((j : ℕ) : k) * r := add_right_cancel hij
    have hcast : ((i : ℕ) : k) = ((j : ℕ) : k) := mul_right_cancel₀ hr hsub
    rcases hchar with h0 | hlt
    · have : CharP k 0 := ringChar.eq_iff.mp h0
      have : CharZero k := CharP.charP_to_charZero k
      exact Fin.ext (Nat.cast_injective hcast)
    · have hdiv : ((ringChar k : ℕ) : ℤ) ∣ ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) := by
        rw [← CharP.intCast_eq_zero_iff k (ringChar k)]
        push_cast
        exact sub_eq_zero.mpr hcast
      have hlt' : n < ringChar k := hlt
      have hi_lt : (i : ℕ) < ringChar k := by have := i.isLt; omega
      have hj_lt : (j : ℕ) < ringChar k := by have := j.isLt; omega
      have hzero : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = 0 := by
        by_contra hne
        have hle := Int.natAbs_le_of_dvd_ne_zero hdiv hne
        omega
      exact Fin.ext (by omega)
  by_contra hne
  push Not at hne
  have hind : iSupIndep (fun m : Fin (n + 1) => T.maxGenEigenspace (f m)) :=
    (Module.End.independent_maxGenEigenspace T).comp hinj
  have hpick : ∀ m : Fin (n + 1), ∃ v : A, v ∈ T.maxGenEigenspace (f m) ∧ v ≠ 0 := by
    intro m
    exact Submodule.exists_mem_ne_zero_of_ne_bot (hne m)
  choose v hv_mem hv_ne using hpick
  have hli : LinearIndependent k v := hind.linearIndependent _ hv_mem hv_ne
  have hcard : Fintype.card (Fin (n + 1)) ≤ n := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  exact absurd hcard (Nat.not_succ_le_self n)

end

section Lemma1

variable {k : Type*} {A : Type*} [Field k] [NonUnitalNonAssocRing A]
  [Module k A] [SMulCommClass k A A] [IsScalarTower k A A]
  [IsAlgClosed k] [FiniteDimensional k A]

private lemma end_pow_finrank_eq_zero_of_gen {d : TauCeti.derivationLieAlgebra k A}
    (hchar : ringChar k = 0 ∨ Module.finrank k A < ringChar k) {r : k} (hr : r ≠ 0)
    (X : Module.End k A)
    (hmaps : ∀ (μ : k) (m : ℕ) {y : A},
      y ∈ (d : Module.End k A).maxGenEigenspace μ →
        (X ^ m) y ∈ (d : Module.End k A).maxGenEigenspace ((m : k) * r + μ)) :
    X ^ Module.finrank k A = 0 := by
  let n : ℕ := Module.finrank k A
  have hspan : ⨆ μ : k, (d : Module.End k A).maxGenEigenspace μ = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top (d : Module.End k A)
  have hker : ∀ μ : k, (d : Module.End k A).maxGenEigenspace μ ≤ LinearMap.ker (X ^ n) := by
    intro μ y hy
    obtain ⟨m, hm⟩ := exists_maxGenEigenspace_eq_bot_of_char hchar (d : Module.End k A) hr μ
    have hpow : (X ^ (m : ℕ)) y = 0 := by
      have hmem := hmaps μ m hy
      rwa [hm, Submodule.mem_bot] at hmem
    rw [LinearMap.mem_ker]
    exact Module.End.pow_map_zero_of_le (Nat.le_of_lt_succ m.isLt) hpow
  have htop : (⊤ : Submodule k A) ≤ LinearMap.ker (X ^ n) := by
    rw [← hspan]
    exact iSup_le hker
  ext y
  exact (LinearMap.mem_ker.mp (htop Submodule.mem_top)).trans (LinearMap.zero_apply y).symm

/-- For a finite-dimensional algebra `A` over an algebraically closed field `k` whose
characteristic is zero or strictly greater than `finrank k A`, the `(finrank k A)`-th power of left
multiplication by any element in the generalized `r`-eigenspace of a derivation (`r ≠ 0`)
vanishes. -/
theorem mul_pow_finrank_eq_zero_of_mem_maxGenEigenspace
    (hchar : ringChar k = 0 ∨ Module.finrank k A < ringChar k)
    {d : TauCeti.derivationLieAlgebra k A} {r : k} (hr : r ≠ 0) {a : A}
    (ha : a ∈ (d : Module.End k A).maxGenEigenspace r) :
    (LinearMap.mul k A a) ^ Module.finrank k A = 0 :=
  end_pow_finrank_eq_zero_of_gen hchar hr (LinearMap.mul k A a)
    fun _ m _ hy => mul_pow_mem_maxGenEigenspace ha m hy

/-- For a finite-dimensional algebra `A` over an algebraically closed field `k` whose
characteristic is zero or strictly greater than `finrank k A`, the `(finrank k A)`-th power of
right multiplication by any element in the generalized `r`-eigenspace of a derivation (`r ≠ 0`)
vanishes. -/
theorem mulFlip_pow_finrank_eq_zero_of_mem_maxGenEigenspace
    (hchar : ringChar k = 0 ∨ Module.finrank k A < ringChar k)
    {d : TauCeti.derivationLieAlgebra k A} {r : k} (hr : r ≠ 0) {a : A}
    (ha : a ∈ (d : Module.End k A).maxGenEigenspace r) :
    ((LinearMap.mul k A).flip a) ^ Module.finrank k A = 0 :=
  end_pow_finrank_eq_zero_of_gen hchar hr ((LinearMap.mul k A).flip a)
    fun _ m _ hy => mulFlip_pow_mem_maxGenEigenspace ha m hy

/-- For a derivation `d` of a finite-dimensional algebra `A` over an algebraically closed field `k`
with `ringChar k = 0 ∨ finrank k A < ringChar k`, left multiplication by any vector in a nonzero
generalized eigenspace of `d` is nilpotent. -/
theorem isNilpotent_mul_of_mem_maxGenEigenspace
    (hchar : ringChar k = 0 ∨ Module.finrank k A < ringChar k)
    {d : TauCeti.derivationLieAlgebra k A} {r : k} (hr : r ≠ 0) {a : A}
    (ha : a ∈ (d : Module.End k A).maxGenEigenspace r) :
    IsNilpotent (LinearMap.mul k A a) :=
  ⟨Module.finrank k A, mul_pow_finrank_eq_zero_of_mem_maxGenEigenspace hchar hr ha⟩

/-- For a derivation `d` of a finite-dimensional algebra `A` over an algebraically closed field `k`
with `ringChar k = 0 ∨ finrank k A < ringChar k`, right multiplication by any vector in a nonzero
generalized eigenspace of `d` is nilpotent. -/
theorem isNilpotent_mulFlip_of_mem_maxGenEigenspace
    (hchar : ringChar k = 0 ∨ Module.finrank k A < ringChar k)
    {d : TauCeti.derivationLieAlgebra k A} {r : k} (hr : r ≠ 0) {a : A}
    (ha : a ∈ (d : Module.End k A).maxGenEigenspace r) :
    IsNilpotent ((LinearMap.mul k A).flip a) :=
  ⟨Module.finrank k A, mulFlip_pow_finrank_eq_zero_of_mem_maxGenEigenspace hchar hr ha⟩

end Lemma1

end Papers.arxiv_2209_13309
