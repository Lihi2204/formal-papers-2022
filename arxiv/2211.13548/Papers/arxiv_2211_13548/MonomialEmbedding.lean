module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho V. N. Phuong, Quang Hoa Tran, "A new
   proof of Stanley's theorem on the strong Lefschetz property", arXiv:2211.13548,
   https://arxiv.org/abs/2211.13548. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2211_13548.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Graded Embedding of Monomial Complete Intersections into Quadratic Complete Intersections

This module formalizes under standard Lean axioms the graded algebra embedding of an arbitrary
Artinian monomial complete intersection
`A = k[y_1, ..., y_n] / (y_1^{a_1 + 1}, ..., y_n^{a_n + 1})`
into the Artinian quadratic monomial complete intersection
`B = k[x_1, ..., x_m] / (x_1^2, ..., x_m^2)`
of the same socle degree `m = a_1 + ... + a_n`, following Ho V. N. Phuong and Quang Hoa Tran
(`arXiv:2211.13548`). All constructions and proofs are carried out uniformly for arbitrary `n : ℕ`
and arbitrary block sizes `a : Fin n → ℕ` (including `n = 0` and blocks with `a i = 0`).

## Main declarations

- `Papers.arxiv_2211_13548.blockVarSum`, `Papers.arxiv_2211_13548.blockSumPhi`: the block-sum
  elements in `QuadraticCIQuotient k (∑ j, a j)` partitioned via `finSigmaFinEquiv` and the
  resulting polynomial `k`-algebra homomorphism `φ : k[y_1, ..., y_n] →ₐ[k] B`, preserving the
  Lefschetz linear form (`blockSumPhi_sumLinearForm`) and homogeneous degrees
  (`blockSumPhi_mem_quadraticGrading`).
- `Papers.arxiv_2211_13548.quadratic_sum_X_pow_eq_zero_of_card_lt`,
  `Papers.arxiv_2211_13548.quadratic_sum_X_pow_card`,
  `Papers.arxiv_2211_13548.blockSumPhi_X_pow_succ_eq_zero`,
  `Papers.arxiv_2211_13548.monomialCIIdeal_le_ker_blockSumPhi`,
  `Papers.arxiv_2211_13548.blockSumPhi_prod_X_pow`: power identities for sums of distinct
  variables in `QuadraticCIQuotient`, vanishing of `φ` on `(y_1^{a_1 + 1}, ..., y_n^{a_n + 1})`,
  and the factorial formula `φ(y_1^{a_1} ⋯ y_n^{a_n}) = (∏_i a_i!) x_1 ⋯ x_m`.
- `Papers.arxiv_2211_13548.ker_blockSumPhi_eq_monomialCIIdeal`: the kernel identity
  `Ker(φ) = (y_1^{a_1 + 1}, ..., y_n^{a_n + 1})` over any field `k` with `char(k) = 0` or
  `∑ i, a i < char(k)`.
- `Papers.arxiv_2211_13548.monomialToQuadraticAlgHom`,
  `Papers.arxiv_2211_13548.monomialToQuadraticAlgHom_injective`,
  `Papers.arxiv_2211_13548.monomialEquivRangeQuadratic`,
  `Papers.arxiv_2211_13548.socleDegree_monomial_eq_socleDegree_quadratic`: the induced graded
  algebra embedding `A →ₐ[k] B`, the isomorphism `A ≃ₐ[k] Im(φ)` onto its image subalgebra, and
  equality of socle degrees of `A` and `B`.
- `Papers.arxiv_2211_13548.monomialToQuadraticPieceLinearMap`,
  `Papers.arxiv_2211_13548.monomialToQuadraticPieceLinearMap_injective`,
  `Papers.arxiv_2211_13548.monomialToQuadraticPieceLinearMap_comm_mulPow`: the degree-`j`
  `k`-linear inclusions `A_j →ₗ[k] B_j` and their commutativity with multiplication by `ℓ` and
  `ℓ^s`.

## Source correspondence

- Section 3 (`main.tex`, lines 244–251): `blockVarSum`, `blockSumPhi`,
  `blockSumPhi_sumLinearForm`, `blockSumPhi_mem_quadraticGrading`.
- Section 3, Claim (`main.tex`, lines 253–259): `blockSumPhi_X_pow_succ_eq_zero`,
  `monomialCIIdeal_le_ker_blockSumPhi`, `blockSumPhi_prod_X_pow`,
  `ker_blockSumPhi_eq_monomialCIIdeal`.
- Section 3 (`main.tex`, lines 262–271):
  `monomialToQuadraticAlgHom`, `monomialToQuadraticAlgHom_injective`,
  `monomialEquivRangeQuadratic`, `socleDegree_monomial_eq_socleDegree_quadratic`,
  `monomialToQuadraticPieceLinearMap`, `monomialToQuadraticPieceLinearMap_injective`,
  `monomialToQuadraticPieceLinearMap_comm_mulPow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_13548

/-! ### Block-sum homomorphism into the quadratic complete intersection -/

section BlockSumHom

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The `i`-th block-sum linear element `∑_{r < a_i} x_{α_{i - 1} + r + 1}` in
`QuadraticCIQuotient k (∑ j, a j)`, where `Fin (∑ j, a j)` is partitioned into blocks of sizes
`a 0, ..., a (n - 1)` via `finSigmaFinEquiv`. -/
noncomputable def blockVarSum (k : Type*) [CommRing k] {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    QuadraticCIQuotient k (∑ j : Fin n, a j) :=
  ∑ r : Fin (a i),
    Ideal.Quotient.mk (quadraticIdeal k (∑ j : Fin n, a j))
      (MvPolynomial.X (finSigmaFinEquiv ⟨i, r⟩))

/-- Definitional formula for `blockVarSum`. -/
theorem blockVarSum_def (k : Type*) [CommRing k] {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    blockVarSum k a i =
      ∑ r : Fin (a i),
        Ideal.Quotient.mk (quadraticIdeal k (∑ j : Fin n, a j))
          (MvPolynomial.X (finSigmaFinEquiv ⟨i, r⟩)) :=
  rfl

/-- Each block sum `blockVarSum k a i` belongs to the degree-`1` graded component
`quadraticGrading k (∑ j, a j) 1`. -/
theorem blockVarSum_mem_one (k : Type*) [CommRing k] {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    blockVarSum k a i ∈ quadraticGrading k (∑ j : Fin n, a j) 1 := by
  rw [blockVarSum_def]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  rw [show quadraticGrading k (∑ j : Fin n, a j) =
      monomialCIGrading k (fun _ : Fin (∑ j : Fin n, a j) ↦ 2) from rfl,
    monomialCIGrading_def]
  exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (MvPolynomial.isHomogeneous_X k (finSigmaFinEquiv ⟨i, r⟩))

/-- The block-sum `k`-algebra homomorphism
`φ : k[y_1, ..., y_n] →ₐ[k] k[x_1, ..., x_m] / (x_1^2, ..., x_m^2)` evaluating `y_i` at
`blockVarSum k a i`, where `m = ∑ j, a j`. -/
noncomputable def blockSumPhi (k : Type*) [CommRing k] {n : ℕ} (a : Fin n → ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] QuadraticCIQuotient k (∑ j : Fin n, a j) :=
  MvPolynomial.aeval (blockVarSum k a)

/-- Definitional formula for `blockSumPhi`. -/
theorem blockSumPhi_def (k : Type*) [CommRing k] {n : ℕ} (a : Fin n → ℕ) :
    blockSumPhi k a = MvPolynomial.aeval (blockVarSum k a) :=
  rfl

/-- `blockSumPhi k a` evaluates the `i`-th variable `X i` to `blockVarSum k a i`. -/
@[simp, grind =]
theorem blockSumPhi_X (k : Type*) [CommRing k] {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    blockSumPhi k a (MvPolynomial.X i) = blockVarSum k a i := by
  rw [blockSumPhi_def, MvPolynomial.aeval_X]

/-- `blockSumPhi k a` maps a constant polynomial `C c` to `algebraMap k _ c`. -/
theorem blockSumPhi_C (k : Type*) [CommRing k] {n : ℕ} (a : Fin n → ℕ) (c : k) :
    blockSumPhi k a (MvPolynomial.C c) =
      algebraMap k (QuadraticCIQuotient k (∑ j : Fin n, a j)) c := by
  rw [blockSumPhi_def, MvPolynomial.aeval_C]

/-- `blockSumPhi k a` sends the linear form `y_1 + ... + y_n` to the Lefschetz linear form
`x_1 + ... + x_m` in `QuadraticCIQuotient k (∑ j, a j)`. -/
theorem blockSumPhi_sumLinearForm (k : Type*) [CommRing k] {n : ℕ} (a : Fin n → ℕ) :
    blockSumPhi k a (sumLinearForm k n) = quadraticLefschetzElem k (∑ j : Fin n, a j) := by
  rw [sumLinearForm_def, map_sum]
  simp only [blockSumPhi_X, blockVarSum_def]
  rw [← Fintype.sum_sigma (f := fun p : (i : Fin n) × Fin (a i) ↦
      Ideal.Quotient.mk (quadraticIdeal k (∑ j : Fin n, a j))
        (MvPolynomial.X (finSigmaFinEquiv p))),
    Equiv.sum_comp finSigmaFinEquiv (fun q : Fin (∑ j : Fin n, a j) ↦
      Ideal.Quotient.mk (quadraticIdeal k (∑ j : Fin n, a j)) (MvPolynomial.X q)),
    show quadraticLefschetzElem k (∑ j : Fin n, a j) =
      monomialCILefschetzElem k (fun _ : Fin (∑ j : Fin n, a j) ↦ 2) from rfl,
    monomialCILefschetzElem_def, sumLinearForm_def, map_sum]

private theorem degree_eq_of_isHomogeneous_mem_support {k : Type*} [CommSemiring k] {n j : ℕ}
    {f : MvPolynomial (Fin n) k} (hf : f.IsHomogeneous j) {m : Fin n →₀ ℕ} (hm : m ∈ f.support) :
    m.degree = j := by
  have hmem : f ∈ AddMonoidAlgebra.supported k k {e : Fin n →₀ ℕ | e.degree = j} := by
    rw [← MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
    exact hf
  exact (AddMonoidAlgebra.mem_supported.mp hmem) hm

private theorem prod_X_pow_eq_monomial {k : Type*} [CommSemiring k] {n : ℕ} (r : Fin n → ℕ) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ r i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm r) (1 : k) := by
  classical
  rw [MvPolynomial.prod_X_pow]
  apply congrArg (fun e ↦ MvPolynomial.monomial e (1 : k))
  ext i
  simp [Finsupp.indicator]

/-- `blockSumPhi k a` maps homogeneous polynomials of degree `j` into the degree-`j` graded
component `quadraticGrading k (∑ i, a i) j`. -/
theorem blockSumPhi_mem_quadraticGrading {k : Type*} [CommRing k] {n : ℕ} (a : Fin n → ℕ)
    {j : ℕ} {f : MvPolynomial (Fin n) k} (hf : f.IsHomogeneous j) :
    blockSumPhi k a f ∈ quadraticGrading k (∑ i : Fin n, a i) j := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hdeg : ∑ i : Fin n, m i = j := by
    rw [← Finsupp.degree_eq_sum]
    exact degree_eq_of_isHomogeneous_mem_support hf hm
  have hmon :
      MvPolynomial.monomial m (f.coeff m) =
        f.coeff m • ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ m i := by
    rw [prod_X_pow_eq_monomial, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      MvPolynomial.C_mul_monomial, mul_one]
    apply congrArg (fun e ↦ MvPolynomial.monomial e (f.coeff m))
    ext i
    simp
  rw [hmon, map_smul, map_prod]
  refine Submodule.smul_mem _ (f.coeff m) ?_
  have hprod :=
    SetLike.prod_pow_mem_graded (quadraticGrading k (∑ i : Fin n, a i))
      (fun _ : Fin n ↦ 1) (blockVarSum k a) (F := Finset.univ) (fun i : Fin n ↦ m i)
      (fun i _ ↦ blockVarSum_mem_one k a i)
  simpa only [blockSumPhi_X, map_pow, smul_eq_mul, mul_one, hdeg] using hprod

end BlockSumHom

/-! ### Square-free power identities and top-monomial image in `QuadraticCIQuotient` -/

section QuadraticPowerIdentities

/-- Each variable `X p` squares to `0` in `QuadraticCIQuotient k m`. -/
theorem quadratic_mk_X_sq_eq_zero (k : Type*) [CommRing k] (m : ℕ) (p : Fin m) :
    (Ideal.Quotient.mk (quadraticIdeal k m) (MvPolynomial.X p)) ^ 2 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact X_pow_mem_monomialCIIdeal k (fun _ : Fin m ↦ 2) p

private theorem quadratic_prod_X_eq_zero_of_exists_ne_eq {k : Type*} [CommRing k] {m d : ℕ}
    (g : Fin d → Fin m) (hrep : ∃ r₁ r₂ : Fin d, r₁ ≠ r₂ ∧ g r₁ = g r₂) :
    (∏ r : Fin d,
      Ideal.Quotient.mk (quadraticIdeal k m) (MvPolynomial.X (g r))) = 0 := by
  classical
  obtain ⟨r₁, r₂, hne, heq⟩ := hrep
  let q : Fin m → QuadraticCIQuotient k m :=
    fun p ↦ Ideal.Quotient.mk (quadraticIdeal k m) (MvPolynomial.X p)
  change ∏ r ∈ (Finset.univ : Finset (Fin d)), q (g r) = 0
  rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ q (g r)) (Finset.mem_univ r₁)]
  have hr₂ : r₂ ∈ (Finset.univ : Finset (Fin d)).erase r₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase r₁) (fun r ↦ q (g r)) hr₂,
    ← mul_assoc, heq, ← sq]
  change (Ideal.Quotient.mk (quadraticIdeal k m) (MvPolynomial.X (g r₂))) ^ 2 * _ = 0
  rw [quadratic_mk_X_sq_eq_zero, zero_mul]

/-- In `QuadraticCIQuotient k m`, for any finite subset of variables `s : Finset (Fin m)` and
exponent `d > s.card`, the `d`-th power of `∑_{p ∈ s} x_p` vanishes by the pigeonhole principle. -/
theorem quadratic_sum_X_pow_eq_zero_of_card_lt (k : Type*) [CommRing k] {m : ℕ}
    (s : Finset (Fin m)) {d : ℕ} (hd : s.card < d) :
    (∑ p ∈ s, Ideal.Quotient.mk (quadraticIdeal k m) (MvPolynomial.X p)) ^ d = 0 := by
  classical
  rw [← Finset.sum_coe_sort s
      (fun p ↦ Ideal.Quotient.mk (quadraticIdeal k m) (MvPolynomial.X p)),
    Fintype.sum_pow]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  have hcard : Fintype.card s < Fintype.card (Fin d) := by
    simpa [Fintype.card_coe] using hd
  obtain ⟨r₁, r₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  exact quadratic_prod_X_eq_zero_of_exists_ne_eq (fun r ↦ (f r).1)
    ⟨r₁, r₂, hne, congrArg Subtype.val heq⟩

/-- In `QuadraticCIQuotient k m`, for any finite subset of variables `s : Finset (Fin m)`,
`(∑_{p ∈ s} x_p)^{|s|} = |s|! • ∏_{p ∈ s} x_p`. -/
theorem quadratic_sum_X_pow_card (k : Type*) [CommRing k] {m : ℕ} (s : Finset (Fin m)) :
    (∑ p ∈ s, Ideal.Quotient.mk (quadraticIdeal k m) (MvPolynomial.X p)) ^ s.card =
      (s.card.factorial : k) •
        Ideal.Quotient.mk (quadraticIdeal k m) (∏ p ∈ s, MvPolynomial.X p) := by
  classical
  let q : Fin m → QuadraticCIQuotient k m :=
    fun p ↦ Ideal.Quotient.mk (quadraticIdeal k m) (MvPolynomial.X p)
  rw [← Finset.sum_coe_sort s q, Fintype.sum_pow]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin s.card → s))
    (fun f : Fin s.card → s ↦ Function.Injective f)]
  have hnoninj :
      (∑ f ∈ Finset.univ.filter (fun f : Fin s.card → s ↦ ¬ Function.Injective f),
        ∏ r : Fin s.card, q (f r).1) = 0 := by
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    have hnot : ¬ Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [Function.Injective] at hnot
    push Not at hnot
    obtain ⟨r₁, r₂, heq, hne⟩ := hnot
    exact quadratic_prod_X_eq_zero_of_exists_ne_eq (fun r ↦ (f r).1)
      ⟨r₁, r₂, hne, congrArg Subtype.val heq⟩
  rw [hnoninj, add_zero]
  have hinj_term : ∀ f ∈ Finset.univ.filter (fun f : Fin s.card → s ↦ Function.Injective f),
      (∏ r : Fin s.card, q (f r).1) = ∏ p ∈ s, q p := by
    intro f hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [Fintype.card_coe]⟩
    let e : Fin s.card ≃ s := Equiv.ofBijective f hbij
    calc
      (∏ r : Fin s.card, q (f r).1) = ∏ r : Fin s.card, q (e r).1 := rfl
      _ = ∏ p : s, q p.1 := Equiv.prod_comp e (fun p : s ↦ q p.1)
      _ = ∏ p ∈ s, q p := Finset.prod_coe_sort s q
  rw [Finset.sum_congr rfl hinj_term, Finset.sum_const]
  have hcard_filter :
      (Finset.univ.filter (fun f : Fin s.card → s ↦ Function.Injective f)).card =
        s.card.factorial := by
    have hequiv :
        (Fin s.card ≃ s) ≃ {f : Fin s.card → s // Function.Injective f} :=
      { toFun := fun e ↦ ⟨e, e.injective⟩
        invFun := fun f ↦ Equiv.ofBijective f.1
          ((Fintype.bijective_iff_injective_and_card f.1).mpr
            ⟨f.2, by simp [Fintype.card_coe]⟩)
        left_inv := fun e ↦ by ext r; rfl
        right_inv := fun f ↦ by ext r; rfl }
    have hcard_sub :
        Fintype.card {f : Fin s.card → s // Function.Injective f} =
          (Finset.univ.filter (fun f : Fin s.card → s ↦ Function.Injective f)).card :=
      Fintype.card_subtype (fun f : Fin s.card → s ↦ Function.Injective f)
    have hcard_eq : Fintype.card (Fin s.card ≃ s) = s.card.factorial := by
      have e₀ : Fin s.card ≃ s := Fintype.equivOfCardEq (by simp [Fintype.card_coe])
      simpa using Fintype.card_equiv e₀
    exact hcard_sub.symm.trans ((Fintype.card_congr hequiv.symm).trans hcard_eq)
  rw [hcard_filter, ← map_prod (Ideal.Quotient.mk (quadraticIdeal k m)), Nat.cast_smul_eq_nsmul]

private theorem finSigmaFinEquiv_mk_injective {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    Function.Injective (fun r : Fin (a i) ↦ finSigmaFinEquiv (n := a) ⟨i, r⟩) := by
  intro r₁ r₂ h
  exact eq_of_heq (Sigma.ext_iff.mp (finSigmaFinEquiv.injective h)).2

private def blockFinset {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    Finset (Fin (∑ j : Fin n, a j)) :=
  Finset.univ.map ⟨fun r : Fin (a i) ↦ finSigmaFinEquiv ⟨i, r⟩,
    finSigmaFinEquiv_mk_injective a i⟩

private theorem card_blockFinset {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    (blockFinset a i).card = a i := by
  simp [blockFinset]

private theorem blockVarSum_eq_sum_blockFinset (k : Type*) [CommRing k] {n : ℕ}
    (a : Fin n → ℕ) (i : Fin n) :
    blockVarSum k a i =
      ∑ p ∈ blockFinset a i,
        Ideal.Quotient.mk (quadraticIdeal k (∑ j : Fin n, a j)) (MvPolynomial.X p) := by
  rw [blockVarSum_def, blockFinset, Finset.sum_map]
  rfl

/-- Under `blockSumPhi k a`, each generator `X i ^ (a i + 1)` maps to `0` in
`QuadraticCIQuotient k (∑ j, a j)`. -/
theorem blockSumPhi_X_pow_succ_eq_zero (k : Type*) [CommRing k] {n : ℕ} (a : Fin n → ℕ)
    (i : Fin n) :
    blockSumPhi k a (MvPolynomial.X i ^ (a i + 1)) = 0 := by
  rw [map_pow, blockSumPhi_X, blockVarSum_eq_sum_blockFinset]
  exact quadratic_sum_X_pow_eq_zero_of_card_lt k (blockFinset a i)
    (by rw [card_blockFinset]; omega)

/-- The monomial complete intersection ideal `(y_1^{a_1 + 1}, ..., y_n^{a_n + 1})` is contained in
the kernel of `blockSumPhi k a`. -/
theorem monomialCIIdeal_le_ker_blockSumPhi (k : Type*) [CommRing k] {n : ℕ} (a : Fin n → ℕ) :
    monomialCIIdeal k (fun i ↦ a i + 1) ≤ RingHom.ker (blockSumPhi k a).toRingHom := by
  rw [monomialCIIdeal_def, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  change blockSumPhi k a (MvPolynomial.X i ^ (a i + 1)) = 0
  exact blockSumPhi_X_pow_succ_eq_zero k a i

/-- Under `blockSumPhi k a`, the top socle monomial `∏ i, y_i^{a_i}` maps to
`(∏ i, a_i!) • mk (∏ p, x_p)` in `QuadraticCIQuotient k (∑ j, a j)`. -/
theorem blockSumPhi_prod_X_pow (k : Type*) [CommRing k] {n : ℕ} (a : Fin n → ℕ) :
    blockSumPhi k a (∏ i : Fin n, MvPolynomial.X i ^ a i) =
      (∏ i : Fin n, (a i).factorial : k) •
        Ideal.Quotient.mk (quadraticIdeal k (∑ j : Fin n, a j))
          (∏ p : Fin (∑ j : Fin n, a j), MvPolynomial.X p) := by
  rw [map_prod]
  have hfactor : ∀ i : Fin n,
      blockSumPhi k a (MvPolynomial.X i ^ a i) =
        ((a i).factorial : k) •
          Ideal.Quotient.mk (quadraticIdeal k (∑ j : Fin n, a j))
            (∏ p ∈ blockFinset a i, MvPolynomial.X p) := fun i ↦ by
    rw [map_pow, blockSumPhi_X, blockVarSum_eq_sum_blockFinset]
    conv_lhs => rw [← card_blockFinset a i]
    rw [quadratic_sum_X_pow_card, card_blockFinset]
  simp_rw [hfactor, Algebra.smul_def, Finset.prod_mul_distrib]
  rw [← map_prod (algebraMap k (QuadraticCIQuotient k (∑ j : Fin n, a j))),
    ← map_prod (Ideal.Quotient.mk (quadraticIdeal k (∑ j : Fin n, a j)))]
  refine congrArg₂ (· * ·) rfl ?_
  · congr 1
    have hprod_block : ∀ i : Fin n,
        (∏ p ∈ blockFinset a i,
            (MvPolynomial.X p : MvPolynomial (Fin (∑ j : Fin n, a j)) k)) =
          ∏ r : Fin (a i), MvPolynomial.X (finSigmaFinEquiv ⟨i, r⟩) := fun i ↦ by
      rw [blockFinset, Finset.prod_map]
      rfl
    simp_rw [hprod_block]
    rw [← Fintype.prod_sigma (f := fun q : (i : Fin n) × Fin (a i) ↦
      (MvPolynomial.X (finSigmaFinEquiv q) : MvPolynomial (Fin (∑ j : Fin n, a j)) k))]
    exact Equiv.prod_comp finSigmaFinEquiv (fun p ↦ MvPolynomial.X p)

end QuadraticPowerIdentities

/-! ### Exact kernel identity `Ker(φ) = (y_1^{a_1 + 1}, ..., y_n^{a_n + 1})` -/

section KernelClaim

private theorem natCast_factorial_ne_zero {k : Type*} [Field k] {r : ℕ}
    (hchar : ringChar k = 0 ∨ r < ringChar k) :
    (r.factorial : k) ≠ 0 := by
  induction r with
  | zero => simp
  | succ t ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    refine mul_ne_zero ?_ (ih (hchar.imp id fun h ↦ by omega))
    intro ht0
    have hdvd : ringChar k ∣ t + 1 :=
      (ringChar.spec k (t + 1)).mp (by exact_mod_cast ht0)
    rcases hchar with h0 | hlt
    · rw [h0, zero_dvd_iff] at hdvd
      omega
    · have hle := Nat.le_of_dvd (by omega) hdvd
      omega

private theorem prod_factorial_ne_zero {k : Type*} [Field k] {n : ℕ} (a : Fin n → ℕ)
    (hchar : ringChar k = 0 ∨ (∑ i : Fin n, a i) < ringChar k) :
    (∏ i : Fin n, ((a i).factorial : k)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  have hai : a i ≤ ∑ j : Fin n, a j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact natCast_factorial_ne_zero (hchar.imp id fun h ↦ lt_of_le_of_lt hai h)

private theorem monomial_mul_prod_X_pow {k : Type*} [CommSemiring k] {n : ℕ}
    (e : Fin n →₀ ℕ) (r : Fin n → ℕ) :
    MvPolynomial.monomial e (1 : k) *
        (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ r i) =
      MvPolynomial.monomial (e + Finsupp.equivFunOnFinite.symm r) (1 : k) := by
  rw [prod_X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]

/-- The kernel of `blockSumPhi k a` equals the monomial complete intersection ideal
`monomialCIIdeal k (fun i ↦ a i + 1)` over any field `k` whose characteristic is `0` or strictly
greater than `∑ i, a i`. -/
theorem ker_blockSumPhi_eq_monomialCIIdeal {k : Type*} [Field k] {n : ℕ} (a : Fin n → ℕ)
    (hchar : ringChar k = 0 ∨ (∑ i : Fin n, a i) < ringChar k) :
    RingHom.ker (blockSumPhi k a).toRingHom = monomialCIIdeal k (fun i ↦ a i + 1) := by
  classical
  let d : Fin n → ℕ := fun i ↦ a i + 1
  refine le_antisymm ?_ (monomialCIIdeal_le_ker_blockSumPhi k a)
  intro f hf
  by_contra hfJ
  let x : MonomialCIQuotient k d := Ideal.Quotient.mk (monomialCIIdeal k d) f
  have hx0 : x ≠ 0 := fun h0 ↦ hfJ (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  let b := monomialCIBasis k d
  have hsupp_ne : (b.repr x).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun hrepr ↦ hx0 (b.repr.injective (hrepr.trans (map_zero b.repr).symm))
  obtain ⟨e₀, he₀, hmin⟩ :=
    Finset.exists_min_image (b.repr x).support (fun e : MonomialBox d ↦ e.1.degree) hsupp_ne
  let c : k := b.repr x e₀
  have hc0 : c ≠ 0 := Finsupp.mem_support_iff.mp he₀
  let h : MvPolynomial (Fin n) k :=
    ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ (a i - e₀.1 i)
  have hfh_ker : blockSumPhi k a (f * h) = 0 := by
    have hmem : f * h ∈ RingHom.ker (blockSumPhi k a).toRingHom :=
      Ideal.mul_mem_right h _ hf
    exact hmem
  have hmk_fh :
      Ideal.Quotient.mk (monomialCIIdeal k d) (f * h) =
        c • Ideal.Quotient.mk (monomialCIIdeal k d)
          (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ a i) := by
    calc
      Ideal.Quotient.mk (monomialCIIdeal k d) (f * h)
        = x * Ideal.Quotient.mk (monomialCIIdeal k d) h := map_mul _ f h
      _ = (∑ e : MonomialBox d, b.repr x e • b e) *
            Ideal.Quotient.mk (monomialCIIdeal k d) h := by
          rw [b.sum_repr x]
      _ = ∑ e : MonomialBox d,
            b.repr x e • (b e * Ideal.Quotient.mk (monomialCIIdeal k d) h) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [smul_mul_assoc]
      _ = c • (b e₀ * Ideal.Quotient.mk (monomialCIIdeal k d) h) := by
          refine Finset.sum_eq_single e₀ (fun e _ hne ↦ ?_)
            (fun hnot ↦ absurd (Finset.mem_univ e₀) hnot)
          by_cases hce : b.repr x e = 0
          · rw [hce, zero_smul]
          · have he_supp : e ∈ (b.repr x).support := Finsupp.mem_support_iff.mpr hce
            have hdeg_le : e₀.1.degree ≤ e.1.degree := hmin e he_supp
            have hnot_le : ¬ ∀ i : Fin n, e.1 i ≤ e₀.1 i := by
              intro hle
              have hsum_le : ∑ i : Fin n, e.1 i ≤ ∑ i : Fin n, e₀.1 i :=
                Finset.sum_le_sum fun i _ ↦ hle i
              have hsum_eq : ∑ i : Fin n, e.1 i = ∑ i : Fin n, e₀.1 i := by
                rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at hdeg_le
                omega
              have hall := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).mp hsum_eq
              apply hne
              apply Subtype.ext
              ext i
              exact hall i (Finset.mem_univ i)
            push Not at hnot_le
            obtain ⟨i₀, hi₀⟩ := hnot_le
            have hprod_mem :
                MvPolynomial.monomial e.1 (1 : k) * h ∈ monomialCIIdeal k d := by
              rw [monomial_mul_prod_X_pow, mem_monomialCIIdeal_iff]
              intro m hm
              have hm_eq : m = e.1 + Finsupp.equivFunOnFinite.symm (fun i ↦ a i - e₀.1 i) :=
                Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
              subst hm_eq
              refine ⟨i₀, ?_⟩
              have he₀_lt : e₀.1 i₀ < a i₀ + 1 := e₀.2 i₀
              change a i₀ + 1 ≤ e.1 i₀ + (a i₀ - e₀.1 i₀)
              omega
            have hbe_zero :
                b e * Ideal.Quotient.mk (monomialCIIdeal k d) h = 0 := by
              rw [monomialCIBasis_apply, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
              exact hprod_mem
            rw [hbe_zero, smul_zero]
      _ = c • Ideal.Quotient.mk (monomialCIIdeal k d)
            (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ a i) := by
          congr 1
          rw [monomialCIBasis_apply, ← map_mul, monomial_mul_prod_X_pow, prod_X_pow_eq_monomial]
          apply congrArg (fun e ↦
            Ideal.Quotient.mk (monomialCIIdeal k d) (MvPolynomial.monomial e (1 : k)))
          ext i
          have he₀_lt : e₀.1 i < a i + 1 := e₀.2 i
          change e₀.1 i + (a i - e₀.1 i) = a i
          omega
  have hdiff_mem :
      f * h - MvPolynomial.C c *
          (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ a i) ∈
        monomialCIIdeal k d := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmk_fh, ← Ideal.Quotient.mkₐ_eq_mk k,
      ← map_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq, Ideal.Quotient.mkₐ_eq_mk,
      sub_self]
  have hdiff_phi :
      blockSumPhi k a
        (f * h - MvPolynomial.C c *
          (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ a i)) = 0 :=
    monomialCIIdeal_le_ker_blockSumPhi k a hdiff_mem
  rw [map_sub, hfh_ker, zero_sub, neg_eq_zero,
    show MvPolynomial.C c * (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ a i) =
      c • ∏ i : Fin n, MvPolynomial.X i ^ a i by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq],
    map_smul, blockSumPhi_prod_X_pow, smul_smul] at hdiff_phi
  have hscalar_ne : c * (∏ i : Fin n, ((a i).factorial : k)) ≠ 0 :=
    mul_ne_zero hc0 (prod_factorial_ne_zero a hchar)
  have hvec_ne :
      Ideal.Quotient.mk (quadraticIdeal k (∑ j : Fin n, a j))
        (∏ p : Fin (∑ j : Fin n, a j), MvPolynomial.X p) ≠ 0 := by
    simpa using
      mk_prod_X_pow_sub_one_ne_zero (k := k)
        (d := fun _ : Fin (∑ j : Fin n, a j) ↦ 2) (fun _ ↦ by decide)
  rcases smul_eq_zero.mp hdiff_phi with hs | hv
  · exact hscalar_ne (by simpa [Nat.cast_prod] using hs)
  · exact hvec_ne hv

end KernelClaim

/-! ### Induced graded algebra embedding, image isomorphism, and commutative diagram -/

section GradedEmbeddingAndDiagram

/-- The `k`-algebra homomorphism
`MonomialCIQuotient k (fun i ↦ a i + 1) →ₐ[k] QuadraticCIQuotient k (∑ i, a i)`
descended from `blockSumPhi k a`. -/
noncomputable def monomialToQuadraticAlgHom (k : Type*) [CommRing k] {n : ℕ} (a : Fin n → ℕ) :
    MonomialCIQuotient k (fun i ↦ a i + 1) →ₐ[k] QuadraticCIQuotient k (∑ i : Fin n, a i) :=
  Ideal.Quotient.liftₐ (monomialCIIdeal k (fun i ↦ a i + 1)) (blockSumPhi k a)
    (fun _ hf ↦ RingHom.mem_ker.mp (monomialCIIdeal_le_ker_blockSumPhi k a hf))

/-- Definitional formula for `monomialToQuadraticAlgHom`. -/
theorem monomialToQuadraticAlgHom_def (k : Type*) [CommRing k] {n : ℕ} (a : Fin n → ℕ) :
    monomialToQuadraticAlgHom k a =
      Ideal.Quotient.liftₐ (monomialCIIdeal k (fun i ↦ a i + 1)) (blockSumPhi k a)
        (fun _ hf ↦ RingHom.mem_ker.mp (monomialCIIdeal_le_ker_blockSumPhi k a hf)) :=
  rfl

/-- Evaluating `monomialToQuadraticAlgHom k a` on a residue class applies `blockSumPhi k a`. -/
@[simp, grind =]
theorem monomialToQuadraticAlgHom_mk (k : Type*) [CommRing k] {n : ℕ} (a : Fin n → ℕ)
    (f : MvPolynomial (Fin n) k) :
    monomialToQuadraticAlgHom k a
        (Ideal.Quotient.mk (monomialCIIdeal k (fun i ↦ a i + 1)) f) =
      blockSumPhi k a f := by
  have hcomp :=
    Ideal.Quotient.liftₐ_comp (monomialCIIdeal k (fun i ↦ a i + 1)) (blockSumPhi k a)
      (fun _ hf ↦ RingHom.mem_ker.mp (monomialCIIdeal_le_ker_blockSumPhi k a hf))
  rw [monomialToQuadraticAlgHom_def]
  exact DFunLike.congr_fun hcomp f

/-- `monomialToQuadraticAlgHom k a` maps the Lefschetz linear form `y_1 + ... + y_n` of the
monomial complete intersection to the Lefschetz linear form `x_1 + ... + x_m` of the quadratic
complete intersection. -/
@[simp]
theorem monomialToQuadraticAlgHom_lefschetzElem (k : Type*) [CommRing k] {n : ℕ}
    (a : Fin n → ℕ) :
    monomialToQuadraticAlgHom k a (monomialCILefschetzElem k (fun i ↦ a i + 1)) =
      quadraticLefschetzElem k (∑ i : Fin n, a i) := by
  rw [monomialCILefschetzElem_def, monomialToQuadraticAlgHom_mk, blockSumPhi_sumLinearForm]

/-- `monomialToQuadraticAlgHom k a` preserves homogeneous degrees, mapping
`monomialCIGrading k (fun i ↦ a i + 1) j` into `quadraticGrading k (∑ i, a i) j`. -/
theorem monomialToQuadraticAlgHom_mem_quadraticGrading {k : Type*} [CommRing k] {n : ℕ}
    (a : Fin n → ℕ) {j : ℕ} {x : MonomialCIQuotient k (fun i ↦ a i + 1)}
    (hx : x ∈ monomialCIGrading k (fun i ↦ a i + 1) j) :
    monomialToQuadraticAlgHom k a x ∈ quadraticGrading k (∑ i : Fin n, a i) j := by
  rw [monomialCIGrading_def] at hx
  obtain ⟨f, hf, rfl⟩ :=
    (TauCeti.GradedAlgebra.mem_quotientPiece_iff
      (MvPolynomial.homogeneousSubmodule (Fin n) k)
      (monomialCIIdeal k (fun i ↦ a i + 1))).mp hx
  rw [monomialToQuadraticAlgHom_mk]
  rw [MvPolynomial.mem_homogeneousSubmodule] at hf
  exact blockSumPhi_mem_quadraticGrading a hf

/-- The image subalgebra of `monomialToQuadraticAlgHom k a` coincides with the image subalgebra
`Im(φ) = (blockSumPhi k a).range` in `QuadraticCIQuotient k (∑ i, a i)`. -/
theorem range_monomialToQuadraticAlgHom_eq_range_blockSumPhi (k : Type*) [CommRing k] {n : ℕ}
    (a : Fin n → ℕ) :
    (monomialToQuadraticAlgHom k a).range = (blockSumPhi k a).range := by
  ext y
  simp only [AlgHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨f, (monomialToQuadraticAlgHom_mk k a f).symm⟩
  · rintro ⟨f, rfl⟩
    exact ⟨Ideal.Quotient.mk (monomialCIIdeal k (fun i ↦ a i + 1)) f,
      monomialToQuadraticAlgHom_mk k a f⟩

/-- When `char(k) = 0` or `∑ i, a i < char(k)`, the graded algebra homomorphism
`monomialToQuadraticAlgHom k a` is injective. -/
theorem monomialToQuadraticAlgHom_injective {k : Type*} [Field k] {n : ℕ} (a : Fin n → ℕ)
    (hchar : ringChar k = 0 ∨ (∑ i : Fin n, a i) < ringChar k) :
    Function.Injective (monomialToQuadraticAlgHom k a) := by
  intro x y hxy
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    ← ker_blockSumPhi_eq_monomialCIIdeal a hchar]
  change blockSumPhi k a (f - g) = 0
  rw [map_sub, sub_eq_zero]
  simpa only [monomialToQuadraticAlgHom_mk] using hxy

/-- Algebra isomorphism `A ≃ₐ[k] Im(φ)` identifying `MonomialCIQuotient k (fun i ↦ a i + 1)` with
its image subalgebra `(monomialToQuadraticAlgHom k a).range` inside
`QuadraticCIQuotient k (∑ i, a i)` when `char(k) = 0` or `∑ i, a i < char(k)`. -/
noncomputable def monomialEquivRangeQuadratic {k : Type*} [Field k] {n : ℕ} (a : Fin n → ℕ)
    (hchar : ringChar k = 0 ∨ (∑ i : Fin n, a i) < ringChar k) :
    MonomialCIQuotient k (fun i ↦ a i + 1) ≃ₐ[k] (monomialToQuadraticAlgHom k a).range :=
  AlgEquiv.ofInjective (monomialToQuadraticAlgHom k a)
    (monomialToQuadraticAlgHom_injective a hchar)

/-- Definitional formula for `monomialEquivRangeQuadratic`. -/
theorem monomialEquivRangeQuadratic_def {k : Type*} [Field k] {n : ℕ} (a : Fin n → ℕ)
    (hchar : ringChar k = 0 ∨ (∑ i : Fin n, a i) < ringChar k) :
    monomialEquivRangeQuadratic a hchar =
      AlgEquiv.ofInjective (monomialToQuadraticAlgHom k a)
        (monomialToQuadraticAlgHom_injective a hchar) :=
  rfl

/-- Coercing `monomialEquivRangeQuadratic a hchar x` to `QuadraticCIQuotient k (∑ i, a i)`
evaluates `monomialToQuadraticAlgHom k a x`. -/
@[simp]
theorem coe_monomialEquivRangeQuadratic_apply {k : Type*} [Field k] {n : ℕ} (a : Fin n → ℕ)
    (hchar : ringChar k = 0 ∨ (∑ i : Fin n, a i) < ringChar k)
    (x : MonomialCIQuotient k (fun i ↦ a i + 1)) :
    (monomialEquivRangeQuadratic a hchar x : QuadraticCIQuotient k (∑ i : Fin n, a i)) =
      monomialToQuadraticAlgHom k a x := by
  rw [monomialEquivRangeQuadratic_def, AlgEquiv.ofInjective_apply]

/-- The socle degree of `MonomialCIQuotient k (fun i ↦ a i + 1)` over any field `k` is
`∑ i, a i`. -/
theorem socleDegree_monomial_succ (k : Type*) [Field k] {n : ℕ} (a : Fin n → ℕ) :
    socleDegree k (monomialCIGrading k (fun i ↦ a i + 1)) = ∑ i : Fin n, a i := by
  rw [socleDegree_monomialCI (fun i ↦ Nat.le_add_left 1 (a i)), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    Nat.add_sub_cancel]

private theorem socleDegree_quadratic (k : Type*) [Field k] (m : ℕ) :
    socleDegree k (quadraticGrading k m) = m := by
  rw [socleDegree_monomialCI (fun _ : Fin m ↦ by decide)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- `MonomialCIQuotient k (fun i ↦ a i + 1)` and `QuadraticCIQuotient k (∑ i, a i)` have the same
socle degree `∑ i, a i`. -/
theorem socleDegree_monomial_eq_socleDegree_quadratic (k : Type*) [Field k] {n : ℕ}
    (a : Fin n → ℕ) :
    socleDegree k (monomialCIGrading k (fun i ↦ a i + 1)) =
      socleDegree k (quadraticGrading k (∑ i : Fin n, a i)) := by
  rw [socleDegree_monomial_succ, socleDegree_quadratic]

/-- The degree-`j` `k`-linear map `A_j →ₗ[k] B_j` induced by restricting
`monomialToQuadraticAlgHom k a` to homogeneous components. -/
noncomputable def monomialToQuadraticPieceLinearMap (k : Type*) [CommRing k] {n : ℕ}
    (a : Fin n → ℕ) (j : ℕ) :
    monomialCIGrading k (fun i ↦ a i + 1) j →ₗ[k] quadraticGrading k (∑ i : Fin n, a i) j where
  toFun x := ⟨monomialToQuadraticAlgHom k a x.1,
    monomialToQuadraticAlgHom_mem_quadraticGrading a x.2⟩
  map_add' x y := Subtype.ext (map_add (monomialToQuadraticAlgHom k a) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (monomialToQuadraticAlgHom k a) c x.1)

/-- Definitional formula for `monomialToQuadraticPieceLinearMap`. -/
theorem monomialToQuadraticPieceLinearMap_def (k : Type*) [CommRing k] {n : ℕ}
    (a : Fin n → ℕ) (j : ℕ) (x : monomialCIGrading k (fun i ↦ a i + 1) j) :
    (monomialToQuadraticPieceLinearMap k a j x : QuadraticCIQuotient k (∑ i : Fin n, a i)) =
      monomialToQuadraticAlgHom k a x.1 :=
  rfl

/-- Coercing `monomialToQuadraticPieceLinearMap k a j x` to `QuadraticCIQuotient k (∑ i, a i)`
evaluates `monomialToQuadraticAlgHom k a` on `x`. -/
@[simp, grind =]
theorem coe_monomialToQuadraticPieceLinearMap (k : Type*) [CommRing k] {n : ℕ}
    (a : Fin n → ℕ) (j : ℕ) (x : monomialCIGrading k (fun i ↦ a i + 1) j) :
    (monomialToQuadraticPieceLinearMap k a j x : QuadraticCIQuotient k (∑ i : Fin n, a i)) =
      monomialToQuadraticAlgHom k a x.1 :=
  rfl

/-- When `char(k) = 0` or `∑ i, a i < char(k)`, the degree-`j` linear map
`monomialToQuadraticPieceLinearMap k a j` is injective for every `j : ℕ`. -/
theorem monomialToQuadraticPieceLinearMap_injective {k : Type*} [Field k] {n : ℕ}
    (a : Fin n → ℕ) (hchar : ringChar k = 0 ∨ (∑ i : Fin n, a i) < ringChar k) (j : ℕ) :
    Function.Injective (monomialToQuadraticPieceLinearMap k a j) := by
  intro x y hxy
  apply Subtype.ext
  apply monomialToQuadraticAlgHom_injective a hchar
  simpa only [Subtype.ext_iff, coe_monomialToQuadraticPieceLinearMap] using hxy

/-- Elementwise commutativity of the graded embedding `A_i →ₗ[k] B_i` with multiplication by
`ℓ^s`. -/
@[simp]
theorem monomialToQuadraticPieceLinearMap_mulPowLinearMap (k : Type*) [CommRing k] {n : ℕ}
    (a : Fin n → ℕ) (i s : ℕ) (x : monomialCIGrading k (fun j ↦ a j + 1) i) :
    monomialToQuadraticPieceLinearMap k a (i + s)
        (GradedAlgebra.mulPowLinearMap (monomialCIGrading k (fun j ↦ a j + 1))
          (monomialCILefschetzElem_mem_one k (fun j ↦ a j + 1)) i s x) =
      GradedAlgebra.mulPowLinearMap (quadraticGrading k (∑ j : Fin n, a j))
        (monomialCILefschetzElem_mem_one k (fun _ ↦ 2)) i s
        (monomialToQuadraticPieceLinearMap k a i x) := by
  apply Subtype.ext
  rw [coe_monomialToQuadraticPieceLinearMap, GradedAlgebra.coe_mulPowLinearMap,
    GradedAlgebra.coe_mulPowLinearMap, coe_monomialToQuadraticPieceLinearMap, map_mul, map_pow,
    monomialToQuadraticAlgHom_lefschetzElem]

/-- Commutative diagram relating `s`-step Lefschetz multiplication `× ℓ^s` on
`MonomialCIQuotient k (fun j ↦ a j + 1)` and `QuadraticCIQuotient k (∑ j, a j)` via the graded
linear maps `monomialToQuadraticPieceLinearMap`. -/
theorem monomialToQuadraticPieceLinearMap_comm_mulPow (k : Type*) [CommRing k] {n : ℕ}
    (a : Fin n → ℕ) (i s : ℕ) :
    (monomialToQuadraticPieceLinearMap k a (i + s)).comp
        (GradedAlgebra.mulPowLinearMap (monomialCIGrading k (fun j ↦ a j + 1))
          (monomialCILefschetzElem_mem_one k (fun j ↦ a j + 1)) i s) =
      (GradedAlgebra.mulPowLinearMap (quadraticGrading k (∑ j : Fin n, a j))
          (monomialCILefschetzElem_mem_one k (fun _ ↦ 2)) i s).comp
        (monomialToQuadraticPieceLinearMap k a i) := by
  ext x
  exact congrArg Subtype.val (monomialToQuadraticPieceLinearMap_mulPowLinearMap k a i s x)

/-- Single-step (`s = 1`) commutative diagram `A_i --(× ℓ)--> A_{i + 1}` and
`B_i --(× ℓ)--> B_{i + 1}` along `monomialToQuadraticPieceLinearMap`. -/
theorem monomialToQuadraticPieceLinearMap_comm_mul_one (k : Type*) [CommRing k] {n : ℕ}
    (a : Fin n → ℕ) (i : ℕ) :
    (monomialToQuadraticPieceLinearMap k a (i + 1)).comp
        (GradedAlgebra.mulPowLinearMap (monomialCIGrading k (fun j ↦ a j + 1))
          (monomialCILefschetzElem_mem_one k (fun j ↦ a j + 1)) i 1) =
      (GradedAlgebra.mulPowLinearMap (quadraticGrading k (∑ j : Fin n, a j))
          (monomialCILefschetzElem_mem_one k (fun _ ↦ 2)) i 1).comp
        (monomialToQuadraticPieceLinearMap k a i) :=
  monomialToQuadraticPieceLinearMap_comm_mulPow k a i 1

/-- If multiplication by `ℓ^(m - 2 * i)` on `QuadraticCIQuotient k m` (`m = ∑ j, a j`) is
injective for `2 * i ≤ m` and `char(k) = 0` or `m < char(k)`, then multiplication by
`ℓ^(m - 2 * i)` on `MonomialCIQuotient k (fun j ↦ a j + 1)` is bijective. -/
theorem bijective_mulPowLinearMap_monomial_of_injective_quadratic {k : Type*} [Field k]
    {n : ℕ} (a : Fin n → ℕ)
    (hchar : ringChar k = 0 ∨ (∑ j : Fin n, a j) < ringChar k) {i : ℕ}
    (hi : 2 * i ≤ ∑ j : Fin n, a j)
    (hinjB : Function.Injective
      (GradedAlgebra.mulPowLinearMap (quadraticGrading k (∑ j : Fin n, a j))
        (monomialCILefschetzElem_mem_one k (fun _ ↦ 2)) i ((∑ j : Fin n, a j) - 2 * i))) :
    Function.Bijective
      (GradedAlgebra.mulPowLinearMap (monomialCIGrading k (fun j ↦ a j + 1))
        (monomialCILefschetzElem_mem_one k (fun j ↦ a j + 1)) i
        ((∑ j : Fin n, a j) - 2 * i)) := by
  set m := ∑ j : Fin n, a j
  have hinjA :
      Function.Injective
        (GradedAlgebra.mulPowLinearMap (monomialCIGrading k (fun j ↦ a j + 1))
          (monomialCILefschetzElem_mem_one k (fun j ↦ a j + 1)) i (m - 2 * i)) := by
    intro x y hxy
    apply monomialToQuadraticPieceLinearMap_injective a hchar i
    apply hinjB
    rw [← monomialToQuadraticPieceLinearMap_mulPowLinearMap k a i (m - 2 * i) x,
      ← monomialToQuadraticPieceLinearMap_mulPowLinearMap k a i (m - 2 * i) y, hxy]
  have hsum_eq : (∑ j : Fin n, (a j + 1)) - n = m := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Nat.add_sub_cancel]
  have hsym := hilbertFunction_monomialCI_symm (k := k)
    (d := fun j : Fin n ↦ a j + 1) (fun j ↦ Nat.le_add_left 1 (a j))
    (j := i) (by rw [hsum_eq]; omega)
  rw [hilbertFunction_def, hilbertFunction_def, hsum_eq] at hsym
  have hfin :
      Module.finrank k (monomialCIGrading k (fun j ↦ a j + 1) i) =
        Module.finrank k (monomialCIGrading k (fun j ↦ a j + 1) (i + (m - 2 * i))) := by
    rw [show i + (m - 2 * i) = m - i by omega]
    exact hsym
  exact ⟨hinjA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinjA⟩

end GradedEmbeddingAndDiagram

end Papers.arxiv_2211_13548
