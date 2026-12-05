module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming-Deh A. Huang, "On product
   decomposition", arXiv:2201.00653, https://arxiv.org/abs/2201.00653. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Papers.arxiv_2201_00653.AlgebraicPreliminaries
public import TauCeti.LinearAlgebra.Monomial

import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Main Product Decomposition and Uniqueness Theorems

This module formalizes the main equal-cardinality algebraic characterization of product
decomposition, the matrix factorization characterization, and the uniqueness theorem up to
monomial matrices under standard Lean axioms, following Ming-Deh A. Huang, *On product
decomposition* (`arXiv:2201.00653v1`).

## Main declarations

* `Papers.«arxiv-2201.00653».linearIndependent_of_zeroSet_finite_nonempty`: any $n$ polynomials in
  $n$ variables over an algebraically closed field whose common zero locus is finite and nonempty
  are $K$-linearly independent.
* `Papers.«arxiv-2201.00653».linearIndependent_inCoord_of_natDegree_eq`: univariate polynomials
  of positive degree $d \ge 1$ in distinct coordinate variables are $K$-linearly independent.
* `Papers.«arxiv-2201.00653».productDecomposition_same_card_iff`,
  `Papers.«arxiv-2201.00653».productDecomposition_same_card_iff_squarefree`,
  `Papers.«arxiv-2201.00653».productDecomposition_same_card_iff_basis`,
  `Papers.«arxiv-2201.00653».productDecomposition_same_card_iff_over_algebraicClosure`:
  equal-cardinality algebraic characterization of product decompositions for $d \ge 1$.
* `Papers.«arxiv-2201.00653».exists_productDecomposition_same_card_iff_matrix_factorization`,
  `exists_productDecomposition_same_card_iff_matrix_factorization_squarefree`, and
  `exists_productDecomposition_same_card_iff_matrix_factorization_all_deg`:
  matrix factorization characterization $\vec{g} = \rho \circ \vec{f} \circ \lambda$.
* `Papers.«arxiv-2201.00653».productDecomposition_unique_up_to_monomial`,
  `Papers.«arxiv-2201.00653».productDecomposition_unique_up_to_perm_smul`,
  `Papers.«arxiv-2201.00653».productDecomposition_unique_up_to_monomial_over`,
  `Papers.«arxiv-2201.00653».productDecomposition_unique_up_to_monomial_algebraicClosure`:
  uniqueness of equal-cardinality product decompositions up to monomial matrices for $d \ge 2$
  when $\mathrm{char}(K) \nmid d$.
* `Papers.«arxiv-2201.00653».theorem_main_counterexample_deg_zero`,
  `Papers.«arxiv-2201.00653».theorem_main_unique_counterexample_deg_one`,
  `Papers.«arxiv-2201.00653».theorem_main_unique_counterexample_char_dvd`,
  `Papers.«arxiv-2201.00653».theorem_main_unique_counterexample_algClosed_char_two`,
  `Papers.«arxiv-2201.00653».eq_decompose_counterexample_base_field`: standing-assumption-compliant
  boundary counterexamples and sharpness witnesses.
* `Papers.«arxiv-2201.00653».intended_domain_productDecomposition_benchmark`: joint non-vacuity
  benchmark instantiating both characterizations and uniqueness on a non-monomial quadratic system.

## Source correspondence

* Section 2, `\label{main}` (`arXiv:2201.00653v1`): `productDecomposition_same_card_iff`,
  `productDecomposition_same_card_iff_basis`, `productDecomposition_same_card_iff_squarefree`.
* Section 1, `\label{decompose}` (`arXiv:2201.00653v1`):
  `exists_productDecomposition_same_card_iff_matrix_factorization`,
  `exists_productDecomposition_same_card_iff_matrix_factorization_all_deg`.
* Section 2, `\label{main-unique}` (`arXiv:2201.00653v1`):
  `productDecomposition_unique_up_to_monomial`, `productDecomposition_unique_up_to_perm_smul`.
-/

public section

namespace Papers.arxiv_2201_00653

open scoped Matrix

/-! ### Linear independence from finite nonempty zero loci and basis transitions -/

section LinearIndependenceAndTransition

private lemma prod_notMem_of_forall_notMem {R α : Type*} [CommRing R] {P : Ideal R}
    [hP : P.IsPrime] {s : Finset α} {h : α → R} (hs : ∀ z ∈ s, h z ∉ P) :
    (∏ z ∈ s, h z) ∉ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hP.one_notMem
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hP.mul_notMem (hs a (Finset.mem_insert_self a s))
      (ih fun z hz ↦ hs z (Finset.mem_insert_of_mem hz))

/-- Over an algebraically closed field $K$, if $n$ polynomials $g_0, \ldots, g_{n-1} \in
K[X_0, \ldots, X_{n-1}]$ have a finite and nonempty common zero locus $Z(g_0, \ldots, g_{n-1})$,
then $g_0, \ldots, g_{n-1}$ are $K$-linearly independent. -/
theorem linearIndependent_of_zeroSet_finite_nonempty {n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    {g : Fin n → MvPolynomial (Fin n) K}
    (hfin : (zeroSet (Set.range g)).Finite) (hne : (zeroSet (Set.range g)).Nonempty) :
    LinearIndependent K g := by
  classical
  by_contra hli
  rw [Fintype.linearIndependent_iff] at hli
  push Not at hli
  obtain ⟨c, hsum, i₀, hci₀⟩ := hli
  obtain ⟨w₀, hw₀⟩ := hne
  let s : Finset (MvPolynomial (Fin n) K) := (Finset.univ.erase i₀).image g
  let I : Ideal (MvPolynomial (Fin n) K) := Ideal.span (s : Set (MvPolynomial (Fin n) K))
  have hgi₀_mem : g i₀ ∈ I := by
    have hneg : g i₀ = ∑ j ∈ Finset.univ.erase i₀, (-(c i₀)⁻¹ * c j) • g j := by
      have hadd := Finset.add_sum_erase (s := Finset.univ) (f := fun i ↦ c i • g i)
        (Finset.mem_univ i₀)
      rw [hsum] at hadd
      have hci : c i₀ • g i₀ = - ∑ j ∈ Finset.univ.erase i₀, c j • g j :=
        eq_neg_of_add_eq_zero_left hadd
      calc
        g i₀ = (c i₀)⁻¹ • (c i₀ • g i₀) := by rw [smul_smul, inv_mul_cancel₀ hci₀, one_smul]
        _ = (c i₀)⁻¹ • (- ∑ j ∈ Finset.univ.erase i₀, c j • g j) := by rw [hci]
        _ = ∑ j ∈ Finset.univ.erase i₀, (-(c i₀)⁻¹ * c j) • g j := by
          rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, neg_mul, neg_smul]
    rw [hneg]
    refine Ideal.sum_mem I fun j hj ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul]
    exact Ideal.mul_mem_left I _ (Ideal.subset_span (Finset.mem_image_of_mem g hj))
  have hI_eq : I = Ideal.span (Set.range g) := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro p hp
      rcases Finset.mem_image.mp (SetLike.mem_coe.mp hp) with ⟨j, _, rfl⟩
      exact Ideal.subset_span ⟨j, rfl⟩
    · rintro _ ⟨i, rfl⟩
      rcases eq_or_ne i i₀ with rfl | hi
      · exact hgi₀_mem
      · exact Ideal.subset_span
          (Finset.mem_image_of_mem g (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))
  have hZ_I : MvPolynomial.zeroLocus K I = zeroSet (Set.range g) := by
    rw [zeroSet_def, hI_eq]
  let m : Ideal (MvPolynomial (Fin n) K) := MvPolynomial.vanishingIdeal K {w₀}
  have hm_max : m.IsMaximal := inferInstance
  have hm_prime : m.IsPrime := hm_max.isPrime
  have hIm : I ≤ m := by
    rw [hI_eq, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    have hw₀' := (mem_zeroSet_iff.mp hw₀) (g i) ⟨i, rfl⟩
    simpa [MvPolynomial.aeval_def] using hw₀'
  have hm_min : m ∈ I.minimalPrimes := by
    refine ⟨⟨hm_prime, hIm⟩, fun P ⟨hP_prime, hIP⟩ hPm ↦ ?_⟩
    have : P.IsPrime := hP_prime
    have hZP_sub : MvPolynomial.zeroLocus K P ⊆ zeroSet (Set.range g) := by
      rw [← hZ_I]
      exact MvPolynomial.zeroLocus_anti_mono hIP
    have hZP_fin : (MvPolynomial.zeroLocus K P).Finite := hfin.subset hZP_sub
    let S : Finset (Fin n → K) := hZP_fin.toFinset.erase w₀
    let h : (Fin n → K) → MvPolynomial (Fin n) K := fun z ↦
      if hz : z ≠ w₀ then
        let k := Classical.choose (Function.ne_iff.mp hz)
        MvPolynomial.X k - MvPolynomial.C (z k)
      else 1
    have hh_notMem : ∀ z ∈ S, h z ∉ m := fun z hz ↦ by
      have hne : z ≠ w₀ := (Finset.mem_erase.mp hz).1
      let k := Classical.choose (Function.ne_iff.mp hne)
      have hk : z k ≠ w₀ k := Classical.choose_spec (Function.ne_iff.mp hne)
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp only [h, dite_eq_left hne, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply]
      exact sub_ne_zero.mpr (Ne.symm hk)
    have hh_zero : ∀ z ∈ S, MvPolynomial.aeval z (h z) = 0 := fun z hz ↦ by
      have hne : z ≠ w₀ := (Finset.mem_erase.mp hz).1
      simp only [h, dite_eq_left hne, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    let Q : MvPolynomial (Fin n) K := ∏ z ∈ S, h z
    have hQ_notMem_m : Q ∉ m := prod_notMem_of_forall_notMem hh_notMem
    have hQ_notMem_P : Q ∉ P := fun hQP ↦ hQ_notMem_m (hPm hQP)
    intro f hfm
    have hfQ_van : f * Q ∈ MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K P) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro z hz
      rw [map_mul]
      rcases eq_or_ne z w₀ with rfl | hne
      · have hfw₀ : MvPolynomial.aeval z f = 0 :=
          (MvPolynomial.mem_vanishingIdeal_singleton_iff z f).mp hfm
        rw [hfw₀, zero_mul]
      · have hzS : z ∈ S := Finset.mem_erase.mpr ⟨hne, hZP_fin.mem_toFinset.mpr hz⟩
        have hQz : MvPolynomial.aeval z Q = 0 := by
          have hdvd : h z ∣ Q := Finset.dvd_prod_of_mem h hzS
          rcases hdvd with ⟨r, hr⟩
          rw [hr, map_mul, hh_zero z hzS, zero_mul]
        rw [hQz, mul_zero]
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P] at hfQ_van
    exact (hP_prime.mem_or_mem hfQ_van).resolve_right hQ_notMem_P
  have hht := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (p := m) (s := s) hm_min
  rw [MvPolynomial.height_eq_natCard_of_isMaximal, Nat.card_eq_fintype_card,
    Fintype.card_fin] at hht
  have hs_lt : s.card < n := by
    have hcard_le : s.card ≤ (Finset.univ.erase i₀).card := Finset.card_image_le
    have herase : (Finset.univ.erase i₀).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    have hnpos : 0 < n := Fin.pos i₀
    omega
  exact hs_lt.not_ge (Nat.cast_le.mp hht)

/-- For $d \ge 1$, any family of univariate polynomials $f_i \in K[X]$ of degree $d$ (not
necessarily monic) embeds to a $K$-linearly independent family $f_i(X_i)$ in
$K[X_0, \ldots, X_{n-1}]$. -/
theorem linearIndependent_inCoord_of_natDegree_eq {n d : ℕ} {K : Type*} [Field K] (hd : 1 ≤ d)
    {f : Fin n → Polynomial K} (hf_deg : ∀ i, (f i).natDegree = d) :
    LinearIndependent K (fun i : Fin n ↦ inCoord i (f i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hcoeff : (∑ i, c i • inCoord i (f i)).coeff (Finsupp.single j d) = 0 := by
    rw [hc]; rfl
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · rw [coeff_inCoord_single, ← hf_deg j, Polynomial.coeff_natDegree] at hcoeff
    have hfj0 : f j ≠ 0 := fun h0 ↦ by
      have hdeg0 := hf_deg j
      rw [h0, Polynomial.natDegree_zero] at hdeg0
      omega
    exact (mul_eq_zero.mp hcoeff).resolve_right (Polynomial.leadingCoeff_ne_zero.mpr hfj0)
  · intro i _ hij
    rw [coeff_inCoord]
    split_ifs with hEq
    · exfalso
      have hval := DFunLike.congr_fun hEq j
      simp [hij] at hval; omega
    · simp
  · simp

private noncomputable def basisOfLinearIndependentSpanEq {n : ℕ} {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] {v : Fin n → M} {S : Submodule K M}
    (hli : LinearIndependent K v) (hspan : Submodule.span K (Set.range v) = S) :
    Module.Basis (Fin n) K S :=
  Module.Basis.mk
    (LinearIndependent.of_comp S.subtype
      (show LinearIndependent K (fun i ↦ S.subtype ⟨v i, hspan ▸ Submodule.subset_span ⟨i, rfl⟩⟩)
        from hli))
    (by
      rintro ⟨x, hx⟩ -
      rw [← hspan, Finsupp.mem_span_range_iff_exists_finsupp] at hx
      obtain ⟨c, hc⟩ := hx
      have hsub : (⟨x, hx⟩ : S) =
          ∑ i, c i • (⟨v i, hspan ▸ Submodule.subset_span ⟨i, rfl⟩⟩ : S) := by
        ext1
        simpa [Finsupp.sum_fintype] using hc.symm
      rw [hsub]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

private lemma coe_basisOfLinearIndependentSpanEq {n : ℕ} {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] {v : Fin n → M} {S : Submodule K M}
    (hli : LinearIndependent K v) (hspan : Submodule.span K (Set.range v) = S) (i : Fin n) :
    ((basisOfLinearIndependentSpanEq hli hspan i : S) : M) = v i := by
  simp [basisOfLinearIndependentSpanEq]

private lemma exists_gl_eq_sum_of_span_eq {n : ℕ} {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] {u v : Fin n → M}
    (hu : LinearIndependent K u) (hv : LinearIndependent K v)
    (hspan : Submodule.span K (Set.range u) = Submodule.span K (Set.range v)) :
    ∃ ρ : Matrix.GeneralLinearGroup (Fin n) K, ∀ i : Fin n, u i = ∑ j : Fin n, ρ.1 i j • v j := by
  let S := Submodule.span K (Set.range v)
  let bU := basisOfLinearIndependentSpanEq hu hspan
  let bV := basisOfLinearIndependentSpanEq hv rfl
  let A : Matrix (Fin n) (Fin n) K := fun i j ↦ bV.repr (bU i) j
  let B : Matrix (Fin n) (Fin n) K := fun j k ↦ bU.repr (bV j) k
  have hAB : A * B = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ j, bV.repr (bU i) j * bU.repr (bV j) k =
        bU.repr (∑ j, bV.repr (bU i) j • bV j) k := by
      rw [map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hsum, bV.sum_repr (bU i), bU.repr_self, Finsupp.single_apply, eq_comm]
  have hBA : B * A = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ j, bU.repr (bV i) j * bV.repr (bU j) k =
        bV.repr (∑ j, bU.repr (bV i) j • bU j) k := by
      rw [map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hsum, bU.sum_repr (bV i), bV.repr_self, Finsupp.single_apply, eq_comm]
  refine ⟨⟨A, B, hAB, hBA⟩, fun i ↦ ?_⟩
  have hrep := congrArg S.subtype (bV.sum_repr (bU i)).symm
  rw [map_sum] at hrep
  have hrep' : (bU i : M) = ∑ j, bV.repr (bU i) j • (bV j : M) := by
    simpa only [Submodule.coe_subtype, map_smul] using hrep
  simpa only [bU, bV, A, coe_basisOfLinearIndependentSpanEq] using hrep'

/-- An equal-cardinality product decomposition with $d \ge 1$ is automatically nonempty. -/
theorem IsProductDecomposition.nonempty_of_one_le_card {n d : ℕ} {R : Type*} [CommRing R]
    {W : Set (Fin n → R)} {lam : Matrix.GeneralLinearGroup (Fin n) R} {V : Fin n → Finset R}
    (hd : 1 ≤ d) (hV : ∀ i, (V i).card = d) (hlam : IsProductDecomposition W lam V) :
    W.Nonempty := by
  have hne : ∀ i, (V i).Nonempty := fun i ↦ Finset.card_pos.mp (hV i ▸ hd)
  choose y hy using hne
  have hy_box : y ∈ prodBox V := mem_prodBox_iff.mpr hy
  rw [isProductDecomposition_iff_eq_inv_image] at hlam
  rw [hlam]
  exact ⟨lam⁻¹.1 *ᵥ y, ⟨y, hy_box, rfl⟩⟩

/-- An equal-cardinality product decomposition $W \xrightarrow{\lambda} \prod_{i=0}^{n-1} V_i$ with
$|V_i| = d$ has cardinality $|W| = d^n$. -/
theorem IsProductDecomposition.ncard_eq_pow {n d : ℕ} {R : Type*} [CommRing R]
    {W : Set (Fin n → R)} {lam : Matrix.GeneralLinearGroup (Fin n) R} {V : Fin n → Finset R}
    (hV : ∀ i, (V i).card = d) (hlam : IsProductDecomposition W lam V) :
    W.ncard = d ^ n := by
  rw [hlam.ncard_eq]
  simp [hV]

private lemma squarefree_iff_ne_zero_and_nodup_roots {K : Type*} [Field K] [IsAlgClosed K]
    {p : Polynomial K} : Squarefree p ↔ p ≠ 0 ∧ p.roots.Nodup :=
  ⟨fun hs ↦ ⟨hs.ne_zero, Polynomial.nodup_roots (PerfectField.separable_iff_squarefree.mpr hs)⟩,
    fun ⟨hp0, hnodup⟩ ↦
      ((Polynomial.nodup_roots_iff_of_splits hp0 (IsAlgClosed.splits p)).mp hnodup).squarefree⟩

private lemma card_roots_toFinset_of_natDegree_nodup {d : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] (hd : 1 ≤ d) {p : Polynomial K} (hdeg : p.natDegree = d)
    (hnodup : p.roots.Nodup) :
    p ≠ 0 ∧ p.roots.toFinset.card = d := by
  have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  refine ⟨hp0, ?_⟩
  rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_roots_eq_natDegree, hdeg]

end LinearIndependenceAndTransition

/-! ### Equal-cardinality algebraic characterization and matrix factorization -/

section MainCharacterization

/-- **Equal-cardinality algebraic characterization of product decomposition**: over an algebraically
closed field $K$, for $d \ge 1$ and $W = Z(\{g_0, \ldots, g_{n-1}\})$ with $\deg g_i \le d$, $W$
admits a product decomposition $\lambda(W) = \prod_{i=0}^{n-1} V_i$ with $|V_i| = d$ for all $i$
if and only if $g_0, \ldots, g_{n-1}$ are $K$-linearly independent, span $I(W)_d$, and there exist
$\mu \in \mathrm{GL}_n(K)$ and univariate polynomials $f_0, \ldots, f_{n-1} \in K[X]$ of degree
$d$ without multiple roots whose coordinate embeddings $f_i(X_i)$ span the same $K$-subspace as
$g_i \circ \mu$. -/
theorem productDecomposition_same_card_iff {n d : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (hd : 1 ≤ d) (W : Set (Fin n → K)) (g : Fin n → MvPolynomial (Fin n) K)
    (hW : W = zeroSet (Set.range g)) (hdeg : ∀ i, (g i).totalDegree ≤ d) :
    (∃ (lam : Matrix.GeneralLinearGroup (Fin n) K) (V : Fin n → Finset K),
      (∀ i, (V i).card = d) ∧ IsProductDecomposition W lam V) ↔
    (LinearIndependent K g ∧
      Submodule.span K (Set.range g) = vanishingIdealDeg W d ∧
      ∃ (mu : Matrix.GeneralLinearGroup (Fin n) K) (f : Fin n → Polynomial K),
        (∀ i, (f i).natDegree = d ∧ (f i).roots.Nodup) ∧
        Submodule.span K (Set.range fun i ↦ inCoord i (f i)) =
          Submodule.span K (Set.range fun i ↦ pullbackGL mu (g i))) := by
  classical
  constructor
  · rintro ⟨lam, V, hV, hlam⟩
    have hWne : W.Nonempty := hlam.nonempty_of_one_le_card hd hV
    have hWfin : W.Finite := hlam.finite
    have hli : LinearIndependent K g :=
      linearIndependent_of_zeroSet_finite_nonempty (hW ▸ hWfin) (hW ▸ hWne)
    have hsub_le : Submodule.span K (Set.range g) ≤ vanishingIdealDeg W d := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, mem_vanishingIdealDeg_iff]
      refine ⟨fun x hx ↦ ?_, hdeg i⟩
      rw [hW, mem_zeroSet_iff] at hx
      exact hx (g i) ⟨i, rfl⟩
    have hVW : prodBox V = (fun x ↦ lam.1 *ᵥ x) '' W :=
      ((isProductDecomposition_def W lam V).mp hlam).symm
    have hfin_van : Module.Finite K (vanishingIdealDeg W d) := by
      rw [vanishingIdealDeg_def]; infer_instance
    have hrank_van : Module.finrank K (vanishingIdealDeg W d) = n := by
      rw [← (pullbackGLVanishingIdealDegEquiv lam hVW d).finrank_eq]
      exact finrank_vanishingIdealDeg_prodBox hd hV
    have hrank_span : Module.finrank K (Submodule.span K (Set.range g)) = n := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hspan_eq : Submodule.span K (Set.range g) = vanishingIdealDeg W d :=
      Submodule.eq_of_le_of_finrank_eq hsub_le (hrank_span.trans hrank_van.symm)
    let mu : Matrix.GeneralLinearGroup (Fin n) K := lam⁻¹
    let f : Fin n → Polynomial K := fun i ↦ Lagrange.nodal (V i) id
    refine ⟨hli, hspan_eq, mu, f, fun i ↦ ⟨(Lagrange.natDegree_nodal).trans (hV i),
      Polynomial.nodup_roots
        (Polynomial.separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h ↦ h)⟩, ?_⟩
    have hWV : W = (fun x ↦ mu.1 *ᵥ x) '' prodBox V := by
      simpa [mu] using (isProductDecomposition_iff_eq_inv_image W lam V).mp hlam
    have hmap_van : (vanishingIdealDeg W d).map (pullbackGL mu).toLinearMap =
        vanishingIdealDeg (prodBox V) d := map_pullbackGL_vanishingIdealDeg mu hWV d
    have hspan_pullback :
        Submodule.span K (Set.range fun i ↦ pullbackGL mu (g i)) =
          vanishingIdealDeg (prodBox V) d := by
      have hrange : (Set.range fun i ↦ pullbackGL mu (g i)) =
          (pullbackGL mu).toLinearMap '' Set.range g := by
        ext p; simp
      rw [hrange, ← Submodule.map_span, hspan_eq, hmap_van]
    have hspan_f : Submodule.span K (Set.range fun i ↦ inCoord i (f i)) =
        vanishingIdealDeg (prodBox V) d := by
      let bV := basisVanishingIdealDegProdBox hd hV
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨i, rfl⟩
        dsimp only [f]
        rw [SetLike.mem_coe, ← coe_basisVanishingIdealDegProdBox hd hV i]
        exact (bV i).2
      · intro p hp
        have hrep := congrArg (vanishingIdealDeg (prodBox V) d).subtype (bV.sum_repr ⟨p, hp⟩)
        simp only [Submodule.coe_subtype, map_sum, map_smul, bV,
          coe_basisVanishingIdealDegProdBox] at hrep
        dsimp only [f]
        rw [← hrep]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [hspan_f, hspan_pullback]
  · rintro ⟨_, _, mu, f, hf, hspan⟩
    let lam : Matrix.GeneralLinearGroup (Fin n) K := mu⁻¹
    let V : Fin n → Finset K := fun i ↦ (f i).roots.toFinset
    have hf0 : ∀ i, f i ≠ 0 ∧ (V i).card = d := fun i ↦
      card_roots_toFinset_of_natDegree_nodup hd (hf i).1 (hf i).2
    refine ⟨lam, V, fun i ↦ (hf0 i).2, ?_⟩
    rw [isProductDecomposition_iff_forall_mem]
    intro x
    have hzero : zeroSet (Set.range fun i ↦ inCoord i (f i)) =
        zeroSet (Set.range fun i ↦ pullbackGL mu (g i)) := zeroSet_eq_of_span_eq hspan
    have hmem_iff : x ∈ W ↔ lam.1 *ᵥ x ∈ zeroSet (Set.range fun i ↦ pullbackGL mu (g i)) := by
      rw [hW, mem_zeroSet_iff, mem_zeroSet_iff, Set.forall_mem_range, Set.forall_mem_range]
      constructor
      · intro hx i
        rw [eval_pullbackGL, show mu.1 *ᵥ (lam.1 *ᵥ x) = x by simp [lam]]
        exact hx i
      · intro hx i
        have hpull := hx i
        rwa [eval_pullbackGL, show mu.1 *ᵥ (lam.1 *ᵥ x) = x by simp [lam]] at hpull
    rw [hmem_iff, ← hzero, mem_zeroSet_iff, mem_prodBox_iff]
    simp only [Set.forall_mem_range, eval_inCoord, V, Multiset.mem_toFinset]
    exact forall_congr' fun i ↦ by
      rw [Polynomial.mem_roots (hf0 i).1, Polynomial.IsRoot.def]

/-- Squarefree variant of the equal-cardinality algebraic characterization of product
decomposition ($d \ge 1$). -/
theorem productDecomposition_same_card_iff_squarefree {n d : ℕ} {K : Type*} [Field K]
    [IsAlgClosed K] (hd : 1 ≤ d) (W : Set (Fin n → K)) (g : Fin n → MvPolynomial (Fin n) K)
    (hW : W = zeroSet (Set.range g)) (hdeg : ∀ i, (g i).totalDegree ≤ d) :
    (∃ (lam : Matrix.GeneralLinearGroup (Fin n) K) (V : Fin n → Finset K),
      (∀ i, (V i).card = d) ∧ IsProductDecomposition W lam V) ↔
    (LinearIndependent K g ∧
      Submodule.span K (Set.range g) = vanishingIdealDeg W d ∧
      ∃ (mu : Matrix.GeneralLinearGroup (Fin n) K) (f : Fin n → Polynomial K),
        (∀ i, (f i).natDegree = d ∧ Squarefree (f i)) ∧
        Submodule.span K (Set.range fun i ↦ inCoord i (f i)) =
          Submodule.span K (Set.range fun i ↦ pullbackGL mu (g i))) := by
  rw [productDecomposition_same_card_iff hd W g hW hdeg]
  simp only [squarefree_iff_ne_zero_and_nodup_roots]
  constructor
  · rintro ⟨hli, hspan, mu, f, hf, hspan_f⟩
    exact ⟨hli, hspan, mu, f, fun i ↦
      ⟨(hf i).1, fun h0 ↦ by have h := (hf i).1; rw [h0, Polynomial.natDegree_zero] at h; omega,
        (hf i).2⟩,
      hspan_f⟩
  · rintro ⟨hli, hspan, mu, f, hf, hspan_f⟩
    exact ⟨hli, hspan, mu, f, fun i ↦ ⟨(hf i).1, (hf i).2.2⟩, hspan_f⟩

/-- Explicit `Module.Basis` formulation of the equal-cardinality algebraic characterization of
product decomposition ($d \ge 1$). -/
theorem productDecomposition_same_card_iff_basis {n d : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (hd : 1 ≤ d) (W : Set (Fin n → K)) (g : Fin n → MvPolynomial (Fin n) K)
    (hW : W = zeroSet (Set.range g)) (hdeg : ∀ i, (g i).totalDegree ≤ d) :
    (∃ (lam : Matrix.GeneralLinearGroup (Fin n) K) (V : Fin n → Finset K),
      (∀ i, (V i).card = d) ∧ IsProductDecomposition W lam V) ↔
    ((∃ bG : Module.Basis (Fin n) K (vanishingIdealDeg W d),
        ∀ i, (bG i : MvPolynomial (Fin n) K) = g i) ∧
      ∃ (mu : Matrix.GeneralLinearGroup (Fin n) K) (f : Fin n → Polynomial K),
        (∀ i, (f i).natDegree = d ∧ (f i).roots.Nodup) ∧
        ∃ bF : Module.Basis (Fin n) K (Submodule.span K (Set.range fun i ↦ pullbackGL mu (g i))),
          ∀ i, (bF i : MvPolynomial (Fin n) K) = inCoord i (f i)) := by
  rw [productDecomposition_same_card_iff hd W g hW hdeg]
  constructor
  · rintro ⟨hli, hspan_W, mu, f, hf, hspan_f⟩
    refine ⟨⟨basisOfLinearIndependentSpanEq hli hspan_W,
      coe_basisOfLinearIndependentSpanEq hli hspan_W⟩, mu, f, hf,
      ⟨basisOfLinearIndependentSpanEq (linearIndependent_inCoord_of_natDegree_eq hd
        fun i ↦ (hf i).1) hspan_f,
      coe_basisOfLinearIndependentSpanEq _ hspan_f⟩⟩
  · rintro ⟨⟨bG, hbG⟩, mu, f, hf, ⟨bF, hbF⟩⟩
    have hli : LinearIndependent K g := by
      have hsub := bG.linearIndependent.map' (vanishingIdealDeg W d).subtype
        (Submodule.ker_subtype _)
      have hfun : ((vanishingIdealDeg W d).subtype ∘ bG) = g := funext fun i ↦ hbG i
      rwa [hfun] at hsub
    have hspan_W : Submodule.span K (Set.range g) = vanishingIdealDeg W d := by
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨i, rfl⟩
        rw [← hbG i]; exact (bG i).2
      · intro p hp
        have hrep := congrArg (vanishingIdealDeg W d).subtype (bG.sum_repr ⟨p, hp⟩)
        simp only [Submodule.coe_subtype, map_sum, map_smul, hbG] at hrep
        rw [← hrep]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hspan_f : Submodule.span K (Set.range fun i ↦ inCoord i (f i)) =
        Submodule.span K (Set.range fun i ↦ pullbackGL mu (g i)) := by
      let S := Submodule.span K (Set.range fun i ↦ pullbackGL mu (g i))
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨i, rfl⟩
        dsimp only
        rw [← hbF i]; exact (bF i).2
      · intro p hp
        have hrep := congrArg S.subtype (bF.sum_repr ⟨p, hp⟩)
        simp only [Submodule.coe_subtype, map_sum, map_smul, hbF] at hrep
        rw [← hrep]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨hli, hspan_W, mu, f, hf, hspan_f⟩

private lemma totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree_eq, MvPolynomial.totalDegree_eq]
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)

/-- Specialization of the equal-cardinality algebraic characterization over a base field $k$ to
its algebraic closure `AlgebraicClosure k`, for polynomials $g_0, \ldots, g_{n-1}$ defined over
$k$. -/
theorem productDecomposition_same_card_iff_over_algebraicClosure {n d : ℕ} {k : Type*} [Field k]
    (hd : 1 ≤ d) (g : Fin n → MvPolynomial (Fin n) k) (hdeg : ∀ i, (g i).totalDegree ≤ d) :
    let K := AlgebraicClosure k
    let W : Set (Fin n → K) := zeroSetOver K (Set.range g)
    let gK : Fin n → MvPolynomial (Fin n) K := fun i ↦ MvPolynomial.map (algebraMap k K) (g i)
    (∃ (lam : Matrix.GeneralLinearGroup (Fin n) K) (V : Fin n → Finset K),
      (∀ i, (V i).card = d) ∧ IsProductDecomposition W lam V) ↔
    (LinearIndependent K gK ∧
      Submodule.span K (Set.range gK) = vanishingIdealDeg W d ∧
      ∃ (mu : Matrix.GeneralLinearGroup (Fin n) K) (f : Fin n → Polynomial K),
        (∀ i, (f i).natDegree = d ∧ (f i).roots.Nodup) ∧
        Submodule.span K (Set.range fun i ↦ inCoord i (f i)) =
          Submodule.span K (Set.range fun i ↦ pullbackGL mu (gK i))) := by
  intro K W gK
  have hW : W = zeroSet (Set.range gK) := by
    dsimp only [W, gK]
    rw [zeroSetOver_eq_zeroSet_image_map, ← Set.range_comp]
    rfl
  have hdegK : ∀ i, (gK i).totalDegree ≤ d := fun i ↦
    (totalDegree_map_le _ _).trans (hdeg i)
  exact productDecomposition_same_card_iff hd W gK hW hdegK

/-- **Matrix factorization characterization of product decomposition**: over an algebraically closed
field $K$, for $d \ge 1$ and $W = Z(\{g_0, \ldots, g_{n-1}\})$ with $\deg g_i \le d$, $W$ admits
a product decomposition into component sets of cardinality $d$ if and only if there exist
$\rho, \lambda \in \mathrm{GL}_n(K)$ and univariate polynomials $f_0, \ldots, f_{n-1} \in K[X]$
of degree $d$ without multiple roots such that
$g_i = \sum_{j=0}^{n-1} \rho_{ij} \cdot \lambda^*(f_j(X_j))$ for all $i$. -/
theorem exists_productDecomposition_same_card_iff_matrix_factorization {n d : ℕ} {K : Type*}
    [Field K] [IsAlgClosed K] (hd : 1 ≤ d) (W : Set (Fin n → K))
    (g : Fin n → MvPolynomial (Fin n) K) (hW : W = zeroSet (Set.range g))
    (hdeg : ∀ i, (g i).totalDegree ≤ d) :
    (∃ (lam : Matrix.GeneralLinearGroup (Fin n) K) (V : Fin n → Finset K),
      (∀ i, (V i).card = d) ∧ IsProductDecomposition W lam V) ↔
    ∃ (ρ lam : Matrix.GeneralLinearGroup (Fin n) K) (f : Fin n → Polynomial K),
      (∀ i, (f i).natDegree = d ∧ (f i).roots.Nodup) ∧
      ∀ i : Fin n,
        g i = ∑ j : Fin n, MvPolynomial.C (ρ.1 i j) * pullbackGL lam (inCoord j (f j)) := by
  classical
  constructor
  · intro hdecomp
    obtain ⟨hli_g, _, mu, f, hf, hspan⟩ :=
      (productDecomposition_same_card_iff hd W g hW hdeg).mp hdecomp
    let lam : Matrix.GeneralLinearGroup (Fin n) K := mu⁻¹
    let v : Fin n → MvPolynomial (Fin n) K := fun j ↦ pullbackGL lam (inCoord j (f j))
    have hli_f : LinearIndependent K (fun j ↦ inCoord j (f j)) :=
      linearIndependent_inCoord_of_natDegree_eq hd fun j ↦ (hf j).1
    have hli_v : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.mp hli_f c
      apply (pullbackGL lam).injective
      simpa [v, map_sum, map_smul] using hc
    have hspan_gv : Submodule.span K (Set.range g) = Submodule.span K (Set.range v) := by
      have hmap := congrArg (Submodule.map (pullbackGL lam).toLinearMap) hspan
      have h1 : (Submodule.span K (Set.range fun j ↦ inCoord j (f j))).map
          (pullbackGL lam).toLinearMap = Submodule.span K (Set.range v) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      have h2 : (Submodule.span K (Set.range fun i ↦ pullbackGL mu (g i))).map
          (pullbackGL lam).toLinearMap = Submodule.span K (Set.range g) := by
        rw [Submodule.map_span, ← Set.range_comp]
        congr 1; ext p; simp [lam]
      rw [h1, h2] at hmap
      exact hmap.symm
    obtain ⟨ρ, hρ⟩ := exists_gl_eq_sum_of_span_eq hli_g hli_v hspan_gv
    refine ⟨ρ, lam, f, hf, fun i ↦ ?_⟩
    simpa [v, MvPolynomial.smul_eq_C_mul] using hρ i
  · rintro ⟨ρ, lam, f, hf, hfactor⟩
    let V : Fin n → Finset K := fun j ↦ (f j).roots.toFinset
    have hf0 : ∀ j, f j ≠ 0 ∧ (V j).card = d := fun j ↦
      card_roots_toFinset_of_natDegree_nodup hd (hf j).1 (hf j).2
    refine ⟨lam, V, fun j ↦ (hf0 j).2, ?_⟩
    rw [isProductDecomposition_iff_forall_mem]
    intro x
    have heval_vec : (fun i ↦ MvPolynomial.eval x (g i)) =
        ρ.1 *ᵥ (fun j ↦ (f j).eval ((lam.1 *ᵥ x) j)) := by
      ext i
      rw [hfactor i, map_sum, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, MvPolynomial.eval_C, eval_pullbackGL, eval_inCoord]
    have hzero_iff : (∀ i, MvPolynomial.eval x (g i) = 0) ↔
        ∀ j, (f j).eval ((lam.1 *ᵥ x) j) = 0 := by
      have hfun : (∀ i, MvPolynomial.eval x (g i) = 0) ↔
          ρ.1 *ᵥ (fun j ↦ (f j).eval ((lam.1 *ᵥ x) j)) = 0 := by
        rw [← heval_vec, funext_iff]; rfl
      rw [hfun]
      constructor
      · intro hρ0
        have hvec0 : (fun j ↦ (f j).eval ((lam.1 *ᵥ x) j)) = 0 :=
          (applyGL_injective ρ) (by rw [applyGL_def, applyGL_def, hρ0, Matrix.mulVec_zero])
        exact fun j ↦ congrFun hvec0 j
      · intro hf0_eval
        have hvec0 : (fun j ↦ (f j).eval ((lam.1 *ᵥ x) j)) = 0 := funext hf0_eval
        rw [hvec0, Matrix.mulVec_zero]
    rw [hW, mem_zeroSet_iff, Set.forall_mem_range, hzero_iff, mem_prodBox_iff]
    exact forall_congr' fun j ↦ by
      simp only [V, Multiset.mem_toFinset, Polynomial.mem_roots (hf0 j).1, Polynomial.IsRoot.def]

/-- Squarefree variant of the matrix factorization characterization of product decomposition
($d \ge 1$). -/
theorem exists_productDecomposition_same_card_iff_matrix_factorization_squarefree {n d : ℕ}
    {K : Type*} [Field K] [IsAlgClosed K] (hd : 1 ≤ d) (W : Set (Fin n → K))
    (g : Fin n → MvPolynomial (Fin n) K) (hW : W = zeroSet (Set.range g))
    (hdeg : ∀ i, (g i).totalDegree ≤ d) :
    (∃ (lam : Matrix.GeneralLinearGroup (Fin n) K) (V : Fin n → Finset K),
      (∀ i, (V i).card = d) ∧ IsProductDecomposition W lam V) ↔
    ∃ (ρ lam : Matrix.GeneralLinearGroup (Fin n) K) (f : Fin n → Polynomial K),
      (∀ i, (f i).natDegree = d ∧ Squarefree (f i)) ∧
      ∀ i : Fin n,
        g i = ∑ j : Fin n, MvPolynomial.C (ρ.1 i j) * pullbackGL lam (inCoord j (f j)) := by
  rw [exists_productDecomposition_same_card_iff_matrix_factorization hd W g hW hdeg]
  simp only [squarefree_iff_ne_zero_and_nodup_roots]
  constructor
  · rintro ⟨ρ, lam, f, hf, hfac⟩
    exact ⟨ρ, lam, f, fun i ↦
      ⟨(hf i).1, fun h0 ↦ by have h := (hf i).1; rw [h0, Polynomial.natDegree_zero] at h; omega,
        (hf i).2⟩,
      hfac⟩
  · rintro ⟨ρ, lam, f, hf, hfac⟩
    exact ⟨ρ, lam, f, fun i ↦ ⟨(hf i).1, (hf i).2.2⟩, hfac⟩

/-- **Unconditional-in-$d$ matrix factorization characterization**: over an algebraically closed
field $K$, for every degree $d \ge 0$ (including $d = 0$) and $W = Z(\{g_0, \ldots, g_{n-1}\})$
with $\deg g_i \le d$, $W$ admits a product decomposition into component sets of cardinality $d$
if and only if there exist $\rho, \lambda \in \mathrm{GL}_n(K)$ and squarefree univariate
polynomials $f_0, \ldots, f_{n-1} \in K[X]$ of degree $d$ such that
$g_i = \sum_{j=0}^{n-1} \rho_{ij} \cdot \lambda^*(f_j(X_j))$ for all $i$. -/
theorem exists_productDecomposition_same_card_iff_matrix_factorization_all_deg {n d : ℕ}
    {K : Type*} [Field K] [IsAlgClosed K] (W : Set (Fin n → K))
    (g : Fin n → MvPolynomial (Fin n) K) (hW : W = zeroSet (Set.range g))
    (hdeg : ∀ i, (g i).totalDegree ≤ d) :
    (∃ (lam : Matrix.GeneralLinearGroup (Fin n) K) (V : Fin n → Finset K),
      (∀ i, (V i).card = d) ∧ IsProductDecomposition W lam V) ↔
    ∃ (ρ lam : Matrix.GeneralLinearGroup (Fin n) K) (f : Fin n → Polynomial K),
      (∀ i, (f i).natDegree = d ∧ Squarefree (f i)) ∧
      ∀ i : Fin n,
        g i = ∑ j : Fin n, MvPolynomial.C (ρ.1 i j) * pullbackGL lam (inCoord j (f j)) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨fun _ ↦ ⟨1, 1, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩,
        fun _ ↦ ⟨1, Fin.elim0, fun i ↦ i.elim0, ?_⟩⟩
      rw [isProductDecomposition_iff_forall_mem]
      intro x
      have hx_eq : x = Fin.elim0 := funext fun i ↦ i.elim0
      subst hx_eq
      simp [hW, mem_zeroSet_iff, mem_prodBox_iff]
    · have hc_eq : ∀ i, g i = MvPolynomial.C (MvPolynomial.constantCoeff (g i)) := fun i ↦
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp (hdeg i))
      let c : Fin n → K := fun i ↦ MvPolynomial.constantCoeff (g i)
      constructor
      · rintro ⟨lam, V, hV, hlam⟩
        have hW_emp : W = ∅ := by
          rw [isProductDecomposition_iff_eq_inv_image] at hlam
          have hp_emp : prodBox V = ∅ := by
            ext y; simp only [mem_prodBox_iff, Set.mem_empty_iff_false, iff_false]
            intro hy; exact Finset.notMem_empty _ (Finset.card_eq_zero.mp (hV ⟨0, hn⟩) ▸ hy ⟨0, hn⟩)
          simp [hlam, hp_emp]
        have hc_ne : c ≠ 0 := fun hc0 ↦ by
          have h0W : (0 : Fin n → K) ∈ W := by
            rw [hW, mem_zeroSet_iff, Set.forall_mem_range]
            intro i; rw [hc_eq i, show MvPolynomial.constantCoeff (g i) = 0 from congrFun hc0 i]
            simp
          rw [hW_emp] at h0W; exact h0W
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, c i₀ ≠ 0 := Function.ne_iff.mp hc_ne
        let dcol : Fin n → K := fun i ↦ if i = i₀ then c i₀ else c i - 1
        let A : Matrix (Fin n) (Fin n) K :=
          fun i j ↦ if j = i₀ then dcol i else if i = j then 1 else 0
        let B : Matrix (Fin n) (Fin n) K :=
          fun i j ↦ if j = i₀ then (if i = i₀ then (c i₀)⁻¹ else -(c i - 1) * (c i₀)⁻¹)
            else if i = j then 1 else 0
        have hAB : A * B = 1 := by
          ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
          by_cases hk : k = i₀
          · subst hk
            by_cases hi : i = k
            · subst hi
              rw [Finset.sum_eq_single i]
              · simp [A, B, dcol, mul_inv_cancel₀ hi₀]
              · intro j _ hji; simp [A, B, hji, hji.symm]
              · simp
            · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩),
                Finset.sum_eq_zero fun j hj ↦ by
                  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
                  have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                  simp [A, hjk, hji.symm]]
              simp [A, B, dcol, hi]; field_simp [hi₀]; ring
          · rw [Finset.sum_eq_single k]
            · simp [A, B, hk]
            · intro j _ hjk; simp [B, hk, hjk]
            · simp
        have hBA : B * A = 1 := (Matrix.mul_eq_one_comm_of_card_eq (Fin n) (Fin n) K rfl).mp hAB
        refine ⟨⟨A, B, hAB, hBA⟩, 1, fun _ ↦ 1,
          fun _ ↦ ⟨Polynomial.natDegree_one, squarefree_one⟩, fun i ↦ ?_⟩
        simp only [pullbackGL_one, map_one, mul_one, ← map_sum]
        rw [hc_eq i]; congr 1
        by_cases hi : i = i₀
        · subst hi; rw [Finset.sum_eq_single i]
          · simp [A, dcol, c]
          · intro j _ hji; simp [A, hji, hji.symm]
          · simp
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩),
            Finset.sum_eq_zero fun j hj ↦ by
              have hji : j ≠ i := (Finset.mem_erase.mp hj).1
              have hji₀ : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              simp [A, hji₀, hji.symm]]
          simp [A, dcol, hi, c]
      · rintro ⟨ρ, lam, f, hf, hfactor⟩
        refine ⟨lam, fun _ ↦ ∅, fun _ ↦ rfl, ?_⟩
        rw [isProductDecomposition_iff_forall_mem]
        intro x; simp only [mem_prodBox_iff, Finset.notMem_empty]
        refine ⟨fun hx i ↦ False.elim ?_, fun hx ↦ False.elim (hx ⟨0, hn⟩)⟩
        have hfne : (f ⟨0, hn⟩) ≠ 0 := (hf ⟨0, hn⟩).2.ne_zero
        have hfC := Polynomial.eq_C_of_natDegree_eq_zero (hf ⟨0, hn⟩).1
        have hfc0 : (f ⟨0, hn⟩).coeff 0 ≠ 0 := fun h0 ↦ hfne (by rw [hfC, h0, map_zero])
        have heval_vec : (fun j ↦ MvPolynomial.eval x (g j)) =
            ρ.1 *ᵥ (fun j ↦ (f j).eval ((lam.1 *ᵥ x) j)) := by
          ext j; rw [hfactor j, map_sum, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, MvPolynomial.eval_C, eval_pullbackGL, eval_inCoord]
        have hx0 : ∀ j, MvPolynomial.eval x (g j) = 0 := by
          rw [hW, mem_zeroSet_iff, Set.forall_mem_range] at hx; exact hx
        have hρ0 : ρ.1 *ᵥ (fun j ↦ (f j).eval ((lam.1 *ᵥ x) j)) = 0 := by
          rw [← heval_vec]; exact funext hx0
        have hvec0 : (fun j ↦ (f j).eval ((lam.1 *ᵥ x) j)) = 0 :=
          (applyGL_injective ρ) (by rw [applyGL_def, applyGL_def, hρ0, Matrix.mulVec_zero])
        have hval0 := congrFun hvec0 ⟨0, hn⟩
        rw [hfC, Polynomial.eval_C] at hval0; exact hfc0 hval0
  · exact exists_productDecomposition_same_card_iff_matrix_factorization_squarefree hd W g hW hdeg

/-- Counterexample at $d = 0, n = 2$: over any algebraically closed field $K$, two distinct nonzero
constant polynomials $g_0 = 1, g_1 = c$ ($c \notin \{0, 1\}$) have degree $0 \le 0$ and zero locus
$W = \emptyset$ admitting a product decomposition with $|V_i| = 0$, yet $g_0, g_1$ are linearly
dependent and cannot span the $1$-dimensional space $I(\emptyset)_0$. -/
theorem theorem_main_counterexample_deg_zero {K : Type*} [Field K] [IsAlgClosed K] :
    ∃ (W : Set (Fin 2 → K)) (g : Fin 2 → MvPolynomial (Fin 2) K),
      Function.Injective g ∧ (∀ i, g i ≠ 0) ∧
      W = zeroSet (Set.range g) ∧ (∀ i, (g i).totalDegree ≤ 0) ∧
      (∃ (lam : Matrix.GeneralLinearGroup (Fin 2) K) (V : Fin 2 → Finset K),
        (∀ i, (V i).card = 0) ∧ IsProductDecomposition W lam V) ∧
      ¬ LinearIndependent K g := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  let g : Fin 2 → MvPolynomial (Fin 2) K := fun i ↦ if i = 0 then 1 else MvPolynomial.C c
  let W : Set (Fin 2 → K) := zeroSet (Set.range g)
  have hinj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h1c : (1 : K) = c := by
        simpa [g] using congrArg MvPolynomial.constantCoeff hij
      exact hc.2 h1c.symm
    · exfalso
      have hc1 : c = 1 := by
        simpa [g] using congrArg MvPolynomial.constantCoeff hij
      exact hc.2 hc1
    · rfl
  have hne0 : ∀ i, g i ≠ 0 := fun i ↦ by
    fin_cases i
    · simp [g]
    · simp [g, hc.1]
  refine ⟨W, g, hinj, hne0, rfl, fun i ↦ by fin_cases i <;> simp [g], ?_, fun hli ↦ ?_⟩
  · refine ⟨1, fun _ ↦ ∅, fun _ ↦ rfl, ?_⟩
    rw [isProductDecomposition_iff_forall_mem]
    intro x
    simp only [W, mem_zeroSet_iff, Set.forall_mem_range, mem_prodBox_iff, Finset.notMem_empty]
    refine ⟨fun hx _ ↦ ?_, fun hx ↦ False.elim (hx 0)⟩
    have h0 := hx 0
    simp [g] at h0
  · have hdep : c • g 0 + (-1 : K) • g 1 = 0 := by
      simp [g, MvPolynomial.smul_eq_C_mul]
    have hlin := (Fintype.linearIndependent_iff.mp hli) ![c, -1]
      (by simpa [Fin.sum_univ_two] using hdep) 1
    simp at hlin

end MainCharacterization

/-! ### Uniqueness of equal-cardinality product decompositions up to monomial matrices -/

section MainUniqueness

private lemma injective_row_support_of_gl {n : ℕ} {K : Type*} [Field K]
    (ρ : Matrix.GeneralLinearGroup (Fin n) K) (s : Fin n → Fin n)
    (hs : ∀ i j : Fin n, j ≠ s i → ρ.1 i j = 0) :
    (∀ i : Fin n, ρ.1 i (s i) ≠ 0) ∧ Function.Bijective s := by
  have hrow_ne : ∀ i : Fin n, ρ.1 i (s i) ≠ 0 := fun i h0 ↦ by
    have hmul : (ρ.1 *ᵥ (ρ⁻¹.1 *ᵥ Pi.single i (1 : K))) i = 1 := by
      rw [mulVec_mulVec_inv]; simp
    rw [Matrix.mulVec, dotProduct] at hmul
    have hsum0 : ∑ j : Fin n, ρ.1 i j * (ρ⁻¹.1 *ᵥ Pi.single i (1 : K)) j = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases eq_or_ne j (s i) with rfl | hj
      · rw [h0, zero_mul]
      · rw [hs i j hj, zero_mul]
    rw [hsum0] at hmul
    exact zero_ne_one hmul
  have hsurj : Function.Surjective s := fun k ↦ by
    by_contra hk
    have hne_s : ∀ i : Fin n, k ≠ s i := fun i hik ↦ hk ⟨i, hik.symm⟩
    have hcol0 : ρ.1 *ᵥ Pi.single k (1 : K) = 0 := by
      ext i
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases eq_or_ne j k with rfl | hjk
      · rw [hs i j (hne_s i), zero_mul]
      · simp [hjk]
    have hpk0 : (Pi.single k (1 : K) : Fin n → K) = 0 :=
      (applyGL_injective ρ) (by rw [applyGL_def, applyGL_def, hcol0, Matrix.mulVec_zero])
    have h1 : (1 : K) = 0 := by simpa using congrFun hpk0 k
    exact one_ne_zero h1
  exact ⟨hrow_ne, Finite.surjective_iff_bijective.mp hsurj⟩

/-- **Uniqueness of equal-cardinality product decomposition**: over any field $K$, if $d \ge 2$
and $\mathrm{char}(K) \nmid d$, and $W \subseteq K^n$ admits two equal-cardinality product
decompositions $W \xrightarrow{\lambda} \prod_{i=0}^{n-1} V_i$ and
$W \xrightarrow{\lambda'} \prod_{i=0}^{n-1} V'_i$ with $|V_i| = |V'_i| = d$, then there exists
$\rho \in \mathrm{GL}_n(K)$ whose induced linear equivalence lies in `TauCeti.monomialGroup`
such that $\lambda' = \rho \lambda$. -/
theorem productDecomposition_unique_up_to_monomial {n d : ℕ} {K : Type*} [Field K]
    (hd : 2 ≤ d) (hchar : ¬ ringChar K ∣ d) {W : Set (Fin n → K)}
    {lam lam' : Matrix.GeneralLinearGroup (Fin n) K} {V V' : Fin n → Finset K}
    (hV : ∀ i, (V i).card = d) (hV' : ∀ i, (V' i).card = d)
    (hlam : IsProductDecomposition W lam V) (hlam' : IsProductDecomposition W lam' V') :
    ∃ ρ : Matrix.GeneralLinearGroup (Fin n) K,
      lam' = ρ * lam ∧
      (Matrix.GeneralLinearGroup.toLin ρ).toLinearEquiv ∈ TauCeti.monomialGroup K (Fin n) := by
  let ρ : Matrix.GeneralLinearGroup (Fin n) K := lam' * lam⁻¹
  have hlam'_eq : lam' = ρ * lam := by simp [ρ, mul_assoc]
  refine ⟨ρ, hlam'_eq, ?_⟩
  rw [TauCeti.mem_monomialGroup]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Fin.elim0, Equiv.refl (Fin 0), LinearEquiv.ext fun _ ↦ funext fun i ↦ i.elim0⟩
  · have hd1 : 1 ≤ d := by omega
    have hVV' : prodBox V' = (fun y ↦ ρ.1 *ᵥ y) '' prodBox V := by
      have hW_inv : W = (fun y ↦ lam⁻¹.1 *ᵥ y) '' prodBox V :=
        (isProductDecomposition_iff_eq_inv_image W lam V).mp hlam
      calc
        prodBox V' = (fun x ↦ lam'.1 *ᵥ x) '' W :=
          ((isProductDecomposition_def W lam' V').mp hlam').symm
        _ = (fun x ↦ lam'.1 *ᵥ x) '' ((fun y ↦ lam⁻¹.1 *ᵥ y) '' prodBox V) := by rw [hW_inv]
        _ = (fun y ↦ ρ.1 *ᵥ y) '' prodBox V := by
          ext z
          simp only [Set.mem_image, exists_exists_and_eq_and]
          refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
          rw [Matrix.mulVec_mulVec, ← Units.val_mul]
    let bV := basisVanishingIdealDegProdBox hd1 hV
    have hrow : ∀ i : Fin n, ∃ s : Fin n, ∀ j : Fin n, j ≠ s → ρ.1 i j = 0 := fun i ↦ by
      let gᵢ : Polynomial K := Lagrange.nodal (V' i) id
      have hgᵢ_mem : inCoord i gᵢ ∈ vanishingIdealDeg (prodBox V') d := by
        rw [mem_vanishingIdealDeg_iff]
        refine ⟨fun z hz ↦ ?_, ?_⟩
        · rw [eval_inCoord, eval_nodal_id_eq_zero_iff]; exact mem_prodBox_iff.mp hz i
        · rw [totalDegree_inCoord, Lagrange.natDegree_nodal, hV' i]
      have hpull_mem : pullbackGL ρ (inCoord i gᵢ) ∈ vanishingIdealDeg (prodBox V) d := by
        rw [← map_pullbackGL_vanishingIdealDeg ρ hVV' d]
        exact Submodule.mem_map_of_mem hgᵢ_mem
      have hrep := congrArg (vanishingIdealDeg (prodBox V) d).subtype
        (bV.sum_repr ⟨pullbackGL ρ (inCoord i gᵢ), hpull_mem⟩)
      simp only [Submodule.coe_subtype, map_sum, map_smul,
        coe_basisVanishingIdealDegProdBox, bV] at hrep
      have haeval_eq :
          Polynomial.aeval (∑ j : Fin n, MvPolynomial.C (ρ.1 i j) * MvPolynomial.X j) gᵢ =
            ∑ j : Fin n, MvPolynomial.C (bV.repr ⟨pullbackGL ρ (inCoord i gᵢ), hpull_mem⟩ j) *
              inCoord j (Lagrange.nodal (V j) id) := by
        conv_lhs => rw [← pullbackGL_inCoord ρ i gᵢ, ← hrep]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [MvPolynomial.smul_eq_C_mul]
      obtain ⟨s, hs, _⟩ := eq_term_of_aeval_linear_eq_sum_inCoord hn hd hchar
        (Lagrange.nodal_monic (v := id)) ((Lagrange.natDegree_nodal).trans (hV' i))
        (fun j ↦ ρ.1 i j) (bV.repr ⟨pullbackGL ρ (inCoord i gᵢ), hpull_mem⟩)
        (fun j ↦ Lagrange.nodal (V j) id) haeval_eq
      exact ⟨s, hs⟩
    choose s hs using hrow
    obtain ⟨hs_ne, hs_bij⟩ := injective_row_support_of_gl ρ s hs
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective s hs_bij
    let u : Fin n → Kˣ := fun k ↦ Units.mk0 (ρ.1 (σ.symm k) (s (σ.symm k))) (hs_ne (σ.symm k))
    refine ⟨u, σ.symm, LinearEquiv.ext fun x ↦ funext fun i ↦ ?_⟩
    rw [TauCeti.monomialEquiv_apply, Equiv.symm_symm]
    have hrhs : (Matrix.GeneralLinearGroup.toLin ρ).toLinearEquiv x i = ρ.1 i (s i) * x (s i) := by
      change (ρ.1 *ᵥ x) i = _
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (s i)]
      · intro j _ hj; rw [hs i j hj, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ (s i)) hnot
    rw [hrhs]
    dsimp only [u]
    rw [Units.val_mk0, σ.symm_apply_apply]
    rfl

/-- Explicit coordinate-wise permutation and nonzero-scalar formulation of uniqueness for
equal-cardinality product decompositions ($d \ge 2$, $\mathrm{char}(K) \nmid d$). -/
theorem productDecomposition_unique_up_to_perm_smul {n d : ℕ} {K : Type*} [Field K]
    (hd : 2 ≤ d) (hchar : ¬ ringChar K ∣ d) {W : Set (Fin n → K)}
    {lam lam' : Matrix.GeneralLinearGroup (Fin n) K} {V V' : Fin n → Finset K}
    (hV : ∀ i, (V i).card = d) (hV' : ∀ i, (V' i).card = d)
    (hlam : IsProductDecomposition W lam V) (hlam' : IsProductDecomposition W lam' V') :
    ∃ (ρ : Matrix.GeneralLinearGroup (Fin n) K) (σ : Equiv.Perm (Fin n)) (α : Fin n → K),
      lam' = ρ * lam ∧ (∀ i, α i ≠ 0) ∧
      ∀ x : Fin n → K, lam'.1 *ᵥ x = fun i ↦ α i * (lam.1 *ᵥ x) (σ i) := by
  obtain ⟨ρ, rfl, hmon⟩ :=
    productDecomposition_unique_up_to_monomial hd hchar hV hV' hlam hlam'
  obtain ⟨u, e, he⟩ := TauCeti.mem_monomialGroup.mp hmon
  refine ⟨ρ, e.symm, fun i ↦ (u (e.symm i) : K), rfl, fun i ↦ (u (e.symm i)).ne_zero, fun x ↦ ?_⟩
  ext i
  rw [Units.val_mul, ← Matrix.mulVec_mulVec]
  have h1 : (ρ.1 *ᵥ (lam.1 *ᵥ x)) i =
      (Matrix.GeneralLinearGroup.toLin ρ).toLinearEquiv (lam.1 *ᵥ x) i := rfl
  rw [h1, ← he, TauCeti.monomialEquiv_apply]

/-- Base-field characteristic form of uniqueness: over any field extension $K / k$ (in particular
$K = \bar{k}$), the hypothesis $\mathrm{char}(k) \nmid d$ implies uniqueness up to monomial
transformations in `TauCeti.monomialGroup` over $K$. -/
theorem productDecomposition_unique_up_to_monomial_over {n d : ℕ} {k K : Type*} [Field k] [Field K]
    [Algebra k K] (hd : 2 ≤ d) (hchar : ¬ ringChar k ∣ d) {W : Set (Fin n → K)}
    {lam lam' : Matrix.GeneralLinearGroup (Fin n) K} {V V' : Fin n → Finset K}
    (hV : ∀ i, (V i).card = d) (hV' : ∀ i, (V' i).card = d)
    (hlam : IsProductDecomposition W lam V) (hlam' : IsProductDecomposition W lam' V') :
    ∃ ρ : Matrix.GeneralLinearGroup (Fin n) K,
      lam' = ρ * lam ∧
      (Matrix.GeneralLinearGroup.toLin ρ).toLinearEquiv ∈ TauCeti.monomialGroup K (Fin n) := by
  have hcharK : ¬ ringChar K ∣ d := by
    rw [← CharP.cast_eq_zero_iff K (ringChar K) d]
    intro hdK
    have hdk : (d : k) = 0 := by
      apply (RingHom.injective (algebraMap k K))
      simpa using hdK
    exact hchar ((CharP.cast_eq_zero_iff k (ringChar k) d).mp hdk)
  exact productDecomposition_unique_up_to_monomial hd hcharK hV hV' hlam hlam'

/-- Specialization of uniqueness to the algebraic closure `AlgebraicClosure k` of a base field $k$
with $\mathrm{char}(k) \nmid d$. -/
theorem productDecomposition_unique_up_to_monomial_algebraicClosure {n d : ℕ} {k : Type*}
    [Field k] (hd : 2 ≤ d) (hchar : ¬ ringChar k ∣ d)
    {W : Set (Fin n → AlgebraicClosure k)}
    {lam lam' : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure k)}
    {V V' : Fin n → Finset (AlgebraicClosure k)}
    (hV : ∀ i, (V i).card = d) (hV' : ∀ i, (V' i).card = d)
    (hlam : IsProductDecomposition W lam V) (hlam' : IsProductDecomposition W lam' V') :
    ∃ ρ : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure k),
      lam' = ρ * lam ∧
      (Matrix.GeneralLinearGroup.toLin ρ).toLinearEquiv ∈
        TauCeti.monomialGroup (AlgebraicClosure k) (Fin n) :=
  productDecomposition_unique_up_to_monomial_over (k := k) (K := AlgebraicClosure k)
    hd hchar hV hV' hlam hlam'

private def shearGL {K : Type*} [CommRing K] (c : K) : Matrix.GeneralLinearGroup (Fin 2) K :=
  ⟨Matrix.of ![![1, c], ![0, 1]], Matrix.of ![![1, -c], ![0, 1]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

private lemma shearGL_mulVec {K : Type*} [CommRing K] (c : K) (x : Fin 2 → K) :
    (shearGL c).1 *ᵥ x = ![x 0 + c * x 1, x 1] := by
  ext i
  fin_cases i <;> simp [shearGL, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma not_mem_monomialGroup_shearGL {K : Type*} [Field K] {c : K} (hc : c ≠ 0) :
    (Matrix.GeneralLinearGroup.toLin (shearGL c)).toLinearEquiv ∉
      TauCeti.monomialGroup K (Fin 2) := by
  rw [TauCeti.mem_monomialGroup]
  rintro ⟨u, e, he⟩
  have heval (x : Fin 2 → K) :
      (u (e.symm 0) : K) * x (e.symm 0) = ((shearGL c).1 *ᵥ x) 0 := by
    have h0 := LinearEquiv.congr_fun he x
    have h0' := congrFun h0 0
    simpa [TauCeti.monomialEquiv_apply] using h0'
  have h10 := heval ![1, 0]
  have h01 := heval ![0, 1]
  rw [shearGL_mulVec] at h10 h01
  have hj : e.symm 0 = 0 ∨ e.symm 0 = 1 := by
    have := (e.symm 0).isLt
    omega
  rcases hj with hj0 | hj1
  · rw [hj0] at h01
    have h01' : 0 = c := by simpa using h01
    exact hc h01'.symm
  · rw [hj1] at h10
    simp at h10

/-- **Genuine counterexample at $d = 1, n = 2$**: over every field $K$, $\mathrm{char}(K) \nmid 1$
and $W = \{0\} \subseteq K^2$ has $|W| = 1^2$, yet the identity and the non-monomial shear
$\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ both decompose $W$ into $\{0\} \times \{0\}$. -/
theorem theorem_main_unique_counterexample_deg_one {K : Type*} [Field K] :
    ∃ (W : Set (Fin 2 → K)) (lam lam' : Matrix.GeneralLinearGroup (Fin 2) K)
      (V V' : Fin 2 → Finset K),
      ¬ ringChar K ∣ 1 ∧ W.ncard = 1 ^ 2 ∧
      (∀ i, (V i).card = 1) ∧ (∀ i, (V' i).card = 1) ∧
      IsProductDecomposition W lam V ∧ IsProductDecomposition W lam' V' ∧
      ¬ ∃ ρ : Matrix.GeneralLinearGroup (Fin 2) K,
        lam' = ρ * lam ∧
        (Matrix.GeneralLinearGroup.toLin ρ).toLinearEquiv ∈ TauCeti.monomialGroup K (Fin 2) := by
  let W : Set (Fin 2 → K) := {0}
  let V : Fin 2 → Finset K := fun _ ↦ {0}
  refine ⟨W, 1, shearGL 1, V, V, ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · rw [← CharP.cast_eq_zero_iff K (ringChar K) 1]; simp
  · simp [W]
  · rw [isProductDecomposition_iff_forall_mem]
    intro x
    simp only [W, Set.mem_singleton_iff, Units.val_one, Matrix.one_mulVec,
      mem_prodBox_iff, Finset.mem_singleton, V]
    exact ⟨fun hx i ↦ by rw [hx]; rfl, fun hx ↦ funext hx⟩
  · rw [isProductDecomposition_iff_forall_mem]
    intro x
    simp only [W, Set.mem_singleton_iff, mem_prodBox_iff, Finset.mem_singleton, V]
    constructor
    · intro hx i; rw [hx, Matrix.mulVec_zero]; rfl
    · intro hx
      have hx' : (shearGL (1 : K)).1 *ᵥ x = 0 := funext hx
      exact (applyGL_injective (shearGL (1 : K)))
        (by rw [applyGL_def, applyGL_def, hx', Matrix.mulVec_zero])
  · rintro ⟨ρ, hρ, hmon⟩
    have hEq : ρ = shearGL 1 := by simpa using hρ.symm
    rw [hEq] at hmon
    exact not_mem_monomialGroup_shearGL (one_ne_zero (α := K)) hmon

/-- **Characteristic-divisibility sharpness witness at $d = 2$**: over any field $K$ of
characteristic $2$, $W = \{0, 1\}^2 \subseteq K^2$ has $|W| = 2^2$, and both the identity and the
non-monomial shear $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ map $W$ onto $\{0, 1\}^2$. -/
theorem theorem_main_unique_counterexample_char_dvd {K : Type*} [Field K] [CharP K 2] :
    ∃ (W : Set (Fin 2 → K)) (lam lam' : Matrix.GeneralLinearGroup (Fin 2) K)
      (V V' : Fin 2 → Finset K),
      ringChar K ∣ 2 ∧ W.ncard = 2 ^ 2 ∧
      (∀ i, (V i).card = 2) ∧ (∀ i, (V' i).card = 2) ∧
      IsProductDecomposition W lam V ∧ IsProductDecomposition W lam' V' ∧
      ¬ ∃ ρ : Matrix.GeneralLinearGroup (Fin 2) K,
        lam' = ρ * lam ∧
        (Matrix.GeneralLinearGroup.toLin ρ).toLinearEquiv ∈ TauCeti.monomialGroup K (Fin 2) := by
  classical
  let V : Fin 2 → Finset K := fun _ ↦ {0, 1}
  let W : Set (Fin 2 → K) := prodBox V
  have h01 : (0 : K) ≠ 1 := zero_ne_one
  have hcard : ∀ i : Fin 2, (V i).card = 2 := fun _ ↦ Finset.card_pair h01
  have h11 : (1 : K) + 1 = 0 := by
    have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
    simpa [one_add_one_eq_two] using h2
  refine ⟨W, 1, shearGL 1, V, V, ?_, ?_, hcard, hcard, ?_, ?_, ?_⟩
  · rw [ringChar.eq K 2]
  · simp [W, hcard]
  · rw [isProductDecomposition_iff_forall_mem]
    intro x; simp [W]
  · rw [isProductDecomposition_iff_forall_mem]
    intro x
    simp only [W, mem_prodBox_iff, shearGL_mulVec]
    dsimp only [V]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx i
      have hx0 := hx 0
      have hx1 := hx 1
      fin_cases i
      · rcases hx0 with h0 | h1 <;> rcases hx1 with h0' | h1'
        · simp [h0, h0']
        · simp [h0, h1']
        · simp [h1, h0']
        · simp [h1, h1', h11]
      · simpa using hx1
    · intro hx i
      have hx0 : x 0 + 1 * x 1 = 0 ∨ x 0 + 1 * x 1 = 1 := hx 0
      have hx1 : x 1 = 0 ∨ x 1 = 1 := hx 1
      fin_cases i
      · rcases hx0 with hsum0 | hsum1 <;> rcases hx1 with h10 | h11'
        · left; simpa [h10] using hsum0
        · right
          have : x 0 + 1 = 0 := by simpa [h11'] using hsum0
          calc
            x 0 = x 0 + (1 + 1) := by rw [h11, add_zero]
            _ = (x 0 + 1) + 1 := by ring
            _ = 1 := by rw [this, zero_add]
        · right; simpa [h10] using hsum1
        · left
          have : x 0 + 1 = 1 := by simpa [h11'] using hsum1
          simpa using this
      · exact hx1
  · rintro ⟨ρ, hρ, hmon⟩
    have hEq : ρ = shearGL 1 := by simpa using hρ.symm
    rw [hEq] at hmon
    exact not_mem_monomialGroup_shearGL (one_ne_zero (α := K)) hmon

/-- Algebraically closed witness over $\overline{\mathbb{F}_2}$ (`AlgebraicClosure (ZMod 2)`)
showing sharpness of $\mathrm{char}(K) \nmid d$ at $d = 2$. -/
theorem theorem_main_unique_counterexample_algClosed_char_two :
    ∃ (W : Set (Fin 2 → AlgebraicClosure (ZMod 2)))
      (lam lam' : Matrix.GeneralLinearGroup (Fin 2) (AlgebraicClosure (ZMod 2)))
      (V V' : Fin 2 → Finset (AlgebraicClosure (ZMod 2))),
      ringChar (AlgebraicClosure (ZMod 2)) ∣ 2 ∧ W.ncard = 2 ^ 2 ∧
      (∀ i, (V i).card = 2) ∧ (∀ i, (V' i).card = 2) ∧
      IsProductDecomposition W lam V ∧ IsProductDecomposition W lam' V' ∧
      ¬ ∃ ρ : Matrix.GeneralLinearGroup (Fin 2) (AlgebraicClosure (ZMod 2)),
        lam' = ρ * lam ∧
        (Matrix.GeneralLinearGroup.toLin ρ).toLinearEquiv ∈
          TauCeti.monomialGroup (AlgebraicClosure (ZMod 2)) (Fin 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact theorem_main_unique_counterexample_char_dvd (K := AlgebraicClosure (ZMod 2))

private lemma sq_ne_two_rat (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  have hnum : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
    have hq_eq : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hqrat : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
      rw [hq_eq, div_pow, div_eq_iff (pow_ne_zero 2 hden0)] at hq
      exact hq
    exact_mod_cast hqrat
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * q.den ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs]; exact hnum
    exact_mod_cast this
  have h2_num : 2 ∣ q.num.natAbs ^ 2 := ⟨q.den ^ 2, hnat⟩
  have hdvd_num : 2 ∣ q.num.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_num
  rcases hdvd_num with ⟨m, hm⟩
  have hden2 : q.den ^ 2 = 2 * m ^ 2 := by
    have h4 : 2 * q.den ^ 2 = 2 * (2 * m ^ 2) := by
      calc 2 * q.den ^ 2 = q.num.natAbs ^ 2 := hnat.symm
        _ = (2 * m) ^ 2 := by rw [hm]
        _ = 2 * (2 * m ^ 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) h4
  have hdvd_den : 2 ∣ q.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨m ^ 2, hden2⟩
  have h2_1 : 2 ∣ 1 := by
    have hg := Nat.dvd_gcd ⟨m, hm⟩ hdvd_den
    rwa [q.reduced.gcd_eq_one] at hg
  omega

/-- **Base-field matrix group counterexample for matrix factorization**: even for the quadratic
polynomial system $g_0 = X_0^2 + 2 X_1^2 - 1$, $g_1 = X_0 X_1$ with rational coefficients, the
zero locus $W \subseteq \overline{\mathbb{Q}}^2$ admits a size-$2$ product decomposition over
$\overline{\mathbb{Q}}$ (hence a matrix factorization with $\rho, \lambda \in
\mathrm{GL}_2(\overline{\mathbb{Q}})$), yet admits no matrix factorization with
$\lambda \in \mathrm{GL}_2(\mathbb{Q})$. -/
theorem eq_decompose_counterexample_base_field :
    let K := AlgebraicClosure ℚ
    let gℚ : Fin 2 → MvPolynomial (Fin 2) ℚ :=
      fun i ↦ if i = 0 then MvPolynomial.X 0 ^ 2 + 2 * MvPolynomial.X 1 ^ 2 - 1
        else MvPolynomial.X 0 * MvPolynomial.X 1
    let g : Fin 2 → MvPolynomial (Fin 2) K := fun i ↦ MvPolynomial.map (algebraMap ℚ K) (gℚ i)
    let W : Set (Fin 2 → K) := zeroSet (Set.range g)
    (∃ (lam : Matrix.GeneralLinearGroup (Fin 2) K) (V : Fin 2 → Finset K),
      (∀ i, (V i).card = 2) ∧ IsProductDecomposition W lam V) ∧
    ¬ ∃ (ρ : Matrix.GeneralLinearGroup (Fin 2) K) (lam_q : Matrix.GeneralLinearGroup (Fin 2) ℚ)
        (f : Fin 2 → Polynomial K),
      (∀ i, (f i).natDegree = 2 ∧ (f i).roots.Nodup) ∧
      ∀ i : Fin 2, g i = ∑ j : Fin 2,
        MvPolynomial.C (ρ.1 i j) *
          pullbackGL (Units.map (RingHom.mapMatrix (algebraMap ℚ K)).toMonoidHom lam_q)
            (inCoord j (f j)) := by
  intro K gℚ g W
  classical
  have hr_exists : ∃ r : K, r ^ 2 = 2 := by
    let p : Polynomial K := Polynomial.X ^ 2 - Polynomial.C 2
    have hdeg : p.degree ≠ 0 := by
      have hp : p.natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 2
        · simp
      have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hp; omega
      rw [Polynomial.degree_eq_natDegree hp0]
      simp [hp]
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg
    refine ⟨r, ?_⟩
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hr
    exact hr
  obtain ⟨r, hr⟩ := hr_exists
  have hr_ne0 : r ≠ 0 := fun h0 ↦ by rw [h0] at hr; norm_num at hr
  let lamA : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, r], ![1, -r]]
  let lamB : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of ![![(2 : K)⁻¹, (2 : K)⁻¹], ![(2 * r)⁻¹, -(2 * r)⁻¹]]
  have hAB : lamA * lamB = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp [lamA, lamB, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hr_ne0]; ring
  have hBA : lamB * lamA = 1 := (Matrix.mul_eq_one_comm_of_card_eq (Fin 2) (Fin 2) K rfl).mp hAB
  let lam : Matrix.GeneralLinearGroup (Fin 2) K := ⟨lamA, lamB, hAB, hBA⟩
  let V : Fin 2 → Finset K := fun _ ↦ {-1, 1}
  have hm11 : (-1 : K) ≠ 1 := by norm_num
  have hVcard : ∀ i : Fin 2, (V i).card = 2 := fun _ ↦ Finset.card_pair hm11
  have hdecomp : IsProductDecomposition W lam V := by
    rw [isProductDecomposition_iff_forall_mem]
    intro x
    have hlamx0 : (lam.1 *ᵥ x) 0 = x 0 + r * x 1 := by
      simp [lam, lamA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hlamx1 : (lam.1 *ᵥ x) 1 = x 0 - r * x 1 := by
      simp [lam, lamA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
    have hg0 : MvPolynomial.eval x (g 0) = x 0 ^ 2 + 2 * x 1 ^ 2 - 1 := by
      simp [g, gℚ]
    have hg1 : MvPolynomial.eval x (g 1) = x 0 * x 1 := by
      simp [g, gℚ]
    rw [mem_zeroSet_iff, mem_prodBox_iff]
    constructor
    · intro hx i
      have h0 : x 0 ^ 2 + 2 * x 1 ^ 2 - 1 = 0 := hg0 ▸ hx (g 0) ⟨0, rfl⟩
      have h1 : x 0 * x 1 = 0 := hg1 ▸ hx (g 1) ⟨1, rfl⟩
      have hsq0 : ((lam.1 *ᵥ x) 0) ^ 2 = 1 := by
        rw [hlamx0]; calc
          (x 0 + r * x 1) ^ 2 = x 0 ^ 2 + 2 * r * (x 0 * x 1) + r ^ 2 * x 1 ^ 2 := by ring
          _ = x 0 ^ 2 + 2 * x 1 ^ 2 := by rw [h1, hr]; ring
          _ = 1 := sub_eq_zero.mp h0
      have hsq1 : ((lam.1 *ᵥ x) 1) ^ 2 = 1 := by
        rw [hlamx1]; calc
          (x 0 - r * x 1) ^ 2 = x 0 ^ 2 - 2 * r * (x 0 * x 1) + r ^ 2 * x 1 ^ 2 := by ring
          _ = x 0 ^ 2 + 2 * x 1 ^ 2 := by rw [h1, hr]; ring
          _ = 1 := sub_eq_zero.mp h0
      fin_cases i
      · rcases sq_eq_one_iff.mp hsq0 with ha | ha <;> simp [V, ha]
      · rcases sq_eq_one_iff.mp hsq1 with ha | ha <;> simp [V, ha]
    · rw [Set.forall_mem_range]
      intro hx i
      have hx0 := hx 0
      have hx1 := hx 1
      have hsq0 : ((lam.1 *ᵥ x) 0) ^ 2 = 1 := by
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at hx0
        rcases hx0 with h | h <;> rw [h] <;> norm_num
      have hsq1 : ((lam.1 *ᵥ x) 1) ^ 2 = 1 := by
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with h | h <;> rw [h] <;> norm_num
      rw [hlamx0] at hsq0
      rw [hlamx1] at hsq1
      have hadd := congrArg₂ (· + ·) hsq0 hsq1
      have hsub := congrArg₂ (· - ·) hsq0 hsq1
      fin_cases i
      · rw [show MvPolynomial.eval x (g ⟨0, by decide⟩) = x 0 ^ 2 + 2 * x 1 ^ 2 - 1 from hg0]
        have hsum : 2 * (x 0 ^ 2 + r ^ 2 * x 1 ^ 2) = 2 := by linear_combination hadd
        have hsum' : x 0 ^ 2 + 2 * x 1 ^ 2 = 1 := by
          rw [hr] at hsum
          exact mul_left_cancel₀ (two_ne_zero (α := K)) (by linear_combination hsum)
        exact sub_eq_zero.mpr hsum'
      · rw [show MvPolynomial.eval x (g ⟨1, by decide⟩) = x 0 * x 1 from hg1]
        have hdiff : 4 * r * (x 0 * x 1) = 0 := by linear_combination hsub
        have h4r : (4 : K) * r ≠ 0 := mul_ne_zero (by norm_num) hr_ne0
        exact (mul_eq_zero.mp hdiff).resolve_left h4r
  refine ⟨⟨lam, V, hVcard, hdecomp⟩, ?_⟩
  rintro ⟨ρ, lam_q, f, hf, hfac⟩
  let lam' : Matrix.GeneralLinearGroup (Fin 2) K :=
    Units.map (RingHom.mapMatrix (algebraMap ℚ K)).toMonoidHom lam_q
  let V' : Fin 2 → Finset K := fun i ↦ (f i).roots.toFinset
  have hf0 : ∀ i, f i ≠ 0 ∧ (V' i).card = 2 := fun i ↦
    card_roots_toFinset_of_natDegree_nodup (by omega) (hf i).1 (hf i).2
  have hdecomp' : IsProductDecomposition W lam' V' := by
    rw [isProductDecomposition_iff_forall_mem]
    intro x
    have heval_vec : (fun i ↦ MvPolynomial.eval x (g i)) =
        ρ.1 *ᵥ (fun j ↦ (f j).eval ((lam'.1 *ᵥ x) j)) := by
      ext i
      rw [hfac i, map_sum, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, MvPolynomial.eval_C, eval_pullbackGL, eval_inCoord]
    have hzero_iff : (∀ i, MvPolynomial.eval x (g i) = 0) ↔
        ∀ j, (f j).eval ((lam'.1 *ᵥ x) j) = 0 := by
      have hfun : (∀ i, MvPolynomial.eval x (g i) = 0) ↔
          ρ.1 *ᵥ (fun j ↦ (f j).eval ((lam'.1 *ᵥ x) j)) = 0 := by
        rw [← heval_vec, funext_iff]; rfl
      rw [hfun]
      constructor
      · intro hρ0
        have hinj := applyGL_injective ρ
        have hvec0 : (fun j ↦ (f j).eval ((lam'.1 *ᵥ x) j)) = 0 :=
          hinj (by rw [applyGL_def, applyGL_def, hρ0, Matrix.mulVec_zero])
        exact fun j ↦ congrFun hvec0 j
      · intro hf0_eval
        have hvec0 : (fun j ↦ (f j).eval ((lam'.1 *ᵥ x) j)) = 0 := funext hf0_eval
        rw [hvec0, Matrix.mulVec_zero]
    rw [mem_zeroSet_iff, Set.forall_mem_range, hzero_iff, mem_prodBox_iff]
    exact forall_congr' fun j ↦ by
      simp only [V', Multiset.mem_toFinset, Polynomial.mem_roots (hf0 j).1, Polynomial.IsRoot.def]
  have hcharK : ¬ ringChar K ∣ 2 := by
    rw [ringChar.eq_zero]
    decide
  obtain ⟨rho, σ, α, hlam'_eq, hα0, hmul⟩ :=
    productDecomposition_unique_up_to_perm_smul (by omega) hcharK hVcard
      (fun i ↦ (hf0 i).2) hdecomp hdecomp'
  have hσ_cases : σ 0 = 0 ∨ σ 0 = 1 := by
    have := (σ 0).isLt
    omega
  have hc0 : (lam'.1 *ᵥ ![1, 0]) 0 = α 0 := by
    have h0 := congrFun (hmul ![1, 0]) 0
    have hlam10 : lam.1 *ᵥ ![1, 0] = ![1, 1] := by
      ext i; fin_cases i <;> simp [lam, lamA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hlam10] at h0
    rcases hσ_cases with hσ | hσ <;> simpa [hσ] using h0
  have hc1 : (lam'.1 *ᵥ ![0, 1]) 0 = α 0 * r ∨ (lam'.1 *ᵥ ![0, 1]) 0 = α 0 * (-r) := by
    have h0 := congrFun (hmul ![0, 1]) 0
    have hlam01 : lam.1 *ᵥ ![0, 1] = ![r, -r] := by
      ext i; fin_cases i <;> simp [lam, lamA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hlam01] at h0
    rcases hσ_cases with hσ | hσ
    · exact Or.inl (by simpa [hσ] using h0)
    · exact Or.inr (by simpa [hσ] using h0)
  have hrat0 : (lam'.1 *ᵥ ![1, 0]) 0 = algebraMap ℚ K (lam_q.1 0 0) := by
    simp [lam', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hrat1 : (lam'.1 *ᵥ ![0, 1]) 0 = algebraMap ℚ K (lam_q.1 0 1) := by
    simp [lam', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hq0_ne0 : lam_q.1 0 0 ≠ 0 := fun h0 ↦
    hα0 0 (by rw [← hc0, hrat0, h0, map_zero])
  let q : ℚ := lam_q.1 0 1 / lam_q.1 0 0
  have hq_sq : (algebraMap ℚ K q) ^ 2 = 2 := by
    have hqK : algebraMap ℚ K q =
        algebraMap ℚ K (lam_q.1 0 1) / algebraMap ℚ K (lam_q.1 0 0) := by simp [q]
    have ha0 : algebraMap ℚ K (lam_q.1 0 0) = α 0 := by rw [← hrat0, hc0]
    rcases hc1 with hc1' | hc1'
    · rw [show algebraMap ℚ K q = r by
        rw [hqK, ← hrat1, hc1', ha0, mul_div_cancel_left₀ _ (hα0 0)], hr]
    · rw [show algebraMap ℚ K q = -r by
        rw [hqK, ← hrat1, hc1', ha0, mul_div_cancel_left₀ _ (hα0 0)], neg_sq, hr]
  exact sq_ne_two_rat q (by apply (RingHom.injective (algebraMap ℚ K)); simpa [map_pow] using hq_sq)

end MainUniqueness

/-! ### Intended-domain non-vacuity benchmark -/

section NonVacuityBenchmark

/-- **Joint intended-domain non-vacuity benchmark**: over any algebraically closed field $K$ of
characteristic $0$ (in particular $K = \overline{\mathbb{Q}}$), the non-diagonal mixed quadratic
system $g_0 = (X_0 + X_1)(X_0 + X_1 - 1) + X_1(X_1 - 2)$, $g_1 = X_1(X_1 - 2)$ has zero set
$W = Z(g_0, g_1)$ of cardinality $4$, admits the non-monomial product decomposition
$\lambda = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ onto $\{0, 1\} \times \{0, 2\}$, forms
a $K$-basis of $I(W)_2$, and has $\lambda$ unique up to monomial matrices. -/
theorem intended_domain_productDecomposition_benchmark {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] [DecidableEq K] :
    let g : Fin 2 → MvPolynomial (Fin 2) K := fun i ↦
      if i = 0 then
        (MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) +
          MvPolynomial.X 1 * (MvPolynomial.X 1 - 2)
      else MvPolynomial.X 1 * (MvPolynomial.X 1 - 2)
    let W : Set (Fin 2 → K) := zeroSet (Set.range g)
    let V : Fin 2 → Finset K := fun i ↦ if i = 0 then {0, 1} else {0, 2}
    ∃ lam : Matrix.GeneralLinearGroup (Fin 2) K,
      lam.1 = Matrix.of ![![1, 1], ![0, 1]] ∧
      (∀ i, (g i).totalDegree ≤ 2) ∧
      (Matrix.GeneralLinearGroup.toLin lam).toLinearEquiv ∉ TauCeti.monomialGroup K (Fin 2) ∧
      IsProductDecomposition W lam V ∧
      W.ncard = 4 ∧
      LinearIndependent K g ∧
      Submodule.span K (Set.range g) = vanishingIdealDeg W 2 ∧
      ∀ (lam' : Matrix.GeneralLinearGroup (Fin 2) K) (V' : Fin 2 → Finset K),
        (∀ i, (V' i).card = 2) → IsProductDecomposition W lam' V' →
          ∃ ρ : Matrix.GeneralLinearGroup (Fin 2) K,
            lam' = ρ * lam ∧
            (Matrix.GeneralLinearGroup.toLin ρ).toLinearEquiv ∈
              TauCeti.monomialGroup K (Fin 2) := by
  intro g W V
  let lam : Matrix.GeneralLinearGroup (Fin 2) K := shearGL 1
  have hlam_eq : lam.1 = Matrix.of ![![1, 1], ![0, 1]] := rfl
  have h01 : (0 : K) ≠ 1 := zero_ne_one
  have h02 : (0 : K) ≠ 2 := by norm_num
  have hVcard : ∀ i : Fin 2, (V i).card = 2 := fun i ↦ by fin_cases i <;> simp [V, h01, h02]
  let f : Fin 2 → Polynomial K := fun i ↦ Lagrange.nodal (V i) id
  have hf0_eq : f 0 = Polynomial.X * (Polynomial.X - 1) := by
    simp [f, V, Lagrange.nodal_eq, Finset.prod_insert (Finset.notMem_singleton.mpr h01)]
  have hf1_eq : f 1 = Polynomial.X * (Polynomial.X - 2) := by
    have h1ne : (1 : Fin 2) ≠ 0 := by decide
    simp [f, V, h1ne, Lagrange.nodal_eq, Finset.prod_insert (Finset.notMem_singleton.mpr h02),
      Polynomial.C_ofNat]
  have hpull0 : pullbackGL lam (inCoord 0 (f 0)) =
      (MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) := by
    rw [hf0_eq, map_mul, map_sub, inCoord_X, map_one, map_mul, map_sub, pullbackGL_X, map_one]
    simp [lam, shearGL, Fin.sum_univ_two]
  have hpull1 : pullbackGL lam (inCoord 1 (f 1)) = MvPolynomial.X 1 * (MvPolynomial.X 1 - 2) := by
    rw [hf1_eq, map_mul, map_sub, inCoord_X, map_ofNat, map_mul, map_sub, pullbackGL_X, map_ofNat]
    simp [lam, shearGL, Fin.sum_univ_two]
  let ρ : Matrix.GeneralLinearGroup (Fin 2) K := shearGL 1
  have hfactor : ∀ i : Fin 2,
      g i = ∑ j : Fin 2, MvPolynomial.C (ρ.1 i j) * pullbackGL lam (inCoord j (f j)) := fun i ↦ by
    fin_cases i
    · dsimp only [g]
      simp [Fin.sum_univ_two, ρ, shearGL, hpull0, hpull1]
    · dsimp only [g]
      simp [Fin.sum_univ_two, ρ, shearGL, hpull1]
  have hdeg : ∀ i : Fin 2, (g i).totalDegree ≤ 2 := fun i ↦ by
    rw [hfactor i]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, totalDegree_pullbackGL, totalDegree_inCoord,
      Lagrange.natDegree_nodal, hVcard j]
  have hdecomp : IsProductDecomposition W lam V := by
    rw [isProductDecomposition_iff_forall_mem]
    intro x
    have h0_eval : MvPolynomial.eval x (g 0) =
        ((x 0 + x 1) * (x 0 + x 1 - 1)) + x 1 * (x 1 - 2) := by
      simp [g]
    have h1_eval : MvPolynomial.eval x (g 1) = x 1 * (x 1 - 2) := by
      simp [g]
    dsimp only [W]
    rw [mem_zeroSet_iff, Set.forall_mem_range, mem_prodBox_iff, shearGL_mulVec]
    constructor
    · intro hx i
      have h1 : x 1 * (x 1 - 2) = 0 := h1_eval ▸ hx 1
      have h0 : (x 0 + x 1) * (x 0 + x 1 - 1) = 0 := by
        have hg0 := h0_eval ▸ hx 0
        rwa [h1, add_zero] at hg0
      fin_cases i
      · rcases mul_eq_zero.mp h0 with ha | ha
        · simp [V, ha]
        · simp [V, sub_eq_zero.mp ha]
      · rcases mul_eq_zero.mp h1 with hb | hb
        · simp [V, hb]
        · simp [V, sub_eq_zero.mp hb]
    · intro hx i
      have hx0 := hx 0
      have hx1 := hx 1
      simp only [V, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
        Matrix.cons_val_zero, one_mul] at hx0
      have h1ne : (1 : Fin 2) ≠ 0 := by decide
      simp only [V, h1ne, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
        Matrix.cons_val_one, Matrix.cons_val_zero] at hx1
      have h0z : (x 0 + x 1) * (x 0 + x 1 - 1) = 0 := by
        rcases hx0 with h | h <;> simp [h]
      have h1z : x 1 * (x 1 - 2) = 0 := by
        rcases hx1 with h | h <;> simp [h]
      fin_cases i
      · simpa [h0z, h1z] using h0_eval
      · simpa [h1z] using h1_eval
  have hmain := (productDecomposition_same_card_iff (by omega) W g rfl hdeg).mp
    ⟨lam, V, hVcard, hdecomp⟩
  have hncard : W.ncard = 4 := by
    simpa using hdecomp.ncard_eq_pow hVcard
  have hchar : ¬ ringChar K ∣ 2 := by
    rw [ringChar.eq_zero]
    decide
  refine ⟨lam, hlam_eq, hdeg, not_mem_monomialGroup_shearGL (one_ne_zero (α := K)), hdecomp,
    hncard, hmain.1, hmain.2.1, fun lam' V' hV' hlam' ↦ ?_⟩
  exact productDecomposition_unique_up_to_monomial (by omega) hchar hVcard hV' hdecomp hlam'

end NonVacuityBenchmark

end Papers.arxiv_2201_00653

end
