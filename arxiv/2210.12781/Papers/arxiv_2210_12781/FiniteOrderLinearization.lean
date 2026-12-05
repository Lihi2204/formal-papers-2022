module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhyt Aitzhanova, Ualbai Umirbaev,
   "Automorphisms of affine Veronese surfaces", arXiv:2210.12781,
   https://arxiv.org/abs/2210.12781. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2210_12781.AmalgamatedPresentation
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneSerreTree
public import PaperLib.GroupTheory.BassSerre.SegmentSplitting

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Linearization of Finite-Order Automorphisms of `V_n` (Section 7, Corollary `c3`)

This module formalizes Corollary `c3` of Section 7 of Bakhyt Aitzhanova and Ualbai Umirbaev,
*Automorphisms of affine Veronese surfaces* (`arXiv:2210.12781`, `main.tex:725–733`):

- **Linear and linearizable automorphisms** (`IsLinearVeroneseAut`,
  `IsLinearizableVeroneseAut`, `main.tex:725`).
- **Torsion-conjugation reduction in `T_n`**
  (`exists_conj_triangular_mem_borel_of_pow_mem_scalarRoots`): over a field `K` of characteristic
  zero, any `n`-graded triangular automorphism `τ ∈ T_n` (`2 ≤ n`) some positive power of which
  lies in `E = nGradedScalarRootsSubgroup n K` is conjugate inside `T_n` to an element of
  `B = nGradedBorelSubgroup n K ≤ \mathrm{GL}_2(K)`.
- **Corollary `c3`** (`isLinearizable_of_isOfFinOrder`, `main.tex:727`): over an algebraically
  closed field `K` of characteristic zero and for `2 ≤ n`, every finite-order automorphism of
  `veroneseSubalgebra n K` is linearizable.
- **Explicit witnesses & quotient-triangular torsion counterexample**:
  - `exists_nontrivial_finOrder_veroneseAut_linearizable`: a non-identity order-`2` automorphism
    of `V_2` over `ℂ` satisfying Corollary `c3`.
  - `counterexample_quotientTriangular_finOrder`: over any characteristic-zero field `K`, the
    automorphism `(X_0, -X_1)` defines an element of exact order `2` in `\overline{T_n} = T_n / E`
    (contradicting the intermediate claim in `main.tex:730–731` that `\overline{T_n}` has no
    elements of finite order, while confirming that every finite-order element of `\overline{T_n}`
    conjugates inside `\overline{T_n}` into `\overline{B} ≤ \overline{\mathrm{GL}_2(K)}`).

## Source correspondence

- Section 7 (`main.tex:725`): `IsLinearVeroneseAut`, `IsLinearizableVeroneseAut`.
- Section 7, Corollary 4 (`main.tex:727`): `isLinearizable_of_isOfFinOrder`
  (proved via `exists_conj_triangular_mem_borel_of_pow_mem_scalarRoots`).

## Formalization notes

- The proof of Corollary 4 in `main.tex:730–731` asserts that `\overline{T_n}` has no elements
  of finite order over a field of characteristic zero, which is disproved by
  `counterexample_quotientTriangular_finOrder` (`(X_0, -X_1)` has order `2` in `\overline{T_n}`).
  The statement of Corollary 4 itself holds and is proved via conjugation of torsion in
  `\overline{T_n}` into `\overline{B}`.
-/

@[expose] public section

namespace Papers.arxiv_2210_12781

open MvPolynomial MvPolynomial.PlaneAutomorphism

/-! ### 1. Linear and linearizable automorphisms of `V_n` -/

section Definitions

/-- An automorphism `α` of `veroneseSubalgebra n K` (`1 ≤ n`) is *linear* (`main.tex:725`) if it
is induced by a linear `n`-graded automorphism `L ∈ nGradedLinearSubgroup n K`. -/
def IsLinearVeroneseAut {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Field K]
    (α : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K) : Prop :=
  ∃ L ∈ nGradedLinearSubgroup n K, veroneseAutHom n hn K L = α

@[simp]
theorem isLinearVeroneseAut_def {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Field K]
    (α : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K) :
    IsLinearVeroneseAut hn α ↔
      ∃ L ∈ nGradedLinearSubgroup n K, veroneseAutHom n hn K L = α :=
  Iff.rfl

/-- An automorphism `α` of `veroneseSubalgebra n K` (`1 ≤ n`) is *linearizable* (`main.tex:725`)
if there exists `φ ∈ \mathrm{Aut}_K(V_n)` such that `φ⁻¹ * α * φ` is linear. -/
def IsLinearizableVeroneseAut {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Field K]
    (α : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K) : Prop :=
  ∃ φ : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K,
    IsLinearVeroneseAut hn (φ⁻¹ * α * φ)

@[simp]
theorem isLinearizableVeroneseAut_def {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Field K]
    (α : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K) :
    IsLinearizableVeroneseAut hn α ↔
      ∃ φ : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K,
        IsLinearVeroneseAut hn (φ⁻¹ * α * φ) :=
  Iff.rfl

/-- Every linear automorphism of `veroneseSubalgebra n K` is linearizable. -/
theorem IsLinearVeroneseAut.isLinearizable {n : ℕ} {hn : 1 ≤ n} {K : Type*} [Field K]
    {α : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K}
    (h : IsLinearVeroneseAut hn α) : IsLinearizableVeroneseAut hn α :=
  ⟨1, by simpa using h⟩

end Definitions

/-! ### 2. Conjugation of triangular torsion into the Borel subgroup -/

section TriangularTorsion

private lemma algEquiv_C_fol {K : Type*} [Field K]
    (σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) (r : K) :
    σ (C r) = C r := by
  rw [← algebraMap_eq, σ.commutes, algebraMap_eq]

private lemma algEquiv_finTwo_ext_fol {K : Type*} [Field K]
    {σ τ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K}
    (h0 : σ (X 0) = τ (X 0)) (h1 : σ (X 1) = τ (X 1)) : σ = τ := by
  apply AlgEquiv.ext
  intro f
  change σ.toAlgHom f = τ.toAlgHom f
  refine AlgHom.congr_fun (algHom_ext fun i ↦ ?_) f
  fin_cases i
  · exact h0
  · exact h1

private lemma scalarRoot_commute {n : ℕ} {K : Type*} [Field K]
    {e : nGradedSubgroup n K} (he : e ∈ nGradedScalarRootsSubgroup n K)
    (η : nGradedSubgroup n K) : η⁻¹ * e * η = e := by
  have hcomm : e * η = η * e := by
    rcases he with ⟨ε, hε, he0, he1⟩
    have happly : ∀ p ∈ nGradedPiece n K 1, e.1 p = C ε * p := by
      intro p hp
      have hsum : p = ∑ d ∈ p.support, C (p.coeff d) * (X 0 ^ d 0 * X 1 ^ d 1) := by
        conv_lhs => rw [p.as_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      rw [hsum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [map_mul, algEquiv_C_fol, map_mul, map_pow, map_pow, he0, he1, mul_pow, mul_pow,
        ← C_pow, ← C_pow]
      have hdeg : (d.degree : ZMod n) = 1 := hp d hd
      have hmod : d.degree ≡ 1 [MOD n] :=
        (ZMod.natCast_eq_natCast_iff d.degree 1 n).mp (by simpa using hdeg)
      have heps : ε ^ d 0 * ε ^ d 1 = ε := by
        rw [← pow_add]
        have hdeg_eq : d 0 + d 1 = d.degree := (finTwo_finsupp_degree d).symm
        rw [hdeg_eq, ← Nat.div_add_mod d.degree n, pow_add, pow_mul, hε, one_pow, one_mul, hmod]
        conv_rhs => rw [← pow_one ε, ← Nat.div_add_mod 1 n, pow_add, pow_mul, hε, one_pow, one_mul]
      have hre : (C (ε ^ d 0) * X (0 : Fin 2) ^ d 0) * (C (ε ^ d 1) * X 1 ^ d 1) =
          C (ε ^ d 0 * ε ^ d 1) * (X 0 ^ d 0 * X 1 ^ d 1) := by
        rw [C_mul]; ring
      rw [hre, heps]
      ring
    refine Subtype.ext (algEquiv_finTwo_ext_fol ?_ ?_)
    · simp only [Subgroup.coe_mul, AlgEquiv.mul_apply]
      rw [happly _ η.2.1, he0, map_mul, algEquiv_C_fol]
    · simp only [Subgroup.coe_mul, AlgEquiv.mul_apply]
      rw [happly _ η.2.2, he1, map_mul, algEquiv_C_fol]
  rw [mul_assoc, hcomm, inv_mul_cancel_left]

private lemma coeff_comp_C_mul_X {K : Type*} [Field K] (g : Polynomial K) (b : K) (m : ℕ) :
    (g.comp (Polynomial.C b * Polynomial.X)).coeff m = g.coeff m * b ^ m := by
  conv_lhs => rw [g.as_sum_range]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (g.natDegree + 1),
      ((Polynomial.monomial i (g.coeff i)).comp (Polynomial.C b * Polynomial.X)).coeff m =
        if m = i then g.coeff i * b ^ i else 0 := by
    intro i _
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m ∈ Finset.range (g.natDegree + 1)
  · rw [Finset.sum_eq_single m (fun i _ him ↦ ite_eq_right (Ne.symm him))
        (fun hnot ↦ absurd hm hnot), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero (fun i hi ↦ ite_eq_right (fun (hmi : m = i) ↦ hm (hmi ▸ hi))),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [Finset.mem_range] at hm; omega),
      zero_mul]

private lemma triangular_pow_apply {n : ℕ} {K : Type*} [Field K]
    {τ : nGradedSubgroup n K} {a b : K} {f : Polynomial K}
    (h0 : τ.1 (X 0) = C a * X 0 + Polynomial.aeval (X 1) f)
    (h1 : τ.1 (X 1) = C b * X 1) (j : ℕ) :
    ∃ g : Polynomial K,
      (τ ^ j).1 (X 0) = C (a ^ j) * X 0 + Polynomial.aeval (X 1) g ∧
      (τ ^ j).1 (X 1) = C (b ^ j) * X 1 ∧
      ∀ m : ℕ, a = b ^ m → g.coeff m = (j : K) * a ^ (j - 1) * f.coeff m := by
  induction j with
  | zero =>
    refine ⟨0, by simp, by simp, fun _ _ ↦ by simp⟩
  | succ j ih =>
    rcases ih with ⟨g, hg0, hg1, hgm⟩
    let g' : Polynomial K := Polynomial.C (a ^ j) * f + g.comp (Polynomial.C b * Polynomial.X)
    refine ⟨g', ?_, ?_, ?_⟩
    · rw [pow_succ']
      change τ.1 ((τ ^ j).1 (X 0)) = _
      have haev : τ.1 (Polynomial.aeval (X 1) g) = Polynomial.aeval (C b * X 1) g := by
        calc τ.1 (Polynomial.aeval (X 1) g)
            = (τ.1 : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K)
                (Polynomial.aeval (X 1) g) := rfl
          _ = Polynomial.aeval (τ.1 (X 1)) g :=
                (Polynomial.aeval_algHom_apply _ _ _).symm
          _ = Polynomial.aeval (C b * X 1) g := by rw [h1]
      rw [hg0, map_add, map_mul, algEquiv_C_fol, h0, haev]
      simp only [g', map_add, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
        Polynomial.aeval_comp, Polynomial.aeval_X, pow_succ]
      rw [mul_add, ← mul_assoc, ← C_mul]
      ring
    · rw [pow_succ']
      change τ.1 ((τ ^ j).1 (X 1)) = _
      rw [hg1, map_mul, algEquiv_C_fol, h1, pow_succ, C_mul]
      ring
    · intro m hamb
      simp only [g', Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_comp_C_mul_X, hgm m hamb]
      cases j with
      | zero => simp
      | succ j₀ =>
        simp only [Nat.add_sub_cancel]
        rw [← hamb]
        push_cast
        rw [pow_succ]
        ring

private lemma mem_nGradedPiece_one_coeff_ZMod {n : ℕ} {K : Type*} [Field K]
    {f : Polynomial K}
    (hf : Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) f ∈ nGradedPiece n K 1)
    {m : ℕ} (hm : f.coeff m ≠ 0) : (m : ZMod n) = 1 := by
  have hcoeff : (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) f).coeff
      (Finsupp.single 1 m) ≠ 0 := by
    rw [coeff_aeval_X_one]
    simpa using hm
  have hdeg := hf (Finsupp.single 1 m) (mem_support_iff.mpr hcoeff)
  simpa [finTwo_finsupp_degree] using hdeg

private lemma pow_mem_scalarRoots_linear_coeff_eq {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K]
    {τ : nGradedSubgroup n K} {a b : K} {f : Polynomial K}
    (ha : a ≠ 0)
    (hf : Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) f ∈ nGradedPiece n K 1)
    (h0 : τ.1 (X 0) = C a * X 0 + Polynomial.aeval (X 1) f)
    (h1 : τ.1 (X 1) = C b * X 1)
    {k : ℕ} (hk : 0 < k) (hpow : τ ^ k ∈ nGradedScalarRootsSubgroup n K)
    {m : ℕ} (hm : f.coeff m ≠ 0) : a ≠ b ^ m := by
  intro hamb
  have hm_mod : (m : ZMod n) = 1 := mem_nGradedPiece_one_coeff_ZMod hf hm
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq0 : m = 0 := by omega
    subst hm_eq0
    simp only [Nat.cast_zero] at hm_mod
    have : Fact (1 < n) := ⟨by omega⟩
    exact zero_ne_one hm_mod
  obtain ⟨g, hg0, _, hgm⟩ := triangular_pow_apply h0 h1 k
  rcases hpow with ⟨ε, _, he0, _⟩
  have hcoeff_eq : ((τ ^ k).1 (X 0)).coeff (Finsupp.single 1 m) =
      (C ε * X (0 : Fin 2)).coeff (Finsupp.single 1 m) :=
    congr_arg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (Finsupp.single 1 m)) he0
  have hne10 : (Finsupp.single (1 : Fin 2) m : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro heq
    have := DFunLike.congr_fun heq 1
    simp at this
    omega
  rw [hg0, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X,
    ite_eq_right hne10.symm, mul_zero, zero_add, coeff_aeval_X_one,
    ite_eq_left (by simp), coeff_C_mul, coeff_X, ite_eq_right hne10.symm,
    mul_zero, Finsupp.single_eq_same] at hcoeff_eq
  rw [hgm m hamb] at hcoeff_eq
  have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero hk_ne (pow_ne_zero (k - 1) ha)) hm hcoeff_eq

/-- Over a field `K` of characteristic zero (`2 ≤ n`), if an `n`-graded triangular automorphism
`τ ∈ T_n` has `τ ^ k ∈ E` for some `k > 0`, then `τ` is conjugate inside `T_n` to an element
of the Borel subgroup `B = \mathrm{GL}_2(K) ⊓ T_n`. -/
theorem exists_conj_triangular_mem_borel_of_pow_mem_scalarRoots {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K]
    {τ : nGradedSubgroup n K} (hτ : τ ∈ nGradedTriangularSubgroup n K)
    {k : ℕ} (hk : 0 < k) (hpow : τ ^ k ∈ nGradedScalarRootsSubgroup n K) :
    ∃ η ∈ nGradedTriangularSubgroup n K, η⁻¹ * τ * η ∈ nGradedBorelSubgroup n K := by
  rcases hτ with ⟨a, b, f, ha, hb, hf, h0, h1⟩
  suffices hall : ∀ (d : ℕ) (τ : nGradedSubgroup n K) (a b : K) (f : Polynomial K),
      a ≠ 0 → b ≠ 0 →
      Polynomial.aeval (X 1) f ∈ nGradedPiece n K 1 →
      τ.1 (X 0) = C a * X 0 + Polynomial.aeval (X 1) f →
      τ.1 (X 1) = C b * X 1 →
      τ ^ k ∈ nGradedScalarRootsSubgroup n K →
      f.natDegree ≤ d →
      ∃ η ∈ nGradedTriangularSubgroup n K, η⁻¹ * τ * η ∈ nGradedBorelSubgroup n K from
    hall f.natDegree τ a b f ha hb hf h0 h1 hpow le_rfl
  intro d
  induction d with
  | zero =>
    intro τ a b f ha hb hf h0 h1 hpow hd
    by_cases hf0 : f = 0
    · refine ⟨1, (nGradedTriangularSubgroup n K).one_mem, ?_⟩
      simp only [inv_one, one_mul, mul_one]
      have h0' : τ.1 (X 0) = C a * X 0 := by simpa [hf0] using h0
      refine ⟨⟨?_, ?_⟩, ⟨a, b, f, ha, hb, hf, h0, h1⟩⟩
      · rw [h0']; simpa using (isHomogeneous_C (Fin 2) a).mul (isHomogeneous_X K (0 : Fin 2))
      · rw [h1]; simpa using (isHomogeneous_C (Fin 2) b).mul (isHomogeneous_X K (1 : Fin 2))
    · exfalso
      have hm_ne : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
      have hm_mod : (f.natDegree : ZMod n) = 1 := mem_nGradedPiece_one_coeff_ZMod hf hm_ne
      have hdeg0 : f.natDegree = 0 := Nat.eq_zero_of_le_zero hd
      rw [hdeg0, Nat.cast_zero] at hm_mod
      have : Fact (1 < n) := ⟨by omega⟩
      exact zero_ne_one hm_mod
  | succ d ih =>
    intro τ a b f ha hb hf h0 h1 hpow hd
    by_cases hf0 : f = 0
    · refine ⟨1, (nGradedTriangularSubgroup n K).one_mem, ?_⟩
      simp only [inv_one, one_mul, mul_one]
      have h0' : τ.1 (X 0) = C a * X 0 := by simpa [hf0] using h0
      refine ⟨⟨?_, ?_⟩, ⟨a, b, f, ha, hb, hf, h0, h1⟩⟩
      · rw [h0']; simpa using (isHomogeneous_C (Fin 2) a).mul (isHomogeneous_X K (0 : Fin 2))
      · rw [h1]; simpa using (isHomogeneous_C (Fin 2) b).mul (isHomogeneous_X K (1 : Fin 2))
    · set m := f.natDegree
      have hm_ne : f.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
      have hamb : a ≠ b ^ m :=
        pow_mem_scalarRoots_linear_coeff_eq hn ha hf h0 h1 hk hpow hm_ne
      set c := f.coeff m * (a - b ^ m)⁻¹
      have hX1m_mem : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ m ∈ nGradedPiece n K 1 := by
        have hm_mod : (m : ZMod n) = 1 := mem_nGradedPiece_one_coeff_ZMod hf hm_ne
        intro e he
        rw [mem_support_iff, coeff_X_pow] at he
        split_ifs at he with he_eq
        · subst he_eq; simpa [finTwo_finsupp_degree] using hm_mod
        · exact absurd rfl he
      have hhm_mem : Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K)
          (Polynomial.C c * Polynomial.X ^ m) ∈ nGradedPiece n K 1 := by
        rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq,
          ← smul_eq_C_mul]
        exact (nGradedPiece n K 1).smul_mem c hX1m_mem
      let η : nGradedSubgroup n K :=
        (nGradedElementary_X_one n K 1 one_ne_zero (Polynomial.C c * Polynomial.X ^ m) hhm_mem).1
      have hη0 : η.1 (X 0) = X 0 + C c * X 1 ^ m := by
        simp [η]
      have hη1 : η.1 (X 1) = X 1 := by
        simp [η]
      have hη_inv0 : η⁻¹.1 (X 0) = X 0 - C c * X 1 ^ m := by
        apply η.1.injective
        change η.1 (η.1.symm (X 0)) = _
        rw [η.1.apply_symm_apply, map_sub, map_mul, map_pow, algEquiv_C_fol, hη0, hη1]
        ring
      have hη_inv1 : η⁻¹.1 (X 1) = X 1 := by
        apply η.1.injective
        change η.1 (η.1.symm (X 1)) = _
        rw [η.1.apply_symm_apply, hη1]
      have hη_mem : η ∈ nGradedTriangularSubgroup n K :=
        ⟨1, 1, Polynomial.C c * Polynomial.X ^ m, one_ne_zero, one_ne_zero, hhm_mem,
          by simpa using hη0, by simpa using hη1⟩
      let f' : Polynomial K := f - Polynomial.C (f.coeff m) * Polynomial.X ^ m
      have hf'_mem : Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) f' ∈ nGradedPiece n K 1 := by
        have heq : Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) f' =
            Polynomial.aeval (X 1) f - (f.coeff m) • (X 1) ^ m := by
          simp [f', smul_eq_C_mul]
        rw [heq]
        exact (nGradedPiece n K 1).sub_mem hf ((nGradedPiece n K 1).smul_mem _ hX1m_mem)
      have hconj0 : (η⁻¹ * τ * η).1 (X 0) = C a * X 0 + Polynomial.aeval (X 1) f' := by
        change η⁻¹.1 (τ.1 (η.1 (X 0))) = _
        rw [hη0, map_add, map_mul, map_pow, algEquiv_C_fol, h0, h1, map_add, map_mul,
          algEquiv_C_fol]
        have haev : η⁻¹.1 (Polynomial.aeval (X 1) f) = Polynomial.aeval (X 1) f := by
          calc η⁻¹.1 (Polynomial.aeval (X 1) f)
              = (η⁻¹.1 : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K)
                  (Polynomial.aeval (X 1) f) := rfl
            _ = Polynomial.aeval (η⁻¹.1 (X 1)) f :=
                  (Polynomial.aeval_algHom_apply _ _ _).symm
            _ = Polynomial.aeval (X 1) f := by rw [hη_inv1]
        have hpow_b : η⁻¹.1 ((C b * X (1 : Fin 2)) ^ m) = C (b ^ m) * X 1 ^ m := by
          rw [map_pow, map_mul, algEquiv_C_fol, hη_inv1, mul_pow, ← C_pow]
        have hlin_x0 : η⁻¹.1 (C a * X (0 : Fin 2) + Polynomial.aeval (X 1) f) =
            C a * (X 0 - C c * X 1 ^ m) + Polynomial.aeval (X 1) f := by
          rw [map_add, map_mul, algEquiv_C_fol, hη_inv0, haev]
        have haev_f' : Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) f' =
            Polynomial.aeval (X 1) f - C (f.coeff m) * X 1 ^ m := by
          simp only [f', map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            MvPolynomial.algebraMap_eq]
        rw [hlin_x0, hpow_b, haev_f']
        have hc_rel : (C c * C (b ^ m) - C a * C c : MvPolynomial (Fin 2) K) =
            -C (f.coeff m) := by
          rw [← C_mul, ← C_mul, ← map_sub, ← map_neg]
          congr 1
          have hne : a - b ^ m ≠ 0 := sub_ne_zero.mpr hamb
          calc c * b ^ m - a * c = -(f.coeff m * ((a - b ^ m) * (a - b ^ m)⁻¹)) := by
                simp only [c]; ring
            _ = -(f.coeff m * 1) := by rw [mul_inv_cancel₀ hne]
            _ = -f.coeff m := by ring
        calc C a * (X (0 : Fin 2) - C c * X 1 ^ m) + Polynomial.aeval (X 1) f +
              C c * (C (b ^ m) * X 1 ^ m)
            = C a * X 0 + Polynomial.aeval (X 1) f +
                (C c * C (b ^ m) - C a * C c) * X 1 ^ m := by ring
          _ = C a * X 0 + Polynomial.aeval (X 1) f + (-C (f.coeff m)) * X 1 ^ m := by
                rw [hc_rel]
          _ = C a * X 0 + (Polynomial.aeval (X 1) f - C (f.coeff m) * X 1 ^ m) := by ring
      have hconj1 : (η⁻¹ * τ * η).1 (X 1) = C b * X 1 := by
        change η⁻¹.1 (τ.1 (η.1 (X 1))) = _
        rw [hη1, h1, map_mul, algEquiv_C_fol, hη_inv1]
      have hconj_pow : (η⁻¹ * τ * η) ^ k ∈ nGradedScalarRootsSubgroup n K := by
        have hc_pow : (η⁻¹ * τ * η) ^ k = η⁻¹ * τ ^ k * η := by
          have := conj_pow (a := η⁻¹) (b := τ) (i := k)
          simpa using this
        rw [hc_pow, scalarRoot_commute hpow η]
        exact hpow
      by_cases hmd : m = d + 1
      · have hf'_deg : f'.natDegree ≤ d := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro N hN
          have hm_le : m ≤ N := by
            have : m = d + 1 := hmd
            omega
          rcases lt_or_eq_of_le hm_le with hNm | rfl
          · have hNeq : m ≠ N := Nat.ne_of_lt hNm
            simp only [f', Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hNm, ite_eq_right hNeq.symm, mul_zero,
              sub_zero]
          · simp [f']
        obtain ⟨η', hη'_mem, hB'⟩ :=
          ih (η⁻¹ * τ * η) a b f' ha hb hf'_mem hconj0 hconj1 hconj_pow hf'_deg
        refine ⟨η * η', (nGradedTriangularSubgroup n K).mul_mem hη_mem hη'_mem, ?_⟩
        have hconj_eq : (η * η')⁻¹ * τ * (η * η') = η'⁻¹ * (η⁻¹ * τ * η) * η' := by group
        rwa [hconj_eq]
      · exact ih τ a b f ha hb hf h0 h1 hpow (by omega)

end TriangularTorsion

/-! ### 3. Corollary `c3`: Every finite-order automorphism of `V_n` is linearizable -/

section Corollary3

private noncomputable abbrev segMaps (n : ℕ) (K : Type*) [Field K] :=
  TauCeti.GraphOfGroups.segmentMaps
    (quotientBorelLeftMap n K) (quotientBorelRightMap n K)
    (quotientBorelLeftMap_injective n K)
    (quotientBorelRightMap_injective n K)

private noncomputable def toSegmentVertexHom (n : ℕ) (K : Type*) [Field K] :
    ∀ b : Bool, quotientVertexGroup n K b →* Monoid.PushoutI (segMaps n K)
  | false => Monoid.PushoutI.of (φ := segMaps n K) (false : TauCeti.SerreGraph.segment.V)
  | true => Monoid.PushoutI.of (φ := segMaps n K) (true : TauCeti.SerreGraph.segment.V)

private lemma toSegmentVertexHom_comp (n : ℕ) (K : Type*) [Field K] (b : Bool) :
    (toSegmentVertexHom n K b).comp (quotientSegmentMaps n K b) =
      Monoid.PushoutI.base (segMaps n K) := by
  let f := quotientBorelLeftMap n K
  let g := quotientBorelRightMap n K
  let hf := quotientBorelLeftMap_injective n K
  let hg := quotientBorelRightMap_injective n K
  let v₀ : TauCeti.SerreGraph.segment.V := false
  let v₁ : TauCeti.SerreGraph.segment.V := true
  cases b
  · refine MonoidHom.ext fun x ↦ ?_
    have h1 : f x = segMaps n K v₀ x :=
      DFunLike.congr_fun (TauCeti.GraphOfGroups.segmentMaps_false f g hf hg).symm x
    exact (congrArg (Monoid.PushoutI.of (φ := segMaps n K) v₀) h1).trans
      (Monoid.PushoutI.of_apply_eq_base (segMaps n K) v₀ x)
  · refine MonoidHom.ext fun x ↦ ?_
    have h1 : g x = segMaps n K v₁ x :=
      DFunLike.congr_fun (TauCeti.GraphOfGroups.segmentMaps_true f g hf hg).symm x
    exact (congrArg (Monoid.PushoutI.of (φ := segMaps n K) v₁) h1).trans
      (Monoid.PushoutI.of_apply_eq_base (segMaps n K) v₁ x)

private noncomputable def toSegmentPushoutIHom (n : ℕ) (K : Type*) [Field K] :
    Monoid.PushoutI (quotientSegmentMaps n K) →* Monoid.PushoutI (segMaps n K) :=
  Monoid.PushoutI.lift
    (toSegmentVertexHom n K)
    (Monoid.PushoutI.base (segMaps n K))
    (toSegmentVertexHom_comp n K)

private lemma toSegmentPushoutIHom_of (n : ℕ) (K : Type*) [Field K]
    (b : Bool) (x : quotientVertexGroup n K b) :
    toSegmentPushoutIHom n K (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) b x) =
      toSegmentVertexHom n K b x :=
  Monoid.PushoutI.lift_of (toSegmentVertexHom n K) (Monoid.PushoutI.base (segMaps n K))
    (toSegmentVertexHom_comp n K) x

private noncomputable def ofSegmentVertexHom (n : ℕ) (K : Type*) [Field K] :
    ∀ b : TauCeti.SerreGraph.segment.V,
      (TauCeti.GraphOfGroups.segment
        (quotientBorelLeftMap n K) (quotientBorelRightMap n K)
        (quotientBorelLeftMap_injective n K)
        (quotientBorelRightMap_injective n K)).vertexGroup b →*
      Monoid.PushoutI (quotientSegmentMaps n K)
  | false => Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false
  | true => Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true

private lemma ofSegmentVertexHom_comp (n : ℕ) (K : Type*) [Field K]
    (b : TauCeti.SerreGraph.segment.V) :
    (ofSegmentVertexHom n K b).comp (segMaps n K b) =
      Monoid.PushoutI.base (quotientSegmentMaps n K) := by
  let f := quotientBorelLeftMap n K
  let g := quotientBorelRightMap n K
  let hf := quotientBorelLeftMap_injective n K
  let hg := quotientBorelRightMap_injective n K
  cases b
  · refine MonoidHom.ext fun x ↦ ?_
    have h1 : segMaps n K false x = quotientSegmentMaps n K false x :=
      DFunLike.congr_fun (TauCeti.GraphOfGroups.segmentMaps_false f g hf hg) x
    exact (congrArg (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false) h1).trans
      (Monoid.PushoutI.of_apply_eq_base (quotientSegmentMaps n K) false x)
  · refine MonoidHom.ext fun x ↦ ?_
    have h1 : segMaps n K true x = quotientSegmentMaps n K true x :=
      DFunLike.congr_fun (TauCeti.GraphOfGroups.segmentMaps_true f g hf hg) x
    exact (congrArg (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true) h1).trans
      (Monoid.PushoutI.of_apply_eq_base (quotientSegmentMaps n K) true x)

private noncomputable def ofSegmentPushoutIHom (n : ℕ) (K : Type*) [Field K] :
    Monoid.PushoutI (segMaps n K) →* Monoid.PushoutI (quotientSegmentMaps n K) :=
  Monoid.PushoutI.lift
    (ofSegmentVertexHom n K)
    (Monoid.PushoutI.base (quotientSegmentMaps n K))
    (ofSegmentVertexHom_comp n K)

private lemma ofSegmentPushoutIHom_of_false (n : ℕ) (K : Type*) [Field K]
    (x : quotientNGradedLinearSubgroup n K) :
    ofSegmentPushoutIHom n K
        (Monoid.PushoutI.of (φ := segMaps n K) (false : TauCeti.SerreGraph.segment.V) x) =
      Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false x :=
  Monoid.PushoutI.lift_of (ofSegmentVertexHom n K)
    (Monoid.PushoutI.base (quotientSegmentMaps n K)) (ofSegmentVertexHom_comp n K)
    (i := (false : TauCeti.SerreGraph.segment.V)) x

private lemma ofSegmentPushoutIHom_of_true (n : ℕ) (K : Type*) [Field K]
    (x : quotientNGradedTriangularSubgroup n K) :
    ofSegmentPushoutIHom n K
        (Monoid.PushoutI.of (φ := segMaps n K) (true : TauCeti.SerreGraph.segment.V) x) =
      Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true x :=
  Monoid.PushoutI.lift_of (ofSegmentVertexHom n K)
    (Monoid.PushoutI.base (quotientSegmentMaps n K)) (ofSegmentVertexHom_comp n K)
    (i := (true : TauCeti.SerreGraph.segment.V)) x

private lemma toSegmentPushoutIHom_injective (n : ℕ) (K : Type*) [Field K] :
    Function.Injective (toSegmentPushoutIHom n K) := by
  have hid : (ofSegmentPushoutIHom n K).comp (toSegmentPushoutIHom n K) = MonoidHom.id _ :=
    Monoid.PushoutI.hom_ext_nonempty fun b ↦ by
      cases b
      · refine MonoidHom.ext fun (x : quotientNGradedLinearSubgroup n K) ↦ ?_
        have h1 : toSegmentPushoutIHom n K
            (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false x) =
            Monoid.PushoutI.of (φ := segMaps n K) (false : TauCeti.SerreGraph.segment.V) x :=
          toSegmentPushoutIHom_of n K false x
        change ofSegmentPushoutIHom n K
            (toSegmentPushoutIHom n K
              (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false x)) =
          Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false x
        rw [h1]
        exact ofSegmentPushoutIHom_of_false n K x
      · refine MonoidHom.ext fun (x : quotientNGradedTriangularSubgroup n K) ↦ ?_
        have h1 : toSegmentPushoutIHom n K
            (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true x) =
            Monoid.PushoutI.of (φ := segMaps n K) (true : TauCeti.SerreGraph.segment.V) x :=
          toSegmentPushoutIHom_of n K true x
        change ofSegmentPushoutIHom n K
            (toSegmentPushoutIHom n K
              (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true x)) =
          Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true x
        rw [h1]
        exact ofSegmentPushoutIHom_of_true n K x
  rw [injective_iff_map_eq_one]
  intro z hz
  have hcomp : ofSegmentPushoutIHom n K (toSegmentPushoutIHom n K z) = z :=
    DFunLike.congr_fun hid z
  rw [← hcomp, hz, map_one]

private lemma toSegmentPushoutIHom_surjective (n : ℕ) (K : Type*) [Field K] :
    Function.Surjective (toSegmentPushoutIHom n K) := by
  intro y
  change y ∈ (toSegmentPushoutIHom n K).range
  induction y using Monoid.PushoutI.induction_on with
  | of i x =>
    cases i
    · let x₀ : quotientVertexGroup n K false := x
      exact ⟨Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false x₀,
        toSegmentPushoutIHom_of n K false x₀⟩
    · let x₁ : quotientVertexGroup n K true := x
      exact ⟨Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true x₁,
        toSegmentPushoutIHom_of n K true x₁⟩
  | base c =>
    exact ⟨Monoid.PushoutI.base (quotientSegmentMaps n K) c,
      Monoid.PushoutI.lift_base (toSegmentVertexHom n K)
        (Monoid.PushoutI.base (segMaps n K)) (toSegmentVertexHom_comp n K) c⟩
  | mul a b ha hb => exact (toSegmentPushoutIHom n K).range.mul_mem ha hb

private lemma veroneseAutEquivPushoutI_symm_of_false {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (x : quotientVertexGroup n K false) :
    (veroneseAutEquivPushoutI hn (K := K)).symm
        (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false x) =
      (nGradedSubgroupQuotientEquivVeroneseAut hn) (x : quotientNGradedLinearSubgroup n K).1 := by
  rw [veroneseAutEquivPushoutI_symm_apply, nGradedQuotientEquivPushoutI_symm_of_false]

private lemma veroneseAutEquivPushoutI_symm_of_true {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (x : quotientVertexGroup n K true) :
    (veroneseAutEquivPushoutI hn (K := K)).symm
        (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true x) =
      (nGradedSubgroupQuotientEquivVeroneseAut hn)
        (x : quotientNGradedTriangularSubgroup n K).1 := by
  rw [veroneseAutEquivPushoutI_symm_apply, nGradedQuotientEquivPushoutI_symm_of_true]

private lemma quotientEquivVeroneseAut_mk {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (σ : nGradedSubgroup n K) :
    (nGradedSubgroupQuotientEquivVeroneseAut hn)
        (QuotientGroup.mk' (nGradedScalarRootsSubgroup n K) σ) =
      veroneseAutHom n (by omega) K σ :=
  nGradedSubgroupQuotientEquivVeroneseAut_mk hn σ

private lemma pushoutI_conj_eq_of_of_pow_eq_one.{u, v}
    {A B : Type u} {C : Type v} [Group A] [Group B] [Group C]
    (f : C →* A) (g : C →* B) (hf : Function.Injective f) (hg : Function.Injective g)
    {x : Monoid.PushoutI (TauCeti.GraphOfGroups.segmentMaps f g hf hg)}
    {k : ℕ} (hk_pos : 0 < k) (hxk : x ^ k = 1) :
    (∃ c : Monoid.PushoutI (TauCeti.GraphOfGroups.segmentMaps f g hf hg), ∃ a : A,
      c⁻¹ * x * c = Monoid.PushoutI.of
        (φ := TauCeti.GraphOfGroups.segmentMaps f g hf hg)
        (false : TauCeti.SerreGraph.segment.V) a) ∨
    (∃ c : Monoid.PushoutI (TauCeti.GraphOfGroups.segmentMaps f g hf hg), ∃ b : B,
      c⁻¹ * x * c = Monoid.PushoutI.of
        (φ := TauCeti.GraphOfGroups.segmentMaps f g hf hg)
        (true : TauCeti.SerreGraph.segment.V) b) := by
  have hell : (Monoid.PushoutI.bassSerreGTree f g hf hg).IsElliptic x :=
    MvPolynomial.PlaneFormDescent.isElliptic_of_pow_eq_one
      (Monoid.PushoutI.bassSerreGTree f g hf hg) hk_pos hxk
  obtain ⟨v, hv⟩ := TauCeti.GTree.isElliptic_iff.mp hell
  rcases TauCeti.GTree.exists_smul_src_or_tgt_of_pretransitive
      (Monoid.PushoutI.bassSerreBaseDart f g hf hg) v with
    ⟨c, rfl⟩ | ⟨c, rfl⟩
  · left
    rw [Monoid.PushoutI.bassSerreGTree_src_baseDart] at hv
    have hstab : c⁻¹ * x * c ∈
        MulAction.stabilizer
          (Monoid.PushoutI (TauCeti.GraphOfGroups.segmentMaps f g hf hg))
          (Monoid.PushoutI.bassSerreLeftVertex f g hf hg) := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hv, inv_smul_smul]
    rw [Monoid.PushoutI.stabilizer_bassSerreLeftVertex] at hstab
    obtain ⟨a, ha⟩ := hstab
    exact ⟨c, a, ha.symm⟩
  · right
    rw [Monoid.PushoutI.bassSerreGTree_tgt_baseDart] at hv
    have hstab : c⁻¹ * x * c ∈
        MulAction.stabilizer
          (Monoid.PushoutI (TauCeti.GraphOfGroups.segmentMaps f g hf hg))
          (Monoid.PushoutI.bassSerreRightVertex f g hf hg) := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hv, inv_smul_smul]
    rw [Monoid.PushoutI.stabilizer_bassSerreRightVertex] at hstab
    obtain ⟨b, hb⟩ := hstab
    exact ⟨c, b, hb.symm⟩

/-- **Corollary `c3`** (`main.tex:727`): for `2 ≤ n` over an algebraically closed field `K`
of characteristic zero, every finite-order automorphism `α` of the affine Veronese surface
`V_n = veroneseSubalgebra n K` is linearizable. -/
theorem isLinearizable_of_isOfFinOrder {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {α : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K}
    (hfin : IsOfFinOrder α) :
    IsLinearizableVeroneseAut (by omega) α := by
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨k, hk_pos, hαk⟩ := hfin
  let e₀ := veroneseAutEquivPushoutI hn (K := K)
  let φ := toSegmentPushoutIHom n K
  let g := φ (e₀ α)
  have hgk : g ^ k = 1 := by
    simp only [g, ← map_pow, hαk, map_one]
  have hinj_φ : Function.Injective φ := toSegmentPushoutIHom_injective n K
  rcases pushoutI_conj_eq_of_of_pow_eq_one
      (quotientBorelLeftMap n K) (quotientBorelRightMap n K)
      (quotientBorelLeftMap_injective n K) (quotientBorelRightMap_injective n K)
      hk_pos hgk with
    ⟨c, xL, hq_eq⟩ | ⟨c, xT, hq_eq⟩
  · obtain ⟨c₀, rfl⟩ := toSegmentPushoutIHom_surjective n K c
    obtain ⟨L, hLL, hL_mk⟩ := Subgroup.mem_map.mp xL.2
    refine ⟨e₀.symm c₀, L, hLL, ?_⟩
    let xL₀ : quotientVertexGroup n K false := xL
    have hc₀_eq : c₀⁻¹ * e₀ α * c₀ =
        Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false xL₀ := by
      apply hinj_φ
      have hlhs : φ (c₀⁻¹ * e₀ α * c₀) = (φ c₀)⁻¹ * g * φ c₀ := by
        simp only [g, map_mul, map_inv]
      have hrhs : φ (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false xL₀) =
          Monoid.PushoutI.of (φ := segMaps n K) (false : TauCeti.SerreGraph.segment.V) xL :=
        toSegmentPushoutIHom_of n K false xL₀
      exact (hlhs.trans hq_eq).trans hrhs.symm
    have hconj : (e₀.symm c₀)⁻¹ * α * (e₀.symm c₀) = e₀.symm (c₀⁻¹ * e₀ α * c₀) := by
      simp only [map_mul, map_inv, MulEquiv.symm_apply_apply]
    rw [hconj, hc₀_eq, veroneseAutEquivPushoutI_symm_of_false hn xL₀]
    have hxL_eq : (xL₀ : quotientNGradedLinearSubgroup n K).1 =
        QuotientGroup.mk' (nGradedScalarRootsSubgroup n K) L := hL_mk.symm
    rw [hxL_eq, quotientEquivVeroneseAut_mk]
  · obtain ⟨c₀, rfl⟩ := toSegmentPushoutIHom_surjective n K c
    obtain ⟨τ, hτT, hτ_mk⟩ := Subgroup.mem_map.mp xT.2
    let ψ := e₀.symm c₀
    have hconj1 : ψ⁻¹ * α * ψ = veroneseAutHom n (by omega) K τ := by
      let xT₁ : quotientVertexGroup n K true := xT
      have hc₀_eq : c₀⁻¹ * e₀ α * c₀ =
          Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true xT₁ := by
        apply hinj_φ
        have hlhs : φ (c₀⁻¹ * e₀ α * c₀) = (φ c₀)⁻¹ * g * φ c₀ := by
          simp only [g, map_mul, map_inv]
        have hrhs : φ (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true xT₁) =
            Monoid.PushoutI.of (φ := segMaps n K) (true : TauCeti.SerreGraph.segment.V) xT :=
          toSegmentPushoutIHom_of n K true xT₁
        exact (hlhs.trans hq_eq).trans hrhs.symm
      have hconj : ψ⁻¹ * α * ψ = e₀.symm (c₀⁻¹ * e₀ α * c₀) := by
        simp only [ψ, map_mul, map_inv, MulEquiv.symm_apply_apply]
      rw [hconj, hc₀_eq, veroneseAutEquivPushoutI_symm_of_true hn xT₁]
      have hxT_eq : (xT₁ : quotientNGradedTriangularSubgroup n K).1 =
          QuotientGroup.mk' (nGradedScalarRootsSubgroup n K) τ := hτ_mk.symm
      rw [hxT_eq, quotientEquivVeroneseAut_mk]
    have hker : τ ^ k ∈ (veroneseAutHom n (by omega) K).ker := by
      have hc_pow : (ψ⁻¹ * α * ψ) ^ k = ψ⁻¹ * α ^ k * ψ := by
        simpa using conj_pow (a := ψ⁻¹) (b := α) (i := k)
      rw [MonoidHom.mem_ker, map_pow, ← hconj1, hc_pow, hαk]
      group
    rw [ker_veroneseAutHom_eq_nGradedScalarRootsSubgroup hn K] at hker
    obtain ⟨η, _, hηB⟩ :=
      exists_conj_triangular_mem_borel_of_pow_mem_scalarRoots hn hτT hk_pos hker
    refine ⟨ψ * veroneseAutHom n (by omega) K η, η⁻¹ * τ * η, hηB.1, ?_⟩
    rw [map_mul, map_mul, map_inv, ← hconj1]
    group

end Corollary3

/-! ### 4. Non-vacuity witness & quotient-triangular torsion counterexample -/

section Witnesses

/-- Non-vacuity witness: over `ℂ` for `n = 2`, the coordinate swap automorphism induces a
non-identity order-`2` automorphism of `V_2 = veroneseSubalgebra 2 ℂ`, which is linearizable
by Corollary `c3`. -/
theorem exists_nontrivial_finOrder_veroneseAut_linearizable :
    ∃ α : veroneseSubalgebra 2 ℂ ≃ₐ[ℂ] veroneseSubalgebra 2 ℂ,
      α ≠ AlgEquiv.refl ∧ IsOfFinOrder α ∧ IsLinearizableVeroneseAut (by decide) α := by
  obtain ⟨sw, hsw⟩ := swapAut_mem_nGradedTameSubgroup 2 ℂ
  let α : veroneseSubalgebra 2 ℂ ≃ₐ[ℂ] veroneseSubalgebra 2 ℂ :=
    veroneseAutHom 2 (by decide) ℂ sw.1
  have hsq : α ^ 2 = 1 := by
    apply AlgEquiv.ext
    rintro ⟨p, hp⟩
    apply Subtype.ext
    have hsw2 : sw.1.1 (sw.1.1 p) = p := by
      rw [hsw]
      exact (swapAut 0 1).symm_apply_apply p
    simpa [α, pow_two] using hsw2
  have hfin : IsOfFinOrder α :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hsq⟩
  refine ⟨α, ?_, hfin, isLinearizable_of_isOfFinOrder (by decide) hfin⟩
  intro hrefl
  have hgen := congr_arg (fun f : veroneseSubalgebra 2 ℂ ≃ₐ[ℂ] veroneseSubalgebra 2 ℂ ↦
    (f (veroneseGenElem 2 ℂ 0 (Nat.zero_le 2)) : MvPolynomial (Fin 2) ℂ)) hrefl
  simp only [α, veroneseAutHom_apply_coe, veroneseGenElem_coe, Nat.sub_zero, pow_zero, mul_one,
    AlgEquiv.coe_refl, id_eq, map_pow, hsw, swapAut_X_left] at hgen
  have hev := congr_arg (eval ![1, 0]) hgen
  simp at hev

/-- Counterexample clarifying `main.tex:730–731`: for every `n ≥ 1` over a field `K` of
characteristic zero, the automorphism `(X_0, -X_1)` defines a non-identity element of exact
order `2` in `\overline{T_n} = T_n / E`. Thus `\overline{T_n}` has `2`-torsion for all `n ≥ 1`
(since `(X_0, -X_1)` is non-scalar even when `-1 ∈ μ_n`), though every finite-order element of
`\overline{T_n}` still conjugates inside `\overline{T_n}` into
`\overline{B} ≤ \overline{\mathrm{GL}_2(K)}` by
`exists_conj_triangular_mem_borel_of_pow_mem_scalarRoots`. -/
theorem counterexample_quotientTriangular_finOrder (n : ℕ)
    (K : Type*) [Field K] [CharZero K] :
    ∃ τ : nGradedSubgroup n K,
      τ ∈ nGradedTriangularSubgroup n K ∧
      QuotientGroup.mk' (nGradedScalarRootsSubgroup n K) τ ≠ 1 ∧
      (QuotientGroup.mk' (nGradedScalarRootsSubgroup n K) τ) ^ 2 = 1 := by
  let τ : nGradedSubgroup n K :=
    mkNGradedLinear n K 1 0 0 (-1) (by simp)
  have hτ0 : τ.1 (X 0) = X 0 := by
    simp [τ]
  have hτ1 : τ.1 (X 1) = -X 1 := by
    simp [τ]
  have hτT : τ ∈ nGradedTriangularSubgroup n K :=
    ⟨1, -1, 0, one_ne_zero, neg_ne_zero.mpr one_ne_zero, by simp,
      by simpa using hτ0, by simpa using hτ1⟩
  have hτ_not_E : τ ∉ nGradedScalarRootsSubgroup n K := by
    rintro ⟨ε, _, he0, he1⟩
    have hε1 : ε = 1 := by
      have hev := congr_arg (eval ![1, 0]) (hτ0.symm.trans he0)
      simpa using hev.symm
    have hεm1 : ε = -1 := by
      have hev := congr_arg (eval ![0, 1]) (hτ1.symm.trans he1)
      simpa using hev.symm
    have : (1 : K) = -1 := hε1.symm.trans hεm1
    norm_num at this
  have hτ2 : τ ^ 2 = 1 := by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro f
    change (τ.1 * τ.1).toAlgHom f = (AlgEquiv.refl : _ ≃ₐ[K] _).toAlgHom f
    refine AlgHom.congr_fun (algHom_ext fun i ↦ ?_) f
    fin_cases i
    · change τ.1 (τ.1 (X 0)) = X 0
      simp [hτ0]
    · change τ.1 (τ.1 (X 1)) = X 1
      simp [hτ1]
  refine ⟨τ, hτT, ?_, ?_⟩
  · intro hmk1
    exact hτ_not_E ((QuotientGroup.eq_one_iff τ).mp hmk1)
  · rw [← map_pow, hτ2, map_one]

end Witnesses

end Papers.arxiv_2210_12781
