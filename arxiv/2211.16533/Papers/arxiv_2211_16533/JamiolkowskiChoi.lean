module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Frembs, Eric G. Cavalcanti,
   "Variations on the Choi-Jamiolkowski isomorphism", arXiv:2211.16533 (v1),
   https://arxiv.org/abs/2211.16533, DOI: https://doi.org/10.1088/1751-8121/ad5394. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16533.Defs

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Jamiołkowski's and Choi's Isomorphisms, Theorems, and Dual-Space Variant

This module formalizes Section 1 (together with the inner-product characterization in Section 2.1)
of Frembs and Cavalcanti (`arXiv:2211.16533v1`) on finite-dimensional complex matrix algebras
`CStarMatrix n n ℂ`:
- Hilbert–Schmidt orthonormal bases (`IsHSOrthonormalBasis`), unitary frame invariance, and the
  resolution-of-the-identity proof of basis-independence of the Jamiołkowski operator
  (`sum_kronecker_star_eq_jamiolkowskiMatrix`, `jamiolkowski_basis_independent`);
- the Hilbert–Schmidt inner-product characterization of the Jamiołkowski operator and its uniqueness
  (`trace_jamiolkowskiMatrix_mul_kronecker`, `hsInner_jamiolkowskiMatrix_kronecker`,
  `eq_jamiolkowskiMatrix_of_forall_hsInner`);
- de Pillis's characterization of Hermiticity-preserving maps (`dePillis_theorem`);
- Jamiołkowski's characterizations of positive maps via positivity on pure tensors and of
  trace-preserving maps via the partial trace (`jamiolkowski_theorem_pos`,
  `jamiolkowski_theorem_trace`, `jamiolkowski_theorem_trace_iff`);
- Choi's characterization of completely positive maps (`choi_theorem`), failure of unitary
  basis-invariance for the naive Choi sum, and non-positivity of `jamiolkowskiMatrix` for the
  identity channel in dimension at least `2`;
- the dual-space basis-independent variant `JC`, its partial-trace inverse `invJC` and equivalence
  `jcEquiv`, its agreement with `invJamiolkowski ∘ jamiolkowskiMatrix`, its basis-independence, and
  its complete-positivity characterization (`jcMatrix`, `invJC`, `jc_basis_independent`,
  `isCompletelyPositive_iff_jcMatrix_nonneg`).

## Main declarations

* `IsHSOrthonormalBasis`, `isHSOrthonormalBasis_stdBasis`, `IsHSOrthonormalBasis.unitary_conj`:
  Hilbert–Schmidt orthonormal bases of `CStarMatrix n n ℂ`.
* `sum_kronecker_star_eq_jamiolkowskiMatrix`, `jamiolkowski_basis_independent`: representation of
  `jamiolkowskiMatrix` in any Hilbert–Schmidt orthonormal basis and basis-independence.
* `trace_jamiolkowskiMatrix_mul_kronecker`, `hsInner_jamiolkowskiMatrix_kronecker`,
  `eq_jamiolkowskiMatrix_of_forall_hsInner`: trace and Hilbert–Schmidt inner-product
  characterizations of `jamiolkowskiMatrix`.
* `dePillis_theorem`: `IsHermiticityPreserving φ ↔ IsSelfAdjoint (jamiolkowskiMatrix φ)`.
* `jamiolkowski_theorem_pos`, `jamiolkowski_theorem_trace`, `jamiolkowski_theorem_trace_iff`:
  Jamiołkowski's positivity and trace-preservation characterizations.
* `choi_theorem`: `IsCompletelyPositive φ ↔ 0 ≤ choiFlatMatrix φ`.
* `jcMatrix`, `invJC`, `jcEquiv`, `invJC_jcMatrix_apply_eq_invJamiolkowski`,
  `sum_kronecker_transpose_star_eq_jcMatrix`, `jc_basis_independent`,
  `sum_kronecker_unitary_dual_eq_jcMatrix`, `isCompletelyPositive_iff_jcMatrix_nonneg`:
  dual-space variant `JC` and its properties.

## Source correspondence

* `main.tex`:
  * , : `IsHSOrthonormalBasis`,
    `isHSOrthonormalBasis_stdBasis`, `sum_kronecker_star_eq_jamiolkowskiMatrix`,
    `jamiolkowski_basis_independent`.
  * : `trace_jamiolkowskiMatrix_mul_kronecker`,
    `hsInner_jamiolkowskiMatrix_kronecker_eq_trace`, `hsInner_jamiolkowskiMatrix_kronecker`,
    `eq_jamiolkowskiMatrix_of_forall_hsInner`.
  * : `dePillis_theorem`.
  * : `jamiolkowski_theorem_pos`, `jamiolkowski_theorem_trace`,
    `jamiolkowski_theorem_trace_iff`.
  * , : `choi_theorem`,
    `trace_choiFlatMatrix_eq_trace_jamiolkowskiMatrix`,
    `trace_choiFlatMatrix_of_isTracePreserving`,
    `exists_unitary_sum_kronecker_ne_choiFlatMatrix_fin_two`.
  * , : `jcMatrix`, `invJC`, `jcEquiv`,
    `partialTraceLeft_jcMatrix_mul_transpose_kronecker_one`,
    `invJC_jcMatrix_apply_eq_invJamiolkowski`, `invJC_jcMatrix`, `jcMatrix_invJC`,
    `sum_kronecker_transpose_star_eq_jcMatrix`, `jc_basis_independent`,
    `sum_kronecker_unitary_dual_eq_jcMatrix`, `isCompletelyPositive_iff_jcMatrix_nonneg`,
    `not_jamiolkowskiMatrix_id_nonneg`.

## Formalization Notes

None.
-/

public section

open scoped CStarAlgebra ComplexOrder Kronecker
open CStarMatrix

namespace Papers.arxiv_2211_16533

/-! ### Private Kronecker and Hilbert–Schmidt sum helpers -/

section PrivateHelpers

private lemma sum_kronecker_left {ι n m : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ)
    (B : Matrix m m ℂ) :
    (∑ k ∈ s, f k) ⊗ₖ B = ∑ k ∈ s, (f k ⊗ₖ B) := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

private lemma sum_kronecker_right {ι n m : Type*} (s : Finset ι) (A : Matrix n n ℂ)
    (g : ι → Matrix m m ℂ) :
    A ⊗ₖ (∑ k ∈ s, g k) = ∑ k ∈ s, (A ⊗ₖ g k) := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

private lemma smul_kronecker_eq_kronecker_smul {n m : Type*} (c : ℂ) (A : Matrix n n ℂ)
    (B : Matrix m m ℂ) :
    (c • A) ⊗ₖ B = A ⊗ₖ (c • B) := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp
  ring

private lemma hsInner_zero_left {n : Type*} [Fintype n] (b : CStarMatrix n n ℂ) :
    hsInner 0 b = 0 := by
  simp [hsInner_apply]

private lemma hsInner_zero_right {n : Type*} [Fintype n] (a : CStarMatrix n n ℂ) :
    hsInner a 0 = 0 := by
  simp [hsInner_apply]

private lemma hsInner_sum_left {ι n : Type*} [Fintype n] (s : Finset ι)
    (f : ι → CStarMatrix n n ℂ) (b : CStarMatrix n n ℂ) :
    hsInner (∑ k ∈ s, f k) b = ∑ k ∈ s, hsInner (f k) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hsInner_zero_left]
  | @insert k s hks ih => simp [Finset.sum_insert hks, hsInner_add_left, ih]

private lemma hsInner_sub_left {n : Type*} [Fintype n] (a₁ a₂ b : CStarMatrix n n ℂ) :
    hsInner (a₁ - a₂) b = hsInner a₁ b - hsInner a₂ b := by
  rw [sub_eq_add_neg, show -a₂ = (-1 : ℂ) • a₂ by simp, hsInner_add_left, hsInner_smul_left]
  ring

private lemma eq_of_forall_hsInner_left {n : Type*} [Fintype n]
    {x y : CStarMatrix n n ℂ} (h : ∀ a : CStarMatrix n n ℂ, hsInner x a = hsInner y a) :
    x = y := by
  have h0 : hsInner (x - y) (x - y) = 0 := by
    rw [hsInner_sub_left, h (x - y), sub_self]
  exact sub_eq_zero.mp ((hsInner_self_eq_zero_iff (x - y)).mp h0)

private lemma hsInner_apply_stdBasis {n : Type*} [Fintype n] [DecidableEq n]
    (a : CStarMatrix n n ℂ) (i j : n) :
    hsInner a (stdBasis i j) = a i j := by
  rw [hsInner_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [stdBasis_apply]
    · intro r _ hr; simp [stdBasis_apply, Ne.symm hr]
  · intro s _ hs
    exact Finset.sum_eq_zero fun r _ ↦ by simp [stdBasis_apply, Ne.symm hs]

end PrivateHelpers

/-! ### Hilbert–Schmidt orthonormal bases and basis-independence of `J` -/

section OrthonormalBasis

/-- A finite family `e : ι → CStarMatrix n n ℂ` is an orthonormal basis with respect to the
Hilbert–Schmidt inner product `hsInner` if its elements have unit norm, are pairwise orthogonal,
and expand every matrix `a` as `∑ k, hsInner a (e k) • e k`. -/
def IsHSOrthonormalBasis {ι n : Type*} [Fintype ι] [Fintype n]
    (e : ι → CStarMatrix n n ℂ) : Prop :=
  (∀ k : ι, hsInner (e k) (e k) = 1) ∧
    (∀ k l : ι, k ≠ l → hsInner (e k) (e l) = 0) ∧
    ∀ a : CStarMatrix n n ℂ, a = ∑ k : ι, hsInner a (e k) • e k

/-- Definitional unfolding of `IsHSOrthonormalBasis`. -/
theorem isHSOrthonormalBasis_def {ι n : Type*} [Fintype ι] [Fintype n]
    (e : ι → CStarMatrix n n ℂ) :
    IsHSOrthonormalBasis e =
      ((∀ k : ι, hsInner (e k) (e k) = 1) ∧
        (∀ k l : ι, k ≠ l → hsInner (e k) (e l) = 0) ∧
        ∀ a : CStarMatrix n n ℂ, a = ∑ k : ι, hsInner a (e k) • e k) := by
  rfl

/-- Equivalence characterization of `IsHSOrthonormalBasis`. -/
@[simp, grind =]
theorem isHSOrthonormalBasis_iff {ι n : Type*} [Fintype ι] [Fintype n]
    (e : ι → CStarMatrix n n ℂ) :
    IsHSOrthonormalBasis e ↔
      (∀ k : ι, hsInner (e k) (e k) = 1) ∧
        (∀ k l : ι, k ≠ l → hsInner (e k) (e l) = 0) ∧
        ∀ a : CStarMatrix n n ℂ, a = ∑ k : ι, hsInner a (e k) • e k := Iff.rfl

/-- Kronecker-delta characterization of `IsHSOrthonormalBasis` when `DecidableEq ι` is available. -/
theorem isHSOrthonormalBasis_iff_ite {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    (e : ι → CStarMatrix n n ℂ) :
    IsHSOrthonormalBasis e ↔
      (∀ k l : ι, hsInner (e k) (e l) = if k = l then 1 else 0) ∧
        ∀ a : CStarMatrix n n ℂ, a = ∑ k : ι, hsInner a (e k) • e k := by
  rw [isHSOrthonormalBasis_iff]
  refine ⟨fun ⟨hdiag, hoff, hsum⟩ ↦ ⟨fun k l ↦ ?_, hsum⟩, fun ⟨hite, hsum⟩ ↦ ⟨?_, ?_, hsum⟩⟩
  · by_cases hkl : k = l
    · subst hkl; simp [hdiag k]
    · simp [hkl, hoff k l hkl]
  · intro k
    simpa using hite k k
  · intro k l hkl
    simpa [hkl] using hite k l

/-- Orthonormality evaluation `hsInner (e k) (e l) = if k = l then 1 else 0` for a
Hilbert–Schmidt orthonormal basis `e`. -/
theorem IsHSOrthonormalBasis.hsInner_eq_ite {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    {e : ι → CStarMatrix n n ℂ} (he : IsHSOrthonormalBasis e) (k l : ι) :
    hsInner (e k) (e l) = if k = l then 1 else 0 :=
  ((isHSOrthonormalBasis_iff_ite e).mp he).1 k l

/-- Completeness expansion `a = ∑ k, hsInner a (e k) • e k` for a Hilbert–Schmidt orthonormal
basis `e`. -/
theorem IsHSOrthonormalBasis.eq_sum {ι n : Type*} [Fintype ι] [Fintype n]
    {e : ι → CStarMatrix n n ℂ} (he : IsHSOrthonormalBasis e) (a : CStarMatrix n n ℂ) :
    a = ∑ k : ι, hsInner a (e k) • e k :=
  he.2.2 a

/-- Uniqueness of expansion coefficients in a Hilbert–Schmidt orthonormal basis `e`. -/
theorem IsHSOrthonormalBasis.coeff_unique {ι n : Type*} [Fintype ι] [Fintype n]
    {e : ι → CStarMatrix n n ℂ} (he : IsHSOrthonormalBasis e) (c : ι → ℂ) (k : ι) :
    hsInner (∑ l : ι, c l • e l) (e k) = c k := by
  classical
  rw [hsInner_sum_left]
  rw [Finset.sum_eq_single k]
  · rw [hsInner_smul_left, he.hsInner_eq_ite]; simp
  · intro l _ hlk
    rw [hsInner_smul_left, he.hsInner_eq_ite]; simp [hlk]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- The standard matrix units `stdBasis p.1 p.2` indexed by `n × n` form a Hilbert–Schmidt
orthonormal basis of `CStarMatrix n n ℂ`. -/
theorem isHSOrthonormalBasis_stdBasis {n : Type*} [Fintype n] [DecidableEq n] :
    IsHSOrthonormalBasis (fun p : n × n ↦ stdBasis p.1 p.2) := by
  rw [isHSOrthonormalBasis_iff_ite]
  refine ⟨fun ⟨i, j⟩ ⟨k, l⟩ ↦ ?_, fun a ↦ ?_⟩
  · simp [hsInner_stdBasis, Prod.mk.injEq]
  · rw [Fintype.sum_prod_type]
    exact eq_sum_hsInner_stdBasis a

/-- Unitary conjugation `a ↦ U * a * star U` preserves the Hilbert–Schmidt inner product. -/
theorem hsInner_unitary_conj {n : Type*} [Fintype n] [DecidableEq n] {U : CStarMatrix n n ℂ}
    (hU : star U * U = 1) (a b : CStarMatrix n n ℂ) :
    hsInner (U * a * star U) (U * b * star U) = hsInner a b := by
  have hprod : star (U * b * star U) * (U * a * star U) = U * (star b * a) * star U := by
    calc
      star (U * b * star U) * (U * a * star U)
          = (U * star b * star U) * (U * a * star U) := by
            simp only [star_mul, star_star, mul_assoc]
      _ = U * (star b * ((star U * U) * a)) * star U := by simp only [mul_assoc]
      _ = U * (star b * a) * star U := by rw [hU, one_mul]
  rw [hsInner_def, hprod, ofMatrix_symm_mul, ofMatrix_symm_mul,
    Matrix.trace_mul_comm (ofMatrix.symm U * ofMatrix.symm (star b * a)) (ofMatrix.symm (star U)),
    ← Matrix.mul_assoc, ← ofMatrix_symm_mul, hU, ← ofMatrix_symm_mul, one_mul, ← hsInner_def]

/-- Conjugating a Hilbert–Schmidt orthonormal basis by a unitary `U` yields another
Hilbert–Schmidt orthonormal basis. -/
theorem IsHSOrthonormalBasis.unitary_conj {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {e : ι → CStarMatrix n n ℂ} (he : IsHSOrthonormalBasis e) {U : CStarMatrix n n ℂ}
    (hU₁ : star U * U = 1) (hU₂ : U * star U = 1) :
    IsHSOrthonormalBasis (fun k : ι ↦ U * e k * star U) := by
  refine ⟨fun k ↦ by rw [hsInner_unitary_conj hU₁, he.1 k],
    fun k l hkl ↦ by rw [hsInner_unitary_conj hU₁, he.2.1 k l hkl], fun a ↦ ?_⟩
  have hexp := he.eq_sum (star U * a * U)
  have hinner : ∀ k : ι, hsInner (star U * a * U) (e k) = hsInner a (U * e k * star U) := by
    intro k
    calc
      hsInner (star U * a * U) (e k)
          = hsInner (U * (star U * a * U) * star U) (U * e k * star U) :=
            (hsInner_unitary_conj hU₁ _ _).symm
      _ = hsInner a (U * e k * star U) := by
            have ha : U * (star U * a * U) * star U = a := by
              calc
                U * (star U * a * U) * star U = (U * star U) * a * (U * star U) := by
                  simp only [mul_assoc]
                _ = a := by rw [hU₂, one_mul, mul_one]
            rw [ha]
  calc
    a = (U * star U) * a * (U * star U) := by rw [hU₂, one_mul, mul_one]
    _ = U * (star U * a * U) * star U := by simp only [mul_assoc]
    _ = U * (∑ k : ι, hsInner (star U * a * U) (e k) • e k) * star U := by
          conv_lhs => rw [hexp]
    _ = ∑ k : ι, hsInner a (U * e k * star U) • (U * e k * star U) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hinner k, CStarMatrix.mul_smul, CStarMatrix.smul_mul]

/-- Basis-independence of the Jamiołkowski operator via resolutions of the identity: for any two
Hilbert–Schmidt orthonormal bases `e` and `f` of `CStarMatrix n n ℂ`, the Kronecker sums
`∑ k, e_k* ⊗ φ(e_k)` and `∑ l, f_l* ⊗ φ(f_l)` coincide. -/
theorem jamiolkowski_basis_independent {ι κ n m : Type*} [Fintype ι] [Fintype κ]
    [Fintype n] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    {e : ι → CStarMatrix n n ℂ} {f : κ → CStarMatrix n n ℂ}
    (he : IsHSOrthonormalBasis e) (hf : IsHSOrthonormalBasis f) :
    (∑ k : ι, (ofMatrix.symm (star (e k)) ⊗ₖ ofMatrix.symm (φ (e k)))) =
      ∑ l : κ, (ofMatrix.symm (star (f l)) ⊗ₖ ofMatrix.symm (φ (f l))) := by
  have hstep1 : ∀ k : ι,
      ofMatrix.symm (star (e k)) =
        ∑ l : κ, star (hsInner (e k) (f l)) • ofMatrix.symm (star (f l)) := by
    intro k
    conv_lhs => rw [hf.eq_sum (e k)]
    ext i j
    simp [CStarMatrix.sum_apply, CStarMatrix.star_apply, Matrix.sum_apply]
  have hstep2 : ∀ (l : κ) (k : ι),
      (star (hsInner (e k) (f l)) • ofMatrix.symm (star (f l))) ⊗ₖ ofMatrix.symm (φ (e k)) =
        ofMatrix.symm (star (f l)) ⊗ₖ ofMatrix.symm (hsInner (f l) (e k) • φ (e k)) := by
    intro l k
    rw [← hsInner_conj_symm (e k) (f l), smul_kronecker_eq_kronecker_smul]
    rfl
  calc
    (∑ k : ι, (ofMatrix.symm (star (e k)) ⊗ₖ ofMatrix.symm (φ (e k))))
        = ∑ k : ι,
            ((∑ l : κ, star (hsInner (e k) (f l)) • ofMatrix.symm (star (f l))) ⊗ₖ
              ofMatrix.symm (φ (e k))) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hstep1 k]
    _ = ∑ k : ι, ∑ l : κ,
          ((star (hsInner (e k) (f l)) • ofMatrix.symm (star (f l))) ⊗ₖ
            ofMatrix.symm (φ (e k))) :=
          Finset.sum_congr rfl fun k _ ↦ sum_kronecker_left Finset.univ _ _
    _ = ∑ k : ι, ∑ l : κ,
          (ofMatrix.symm (star (f l)) ⊗ₖ ofMatrix.symm (hsInner (f l) (e k) • φ (e k))) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ hstep2 l k
    _ = ∑ l : κ, ∑ k : ι,
          (ofMatrix.symm (star (f l)) ⊗ₖ ofMatrix.symm (hsInner (f l) (e k) • φ (e k))) :=
          Finset.sum_comm
    _ = ∑ l : κ,
          (ofMatrix.symm (star (f l)) ⊗ₖ
            (∑ k : ι, ofMatrix.symm (hsInner (f l) (e k) • φ (e k)))) :=
          Finset.sum_congr rfl fun l _ ↦ (sum_kronecker_right Finset.univ _ _).symm
    _ = ∑ l : κ,
          (ofMatrix.symm (star (f l)) ⊗ₖ
            ofMatrix.symm (φ (∑ k : ι, hsInner (f l) (e k) • e k))) := by
          refine Finset.sum_congr rfl fun l _ ↦ congrArg (ofMatrix.symm (star (f l)) ⊗ₖ ·) ?_
          ext α β
          simp [Matrix.sum_apply, map_sum, map_smul, CStarMatrix.sum_apply]
    _ = ∑ l : κ, (ofMatrix.symm (star (f l)) ⊗ₖ ofMatrix.symm (φ (f l))) :=
          Finset.sum_congr rfl fun l _ ↦ by rw [← he.eq_sum (f l)]

/-- For any Hilbert–Schmidt orthonormal basis `e` of `CStarMatrix n n ℂ`, the Kronecker sum
`∑ k, e_k* ⊗ φ(e_k)` equals `jamiolkowskiMatrix φ`. -/
theorem sum_kronecker_star_eq_jamiolkowskiMatrix {ι n m : Type*} [Fintype ι]
    [Fintype n] [DecidableEq n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) {e : ι → CStarMatrix n n ℂ}
    (he : IsHSOrthonormalBasis e) :
    ofMatrix (∑ k : ι, (ofMatrix.symm (star (e k)) ⊗ₖ ofMatrix.symm (φ (e k)))) =
      jamiolkowskiMatrix φ := by
  rw [jamiolkowski_basis_independent φ he isHSOrthonormalBasis_stdBasis]
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [ofMatrix_apply, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    ofMatrix_symm_apply, star_stdBasis, stdBasis_apply, jamiolkowskiMatrix_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

end OrthonormalBasis

/-! ### Inner-product characterization and Theorems of de Pillis, Jamiołkowski, and Choi -/

section JamiolkowskiAndChoiTheorems

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Trace duality identity `tr[J(φ) (a ⊗ b)] = tr[φ(a) b]` for the Jamiołkowski operator. -/
theorem trace_jamiolkowskiMatrix_mul_kronecker
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ) :
    Matrix.trace (ofMatrix.symm (jamiolkowskiMatrix φ) * (ofMatrix.symm a ⊗ₖ ofMatrix.symm b)) =
      Matrix.trace (ofMatrix.symm (φ a) * ofMatrix.symm b) := by
  classical
  have hkr : (ofMatrix.symm a ⊗ₖ ofMatrix.symm b) =
      (ofMatrix.symm a ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ ofMatrix.symm b) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hkr, ← Matrix.mul_assoc, ← Matrix.trace_partialTraceLeft,
    Matrix.partialTraceLeft_mul_one_kronecker]
  have hinv := congrArg ofMatrix.symm (DFunLike.congr_fun (invJamiolkowski_jamiolkowskiMatrix φ) a)
  rw [invJamiolkowski_apply, Equiv.symm_apply_apply] at hinv
  rw [hinv]

/-- Expressing the Hilbert–Schmidt inner product `(J(φ), a* ⊗ b)` as the trace
`tr[J(φ) (a ⊗ b*)]`. -/
theorem hsInner_jamiolkowskiMatrix_kronecker_eq_trace
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ) :
    hsInner (jamiolkowskiMatrix φ) (ofMatrix (ofMatrix.symm (star a) ⊗ₖ ofMatrix.symm b)) =
      Matrix.trace
        (ofMatrix.symm (jamiolkowskiMatrix φ) * (ofMatrix.symm a ⊗ₖ ofMatrix.symm (star b))) := by
  have hstar : ofMatrix.symm (star (ofMatrix (ofMatrix.symm (star a) ⊗ₖ ofMatrix.symm b))) =
      ofMatrix.symm a ⊗ₖ ofMatrix.symm (star b) := by
    rw [ofMatrix_symm_star, Equiv.symm_apply_apply, Matrix.conjTranspose_kronecker,
      ← ofMatrix_symm_star, star_star, ← ofMatrix_symm_star]
  rw [hsInner_def, ofMatrix_symm_mul, hstar, Matrix.trace_mul_comm]

/-- Hilbert–Schmidt inner-product characterization `(J(φ), a* ⊗ b) = (φ(a), b)` of the
Jamiołkowski operator. -/
theorem hsInner_jamiolkowskiMatrix_kronecker
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ) :
    hsInner (jamiolkowskiMatrix φ) (ofMatrix (ofMatrix.symm (star a) ⊗ₖ ofMatrix.symm b)) =
      hsInner (φ a) b := by
  rw [hsInner_jamiolkowskiMatrix_kronecker_eq_trace, trace_jamiolkowskiMatrix_mul_kronecker,
    Matrix.trace_mul_comm, ← ofMatrix_symm_mul, ← hsInner_def]

/-- Uniqueness of the Jamiołkowski operator: if `(ρ, a* ⊗ b) = (φ(a), b)` for all `a` and `b`,
then `ρ = jamiolkowskiMatrix φ`. -/
theorem eq_jamiolkowskiMatrix_of_forall_hsInner
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (ρ : CStarMatrix (n × m) (n × m) ℂ)
    (h : ∀ (a : CStarMatrix n n ℂ) (b : CStarMatrix m m ℂ),
      hsInner ρ (ofMatrix (ofMatrix.symm (star a) ⊗ₖ ofMatrix.symm b)) = hsInner (φ a) b) :
    ρ = jamiolkowskiMatrix φ := by
  classical
  ext ⟨i, α⟩ ⟨j, β⟩
  have hunit : ofMatrix (ofMatrix.symm (star (stdBasis j i)) ⊗ₖ ofMatrix.symm (stdBasis α β)) =
      stdBasis (i, α) (j, β) := by
    ext ⟨k, γ⟩ ⟨l, δ⟩
    simp only [ofMatrix_apply, Matrix.kroneckerMap_apply, ofMatrix_symm_apply, star_stdBasis,
      stdBasis_apply, Prod.mk.injEq]
    by_cases hik : i = k <;> by_cases hjl : j = l <;>
      by_cases hαγ : α = γ <;> by_cases hβδ : β = δ <;> simp [hik, hjl, hαγ, hβδ]
  have hρ := h (stdBasis j i) (stdBasis α β)
  rw [hunit, hsInner_apply_stdBasis, hsInner_apply_stdBasis] at hρ
  exact hρ.trans (jamiolkowskiMatrix_apply φ i j α β).symm

/-- **de Pillis's Theorem**: a linear map `φ : M_n(ℂ) → M_m(ℂ)` is Hermiticity-preserving if and
only if its Jamiołkowski operator `jamiolkowskiMatrix φ` is self-adjoint. -/
theorem dePillis_theorem (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsHermiticityPreserving φ ↔ IsSelfAdjoint (jamiolkowskiMatrix φ) := by
  rw [isHermiticityPreserving_iff, IsSelfAdjoint]
  constructor
  · intro h
    ext ⟨i, α⟩ ⟨j, β⟩
    change star (jamiolkowskiMatrix φ (j, β) (i, α)) = jamiolkowskiMatrix φ (i, α) (j, β)
    rw [jamiolkowskiMatrix_apply, jamiolkowskiMatrix_apply, ← star_stdBasis i j, h]
    rfl
  · intro hJ a
    have hbasis : ∀ i j : n, φ (star (stdBasis i j)) = star (φ (stdBasis i j)) := by
      intro i j
      ext α β
      have hentry := congrArg (fun M ↦ M (i, α) (j, β)) hJ
      simpa [CStarMatrix.star_apply, jamiolkowskiMatrix_apply] using hentry.symm
    conv_lhs => rw [matrix_eq_sum_stdBasis a]
    conv_rhs => rw [matrix_eq_sum_stdBasis a]
    simp only [star_sum, star_smul, map_sum, map_smul, hbasis]

/-- **Jamiołkowski's Positivity Theorem**: a linear map `φ : M_n(ℂ) → M_m(ℂ)` is positive if and
only if `jamiolkowskiMatrix φ` is positive on pure tensors (`IsPositiveOnPureTensors`). -/
theorem jamiolkowski_theorem_pos (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsPositiveMap φ ↔ IsPositiveOnPureTensors (jamiolkowskiMatrix φ) := by
  rw [isPositiveMap_iff, isPositiveOnPureTensors_iff]
  constructor
  · intro hpos a b ha hb
    rw [trace_jamiolkowskiMatrix_mul_kronecker]
    have hφa : (ofMatrix.symm (φ a)).PosSemidef := nonneg_iff_posSemidef.mp (hpos a ha)
    obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb
    have hcyc : Matrix.trace (ofMatrix.symm (φ a) * ofMatrix.symm (star R * R)) =
        Matrix.trace
          (ofMatrix.symm R * ofMatrix.symm (φ a) * (ofMatrix.symm R).conjTranspose) := by
      rw [ofMatrix_symm_mul, ofMatrix_symm_star, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (ofMatrix.symm (φ a) * (ofMatrix.symm R).conjTranspose)
          (ofMatrix.symm R),
        Matrix.mul_assoc]
    rw [hcyc]
    exact (hφa.mul_mul_conjTranspose_same (ofMatrix.symm R)).trace_nonneg
  · intro hpopt a ha
    rw [nonneg_iff_forall_sum_nonneg]
    intro v
    let b : CStarMatrix m m ℂ := ofMatrix (Matrix.vecMulVec v (star v))
    have hb : 0 ≤ b := nonneg_iff_posSemidef.mpr (Matrix.posSemidef_vecMulVec_self_star v)
    have htr := hpopt a b ha hb
    rw [trace_jamiolkowskiMatrix_mul_kronecker] at htr
    have hquad : Matrix.trace (ofMatrix.symm (φ a) * ofMatrix.symm b) =
        ∑ α : m, ∑ β : m, star (v α) * φ a α β * v β := by
      simp only [b, Equiv.symm_apply_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, ofMatrix_symm_apply]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      ring
    rwa [hquad] at htr

/-- Hilbert–Schmidt duality `(tr_B[J(φ)], a) = tr[φ(a*)]` for the right partial trace of
`jamiolkowskiMatrix φ`. -/
theorem hsInner_partialTraceRight_jamiolkowskiMatrix
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) (a : CStarMatrix n n ℂ) :
    hsInner (ofMatrix (Matrix.partialTraceRight (ofMatrix.symm (jamiolkowskiMatrix φ)))) a =
      Matrix.trace (ofMatrix.symm (φ (star a))) := by
  classical
  rw [hsInner_def, ofMatrix_symm_mul, Equiv.symm_apply_apply,
    ← Matrix.partialTraceRight_kronecker_one_mul (ofMatrix.symm (star a))
      (ofMatrix.symm (jamiolkowskiMatrix φ)),
    Matrix.trace_partialTraceRight, Matrix.trace_mul_comm,
    ← Equiv.symm_apply_apply ofMatrix (1 : Matrix m m ℂ),
    show ofMatrix (1 : Matrix m m ℂ) = (1 : CStarMatrix m m ℂ) from rfl,
    trace_jamiolkowskiMatrix_mul_kronecker,
    show ofMatrix.symm (1 : CStarMatrix m m ℂ) = (1 : Matrix m m ℂ) from rfl,
    Matrix.mul_one]

private lemma trace_star_cstarMatrix {k : Type*} [Fintype k] (x : CStarMatrix k k ℂ) :
    Matrix.trace (ofMatrix.symm (star x)) = star (Matrix.trace (ofMatrix.symm x)) := by
  simp [Matrix.trace]

/-- **Jamiołkowski's Trace-Preservation Theorem** (with Hermiticity preservation): for any
Hermiticity-preserving linear map `φ : M_n(ℂ) → M_m(ℂ)`, `φ` is trace-preserving if and only if
the right partial trace `tr_B[J(φ)]` equals the identity matrix `1`. -/
theorem jamiolkowski_theorem_trace (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (hsa : IsHermiticityPreserving φ) :
    QuantumInformation.IsTracePreserving φ ↔
      Matrix.partialTraceRight (ofMatrix.symm (jamiolkowskiMatrix φ)) = 1 := by
  have hone : ∀ a : CStarMatrix n n ℂ,
      hsInner (1 : CStarMatrix n n ℂ) a = star (Matrix.trace (ofMatrix.symm a)) := by
    intro a
    rw [hsInner_def, mul_one, trace_star_cstarMatrix]
  rw [QuantumInformation.isTracePreserving_iff]
  simp_rw [CStarMatrix.trace_def]
  constructor
  · intro htp
    apply ofMatrix.injective
    refine eq_of_forall_hsInner_left fun a ↦ ?_
    rw [hsInner_partialTraceRight_jamiolkowskiMatrix, (isHermiticityPreserving_iff φ).mp hsa a,
      trace_star_cstarMatrix, htp a,
      show ofMatrix (1 : Matrix n n ℂ) = (1 : CStarMatrix n n ℂ) from rfl, hone]
  · intro hpt a
    have ha := congrArg (fun M ↦ hsInner (ofMatrix M) a) hpt
    rw [hsInner_partialTraceRight_jamiolkowskiMatrix, (isHermiticityPreserving_iff φ).mp hsa a,
      trace_star_cstarMatrix,
      show ofMatrix (1 : Matrix n n ℂ) = (1 : CStarMatrix n n ℂ) from rfl, hone] at ha
    exact star_injective ha

/-- Unconditional Jamiołkowski trace-preservation equivalence: a complex-linear map
`φ : M_n(ℂ) → M_m(ℂ)` is trace-preserving if and only if `tr_B[J(φ)] = 1` (without assuming
`IsHermiticityPreserving φ`). -/
theorem jamiolkowski_theorem_trace_iff (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    QuantumInformation.IsTracePreserving φ ↔
      Matrix.partialTraceRight (ofMatrix.symm (jamiolkowskiMatrix φ)) = 1 := by
  have hone : ∀ a : CStarMatrix n n ℂ,
      hsInner (1 : CStarMatrix n n ℂ) a = Matrix.trace (ofMatrix.symm (star a)) := by
    intro a
    rw [hsInner_def, mul_one]
  rw [QuantumInformation.isTracePreserving_iff]
  simp_rw [CStarMatrix.trace_def]
  constructor
  · intro htp
    apply ofMatrix.injective
    refine eq_of_forall_hsInner_left fun a ↦ ?_
    rw [hsInner_partialTraceRight_jamiolkowskiMatrix, htp (star a),
      show ofMatrix (1 : Matrix n n ℂ) = (1 : CStarMatrix n n ℂ) from rfl, hone]
  · intro hpt a
    have ha := congrArg (fun M ↦ hsInner (ofMatrix M) (star a)) hpt
    rw [hsInner_partialTraceRight_jamiolkowskiMatrix, star_star,
      show ofMatrix (1 : Matrix n n ℂ) = (1 : CStarMatrix n n ℂ) from rfl,
      hone, star_star] at ha
    exact ha

/-- **Choi's Theorem**: a linear map `φ : M_n(ℂ) → M_m(ℂ)` is completely positive if and only if
its flattened Choi matrix `choiFlatMatrix φ` is positive. -/
theorem choi_theorem (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsCompletelyPositive φ ↔ 0 ≤ choiFlatMatrix φ := by
  have hflat : choiFlatMatrix φ = blockNonUnitalStarAlgEquiv (choiMatrix φ) := by
    ext ⟨i, α⟩ ⟨j, β⟩
    simp
  rw [isCompletelyPositive_def, hflat, blockNonUnitalStarAlgEquiv_nonneg_iff,
    CompletelyPositiveMap.exists_completelyPositiveMap_iff_choiMatrix_nonneg]

/-- The Choi and Jamiołkowski operators of any linear map `φ` have the same full trace. -/
theorem trace_choiFlatMatrix_eq_trace_jamiolkowskiMatrix
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    Matrix.trace (ofMatrix.symm (choiFlatMatrix φ)) =
      Matrix.trace (ofMatrix.symm (jamiolkowskiMatrix φ)) := by
  simp [Matrix.trace, Fintype.sum_prod_type]

/-- If `φ : M_n(ℂ) → M_m(ℂ)` is trace-preserving, then `tr[J(φ)] = |n|`. -/
theorem trace_jamiolkowskiMatrix_of_isTracePreserving
    {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ}
    (htp : QuantumInformation.IsTracePreserving φ) :
    Matrix.trace (ofMatrix.symm (jamiolkowskiMatrix φ)) = (Fintype.card n : ℂ) := by
  rw [← Matrix.trace_partialTraceRight, (jamiolkowski_theorem_trace_iff φ).mp htp, Matrix.trace_one]

/-- If `φ : M_n(ℂ) → M_m(ℂ)` is trace-preserving, then `tr[C(φ)] = |n|`. -/
theorem trace_choiFlatMatrix_of_isTracePreserving
    {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ}
    (htp : QuantumInformation.IsTracePreserving φ) :
    Matrix.trace (ofMatrix.symm (choiFlatMatrix φ)) = (Fintype.card n : ℂ) := by
  rw [trace_choiFlatMatrix_eq_trace_jamiolkowskiMatrix,
    trace_jamiolkowskiMatrix_of_isTracePreserving htp]

end JamiolkowskiAndChoiTheorems

/-! ### Dual-space basis-independent variant `JC` and contrast with `C` and `J` -/

section DualSpaceJC

variable {n m : Type*} [Fintype n]

/-- Dual-space Choi–Jamiołkowski operator
`JC(φ) = ∑_{i, j} |i⟩_{A*}⟨j| ⊗ φ(|i⟩⟨j|) ∈ M_{n × m}(ℂ)`, represented in the dual basis of the
first tensor factor. -/
noncomputable def jcMatrix [DecidableEq n] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    CStarMatrix (n × m) (n × m) ℂ :=
  ofMatrix (∑ i : n, ∑ j : n,
    (ofMatrix.symm (stdBasis i j) ⊗ₖ ofMatrix.symm (φ (stdBasis i j))))

/-- Definitional Kronecker-sum formula for `jcMatrix`. -/
theorem jcMatrix_def [DecidableEq n] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    jcMatrix φ = ofMatrix (∑ i : n, ∑ j : n,
      (ofMatrix.symm (stdBasis i j) ⊗ₖ ofMatrix.symm (φ (stdBasis i j)))) := by
  rfl

/-- Entrywise evaluation of `jcMatrix φ` at `((i, α), (j, β))`. -/
@[simp, grind =]
theorem jcMatrix_apply [DecidableEq n] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (i j : n) (α β : m) :
    jcMatrix φ (i, α) (j, β) = φ (stdBasis i j) α β := by
  simp only [jcMatrix_def, ofMatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    ofMatrix_symm_apply, stdBasis_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro s _ hs; simp [hs]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro r _ hr
    exact Finset.sum_eq_zero fun s _ ↦ by simp [hr]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- In the fixed standard basis and its dual basis, `jcMatrix φ` has the same matrix entries as
`choiFlatMatrix φ`. -/
theorem jcMatrix_eq_choiFlatMatrix [DecidableEq n] [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    jcMatrix φ = choiFlatMatrix φ := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp

/-- Linearity of `jcMatrix` under addition. -/
@[simp]
theorem jcMatrix_add [DecidableEq n] (φ ψ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    jcMatrix (φ + ψ) = jcMatrix φ + jcMatrix ψ := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp

/-- Linearity of `jcMatrix` under scalar multiplication. -/
@[simp]
theorem jcMatrix_smul [DecidableEq n] (c : ℂ) (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    jcMatrix (c • φ) = c • jcMatrix φ := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp

/-- Inverse dual-space Choi–Jamiołkowski map `JC⁻¹(ρ)(a) = tr_{H*_A}[ρ (aᵀ ⊗ 1_B)]`, where
`a_{A*} = aᵀ` represents `a` on the dual Hilbert space `H*_A`. -/
noncomputable def invJC [Fintype m] [DecidableEq m] (ρ : CStarMatrix (n × m) (n × m) ℂ) :
    CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ where
  toFun a :=
    ofMatrix (Matrix.partialTraceLeft (ofMatrix.symm ρ * (ofMatrix.symm a.transpose ⊗ₖ 1)))
  map_add' a b := by
    apply ofMatrix.symm.injective
    simp only [Equiv.symm_apply_apply]
    have hkr : (ofMatrix.symm (a + b).transpose ⊗ₖ (1 : Matrix m m ℂ)) =
        (ofMatrix.symm a.transpose ⊗ₖ 1) + (ofMatrix.symm b.transpose ⊗ₖ 1) := by
      ext ⟨i, α⟩ ⟨j, β⟩
      change (a j i + b j i) * (1 : Matrix m m ℂ) α β =
        a j i * (1 : Matrix m m ℂ) α β + b j i * (1 : Matrix m m ℂ) α β
      ring
    rw [hkr, mul_add, Matrix.partialTraceLeft_add]
    rfl
  map_smul' c a := by
    apply ofMatrix.symm.injective
    simp only [Equiv.symm_apply_apply, RingHom.id_apply]
    have hkr : (ofMatrix.symm (c • a).transpose ⊗ₖ (1 : Matrix m m ℂ)) =
        c • (ofMatrix.symm a.transpose ⊗ₖ (1 : Matrix m m ℂ)) := by
      ext ⟨i, α⟩ ⟨j, β⟩
      change (c * a j i) * (1 : Matrix m m ℂ) α β = c * (a j i * (1 : Matrix m m ℂ) α β)
      ring
    rw [hkr, Matrix.mul_smul, Matrix.partialTraceLeft_smul]
    rfl

/-- Evaluation of `invJC ρ a`. -/
@[simp, grind =]
theorem invJC_apply [Fintype m] [DecidableEq m]
    (ρ : CStarMatrix (n × m) (n × m) ℂ) (a : CStarMatrix n n ℂ) :
    invJC ρ a =
      ofMatrix (Matrix.partialTraceLeft (ofMatrix.symm ρ * (ofMatrix.symm a.transpose ⊗ₖ 1))) := by
  rfl

/-- Exact partial-trace reduction `tr_{H*_A}[ρ^{JC}_φ (aᵀ ⊗ 1_B)] = tr_A[ρ^J_φ (a ⊗ 1_B)]`
relating the dual-space reconstruction of `jcMatrix φ` to the Jamiołkowski reconstruction of
`jamiolkowskiMatrix φ`. -/
theorem partialTraceLeft_jcMatrix_mul_transpose_kronecker_one
    [DecidableEq n] [Fintype m] [DecidableEq m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) (a : CStarMatrix n n ℂ) :
    Matrix.partialTraceLeft
        (ofMatrix.symm (jcMatrix φ) * (ofMatrix.symm a.transpose ⊗ₖ (1 : Matrix m m ℂ))) =
      Matrix.partialTraceLeft
        (ofMatrix.symm (jamiolkowskiMatrix φ) * (ofMatrix.symm a ⊗ₖ (1 : Matrix m m ℂ))) := by
  ext α β
  simp only [Matrix.partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    ofMatrix_symm_apply, jcMatrix_apply, jamiolkowskiMatrix_apply, Matrix.kroneckerMap_apply,
    transpose_apply]
  rw [Finset.sum_comm]

/-- Applying `invJC` to `jcMatrix φ` agrees pointwise with `invJamiolkowski (jamiolkowskiMatrix φ)`
and equals `φ a`. -/
theorem invJC_jcMatrix_apply_eq_invJamiolkowski [DecidableEq n] [Fintype m] [DecidableEq m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) (a : CStarMatrix n n ℂ) :
    invJC (jcMatrix φ) a = invJamiolkowski (jamiolkowskiMatrix φ) a ∧
      invJamiolkowski (jamiolkowskiMatrix φ) a = φ a :=
  ⟨by rw [invJC_apply, invJamiolkowski_apply,
        partialTraceLeft_jcMatrix_mul_transpose_kronecker_one],
    DFunLike.congr_fun (invJamiolkowski_jamiolkowskiMatrix φ) a⟩

/-- Left inverse cancellation `invJC (jcMatrix φ) = φ`. -/
@[simp]
theorem invJC_jcMatrix [DecidableEq n] [Fintype m] [DecidableEq m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    invJC (jcMatrix φ) = φ := by
  ext a α β
  have h := invJC_jcMatrix_apply_eq_invJamiolkowski φ a
  rw [h.1, h.2]

/-- Right inverse cancellation `jcMatrix (invJC ρ) = ρ`. -/
@[simp]
theorem jcMatrix_invJC [DecidableEq n] [Fintype m] [DecidableEq m]
    (ρ : CStarMatrix (n × m) (n × m) ℂ) :
    jcMatrix (invJC ρ) = ρ := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [jcMatrix_apply, invJC_apply, ofMatrix_apply, Matrix.partialTraceLeft_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, ofMatrix_symm_apply, Matrix.kroneckerMap_apply,
    transpose_apply, stdBasis_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single β]
      · simp
      · intro δ _ hδ; simp [hδ]
      · intro hβ; exact False.elim (hβ (Finset.mem_univ β))
    · intro r _ hr
      exact Finset.sum_eq_zero fun δ _ ↦ by simp [Ne.symm hr]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro k _ hk
    exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun δ _ ↦ by simp [Ne.symm hk]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Bundled dual-space Choi–Jamiołkowski linear isomorphism `JC`. -/
noncomputable def jcEquiv [DecidableEq n] [Fintype m] [DecidableEq m] :
    (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) ≃ₗ[ℂ] CStarMatrix (n × m) (n × m) ℂ where
  toFun := jcMatrix
  invFun := invJC
  left_inv := invJC_jcMatrix
  right_inv := jcMatrix_invJC
  map_add' := jcMatrix_add
  map_smul' := jcMatrix_smul

/-- Forward evaluation of `jcEquiv`. -/
@[simp, grind =]
theorem jcEquiv_apply [DecidableEq n] [Fintype m] [DecidableEq m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    jcEquiv φ = jcMatrix φ := by
  rfl

/-- Inverse evaluation of `jcEquiv`. -/
@[simp, grind =]
theorem jcEquiv_symm_apply [DecidableEq n] [Fintype m] [DecidableEq m]
    (ρ : CStarMatrix (n × m) (n × m) ℂ) :
    jcEquiv.symm ρ = invJC ρ := by
  rfl

/-- Basis-independence of the dual-space variant `JC`: under the dual-space map `x ↦ xᵀ`, the
Kronecker sum `∑ k, (e_k*)ᵀ ⊗ φ(e_k)` is independent of the choice of Hilbert–Schmidt orthonormal
basis `e`. -/
theorem jc_basis_independent {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    {e : ι → CStarMatrix n n ℂ} {f : κ → CStarMatrix n n ℂ}
    (he : IsHSOrthonormalBasis e) (hf : IsHSOrthonormalBasis f) :
    (∑ k : ι, (ofMatrix.symm (star (e k)).transpose ⊗ₖ ofMatrix.symm (φ (e k)))) =
      ∑ l : κ, (ofMatrix.symm (star (f l)).transpose ⊗ₖ ofMatrix.symm (φ (f l))) := by
  have hJ := jamiolkowski_basis_independent φ he hf
  ext ⟨i, α⟩ ⟨j, β⟩
  have hentry := congrArg (fun M ↦ M (j, α) (i, β)) hJ
  simpa [Matrix.sum_apply, Matrix.kroneckerMap_apply, CStarMatrix.star_apply,
    Complex.star_def] using hentry

/-- For any Hilbert–Schmidt orthonormal basis `e` of `CStarMatrix n n ℂ`, the dual-space Kronecker
sum `∑ k, (e_k*)ᵀ ⊗ φ(e_k)` equals `jcMatrix φ`. -/
theorem sum_kronecker_transpose_star_eq_jcMatrix {ι : Type*} [Fintype ι] [DecidableEq n]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    {e : ι → CStarMatrix n n ℂ} (he : IsHSOrthonormalBasis e) :
    ofMatrix (∑ k : ι, (ofMatrix.symm (star (e k)).transpose ⊗ₖ ofMatrix.symm (φ (e k)))) =
      jcMatrix φ := by
  rw [jc_basis_independent φ he isHSOrthonormalBasis_stdBasis]
  ext ⟨i, α⟩ ⟨j, β⟩
  have htr : ∀ a b : n, (star (stdBasis a b)).transpose = stdBasis a b := by
    intro a b
    ext k l
    simp [stdBasis_apply, and_comm]
  simp only [ofMatrix_apply, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    ofMatrix_symm_apply, htr, stdBasis_apply, jcMatrix_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

variable [DecidableEq n]

/-- Unitary dual-basis invariance of `jcMatrix`: under any unitary change of Hilbert-space basis
`U` on `H_A` (transforming matrix units by `U E_{ij} U*` on `H_A` and contravariantly by
`Ū E_{ij} Ū*` with `Ū = (U*)ᵀ` on `H*_A`), the `JC` Kronecker sum evaluates to `jcMatrix φ`. -/
theorem sum_kronecker_unitary_dual_eq_jcMatrix
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) {U : CStarMatrix n n ℂ}
    (hU₁ : star U * U = 1) (hU₂ : U * star U = 1) :
    ofMatrix (∑ i : n, ∑ j : n,
      (ofMatrix.symm ((star U).transpose * stdBasis i j * star (star U).transpose) ⊗ₖ
        ofMatrix.symm (φ (U * stdBasis i j * star U)))) = jcMatrix φ := by
  have he : IsHSOrthonormalBasis (fun p : n × n ↦ U * stdBasis p.1 p.2 * star U) :=
    isHSOrthonormalBasis_stdBasis.unitary_conj hU₁ hU₂
  have hdual : ∀ i j : n,
      (star (U * stdBasis i j * star U)).transpose =
        (star U).transpose * stdBasis i j * star (star U).transpose := by
    intro i j
    ext k l
    have hlhs : ((star (U * stdBasis i j * star U)).transpose : CStarMatrix n n ℂ) k l =
        U l j * star U i k := by
      rw [transpose_apply, star_mul, star_mul, star_star, star_stdBasis, CStarMatrix.mul_apply]
      rw [Finset.sum_eq_single j]
      · rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
        · simp [stdBasis_apply]
        · intro r _ hr
          simp [stdBasis_apply, Ne.symm hr]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · intro s _ hs
        have hz : (stdBasis j i * star U : CStarMatrix n n ℂ) s k = 0 := by
          rw [CStarMatrix.mul_apply]
          exact Finset.sum_eq_zero fun r _ ↦ by simp [stdBasis_apply, Ne.symm hs]
        rw [hz, mul_zero]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have hrhs : (((star U).transpose * stdBasis i j * star (star U).transpose :
        CStarMatrix n n ℂ)) k l = star U i k * U l j := by
      rw [CStarMatrix.mul_apply, Finset.sum_eq_single j]
      · rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
        · simp [stdBasis_apply, transpose_apply, CStarMatrix.star_apply]
        · intro s _ hs
          simp [stdBasis_apply, Ne.symm hs]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · intro r _ hr
        have hz : ((star U).transpose * stdBasis i j : CStarMatrix n n ℂ) k r = 0 := by
          rw [CStarMatrix.mul_apply]
          exact Finset.sum_eq_zero fun s _ ↦ by simp [stdBasis_apply, Ne.symm hr]
        rw [hz, zero_mul]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    rw [hlhs, hrhs, mul_comm]
  rw [← sum_kronecker_transpose_star_eq_jcMatrix φ he]
  congr 1
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hdual i j]

/-- Complete-positivity characterization for the dual-space variant `JC`: `φ` is completely
positive if and only if `0 ≤ jcMatrix φ`. -/
theorem isCompletelyPositive_iff_jcMatrix_nonneg [Fintype m]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsCompletelyPositive φ ↔ 0 ≤ jcMatrix φ := by
  rw [jcMatrix_eq_choiFlatMatrix, choi_theorem]

/-- When `n` is nontrivial, the identity map on `M_n(ℂ)` is completely positive, yet its
Jamiołkowski operator `jamiolkowskiMatrix LinearMap.id` is not positive. -/
theorem not_jamiolkowskiMatrix_id_nonneg [Nontrivial n] :
    IsCompletelyPositive (LinearMap.id : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) ∧
      ¬ 0 ≤ jamiolkowskiMatrix (LinearMap.id : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) := by
  have hid : IsCompletelyPositive
      (LinearMap.id : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :=
    (isCompletelyPositive_iff_forall_map_nonneg _).mpr fun _ M hM ↦ by
      have hmap : M.map (LinearMap.id : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) = M := by
        ext k l a b
        simp
      rwa [hmap]
  refine ⟨hid, ?_⟩
  have hswap : jamiolkowskiMatrix (LinearMap.id : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) =
      blockNonUnitalStarAlgEquiv (swapChoi n) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [jamiolkowskiMatrix_apply, swapChoi_apply]
  rw [hswap, blockNonUnitalStarAlgEquiv_nonneg_iff]
  exact not_swapChoi_nonneg

end DualSpaceJC

/-! ### Explicit `Fin 2` basis-dependence and non-positivity witnesses -/

section FinTwoWitnesses

/-- On `M_2(ℂ)`, the naive Choi sum `∑_{i, j} (U E_{ij} U*) ⊗ φ(U E_{ij} U*)` without dualizing
the first factor changes under a unitary basis change `U = diag(1, i)`, demonstrating the
basis-dependence of `choiFlatMatrix`. -/
theorem exists_unitary_sum_kronecker_ne_choiFlatMatrix_fin_two :
    ∃ U : CStarMatrix (Fin 2) (Fin 2) ℂ,
      star U * U = 1 ∧ U * star U = 1 ∧
        ofMatrix (∑ i : Fin 2, ∑ j : Fin 2,
          (ofMatrix.symm (U * stdBasis i j * star U) ⊗ₖ
            ofMatrix.symm (U * stdBasis i j * star U))) ≠
          choiFlatMatrix
            (LinearMap.id : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  let U : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    stdBasis 0 0 + Complex.I • stdBasis 1 1
  have hstarU : star U = stdBasis 0 0 + (-Complex.I) • stdBasis 1 1 := by
    simp [U, star_add, star_smul]
  have hU₁ : star U * U = 1 := by
    rw [hstarU]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, CStarMatrix.add_mul, CStarMatrix.mul_add, stdBasis_mul, stdBasis_apply]
  have hU₂ : U * star U = 1 := by
    rw [hstarU]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, CStarMatrix.add_mul, CStarMatrix.mul_add, stdBasis_mul, stdBasis_apply]
  refine ⟨U, hU₁, hU₂, fun heq ↦ ?_⟩
  have h01 : U * stdBasis 0 1 * star U = (-Complex.I) • stdBasis 0 1 := by
    rw [hstarU]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, CStarMatrix.add_mul, CStarMatrix.mul_add, stdBasis_mul, stdBasis_apply]
  have h00 : U * stdBasis 0 0 * star U = stdBasis 0 0 := by
    rw [hstarU]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, CStarMatrix.add_mul, CStarMatrix.mul_add, stdBasis_mul, stdBasis_apply]
  have h10 : U * stdBasis 1 0 * star U = Complex.I • stdBasis 1 0 := by
    rw [hstarU]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, CStarMatrix.add_mul, CStarMatrix.mul_add, stdBasis_mul, stdBasis_apply]
  have h11 : U * stdBasis 1 1 * star U = stdBasis 1 1 := by
    rw [hstarU]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, CStarMatrix.add_mul, CStarMatrix.mul_add, stdBasis_mul, stdBasis_apply]
  have hne := congrArg (fun M ↦ M ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2))) heq
  have hlhs : (ofMatrix (∑ i : Fin 2, ∑ j : Fin 2,
      (ofMatrix.symm (U * stdBasis i j * star U) ⊗ₖ
        ofMatrix.symm (U * stdBasis i j * star U))) :
      CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ((0, 0)) ((1, 1)) = -1 := by
    simp only [ofMatrix_apply, Fin.sum_univ_two, h00, h01, h10, h11]
    simp [stdBasis_apply]
  have hrhs : choiFlatMatrix
      (LinearMap.id : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ)
      ((0, 0)) ((1, 1)) = 1 := by
    simp [choiFlatMatrix_apply, stdBasis_apply]
  rw [hlhs, hrhs] at hne
  norm_num at hne

end FinTwoWitnesses

end Papers.arxiv_2211_16533
