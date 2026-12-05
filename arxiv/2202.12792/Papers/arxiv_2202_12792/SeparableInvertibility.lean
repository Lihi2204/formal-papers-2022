module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changqing Xu, "Separable symmetric tensors
   and separable anti-symmetric tensors", arXiv:2202.12792 (v1),
   https://arxiv.org/abs/2202.12792. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_12792.EvenOrderInvertibility
public import Papers.arxiv_2202_12792.SymmAntisymm

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Invertibility of Separable Tensors and Separability of Anti-Symmetric Tensors

Formalizes Section 4 of Changqing Xu, *Separable symmetric tensors and separable anti-symmetric
tensors* (`arXiv:2202.12792v1`), under standard Lean axioms.

## Main declarations

* `homogForm_eq_zero_of_isAntiSymmetric`, `vecContract_eq_zero_of_isAntiSymmetric`,
  `eq_zero_of_isRealEigenvalue_of_isAntiSymmetric`,
  `eq_zero_of_isSymmetric_of_isAntiSymmetric`: vanishing of homogeneous forms and higher-order
  vector contractions of anti-symmetric real tensors, uniqueness of `0` as a possible real
  eigenvalue, and disjointness of nonzero symmetric and anti-symmetric tensors.
* `lemma41Counterexample`, `isEvenInvertible_lemma41Counterexample`,
  `isRealEigenpair_zero_lemma41Counterexample`, `isRealEigenvalue_zero_lemma41Counterexample`,
  `isComplexEigenvalue_zero_lemma41Counterexample`: invertible order-4, dimension-5 real cubic
  tensor admitting `0` as a real and complex eigenvalue.
* `not_isRealEigenvalue_zero_of_isEvenInvertible_two`,
  `not_isComplexEigenvalue_zero_of_isEvenInvertible_two`,
  `halfContract_ne_zero_of_isEvenInvertible`: sharp order-2 zero-eigenvalue exclusion and
  general even-order half-contraction nonvanishing for invertible tensors.
* `not_isEvenInvertible_of_isSeparableSymm`, `not_isEvenInvertible_of_isSeparableAntiSymm`,
  `not_isEvenInvertible_of_isSeparable`, `isRealEigenvalue_zero_of_isSeparable`: non-invertibility
  and zero real eigenvalue of separable tensors when `m < n`.
* `stdSAS`, `stdSAS_apply_of_bijective`, `stdSAS_apply_of_not_bijective`, `card_support_stdSAS`,
  `extWedge_eq_det_smul_stdSAS`, `exists_eq_smul_stdSAS_of_isSeparableAntiSymm`: the standard
  separable anti-symmetric tensor `\mathcal{Q}_n` and determinant scaling of `n`-order,
  `n`-dimensional separable anti-symmetric tensors.
* `eq_smul_stdSAS_of_isAntiSymmetric`, `isSeparableAntiSymm_of_isAntiSymmetric_sq`,
  `isSeparableAntiSymm_of_isAntiSymmetric_three`, `isSeparable_of_isAntiSymmetric_three`:
  separability of every `n`-order, `n`-dimensional anti-symmetric tensor (`n ≥ 1`), and in
  particular every `3 × 3 × 3` anti-symmetric tensor.
* `isSeparableAntiSymm_of_isAntiSymmetric_three_four`, `example45Tensor`,
  `plucker_extWedge_three_five`, `nonSeparableAntiSymm35`,
  `not_isSeparableAntiSymm_nonSeparableAntiSymm35`, `not_isSeparable_nonSeparableAntiSymm35`,
  `forall_isAntiSymmetric_isSeparable_three_iff`: separability of every anti-symmetric tensor in
  `CubicTensor 3 4 ℝ`, explicit wedge factorization of the `3 × 4 × 4` example tensor, and sharp
  Plücker-quadric obstruction to separability in `CubicTensor 3 n ℝ` for all `n ≥ 5`.

## Source correspondence

* `main.tex` (`arXiv:2202.12792v1`), Section 4 (lines 521–626):
  - Opening spectral discussion on anti-symmetric tensors (lines 524–525) ->
    `homogForm_eq_zero_of_isAntiSymmetric`, `vecContract_eq_zero_of_isAntiSymmetric`,
    `eq_zero_of_isRealEigenvalue_of_isAntiSymmetric`
  - Lemma 4.1 (`\label{le4-1}`, lines 536–547) -> `lemma41Counterexample`,
    `isEvenInvertible_lemma41Counterexample`, `isRealEigenpair_zero_lemma41Counterexample`,
    `not_isRealEigenvalue_zero_of_isEvenInvertible_two`,
    `not_isComplexEigenvalue_zero_of_isEvenInvertible_two`,
    `halfContract_ne_zero_of_isEvenInvertible`
  - Theorem 4.2 (`\label{th4-2}`, lines 550–562) -> `not_isEvenInvertible_of_isSeparableSymm`,
    `not_isEvenInvertible_of_isSeparableAntiSymm`, `not_isEvenInvertible_of_isSeparable`,
    `isRealEigenvalue_zero_of_isSeparable`
  - Standard SAS tensor `\mathcal{Q}_n` and Theorem 4.3 (`\label{th4-3}`, lines 564–591) ->
    `stdSAS`, `stdSAS_apply_of_bijective`, `stdSAS_apply_of_not_bijective`,
    `card_support_stdSAS`, `extWedge_eq_det_smul_stdSAS`,
    `exists_eq_smul_stdSAS_of_isSeparableAntiSymm`
  - Theorem 4.4 (`\label{th4-4}`, lines 594–609) -> `eq_smul_stdSAS_of_isAntiSymmetric`,
    `isSeparableAntiSymm_of_isAntiSymmetric_sq`,
    `isSeparableAntiSymm_of_isAntiSymmetric_three`, `isSeparable_of_isAntiSymmetric_three`
  - Example 4.5 (`\label{ex4-5}`, lines 611–625) ->
    `isSeparableAntiSymm_of_isAntiSymmetric_three_four`, `example45Tensor`,
    `plucker_extWedge_three_five`, `nonSeparableAntiSymm35`,
    `not_isSeparableAntiSymm_nonSeparableAntiSymm35`, `not_isSeparable_nonSeparableAntiSymm35`,
    `exists_isAntiSymmetric_not_isSeparable_three`,
    `forall_isAntiSymmetric_isSeparable_three_iff`

## Formalization notes

* Section 4, Lemma 4.1 (`\label{le4-1}`, lines 536–547, `arXiv:2202.12792v1`): For `m = 2k ≥ 4`,
  even-order tensor multiplication contracts `k` modes rather than `m - 1` modes, so
  `(\mathcal{B}\mathcal{A}) x^{m-1}` does not associate as `\mathcal{B}(\mathcal{A} x^{m-1})`. On
  `m = 4` (`k = 2`) and `n = 5` (`1 ≤ m < n`), `lemma41Counterexample` is even-order invertible
  while admitting `0` as a real and complex eigenvalue (`isEvenInvertible_lemma41Counterexample`,
  `isRealEigenvalue_zero_lemma41Counterexample`). The statement holds at order `m = 2`
  (`not_isRealEigenvalue_zero_of_isEvenInvertible_two`,
  `not_isComplexEigenvalue_zero_of_isEvenInvertible_two`) and for all even orders via the
  half-mode contraction `halfContract A x ≠ 0` (`halfContract_ne_zero_of_isEvenInvertible`), which
  suffices to establish Theorem 4.2 (`\label{th4-2}`) unconditionally.
* Section 4, lines 565–572 (`\mathcal{Q}_n`, `arXiv:2202.12792v1`): Under the Section 3
  normalization `\mathcal{L} = (n!)^{-1/2} \sum_{\sigma} (-1)^{\tau(\sigma)} \sigma`, the nonzero
  entries of `\mathcal{Q}_n = \mathcal{L}(e_1 \times \cdots \times e_n)` equal `\pm (n!)^{-1/2}`
  (`stdSAS_apply_of_bijective`), while `\mathcal{L}(A_1 \times \cdots \times A_n) = \det(A)
  \mathcal{Q}_n` (`extWedge_eq_det_smul_stdSAS`) holds with the exact scalar `\det(A)`.
* Section 4, Example 4.5 (`\label{ex4-5}`, lines 611–625, `arXiv:2202.12792v1`): Every
  anti-symmetric tensor in `\mathcal{T}_{3;4}` is separable anti-symmetric
  (`isSeparableAntiSymm_of_isAntiSymmetric_three_four`), corresponding geometrically to
  `\dim \Lambda^3 \mathbb{R}^4 = 4`; in particular, the tensor defined by
  `\label{t1}`–`\label{t4}` admits an explicit exterior wedge factorization (`example45Tensor`).
  Non-separable anti-symmetric third-order tensors appear sharply for `n ≥ 5`, witnessed by
  `nonSeparableAntiSymm35` via the Grassmann–Plücker relation (`plucker_extWedge_three_five`).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2202_12792

/-! ### Section 4.0: Spectral and structural properties of anti-symmetric real tensors -/

section AntiSymmSpectrum

private noncomputable instance invertibleTwoReal : Invertible (2 : ℝ) :=
  invertibleOfNonzero two_ne_zero

/-- Every anti-symmetric real tensor of order `m ≥ 2` has identically zero homogeneous polynomial
form `A.homogForm x = 0`. -/
theorem homogForm_eq_zero_of_isAntiSymmetric {m n : ℕ} (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : IsAntiSymmetric A) (x : Fin n → ℝ) : A.homogForm x = 0 := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, hm⟩
  have hij : i₀ ≠ i₁ := Fin.ne_of_val_ne (by decide : 0 ≠ 1)
  let σ : Equiv.Perm (Fin m) := Equiv.swap i₀ i₁
  let e : (Fin m → Fin n) ≃ (Fin m → Fin n) :=
    ⟨(· ∘ σ), (· ∘ σ.symm), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  have hneg : A.homogForm x = -A.homogForm x := by
    rw [CubicTensor.homogForm_def]
    conv_lhs => rw [← e.sum_comp]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hsign := congrFun ((isAntiSymmetric_iff A).mp hA σ) idx
    rw [permTensor_apply, Equiv.Perm.sign_swap hij] at hsign
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, Pi.neg_apply] at hsign
    have hprod : (∏ k : Fin m, x ((e idx) k)) = ∏ k : Fin m, x (idx k) :=
      Equiv.prod_comp σ (fun k ↦ x (idx k))
    change A (idx ∘ σ) * ∏ k : Fin m, x ((e idx) k) = -(A idx * ∏ k : Fin m, x (idx k))
    rw [hsign, hprod, neg_mul]
  linarith

/-- Every anti-symmetric real tensor of order `m ≥ 3` has identically zero `(m - 1)`-fold vector
contraction `A.vecContract x = 0`. -/
theorem vecContract_eq_zero_of_isAntiSymmetric {m n : ℕ} (hm : 3 ≤ m) {A : CubicTensor m n ℝ}
    (hA : IsAntiSymmetric A) (x : Fin n → ℝ) : A.vecContract x = 0 := by
  have hm0 : 0 < m := by omega
  let i₀ : Fin m := ⟨0, hm0⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, hm⟩
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by decide : 1 ≠ 2)
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by decide : 0 ≠ 1)
  have h02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by decide : 0 ≠ 2)
  let σ : Equiv.Perm (Fin m) := Equiv.swap i₁ i₂
  let e : (Fin m → Fin n) ≃ (Fin m → Fin n) :=
    ⟨(· ∘ σ), (· ∘ σ.symm), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  funext i
  have hneg : A.vecContract x i = -A.vecContract x i := by
    rw [CubicTensor.vecContract_apply_of_pos hm0]
    conv_lhs => rw [← e.sum_comp]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have he0 : e idx i₀ = idx i₀ := by
      change idx (Equiv.swap i₁ i₂ i₀) = idx i₀
      rw [Equiv.swap_apply_of_ne_of_ne h01 h02]
    change (if e idx i₀ = i then A (idx ∘ σ) * ∏ k ∈ Finset.univ.erase i₀, x (e idx k) else 0) =
      -(if idx i₀ = i then A idx * ∏ k ∈ Finset.univ.erase i₀, x (idx k) else 0)
    rw [he0]
    split_ifs with hi
    · have hsign := congrFun ((isAntiSymmetric_iff A).mp hA σ) idx
      rw [permTensor_apply, Equiv.Perm.sign_swap h12] at hsign
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, Pi.neg_apply] at hsign
      have hprod : (∏ k ∈ Finset.univ.erase i₀, x (idx (σ k))) =
          ∏ k ∈ Finset.univ.erase i₀, x (idx k) := by
        refine Finset.prod_bij (fun k _ ↦ σ k)
          (fun k hk ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hk).1 <|
            σ.injective (h.trans (Equiv.swap_apply_of_ne_of_ne h01 h02).symm), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun k hk ↦ ⟨σ k, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hk).1 <| by
            have := congrArg σ h
            rwa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne h01 h02] at this,
            Finset.mem_univ _⟩, Equiv.swap_apply_self i₁ i₂ k⟩)
          (fun _ _ ↦ rfl)
      change A (idx ∘ σ) * ∏ k ∈ Finset.univ.erase i₀, x (idx (σ k)) = _
      rw [hsign, hprod, neg_mul]
    · ring
  rw [Pi.zero_apply]
  linarith

/-- Every real eigenvalue of an anti-symmetric real tensor of order `m ≥ 2` is equal to `0`. -/
theorem eq_zero_of_isRealEigenvalue_of_isAntiSymmetric {m n : ℕ} (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hA : IsAntiSymmetric A) {lam : ℝ}
    (hlam : IsRealEigenvalue A lam) : lam = 0 := by
  rcases (isRealEigenvalue_iff A lam).mp hlam with ⟨u, hu_pair⟩
  rcases (isRealEigenpair_iff A lam u).mp hu_pair with ⟨hu_ne, hvec⟩
  have hm0 : 0 < m := by omega
  have ⟨i₀, hi₀⟩ : ∃ i : Fin n, u i ≠ 0 := by
    by_contra hall; push Not at hall; exact hu_ne (funext hall)
  by_cases hm3 : 3 ≤ m
  · rw [vecContract_eq_zero_of_isAntiSymmetric hm3 hA u] at hvec
    have hi := congrFun hvec.symm i₀
    rw [Pi.smul_apply, smul_eq_mul, CubicTensor.powVec_apply, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_right (pow_ne_zero (m - 1) hi₀)
  · have hm2 : m = 2 := by omega
    subst hm2
    have hdot := congrArg (u ⬝ᵥ ·) hvec
    rw [CubicTensor.dotProduct_vecContract hm0, homogForm_eq_zero_of_isAntiSymmetric (le_refl 2) hA,
      dotProduct_smul, CubicTensor.powVec_one_exp, smul_eq_mul] at hdot
    have hpos : 0 < u ⬝ᵥ u := by
      rw [show u ⬝ᵥ u = ∑ i : Fin n, u i ^ 2 by simp [dotProduct, sq]]
      exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (u j))
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    exact (mul_eq_zero.mp hdot.symm).resolve_right hpos.ne'

/-- A real cubic tensor of order `m ≥ 2` that is simultaneously symmetric and anti-symmetric must
be the zero tensor. -/
theorem eq_zero_of_isSymmetric_of_isAntiSymmetric {m n : ℕ} (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hSym : A.IsSymmetric) (hAnti : IsAntiSymmetric A) : A = 0 := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, hm⟩
  have hij : i₀ ≠ i₁ := Fin.ne_of_val_ne (by decide : 0 ≠ 1)
  let σ : Equiv.Perm (Fin m) := Equiv.swap i₀ i₁
  funext idx
  have hs : A (idx ∘ σ) = A idx := (CubicTensor.isSymmetric_iff A).mp hSym σ idx
  have ha := congrFun ((isAntiSymmetric_iff A).mp hAnti σ) idx
  rw [permTensor_apply, hs, Equiv.Perm.sign_swap hij] at ha
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, Pi.neg_apply] at ha
  change A idx = 0
  linarith

end AntiSymmSpectrum

/-! ### Section 4.1: Counterexample and sharp repaired forms for Lemma 4.1 -/

section Lemma41

/-- Explicit invertible order-4, dimension-5 real cubic tensor (`k = 2`, `n = 5`, so
`1 ≤ 2 * 2 < 5`) whose Normal Square matrix is the `25 × 25` permutation matrix swapping the
multi-indices `![0, 0]` and `![0, 1]`. -/
def lemma41Counterexample : CubicTensor 4 5 ℝ :=
  nsFold ((1 : Matrix (Fin (5 ^ 2)) (Fin (5 ^ 2)) ℝ).submatrix
    (Equiv.swap (lexEquiv 2 5 ![0, 0]) (lexEquiv 2 5 ![0, 1])) id)

/-- Definitional expansion of `lemma41Counterexample`. -/
theorem lemma41Counterexample_def :
    lemma41Counterexample =
      nsFold ((1 : Matrix (Fin (5 ^ 2)) (Fin (5 ^ 2)) ℝ).submatrix
        (Equiv.swap (lexEquiv 2 5 ![0, 0]) (lexEquiv 2 5 ![0, 1])) id) := by rfl

/-- The order-4, dimension-5 tensor `lemma41Counterexample` is even-order invertible (`k = 2`). -/
theorem isEvenInvertible_lemma41Counterexample :
    IsEvenInvertible (k := 2) lemma41Counterexample := by
  let σ : Equiv.Perm (Fin (5 ^ 2)) := Equiv.swap (lexEquiv 2 5 ![0, 0]) (lexEquiv 2 5 ![0, 1])
  let P : Matrix (Fin (5 ^ 2)) (Fin (5 ^ 2)) ℝ :=
    (1 : Matrix (Fin (5 ^ 2)) (Fin (5 ^ 2)) ℝ).submatrix σ id
  have hP2 : P * P = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Equiv.swap_apply_self]
  rw [isEvenInvertible_iff]
  refine ⟨lemma41Counterexample, ?_⟩
  rw [isEvenInverse_iff_nsUnfold_mul_eq_one, lemma41Counterexample_def, nsUnfold_nsFold]
  exact ⟨hP2, hP2⟩

/-- For `lemma41Counterexample`, `(0, e_0)` with `e_0 = Pi.single 0 1` is a real eigenpair. -/
theorem isRealEigenpair_zero_lemma41Counterexample :
    IsRealEigenpair lemma41Counterexample 0 (Pi.single 0 1) := by
  let e₀ : Fin 5 → ℝ := Pi.single 0 1
  have he₀ : e₀ ≠ 0 := fun h0 ↦ one_ne_zero (α := ℝ) (by simpa [e₀] using congrFun h0 (0 : Fin 5))
  rw [isRealEigenpair_iff]
  refine ⟨he₀, ?_⟩
  rw [zero_smul]
  funext i
  rw [CubicTensor.vecContract_apply_of_pos (by decide : 0 < 4)]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  split_ifs with hi
  · by_cases hall : idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 0
    · rcases hall with ⟨h1, h2, h3⟩
      have hfst : fstEvenIdx (k := 2) idx = ![idx 0, 0] := by
        funext r; rw [fstEvenIdx_def]; fin_cases r
        · rfl
        · simpa using h1
      have hsnd : sndEvenIdx (k := 2) idx = ![0, 0] := by
        funext r; rw [sndEvenIdx_def]; fin_cases r
        · simpa using h2
        · simpa using h3
      have hval0 : lemma41Counterexample idx = 0 := by
        rw [lemma41Counterexample_def, nsFold_apply (k := 2), hfst, hsnd]
        simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, ite_eq_right_iff]
        intro hswap
        let σ := Equiv.swap (lexEquiv 2 5 ![0, 0]) (lexEquiv 2 5 ![0, 1])
        have hinv := congrArg σ hswap
        change σ (σ (lexEquiv 2 5 ![idx 0, 0])) = σ (lexEquiv 2 5 ![0, 0]) at hinv
        rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at hinv
        have hpair := (lexEquiv 2 5).injective hinv
        have h01 := congrFun hpair (1 : Fin 2)
        simp at h01
      rw [hval0, zero_mul]
    · have ⟨r, hr_mem, hr_ne⟩ : ∃ r ∈ Finset.univ.erase (⟨0, by decide⟩ : Fin 4), idx r ≠ 0 := by
        by_contra hnone; push Not at hnone
        exact hall ⟨hnone 1 (by decide), hnone 2 (by decide), hnone 3 (by decide)⟩
      rw [Finset.prod_eq_zero hr_mem (by simp [hr_ne]), mul_zero]
  · rfl

/-- Zero is a real eigenvalue of the invertible order-4 tensor `lemma41Counterexample`. -/
theorem isRealEigenvalue_zero_lemma41Counterexample :
    IsRealEigenvalue lemma41Counterexample 0 :=
  (isRealEigenvalue_iff _ _).mpr ⟨Pi.single 0 1, isRealEigenpair_zero_lemma41Counterexample⟩

/-- Zero is a complex eigenvalue of the invertible order-4 tensor `lemma41Counterexample`. -/
theorem isComplexEigenvalue_zero_lemma41Counterexample :
    IsComplexEigenvalue lemma41Counterexample 0 := by
  simpa using isRealEigenvalue_zero_lemma41Counterexample.isComplexEigenvalue

private lemma halfContract_ne_zero_of_isEvenInvertible_commSemiring {k n : ℕ} {R : Type*}
    [CommSemiring R] [NoZeroDivisors R] {A : CubicTensor (2 * k) n R} (hA : IsEvenInvertible A)
    {x : Fin n → R} (hx : x ≠ 0) : halfContract A x ≠ 0 := by
  intro h0
  rcases (isEvenInvertible_iff A).mp hA with ⟨B, hB⟩
  rcases (isEvenInverse_iff A B).mp hB with ⟨hBA, _⟩
  rw [halfContract_eq_evenVecAct] at h0
  have hact := congrArg (evenVecAct B) h0
  rw [← evenVecAct_evenProd, hBA, evenVecAct_evenIdentity, evenVecAct_zero_right] at hact
  have ⟨i₀, hi₀⟩ : ∃ i : Fin n, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  have hpow := congrFun hact (fun _ : Fin k ↦ i₀)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.zero_apply] at hpow
  exact pow_ne_zero k hi₀ hpow

/-- For any even-order invertible real cubic tensor `A : CubicTensor (2 * k) n ℝ` and nonzero
vector `x : Fin n → ℝ`, the half-mode contraction `halfContract A x` is nonzero. -/
theorem halfContract_ne_zero_of_isEvenInvertible {k n : ℕ} {A : CubicTensor (2 * k) n ℝ}
    (hA : IsEvenInvertible A) {x : Fin n → ℝ} (hx : x ≠ 0) : halfContract A x ≠ 0 :=
  halfContract_ne_zero_of_isEvenInvertible_commSemiring hA hx

private lemma isEvenInvertible_toComplex {k n : ℕ} {A : CubicTensor (2 * k) n ℝ}
    (hA : IsEvenInvertible A) : IsEvenInvertible A.toComplex := by
  rcases (isEvenInvertible_iff A).mp hA with ⟨B, hB⟩
  rcases (isEvenInverse_iff A B).mp hB with ⟨hBA, hAB⟩
  have hprod (C D : CubicTensor (2 * k) n ℝ) :
      evenProd C.toComplex D.toComplex = (evenProd C D).toComplex := by
    funext idx
    simp only [evenProd_apply, CubicTensor.toComplex_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hid : (evenIdentity k n : CubicTensor (2 * k) n ℝ).toComplex = evenIdentity k n := by
    funext idx
    simp only [CubicTensor.toComplex_apply, evenIdentity_apply]
    split_ifs <;> simp
  rw [isEvenInvertible_iff]
  exact ⟨B.toComplex, (isEvenInverse_iff _ _).mpr
    ⟨by rw [hprod, hBA, hid], by rw [hprod, hAB, hid]⟩⟩

/-- For an order-2 even-invertible real tensor `A : CubicTensor 2 n ℝ` (`k = 1`), `0` is not a
complex eigenvalue of `A`. -/
theorem not_isComplexEigenvalue_zero_of_isEvenInvertible_two {n : ℕ} {A : CubicTensor 2 n ℝ}
    (hA : IsEvenInvertible (k := 1) A) : ¬ IsComplexEigenvalue A 0 := by
  intro h0
  rcases (isComplexEigenvalue_iff A 0).mp h0 with ⟨u, hu_pair⟩
  rcases (isComplexEigenpair_iff A 0 u).mp hu_pair with ⟨hu_ne, hvec⟩
  rw [zero_smul] at hvec
  have hhalf : halfContract (k := 1) A.toComplex u = 0 := by
    funext v
    have hv_eq : v = fun _ : Fin 1 ↦ v 0 := funext fun r ↦ by fin_cases r; rfl
    have hi := congrFun hvec (v 0)
    rw [Pi.zero_apply, vecContract_eq_from_halfContract (k := 1) (by decide : 0 < 1)
      A.toComplex u (v 0), Finset.sum_eq_single (fun _ : Fin 1 ↦ v 0)] at hi
    · have hempty : Finset.univ.erase (⟨0, by decide⟩ : Fin 1) = ∅ := by decide
      simp only [↓reduceIte, hempty, Finset.prod_empty, mul_one] at hi
      rw [hv_eq, Pi.zero_apply]
      exact hi
    · intro w _ hwne
      have hne : w 0 ≠ v 0 := fun heq ↦ hwne (funext fun r ↦ by fin_cases r; exact heq)
      simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  exact halfContract_ne_zero_of_isEvenInvertible_commSemiring (isEvenInvertible_toComplex hA)
    hu_ne hhalf

/-- For an order-2 even-invertible real tensor `A : CubicTensor 2 n ℝ` (`k = 1`), `0` is not a
real eigenvalue of `A`. -/
theorem not_isRealEigenvalue_zero_of_isEvenInvertible_two {n : ℕ} {A : CubicTensor 2 n ℝ}
    (hA : IsEvenInvertible (k := 1) A) : ¬ IsRealEigenvalue A 0 := fun h0 ↦
  not_isComplexEigenvalue_zero_of_isEvenInvertible_two hA (by simpa using h0.isComplexEigenvalue)

end Lemma41

/-! ### Section 4.2: Non-invertibility of separable even-order tensors with `m < n` (Theorem 4.2) -/

section Theorem42

private lemma exists_ne_zero_forall_dotProduct_eq_zero {m n : ℕ} (hmn : m < n)
    (v : Fin m → Fin n → ℝ) : ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ r : Fin m, v r ⬝ᵥ x = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := (Matrix.of v).mulVecLin
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hdom : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  have hcod : Module.finrank ℝ (Fin m → ℝ) = m := Module.finrank_fin_fun ℝ
  have hrle : Module.finrank ℝ (LinearMap.range L) ≤ m :=
    (Submodule.finrank_le (LinearMap.range L)).trans_eq hcod
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  have ⟨x, hx_ker, hx_ne⟩ : ∃ x : Fin n → ℝ, x ∈ LinearMap.ker L ∧ x ≠ 0 := by
    by_contra! hall
    refine hker_ne (le_antisymm (fun x hx ↦ ?_) bot_le)
    rw [Submodule.mem_bot]
    exact hall x hx
  refine ⟨x, hx_ne, fun r ↦ ?_⟩
  have hr := congrFun (LinearMap.mem_ker.mp hx_ker) r
  simpa [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hr

private lemma halfContract_outerProd {k n : ℕ} (w : Fin (2 * k) → Fin n → ℝ) (x : Fin n → ℝ)
    (u : Fin k → Fin n) :
    halfContract (outerProd w) x u =
      (∏ r : Fin k, w ⟨r.val, by omega⟩ (u r)) *
        ∏ r : Fin k, (w ⟨k + r.val, by omega⟩ ⬝ᵥ x) := by
  rw [halfContract_apply]
  let e : Fin k ⊕ Fin k ≃ Fin (2 * k) := finSumFinEquiv.trans (finCongr (Nat.two_mul k).symm)
  have hsplit (a : Fin k → Fin n) :
      outerProd w (joinEvenIdx u a) * ∏ r : Fin k, x (a r) =
        (∏ r : Fin k, w ⟨r.val, by omega⟩ (u r)) *
          ∏ r : Fin k, (w ⟨k + r.val, by omega⟩ (a r) * x (a r)) := by
    rw [outerProd_apply, ← Equiv.prod_comp e, Fintype.prod_sum_type, mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      have he : e (Sum.inl r) = ⟨r.val, by omega⟩ := by
        ext; simp [e, finSumFinEquiv_apply_left]
      rw [he, joinEvenIdx_def]
      simp [r.isLt]
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      have he : e (Sum.inr r) = ⟨k + r.val, by omega⟩ := by
        ext; simp [e, finSumFinEquiv_apply_right, Nat.add_comm]
      have hnot : ¬ (k + r.val < k) := by omega
      rw [he, joinEvenIdx_def]
      simp only [hnot, ↓reduceDIte]
      congr 2; ext; simp
  simp_rw [hsplit, ← Finset.mul_sum]
  congr 1
  rw [show (∏ r : Fin k, (w ⟨k + r.val, by omega⟩ ⬝ᵥ x)) =
      ∏ r : Fin k, ∑ i : Fin n, w ⟨k + r.val, by omega⟩ i * x i by rfl]
  simpa [Fintype.piFinset_univ] using
    (Fintype.prod_sum fun (r : Fin k) (i : Fin n) ↦ w ⟨k + r.val, by omega⟩ i * x i).symm

private lemma halfContract_smul_left {k n : ℕ} (c : ℝ) (A : CubicTensor (2 * k) n ℝ)
    (x : Fin n → ℝ) : halfContract (c • A) x = c • halfContract A x := by
  funext u; simp [halfContract_apply, mul_assoc, Finset.mul_sum]

private lemma halfContract_zsmul_left {k n : ℕ} (z : ℤ) (A : CubicTensor (2 * k) n ℝ)
    (x : Fin n → ℝ) : halfContract (z • A) x = z • halfContract A x := by
  funext u; simp [halfContract_apply, zsmul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma halfContract_sum_left {ι : Type*} {k n : ℕ} (s : Finset ι)
    (f : ι → CubicTensor (2 * k) n ℝ) (x : Fin n → ℝ) :
    halfContract (∑ i ∈ s, f i) x = ∑ i ∈ s, halfContract (f i) x := by
  funext u
  simp only [halfContract_apply, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Every separable symmetric even-order real tensor of order `2 * k` (`1 ≤ k`) in dimension
`n > 2 * k` is not even-order invertible. -/
theorem not_isEvenInvertible_of_isSeparableSymm {k n : ℕ} (hk : 1 ≤ k) (hmn : 2 * k < n)
    {A : CubicTensor (2 * k) n ℝ} (hA : IsSeparableSymm A) : ¬ IsEvenInvertible A := by
  rcases (isSeparableSymm_iff A).mp hA with ⟨v, rfl⟩
  obtain ⟨x, hx_ne, hdot⟩ := exists_ne_zero_forall_dotProduct_eq_zero hmn v
  intro hInv
  refine halfContract_ne_zero_of_isEvenInvertible hInv hx_ne ?_
  rw [symmWedge_eq_sum_perm, halfContract_smul_left, halfContract_sum_left]
  have hterm (σ : Equiv.Perm (Fin (2 * k))) :
      halfContract (outerProd (fun r ↦ v (σ r))) x = 0 := by
    funext u
    rw [halfContract_outerProd]
    have h0 : ∏ r : Fin k, (v (σ ⟨k + r.val, by omega⟩) ⬝ᵥ x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) (hdot _)
    rw [h0, mul_zero]; rfl
  simp [hterm]

/-- Every separable anti-symmetric even-order real tensor of order `2 * k` (`1 ≤ k`) in dimension
`n > 2 * k` is not even-order invertible. -/
theorem not_isEvenInvertible_of_isSeparableAntiSymm {k n : ℕ} (hk : 1 ≤ k) (hmn : 2 * k < n)
    {A : CubicTensor (2 * k) n ℝ} (hA : IsSeparableAntiSymm A) : ¬ IsEvenInvertible A := by
  rcases (isSeparableAntiSymm_iff A).mp hA with ⟨v, rfl⟩
  obtain ⟨x, hx_ne, hdot⟩ := exists_ne_zero_forall_dotProduct_eq_zero hmn v
  intro hInv
  refine halfContract_ne_zero_of_isEvenInvertible hInv hx_ne ?_
  rw [extWedge_eq_sum_perm, halfContract_smul_left, halfContract_sum_left]
  have hterm (σ : Equiv.Perm (Fin (2 * k))) :
      halfContract ((Equiv.Perm.sign σ : ℤ) • outerProd (fun r ↦ v (σ r))) x = 0 := by
    rw [halfContract_zsmul_left]
    have h0 : halfContract (outerProd (fun r ↦ v (σ r))) x = 0 := by
      funext u
      rw [halfContract_outerProd]
      have hp0 : ∏ r : Fin k, (v (σ ⟨k + r.val, by omega⟩) ⬝ᵥ x) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) (hdot _)
      rw [hp0, mul_zero]; rfl
    rw [h0, smul_zero]
  simp_rw [hterm, Finset.sum_const_zero, smul_zero]

/-- Every separable even-order real tensor of order `2 * k` (`1 ≤ k`) in dimension `n > 2 * k` is
not even-order invertible. -/
theorem not_isEvenInvertible_of_isSeparable {k n : ℕ} (hk : 1 ≤ k) (hmn : 2 * k < n)
    {A : CubicTensor (2 * k) n ℝ} (hA : IsSeparable A) : ¬ IsEvenInvertible A := by
  rcases (isSeparable_iff A).mp hA with hSym | hAnti
  · exact not_isEvenInvertible_of_isSeparableSymm hk hmn hSym
  · exact not_isEvenInvertible_of_isSeparableAntiSymm hk hmn hAnti

private lemma vecContract_sum_left {ι : Type*} {m n : ℕ} (s : Finset ι)
    (f : ι → CubicTensor m n ℝ) (x : Fin n → ℝ) :
    (∑ j ∈ s, f j).vecContract x = ∑ j ∈ s, (f j).vecContract x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, CubicTensor.vecContract_add, ih, Finset.sum_insert ha]

/-- Every separable real tensor of order `m ≥ 2` in dimension `n > m` admits `0` as a real
eigenvalue along any nonzero vector orthogonal to its generating factors. -/
theorem isRealEigenvalue_zero_of_isSeparable {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    {A : CubicTensor m n ℝ} (hA : IsSeparable A) : IsRealEigenvalue A 0 := by
  have hm0 : 0 < m := by omega
  rcases (isSeparable_iff A).mp hA with hSym | hAnti
  · rcases (isSeparableSymm_iff A).mp hSym with ⟨v, rfl⟩
    obtain ⟨x, hx_ne, hdot⟩ := exists_ne_zero_forall_dotProduct_eq_zero hmn v
    rw [isRealEigenvalue_iff]
    refine ⟨x, (isRealEigenpair_iff _ _ _).mpr ⟨hx_ne, ?_⟩⟩
    rw [zero_smul, symmWedge_eq_sum_perm, CubicTensor.vecContract_smul_left, vecContract_sum_left]
    have hterm (σ : Equiv.Perm (Fin m)) : (outerProd (fun r ↦ v (σ r))).vecContract x = 0 := by
      rw [vecContract_outerProd hm0]
      have hp0 : ∏ k ∈ Finset.univ.erase ⟨0, hm0⟩, (v (σ k) ⬝ᵥ x) = 0 :=
        Finset.prod_eq_zero
          (Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by decide : 1 ≠ 0), Finset.mem_univ ⟨1, hm⟩⟩)
          (hdot _)
      rw [hp0, zero_smul]
    simp_rw [hterm, Finset.sum_const_zero, smul_zero]
  · rcases (isSeparableAntiSymm_iff A).mp hAnti with ⟨v, rfl⟩
    obtain ⟨x, hx_ne, hdot⟩ := exists_ne_zero_forall_dotProduct_eq_zero hmn v
    rw [isRealEigenvalue_iff]
    refine ⟨x, (isRealEigenpair_iff _ _ _).mpr ⟨hx_ne, ?_⟩⟩
    rw [zero_smul, extWedge_eq_sum_perm, CubicTensor.vecContract_smul_left, vecContract_sum_left]
    have hterm (σ : Equiv.Perm (Fin m)) :
        ((Equiv.Perm.sign σ : ℤ) • outerProd (fun r ↦ v (σ r))).vecContract x = 0 := by
      rw [show ((Equiv.Perm.sign σ : ℤ) • outerProd (fun r ↦ v (σ r))) =
          (((Equiv.Perm.sign σ : ℤ) : ℝ) • outerProd (fun r ↦ v (σ r))) by
            funext idx; simp [zsmul_eq_mul],
        CubicTensor.vecContract_smul_left, vecContract_outerProd hm0]
      have hp0 : ∏ k ∈ Finset.univ.erase ⟨0, hm0⟩, (v (σ k) ⬝ᵥ x) = 0 :=
        Finset.prod_eq_zero
          (Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by decide : 1 ≠ 0), Finset.mem_univ ⟨1, hm⟩⟩)
          (hdot _)
      rw [hp0, zero_smul, smul_zero]
    simp_rw [hterm, Finset.sum_const_zero, smul_zero]

end Theorem42

/-! ### Section 4.3: Standard SAS tensor `\mathcal{Q}_n` and determinant scaling (Theorem 4.3) -/

section Theorem43

/-- The standard separable anti-symmetric (SSAS) tensor `\mathcal{Q}_n = e_0 ∧ ⋯ ∧ e_{n-1}` in
`CubicTensor n n ℝ`, formed by taking the exterior wedge product of the standard basis vectors of
`ℝ^n`. -/
noncomputable def stdSAS (n : ℕ) : CubicTensor n n ℝ :=
  extWedge (fun j : Fin n ↦ Pi.single j (1 : ℝ))

/-- Definitional expansion of `stdSAS`. -/
theorem stdSAS_def (n : ℕ) :
    stdSAS n = extWedge (fun j : Fin n ↦ Pi.single j (1 : ℝ)) := by rfl

/-- `stdSAS n` is a separable anti-symmetric tensor for every `n : ℕ`. -/
theorem isSeparableAntiSymm_stdSAS (n : ℕ) : IsSeparableAntiSymm (stdSAS n) :=
  (isSeparableAntiSymm_iff _).mpr ⟨_, rfl⟩

/-- `stdSAS n` is an anti-symmetric tensor for every `n : ℕ`. -/
theorem isAntiSymmetric_stdSAS (n : ℕ) : IsAntiSymmetric (stdSAS n) :=
  isAntiSymmetric_extWedge _

/-- On any bijective multi-index `idx : Fin n → Fin n` (a permutation of `Fin n`), `stdSAS n idx`
equals `(Real.sqrt n.factorial)⁻¹` times the permutation sign of `idx`. -/
theorem stdSAS_apply_of_bijective {n : ℕ} {idx : Fin n → Fin n} (h : Function.Bijective idx) :
    stdSAS n idx = (Real.sqrt n.factorial)⁻¹ * (Equiv.Perm.sign (Equiv.ofBijective idx h) : ℤ) := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective idx h
  rw [stdSAS_def, extWedge_apply_eq_det, Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  rw [Matrix.det_apply, Finset.sum_eq_single σ]
  · have hprod : (∏ i : Fin n, (Matrix.of fun k j ↦
        (Pi.single k (1 : ℝ) : Fin n → ℝ) (idx j)) (σ i) i) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        have hσ : σ i = idx i := rfl
        simp [hσ]
    rw [hprod, Units.smul_def, zsmul_eq_mul, mul_one]
  · intro τ _ hne
    have ⟨i, hi⟩ : ∃ i : Fin n, τ i ≠ σ i := by
      by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
    have h0 : (∏ j : Fin n, (Matrix.of fun k l ↦
        (Pi.single k (1 : ℝ) : Fin n → ℝ) (idx l)) (τ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        have hσ : σ i = idx i := rfl
        simp [← hσ, Pi.single_eq_of_ne hi.symm])
    rw [h0, smul_zero]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- On any non-bijective multi-index `idx : Fin n → Fin n`, `stdSAS n idx = 0`. -/
theorem stdSAS_apply_of_not_bijective {n : ℕ} {idx : Fin n → Fin n}
    (h : ¬ Function.Bijective idx) : stdSAS n idx = 0 := by
  have hninj : ¬ Function.Injective idx := fun hinj ↦ h (Finite.injective_iff_bijective.mp hinj)
  rw [Function.Injective] at hninj
  push Not at hninj
  rcases hninj with ⟨i, j, heq, hij⟩
  exact (isAntiSymmetric_stdSAS n).apply_eq_zero_of_eq hij heq

/-- The support of `stdSAS n` has cardinality `n!`. -/
theorem card_support_stdSAS (n : ℕ) :
    (Finset.univ.filter fun idx : Fin n → Fin n ↦ stdSAS n idx ≠ 0).card = n.factorial := by
  have hiff (idx : Fin n → Fin n) : stdSAS n idx ≠ 0 ↔ Function.Bijective idx := by
    by_cases hbij : Function.Bijective idx
    · refine ⟨fun _ ↦ hbij, fun _ ↦ ?_⟩
      rw [stdSAS_apply_of_bijective hbij]
      have hsqrt : (Real.sqrt n.factorial)⁻¹ ≠ 0 :=
        inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))
      have hsign : ((Equiv.Perm.sign (Equiv.ofBijective idx hbij) : ℤ) : ℝ) ≠ 0 :=
        Int.cast_ne_zero.mpr (Units.ne_zero _)
      exact mul_ne_zero hsqrt hsign
    · exact ⟨fun hne ↦ absurd (stdSAS_apply_of_not_bijective hbij) hne, fun h ↦ absurd h hbij⟩
  simp_rw [hiff]
  refine (Finset.card_bij (fun (σ : Equiv.Perm (Fin n)) _ ↦ (σ : Fin n → Fin n))
    (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
    (fun _ _ _ _ h ↦ Equiv.coe_fn_injective h)
    (fun idx hidx ↦ ⟨Equiv.ofBijective idx (Finset.mem_filter.mp hidx).2,
      Finset.mem_univ _, rfl⟩)).symm.trans ?_
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Exact determinant scaling formula for `n` vectors in `ℝ^n`:
`extWedge v = (Matrix.of fun i j ↦ v j i).det • stdSAS n`. -/
theorem extWedge_eq_det_smul_stdSAS {n : ℕ} (v : Fin n → Fin n → ℝ) :
    extWedge v = (Matrix.of fun i j ↦ v j i).det • stdSAS n := by
  funext idx
  rw [Pi.smul_apply, smul_eq_mul, stdSAS_def, extWedge_apply_eq_det, extWedge_apply_eq_det]
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k i ↦ v k i
  let E : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (Pi.single i (1 : ℝ) : Fin n → ℝ) (idx j)
  have hmul : (Matrix.of fun k j ↦ v k (idx j)) = V * E := by
    ext k j
    simp only [Matrix.of_apply, Matrix.mul_apply, V, E, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hVt : (Matrix.of fun i j ↦ v j i) = Vᵀ := by ext i j; rfl
  rw [hmul, Matrix.det_mul, hVt, Matrix.det_transpose]
  ring

/-- Every separable anti-symmetric tensor `A : CubicTensor n n ℝ` is a scalar multiple of the
standard separable anti-symmetric tensor `stdSAS n`. -/
theorem exists_eq_smul_stdSAS_of_isSeparableAntiSymm {n : ℕ} {A : CubicTensor n n ℝ}
    (hA : IsSeparableAntiSymm A) : ∃ lam : ℝ, A = lam • stdSAS n := by
  rcases (isSeparableAntiSymm_iff A).mp hA with ⟨v, rfl⟩
  exact ⟨(Matrix.of fun i j ↦ v j i).det, extWedge_eq_det_smul_stdSAS v⟩

end Theorem43

/-! ### Section 4.4: Separability of `n × ⋯ × n` and `3 × 3 × 3` anti-symmetric tensors -/

section Theorem44

/-- Every anti-symmetric tensor `A : CubicTensor n n ℝ` equals
`(Real.sqrt n.factorial * A id) • stdSAS n`. -/
theorem eq_smul_stdSAS_of_isAntiSymmetric {n : ℕ} {A : CubicTensor n n ℝ}
    (hA : IsAntiSymmetric A) : A = (Real.sqrt n.factorial * A id) • stdSAS n := by
  funext idx
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hbij : Function.Bijective idx
  · let σ : Equiv.Perm (Fin n) := Equiv.ofBijective idx hbij
    have hidx : idx = id ∘ σ := rfl
    have hperm := congrFun ((isAntiSymmetric_iff A).mp hA σ) id
    rw [permTensor_apply, ← hidx, Pi.smul_apply, zsmul_eq_mul] at hperm
    rw [stdSAS_apply_of_bijective hbij, hperm]
    have hsqrt : Real.sqrt n.factorial ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
    calc ((Equiv.Perm.sign σ : ℤ) : ℝ) * A id
        = (Real.sqrt n.factorial * (Real.sqrt n.factorial)⁻¹) *
            (((Equiv.Perm.sign σ : ℤ) : ℝ) * A id) := by
            rw [mul_inv_cancel₀ hsqrt, one_mul]
      _ = Real.sqrt n.factorial * A id *
            ((Real.sqrt n.factorial)⁻¹ * ↑(Equiv.Perm.sign σ : ℤ)) := by ring
  · rw [stdSAS_apply_of_not_bijective hbij, mul_zero]
    have hninj : ¬ Function.Injective idx :=
      fun hinj ↦ hbij (Finite.injective_iff_bijective.mp hinj)
    rw [Function.Injective] at hninj
    push Not at hninj
    rcases hninj with ⟨i, j, heq, hij⟩
    exact hA.apply_eq_zero_of_eq hij heq

/-- For every `n ≥ 1`, every anti-symmetric tensor `A : CubicTensor n n ℝ` is separable
anti-symmetric. -/
theorem isSeparableAntiSymm_of_isAntiSymmetric_sq {n : ℕ} (hn : 1 ≤ n) {A : CubicTensor n n ℝ}
    (hA : IsAntiSymmetric A) : IsSeparableAntiSymm A := by
  let e : Fin n → Fin n → ℝ := fun j ↦ Pi.single j (1 : ℝ)
  let j₀ : Fin n := ⟨0, hn⟩
  let c : ℝ := Real.sqrt n.factorial * A id
  rw [isSeparableAntiSymm_iff]
  refine ⟨Function.update e j₀ (c • e j₀), ?_⟩
  rw [extWedge_update_smul, Function.update_eq_self, ← stdSAS_def]
  exact eq_smul_stdSAS_of_isAntiSymmetric hA

/-- Every anti-symmetric `3 × 3 × 3` real tensor is separable anti-symmetric. -/
theorem isSeparableAntiSymm_of_isAntiSymmetric_three {A : CubicTensor 3 3 ℝ}
    (hA : IsAntiSymmetric A) : IsSeparableAntiSymm A :=
  isSeparableAntiSymm_of_isAntiSymmetric_sq (by decide : 1 ≤ 3) hA

/-- Every anti-symmetric `3 × 3 × 3` real tensor is separable. -/
theorem isSeparable_of_isAntiSymmetric_three {A : CubicTensor 3 3 ℝ}
    (hA : IsAntiSymmetric A) : IsSeparable A :=
  (isSeparable_iff A).mpr (Or.inr (isSeparableAntiSymm_of_isAntiSymmetric_three hA))

end Theorem44

/-! ### Section 4.5: Separability in `T_{3;4}` vs. Plücker non-separability in `T_{3;5}` -/

section Example45

private lemma eq_of_isAntiSymmetric_of_strictMono_eq {m n : ℕ} {A B : CubicTensor m n ℝ}
    (hA : IsAntiSymmetric A) (hB : IsAntiSymmetric B)
    (hstrict : ∀ idx : Fin m → Fin n, StrictMono idx → A idx = B idx) : A = B := by
  funext idx
  by_cases hinj : Function.Injective idx
  · let s : Finset (Fin n) := Finset.univ.image idx
    have hs_card : s.card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let iso : Fin m ≃o s := s.orderIsoOfFin hs_card
    let idxS : Fin m → s := fun k ↦ ⟨idx k, Finset.mem_image_of_mem idx (Finset.mem_univ k)⟩
    have hinjS : Function.Injective idxS := fun a b h ↦ hinj (congrArg Subtype.val h)
    have hbijS : Function.Bijective idxS :=
      (Fintype.bijective_iff_injective_and_card idxS).mpr
        ⟨hinjS, by rw [Fintype.card_fin, Fintype.card_coe, hs_card]⟩
    let eS : Fin m ≃ s := Equiv.ofBijective idxS hbijS
    let σ : Equiv.Perm (Fin m) := iso.toEquiv.trans eS.symm
    let μ : Fin m → Fin n := idx ∘ σ
    have hμ_val (k : Fin m) : μ k = (iso k).val := by
      have he : idxS (σ k) = iso k := eS.apply_symm_apply (iso k)
      exact congrArg Subtype.val he
    have hmono : StrictMono μ := fun a b hab ↦ by
      rw [hμ_val a, hμ_val b]
      exact iso.strictMono hab
    have hidx_eq : idx = μ ∘ σ.symm := funext fun k ↦ by simp [μ]
    have hAs := congrFun ((isAntiSymmetric_iff A).mp hA σ.symm) μ
    have hBs := congrFun ((isAntiSymmetric_iff B).mp hB σ.symm) μ
    rw [permTensor_apply, ← hidx_eq] at hAs hBs
    rw [hAs, hBs, Pi.smul_apply, Pi.smul_apply, hstrict μ hmono]
  · rw [Function.Injective] at hinj
    push Not at hinj
    rcases hinj with ⟨i, j, heq, hij⟩
    rw [hA.apply_eq_zero_of_eq hij heq, hB.apply_eq_zero_of_eq hij heq]

private lemma strictMono_fin3_fin4_cases {idx : Fin 3 → Fin 4} (h : StrictMono idx) :
    idx = ![0, 1, 2] ∨ idx = ![0, 1, 3] ∨ idx = ![0, 2, 3] ∨ idx = ![1, 2, 3] := by
  have h01 : (idx 0).val < (idx 1).val := h (by decide : (0 : Fin 3) < 1)
  have h12 : (idx 1).val < (idx 2).val := h (by decide : (1 : Fin 3) < 2)
  have h2 : (idx 2).val < 4 := (idx 2).isLt
  have hcases :
      ((idx 0).val = 0 ∧ (idx 1).val = 1 ∧ (idx 2).val = 2) ∨
      ((idx 0).val = 0 ∧ (idx 1).val = 1 ∧ (idx 2).val = 3) ∨
      ((idx 0).val = 0 ∧ (idx 1).val = 2 ∧ (idx 2).val = 3) ∨
      ((idx 0).val = 1 ∧ (idx 1).val = 2 ∧ (idx 2).val = 3) := by omega
  rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · exact Or.inl (funext fun k ↦ by fin_cases k <;> ext <;> simp [ha, hb, hc])
  · exact Or.inr (Or.inl (funext fun k ↦ by fin_cases k <;> ext <;> simp [ha, hb, hc]))
  · exact Or.inr (Or.inr (Or.inl (funext fun k ↦ by fin_cases k <;> ext <;> simp [ha, hb, hc])))
  · exact Or.inr (Or.inr (Or.inr (funext fun k ↦ by fin_cases k <;> ext <;> simp [ha, hb, hc])))

private lemma isAntiSymmetric_comp_perm {m n : ℕ} {A : CubicTensor m n ℝ}
    (hA : IsAntiSymmetric A) (τ : Equiv.Perm (Fin n)) :
    IsAntiSymmetric (fun idx ↦ A (τ ∘ idx)) := by
  rw [isAntiSymmetric_iff]
  intro σ
  funext idx
  have h := congrFun ((isAntiSymmetric_iff A).mp hA σ) (τ ∘ idx)
  simpa [permTensor_apply, Function.comp_assoc] using h

private lemma extWedge_comp_perm {m n : ℕ} (w : Fin m → Fin n → ℝ) (τ : Equiv.Perm (Fin n)) :
    (fun idx ↦ extWedge w (τ ∘ idx)) = extWedge (fun k i ↦ w k (τ i)) := by
  funext idx
  simp only [extWedge_apply_eq_det, Function.comp_apply]

private lemma extWedge_three_four_eval (w : Fin 3 → Fin 4 → ℝ) (idx : Fin 3 → Fin 4) :
    extWedge w idx = (Real.sqrt 6)⁻¹ *
      (w 0 (idx 0) * (w 1 (idx 1) * w 2 (idx 2) - w 1 (idx 2) * w 2 (idx 1)) -
       w 0 (idx 1) * (w 1 (idx 0) * w 2 (idx 2) - w 1 (idx 2) * w 2 (idx 0)) +
       w 0 (idx 2) * (w 1 (idx 0) * w 2 (idx 1) - w 1 (idx 1) * w 2 (idx 0))) := by
  have hfac3 : (3 : ℕ).factorial = 6 := by decide
  rw [extWedge_apply_eq_det, Algebra.algebraMap_self, RingHom.id_apply, hfac3, Nat.cast_ofNat,
    Matrix.det_fin_three]
  simp only [Matrix.of_apply]; ring

private lemma extWedge_stdFrame34_entries (c x y z : ℝ) :
    let w : Fin 3 → Fin 4 → ℝ :=
      ![(Real.sqrt 6 * c) • ![1, 0, 0, x], ![0, 1, 0, y], ![0, 0, 1, z]]
    extWedge w ![0, 1, 2] = c ∧ extWedge w ![0, 1, 3] = c * z ∧
      extWedge w ![0, 2, 3] = -c * y ∧ extWedge w ![1, 2, 3] = c * x := by
  intro w
  have hs6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> { rw [extWedge_three_four_eval]; simp [w, hs6, mul_assoc] }

/-- Every anti-symmetric tensor in `CubicTensor 3 4 ℝ` is separable anti-symmetric. -/
theorem isSeparableAntiSymm_of_isAntiSymmetric_three_four {A : CubicTensor 3 4 ℝ}
    (hA : IsAntiSymmetric A) : IsSeparableAntiSymm A := by
  by_cases hAne : A = 0
  · subst hAne
    rw [isSeparableAntiSymm_iff]
    refine ⟨0, funext fun idx ↦ ?_⟩
    rw [Pi.zero_apply, extWedge_apply_eq_det,
      show (Matrix.of fun k j : Fin 3 ↦ (0 : Fin 3 → Fin 4 → ℝ) k (idx j)) = 0 by ext; rfl,
      Matrix.det_zero, mul_zero]
  · have ⟨idx₀, hidx₀⟩ : ∃ idx : Fin 3 → Fin 4, A idx ≠ 0 := by
      by_contra hall; push Not at hall; exact hAne (funext hall)
    have hinj : Function.Injective idx₀ := fun i j heq ↦ by
      by_contra hij; exact hidx₀ (hA.apply_eq_zero_of_eq hij heq)
    let rem : Finset (Fin 4) := Finset.univ \ Finset.univ.image idx₀
    have hrem_card : rem.card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hrem_card
    have hp_not_mem (k : Fin 3) : idx₀ k ≠ p := fun heq ↦
      (Finset.mem_sdiff.mp (hp ▸ Finset.mem_singleton_self p)).2
        (heq ▸ Finset.mem_image_of_mem idx₀ (Finset.mem_univ k))
    let f : Fin 4 → Fin 4 := ![idx₀ 0, idx₀ 1, idx₀ 2, p]
    have hfinj : Function.Injective f := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        first
        | rfl
        | exact absurd (hinj hab) (by decide)
        | exact absurd hab (hp_not_mem _)
        | exact absurd hab.symm (hp_not_mem _)
    let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    let B : CubicTensor 3 4 ℝ := fun idx ↦ A (τ ∘ idx)
    have hB : IsAntiSymmetric B := isAntiSymmetric_comp_perm hA τ
    let c : ℝ := B ![0, 1, 2]
    have hc : c ≠ 0 := by
      simpa [c, B, show τ ∘ ![0, 1, 2] = idx₀ from funext fun k ↦ by fin_cases k <;> rfl]
        using hidx₀
    let x : ℝ := B ![1, 2, 3] / c
    let y : ℝ := -B ![0, 2, 3] / c
    let z : ℝ := B ![0, 1, 3] / c
    let w : Fin 3 → Fin 4 → ℝ :=
      ![(Real.sqrt 6 * c) • ![1, 0, 0, x], ![0, 1, 0, y], ![0, 0, 1, z]]
    obtain ⟨e012, e013, e023, e123⟩ := extWedge_stdFrame34_entries c x y z
    have hB_eq : B = extWedge w := by
      refine eq_of_isAntiSymmetric_of_strictMono_eq hB (isAntiSymmetric_extWedge w)
        fun idx hmono ↦ ?_
      rcases strictMono_fin3_fin4_cases hmono with rfl | rfl | rfl | rfl
      · exact e012.symm
      · rw [e013]; dsimp [z]; field_simp [hc]
      · rw [e023]; dsimp [y]; field_simp [hc]
      · rw [e123]; dsimp [x]; field_simp [hc]
    rw [isSeparableAntiSymm_iff]
    refine ⟨fun k i ↦ w k (τ.symm i), ?_⟩
    rw [← extWedge_comp_perm, ← hB_eq]
    exact funext fun idx ↦ congrArg A (funext fun k ↦ by simp)

/-- Every anti-symmetric tensor in `CubicTensor 3 4 ℝ` is separable. -/
theorem isSeparable_of_isAntiSymmetric_three_four {A : CubicTensor 3 4 ℝ}
    (hA : IsAntiSymmetric A) : IsSeparable A :=
  (isSeparable_iff A).mpr (Or.inr (isSeparableAntiSymm_of_isAntiSymmetric_three_four hA))

/-- Explicit `3 × 4 × 4` anti-symmetric tensor with strictly increasing entries `(1, 2, 3, 1)` on
`(![0, 1, 2], ![0, 1, 3], ![0, 2, 3], ![1, 2, 3])`, expressed directly as an exterior wedge
product. -/
noncomputable def example45Tensor : CubicTensor 3 4 ℝ :=
  extWedge ![Real.sqrt 6 • ![1, 0, 0, 1], ![0, 1, 0, -3], ![0, 0, 1, 2]]

/-- Definitional expansion of `example45Tensor`. -/
theorem example45Tensor_def :
    example45Tensor =
      extWedge ![Real.sqrt 6 • ![1, 0, 0, 1], ![0, 1, 0, -3], ![0, 0, 1, 2]] := by rfl

private lemma example45Tensor_entries :
    example45Tensor ![0, 1, 2] = 1 ∧ example45Tensor ![0, 1, 3] = 2 ∧
      example45Tensor ![0, 2, 3] = 3 ∧ example45Tensor ![1, 2, 3] = 1 := by
  have h := extWedge_stdFrame34_entries 1 1 (-3) 2
  dsimp only at h
  rw [mul_one, ← example45Tensor_def] at h
  norm_num at h
  exact h

/-- Evaluation of `example45Tensor` on `![0, 1, 2]` equals `1`. -/
theorem example45Tensor_012 : example45Tensor ![0, 1, 2] = 1 := example45Tensor_entries.1

/-- Evaluation of `example45Tensor` on `![0, 1, 3]` equals `2`. -/
theorem example45Tensor_013 : example45Tensor ![0, 1, 3] = 2 := example45Tensor_entries.2.1

/-- Evaluation of `example45Tensor` on `![0, 2, 3]` equals `3`. -/
theorem example45Tensor_023 : example45Tensor ![0, 2, 3] = 3 := example45Tensor_entries.2.2.1

/-- Evaluation of `example45Tensor` on `![1, 2, 3]` equals `1`. -/
theorem example45Tensor_123 : example45Tensor ![1, 2, 3] = 1 := example45Tensor_entries.2.2.2

/-- `example45Tensor` is both anti-symmetric and separable anti-symmetric. -/
theorem isAntiSymmetric_and_isSeparableAntiSymm_example45Tensor :
    IsAntiSymmetric example45Tensor ∧ IsSeparableAntiSymm example45Tensor :=
  ⟨isAntiSymmetric_extWedge _, (isSeparableAntiSymm_iff _).mpr ⟨_, rfl⟩⟩

/-- Grassmann–Plücker quadratic identity for every exterior wedge tensor `extWedge v` in
`CubicTensor 3 5 ℝ` along mode-2 slice `4`. -/
theorem plucker_extWedge_three_five (v : Fin 3 → Fin 5 → ℝ) :
    extWedge v ![0, 1, 4] * extWedge v ![2, 3, 4] -
      extWedge v ![0, 2, 4] * extWedge v ![1, 3, 4] +
      extWedge v ![0, 3, 4] * extWedge v ![1, 2, 4] = 0 := by
  simp only [extWedge_apply_eq_det, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Explicit anti-symmetric third-order tensor `(e_0 ∧ e_1 ∧ e_4) + (e_2 ∧ e_3 ∧ e_4)` in
`CubicTensor 3 5 ℝ` that is not separable. -/
noncomputable def nonSeparableAntiSymm35 : CubicTensor 3 5 ℝ :=
  extWedge ![Pi.single 0 1, Pi.single 1 1, Pi.single 4 1] +
    extWedge ![Pi.single 2 1, Pi.single 3 1, Pi.single 4 1]

/-- Definitional expansion of `nonSeparableAntiSymm35`. -/
theorem nonSeparableAntiSymm35_def :
    nonSeparableAntiSymm35 =
      extWedge ![Pi.single 0 1, Pi.single 1 1, Pi.single 4 1] +
        extWedge ![Pi.single 2 1, Pi.single 3 1, Pi.single 4 1] := by rfl

/-- `nonSeparableAntiSymm35` is an anti-symmetric tensor in `CubicTensor 3 5 ℝ`. -/
theorem isAntiSymmetric_nonSeparableAntiSymm35 : IsAntiSymmetric nonSeparableAntiSymm35 := by
  rw [isAntiSymmetric_iff]
  intro σ
  rw [nonSeparableAntiSymm35_def, permTensor_add,
    (isAntiSymmetric_iff _).mp (isAntiSymmetric_extWedge _) σ,
    (isAntiSymmetric_iff _).mp (isAntiSymmetric_extWedge _) σ, smul_add]

/-- `nonSeparableAntiSymm35` is not separable anti-symmetric, as its slice at index `4` violates
the Grassmann–Plücker relation. -/
theorem not_isSeparableAntiSymm_nonSeparableAntiSymm35 :
    ¬ IsSeparableAntiSymm nonSeparableAntiSymm35 := by
  rw [isSeparableAntiSymm_iff]
  rintro ⟨v, hv⟩
  have hpl := plucker_extWedge_three_five v
  rw [← hv] at hpl
  have hfac3 : (3 : ℕ).factorial = 6 := by decide
  have heval (a b : Fin 5) :
      nonSeparableAntiSymm35 ![a, b, 4] =
        (Real.sqrt 6)⁻¹ * ((if a = 0 ∧ b = 1 then 1 else 0) - (if b = 0 ∧ a = 1 then 1 else 0) +
          (if a = 2 ∧ b = 3 then 1 else 0) - (if b = 2 ∧ a = 3 then 1 else 0)) := by
    rw [nonSeparableAntiSymm35_def, Pi.add_apply, extWedge_apply_eq_det, extWedge_apply_eq_det,
      Algebra.algebraMap_self, RingHom.id_apply, hfac3, Nat.cast_ofNat, Matrix.det_fin_three,
      Matrix.det_fin_three]
    fin_cases a <;> fin_cases b <;> simp [Pi.single_apply]
  rw [heval 0 1, heval 2 3, heval 0 2, heval 1 3, heval 0 3, heval 1 2] at hpl
  norm_num at hpl

/-- `nonSeparableAntiSymm35` is not separable symmetric. -/
theorem not_isSeparableSymm_nonSeparableAntiSymm35 :
    ¬ IsSeparableSymm nonSeparableAntiSymm35 := by
  rw [isSeparableSymm_iff]
  rintro ⟨v, hv⟩
  have hSym : nonSeparableAntiSymm35.IsSymmetric := hv ▸ isSymmetric_symmWedge v
  have h0 := eq_zero_of_isSymmetric_of_isAntiSymmetric (by decide : 2 ≤ 3) hSym
    isAntiSymmetric_nonSeparableAntiSymm35
  have hfac3 : (3 : ℕ).factorial = 6 := by decide
  have hval := congrFun h0 ![0, 1, 4]
  rw [nonSeparableAntiSymm35_def, Pi.add_apply, Pi.zero_apply, extWedge_apply_eq_det,
    extWedge_apply_eq_det, Algebra.algebraMap_self, RingHom.id_apply, hfac3, Nat.cast_ofNat,
    Matrix.det_fin_three, Matrix.det_fin_three] at hval
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.single_apply] at hval
  norm_num at hval

/-- `nonSeparableAntiSymm35` is not separable. -/
theorem not_isSeparable_nonSeparableAntiSymm35 : ¬ IsSeparable nonSeparableAntiSymm35 := by
  rw [isSeparable_iff]
  rintro (hSym | hAnti)
  · exact not_isSeparableSymm_nonSeparableAntiSymm35 hSym
  · exact not_isSeparableAntiSymm_nonSeparableAntiSymm35 hAnti

/-- For every dimension `n ≥ 5`, there exists an anti-symmetric tensor in `CubicTensor 3 n ℝ` that
is not separable. -/
theorem exists_isAntiSymmetric_not_isSeparable_three {n : ℕ} (hn : 5 ≤ n) :
    ∃ A : CubicTensor 3 n ℝ, IsAntiSymmetric A ∧ ¬ IsSeparable A := by
  let emb : Fin 5 → Fin n := fun i ↦ ⟨i.val, by omega⟩
  let u₁ : Fin 3 → Fin n → ℝ :=
    ![Pi.single (emb 0) 1, Pi.single (emb 1) 1, Pi.single (emb 4) 1]
  let u₂ : Fin 3 → Fin n → ℝ :=
    ![Pi.single (emb 2) 1, Pi.single (emb 3) 1, Pi.single (emb 4) 1]
  let A : CubicTensor 3 n ℝ := extWedge u₁ + extWedge u₂
  have hA : IsAntiSymmetric A := by
    rw [isAntiSymmetric_iff]
    intro σ
    rw [permTensor_add, (isAntiSymmetric_iff _).mp (isAntiSymmetric_extWedge u₁) σ,
      (isAntiSymmetric_iff _).mp (isAntiSymmetric_extWedge u₂) σ, smul_add]
  have hsub : (fun idx : Fin 3 → Fin 5 ↦ A (emb ∘ idx)) = nonSeparableAntiSymm35 := by
    have hemb_inj : Function.Injective emb := fun a b h ↦
      Fin.ext (by simpa [emb] using congrArg Fin.val h)
    have hsingle (a b : Fin 5) :
        (Pi.single (emb a) (1 : ℝ) : Fin n → ℝ) (emb b) =
          (Pi.single a (1 : ℝ) : Fin 5 → ℝ) b := by
      simp [Pi.single_apply, hemb_inj.eq_iff]
    funext idx
    dsimp only [A]
    rw [nonSeparableAntiSymm35_def, Pi.add_apply, Pi.add_apply]
    simp only [u₁, u₂, extWedge_apply_eq_det, Function.comp_apply]
    congr 2
    · congr 1; ext k j; fin_cases k <;> simp [hsingle]
    · congr 1; ext k j; fin_cases k <;> simp [hsingle]
  refine ⟨A, hA, ?_⟩
  rw [isSeparable_iff, isSeparableSymm_iff, isSeparableAntiSymm_iff]
  rintro (⟨v, hv⟩ | ⟨v, hv⟩)
  · have hSym : nonSeparableAntiSymm35.IsSymmetric := by
      rw [← hsub, hv, CubicTensor.isSymmetric_iff]
      intro π idx
      exact (CubicTensor.isSymmetric_iff _).mp (isSymmetric_symmWedge v) π (emb ∘ idx)
    exact not_isSeparable_nonSeparableAntiSymm35 <| by
      have h0 := eq_zero_of_isSymmetric_of_isAntiSymmetric (by decide : 2 ≤ 3) hSym
        isAntiSymmetric_nonSeparableAntiSymm35
      rw [h0, isSeparable_iff]
      exact Or.inl ((isSeparableSymm_iff _).mpr ⟨0, by
        funext idx; simp [symmWedge_apply_eq_permanent, Matrix.permanent]⟩)
  · refine not_isSeparableAntiSymm_nonSeparableAntiSymm35 ?_
    rw [isSeparableAntiSymm_iff]
    refine ⟨fun k i ↦ v k (emb i), ?_⟩
    rw [← hsub, hv]
    funext idx
    simp only [extWedge_apply_eq_det, Function.comp_apply]

/-- Sharp dimension threshold for third-order anti-symmetric separability: every anti-symmetric
tensor in `CubicTensor 3 n ℝ` is separable if and only if `n ≤ 4`. -/
theorem forall_isAntiSymmetric_isSeparable_three_iff {n : ℕ} :
    (∀ A : CubicTensor 3 n ℝ, IsAntiSymmetric A → IsSeparable A) ↔ n ≤ 4 := by
  refine ⟨fun hall ↦ ?_, fun hn A hA ↦ ?_⟩
  · by_contra hgt
    have hn5 : 5 ≤ n := by omega
    obtain ⟨A, hA, hnot⟩ := exists_isAntiSymmetric_not_isSeparable_three hn5
    exact hnot (hall A hA)
  · have hcases : n ≤ 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hcases with hn2 | rfl | rfl
    · have hA0 : A = 0 := by
        funext idx
        have hninj : ¬ Function.Injective idx := fun hinj ↦ by
          have hc := Fintype.card_le_of_injective idx hinj
          simp only [Fintype.card_fin] at hc
          omega
        rw [Function.Injective] at hninj
        push Not at hninj
        rcases hninj with ⟨i, j, heq, hij⟩
        exact hA.apply_eq_zero_of_eq hij heq
      subst hA0
      rw [isSeparable_iff]
      refine Or.inr ((isSeparableAntiSymm_iff _).mpr ⟨0, ?_⟩)
      funext idx
      rw [Pi.zero_apply, extWedge_apply_eq_det,
        show (Matrix.of fun k j : Fin 3 ↦ (0 : Fin 3 → Fin n → ℝ) k (idx j)) = 0 by ext; rfl,
        Matrix.det_zero, mul_zero]
    · exact isSeparable_of_isAntiSymmetric_three hA
    · exact isSeparable_of_isAntiSymmetric_three_four hA

end Example45

end Papers.arxiv_2202_12792
