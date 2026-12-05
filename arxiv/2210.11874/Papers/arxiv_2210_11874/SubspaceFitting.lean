module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Natali, Geert Leus, "Blind
   Polynomial Regression", arXiv:2210.11874 (v1), https://arxiv.org/abs/2210.11874. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.PascalVandermonde
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2210_11874.Model
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Subspace Fitting, Economy SVD Reduction, and Ambiguity Characterization

This module formalizes the subspace fitting formulation, economy singular value decomposition (SVD)
reduction, exact zero-locus and affine-ambiguity characterization, degree-dependent convexity vs.
non-convexity, and structural comparison with Direction-of-Arrival (DoA) / MUSIC models from
`arXiv:2210.11874v1` (Alberto Natali and Geert Leus, "Blind Polynomial Regression"), verified under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.11874».subspaceFittingLoss`: Frobenius variable-projection fitting objective
  `(1 / 2 : ℝ) * ‖V - U * S‖ ^ 2`.
- `Papers.«arxiv-2210.11874».orthoCompProj`: orthogonal complement projector `1 - U * U.pinv` onto
  the orthogonal complement of the column space of `U`.
- `Papers.«arxiv-2210.11874».subspaceCost`: reduced subspace cost
  `(1 / 2 : ℝ) * ‖P * Matrix.vandermondeMat x K‖ ^ 2`, together with the Pythagorean variable
  projection identity `subspaceFittingLoss_pythagorean` and zero-cost factorization equivalence
  `subspaceCost_eq_zero_iff_exists_mul`.
- `Papers.«arxiv-2210.11874».exists_economySVD_of_fullRank`,
  `Papers.«arxiv-2210.11874».orthoCompProj_mul_eq_zero_of_economySVD`,
  `Papers.«arxiv-2210.11874».exists_isUnit_vandermondeMat_eq_mul_of_economySVD`,
  `Papers.«arxiv-2210.11874».subspaceCost_eq_zero_of_affine`,
  `Papers.«arxiv-2210.11874».subspaceCost_eq_zero_iff`,
  `Papers.«arxiv-2210.11874».subspaceCost_eq_zero_and_nonconst_iff`,
  `Papers.«arxiv-2210.11874».subspaceCost_eq_zero_and_nonconst_iff_exists_mul`: economy SVD
  extraction via `Matrix.canonicalThinSVD`, column-space equivalence and nonsingular basis change
  `V = U * S`, full affine zero-locus characterization (including `t₁ = 0`), and non-constant
  ambiguity equivalence.
- `Papers.«arxiv-2210.11874».convexOn_subspaceCost_two`,
  `Papers.«arxiv-2210.11874».convexOn_subspaceFittingLoss_two`,
  `Papers.«arxiv-2210.11874».convexOn_subspaceFittingLoss_two_left`,
  `Papers.«arxiv-2210.11874».not_convexOn_subspaceFittingLoss_of_not_convexOn_subspaceCost`,
  `Papers.«arxiv-2210.11874».not_convexOn_subspaceCost_three_of_economySVD`,
  `Papers.«arxiv-2210.11874».not_convexOn_subspaceFittingLoss_three_left_of_economySVD`,
  `Papers.«arxiv-2210.11874».not_convexOn_subspaceCost_three`: convexity for linear models (`K = 2`,
  both jointly and at fixed `S`) versus non-convexity for quadratic models (`K = 3`, both in the
  reduced cost and at fixed `S`) on actual economy-SVD projectors `orthoCompProj U`.
- `Papers.«arxiv-2210.11874».doaSteeringMat`, `Papers.«arxiv-2210.11874».doaSteeringMat_def`,
  `Papers.«arxiv-2210.11874».doaSteeringMat_apply`, `Papers.«arxiv-2210.11874».musicDoACost`,
  `Papers.«arxiv-2210.11874».musicDoACost_def`,
  `Papers.«arxiv-2210.11874».musicDoACost_eq_sum`: Remark 1 / Remark 2 structural decoupling of the
  DoA / MUSIC cost into `N` independent one-dimensional searches.

## Source correspondence

- Section 2, Remark 1 (`\label{remark:doa}`) & Section 3.2, Remark 2 (`\label{remark:music}`):
  `doaSteeringMat`, `doaSteeringMat_def`, `doaSteeringMat_apply`, `musicDoACost`,
  `musicDoACost_def`, `musicDoACost_eq_sum`.
- Section 3.2 ("Subspace Fitting", Eqs. (13)–(14), `\label{eq:subspace-fitting}`,
  `\label{eq:equivalent-subspace-fitting}`): `subspaceFittingLoss`, `orthoCompProj`,
  `subspaceCost`, `subspaceFittingLoss_pythagorean`, `subspaceCost_le_subspaceFittingLoss`,
  `subspaceFittingLoss_pinv_eq`, `subspaceCost_eq_zero_iff_exists_mul`,
  `exists_economySVD_of_fullRank`, `orthoCompProj_mul_eq_zero_of_economySVD`,
  `exists_isUnit_vandermondeMat_eq_mul_of_economySVD`,
  `subspaceCost_eq_zero_of_affine`, `subspaceCost_eq_zero_iff`,
  `subspaceCost_eq_zero_and_nonconst_iff`, `subspaceCost_eq_zero_and_nonconst_iff_exists_mul`,
  `convexOn_subspaceCost_two`, `convexOn_subspaceFittingLoss_two`,
  `convexOn_subspaceFittingLoss_two_left`,
  `not_convexOn_subspaceFittingLoss_of_not_convexOn_subspaceCost`,
  `not_convexOn_subspaceCost_three_of_economySVD`,
  `not_convexOn_subspaceFittingLoss_three_left_of_economySVD`, `not_convexOn_subspaceCost_three`.
-/

@[expose] public section

namespace Papers.arxiv_2210_11874

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Subspace fitting objective and orthogonal complement projector -/

section SubspaceFitting

/-- Frobenius variable-projection fitting objective `(1 / 2 : ℝ) * ‖V - U * S‖ ^ 2`. -/
noncomputable def subspaceFittingLoss {N K : ℕ} (V U : Matrix (Fin N) (Fin K) ℝ)
    (S : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖V - U * S‖ ^ 2

/-- Definitional expansion of `subspaceFittingLoss`. -/
theorem subspaceFittingLoss_def {N K : ℕ} (V U : Matrix (Fin N) (Fin K) ℝ)
    (S : Matrix (Fin K) (Fin K) ℝ) :
    subspaceFittingLoss V U S = (1 / 2 : ℝ) * ‖V - U * S‖ ^ 2 :=
  rfl

/-- `subspaceFittingLoss` is everywhere nonnegative. -/
theorem subspaceFittingLoss_nonneg {N K : ℕ} (V U : Matrix (Fin N) (Fin K) ℝ)
    (S : Matrix (Fin K) (Fin K) ℝ) :
    0 ≤ subspaceFittingLoss V U S := by
  rw [subspaceFittingLoss_def]
  positivity

/-- Orthogonal projector `1 - U * U.pinv` onto the orthogonal complement of the column space
of `U`. -/
noncomputable def orthoCompProj {N K : ℕ} (U : Matrix (Fin N) (Fin K) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  1 - U * U.pinv

/-- Definitional expansion of `orthoCompProj`. -/
theorem orthoCompProj_def {N K : ℕ} (U : Matrix (Fin N) (Fin K) ℝ) :
    orthoCompProj U = 1 - U * U.pinv :=
  rfl

/-- `orthoCompProj U` is symmetric. -/
theorem transpose_orthoCompProj {N K : ℕ} (U : Matrix (Fin N) (Fin K) ℝ) :
    (orthoCompProj U)ᵀ = orthoCompProj U := by
  rw [orthoCompProj_def, Matrix.transpose_sub, Matrix.transpose_one]
  have hh : (U * U.pinv)ᵀ = U * U.pinv := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isHermitian_mul_pinv U).eq
  rw [hh]

/-- `orthoCompProj U` is idempotent. -/
theorem orthoCompProj_mul_self {N K : ℕ} (U : Matrix (Fin N) (Fin K) ℝ) :
    orthoCompProj U * orthoCompProj U = orthoCompProj U := by
  rw [orthoCompProj_def, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub (U * U.pinv) 1 (U * U.pinv), Matrix.mul_one]
  have h2 : U * U.pinv * (U * U.pinv) = U * U.pinv := by
    rw [← Matrix.mul_assoc (U * U.pinv) U U.pinv, Matrix.mul_pinv_mul_self]
  rw [h2, sub_self, sub_zero]

/-- `orthoCompProj U` annihilates `U` on the left. -/
theorem orthoCompProj_mul_basis {N K : ℕ} (U : Matrix (Fin N) (Fin K) ℝ) :
    orthoCompProj U * U = 0 := by
  rw [orthoCompProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]

/-- For a matrix `U` with orthonormal columns, its Moore–Penrose pseudoinverse is `Uᵀ`. -/
theorem pinv_eq_transpose_of_isOrthonormalCols {N K : ℕ} {U : Matrix (Fin N) (Fin K) ℝ}
    (hU : U.IsOrthonormalCols) : U.pinv = Uᵀ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hgram : Uᵀ * U = 1 := (Matrix.isOrthonormalCols_iff).mp hU
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hgram, Matrix.mul_one]
  · rw [hgram, Matrix.one_mul]
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self U
  · rw [hgram]
    exact Matrix.isHermitian_one

/-- For a matrix `U` with orthonormal columns, `orthoCompProj U = 1 - U * Uᵀ`. -/
theorem orthoCompProj_of_isOrthonormalCols {N K : ℕ} {U : Matrix (Fin N) (Fin K) ℝ}
    (hU : U.IsOrthonormalCols) : orthoCompProj U = 1 - U * Uᵀ := by
  rw [orthoCompProj_def, pinv_eq_transpose_of_isOrthonormalCols hU]

/-- Reduced subspace fitting cost `(1 / 2 : ℝ) * ‖P * Matrix.vandermondeMat x K‖ ^ 2`. -/
noncomputable def subspaceCost {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (x : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖P * Matrix.vandermondeMat x K‖ ^ 2

/-- Definitional expansion of `subspaceCost`. -/
theorem subspaceCost_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ) (x : Fin N → ℝ) :
    subspaceCost P K x = (1 / 2 : ℝ) * ‖P * Matrix.vandermondeMat x K‖ ^ 2 :=
  rfl

/-- `subspaceCost` is everywhere nonnegative. -/
theorem subspaceCost_nonneg {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ) (x : Fin N → ℝ) :
    0 ≤ subspaceCost P K x := by
  rw [subspaceCost_def]
  positivity

/-- Pythagorean variable-projection decomposition of `subspaceFittingLoss` along
`orthoCompProj U`. -/
theorem subspaceFittingLoss_pythagorean {N K : ℕ} (x : Fin N → ℝ)
    (U : Matrix (Fin N) (Fin K) ℝ) (S : Matrix (Fin K) (Fin K) ℝ) :
    subspaceFittingLoss (Matrix.vandermondeMat x K) U S =
      subspaceCost (orthoCompProj U) K x +
        (1 / 2 : ℝ) * ‖U * (U.pinv * Matrix.vandermondeMat x K - S)‖ ^ 2 := by
  rw [subspaceFittingLoss_def, subspaceCost_def]
  set V := Matrix.vandermondeMat x K
  set A := orthoCompProj U * V
  set B := U * (U.pinv * V - S)
  have hsum : A + B = V - U * S := by
    dsimp [A, B]
    rw [orthoCompProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hinner : ⟪A, B⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hAB : Aᵀ * B = 0 := by
      dsimp [A, B]
      rw [Matrix.transpose_mul, transpose_orthoCompProj]
      calc
        Vᵀ * orthoCompProj U * (U * (U.pinv * V - S))
            = Vᵀ * (orthoCompProj U * U) * (U.pinv * V - S) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by
              rw [orthoCompProj_mul_basis, Matrix.mul_zero, Matrix.zero_mul]
    rw [hAB, Matrix.trace_zero]
  have hnorm : ‖V - U * S‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
    rw [← hsum, norm_add_sq_real, hinner]
    ring
  rw [hnorm]
  ring

/-- The reduced subspace cost is a lower bound for `subspaceFittingLoss` over all `S`. -/
theorem subspaceCost_le_subspaceFittingLoss {N K : ℕ} (x : Fin N → ℝ)
    (U : Matrix (Fin N) (Fin K) ℝ) (S : Matrix (Fin K) (Fin K) ℝ) :
    subspaceCost (orthoCompProj U) K x ≤
      subspaceFittingLoss (Matrix.vandermondeMat x K) U S := by
  rw [subspaceFittingLoss_pythagorean]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖U * (U.pinv * Matrix.vandermondeMat x K - S)‖ ^ 2 := by
    positivity
  linarith

/-- Substituting `S = U.pinv * Matrix.vandermondeMat x K` attains `subspaceCost`. -/
theorem subspaceFittingLoss_pinv_eq {N K : ℕ} (x : Fin N → ℝ)
    (U : Matrix (Fin N) (Fin K) ℝ) :
    subspaceFittingLoss (Matrix.vandermondeMat x K) U (U.pinv * Matrix.vandermondeMat x K) =
      subspaceCost (orthoCompProj U) K x := by
  rw [subspaceFittingLoss_pythagorean, sub_self, Matrix.mul_zero, norm_zero]
  ring

/-- `subspaceCost (orthoCompProj U) K x` vanishes if and only if `Matrix.vandermondeMat x K`
factors through `U` on the right. -/
theorem subspaceCost_eq_zero_iff_exists_mul {N K : ℕ} (x : Fin N → ℝ)
    (U : Matrix (Fin N) (Fin K) ℝ) :
    subspaceCost (orthoCompProj U) K x = 0 ↔
      ∃ S : Matrix (Fin K) (Fin K) ℝ, Matrix.vandermondeMat x K = U * S := by
  constructor
  · intro hcost
    refine ⟨U.pinv * Matrix.vandermondeMat x K, ?_⟩
    have hloss := subspaceFittingLoss_pinv_eq x U
    rw [hcost, subspaceFittingLoss_def] at hloss
    have hsq : ‖Matrix.vandermondeMat x K - U * (U.pinv * Matrix.vandermondeMat x K)‖ ^ 2 = 0 := by
      linarith
    have hnorm : ‖Matrix.vandermondeMat x K - U * (U.pinv * Matrix.vandermondeMat x K)‖ = 0 :=
      sq_eq_zero_iff.mp hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro ⟨S, hS⟩
    have hle := subspaceCost_le_subspaceFittingLoss x U S
    rw [subspaceFittingLoss_def, hS, sub_self, norm_zero] at hle
    have h0 : (1 / 2 : ℝ) * (0 : ℝ) ^ 2 = 0 := by ring
    rw [h0] at hle
    exact le_antisymm hle (subspaceCost_nonneg (orthoCompProj U) K x)

end SubspaceFitting

/-! ### 2. Economy SVD connection, zero-locus characterization, and ambiguity equivalence -/

section EconomySVDAndAmbiguity

private lemma isOrthonormalCols_submatrix_castLE {m n r : ℕ} (hr : r ≤ n)
    {Q : Matrix (Fin m) (Fin n) ℝ} (hQ : Q.IsOrthonormalCols) :
    (Q.submatrix id (Fin.castLE hr)).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  have hQ' : Qᵀ * Q = 1 := (Matrix.isOrthonormalCols_iff).mp hQ
  ext i j
  have hij := congrFun (congrFun hQ' (Fin.castLE hr i)) (Fin.castLE hr j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hij ⊢
  simpa only [(Fin.castLE_injective hr).eq_iff] using hij

/-- Economy-size SVD extraction from `Matrix.canonicalThinSVD Y` for a matrix `Y` of rank `K`. -/
theorem exists_economySVD_of_fullRank {N L K : ℕ} (Y : Matrix (Fin N) (Fin L) ℝ)
    (hKN : K ≤ N) (hKL : K ≤ L) (hY : Y.rank = K) :
    ∃ (U : Matrix (Fin N) (Fin K) ℝ) (σ : Fin K → ℝ) (Z : Matrix (Fin L) (Fin K) ℝ),
      U.IsOrthonormalCols ∧ Z.IsOrthonormalCols ∧ (∀ k, 0 < σ k) ∧
        Y = U * Matrix.diagonal σ * Zᵀ := by
  let D := Matrix.canonicalThinSVD Y
  have hD : D.IsOrderedThinSVD Y := Matrix.isOrderedThinSVD_canonicalThinSVD Y
  have hKmin : K ≤ min N L := le_min hKN hKL
  let U : Matrix (Fin N) (Fin K) ℝ := D.U.submatrix id (Fin.castLE hKmin)
  let σ : Fin K → ℝ := D.s ∘ Fin.castLE hKmin
  let Z : Matrix (Fin L) (Fin K) ℝ := D.V.submatrix id (Fin.castLE hKmin)
  refine ⟨U, σ, Z, isOrthonormalCols_submatrix_castLE hKmin hD.1.1,
    isOrthonormalCols_submatrix_castLE hKmin hD.1.2.1, ?_, ?_⟩
  · intro k
    dsimp [σ]
    rw [hD.singularValues_pos_iff_lt_rank (Fin.castLE hKmin k), hY]
    exact k.isLt
  · rw [hD.1.2.2.2]
    ext i j
    rw [Matrix.CompactSVD.eval_apply, Matrix.mul_apply]
    have hmul : ∀ k : Fin K,
        (U * Matrix.diagonal σ) i k * Zᵀ k j =
          D.U i (Fin.castLE hKmin k) * D.s (Fin.castLE hKmin k) * D.V j (Fin.castLE hKmin k) := by
      intro k
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      rfl
    simp_rw [hmul]
    symm
    have hsplit : (∑ m : Fin (min N L), D.U i m * D.s m * D.V j m) =
        ∑ m : Fin (min N L),
          if hm : (m : ℕ) < K then D.U i m * D.s m * D.V j m else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hm
      · rfl
      · have hnot_pos : ¬ 0 < D.s m := by
          rw [hD.singularValues_pos_iff_lt_rank m, hY]
          exact hm
        have hs0 : D.s m = 0 := le_antisymm (le_of_not_gt hnot_pos) (hD.1.2.2.1 m)
        simp [hs0]
    have hsumK : (∑ x : Fin K, D.U i (Fin.castLE hKmin x) * D.s (Fin.castLE hKmin x) *
        D.V j (Fin.castLE hKmin x)) =
        ∑ m : Fin (min N L),
          if hm : (m : ℕ) < K then D.U i m * D.s m * D.V j m else 0 := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hKmin)) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hKmin h)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [x.isLt]
      · intro m _ hm
        have hge : ¬ (m : ℕ) < K := by
          intro hlt
          exact hm (Finset.mem_image.mpr ⟨⟨m, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hge]
    rw [hsplit, hsumK]

private lemma exists_add_eq_of_isCompl {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {p q : Submodule F V} (h : IsCompl p q) (x : V) :
    ∃ k ∈ p, ∃ s ∈ q, k + s = x := by
  have hx : x ∈ p ⊔ q := by rw [h.sup_eq_top]; exact Submodule.mem_top
  exact Submodule.mem_sup.mp hx

private lemma exists_isUnit_mul_eq_of_range_eq {F : Type*} [Field F] {m n : Type*}
    [Fintype n] [DecidableEq n] {U V : Matrix m n F}
    (hrange : LinearMap.range U.mulVecLin = LinearMap.range V.mulVecLin) :
    ∃ C : Matrix n n F, IsUnit C ∧ U = V * C := by
  classical
  let f : (n → F) →ₗ[F] (m → F) := U.mulVecLin
  let g : (n → F) →ₗ[F] (m → F) := V.mulVecLin
  have hrfg : LinearMap.range f = LinearMap.range g := hrange
  obtain ⟨Sf, hSf⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  obtain ⟨Sg, hSg⟩ := Submodule.exists_isCompl (LinearMap.ker g)
  let f0 : Sf →ₗ[F] LinearMap.range f := f.rangeRestrict.comp Sf.subtype
  let g0 : Sg →ₗ[F] LinearMap.range g := g.rangeRestrict.comp Sg.subtype
  have hf_inj : Function.Injective f0 := by
    intro x y hxy
    have hxy' : f x = f y := congrArg Subtype.val hxy
    have hsub : (x : n → F) - y ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hxy'
    have hmem : (x : n → F) - y ∈ LinearMap.ker f ⊓ Sf := ⟨hsub, sub_mem x.2 y.2⟩
    rw [hSf.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext (sub_eq_zero.mp hmem)
  have hf_surj : Function.Surjective f0 := by
    rintro ⟨y, z, rfl⟩
    obtain ⟨k, hk, s, hs, rfl⟩ := exists_add_eq_of_isCompl hSf z
    refine ⟨⟨s, hs⟩, Subtype.ext ?_⟩
    change f s = f (k + s)
    rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
  have hg_inj : Function.Injective g0 := by
    intro x y hxy
    have hxy' : g x = g y := congrArg Subtype.val hxy
    have hsub : (x : n → F) - y ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hxy'
    have hmem : (x : n → F) - y ∈ LinearMap.ker g ⊓ Sg := ⟨hsub, sub_mem x.2 y.2⟩
    rw [hSg.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext (sub_eq_zero.mp hmem)
  have hg_surj : Function.Surjective g0 := by
    rintro ⟨y, z, rfl⟩
    obtain ⟨k, hk, s, hs, rfl⟩ := exists_add_eq_of_isCompl hSg z
    refine ⟨⟨s, hs⟩, Subtype.ext ?_⟩
    change g s = g (k + s)
    rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
  let ef : Sf ≃ₗ[F] LinearMap.range f := LinearEquiv.ofBijective f0 ⟨hf_inj, hf_surj⟩
  let eg : Sg ≃ₗ[F] LinearMap.range g := LinearEquiv.ofBijective g0 ⟨hg_inj, hg_surj⟩
  let er : LinearMap.range f ≃ₗ[F] LinearMap.range g := LinearEquiv.ofEq _ _ hrfg
  let eS : Sf ≃ₗ[F] Sg := ef.trans (er.trans eg.symm)
  have hker_dim : Module.finrank F (LinearMap.ker f) = Module.finrank F (LinearMap.ker g) := by
    have hf_rk := f.finrank_range_add_finrank_ker
    have hg_rk := g.finrank_range_add_finrank_ker
    have hrrk : Module.finrank F (LinearMap.range f) = Module.finrank F (LinearMap.range g) := by
      rw [hrfg]
    omega
  let eK : LinearMap.ker f ≃ₗ[F] LinearMap.ker g := LinearEquiv.ofFinrankEq _ _ hker_dim
  let T : (n → F) ≃ₗ[F] (n → F) :=
    (Submodule.prodEquivOfIsCompl _ _ hSf).symm.trans
      ((eK.prodCongr eS).trans (Submodule.prodEquivOfIsCompl _ _ hSg))
  let C : Matrix n n F := (Matrix.toLin').symm T.toLinearMap
  have hC_lin : C.mulVecLin = T.toLinearMap := by
    change Matrix.toLin' C = T.toLinearMap
    exact Matrix.toLin'.apply_symm_apply T.toLinearMap
  have hC_unit : IsUnit C := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective C.mulVecLin
    rw [hC_lin]
    exact T.injective
  refine ⟨C, hC_unit, ?_⟩
  apply Matrix.toLin'.injective
  change U.mulVecLin = (V * C).mulVecLin
  rw [Matrix.mulVecLin_mul, hC_lin]
  refine LinearMap.ext fun x ↦ ?_
  change f x = g (T x)
  obtain ⟨k, hk, s, hs, rfl⟩ := exists_add_eq_of_isCompl hSf x
  have hprod : (Submodule.prodEquivOfIsCompl (LinearMap.ker f) Sf hSf).symm (k + s) =
      (⟨k, hk⟩, ⟨s, hs⟩) := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  have hTx : T (k + s) = (eK ⟨k, hk⟩ : n → F) + (eS ⟨s, hs⟩ : n → F) := by
    simp only [T, LinearEquiv.trans_apply, hprod, LinearEquiv.prodCongr_apply]
    rfl
  rw [map_add, LinearMap.mem_ker.mp hk, zero_add, hTx, map_add,
    LinearMap.mem_ker.mp (eK ⟨k, hk⟩).2, zero_add]
  have hf_val : f s = (ef ⟨s, hs⟩ : m → F) := rfl
  have hg_val : g (eS ⟨s, hs⟩) = (eg (eS ⟨s, hs⟩) : m → F) := rfl
  have heg : (eg (eS ⟨s, hs⟩) : m → F) = (ef ⟨s, hs⟩ : m → F) := by
    change (eg (eS ⟨s, hs⟩) : m → F) = ((er (ef ⟨s, hs⟩) : LinearMap.range g) : m → F)
    simp only [eS, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [hg_val, heg, ← hf_val]

/-- From an economy SVD `Y = U * diagonal σ * Zᵀ` with `Z.IsOrthonormalCols` and positive `σ`,
`orthoCompProj U` annihilates `Y`, and if `Y = vandermondeMat xTrue K * W` with `W.rank = K`, then
`orthoCompProj U` annihilates `vandermondeMat xTrue K` and `U = vandermondeMat xTrue K * C` for an
invertible `K × K` matrix `C`. -/
theorem orthoCompProj_mul_eq_zero_of_economySVD {N L K : ℕ}
    {Y : Matrix (Fin N) (Fin L) ℝ} {U : Matrix (Fin N) (Fin K) ℝ}
    {σ : Fin K → ℝ} {Z : Matrix (Fin L) (Fin K) ℝ}
    (hZ : Z.IsOrthonormalCols) (hσ : ∀ k, 0 < σ k)
    (hY : Y = U * Matrix.diagonal σ * Zᵀ)
    {xTrue : Fin N → ℝ} {W : Matrix (Fin K) (Fin L) ℝ}
    (hYW : Y = Matrix.vandermondeMat xTrue K * W) (hW : W.rank = K) :
    orthoCompProj U * Y = 0 ∧
      orthoCompProj U * Matrix.vandermondeMat xTrue K = 0 ∧
      ∃ C : Matrix (Fin K) (Fin K) ℝ, IsUnit C ∧ U = Matrix.vandermondeMat xTrue K * C := by
  have hPY : orthoCompProj U * Y = 0 := by
    rw [hY, Matrix.mul_assoc U (Matrix.diagonal σ) Zᵀ, ← Matrix.mul_assoc (orthoCompProj U) U,
      orthoCompProj_mul_basis, Matrix.zero_mul]
  have hWunit : IsUnit (W * Wᵀ) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card W).mpr
      (hW.trans (Fintype.card_fin K).symm)
  let Wright : Matrix (Fin L) (Fin K) ℝ := Wᵀ * (W * Wᵀ)⁻¹
  have hWWright : W * Wright = 1 := by
    dsimp [Wright]
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv (W * Wᵀ) ((Matrix.isUnit_iff_isUnit_det _).mp hWunit)
  set V := Matrix.vandermondeMat xTrue K
  have hV_eq : V = Y * Wright := by
    rw [hYW, Matrix.mul_assoc, hWWright, Matrix.mul_one]
  have hPV : orthoCompProj U * V = 0 := by
    rw [hV_eq, ← Matrix.mul_assoc, hPY, Matrix.zero_mul]
  let Zright : Matrix (Fin L) (Fin K) ℝ := Z * Matrix.diagonal (fun k ↦ (σ k)⁻¹)
  have hDZright : (Matrix.diagonal σ * Zᵀ) * Zright = 1 := by
    dsimp [Zright]
    have hZgram : Zᵀ * Z = 1 := (Matrix.isOrthonormalCols_iff).mp hZ
    calc
      (Matrix.diagonal σ * Zᵀ) * (Z * Matrix.diagonal (fun k ↦ (σ k)⁻¹))
          = Matrix.diagonal σ * (Zᵀ * Z) * Matrix.diagonal (fun k ↦ (σ k)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal σ * Matrix.diagonal (fun k ↦ (σ k)⁻¹) := by
            rw [hZgram, Matrix.mul_one]
      _ = 1 := by
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij
              simp [(hσ i).ne']
            · simp [hij]
  have hU_eq : U = Y * Zright := by
    rw [hY, Matrix.mul_assoc U (Matrix.diagonal σ) Zᵀ, Matrix.mul_assoc, hDZright, Matrix.mul_one]
  have hrange : LinearMap.range U.mulVecLin = LinearMap.range V.mulVecLin := by
    apply le_antisymm
    · rw [hU_eq, hYW, Matrix.mul_assoc, Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rw [hV_eq, hY, Matrix.mul_assoc U (Matrix.diagonal σ) Zᵀ, Matrix.mul_assoc,
        Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
  exact ⟨hPY, hPV, exists_isUnit_mul_eq_of_range_eq hrange⟩

/-- From an economy SVD `Y = U * diagonal σ * Zᵀ` with `Z.IsOrthonormalCols` and positive `σ`,
if `Y = vandermondeMat xTrue K * W` with `W.rank = K`, then there exists an invertible `K × K`
matrix `S` such that `vandermondeMat xTrue K = U * S`. -/
theorem exists_isUnit_vandermondeMat_eq_mul_of_economySVD {N L K : ℕ}
    {Y : Matrix (Fin N) (Fin L) ℝ} {U : Matrix (Fin N) (Fin K) ℝ}
    {σ : Fin K → ℝ} {Z : Matrix (Fin L) (Fin K) ℝ}
    (hZ : Z.IsOrthonormalCols) (hσ : ∀ k, 0 < σ k)
    (hY : Y = U * Matrix.diagonal σ * Zᵀ)
    {xTrue : Fin N → ℝ} {W : Matrix (Fin K) (Fin L) ℝ}
    (hYW : Y = Matrix.vandermondeMat xTrue K * W) (hW : W.rank = K) :
    ∃ S : Matrix (Fin K) (Fin K) ℝ, IsUnit S ∧ Matrix.vandermondeMat xTrue K = U * S := by
  obtain ⟨_, _, C, hCunit, hUC⟩ := orthoCompProj_mul_eq_zero_of_economySVD hZ hσ hY hYW hW
  obtain ⟨u, rfl⟩ := hCunit
  refine ⟨(↑u⁻¹ : Matrix (Fin K) (Fin K) ℝ), u⁻¹.isUnit, ?_⟩
  rw [hUC, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- Every affine transformation `i ↦ t₀ + t₁ * xTrue i` (including `t₁ = 0`) achieves zero
subspace cost whenever `orthoCompProj U * Matrix.vandermondeMat xTrue K = 0`. -/
theorem subspaceCost_eq_zero_of_affine {N K : ℕ} {U : Matrix (Fin N) (Fin K) ℝ}
    {xTrue : Fin N → ℝ} (hU : orthoCompProj U * Matrix.vandermondeMat xTrue K = 0)
    (t₀ t₁ : ℝ) :
    subspaceCost (orthoCompProj U) K (fun i ↦ t₀ + t₁ * xTrue i) = 0 := by
  rw [subspaceCost_def, ← Matrix.vandermondeMat_mul_genUpperPascal, ← Matrix.mul_assoc, hU,
    Matrix.zero_mul, norm_zero]
  ring

/-- Full zero-locus characterization: for `2 ≤ K`, `(K - 1) ^ 2 < N`, injective `xTrue`, and
rank-`K` factorization `Y = vandermondeMat xTrue K * W = U * diagonal σ * Zᵀ`, the reduced subspace
cost vanishes at `x` if and only if `x` is an affine image `t₀ + t₁ * xTrue` (for any `t₀, t₁ : ℝ`,
including `t₁ = 0`). -/
theorem subspaceCost_eq_zero_iff {N L K : ℕ} (hK : 2 ≤ K) (hN : (K - 1) ^ 2 < N)
    {xTrue : Fin N → ℝ} (hxTrue : Function.Injective xTrue)
    {Y : Matrix (Fin N) (Fin L) ℝ} {W : Matrix (Fin K) (Fin L) ℝ}
    (hW : W.rank = K) (hYW : Y = Matrix.vandermondeMat xTrue K * W)
    {U : Matrix (Fin N) (Fin K) ℝ} {σ : Fin K → ℝ} {Z : Matrix (Fin L) (Fin K) ℝ}
    (hZ : Z.IsOrthonormalCols) (hσ : ∀ k, 0 < σ k)
    (hY : Y = U * Matrix.diagonal σ * Zᵀ) (x : Fin N → ℝ) :
    subspaceCost (orthoCompProj U) K x = 0 ↔
      ∃ t₀ t₁ : ℝ, x = fun i ↦ t₀ + t₁ * xTrue i := by
  obtain ⟨_, hPV, C, _, hUC⟩ := orthoCompProj_mul_eq_zero_of_economySVD hZ hσ hY hYW hW
  constructor
  · intro hcost
    obtain ⟨S, hS⟩ := (subspaceCost_eq_zero_iff_exists_mul x U).mp hcost
    have hVCS : Matrix.vandermondeMat xTrue K * (C * S) = Matrix.vandermondeMat x K := by
      rw [← Matrix.mul_assoc, ← hUC, ← hS]
    obtain ⟨t₀, t₁, hCS⟩ :=
      (vandermondeMat_mul_eq_iff_exists_genUpperPascal hxTrue (.inr hN)).mp ⟨x, hVCS⟩
    rw [hCS, Matrix.vandermondeMat_mul_genUpperPascal] at hVCS
    refine ⟨t₀, t₁, ?_⟩
    ext i
    have h1K : 1 < K := by omega
    have hi1 := congrFun (congrFun hVCS i) ⟨1, h1K⟩
    simpa only [Matrix.vandermondeMat_apply, Fin.val_mk, pow_one] using hi1.symm
  · rintro ⟨t₀, t₁, rfl⟩
    exact subspaceCost_eq_zero_of_affine hPV t₀ t₁

private lemma rank_vandermondeMat_const_lt {N K : ℕ} (hK : 2 ≤ K) (c : ℝ) :
    (Matrix.vandermondeMat (fun _ : Fin N ↦ c) K).rank < K := by
  by_contra hle
  have hge : K ≤ (Matrix.vandermondeMat (fun _ : Fin N ↦ c) K).rank := Nat.le_of_not_lt hle
  have hrk : (Matrix.vandermondeMat (fun _ : Fin N ↦ c) K).rank = Fintype.card (Fin K) :=
    le_antisymm
      (Matrix.vandermondeMat (fun _ : Fin N ↦ c) K).rank_le_card_width
      (by simpa only [Fintype.card_fin] using hge)
  have hinj : Function.Injective (Matrix.vandermondeMat (fun _ : Fin N ↦ c) K).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective _).mp hrk
  let v : Fin K → ℝ := fun j ↦ if (j : ℕ) = 0 then -c else if (j : ℕ) = 1 then 1 else 0
  have hmul : (Matrix.vandermondeMat (fun _ : Fin N ↦ c) K).mulVec v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermondeMat_apply, Pi.zero_apply]
    let j₀ : Fin K := ⟨0, by omega⟩
    let j₁ : Fin K := ⟨1, by omega⟩
    have hj01 : j₀ ≠ j₁ := Fin.ext_iff.ne.mpr (by simp [j₀, j₁])
    rw [← Finset.sum_subset (s₁ := ({j₀, j₁} : Finset (Fin K))) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hj01]
      simp [v, j₀, j₁]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hv0 : (j : ℕ) ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
      have hv1 : (j : ℕ) ≠ 1 := fun h ↦ hj.2 (Fin.ext h)
      simp [v, hv0, hv1]
  have hv0 : v = 0 :=
    hinj (hmul.trans (Matrix.vandermondeMat (fun _ : Fin N ↦ c) K).mulVec_zero.symm)
  have hv1 := congrFun hv0 ⟨1, by omega⟩
  simp [v] at hv1

/-- Repaired ambiguity equivalence (affine form): restricting to non-constant vectors `x` excludes
the degenerate scale `t₁ = 0`. -/
theorem subspaceCost_eq_zero_and_nonconst_iff {N L K : ℕ} (hK : 2 ≤ K) (hN : (K - 1) ^ 2 < N)
    {xTrue : Fin N → ℝ} (hxTrue : Function.Injective xTrue)
    {Y : Matrix (Fin N) (Fin L) ℝ} {W : Matrix (Fin K) (Fin L) ℝ}
    (hW : W.rank = K) (hYW : Y = Matrix.vandermondeMat xTrue K * W)
    {U : Matrix (Fin N) (Fin K) ℝ} {σ : Fin K → ℝ} {Z : Matrix (Fin L) (Fin K) ℝ}
    (hZ : Z.IsOrthonormalCols) (hσ : ∀ k, 0 < σ k)
    (hY : Y = U * Matrix.diagonal σ * Zᵀ) (x : Fin N → ℝ) :
    (subspaceCost (orthoCompProj U) K x = 0 ∧ ¬ ∃ c : ℝ, x = fun _ ↦ c) ↔
      ∃ t₀ t₁ : ℝ, t₁ ≠ 0 ∧ x = fun i ↦ t₀ + t₁ * xTrue i := by
  rw [subspaceCost_eq_zero_iff hK hN hxTrue hW hYW hZ hσ hY x]
  constructor
  · rintro ⟨⟨t₀, t₁, rfl⟩, hnc⟩
    refine ⟨t₀, t₁, ?_, rfl⟩
    rintro rfl
    exact hnc ⟨t₀, by ext i; simp⟩
  · rintro ⟨t₀, t₁, ht₁, rfl⟩
    refine ⟨⟨t₀, t₁, rfl⟩, ?_⟩
    rintro ⟨c, hc⟩
    have h2N : 2 ≤ N := by
      have h1 : 1 ≤ (K - 1) ^ 2 := one_le_pow₀ (by omega)
      omega
    have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := Fin.ext_iff.ne.mpr (by simp)
    have hx01 : xTrue ⟨0, by omega⟩ ≠ xTrue ⟨1, by omega⟩ := hxTrue.ne h01
    have hc0 := congrFun hc ⟨0, by omega⟩
    have hc1 := congrFun hc ⟨1, by omega⟩
    have heq : t₁ * xTrue ⟨0, by omega⟩ = t₁ * xTrue ⟨1, by omega⟩ := by linarith
    exact hx01 (mul_left_cancel₀ ht₁ heq)

/-- Repaired ambiguity equivalence (matrix factorization form): non-constant zero-cost vectors `x`
are equivalently those for which `Y` factors through `Matrix.vandermondeMat x K`. -/
theorem subspaceCost_eq_zero_and_nonconst_iff_exists_mul {N L K : ℕ} (hK : 2 ≤ K)
    (hN : (K - 1) ^ 2 < N) {xTrue : Fin N → ℝ} (hxTrue : Function.Injective xTrue)
    {Y : Matrix (Fin N) (Fin L) ℝ} {W : Matrix (Fin K) (Fin L) ℝ}
    (hW : W.rank = K) (hYW : Y = Matrix.vandermondeMat xTrue K * W)
    {U : Matrix (Fin N) (Fin K) ℝ} {σ : Fin K → ℝ} {Z : Matrix (Fin L) (Fin K) ℝ}
    (hZ : Z.IsOrthonormalCols) (hσ : ∀ k, 0 < σ k)
    (hY : Y = U * Matrix.diagonal σ * Zᵀ) (x : Fin N → ℝ) :
    (subspaceCost (orthoCompProj U) K x = 0 ∧ ¬ ∃ c : ℝ, x = fun _ ↦ c) ↔
      ∃ W' : Matrix (Fin K) (Fin L) ℝ, Y = Matrix.vandermondeMat x K * W' := by
  rw [subspaceCost_eq_zero_and_nonconst_iff hK hN hxTrue hW hYW hZ hσ hY x]
  constructor
  · rintro ⟨t₀, t₁, ht₁, rfl⟩
    refine ⟨Matrix.genUpperPascal K (-t₀ / t₁) t₁⁻¹ * W, ?_⟩
    rw [← Matrix.vandermondeMat_mul_genUpperPascal, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.genUpperPascal K t₀ t₁),
      Matrix.genUpperPascal_mul_inv K ht₁, Matrix.one_mul, hYW]
  · rintro ⟨W', hYW'⟩
    have hKN : K ≤ N := by
      have hpow : K - 1 ≤ (K - 1) ^ 2 := Nat.le_self_pow (by omega) (K - 1)
      omega
    have hVtrue_rk : (Matrix.vandermondeMat xTrue K).rank = Fintype.card (Fin K) :=
      (Matrix.rank_vandermondeMat_of_injective hxTrue
        (by simpa only [Fintype.card_fin] using hKN)).trans (Fintype.card_fin K).symm
    have hY_rk : Y.rank = K := by
      rw [hYW, Matrix.rank_mul_eq_right_of_rank_eq_card _ _ hVtrue_rk, hW]
    have hVx_rk : (Matrix.vandermondeMat x K).rank = K := by
      refine le_antisymm ?_ ?_
      · simpa only [Fintype.card_fin] using (Matrix.vandermondeMat x K).rank_le_card_width
      · have hle := Matrix.rank_mul_le_left (Matrix.vandermondeMat x K) W'
        rwa [← hYW', hY_rk] at hle
    have hnc : ¬ ∃ c : ℝ, x = fun _ ↦ c := by
      rintro ⟨c, rfl⟩
      exact (rank_vandermondeMat_const_lt hK c).ne hVx_rk
    have hrange_Y : LinearMap.range Y.mulVecLin =
        LinearMap.range (Matrix.vandermondeMat x K).mulVecLin := by
      have hY_rk' : Y.rank = Fintype.card (Fin K) := hY_rk.trans (Fintype.card_fin K).symm
      exact (Matrix.range_left_factor_eq hY_rk' hYW').symm
    let Zright : Matrix (Fin L) (Fin K) ℝ := Z * Matrix.diagonal (fun k ↦ (σ k)⁻¹)
    have hDZright : (Matrix.diagonal σ * Zᵀ) * Zright = 1 := by
      dsimp [Zright]
      have hZgram : Zᵀ * Z = 1 := (Matrix.isOrthonormalCols_iff).mp hZ
      calc
        (Matrix.diagonal σ * Zᵀ) * (Z * Matrix.diagonal (fun k ↦ (σ k)⁻¹))
            = Matrix.diagonal σ * (Zᵀ * Z) * Matrix.diagonal (fun k ↦ (σ k)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal σ * Matrix.diagonal (fun k ↦ (σ k)⁻¹) := by
              rw [hZgram, Matrix.mul_one]
        _ = 1 := by
              rw [Matrix.diagonal_mul_diagonal]
              ext i j
              by_cases hij : i = j
              · subst hij; simp [(hσ i).ne']
              · simp [hij]
    have hU_eq : U = Y * Zright := by
      rw [hY, Matrix.mul_assoc U (Matrix.diagonal σ) Zᵀ, Matrix.mul_assoc, hDZright, Matrix.mul_one]
    have hrange_UY : LinearMap.range U.mulVecLin = LinearMap.range Y.mulVecLin := by
      apply le_antisymm
      · rw [hU_eq, Matrix.mulVecLin_mul]
        exact LinearMap.range_comp_le_range _ _
      · rw [hY, Matrix.mul_assoc U (Matrix.diagonal σ) Zᵀ, Matrix.mulVecLin_mul]
        exact LinearMap.range_comp_le_range _ _
    obtain ⟨S, hS⟩ := Matrix.exists_mul_eq_of_range_le (fun j ↦ by
      rw [hrange_UY, hrange_Y]
      exact Matrix.col_mem_range_mulVecLin _ j)
    have hcost : subspaceCost (orthoCompProj U) K x = 0 :=
      (subspaceCost_eq_zero_iff_exists_mul x U).mpr ⟨S, hS.symm⟩
    obtain ⟨t₀, t₁, rfl⟩ :=
      (subspaceCost_eq_zero_iff hK hN hxTrue hW hYW hZ hσ hY x).mp hcost
    refine ⟨t₀, t₁, ?_, rfl⟩
    rintro rfl
    exact hnc ⟨t₀, by ext i; simp⟩

end EconomySVDAndAmbiguity

/-! ### 3. Convexity for `K = 2` vs. non-convexity for `K = 3` (Section 3.2) -/

section ConvexityAnalysis

private lemma entry_vandermondeTwo_affine {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) (j : Fin 2) {x y : Fin N → ℝ} {a b : ℝ} (hab : a + b = 1) :
    (P * Matrix.vandermondeMat (a • x + b • y) 2) i j =
      a * (P * Matrix.vandermondeMat x 2) i j + b * (P * Matrix.vandermondeMat y 2) i j := by
  fin_cases j
  · simp only [Matrix.mul_apply, Matrix.vandermondeMat_apply, pow_zero, mul_one]
    calc
      ∑ m : Fin N, P i m = (a + b) * ∑ m : Fin N, P i m := by rw [hab, one_mul]
      _ = a * ∑ m : Fin N, P i m + b * ∑ m : Fin N, P i m := add_mul a b _
  · simp only [Matrix.mul_apply, Matrix.vandermondeMat_apply, pow_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring

/-- For polynomial order `K - 1 = 1` (`K = 2`), `subspaceCost P 2` is convex on `Fin N → ℝ`. -/
theorem convexOn_subspaceCost_two {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) :
    ConvexOn ℝ Set.univ (subspaceCost P 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp_rw [subspaceCost_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    ← sq]
  have hterm : ∀ (i : Fin N) (j : Fin 2),
      ((P * Matrix.vandermondeMat (a • x + b • y) 2) i j) ^ 2 ≤
        a * ((P * Matrix.vandermondeMat x 2) i j) ^ 2 +
          b * ((P * Matrix.vandermondeMat y 2) i j) ^ 2 := by
    intro i j
    rw [entry_vandermondeTwo_affine P i j hab]
    have hdiff :
        a * ((P * Matrix.vandermondeMat x 2) i j) ^ 2 +
            b * ((P * Matrix.vandermondeMat y 2) i j) ^ 2 -
          (a * (P * Matrix.vandermondeMat x 2) i j +
            b * (P * Matrix.vandermondeMat y 2) i j) ^ 2 =
          a * b * ((P * Matrix.vandermondeMat x 2) i j -
            (P * Matrix.vandermondeMat y 2) i j) ^ 2 := by
      have hb' : b = 1 - a := eq_sub_of_add_eq' hab
      subst hb'
      ring
    have hnonneg :
        0 ≤ a * b * ((P * Matrix.vandermondeMat x 2) i j -
          (P * Matrix.vandermondeMat y 2) i j) ^ 2 := by
      positivity
    linarith
  have hsum :
      ∑ i : Fin N, ∑ j : Fin 2, ((P * Matrix.vandermondeMat (a • x + b • y) 2) i j) ^ 2 ≤
        a * (∑ i : Fin N, ∑ j : Fin 2, ((P * Matrix.vandermondeMat x 2) i j) ^ 2) +
          b * (∑ i : Fin N, ∑ j : Fin 2, ((P * Matrix.vandermondeMat y 2) i j) ^ 2) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
  dsimp only [smul_eq_mul]
  linarith

/-- For polynomial order `K - 1 = 1` (`K = 2`), the joint subspace fitting loss
`(x, S) ↦ subspaceFittingLoss (Matrix.vandermondeMat x 2) U S` is convex on
`(Fin N → ℝ) × Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem convexOn_subspaceFittingLoss_two {N : ℕ} (U : Matrix (Fin N) (Fin 2) ℝ) :
    ConvexOn ℝ Set.univ (fun p : (Fin N → ℝ) × Matrix (Fin 2) (Fin 2) ℝ ↦
      subspaceFittingLoss (Matrix.vandermondeMat p.1 2) U p.2) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp_rw [subspaceFittingLoss_def, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, ← sq]
  have hentry : ∀ (i : Fin N) (j : Fin 2),
      (Matrix.vandermondeMat (a • p₁.1 + b • p₂.1) 2 - U * (a • p₁.2 + b • p₂.2)) i j =
        a * (Matrix.vandermondeMat p₁.1 2 - U * p₁.2) i j +
          b * (Matrix.vandermondeMat p₂.1 2 - U * p₂.2) i j := by
    intro i j
    have hV := entry_vandermondeTwo_affine (1 : Matrix (Fin N) (Fin N) ℝ) i j
      (x := p₁.1) (y := p₂.1) hab
    rw [Matrix.one_mul, Matrix.one_mul, Matrix.one_mul] at hV
    have hU : (U * (a • p₁.2 + b • p₂.2)) i j =
        a * (U * p₁.2) i j + b * (U * p₂.2) i j := by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
      rfl
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, hV, hU]
    ring
  have hterm : ∀ (i : Fin N) (j : Fin 2),
      ((Matrix.vandermondeMat (a • p₁.1 + b • p₂.1) 2 -
          U * (a • p₁.2 + b • p₂.2)) i j) ^ 2 ≤
        a * ((Matrix.vandermondeMat p₁.1 2 - U * p₁.2) i j) ^ 2 +
          b * ((Matrix.vandermondeMat p₂.1 2 - U * p₂.2) i j) ^ 2 := by
    intro i j
    rw [hentry i j]
    have hdiff :
        a * ((Matrix.vandermondeMat p₁.1 2 - U * p₁.2) i j) ^ 2 +
            b * ((Matrix.vandermondeMat p₂.1 2 - U * p₂.2) i j) ^ 2 -
          (a * (Matrix.vandermondeMat p₁.1 2 - U * p₁.2) i j +
            b * (Matrix.vandermondeMat p₂.1 2 - U * p₂.2) i j) ^ 2 =
          a * b * ((Matrix.vandermondeMat p₁.1 2 - U * p₁.2) i j -
            (Matrix.vandermondeMat p₂.1 2 - U * p₂.2) i j) ^ 2 := by
      have hb' : b = 1 - a := eq_sub_of_add_eq' hab
      subst hb'
      ring
    have hnonneg :
        0 ≤ a * b * ((Matrix.vandermondeMat p₁.1 2 - U * p₁.2) i j -
          (Matrix.vandermondeMat p₂.1 2 - U * p₂.2) i j) ^ 2 := by
      positivity
    linarith
  have hsum :
      ∑ i : Fin N, ∑ j : Fin 2,
          ((Matrix.vandermondeMat (a • p₁.1 + b • p₂.1) 2 -
            U * (a • p₁.2 + b • p₂.2)) i j) ^ 2 ≤
        a * (∑ i : Fin N, ∑ j : Fin 2, ((Matrix.vandermondeMat p₁.1 2 - U * p₁.2) i j) ^ 2) +
          b * (∑ i : Fin N, ∑ j : Fin 2, ((Matrix.vandermondeMat p₂.1 2 - U * p₂.2) i j) ^ 2) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
  dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hsum ⊢
  linarith

/-- For polynomial order `K - 1 = 1` (`K = 2`) and any fixed `S`, the partial subspace fitting
loss `x ↦ subspaceFittingLoss (Matrix.vandermondeMat x 2) U S` is convex on `Fin N → ℝ`. -/
theorem convexOn_subspaceFittingLoss_two_left {N : ℕ} (U : Matrix (Fin N) (Fin 2) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    ConvexOn ℝ Set.univ (fun x : Fin N → ℝ ↦
      subspaceFittingLoss (Matrix.vandermondeMat x 2) U S) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := (convexOn_subspaceFittingLoss_two U).2
    (Set.mem_univ (x, S)) (Set.mem_univ (y, S)) ha hb hab
  have hS : a • S + b • S = S := by
    rw [← add_smul, hab, one_smul]
  simpa only [Prod.smul_mk, Prod.mk_add_mk, hS] using h

/-- Non-convexity of `subspaceCost (orthoCompProj U) K` implies joint non-convexity of
`(x, S) ↦ subspaceFittingLoss (Matrix.vandermondeMat x K) U S`. -/
theorem not_convexOn_subspaceFittingLoss_of_not_convexOn_subspaceCost {N K : ℕ}
    {U : Matrix (Fin N) (Fin K) ℝ}
    (h : ¬ ConvexOn ℝ Set.univ (subspaceCost (orthoCompProj U) K)) :
    ¬ ConvexOn ℝ Set.univ (fun p : (Fin N → ℝ) × Matrix (Fin K) (Fin K) ℝ ↦
      subspaceFittingLoss (Matrix.vandermondeMat p.1 K) U p.2) := by
  intro hconv
  apply h
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let Sx : Matrix (Fin K) (Fin K) ℝ := U.pinv * Matrix.vandermondeMat x K
  let Sy : Matrix (Fin K) (Fin K) ℝ := U.pinv * Matrix.vandermondeMat y K
  have hineq := hconv.2 (Set.mem_univ (x, Sx)) (Set.mem_univ (y, Sy)) ha hb hab
  dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hineq
  have hle := subspaceCost_le_subspaceFittingLoss (a • x + b • y) U (a • Sx + b • Sy)
  rw [subspaceFittingLoss_pinv_eq x U, subspaceFittingLoss_pinv_eq y U] at hineq
  exact hle.trans hineq

/-- For quadratic polynomials (`K = 3`), `subspaceCost (orthoCompProj U) 3` is not convex for
any economy SVD `(U, σ, Z)` of a rank-`3` blind polynomial observation matrix
`Y = Matrix.vandermondeMat ![0, 1, 2, 3, 4] 3 * W` (`N = 5 > (3 - 1) ^ 2`). -/
theorem not_convexOn_subspaceCost_three_of_economySVD {L : ℕ}
    {W : Matrix (Fin 3) (Fin L) ℝ} (hW : W.rank = 3)
    {Y : Matrix (Fin 5) (Fin L) ℝ}
    (hYW : Y = Matrix.vandermondeMat (![0, 1, 2, 3, 4] : Fin 5 → ℝ) 3 * W)
    {U : Matrix (Fin 5) (Fin 3) ℝ} {σ : Fin 3 → ℝ} {Z : Matrix (Fin L) (Fin 3) ℝ}
    (hZ : Z.IsOrthonormalCols) (hσ : ∀ k, 0 < σ k)
    (hY : Y = U * Matrix.diagonal σ * Zᵀ) :
    ¬ ConvexOn ℝ Set.univ (subspaceCost (orthoCompProj U) 3) := by
  let xTrue : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
  let V : Matrix (Fin 5) (Fin 3) ℝ := Matrix.vandermondeMat xTrue 3
  obtain ⟨_, hPV, C, hCunit, hUC⟩ := orthoCompProj_mul_eq_zero_of_economySVD hZ hσ hY hYW hW
  have hxTrue : Function.Injective xTrue := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [xTrue]
  have hVinj : Function.Injective V.mulVec :=
    Matrix.mulVec_injective_vandermondeMat_of_injective hxTrue (by norm_num)
  have hCinj : Function.Injective C.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hCunit
  have hUinj : Function.Injective U.mulVec := by
    rw [hUC]
    intro u₁ u₂ hu
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hu
    exact hCinj (hVinj hu)
  have hUpinv : U.pinv = (Uᵀ * U)⁻¹ * Uᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hUinj
  have hP_fix : ∀ v : Fin 5 → ℝ, Vᵀ *ᵥ v = 0 → orthoCompProj U *ᵥ v = v := by
    intro v hv
    have hUv : Uᵀ *ᵥ v = 0 := by
      rw [hUC, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    rw [orthoCompProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hUpinv, ← Matrix.mulVec_mulVec, hUv, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
  let v₃ : Fin 5 → ℝ := ![-1, 2, 0, -2, 1]
  let v₄ : Fin 5 → ℝ := ![1, -4, 6, -4, 1]
  have hV_v3 : Vᵀ *ᵥ v₃ = 0 := by
    ext j
    fin_cases j <;>
      simp [V, xTrue, v₃, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        Matrix.vandermondeMat_apply] <;>
      norm_num
  have hV_v4 : Vᵀ *ᵥ v₄ = 0 := by
    ext j
    fin_cases j <;>
      simp [V, xTrue, v₄, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        Matrix.vandermondeMat_apply] <;>
      norm_num
  have hPv3 : orthoCompProj U *ᵥ v₃ = v₃ := hP_fix v₃ hV_v3
  have hPv4 : orthoCompProj U *ᵥ v₄ = v₄ := hP_fix v₄ hV_v4
  have hPV_mulVec : ∀ c : Fin 3 → ℝ, orthoCompProj U *ᵥ (V *ᵥ c) = 0 := fun c ↦ by
    rw [Matrix.mulVec_mulVec, hPV, Matrix.zero_mulVec]
  let e₀ : Fin 5 → ℝ := ![1, 0, 0, 0, 0]
  let e₁ : Fin 5 → ℝ := ![0, 1, 0, 0, 0]
  let p₀ : Fin 5 → ℝ := (-1 / 10 : ℝ) • v₃ + (1 / 70 : ℝ) • v₄
  let p₁ : Fin 5 → ℝ := (1 / 5 : ℝ) • v₃ + (-2 / 35 : ℝ) • v₄
  have he0 : e₀ = V *ᵥ ![31 / 35, -27 / 35, 5 / 35] + p₀ := by
    ext i
    fin_cases i <;>
      simp [e₀, V, xTrue, p₀, v₃, v₄, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.vandermondeMat_apply] <;>
      norm_num
  have he1 : e₁ = V *ᵥ ![9 / 35, 13 / 70, -5 / 70] + p₁ := by
    ext i
    fin_cases i <;>
      simp [e₁, V, xTrue, p₁, v₃, v₄, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.vandermondeMat_apply] <;>
      norm_num
  have hPe0 : orthoCompProj U *ᵥ e₀ = p₀ := by
    rw [he0, Matrix.mulVec_add, hPV_mulVec, zero_add]
    dsimp [p₀]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hPv3, hPv4]
  have hPe1 : orthoCompProj U *ᵥ e₁ = p₁ := by
    rw [he1, Matrix.mulVec_add, hPV_mulVec, zero_add]
    dsimp [p₁]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hPv3, hPv4]
  have hones : (fun _ : Fin 5 ↦ (1 : ℝ)) = V *ᵥ ![1, 0, 0] := by
    ext i
    fin_cases i <;>
      simp [V, xTrue, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vandermondeMat_apply]
  have hPones : orthoCompProj U *ᵥ (fun _ : Fin 5 ↦ (1 : ℝ)) = 0 := by
    rw [hones, hPV_mulVec]
  have hcost_eval : ∀ (z : Fin 5 → ℝ) (a₀ a₁ b₀ b₁ : ℝ),
      z = a₀ • e₀ + a₁ • e₁ → (fun i ↦ z i ^ 2) = b₀ • e₀ + b₁ • e₁ →
      subspaceCost (orthoCompProj U) 3 z =
        (1 / 2 : ℝ) * (∑ i : Fin 5, (a₀ • p₀ + a₁ • p₁) i ^ 2 +
          ∑ i : Fin 5, (b₀ • p₀ + b₁ • p₁) i ^ 2) := by
    intro z a₀ a₁ b₀ b₁ hz1 hz2
    rw [subspaceCost_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [← sq]
    have hcol : ∀ (i : Fin 5) (j : Fin 3),
        (orthoCompProj U * Matrix.vandermondeMat z 3) i j =
          (orthoCompProj U *ᵥ (fun r ↦ Matrix.vandermondeMat z 3 r j)) i :=
      fun _ _ ↦ rfl
    have hc0 : ∀ i : Fin 5, (orthoCompProj U * Matrix.vandermondeMat z 3) i 0 = 0 := by
      intro i
      rw [hcol i 0]
      have hv0 : (fun r : Fin 5 ↦ Matrix.vandermondeMat z 3 r 0) = fun _ ↦ 1 := by
        ext r; simp [Matrix.vandermondeMat_apply]
      rw [hv0, hPones, Pi.zero_apply]
    have hc1 : ∀ i : Fin 5,
        (orthoCompProj U * Matrix.vandermondeMat z 3) i 1 = (a₀ • p₀ + a₁ • p₁) i := by
      intro i
      rw [hcol i 1]
      have hv1 : (fun r : Fin 5 ↦ Matrix.vandermondeMat z 3 r 1) = z := by
        ext r; simp [Matrix.vandermondeMat_apply]
      rw [hv1, hz1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hPe0, hPe1]
    have hc2 : ∀ i : Fin 5,
        (orthoCompProj U * Matrix.vandermondeMat z 3) i 2 = (b₀ • p₀ + b₁ • p₁) i := by
      intro i
      rw [hcol i 2]
      have hv2 : (fun r : Fin 5 ↦ Matrix.vandermondeMat z 3 r 2) = fun r ↦ z r ^ 2 := by
        ext r; simp [Matrix.vandermondeMat_apply]
      rw [hv2, hz2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hPe0, hPe1]
    rw [Finset.sum_comm]
    simp only [Fin.sum_univ_three, hc0, hc1, hc2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, zero_add]
  let x : Fin 5 → ℝ := ![2, -1, 0, 0, 0]
  let y : Fin 5 → ℝ := ![2, 1, 0, 0, 0]
  have hx1 : x = (2 : ℝ) • e₀ + (-1 : ℝ) • e₁ := by
    ext i; fin_cases i <;> simp [x, e₀, e₁]
  have hx2 : (fun i ↦ x i ^ 2) = (4 : ℝ) • e₀ + (1 : ℝ) • e₁ := by
    ext i; fin_cases i <;> simp [x, e₀, e₁]; norm_num
  have hy1 : y = (2 : ℝ) • e₀ + (1 : ℝ) • e₁ := by
    ext i; fin_cases i <;> simp [y, e₀, e₁]
  have hy2 : (fun i ↦ y i ^ 2) = (4 : ℝ) • e₀ + (1 : ℝ) • e₁ := by
    ext i; fin_cases i <;> simp [y, e₀, e₁]; norm_num
  have hm1 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (2 : ℝ) • e₀ + (0 : ℝ) • e₁ := by
    ext i; fin_cases i <;> simp [x, y, e₀, e₁]; norm_num
  have hm2 : (fun i ↦ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i ^ 2) =
      (4 : ℝ) • e₀ + (0 : ℝ) • e₁ := by
    ext i; fin_cases i <;> simp [x, y, e₀, e₁]; norm_num
  have hcx : subspaceCost (orthoCompProj U) 3 x = 44 / 35 := by
    rw [hcost_eval x 2 (-1) 4 1 hx1 hx2]
    simp only [Fin.sum_univ_five, Pi.add_apply, Pi.smul_apply, smul_eq_mul, p₀, p₁, v₃, v₄,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four]
    norm_num
  have hcy : subspaceCost (orthoCompProj U) 3 y = 8 / 35 := by
    rw [hcost_eval y 2 1 4 1 hy1 hy2]
    simp only [Fin.sum_univ_five, Pi.add_apply, Pi.smul_apply, smul_eq_mul, p₀, p₁, v₃, v₄,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four]
    norm_num
  have hcm : subspaceCost (orthoCompProj U) 3 ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = 40 / 35 := by
    rw [hcost_eval _ 2 0 4 0 hm1 hm2]
    simp only [Fin.sum_univ_five, Pi.add_apply, Pi.smul_apply, smul_eq_mul, p₀, p₁, v₃, v₄,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four]
    norm_num
  intro hconv
  have hconv_ineq := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only [smul_eq_mul] at hconv_ineq
  rw [hcx, hcy, hcm] at hconv_ineq
  norm_num at hconv_ineq

/-- For quadratic polynomials (`K = 3`), the fixed-`S` subspace fitting loss
`x ↦ subspaceFittingLoss (Matrix.vandermondeMat x 3) U S` at
`S = U.pinv * Matrix.vandermondeMat ![0, 1, 2, 3, 4] 3` (which satisfies `U * S = V(xTrue)`) is
not convex for any economy SVD `(U, σ, Z)` of a rank-`3` blind polynomial observation matrix
`Y = Matrix.vandermondeMat ![0, 1, 2, 3, 4] 3 * W`. -/
theorem not_convexOn_subspaceFittingLoss_three_left_of_economySVD {L : ℕ}
    {W : Matrix (Fin 3) (Fin L) ℝ} (hW : W.rank = 3)
    {Y : Matrix (Fin 5) (Fin L) ℝ}
    (hYW : Y = Matrix.vandermondeMat (![0, 1, 2, 3, 4] : Fin 5 → ℝ) 3 * W)
    {U : Matrix (Fin 5) (Fin 3) ℝ} {σ : Fin 3 → ℝ} {Z : Matrix (Fin L) (Fin 3) ℝ}
    (hZ : Z.IsOrthonormalCols) (hσ : ∀ k, 0 < σ k)
    (hY : Y = U * Matrix.diagonal σ * Zᵀ) :
    let S : Matrix (Fin 3) (Fin 3) ℝ :=
      U.pinv * Matrix.vandermondeMat (![0, 1, 2, 3, 4] : Fin 5 → ℝ) 3
    ¬ ConvexOn ℝ Set.univ (fun x : Fin 5 → ℝ ↦
      subspaceFittingLoss (Matrix.vandermondeMat x 3) U S) := by
  intro S hconv
  let xTrue : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
  obtain ⟨_, hPV, _, _, _⟩ := orthoCompProj_mul_eq_zero_of_economySVD hZ hσ hY hYW hW
  have hUS : U * S = Matrix.vandermondeMat xTrue 3 := by
    rw [orthoCompProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] at hPV
    exact (sub_eq_zero.mp hPV).symm
  have hloss_eq : ∀ x : Fin 5 → ℝ,
      subspaceFittingLoss (Matrix.vandermondeMat x 3) U S =
        (1 / 2 : ℝ) * ∑ i : Fin 5, ∑ j : Fin 3,
          (x i ^ (j : ℕ) - xTrue i ^ (j : ℕ)) ^ 2 := by
    intro x
    rw [subspaceFittingLoss_def, hUS, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [← sq, Matrix.sub_apply, Matrix.vandermondeMat_apply]
  let xa : Fin 5 → ℝ := ![0, 1, 2, 3, -4]
  let xb : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
  have hxm : (1 / 2 : ℝ) • xa + (1 / 2 : ℝ) • xb = ![0, 1, 2, 3, 0] := by
    ext i
    fin_cases i <;> simp [xa, xb] <;> norm_num
  have hxa : subspaceFittingLoss (Matrix.vandermondeMat xa 3) U S = 32 := by
    rw [hloss_eq xa]
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      xa, xTrue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four]
    norm_num
  have hxb : subspaceFittingLoss (Matrix.vandermondeMat xb 3) U S = 0 := by
    rw [hloss_eq xb]
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      xb, xTrue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four]
    norm_num
  have hxm_val :
      subspaceFittingLoss (Matrix.vandermondeMat ((1 / 2 : ℝ) • xa + (1 / 2 : ℝ) • xb) 3) U S =
        136 := by
    rw [hxm, hloss_eq]
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      xTrue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four]
    norm_num
  have hineq := hconv.2 (Set.mem_univ xa) (Set.mem_univ xb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only [smul_eq_mul] at hineq
  rw [hxa, hxb, hxm_val] at hineq
  norm_num at hineq

/-- For quadratic polynomials (`K = 3`), there exists an economy SVD `(U, σ, Z)` of the
non-degenerate `N = 5, K = 3, L = 3` Vandermonde observation matrix `Y = V(![0, 1, 2, 3, 4]) * 1`
for which both `subspaceCost (orthoCompProj U) 3` and the joint variable-projection objective
`(x, S) ↦ subspaceFittingLoss (Matrix.vandermondeMat x 3) U S` fail to be convex. -/
theorem not_convexOn_subspaceCost_three :
    let xTrue : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    let W : Matrix (Fin 3) (Fin 3) ℝ := 1
    let Y : Matrix (Fin 5) (Fin 3) ℝ := Matrix.vandermondeMat xTrue 3 * W
    ∃ (U : Matrix (Fin 5) (Fin 3) ℝ) (σ : Fin 3 → ℝ) (Z : Matrix (Fin 3) (Fin 3) ℝ),
      U.IsOrthonormalCols ∧ Z.IsOrthonormalCols ∧ (∀ k, 0 < σ k) ∧
        Y = U * Matrix.diagonal σ * Zᵀ ∧
        ¬ ConvexOn ℝ Set.univ (subspaceCost (orthoCompProj U) 3) ∧
        ¬ ConvexOn ℝ Set.univ (fun p : (Fin 5 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ ↦
          subspaceFittingLoss (Matrix.vandermondeMat p.1 3) U p.2) := by
  intro xTrue W Y
  have hxTrue : Function.Injective xTrue := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [xTrue]
  have hW : W.rank = 3 := by
    dsimp [W]
    rw [Matrix.rank_one, Fintype.card_fin]
  have hV_rk : (Matrix.vandermondeMat xTrue 3).rank = Fintype.card (Fin 3) :=
    (Matrix.rank_vandermondeMat_of_injective hxTrue (by norm_num)).trans (Fintype.card_fin 3).symm
  have hY_rk : Y.rank = 3 := by
    dsimp [Y]
    rw [Matrix.rank_mul_eq_right_of_rank_eq_card _ _ hV_rk, hW]
  obtain ⟨U, σ, Z, hU, hZ, hσ, hY⟩ :=
    exists_economySVD_of_fullRank Y (by norm_num) (by norm_num) hY_rk
  have hnot_cost := not_convexOn_subspaceCost_three_of_economySVD hW rfl hZ hσ hY
  exact ⟨U, σ, Z, hU, hZ, hσ, hY, hnot_cost,
    not_convexOn_subspaceFittingLoss_of_not_convexOn_subspaceCost hnot_cost⟩

end ConvexityAnalysis

/-! ### 4. Remarks 1 & 2: Structural comparison with DoA / MUSIC array manifold models -/

section DoAComparison

/-- Array steering matrix `A(θ)` in Direction-of-Arrival (DoA) estimation (`M` sensors, `N`
sources), where column `n` is the Vandermonde steering vector `[1, exp(I * θ n), ...,
exp(I * (M - 1) * θ n)]ᵀ` depending solely on the single scalar angle parameter `θ n`. -/
noncomputable def doaSteeringMat (M : ℕ) {N : ℕ} (θ : Fin N → ℝ) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ Complex.exp (Complex.I * (θ n : ℂ)) ^ (m : ℕ)

/-- Definitional expansion of `doaSteeringMat`. -/
theorem doaSteeringMat_def (M : ℕ) {N : ℕ} (θ : Fin N → ℝ) :
    doaSteeringMat M θ =
      Matrix.of fun (m : Fin M) n ↦ Complex.exp (Complex.I * (θ n : ℂ)) ^ (m : ℕ) :=
  rfl

/-- Entry formula for `doaSteeringMat`. -/
@[simp]
theorem doaSteeringMat_apply (M : ℕ) {N : ℕ} (θ : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    doaSteeringMat M θ m n = Complex.exp (Complex.I * (θ n : ℂ)) ^ (m : ℕ) :=
  rfl

/-- MUSIC spatial-spectrum objective `(1 / 2 : ℝ) * ‖P * doaSteeringMat M θ‖ ^ 2`. -/
noncomputable def musicDoACost {M N : ℕ} (P : Matrix (Fin M) (Fin M) ℂ) (θ : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖P * doaSteeringMat M θ‖ ^ 2

/-- Definitional expansion of `musicDoACost`. -/
theorem musicDoACost_def {M N : ℕ} (P : Matrix (Fin M) (Fin M) ℂ) (θ : Fin N → ℝ) :
    musicDoACost P θ = (1 / 2 : ℝ) * ‖P * doaSteeringMat M θ‖ ^ 2 :=
  rfl

/-- Decoupling of the MUSIC DoA cost into `N` independent one-dimensional column energies
`(1 / 2 : ℝ) * ∑ n : Fin N, ∑ m : Fin M, ‖(P * doaSteeringMat M θ) m n‖ ^ 2`, contrasting with
`subspaceCost` where every column of `Matrix.vandermondeMat x K` couples all `N` coordinates of
`x`. -/
theorem musicDoACost_eq_sum {M N : ℕ} (P : Matrix (Fin M) (Fin M) ℂ) (θ : Fin N → ℝ) :
    musicDoACost P θ =
      (1 / 2 : ℝ) * ∑ n : Fin N, ∑ m : Fin M,
        ‖∑ r : Fin M, P m r * Complex.exp (Complex.I * (θ n : ℂ)) ^ (r : ℕ)‖ ^ 2 := by
  rw [musicDoACost_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp_rw [Complex.normSq_eq_norm_sq, Matrix.mul_apply, doaSteeringMat_apply]
  rw [Finset.sum_comm]

end DoAComparison

end Papers.arxiv_2210_11874
