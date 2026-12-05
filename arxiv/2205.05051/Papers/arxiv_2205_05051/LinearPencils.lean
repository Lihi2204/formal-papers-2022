module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadym Koval, Patryk Pagacz, "Matrix pencils
   with the numerical range equal to the whole complex plane", arXiv:2205.05051 (v1),
   https://arxiv.org/abs/2205.05051, DOI: https://doi.org/10.1016/j.laa.2022.10.021. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.JointNumericalRange
public import Papers.arxiv_2205_05051.Defs

import PaperLib.Analysis.Matrix.SimultaneousCongruence
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linear Matrix Pencils with Universal Numerical Range

This module formalizes Section 2 (together with the corresponding linear-pencil results announced in
the Abstract and Section 1) of Koval and Pagacz, *Matrix pencils with the numerical range equal to
the whole complex plane* (`arXiv:2205.05051v1`): a $2 \times 2$ non-isotropic pencil with
$W(A\lambda + B) = \mathbb{C}$, the characterization
$W(A\lambda + B) = \mathbb{C} \iff 0 \in \mathrm{conv}\, W(A, B)$ for all finite dimensions, and
one-Hermitian ($3 \le N$) and two-Hermitian (arbitrary $N$) corollaries including
$W(A\lambda + B) \neq \mathbb{R}$, together with joint-hypothesis non-vacuity witnesses.

## Main declarations

All public declarations below live in `Papers.arxiv_2205_05051`:

- `Papers.arxiv_2205_05051.ex2x2MatrixA`, `Papers.arxiv_2205_05051.ex2x2MatrixA_def`,
  `Papers.arxiv_2205_05051.ex2x2MatrixB`, `Papers.arxiv_2205_05051.ex2x2MatrixB_def`,
  `Papers.arxiv_2205_05051.isHermitian_ex2x2MatrixB`,
  `Papers.arxiv_2205_05051.not_hasCommonIsotropicVec_ex2x2`,
  `Papers.arxiv_2205_05051.pencilNumericalRange_ex2x2_eq_univ`,
  `Papers.arxiv_2205_05051.exists_fin_two_pencilNumericalRange_eq_univ_without_isotropic`.
- `Papers.arxiv_2205_05051.hasCommonIsotropicVec_iff_zero_mem_jointNumericalRange`,
  `Papers.arxiv_2205_05051.hasCommonIsotropicVec_pair_iff_zero_mem_pairNumericalRange`,
  `Papers.arxiv_2205_05051.zero_mem_convexHull_hermitian_of_zero_mem_convexHull_pair`,
  `Papers.arxiv_2205_05051.pencilNumericalRange_eq_univ_iff_zero_mem_convexHull`.
- One-Hermitian ($3 \le N$) corollaries in `Papers.arxiv_2205_05051`:
  `hasCommonIsotropicVec_of_pencilNumericalRange_eq_univ_of_isHermitian_or`,
  `pencilNumericalRange_eq_univ_iff_hasCommonIsotropicVec_of_isHermitian_or`,
  `Papers.arxiv_2205_05051.exists_fin_three_one_hermitian_nonvacuity`.
- `Papers.arxiv_2205_05051.hasCommonIsotropicVec_of_range_ofReal_subset_pencilNumericalRange`,
  `Papers.arxiv_2205_05051.hasCommonIsotropicVec_of_pencilNumericalRange_eq_univ_of_isHermitian`,
  `Papers.arxiv_2205_05051.pencilNumericalRange_eq_univ_iff_hasCommonIsotropicVec_of_isHermitian`,
  `Papers.arxiv_2205_05051.pencilNumericalRange_ne_range_ofReal_of_isHermitian`,
  `Papers.arxiv_2205_05051.exists_fin_three_two_hermitian_nonvacuity`.

## Source correspondence

- `numericalRange.tex` (`arXiv:2205.05051v1`):
  - `\label{ex2x2}` (Section 2, lines 127--143): `ex2x2MatrixA`, `ex2x2MatrixA_def`,
    `ex2x2MatrixB`, `ex2x2MatrixB_def`, `isHermitian_ex2x2MatrixB`,
    `not_hasCommonIsotropicVec_ex2x2`, `pencilNumericalRange_ex2x2_eq_univ`,
    `exists_fin_two_pencilNumericalRange_eq_univ_without_isotropic`.
  - `\label{convIso}` (Abstract, line 51 & Section 2, lines 147--188, including line 151):
    `hasCommonIsotropicVec_iff_zero_mem_jointNumericalRange`,
    `hasCommonIsotropicVec_pair_iff_zero_mem_pairNumericalRange`,
    `zero_mem_convexHull_hermitian_of_zero_mem_convexHull_pair`,
    `pencilNumericalRange_eq_univ_iff_zero_mem_convexHull`.
  - `\label{3hermitian}` (Section 2, lines 197--202 & Section 1, lines 94--95):
    `hasCommonIsotropicVec_of_pencilNumericalRange_eq_univ_of_isHermitian_or`,
    `pencilNumericalRange_eq_univ_iff_hasCommonIsotropicVec_of_isHermitian_or`,
    `hasCommonIsotropicVec_of_pencilNumericalRange_eq_univ_of_isHermitian`,
    `pencilNumericalRange_eq_univ_iff_hasCommonIsotropicVec_of_isHermitian`,
    `exists_fin_three_one_hermitian_nonvacuity`.
  - `\label{CorForBebiano}` (Section 2, lines 206--212 & Section 1, line 110):
    `hasCommonIsotropicVec_of_range_ofReal_subset_pencilNumericalRange`,
    `pencilNumericalRange_ne_range_ofReal_of_isHermitian`,
    `exists_fin_three_two_hermitian_nonvacuity`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_05051

open scoped InnerProductSpace Polynomial Matrix ComplexOrder

/-! ### Private Algebraic and Convex-Geometry Helpers -/

section PrivateHelpers

private lemma inner_toEuclideanLin_eq_dotProduct_self {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ⟪x, M.toEuclideanLin x⟫_ℂ = star x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
    dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma isCompact_convexHull_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  · classical
    let m : ℕ := Module.finrank ℝ E + 1
    let Δ : Set (Fin m → ℝ) := {w | (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1}
    have hΔ_sub : Δ ⊆ Set.Icc 0 1 := fun w hw ↦
      ⟨fun k ↦ hw.1 k, fun k ↦
        (Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ k)).trans_eq hw.2⟩
    have hΔ_closed : IsClosed Δ := by
      have heq : Δ = (⋂ k, {w : Fin m → ℝ | 0 ≤ w k}) ∩ {w | ∑ k, w k = 1} := by
        ext w; simp [Δ]
      rw [heq]
      exact (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    have hΔ : IsCompact Δ := isCompact_Icc.of_isClosed_subset hΔ_closed hΔ_sub
    have hpi : IsCompact (Set.univ.pi fun _ : Fin m ↦ s) := isCompact_univ_pi fun _ ↦ hs
    let φ : (Fin m → ℝ) × (Fin m → E) → E := fun q ↦ ∑ k : Fin m, q.1 k • q.2 k
    have hφ_cont : Continuous φ := by fun_prop
    have hconv_eq : convexHull ℝ s = φ '' (Δ ×ˢ Set.univ.pi fun _ : Fin m ↦ s) := by
      refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
      · obtain ⟨ι, _, z₀, w₀, hz₀, hind, hw₀_pos, hw₀_sum, rfl⟩ :=
          eq_pos_convex_span_of_mem_convexHull hx
        have hcard : Fintype.card ι ≤ m :=
          hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
        let f : ι ↪ Fin m := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
        let w : Fin m → ℝ := fun k ↦ ∑ i : ι, if f i = k then w₀ i else 0
        let z : Fin m → E := fun k ↦ if h : ∃ i, f i = k then z₀ h.choose else p₀
        have hzf (i : ι) : z (f i) = z₀ i := by
          have hex : ∃ j, f j = f i := ⟨i, rfl⟩
          dsimp only [z]; simp only [hex, ↓reduceDIte]
          exact congrArg z₀ (f.injective hex.choose_spec)
        refine ⟨(w, z), ⟨⟨fun k ↦ Finset.sum_nonneg fun i _ ↦ ?_, ?_⟩, fun k _ ↦ ?_⟩, ?_⟩
        · split_ifs <;> [exact (hw₀_pos i).le; exact le_rfl]
        · dsimp only [w]; rw [Finset.sum_comm]; simp [hw₀_sum]
        · dsimp only [z]; split_ifs with hex
          · exact hz₀ (Set.mem_range_self _)
          · exact hp₀
        · dsimp only [φ, w]; simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hite : (∑ x : Fin m, (if f i = x then w₀ i else 0) • z x) =
              ∑ x : Fin m, if f i = x then w₀ i • z x else 0 :=
            Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
          rw [hite, Finset.sum_ite_eq]; simp [hzf]
      · rintro _ ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
        dsimp only [φ]; rw [← Finset.univ.centerMass_eq_of_sum_1 z hw1]
        exact Finset.univ.centerMass_mem_convexHull (fun k _ ↦ hw0 k) (by linarith)
          fun k _ ↦ hz k (Set.mem_univ k)
    rw [hconv_eq]; exact (hΔ.prod hpi).image hφ_cont

private lemma hermitianJointNumericalRange_submatrix_subset {ι m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (M : ι → Matrix n n ℂ) (f : m ↪ n) :
    Matrix.hermitianJointNumericalRange (fun i ↦ (M i).submatrix f f) ⊆
      Matrix.hermitianJointNumericalRange M := by
  intro w hw
  obtain ⟨y, hy, hwy⟩ := Matrix.mem_hermitianJointNumericalRange_iff.mp hw
  let g := LinearIsometry.piLpExtendByZero 2 ℂ ℂ f
  refine Matrix.mem_hermitianJointNumericalRange_iff.mpr ⟨g y, (g.norm_map y).trans hy, fun i ↦ ?_⟩
  have hsub := congrArg star ((M i).inner_toEuclideanLin_piLpExtendByZero f y)
  simp only [RCLike.star_def, inner_conj_symm] at hsub
  exact (congrArg Complex.re hsub).trans (hwy i)

private lemma hermitianJointNumericalRange_submatrix_equiv {ι m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (M : ι → Matrix n n ℂ) (e : m ≃ n) :
    Matrix.hermitianJointNumericalRange (fun i ↦ (M i).submatrix e e) =
      Matrix.hermitianJointNumericalRange M := by
  refine Set.Subset.antisymm (hermitianJointNumericalRange_submatrix_subset M e.toEmbedding) ?_
  have hrev := hermitianJointNumericalRange_submatrix_subset
    (fun i ↦ (M i).submatrix e e) e.symm.toEmbedding
  have hcancel : (fun i ↦ ((M i).submatrix e e).submatrix
      e.symm.toEmbedding e.symm.toEmbedding) = M := by
    ext i r s; simp
  rwa [hcancel] at hrev

end PrivateHelpers

/-! ### 1. Non-Isotropic $2 \times 2$ Pencil With Universal Numerical Range -/

/-- Explicit $2 \times 2$ complex matrix `[[0, 0], [2, 0]]`. -/
def ex2x2MatrixA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![2, 0]]

/-- Definitional expansion of `Papers.arxiv_2205_05051.ex2x2MatrixA`. -/
theorem ex2x2MatrixA_def : ex2x2MatrixA = Matrix.of ![![0, 0], ![2, 0]] := by rfl

/-- Explicit $2 \times 2$ Hermitian matrix `[[1, 0], [0, -1]]`. -/
def ex2x2MatrixB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

/-- Definitional expansion of `Papers.arxiv_2205_05051.ex2x2MatrixB`. -/
theorem ex2x2MatrixB_def : ex2x2MatrixB = Matrix.of ![![1, 0], ![0, -1]] := by rfl

/-- `ex2x2MatrixB` is Hermitian. -/
theorem isHermitian_ex2x2MatrixB : ex2x2MatrixB.IsHermitian := by
  rw [ex2x2MatrixB_def]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma inner_ex2x2MatrixA (v : EuclideanSpace ℂ (Fin 2)) :
    ⟪v, ex2x2MatrixA.toEuclideanLin v⟫_ℂ = 2 * star (v 1) * v 0 := by
  rw [ex2x2MatrixA_def, inner_toEuclideanLin_eq_dotProduct_self]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma inner_ex2x2MatrixB (v : EuclideanSpace ℂ (Fin 2)) :
    ⟪v, ex2x2MatrixB.toEuclideanLin v⟫_ℂ = ((‖v 0‖ ^ 2 - ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
  have hnorm_sq (w : ℂ) : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have heq : ⟪v, ex2x2MatrixB.toEuclideanLin v⟫_ℂ = star (v 0) * v 0 - star (v 1) * v 1 := by
    rw [ex2x2MatrixB_def, inner_toEuclideanLin_eq_dotProduct_self]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [heq, hnorm_sq (v 0), hnorm_sq (v 1), Complex.ofReal_sub]

/-- The $2 \times 2$ matrices `ex2x2MatrixA` and `ex2x2MatrixB` have no common isotropic vector. -/
theorem not_hasCommonIsotropicVec_ex2x2 :
    ¬ HasCommonIsotropicVec ![ex2x2MatrixA, ex2x2MatrixB] := by
  rw [hasCommonIsotropicVec_pair_iff]
  rintro ⟨v, hv_ne, hA, hB⟩
  rw [inner_ex2x2MatrixA] at hA
  rw [inner_ex2x2MatrixB, Complex.ofReal_eq_zero, sub_eq_zero] at hB
  have hprod : v 1 = 0 ∨ v 0 = 0 := by
    have h0 : 2 * star (v 1) = 0 ∨ v 0 = 0 := mul_eq_zero.mp hA
    exact h0.imp (fun h ↦ star_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)) id
  rcases hprod with hv1 | hv0
  · have hv0 : v 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa [hv1] using hB))
    exact hv_ne (by ext i; fin_cases i <;> [exact hv0; exact hv1])
  · have hv1 : v 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa [hv0] using hB.symm))
    exact hv_ne (by ext i; fin_cases i <;> [exact hv0; exact hv1])

/-- The linear pencil determined by `ex2x2MatrixA` and `ex2x2MatrixB` has numerical range equal to
the entire complex plane `Set.univ`. -/
theorem pencilNumericalRange_ex2x2_eq_univ :
    pencilNumericalRange ex2x2MatrixA ex2x2MatrixB = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun z ↦ mem_pencilNumericalRange_iff.mpr ?_
  by_cases hz : z = 0
  · subst hz
    let v : EuclideanSpace ℂ (Fin 2) := !₂[1, 1]
    refine ⟨v, fun h0 ↦ one_ne_zero (congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) h0), ?_⟩
    rw [zero_smul, zero_add, inner_ex2x2MatrixB]
    simp [v]
  · let r : ℝ := ‖z‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hz
    let s : ℝ := Real.sqrt (r ^ 2 + 1)
    have hs_sq : s ^ 2 = r ^ 2 + 1 := Real.sq_sqrt (by positivity)
    let t : ℝ := -r + s
    have ht_nonneg : 0 ≤ t := by
      have hr_lt : r < s := by
        rw [← Real.sqrt_sq hr_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg r) (by linarith)
      dsimp only [t]; linarith
    let c : ℂ := ((t / r : ℝ) : ℂ) * star z
    let v : EuclideanSpace ℂ (Fin 2) := !₂[c, 1]
    have hv_ne : v ≠ 0 :=
      fun h0 ↦ one_ne_zero (congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) h0)
    have hc_norm : ‖c‖ = t := by
      dsimp only [c]
      rw [norm_mul, Complex.norm_real, norm_star,
        Real.norm_of_nonneg (div_nonneg ht_nonneg hr_pos.le)]
      exact div_mul_cancel₀ t hr_pos.ne'
    have hzc : z * c = ((t * r : ℝ) : ℂ) := by
      have hzz : z * star z = ((r ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc z * c = ((t / r : ℝ) : ℂ) * (z * star z) := by dsimp [c]; ring
        _ = ((t / r : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) := by rw [hzz]
        _ = ((t * r : ℝ) : ℂ) := by rw [← Complex.ofReal_mul]; congr 1; field_simp [hr_pos.ne']
    refine ⟨v, hv_ne, ?_⟩
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
      inner_smul_right, inner_ex2x2MatrixA, inner_ex2x2MatrixB]
    have hv0 : v 0 = c := rfl
    have hv1 : v 1 = 1 := rfl
    rw [hv0, hv1, star_one, mul_one, norm_one, one_pow, hc_norm]
    calc z * (2 * c) + ((t ^ 2 - 1 : ℝ) : ℂ)
        = ((2 * (t * r) + (t ^ 2 - 1) : ℝ) : ℂ) := by
          rw [show z * (2 * c) = 2 * (z * c) by ring, hzc]; push_cast; ring
      _ = 0 := by rw [Complex.ofReal_eq_zero]; dsimp only [t]; linear_combination hs_sq

/-- There exist $2 \times 2$ complex matrices `A` and `B` with `B` Hermitian such that
`pencilNumericalRange A B = Set.univ` while `A` and `B` share no common isotropic vector. -/
theorem exists_fin_two_pencilNumericalRange_eq_univ_without_isotropic :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      B.IsHermitian ∧ pencilNumericalRange A B = Set.univ ∧ ¬ HasCommonIsotropicVec ![A, B] :=
  ⟨ex2x2MatrixA, ex2x2MatrixB, isHermitian_ex2x2MatrixB, pencilNumericalRange_ex2x2_eq_univ,
    not_hasCommonIsotropicVec_ex2x2⟩

/-! ### 2. Isotropic-Vector Bridge and Convex-Hull Characterization -/

section ConvexHullCharacterization

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A family of complex square matrices `A : ι → Matrix n n ℂ` admits a common isotropic vector if
and only if `0` belongs to `Matrix.jointNumericalRange A`. -/
theorem hasCommonIsotropicVec_iff_zero_mem_jointNumericalRange {ι : Type*}
    {A : ι → Matrix n n ℂ} :
    HasCommonIsotropicVec A ↔ (0 : ι → ℂ) ∈ Matrix.jointNumericalRange A := by
  rw [hasCommonIsotropicVec_iff_unit, Matrix.mem_jointNumericalRange_iff]
  simp only [Pi.zero_apply]

/-- Two complex square matrices `A` and `B` admit a common isotropic vector if and only if
`(0 : ℂ × ℂ)` belongs to `Matrix.pairNumericalRange A B`. -/
theorem hasCommonIsotropicVec_pair_iff_zero_mem_pairNumericalRange {A B : Matrix n n ℂ} :
    HasCommonIsotropicVec ![A, B] ↔ (0 : ℂ × ℂ) ∈ Matrix.pairNumericalRange A B := by
  rw [hasCommonIsotropicVec_iff_unit, Matrix.mem_pairNumericalRange_iff]
  simp [Fin.forall_fin_two]

/-- If `(0 : ℂ × ℂ)` lies in `convexHull ℝ (Matrix.pairNumericalRange A B)`, then `(0 : Fin 4 → ℝ)`
lies in the convex hull of the Hermitian joint numerical range of the real and imaginary parts
of `A` and `B`. -/
theorem zero_mem_convexHull_hermitian_of_zero_mem_convexHull_pair {A B : Matrix n n ℂ}
    (h0 : (0 : ℂ × ℂ) ∈ convexHull ℝ (Matrix.pairNumericalRange A B)) :
    (0 : Fin 4 → ℝ) ∈ convexHull ℝ
      (Matrix.hermitianJointNumericalRange
        ![(1 / 2 : ℂ) • (A + Aᴴ), (-Complex.I / 2) • (A - Aᴴ),
          (1 / 2 : ℂ) • (B + Bᴴ), (-Complex.I / 2) • (B - Bᴴ)]) := by
  rw [← Matrix.image_pairComplexRealLinearEquiv_hermitianJointNumericalRange A B] at h0
  change (0 : ℂ × ℂ) ∈ convexHull ℝ (Matrix.pairComplexRealLinearEquiv.toLinearMap '' _) at h0
  rw [← LinearMap.image_convexHull] at h0
  obtain ⟨r, hr, hr0⟩ := h0
  have hr_eq : r = 0 := Matrix.pairComplexRealLinearEquiv.injective
    (hr0.trans Matrix.pairComplexRealLinearEquiv.map_zero.symm)
  rwa [← hr_eq]

private lemma pencilNumericalRange_ne_univ_of_zero_notMem_convexHull {A B : Matrix n n ℂ}
    (h0 : (0 : ℂ × ℂ) ∉ convexHull ℝ (Matrix.pairNumericalRange A B)) :
    pencilNumericalRange A B ≠ Set.univ := by
  intro hW
  by_cases hn : IsEmpty n
  · have hemp := pencilNumericalRange_eq_empty_of_isEmpty A B
    rw [hW] at hemp
    exact Set.empty_ne_univ hemp.symm
  · have : Nonempty n := not_isEmpty_iff.mp hn
    have hK_closed : IsClosed (convexHull ℝ (Matrix.pairNumericalRange A B)) :=
      (isCompact_convexHull_of_finiteDimensional (Matrix.isCompact_pairNumericalRange A B)).isClosed
    obtain ⟨f, δ, hf0, hsep⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ (Matrix.pairNumericalRange A B)) hK_closed h0
    rw [map_zero] at hf0
    have hsep_pair (p : ℂ × ℂ) (hp : p ∈ Matrix.pairNumericalRange A B) : δ < f p :=
      hsep p (subset_convexHull ℝ _ hp)
    let c : ℂ := ⟨f (1, 0), -f (Complex.I, 0)⟩
    let d : ℂ := ⟨f (0, 1), -f (0, Complex.I)⟩
    have hf_eq (z w : ℂ) : f (z, w) = (c * z + d * w).re := by
      have hzw : ((z, w) : ℂ × ℂ) =
          z.re • ((1 : ℂ), (0 : ℂ)) + z.im • (Complex.I, (0 : ℂ)) +
            w.re • ((0 : ℂ), (1 : ℂ)) + w.im • ((0 : ℂ), Complex.I) := by
        ext <;> apply Complex.ext <;> simp
      conv_lhs => rw [hzw]
      simp only [map_add, map_smul, smul_eq_mul, c, d, Complex.add_re, Complex.mul_re]
      ring
    by_cases hd : d ≠ 0
    · obtain ⟨u, hu, hlin⟩ := mem_pencilNumericalRange_iff_unit.mp (hW ▸ Set.mem_univ (c / d))
      let z : ℂ := ⟪u, A.toEuclideanLin u⟫_ℂ
      let w : ℂ := ⟪u, B.toEuclideanLin u⟫_ℂ
      have hzw_mem : (z, w) ∈ Matrix.pairNumericalRange A B :=
        Matrix.mem_pairNumericalRange_iff.mpr ⟨u, hu, rfl, rfl⟩
      have hczdw : c * z + d * w = 0 := by
        calc c * z + d * w = d * ((c / d) * z + w) := by field_simp [hd]
          _ = 0 := by rw [hlin, mul_zero]
      have hf_pos : 0 < f (z, w) := hf0.trans (hsep_pair (z, w) hzw_mem)
      rw [hf_eq, hczdw, Complex.zero_re] at hf_pos
      exact lt_irrefl 0 hf_pos
    · push Not at hd
      obtain ⟨⟨z₁, w₁⟩, h₁⟩ :=
        (Matrix.pairNumericalRange_nonempty_iff (A := A) (B := B)).mpr ‹Nonempty n›
      have hc_ne : c ≠ 0 := fun hc0 ↦ by
        have hpos : 0 < f (z₁, w₁) := hf0.trans (hsep_pair (z₁, w₁) h₁)
        rw [hf_eq, hc0, hd, zero_mul, zero_mul, add_zero, Complex.zero_re] at hpos
        exact lt_irrefl 0 hpos
      have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
      obtain ⟨M, hM_pos, hM⟩ :=
        (Matrix.isCompact_pairNumericalRange A B).isBounded.exists_pos_norm_le
      let r : ℝ := M * ‖c‖ / δ + 1
      have hr_pos : 0 < r := by positivity
      obtain ⟨u, hu, hlin⟩ := mem_pencilNumericalRange_iff_unit.mp (hW ▸ Set.mem_univ (r : ℂ))
      let z : ℂ := ⟪u, A.toEuclideanLin u⟫_ℂ
      let w : ℂ := ⟪u, B.toEuclideanLin u⟫_ℂ
      have hzw_mem : (z, w) ∈ Matrix.pairNumericalRange A B :=
        Matrix.mem_pairNumericalRange_iff.mpr ⟨u, hu, rfl, rfl⟩
      have hcz : δ < ‖c‖ * ‖z‖ := by
        have h1 : δ < (c * z).re := by simpa [hf_eq, hd] using hsep_pair (z, w) hzw_mem
        exact h1.trans_le ((Complex.re_le_norm (c * z)).trans_eq (norm_mul c z))
      have hw_norm : r * ‖z‖ ≤ M := by
        have hw_eq : w = -((r : ℂ) * z) := eq_neg_of_add_eq_zero_right hlin
        have hwn : ‖w‖ = r * ‖z‖ := by
          rw [hw_eq, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        exact hwn ▸ (norm_snd_le (z, w)).trans (hM (z, w) hzw_mem)
      have hmul1 : r * δ < r * (‖c‖ * ‖z‖) := mul_lt_mul_of_pos_left hcz hr_pos
      have hmul2 : r * (‖c‖ * ‖z‖) ≤ M * ‖c‖ := by
        calc r * (‖c‖ * ‖z‖) = (r * ‖z‖) * ‖c‖ := by ring
          _ ≤ M * ‖c‖ := mul_le_mul_of_nonneg_right hw_norm hc_pos.le
      have hrd : r * δ = M * ‖c‖ + δ := by
        dsimp only [r]; rw [add_mul, one_mul, div_mul_cancel₀ _ hf0.ne']
      linarith

private lemma mem_pencilNumericalRange_of_hermitian_proj_eq_smul {A B : Matrix n n ℂ} {z : ℂ}
    {r : Fin 4 → ℝ}
    (hr : r ∈ Matrix.hermitianJointNumericalRange
      ![(1 / 2 : ℂ) • (A + Aᴴ), (-Complex.I / 2) • (A - Aᴴ),
        (1 / 2 : ℂ) • (B + Bᴴ), (-Complex.I / 2) • (B - Bᴴ)])
    {t : ℝ} (h0 : r 1 = t) (h1 : r 2 + z.re * r 0 = t * z.im)
    (h2 : r 3 + z.im * r 0 = -(t * z.re)) :
    z ∈ pencilNumericalRange A B := by
  have hp : Matrix.pairComplexRealLinearEquiv r ∈ Matrix.pairNumericalRange A B := by
    rw [← Matrix.image_pairComplexRealLinearEquiv_hermitianJointNumericalRange A B]
    exact ⟨r, hr, rfl⟩
  rw [Matrix.pairComplexRealLinearEquiv_apply, Matrix.mem_pairNumericalRange_iff] at hp
  obtain ⟨u, hu, huA, huB⟩ := hp
  refine mem_pencilNumericalRange_iff_unit.mpr ⟨u, hu, ?_⟩
  rw [huA, huB]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.zero_re]
    linear_combination h1 - z.im * h0
  · simp only [Complex.add_im, Complex.mul_im, Complex.zero_im]
    linear_combination h2 + z.re * h0

/-- For arbitrary finite-dimensional complex square matrices `A, B : Matrix n n ℂ`, the linear
pencil numerical range `pencilNumericalRange A B` equals `Set.univ` if and only if `(0 : ℂ × ℂ)`
belongs to `convexHull ℝ (Matrix.pairNumericalRange A B)`. -/
theorem pencilNumericalRange_eq_univ_iff_zero_mem_convexHull (A B : Matrix n n ℂ) :
    pencilNumericalRange A B = Set.univ ↔
      (0 : ℂ × ℂ) ∈ convexHull ℝ (Matrix.pairNumericalRange A B) := by
  refine ⟨fun hW ↦ by_contra fun h0 ↦ pencilNumericalRange_ne_univ_of_zero_notMem_convexHull h0 hW,
    fun h0 ↦ ?_⟩
  have hne : (Matrix.pairNumericalRange A B).Nonempty :=
    (convexHull_nonempty_iff (𝕜 := ℝ)).mp ⟨0, h0⟩
  have : Nonempty n := Matrix.pairNumericalRange_nonempty_iff.mp hne
  have hcard_pos : 0 < Fintype.card n := Fintype.card_pos
  by_cases hcard1 : Fintype.card n = 1
  · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard1
    let e₀ : EuclideanSpace ℂ n := EuclideanSpace.single i₀ 1
    let p₀ : ℂ × ℂ := (⟪e₀, A.toEuclideanLin e₀⟫_ℂ, ⟪e₀, B.toEuclideanLin e₀⟫_ℂ)
    have hsub : Matrix.pairNumericalRange A B ⊆ {p₀} := by
      rintro ⟨z, w⟩ hzw
      obtain ⟨u, hu, rfl, rfl⟩ := Matrix.mem_pairNumericalRange_iff.mp hzw
      have hu_eq : u = u i₀ • e₀ := by
        ext j; rw [hi₀ j]; simp [e₀]
      have hui₀ : ‖u i₀‖ = 1 := by
        have hn : ‖u i₀ • e₀‖ = 1 := hu_eq ▸ hu
        have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
        rwa [norm_smul, he₀_norm, mul_one] at hn
      have hstar : star (u i₀) * u i₀ = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hui₀,
          one_pow, Complex.ofReal_one]
      have hquad (M : Matrix n n ℂ) : ⟪u, M.toEuclideanLin u⟫_ℂ = ⟪e₀, M.toEuclideanLin e₀⟫_ℂ := by
        conv_lhs => rw [hu_eq]
        rw [map_smul, inner_smul_left, inner_smul_right, ← RCLike.star_def, ← mul_assoc, hstar,
          one_mul]
      exact Set.mem_singleton_iff.mpr (Prod.ext (hquad A) (hquad B))
    have hp₀_mem : p₀ ∈ Matrix.pairNumericalRange A B :=
      Matrix.mem_pairNumericalRange_iff.mpr ⟨e₀, by simp [e₀], rfl, rfl⟩
    have hpair_eq : Matrix.pairNumericalRange A B = {p₀} :=
      Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hp₀_mem)
    rw [hpair_eq, convexHull_singleton, Set.mem_singleton_iff] at h0
    exact pencilNumericalRange_eq_univ_of_hasCommonIsotropicVec
      (hasCommonIsotropicVec_pair_iff_zero_mem_pairNumericalRange.mpr (h0 ▸ hp₀_mem))
  · let H : Fin 4 → Matrix n n ℂ :=
      ![(1 / 2 : ℂ) • (A + Aᴴ), (-Complex.I / 2) • (A - Aᴴ),
        (1 / 2 : ℂ) • (B + Bᴴ), (-Complex.I / 2) • (B - Bᴴ)]
    have hH (i : Fin 4) : (H i).IsHermitian := by
      fin_cases i <;> [exact Matrix.isHermitian_half_smul_add_conjTranspose A;
        exact Matrix.isHermitian_neg_I_div_two_smul_sub_conjTranspose A;
        exact Matrix.isHermitian_half_smul_add_conjTranspose B;
        exact Matrix.isHermitian_neg_I_div_two_smul_sub_conjTranspose B]
    have h0_H : (0 : Fin 4 → ℝ) ∈ convexHull ℝ (Matrix.hermitianJointNumericalRange H) :=
      zero_mem_convexHull_hermitian_of_zero_mem_convexHull_pair h0
    refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
    let Q : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun r ↦ ![r 1, r 2 + z.re * r 0, r 3 + z.im * r 0]
        map_add' := fun r s ↦ by ext k; fin_cases k <;> simp <;> ring
        map_smul' := fun c r ↦ by ext k; fin_cases k <;> simp <;> ring }
    let K : Fin 3 → Matrix n n ℂ := fun k ↦ ∑ i : Fin 4, (Q (Pi.single i 1) k : ℂ) • H i
    have hK (k : Fin 3) : (K k).IsHermitian := Matrix.isHermitian_sum_ofReal_smul _ hH
    have himg :
        Q '' Matrix.hermitianJointNumericalRange H = Matrix.hermitianJointNumericalRange K :=
      Matrix.image_linearMap_hermitianJointNumericalRange Q H
    have h0_K : (0 : Fin 3 → ℝ) ∈ convexHull ℝ (Matrix.hermitianJointNumericalRange K) := by
      rw [← himg, ← LinearMap.image_convexHull]; exact ⟨0, h0_H, map_zero Q⟩
    by_cases hcard2 : Fintype.card n = 2
    · let e : Fin 2 ≃ n := Fintype.equivOfCardEq (by simp [hcard2])
      let K' : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ (K k).submatrix e e
      have hK'_eq : Matrix.hermitianJointNumericalRange K' =
          Matrix.hermitianJointNumericalRange K :=
        hermitianJointNumericalRange_submatrix_equiv K e
      rw [← hK'_eq] at h0_K
      let v : Fin 3 → ℝ := ![1, z.im, -z.re]
      have hv : v ≠ 0 := fun hv0 ↦ one_ne_zero (congrFun hv0 0)
      obtain ⟨t, ht⟩ := Matrix.exists_mem_hermitianJointNumericalRange_fin_two_inter_line K' h0_K hv
      rw [zero_add, hK'_eq, ← himg] at ht
      obtain ⟨r, hr, hQr⟩ := ht
      exact mem_pencilNumericalRange_of_hermitian_proj_eq_smul hr
        (by simpa [Q, v] using congrFun hQr 0) (by simpa [Q, v] using congrFun hQr 1)
        (by simpa [Q, v] using congrFun hQr 2)
    · have hcard3 : 3 ≤ Fintype.card n := by omega
      have hconv := Matrix.convex_hermitianJointNumericalRange_fin_three hcard3 hK
      rw [hconv.convexHull_eq, ← himg] at h0_K
      obtain ⟨r, hr, hQr⟩ := h0_K
      exact mem_pencilNumericalRange_of_hermitian_proj_eq_smul (t := 0) hr
        (by simpa [Q] using congrFun hQr 0) (by simpa [Q] using congrFun hQr 1)
        (by simpa [Q] using congrFun hQr 2)

end ConvexHullCharacterization

/-! ### 3. One-Hermitian and Two-Hermitian Corollaries -/

section HermitianCorollaries

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma convex_pairNumericalRange_of_isHermitian_right (hcard : 3 ≤ Fintype.card n)
    (A : Matrix n n ℂ) {B : Matrix n n ℂ} (hB : B.IsHermitian) :
    Convex ℝ (Matrix.pairNumericalRange A B) := by
  let K : Fin 3 → Matrix n n ℂ := ![(1 / 2 : ℂ) • (A + Aᴴ), (-Complex.I / 2) • (A - Aᴴ), B]
  have hK (k : Fin 3) : (K k).IsHermitian := by
    fin_cases k <;> [exact Matrix.isHermitian_half_smul_add_conjTranspose A;
      exact Matrix.isHermitian_neg_I_div_two_smul_sub_conjTranspose A; exact hB]
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℂ × ℂ :=
    { toFun := fun r ↦ (⟨r 0, r 1⟩, ⟨r 2, 0⟩)
      map_add' := fun _ _ ↦ Prod.ext (Complex.ext (by simp) (by simp))
        (Complex.ext (by simp) (by simp))
      map_smul' := fun _ _ ↦ Prod.ext (Complex.ext (by simp) (by simp))
        (Complex.ext (by simp) (by simp)) }
  have himg : L '' Matrix.hermitianJointNumericalRange K = Matrix.pairNumericalRange A B := by
    have hB0 : (-Complex.I / 2) • (B - Bᴴ) = 0 := by rw [hB.eq, sub_self, smul_zero]
    have hB_half : (1 / 2 : ℂ) • (B + Bᴴ) = B := by
      simpa using Matrix.half_smul_add_conjTranspose_of_isHermitian_of_skew (J := 0) hB (by simp)
    rw [← Matrix.image_pairComplexRealLinearEquiv_hermitianJointNumericalRange A B, hB_half, hB0]
    ext p; simp only [Set.mem_image, Matrix.mem_hermitianJointNumericalRange_iff]
    refine ⟨fun ⟨r, ⟨x, hx, hr⟩, hp⟩ ↦ ?_, fun ⟨r, ⟨x, hx, hr⟩, hp⟩ ↦ ?_⟩
    · refine ⟨![r 0, r 1, r 2, 0], ⟨x, hx, fun i ↦ ?_⟩, by simpa [L] using hp⟩
      fin_cases i <;> [exact hr 0; exact hr 1; exact hr 2; simp]
    · have hr3 : r 3 = 0 := by simpa using (hr 3).symm
      refine ⟨![r 0, r 1, r 2], ⟨x, hx, fun k ↦ ?_⟩, by simpa [L, hr3] using hp⟩
      fin_cases k <;> [exact hr 0; exact hr 1; exact hr 2]
  rw [← himg]
  exact (Matrix.convex_hermitianJointNumericalRange_fin_three hcard hK).linear_image L

/-- If `3 ≤ Fintype.card n` and at least one of `A, B : Matrix n n ℂ` is Hermitian, then
`pencilNumericalRange A B = Set.univ` implies `HasCommonIsotropicVec ![A, B]`. -/
theorem hasCommonIsotropicVec_of_pencilNumericalRange_eq_univ_of_isHermitian_or
    (hcard : 3 ≤ Fintype.card n) {A B : Matrix n n ℂ} (hAB : A.IsHermitian ∨ B.IsHermitian)
    (hW : pencilNumericalRange A B = Set.univ) :
    HasCommonIsotropicVec ![A, B] := by
  have hconv : Convex ℝ (Matrix.pairNumericalRange A B) := by
    rcases hAB with hA | hB
    · let swapL : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ :=
        { toFun := Prod.swap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hswap : swapL '' Matrix.pairNumericalRange B A = Matrix.pairNumericalRange A B := by
        ext ⟨p₁, p₂⟩
        simp only [Set.mem_image, Prod.exists, Matrix.mem_pairNumericalRange_iff]
        refine ⟨fun ⟨a, b, ⟨x, hx, hBx, hAx⟩, heq⟩ ↦ ?_,
          fun ⟨x, hx, hAx, hBx⟩ ↦ ⟨p₂, p₁, ⟨x, hx, hBx, hAx⟩, rfl⟩⟩
        change (b, a) = (p₁, p₂) at heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨x, hx, hAx, hBx⟩
      rw [← hswap]
      exact (convex_pairNumericalRange_of_isHermitian_right hcard B hA).linear_image swapL
    · exact convex_pairNumericalRange_of_isHermitian_right hcard A hB
  have h0 := (pencilNumericalRange_eq_univ_iff_zero_mem_convexHull A B).mp hW
  rw [hconv.convexHull_eq] at h0
  exact hasCommonIsotropicVec_pair_iff_zero_mem_pairNumericalRange.mpr h0

/-- For `3 ≤ Fintype.card n` and complex matrices `A, B : Matrix n n ℂ` at least one of which is
Hermitian, `pencilNumericalRange A B = Set.univ` if and only if `A` and `B` have a common isotropic
vector. -/
theorem pencilNumericalRange_eq_univ_iff_hasCommonIsotropicVec_of_isHermitian_or
    (hcard : 3 ≤ Fintype.card n) {A B : Matrix n n ℂ} (hAB : A.IsHermitian ∨ B.IsHermitian) :
    pencilNumericalRange A B = Set.univ ↔ HasCommonIsotropicVec ![A, B] :=
  ⟨hasCommonIsotropicVec_of_pencilNumericalRange_eq_univ_of_isHermitian_or hcard hAB,
    pencilNumericalRange_eq_univ_of_hasCommonIsotropicVec⟩

/-- If `A, B : Matrix n n ℂ` are Hermitian and `Set.range Complex.ofReal` is contained in
`pencilNumericalRange A B`, then `A` and `B` admit a common isotropic vector. -/
theorem hasCommonIsotropicVec_of_range_ofReal_subset_pencilNumericalRange {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hR : Set.range Complex.ofReal ⊆ pencilNumericalRange A B) :
    HasCommonIsotropicVec ![A, B] := by
  by_contra hnot
  have h0_mem : (0 : ℂ) ∈ pencilNumericalRange A B := hR ⟨0, Complex.ofReal_zero⟩
  have : Nonempty n := by
    by_contra hn; have : IsEmpty n := not_nonempty_iff.mp hn
    rw [pencilNumericalRange_eq_empty_of_isEmpty] at h0_mem; exact h0_mem
  have hiso : ∀ x : EuclideanSpace ℂ n, x ≠ 0 →
      ⟪x, A.toEuclideanLin x⟫_ℂ ≠ 0 ∨ ⟪x, B.toEuclideanLin x⟫_ℂ ≠ 0 := fun x hx ↦ by
    by_contra hboth; push Not at hboth
    exact hnot (hasCommonIsotropicVec_pair_iff.mpr ⟨x, hx, hboth.1, hboth.2⟩)
  obtain ⟨α, β, hS⟩ := Matrix.exists_posDef_smul_add_smul_of_isHermitian hA hB hiso
  have hS_pos {x : EuclideanSpace ℂ n} (hx : x ≠ 0) :
      0 < α * (⟪x, A.toEuclideanLin x⟫_ℂ).re + β * (⟪x, B.toEuclideanLin x⟫_ℂ).re := by
    have hdot := (Complex.pos_iff.mp
      (hS.dotProduct_mulVec_pos fun h0 ↦ hx (WithLp.ofLp_injective 2 h0))).1
    have heq : (star x.ofLp ⬝ᵥ (α • A + β • B) *ᵥ x.ofLp).re =
        α * (⟪x, A.toEuclideanLin x⟫_ℂ).re + β * (⟪x, B.toEuclideanLin x⟫_ℂ).re := by
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_smul, dotProduct_smul, ← inner_toEuclideanLin_eq_dotProduct_self,
        ← inner_toEuclideanLin_eq_dotProduct_self, Complex.real_smul, Complex.real_smul]; simp
    rwa [heq] at hdot
  by_cases hβ : β ≠ 0
  · obtain ⟨x, hx, hlin⟩ := mem_pencilNumericalRange_iff.mp (hR ⟨α / β, rfl⟩)
    have hre : (α / β) * (⟪x, A.toEuclideanLin x⟫_ℂ).re + (⟪x, B.toEuclideanLin x⟫_ℂ).re = 0 := by
      simpa [map_add, map_smul, inner_add_right, inner_smul_right] using congrArg Complex.re hlin
    have hcomb : α * (⟪x, A.toEuclideanLin x⟫_ℂ).re + β * (⟪x, B.toEuclideanLin x⟫_ℂ).re = 0 := by
      calc α * (⟪x, A.toEuclideanLin x⟫_ℂ).re + β * (⟪x, B.toEuclideanLin x⟫_ℂ).re
          = β * ((α / β) * (⟪x, A.toEuclideanLin x⟫_ℂ).re + (⟪x, B.toEuclideanLin x⟫_ℂ).re) := by
            field_simp [hβ]
        _ = 0 := by rw [hre, mul_zero]
    exact (hS_pos hx).ne' hcomb
  · push Not at hβ
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℂ n) 1).Nonempty :=
      ⟨EuclideanSpace.single i₀ 1, by simp⟩
    let g : EuclideanSpace ℂ n → ℝ := fun u ↦ α * (⟪u, A.toEuclideanLin u⟫_ℂ).re
    have hg_cont : Continuous g := continuous_const.mul (Complex.continuous_re.comp
      (continuous_id.inner A.toEuclideanLin.continuous_of_finiteDimensional))
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℂ n) 1).exists_isMinOn hsphere_ne hg_cont.continuousOn
    let m : ℝ := g u₀
    have hm_pos : 0 < m := by
      simpa [m, g, hβ] using hS_pos (x := u₀) (fun h0 ↦ by simp [h0] at hu₀_mem)
    obtain ⟨M, hM_pos, hM⟩ :=
      (Matrix.isCompact_pairNumericalRange A B).isBounded.exists_pos_norm_le
    let s : ℝ := (M / m + 1) * α
    obtain ⟨u, hu, hlin⟩ := mem_pencilNumericalRange_iff_unit.mp (hR ⟨s, rfl⟩)
    have hre : s * (⟪u, A.toEuclideanLin u⟫_ℂ).re + (⟪u, B.toEuclideanLin u⟫_ℂ).re = 0 := by
      simpa using congrArg Complex.re hlin
    have hsA : M + m ≤ s * (⟪u, A.toEuclideanLin u⟫_ℂ).re := by
      calc M + m = (M / m + 1) * m := by rw [add_mul, one_mul, div_mul_cancel₀ _ hm_pos.ne']
        _ ≤ (M / m + 1) * g u :=
            mul_le_mul_of_nonneg_left (hu₀_min (by simpa using hu)) (by positivity)
        _ = s * (⟪u, A.toEuclideanLin u⟫_ℂ).re := by dsimp [s, g]; ring
    have hBu : -M ≤ (⟪u, B.toEuclideanLin u⟫_ℂ).re := by
      have hp_mem : (⟪u, A.toEuclideanLin u⟫_ℂ, ⟪u, B.toEuclideanLin u⟫_ℂ) ∈
          Matrix.pairNumericalRange A B := Matrix.mem_pairNumericalRange_iff.mpr ⟨u, hu, rfl, rfl⟩
      have habs : |(⟪u, B.toEuclideanLin u⟫_ℂ).re| ≤ M :=
        (Complex.abs_re_le_norm _).trans ((norm_snd_le _).trans (hM _ hp_mem))
      linarith [neg_le_of_abs_le habs]
    linarith

/-- If `A, B : Matrix n n ℂ` are Hermitian and `pencilNumericalRange A B = Set.univ`, then `A` and
`B` admit a common isotropic vector. -/
theorem hasCommonIsotropicVec_of_pencilNumericalRange_eq_univ_of_isHermitian {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hW : pencilNumericalRange A B = Set.univ) :
    HasCommonIsotropicVec ![A, B] :=
  hasCommonIsotropicVec_of_range_ofReal_subset_pencilNumericalRange hA hB (hW ▸ Set.subset_univ _)

/-- For Hermitian matrices `A, B : Matrix n n ℂ` of arbitrary finite dimension,
`pencilNumericalRange A B = Set.univ` if and only if `A` and `B` admit a common isotropic vector. -/
theorem pencilNumericalRange_eq_univ_iff_hasCommonIsotropicVec_of_isHermitian {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    pencilNumericalRange A B = Set.univ ↔ HasCommonIsotropicVec ![A, B] :=
  ⟨hasCommonIsotropicVec_of_pencilNumericalRange_eq_univ_of_isHermitian hA hB,
    pencilNumericalRange_eq_univ_of_hasCommonIsotropicVec⟩

/-- For Hermitian matrices `A, B : Matrix n n ℂ`, the linear pencil numerical range
`pencilNumericalRange A B` is never equal to the real axis `Set.range Complex.ofReal`. -/
theorem pencilNumericalRange_ne_range_ofReal_of_isHermitian {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    pencilNumericalRange A B ≠ Set.range Complex.ofReal := by
  intro heq
  have huniv := pencilNumericalRange_eq_univ_of_hasCommonIsotropicVec
    (hasCommonIsotropicVec_of_range_ofReal_subset_pencilNumericalRange hA hB heq.symm.subset)
  rw [heq] at huniv
  obtain ⟨r, hr⟩ : Complex.I ∈ Set.range Complex.ofReal := huniv ▸ Set.mem_univ Complex.I
  simpa using congrArg Complex.im hr

/-- Joint-hypothesis non-vacuity witness for the one-Hermitian corollary on `Fin 3`: there exist
non-commuting $3 \times 3$ complex matrices `A` and `B` with `A` non-Hermitian, `B` Hermitian,
`pencilNumericalRange A B = Set.univ`, and `HasCommonIsotropicVec ![A, B]`. -/
theorem exists_fin_three_one_hermitian_nonvacuity :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ,
      A * B ≠ B * A ∧ ¬ A.IsHermitian ∧ B.IsHermitian ∧
        pencilNumericalRange A B = Set.univ ∧ HasCommonIsotropicVec ![A, B] := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]
  let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 0, 0]
  have hnc : A * B ≠ B * A := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_three] at h01
  have hnA : ¬ A.IsHermitian := fun h ↦ by
    have h10 := congrFun (congrFun h.eq 1) 0
    simp [A] at h10
  have hB : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  have he₂_ne : e₂ ≠ 0 :=
    fun h0 ↦ one_ne_zero (congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w 2) h0)
  have hiso : HasCommonIsotropicVec ![A, B] := by
    refine hasCommonIsotropicVec_pair_iff.mpr ⟨e₂, he₂_ne, ?_, ?_⟩ <;>
      · rw [inner_toEuclideanLin_eq_dotProduct_self]
        simp [A, B, e₂, EuclideanSpace.single, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  exact ⟨A, B, hnc, hnA, hB, pencilNumericalRange_eq_univ_of_hasCommonIsotropicVec hiso, hiso⟩

/-- Joint-hypothesis non-vacuity witness for the two-Hermitian corollaries on `Fin 3`: there
exist non-commuting Hermitian $3 \times 3$ complex matrices `A` and `B` with
`Set.range Complex.ofReal ⊆ pencilNumericalRange A B` and `HasCommonIsotropicVec ![A, B]`. -/
theorem exists_fin_three_two_hermitian_nonvacuity :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ,
      A * B ≠ B * A ∧ A.IsHermitian ∧ B.IsHermitian ∧
        Set.range Complex.ofReal ⊆ pencilNumericalRange A B ∧ HasCommonIsotropicVec ![A, B] := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]
  let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 0, 0]
  have hnc : A * B ≠ B * A := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_three] at h01
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  have he₂_ne : e₂ ≠ 0 :=
    fun h0 ↦ one_ne_zero (congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w 2) h0)
  have hiso : HasCommonIsotropicVec ![A, B] := by
    refine hasCommonIsotropicVec_pair_iff.mpr ⟨e₂, he₂_ne, ?_, ?_⟩ <;>
      · rw [inner_toEuclideanLin_eq_dotProduct_self]
        simp [A, B, e₂, EuclideanSpace.single, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  exact ⟨A, B, hnc, hA, hB,
    (pencilNumericalRange_eq_univ_of_hasCommonIsotropicVec hiso).symm ▸ Set.subset_univ _, hiso⟩

end HermitianCorollaries

end Papers.arxiv_2205_05051

