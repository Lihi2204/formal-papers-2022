module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Sola, "A note on polydegree $(n,1)$
   rational inner functions, slice matrices, and singularities", arXiv:2207.08961,
   https://arxiv.org/abs/2207.08961, DOI: https://doi.org/10.1007/s00013-022-01812-3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08961.IteratedComposition

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Full Polydegree, Singularity Preservation, and Local Integrability Scaling

This module develops the full-polydegree predicate `HasFullPolydegree`, Cayley--Hamilton power
identities for singular slice matrices, automatic bidisc non-vanishing, boundary singularity
preservation under iterated slice composition, and the main local $L^q$ derivative integrability
scaling theorem (`1 + qStar / N`). All declarations live in `namespace Papers.arxiv_2207_08961`.

## Main declarations

* **Full polydegree and singularity preservation**: `HasFullPolydegree`, `hasFullPolydegree_def`,
  `hasFullPolydegree_iff`, `sliceMatrix_pow_eq_trace_pow_smul`,
  `sliceMatrix_pow_ne_zero_iff_trace`, `sliceMatrix_pow_ne_zero_iff_eval_slicePoly₁_iteratedDenom`,
  `sliceMatrix_pow_ne_zero_of_hasFullPolydegree_bidisc`, `isAtoral_iteratedDenom`,
  `iteratedSliceFun_eq_ratInner_of_mem_unitPolydisc`,
  `eval_slicePoly₁_iteratedDenom_ne_zero_of_mem_polytorus`,
  `eval_iteratedDenom_eq_zero_iff_eval_eq_zero_polytorus`,
  `polydiscSingularitySet_iteratedSliceFun_eq`,
  `polydiscSingularitySet_iteratedSliceFun_eq_bidisc`.
* **Local integrability scaling**: `isLocalLpDerivAt_iteratedSliceFun_iff_ratInner`,
  `isGlobalLpDeriv_iteratedSliceFun_iff_ratInner`, `isLocalLpDerivAt_iteratedSliceFun_iff`,
  `localDerivIntegrabilityIndex_iteratedSliceFun`,
  `localDerivIntegrabilityIndex_iteratedSliceFun_one`,
  `localDerivIntegrabilityIndex_iteratedSliceFun_bidisc`.

## Source correspondence

In `main.tex` (`arXiv:2207.08961`):

* Lemma `\label{lem:samesings}` (`main.tex:215-223`): `HasFullPolydegree`,
  `sliceMatrix_pow_ne_zero_of_hasFullPolydegree_bidisc`,
  `polydiscSingularitySet_iteratedSliceFun_eq`,
  `polydiscSingularitySet_iteratedSliceFun_eq_bidisc`.
* Theorem `\label{thm:main}` (`main.tex:234-244`): `isLocalLpDerivAt_iteratedSliceFun_iff`,
  `localDerivIntegrabilityIndex_iteratedSliceFun`,
  `localDerivIntegrabilityIndex_iteratedSliceFun_one`,
  `localDerivIntegrabilityIndex_iteratedSliceFun_bidisc`.

## Formalization Notes

* Lemma `\label{lem:samesings}` (`main.tex:215-223`) and Theorem `\label{thm:main}`
  (`main.tex:234-244`): in dimension $d = 2$ (`m = 1`), `HasFullPolydegree` automatically forces
  `(sliceMatrix p c (Fin.init ζ)) ^ N ≠ 0` at every boundary point
  (`sliceMatrix_pow_ne_zero_of_hasFullPolydegree_bidisc`). In dimension $d \ge 3$ (`m ≥ 2`),
  relative primality and full multidegree do not prevent `(sliceMatrix p c (Fin.init ζ)) ^ N`
  from vanishing at a singularity $\zeta$ (when $\mathrm{tr}\, M_\phi(\hat{\zeta}) = 0$ and
  $N \ge 2$), which creates a vertical circle of singularities and changes the local integrability
  index. Both general-dimension results are stated and proved under the sharp non-vanishing
  hypothesis `∀ ζ ∈ polydiscSingularitySet (ratInner p c 0), (sliceMatrix p c (Fin.init ζ)) ^ N ≠ 0`
  (automatically discharged in `d = 2` in the `*_bidisc` theorems).
-/

public section

namespace Papers.arxiv_2207_08961

open MvPolynomial Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

/-! ### Section 1: Full polydegree, bidisc non-vanishing, and singularity preservation -/

section SameSingularities

/-- The $N$-fold iterated slice composition `iteratedSliceFun (ratInner p c 0) N` has
*full polydegree* (experiences no polydegree drop) if `iteratedNum p c N` and
`iteratedDenom p c N` are relatively prime and `iteratedDenom p c N` attains the full ambient
multidegree `(N * p.degreeOf i.castSucc, 1)`. -/
def HasFullPolydegree {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) (N : ℕ) : Prop :=
  IsRelPrime (iteratedNum p c N) (iteratedDenom p c N) ∧
    (∀ i : Fin m, (iteratedDenom p c N).degreeOf i.castSucc = N * p.degreeOf i.castSucc) ∧
    (iteratedDenom p c N).degreeOf (Fin.last m) = 1

theorem hasFullPolydegree_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) (N : ℕ) :
    HasFullPolydegree p c N =
      (IsRelPrime (iteratedNum p c N) (iteratedDenom p c N) ∧
        (∀ i : Fin m, (iteratedDenom p c N).degreeOf i.castSucc = N * p.degreeOf i.castSucc) ∧
        (iteratedDenom p c N).degreeOf (Fin.last m) = 1) := by rfl

@[simp, grind =]
theorem hasFullPolydegree_iff {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ} {c : ℂ} {N : ℕ} :
    HasFullPolydegree p c N ↔
      (IsRelPrime (iteratedNum p c N) (iteratedDenom p c N) ∧
        (∀ i : Fin m, (iteratedDenom p c N).degreeOf i.castSucc = N * p.degreeOf i.castSucc) ∧
        (iteratedDenom p c N).degreeOf (Fin.last m) = 1) := by rfl

private lemma star_mul_eq_one_of_norm_eq_one'' {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
    Complex.ofReal_one]

private lemma map_eval_sliceMatrixPoly_pow {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ)
    (N : ℕ) (ξ' : Fin m → ℂ) :
    (sliceMatrixPoly p c ^ N).map (eval ξ') = sliceMatrix p c ξ' ^ N := by
  have h := map_pow (RingHom.mapMatrix (eval ξ')) (sliceMatrixPoly p c) N
  simpa [sliceMatrix_def] using h

private lemma matrix_fin_two_sq_of_det_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : A.det = 0) : A ^ 2 = A.trace • A := by
  rw [Matrix.det_fin_two] at hdet
  have hdet' : A 0 1 * A 1 0 = A 0 0 * A 1 1 := (sub_eq_zero.mp hdet).symm
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace_fin_two]
  fin_cases i <;> fin_cases j
  · simp [hdet']; ring
  · simp; ring
  · simp; ring
  · simp [mul_comm (A 1 0) (A 0 1), hdet']; ring

private lemma matrix_fin_two_pow_of_det_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : A.det = 0) {N : ℕ} (hN : 1 ≤ N) :
    A ^ N = A.trace ^ (N - 1) • A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pow_succ, ih, Matrix.smul_mul, ← sq,
      matrix_fin_two_sq_of_det_eq_zero hdet, smul_smul, ← pow_succ]

/-- Cayley--Hamilton power identity at a singular slice: whenever `sliceDet p c ξ' = 0` and
`1 ≤ N`, `(sliceMatrix p c ξ') ^ N = (sliceMatrix p c ξ').trace ^ (N - 1) • sliceMatrix p c ξ'`. -/
theorem sliceMatrix_pow_eq_trace_pow_smul {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ)
    {ξ' : Fin m → ℂ} (hdet : sliceDet p c ξ' = 0) {N : ℕ} (hN : 1 ≤ N) :
    sliceMatrix p c ξ' ^ N = (sliceMatrix p c ξ').trace ^ (N - 1) • sliceMatrix p c ξ' :=
  matrix_fin_two_pow_of_det_eq_zero hdet hN

/-- At a singular boundary slice `ξ' ∈ polytorus (Fin m)` (`sliceDet p c ξ' = 0`), for `1 ≤ N`,
`(sliceMatrix p c ξ') ^ N ≠ 0` if and only if `N = 1` or `(sliceMatrix p c ξ').trace ≠ 0`. -/
theorem sliceMatrix_pow_ne_zero_iff_trace {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) (c : ℂ) {ξ' : Fin m → ℂ} (hξ : ξ' ∈ polytorus (Fin m))
    (hdet : sliceDet p c ξ' = 0) {N : ℕ} (hN : 1 ≤ N) :
    sliceMatrix p c ξ' ^ N ≠ 0 ↔ N = 1 ∨ (sliceMatrix p c ξ').trace ≠ 0 := by
  have hM_ne : sliceMatrix p c ξ' ≠ 0 := fun h0 ↦
    eval_slicePoly₁_ne_zero_of_mem_polytorus hp hξ (by
      have h11 := congrFun (congrFun h0 1) 1
      simpa [sliceMatrix_apply] using h11)
  rw [sliceMatrix_pow_eq_trace_pow_smul p c hdet hN, ne_eq, smul_eq_zero]
  simp only [hM_ne, or_false, pow_eq_zero_iff', not_and_or, not_ne_iff]
  constructor
  · rintro (ht | hsub)
    · exact Or.inr ht
    · exact Or.inl (by omega)
  · rintro (rfl | ht)
    · exact Or.inr (by simp)
    · exact Or.inl ht

/-- At a singular boundary slice `ξ' ∈ polytorus (Fin m)` (`sliceDet p c ξ' = 0`), for `1 ≤ N`,
`(sliceMatrix p c ξ') ^ N ≠ 0` if and only if `eval ξ' (slicePoly₁ (iteratedDenom p c N)) ≠ 0`. -/
theorem sliceMatrix_pow_ne_zero_iff_eval_slicePoly₁_iteratedDenom {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p) (c : ℂ)
    {ξ' : Fin m → ℂ} (hξ : ξ' ∈ polytorus (Fin m)) (hdet : sliceDet p c ξ' = 0)
    {N : ℕ} (hN : 1 ≤ N) :
    sliceMatrix p c ξ' ^ N ≠ 0 ↔ eval ξ' (slicePoly₁ (iteratedDenom p c N)) ≠ 0 := by
  have h11 : eval ξ' (slicePoly₁ (iteratedDenom p c N)) = (sliceMatrix p c ξ' ^ N) 1 1 := by
    rw [slicePoly₁_iteratedDenom, ← map_eval_sliceMatrixPoly_pow]; rfl
  rw [h11, sliceMatrix_pow_eq_trace_pow_smul p c hdet hN, Matrix.smul_apply, smul_eq_mul,
    sliceMatrix_apply, sliceMatrixPoly_one_one]
  have h1_ne : eval ξ' (slicePoly₁ p) ≠ 0 := eval_slicePoly₁_ne_zero_of_mem_polytorus hp hξ
  have hM_ne : sliceMatrix p c ξ' ≠ 0 := fun h0 ↦ h1_ne (by
    have := congrFun (congrFun h0 1) 1; simpa [sliceMatrix_apply] using this)
  simp only [ne_eq, smul_eq_zero, mul_eq_zero, hM_ne, h1_ne, or_false]

/-- **Bidisc automatic non-vanishing**: in dimension $d = 2$ (`m = 1`), `HasFullPolydegree p c N`
automatically implies `(sliceMatrix p c ξ') ^ N ≠ 0` for every `ξ' : Fin 1 → ℂ`. -/
theorem sliceMatrix_pow_ne_zero_of_hasFullPolydegree_bidisc {p : MvPolynomial (Fin 2) ℂ}
    {c : ℂ} {N : ℕ} (hfull : HasFullPolydegree p c N) (ξ' : Fin 1 → ℂ) :
    sliceMatrix p c ξ' ^ N ≠ 0 := by
  intro h0
  let e : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  have he_eval (f : MvPolynomial (Fin 1) ℂ) : Polynomial.eval (ξ' 0) (e f) = eval ξ' f := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      have hC : e (C a) = Polynomial.C a := by
        dsimp [e]; rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
      rw [hC, Polynomial.eval_C, eval_C]
    | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, Polynomial.eval_add, ih₁, ih₂]
    | mul_X f i ih =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hX : e (X (0 : Fin 1)) = Polynomial.X := by
        dsimp [e]; rw [MvPolynomial.X, MvPolynomial.uniqueAlgEquiv_monomial]; simp [Polynomial.X]
      rw [map_mul, map_mul, hX, Polynomial.eval_mul, Polynomial.eval_X, eval_X, ih]
  have hdvd_entry (a b : Fin 2) : (X 0 - C (ξ' 0) : MvPolynomial (Fin 1) ℂ) ∣
      (sliceMatrixPoly p c ^ N) a b := by
    have hev : eval ξ' ((sliceMatrixPoly p c ^ N) a b) = 0 := by
      have hab := congrFun (congrFun h0 a) b
      rw [← map_eval_sliceMatrixPoly_pow] at hab
      simpa using hab
    have hroot : Polynomial.IsRoot (e ((sliceMatrixPoly p c ^ N) a b)) (ξ' 0) := by
      rw [Polynomial.IsRoot, he_eval, hev]
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    refine ⟨e.symm q, ?_⟩
    have hlin : e.symm (Polynomial.X - Polynomial.C (ξ' 0)) = X 0 - C (ξ' 0) := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply, map_sub]
      have hX : e (X 0) = Polynomial.X := by
        dsimp [e]; rw [MvPolynomial.X, MvPolynomial.uniqueAlgEquiv_monomial]; simp [Polynomial.X]
      have hC : e (C (ξ' 0)) = Polynomial.C (ξ' 0) := by
        dsimp [e]; rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
      rw [hX, hC]
    have hsym := congrArg e.symm hq
    rw [AlgEquiv.symm_apply_apply, map_mul, hlin] at hsym
    exact hsym
  let g : MvPolynomial (Fin 2) ℂ := X 0 - C (ξ' 0)
  have hg_ren : rename Fin.castSucc (X 0 - C (ξ' 0) : MvPolynomial (Fin 1) ℂ) = g := by
    simp [g]
  have hg_dvd_ren (a b : Fin 2) : g ∣ rename Fin.castSucc ((sliceMatrixPoly p c ^ N) a b) := by
    rw [← hg_ren]; exact map_dvd (rename Fin.castSucc) (hdvd_entry a b)
  have hg_num : g ∣ iteratedNum p c N := by
    rw [iteratedNum_def]
    exact dvd_add (hg_dvd_ren 0 1) (dvd_mul_of_dvd_right (hg_dvd_ren 0 0) _)
  have hg_den : g ∣ iteratedDenom p c N := by
    rw [iteratedDenom_def]
    exact dvd_add (hg_dvd_ren 1 1) (dvd_mul_of_dvd_right (hg_dvd_ren 1 0) _)
  have hunit : IsUnit g := (hasFullPolydegree_iff.mp hfull).1 hg_num hg_den
  have hev_unit : IsUnit (eval (fun _ : Fin 2 ↦ ξ' 0) g) := hunit.map (eval _)
  have hev_zero : eval (fun _ : Fin 2 ↦ ξ' 0) g = 0 := by simp [g]
  rw [hev_zero] at hev_unit
  exact not_isUnit_zero hev_unit

/-- Under `HasFullPolydegree p c N` and `‖c‖ = 1`, `iteratedDenom p c N` is atoral. -/
theorem isAtoral_iteratedDenom {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hfull : HasFullPolydegree p c N) :
    (iteratedDenom p c N).IsAtoral := by
  have hfull' := hasFullPolydegree_iff.mp hfull
  have hnum := iteratedNum_eq_C_mul_reflection hc hfull'.2.1 hfull'.2.2
  intro d hd_den hd_refl
  refine hfull'.1 ?_ hd_den
  rw [hnum]
  exact dvd_mul_of_dvd_right hd_refl _

/-- Under `HasFullPolydegree p c N`, `iteratedSliceFun (ratInner p c 0) N` agrees with
`ratInner (iteratedDenom p c N) (c ^ N) 0` on `unitPolydisc (m + 1)`. -/
theorem iteratedSliceFun_eq_ratInner_of_mem_unitPolydisc {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hfull : HasFullPolydegree p c N)
    {z : Fin (m + 1) → ℂ} (hz : z ∈ unitPolydisc (m + 1)) :
    iteratedSliceFun (ratInner p c 0) N z = ratInner (iteratedDenom p c N) (c ^ N) 0 z := by
  have hfull' := hasFullPolydegree_iff.mp hfull
  rw [iteratedSliceFun_eq_eval_div_of_mem_unitPolydisc hp hc N hz,
    iteratedNum_eq_C_mul_reflection hc hfull'.2.1 hfull'.2.2, ratInner_apply]
  simp

/-- Under `HasFullPolydegree p c N` and the non-vanishing matrix power condition at singularities,
`slicePoly₁ (iteratedDenom p c N)` has no zeros on `polytorus (Fin m)`. -/
theorem eval_slicePoly₁_iteratedDenom_ne_zero_of_mem_polytorus {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hN : 1 ≤ N) (hfull : HasFullPolydegree p c N)
    (hmat : ∀ ζ ∈ polydiscSingularitySet (ratInner p c 0),
      sliceMatrix p c (Fin.init ζ) ^ N ≠ 0)
    {ξ' : Fin m → ℂ} (hξ : ξ' ∈ polytorus (Fin m)) :
    eval ξ' (slicePoly₁ (iteratedDenom p c N)) ≠ 0 := by
  have hfull' := hasFullPolydegree_iff.mp hfull
  by_cases hdet : sliceDet p c ξ' = 0
  · obtain ⟨η, _, hsing⟩ := (sliceDet_eq_zero_iff_exists_singularity hp hc hξ).mp hdet
    have hne : sliceMatrix p c ξ' ^ N ≠ 0 := by
      have hm := hmat (Fin.snoc ξ' η) ((mem_polydiscSingularitySet_iff).mpr hsing)
      simpa using hm
    exact (sliceMatrix_pow_ne_zero_iff_eval_slicePoly₁_iteratedDenom hp c hξ hdet hN).mp hne
  · intro h0
    have hdetN_ne : sliceDet (iteratedDenom p c N) (c ^ N) ξ' ≠ 0 := by
      rw [sliceDet_iteratedDenom_eq_pow hc hfull'.2.1]; exact pow_ne_zero N hdet
    have hnorm := norm_sliceDet_eq_polytorus_of_isStable
      (isStableOnPolydisc_iteratedDenom hp hc N) hfull'.2.2.le (c ^ N) hξ
    have hpos : 0 < ‖sliceDet (iteratedDenom p c N) (c ^ N) ξ'‖ := norm_pos_iff.mpr hdetN_ne
    rw [hnorm, norm_pow, hc, one_pow, one_mul, norm_eval_sliceRefl₁_polytorus _ hξ, h0, norm_zero,
      zero_pow two_ne_zero, zero_sub] at hpos
    linarith [sq_nonneg ‖eval ξ' (sliceRefl₂ (iteratedDenom p c N))‖]

/-- Under `HasFullPolydegree p c N` and non-vanishing `(sliceMatrix p c (Fin.init ζ)) ^ N ≠ 0` at
every singularity, `iteratedDenom p c N` and `p` have the exact same zero set on `polytorus`. -/
theorem eval_iteratedDenom_eq_zero_iff_eval_eq_zero_polytorus {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hN : 1 ≤ N) (hfull : HasFullPolydegree p c N)
    (hmat : ∀ ζ ∈ polydiscSingularitySet (ratInner p c 0),
      sliceMatrix p c (Fin.init ζ) ^ N ≠ 0)
    {ζ : Fin (m + 1) → ℂ} (hζ : ζ ∈ polytorus (Fin (m + 1))) :
    eval ζ (iteratedDenom p c N) = 0 ↔ eval ζ p = 0 := by
  have hfull' := hasFullPolydegree_iff.mp hfull
  let ξ' : Fin m → ℂ := Fin.init ζ
  let η : ℂ := ζ (Fin.last m)
  have hζ_eq : ζ = Fin.snoc ξ' η := (Fin.snoc_init_self ζ).symm
  have hξ : ξ' ∈ polytorus (Fin m) :=
    mem_polytorus_iff.mpr fun i ↦ mem_polytorus_iff.mp hζ i.castSucc
  have hη : ‖η‖ = 1 := mem_polytorus_iff.mp hζ (Fin.last m)
  have heval_rel (hdet : sliceDet p c ξ' = 0) :
      eval ζ (iteratedDenom p c N) = (sliceMatrix p c ξ').trace ^ (N - 1) * eval ζ p := by
    rw [hζ_eq, eval_snoc_eq_of_degreeOf_last_le_one hfull'.2.2.le,
      eval_snoc_eq_of_degreeOf_last_le_one hp.2.2.2.1.le, slicePoly₁_iteratedDenom,
      slicePoly₂_iteratedDenom]
    have h11 : eval ξ' ((sliceMatrixPoly p c ^ N) 1 1) = (sliceMatrix p c ξ' ^ N) 1 1 := by
      rw [← map_eval_sliceMatrixPoly_pow]; rfl
    have h10 : eval ξ' ((sliceMatrixPoly p c ^ N) 1 0) = (sliceMatrix p c ξ' ^ N) 1 0 := by
      rw [← map_eval_sliceMatrixPoly_pow]; rfl
    rw [h11, h10, sliceMatrix_pow_eq_trace_pow_smul p c hdet hN, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, sliceMatrix_apply, sliceMatrix_apply,
      sliceMatrixPoly_one_one, sliceMatrixPoly_one_zero]
    ring
  constructor
  · intro hq0
    have hnorm_eq : ‖eval ξ' (slicePoly₁ (iteratedDenom p c N))‖ =
        ‖eval ξ' (slicePoly₂ (iteratedDenom p c N))‖ := by
      rw [hζ_eq, eval_snoc_eq_of_degreeOf_last_le_one hfull'.2.2.le] at hq0
      have heq := eq_neg_of_add_eq_zero_left hq0
      rw [heq, norm_neg, norm_mul, hη, one_mul]
    have hdetN : sliceDet (iteratedDenom p c N) (c ^ N) ξ' = 0 := by
      rw [sliceDet_eq_polytorus _ _ hξ, norm_eval_sliceRefl₁_polytorus _ hξ,
        norm_eval_sliceRefl₂_polytorus _ hξ, hnorm_eq, sub_self, Complex.ofReal_zero, mul_zero]
    rw [sliceDet_iteratedDenom_eq_pow hc hfull'.2.1] at hdetN
    have hdet : sliceDet p c ξ' = 0 := by
      by_contra hne0
      exact pow_ne_zero N hne0 hdetN
    obtain ⟨η₀, _, hsing₀⟩ := (sliceDet_eq_zero_iff_exists_singularity hp hc hξ).mp hdet
    have hne : sliceMatrix p c ξ' ^ N ≠ 0 := by
      have hm := hmat (Fin.snoc ξ' η₀) ((mem_polydiscSingularitySet_iff).mpr hsing₀)
      simpa using hm
    have ht_ne : (sliceMatrix p c ξ').trace ^ (N - 1) ≠ 0 := by
      intro ht0
      rw [sliceMatrix_pow_eq_trace_pow_smul p c hdet hN, ht0, zero_smul] at hne
      exact hne rfl
    rw [heval_rel hdet] at hq0
    exact (mul_eq_zero.mp hq0).resolve_left ht_ne
  · intro hp0
    have hsing : IsPolydiscBoundarySingularity (ratInner p c 0) (Fin.snoc ξ' η) := by
      rw [← mem_polydiscSingularitySet_iff, hp.singularitySet_eq hc, ← hζ_eq]
      exact ⟨hζ, hp0⟩
    have hdet : sliceDet p c ξ' = 0 :=
      (sliceDet_eq_zero_iff_exists_singularity hp hc hξ).mpr ⟨η, hη, hsing⟩
    rw [heval_rel hdet, hp0, mul_zero]

/-- **Singularity preservation under full-polydegree iteration**: under `HasFullPolydegree p c N`
and non-vanishing `(sliceMatrix p c (Fin.init ζ)) ^ N ≠ 0` at every singularity of `ratInner p c 0`,
`iteratedSliceFun (ratInner p c 0) N` has the exact same boundary singularity set as
`ratInner p c 0`. -/
theorem polydiscSingularitySet_iteratedSliceFun_eq {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hN : 1 ≤ N)
    (hfull : HasFullPolydegree p c N)
    (hmat : ∀ ζ ∈ polydiscSingularitySet (ratInner p c 0),
      sliceMatrix p c (Fin.init ζ) ^ N ≠ 0) :
    polydiscSingularitySet (iteratedSliceFun (ratInner p c 0) N) =
      polydiscSingularitySet (ratInner p c 0) := by
  have hcN : ‖c ^ N‖ = 1 := by rw [norm_pow, hc, one_pow]
  rw [polydiscSingularitySet_ratInner_eq (isStableOnPolydisc_iteratedDenom hp hc N)
      (isAtoral_iteratedDenom hc hfull) hcN 0
      (fun z hz ↦ iteratedSliceFun_eq_ratInner_of_mem_unitPolydisc hp hc hfull hz),
    hp.singularitySet_eq hc]
  ext ζ
  exact and_congr_right fun hζ ↦
    eval_iteratedDenom_eq_zero_iff_eval_eq_zero_polytorus hp hc hN hfull hmat hζ

/-- **Bidisc singularity preservation**: in dimension $d = 2$ (`m = 1`), `HasFullPolydegree p c N`
alone suffices for `iteratedSliceFun (ratInner p c 0) N` to have the exact same boundary
singularity set as `ratInner p c 0`. -/
theorem polydiscSingularitySet_iteratedSliceFun_eq_bidisc {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hN : 1 ≤ N)
    (hfull : HasFullPolydegree p c N) :
    polydiscSingularitySet (iteratedSliceFun (ratInner p c 0) N) =
      polydiscSingularitySet (ratInner p c 0) :=
  polydiscSingularitySet_iteratedSliceFun_eq hp hc hN hfull
    fun ζ _ ↦ sliceMatrix_pow_ne_zero_of_hasFullPolydegree_bidisc hfull (Fin.init ζ)

end SameSingularities

/-! ### Section 2: Local $L^q$ derivative integrability scaling -/

section MainTheorem

private lemma eval_iteratedDenom_ne_zero_of_sliceDet_ne_zero {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) {ζ : Fin (m + 1) → ℂ} (hζ : ζ ∈ polytorus (Fin (m + 1)))
    (hdet : sliceDet p c (Fin.init ζ) ≠ 0) (k : ℕ) :
    eval ζ (iteratedDenom p c k) ≠ 0 ∧
      ‖eval ζ (iteratedNum p c k) / eval ζ (iteratedDenom p c k)‖ = 1 := by
  have hξ_torus : Fin.init ζ ∈ polytorus (Fin m) :=
    mem_polytorus_iff.mpr fun i ↦ mem_polytorus_iff.mp hζ i.castSucc
  induction k with
  | zero =>
    simp [mem_polytorus_iff.mp hζ (Fin.last m)]
  | succ k ih =>
    rcases ih with ⟨hv, hw_norm⟩
    let w : ℂ := eval ζ (iteratedNum p c k) / eval ζ (iteratedDenom p c k)
    have hsnoc_torus : Fin.snoc (Fin.init ζ) w ∈ polytorus (Fin (m + 1)) :=
      mem_polytorus_iff.mpr fun i ↦ by
        cases i using Fin.lastCases with
        | last => simpa [w] using hw_norm
        | cast j => simpa using mem_polytorus_iff.mp hξ_torus j
    have hp_ne : eval (Fin.snoc (Fin.init ζ) w) p ≠ 0 := by
      intro h0
      have hsing : IsPolydiscBoundarySingularity (ratInner p c 0) (Fin.snoc (Fin.init ζ) w) := by
        rw [← mem_polydiscSingularitySet_iff, hp.singularitySet_eq hc]
        exact ⟨hsnoc_torus, h0⟩
      exact hdet ((sliceDet_eq_zero_iff_exists_singularity hp hc hξ_torus).mpr
        ⟨w, hw_norm, hsing⟩)
    have hden_eq := eval_iteratedDenom_succ_eq_mul hp.2.2.2.1.le c k hv
    have hnum_eq := eval_iteratedNum_succ_eq_mul hp.2.2.2.1 c k hv
    refine ⟨by rw [hden_eq]; exact mul_ne_zero hv hp_ne, ?_⟩
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hv, norm_div, norm_mul, hc, one_mul,
      norm_eval_reflection_polytorus p hsnoc_torus, div_self (norm_ne_zero_iff.mpr hp_ne)]

private lemma eventuallyEq_iteratedSliceFun_ratInner_of_sliceDet_ne_zero {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hfull : HasFullPolydegree p c N)
    {ζ : Fin (m + 1) → ℂ} (hζ : ζ ∈ polytorus (Fin (m + 1)))
    (hdet : sliceDet p c (Fin.init ζ) ≠ 0) :
    iteratedSliceFun (ratInner p c 0) N =ᶠ[𝓝 ζ] ratInner (iteratedDenom p c N) (c ^ N) 0 := by
  have hfull' := hasFullPolydegree_iff.mp hfull
  let V : Set (Fin (m + 1) → ℂ) :=
    ⋂ k ∈ Finset.range (N + 1), {z : Fin (m + 1) → ℂ | eval z (iteratedDenom p c k) ≠ 0}
  have hV_open : IsOpen V := isOpen_biInter_finset fun k _ ↦
    isOpen_ne.preimage (continuous_eval (iteratedDenom p c k))
  have hζV : ζ ∈ V := Set.mem_iInter₂.mpr fun k _ ↦
    (eval_iteratedDenom_ne_zero_of_sliceDet_ne_zero hp hc hζ hdet k).1
  refine eventually_of_mem (hV_open.mem_nhds hζV) fun z hzV ↦ ?_
  have hz_ne : ∀ k ≤ N, eval z (iteratedDenom p c k) ≠ 0 := fun k hk ↦
    Set.mem_iInter₂.mp hzV k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hiter : ∀ k ≤ N, iteratedSliceFun (ratInner p c 0) k z =
      eval z (iteratedNum p c k) / eval z (iteratedDenom p c k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      have hv : eval z (iteratedDenom p c k) ≠ 0 := hz_ne k hk_le
      have hden_eq := eval_iteratedDenom_succ_eq_mul hp.2.2.2.1.le c k hv
      have hnum_eq := eval_iteratedNum_succ_eq_mul hp.2.2.2.1 c k hv
      rw [iteratedSliceFun_succ, ih hk_le, ratInner_apply]
      simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
      rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hv]
  rw [hiter N le_rfl, iteratedNum_eq_C_mul_reflection hc hfull'.2.1 hfull'.2.2, ratInner_apply]
  simp

private lemma ae_partialDeriv_last_iteratedSliceFun_eq_ratInner {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hfull : HasFullPolydegree p c N) :
    (fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦
      TauCeti.partialDeriv (Fin.last m) (iteratedSliceFun (ratInner p c 0) N)
        (polydiscChar θ)) =ᵐ[polydiscTorusMeasure (m + 1)]
      fun θ ↦ TauCeti.partialDeriv (Fin.last m) (ratInner (iteratedDenom p c N) (c ^ N) 0)
        (polydiscChar θ) := by
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have hP_ne : rename Fin.castSucc (sliceDetPoly p c) ≠ (0 : MvPolynomial (Fin (m + 1)) ℂ) := by
    intro h0
    have hinj := rename_injective (R := ℂ) Fin.castSucc (Fin.castSucc_injective m)
    exact sliceDetPoly_ne_zero hp hc_ne (hinj (by simpa using h0))
  have hae : ∀ᵐ θ ∂(polydiscTorusMeasure (m + 1)),
      sliceDet p c (Fin.init (polydiscChar θ)) ≠ 0 := by
    have hz0 := polydiscTorusMeasure_eval_eq_zero_eq_zero hP_ne
    refine ae_iff.mpr (by
      convert hz0 using 2
      ext θ
      have hcomp : polydiscRadialPoint (fun _ ↦ 1) θ ∘ Fin.castSucc =
          Fin.init (polydiscRadialPoint (fun _ ↦ 1) θ) := by ext i; rfl
      simp only [Set.mem_ofPred_eq, ne_eq, not_not, polydiscChar_def, eval_rename, hcomp,
        eval_sliceDetPoly])
  filter_upwards [hae] with θ hdet
  have hev := eventuallyEq_iteratedSliceFun_ratInner_of_sliceDet_ne_zero hp hc hfull
    (polydiscChar_mem_polytorus θ) hdet
  simp only [TauCeti.partialDeriv_apply, hev.fderiv_eq]

/-- Under `HasFullPolydegree p c N`, local $L^{q'}$ derivative integrability of
`iteratedSliceFun (ratInner p c 0) N` coincides with that of
`ratInner (iteratedDenom p c N) (c ^ N) 0` at every point `ζ`. -/
theorem isLocalLpDerivAt_iteratedSliceFun_iff_ratInner {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hfull : HasFullPolydegree p c N)
    (ζ : Fin (m + 1) → ℂ) (q' : ℝ) :
    IsLocalLpDerivAt (iteratedSliceFun (ratInner p c 0) N) ζ q' ↔
      IsLocalLpDerivAt (ratInner (iteratedDenom p c N) (c ^ N) 0) ζ q' := by
  have hae := ae_partialDeriv_last_iteratedSliceFun_eq_ratInner hp hc hfull
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ h.ae_eq (ae_restrict_of_ae hae), fun h ↦ h.ae_eq (ae_restrict_of_ae hae.symm)⟩

/-- Under `HasFullPolydegree p c N`, global $L^{q'}$ derivative integrability of
`iteratedSliceFun (ratInner p c 0) N` coincides with that of
`ratInner (iteratedDenom p c N) (c ^ N) 0`. -/
theorem isGlobalLpDeriv_iteratedSliceFun_iff_ratInner {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hfull : HasFullPolydegree p c N) (q' : ℝ) :
    IsGlobalLpDeriv (iteratedSliceFun (ratInner p c 0) N) q' ↔
      IsGlobalLpDeriv (ratInner (iteratedDenom p c N) (c ^ N) 0) q' := by
  have hae := ae_partialDeriv_last_iteratedSliceFun_eq_ratInner hp hc hfull
  exact ⟨fun h ↦ h.ae_eq hae, fun h ↦ h.ae_eq hae.symm⟩

private lemma polydiscTorusMeasure_setLIntegral_box' {m : ℕ}
    (U : Set (Fin m → AddCircle (1 : ℝ))) (hU : MeasurableSet U)
    (V : Set (AddCircle (1 : ℝ))) (hV : MeasurableSet V)
    (f : (Fin (m + 1) → AddCircle (1 : ℝ)) → ℝ≥0∞)
    (hf : AEMeasurable f (polydiscTorusMeasure (m + 1))) :
    ∫⁻ θ in {θ : Fin (m + 1) → AddCircle (1 : ℝ) | Fin.init θ ∈ U ∧ θ (Fin.last m) ∈ V},
        f θ ∂(polydiscTorusMeasure (m + 1)) =
      ∫⁻ θ' in U,
        (∫⁻ φ in V, f (Fin.snoc θ' φ) ∂PolydiscHardyCore.unitCircleMeasure)
        ∂(polydiscTorusMeasure m) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let B : Set (Fin (m + 1) → AddCircle (1 : ℝ)) :=
    {θ | Fin.init θ ∈ U ∧ θ (Fin.last m) ∈ V}
  have hB : MeasurableSet B :=
    (hU.preimage (continuous_pi fun i ↦ continuous_apply i.castSucc).measurable).inter
      (hV.preimage (continuous_apply (Fin.last m)).measurable)
  let e := (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (m + 1) ↦ AddCircle (1 : ℝ)) (Fin.last m)).symm
  have he_eq : ∀ x : AddCircle (1 : ℝ) × (Fin m → AddCircle (1 : ℝ)),
      e x = Fin.snoc x.2 x.1 := fun ⟨φ, θ'⟩ ↦ by
    ext i; simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    cases i using Fin.lastCases with
    | last => simp
    | cast j => rw [← congrFun Fin.succAbove_last j, Fin.insertNth_apply_succAbove]; simp
  have hmp : MeasurePreserving e
      (PolydiscHardyCore.unitCircleMeasure.prod (polydiscTorusMeasure m))
      (polydiscTorusMeasure (m + 1)) := by
    have hmp0 := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ AddCircle.haarAddCircle (T := 1)) (Fin.last m)).symm
    rwa [← polydiscTorusMeasure_def (m + 1), ← polydiscTorusMeasure_def m,
      ← PolydiscHardyCore.unitCircleMeasure_def] at hmp0
  have hcomp_meas : AEMeasurable (B.indicator f ∘ e)
      (PolydiscHardyCore.unitCircleMeasure.prod (polydiscTorusMeasure m)) :=
    (hmp.map_eq.symm ▸ (hf.indicator hB)).comp_aemeasurable hmp.aemeasurable
  rw [← lintegral_indicator hB, hmp.lintegral_map_equiv (B.indicator f) e]
  change ∫⁻ a, (B.indicator f ∘ e) a
      ∂(PolydiscHardyCore.unitCircleMeasure.prod (polydiscTorusMeasure m)) = _
  rw [lintegral_prod_symm _ hcomp_meas]
  have hcongr (θ' : Fin m → AddCircle (1 : ℝ)) :
      (∫⁻ φ, B.indicator f (e (φ, θ')) ∂PolydiscHardyCore.unitCircleMeasure) =
        U.indicator (fun θ'' ↦ ∫⁻ φ in V, f (Fin.snoc θ'' φ)
          ∂PolydiscHardyCore.unitCircleMeasure) θ' := by
    by_cases hθ' : θ' ∈ U
    · simp only [Set.indicator_of_mem hθ', ← lintegral_indicator hV]
      refine lintegral_congr fun φ ↦ ?_
      rw [he_eq]
      by_cases hφ : φ ∈ V <;> simp [B, hθ', hφ]
    · simp only [Set.indicator_of_notMem hθ']
      have h0 (φ : AddCircle (1 : ℝ)) : B.indicator f (e (φ, θ')) = 0 :=
        Set.indicator_of_notMem
          (fun h ↦ hθ' (by rw [he_eq] at h; simpa [B] using h.1)) _
      simp_rw [h0]; simp
  simp only [Function.comp_apply]
  rw [lintegral_congr hcongr]; exact lintegral_indicator hU _

private lemma exists_circleChar_eq' {η : ℂ} (hη : ‖η‖ = 1) :
    ∃ φ : AddCircle (1 : ℝ), PolydiscHardyCore.circleChar φ = η := by
  obtain ⟨θ, hθ⟩ := exists_polydiscChar_eq (m := 1) (mem_polytorus_iff.mpr fun _ ↦ hη)
  exact ⟨θ 0, by simpa using congrFun hθ 0⟩

private lemma exists_open_preimage_polydiscChar_eq' {m : ℕ}
    {U : Set (Fin m → AddCircle (1 : ℝ))} (hU : IsOpen U) :
    ∃ W : Set (Fin m → ℂ), IsOpen W ∧ polydiscChar ⁻¹' W = U := by
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp
    ((homeomorphPolydiscChar m).isOpen_image.mpr hU)
  refine ⟨W, hW_open, ?_⟩; ext θ
  change (⟨polydiscChar θ, polydiscChar_mem_polytorus θ⟩ : polytorus (Fin m)) ∈
      Subtype.val ⁻¹' W ↔ θ ∈ U
  rw [hW_eq]; exact (homeomorphPolydiscChar m).injective.mem_set_image

private lemma isLocalLpDerivAt_iff_exists_open_lintegral_sliceDet_lt_top_of_slicePoly₁_ne_zero
    {m : ℕ} {q : MvPolynomial (Fin (m + 1)) ℂ} (hq_stab : q.IsStableOnPolydisc)
    (hq_deg : q.degreeOf (Fin.last m) = 1) {c' : ℂ} (hc' : ‖c'‖ = 1)
    (hq_slice1 : ∀ ξ' ∈ polytorus (Fin m), eval ξ' (slicePoly₁ q) ≠ 0)
    (hq_det_ne : sliceDetPoly q c' ≠ 0)
    (θ₀ : Fin m → AddCircle (1 : ℝ)) {η : ℂ} (hη : ‖η‖ = 1)
    (hz : eval (Fin.snoc (polydiscChar θ₀) η) q = 0) {q' : ℝ} (hq' : 1 ≤ q') :
    IsLocalLpDerivAt (ratInner q c' 0) (Fin.snoc (polydiscChar θ₀) η) q' ↔
      ∃ U : Set (Fin m → AddCircle (1 : ℝ)), IsOpen U ∧ θ₀ ∈ U ∧
        ∫⁻ θ' in U, ENNReal.ofReal ‖sliceDet q c' (polydiscChar θ')‖ ^ (1 - q')
          ∂(polydiscTorusMeasure m) < ⊤ := by
  have hB₁_ne : ∀ ξ' ∈ polytorus (Fin m), eval ξ' (sliceRefl₁ q) ≠ 0 := fun ξ' hξ h0 ↦ by
    have hn := norm_eval_sliceRefl₁_polytorus q hξ
    rw [h0, norm_zero] at hn
    exact hq_slice1 ξ' hξ (norm_eq_zero.mp hn.symm)
  have hdet_eq (θ' : Fin m → AddCircle (1 : ℝ)) :
      ‖sliceDet q c' (polydiscChar θ')‖ =
        ‖eval (polydiscChar θ') (sliceRefl₁ q)‖ ^ 2 -
          ‖eval (polydiscChar θ') (sliceRefl₂ q)‖ ^ 2 := by
    rw [norm_sliceDet_eq_polytorus_of_isStable hq_stab hq_deg.le c' (polydiscChar_mem_polytorus θ'),
      hc', one_mul]
  have hae_det : ∀ᵐ θ' ∂(polydiscTorusMeasure m), sliceDet q c' (polydiscChar θ') ≠ 0 :=
    ae_iff.mpr (by
      simpa [polydiscChar_def] using polydiscTorusMeasure_eval_eq_zero_eq_zero hq_det_ne)
  have hzp_lt {θ' : Fin m → AddCircle (1 : ℝ)} (hdet : sliceDet q c' (polydiscChar θ') ≠ 0) :
      ‖sliceZeroPole q (polydiscChar θ')‖ < 1 := by
    have h1 := hB₁_ne _ (polydiscChar_mem_polytorus θ')
    have hpos : 0 < 1 - ‖sliceZeroPole q (polydiscChar θ')‖ ^ 2 := by
      rw [one_sub_norm_sq_sliceZeroPole q h1, ← hdet_eq θ']
      exact div_pos (norm_pos_iff.mpr hdet) (sq_pos_of_pos (norm_pos_iff.mpr h1))
    exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
  have hpd_eq {θ' : Fin m → AddCircle (1 : ℝ)} (hdet : sliceDet q c' (polydiscChar θ') ≠ 0)
      (φ : AddCircle (1 : ℝ)) :
      ‖TauCeti.partialDeriv (Fin.last m) (ratInner q c' 0)
          (polydiscChar (Fin.snoc θ' φ))‖ₑ ^ q' =
        ENNReal.ofReal (poissonKernel 0 (sliceZeroPole q (polydiscChar θ'))
          (PolydiscHardyCore.circleChar φ)) ^ q' := by
    rw [polydiscChar_snoc, ← ofReal_norm]
    have hζ := polydiscChar_mem_polytorus θ'
    have hζd := PolydiscHardyCore.norm_circleChar φ
    have hq_ne : eval (Fin.snoc (polydiscChar θ') (PolydiscHardyCore.circleChar φ)) q ≠ 0 := by
      intro h0
      rw [eval_snoc_eq_of_degreeOf_last_le_one hq_deg.le] at h0
      have hne := eq_neg_of_add_eq_zero_left h0
      have hnorm : ‖eval (polydiscChar θ') (slicePoly₁ q)‖ =
          ‖eval (polydiscChar θ') (slicePoly₂ q)‖ := by
        rw [hne, norm_neg, norm_mul, hζd, one_mul]
      apply hdet
      rw [sliceDet_eq_polytorus q c' hζ, norm_eval_sliceRefl₁_polytorus q hζ,
        norm_eval_sliceRefl₂_polytorus q hζ, hnorm, sub_self, Complex.ofReal_zero, mul_zero]
    have hdiff_at : DifferentiableAt ℂ (ratInner q c' 0)
        (Fin.snoc (polydiscChar θ') (PolydiscHardyCore.circleChar φ)) := by
      have hrat : ratInner q c' 0 = fun w ↦ (c' * eval w q.reflection) * (eval w q)⁻¹ := by
        ext w; simp [ratInner_apply, div_eq_mul_inv]
      rw [hrat]
      exact ((differentiable_eval q.reflection _).const_mul c').mul
        ((differentiable_eval q _).inv hq_ne)
    rw [TauCeti.partialDeriv_eq_deriv_update hdiff_at (Fin.last m)]
    have hupd : (fun s : ℂ ↦ ratInner q c' 0
          (Function.update (Fin.snoc (polydiscChar θ') (PolydiscHardyCore.circleChar φ))
            (Fin.last m) s)) =
        fun s : ℂ ↦ sliceMobiusU q c' (polydiscChar θ') *
          ((s - sliceZeroPole q (polydiscChar θ')) /
            (1 - (starRingEnd ℂ) (sliceZeroPole q (polydiscChar θ')) * s)) := by
      ext s
      have hfn : Function.update (Fin.snoc (polydiscChar θ') (PolydiscHardyCore.circleChar φ))
          (Fin.last m) s = (Fin.snoc (polydiscChar θ') s : Fin (m + 1) → ℂ) := by
        ext i; cases i using Fin.lastCases with
        | last => simp
        | cast j => rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne]; simp
      rw [hfn]
      exact ratInner_snoc_eq_moebius hq_deg c' hζ (hB₁_ne _ hζ) s
    rw [hupd, Fin.snoc_last,
      norm_deriv_moebius_mul_eq_poissonKernel (norm_sliceMobiusU hc' hζ (hq_slice1 _ hζ))
        (hzp_lt hdet) hζd]
  have hB₁_cont : Continuous (fun θ' : Fin m → AddCircle (1 : ℝ) ↦
      ‖eval (polydiscChar θ') (sliceRefl₁ q)‖ ^ 2) :=
    ((continuous_eval (sliceRefl₁ q)).comp (continuous_polydiscChar m)).norm.pow 2
  obtain ⟨θ_min, _, hθ_min⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hB₁_cont.continuousOn
  obtain ⟨θ_max, _, hθ_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hB₁_cont.continuousOn
  let c₁ : ℝ := ‖eval (polydiscChar θ_min) (sliceRefl₁ q)‖ ^ 2
  let c₂ : ℝ := ‖eval (polydiscChar θ_max) (sliceRefl₁ q)‖ ^ 2
  have hc₁ : 0 < c₁ :=
    sq_pos_of_pos (norm_pos_iff.mpr (hB₁_ne _ (polydiscChar_mem_polytorus _)))
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ (hθ_max (Set.mem_univ θ_min))
  have hrpow_bd {θ' : Fin m → AddCircle (1 : ℝ)} (hdet : sliceDet q c' (polydiscChar θ') ≠ 0) :
      c₁ ^ (q' - 1) * ‖sliceDet q c' (polydiscChar θ')‖ ^ (1 - q') ≤
          (1 - ‖sliceZeroPole q (polydiscChar θ')‖ ^ 2) ^ (1 - q') ∧
        (1 - ‖sliceZeroPole q (polydiscChar θ')‖ ^ 2) ^ (1 - q') ≤
          c₂ ^ (q' - 1) * ‖sliceDet q c' (polydiscChar θ')‖ ^ (1 - q') := by
    have h1 := hB₁_ne _ (polydiscChar_mem_polytorus θ')
    have h1sub : 1 - ‖sliceZeroPole q (polydiscChar θ')‖ ^ 2 =
        ‖sliceDet q c' (polydiscChar θ')‖ / ‖eval (polydiscChar θ') (sliceRefl₁ q)‖ ^ 2 := by
      rw [one_sub_norm_sq_sliceZeroPole q h1, hdet_eq θ']
    have hdp : 0 < ‖sliceDet q c' (polydiscChar θ')‖ := norm_pos_iff.mpr hdet
    have hB_pos : 0 < ‖eval (polydiscChar θ') (sliceRefl₁ q)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr h1)
    have hrdiv (a : ℝ) (ha : 0 < a) :
        (‖sliceDet q c' (polydiscChar θ')‖ / a) ^ (1 - q') =
          a ^ (q' - 1) * ‖sliceDet q c' (polydiscChar θ')‖ ^ (1 - q') := by
      rw [Real.div_rpow hdp.le ha.le, div_eq_mul_inv, ← Real.rpow_neg ha.le, neg_sub,
        mul_comm]
    refine ⟨?_, ?_⟩
    · rw [← hrdiv c₁ hc₁]
      exact Real.rpow_le_rpow_of_nonpos (by rw [h1sub]; exact div_pos hdp hB_pos)
        (by rw [h1sub]; exact div_le_div_of_nonneg_left hdp.le hc₁ (hθ_min (Set.mem_univ θ')))
        (by linarith)
    · rw [← hrdiv c₂ hc₂]
      exact Real.rpow_le_rpow_of_nonpos (div_pos hdp hc₂)
        (by rw [h1sub]
            exact div_le_div_of_nonneg_left hdp.le hB_pos (hθ_max (Set.mem_univ θ')))
        (by linarith)
  let F : (Fin (m + 1) → AddCircle (1 : ℝ)) → ℝ≥0∞ := fun θ ↦
    ‖TauCeti.partialDeriv (Fin.last m) (ratInner q c' 0) (polydiscChar θ)‖ₑ ^ q'
  have hF_meas : AEMeasurable F (polydiscTorusMeasure (m + 1)) := by
    have hae_q : ∀ᵐ θ ∂(polydiscTorusMeasure (m + 1)), eval (polydiscChar θ) q ≠ 0 :=
      ae_iff.mpr (by simpa [polydiscChar_def] using
        polydiscTorusMeasure_eval_eq_zero_eq_zero hq_stab.ne_zero)
    have hcongr : F =ᵐ[polydiscTorusMeasure (m + 1)]
        fun θ ↦ ‖sliceDet q c' (Fin.init (polydiscChar θ)) /
          (eval (polydiscChar θ) q) ^ 2‖ₑ ^ q' := by
      filter_upwards [hae_q] with θ hθ
      simp only [F, partialDeriv_last_ratInner_eq hq_deg c' hθ]
    have hmeas : Measurable (fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦
        ‖sliceDet q c' (Fin.init (polydiscChar θ)) / (eval (polydiscChar θ) q) ^ 2‖ₑ ^ q') := by
      have hdet_cont : Continuous (fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦
          sliceDet q c' (Fin.init (polydiscChar θ))) := by
        have heq : (fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦
              sliceDet q c' (Fin.init (polydiscChar θ))) =
            fun θ ↦ eval (polydiscChar θ) (rename Fin.castSucc (sliceDetPoly q c')) := by
          ext θ
          have hc : polydiscChar θ ∘ Fin.castSucc = Fin.init (polydiscChar θ) := by ext i; rfl
          simp [eval_rename, hc]
        rw [heq]; exact (continuous_eval _).comp (continuous_polydiscChar (m + 1))
      have hden_meas : Measurable (fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦
          (eval (polydiscChar θ) q) ^ 2) :=
        ((continuous_eval q).comp (continuous_polydiscChar (m + 1))).measurable.pow_const 2
      exact ((hdet_cont.measurable.div hden_meas).eNorm).pow_const q'
    exact hmeas.aemeasurable.congr hcongr.symm
  rw [isLocalLpDerivAt_iff_lintegral_lt_top hq_stab c' _ hq']
  constructor
  · rintro ⟨W, hW_open, hζW, hW_lt⟩
    obtain ⟨φ₀, hφ₀⟩ := exists_circleChar_eq' hη
    let Φ : (Fin m → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ) → Fin (m + 1) → AddCircle (1 : ℝ) :=
      fun x ↦ Fin.snoc x.1 x.2
    have hΦ_cont : Continuous Φ := continuous_pi fun i ↦ by
      cases i using Fin.lastCases with
      | last => simpa [Φ] using continuous_snd
      | cast j => simpa [Φ, Function.comp_def] using (continuous_apply j).comp continuous_fst
    have hmem_pre : (θ₀, φ₀) ∈ Φ ⁻¹' (polydiscChar ⁻¹' W) := by
      change polydiscChar (Fin.snoc θ₀ φ₀) ∈ W; simpa [polydiscChar_snoc, hφ₀] using hζW
    obtain ⟨U₁, V₁, hU₁_open, hV₁_open, hθ₀U₁, hφ₀V₁, hbox_sub⟩ := isOpen_prod_iff.mp
      ((hW_open.preimage (continuous_polydiscChar (m + 1))).preimage hΦ_cont) θ₀ φ₀ hmem_pre
    obtain ⟨δ, hδ_pos, hδ_low⟩ := exists_pos_nhds_lintegral_poissonKernel_rpow_ge φ₀
      (hV₁_open.mem_nhds hφ₀V₁) hq'
    have hzp0 : sliceZeroPole q (polydiscChar θ₀) = PolydiscHardyCore.circleChar φ₀ := by
      rw [hφ₀]
      have hξ := polydiscChar_mem_polytorus θ₀
      rw [eval_snoc_eq_of_degreeOf_last_le_one hq_deg.le] at hz
      have hstar := congrArg
        (fun z : ℂ ↦ (∏ i : Fin m, polydiscChar θ₀ i ^ q.degreeOf i.castSucc) * star z) hz
      simp only [star_add, star_mul', mul_add, mul_zero, star_zero] at hstar
      rw [← eval_sliceRefl₁_polytorus q hξ,
        show (∏ i : Fin m, polydiscChar θ₀ i ^ q.degreeOf i.castSucc) *
            (star η * star (eval (polydiscChar θ₀) (slicePoly₂ q))) =
            star η * eval (polydiscChar θ₀) (sliceRefl₂ q) by
          rw [eval_sliceRefl₂_polytorus q hξ]; ring] at hstar
      have hη_conj := star_mul_eq_one_of_norm_eq_one'' hη
      have hlin : η * eval (polydiscChar θ₀) (sliceRefl₁ q) +
          eval (polydiscChar θ₀) (sliceRefl₂ q) = 0 := by
        calc η * eval (polydiscChar θ₀) (sliceRefl₁ q) + eval (polydiscChar θ₀) (sliceRefl₂ q)
            = η * (eval (polydiscChar θ₀) (sliceRefl₁ q) +
                star η * eval (polydiscChar θ₀) (sliceRefl₂ q)) := by
              linear_combination -eval (polydiscChar θ₀) (sliceRefl₂ q) * hη_conj
          _ = 0 := by rw [hstar, mul_zero]
      have h1 := hB₁_ne _ hξ
      rw [sliceZeroPole_def]; field_simp [h1]; linear_combination -hlin
    have hzp_cont : Continuous (fun θ' : Fin m → AddCircle (1 : ℝ) ↦
        sliceZeroPole q (polydiscChar θ')) := by
      simp_rw [sliceZeroPole_def]
      exact (((continuous_eval (sliceRefl₂ q)).comp (continuous_polydiscChar m)).div
        ((continuous_eval (sliceRefl₁ q)).comp (continuous_polydiscChar m))
        fun θ' ↦ hB₁_ne _ (polydiscChar_mem_polytorus θ')).neg
    let U₂ : Set (Fin m → AddCircle (1 : ℝ)) :=
      {θ' | sliceZeroPole q (polydiscChar θ') ∈ Metric.ball (PolydiscHardyCore.circleChar φ₀) δ}
    let U := U₁ ∩ U₂
    have hU_open : IsOpen U := hU₁_open.inter (isOpen_ball.preimage hzp_cont)
    have hθ₀U : θ₀ ∈ U := ⟨hθ₀U₁, by dsimp [U₂]; rw [hzp0]; exact mem_ball_self hδ_pos⟩
    refine ⟨U, hU_open, hθ₀U, ?_⟩
    let C_low : ℝ := ((4 : ℝ) ^ (-q') / (2 * Real.pi)) * c₁ ^ (q' - 1)
    have hC_low_pos : 0 < C_low := mul_pos
      (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity))
      (Real.rpow_pos_of_pos hc₁ _)
    have hpt_U : ∀ᵐ θ' ∂((polydiscTorusMeasure m).restrict U),
        ENNReal.ofReal C_low * ENNReal.ofReal ‖sliceDet q c' (polydiscChar θ')‖ ^ (1 - q') ≤
          ∫⁻ φ in V₁, F (Fin.snoc θ' φ) ∂PolydiscHardyCore.unitCircleMeasure := by
      filter_upwards [ae_restrict_mem hU_open.measurableSet, ae_restrict_of_ae hae_det] with
        θ' hθ'U hdet
      have h_inner := hδ_low (sliceZeroPole q (polydiscChar θ')) (hzp_lt hdet) hθ'U.2
      simp_rw [F, hpd_eq hdet]
      rw [ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hdet),
        ← ENNReal.ofReal_mul hC_low_pos.le]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) h_inner
      calc C_low * ‖sliceDet q c' (polydiscChar θ')‖ ^ (1 - q')
          = ((4 : ℝ) ^ (-q') / (2 * Real.pi)) *
              (c₁ ^ (q' - 1) * ‖sliceDet q c' (polydiscChar θ')‖ ^ (1 - q')) := by
            dsimp [C_low]; ring
        _ ≤ ((4 : ℝ) ^ (-q') / (2 * Real.pi)) *
              (1 - ‖sliceZeroPole q (polydiscChar θ')‖ ^ 2) ^ (1 - q') :=
            mul_le_mul_of_nonneg_left (hrpow_bd hdet).1 (by positivity)
    have hchain : ENNReal.ofReal C_low *
        ∫⁻ θ' in U, ENNReal.ofReal ‖sliceDet q c' (polydiscChar θ')‖ ^ (1 - q')
          ∂(polydiscTorusMeasure m) < ⊤ :=
      calc ENNReal.ofReal C_low *
            ∫⁻ θ' in U, ENNReal.ofReal ‖sliceDet q c' (polydiscChar θ')‖ ^ (1 - q')
              ∂(polydiscTorusMeasure m)
          = ∫⁻ θ' in U, ENNReal.ofReal C_low *
              ENNReal.ofReal ‖sliceDet q c' (polydiscChar θ')‖ ^ (1 - q')
              ∂(polydiscTorusMeasure m) := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ ≤ ∫⁻ θ' in U, (∫⁻ φ in V₁, F (Fin.snoc θ' φ) ∂PolydiscHardyCore.unitCircleMeasure)
              ∂(polydiscTorusMeasure m) := lintegral_mono_ae hpt_U
        _ = ∫⁻ θ in {θ : Fin (m + 1) → AddCircle (1 : ℝ) |
                Fin.init θ ∈ U ∧ θ (Fin.last m) ∈ V₁}, F θ ∂(polydiscTorusMeasure (m + 1)) :=
            (polydiscTorusMeasure_setLIntegral_box' U hU_open.measurableSet V₁
              hV₁_open.measurableSet F hF_meas).symm
        _ ≤ ∫⁻ θ in polydiscChar ⁻¹' W, F θ ∂(polydiscTorusMeasure (m + 1)) :=
            lintegral_mono_set fun θ ⟨hi, hl⟩ ↦ by
              have hmem := hbox_sub (a := (Fin.init θ, θ (Fin.last m))) ⟨hi.1, hl⟩
              dsimp [Φ] at hmem; rwa [Set.mem_preimage, Fin.snoc_init_self] at hmem
        _ < ⊤ := hW_lt
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_low_pos).ne'] at hchain
    exact lt_irrefl _ hchain
  · rintro ⟨U, hU_open, hθ₀U, hU_lt⟩
    obtain ⟨W₀, hW₀_open, hW₀_pre⟩ := exists_open_preimage_polydiscChar_eq' hU_open
    let W : Set (Fin (m + 1) → ℂ) := (Fin.init : (Fin (m + 1) → ℂ) → Fin m → ℂ) ⁻¹' W₀
    have hζW : (Fin.snoc (polydiscChar θ₀) η : Fin (m + 1) → ℂ) ∈ W := by
      change Fin.init (Fin.snoc (polydiscChar θ₀) η : Fin (m + 1) → ℂ) ∈ W₀
      rw [Fin.init_snoc, ← Set.mem_preimage, hW₀_pre]; exact hθ₀U
    have hW_pre : polydiscChar ⁻¹' W =
        {θ : Fin (m + 1) → AddCircle (1 : ℝ) |
          Fin.init θ ∈ U ∧ θ (Fin.last m) ∈ Set.univ} := by
      ext θ; simp only [Set.mem_preimage, W, Set.mem_ofPred_eq, Set.mem_univ, and_true]
      have hinit : Fin.init (polydiscChar θ) = polydiscChar (Fin.init θ) := by
        ext i; simp [Fin.init_def]
      rw [hinit, ← Set.mem_preimage, hW₀_pre]
    refine ⟨W, hW₀_open.preimage (continuous_pi fun i ↦ continuous_apply i.castSucc), hζW, ?_⟩
    change ∫⁻ θ in polydiscChar ⁻¹' W, F θ ∂(polydiscTorusMeasure (m + 1)) < ⊤
    rw [hW_pre, polydiscTorusMeasure_setLIntegral_box' U hU_open.measurableSet Set.univ
      MeasurableSet.univ F hF_meas]
    let C_up : ℝ := (4 : ℝ) ^ (q' - 1) * c₂ ^ (q' - 1)
    have hpt_U : ∀ᵐ θ' ∂((polydiscTorusMeasure m).restrict U),
        (∫⁻ φ in Set.univ, F (Fin.snoc θ' φ) ∂PolydiscHardyCore.unitCircleMeasure) ≤
          ENNReal.ofReal C_up * ENNReal.ofReal ‖sliceDet q c' (polydiscChar θ')‖ ^ (1 - q') := by
      filter_upwards [ae_restrict_of_ae hae_det] with θ' hdet
      rw [Measure.restrict_univ]
      simp_rw [F, hpd_eq hdet]
      rw [ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hdet),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_nonneg hc₂.le _))]
      refine (lintegral_poissonKernel_rpow_le (hzp_lt hdet) hq').trans
        (ENNReal.ofReal_le_ofReal ?_)
      calc (4 : ℝ) ^ (q' - 1) * (1 - ‖sliceZeroPole q (polydiscChar θ')‖ ^ 2) ^ (1 - q')
          ≤ (4 : ℝ) ^ (q' - 1) *
              (c₂ ^ (q' - 1) * ‖sliceDet q c' (polydiscChar θ')‖ ^ (1 - q')) :=
            mul_le_mul_of_nonneg_left (hrpow_bd hdet).2 (Real.rpow_nonneg (by norm_num) _)
        _ = C_up * ‖sliceDet q c' (polydiscChar θ')‖ ^ (1 - q') := by dsimp [C_up]; ring
    calc ∫⁻ θ' in U, (∫⁻ φ in Set.univ, F (Fin.snoc θ' φ) ∂PolydiscHardyCore.unitCircleMeasure)
            ∂(polydiscTorusMeasure m)
        ≤ ∫⁻ θ' in U, ENNReal.ofReal C_up *
            ENNReal.ofReal ‖sliceDet q c' (polydiscChar θ')‖ ^ (1 - q')
            ∂(polydiscTorusMeasure m) := lintegral_mono_ae hpt_U
      _ = ENNReal.ofReal C_up *
            ∫⁻ θ' in U, ENNReal.ofReal ‖sliceDet q c' (polydiscChar θ')‖ ^ (1 - q')
              ∂(polydiscTorusMeasure m) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU_lt

private lemma ofReal_pow_rpow_one_sub {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 1 ≤ N)
    {q' : ℝ} (hq' : 1 ≤ q') :
    ENNReal.ofReal (x ^ N) ^ (1 - q') =
      ENNReal.ofReal x ^ (1 - (1 + (N : ℝ) * (q' - 1))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [zero_pow (Nat.one_le_iff_ne_zero.mp hN), ENNReal.ofReal_zero]
    rcases eq_or_lt_of_le hq' with rfl | hq'_gt
    · simp
    · have h1 : 1 - q' < 0 := by linarith
      have h2 : 1 - (1 + (N : ℝ) * (q' - 1)) < 0 := by nlinarith
      rw [ENNReal.zero_rpow_of_neg h1, ENNReal.zero_rpow_of_neg h2]
  · rw [ENNReal.ofReal_pow hx, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1; ring

/-- **Exact exponent scaling equivalence**: under `HasFullPolydegree p c N` and non-vanishing
`(sliceMatrix p c (Fin.init ζ)) ^ N ≠ 0` at every singularity, at any singularity `ζ₀` and
exponent `q' ≥ 1`, local $L^{q'}$ derivative integrability of `iteratedSliceFun (ratInner p c 0) N`
is equivalent to local $L^{1 + N(q' - 1)}$ derivative integrability of `ratInner p c 0`. -/
theorem isLocalLpDerivAt_iteratedSliceFun_iff {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hN : 1 ≤ N)
    (hfull : HasFullPolydegree p c N)
    (hmat : ∀ ζ ∈ polydiscSingularitySet (ratInner p c 0),
      sliceMatrix p c (Fin.init ζ) ^ N ≠ 0)
    {ζ₀ : Fin (m + 1) → ℂ} (hζ₀ : ζ₀ ∈ polydiscSingularitySet (ratInner p c 0))
    {q' : ℝ} (hq' : 1 ≤ q') :
    IsLocalLpDerivAt (iteratedSliceFun (ratInner p c 0) N) ζ₀ q' ↔
      IsLocalLpDerivAt (ratInner p c 0) ζ₀ (1 + (N : ℝ) * (q' - 1)) := by
  have hfull' := hasFullPolydegree_iff.mp hfull
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have hcN : ‖c ^ N‖ = 1 := by rw [norm_pow, hc, one_pow]
  have hζ₀_zero : ζ₀ ∈ polytorus (Fin (m + 1)) ∧ eval ζ₀ p = 0 := by
    rwa [hp.singularitySet_eq hc] at hζ₀
  obtain ⟨θ₀, hθ₀⟩ := exists_polydiscChar_eq
    (mem_polytorus_iff.mpr fun i ↦ mem_polytorus_iff.mp hζ₀_zero.1 i.castSucc)
  let η : ℂ := ζ₀ (Fin.last m)
  have hη : ‖η‖ = 1 := mem_polytorus_iff.mp hζ₀_zero.1 (Fin.last m)
  have hζ₀_eq : Fin.snoc (polydiscChar θ₀) η = ζ₀ := by
    rw [hθ₀]; ext i; cases i using Fin.lastCases <;> simp [η]
  have hz_p : eval (Fin.snoc (polydiscChar θ₀) η) p = 0 := hζ₀_eq.symm ▸ hζ₀_zero.2
  have hz_q : eval (Fin.snoc (polydiscChar θ₀) η) (iteratedDenom p c N) = 0 :=
    (eval_iteratedDenom_eq_zero_iff_eval_eq_zero_polytorus hp hc hN hfull hmat
      (hζ₀_eq.symm ▸ hζ₀_zero.1)).mpr hz_p
  have hdetN_ne : sliceDetPoly (iteratedDenom p c N) (c ^ N) ≠ 0 := by
    rw [sliceDetPoly_iteratedDenom_eq_pow hc hfull'.2.1]
    exact pow_ne_zero N (sliceDetPoly_ne_zero hp hc_ne)
  have hq'_scaled : 1 ≤ 1 + (N : ℝ) * (q' - 1) := by
    have : (0 : ℝ) ≤ (N : ℝ) * (q' - 1) := mul_nonneg (Nat.cast_nonneg N) (by linarith)
    linarith
  rw [← hζ₀_eq, isLocalLpDerivAt_iteratedSliceFun_iff_ratInner hp hc hfull,
    isLocalLpDerivAt_iff_exists_open_lintegral_sliceDet_lt_top_of_slicePoly₁_ne_zero
      (isStableOnPolydisc_iteratedDenom hp hc N) hfull'.2.2 hcN
      (fun ξ' hξ ↦
        eval_slicePoly₁_iteratedDenom_ne_zero_of_mem_polytorus hp hc hN hfull hmat hξ)
      hdetN_ne θ₀ hη hz_q hq',
    isLocalLpDerivAt_iff_exists_open_lintegral_sliceDet_lt_top hp hc θ₀ hη hz_p hq'_scaled]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hfn : (fun θ' : Fin m → AddCircle (1 : ℝ) ↦
        ENNReal.ofReal ‖sliceDet (iteratedDenom p c N) (c ^ N) (polydiscChar θ')‖ ^ (1 - q')) =
      fun θ' ↦ ENNReal.ofReal ‖sliceDet p c (polydiscChar θ')‖ ^
        (1 - (1 + (N : ℝ) * (q' - 1))) := by
    ext θ'
    rw [sliceDet_iteratedDenom_eq_pow hc hfull'.2.1, norm_pow]
    exact ofReal_pow_rpow_one_sub (norm_nonneg _) hN hq'
  rw [hfn]

/-- **Main local integrability scaling theorem**: if `ratInner p c 0` has local $z_d$-derivative
integrability index `1 + qStar` (`0 ≤ qStar`) at a singularity `ζ₀`, `1 ≤ N`,
`HasFullPolydegree p c N`, and `(sliceMatrix p c (Fin.init ζ)) ^ N ≠ 0` at every singularity `ζ`,
then `iteratedSliceFun (ratInner p c 0) N` has local $z_d$-derivative integrability index
`1 + qStar / N` at `ζ₀`. -/
theorem localDerivIntegrabilityIndex_iteratedSliceFun {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hN : 1 ≤ N) (hfull : HasFullPolydegree p c N)
    (hmat : ∀ ζ ∈ polydiscSingularitySet (ratInner p c 0),
      sliceMatrix p c (Fin.init ζ) ^ N ≠ 0)
    {ζ₀ : Fin (m + 1) → ℂ} (hζ₀ : ζ₀ ∈ polydiscSingularitySet (ratInner p c 0))
    {qStar : ℝ} (hqStar : 0 ≤ qStar)
    (hidx : localDerivIntegrabilityIndex (ratInner p c 0) ζ₀ = ((1 + qStar : ℝ) : EReal)) :
    localDerivIntegrabilityIndex (iteratedSliceFun (ratInner p c 0) N) ζ₀ =
      ((1 + qStar / (N : ℝ) : ℝ) : EReal) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1_p : IsLocalLpDerivAt (ratInner p c 0) ζ₀ 1 :=
    isLocalLpDerivAt_one_of_isFiniteSingularity hp hc ζ₀
  have h1_iter : IsLocalLpDerivAt (iteratedSliceFun (ratInner p c 0) N) ζ₀ 1 := by
    rw [isLocalLpDerivAt_iteratedSliceFun_iff hp hc hN hfull hmat hζ₀ le_rfl]
    simpa using h1_p
  obtain ⟨hlt_p, hgt_p⟩ := (localDerivIntegrabilityIndex_eq_coe_iff h1_p).mp hidx
  rw [localDerivIntegrabilityIndex_eq_coe_iff h1_iter]
  refine ⟨fun q' hq'1 hq'_lt ↦ ?_, fun q' hq'_gt ↦ ?_⟩
  · rw [isLocalLpDerivAt_iteratedSliceFun_iff hp hc hN hfull hmat hζ₀ hq'1]
    refine hlt_p _ (by nlinarith) ?_
    have hmul : (N : ℝ) * (q' - 1) < qStar := by
      have hsub : q' - 1 < qStar / (N : ℝ) := by linarith
      exact (lt_div_iff₀' hNpos).mp hsub
    linarith
  · have hq'1 : 1 ≤ q' := by
      have : 0 ≤ qStar / (N : ℝ) := div_nonneg hqStar hNpos.le
      linarith
    rw [isLocalLpDerivAt_iteratedSliceFun_iff hp hc hN hfull hmat hζ₀ hq'1]
    refine hgt_p _ ?_
    have hmul : qStar < (N : ℝ) * (q' - 1) := by
      have hsub : qStar / (N : ℝ) < q' - 1 := by linarith
      exact (div_lt_iff₀' hNpos).mp hsub
    linarith

/-- Specialization of `localDerivIntegrabilityIndex_iteratedSliceFun` at the canonical boundary
singularity `fun _ ↦ (1 : ℂ)`. -/
theorem localDerivIntegrabilityIndex_iteratedSliceFun_one {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hN : 1 ≤ N) (hfull : HasFullPolydegree p c N)
    (hmat : ∀ ζ ∈ polydiscSingularitySet (ratInner p c 0),
      sliceMatrix p c (Fin.init ζ) ^ N ≠ 0)
    (hz : eval (fun _ : Fin (m + 1) ↦ (1 : ℂ)) p = 0)
    {qStar : ℝ} (hqStar : 0 ≤ qStar)
    (hidx : localDerivIntegrabilityIndex (ratInner p c 0) (fun _ ↦ 1) =
      ((1 + qStar : ℝ) : EReal)) :
    localDerivIntegrabilityIndex (iteratedSliceFun (ratInner p c 0) N) (fun _ ↦ 1) =
      ((1 + qStar / (N : ℝ) : ℝ) : EReal) :=
  localDerivIntegrabilityIndex_iteratedSliceFun hp hc hN hfull hmat
    (by rw [hp.singularitySet_eq hc]; exact ⟨mem_polytorus_iff.mpr fun _ ↦ norm_one, hz⟩)
    hqStar hidx

/-- **Bidisc local integrability scaling**: in dimension $d = 2$ (`m = 1`),
`HasFullPolydegree p c N` alone yields the `1 + qStar / N` scaling theorem. -/
theorem localDerivIntegrabilityIndex_iteratedSliceFun_bidisc {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hN : 1 ≤ N)
    (hfull : HasFullPolydegree p c N)
    {ζ₀ : Fin 2 → ℂ} (hζ₀ : ζ₀ ∈ polydiscSingularitySet (ratInner p c 0))
    {qStar : ℝ} (hqStar : 0 ≤ qStar)
    (hidx : localDerivIntegrabilityIndex (ratInner p c 0) ζ₀ = ((1 + qStar : ℝ) : EReal)) :
    localDerivIntegrabilityIndex (iteratedSliceFun (ratInner p c 0) N) ζ₀ =
      ((1 + qStar / (N : ℝ) : ℝ) : EReal) :=
  localDerivIntegrabilityIndex_iteratedSliceFun hp hc hN hfull
    (fun ζ _ ↦ sliceMatrix_pow_ne_zero_of_hasFullPolydegree_bidisc hfull (Fin.init ζ))
    hζ₀ hqStar hidx

end MainTheorem

end Papers.arxiv_2207_08961
