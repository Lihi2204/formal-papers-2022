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

public import Papers.arxiv_2207_08961.IteratedScaling
public import Papers.arxiv_2207_08961.SymPowerFamily
public import Papers.arxiv_2207_08961.SymPowerExample

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Three-Variable Slice-Matrix Vanishing Counterexample

This module constructs an explicit tridisc ($d = 3$, `m = 2`) counterexample demonstrating that,
in dimension $d \ge 3$, the literal statements of Lemma `\ref{lem:samesings}` (`main.tex:215-217`)
and Theorem `\ref{thm:main}` (`main.tex:234-238`) fail without the non-vanishing slice-matrix power
hypothesis `(sliceMatrix p c (Fin.init ζ)) ^ N ≠ 0`.

Specifically, for the irreducible, polydisc-stable, atoral finite-singularity polynomial
`tridiscVanishDenom = C Complex.I * symDenom 2` (`i * (3 - z_0 - z_1 - z_2)`) with `c = 1` and
`N = 2`:

* `tridiscVanishDenom` satisfies `IsFiniteSingularityPoly`, has singleton singularity set
  `{(1, 1, 1)}`, has local $z_3$-derivative integrability index `1 + 1 = 2` at `(1, 1, 1)`, and
  satisfies `HasFullPolydegree tridiscVanishDenom 1 2`.
* Nevertheless, `sliceMatrix tridiscVanishDenom 1 (1, 1)` is nilpotent of order `2`
  (`sliceMatrix tridiscVanishDenom 1 (fun _ ↦ 1) ^ 2 = 0`).
* Consequently, the $2$-fold iterated slice composition
  `iteratedSliceFun (ratInner tridiscVanishDenom 1 0) 2` acquires the entire vertical unit circle
  `{(1, 1, w) | ‖w‖ = 1}` inside its boundary singularity set (refuting literal singularity
  preservation and finiteness of singularities), and its local $z_3$-derivative integrability index
  at `(1, 1, 1)` is at least `2` rather than `1 + 1 / 2 = 3 / 2` (refuting the literal scaling
  formula `1 + qStar / N`).

All declarations live in `namespace Papers.arxiv_2207_08961` and rely only on standard Lean
axioms.

## Main declarations

* **Counterexample polynomial and hypotheses**: `tridiscVanishDenom`, `tridiscVanishDenom_def`,
  `eval_tridiscVanishDenom`, `isFiniteSingularityPoly_tridiscVanishDenom`,
  `polydiscSingularitySet_tridiscVanishDenom`, `hasFullPolydegree_tridiscVanishDenom_two`,
  `sliceMatrix_tridiscVanishDenom_one_sq`, `localDerivIntegrabilityIndex_tridiscVanishDenom_one`.
* **Refutation of literal singularity preservation**:
  `mem_polydiscSingularitySet_iteratedSliceFun_tridiscVanishDenom_of_norm_eq_one`,
  `infinite_polydiscSingularitySet_iteratedSliceFun_tridiscVanishDenom`,
  `polydiscSingularitySet_iteratedSliceFun_tridiscVanishDenom_ne`,
  `not_literal_lem_samesings_tridisc`.
* **Refutation of literal integrability scaling**:
  `isLocalLpDerivAt_iteratedSliceFun_tridiscVanishDenom_of_lt_two`,
  `two_le_localDerivIntegrabilityIndex_iteratedSliceFun_tridiscVanishDenom`,
  `localDerivIntegrabilityIndex_iteratedSliceFun_tridiscVanishDenom_ne`,
  `not_literal_thm_main_tridisc`.
-/

public section

namespace Papers.arxiv_2207_08961

open MvPolynomial Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

/-! ### Section 1: The tridisc nilpotent-slice-matrix polynomial -/

section CounterexamplePoly

/-- The three-variable polynomial $p(z_0, z_1, z_2) = i (3 - z_0 - z_1 - z_2)$, whose reflection
is $-i \tilde{p}_3(z)$ and whose slice matrix at $(1, 1)$ is nonzero but nilpotent of index $2$. -/
noncomputable def tridiscVanishDenom : MvPolynomial (Fin 3) ℂ :=
  C Complex.I * symDenom 2

theorem tridiscVanishDenom_def : tridiscVanishDenom = C Complex.I * symDenom 2 := by rfl

@[simp]
theorem eval_tridiscVanishDenom (z : Fin 3 → ℂ) :
    eval z tridiscVanishDenom = Complex.I * (3 - (z 0 + z 1 + z 2)) := by
  rw [tridiscVanishDenom_def, map_mul, eval_C, eval_symDenom, Fin.sum_univ_three]
  norm_num

private lemma degreeOf_C_mul {σ : Type*} {α : ℂ} (hα : α ≠ 0) (q : MvPolynomial σ ℂ) (k : σ) :
    (C α * q).degreeOf k = q.degreeOf k := by
  have hsupp : (C α * q).support = q.support := by
    ext d
    simp only [mem_support_iff, coeff_C_mul, ne_eq, mul_eq_zero, not_or]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hα, h⟩⟩
  rw [degreeOf_eq_sup, degreeOf_eq_sup, hsupp]

private lemma degreeOf_tridiscVanishDenom (k : Fin 3) :
    tridiscVanishDenom.degreeOf k = 1 := by
  rw [tridiscVanishDenom_def, degreeOf_C_mul Complex.I_ne_zero, degreeOf_symDenom]

private lemma reflection_tridiscVanishDenom :
    tridiscVanishDenom.reflection = C (-Complex.I) * symNum 2 := by
  refine eq_of_eval_eq_on_polytorus fun ζ hζ ↦ ?_
  rw [eval_reflection_polytorus _ hζ, tridiscVanishDenom_def, map_mul, eval_C, star_mul',
    map_mul, eval_C, ← reflection_symDenom, eval_reflection_polytorus _ hζ]
  simp_rw [← tridiscVanishDenom_def, degreeOf_tridiscVanishDenom, degreeOf_symDenom,
    Complex.star_def, Complex.conj_I]
  ring

private lemma ratInner_tridiscVanishDenom_eq_neg_symRatInner (z : Fin 3 → ℂ) :
    ratInner tridiscVanishDenom 1 0 z = -symRatInner 2 z := by
  rw [ratInner_apply, symRatInner_apply, ratInner_apply, reflection_tridiscVanishDenom,
    tridiscVanishDenom_def, reflection_symDenom]
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, one_mul, map_mul, eval_C]
  rw [mul_div_mul_comm]
  have hi : (-Complex.I) / Complex.I = -1 := by
    rw [div_eq_iff Complex.I_ne_zero]
    ring
  rw [hi]
  ring

private lemma irreducible_tridiscVanishDenom : Irreducible tridiscVanishDenom := by
  rw [tridiscVanishDenom_def]
  have hunit : IsUnit (C Complex.I : MvPolynomial (Fin 3) ℂ) :=
    IsUnit.map C (isUnit_iff_ne_zero.mpr Complex.I_ne_zero)
  exact (associated_unit_mul_left (symDenom 2) (C Complex.I) hunit).symm.irreducible
    (irreducible_symDenom 2)

private lemma isStableOnPolydisc_tridiscVanishDenom :
    tridiscVanishDenom.IsStableOnPolydisc := by
  intro z hz h0
  rw [tridiscVanishDenom_def, map_mul, eval_C] at h0
  exact isStableOnPolydisc_symDenom 2 z hz ((mul_eq_zero.mp h0).resolve_left Complex.I_ne_zero)

private lemma isAtoral_tridiscVanishDenom : tridiscVanishDenom.IsAtoral := by
  intro d hd_p hd_r
  have hd_s : d ∣ symDenom 2 := by
    rw [tridiscVanishDenom_def] at hd_p
    obtain ⟨u, hu⟩ := hd_p
    refine ⟨C (-Complex.I) * u, ?_⟩
    have hmul := congrArg (C (-Complex.I) * ·) hu
    have hci : (C (-Complex.I) : MvPolynomial (Fin 3) ℂ) * C Complex.I = 1 := by
      rw [← map_mul]; simp
    calc symDenom 2 = (C (-Complex.I) * C Complex.I) * symDenom 2 := by rw [hci, one_mul]
      _ = C (-Complex.I) * (C Complex.I * symDenom 2) := by ring
      _ = C (-Complex.I) * (d * u) := hmul
      _ = d * (C (-Complex.I) * u) := by ring
  have hd_sr : d ∣ (symDenom 2).reflection := by
    rw [reflection_tridiscVanishDenom, ← reflection_symDenom] at hd_r
    obtain ⟨u, hu⟩ := hd_r
    refine ⟨C Complex.I * u, ?_⟩
    have hmul := congrArg (C Complex.I * ·) hu
    have hci : (C Complex.I : MvPolynomial (Fin 3) ℂ) * C (-Complex.I) = 1 := by
      rw [← map_mul]; simp
    calc (symDenom 2).reflection
        = (C Complex.I * C (-Complex.I)) * (symDenom 2).reflection := by rw [hci, one_mul]
      _ = C Complex.I * (C (-Complex.I) * (symDenom 2).reflection) := by ring
      _ = C Complex.I * (d * u) := hmul
      _ = d * (C Complex.I * u) := by ring
  exact isAtoral_symDenom (by omega) hd_s hd_sr

/-- The boundary singularity set of `ratInner tridiscVanishDenom 1 0` is the singleton
`{(1, 1, 1)}`. -/
theorem polydiscSingularitySet_tridiscVanishDenom :
    polydiscSingularitySet (ratInner tridiscVanishDenom 1 0) =
      {(fun _ : Fin 3 ↦ (1 : ℂ))} := by
  rw [polydiscSingularitySet_ratInner_eq isStableOnPolydisc_tridiscVanishDenom
    isAtoral_tridiscVanishDenom norm_one 0 fun _ _ ↦ rfl]
  ext ζ
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hζ, h0⟩
    rw [tridiscVanishDenom_def, map_mul, eval_C] at h0
    exact (eval_symDenom_eq_zero_iff_of_mem_polytorus hζ).mp
      ((mul_eq_zero.mp h0).resolve_left Complex.I_ne_zero)
  · rintro rfl
    refine ⟨mem_polytorus_iff.mpr fun _ ↦ norm_one, ?_⟩
    simp only [eval_tridiscVanishDenom]
    norm_num

/-- `tridiscVanishDenom` satisfies all hypotheses of `IsFiniteSingularityPoly`. -/
theorem isFiniteSingularityPoly_tridiscVanishDenom :
    IsFiniteSingularityPoly tridiscVanishDenom := by
  refine ⟨irreducible_tridiscVanishDenom, isStableOnPolydisc_tridiscVanishDenom,
    isAtoral_tridiscVanishDenom, degreeOf_tridiscVanishDenom (Fin.last 2), ?_, ?_⟩
  · rw [polydiscSingularitySet_tridiscVanishDenom]; exact Set.singleton_nonempty _
  · rw [polydiscSingularitySet_tridiscVanishDenom]; exact Set.finite_singleton _

/-- The local $z_3$-derivative integrability index of `ratInner tridiscVanishDenom 1 0` at
`(1, 1, 1)` equals `1 + 1` (i.e., `2`, so `qStar = 1`). -/
theorem localDerivIntegrabilityIndex_tridiscVanishDenom_one :
    localDerivIntegrabilityIndex (ratInner tridiscVanishDenom 1 0)
        (fun _ : Fin 3 ↦ (1 : ℂ)) = ((1 + 1 : ℝ) : EReal) := by
  have hfun : ratInner tridiscVanishDenom 1 0 = -symRatInner 2 := by
    ext z; exact ratInner_tridiscVanishDenom_eq_neg_symRatInner z
  have hpd_neg (z : Fin 3 → ℂ) :
      TauCeti.partialDeriv (Fin.last 2) (ratInner tridiscVanishDenom 1 0) z =
        -TauCeti.partialDeriv (Fin.last 2) (symRatInner 2) z := by
    rw [hfun]
    simp only [TauCeti.partialDeriv_apply, fderiv_neg, neg_apply]
  have hloc_iff (q : ℝ) :
      IsLocalLpDerivAt (ratInner tridiscVanishDenom 1 0) (fun _ : Fin 3 ↦ (1 : ℂ)) q ↔
        IsLocalLpDerivAt (symRatInner 2) (fun _ : Fin 3 ↦ (1 : ℂ)) q := by
    refine exists_congr fun U ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have heq : (fun θ : Fin 3 → AddCircle (1 : ℝ) ↦
          TauCeti.partialDeriv (Fin.last 2) (ratInner tridiscVanishDenom 1 0) (polydiscChar θ)) =
        -(fun θ : Fin 3 → AddCircle (1 : ℝ) ↦
          TauCeti.partialDeriv (Fin.last 2) (symRatInner 2) (polydiscChar θ)) := by
      ext θ; exact hpd_neg (polydiscChar θ)
    rw [heq]
    exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  have hidx_eq :
      localDerivIntegrabilityIndex (ratInner tridiscVanishDenom 1 0) (fun _ : Fin 3 ↦ (1 : ℂ)) =
        localDerivIntegrabilityIndex (symRatInner 2) (fun _ : Fin 3 ↦ (1 : ℂ)) := by
    simp only [localDerivIntegrabilityIndex_def, localDerivExponents_def]
    congr 2
    ext q
    exact and_congr_right fun _ ↦ hloc_iff q
  rw [hidx_eq, localDerivIntegrabilityIndex_symRatInner_one (by omega)]
  norm_num

end CounterexamplePoly

/-! ### Section 2: Explicit slice matrix, nilpotency at `(1, 1)`, and full polydegree -/

section SliceMatrixAndPolydegree

private lemma slicePoly₁_tridiscVanishDenom :
    slicePoly₁ tridiscVanishDenom = C Complex.I * (C 3 - X 0 - X 1) := by
  refine eq_of_eval_eq_on_polytorus fun ζ' _ ↦ ?_
  rw [eval_slicePoly₁, eval_tridiscVanishDenom]
  simp only [map_mul, map_sub, eval_C, eval_X]
  change Complex.I * (3 - ((Fin.snoc ζ' (0 : ℂ) : Fin 3 → ℂ) (0 : Fin 2).castSucc +
    (Fin.snoc ζ' (0 : ℂ) : Fin 3 → ℂ) (1 : Fin 2).castSucc +
    (Fin.snoc ζ' (0 : ℂ) : Fin 3 → ℂ) (Fin.last 2))) = _
  rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ring

private lemma slicePoly₂_tridiscVanishDenom :
    slicePoly₂ tridiscVanishDenom = C (-Complex.I) := by
  refine eq_of_eval_eq_on_polytorus fun ζ' _ ↦ ?_
  have h1 := eval_snoc_eq_of_degreeOf_last_le_one
    (degreeOf_tridiscVanishDenom (Fin.last 2)).le ζ' 1
  have h0 := eval_snoc_eq_of_degreeOf_last_le_one
    (degreeOf_tridiscVanishDenom (Fin.last 2)).le ζ' 0
  rw [eval_tridiscVanishDenom] at h1 h0
  change Complex.I * (3 - ((Fin.snoc ζ' (1 : ℂ) : Fin 3 → ℂ) (0 : Fin 2).castSucc +
    (Fin.snoc ζ' (1 : ℂ) : Fin 3 → ℂ) (1 : Fin 2).castSucc +
    (Fin.snoc ζ' (1 : ℂ) : Fin 3 → ℂ) (Fin.last 2))) = _ at h1
  change Complex.I * (3 - ((Fin.snoc ζ' (0 : ℂ) : Fin 3 → ℂ) (0 : Fin 2).castSucc +
    (Fin.snoc ζ' (0 : ℂ) : Fin 3 → ℂ) (1 : Fin 2).castSucc +
    (Fin.snoc ζ' (0 : ℂ) : Fin 3 → ℂ) (Fin.last 2))) = _ at h0
  rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at h1 h0
  rw [eval_C]
  linear_combination h1.symm - h0.symm

private lemma sliceRefl₁_tridiscVanishDenom :
    sliceRefl₁ tridiscVanishDenom = C (-Complex.I) * (C 3 * (X 0 * X 1) - X 0 - X 1) := by
  refine eq_of_eval_eq_on_polytorus fun ζ' hζ ↦ ?_
  rw [eval_sliceRefl₁_polytorus _ hζ, slicePoly₁_tridiscVanishDenom]
  have hd0 : tridiscVanishDenom.degreeOf (0 : Fin 2).castSucc = 1 := degreeOf_tridiscVanishDenom 0
  have hd1 : tridiscVanishDenom.degreeOf (1 : Fin 2).castSucc = 1 := degreeOf_tridiscVanishDenom 1
  simp only [Fin.prod_univ_two, hd0, hd1, pow_one, map_mul, map_sub, eval_C, eval_X, star_mul',
    star_sub, Complex.star_def, Complex.conj_I, map_ofNat]
  have h0 : ζ' 0 * (starRingEnd ℂ) (ζ' 0) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_polytorus_iff.mp hζ 0, one_pow,
      Complex.ofReal_one]
  have h1 : ζ' 1 * (starRingEnd ℂ) (ζ' 1) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_polytorus_iff.mp hζ 1, one_pow,
      Complex.ofReal_one]
  linear_combination Complex.I * ζ' 1 * h0 + Complex.I * ζ' 0 * h1

private lemma sliceRefl₂_tridiscVanishDenom :
    sliceRefl₂ tridiscVanishDenom = C Complex.I * (X 0 * X 1) := by
  refine eq_of_eval_eq_on_polytorus fun ζ' hζ ↦ ?_
  rw [eval_sliceRefl₂_polytorus _ hζ, slicePoly₂_tridiscVanishDenom]
  have hd0 : tridiscVanishDenom.degreeOf (0 : Fin 2).castSucc = 1 := degreeOf_tridiscVanishDenom 0
  have hd1 : tridiscVanishDenom.degreeOf (1 : Fin 2).castSucc = 1 := degreeOf_tridiscVanishDenom 1
  simp only [Fin.prod_univ_two, hd0, hd1, pow_one, map_mul, eval_C, eval_X, star_neg,
    Complex.star_def, Complex.conj_I, neg_neg]
  ring

/-- The slice matrix of `tridiscVanishDenom` at `(1, 1)` is nilpotent of index `2`. -/
theorem sliceMatrix_tridiscVanishDenom_one_sq :
    sliceMatrix tridiscVanishDenom 1 (fun _ : Fin 2 ↦ (1 : ℂ)) ^ 2 = 0 := by
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [sliceMatrix_apply, slicePoly₁_tridiscVanishDenom, slicePoly₂_tridiscVanishDenom,
      sliceRefl₁_tridiscVanishDenom, sliceRefl₂_tridiscVanishDenom]
  · linear_combination Complex.I_sq
  · ring
  · ring
  · linear_combination Complex.I_sq

private lemma sliceMatrixPoly_tridiscVanishDenom_sq_entries :
    let A : MvPolynomial (Fin 2) ℂ := C 3 * (X 0 * X 1) - X 0 - X 1
    let B : MvPolynomial (Fin 2) ℂ := X 0 * X 1
    let D : MvPolynomial (Fin 2) ℂ := C 3 - X 0 - X 1
    (sliceMatrixPoly tridiscVanishDenom 1 ^ 2) 0 0 = B - A ^ 2 ∧
      (sliceMatrixPoly tridiscVanishDenom 1 ^ 2) 0 1 = B * (A - D) ∧
      (sliceMatrixPoly tridiscVanishDenom 1 ^ 2) 1 0 = D - A ∧
      (sliceMatrixPoly tridiscVanishDenom 1 ^ 2) 1 1 = B - D ^ 2 := by
  dsimp only
  have hI2 : (C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 2 = -1 := by
    rw [sq, ← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hI2' : (C Complex.I : MvPolynomial (Fin 2) ℂ) * C Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hCI_neg : (C (-Complex.I) : MvPolynomial (Fin 2) ℂ) = -C Complex.I := map_neg C Complex.I
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
     simp only [sliceMatrixPoly_zero_zero, sliceMatrixPoly_zero_one, sliceMatrixPoly_one_zero,
       sliceMatrixPoly_one_one, map_one, one_mul, slicePoly₁_tridiscVanishDenom,
       slicePoly₂_tridiscVanishDenom, sliceRefl₁_tridiscVanishDenom, sliceRefl₂_tridiscVanishDenom,
       hCI_neg])
  · linear_combination
      ((C 3 * (X 0 * X 1) - X 0 - X 1) ^ 2 - X 0 * X 1) * hI2'
  · linear_combination
      (X 0 * X 1 * ((C 3 - X 0 - X 1) - (C 3 * (X 0 * X 1) - X 0 - X 1))) * hI2'
  · linear_combination
      ((C 3 * (X 0 * X 1) - X 0 - X 1) - (C 3 - X 0 - X 1)) * hI2'
  · linear_combination
      ((C 3 - X 0 - X 1) ^ 2 - X 0 * X 1) * hI2'

private lemma slicePoly₁_iteratedDenom_tridiscVanishDenom_two :
    slicePoly₁ (iteratedDenom tridiscVanishDenom 1 2) =
      X 0 * X 1 - (C 3 - X 0 - X 1) ^ 2 := by
  rw [slicePoly₁_iteratedDenom]
  exact sliceMatrixPoly_tridiscVanishDenom_sq_entries.2.2.2

private lemma slicePoly₂_iteratedDenom_tridiscVanishDenom_two :
    slicePoly₂ (iteratedDenom tridiscVanishDenom 1 2) =
      C 3 * (1 - X 0 * X 1) := by
  rw [slicePoly₂_iteratedDenom, sliceMatrixPoly_tridiscVanishDenom_sq_entries.2.2.1]
  ring

private lemma eval_iteratedDenom_tridiscVanishDenom_two (z : Fin 3 → ℂ) :
    eval z (iteratedDenom tridiscVanishDenom 1 2) =
      (z 0 * z 1 - (3 - z 0 - z 1) ^ 2) + z 2 * (3 * (1 - z 0 * z 1)) := by
  have h11 := sliceMatrixPoly_tridiscVanishDenom_sq_entries.2.2.2
  have h10 := sliceMatrixPoly_tridiscVanishDenom_sq_entries.2.2.1
  rw [iteratedDenom_def, h11, h10]
  simp only [map_add, map_mul, map_sub, map_pow, eval_rename, eval_X, eval_C]
  have hc0 : (z ∘ Fin.castSucc) (0 : Fin 2) = z 0 := rfl
  have hc1 : (z ∘ Fin.castSucc) (1 : Fin 2) = z 1 := rfl
  change _ + z 2 * _ = _
  rw [hc0, hc1]
  ring

private lemma eval_iteratedNum_tridiscVanishDenom_two (z : Fin 3 → ℂ) :
    eval z (iteratedNum tridiscVanishDenom 1 2) =
      (z 0 * z 1) * ((3 * (z 0 * z 1) - z 0 - z 1) - (3 - z 0 - z 1)) +
        z 2 * (z 0 * z 1 - (3 * (z 0 * z 1) - z 0 - z 1) ^ 2) := by
  have h00 := sliceMatrixPoly_tridiscVanishDenom_sq_entries.1
  have h01 := sliceMatrixPoly_tridiscVanishDenom_sq_entries.2.1
  rw [iteratedNum_def, h00, h01]
  simp only [map_add, map_mul, map_sub, map_pow, eval_rename, eval_X, eval_C]
  have hc0 : (z ∘ Fin.castSucc) (0 : Fin 2) = z 0 := rfl
  have hc1 : (z ∘ Fin.castSucc) (1 : Fin 2) = z 1 := rfl
  change _ + z 2 * _ = _
  rw [hc0, hc1]

private lemma irreducible_C_mul_X_add_C_of_isRelPrime' {R : Type*} [CommRing R] [IsDomain R]
    {a b : R} (ha : a ≠ 0) (hab : IsRelPrime a b) :
    Irreducible (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  have h1_deg : (Polynomial.C a * Polynomial.X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X a ha
  have hdeg_f : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact h1_deg
    · rw [h1_deg, Polynomial.natDegree_C]; exact zero_lt_one
  have hne_f : Polynomial.C a * Polynomial.X + Polynomial.C b ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hdeg_f; exact one_ne_zero hdeg_f.symm
  refine ⟨fun hu ↦ ?_, fun {u v} huv ↦ ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hdeg_f] at h0; exact one_ne_zero h0
  · have hu0 : u ≠ 0 := fun h0 ↦ hne_f (by rw [huv, h0, zero_mul])
    have hv0 : v ≠ 0 := fun h0 ↦ hne_f (by rw [huv, h0, mul_zero])
    have hdeg_sum : u.natDegree + v.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hu0 hv0, ← huv, hdeg_f]
    rcases (by omega : u.natDegree = 0 ∨ v.natDegree = 0) with hu_deg | hv_deg
    · left
      have huC : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
      rw [huC] at huv ⊢
      have hdvd_a : u.coeff 0 ∣ a := ⟨v.coeff 1, by
        have h := congrArg (fun p : Polynomial R ↦ p.coeff 1) huv
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C, one_ne_zero, ↓reduceIte, add_zero] at h
        exact h⟩
      have hdvd_b : u.coeff 0 ∣ b := ⟨v.coeff 0, by
        have h := congrArg (fun p : Polynomial R ↦ p.coeff 0) huv
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
          mul_zero, Polynomial.coeff_C, ↓reduceIte, zero_add] at h
        exact h⟩
      exact IsUnit.map Polynomial.C (hab hdvd_a hdvd_b)
    · right
      have hvC : v = Polynomial.C (v.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hv_deg
      rw [hvC] at huv ⊢
      have hdvd_a : v.coeff 0 ∣ a := ⟨u.coeff 1, by
        have h := congrArg (fun p : Polynomial R ↦ p.coeff 1) huv
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C, one_ne_zero, ↓reduceIte, add_zero,
          Polynomial.coeff_mul_C] at h
        rw [mul_comm] at h
        exact h⟩
      have hdvd_b : v.coeff 0 ∣ b := ⟨u.coeff 0, by
        have h := congrArg (fun p : Polynomial R ↦ p.coeff 0) huv
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
          mul_zero, Polynomial.coeff_C, ↓reduceIte, zero_add, Polynomial.coeff_mul_C] at h
        rw [mul_comm] at h
        exact h⟩
      exact IsUnit.map Polynomial.C (hab hdvd_a hdvd_b)

private lemma irreducible_rename_add_X_mul_rename' {m : ℕ} {a b : MvPolynomial (Fin m) ℂ}
    (ha : a ≠ 0) (hab : IsRelPrime a b) :
    Irreducible (rename Fin.castSucc b + X (Fin.last m) * rename Fin.castSucc a) := by
  refine (MulEquiv.irreducible_iff (f := (finSuccEquiv' ℂ (Fin.last m)).toMulEquiv)).mp ?_
  change Irreducible (finSuccEquiv' ℂ (Fin.last m)
    (rename Fin.castSucc b + X (Fin.last m) * rename Fin.castSucc a))
  have hmap : finSuccEquiv' ℂ (Fin.last m)
      (rename Fin.castSucc b + X (Fin.last m) * rename Fin.castSucc a) =
      Polynomial.C a * Polynomial.X + Polynomial.C b := by
    rw [map_add, map_mul, finSuccEquiv'_X_self, ← Fin.succAbove_last,
      finSuccEquiv'_rename_succAbove, finSuccEquiv'_rename_succAbove]
    ring
  rw [hmap]
  exact irreducible_C_mul_X_add_C_of_isRelPrime' ha hab

private lemma irreducible_one_sub_X_mul_X :
    Irreducible (1 - X 0 * X 1 : MvPolynomial (Fin 2) ℂ) := by
  have heq : (1 - X 0 * X 1 : MvPolynomial (Fin 2) ℂ) =
      rename Fin.castSucc (1 : MvPolynomial (Fin 1) ℂ) +
        X (Fin.last 1) * rename Fin.castSucc (-X 0 : MvPolynomial (Fin 1) ℂ) := by
    simp only [map_one, map_neg, rename_X]
    change 1 - X 0 * X 1 = 1 + X 1 * -X 0
    ring
  rw [heq]
  refine irreducible_rename_add_X_mul_rename' ?_ isUnit_one.isRelPrime_right
  intro h0
  have hev := congrArg (eval (fun _ : Fin 1 ↦ (1 : ℂ))) h0
  simp at hev

private lemma irreducible_iteratedDenom_tridiscVanishDenom_two :
    Irreducible (iteratedDenom tridiscVanishDenom 1 2) := by
  have h10 := sliceMatrixPoly_tridiscVanishDenom_sq_entries.2.2.1
  have h11 := sliceMatrixPoly_tridiscVanishDenom_sq_entries.2.2.2
  rw [iteratedDenom_def, h10, h11]
  have ha_eq : (C 3 - X 0 - X 1) - (C 3 * (X 0 * X 1) - X 0 - X 1) =
      (C 3 : MvPolynomial (Fin 2) ℂ) * (1 - X 0 * X 1) := by ring
  have hirr_a : Irreducible ((C 3 - X 0 - X 1) - (C 3 * (X 0 * X 1) - X 0 - X 1) :
      MvPolynomial (Fin 2) ℂ) := by
    rw [ha_eq]
    have hunit : IsUnit (C (3 : ℂ) : MvPolynomial (Fin 2) ℂ) :=
      IsUnit.map C (isUnit_iff_ne_zero.mpr (by norm_num))
    exact (associated_unit_mul_left _ (C (3 : ℂ)) hunit).symm.irreducible
      irreducible_one_sub_X_mul_X
  refine irreducible_rename_add_X_mul_rename' hirr_a.ne_zero ?_
  refine hirr_a.isRelPrime_iff_not_dvd.mpr ?_
  rintro ⟨r, hr⟩
  have hev := congrArg (eval ![(2 : ℂ), (1 / 2 : ℂ)]) hr
  simp only [map_sub, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hev
  norm_num at hev

private lemma iteratedDenom_tridiscVanishDenom_two_monomial_eq :
    iteratedDenom tridiscVanishDenom 1 2 =
      monomial 0 (-9) + monomial (Finsupp.single 0 1) 6 + monomial (Finsupp.single 1 1) 6 -
        monomial (Finsupp.single 0 2) 1 - monomial (Finsupp.single 1 2) 1 -
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 +
        monomial (Finsupp.single 2 1) 3 -
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 3 := by
  refine eq_of_eval_eq_on_polytorus fun ζ _ ↦ ?_
  rw [eval_iteratedDenom_tridiscVanishDenom_two]
  simp only [map_add, map_sub, eval_monomial, Finsupp.prod_zero_index,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_single_index, pow_zero, pow_one, mul_one, one_mul]
  ring

private lemma coeff_iteratedDenom_tridiscVanishDenom_two (d : Fin 3 →₀ ℕ) :
    (iteratedDenom tridiscVanishDenom 1 2).coeff d =
      (if (0 : Fin 3 →₀ ℕ) = d then (-9 : ℂ) else 0) +
        (if Finsupp.single 0 1 = d then 6 else 0) +
        (if Finsupp.single 1 1 = d then 6 else 0) -
        (if Finsupp.single 0 2 = d then 1 else 0) -
        (if Finsupp.single 1 2 = d then 1 else 0) -
        (if Finsupp.single 0 1 + Finsupp.single 1 1 = d then 1 else 0) +
        (if Finsupp.single 2 1 = d then 3 else 0) -
        (if Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 = d then 3 else 0) := by
  rw [iteratedDenom_tridiscVanishDenom_two_monomial_eq]
  simp only [AddMonoidAlgebra.coeff_add, coeff_sub, coeff_monomial, Finsupp.coe_add, Pi.add_apply]

private lemma degreeOf_iteratedDenom_tridiscVanishDenom_two_last :
    (iteratedDenom tridiscVanishDenom 1 2).degreeOf (Fin.last 2) = 1 := by
  refine le_antisymm (degreeOf_iteratedDenom_last_le _ _ _) ?_
  have hcoeff :
      (iteratedDenom tridiscVanishDenom 1 2).coeff (Finsupp.single (Fin.last 2) 1) = 3 := by
    rw [coeff_iteratedDenom_tridiscVanishDenom_two]
    simp [Finsupp.ext_iff, Fin.forall_fin_succ]
  calc (1 : ℕ) = (Finsupp.single (Fin.last 2) 1) (Fin.last 2) := by simp
    _ ≤ (iteratedDenom tridiscVanishDenom 1 2).degreeOf (Fin.last 2) :=
      monomial_le_degreeOf (Fin.last 2) (mem_support_iff.mpr (by rw [hcoeff]; norm_num))

private lemma degreeOf_iteratedDenom_tridiscVanishDenom_two_castSucc (i : Fin 2) :
    (iteratedDenom tridiscVanishDenom 1 2).degreeOf i.castSucc =
      2 * tridiscVanishDenom.degreeOf i.castSucc := by
  refine le_antisymm (degreeOf_iteratedDenom_castSucc_le _ _ _ i) ?_
  rw [degreeOf_tridiscVanishDenom, mul_one]
  have hcoeff :
      (iteratedDenom tridiscVanishDenom 1 2).coeff (Finsupp.single i.castSucc 2) = -1 := by
    rw [coeff_iteratedDenom_tridiscVanishDenom_two]
    fin_cases i <;> simp [Finsupp.ext_iff, Fin.forall_fin_succ]
  calc (2 : ℕ) = (Finsupp.single i.castSucc 2) i.castSucc := by simp
    _ ≤ (iteratedDenom tridiscVanishDenom 1 2).degreeOf i.castSucc :=
      monomial_le_degreeOf i.castSucc (mem_support_iff.mpr (by rw [hcoeff]; norm_num))

/-- The $2$-fold iterated slice composition of `ratInner tridiscVanishDenom 1 0` has full
polydegree `(2, 2, 1)` and relatively prime numerator and denominator. -/
theorem hasFullPolydegree_tridiscVanishDenom_two :
    HasFullPolydegree tridiscVanishDenom 1 2 := by
  rw [hasFullPolydegree_iff]
  refine ⟨?_, degreeOf_iteratedDenom_tridiscVanishDenom_two_castSucc,
    degreeOf_iteratedDenom_tridiscVanishDenom_two_last⟩
  refine (irreducible_iteratedDenom_tridiscVanishDenom_two.isRelPrime_iff_not_dvd.mpr ?_).symm
  rintro ⟨r, hr⟩
  have hev := congrArg (eval ![(1 : ℂ), (0 : ℂ), (4 / 3 : ℂ)]) hr
  rw [eval_iteratedNum_tridiscVanishDenom_two, map_mul,
    eval_iteratedDenom_tridiscVanishDenom_two] at hev
  norm_num at hev

end SliceMatrixAndPolydegree

/-! ### Section 3: Refutation of literal singularity preservation in dimension `d = 3` -/

section DisproofSameSings

/-- Every point `(1, 1, w)` on the vertical unit circle lies in the boundary singularity set of
`iteratedSliceFun (ratInner tridiscVanishDenom 1 0) 2`. -/
theorem mem_polydiscSingularitySet_iteratedSliceFun_tridiscVanishDenom_of_norm_eq_one
    {w : ℂ} (hw : ‖w‖ = 1) :
    ![(1 : ℂ), 1, w] ∈
      polydiscSingularitySet (iteratedSliceFun (ratInner tridiscVanishDenom 1 0) 2) := by
  have hsing :
      polydiscSingularitySet (iteratedSliceFun (ratInner tridiscVanishDenom 1 0) 2) =
        {ζ ∈ polytorus (Fin 3) | eval ζ (iteratedDenom tridiscVanishDenom 1 2) = 0} := by
    refine polydiscSingularitySet_ratInner_eq
      (isStableOnPolydisc_iteratedDenom isFiniteSingularityPoly_tridiscVanishDenom norm_one 2)
      (isAtoral_iteratedDenom norm_one hasFullPolydegree_tridiscVanishDenom_two)
      (c := 1) norm_one 0 fun z hz ↦ ?_
    simpa only [one_pow] using iteratedSliceFun_eq_ratInner_of_mem_unitPolydisc
      isFiniteSingularityPoly_tridiscVanishDenom norm_one
      hasFullPolydegree_tridiscVanishDenom_two hz
  rw [hsing]
  refine ⟨mem_polytorus_iff.mpr fun i ↦ ?_, ?_⟩
  · fin_cases i
    · simp
    · simp
    · simpa using hw
  · rw [eval_iteratedDenom_tridiscVanishDenom_two]
    norm_num

/-- The boundary singularity set of `iteratedSliceFun (ratInner tridiscVanishDenom 1 0) 2` is
infinite (it contains the entire vertical unit circle `{(1, 1, w) | ‖w‖ = 1}`). -/
theorem infinite_polydiscSingularitySet_iteratedSliceFun_tridiscVanishDenom :
    (polydiscSingularitySet
      (iteratedSliceFun (ratInner tridiscVanishDenom 1 0) 2)).Infinite := by
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  let g : ℕ → Fin 3 → ℂ := fun n ↦
    ![(1 : ℂ), 1, PolydiscHardyCore.circleChar (t n : AddCircle (1 : ℝ))]
  refine Set.infinite_of_injective_forall_mem (f := g) ?_ fun n ↦ ?_
  · intro a b hab
    have h2 : PolydiscHardyCore.circleChar (t a : AddCircle (1 : ℝ)) =
        PolydiscHardyCore.circleChar (t b : AddCircle (1 : ℝ)) := by
      simpa [g] using congrFun hab (2 : Fin 3)
    have hc : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(t a)) =
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(t b)) := by
      simpa only [PolydiscHardyCore.circleChar_coe_real] using h2
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hc
    have him := congrArg Complex.im hk
    have hre : 2 * Real.pi * t a = 2 * Real.pi * t b + (k : ℝ) * (2 * Real.pi) := by
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat] at him
      linarith
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hsub : t a - t b = (k : ℝ) := by
      apply mul_left_cancel₀ hpi
      linarith
    have hta_pos : 0 < t a := by dsimp [t]; positivity
    have htb_pos : 0 < t b := by dsimp [t]; positivity
    have hta_le : t a ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) a])
    have htb_le : t b ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) b])
    have hk0 : k = 0 := by
      by_contra hkne
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have habs_lt : |t a - t b| < 1 := by
        rw [abs_lt]
        exact ⟨by linarith, by linarith⟩
      rw [hsub] at habs_lt
      linarith
    rw [hk0, Int.cast_zero] at hsub
    have ht_eq : t a = t b := sub_eq_zero.mp hsub
    dsimp [t] at ht_eq
    simp only [one_div, inv_inj] at ht_eq
    exact Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))
  · exact mem_polydiscSingularitySet_iteratedSliceFun_tridiscVanishDenom_of_norm_eq_one
      (PolydiscHardyCore.norm_circleChar _)

/-- The boundary singularity set of `iteratedSliceFun (ratInner tridiscVanishDenom 1 0) 2`
differs from that of `ratInner tridiscVanishDenom 1 0`. -/
theorem polydiscSingularitySet_iteratedSliceFun_tridiscVanishDenom_ne :
    polydiscSingularitySet (iteratedSliceFun (ratInner tridiscVanishDenom 1 0) 2) ≠
      polydiscSingularitySet (ratInner tridiscVanishDenom 1 0) := by
  intro heq
  have hmem : ![(1 : ℂ), 1, (-1 : ℂ)] ∈
      polydiscSingularitySet (ratInner tridiscVanishDenom 1 0) := by
    rw [← heq]
    exact mem_polydiscSingularitySet_iteratedSliceFun_tridiscVanishDenom_of_norm_eq_one
      (by norm_num)
  rw [polydiscSingularitySet_tridiscVanishDenom, Set.mem_singleton_iff] at hmem
  have h2 := congrFun hmem (2 : Fin 3)
  norm_num at h2

/-- Disproof of literal singularity preservation under full-polydegree iteration in dimension
$d = 3$ without the slice-matrix non-vanishing hypothesis. -/
theorem not_literal_lem_samesings_tridisc :
    ¬ (∀ (p : MvPolynomial (Fin 3) ℂ), IsFiniteSingularityPoly p → HasFullPolydegree p 1 2 →
      polydiscSingularitySet (iteratedSliceFun (ratInner p 1 0) 2) =
        polydiscSingularitySet (ratInner p 1 0)) := by
  intro h
  exact polydiscSingularitySet_iteratedSliceFun_tridiscVanishDenom_ne
    (h tridiscVanishDenom isFiniteSingularityPoly_tridiscVanishDenom
      hasFullPolydegree_tridiscVanishDenom_two)

end DisproofSameSings

/-! ### Section 4: Refutation of literal integrability scaling in dimension `d = 3` -/

section DisproofMainTheorem

private lemma sliceDet_tridiscVanishDenom_eq_symDenom (ζ' : Fin 2 → ℂ) :
    sliceDet tridiscVanishDenom 1 ζ' = sliceDet (symDenom 2) 1 ζ' := by
  rw [sliceDet_eq, sliceDet_eq, slicePoly₁_tridiscVanishDenom, slicePoly₂_tridiscVanishDenom,
    sliceRefl₁_tridiscVanishDenom, sliceRefl₂_tridiscVanishDenom, slicePoly₁_symDenom,
    slicePoly₂_symDenom, sliceRefl₁_symDenom, sliceRefl₂_symDenom]
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, he0, he1, Finset.prod_singleton, map_mul,
    map_sub, map_add, map_neg, map_one, eval_C, eval_X, one_mul]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  norm_num
  linear_combination
    ((3 * (ζ' 0 * ζ' 1) - ζ' 0 - ζ' 1) * (3 - ζ' 0 - ζ' 1) - ζ' 0 * ζ' 1) * (-hI)

private lemma exists_open_preimage_polydiscChar_eq'' {m : ℕ}
    {U : Set (Fin m → AddCircle (1 : ℝ))} (hU : IsOpen U) :
    ∃ W : Set (Fin m → ℂ), IsOpen W ∧ polydiscChar ⁻¹' W = U := by
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp
    ((homeomorphPolydiscChar m).isOpen_image.mpr hU)
  refine ⟨W, hW_open, ?_⟩
  ext θ
  change (⟨polydiscChar θ, polydiscChar_mem_polytorus θ⟩ : polytorus (Fin m)) ∈
      Subtype.val ⁻¹' W ↔ θ ∈ U
  rw [hW_eq]
  exact (homeomorphPolydiscChar m).injective.mem_set_image

private lemma polydiscTorusMeasure_setLIntegral_box'' {m : ℕ}
    (U : Set (Fin m → AddCircle (1 : ℝ))) (hU : MeasurableSet U)
    (f : (Fin (m + 1) → AddCircle (1 : ℝ)) → ℝ≥0∞)
    (hf : AEMeasurable f (polydiscTorusMeasure (m + 1))) :
    ∫⁻ θ in {θ : Fin (m + 1) → AddCircle (1 : ℝ) | Fin.init θ ∈ U},
        f θ ∂(polydiscTorusMeasure (m + 1)) =
      ∫⁻ θ' in U,
        (∫⁻ φ, f (Fin.snoc θ' φ) ∂PolydiscHardyCore.unitCircleMeasure)
        ∂(polydiscTorusMeasure m) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let B : Set (Fin (m + 1) → AddCircle (1 : ℝ)) := {θ | Fin.init θ ∈ U}
  have hB : MeasurableSet B :=
    hU.preimage (continuous_pi fun i ↦ continuous_apply i.castSucc).measurable
  let e := (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (m + 1) ↦ AddCircle (1 : ℝ)) (Fin.last m)).symm
  have he_eq : ∀ x : AddCircle (1 : ℝ) × (Fin m → AddCircle (1 : ℝ)),
      e x = Fin.snoc x.2 x.1 := fun ⟨φ, θ'⟩ ↦ by
    ext i
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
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
        U.indicator (fun θ'' ↦ ∫⁻ φ, f (Fin.snoc θ'' φ)
          ∂PolydiscHardyCore.unitCircleMeasure) θ' := by
    by_cases hθ' : θ' ∈ U
    · simp only [Set.indicator_of_mem hθ']
      refine lintegral_congr fun φ ↦ ?_
      rw [he_eq]
      exact Set.indicator_of_mem (by simpa [B] using hθ') _
    · simp only [Set.indicator_of_notMem hθ']
      have h0 (φ : AddCircle (1 : ℝ)) : B.indicator f (e (φ, θ')) = 0 :=
        Set.indicator_of_notMem
          (fun h ↦ hθ' (by rw [he_eq] at h; simpa [B] using h)) _
      simp_rw [h0]
      simp
  simp only [Function.comp_apply]
  rw [lintegral_congr hcongr]
  exact lintegral_indicator hU _

private lemma exists_real_rep_addCircle {θ' : Fin 2 → AddCircle (1 : ℝ)}
    (hθ' : θ' ∈ Metric.ball (0 : Fin 2 → AddCircle (1 : ℝ)) (1 / 8)) :
    ∃ h : Fin 2 → ℝ,
      (fun i ↦ (h i : AddCircle (1 : ℝ))) = θ' ∧ ‖h‖ = dist θ' 0 ∧ ‖h‖ ≤ 1 / 4 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let e := AddCircle.equivIoc (1 : ℝ) (-1 / 2)
  let h : Fin 2 → ℝ := fun i ↦ (e (θ' i)).1
  have hcoe (i : Fin 2) : (h i : AddCircle (1 : ℝ)) = θ' i := by
    change e.symm (e (θ' i)) = θ' i
    exact e.symm_apply_apply (θ' i)
  have hnorm_i (i : Fin 2) : ‖h i‖ = ‖θ' i‖ := by
    have hmem : h i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := (e (θ' i)).2
    have hmem' : -(1 / 2 : ℝ) ≤ h i ∧ h i ≤ 1 / 2 := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have habs_le : |h i| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one, abs_le]
      exact hmem'
    rw [Real.norm_eq_abs, ← (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr habs_le, hcoe i]
  have hnorm_eq : ‖h‖ = dist θ' 0 := by
    rw [dist_zero_right, Pi.norm_def, Pi.norm_def]
    congr 1
    refine Finset.sup_congr rfl fun i _ ↦ ?_
    rw [← NNReal.coe_inj]
    simpa [coe_nnNorm] using hnorm_i i
  refine ⟨h, funext hcoe, hnorm_eq, ?_⟩
  have hlt : dist θ' 0 < 1 / 8 := by simpa [Metric.mem_ball] using hθ'
  linarith

private lemma norm_eval_slicePoly₁_iteratedDenom_two_le (θ' : Fin 2 → AddCircle (1 : ℝ)) :
    ‖eval (polydiscChar θ') (slicePoly₁ (iteratedDenom tridiscVanishDenom 1 2))‖ ≤
      24 * Real.pi * dist θ' 0 := by
  rw [slicePoly₁_iteratedDenom_tridiscVanishDenom_two]
  set z₀ : ℂ := polydiscChar θ' 0
  set z₁ : ℂ := polydiscChar θ' 1
  set a : ℂ := z₀ - 1
  set b : ℂ := z₁ - 1
  have heval : eval (polydiscChar θ') (X 0 * X 1 - (C 3 - X 0 - X 1) ^ 2) =
      3 * (a + b) - a ^ 2 - b ^ 2 - a * b := by
    simp only [map_sub, map_mul, map_pow, eval_X, eval_C]
    change z₀ * z₁ - (3 - z₀ - z₁) ^ 2 = _
    dsimp [a, b]
    ring
  rw [heval]
  have ha_le2 : ‖a‖ ≤ 2 := by
    calc ‖z₀ - 1‖ ≤ ‖z₀‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [mem_polytorus_iff.mp (polydiscChar_mem_polytorus θ') 0, norm_one]
      _ = 2 := by norm_num
  have hb_le2 : ‖b‖ ≤ 2 := by
    calc ‖z₁ - 1‖ ≤ ‖z₁‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [mem_polytorus_iff.mp (polydiscChar_mem_polytorus θ') 1, norm_one]
      _ = 2 := by norm_num
  have ha_dist : ‖a‖ ≤ 2 * Real.pi * dist θ' 0 := by
    have h1 : ‖PolydiscHardyCore.circleChar (θ' 0) - PolydiscHardyCore.circleChar 0‖ ≤
        2 * Real.pi * dist (θ' 0) 0 := Complex.norm_circleChar_sub_le (θ' 0) 0
    have h0_eq : PolydiscHardyCore.circleChar (0 : AddCircle (1 : ℝ)) = 1 := by simp
    have hd : dist (θ' 0) 0 ≤ dist θ' 0 := by
      simpa [dist_zero_right] using norm_le_pi_norm θ' 0
    have ha_eq : a = PolydiscHardyCore.circleChar (θ' 0) - PolydiscHardyCore.circleChar 0 := by
      dsimp [a, z₀]; rw [polydiscChar_apply, h0_eq]
    rw [ha_eq]
    exact h1.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have hb_dist : ‖b‖ ≤ 2 * Real.pi * dist θ' 0 := by
    have h1 : ‖PolydiscHardyCore.circleChar (θ' 1) - PolydiscHardyCore.circleChar 0‖ ≤
        2 * Real.pi * dist (θ' 1) 0 := Complex.norm_circleChar_sub_le (θ' 1) 0
    have h0_eq : PolydiscHardyCore.circleChar (0 : AddCircle (1 : ℝ)) = 1 := by simp
    have hd : dist (θ' 1) 0 ≤ dist θ' 0 := by
      simpa [dist_zero_right] using norm_le_pi_norm θ' 1
    have hb_eq : b = PolydiscHardyCore.circleChar (θ' 1) - PolydiscHardyCore.circleChar 0 := by
      dsimp [b, z₁]; rw [polydiscChar_apply, h0_eq]
    rw [hb_eq]
    exact h1.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have htri : ‖3 * (a + b) - a ^ 2 - b ^ 2 - a * b‖ ≤
      3 * ‖a‖ + 3 * ‖b‖ + ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖a‖ * ‖b‖ := by
    have h1 := norm_sub_le (3 * (a + b) - a ^ 2 - b ^ 2) (a * b)
    have h2 := norm_sub_le (3 * (a + b) - a ^ 2) (b ^ 2)
    have h3 := norm_sub_le (3 * (a + b)) (a ^ 2)
    have h4 : ‖3 * (a + b)‖ ≤ 3 * ‖a‖ + 3 * ‖b‖ := by
      rw [norm_mul, Complex.norm_ofNat]
      linarith [norm_add_le a b]
    rw [norm_mul] at h1
    rw [norm_pow] at h2 h3
    linarith
  have ha2 : ‖a‖ ^ 2 ≤ 2 * ‖a‖ := by nlinarith [norm_nonneg a]
  have hb2 : ‖b‖ ^ 2 ≤ 2 * ‖b‖ := by nlinarith [norm_nonneg b]
  have hab : ‖a‖ * ‖b‖ ≤ 2 * ‖b‖ := by nlinarith [norm_nonneg b]
  linarith

/-- For every `1 ≤ q < 2`, the $2$-fold iterated slice composition of
`ratInner tridiscVanishDenom 1 0` has local $L^q$ $z_3$-derivative at `(1, 1, 1)`. -/
theorem isLocalLpDerivAt_iteratedSliceFun_tridiscVanishDenom_of_lt_two
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) :
    IsLocalLpDerivAt (iteratedSliceFun (ratInner tridiscVanishDenom 1 0) 2)
      (fun _ : Fin 3 ↦ (1 : ℂ)) q := by
  rw [isLocalLpDerivAt_iteratedSliceFun_iff_ratInner isFiniteSingularityPoly_tridiscVanishDenom
    norm_one hasFullPolydegree_tridiscVanishDenom_two _ q]
  simp only [one_pow]
  set p₂ : MvPolynomial (Fin 3) ℂ := iteratedDenom tridiscVanishDenom 1 2
  have hp₂_stab : p₂.IsStableOnPolydisc :=
    isStableOnPolydisc_iteratedDenom isFiniteSingularityPoly_tridiscVanishDenom norm_one 2
  have hfull' := hasFullPolydegree_iff.mp hasFullPolydegree_tridiscVanishDenom_two
  have hp₂_deg : p₂.degreeOf (Fin.last 2) = 1 := hfull'.2.2
  rw [isLocalLpDerivAt_iff_lintegral_lt_top hp₂_stab 1 _ hq1]
  let ε : ℝ := 1 / 8
  have hε0 : 0 < ε := by norm_num [ε]
  let U : Set (Fin 2 → AddCircle (1 : ℝ)) := Metric.ball 0 ε
  obtain ⟨W', hW'_open, hW'_pre⟩ := exists_open_preimage_polydiscChar_eq'' (isOpen_ball (x := (0 :
    Fin 2 → AddCircle (1 : ℝ))) (ε := ε))
  let W : Set (Fin 3 → ℂ) := Fin.init ⁻¹' W'
  have hinit_cont : Continuous (Fin.init : (Fin 3 → ℂ) → (Fin 2 → ℂ)) :=
    continuous_pi fun i ↦ continuous_apply i.castSucc
  have hW_open : IsOpen W := hW'_open.preimage hinit_cont
  have h1W : (fun _ : Fin 3 ↦ (1 : ℂ)) ∈ W := by
    change Fin.init (fun _ : Fin 3 ↦ (1 : ℂ)) ∈ W'
    have hinit1 : Fin.init (fun _ : Fin 3 ↦ (1 : ℂ)) =
        polydiscChar (0 : Fin 2 → AddCircle (1 : ℝ)) := by
      ext i
      simp only [Fin.init, polydiscChar_apply, Pi.zero_apply, PolydiscHardyCore.circleChar_zero]
    rw [hinit1, ← Set.mem_preimage, hW'_pre]
    exact Metric.mem_ball_self hε0
  refine ⟨W, hW_open, h1W, ?_⟩
  have hpre_eq : polydiscChar ⁻¹' W =
      {θ : Fin 3 → AddCircle (1 : ℝ) | Fin.init θ ∈ U} := by
    ext θ
    simp only [Set.mem_preimage, W, Set.mem_ofPred_eq]
    have hcomp : Fin.init (polydiscChar θ) = polydiscChar (Fin.init θ) := by
      ext i
      simp only [Fin.init, polydiscChar_apply]
    rw [hcomp, ← Set.mem_preimage, hW'_pre]
  rw [hpre_eq]
  let F : (Fin 3 → AddCircle (1 : ℝ)) → ℝ≥0∞ := fun θ ↦
    ‖TauCeti.partialDeriv (Fin.last 2) (ratInner p₂ 1 0) (polydiscChar θ)‖ₑ ^ q
  have hF_meas : AEMeasurable F (polydiscTorusMeasure 3) := by
    have hae_q : ∀ᵐ θ ∂(polydiscTorusMeasure 3), eval (polydiscChar θ) p₂ ≠ 0 :=
      ae_iff.mpr (by simpa [polydiscChar_def] using
        polydiscTorusMeasure_eval_eq_zero_eq_zero hp₂_stab.ne_zero)
    have hcongr : F =ᵐ[polydiscTorusMeasure 3]
        fun θ ↦ ‖sliceDet p₂ 1 (Fin.init (polydiscChar θ)) /
          (eval (polydiscChar θ) p₂) ^ 2‖ₑ ^ q := by
      filter_upwards [hae_q] with θ hθ
      simp only [F, partialDeriv_last_ratInner_eq hp₂_deg 1 hθ]
    have hmeas : Measurable (fun θ : Fin 3 → AddCircle (1 : ℝ) ↦
        ‖sliceDet p₂ 1 (Fin.init (polydiscChar θ)) / (eval (polydiscChar θ) p₂) ^ 2‖ₑ ^ q) := by
      have hdet_cont : Continuous (fun θ : Fin 3 → AddCircle (1 : ℝ) ↦
          sliceDet p₂ 1 (Fin.init (polydiscChar θ))) := by
        have heq : (fun θ : Fin 3 → AddCircle (1 : ℝ) ↦
              sliceDet p₂ 1 (Fin.init (polydiscChar θ))) =
            fun θ ↦ eval (polydiscChar θ) (rename Fin.castSucc (sliceDetPoly p₂ 1)) := by
          ext θ
          have hc : polydiscChar θ ∘ Fin.castSucc = Fin.init (polydiscChar θ) := by ext i; rfl
          simp [eval_rename, hc]
        rw [heq]
        exact (continuous_eval _).comp (continuous_polydiscChar 3)
      have hden_meas : Measurable (fun θ : Fin 3 → AddCircle (1 : ℝ) ↦
          (eval (polydiscChar θ) p₂) ^ 2) :=
        ((continuous_eval p₂).comp (continuous_polydiscChar 3)).measurable.pow_const 2
      exact ((hdet_cont.measurable.div hden_meas).eNorm).pow_const q
    exact hmeas.aemeasurable.congr hcongr.symm
  change ∫⁻ θ in {θ : Fin 3 → AddCircle (1 : ℝ) | Fin.init θ ∈ U},
      F θ ∂(polydiscTorusMeasure 3) < ⊤
  rw [polydiscTorusMeasure_setLIntegral_box'' U measurableSet_ball F hF_meas]
  obtain ⟨c_low, _, hc_low, _, hsym_bd⟩ := sliceRefl_diff_symDenom_norm_sq_bounds (m :=
    2) (by omega)
  let C_den : ℝ := (24 * Real.pi) ^ 2 / c_low
  have hC_den_pos : 0 < C_den := div_pos (sq_pos_of_pos (by positivity)) hc_low
  let K : ℝ := (4 : ℝ) ^ (q - 1) * C_den ^ (q - 1)
  have hK_pos : 0 < K :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hC_den_pos _)
  have hae_det : ∀ᵐ θ' ∂(polydiscTorusMeasure 2),
      sliceDet (symDenom 2) 1 (polydiscChar θ') ≠ 0 :=
    ae_iff.mpr (by
      simpa [polydiscChar_def] using polydiscTorusMeasure_eval_eq_zero_eq_zero
        (sliceDetPoly_ne_zero (isFiniteSingularityPoly_symDenom (by omega)) one_ne_zero))
  have hpt : ∀ᵐ θ' ∂((polydiscTorusMeasure 2).restrict U),
      (∫⁻ φ, F (Fin.snoc θ' φ) ∂PolydiscHardyCore.unitCircleMeasure) ≤
        ENNReal.ofReal K *
          ENNReal.ofReal (‖sliceDet (symDenom 2) 1 (polydiscChar θ')‖ ^ 1) ^ (1 - q) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hae_det] with
      θ' hθ'U hdet_sym
    have hζ' : polydiscChar θ' ∈ polytorus (Fin 2) := polydiscChar_mem_polytorus θ'
    have hdet_p₂_eq : sliceDet p₂ 1 (polydiscChar θ') =
        sliceDet (symDenom 2) 1 (polydiscChar θ') ^ 2 := by
      have hpow := sliceDet_iteratedDenom_eq_pow (p := tridiscVanishDenom) (c := 1) (N := 2)
        norm_one hfull'.2.1 (polydiscChar θ')
      simpa only [one_pow, sliceDet_tridiscVanishDenom_eq_symDenom] using hpow
    have hdet_p₂_ne : sliceDet p₂ 1 (polydiscChar θ') ≠ 0 := by
      rw [hdet_p₂_eq]; exact pow_ne_zero 2 hdet_sym
    have hdet_p₂_norm : ‖sliceDet p₂ 1 (polydiscChar θ')‖ =
        ‖eval (polydiscChar θ') (sliceRefl₁ p₂)‖ ^ 2 -
          ‖eval (polydiscChar θ') (sliceRefl₂ p₂)‖ ^ 2 := by
      rw [norm_sliceDet_eq_polytorus_of_isStable hp₂_stab hp₂_deg.le 1 hζ', norm_one, one_mul]
    have hB₁_ne : eval (polydiscChar θ') (sliceRefl₁ p₂) ≠ 0 := by
      intro h0
      have hpos : 0 < ‖sliceDet p₂ 1 (polydiscChar θ')‖ := norm_pos_iff.mpr hdet_p₂_ne
      rw [hdet_p₂_norm, h0, norm_zero, zero_pow two_ne_zero, zero_sub] at hpos
      linarith [sq_nonneg ‖eval (polydiscChar θ') (sliceRefl₂ p₂)‖]
    have hA₁_ne : eval (polydiscChar θ') (slicePoly₁ p₂) ≠ 0 := fun h0 ↦ by
      have hn := norm_eval_sliceRefl₁_polytorus p₂ hζ'
      rw [h0, norm_zero] at hn
      exact hB₁_ne (norm_eq_zero.mp hn)
    have h1sub : 1 - ‖sliceZeroPole p₂ (polydiscChar θ')‖ ^ 2 =
        ‖sliceDet (symDenom 2) 1 (polydiscChar θ')‖ ^ 2 /
          ‖eval (polydiscChar θ') (sliceRefl₁ p₂)‖ ^ 2 := by
      rw [one_sub_norm_sq_sliceZeroPole p₂ hB₁_ne, ← hdet_p₂_norm, hdet_p₂_eq, norm_pow]
    have hzp_lt : ‖sliceZeroPole p₂ (polydiscChar θ')‖ < 1 := by
      have hpos : 0 < 1 - ‖sliceZeroPole p₂ (polydiscChar θ')‖ ^ 2 := by
        rw [h1sub]
        exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hdet_sym))
          (sq_pos_of_pos (norm_pos_iff.mpr hB₁_ne))
      exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
    have hpd_eq (φ : AddCircle (1 : ℝ)) :
        F (Fin.snoc θ' φ) =
          ENNReal.ofReal (poissonKernel 0 (sliceZeroPole p₂ (polydiscChar θ'))
            (PolydiscHardyCore.circleChar φ)) ^ q := by
      dsimp only [F]
      rw [polydiscChar_snoc, ← ofReal_norm]
      have hζd : ‖PolydiscHardyCore.circleChar φ‖ = 1 := PolydiscHardyCore.norm_circleChar φ
      have hp₂_ne : eval (Fin.snoc (polydiscChar θ') (PolydiscHardyCore.circleChar φ)) p₂ ≠ 0 := by
        intro h0
        rw [eval_snoc_eq_of_degreeOf_last_le_one hp₂_deg.le] at h0
        have hne := eq_neg_of_add_eq_zero_left h0
        have hnorm : ‖eval (polydiscChar θ') (slicePoly₁ p₂)‖ =
            ‖eval (polydiscChar θ') (slicePoly₂ p₂)‖ := by
          rw [hne, norm_neg, norm_mul, hζd, one_mul]
        apply hdet_p₂_ne
        rw [sliceDet_eq_polytorus p₂ 1 hζ', norm_eval_sliceRefl₁_polytorus p₂ hζ',
          norm_eval_sliceRefl₂_polytorus p₂ hζ', hnorm, sub_self, Complex.ofReal_zero, mul_zero]
      have hdiff_at : DifferentiableAt ℂ (ratInner p₂ 1 0)
          (Fin.snoc (polydiscChar θ') (PolydiscHardyCore.circleChar φ)) := by
        have hrat : ratInner p₂ 1 0 = fun w ↦ ((1 : ℂ) * eval w p₂.reflection) * (eval w p₂)⁻¹ := by
          ext w; simp [ratInner_apply, div_eq_mul_inv]
        rw [hrat]
        exact ((differentiable_eval p₂.reflection _).const_mul 1).mul
          ((differentiable_eval p₂ _).inv hp₂_ne)
      rw [TauCeti.partialDeriv_eq_deriv_update hdiff_at (Fin.last 2)]
      have hupd : (fun s : ℂ ↦ ratInner p₂ 1 0
            (Function.update (Fin.snoc (polydiscChar θ') (PolydiscHardyCore.circleChar φ))
              (Fin.last 2) s)) =
          fun s : ℂ ↦ sliceMobiusU p₂ 1 (polydiscChar θ') *
            ((s - sliceZeroPole p₂ (polydiscChar θ')) /
              (1 - (starRingEnd ℂ) (sliceZeroPole p₂ (polydiscChar θ')) * s)) := by
        ext s
        have hfn : Function.update (Fin.snoc (polydiscChar θ') (PolydiscHardyCore.circleChar φ))
            (Fin.last 2) s = (Fin.snoc (polydiscChar θ') s : Fin 3 → ℂ) := by
          ext i
          cases i using Fin.lastCases with
          | last => rw [Function.update_self, Fin.snoc_last]
          | cast j => rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne]; simp
        rw [hfn]
        exact ratInner_snoc_eq_moebius hp₂_deg 1 hζ' hB₁_ne s
      rw [hupd, Fin.snoc_last,
        norm_deriv_moebius_mul_eq_poissonKernel (norm_sliceMobiusU norm_one hζ' hA₁_ne) hzp_lt hζd]
    simp_rw [hpd_eq]
    refine (Complex.lintegral_poissonKernel_rpow_le hzp_lt hq1).trans ?_
    obtain ⟨h, hh_eq, hh_norm, hh_le⟩ := exists_real_rep_addCircle hθ'U
    have hdet_sym_low : c_low * (dist θ' 0) ^ 2 ≤
        ‖sliceDet (symDenom 2) 1 (polydiscChar θ')‖ := by
      rw [← hh_norm, ← hh_eq, norm_sliceDet_eq_polytorus_of_isStable (isStableOnPolydisc_symDenom 2)
        (degreeOf_symDenom 2 (Fin.last 2)).le 1 (polydiscChar_mem_polytorus _), norm_one, one_mul]
      exact (hsym_bd h hh_le).1
    have hB₁_sq_le : ‖eval (polydiscChar θ') (sliceRefl₁ p₂)‖ ^ 2 ≤
        C_den * ‖sliceDet (symDenom 2) 1 (polydiscChar θ')‖ := by
      rw [norm_eval_sliceRefl₁_polytorus p₂ hζ']
      have hlip := norm_eval_slicePoly₁_iteratedDenom_two_le θ'
      have hlip_sq : ‖eval (polydiscChar θ') (slicePoly₁ p₂)‖ ^ 2 ≤
          (24 * Real.pi) ^ 2 * (dist θ' 0) ^ 2 := by
        have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hlip
        rwa [mul_pow] at hsq
      calc ‖eval (polydiscChar θ') (slicePoly₁ p₂)‖ ^ 2
          ≤ (24 * Real.pi) ^ 2 * (dist θ' 0) ^ 2 := hlip_sq
        _ = C_den * (c_low * (dist θ' 0) ^ 2) := by
            dsimp [C_den]; field_simp [hc_low.ne']
        _ ≤ C_den * ‖sliceDet (symDenom 2) 1 (polydiscChar θ')‖ :=
            mul_le_mul_of_nonneg_left hdet_sym_low hC_den_pos.le
    have hdet_sym_pos : 0 < ‖sliceDet (symDenom 2) 1 (polydiscChar θ')‖ :=
      norm_pos_iff.mpr hdet_sym
    have hB₁_sq_pos : 0 < ‖eval (polydiscChar θ') (sliceRefl₁ p₂)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hB₁_ne)
    have h1sub_ge : C_den⁻¹ * ‖sliceDet (symDenom 2) 1 (polydiscChar θ')‖ ≤
        1 - ‖sliceZeroPole p₂ (polydiscChar θ')‖ ^ 2 := by
      rw [h1sub]
      calc C_den⁻¹ * ‖sliceDet (symDenom 2) 1 (polydiscChar θ')‖
          = ‖sliceDet (symDenom 2) 1 (polydiscChar θ')‖ ^ 2 /
              (C_den * ‖sliceDet (symDenom 2) 1 (polydiscChar θ')‖) := by
            field_simp [hC_den_pos.ne', hdet_sym_pos.ne']
        _ ≤ ‖sliceDet (symDenom 2) 1 (polydiscChar θ')‖ ^ 2 /
              ‖eval (polydiscChar θ') (sliceRefl₁ p₂)‖ ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) hB₁_sq_pos hB₁_sq_le
    rw [pow_one, ENNReal.ofReal_rpow_of_pos hdet_sym_pos, ← ENNReal.ofReal_mul hK_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrpow : (1 - ‖sliceZeroPole p₂ (polydiscChar θ')‖ ^ 2) ^ (1 - q) ≤
        C_den ^ (q - 1) * ‖sliceDet (symDenom 2) 1 (polydiscChar θ')‖ ^ (1 - q) := by
      have hle := Real.rpow_le_rpow_of_nonpos (z := 1 - q)
        (mul_pos (inv_pos.mpr hC_den_pos) hdet_sym_pos) h1sub_ge (by linarith)
      refine hle.trans_eq ?_
      rw [Real.mul_rpow (inv_nonneg.mpr hC_den_pos.le) hdet_sym_pos.le,
        Real.inv_rpow hC_den_pos.le, ← Real.rpow_neg hC_den_pos.le, neg_sub]
    calc (4 : ℝ) ^ (q - 1) * (1 - ‖sliceZeroPole p₂ (polydiscChar θ')‖ ^ 2) ^ (1 - q)
        ≤ (4 : ℝ) ^ (q - 1) *
            (C_den ^ (q - 1) * ‖sliceDet (symDenom 2) 1 (polydiscChar θ')‖ ^ (1 - q)) :=
          mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg (by norm_num) _)
      _ = K * ‖sliceDet (symDenom 2) 1 (polydiscChar θ')‖ ^ (1 - q) := by dsimp [K]; ring
  have hfin : ∫⁻ θ' in U,
      ENNReal.ofReal (‖sliceDet (symDenom 2) 1 (polydiscChar θ')‖ ^ 1) ^ (1 - q)
      ∂(polydiscTorusMeasure 2) < ⊤ :=
    (lintegral_ball_norm_sliceDet_symDenom_pow_lt_top_iff (m := 2) (N := 1) (by omega) le_rfl
      hq1 hε0 (by norm_num [ε])).mpr (by norm_num; linarith)
  calc ∫⁻ θ' in U, (∫⁻ φ, F (Fin.snoc θ' φ) ∂PolydiscHardyCore.unitCircleMeasure)
          ∂(polydiscTorusMeasure 2)
      ≤ ∫⁻ θ' in U, ENNReal.ofReal K *
          ENNReal.ofReal (‖sliceDet (symDenom 2) 1 (polydiscChar θ')‖ ^ 1) ^ (1 - q)
          ∂(polydiscTorusMeasure 2) := lintegral_mono_ae hpt
    _ = ENNReal.ofReal K * ∫⁻ θ' in U,
          ENNReal.ofReal (‖sliceDet (symDenom 2) 1 (polydiscChar θ')‖ ^ 1) ^ (1 - q)
          ∂(polydiscTorusMeasure 2) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- The local $z_3$-derivative integrability index of
`iteratedSliceFun (ratInner tridiscVanishDenom 1 0) 2` at `(1, 1, 1)` is at least `2`. -/
theorem two_le_localDerivIntegrabilityIndex_iteratedSliceFun_tridiscVanishDenom :
    ((2 : ℝ) : EReal) ≤
      localDerivIntegrabilityIndex (iteratedSliceFun (ratInner tridiscVanishDenom 1 0) 2)
        (fun _ : Fin 3 ↦ (1 : ℂ)) := by
  rw [localDerivIntegrabilityIndex_def]
  refine le_of_forall_lt fun a ha ↦ ?_
  cases a using EReal.rec with
  | bot =>
    exact lt_of_lt_of_le (EReal.bot_lt_coe 1)
      (le_sSup ⟨1, ⟨le_rfl,
        isLocalLpDerivAt_iteratedSliceFun_tridiscVanishDenom_of_lt_two le_rfl (by norm_num)⟩,
        rfl⟩)
  | top => exact (not_top_lt ha).elim
  | coe x =>
    have hx : x < 2 := EReal.coe_lt_coe_iff.mp ha
    let q : ℝ := max 1 ((x + 2) / 2)
    have hq1 : 1 ≤ q := le_max_left _ _
    have hq2 : q < 2 := max_lt (by norm_num) (by linarith)
    have hxq : x < q := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hxq)
      (le_sSup ⟨q, ⟨hq1, isLocalLpDerivAt_iteratedSliceFun_tridiscVanishDenom_of_lt_two hq1 hq2⟩,
        rfl⟩)

/-- The local $z_3$-derivative integrability index of
`iteratedSliceFun (ratInner tridiscVanishDenom 1 0) 2` at `(1, 1, 1)` does not equal
`1 + 1 / 2 = 3 / 2`. -/
theorem localDerivIntegrabilityIndex_iteratedSliceFun_tridiscVanishDenom_ne :
    localDerivIntegrabilityIndex (iteratedSliceFun (ratInner tridiscVanishDenom 1 0) 2)
        (fun _ : Fin 3 ↦ (1 : ℂ)) ≠ ((1 + (1 : ℝ) / (2 : ℝ) : ℝ) : EReal) := by
  intro heq
  have hle := two_le_localDerivIntegrabilityIndex_iteratedSliceFun_tridiscVanishDenom
  rw [heq, EReal.coe_le_coe_iff] at hle
  norm_num at hle

/-- Disproof of the literal local integrability scaling formula in dimension $d = 3$ without the
slice-matrix non-vanishing hypothesis. -/
theorem not_literal_thm_main_tridisc :
    ¬ (∀ (p : MvPolynomial (Fin 3) ℂ) (qStar : ℝ),
      IsFiniteSingularityPoly p →
      eval (fun _ : Fin 3 ↦ (1 : ℂ)) p = 0 →
      0 ≤ qStar →
      localDerivIntegrabilityIndex (ratInner p 1 0) (fun _ ↦ 1) = ((1 + qStar : ℝ) : EReal) →
      HasFullPolydegree p 1 2 →
      localDerivIntegrabilityIndex (iteratedSliceFun (ratInner p 1 0) 2) (fun _ ↦ 1) =
        ((1 + qStar / (2 : ℝ) : ℝ) : EReal)) := by
  intro h
  exact localDerivIntegrabilityIndex_iteratedSliceFun_tridiscVanishDenom_ne
    (h tridiscVanishDenom 1 isFiniteSingularityPoly_tridiscVanishDenom
      (by simp only [eval_tridiscVanishDenom]; norm_num) zero_le_one
      localDerivIntegrabilityIndex_tridiscVanishDenom_one
      hasFullPolydegree_tridiscVanishDenom_two)

end DisproofMainTheorem

end Papers.arxiv_2207_08961
