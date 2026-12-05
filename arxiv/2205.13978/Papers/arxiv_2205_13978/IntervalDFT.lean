module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco de Angelis, "Exact bounds on the
   amplitude and phase of the interval discrete Fourier transform in polynomial time",
   arXiv:2205.13978 (v1), https://arxiv.org/abs/2205.13978v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13978.Defs

import Mathlib.Tactic

/-!
# Interval and United Extensions of the Discrete Fourier Transform

This module formalizes Section 3 and the dependence-structure and planar Minkowski-sum theory of
Section 4 of Marco de Angelis, *"Exact bounds on the amplitude and phase of the interval discrete
Fourier transform in polynomial time"* (`arXiv:2205.13978`), building on
`Papers.arxiv_2205_13978.Defs` in Lean with standard axioms.

## Main declarations

* **Interval and united extensions of the DFT (Section 3)**: `dftIntervalExt_inclusion_monotonic`,
  `dftUnitedSet_eq_image`, `dftUnitedSet_nonempty`, `dftUnitedSet_isBounded`,
  `dftUnitedSet_mono`, `dftUnitedSet_neg_harmonic`, `dftIntervalExt_neg_harmonic`,
  `exists_harmonic_le_half_of_even`, `exists_harmonic_le_half_of_pow_two`,
  `dftUnitedSet_subset_dftIntervalExt`, `intervalRange_dftUnitedSet_eq_dftIntervalExt`.
* **Dependence structures and planar Minkowski sums (Section 4)**: `nonInteractiveJointSet_eq_prod`,
  `convex_nonInteractiveJointSet`, `intervalRad_nonneg`, `mem_intervalDiagonalVertices_iff_tau`,
  `intervalDiagonalVertices_subset_linearDepJointSet`, `intervalDiagonalVertices_card_le`,
  `coe_intervalDiagonalVertices_eq_iUnion_oriented`, `orientedLinearDepSet_eq_segment`,
  `convex_orientedLinearDepSet`, `orientedLinearDepSet_isPolytope`,
  `linearDepJointSet_eq_iUnion_oriented`, `orientedLinearDepSet_ncard_extremePoints_eq_two`,
  `strongLinearDepSet_eq_segment`, `exists_linearDep_not_strongLinearDep`,
  `strongLinearDepSet_orientation_of_signs`, `strongLinearDepSet_subset_linearDepJointSet`,
  `proposition_minkowski_planar_polytopes`, `proposition_minkowski_planar_polytopes_inner`.
* **Dependent interval addition counterexample and repairs (Section 4)**:
  `erratum5_dependent_sum_ne_minkowski`, `erratum5_repaired_noninteractive_sum`,
  `erratum5_repaired_oriented_diagonal_sum`.

## Source correspondence

* Section 3 (Extensions of the discrete Fourier transform): `dftIntervalExt_inclusion_monotonic`,
  `dftUnitedSet_eq_image`, `dftUnitedSet_neg_harmonic`, `dftIntervalExt_neg_harmonic`,
  `exists_harmonic_le_half_of_even`, `exists_harmonic_le_half_of_pow_two`,
  `dftUnitedSet_subset_dftIntervalExt`, and `intervalRange_dftUnitedSet_eq_dftIntervalExt`.
* Section 4 (Reaching the united set): non-interactive, linearly dependent, oriented linearly
  dependent, and strongly linearly dependent interval joint sets, planar Minkowski sum vertex
  bounds, and Discrepancy Note 5 on dependent interval addition.

## Formalization notes

5. **Minkowski addition vs. united extension of dependent intervals (Section 4)**: The
   proposition and corollary claiming that for any two dependent intervals whose joint set is
   convex (and in particular for linearly dependent intervals) the united extension of addition
   coincides with the Minkowski sum `x + y` fail when dependence restricts the joint set to a
   proper diagonal. For `x = [0, 1]` and `J = orientedLinearDepSet .negOpposite x x`, `J` is
   convex with both marginals equal to `x`, yet `{ p.1 + p.2 | p ∈ J } = {1}` is strictly
   contained in `((x + x : RealInterval) : Set ℝ) = [0, 2]` (`erratum5_dependent_sum_ne_minkowski`).
   The equality holds for non-interactive boxes (`erratum5_repaired_noninteractive_sum`), while
   for oriented diagonals the exact united sum is the unordered closed interval between the
   diagonal endpoint sums (`erratum5_repaired_oriented_diagonal_sum`).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise Papers.arxiv_2205_13978

namespace Papers.arxiv_2205_13978

/-! ### Section 3: Interval and united extensions of the discrete Fourier transform -/

private lemma complexSmulReal_mono {x y : RealInterval} (hxy : x ≤ y) (z : ℂ) :
    complexSmulReal x z ≤ complexSmulReal y z :=
  ⟨by rw [complexSmulReal_re, complexSmulReal_re]; exact NonemptyInterval.smul_mono hxy,
   by rw [complexSmulReal_im, complexSmulReal_im]; exact NonemptyInterval.smul_mono hxy⟩

private lemma complexInterval_add_mono {I₁ I₂ J₁ J₂ : ComplexInterval}
    (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) : I₁ + J₁ ≤ I₂ + J₂ := by
  rw [ComplexInterval.le_iff_subset, ComplexInterval.coe_add, ComplexInterval.coe_add]
  exact Set.add_subset_add (ComplexInterval.le_iff_subset.mp hI)
    (ComplexInterval.le_iff_subset.mp hJ)

/-- Inclusion monotonicity of the DFT interval extension: if `X' n ≤ X n` for every `n`, then
`dftIntervalExt h X' ≤ dftIntervalExt h X`. -/
theorem dftIntervalExt_inclusion_monotonic {N : ℕ} (h : Fin N)
    {X' X : IntervalBox N} (hsub : ∀ n, X' n ≤ X n) :
    dftIntervalExt h X' ≤ dftIntervalExt h X := by
  classical
  rw [dftIntervalExt_def, dftIntervalExt_def]
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp
  | insert n s hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn]
    exact complexInterval_add_mono (complexSmulReal_mono (hsub n) (dftCoeff N h n)) ih

/-- Image representation `Z_h = { dftReal h x | x ∈ NonemptyInterval.boxSet X }`. -/
theorem dftUnitedSet_eq_image {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    dftUnitedSet h X = { dftReal h x | x ∈ NonemptyInterval.boxSet X } :=
  NonemptyInterval.unitedExtensionSet_eq_image (dftReal h) (NonemptyInterval.boxSet X)

/-- Nonemptiness of the DFT united set `dftUnitedSet h X`. -/
theorem dftUnitedSet_nonempty {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    (dftUnitedSet h X).Nonempty := by
  rw [dftUnitedSet_eq_image]
  exact (NonemptyInterval.boxSet_nonempty X).image (dftReal h)

private lemma continuous_dftReal {N : ℕ} (h : Fin N) : Continuous (dftReal h) := by
  classical
  have hfun : dftReal h = fun x : Fin N → ℝ ↦ ∑ n : Fin N, (x n : ℂ) * dftCoeff N h n := by
    funext x
    exact dftReal_def h x
  rw [hfun]
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert n s hn ih =>
    simp_rw [Finset.sum_insert hn]
    exact ((Complex.continuous_ofReal.comp (continuous_apply n)).mul continuous_const).add ih

/-- Boundedness of the DFT united set `dftUnitedSet h X`. -/
theorem dftUnitedSet_isBounded {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    Bornology.IsBounded (dftUnitedSet h X) := by
  rw [dftUnitedSet_eq_image]
  exact ((NonemptyInterval.isCompact_boxSet X).image (continuous_dftReal h)).isBounded

/-- Inclusion monotonicity of the DFT united set: if `X' n ≤ X n` for every `n`, then
`dftUnitedSet h X' ⊆ dftUnitedSet h X`. -/
theorem dftUnitedSet_mono {N : ℕ} (h : Fin N) {X' X : IntervalBox N}
    (hsub : ∀ n, X' n ≤ X n) :
    dftUnitedSet h X' ⊆ dftUnitedSet h X :=
  NonemptyInterval.unitedExtensionSet_mono (dftReal h) (NonemptyInterval.boxSet_mono hsub)

private lemma dftCoeff_neg_left (N : ℕ) (h : Fin N) (n : ℕ) :
    dftCoeff N (-h : Fin N) n = star (dftCoeff N h n) := by
  have hstar : star (dftCoeff N h n) =
      Complex.exp (Complex.I * (2 * Real.pi * (h : ℝ) * (n : ℝ) / (N : ℝ))) := by
    rw [dftCoeff_def, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    ring
  rcases N with _ | N
  · exact Fin.elim0 h
  · rcases eq_or_ne h.val 0 with hz | hnz
    · obtain rfl : h = 0 := Fin.ext hz
      simp
    · have hval : ((-h : Fin (N + 1)) : ℕ) = N + 1 - h.val := by
        rw [Fin.val_neg' h, Nat.mod_eq_of_lt (Nat.sub_lt (Nat.succ_pos N) (Nat.pos_of_ne_zero hnz))]
      rw [dftCoeff_def, hstar, hval,
        ← one_mul (Complex.exp (Complex.I * (2 * Real.pi * (h : ℝ) * (n : ℝ) / ((N + 1 : ℕ) : ℝ)))),
        ← Complex.exp_int_mul_two_pi_mul_I (-(n : ℤ)), ← Complex.exp_add]
      congr 1
      rw [Nat.cast_sub h.isLt.le]
      have hNne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      push_cast
      field_simp
      ring

private lemma dftReal_neg_harmonic_aux {N : ℕ} (h : Fin N) (x : Fin N → ℝ) :
    dftReal (-h) x = star (dftReal h x) := by
  simp only [dftReal_def, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [← Complex.star_def, dftCoeff_neg_left N h n]

private lemma re_finset_sum_complexInterval {ι : Type*} (s : Finset ι) (f : ι → ComplexInterval) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ComplexInterval.add_re, ih]

private lemma im_finset_sum_complexInterval {ι : Type*} (s : Finset ι) (f : ι → ComplexInterval) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ComplexInterval.add_im, ih]

private lemma neg_finset_sum_realInterval {ι : Type*} (s : Finset ι) (f : ι → RealInterval) :
    -(∑ i ∈ s, f i) = ∑ i ∈ s, -(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext <;> simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    ext <;> simp <;> ring

/-- Half-spectrum conjugate symmetry `Z_{-h} = conj (Z_h)` of the DFT united set for real input
boxes, reducing upper harmonics `h > N / 2` to conjugates of `N - h ≤ N / 2`. -/
theorem dftUnitedSet_neg_harmonic {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    dftUnitedSet (-h) X = star '' dftUnitedSet h X := by
  rw [dftUnitedSet_eq_image, dftUnitedSet_eq_image]
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, dftReal_neg_harmonic_aux]
  exact ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨dftReal h x, ⟨x, hx, rfl⟩, hxz⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hxz⟩ ↦ ⟨x, hx, hxz⟩⟩

/-- Half-spectrum conjugate symmetry of the DFT interval extension `F_{-h}(X) = conj (F_h(X))`
for real input boxes: the real interval part is invariant and the imaginary interval part negates
under `h ↦ -h`. -/
theorem dftIntervalExt_neg_harmonic {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    (dftIntervalExt (-h) X).re = (dftIntervalExt h X).re ∧
      (dftIntervalExt (-h) X).im = -(dftIntervalExt h X).im := by
  constructor
  · rw [dftIntervalExt_def, dftIntervalExt_def,
      re_finset_sum_complexInterval, re_finset_sum_complexInterval]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [complexSmulReal_re, complexSmulReal_re, dftCoeff_neg_left, Complex.star_def,
      Complex.conj_re]
  · rw [dftIntervalExt_def, dftIntervalExt_def,
      im_finset_sum_complexInterval, im_finset_sum_complexInterval, neg_finset_sum_realInterval]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [complexSmulReal_im, complexSmulReal_im, dftCoeff_neg_left, Complex.star_def,
      Complex.conj_im, NonemptyInterval.neg_smul]

/-- Half-spectrum harmonic reduction for even transform sizes: for `Even N`, every harmonic
`h : Fin N` satisfies either `h.val ≤ N / 2` or `(-h : Fin N).val ≤ N / 2`. -/
theorem exists_harmonic_le_half_of_even {N : ℕ} (hN : Even N) (h : Fin N) :
    h.val ≤ N / 2 ∨ (-h : Fin N).val ≤ N / 2 := by
  obtain ⟨m, rfl⟩ := hN
  rcases Nat.eq_zero_or_pos h.val with hz | hpos
  · exact Or.inl (hz ▸ Nat.zero_le _)
  · rw [Fin.val_neg' h, Nat.mod_eq_of_lt (Nat.sub_lt h.pos hpos)]
    omega

/-- Half-spectrum harmonic reduction for power-of-two transform sizes (`N = 2 ^ k` with `1 ≤ k`):
every harmonic `h : Fin (2 ^ k)` satisfies either `h.val ≤ 2 ^ k / 2` or
`(-h : Fin (2 ^ k)).val ≤ 2 ^ k / 2`. -/
theorem exists_harmonic_le_half_of_pow_two {k : ℕ} (hk : 1 ≤ k) (h : Fin (2 ^ k)) :
    h.val ≤ 2 ^ k / 2 ∨ (-h : Fin (2 ^ k)).val ≤ 2 ^ k / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact exists_harmonic_le_half_of_even ⟨2 ^ m, by rw [pow_succ, mul_two]⟩ h

private lemma finset_sum_mem_sum {ι E : Type*} [AddCommMonoid E]
    (s : Finset ι) (f : ι → E) (A : ι → Set E) (hf : ∀ i ∈ s, f i ∈ A i) :
    ∑ i ∈ s, f i ∈ ∑ i ∈ s, A i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Set.add_mem_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma coe_finset_sum_complexInterval_aux {ι : Type*} (s : Finset ι)
    (f : ι → ComplexInterval) :
    ((∑ i ∈ s, f i : ComplexInterval) : Set ℂ) = ∑ i ∈ s, (f i : Set ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ((0 : ComplexInterval) : Set ℂ) = (0 : Set ℂ) := by
      ext z; rw [SetLike.mem_coe, ComplexInterval.mem_zero_iff]; rfl
    simp [h0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ComplexInterval.coe_add, ih]

/-- Inclusion of the DFT united set inside the DFT interval extension (`Z_h ⊆ F_h(X)`). -/
theorem dftUnitedSet_subset_dftIntervalExt {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    dftUnitedSet h X ⊆ (dftIntervalExt h X : Set ℂ) := by
  rw [dftUnitedSet_eq_image]
  rintro _ ⟨x, hx, rfl⟩
  rw [dftIntervalExt_def, coe_finset_sum_complexInterval_aux, dftReal_def]
  refine finset_sum_mem_sum Finset.univ _ _ fun n _ ↦ ?_
  exact SetLike.mem_coe.mpr (ComplexInterval.mem_smulReal_of_mem
    (NonemptyInterval.mem_boxSet_iff.mp hx n) (dftCoeff N h n))

private lemma fst_finset_sum_realInterval {ι : Type*} (s : Finset ι) (f : ι → RealInterval) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact congrArg ((f i).fst + ·) ih

private lemma snd_finset_sum_realInterval {ι : Type*} (s : Finset ι) (f : ι → RealInterval) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact congrArg ((f i).snd + ·) ih

private lemma exists_box_sum_eq_fst {N : ℕ} (c : Fin N → ℝ) (X : IntervalBox N) :
    ∃ x ∈ NonemptyInterval.boxSet X,
      ∑ n : Fin N, x n * c n = (∑ n : Fin N, c n • X n).fst := by
  choose x hx_mem hx_eq using fun n : Fin N ↦
    NonemptyInterval.mem_smul_iff.mp (left_mem_Icc.mpr (c n • X n).fst_le_snd)
  refine ⟨x, NonemptyInterval.mem_boxSet_iff.mpr hx_mem, ?_⟩
  rw [fst_finset_sum_realInterval]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [mul_comm, hx_eq n]

private lemma exists_box_sum_eq_snd {N : ℕ} (c : Fin N → ℝ) (X : IntervalBox N) :
    ∃ x ∈ NonemptyInterval.boxSet X,
      ∑ n : Fin N, x n * c n = (∑ n : Fin N, c n • X n).snd := by
  choose x hx_mem hx_eq using fun n : Fin N ↦
    NonemptyInterval.mem_smul_iff.mp (right_mem_Icc.mpr (c n • X n).fst_le_snd)
  refine ⟨x, NonemptyInterval.mem_boxSet_iff.mpr hx_mem, ?_⟩
  rw [snd_finset_sum_realInterval]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [mul_comm, hx_eq n]

private lemma re_dftReal_eq_sum {N : ℕ} (h : Fin N) (x : Fin N → ℝ) :
    (dftReal h x).re = ∑ n : Fin N, x n * (dftCoeff N h n).re := by
  rw [dftReal_def, Complex.re_sum]
  exact Finset.sum_congr rfl fun n _ ↦ Complex.re_ofReal_mul (x n) (dftCoeff N h n)

private lemma im_dftReal_eq_sum {N : ℕ} (h : Fin N) (x : Fin N → ℝ) :
    (dftReal h x).im = ∑ n : Fin N, x n * (dftCoeff N h n).im := by
  rw [dftReal_def, Complex.im_sum]
  exact Finset.sum_congr rfl fun n _ ↦ Complex.im_ofReal_mul (x n) (dftCoeff N h n)

/-- Optimality of the DFT interval extension for non-interactive boxes: the tight rectangular
enclosure of `dftUnitedSet h X` equals `dftIntervalExt h X`. -/
theorem intervalRange_dftUnitedSet_eq_dftIntervalExt {N : ℕ} (h : Fin N) (X : IntervalBox N) :
    ComplexInterval.intervalRange (dftUnitedSet h X) (dftUnitedSet_nonempty h X)
        (dftUnitedSet_isBounded h X) =
      dftIntervalExt h X := by
  set R := ComplexInterval.intervalRange (dftUnitedSet h X) (dftUnitedSet_nonempty h X)
    (dftUnitedSet_isBounded h X)
  refine le_antisymm
    (ComplexInterval.intervalRange_min _ _ _ _ (dftUnitedSet_subset_dftIntervalExt h X)) ?_
  have hsub : dftUnitedSet h X ⊆ (R : Set ℂ) :=
    ComplexInterval.subset_intervalRange _ (dftUnitedSet_nonempty h X)
      (dftUnitedSet_isBounded h X)
  have hre_eq : (dftIntervalExt h X).re = ∑ n : Fin N, (dftCoeff N h n).re • X n := by
    rw [dftIntervalExt_def, re_finset_sum_complexInterval]
    exact Finset.sum_congr rfl fun n _ ↦ complexSmulReal_re (X n) (dftCoeff N h n)
  have him_eq : (dftIntervalExt h X).im = ∑ n : Fin N, (dftCoeff N h n).im • X n := by
    rw [dftIntervalExt_def, im_finset_sum_complexInterval]
    exact Finset.sum_congr rfl fun n _ ↦ complexSmulReal_im (X n) (dftCoeff N h n)
  obtain ⟨x₁, hx₁, hsum1⟩ := exists_box_sum_eq_fst (fun n ↦ (dftCoeff N h n).re) X
  obtain ⟨x₂, hx₂, hsum2⟩ := exists_box_sum_eq_snd (fun n ↦ (dftCoeff N h n).re) X
  obtain ⟨y₁, hy₁, hsum3⟩ := exists_box_sum_eq_fst (fun n ↦ (dftCoeff N h n).im) X
  obtain ⟨y₂, hy₂, hsum4⟩ := exists_box_sum_eq_snd (fun n ↦ (dftCoeff N h n).im) X
  have hz₁ : dftReal h x₁ ∈ (R : Set ℂ) := hsub ((dftUnitedSet_eq_image h X) ▸ ⟨x₁, hx₁, rfl⟩)
  have hz₂ : dftReal h x₂ ∈ (R : Set ℂ) := hsub ((dftUnitedSet_eq_image h X) ▸ ⟨x₂, hx₂, rfl⟩)
  have hw₁ : dftReal h y₁ ∈ (R : Set ℂ) := hsub ((dftUnitedSet_eq_image h X) ▸ ⟨y₁, hy₁, rfl⟩)
  have hw₂ : dftReal h y₂ ∈ (R : Set ℂ) := hsub ((dftUnitedSet_eq_image h X) ▸ ⟨y₂, hy₂, rfl⟩)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hre_eq, ← hsum1, ← re_dftReal_eq_sum h x₁]; exact hz₁.1.1
  · rw [hre_eq, ← hsum2, ← re_dftReal_eq_sum h x₂]; exact hz₂.1.2
  · rw [him_eq, ← hsum3, ← im_dftReal_eq_sum h y₁]; exact hw₁.2.1
  · rw [him_eq, ← hsum4, ← im_dftReal_eq_sum h y₂]; exact hw₂.2.2

/-! ### Section 4: Dependence structures and planar Minkowski sums -/

/-- Product-set representation of `nonInteractiveJointSet`. -/
theorem nonInteractiveJointSet_eq_prod (x y : RealInterval) :
    nonInteractiveJointSet x y = (x : Set ℝ) ×ˢ (y : Set ℝ) :=
  rfl

/-- The joint set of two non-interactive intervals is convex in `ℝ × ℝ`. -/
theorem convex_nonInteractiveJointSet (x y : RealInterval) :
    Convex ℝ (nonInteractiveJointSet x y) :=
  (convex_Icc x.fst x.snd).prod (convex_Icc y.fst y.snd)

/-- The radius of any compact real interval is nonnegative. -/
theorem intervalRad_nonneg (x : RealInterval) : 0 ≤ intervalRad x :=
  div_nonneg (sub_nonneg.mpr x.fst_le_snd) (by norm_num)

private lemma mid_add_rad (x : RealInterval) : intervalMid x + intervalRad x = x.snd := by
  rw [intervalMid_def, intervalRad_def]; ring

private lemma mid_sub_rad (x : RealInterval) : intervalMid x - intervalRad x = x.fst := by
  rw [intervalMid_def, intervalRad_def]; ring

/-- Vertex parameterization of `intervalDiagonalVertices x y`: a point `p : ℝ × ℝ` belongs to
`intervalDiagonalVertices x y` if and only if it is obtained from `(x, y)_×` at `τ ∈ {-1, 1}`. -/
theorem mem_intervalDiagonalVertices_iff_tau (x y : RealInterval) (p : ℝ × ℝ) :
    p ∈ intervalDiagonalVertices x y ↔
      ∃ s₁ ∈ ({-1, 1} : Set ℝ), ∃ s₂ ∈ ({-1, 1} : Set ℝ), ∃ τ ∈ ({-1, 1} : Set ℝ),
        p = (intervalMid x + s₁ * τ * intervalRad x,
             intervalMid y + s₂ * τ * intervalRad y) := by
  rw [← Finset.mem_coe, coe_intervalDiagonalVertices]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, Or.inr rfl, 1, Or.inr rfl, -1, Or.inl rfl,
        by simp [← sub_eq_add_neg, mid_sub_rad]⟩
    · exact ⟨1, Or.inr rfl, 1, Or.inr rfl, 1, Or.inr rfl, by simp [mid_add_rad]⟩
    · exact ⟨-1, Or.inl rfl, 1, Or.inr rfl, -1, Or.inl rfl,
        by simp [← sub_eq_add_neg, mid_add_rad, mid_sub_rad]⟩
    · exact ⟨1, Or.inr rfl, -1, Or.inl rfl, -1, Or.inl rfl,
        by simp [← sub_eq_add_neg, mid_add_rad, mid_sub_rad]⟩
  · rintro ⟨s₁, hs₁, s₂, hs₂, τ, hτ, rfl⟩
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
      simp [← sub_eq_add_neg, mid_add_rad, mid_sub_rad]

/-- Inclusion of `intervalDiagonalVertices x y` in `linearDepJointSet x y`. -/
theorem intervalDiagonalVertices_subset_linearDepJointSet (x y : RealInterval) :
    (intervalDiagonalVertices x y : Set (ℝ × ℝ)) ⊆ linearDepJointSet x y := by
  intro p hp
  rw [Finset.mem_coe, mem_intervalDiagonalVertices_iff_tau] at hp
  obtain ⟨s₁, hs₁, s₂, hs₂, τ, hτ, rfl⟩ := hp
  refine ⟨s₁, hs₁, s₂, hs₂, τ, ?_, rfl⟩
  rcases hτ with rfl | rfl <;> norm_num

/-- Cardinality bound `(intervalDiagonalVertices x y).card ≤ 4`. -/
theorem intervalDiagonalVertices_card_le (x y : RealInterval) :
    (intervalDiagonalVertices x y).card ≤ 4 := by
  rw [← Set.ncard_coe_finset, coe_intervalDiagonalVertices]
  exact (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
    ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
      ((Set.ncard_insert_le _ _).trans (by simp)))))

/-- Union of the endpoint pairs of the four oriented diagonals equals
`intervalDiagonalVertices x y`. -/
theorem coe_intervalDiagonalVertices_eq_iUnion_oriented (x y : RealInterval) :
    (intervalDiagonalVertices x y : Set (ℝ × ℝ)) =
      ⋃ o : DiagonalOrientation,
        {orientedDiagonalFirstVertex o x y, orientedDiagonalSecondVertex o x y} := by
  ext p
  rw [coe_intervalDiagonalVertices]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iUnion]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨.posPerfect, Or.inl rfl⟩
    · exact ⟨.posPerfect, Or.inr rfl⟩
    · exact ⟨.posOpposite, Or.inl rfl⟩
    · exact ⟨.negOpposite, Or.inl rfl⟩
  · rintro ⟨o, ho⟩
    cases o <;> simp only [orientedDiagonalFirstVertex_posPerfect,
      orientedDiagonalFirstVertex_negPerfect, orientedDiagonalFirstVertex_posOpposite,
      orientedDiagonalFirstVertex_negOpposite, orientedDiagonalSecondVertex_posPerfect,
      orientedDiagonalSecondVertex_negPerfect, orientedDiagonalSecondVertex_posOpposite,
      orientedDiagonalSecondVertex_negOpposite] at ho <;> tauto

/-- Segment characterization of each oriented interval diagonal: `orientedLinearDepSet o x y` is
the closed real line segment between `orientedDiagonalFirstVertex o x y` and
`orientedDiagonalSecondVertex o x y`. -/
theorem orientedLinearDepSet_eq_segment (o : DiagonalOrientation) (x y : RealInterval) :
    orientedLinearDepSet o x y =
      segment ℝ (orientedDiagonalFirstVertex o x y) (orientedDiagonalSecondVertex o x y) := by
  cases o <;> ext ⟨a, b⟩ <;>
    simp only [orientedLinearDepSet_posPerfect, orientedLinearDepSet_negPerfect,
      orientedLinearDepSet_posOpposite, orientedLinearDepSet_negOpposite,
      orientedDiagonalFirstVertex_posPerfect, orientedDiagonalFirstVertex_negPerfect,
      orientedDiagonalFirstVertex_posOpposite, orientedDiagonalFirstVertex_negOpposite,
      orientedDiagonalSecondVertex_posPerfect, orientedDiagonalSecondVertex_negPerfect,
      orientedDiagonalSecondVertex_posOpposite, orientedDiagonalSecondVertex_negOpposite,
      segment_eq_image, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc, Prod.smul_mk,
      smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] <;>
    refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Every oriented interval diagonal `orientedLinearDepSet o x y` is convex in `ℝ × ℝ`. -/
theorem convex_orientedLinearDepSet (o : DiagonalOrientation) (x y : RealInterval) :
    Convex ℝ (orientedLinearDepSet o x y) := by
  rw [orientedLinearDepSet_eq_segment]
  exact convex_segment _ _

/-- Every oriented interval diagonal `orientedLinearDepSet o x y` is a convex polytope in
`ℝ × ℝ`. -/
theorem orientedLinearDepSet_isPolytope (o : DiagonalOrientation) (x y : RealInterval) :
    Convex.IsPolytope (orientedLinearDepSet o x y) := by
  rw [orientedLinearDepSet_eq_segment]
  exact Convex.isPolytope_segment _ _

private lemma mid_add_tau_mul_rad (x : RealInterval) (t : ℝ) :
    intervalMid x + 1 * (2 * t - 1) * intervalRad x = x.fst + t * (x.snd - x.fst) := by
  rw [intervalMid_def, intervalRad_def]
  ring

private lemma mid_sub_tau_mul_rad (x : RealInterval) (t : ℝ) :
    intervalMid x + (-1) * (2 * t - 1) * intervalRad x = x.snd - t * (x.snd - x.fst) := by
  rw [intervalMid_def, intervalRad_def]
  ring

/-- Decomposition of the linearly dependent joint set `(x, y)_×` as the union of the four
oriented interval diagonals. -/
theorem linearDepJointSet_eq_iUnion_oriented (x y : RealInterval) :
    linearDepJointSet x y = ⋃ o : DiagonalOrientation, orientedLinearDepSet o x y := by
  ext p
  simp only [linearDepJointSet_def, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_Icc, Set.mem_iUnion]
  constructor
  · rintro ⟨s₁, hs₁, s₂, hs₂, τ, ⟨hτ1, hτ2⟩, rfl⟩
    obtain ⟨t, ht_eq⟩ : ∃ t : ℝ, t = (τ + 1) / 2 := ⟨_, rfl⟩
    have ht : 0 ≤ t ∧ t ≤ 1 := ⟨by linarith, by linarith⟩
    have hτ_eq : τ = 2 * t - 1 := by linarith
    rw [hτ_eq]
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · exact ⟨.negPerfect, t, ht, by rw [mid_sub_tau_mul_rad, mid_sub_tau_mul_rad]⟩
    · exact ⟨.posOpposite, t, ht, by rw [mid_sub_tau_mul_rad, mid_add_tau_mul_rad]⟩
    · exact ⟨.negOpposite, t, ht, by rw [mid_add_tau_mul_rad, mid_sub_tau_mul_rad]⟩
    · exact ⟨.posPerfect, t, ht, by rw [mid_add_tau_mul_rad, mid_add_tau_mul_rad]⟩
  · rintro ⟨o, ho⟩
    cases o <;> rcases ho with ⟨t, ⟨ht0, ht1⟩, rfl⟩ <;>
      have hτ : -1 ≤ 2 * t - 1 ∧ 2 * t - 1 ≤ 1 := ⟨by linarith, by linarith⟩
    · exact ⟨1, Or.inr rfl, 1, Or.inr rfl, 2 * t - 1, hτ,
        by rw [mid_add_tau_mul_rad, mid_add_tau_mul_rad]⟩
    · exact ⟨-1, Or.inl rfl, -1, Or.inl rfl, 2 * t - 1, hτ,
        by rw [mid_sub_tau_mul_rad, mid_sub_tau_mul_rad]⟩
    · exact ⟨-1, Or.inl rfl, 1, Or.inr rfl, 2 * t - 1, hτ,
        by rw [mid_sub_tau_mul_rad, mid_add_tau_mul_rad]⟩
    · exact ⟨1, Or.inr rfl, -1, Or.inl rfl, 2 * t - 1, hτ,
        by rw [mid_add_tau_mul_rad, mid_sub_tau_mul_rad]⟩

private lemma linearMap_image_segment {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (a b : E) :
    L '' segment ℝ a b = segment ℝ (L a) (L b) := by
  ext y
  simp only [segment_eq_image, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by simp [map_add, map_smul]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(1 - t) • a + t • b, ⟨t, ht, rfl⟩, by simp [map_add, map_smul]⟩

private lemma left_mem_segment_extremePoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} (huv : u ≠ v) : u ∈ (segment ℝ u v).extremePoints ℝ := by
  refine ⟨left_mem_segment ℝ u v, fun a ha b hb hab ↦ ?_⟩
  rw [segment_eq_image ℝ u v] at ha hb
  obtain ⟨s₁, ⟨hs₁0, hs₁1⟩, rfl⟩ := ha
  obtain ⟨s₂, ⟨hs₂0, hs₂1⟩, rfl⟩ := hb
  obtain ⟨t₁, t₂, ht₁, ht₂, ht12, hmix⟩ := hab
  have hzero : (t₁ * s₁ + t₂ * s₂) • (v - u) = 0 := by
    have h1 : t₁ • ((1 - s₁) • u + s₁ • v) + t₂ • ((1 - s₂) • u + s₂ • v) =
        (t₁ + t₂) • u + (t₁ * s₁ + t₂ * s₂) • (v - u) := by module
    rw [h1, ht12, one_smul] at hmix
    exact add_eq_left.mp hmix
  have hcoeff : t₁ * s₁ + t₂ * s₂ = 0 :=
    (smul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr huv.symm)
  have hs₁_eq : s₁ = 0 := by nlinarith
  simp [hs₁_eq]

private lemma ncard_extremePoints_segment_of_ne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : E} (huv : u ≠ v) :
    ((segment ℝ u v).extremePoints ℝ).ncard = 2 := by
  have hext : (segment ℝ u v).extremePoints ℝ = {u, v} := by
    refine Subset.antisymm (by rw [← convexHull_pair]; exact extremePoints_convexHull_subset) ?_
    rintro z (rfl | rfl)
    · exact left_mem_segment_extremePoints huv
    · rw [segment_symm ℝ]
      exact left_mem_segment_extremePoints huv.symm
  rw [hext, Set.ncard_pair huv]

/-- Every nondegenerate oriented interval diagonal (`x.fst < x.snd ∨ y.fst < y.snd`) has
exactly `2` extreme points in `ℝ × ℝ`. -/
theorem orientedLinearDepSet_ncard_extremePoints_eq_two (o : DiagonalOrientation)
    (x y : RealInterval) (hne : x.fst < x.snd ∨ y.fst < y.snd) :
    ((orientedLinearDepSet o x y).extremePoints ℝ).ncard = 2 := by
  rw [orientedLinearDepSet_eq_segment]
  refine ncard_extremePoints_segment_of_ne ?_
  cases o <;> simp only [orientedDiagonalFirstVertex_posPerfect,
    orientedDiagonalFirstVertex_negPerfect, orientedDiagonalFirstVertex_posOpposite,
    orientedDiagonalFirstVertex_negOpposite, orientedDiagonalSecondVertex_posPerfect,
    orientedDiagonalSecondVertex_negPerfect, orientedDiagonalSecondVertex_posOpposite,
    orientedDiagonalSecondVertex_negOpposite] <;>
    intro heq <;> obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq <;> rcases hne with hx | hy <;> linarith

/-- Segment representation of `strongLinearDepSet`: `strongLinearDepSet u v x` is the closed line
segment between `(u * x.fst, v * x.fst)` and `(u * x.snd, v * x.snd)`. -/
theorem strongLinearDepSet_eq_segment (u v : ℝ) (x : RealInterval) :
    strongLinearDepSet u v x = segment ℝ (u * x.fst, v * x.fst) (u * x.snd, v * x.snd) := by
  let L : ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.prod (LinearMap.mul ℝ ℝ u) (LinearMap.mul ℝ ℝ v)
  have himg : strongLinearDepSet u v x = L '' (x : Set ℝ) := by
    ext ⟨a, b⟩
    simp only [strongLinearDepSet_def, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe,
      L, LinearMap.prod_apply]
    exact exists_congr fun r ↦ and_congr_right fun _ ↦ eq_comm
  rw [himg, NonemptyInterval.coe_def, ← segment_eq_Icc x.fst_le_snd, linearMap_image_segment]
  rfl

/-- Separation between linear interval dependence and strong linear interval dependence: there
exist intervals `x₁, x₂` whose linear-dependence joint set is nonempty yet `x₁` and `x₂` are not
strongly linearly dependent. -/
theorem exists_linearDep_not_strongLinearDep :
    ∃ x₁ x₂ : RealInterval,
      (linearDepJointSet x₁ x₂).Nonempty ∧ ¬ IsStronglyLinearlyDependent x₁ x₂ := by
  let x₁ : RealInterval := ⟨(1, 2), by norm_num⟩
  let x₂ : RealInterval := ⟨(0, 1), by norm_num⟩
  have hne : (linearDepJointSet x₁ x₂).Nonempty := by
    refine ⟨(x₁.fst, x₂.fst), ?_⟩
    rw [linearDepJointSet_eq_iUnion_oriented, Set.mem_iUnion]
    refine ⟨.posPerfect, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp
  refine ⟨x₁, x₂, hne, ?_⟩
  rintro ⟨u, v, x, hux, hvx⟩
  have h1 : (1 : ℝ) ∈ v • x := by
    rw [hvx]
    exact ⟨by norm_num [x₂], by norm_num [x₂]⟩
  have hv_ne : v ≠ 0 := by
    rintro rfl
    rw [NonemptyInterval.zero_smul] at h1
    have hle : (1 : ℝ) ≤ (0 : RealInterval).snd := h1.2
    norm_num at hle
  have h0 : (0 : ℝ) ∈ v • x := by
    rw [hvx]
    exact ⟨by norm_num [x₂], by norm_num [x₂]⟩
  obtain ⟨r, hr, hvr⟩ := NonemptyInterval.mem_smul_iff.mp h0
  have hr0 : r = 0 := (mul_eq_zero.mp hvr).resolve_left hv_ne
  have h0u : (0 : ℝ) ∈ u • x := by
    rw [← mul_zero u, ← hr0]
    exact NonemptyInterval.smul_mem_smul hr
  rw [hux] at h0u
  have hle : (1 : ℝ) ≤ 0 := h0u.1
  norm_num at hle

/-- Sign characterization of strong linear dependence: the orientation of the diagonal
`strongLinearDepSet u v x` matches `(u • x, v • x)` in the orientation determined by the signs
of `u` and `v`. -/
theorem strongLinearDepSet_orientation_of_signs (u v : ℝ) (x : RealInterval) :
    (0 ≤ u → 0 ≤ v →
      strongLinearDepSet u v x = orientedLinearDepSet .posPerfect (u • x) (v • x)) ∧
    (u ≤ 0 → v ≤ 0 →
      strongLinearDepSet u v x = orientedLinearDepSet .negPerfect (u • x) (v • x)) ∧
    (u ≤ 0 → 0 ≤ v →
      strongLinearDepSet u v x = orientedLinearDepSet .posOpposite (u • x) (v • x)) ∧
    (0 ≤ u → v ≤ 0 →
      strongLinearDepSet u v x = orientedLinearDepSet .negOpposite (u • x) (v • x)) := by
  refine ⟨fun hu hv ↦ ?_, fun hu hv ↦ ?_, fun hu hv ↦ ?_, fun hu hv ↦ ?_⟩
  · rw [strongLinearDepSet_eq_segment, orientedLinearDepSet_eq_segment,
      orientedDiagonalFirstVertex_posPerfect, orientedDiagonalSecondVertex_posPerfect,
      NonemptyInterval.smul_of_nonneg hu, NonemptyInterval.smul_of_nonneg hv]
  · rw [strongLinearDepSet_eq_segment, orientedLinearDepSet_eq_segment,
      orientedDiagonalFirstVertex_negPerfect, orientedDiagonalSecondVertex_negPerfect,
      NonemptyInterval.smul_of_nonpos hu, NonemptyInterval.smul_of_nonpos hv]
  · rw [strongLinearDepSet_eq_segment, orientedLinearDepSet_eq_segment,
      orientedDiagonalFirstVertex_posOpposite, orientedDiagonalSecondVertex_posOpposite,
      NonemptyInterval.smul_of_nonpos hu, NonemptyInterval.smul_of_nonneg hv]
  · rw [strongLinearDepSet_eq_segment, orientedLinearDepSet_eq_segment,
      orientedDiagonalFirstVertex_negOpposite, orientedDiagonalSecondVertex_negOpposite,
      NonemptyInterval.smul_of_nonneg hu, NonemptyInterval.smul_of_nonpos hv]

/-- Strong linear dependence implies linear dependence: the joint set `strongLinearDepSet u v x`
is always contained in `linearDepJointSet (u • x) (v • x)`. -/
theorem strongLinearDepSet_subset_linearDepJointSet (u v : ℝ) (x : RealInterval) :
    strongLinearDepSet u v x ⊆ linearDepJointSet (u • x) (v • x) := by
  obtain ⟨hpp, hnp, hpo, hno⟩ := strongLinearDepSet_orientation_of_signs u v x
  have horient : ∃ o : DiagonalOrientation,
      strongLinearDepSet u v x = orientedLinearDepSet o (u • x) (v • x) := by
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    · exact ⟨.posPerfect, hpp hu hv⟩
    · exact ⟨.negOpposite, hno hu hv⟩
    · exact ⟨.posOpposite, hpo hu hv⟩
    · exact ⟨.negPerfect, hnp hu hv⟩
  obtain ⟨o, ho⟩ := horient
  rw [ho, linearDepJointSet_eq_iUnion_oriented]
  exact Set.subset_iUnion (fun o' : DiagonalOrientation ↦ orientedLinearDepSet o' (u • x) (v • x)) o

/-- Minkowski sum of two planar convex polytopes in `ℂ`: if `A` and `B` are convex polytopes in
`ℂ`, then `minkowskiAdd A B` is a convex polytope with at most
`(A.extremePoints ℝ).ncard + (B.extremePoints ℝ).ncard` extreme points. -/
theorem proposition_minkowski_planar_polytopes {A B : Set ℂ}
    (hA : Convex.IsPolytope A) (hB : Convex.IsPolytope B) :
    Convex.IsPolytope (minkowskiAdd A B) ∧
      (extremePoints ℝ (minkowskiAdd A B)).ncard ≤
        (A.extremePoints ℝ).ncard + (B.extremePoints ℝ).ncard :=
  ⟨hA.add hB, Complex.ncard_extremePoints_add_le hA hB⟩

/-- Minkowski sum of two planar convex polytopes in any `2`-dimensional real inner product space:
if `A` and `B` are convex polytopes, then `minkowskiAdd A B` is a convex polytope with at most
`(A.extremePoints ℝ).ncard + (B.extremePoints ℝ).ncard` extreme points. -/
theorem proposition_minkowski_planar_polytopes_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {A B : Set E}
    (hA : Convex.IsPolytope A) (hB : Convex.IsPolytope B) :
    Convex.IsPolytope (minkowskiAdd A B) ∧
      (extremePoints ℝ (minkowskiAdd A B)).ncard ≤
        (A.extremePoints ℝ).ncard + (B.extremePoints ℝ).ncard := by
  have : Fact (Module.finrank ℝ E = 2) := ⟨hdim⟩
  exact ⟨hA.add hB, Convex.ncard_extremePoints_add_le hA hB⟩

/-- Counterexample: on `x = [0, 1]` and `J = orientedLinearDepSet .negOpposite x x`, `J` is
convex with both marginals equal to `(x : Set ℝ)`, yet `{ p.1 + p.2 | p ∈ J } = {1}` is strictly
contained in `((x + x : RealInterval) : Set ℝ) = [0, 2]`. -/
theorem erratum5_dependent_sum_ne_minkowski :
    let x : RealInterval := ⟨(0, 1), by norm_num⟩
    let J : Set (ℝ × ℝ) := orientedLinearDepSet .negOpposite x x
    Convex ℝ J ∧
      Prod.fst '' J = (x : Set ℝ) ∧
      Prod.snd '' J = (x : Set ℝ) ∧
      { p.1 + p.2 | p ∈ J } ⊂ ((x + x : RealInterval) : Set ℝ) ∧
      (0 : ℝ) ∈ ((x + x : RealInterval) : Set ℝ) ∧
      (0 : ℝ) ∉ { p.1 + p.2 | p ∈ J } := by
  intro x J
  have hconv : Convex ℝ J := convex_orientedLinearDepSet .negOpposite x x
  have hfst : Prod.fst '' J = (x : Set ℝ) := by
    ext u
    simp only [J, orientedLinearDepSet_negOpposite, Set.mem_image, Set.mem_ofPred_eq,
      Set.mem_Icc, SetLike.mem_coe, NonemptyInterval.mem_def]
    constructor
    · rintro ⟨_, ⟨t, ⟨ht0, ht1⟩, rfl⟩, rfl⟩
      exact ⟨by norm_num [x]; linarith, by norm_num [x]; linarith⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨(u, 1 - u), ⟨u, ⟨by norm_num [x] at hu0; exact hu0,
        by norm_num [x] at hu1; exact hu1⟩, by ext <;> norm_num [x]⟩, rfl⟩
  have hsnd : Prod.snd '' J = (x : Set ℝ) := by
    ext v
    simp only [J, orientedLinearDepSet_negOpposite, Set.mem_image, Set.mem_ofPred_eq,
      Set.mem_Icc, SetLike.mem_coe, NonemptyInterval.mem_def]
    constructor
    · rintro ⟨_, ⟨t, ⟨ht0, ht1⟩, rfl⟩, rfl⟩
      exact ⟨by norm_num [x]; linarith, by norm_num [x]; linarith⟩
    · rintro ⟨hv0, hv1⟩
      refine ⟨(1 - v, v), ⟨1 - v, ⟨by norm_num [x] at hv1; linarith,
        by norm_num [x] at hv0; linarith⟩, by ext <;> norm_num [x]⟩, rfl⟩
  have h0_mem : (0 : ℝ) ∈ ((x + x : RealInterval) : Set ℝ) := by
    rw [NonemptyInterval.coe_add, ← zero_add (0 : ℝ)]
    exact Set.add_mem_add ⟨by norm_num [x], by norm_num [x]⟩ ⟨by norm_num [x], by norm_num [x]⟩
  have h0_notMem : (0 : ℝ) ∉ { p.1 + p.2 | p ∈ J } := by
    rintro ⟨p, ⟨t, _, rfl⟩, hp⟩
    have hp1 : (0 + t * (1 - 0)) + (1 - t * (1 - 0)) = (0 : ℝ) := hp
    norm_num at hp1
  have hsub : { p.1 + p.2 | p ∈ J } ⊆ ((x + x : RealInterval) : Set ℝ) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [NonemptyInterval.coe_add]
    exact Set.add_mem_add (hfst ▸ ⟨p, hp, rfl⟩) (hsnd ▸ ⟨p, hp, rfl⟩)
  exact ⟨hconv, hfst, hsnd, ⟨hsub, fun hsup ↦ h0_notMem (hsup h0_mem)⟩, h0_mem, h0_notMem⟩

/-- Repaired sum characterization for non-interactive sets: for any `A, B : Set E`, the image
of addition on `A ×ˢ B` equals `A + B`. -/
theorem erratum5_repaired_noninteractive_sum {E : Type*} [Add E] (A B : Set E) :
    { p.1 + p.2 | p ∈ A ×ˢ B } = A + B := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_prod, Prod.exists, Set.mem_add]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- Repaired sum characterization for oriented interval diagonals: for any `o : DiagonalOrientation`
and `x y : RealInterval`, `{ p.1 + p.2 | p ∈ orientedLinearDepSet o x y }` equals
`((x + y : RealInterval) : Set ℝ)` for `.posPerfect`/`.negPerfect` and
`Set.uIcc (x.fst + y.snd) (x.snd + y.fst)` for `.posOpposite`/`.negOpposite`. -/
theorem erratum5_repaired_oriented_diagonal_sum (o : DiagonalOrientation) (x y : RealInterval) :
    { p.1 + p.2 | p ∈ orientedLinearDepSet o x y } =
      match o with
      | .posPerfect => ((x + y : RealInterval) : Set ℝ)
      | .negPerfect => ((x + y : RealInterval) : Set ℝ)
      | .posOpposite => Set.uIcc (x.fst + y.snd) (x.snd + y.fst)
      | .negOpposite => Set.uIcc (x.fst + y.snd) (x.snd + y.fst) := by
  let S : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  have himg : { p.1 + p.2 | p ∈ orientedLinearDepSet o x y } = S '' orientedLinearDepSet o x y := by
    ext r
    simp [S, eq_comm]
  rw [himg, orientedLinearDepSet_eq_segment, linearMap_image_segment, segment_eq_uIcc]
  cases o <;> simp only [orientedDiagonalFirstVertex_posPerfect,
    orientedDiagonalFirstVertex_negPerfect, orientedDiagonalFirstVertex_posOpposite,
    orientedDiagonalFirstVertex_negOpposite, orientedDiagonalSecondVertex_posPerfect,
    orientedDiagonalSecondVertex_negPerfect, orientedDiagonalSecondVertex_posOpposite,
    orientedDiagonalSecondVertex_negOpposite, S,
    LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  · rw [Set.uIcc_of_le (add_le_add x.fst_le_snd y.fst_le_snd)]
    rfl
  · rw [Set.uIcc_comm, Set.uIcc_of_le (add_le_add x.fst_le_snd y.fst_le_snd)]
    rfl
  · exact Set.uIcc_comm (x.snd + y.fst) (x.fst + y.snd)

end Papers.arxiv_2205_13978
