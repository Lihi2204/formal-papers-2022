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

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# Foundations of the Interval Discrete Fourier Transform

This module formalizes the Section 1.1 and Sections 2.1--2.3 theorems and counterexamples of
Marco de Angelis, *"Exact bounds on the amplitude and phase of the interval discrete Fourier
transform in polynomial time"* (`arXiv:2205.13978`), building on `Papers.arxiv_2205_13978.Defs` in
Lean with standard axioms.

## Main declarations

* **Discrete Fourier transform (Section 1.1)**: `dftCoeff_eq_cos_sub_sin_mul_I`, `dftCoeff_symm`,
  `norm_dftCoeff`, `dftMatrix_isSymm`, `dftMatrix_mul_conjTranspose`,
  `dftMatrix_conjTranspose_mul_self`, `dftMatrix_unitary_mul_conjTranspose`,
  `dftReal_eq_dotProduct`, `dftReal_eq_mulVec`, `dftReal_eq_inner`, `dftReal_eq_inner_real_left`,
  `dftReal_eq_trig`, `re_dftReal`, `im_dftReal`, `dftReal_neg_harmonic`, `dftReal_eq_zmod_dft`.
* **Intervals, united extensions, and singleton-limit counterexample (Section 2.1)**:
  `unitedSet_eq_image`, `unitedSet_boxSet_eq_unitedExtensionBox`, `subset_boxSet_unitedBoxRange`,
  `unitedBoxRange_min`, `observation_united_inclusion`, `observation_united_inclusion_box`,
  `isVerified_rigorous`, `isVerified_refl`, `isVerified_encloses_unitedSet`,
  `erratum1CounterexampleMap`, `erratum1CounterexampleMap_def`, `fst_erratum1CounterexampleMap`,
  `snd_erratum1CounterexampleMap`, `erratum1_singleton_limit_not_inclusion_monotonic`,
  `erratum1_intervalMap_singleton_limit_not_inclusion_monotonic`,
  `erratum1_repaired_conservatism_of_mem_pure`, `erratum1_repaired_conservatism_of_tendsto_pure`.
* **Interval arithmetic, conservatism, and dependency (Sections 2.2--2.3)**:
  `observation_binary_op_range`, `observation_interval_ext_inclusion_monotonic`,
  `theorem_fundamental_conservatism`, `observation_dependency_problem`,
  `dependency_problem_strict_witness`, `observation_repeated_vars_optimal`.

## Source correspondence

* Section 1.1 (Discrete Fourier transform and Fourier matrix): trigonometric, symmetry, unit-circle,
  orthogonality, unitarity, inner-product, conjugate-symmetry, and `ZMod.dft` identities for
  `dftCoeff`, `dftMatrix`, and `dftReal`.
* Section 2.1 (Intervals, united extension, and inclusion monotonicity): image and box-range
  properties of `UnitedSet` and `unitedBoxRange`, verified outward-rounding enclosure
  (`isVerified_rigorous`, `isVerified_refl`, `isVerified_encloses_unitedSet`), and the
  Section 2.1 singleton-limit counterexample and repaired inclusion-monotonic conservatism
  theorems.
* Section 2.2 (Interval arithmetic): `observation_binary_op_range`.
* Section 2.3 (Interval extensions, conservatism, dependency problem, and repeated variables):
  `observation_interval_ext_inclusion_monotonic`, `theorem_fundamental_conservatism`,
  `observation_dependency_problem`, `dependency_problem_strict_witness`, and
  `observation_repeated_vars_optimal`.

## Formalization notes

1. **Singleton limit vs. inclusion monotonicity (Section 2.1, Proposition 2.11)**: The
   statement that the singleton limit `lim_{X -> pure x} F(X) = F(pure x)` for all `x` in `X`
   implies inclusion monotonicity fails for `F([a, b]) = [a + (b - a)^2, b + (b - a)^2]`, both
   as a scalar map `IntervalBox 1 → RealInterval` and as an `IntervalMap 1 1`. Inclusion
   monotonicity must be assumed directly (`erratum1_repaired_conservatism_of_tendsto_pure`).
-/

@[expose] public section

open Set Filter Topology Matrix
open scoped Pointwise InnerProductSpace

namespace Papers.arxiv_2205_13978

/-! ### Section 1.1: Discrete Fourier transform and Fourier matrix -/

/-- Trigonometric form `w_{hn} = cos(2π h n / N) - i sin(2π h n / N)` of `dftCoeff`. -/
theorem dftCoeff_eq_cos_sub_sin_mul_I (N h n : ℕ) :
    dftCoeff N h n =
      ↑(Real.cos (2 * Real.pi * (h : ℝ) * (n : ℝ) / (N : ℝ))) -
        ↑(Real.sin (2 * Real.pi * (h : ℝ) * (n : ℝ) / (N : ℝ))) * Complex.I := by
  rw [dftCoeff_def]
  have harg :
      -Complex.I * (2 * Real.pi * (h : ℝ) * (n : ℝ) / (N : ℝ)) =
        ↑(-(2 * Real.pi * (h : ℝ) * (n : ℝ) / (N : ℝ))) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Symmetry `w_{hn} = w_{nh}` of the discrete Fourier transform kernel. -/
theorem dftCoeff_symm (N h n : ℕ) : dftCoeff N h n = dftCoeff N n h := by
  simp only [dftCoeff_def]
  ring_nf

/-- Every Fourier coefficient `w_{hn}` lies on the unit circle (`‖w_{hn}‖ = 1`). -/
theorem norm_dftCoeff (N h n : ℕ) : ‖dftCoeff N h n‖ = 1 := by
  have hexp :
      -Complex.I * (2 * Real.pi * (h : ℝ) * (n : ℝ) / (N : ℝ)) =
        ↑(-(2 * Real.pi * (h : ℝ) * (n : ℝ) / (N : ℝ))) * Complex.I := by
    push_cast
    ring
  rw [dftCoeff_def, hexp, Complex.norm_exp_ofReal_mul_I]

private lemma star_dftCoeff (N h n : ℕ) :
    star (dftCoeff N h n) =
      Complex.exp (Complex.I * (2 * Real.pi * (h : ℝ) * (n : ℝ) / (N : ℝ))) := by
  rw [dftCoeff_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
  ring

private lemma dftCoeff_neg_left (N : ℕ) (h : Fin N) (n : ℕ) :
    dftCoeff N (-h : Fin N) n = star (dftCoeff N h n) := by
  rcases N with _ | N
  · exact Fin.elim0 h
  · rcases eq_or_ne h.val 0 with hz | hnz
    · have h0 : h = 0 := Fin.ext hz
      subst h0
      simp
    · have hpos : 0 < h.val := Nat.pos_of_ne_zero hnz
      have hval : ((-h : Fin (N + 1)) : ℕ) = N + 1 - h.val := by
        rw [Fin.val_neg' h, Nat.mod_eq_of_lt (Nat.sub_lt (Nat.succ_pos N) hpos)]
      rw [dftCoeff_def, star_dftCoeff, hval,
        ← one_mul (Complex.exp (Complex.I * (2 * Real.pi * (h : ℝ) * (n : ℝ) / ((N + 1 : ℕ) : ℝ)))),
        ← Complex.exp_int_mul_two_pi_mul_I (-(n : ℤ)), ← Complex.exp_add]
      congr 1
      rw [Nat.cast_sub h.isLt.le]
      have hNne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      push_cast
      field_simp
      ring

/-- The `N × N` discrete Fourier transform matrix is symmetric (`Wᵀ = W`). -/
theorem dftMatrix_isSymm (N : ℕ) : (dftMatrix N).IsSymm := by
  ext h n
  simp [dftCoeff_symm]

private lemma dftCoeff_mul_star_eq_stdAddChar {N : ℕ} [NeZero N] (h k n : Fin N) :
    dftCoeff N h n * star (dftCoeff N k n) =
      ZMod.stdAddChar ((((k : ℤ) - (h : ℤ)) : ZMod N) * (n : ZMod N)) := by
  rw [dftCoeff_def, star_dftCoeff, ← Complex.exp_add]
  have hcast :
      ((((k : ℤ) - (h : ℤ)) : ZMod N) * (n : ZMod N)) =
        ((((k : ℤ) - (h : ℤ)) * (n : ℤ) : ℤ) : ZMod N) := by
    push_cast
    rfl
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Row orthogonality of the discrete Fourier transform matrix: `W * Wᴴ = N • I`. -/
theorem dftMatrix_mul_conjTranspose (N : ℕ) :
    dftMatrix N * (dftMatrix N)ᴴ = (N : ℂ) • 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext h
    exact Fin.elim0 h
  · have : NeZero N := ⟨hN.ne'⟩
    ext h k
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [Matrix.conjTranspose_apply, dftMatrix_apply, dftCoeff_mul_star_eq_stdAddChar]
    let e : Fin N ≃ ZMod N :=
      { toFun := fun n ↦ (n : ZMod N)
        invFun := fun z ↦ ⟨z.val, ZMod.val_lt z⟩
        left_inv := fun n ↦ Fin.ext (ZMod.val_natCast_of_lt n.isLt)
        right_inv := fun z ↦ ZMod.natCast_zmod_val z }
    have hsum :
        ∑ n : Fin N, ZMod.stdAddChar ((((k : ℤ) - (h : ℤ)) : ZMod N) * (n : ZMod N)) =
          ∑ z : ZMod N, ZMod.stdAddChar ((((k : ℤ) - (h : ℤ)) : ZMod N) * z) :=
      Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    rw [hsum]
    set t : ZMod N := (((k : ℤ) - (h : ℤ)) : ZMod N)
    have ht_zero : t = 0 ↔ h = k := by
      have hsub : t = (k.val : ZMod N) - (h.val : ZMod N) := by
        simp [t]
      rw [hsub, sub_eq_zero]
      constructor
      · intro heq
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt k.isLt, ZMod.val_natCast_of_lt h.isLt] at hv
        exact Fin.ext hv.symm
      · rintro rfl
        rfl
    by_cases ht : t = 0
    · have hhk : h = k := ht_zero.mp ht
      simp [ht, hhk]
    · have hhk : h ≠ k := mt ht_zero.mpr ht
      have hsum0 : ∑ z : ZMod N, ZMod.stdAddChar (t * z) = 0 :=
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N ht)
      rw [hsum0]
      simp [hhk]

/-- Column orthogonality of the discrete Fourier transform matrix: `Wᴴ * W = N • I`. -/
theorem dftMatrix_conjTranspose_mul_self (N : ℕ) :
    (dftMatrix N)ᴴ * dftMatrix N = (N : ℂ) • 1 := by
  have hmul : ∀ h k : Fin N,
      ((dftMatrix N)ᴴ * dftMatrix N) h k = (dftMatrix N * (dftMatrix N)ᴴ) k h := by
    intro h k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dftMatrix_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_comm, dftCoeff_symm N n h, dftCoeff_symm N n k]
  ext h k
  rw [hmul h k, dftMatrix_mul_conjTranspose N]
  simp [Matrix.one_apply, eq_comm]

/-- Unitarity of the normalized discrete Fourier transform matrix `U = (1 / √N) • W` for
`N ≠ 0`: `U * Uᴴ = 1`. -/
theorem dftMatrix_unitary_mul_conjTranspose (N : ℕ) (hN : N ≠ 0) :
    let U : Matrix (Fin N) (Fin N) ℂ := ((1 / Real.sqrt N : ℝ) : ℂ) • dftMatrix N
    U * Uᴴ = 1 := by
  intro U
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hsq : (((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) = (N : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    push_cast
    exact one_div (N : ℂ)
  rw [show U * Uᴴ = (((1 / Real.sqrt N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ)) •
      (dftMatrix N * (dftMatrix N)ᴴ) by
    dsimp only [U]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]]
  rw [hsq, dftMatrix_mul_conjTranspose N, smul_smul, inv_mul_cancel₀ hN_ne, one_smul]

/-- Dot-product form `f_h(x) = x ⬝ᵥ w_h` of the discrete Fourier transform. -/
theorem dftReal_eq_dotProduct {N : ℕ} (h : Fin N) (x : Fin N → ℝ) :
    dftReal h x = dotProduct (fun n ↦ (x n : ℂ)) (dftRow N h) := by
  rw [dftReal_def]
  rfl

/-- Matrix-vector form `f_h(x) = (W *ᵥ x)_h` of the discrete Fourier transform. -/
theorem dftReal_eq_mulVec {N : ℕ} (h : Fin N) (x : Fin N → ℝ) :
    dftReal h x = (dftMatrix N *ᵥ fun n ↦ (x n : ℂ)) h := by
  simp [Matrix.mulVec, dotProduct, dftReal_def, mul_comm]

/-- Euclidean inner-product form `f_h(x) = ⟪conj w_h, x⟫_ℂ` in `EuclideanSpace ℂ (Fin N)`. -/
theorem dftReal_eq_inner {N : ℕ} (h : Fin N) (x : Fin N → ℝ) :
    dftReal h x = @inner ℂ (EuclideanSpace ℂ (Fin N)) _
      (WithLp.toLp 2 (fun n ↦ star (dftRow N h n)))
      (WithLp.toLp 2 (fun n ↦ (x n : ℂ))) := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp [dftReal_eq_dotProduct, dotProduct]

/-- Euclidean inner-product form `f_h(x) = ⟪x, w_h⟫_ℂ` in `EuclideanSpace ℂ (Fin N)`. -/
theorem dftReal_eq_inner_real_left {N : ℕ} (h : Fin N) (x : Fin N → ℝ) :
    dftReal h x = @inner ℂ (EuclideanSpace ℂ (Fin N)) _
      (WithLp.toLp 2 (fun n ↦ (x n : ℂ)))
      (WithLp.toLp 2 (dftRow N h)) := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  simp [dftReal_eq_dotProduct, dotProduct]

/-- Trigonometric form `f_h(x) = ∑_{n=0}^{N-1} x_n (cos(2π h n / N) - i sin(2π h n / N))`. -/
theorem dftReal_eq_trig {N : ℕ} (h : Fin N) (x : Fin N → ℝ) :
    dftReal h x = ∑ n : Fin N, (x n : ℂ) *
      (↑(Real.cos (2 * Real.pi * (h : ℝ) * (n : ℝ) / (N : ℝ))) -
        ↑(Real.sin (2 * Real.pi * (h : ℝ) * (n : ℝ) / (N : ℝ))) * Complex.I) := by
  rw [dftReal_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [dftCoeff_eq_cos_sub_sin_mul_I]

/-- Real part `Re(f_h(x)) = ∑_{n=0}^{N-1} x_n cos(2π h n / N)` of the discrete Fourier
transform of a real signal. -/
theorem re_dftReal {N : ℕ} (h : Fin N) (x : Fin N → ℝ) :
    (dftReal h x).re =
      ∑ n : Fin N, x n * Real.cos (2 * Real.pi * (h : ℝ) * (n : ℝ) / (N : ℝ)) := by
  rw [dftReal_eq_trig, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Imaginary part `Im(f_h(x)) = -∑_{n=0}^{N-1} x_n sin(2π h n / N)` of the discrete Fourier
transform of a real signal. -/
theorem im_dftReal {N : ℕ} (h : Fin N) (x : Fin N → ℝ) :
    (dftReal h x).im =
      -∑ n : Fin N, x n * Real.sin (2 * Real.pi * (h : ℝ) * (n : ℝ) / (N : ℝ)) := by
  rw [dftReal_eq_trig, Complex.im_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Conjugate symmetry `f_{-h}(x) = conj (f_h(x))` of the discrete Fourier transform for real
signals, reducing upper harmonics `h > N / 2` to conjugates of `N - h ≤ N / 2`. -/
theorem dftReal_neg_harmonic {N : ℕ} (h : Fin N) (x : Fin N → ℝ) :
    dftReal (-h) x = star (dftReal h x) := by
  simp only [dftReal_def, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Complex.star_def, dftCoeff_neg_left N h n]

/-- Equivalence between `dftReal` and Mathlib's cyclic discrete Fourier transform `ZMod.dft`. -/
theorem dftReal_eq_zmod_dft {N : ℕ} [NeZero N] (h : Fin N) (x : Fin N → ℝ) :
    dftReal h x =
      ZMod.dft (fun k : ZMod N ↦ (x ⟨k.val, ZMod.val_lt k⟩ : ℂ)) (h : ZMod N) := by
  rw [ZMod.dft_apply, dftReal_def]
  let e : Fin N ≃ ZMod N :=
    { toFun := fun n ↦ (n : ZMod N)
      invFun := fun z ↦ ⟨z.val, ZMod.val_lt z⟩
      left_inv := fun n ↦ Fin.ext (ZMod.val_natCast_of_lt n.isLt)
      right_inv := fun z ↦ ZMod.natCast_zmod_val z }
  symm
  refine Fintype.sum_equiv e.symm _ _ fun z ↦ ?_
  simp only [smul_eq_mul]
  rw [mul_comm (ZMod.stdAddChar (-(z * (h : ZMod N)))) (x ⟨z.val, ZMod.val_lt z⟩ : ℂ)]
  congr 1
  let n : Fin N := e.symm z
  have hz : (n : ZMod N) = z := e.right_inv z
  let j : ℤ := -((h : ℤ) * (n : ℤ))
  have harg : -(z * (h : ZMod N)) = (j : ZMod N) := by
    rw [← hz]
    simp only [j]
    push_cast
    ring
  rw [harg, ZMod.stdAddChar_coe j, dftCoeff_def]
  congr 1
  simp only [j]
  push_cast
  ring

/-! ### Section 2.1: Intervals, united extensions, and singleton-limit counterexample -/

/-- On any subset `A`, `UnitedSet f A` coincides with the direct image `f '' A`. -/
theorem unitedSet_eq_image {n : ℕ} {β : Type*} (f : (Fin n → ℝ) → β) (A : Set (Fin n → ℝ)) :
    UnitedSet f A = f '' A :=
  NonemptyInterval.unitedExtensionSet_eq_image f A

/-- On a compact box `X`, `UnitedSet f (boxSet X)` specializes definitionally to
`NonemptyInterval.unitedExtensionBox f X`. -/
theorem unitedSet_boxSet_eq_unitedExtensionBox {n : ℕ} {β : Type*} (f : (Fin n → ℝ) → β)
    (X : IntervalBox n) :
    UnitedSet f (NonemptyInterval.boxSet X) = NonemptyInterval.unitedExtensionBox f X :=
  rfl

/-- Every nonempty bounded set `Y ⊆ Fin m → ℝ` is contained in its united box
`unitedBoxRange Y hne hbdd`. -/
theorem subset_boxSet_unitedBoxRange {m : ℕ} (Y : Set (Fin m → ℝ))
    (hne : Y.Nonempty) (hbdd : Bornology.IsBounded Y) :
    Y ⊆ NonemptyInterval.boxSet (unitedBoxRange Y hne hbdd) := by
  intro y hy j
  exact NonemptyInterval.subset_intervalRange _ (hne.image _)
    ((LipschitzWith.mk_one fun u v ↦ norm_le_pi_norm (u - v) j).isBounded_image hbdd)
    ⟨y, hy, rfl⟩

/-- `unitedBoxRange Y hne hbdd` is the tightest `IntervalBox m` containing `Y`. -/
theorem unitedBoxRange_min {m : ℕ} (Y : Set (Fin m → ℝ))
    (hne : Y.Nonempty) (hbdd : Bornology.IsBounded Y) (B : IntervalBox m)
    (hB : Y ⊆ NonemptyInterval.boxSet B) :
    ∀ j, unitedBoxRange Y hne hbdd j ≤ B j := by
  intro j
  refine NonemptyInterval.intervalRange_min _ (hne.image _)
    ((LipschitzWith.mk_one fun u v ↦ norm_le_pi_norm (u - v) j).isBounded_image hbdd) (B j) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hB hy j

/-- Inclusion monotonicity of the united extension on general sets (`A' ⊆ A → F(A') ⊆ F(A)`). -/
theorem observation_united_inclusion {n : ℕ} {β : Type*} (f : (Fin n → ℝ) → β)
    {A' A : Set (Fin n → ℝ)} (h : A' ⊆ A) :
    UnitedSet f A' ⊆ UnitedSet f A :=
  NonemptyInterval.unitedExtensionSet_mono f h

/-- Inclusion monotonicity of the united extension on interval boxes
(`(∀ i, X' i ≤ X i) → F(X') ⊆ F(X)`). -/
theorem observation_united_inclusion_box {n : ℕ} {β : Type*} (f : (Fin n → ℝ) → β)
    {X' X : IntervalBox n} (h : ∀ i, X' i ≤ X i) :
    NonemptyInterval.unitedExtensionBox f X' ⊆ NonemptyInterval.unitedExtensionBox f X :=
  NonemptyInterval.unitedExtensionSet_mono f (NonemptyInterval.boxSet_mono h)

/-- A verified interval map `F` is rigorous (inclusion monotonic). -/
theorem isVerified_rigorous {n m : ℕ} {F_exact F : IntervalMap n m}
    (h : IsVerified F_exact F) : IsRigorous F :=
  h.1

/-- Every rigorous interval map `F` is verified relative to itself. -/
theorem isVerified_refl {n m : ℕ} (F : IntervalMap n m) (h : IsRigorous F) :
    IsVerified F F :=
  ⟨h, fun _ _ ↦ le_rfl⟩

/-- If `F` is verified relative to an exact enclosure `F_exact` of `f`, then `F X` encloses the
united extension `UnitedSet f X` on every input box `X`. -/
theorem isVerified_encloses_unitedSet {n m : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {F_exact F : IntervalMap n m} (hv : IsVerified F_exact F)
    (hF : ∀ X : IntervalBox n, ∀ x ∈ NonemptyInterval.boxSet X, ∀ j : Fin m,
      f x j ∈ F_exact X j)
    (X : IntervalBox n) :
    UnitedSet f (NonemptyInterval.boxSet X) ⊆ NonemptyInterval.boxSet (F X) := by
  rw [unitedSet_eq_image]
  rintro _ ⟨x, hx, rfl⟩ j
  exact NonemptyInterval.coe_subset_coe.mpr (hv.2 X j) (hF X x hx j)

/-- Counterexample map `F([a, b]) = [a + (b - a)^2, b + (b - a)^2]` showing that continuity at
degenerate singleton intervals does not imply inclusion monotonicity. -/
def erratum1CounterexampleMap (I : RealInterval) : RealInterval :=
  ⟨(I.fst + (I.snd - I.fst) ^ 2, I.snd + (I.snd - I.fst) ^ 2),
    add_le_add_left I.fst_le_snd ((I.snd - I.fst) ^ 2)⟩

/-- Definitional characterization of `erratum1CounterexampleMap`. -/
theorem erratum1CounterexampleMap_def (I : RealInterval) :
    erratum1CounterexampleMap I =
      ⟨(I.fst + (I.snd - I.fst) ^ 2, I.snd + (I.snd - I.fst) ^ 2),
        add_le_add_left I.fst_le_snd ((I.snd - I.fst) ^ 2)⟩ := rfl

@[simp]
theorem fst_erratum1CounterexampleMap (I : RealInterval) :
    (erratum1CounterexampleMap I).fst = I.fst + (I.snd - I.fst) ^ 2 := rfl

@[simp]
theorem snd_erratum1CounterexampleMap (I : RealInterval) :
    (erratum1CounterexampleMap I).snd = I.snd + (I.snd - I.fst) ^ 2 := rfl

/-- Counterexample: `erratum1CounterexampleMap` is continuous on `RealInterval` and satisfies
`F(pure x) = pure x` and `Tendsto F (nhds (pure x)) (nhds (pure x))` for every `x : ℝ`, yet
`fun X : IntervalBox 1 ↦ erratum1CounterexampleMap (X 0)` fails inclusion monotonicity. -/
theorem erratum1_singleton_limit_not_inclusion_monotonic :
    Continuous erratum1CounterexampleMap ∧
      (∀ x : ℝ, erratum1CounterexampleMap (NonemptyInterval.pure x) =
        NonemptyInterval.pure x ∧
        Tendsto erratum1CounterexampleMap (nhds (NonemptyInterval.pure x))
          (nhds (NonemptyInterval.pure x))) ∧
      ¬ NonemptyInterval.IsInclusionMonotonic₁
        (fun X : IntervalBox 1 ↦ erratum1CounterexampleMap (X 0)) := by
  have hcont : Continuous erratum1CounterexampleMap := by
    refine _root_.continuous_induced_rng.2 ?_
    change Continuous fun I : RealInterval ↦
      (I.fst + (I.snd - I.fst) ^ 2, I.snd + (I.snd - I.fst) ^ 2)
    exact (NonemptyInterval.continuous_fst.add
      ((NonemptyInterval.continuous_snd.sub NonemptyInterval.continuous_fst).pow 2)).prodMk
      (NonemptyInterval.continuous_snd.add
        ((NonemptyInterval.continuous_snd.sub NonemptyInterval.continuous_fst).pow 2))
  refine ⟨hcont, fun x ↦ ?_, ?_⟩
  · have hpure : erratum1CounterexampleMap (NonemptyInterval.pure x) =
        NonemptyInterval.pure x := by
      ext <;> simp
    exact ⟨hpure, by simpa [hpure] using hcont.tendsto (NonemptyInterval.pure x)⟩
  · intro hmono
    let X' : IntervalBox 1 := fun _ ↦ NonemptyInterval.pure 0
    let X : IntervalBox 1 := fun _ ↦ ⟨(0, 1), by norm_num⟩
    have hsub : ∀ i : Fin 1, X' i ≤ X i := by
      intro i
      rw [NonemptyInterval.le_def]
      norm_num [X', X]
    have hle := hmono X' X hsub
    rw [NonemptyInterval.le_def] at hle
    norm_num [X', X] at hle

/-- Box-valued (`IntervalMap 1 1`) counterpart of
`erratum1_singleton_limit_not_inclusion_monotonic`: `F X _ = erratum1CounterexampleMap (X 0)`
satisfies the singleton limit `F (pure x) = pure x` and `Tendsto F (nhds (pure x)) (nhds (pure x))`
for every `x : ℝ`, yet fails `IsInclusionMonotonic F`. -/
theorem erratum1_intervalMap_singleton_limit_not_inclusion_monotonic :
    let F : IntervalMap 1 1 := fun X _ ↦ erratum1CounterexampleMap (X 0)
    (∀ x : ℝ,
      F (fun _ ↦ NonemptyInterval.pure x) = (fun _ ↦ NonemptyInterval.pure x) ∧
      Tendsto F (nhds (fun _ ↦ NonemptyInterval.pure x))
        (nhds (fun _ ↦ NonemptyInterval.pure x))) ∧
    ¬ IsInclusionMonotonic F := by
  intro F
  have hsing := erratum1_singleton_limit_not_inclusion_monotonic
  refine ⟨fun x ↦ ?_, fun hmono ↦ hsing.2.2 fun X' X hsub ↦ ?_⟩
  · have hx := hsing.2.1 x
    refine ⟨funext fun _ ↦ hx.1, ?_⟩
    exact tendsto_pi_nhds.mpr fun _ ↦ hx.2.comp (continuous_apply 0).continuousAt
  · exact hmono X' X hsub 0

/-- Repaired conservatism from singleton membership and inclusion monotonicity:
if `F` is inclusion monotonic and `f x ∈ F (fun i ↦ pure (x i))` for all `x ∈ X`, then
`unitedExtensionBox f X ⊆ F X`. -/
theorem erratum1_repaired_conservatism_of_mem_pure {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (F : IntervalBox n → RealInterval) (X : IntervalBox n)
    (hmono : NonemptyInterval.IsInclusionMonotonic₁ F)
    (hpure : ∀ x ∈ NonemptyInterval.boxSet X, f x ∈ F (fun i ↦ NonemptyInterval.pure (x i))) :
    NonemptyInterval.unitedExtensionBox f X ⊆ (F X : Set ℝ) := by
  intro y hy
  rw [NonemptyInterval.unitedExtensionBox_eq_image] at hy
  rcases hy with ⟨x, hx, rfl⟩
  have hsub : ∀ i, NonemptyInterval.pure (x i) ≤ X i := by
    intro i
    rw [← NonemptyInterval.coe_subset_coe, NonemptyInterval.coe_pure, Set.singleton_subset_iff]
    exact hx i
  exact NonemptyInterval.coe_subset_coe.mpr (hmono _ X hsub) (hpure x hx)

/-- Repaired conservatism from singleton limit and inclusion monotonicity:
if `F` is inclusion monotonic and `Tendsto F (nhds (fun i ↦ pure (x i))) (nhds (pure (f x)))`
for every `x ∈ X`, then `unitedExtensionBox f X ⊆ F X`. -/
theorem erratum1_repaired_conservatism_of_tendsto_pure {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (F : IntervalBox n → RealInterval) (X : IntervalBox n)
    (hmono : NonemptyInterval.IsInclusionMonotonic₁ F)
    (htend : ∀ x ∈ NonemptyInterval.boxSet X,
      Tendsto F (nhds (fun i ↦ NonemptyInterval.pure (x i)))
        (nhds (NonemptyInterval.pure (f x)))) :
    NonemptyInterval.unitedExtensionBox f X ⊆ (F X : Set ℝ) := by
  refine erratum1_repaired_conservatism_of_mem_pure f F X hmono fun x hx ↦ ?_
  have heq : F (fun i ↦ NonemptyInterval.pure (x i)) = NonemptyInterval.pure (f x) :=
    eq_of_forall_dist_le fun ε hε ↦
      (Metric.tendsto_nhds.mp (htend x hx) ε hε).self_of_nhds.le
  rw [heq]
  exact NonemptyInterval.mem_pure.mpr rfl

/-! ### Sections 2.2 and 2.3: Interval arithmetic, conservatism, and dependency -/

private lemma mem_boxSet_iff {n : ℕ} (x : Fin n → ℝ) (X : IntervalBox n) :
    x ∈ NonemptyInterval.boxSet X ↔ ∀ i, x i ∈ X i := Iff.rfl

private lemma unitedSet_pair_eq_image2 (g : ℝ → ℝ → ℝ) (a b : RealInterval) :
    UnitedSet (fun x : Fin 2 → ℝ ↦ g (x 0) (x 1)) (NonemptyInterval.boxSet ![a, b]) =
      Set.image2 g (a : Set ℝ) (b : Set ℝ) := by
  rw [unitedSet_eq_image]
  ext z
  simp only [Set.mem_image, mem_boxSet_iff, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_image2, SetLike.mem_coe]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨x 0, hx0, x 1, hx1, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨![u, v], ⟨hu, hv⟩, rfl⟩

private lemma intervalRange_eq_of_coe_eq (I : RealInterval) (S : Set ℝ)
    (h : (I : Set ℝ) = S) (hne : S.Nonempty) (hbdd : Bornology.IsBounded S) :
    NonemptyInterval.intervalRange S hne hbdd = I :=
  le_antisymm (NonemptyInterval.intervalRange_min S hne hbdd I h.ge)
    (NonemptyInterval.coe_subset_coe.mp (h ▸ NonemptyInterval.subset_intervalRange S hne hbdd))

/-- Exact united-set `intervalRange` characterizations for binary interval `+`, `-`, `*`, `/`. -/
theorem observation_binary_op_range (a b : RealInterval) :
    (∃ (hne : (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 + x 1)
        (NonemptyInterval.boxSet ![a, b])).Nonempty)
      (hbdd : Bornology.IsBounded (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 + x 1)
        (NonemptyInterval.boxSet ![a, b]))),
      NonemptyInterval.intervalRange
        (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 + x 1) (NonemptyInterval.boxSet ![a, b]))
        hne hbdd = a + b) ∧
    (∃ (hne : (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 - x 1)
        (NonemptyInterval.boxSet ![a, b])).Nonempty)
      (hbdd : Bornology.IsBounded (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 - x 1)
        (NonemptyInterval.boxSet ![a, b]))),
      NonemptyInterval.intervalRange
        (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 - x 1) (NonemptyInterval.boxSet ![a, b]))
        hne hbdd = a - b) ∧
    (∃ (hne : (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 * x 1)
        (NonemptyInterval.boxSet ![a, b])).Nonempty)
      (hbdd : Bornology.IsBounded (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 * x 1)
        (NonemptyInterval.boxSet ![a, b]))),
      NonemptyInterval.intervalRange
        (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 * x 1) (NonemptyInterval.boxSet ![a, b]))
        hne hbdd = a * b) ∧
    (∀ hb : (0 : ℝ) ∉ b,
      ∃ (hne : (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 / x 1)
          (NonemptyInterval.boxSet ![a, b])).Nonempty)
        (hbdd : Bornology.IsBounded (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 / x 1)
          (NonemptyInterval.boxSet ![a, b]))),
        NonemptyInterval.intervalRange
          (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 / x 1) (NonemptyInterval.boxSet ![a, b]))
          hne hbdd = NonemptyInterval.divOfNotMemZero a b hb) := by
  have ha : a.fst ∈ (a : Set ℝ) := left_mem_Icc.mpr a.fst_le_snd
  have hb1 : b.fst ∈ (b : Set ℝ) := left_mem_Icc.mpr b.fst_le_snd
  have hb2 : b.snd ∈ (b : Set ℝ) := right_mem_Icc.mpr b.fst_le_snd
  refine ⟨?_, ?_, ?_, fun hb ↦ ?_⟩
  · have hcoe : ((a + b : RealInterval) : Set ℝ) =
        UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 + x 1) (NonemptyInterval.boxSet ![a, b]) := by
      rw [unitedSet_pair_eq_image2, NonemptyInterval.coe_add]
      rfl
    have hne : (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 + x 1)
        (NonemptyInterval.boxSet ![a, b])).Nonempty :=
      hcoe ▸ (NonemptyInterval.coe_add a b ▸ Set.add_mem_add ha hb1) |> fun h ↦ ⟨_, h⟩
    have hbdd : Bornology.IsBounded (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 + x 1)
        (NonemptyInterval.boxSet ![a, b])) :=
      hcoe ▸ (NonemptyInterval.coe_def (a + b) ▸ Metric.isBounded_Icc _ _)
    exact ⟨hne, hbdd, intervalRange_eq_of_coe_eq (a + b) _ hcoe hne hbdd⟩
  · have hcoe : ((a - b : RealInterval) : Set ℝ) =
        UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 - x 1) (NonemptyInterval.boxSet ![a, b]) := by
      rw [unitedSet_pair_eq_image2, NonemptyInterval.coe_sub]
      rfl
    have hne : (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 - x 1)
        (NonemptyInterval.boxSet ![a, b])).Nonempty :=
      hcoe ▸ (NonemptyInterval.coe_sub a b ▸ Set.sub_mem_sub ha hb2) |> fun h ↦ ⟨_, h⟩
    have hbdd : Bornology.IsBounded (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 - x 1)
        (NonemptyInterval.boxSet ![a, b])) :=
      hcoe ▸ (NonemptyInterval.coe_def (a - b) ▸ Metric.isBounded_Icc _ _)
    exact ⟨hne, hbdd, intervalRange_eq_of_coe_eq (a - b) _ hcoe hne hbdd⟩
  · have hcoe : ((a * b : RealInterval) : Set ℝ) =
        UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 * x 1) (NonemptyInterval.boxSet ![a, b]) := by
      rw [unitedSet_pair_eq_image2, NonemptyInterval.coe_mul]
      rfl
    have hne : (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 * x 1)
        (NonemptyInterval.boxSet ![a, b])).Nonempty :=
      hcoe ▸ ⟨a.fst * b.fst, NonemptyInterval.mem_mul_of_mem ha hb1⟩
    have hbdd : Bornology.IsBounded (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 * x 1)
        (NonemptyInterval.boxSet ![a, b])) :=
      hcoe ▸ (NonemptyInterval.coe_def (a * b) ▸ Metric.isBounded_Icc _ _)
    exact ⟨hne, hbdd, intervalRange_eq_of_coe_eq (a * b) _ hcoe hne hbdd⟩
  · have hcoe : ((NonemptyInterval.divOfNotMemZero a b hb : RealInterval) : Set ℝ) =
        UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 / x 1) (NonemptyInterval.boxSet ![a, b]) := by
      rw [unitedSet_pair_eq_image2, NonemptyInterval.coe_divOfNotMemZero]
      rfl
    have hne : (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 / x 1)
        (NonemptyInterval.boxSet ![a, b])).Nonempty :=
      hcoe ▸ ⟨a.fst / b.fst, NonemptyInterval.coe_divOfNotMemZero a b hb ▸
        Set.div_mem_div ha hb1⟩
    have hbdd : Bornology.IsBounded (UnitedSet (fun x : Fin 2 → ℝ ↦ x 0 / x 1)
        (NonemptyInterval.boxSet ![a, b])) :=
      hcoe ▸ (NonemptyInterval.coe_def (NonemptyInterval.divOfNotMemZero a b hb) ▸
        Metric.isBounded_Icc _ _)
    exact ⟨hne, hbdd, intervalRange_eq_of_coe_eq
      (NonemptyInterval.divOfNotMemZero a b hb) _ hcoe hne hbdd⟩

/-- Inclusion monotonicity for syntactic interval arithmetic extensions
`IntervalExpr.evalInterval`. -/
theorem observation_interval_ext_inclusion_monotonic {n : ℕ}
    (e : NonemptyInterval.IntervalExpr n) {X' X : IntervalBox n}
    (hsub : ∀ i, X' i ≤ X i) (hX : e.WellDefinedOn X) :
    e.evalInterval X' (e.wellDefinedOn_mono hsub hX) ≤ e.evalInterval X hX :=
  e.evalInterval_mono hsub hX

/-- Fundamental theorem of interval arithmetic (Moore conservatism): the united set of `e` on `X`
is contained in `e.evalInterval X hX`, and its tight interval range is bounded above by
`e.evalInterval X hX`. -/
theorem theorem_fundamental_conservatism {n : ℕ}
    (e : NonemptyInterval.IntervalExpr n) (X : IntervalBox n) (hX : e.WellDefinedOn X) :
    NonemptyInterval.unitedExtensionBox e.evalReal X ⊆ (e.evalInterval X hX : Set ℝ) ∧
      NonemptyInterval.intervalRange (NonemptyInterval.unitedExtensionBox e.evalReal X)
        (e.unitedExtensionBox_nonempty X) (e.isBounded_unitedExtensionBox X hX) ≤
        e.evalInterval X hX :=
  ⟨e.unitedExtensionBox_subset_evalInterval X hX,
    NonemptyInterval.intervalRange_min _ _ _ _ (e.unitedExtensionBox_subset_evalInterval X hX)⟩

/-- Dependency problem observation: for any two binary arithmetic operations `op₁, op₂` and any
2-box `(x, y)`, the united range of `(x ∘ y) ⋄ x` is enclosed by its interval extension
`(x ∘ y) ⋄ x`. -/
theorem observation_dependency_problem (op₁ op₂ : ArithOp) (X : IntervalBox 2)
    (hX : (op₂.toExpr (op₁.toExpr (.var 0) (.var 1)) (.var 0)).WellDefinedOn X) :
    let e := op₂.toExpr (op₁.toExpr (.var 0) (.var 1)) (.var 0)
    NonemptyInterval.intervalRange (NonemptyInterval.unitedExtensionBox e.evalReal X)
      (e.unitedExtensionBox_nonempty X) (e.isBounded_unitedExtensionBox X hX) ≤
      e.evalInterval X hX :=
  (theorem_fundamental_conservatism
    (op₂.toExpr (op₁.toExpr (.var 0) (.var 1)) (.var 0)) X hX).2

/-- Strict witness of the dependency problem: for `(x + y) - x` on `X = ([0, 1], [0, 1])`, the
united range is `[0, 1]` whereas the interval evaluation is `[-1, 2]`, so the enclosure is
strict and the interval extension is not optimal. -/
theorem dependency_problem_strict_witness :
    let e : NonemptyInterval.IntervalExpr 2 :=
      ArithOp.sub.toExpr (ArithOp.add.toExpr (.var 0) (.var 1)) (.var 0)
    let X : IntervalBox 2 := fun _ ↦ ⟨(0, 1), by norm_num⟩
    ∃ (hX : e.WellDefinedOn X),
      NonemptyInterval.intervalRange (NonemptyInterval.unitedExtensionBox e.evalReal X)
        (e.unitedExtensionBox_nonempty X) (e.isBounded_unitedExtensionBox X hX) <
        e.evalInterval X hX ∧
      ¬ IsOptimalExtension e.evalReal
        (fun Y ↦ by classical exact if hY : e.WellDefinedOn Y then e.evalInterval Y hY else 0)
        X := by
  intro e X
  have hX : e.WellDefinedOn X := ⟨⟨trivial, trivial⟩, trivial⟩
  have hlt : NonemptyInterval.intervalRange (NonemptyInterval.unitedExtensionBox e.evalReal X)
      (e.unitedExtensionBox_nonempty X) (e.isBounded_unitedExtensionBox X hX) <
      e.evalInterval X hX := by
    have hle := (theorem_fundamental_conservatism e X hX).2
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hmem_eval : (-1 : ℝ) ∈ e.evalInterval X hX := by
      have h01 : (0 : ℝ) ∈ (X 0 : Set ℝ) := ⟨by norm_num [X], by norm_num [X]⟩
      have h02 : (0 : ℝ) ∈ (X 1 : Set ℝ) := ⟨by norm_num [X], by norm_num [X]⟩
      have h11 : (1 : ℝ) ∈ (X 0 : Set ℝ) := ⟨by norm_num [X], by norm_num [X]⟩
      have h00 : (0 : ℝ) ∈ ((X 0 + X 1 : RealInterval) : Set ℝ) := by
        have hsum := NonemptyInterval.coe_add (X 0) (X 1) ▸ Set.add_mem_add h01 h02
        rwa [zero_add] at hsum
      have hsub : (0 : ℝ) - 1 ∈ (((X 0 + X 1) - X 0 : RealInterval) : Set ℝ) :=
        NonemptyInterval.coe_sub (X 0 + X 1) (X 0) ▸ Set.sub_mem_sub h00 h11
      rw [SetLike.mem_coe] at hsub
      simpa [e, NonemptyInterval.IntervalExpr.evalInterval_add,
        NonemptyInterval.IntervalExpr.evalInterval_sub,
        NonemptyInterval.IntervalExpr.evalInterval_var] using hsub
    rw [← heq] at hmem_eval
    have hsub : NonemptyInterval.unitedExtensionBox e.evalReal X ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [NonemptyInterval.unitedExtensionBox_eq_image]
      rintro _ ⟨x, hx, rfl⟩
      have hx1 := hx 1
      simp only [NonemptyInterval.mem_def, X] at hx1
      have heval : e.evalReal x = x 1 := by
        change (x 0 + x 1) - x 0 = x 1
        ring
      rw [heval]
      exact hx1
    have hrange_le :
        NonemptyInterval.intervalRange (NonemptyInterval.unitedExtensionBox e.evalReal X)
          (e.unitedExtensionBox_nonempty X) (e.isBounded_unitedExtensionBox X hX) ≤
          (⟨(0, 1), by norm_num⟩ : RealInterval) :=
      NonemptyInterval.intervalRange_min _ _ _ _ hsub
    have hm := NonemptyInterval.coe_subset_coe.mpr hrange_le hmem_eval
    norm_num at hm
  refine ⟨hX, hlt, ?_⟩
  rintro ⟨hne, hbdd, hopt⟩
  have hopt' :
      NonemptyInterval.intervalRange (NonemptyInterval.unitedExtensionBox e.evalReal X)
        (e.unitedExtensionBox_nonempty X) (e.isBounded_unitedExtensionBox X hX) =
        e.evalInterval X hX := by
    dsimp only at hopt
    rwa [dite_eq_left hX] at hopt
  exact hlt.ne hopt'

/-- Optimality of interval extensions without repeated variables (Moore's theorem):
when `e` has no repeated variables and is well-defined on `X`, its interval evaluation equals
the exact united set and is an optimal extension on `X`. -/
theorem observation_repeated_vars_optimal {n : ℕ}
    (e : NonemptyInterval.IntervalExpr n) (X : IntervalBox n) (hX : e.WellDefinedOn X)
    (hnorep : e.NoRepeatedVars) :
    (e.evalInterval X hX : Set ℝ) = NonemptyInterval.unitedExtensionBox e.evalReal X ∧
      NonemptyInterval.intervalRange (NonemptyInterval.unitedExtensionBox e.evalReal X)
        (e.unitedExtensionBox_nonempty X) (e.isBounded_unitedExtensionBox X hX) =
        e.evalInterval X hX ∧
      IsOptimalExtension e.evalReal
        (fun Y ↦ by classical exact if hY : e.WellDefinedOn Y then e.evalInterval Y hY else 0)
        X := by
  refine ⟨e.coe_evalInterval_eq_unitedExtensionBox X hX hnorep,
    e.intervalRange_eq_evalInterval X hX hnorep _ _,
    e.unitedExtensionBox_nonempty X, e.isBounded_unitedExtensionBox X hX, ?_⟩
  dsimp only
  rw [dite_eq_left hX]
  exact e.intervalRange_eq_evalInterval X hX hnorep _ _

end Papers.arxiv_2205_13978
