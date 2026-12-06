module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florio M. Ciaglia, Fabio Di Cosmo, Alberto
   Ibort, Giuseppe Marmo, "Quantum Tomography and Schwinger's Picture of Quantum Mechanics",
   arXiv:2205.00170 (v1), https://arxiv.org/abs/2205.00170, DOI:
   https://doi.org/10.1088/1751-8121/ac7591. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00170.QubitBlochAndPOVMs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Data.ZMod.Pow

/-!
# Prime-Dimension Weyl MUBs, Counterexamples, and Repaired DSF Unitaries

This module formalizes Section 4.3 (lines 625–633, Eqs. (58)–(59)) of Ciaglia, Di Cosmo, Ibort,
and Marmo, *Quantum Tomography and Schwinger's Picture of Quantum Mechanics* (`arXiv:2205.00170v1`),
under standard Lean axioms:

1. **Counterexamples to the unrestricted $XY = \omega YX$ MUB claim (Erratum 5b)**:
   - Non-primitive root of unity (`exists_nonPrimitive_weyl_mub_counterexample`): for $n = 3$ and
     $\omega = 1$, $X = I_3$ and $Y = I_3$ satisfy $XY = \omega YX$, while the standard basis
     is an eigenbasis of $X, Y, XY, XY^2$ that fails `IsMutuallyUnbiased`.
   - Composite dimension (`exists_composite_weyl_mub_counterexample`): for $n = 4$ and the
     primitive $4$-th root $\omega = i$, the cyclic shift $X$ and diagonal unitary
     $Y = \mathrm{diag}(1, -i, -1, i)$ satisfy $XY = i YX$, yet for *any* orthonormal eigenbases
     $B_X$ of $X$ and $B_{XY^2}$ of $XY^2$, mutual unbiasedness fails with squared inner product
     $1/2 \ne 1/4$ (reflecting $\gcd(2, 4) = 2 > 1$).
2. **Repaired prime-dimension Weyl MUB theorem**:
   - `unbiased_of_weyl_pair`: for any prime $p$ and primitive $p$-th root of unity $\zeta$, any two
     unitary operators $A, C \in M_p(\mathbb{C})$ with $AC = \zeta CA$ have mutually unbiased
     orthonormal eigenbases.
   - `weyl_mub_of_commutation` and `isMutuallyUnbiased_of_commutation`: for prime $p$ and primitive
     $p$-th root $\omega$, unitary $X, Y \in M_p(\mathbb{C})$ with $XY = \omega YX$ yield $p + 1$
     mutually unbiased eigenbases for $Y, X, XY, \dots, XY^{p-1}$.
3. **Repaired Dirac–Schwinger–Feynman (DSF) unitaries and explicit Weyl MUBs (Erratum 5c)**:
   - Unscaled DSF phase counterexample (`exists_dsf_unscaled_not_mub`): omitting the $2\pi/p$
     factor in Eq. (58) already fails mutual unbiasedness at $p = 3, r = 1$ with squared inner
     product $(5 + 4\cos 1)/9 \ne 1/3$.
   - `omegaP`, `isPrimitiveRoot_omegaP`, `shiftP`, `clockP`, `shiftP_mul_clockP`, `dsfPhase`,
     `dsfMatrix`, `dsfTransOp`, `dsfTransOp_apply`, `dsfTransOp_eq_shift_mul_clock_pow`, and
     `weylMUB` / `isMutuallyUnbiased_weylMUB` / `isMutuallyUnbiased_weylMUB_fin` for odd primes $p$.

## Source correspondence

- `Tomography_koopman_revision_submitted.tex`, Section 4.3
  (lines 625–633, Eqs. (58)–(59)).
-/

public section
noncomputable section

open scoped InnerProductSpace ComplexOrder Matrix

namespace Papers.arxiv_2205_00170

private lemma inner_mulVec_eq_inner_conjTranspose {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    ⟪WithLp.toLp 2 (M *ᵥ x.ofLp), y⟫_ℂ = ⟪x, WithLp.toLp 2 (Mᴴ *ᵥ y.ofLp)⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
    Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma inner_mulVec_mulVec_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (x y : EuclideanSpace ℂ ι) :
    ⟪WithLp.toLp 2 (U *ᵥ x.ofLp), WithLp.toLp 2 (U *ᵥ y.ofLp)⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [inner_mulVec_eq_inner_conjTranspose]
  have h : Uᴴ *ᵥ (U *ᵥ y.ofLp) = y.ofLp := by
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [h]

/-- Construct an `OrthonormalBasis` from an orthonormal family whose index cardinality equals the
ambient finite dimension. -/
def mkOrthonormalBasisOfCard {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {v : ι → E} (hv : Orthonormal ℂ v) (hcard : Fintype.card ι = Module.finrank ℂ E) :
    OrthonormalBasis ι ℂ E :=
  OrthonormalBasis.mk hv (by
    by_cases hι : Nonempty ι
    · have hsp := (basisOfOrthonormalOfCardEqFinrank hv hcard).span_eq
      rw [coe_basisOfOrthonormalOfCardEqFinrank] at hsp
      exact hsp.ge
    · have : IsEmpty ι := not_nonempty_iff.mp hι
      have hfin : Module.finrank ℂ E = 0 := hcard.symm.trans Fintype.card_eq_zero
      have : Subsingleton E := Module.finrank_zero_iff.mp hfin
      exact top_le_iff.mpr (Subsingleton.elim _ _))

@[simp]
lemma mkOrthonormalBasisOfCard_apply {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {v : ι → E} (hv : Orthonormal ℂ v) (hcard : Fintype.card ι = Module.finrank ℂ E) (i : ι) :
    mkOrthonormalBasisOfCard hv hcard i = v i :=
  congrFun (OrthonormalBasis.coe_mk hv _) i

private lemma unit_eigval_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1)
    {μ : ℂ} (heig : U *ᵥ v.ofLp = μ • v.ofLp) :
    star μ * μ = 1 ∧ μ ≠ 0 ∧ star μ = μ⁻¹ := by
  have h1 : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
  have h2 : ⟪WithLp.toLp 2 (U *ᵥ v.ofLp), WithLp.toLp 2 (U *ᵥ v.ofLp)⟫_ℂ =
      star μ * μ * ⟪v, v⟫_ℂ := by
    have hvec : WithLp.toLp 2 (U *ᵥ v.ofLp) = μ • v := by
      ext i; exact congrFun heig i
    rw [hvec, inner_smul_left, inner_smul_right, RCLike.star_def, mul_assoc]
  rw [inner_mulVec_mulVec_of_unitary hU, h1, mul_one] at h2
  have hmul : star μ * μ = 1 := h2.symm
  have hne : μ ≠ 0 := right_ne_zero_of_mul_eq_one hmul
  exact ⟨hmul, hne, eq_inv_of_mul_eq_one_left hmul⟩

private lemma conjTranspose_pow_mul_pow_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (m : ℕ) : (U ^ m)ᴴ * (U ^ m) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc Uᴴ U (U ^ m), hU, one_mul, ih]

private lemma conjTranspose_pow_mulVec_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) {v : EuclideanSpace ℂ ι}
    {ν : ℂ} (hν : ν ≠ 0) (heig : U *ᵥ v.ofLp = ν • v.ofLp) (m : ℕ) :
    (U ^ m)ᴴ *ᵥ v.ofLp = (ν⁻¹) ^ m • v.ofLp := by
  have hadj : Uᴴ *ᵥ v.ofLp = ν⁻¹ • v.ofLp := by
    have h1 : v.ofLp = ν • (Uᴴ *ᵥ v.ofLp) := by
      calc v.ofLp = (1 : Matrix ι ι ℂ) *ᵥ v.ofLp := (Matrix.one_mulVec v.ofLp).symm
        _ = (Uᴴ * U) *ᵥ v.ofLp := by rw [hU]
        _ = Uᴴ *ᵥ (U *ᵥ v.ofLp) := (Matrix.mulVec_mulVec v.ofLp Uᴴ U).symm
        _ = Uᴴ *ᵥ (ν • v.ofLp) := by rw [heig]
        _ = ν • (Uᴴ *ᵥ v.ofLp) := Matrix.mulVec_smul Uᴴ ν v.ofLp
    calc Uᴴ *ᵥ v.ofLp = (ν⁻¹ * ν) • (Uᴴ *ᵥ v.ofLp) := by rw [inv_mul_cancel₀ hν, one_smul]
      _ = ν⁻¹ • (ν • (Uᴴ *ᵥ v.ofLp)) := (smul_smul ν⁻¹ ν _).symm
      _ = ν⁻¹ • v.ofLp := by rw [← h1]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      hadj, smul_smul, ← pow_succ]

section Counterexamples

/-- Counterexample showing that a non-primitive $n$-th root of unity ($\omega = 1$, $n = 3$)
satisfies $XY = \omega YX$ with unitary $X, Y$, yet the eigenbases of $X, Y, XY, XY^2$ fail
`IsMutuallyUnbiased`. -/
theorem exists_nonPrimitive_weyl_mub_counterexample :
    ∃ (ω : ℂ) (X Y : Matrix (Fin 3) (Fin 3) ℂ)
      (B : Fin 4 → OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))),
      ω ^ 3 = 1 ∧ ¬IsPrimitiveRoot ω 3 ∧
      Xᴴ * X = 1 ∧ Yᴴ * Y = 1 ∧ X * Y = ω • (Y * X) ∧
      (∀ j : Fin 3, X *ᵥ (B 0 j).ofLp = (1 : ℂ) • (B 0 j).ofLp) ∧
      (∀ j : Fin 3, Y *ᵥ (B 1 j).ofLp = (1 : ℂ) • (B 1 j).ofLp) ∧
      (∀ j : Fin 3, (X * Y ^ 1) *ᵥ (B 2 j).ofLp = (1 : ℂ) • (B 2 j).ofLp) ∧
      (∀ j : Fin 3, (X * Y ^ 2) *ᵥ (B 3 j).ofLp = (1 : ℂ) • (B 3 j).ofLp) ∧
      ¬IsMutuallyUnbiased B := by
  let e : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
    EuclideanSpace.basisFun (Fin 3) ℂ
  refine ⟨1, 1, 1, fun _ ↦ e, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h3 : 3 ∣ 1 := h.dvd_of_pow_eq_one 1 (pow_one 1)
    omega
  · simp
  · simp
  · simp
  · intro j; simp
  · intro j; simp
  · intro j; simp
  · intro j; simp
  · rw [isMutuallyUnbiased_iff]
    push Not
    refine ⟨0, 1, by decide, 0, 0, ?_⟩
    have hnorm : ‖⟪e 0, e 0⟫_ℂ‖ ^ 2 = (1 : ℝ) := by
      rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 0]; norm_num
    rw [hnorm]
    norm_num

private lemma isPrimitiveRoot_I_four : IsPrimitiveRoot Complex.I 4 := by
  have h4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨h4, fun l hl ↦ ?_⟩
  have hmod : Complex.I ^ (l % 4) = 1 := by
    have hdiv : l = 4 * (l / 4) + l % 4 := (Nat.div_add_mod l 4).symm
    conv_lhs at hl => rw [hdiv, pow_add, pow_mul, h4, one_pow, one_mul]
    exact hl
  have hlt : l % 4 < 4 := Nat.mod_lt l (by norm_num)
  have h0 : l % 4 = 0 := by
    rcases (by omega : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3) with
      h | h | h | h
    · exact h
    · rw [h, pow_one] at hmod
      exact absurd (congrArg Complex.im hmod) (by norm_num)
    · rw [h, Complex.I_sq] at hmod; norm_num at hmod
    · have h3 : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -Complex.I := by rw [Complex.I_sq]; ring
      rw [h, h3] at hmod
      exact absurd (congrArg Complex.im hmod) (by norm_num)
  exact Nat.dvd_of_mod_eq_zero h0

/-- Counterexample in composite dimension $n = 4$ with primitive root $\omega = i$: the cyclic
shift $X$ and diagonal unitary $Y = \mathrm{diag}(1, -i, -1, i)$ satisfy $XY = i YX$ and
unitarity, yet *any* orthonormal eigenbases $B_X$ of $X$ and $B_{XY^2}$ of $XY^2$ fail mutual
unbiasedness, attaining squared inner product $1/2 \ne 1/4$ (due to $\gcd(2, 4) = 2 > 1$). -/
theorem exists_composite_weyl_mub_counterexample :
    ∃ (ω : ℂ) (X Y : Matrix (Fin 4) (Fin 4) ℂ),
      IsPrimitiveRoot ω 4 ∧
      Xᴴ * X = 1 ∧ Yᴴ * Y = 1 ∧ X * Y = ω • (Y * X) ∧
      ∀ (B_X B_XY2 : OrthonormalBasis (Fin 4) ℂ (EuclideanSpace ℂ (Fin 4)))
        (lamX lamXY2 : Fin 4 → ℂ),
        (∀ j : Fin 4, X *ᵥ (B_X j).ofLp = lamX j • (B_X j).ofLp) →
        (∀ k : Fin 4, (X * Y ^ 2) *ᵥ (B_XY2 k).ofLp = lamXY2 k • (B_XY2 k).ofLp) →
        ∃ j k : Fin 4, ‖⟪B_X j, B_XY2 k⟫_ℂ‖ ^ 2 = (1 : ℝ) / 2 ∧
          ‖⟪B_X j, B_XY2 k⟫_ℂ‖ ^ 2 ≠ (1 : ℝ) / 4 := by
  let X : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun k j ↦ if k = j + 1 then 1 else 0
  let Y : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, -Complex.I, -1, Complex.I]
  refine ⟨Complex.I, X, Y, isPrimitiveRoot_I_four, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Y, Matrix.mul_apply, Fin.sum_univ_four]
  · intro B_X B_XY2 lamX lamXY2 hBX hBXY2
    let u : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
    have hu_norm : ‖u‖ = 1 := by
      simp [u, EuclideanSpace.norm_eq, Fin.sum_univ_four]
      norm_num
    have hu_inner : ⟪u, u⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
    have hu_ne : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu_norm; norm_num at hu_norm
    have hj_ex : ∃ j : Fin 4, ⟪B_X j, u⟫_ℂ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hsum : u = 0 := by
        rw [← B_X.sum_repr u]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hcoord : (B_X.repr u) j = ⟪B_X j, u⟫_ℂ := by
          conv_rhs => rw [← B_X.sum_repr u, inner_sum]
          simp [inner_smul_right, orthonormal_iff_ite.mp B_X.orthonormal]
        rw [hcoord, hnone j, zero_smul]
      exact hu_ne hsum
    obtain ⟨j, hj⟩ := hj_ex
    let v := B_X j
    have hv0 : v 3 = lamX j * v 0 := by
      simpa [X, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun (hBX j) 0
    have hv1 : v 0 = lamX j * v 1 := by
      simpa [X, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun (hBX j) 1
    have hv2 : v 1 = lamX j * v 2 := by
      simpa [X, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun (hBX j) 2
    have hv3 : v 2 = lamX j * v 3 := by
      simpa [X, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun (hBX j) 3
    have hinner_ju : ⟪B_X j, u⟫_ℂ =
        star (v 0 + v 1 + v 2 + v 3) * (1 / 2 : ℂ) := by
      simp [v, u, PiLp.inner_apply, Fin.sum_univ_four]
      ring
    have hv_sum_ne : v 0 + v 1 + v 2 + v 3 ≠ 0 := by
      intro h0
      rw [h0, star_zero, zero_mul] at hinner_ju
      exact hj hinner_ju
    have hlam_eq : lamX j = 1 := by
      have hmul0 : (1 - lamX j) * (v 0 + v 1 + v 2 + v 3) = 0 := by
        linear_combination hv1 + hv2 + hv3 + hv0
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hv_sum_ne)).symm
    rw [hlam_eq, one_mul] at hv0 hv1 hv2 hv3
    let α : ℂ := 2 * v 0
    have hv_eq : v = α • u := by
      ext m
      fin_cases m <;> simp [α, u, ← hv1, ← hv2, ← hv3] <;> ring
    have hα_norm : ‖α‖ = 1 := by
      have hv_norm : ‖v‖ = 1 := B_X.orthonormal.1 j
      rw [hv_eq, norm_smul, hu_norm, mul_one] at hv_norm
      exact hv_norm
    let w : EuclideanSpace ℂ (Fin 4) :=
      WithLp.toLp 2 ![1 / 2, -Complex.I / 2, 1 / 2, -Complex.I / 2]
    have hw_norm : ‖w‖ = 1 := by
      simp [w, EuclideanSpace.norm_eq, Fin.sum_univ_four]
      norm_num
    have hw_inner : ⟪w, w⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hw_norm]; norm_num
    have hw_ne : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw_norm; norm_num at hw_norm
    have hk_ex : ∃ k : Fin 4, ⟪B_XY2 k, w⟫_ℂ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hsum : w = 0 := by
        rw [← B_XY2.sum_repr w]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hcoord : (B_XY2.repr w) k = ⟪B_XY2 k, w⟫_ℂ := by
          conv_rhs => rw [← B_XY2.sum_repr w, inner_sum]
          simp [inner_smul_right, orthonormal_iff_ite.mp B_XY2.orthonormal]
        rw [hcoord, hnone k, zero_smul]
      exact hw_ne hsum
    obtain ⟨k, hk⟩ := hk_ex
    let z := B_XY2 k
    have hz0 : -z 3 = lamXY2 k * z 0 := by
      simpa [X, Y, pow_two, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
        congrFun (hBXY2 k) 0
    have hz1 : z 0 = lamXY2 k * z 1 := by
      simpa [X, Y, pow_two, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
        congrFun (hBXY2 k) 1
    have hz2 : -z 1 = lamXY2 k * z 2 := by
      simpa [X, Y, pow_two, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
        congrFun (hBXY2 k) 2
    have hz3 : z 2 = lamXY2 k * z 3 := by
      simpa [X, Y, pow_two, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
        congrFun (hBXY2 k) 3
    have hinner_kw : ⟪B_XY2 k, w⟫_ℂ =
        star (z 0 + Complex.I * z 1 + z 2 + Complex.I * z 3) * (1 / 2 : ℂ) := by
      simp [z, w, PiLp.inner_apply, Fin.sum_univ_four]
      ring
    have hz_sum_ne : z 0 + Complex.I * z 1 + z 2 + Complex.I * z 3 ≠ 0 := by
      intro h0
      rw [h0, star_zero, zero_mul] at hinner_kw
      exact hk hinner_kw
    have hmu_eq : lamXY2 k = Complex.I := by
      have hmul0 : (Complex.I - lamXY2 k) *
          (z 0 + Complex.I * z 1 + z 2 + Complex.I * z 3) = 0 := by
        calc (Complex.I - lamXY2 k) * (z 0 + Complex.I * z 1 + z 2 + Complex.I * z 3)
            = (Complex.I * z 0 - lamXY2 k * z 0) +
                (Complex.I ^ 2 * z 1 - Complex.I * (lamXY2 k * z 1)) +
                (Complex.I * z 2 - lamXY2 k * z 2) +
                (Complex.I ^ 2 * z 3 - Complex.I * (lamXY2 k * z 3)) := by ring
          _ = (Complex.I * z 0 - (-z 3)) + (-1 * z 1 - Complex.I * z 0) +
                (Complex.I * z 2 - (-z 1)) + (-1 * z 3 - Complex.I * z 2) := by
              rw [← hz0, ← hz1, ← hz2, ← hz3, Complex.I_sq]
          _ = 0 := by ring
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hz_sum_ne)).symm
    rw [hmu_eq] at hz0 hz1 hz2 hz3
    have hz1' : z 1 = -Complex.I * z 0 := by
      calc z 1 = -Complex.I * (Complex.I * z 1) := by ring_nf; rw [Complex.I_sq]; ring
        _ = -Complex.I * z 0 := by rw [← hz1]
    have hz2' : z 2 = z 0 := by
      have hI : Complex.I * z 2 = Complex.I * z 0 := by
        calc Complex.I * z 2 = -z 1 := hz2.symm
          _ = -(-Complex.I * z 0) := by rw [hz1']
          _ = Complex.I * z 0 := by ring
      exact mul_left_cancel₀ Complex.I_ne_zero hI
    have hz3' : z 3 = -Complex.I * z 0 := by
      have hI : Complex.I * z 3 = Complex.I * (-Complex.I * z 0) := by
        calc Complex.I * z 3 = z 2 := hz3.symm
          _ = z 0 := hz2'
          _ = Complex.I * (-Complex.I * z 0) := by ring_nf; rw [Complex.I_sq]; ring
      exact mul_left_cancel₀ Complex.I_ne_zero hI
    let β : ℂ := 2 * z 0
    have hz_eq : z = β • w := by
      ext m
      fin_cases m <;> simp [β, w, hz1', hz2', hz3'] <;> ring
    have hβ_norm : ‖β‖ = 1 := by
      have hz_norm : ‖z‖ = 1 := B_XY2.orthonormal.1 k
      rw [hz_eq, norm_smul, hw_norm, mul_one] at hz_norm
      exact hz_norm
    have huw : ⟪u, w⟫_ℂ = (1 - Complex.I) / 2 := by
      suffices h : (1 / 2 : ℂ) * ((starRingEnd ℂ) 2)⁻¹ +
          (-Complex.I / 2 : ℂ) * ((starRingEnd ℂ) 2)⁻¹ +
          (1 / 2 : ℂ) * ((starRingEnd ℂ) 2)⁻¹ +
          (-Complex.I / 2 : ℂ) * ((starRingEnd ℂ) 2)⁻¹ = (1 - Complex.I) / 2 by
        simpa [u, w, PiLp.inner_apply, Fin.sum_univ_four] using h
      rw [Complex.conj_ofNat]
      ring
    have hsq : ‖⟪B_X j, B_XY2 k⟫_ℂ‖ ^ 2 = (1 : ℝ) / 2 := by
      change ‖⟪v, z⟫_ℂ‖ ^ 2 = (1 : ℝ) / 2
      rw [hv_eq, hz_eq, inner_smul_left, inner_smul_right, huw]
      simp only [norm_mul, RCLike.norm_conj, hα_norm, hβ_norm, one_mul]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_sub,
        Complex.normSq_one, Complex.normSq_I]
      norm_num
    exact ⟨j, k, hsq, by rw [hsq]; norm_num⟩

end Counterexamples

section PrimeWeylMUB

private lemma commute_pow_of_mul_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A C : Matrix ι ι ℂ} {ζ : ℂ} (hζ : ζ ≠ 0) (hAC : A * C = ζ • (C * A)) (m : ℕ) :
    C * A ^ m = (ζ⁻¹) ^ m • (A ^ m * C) := by
  have hCA : C * A = ζ⁻¹ • (A * C) := by
    calc C * A = (ζ⁻¹ * ζ) • (C * A) := by rw [inv_mul_cancel₀ hζ, one_smul]
      _ = ζ⁻¹ • (ζ • (C * A)) := (smul_smul _ _ _).symm
      _ = ζ⁻¹ • (A * C) := by rw [← hAC]
  induction m with
  | zero => simp
  | succ m ih =>
    calc C * A ^ (m + 1)
        = C * (A * A ^ m) := by rw [pow_succ']
      _ = (C * A) * A ^ m := (mul_assoc _ _ _).symm
      _ = (ζ⁻¹ • (A * C)) * A ^ m := by rw [hCA]
      _ = ζ⁻¹ • (A * (C * A ^ m)) := by simp only [Matrix.smul_mul, mul_assoc]
      _ = ζ⁻¹ • (A * ((ζ⁻¹) ^ m • (A ^ m * C))) := by rw [ih]
      _ = (ζ⁻¹) ^ (m + 1) • (A ^ (m + 1) * C) := by
        simp only [Matrix.mul_smul, smul_smul, pow_succ', mul_assoc]

/-- For any prime $p$ and primitive $p$-th root of unity $\zeta \in \mathbb{C}$, if unitary
matrices $A, C \in M_p(\mathbb{C})$ satisfy $AC = \zeta CA$, then any orthonormal eigenbasis
$B_C$ of $C$ and any orthonormal eigenbasis $B_A$ of $A$ are mutually unbiased:
$|\langle B_C(j), B_A(k) \rangle|^2 = 1/p$. -/
theorem unbiased_of_weyl_pair {p : ℕ} [Fact (Nat.Prime p)] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) {A C : Matrix (ZMod p) (ZMod p) ℂ}
    (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1) (hAC : A * C = ζ • (C * A))
    (B_C B_A : OrthonormalBasis (ZMod p) ℂ (EuclideanSpace ℂ (ZMod p)))
    (μ ν : ZMod p → ℂ)
    (hBC : ∀ j : ZMod p, C *ᵥ (B_C j).ofLp = μ j • (B_C j).ofLp)
    (hBA : ∀ k : ZMod p, A *ᵥ (B_A k).ofLp = ν k • (B_A k).ofLp) :
    ∀ j k : ZMod p, ‖⟪B_C j, B_A k⟫_ℂ‖ ^ 2 = (1 : ℝ) / p := by
  intro j k
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hp_ne
  have hζ_norm : ‖ζ‖ = 1 := by
    have hpow : ‖ζ‖ ^ p = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hp_ne).mp hpow
  have hζ_star : star ζ = ζ⁻¹ := (Complex.inv_eq_conj hζ_norm).symm
  let u := B_C j
  let v := B_A k
  obtain ⟨hμ_mul, _, _⟩ := unit_eigval_of_unitary hC (B_C.orthonormal.1 j) (hBC j)
  obtain ⟨_, hν_ne, _⟩ := unit_eigval_of_unitary hA (B_A.orthonormal.1 k) (hBA k)
  let e : ZMod p → EuclideanSpace ℂ (ZMod p) :=
    fun m ↦ WithLp.toLp 2 ((A ^ m.val) *ᵥ u.ofLp)
  have he_eig : ∀ m : ZMod p, C *ᵥ (e m).ofLp = ((ζ⁻¹) ^ m.val * μ j) • (e m).ofLp := by
    intro m
    calc C *ᵥ (A ^ m.val *ᵥ u.ofLp)
        = (C * A ^ m.val) *ᵥ u.ofLp := Matrix.mulVec_mulVec u.ofLp C (A ^ m.val)
      _ = ((ζ⁻¹) ^ m.val • (A ^ m.val * C)) *ᵥ u.ofLp := by
        rw [commute_pow_of_mul_eq_smul hζ_ne hAC m.val]
      _ = (ζ⁻¹) ^ m.val • ((A ^ m.val * C) *ᵥ u.ofLp) :=
        Matrix.smul_mulVec ((ζ⁻¹) ^ m.val) (A ^ m.val * C) u.ofLp
      _ = (ζ⁻¹) ^ m.val • (A ^ m.val *ᵥ (C *ᵥ u.ofLp)) := by
        rw [Matrix.mulVec_mulVec]
      _ = (ζ⁻¹) ^ m.val • (A ^ m.val *ᵥ (μ j • u.ofLp)) := by rw [hBC j]
      _ = ((ζ⁻¹) ^ m.val * μ j) • (A ^ m.val *ᵥ u.ofLp) := by
        rw [Matrix.mulVec_smul, smul_smul]
  have he_ortho : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro m l
    by_cases hml : m = l
    · subst hml
      rw [ite_eq_left rfl]
      rw [inner_mulVec_mulVec_of_unitary (conjTranspose_pow_mul_pow_eq_one hA m.val)]
      rw [inner_self_eq_norm_sq_to_K, B_C.orthonormal.1 j]; norm_num
    · rw [ite_eq_right hml]
      have hC_in : ⟪e m, e l⟫_ℂ =
          (star ((ζ⁻¹) ^ m.val * μ j) * ((ζ⁻¹) ^ l.val * μ j)) * ⟪e m, e l⟫_ℂ := by
        have hm_vec : WithLp.toLp 2 (C *ᵥ (e m).ofLp) = ((ζ⁻¹) ^ m.val * μ j) • e m := by
          ext i; exact congrFun (he_eig m) i
        have hl_vec : WithLp.toLp 2 (C *ᵥ (e l).ofLp) = ((ζ⁻¹) ^ l.val * μ j) • e l := by
          ext i; exact congrFun (he_eig l) i
        calc ⟪e m, e l⟫_ℂ
            = ⟪WithLp.toLp 2 (C *ᵥ (e m).ofLp), WithLp.toLp 2 (C *ᵥ (e l).ofLp)⟫_ℂ :=
              (inner_mulVec_mulVec_of_unitary hC (e m) (e l)).symm
          _ = ⟪((ζ⁻¹) ^ m.val * μ j) • e m, ((ζ⁻¹) ^ l.val * μ j) • e l⟫_ℂ := by
              rw [hm_vec, hl_vec]
          _ = (star ((ζ⁻¹) ^ m.val * μ j) * ((ζ⁻¹) ^ l.val * μ j)) * ⟪e m, e l⟫_ℂ := by
              rw [inner_smul_left, inner_smul_right, RCLike.star_def]; ring
      have hcoeff : star ((ζ⁻¹) ^ m.val * μ j) * ((ζ⁻¹) ^ l.val * μ j) =
          ζ ^ (m - l).val := by
        rw [star_mul, star_pow, star_inv₀, hζ_star, inv_inv]
        calc (star (μ j) * ζ ^ m.val) * ((ζ⁻¹) ^ l.val * μ j)
            = (ζ ^ m.val * (ζ⁻¹) ^ l.val) * (star (μ j) * μ j) := by ring
          _ = ζ ^ m.val * (ζ⁻¹) ^ l.val := by rw [hμ_mul, mul_one]
          _ = ζ ^ m.val * (ζ ^ (-1 : ZMod p).val) ^ l.val := by
            rw [TauCeti.pow_val_neg_one hζ.pow_eq_one]
          _ = ζ ^ (m + (-1) * l).val := by
            rw [← TauCeti.pow_val_mul hζ.pow_eq_one (-1) l,
              ← TauCeti.pow_val_add hζ.pow_eq_one]
          _ = ζ ^ (m - l).val := by
            have hsub : m + (-1) * l = m - l := by ring
            rw [hsub]
      rw [hcoeff] at hC_in
      have hζ_ne_one : ζ ^ (m - l).val ≠ 1 := by
        intro h1
        have hval0 : (m - l).val = 0 :=
          hζ.pow_inj (ZMod.val_lt (m - l)) hp_pos (h1.trans (pow_zero ζ).symm)
        exact hml (sub_eq_zero.mp ((ZMod.val_eq_zero (m - l)).mp hval0))
      have hmul0 : (1 - ζ ^ (m - l).val) * ⟪e m, e l⟫_ℂ = 0 := by
        linear_combination hC_in
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hζ_ne_one.symm)
  let b : OrthonormalBasis (ZMod p) ℂ (EuclideanSpace ℂ (ZMod p)) :=
    mkOrthonormalBasisOfCard he_ortho (by simp [ZMod.card])
  have hinner_eq : ∀ m : ZMod p, ‖⟪b m, v⟫_ℂ‖ ^ 2 = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
    intro m
    rw [mkOrthonormalBasisOfCard_apply]
    have h1 : ⟪e m, v⟫_ℂ = ((ν k)⁻¹) ^ m.val * ⟪u, v⟫_ℂ := by
      dsimp only [e]
      rw [inner_mulVec_eq_inner_conjTranspose]
      have hadj : WithLp.toLp 2 ((A ^ m.val)ᴴ *ᵥ v.ofLp) = ((ν k)⁻¹) ^ m.val • v := by
        ext i
        exact congrFun (conjTranspose_pow_mulVec_of_unitary hA hν_ne (hBA k) m.val) i
      rw [hadj, inner_smul_right]
    have hν_inv_sq : ‖(ν k)⁻¹‖ ^ 2 = 1 := by
      have hν_mul := (unit_eigval_of_unitary hA (B_A.orthonormal.1 k) (hBA k)).1
      rw [RCLike.star_def] at hν_mul
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_inv, ← Complex.ofReal_inj]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self, hν_mul, inv_one]
    rw [h1, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm m.val 2, pow_mul, hν_inv_sq,
      one_pow, one_mul]
  have hparseval : (1 : ℝ) = ∑ m : ZMod p, ‖⟪b m, v⟫_ℂ‖ ^ 2 := by
    have hsum_c : ∑ m : ZMod p, ⟪v, b m⟫_ℂ * ⟪b m, v⟫_ℂ = ⟪v, v⟫_ℂ :=
      b.sum_inner_mul_inner v v
    have hv_in : ⟪v, v⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, B_A.orthonormal.1 k]; norm_num
    have hterm_c : ∀ m : ZMod p, ⟪v, b m⟫_ℂ * ⟪b m, v⟫_ℂ = ((‖⟪b m, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
      fun m ↦ by
        rw [← inner_conj_symm v (b m)]
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_inner_symm]
    simp_rw [hterm_c, ← Complex.ofReal_sum, hv_in, ← Complex.ofReal_one] at hsum_c
    exact (Complex.ofReal_injective hsum_c).symm
  simp_rw [hinner_eq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hparseval
  exact eq_one_div_of_mul_eq_one_right hparseval.symm

private lemma pow_mul_comm_of_weyl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} {ω : ℂ} (hω : ω ≠ 0) (hXY : X * Y = ω • (Y * X)) (a : ℕ) :
    Y ^ a * X = (ω⁻¹) ^ a • (X * Y ^ a) := by
  have hYX : Y * X = ω⁻¹ • (X * Y) := by
    calc Y * X = (ω⁻¹ * ω) • (Y * X) := by rw [inv_mul_cancel₀ hω, one_smul]
      _ = ω⁻¹ • (ω • (Y * X)) := (smul_smul _ _ _).symm
      _ = ω⁻¹ • (X * Y) := by rw [← hXY]
  induction a with
  | zero => simp
  | succ a ih =>
    calc Y ^ (a + 1) * X
        = (Y * Y ^ a) * X := by rw [pow_succ']
      _ = Y * (Y ^ a * X) := mul_assoc _ _ _
      _ = Y * ((ω⁻¹) ^ a • (X * Y ^ a)) := by rw [ih]
      _ = (ω⁻¹) ^ a • ((Y * X) * Y ^ a) := by simp only [Matrix.mul_smul, mul_assoc]
      _ = (ω⁻¹) ^ a • ((ω⁻¹ • (X * Y)) * Y ^ a) := by rw [hYX]
      _ = (ω⁻¹) ^ (a + 1) • (X * Y ^ (a + 1)) := by
        simp only [Matrix.smul_mul, smul_smul, pow_succ', mul_assoc]
        rw [mul_comm ((ω⁻¹) ^ a) ω⁻¹]

/-- **Prime-Dimension Weyl MUB Theorem**: for any prime $p$ and primitive $p$-th root of unity
$\omega$, and unitary operators $X, Y \in M_p(\mathbb{C})$ satisfying $XY = \omega YX$, any
$p + 1$ orthonormal eigenbases $B_{\mathrm{none}}$ of $Y$ and $B_{\mathrm{some}\,r}$ of
$X Y^{r.\mathrm{val}}$ ($r \in \mathrm{ZMod}\,p$) are pairwise mutually unbiased. -/
theorem weyl_mub_of_commutation {p : ℕ} [Fact (Nat.Prime p)] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) {X Y : Matrix (ZMod p) (ZMod p) ℂ}
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (hXY : X * Y = ω • (Y * X))
    (B : Option (ZMod p) → OrthonormalBasis (ZMod p) ℂ (EuclideanSpace ℂ (ZMod p)))
    (μ : Option (ZMod p) → ZMod p → ℂ)
    (hB_none : ∀ j : ZMod p, Y *ᵥ (B none j).ofLp = μ none j • (B none j).ofLp)
    (hB_some : ∀ r j : ZMod p,
      (X * Y ^ r.val) *ᵥ (B (some r) j).ofLp = μ (some r) j • (B (some r) j).ofLp) :
    ∀ α β : Option (ZMod p), α ≠ β →
      ∀ j k : ZMod p, ‖⟪B α j, B β k⟫_ℂ‖ ^ 2 = (1 : ℝ) / p := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_ne : p ≠ 0 := hp_prime.ne_zero
  have hω_ne : ω ≠ 0 := hω.ne_zero hp_ne
  have hunit_pow : ∀ r : ZMod p, (X * Y ^ r.val)ᴴ * (X * Y ^ r.val) = 1 := fun r ↦ by
    rw [Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc Xᴴ X (Y ^ r.val), hX, one_mul,
      conjTranspose_pow_mul_pow_eq_one hY r.val]
  have hnone_some : ∀ r j k : ZMod p, ‖⟪B none j, B (some r) k⟫_ℂ‖ ^ 2 = (1 : ℝ) / p := by
    intro r j k
    have hcomm : (X * Y ^ r.val) * Y = ω • (Y * (X * Y ^ r.val)) := by
      calc (X * Y ^ r.val) * Y
          = X * (Y ^ r.val * Y) := mul_assoc X (Y ^ r.val) Y
        _ = X * (Y * Y ^ r.val) := by rw [← pow_succ, pow_succ']
        _ = (X * Y) * Y ^ r.val := (mul_assoc X Y (Y ^ r.val)).symm
        _ = (ω • (Y * X)) * Y ^ r.val := by rw [hXY]
        _ = ω • (Y * (X * Y ^ r.val)) := by rw [Matrix.smul_mul, mul_assoc]
    exact unbiased_of_weyl_pair hω (hunit_pow r) hY hcomm (B none) (B (some r))
      (μ none) (μ (some r)) hB_none (hB_some r) j k
  intro α β hαβ j k
  cases α with
  | none =>
    cases β with
    | none => exact absurd rfl hαβ
    | some r => exact hnone_some r j k
  | some r =>
    cases β with
    | none =>
      rw [norm_inner_symm]
      exact hnone_some r k j
    | some s =>
      have hrs : r ≠ s := fun h ↦ hαβ (congrArg some h)
      have hcomm : (X * Y ^ s.val) * (X * Y ^ r.val) =
          (ω ^ (r - s).val) • ((X * Y ^ r.val) * (X * Y ^ s.val)) := by
        have h1 : (X * Y ^ s.val) * (X * Y ^ r.val) =
            (ω⁻¹) ^ s.val • (X ^ 2 * Y ^ (s.val + r.val)) := by
          calc (X * Y ^ s.val) * (X * Y ^ r.val)
              = X * (Y ^ s.val * X) * Y ^ r.val := by simp only [mul_assoc]
            _ = X * ((ω⁻¹) ^ s.val • (X * Y ^ s.val)) * Y ^ r.val := by
              rw [pow_mul_comm_of_weyl hω_ne hXY s.val]
            _ = (ω⁻¹) ^ s.val • (X ^ 2 * Y ^ (s.val + r.val)) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, pow_two, pow_add, mul_assoc]
        have h2 : (X * Y ^ r.val) * (X * Y ^ s.val) =
            (ω⁻¹) ^ r.val • (X ^ 2 * Y ^ (s.val + r.val)) := by
          calc (X * Y ^ r.val) * (X * Y ^ s.val)
              = X * (Y ^ r.val * X) * Y ^ s.val := by simp only [mul_assoc]
            _ = X * ((ω⁻¹) ^ r.val • (X * Y ^ r.val)) * Y ^ s.val := by
              rw [pow_mul_comm_of_weyl hω_ne hXY r.val]
            _ = (ω⁻¹) ^ r.val • (X ^ 2 * Y ^ (r.val + s.val)) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, pow_two, pow_add, mul_assoc]
            _ = (ω⁻¹) ^ r.val • (X ^ 2 * Y ^ (s.val + r.val)) := by rw [add_comm r.val s.val]
        have hscalar : (ω⁻¹) ^ s.val = ω ^ (r - s).val * (ω⁻¹) ^ r.val := by
          rw [← TauCeti.pow_val_neg_one hω.pow_eq_one,
            ← TauCeti.pow_val_mul hω.pow_eq_one (-1) s,
            ← TauCeti.pow_val_mul hω.pow_eq_one (-1) r,
            ← TauCeti.pow_val_add hω.pow_eq_one]
          have hexp : (-1 : ZMod p) * s = (r - s) + (-1 : ZMod p) * r := by ring
          rw [hexp]
        rw [h1, h2, hscalar, smul_smul]
      have hcop : Nat.Coprime (r - s).val p := by
        rw [Nat.coprime_comm, hp_prime.coprime_iff_not_dvd]
        have hpos : 0 < (r - s).val :=
          Nat.pos_of_ne_zero fun h0 ↦ hrs (sub_eq_zero.mp ((ZMod.val_eq_zero (r - s)).mp h0))
        exact Nat.not_dvd_of_pos_of_lt hpos (ZMod.val_lt (r - s))
      exact unbiased_of_weyl_pair (hω.pow_of_coprime (r - s).val hcop) (hunit_pow s) (hunit_pow r)
        hcomm (B (some r)) (B (some s)) (μ (some r)) (μ (some s)) (hB_some r) (hB_some s) j k

/-- Canonical linear isometry equivalence between `EuclideanSpace ℂ (ZMod p)` and
`EuclideanSpace ℂ (Fin p)` induced by `ZMod.finEquiv p`. -/
def euclideanZModEquivFin (p : ℕ) [NeZero p] :
    EuclideanSpace ℂ (ZMod p) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin p) :=
  { toLinearEquiv :=
      { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin p ↦ v.ofLp (ZMod.finEquiv p i)
        map_add' := fun u v ↦ by ext i; rfl
        map_smul' := fun c v ↦ by ext i; rfl
        invFun := fun w ↦ WithLp.toLp 2 fun i : ZMod p ↦ w.ofLp ((ZMod.finEquiv p).symm i)
        left_inv := fun v ↦ by ext i; simp
        right_inv := fun w ↦ by ext i; simp }
    norm_map' := fun v ↦ by
      simp only [EuclideanSpace.norm_eq]
      congr 1
      exact Equiv.sum_comp (ZMod.finEquiv p).toEquiv (fun i : ZMod p ↦ ‖v.ofLp i‖ ^ 2) }

/-- Reindexing an `OrthonormalBasis` on `EuclideanSpace ℂ (ZMod p)` to `EuclideanSpace ℂ (Fin p)`
via `ZMod.finEquiv p`. -/
def reindexZModBasis {p : ℕ} [NeZero p]
    (b : OrthonormalBasis (ZMod p) ℂ (EuclideanSpace ℂ (ZMod p))) :
    OrthonormalBasis (Fin p) ℂ (EuclideanSpace ℂ (Fin p)) :=
  (b.map (euclideanZModEquivFin p)).reindex (ZMod.finEquiv p).symm.toEquiv

@[simp]
lemma reindexZModBasis_apply {p : ℕ} [NeZero p]
    (b : OrthonormalBasis (ZMod p) ℂ (EuclideanSpace ℂ (ZMod p))) (j : Fin p) :
    reindexZModBasis b j = euclideanZModEquivFin p (b (ZMod.finEquiv p j)) := by
  simp [reindexZModBasis]

/-- Equivalence between `Option (ZMod p)` and `Fin (p + 1)`. -/
def optionZModEquivFin (p : ℕ) [NeZero p] : Option (ZMod p) ≃ Fin (p + 1) :=
  (Equiv.optionCongr (ZMod.finEquiv p).symm.toEquiv).trans (finSuccEquiv p).symm

/-- `IsMutuallyUnbiased` formulation of `weyl_mub_of_commutation` on `EuclideanSpace ℂ (Fin p)`. -/
theorem isMutuallyUnbiased_of_commutation {p : ℕ} [Fact (Nat.Prime p)] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) {X Y : Matrix (ZMod p) (ZMod p) ℂ}
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (hXY : X * Y = ω • (Y * X))
    (B : Option (ZMod p) → OrthonormalBasis (ZMod p) ℂ (EuclideanSpace ℂ (ZMod p)))
    (μ : Option (ZMod p) → ZMod p → ℂ)
    (hB_none : ∀ j : ZMod p, Y *ᵥ (B none j).ofLp = μ none j • (B none j).ofLp)
    (hB_some : ∀ r j : ZMod p,
      (X * Y ^ r.val) *ᵥ (B (some r) j).ofLp = μ (some r) j • (B (some r) j).ofLp) :
    IsMutuallyUnbiased
      (fun a : Fin (p + 1) ↦ reindexZModBasis (B ((optionZModEquivFin p).symm a))) := by
  rw [isMutuallyUnbiased_iff]
  intro a b hab j k
  have hαβ : (optionZModEquivFin p).symm a ≠ (optionZModEquivFin p).symm b :=
    fun h ↦ hab ((optionZModEquivFin p).symm.injective h)
  have hinner :
      ⟪reindexZModBasis (B ((optionZModEquivFin p).symm a)) j,
        reindexZModBasis (B ((optionZModEquivFin p).symm b)) k⟫_ℂ =
      ⟪B ((optionZModEquivFin p).symm a) (ZMod.finEquiv p j),
        B ((optionZModEquivFin p).symm b) (ZMod.finEquiv p k)⟫_ℂ := by
    simp only [reindexZModBasis, OrthonormalBasis.reindex_apply, OrthonormalBasis.map_apply,
      LinearIsometryEquiv.inner_map_map]
    rfl
  rw [hinner]
  exact weyl_mub_of_commutation hω hX hY hXY B μ hB_none hB_some _ _ hαβ _ _

end PrimeWeylMUB

section RepairedDSF

/-- Counterexample showing that the unscaled DSF phase $S_{\mathrm{unscaled}}(j) =
\frac{1}{2} j(j - 1)$ (omitting $2\pi/p$) fails mutual unbiasedness already at $p = 3, r = 1$,
giving squared inner product $(5 + 4\cos 1)/9 \ne 1/3$ between unit eigenvectors of the cyclic
shift and the unscaled DSF operator. -/
theorem exists_dsf_unscaled_not_mub :
    let S : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) * j * (j - 1)
    let X : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun k j ↦ if k = j + 1 then 1 else 0
    let U : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun k j ↦
        if k = j + 1 then Complex.exp (Complex.I * (S j.val - S k.val)) else 0
    ∃ u v : EuclideanSpace ℂ (Fin 3),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      X *ᵥ u.ofLp = (1 : ℂ) • u.ofLp ∧
      U *ᵥ v.ofLp = (1 : ℂ) • v.ofLp ∧
      ‖⟪u, v⟫_ℂ‖ ^ 2 = (5 + 4 * Real.cos 1) / 9 ∧
      ‖⟪u, v⟫_ℂ‖ ^ 2 ≠ (1 : ℝ) / 3 := by
  intro S X U
  let s3 : ℂ := (Real.sqrt 3 : ℂ)⁻¹
  let u : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 fun _ : Fin 3 ↦ s3
  let v : EuclideanSpace ℂ (Fin 3) :=
    WithLp.toLp 2 fun j : Fin 3 ↦ s3 * Complex.exp (-Complex.I * S j.val)
  have hs3_sq : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (1 : ℝ) / 3 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hs3_csq : star s3 * s3 = (1 : ℂ) / 3 := by
    dsimp only [s3]
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, hs3_sq]
    push_cast; rfl
  have hu_norm : ‖u‖ = 1 := by
    have hu_in : ⟪u, u⟫_ℂ = 1 := by
      simp only [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
        Pi.star_apply]
      rw [mul_comm s3 (star s3), hs3_csq]
      norm_num
    have hu_sq : ‖u‖ ^ 2 = 1 :=
      Complex.ofReal_injective (by simpa [inner_self_eq_norm_sq_to_K] using hu_in)
    nlinarith [norm_nonneg u]
  have hv_norm : ‖v‖ = 1 := by
    have hexp_norm : ∀ j : Fin 3,
        star (Complex.exp (-Complex.I * S j.val)) * Complex.exp (-Complex.I * S j.val) = 1 :=
      fun j ↦ by
        rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        have hconj : starRingEnd ℂ (-Complex.I * (S j.val : ℂ)) +
            (-Complex.I * (S j.val : ℂ)) = 0 := by
          simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
          ring
        rw [hconj, Complex.exp_zero]
    have hv_in : ⟪v, v⟫_ℂ = 1 := by
      simp only [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
        Pi.star_apply, star_mul]
      have hterm_v : ∀ j : Fin 3,
          (s3 * Complex.exp (-Complex.I * S j.val)) *
            (star (Complex.exp (-Complex.I * S j.val)) * star s3) = (1 : ℂ) / 3 := fun j ↦ by
        calc (s3 * Complex.exp (-Complex.I * S j.val)) *
               (star (Complex.exp (-Complex.I * S j.val)) * star s3)
            = (star s3 * s3) *
                (star (Complex.exp (-Complex.I * S j.val)) * Complex.exp (-Complex.I * S j.val)) :=
              by ring
          _ = (1 : ℂ) / 3 := by rw [hexp_norm j, hs3_csq, mul_one]
      rw [hterm_v 0, hterm_v 1, hterm_v 2]
      norm_num
    have hv_sq : ‖v‖ ^ 2 = 1 :=
      Complex.ofReal_injective (by simpa [inner_self_eq_norm_sq_to_K] using hv_in)
    nlinarith [norm_nonneg v]
  have hXu : X *ᵥ u.ofLp = (1 : ℂ) • u.ofLp := by
    ext k
    fin_cases k <;> simp [X, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hUv : U *ᵥ v.ofLp = (1 : ℂ) • v.ofLp := by
    ext k
    simp only [U, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, one_mul]
    fin_cases k <;> dsimp <;>
      (simp only [zero_mul, add_zero, zero_add]; rw [mul_left_comm, ← Complex.exp_add];
        congr 2; ring)
  have hS0 : S 0 = 0 := by simp [S]
  have hS1 : S 1 = 0 := by simp [S]
  have hS2 : S 2 = 1 := by simp [S]; norm_num
  have hin : ⟪u, v⟫_ℂ = (2 + Complex.exp (-Complex.I)) / 3 := by
    simp only [u, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      Pi.star_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hS0, hS1, hS2]
    calc (s3 * Complex.exp (-Complex.I * (0 : ℝ))) * star s3 +
          (s3 * Complex.exp (-Complex.I * (0 : ℝ))) * star s3 +
          (s3 * Complex.exp (-Complex.I * (1 : ℝ))) * star s3
        = (star s3 * s3) * (Complex.exp 0 + Complex.exp 0 + Complex.exp (-Complex.I)) := by
          simp only [Complex.ofReal_zero, mul_zero, Complex.ofReal_one, mul_one]; ring
      _ = (2 + Complex.exp (-Complex.I)) / 3 := by
          rw [hs3_csq, Complex.exp_zero]; ring
  have hsq : ‖⟪u, v⟫_ℂ‖ ^ 2 = (5 + 4 * Real.cos 1) / 9 := by
    rw [hin, ← Complex.normSq_eq_norm_sq, Complex.normSq_div]
    have hre : (2 + Complex.exp (-Complex.I)).re = 2 + Real.cos 1 := by
      rw [Complex.add_re, Complex.re_ofNat, show (-Complex.I : ℂ) = (-1 : ℝ) * Complex.I by
        simp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have him : (2 + Complex.exp (-Complex.I)).im = -Real.sin 1 := by
      rw [Complex.add_im, Complex.im_ofNat, show (-Complex.I : ℂ) = (-1 : ℝ) * Complex.I by
        simp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, zero_add]
    rw [Complex.normSq_apply, hre, him]
    have htrig : Real.cos 1 * Real.cos 1 + Real.sin 1 * Real.sin 1 = 1 := by
      simpa [sq] using Real.cos_sq_add_sin_sq 1
    calc ((2 + Real.cos 1) * (2 + Real.cos 1) + -Real.sin 1 * -Real.sin 1) /
            Complex.normSq (3 : ℂ)
        = (4 + 4 * Real.cos 1 + (Real.cos 1 * Real.cos 1 + Real.sin 1 * Real.sin 1)) / 9 := by
          norm_num; ring
      _ = (5 + 4 * Real.cos 1) / 9 := by rw [htrig]; ring
  have hne : ‖⟪u, v⟫_ℂ‖ ^ 2 ≠ (1 : ℝ) / 3 := by
    rw [hsq]
    have hcos_pos : 0 < Real.cos 1 := by
      apply Real.cos_pos_of_mem_Ioo
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      constructor <;> linarith
    linarith
  exact ⟨u, v, hu_norm, hv_norm, hXu, hUv, hsq, hne⟩

/-- Standard primitive $p$-th root of unity $\omega_p = \exp(2\pi i / p)$. -/
def omegaP (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)

/-- Unfolding identity for `omegaP`. -/
lemma omegaP_def (p : ℕ) : omegaP p = Complex.exp (2 * Real.pi * Complex.I / p) := by rfl

/-- For any prime $p$, $\omega_p = \exp(2\pi i / p)$ is a primitive $p$-th root of unity. -/
theorem isPrimitiveRoot_omegaP (p : ℕ) [Fact (Nat.Prime p)] : IsPrimitiveRoot (omegaP p) p := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rw [omegaP_def, ← Complex.exp_nat_mul]
    rw [show (p : ℂ) * (2 * Real.pi * Complex.I / p) = 2 * Real.pi * Complex.I by field_simp]
    exact Complex.exp_two_pi_mul_I
  · rw [omegaP_def, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hl
    obtain ⟨m, hm⟩ := hl
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hm_int : (l : ℂ) = ((m * p : ℤ) : ℂ) := by
      push_cast
      calc (l : ℂ) = ((l : ℂ) * (2 * Real.pi * Complex.I / p)) * (p : ℂ) /
            (2 * Real.pi * Complex.I) := by field_simp
        _ = ((m : ℂ) * (2 * Real.pi * Complex.I)) * (p : ℂ) /
            (2 * Real.pi * Complex.I) := by rw [hm]
        _ = (m : ℂ) * (p : ℂ) := by field_simp
    have hl_int : (l : ℤ) = (p : ℤ) * m := by
      have h : (l : ℤ) = m * p := Int.cast_injective hm_int
      linarith
    exact Int.natCast_dvd.mp ⟨m, hl_int⟩

private lemma omegaP_norm (p : ℕ) : ‖omegaP p‖ = 1 := by
  rw [omegaP_def, show 2 * Real.pi * Complex.I / p = ((2 * Real.pi / p : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma omegaP_star (p : ℕ) : star (omegaP p) = (omegaP p)⁻¹ :=
  (Complex.inv_eq_conj (omegaP_norm p)).symm

private lemma omegaP_ne_zero (p : ℕ) : omegaP p ≠ 0 :=
  Complex.exp_ne_zero _

/-- Cyclic shift unitary $X_p \in M_p(\mathbb{C})$ defined by $(X_p)_{kj} = \delta_{k, j+1}$ on
$\mathrm{ZMod}\,p$. -/
def shiftP (p : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun k j ↦ if k = j + 1 then 1 else 0

/-- Clock unitary $Z_p \in M_p(\mathbb{C})$ defined by
$Z_p = \mathrm{diag}(\omega_p^{j.\mathrm{val}})$ on $\mathrm{ZMod}\,p$. -/
def clockP (p : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.diagonal fun j ↦ omegaP p ^ j.val

/-- Unitarity $X_p^\dagger X_p = \mathbf{1}$ of the cyclic shift matrix. -/
theorem shiftP_unitary (p : ℕ) [NeZero p] : (shiftP p)ᴴ * shiftP p = 1 := by
  ext i j
  simp only [shiftP, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  have hterm : ∀ k : ZMod p,
      star (if k = i + 1 then (1 : ℂ) else 0) * (if k = j + 1 then 1 else 0) =
        if k = i + 1 then (if i = j then 1 else 0) else 0 := fun k ↦ by
    by_cases hki : k = i + 1
    · subst hki
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i + 1 ≠ j + 1 := fun h ↦ hij (add_right_cancel h)
        simp [hij, hne]
    · simp [hki]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Unitarity $Z_p^\dagger Z_p = \mathbf{1}$ of the clock matrix. -/
theorem clockP_unitary (p : ℕ) [NeZero p] : (clockP p)ᴴ * clockP p = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [clockP, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Pi.star_apply, star_pow, omegaP_star, ← mul_pow,
      inv_mul_cancel₀ (omegaP_ne_zero p), one_pow, Matrix.one_apply_eq]
  · simp [clockP, hij]

/-- Weyl commutation relation $X_p Z_p = \omega_p^{-1} Z_p X_p$ on $\mathbb{C}^p$. -/
theorem shiftP_mul_clockP (p : ℕ) [Fact (Nat.Prime p)] :
    shiftP p * clockP p = (omegaP p)⁻¹ • (clockP p * shiftP p) := by
  have hpow : (omegaP p) ^ p = 1 := (isPrimitiveRoot_omegaP p).pow_eq_one
  ext k j
  simp only [shiftP, clockP, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hL : (∑ x : ZMod p, (if k = x + 1 then (1 : ℂ) else 0) *
      (if x = j then omegaP p ^ x.val else 0)) =
      if k = j + 1 then omegaP p ^ j.val else 0 := by
    rw [Finset.sum_eq_single j]
    · by_cases hkj : k = j + 1 <;> simp [hkj]
    · intro x _ hx; rw [ite_eq_right hx, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hR : (∑ x : ZMod p, (if k = x then omegaP p ^ k.val else 0) *
      (if x = j + 1 then (1 : ℂ) else 0)) =
      if k = j + 1 then omegaP p ^ (j + 1).val else 0 := by
    rw [Finset.sum_eq_single (j + 1)]
    · by_cases hkj : k = j + 1 <;> simp [hkj]
    · intro x _ hx; rw [ite_eq_right hx, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ (j + 1)) hmem
  change (∑ x : ZMod p, (if k = x + 1 then (1 : ℂ) else 0) *
      (if x = j then omegaP p ^ x.val else 0)) =
    (omegaP p)⁻¹ * (∑ x : ZMod p, (if k = x then omegaP p ^ k.val else 0) *
      (if x = j + 1 then (1 : ℂ) else 0))
  rw [hL, hR]
  by_cases hkj : k = j + 1
  · simp only [hkj, ite_true]
    rw [TauCeti.pow_val_add hpow, TauCeti.pow_val_one hpow,
      ← mul_assoc, mul_comm ((omegaP p)⁻¹) (omegaP p ^ j.val),
      mul_assoc, inv_mul_cancel₀ (omegaP_ne_zero p), mul_one]
  · simp [hkj]

/-- Modular Dirac–Schwinger–Feynman (DSF) phase $S_r(j) = r \cdot 2^{-1} j(j - 1) \in
\mathrm{ZMod}\,p$. -/
def dsfPhase (p : ℕ) (r j : ZMod p) : ZMod p :=
  r * (2 : ZMod p)⁻¹ * j * (j - 1)

/-- Unfolding identity for `dsfPhase`. -/
lemma dsfPhase_def (p : ℕ) (r j : ZMod p) :
    dsfPhase p r j = r * (2 : ZMod p)⁻¹ * j * (j - 1) := by rfl

private lemma dsfPhase_sub_succ (p : ℕ) [Fact (Nat.Prime p)] (hp : p ≠ 2) (r j : ZMod p) :
    dsfPhase p r j - dsfPhase p r (j + 1) = (-r) * j := by
  have hprime : Nat.Prime p := Fact.out
  have hnotdvd : ¬ 2 ∣ p := fun hdvd ↦
    hp ((hprime.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by norm_num)).symm
  have hgcd : Nat.gcd 2 p = 1 := Nat.prime_two.coprime_iff_not_dvd.mpr hnotdvd
  have hval2 : (2 : ZMod p).val = 2 :=
    ZMod.val_natCast_of_lt (lt_of_le_of_ne hprime.two_le hp.symm)
  have hinv2 : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := by
    rw [mul_comm]
    simpa [hval2, hgcd] using ZMod.mul_inv_eq_gcd (2 : ZMod p)
  calc dsfPhase p r j - dsfPhase p r (j + 1)
      = r * (2 : ZMod p)⁻¹ * j * (j - 1) - r * (2 : ZMod p)⁻¹ * (j + 1) * (j + 1 - 1) := rfl
    _ = -r * ((2 : ZMod p)⁻¹ * (2 : ZMod p)) * j := by ring
    _ = (-r) * j := by rw [hinv2]; ring

/-- Diagonal unitary DSF phase matrix $D_r = \mathrm{diag}(\omega_p^{S_r(j).\mathrm{val}})$. -/
def dsfMatrix (p : ℕ) (r : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.diagonal fun j ↦ omegaP p ^ (dsfPhase p r j).val

private lemma dsfMatrix_mul_conjTranspose (p : ℕ) [NeZero p] (r : ZMod p) :
    dsfMatrix p r * (dsfMatrix p r)ᴴ = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [dsfMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Pi.star_apply, star_pow, omegaP_star, ← mul_pow,
      mul_inv_cancel₀ (omegaP_ne_zero p), one_pow, Matrix.one_apply_eq]
  · simp [dsfMatrix, hij]

/-- Repaired DSF translated shift operator $\tilde{U}(r) = D_r^\dagger X_p D_r$. -/
def dsfTransOp (p : ℕ) [NeZero p] (r : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  (dsfMatrix p r)ᴴ * shiftP p * dsfMatrix p r

private lemma dsfTransOp_entry (p : ℕ) [NeZero p] (r k j : ZMod p) :
    dsfTransOp p r k j =
      star (omegaP p ^ (dsfPhase p r k).val) *
        (if k = j + 1 then (1 : ℂ) else 0) * omegaP p ^ (dsfPhase p r j).val := by
  simp only [dsfTransOp, dsfMatrix, shiftP, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · simp only [ite_true]
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hxk; rw [ite_eq_right hxk, star_zero, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro x _ hxj; rw [ite_eq_right hxj, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Entrywise evaluation of `dsfTransOp`:
$\tilde{U}(r)(k, j) = \exp\!\left(i\left(\frac{2\pi}{p} S_r(j).\mathrm{val} -
\frac{2\pi}{p} S_r(k).\mathrm{val}\right)\right)\delta_{k, j+1}$. -/
theorem dsfTransOp_apply (p : ℕ) [NeZero p] (r k j : ZMod p) :
    dsfTransOp p r k j =
      if k = j + 1 then
        Complex.exp (Complex.I *
          (2 * Real.pi / p * ((dsfPhase p r j).val : ℝ) -
            2 * Real.pi / p * ((dsfPhase p r k).val : ℝ)))
      else 0 := by
  rw [dsfTransOp_entry]
  by_cases hkj : k = j + 1
  · subst hkj
    simp only [ite_true, mul_one]
    have hj_exp : omegaP p ^ (dsfPhase p r j).val =
        Complex.exp (Complex.I * (2 * Real.pi / p * ((dsfPhase p r j).val : ℝ))) := by
      rw [omegaP_def, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hk_exp : star (omegaP p ^ (dsfPhase p r (j + 1)).val) =
        Complex.exp (-Complex.I * (2 * Real.pi / p * ((dsfPhase p r (j + 1)).val : ℝ))) := by
      rw [RCLike.star_def, omegaP_def, ← Complex.exp_nat_mul, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_div₀, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal, Complex.conj_natCast]
      push_cast; ring
    rw [hj_exp, hk_exp, ← Complex.exp_add]
    congr 1; ring
  · simp [hkj]

/-- Identification $\tilde{U}(r) = X_p Z_p^{(-r).\mathrm{val}}$ for odd primes $p$. -/
theorem dsfTransOp_eq_shift_mul_clock_pow (p : ℕ) [Fact (Nat.Prime p)] (hp : p ≠ 2)
    (r : ZMod p) :
    dsfTransOp p r = shiftP p * clockP p ^ (-r).val := by
  have hpow : omegaP p ^ p = 1 := (isPrimitiveRoot_omegaP p).pow_eq_one
  have hclock_pow : clockP p ^ (-r).val =
      Matrix.diagonal fun j : ZMod p ↦ omegaP p ^ ((-r) * j).val := by
    rw [clockP, Matrix.diagonal_pow]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Pi.pow_apply]
      rw [← TauCeti.pow_val_mul hpow i (-r), mul_comm i (-r)]
    · simp [hij]
  rw [hclock_pow]
  ext k j
  have hR : (shiftP p * Matrix.diagonal fun j : ZMod p ↦ omegaP p ^ ((-r) * j).val) k j =
      if k = j + 1 then omegaP p ^ ((-r) * j).val else 0 := by
    simp only [shiftP, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hxj; rw [ite_eq_right hxj, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [dsfTransOp_entry, hR]
  by_cases hkj : k = j + 1
  · subst hkj
    simp only [ite_true, mul_one]
    rw [star_pow, omegaP_star, ← TauCeti.pow_val_neg_one hpow,
      ← TauCeti.pow_val_mul hpow (-1) (dsfPhase p r (j + 1)),
      ← TauCeti.pow_val_add hpow]
    have hexp : (-1 : ZMod p) * dsfPhase p r (j + 1) + dsfPhase p r j = (-r) * j := by
      calc (-1 : ZMod p) * dsfPhase p r (j + 1) + dsfPhase p r j
          = dsfPhase p r j - dsfPhase p r (j + 1) := by ring
        _ = (-r) * j := dsfPhase_sub_succ p hp r j
    rw [hexp]
  · simp [hkj]

private lemma dsfMatrix_conjTranspose_mul (p : ℕ) [NeZero p] (r : ZMod p) :
    (dsfMatrix p r)ᴴ * dsfMatrix p r = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [dsfMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Pi.star_apply, star_pow, omegaP_star, ← mul_pow,
      inv_mul_cancel₀ (omegaP_ne_zero p), one_pow, Matrix.one_apply_eq]
  · simp [dsfMatrix, hij]

/-- Unitarity of the DSF translated shift operator `dsfTransOp p r` (line 633). -/
theorem dsfTransOp_mem_unitaryGroup (p : ℕ) [NeZero p] (r : ZMod p) :
    dsfTransOp p r ∈ Matrix.unitaryGroup (ZMod p) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  calc (dsfTransOp p r)ᴴ * dsfTransOp p r
      = ((dsfMatrix p r)ᴴ * (shiftP p)ᴴ * dsfMatrix p r) *
          ((dsfMatrix p r)ᴴ * shiftP p * dsfMatrix p r) := by
        simp only [dsfTransOp, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          mul_assoc]
    _ = (dsfMatrix p r)ᴴ * (shiftP p)ᴴ * (dsfMatrix p r * (dsfMatrix p r)ᴴ) *
          shiftP p * dsfMatrix p r := by simp only [mul_assoc]
    _ = (dsfMatrix p r)ᴴ * ((shiftP p)ᴴ * shiftP p) * dsfMatrix p r := by
        rw [dsfMatrix_mul_conjTranspose, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [shiftP_unitary, mul_one, dsfMatrix_conjTranspose_mul]

private lemma shiftP_pow_apply (p : ℕ) [NeZero p] (m : ℕ) (k j : ZMod p) :
    ((shiftP p) ^ m) k j = if k = j + (m : ZMod p) then 1 else 0 := by
  induction m generalizing k j with
  | zero =>
    simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, shiftP, Matrix.of_apply]
    rw [Finset.sum_eq_single (j + 1)]
    · simp only [ite_true, mul_one, Nat.cast_succ]
      congr 1
      exact propext ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    · intro x _ hx
      simp [hx]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

private lemma dsfTransOp_pow (p : ℕ) [NeZero p] (r : ZMod p) (m : ℕ) :
    (dsfTransOp p r) ^ m = (dsfMatrix p r)ᴴ * (shiftP p) ^ m * dsfMatrix p r := by
  induction m with
  | zero =>
    simp [dsfMatrix_conjTranspose_mul]
  | succ m ih =>
    calc (dsfTransOp p r) ^ (m + 1)
        = (dsfTransOp p r) ^ m * dsfTransOp p r := pow_succ _ m
      _ = ((dsfMatrix p r)ᴴ * (shiftP p) ^ m * dsfMatrix p r) *
            ((dsfMatrix p r)ᴴ * shiftP p * dsfMatrix p r) := by rw [ih, dsfTransOp]
      _ = (dsfMatrix p r)ᴴ * (shiftP p) ^ m * (dsfMatrix p r * (dsfMatrix p r)ᴴ) *
            shiftP p * dsfMatrix p r := by simp only [mul_assoc]
      _ = (dsfMatrix p r)ᴴ * ((shiftP p) ^ m * shiftP p) * dsfMatrix p r := by
          rw [dsfMatrix_mul_conjTranspose, mul_one]; simp only [mul_assoc]
      _ = (dsfMatrix p r)ᴴ * (shiftP p) ^ (m + 1) * dsfMatrix p r := by rw [← pow_succ]

/-- Periodicity `(dsfTransOp p r) ^ p = 1` of the DSF translated shift operator (line 633). -/
theorem dsfTransOp_pow_card (p : ℕ) [Fact (Nat.Prime p)] (r : ZMod p) :
    (dsfTransOp p r) ^ p = 1 := by
  have hp_ne : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  have : NeZero p := ⟨hp_ne⟩
  have hshift_p : (shiftP p) ^ p = 1 := by
    ext k j
    rw [shiftP_pow_apply, ZMod.natCast_self, add_zero, Matrix.one_apply]
  rw [dsfTransOp_pow, hshift_p, mul_one, dsfMatrix_conjTranspose_mul]

/-- Additive power law `(dsfTransOp p r) ^ (k₁ + k₂).val = (dsfTransOp p r) ^ k₁.val *
(dsfTransOp p r) ^ k₂.val` on `ZMod p` (line 633). -/
theorem dsfTransOp_pow_val_add (p : ℕ) [Fact (Nat.Prime p)] (r k₁ k₂ : ZMod p) :
    (dsfTransOp p r) ^ (k₁ + k₂).val =
      (dsfTransOp p r) ^ k₁.val * (dsfTransOp p r) ^ k₂.val :=
  TauCeti.pow_val_add (dsfTransOp_pow_card p r) k₁ k₂

/-- Unitary representation `Multiplicative (ZMod p) →* Matrix.unitaryGroup (ZMod p) ℂ` generated
by the powers $k \mapsto \tilde{U}(r)^{k.\mathrm{val}}$ of the DSF translated shift operator
(Section 4.3, line 633). -/
def dsfTransOpPowHom (p : ℕ) [Fact (Nat.Prime p)] (r : ZMod p) :
    Multiplicative (ZMod p) →* Matrix.unitaryGroup (ZMod p) ℂ where
  toFun k :=
    have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
    ⟨(dsfTransOp p r) ^ (Multiplicative.toAdd k).val,
      Submonoid.pow_mem _ (dsfTransOp_mem_unitaryGroup p r) _⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' k₁ k₂ := by
    apply Subtype.ext
    simp only [Submonoid.coe_mul, toAdd_mul]
    exact dsfTransOp_pow_val_add p r (Multiplicative.toAdd k₁) (Multiplicative.toAdd k₂)

/-- Discrete Fourier basis vector on $\mathrm{ZMod}\,p$ indexed by $k \in \mathrm{ZMod}\,p$. -/
def fourierVec (p : ℕ) (k : ZMod p) : EuclideanSpace ℂ (ZMod p) :=
  WithLp.toLp 2 fun m : ZMod p ↦ (Real.sqrt p : ℂ)⁻¹ * omegaP p ^ ((-k * m).val)

@[simp]
lemma fourierVec_apply (p : ℕ) (k m : ZMod p) :
    fourierVec p k m = (Real.sqrt p : ℂ)⁻¹ * omegaP p ^ ((-k * m).val) := by rfl

private lemma orthonormal_fourierVec (p : ℕ) [Fact (Nat.Prime p)] :
    Orthonormal ℂ (fourierVec p) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_ne : p ≠ 0 := hp_prime.ne_zero
  have hpow : omegaP p ^ p = 1 := (isPrimitiveRoot_omegaP p).pow_eq_one
  have hsqrt_sq : star ((Real.sqrt p : ℂ)⁻¹) * (Real.sqrt p : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg p),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [orthonormal_iff_ite]
  intro j k
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hterm : ∀ m : ZMod p,
      (fourierVec p k).ofLp m * star ((fourierVec p j).ofLp m) =
        (p : ℂ)⁻¹ * omegaP p ^ ((j - k) * m).val := fun m ↦ by
    rw [mul_comm]
    simp only [fourierVec, star_mul]
    have hexp1 : (-1 : ZMod p) * (-j * m) = j * m := by ring
    have hexp2 : j * m + (-k * m) = (j - k) * m := by ring
    calc (star (omegaP p ^ (-j * m).val) * star ((Real.sqrt p : ℂ)⁻¹)) *
            ((Real.sqrt p : ℂ)⁻¹ * omegaP p ^ (-k * m).val)
        = (star ((Real.sqrt p : ℂ)⁻¹) * (Real.sqrt p : ℂ)⁻¹) *
            ((star (omegaP p)) ^ (-j * m).val * omegaP p ^ (-k * m).val) := by
          rw [star_pow]; ring
      _ = (p : ℂ)⁻¹ * (omegaP p ^ (j * m).val * omegaP p ^ (-k * m).val) := by
          rw [hsqrt_sq, omegaP_star, ← TauCeti.pow_val_neg_one hpow,
            ← TauCeti.pow_val_mul hpow (-1) (-j * m), hexp1]
      _ = (p : ℂ)⁻¹ * omegaP p ^ ((j - k) * m).val := by
          rw [← TauCeti.pow_val_add hpow, hexp2]
  change (∑ m : ZMod p, (fourierVec p k).ofLp m * star ((fourierVec p j).ofLp m)) = _
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m]
  rw [← Finset.mul_sum]
  by_cases hjk : j = k
  · subst hjk
    have hsum1 : (∑ m : ZMod p, omegaP p ^ ((j - j) * m).val) = (p : ℂ) := by
      have h0 : ∀ m : ZMod p, ((j - j) * m).val = 0 := fun m ↦ by
        rw [sub_self, zero_mul, ZMod.val_zero]
      simp_rw [h0, pow_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    simp only [ite_true, hsum1]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp_ne : (p : ℂ) ≠ 0)
  · rw [ite_eq_right hjk]
    have hval_pos : 0 < (j - k).val := ZMod.val_pos.mpr (sub_ne_zero.mpr hjk)
    have hgcd : Nat.gcd (j - k).val p = 1 :=
      (hp_prime.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hval_pos (ZMod.val_lt _))).symm
    have hinv : (j - k) * (j - k)⁻¹ = 1 := by
      simpa [hgcd] using ZMod.mul_inv_eq_gcd (j - k)
    let mulEquiv : ZMod p ≃ ZMod p :=
      { toFun := fun m ↦ (j - k) * m
        invFun := fun n ↦ (j - k)⁻¹ * n
        left_inv := fun m ↦ by dsimp only; rw [← mul_assoc, mul_comm (j - k)⁻¹, hinv, one_mul]
        right_inv := fun n ↦ by dsimp only; rw [← mul_assoc, hinv, one_mul] }
    have hbij : ∑ m : ZMod p, omegaP p ^ ((j - k) * m).val =
        ∑ n : ZMod p, omegaP p ^ n.val :=
      Equiv.sum_comp mulEquiv (fun n : ZMod p ↦ omegaP p ^ n.val)
    have hrange : ∑ n : ZMod p, omegaP p ^ n.val = ∑ n ∈ Finset.range p, omegaP p ^ n := by
      have : NeZero p := ⟨hp_ne⟩
      exact Finset.sum_bij (fun n _ ↦ n.val) (fun n _ ↦ Finset.mem_range.mpr (ZMod.val_lt n))
        (fun a _ b _ h ↦ ZMod.val_injective p h)
        (fun m hm ↦ ⟨m, Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)⟩)
        (fun _ _ ↦ rfl)
    have hgeom : (omegaP p - 1) * ∑ n ∈ Finset.range p, omegaP p ^ n = 0 := by
      rw [mul_comm, geom_sum_mul, hpow, sub_self]
    have hne1 : omegaP p - 1 ≠ 0 :=
      sub_ne_zero.mpr ((isPrimitiveRoot_omegaP p).ne_one hp_prime.one_lt)
    rw [hbij, hrange, (mul_eq_zero.mp hgeom).resolve_left hne1, mul_zero]

private lemma shiftP_mulVec_fourierVec (p : ℕ) [Fact (Nat.Prime p)] (k : ZMod p) :
    shiftP p *ᵥ (fourierVec p k).ofLp = (omegaP p ^ k.val) • (fourierVec p k).ofLp := by
  have hpow : omegaP p ^ p = 1 := (isPrimitiveRoot_omegaP p).pow_eq_one
  ext m
  simp only [shiftP, fourierVec, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single (m - 1)]
  · simp only [sub_add_cancel, ite_true, one_mul]
    have hexp : omegaP p ^ (-k * (m - 1)).val = omegaP p ^ k.val * omegaP p ^ (-k * m).val := by
      rw [← TauCeti.pow_val_add hpow]
      have hadd : k + (-k * m) = -k * (m - 1) := by ring
      rw [hadd]
    rw [hexp]; ring
  · intro j _ hj
    have hne : m ≠ j + 1 := fun h ↦ hj (eq_sub_of_add_eq h.symm)
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ (m - 1)) hm

/-- Underlying vector family for `weylMUB p`. -/
def weylMUBVec (p : ℕ) [Fact (Nat.Prime p)] :
    Option (ZMod p) → ZMod p → EuclideanSpace ℂ (ZMod p)
  | none, j => EuclideanSpace.basisFun (ZMod p) ℂ j
  | some r, j => WithLp.toLp 2 ((dsfMatrix p (-r))ᴴ *ᵥ (fourierVec p j).ofLp)

/-- Orthonormality of each basis in `weylMUBVec p`. -/
lemma orthonormal_weylMUBVec (p : ℕ) [Fact (Nat.Prime p)] (α : Option (ZMod p)) :
    Orthonormal ℂ (weylMUBVec p α) := by
  cases α with
  | none => exact (EuclideanSpace.basisFun (ZMod p) ℂ).orthonormal
  | some r =>
    rw [orthonormal_iff_ite]
    intro j k
    have hunit : ((dsfMatrix p (-r))ᴴ)ᴴ * (dsfMatrix p (-r))ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]
      exact dsfMatrix_mul_conjTranspose p (-r)
    rw [weylMUBVec, weylMUBVec, inner_mulVec_mulVec_of_unitary hunit]
    exact (orthonormal_iff_ite.mp (orthonormal_fourierVec p)) j k

/-- Explicit family of $p + 1$ orthonormal bases `weylMUB p : Option (ZMod p) →
OrthonormalBasis (ZMod p) ℂ (EuclideanSpace ℂ (ZMod p))` formed by the computational basis (`none`)
and the DSF-transformed discrete Fourier bases (`some r`). -/
def weylMUB (p : ℕ) [Fact (Nat.Prime p)] :
    Option (ZMod p) → OrthonormalBasis (ZMod p) ℂ (EuclideanSpace ℂ (ZMod p)) :=
  fun α ↦ mkOrthonormalBasisOfCard (orthonormal_weylMUBVec p α) (by simp [ZMod.card])

@[simp]
lemma weylMUB_apply (p : ℕ) [Fact (Nat.Prime p)] (α : Option (ZMod p)) (j : ZMod p) :
    weylMUB p α j = weylMUBVec p α j :=
  mkOrthonormalBasisOfCard_apply (orthonormal_weylMUBVec p α) (by simp [ZMod.card]) j

/-- Each vector of `weylMUB p none` is an eigenvector of the clock unitary `clockP p`. -/
theorem weylMUB_none_eigenvector (p : ℕ) [Fact (Nat.Prime p)] (j : ZMod p) :
    clockP p *ᵥ (weylMUB p none j).ofLp = (omegaP p ^ j.val) • (weylMUB p none j).ofLp := by
  rw [weylMUB_apply, weylMUBVec]
  ext k
  simp only [clockP, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

/-- For odd prime $p$, each vector of `weylMUB p (some r)` is an eigenvector of `dsfTransOp p (-r)`
(and hence of $X_p Z_p^{r.\mathrm{val}}$). -/
theorem weylMUB_some_eigenvector (p : ℕ) [Fact (Nat.Prime p)] (r j : ZMod p) :
    dsfTransOp p (-r) *ᵥ (weylMUB p (some r) j).ofLp =
      (omegaP p ^ j.val) • (weylMUB p (some r) j).ofLp := by
  rw [weylMUB_apply, weylMUBVec]
  have hmul : dsfTransOp p (-r) * (dsfMatrix p (-r))ᴴ = (dsfMatrix p (-r))ᴴ * shiftP p := by
    rw [dsfTransOp, mul_assoc, dsfMatrix_mul_conjTranspose, mul_one]
  calc dsfTransOp p (-r) *ᵥ ((dsfMatrix p (-r))ᴴ *ᵥ (fourierVec p j).ofLp)
      = (dsfTransOp p (-r) * (dsfMatrix p (-r))ᴴ) *ᵥ (fourierVec p j).ofLp :=
        Matrix.mulVec_mulVec (fourierVec p j).ofLp (dsfTransOp p (-r)) (dsfMatrix p (-r))ᴴ
    _ = ((dsfMatrix p (-r))ᴴ * shiftP p) *ᵥ (fourierVec p j).ofLp := by rw [hmul]
    _ = (dsfMatrix p (-r))ᴴ *ᵥ (shiftP p *ᵥ (fourierVec p j).ofLp) :=
        (Matrix.mulVec_mulVec (fourierVec p j).ofLp (dsfMatrix p (-r))ᴴ (shiftP p)).symm
    _ = (dsfMatrix p (-r))ᴴ *ᵥ ((omegaP p ^ j.val) • (fourierVec p j).ofLp) := by
        rw [shiftP_mulVec_fourierVec]
    _ = (omegaP p ^ j.val) • ((dsfMatrix p (-r))ᴴ *ᵥ (fourierVec p j).ofLp) :=
        Matrix.mulVec_smul _ _ _

/-- For every odd prime $p$, the $p + 1$ explicit bases `weylMUB p` are pairwise mutually
unbiased: $|\langle B_\alpha(j), B_\beta(k) \rangle|^2 = 1/p$ for all $\alpha \ne \beta$. -/
theorem isMutuallyUnbiased_weylMUB (p : ℕ) [Fact (Nat.Prime p)] (hp : p ≠ 2) :
    ∀ α β : Option (ZMod p), α ≠ β →
      ∀ j k : ZMod p, ‖⟪weylMUB p α j, weylMUB p β k⟫_ℂ‖ ^ 2 = (1 : ℝ) / p := by
  refine weyl_mub_of_commutation (isPrimitiveRoot_omegaP p).inv (shiftP_unitary p)
    (clockP_unitary p) (shiftP_mul_clockP p) (weylMUB p) (fun _ j ↦ omegaP p ^ j.val)
    (weylMUB_none_eigenvector p) (fun r j ↦ ?_)
  have hOp : shiftP p * clockP p ^ r.val = dsfTransOp p (-r) := by
    rw [dsfTransOp_eq_shift_mul_clock_pow p hp (-r), neg_neg]
  rw [hOp]
  exact weylMUB_some_eigenvector p r j

/-- `IsMutuallyUnbiased` formulation of `isMutuallyUnbiased_weylMUB` on
$\mathbb{C}^p \simeq \ell^2(\mathrm{Fin}\,p)$. -/
theorem isMutuallyUnbiased_weylMUB_fin (p : ℕ) [Fact (Nat.Prime p)] (hp : p ≠ 2) :
    IsMutuallyUnbiased
      (fun a : Fin (p + 1) ↦ reindexZModBasis (weylMUB p ((optionZModEquivFin p).symm a))) := by
  refine isMutuallyUnbiased_of_commutation (isPrimitiveRoot_omegaP p).inv (shiftP_unitary p)
    (clockP_unitary p) (shiftP_mul_clockP p) (weylMUB p) (fun _ j ↦ omegaP p ^ j.val)
    (weylMUB_none_eigenvector p) (fun r j ↦ ?_)
  have hOp : shiftP p * clockP p ^ r.val = dsfTransOp p (-r) := by
    rw [dsfTransOp_eq_shift_mul_clock_pow p hp (-r), neg_neg]
  rw [hOp]
  exact weylMUB_some_eigenvector p r j

end RepairedDSF

attribute [nolint defsWithUnderscore] clockP dsfMatrix dsfPhase dsfTransOp dsfTransOpPowHom
  euclideanZModEquivFin fourierVec mkOrthonormalBasisOfCard omegaP optionZModEquivFin
  reindexZModBasis shiftP weylMUB weylMUBVec

end Papers.arxiv_2205_00170
