module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Grover, Sushil Singla, "A distance
   formula for tuples of operators", arXiv:2206.01503, https://arxiv.org/abs/2206.01503, DOI:
   https://doi.org/10.1016/j.laa.2022.06.002. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01503.GeneralTuples

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Concrete Examples and Errata Witnesses for Tuple Variance and Numerical Ranges

This module formalizes Examples 1 and 2 from Section 2 of Priyanka Grover and Sushil Singla,
*A distance formula for tuples of operators* (`arXiv:2206.01503`), together with explicit witness
tuples documenting the source discrepancies in `README.md#formalization-notes`, all proved under
standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2206_01503.pauliTuple`, `Papers.arxiv_2206_01503.pauliPaddedTuple`,
  `Papers.arxiv_2206_01503.pairExample1`,
  `Papers.arxiv_2206_01503.exists_supTupleVariance_lt_distScalarTuple_sq_of_two_le`:
  Example 1 (`main.tex:260-285`), exhibiting strict inequality
  $\sup_{\|x\|=1} \mathrm{var}_x(\boldsymbol{A}) < \mathrm{dist}(\boldsymbol{A},
  \mathbb{C}^d \boldsymbol{I})^2$ for every $d \ge 2$ via the $d = 3$ Pauli tuple (variance $2 < 3
  = \mathrm{dist}^2$), $I_2$-padded extensions for $d > 3$, and the non-normal $d = 2$ pair
  (variance $4/3 < 3/2 \le \mathrm{dist}^2$).
- `Papers.arxiv_2206_01503.example2Tuple`,
  `Papers.arxiv_2206_01503.bestScalarApprox_example2Tuple`,
  `Papers.arxiv_2206_01503.not_convex_jointMaximalNumericalRange_centered_example2Tuple`,
  `Papers.arxiv_2206_01503.supTupleVariance_example2Tuple_eq_dist_sq`: Example 2
  (`main.tex:358-367`), showing that $W_0(\boldsymbol{A}^0)$ need not be convex even when the
  variance-distance equality $\sup_{\|x\|=1} \mathrm{var}_x(\boldsymbol{A}) =
  \mathrm{dist}(\boldsymbol{A}, \mathbb{C}^d \boldsymbol{I})^2$ holds.
- `Papers.arxiv_2206_01503.choCounterexampleTuple`,
  `Papers.arxiv_2206_01503.convex_jointNumericalRange_choCounterexampleTuple`,
  `Papers.arxiv_2206_01503.not_convex_jointMaximalNumericalRange_choCounterexampleTuple`:
  explicit $3 \times 3$ matrix pair whose joint numerical range $W(\boldsymbol{A})$ is a convex
  Euclidean ball while its maximal numerical range $W_0(\boldsymbol{A})$ is the non-convex
  boundary sphere (refuting the Chō implication cited at `main.tex:135, 353, 383`).
- `Papers.arxiv_2206_01503.ambientCompressionWitness`: explicit witness showing that
  $\mathcal{V}(\boldsymbol{A})$ must compress to the maximal eigenspace $E = \mathrm{ran}(P)$
  rather than ambient space (`main.tex:129`).

## Source correspondence

Corresponds to `main.tex`:
- Example 1 (`main.tex:258-285`): `pauliTuple`, `tupleVariance_pauliTuple_eq_two`,
  `distScalarTuple_sq_pauliTuple_eq_three`, `pauliPaddedTuple`,
  `supTupleVariance_lt_distScalarTuple_sq_pauliPaddedTuple`, `pairExample1`,
  `supTupleVariance_pairExample1_eq`, `distScalarTuple_sq_pairExample1_ge`,
  `exists_supTupleVariance_lt_distScalarTuple_sq_of_two_le`.
- Example 2 (`main.tex:358-367`): `example2Tuple`, `bestScalarApprox_example2Tuple`,
  `distScalarTuple_example2Tuple_eq_one`,
  `not_convex_jointMaximalNumericalRange_centered_example2Tuple`,
  `supTupleVariance_example2Tuple_eq_dist_sq`.

## Formalization Notes

Witnesses `choCounterexampleTuple` (`main.tex:135, 353, 383`) and `ambientCompressionWitness`
(`main.tex:129`) verify the exact scope corrections recorded in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2206_01503

open ContinuousLinearMap Set
open scoped InnerProductSpace Matrix ComplexConjugate

/-! ### 1. Example 1: Strict Inequality `supTupleVariance < distScalarTuple ^ 2` for `d ≥ 2` -/

section Example1

/-- The $d = 3$ Pauli spin matrix tuple (`main.tex:260`):
$A_0 = \begin{bmatrix}0 & 1 \\ 1 & 0\end{bmatrix}$,
$A_1 = \begin{bmatrix}0 & -i \\ i & 0\end{bmatrix}$,
$A_2 = \begin{bmatrix}1 & 0 \\ 0 & -1\end{bmatrix}$. -/
def pauliTuple : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Matrix.of ![![0, 1], ![1, 0]],
    Matrix.of ![![0, -Complex.I], ![Complex.I, 0]],
    Matrix.of ![![1, 0], ![0, -1]]]

private lemma norm_sq_fin2_unit {x : EuclideanSpace ℂ (Fin 2)} (hx : ‖x‖ = 1) :
    ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq x
  rw [hx, one_pow, Fin.sum_univ_two] at h
  exact h.symm

private lemma conj_mul_self_eq_norm_sq (a : ℂ) : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]

private lemma pauliTuple_apply_norm_sq (x : EuclideanSpace ℂ (Fin 2)) :
    ‖columnOp (matrixTupleCLM pauliTuple) x‖ ^ 2 = 3 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
  rw [norm_columnOp_apply_sq, Fin.sum_univ_three]
  have h0 : ‖matrixTupleCLM pauliTuple 0 x‖ ^ 2 = ‖x 1‖ ^ 2 + ‖x 0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, matrixTupleCLM_apply,
      Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
    simp [pauliTuple, Fin.sum_univ_two]
  have h1 : ‖matrixTupleCLM pauliTuple 1 x‖ ^ 2 = ‖x 1‖ ^ 2 + ‖x 0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, matrixTupleCLM_apply,
      Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
    simp [pauliTuple, Fin.sum_univ_two, Complex.norm_I]
  have h2 : ‖matrixTupleCLM pauliTuple 2 x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, matrixTupleCLM_apply,
      Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
    simp [pauliTuple, Fin.sum_univ_two]
  rw [h0, h1, h2]
  ring

private lemma pauliTuple_inner_sum_sq (x : EuclideanSpace ℂ (Fin 2)) :
    ∑ j : Fin 3, ‖⟪x, matrixTupleCLM pauliTuple j x⟫_ℂ‖ ^ 2 =
      (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ^ 2 := by
  rw [Fin.sum_univ_three]
  have hi0 : ⟪x, matrixTupleCLM pauliTuple 0 x⟫_ℂ = conj (x 0) * x 1 + conj (x 1) * x 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, matrixTupleCLM_apply,
      Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
    simp [pauliTuple, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]
  have hi1 : ⟪x, matrixTupleCLM pauliTuple 1 x⟫_ℂ =
      Complex.I * (conj (x 1) * x 0 - conj (x 0) * x 1) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, matrixTupleCLM_apply,
      Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
    simp [pauliTuple, Fin.sum_univ_two, RCLike.inner_apply]
    ring
  have hi2 : ⟪x, matrixTupleCLM pauliTuple 2 x⟫_ℂ =
      ((‖x 0‖ ^ 2 - ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, matrixTupleCLM_apply,
      Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
    have hsub : ((‖x 0‖ ^ 2 : ℝ) : ℂ) + -(x 1 * conj (x 1)) =
        ((‖x 0‖ ^ 2 - ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm (x 1), conj_mul_self_eq_norm_sq]
      push_cast
      ring
    simpa [pauliTuple, Fin.sum_univ_two, RCLike.inner_apply] using hsub
  have hsum01 : ‖⟪x, matrixTupleCLM pauliTuple 0 x⟫_ℂ‖ ^ 2 +
      ‖⟪x, matrixTupleCLM pauliTuple 1 x⟫_ℂ‖ ^ 2 = 4 * ‖x 0‖ ^ 2 * ‖x 1‖ ^ 2 := by
    rw [hi0, hi1, norm_mul, Complex.norm_I, one_mul, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    set a := conj (x 0) * x 1
    set b := conj (x 1) * x 0
    have hab : ‖a‖ ^ 2 = ‖x 0‖ ^ 2 * ‖x 1‖ ^ 2 ∧ ‖b‖ ^ 2 = ‖x 0‖ ^ 2 * ‖x 1‖ ^ 2 := by
      simp [a, b, mul_pow, mul_comm]
    have hre : a.re * b.re + a.im * b.im = (a * conj b).re := by
      simp [Complex.mul_re]
    have hna : a.re * a.re + a.im * a.im = ‖a‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hnb : b.re * b.re + b.im * b.im = ‖b‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hsum_add : (a + b).re * (a + b).re + (a + b).im * (a + b).im =
        ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * conj b).re := by
      simp only [Complex.add_re, Complex.add_im]
      linarith
    have hsum_sub : (b - a).re * (b - a).re + (b - a).im * (b - a).im =
        ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * conj b).re := by
      simp only [Complex.sub_re, Complex.sub_im]
      linarith
    rw [hsum_add, hsum_sub, hab.1, hab.2]
    ring
  have h2 : ‖⟪x, matrixTupleCLM pauliTuple 2 x⟫_ℂ‖ ^ 2 = (‖x 0‖ ^ 2 - ‖x 1‖ ^ 2) ^ 2 := by
    rw [hi2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hsum01, h2]
  ring

/-- For the Pauli tuple (`main.tex:268`), `tupleVariance (matrixTupleCLM pauliTuple) x = 2` on
every unit vector `x : EuclideanSpace ℂ (Fin 2)`, hence `supTupleVariance ... = 2`. -/
theorem tupleVariance_pauliTuple_eq_two {x : EuclideanSpace ℂ (Fin 2)} (hx : ‖x‖ = 1) :
    tupleVariance (matrixTupleCLM pauliTuple) x = 2 := by
  rw [tupleVariance_def, pauliTuple_apply_norm_sq, pauliTuple_inner_sum_sq, norm_sq_fin2_unit hx]
  norm_num

theorem supTupleVariance_pauliTuple_eq_two :
    supTupleVariance (matrixTupleCLM pauliTuple) = 2 := by
  rw [supTupleVariance_def]
  refine le_antisymm (csSup_le (nonempty_image_tupleVariance_unitSphere _) ?_)
    (le_csSup (bddAbove_image_tupleVariance_unitSphere _) ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact (tupleVariance_pauliTuple_eq_two hx).le
  · refine ⟨EuclideanSpace.single 0 1, by simp, tupleVariance_pauliTuple_eq_two (by simp)⟩

private lemma norm_one_sub_sq_add_norm_one_add_sq (w : ℂ) :
    ‖(1 : ℂ) - w‖ ^ 2 + ‖(1 : ℂ) + w‖ ^ 2 = 2 + 2 * ‖w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im]
  ring

/-- For the Pauli tuple (`main.tex:260-265`), `distScalarTuple (matrixTupleCLM pauliTuple) ^ 2 = 3`,
strictly larger than `supTupleVariance (matrixTupleCLM pauliTuple) = 2`. -/
theorem distScalarTuple_sq_pauliTuple_eq_three :
    distScalarTuple (matrixTupleCLM pauliTuple) ^ 2 = 3 := by
  have hle : distScalarTuple (matrixTupleCLM pauliTuple) ^ 2 ≤ 3 := by
    have hd := distScalarTuple_le_norm_columnOp (matrixTupleCLM pauliTuple)
    have hnorm3 : ‖columnOp (matrixTupleCLM pauliTuple)‖ ^ 2 = 3 := by
      refine le_antisymm ?_ ?_
      · have hop : ‖columnOp (matrixTupleCLM pauliTuple)‖ ≤ Real.sqrt 3 := by
          refine opNorm_le_bound _ (Real.sqrt_nonneg 3) fun x ↦ ?_
          rw [← Real.sqrt_sq (norm_nonneg _), Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          rw [pauliTuple_apply_norm_sq, mul_comm 3, ← Fin.sum_univ_two (fun i ↦ ‖x i‖ ^ 2),
            ← EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num)]
          ring_nf
          exact le_rfl
        calc ‖columnOp (matrixTupleCLM pauliTuple)‖ ^ 2
            ≤ (Real.sqrt 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
          _ = 3 := Real.sq_sqrt (by norm_num)
      · let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
        have he0 : ‖e0‖ = 1 := by simp [e0]
        have h1 := (columnOp (matrixTupleCLM pauliTuple)).le_opNorm e0
        rw [he0, mul_one] at h1
        have hsq : ‖columnOp (matrixTupleCLM pauliTuple) e0‖ ^ 2 ≤
            ‖columnOp (matrixTupleCLM pauliTuple)‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        have he0_val : ‖columnOp (matrixTupleCLM pauliTuple) e0‖ ^ 2 = 3 := by
          rw [pauliTuple_apply_norm_sq, norm_sq_fin2_unit he0, mul_one]
        linarith
    calc distScalarTuple (matrixTupleCLM pauliTuple) ^ 2
        ≤ ‖columnOp (matrixTupleCLM pauliTuple)‖ ^ 2 :=
          pow_le_pow_left₀ (distScalarTuple_nonneg _) hd 2
      _ = 3 := hnorm3
  have hge : ∀ z : EuclideanSpace ℂ (Fin 3),
      3 ≤ ‖columnOp (shiftScalar (matrixTupleCLM pauliTuple) z)‖ ^ 2 := by
    intro z
    let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have he1 : ‖e1‖ = 1 := by simp [e1]
    have hbd0 : ‖columnOp (shiftScalar (matrixTupleCLM pauliTuple) z) e0‖ ^ 2 ≤
        ‖columnOp (shiftScalar (matrixTupleCLM pauliTuple) z)‖ ^ 2 := by
      have h := (columnOp (shiftScalar (matrixTupleCLM pauliTuple) z)).le_opNorm e0
      rw [he0, mul_one] at h
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    have hbd1 : ‖columnOp (shiftScalar (matrixTupleCLM pauliTuple) z) e1‖ ^ 2 ≤
        ‖columnOp (shiftScalar (matrixTupleCLM pauliTuple) z)‖ ^ 2 := by
      have h := (columnOp (shiftScalar (matrixTupleCLM pauliTuple) z)).le_opNorm e1
      rw [he1, mul_one] at h
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    have hv0 : ‖columnOp (shiftScalar (matrixTupleCLM pauliTuple) z) e0‖ ^ 2 =
        ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + 2 + ‖(1 : ℂ) - z 2‖ ^ 2 := by
      rw [norm_columnOp_apply_sq, Fin.sum_univ_three]
      simp [shiftScalar_apply, matrixTupleCLM_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        e0, pauliTuple]
      ring
    have hv1 : ‖columnOp (shiftScalar (matrixTupleCLM pauliTuple) z) e1‖ ^ 2 =
        ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + 2 + ‖(1 : ℂ) + z 2‖ ^ 2 := by
      have h0 : ‖columnOp (shiftScalar (matrixTupleCLM pauliTuple) z) e1‖ ^ 2 =
          ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + 2 + ‖(-1 : ℂ) - z 2‖ ^ 2 := by
        rw [norm_columnOp_apply_sq, Fin.sum_univ_three]
        simp [shiftScalar_apply, matrixTupleCLM_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          e1, pauliTuple]
        ring
      rw [h0, show (-1 : ℂ) - z 2 = -((1 : ℂ) + z 2) by ring, norm_neg]
    have hsum_z2 := norm_one_sub_sq_add_norm_one_add_sq (z 2)
    nlinarith [sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖, sq_nonneg ‖z 2‖]
  have hge_dist : 3 ≤ distScalarTuple (matrixTupleCLM pauliTuple) ^ 2 := by
    have hrt : Real.sqrt 3 ≤ distScalarTuple (matrixTupleCLM pauliTuple) := by
      rw [distScalarTuple_def]
      refine le_ciInf fun z ↦ ?_
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (hge z)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg 3) hrt 2
    rwa [Real.sq_sqrt (by norm_num)] at hsq
  linarith

/-- Padded Pauli tuple `(A₁, A₂, A₃, I₂, ..., I₂)` for any length `d` (`main.tex:270`). -/
def pauliPaddedTuple (d : ℕ) : Fin d → Matrix (Fin 2) (Fin 2) ℂ :=
  fun j ↦ if h : j.1 < 3 then pauliTuple ⟨j.1, h⟩ else 1

/-- For every `d ≥ 3`, `pauliPaddedTuple d` satisfies `supTupleVariance = 2 < 3 ≤ dist^2`
(`main.tex:270`). -/
theorem supTupleVariance_lt_distScalarTuple_sq_pauliPaddedTuple {d : ℕ} (hd : 3 ≤ d) :
    supTupleVariance (matrixTupleCLM (pauliPaddedTuple d)) = 2 ∧
      3 ≤ distScalarTuple (matrixTupleCLM (pauliPaddedTuple d)) ^ 2 ∧
      supTupleVariance (matrixTupleCLM (pauliPaddedTuple d)) <
        distScalarTuple (matrixTupleCLM (pauliPaddedTuple d)) ^ 2 := by
  let A := matrixTupleCLM (pauliPaddedTuple d)
  have hvar_eq : ∀ x : EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 → tupleVariance A x = 2 := by
    intro x hx
    rw [tupleVariance_eq_sum_norm_sub_sq hx]
    let f : Fin d → ℝ := fun j ↦ ‖A j x - ⟪x, A j x⟫_ℂ • x‖ ^ 2
    have hf_ge3 : ∀ j : Fin d, 3 ≤ j.1 → f j = 0 := fun j hj ↦ by
      have hnot : ¬ j.1 < 3 := not_lt.mpr hj
      have hAj : A j = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
        ext v a
        simp [A, matrixTupleCLM_apply, pauliPaddedTuple, hnot]
      simp [f, hAj, hx]
    have hsum : ∑ j : Fin d, f j = ∑ k : Fin 3,
        ‖matrixTupleCLM pauliTuple k x - ⟪x, matrixTupleCLM pauliTuple k x⟫_ℂ • x‖ ^ 2 := by
      let incl : Fin 3 ↪ Fin d := ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 hd⟩,
        fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map incl))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : (incl k).1 < 3 := k.2
        have hk' : (⟨(incl k).1, hk⟩ : Fin 3) = k := Fin.ext rfl
        have hAk : A (incl k) = matrixTupleCLM pauliTuple k := by
          ext v a; simp [A, matrixTupleCLM_apply, pauliPaddedTuple, hk, hk']
        simp [f, hAk]
      · intro j _ hj
        apply hf_ge3
        by_contra hlt
        rw [not_le] at hlt
        exact hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [hsum, ← tupleVariance_eq_sum_norm_sub_sq hx, tupleVariance_pauliTuple_eq_two hx]
  have hsup : supTupleVariance A = 2 := by
    rw [supTupleVariance_def]
    refine le_antisymm (csSup_le (nonempty_image_tupleVariance_unitSphere A) ?_)
      (le_csSup (bddAbove_image_tupleVariance_unitSphere A)
        ⟨EuclideanSpace.single 0 1, by simp, hvar_eq _ (by simp)⟩)
    rintro _ ⟨x, hx, rfl⟩
    exact (hvar_eq x hx).le
  have hdist : 3 ≤ distScalarTuple A ^ 2 := by
    have hrt : Real.sqrt 3 ≤ distScalarTuple A := by
      rw [distScalarTuple_def]
      refine le_ciInf fun z ↦ ?_
      rw [← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      let z3 : EuclideanSpace ℂ (Fin 3) :=
        WithLp.toLp 2 fun k ↦ z ⟨k.1, lt_of_lt_of_le k.2 hd⟩
      have hle_z3 : ‖columnOp (shiftScalar (matrixTupleCLM pauliTuple) z3)‖ ^ 2 ≤
          ‖columnOp (shiftScalar A z)‖ ^ 2 := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
        refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
        have hsq : ‖columnOp (shiftScalar (matrixTupleCLM pauliTuple) z3) x‖ ^ 2 ≤
            ‖columnOp (shiftScalar A z) x‖ ^ 2 := by
          rw [norm_columnOp_apply_sq, norm_columnOp_apply_sq]
          let incl : Fin 3 ↪ Fin d := ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 hd⟩,
            fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
          have hsub : ∑ k : Fin 3,
              ‖shiftScalar (matrixTupleCLM pauliTuple) z3 k x‖ ^ 2 =
              ∑ j ∈ Finset.univ.map incl, ‖shiftScalar A z j x‖ ^ 2 := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk : (incl k).1 < 3 := k.2
            have hk' : (⟨(incl k).1, hk⟩ : Fin 3) = k := Fin.ext rfl
            have hAk : A (incl k) = matrixTupleCLM pauliTuple k := by
              ext v a; simp [A, matrixTupleCLM_apply, pauliPaddedTuple, hk, hk']
            have hzk : z3 k = z (incl k) := rfl
            simp [shiftScalar_apply, hAk, hzk]
          rw [hsub]
          exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _
        have hstep : ‖columnOp (shiftScalar (matrixTupleCLM pauliTuple) z3) x‖ ≤
            ‖columnOp (shiftScalar A z) x‖ := by
          nlinarith [norm_nonneg (columnOp (shiftScalar (matrixTupleCLM pauliTuple) z3) x),
            norm_nonneg (columnOp (shiftScalar A z) x)]
        exact hstep.trans ((columnOp (shiftScalar A z)).le_opNorm x)
      have hz3_3 : 3 ≤ ‖columnOp (shiftScalar (matrixTupleCLM pauliTuple) z3)‖ ^ 2 := by
        calc (3 : ℝ) = distScalarTuple (matrixTupleCLM pauliTuple) ^ 2 :=
              distScalarTuple_sq_pauliTuple_eq_three.symm
          _ ≤ ‖columnOp (shiftScalar (matrixTupleCLM pauliTuple) z3)‖ ^ 2 :=
              pow_le_pow_left₀ (distScalarTuple_nonneg _) (distScalarTuple_le _ z3) 2
      exact hz3_3.trans hle_z3
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg 3) hrt 2
    rwa [Real.sq_sqrt (by norm_num)] at hsq
  exact ⟨hsup, hdist, by linarith⟩

/-- The non-normal $d = 2$ counterexample pair (`main.tex:272`):
$A_0 = \begin{bmatrix}0 & 1 \\ 0 & 0\end{bmatrix}$ and
$A_1 = \begin{bmatrix}1 & 0 \\ 0 & -1\end{bmatrix}$. -/
def pairExample1 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Matrix.of ![![0, 1], ![0, 0]], Matrix.of ![![1, 0], ![0, -1]]]

private lemma tupleVariance_pairExample1 {x : EuclideanSpace ℂ (Fin 2)} (hx : ‖x‖ = 1) :
    tupleVariance (matrixTupleCLM pairExample1) x = ‖x 1‖ ^ 2 * (1 + 3 * ‖x 0‖ ^ 2) := by
  rw [tupleVariance_def, norm_columnOp_apply_sq, Fin.sum_univ_two, Fin.sum_univ_two]
  have hn0 : ‖matrixTupleCLM pairExample1 0 x‖ ^ 2 = ‖x 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, matrixTupleCLM_apply,
      Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
    simp [pairExample1, Fin.sum_univ_two]
  have hn1 : ‖matrixTupleCLM pairExample1 1 x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, matrixTupleCLM_apply,
      Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
    simp [pairExample1, Fin.sum_univ_two]
  have hi0 : ‖⟪x, matrixTupleCLM pairExample1 0 x⟫_ℂ‖ ^ 2 = ‖x 0‖ ^ 2 * ‖x 1‖ ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, matrixTupleCLM_apply,
      Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
    simp [pairExample1, Fin.sum_univ_two, RCLike.inner_apply, mul_pow]
    ring
  have hi1 : ‖⟪x, matrixTupleCLM pairExample1 1 x⟫_ℂ‖ ^ 2 = (‖x 0‖ ^ 2 - ‖x 1‖ ^ 2) ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, matrixTupleCLM_apply,
      Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
    have hsub : ‖((‖x 0‖ : ℂ) ^ 2 + -(x 1 * conj (x 1)))‖ ^ 2 =
        (‖x 0‖ ^ 2 - ‖x 1‖ ^ 2) ^ 2 := by
      rw [mul_comm (x 1), conj_mul_self_eq_norm_sq, ← sub_eq_add_neg, ← Complex.ofReal_pow,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simpa [pairExample1, Fin.sum_univ_two, RCLike.inner_apply] using hsub
  have h1 := norm_sq_fin2_unit hx
  rw [hn0, hn1, hi0, hi1]
  nlinarith

/-- For `pairExample1` (`main.tex:284`),
`supTupleVariance (matrixTupleCLM pairExample1) = 4 / 3`. -/
theorem supTupleVariance_pairExample1_eq :
    supTupleVariance (matrixTupleCLM pairExample1) = 4 / 3 := by
  rw [supTupleVariance_def]
  refine le_antisymm (csSup_le (nonempty_image_tupleVariance_unitSphere _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [tupleVariance_pairExample1 hx]
    have h1 := norm_sq_fin2_unit hx
    have hsq : 0 ≤ (‖x 1‖ ^ 2 - 2 / 3) ^ 2 := sq_nonneg _
    nlinarith
  · let x₀ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![(1 / Real.sqrt 3 : ℂ), (Real.sqrt (2 / 3) : ℂ)]
    have hx₀ : ‖x₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x₀, Complex.norm_real, Real.norm_eq_abs, div_pow, Real.sq_sqrt]
      norm_num
    have hvar : tupleVariance (matrixTupleCLM pairExample1) x₀ = 4 / 3 := by
      rw [tupleVariance_pairExample1 hx₀]
      simp [x₀, Complex.norm_real, Real.norm_eq_abs, div_pow, Real.sq_sqrt]
      norm_num
    exact le_csSup (bddAbove_image_tupleVariance_unitSphere _) ⟨x₀, hx₀, hvar⟩

/-- For `pairExample1` (`main.tex:275-277`),
`3 / 2 ≤ distScalarTuple (matrixTupleCLM pairExample1) ^ 2`. -/
theorem distScalarTuple_sq_pairExample1_ge :
    3 / 2 ≤ distScalarTuple (matrixTupleCLM pairExample1) ^ 2 := by
  have hrt : Real.sqrt (3 / 2) ≤ distScalarTuple (matrixTupleCLM pairExample1) := by
    rw [distScalarTuple_def]
    refine le_ciInf fun z ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have he1 : ‖e1‖ = 1 := by simp [e1]
    have hbd0 : ‖columnOp (shiftScalar (matrixTupleCLM pairExample1) z) e0‖ ^ 2 ≤
        ‖columnOp (shiftScalar (matrixTupleCLM pairExample1) z)‖ ^ 2 := by
      have h := (columnOp (shiftScalar (matrixTupleCLM pairExample1) z)).le_opNorm e0
      rw [he0, mul_one] at h; exact pow_le_pow_left₀ (norm_nonneg _) h 2
    have hbd1 : ‖columnOp (shiftScalar (matrixTupleCLM pairExample1) z) e1‖ ^ 2 ≤
        ‖columnOp (shiftScalar (matrixTupleCLM pairExample1) z)‖ ^ 2 := by
      have h := (columnOp (shiftScalar (matrixTupleCLM pairExample1) z)).le_opNorm e1
      rw [he1, mul_one] at h; exact pow_le_pow_left₀ (norm_nonneg _) h 2
    have hv0 : ‖columnOp (shiftScalar (matrixTupleCLM pairExample1) z) e0‖ ^ 2 =
        ‖z 0‖ ^ 2 + ‖(1 : ℂ) - z 1‖ ^ 2 := by
      rw [norm_columnOp_apply_sq, Fin.sum_univ_two]
      simp [shiftScalar_apply, matrixTupleCLM_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        e0, pairExample1]
    have hv1 : ‖columnOp (shiftScalar (matrixTupleCLM pairExample1) z) e1‖ ^ 2 =
        ‖z 0‖ ^ 2 + 1 + ‖(1 : ℂ) + z 1‖ ^ 2 := by
      have h0 : ‖columnOp (shiftScalar (matrixTupleCLM pairExample1) z) e1‖ ^ 2 =
          ‖z 0‖ ^ 2 + 1 + ‖(-1 : ℂ) - z 1‖ ^ 2 := by
        rw [norm_columnOp_apply_sq, Fin.sum_univ_two]
        simp [shiftScalar_apply, matrixTupleCLM_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          e1, pairExample1]
        ring
      rw [h0, show (-1 : ℂ) - z 1 = -((1 : ℂ) + z 1) by ring, norm_neg]
    have hsum_z1 := norm_one_sub_sq_add_norm_one_add_sq (z 1)
    nlinarith [sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (3 / 2)) hrt 2
  rwa [Real.sq_sqrt (by norm_num)] at hsq

/-- For every `d ≥ 2`, there exists a `d`-tuple of `2 × 2` matrices with strict inequality
`supTupleVariance < distScalarTuple ^ 2` (`main.tex:258-285`). -/
theorem exists_supTupleVariance_lt_distScalarTuple_sq_of_two_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ A : Fin d → Matrix (Fin 2) (Fin 2) ℂ,
      supTupleVariance (matrixTupleCLM A) < distScalarTuple (matrixTupleCLM A) ^ 2 := by
  by_cases h3 : 3 ≤ d
  · exact ⟨pauliPaddedTuple d, (supTupleVariance_lt_distScalarTuple_sq_pauliPaddedTuple h3).2.2⟩
  · have hd2 : d = 2 := by omega
    subst hd2
    refine ⟨pairExample1, ?_⟩
    rw [supTupleVariance_pairExample1_eq]
    exact lt_of_lt_of_le (by norm_num) distScalarTuple_sq_pairExample1_ge

end Example1

/-! ### 2. Example 2: Non-Convex `W₀(A⁰)` with Exact Variance-Distance Equality -/

section Example2

/-- The $2 \times 2$ matrix pair of **Example 2** (`main.tex:358`):
$A_0 = \begin{bmatrix}1 & 0 \\ 0 & 0\end{bmatrix}$,
$A_1 = \begin{bmatrix}0 & 0 \\ 1 & 0\end{bmatrix}$. -/
def example2Tuple : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Matrix.of ![![1, 0], ![0, 0]], Matrix.of ![![0, 0], ![1, 0]]]

private lemma example2Tuple_centered_norm_apply_sq (x : EuclideanSpace ℂ (Fin 2)) :
    ‖columnOp (shiftScalar (matrixTupleCLM example2Tuple) (WithLp.toLp 2 ![1, 0])) x‖ ^ 2 =
      ‖x‖ ^ 2 := by
  rw [norm_columnOp_apply_sq, Fin.sum_univ_two]
  have h0 : ‖shiftScalar (matrixTupleCLM example2Tuple) (WithLp.toLp 2 ![1, 0]) 0 x‖ ^ 2 =
      ‖x 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, shiftScalar_apply, sub_apply, smul_apply,
      id_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
      matrixTupleCLM_apply, Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
    simp [example2Tuple]
  have h1 : ‖shiftScalar (matrixTupleCLM example2Tuple) (WithLp.toLp 2 ![1, 0]) 1 x‖ ^ 2 =
      ‖x 0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, shiftScalar_apply, sub_apply, smul_apply,
      id_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
      matrixTupleCLM_apply, Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
    simp [example2Tuple]
  rw [h0, h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, add_comm]

/-- For Example 2 (`main.tex:363-364`), `bestScalarApprox (matrixTupleCLM example2Tuple)` is
`(1, 0)` and `distScalarTuple (matrixTupleCLM example2Tuple) = 1`. -/
theorem bestScalarApprox_example2Tuple :
    bestScalarApprox (matrixTupleCLM example2Tuple) = WithLp.toLp 2 ![1, 0] := by
  refine (eq_bestScalarApprox_of_forall_le fun z ↦ ?_).symm
  have hz0_norm : ‖columnOp (shiftScalar (matrixTupleCLM example2Tuple)
      (WithLp.toLp 2 ![1, 0]))‖ = 1 := by
    refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
    · rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x),
        example2Tuple_centered_norm_apply_sq]
    · let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
      have h1 := (columnOp (shiftScalar (matrixTupleCLM example2Tuple)
        (WithLp.toLp 2 ![1, 0]))).le_opNorm e0
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have hnorm : ‖columnOp (shiftScalar (matrixTupleCLM example2Tuple)
          (WithLp.toLp 2 ![1, 0])) e0‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), example2Tuple_centered_norm_apply_sq, he0, one_pow,
          Real.sqrt_one]
      rwa [he0, mul_one, hnorm] at h1
  rw [hz0_norm]
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hbd := (columnOp (shiftScalar (matrixTupleCLM example2Tuple) z)).le_opNorm e0
  rw [he0, mul_one] at hbd
  have hsq : 1 ≤ ‖columnOp (shiftScalar (matrixTupleCLM example2Tuple) z) e0‖ ^ 2 := by
    rw [norm_columnOp_apply_sq, Fin.sum_univ_two]
    simp only [shiftScalar_apply, sub_apply, smul_apply, id_apply, PiLp.sub_apply,
      PiLp.smul_apply, matrixTupleCLM_apply, Matrix.toEuclideanCLM_apply_apply,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, e0, example2Tuple, PiLp.single_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, sub_zero,
      norm_zero, zero_pow two_ne_zero, norm_one, one_pow]
    linarith [sq_nonneg ‖(1 : ℂ) - z 0‖, sq_nonneg ‖0 - z 1‖]
  have h1 : 1 ≤ ‖columnOp (shiftScalar (matrixTupleCLM example2Tuple) z) e0‖ := by
    nlinarith [norm_nonneg (columnOp (shiftScalar (matrixTupleCLM example2Tuple) z) e0)]
  exact h1.trans hbd

theorem distScalarTuple_example2Tuple_eq_one :
    distScalarTuple (matrixTupleCLM example2Tuple) = 1 := by
  rw [← norm_columnOp_centeredTuple, centeredTuple_def, bestScalarApprox_example2Tuple]
  refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x),
      example2Tuple_centered_norm_apply_sq]
  · let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have h1 := (columnOp (shiftScalar (matrixTupleCLM example2Tuple)
      (WithLp.toLp 2 ![1, 0]))).le_opNorm e0
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hnorm : ‖columnOp (shiftScalar (matrixTupleCLM example2Tuple)
        (WithLp.toLp 2 ![1, 0])) e0‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), example2Tuple_centered_norm_apply_sq, he0, one_pow,
        Real.sqrt_one]
    rwa [he0, mul_one, hnorm] at h1

/-- In Example 2 (`main.tex:364`), `jointMaximalNumericalRange (centeredTuple A)` is **not**
convex: `(0, 0)` and `(-1, 0)` both belong to `W₀(A⁰)`, whereas their midpoint `(-1/2, 0)` does
not. -/
theorem not_convex_jointMaximalNumericalRange_centered_example2Tuple :
    ¬ Convex ℝ (jointMaximalNumericalRange (centeredTuple (matrixTupleCLM example2Tuple))) := by
  rw [← normAttainingNumericalRange_eq_jointMaximalNumericalRange]
  intro hconv
  have hnorm_c : ‖columnOp (centeredTuple (matrixTupleCLM example2Tuple))‖ = 1 := by
    rw [norm_columnOp_centeredTuple, distScalarTuple_example2Tuple_eq_one]
  have happly_norm : ∀ x : EuclideanSpace ℂ (Fin 2),
      ‖columnOp (centeredTuple (matrixTupleCLM example2Tuple)) x‖ = ‖x‖ := fun x ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x), centeredTuple_def,
      bestScalarApprox_example2Tuple, example2Tuple_centered_norm_apply_sq]
  have hmem0 : WithLp.toLp 2 ![0, 0] ∈
      normAttainingNumericalRange (centeredTuple (matrixTupleCLM example2Tuple)) := by
    rw [mem_normAttainingNumericalRange_iff_norm_columnOp]
    refine ⟨EuclideanSpace.single 0 1, by simp, by simp [hnorm_c, happly_norm], fun j ↦ ?_⟩
    rw [centeredTuple_apply, bestScalarApprox_example2Tuple]
    fin_cases j <;>
    · simp [matrixTupleCLM_apply, PiLp.inner_apply, example2Tuple, RCLike.inner_apply]
  have hmem1 : WithLp.toLp 2 ![-1, 0] ∈
      normAttainingNumericalRange (centeredTuple (matrixTupleCLM example2Tuple)) := by
    rw [mem_normAttainingNumericalRange_iff_norm_columnOp]
    refine ⟨EuclideanSpace.single 1 1, by simp, by simp [hnorm_c, happly_norm], fun j ↦ ?_⟩
    rw [centeredTuple_apply, bestScalarApprox_example2Tuple]
    fin_cases j <;>
    · simp [matrixTupleCLM_apply, PiLp.inner_apply, example2Tuple, RCLike.inner_apply]
  have hmid : (1 / 2 : ℝ) • WithLp.toLp 2 ![0, 0] +
      (1 / 2 : ℝ) • WithLp.toLp 2 ![-1, 0] ∈
      normAttainingNumericalRange (centeredTuple (matrixTupleCLM example2Tuple)) :=
    hconv hmem0 hmem1 (by norm_num) (by norm_num) (by norm_num)
  rw [mem_normAttainingNumericalRange_iff_norm_columnOp, centeredTuple_def,
    bestScalarApprox_example2Tuple] at hmid
  rcases hmid with ⟨x, hx1, -, hxw⟩
  have hw0 := hxw 0
  have hw1 := hxw 1
  rw [PiLp.inner_apply, Fin.sum_univ_two] at hw0 hw1
  simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, shiftScalar_apply,
    matrixTupleCLM_apply, sub_apply, smul_apply, id_apply, PiLp.sub_apply] at hw0 hw1
  simp_rw [Matrix.toEuclideanCLM_apply_apply] at hw0 hw1
  simp only [Fin.sum_univ_two, example2Tuple, RCLike.inner_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg] at hw0 hw1
  have h0_eq : (1 / 2 : ℂ) = ((‖x 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [← conj_mul_self_eq_norm_sq]
    simpa [mul_comm, mul_left_comm] using hw0
  have hx1_sq : ‖x 1‖ ^ 2 = 1 / 2 := by
    have hre := congrArg Complex.re h0_eq
    simp only [Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith
  have hx0_sq : ‖x 0‖ ^ 2 = 1 / 2 := by linarith [norm_sq_fin2_unit hx1]
  have hw1_zero : x 0 * conj (x 1) = 0 := by
    simpa [mul_comm] using hw1.symm
  have hprod : ‖x 0 * conj (x 1)‖ ^ 2 = 1 / 4 := by
    rw [norm_mul, Complex.norm_conj, mul_pow, hx0_sq, hx1_sq]; norm_num
  rw [hw1_zero, norm_zero, zero_pow two_ne_zero] at hprod
  norm_num at hprod

/-- Despite `W₀(A⁰)` failing convexity in Example 2 (`main.tex:367`),
`supTupleVariance (matrixTupleCLM example2Tuple) = 1 = distScalarTuple ... ^ 2`. -/
theorem supTupleVariance_example2Tuple_eq_dist_sq :
    supTupleVariance (matrixTupleCLM example2Tuple) = 1 ∧
      distScalarTuple (matrixTupleCLM example2Tuple) ^ 2 = 1 := by
  have hd : distScalarTuple (matrixTupleCLM example2Tuple) ^ 2 = 1 := by
    rw [distScalarTuple_example2Tuple_eq_one, one_pow]
  have hup := (supTupleVariance_le_distScalarTuple_sq (matrixTupleCLM example2Tuple)).trans_eq hd
  have hlo : 1 ≤ supTupleVariance (matrixTupleCLM example2Tuple) := by
    let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hvar : tupleVariance (matrixTupleCLM example2Tuple) e0 = 1 := by
      rw [tupleVariance_def, norm_columnOp_apply_sq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [e0, example2Tuple, matrixTupleCLM_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        PiLp.inner_apply, RCLike.inner_apply]
    exact hvar ▸ le_supTupleVariance_of_norm_eq_one he0
  exact ⟨le_antisymm hup hlo, hd⟩

end Example2

/-! ### 3. Verified Errata Witnesses (`README.md#formalization-notes`) -/

section ErrataWitnesses

/-- $3 \times 3$ matrix pair witnessing that convexity of $W(\boldsymbol{A})$ does not imply
convexity of $W_0(\boldsymbol{A})$ (`main.tex:135, 353, 383`):
$A_0 = \mathrm{diag}(0, -1, -1/2)$, $A_1 = E_{1,0}$ (entry $1$ at row $1$, col $0$). -/
noncomputable def choCounterexampleTuple : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![Matrix.diagonal ![0, -1, (-1 / 2 : ℂ)], Matrix.single 1 0 (1 : ℂ)]

private lemma choCounterexample_inner0 (x : EuclideanSpace ℂ (Fin 3)) :
    ⟪x, matrixTupleCLM choCounterexampleTuple 0 x⟫_ℂ =
      -((‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 / 2 : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, matrixTupleCLM_apply,
    Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply,
    Matrix.toEuclideanCLM_apply_apply]
  simp only [choCounterexampleTuple, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul,
    add_zero, zero_add, RCLike.inner_apply]
  rw [show ![(0 : ℂ), -1, (-1 / 2 : ℂ)] 2 = -1 / 2 from rfl, mul_assoc, mul_assoc,
    mul_comm (x 1), mul_comm (x 2), conj_mul_self_eq_norm_sq, conj_mul_self_eq_norm_sq]
  push_cast
  ring

private lemma choCounterexample_inner1 (x : EuclideanSpace ℂ (Fin 3)) :
    ⟪x, matrixTupleCLM choCounterexampleTuple 1 x⟫_ℂ = x 0 * conj (x 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [choCounterexampleTuple, matrixTupleCLM_apply, Matrix.toEuclideanCLM_apply_apply,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
    Fin.sum_univ_three, Matrix.single_apply, Fin.isValue, Fin.reduceEq, and_false,
    ↓reduceIte, zero_mul, add_zero, zero_add, and_self, one_mul, false_and]

private lemma mem_jointNumericalRange_choCounterexample_iff (w : EuclideanSpace ℂ (Fin 2)) :
    w ∈ jointNumericalRange (matrixTupleCLM choCounterexampleTuple) ↔
      (w 0).im = 0 ∧ ((w 0).re + 1 / 2) ^ 2 + ‖w 1‖ ^ 2 ≤ 1 / 4 := by
  rw [mem_jointNumericalRange_iff]
  constructor
  · rintro ⟨x, hx1, hw⟩
    have hx_sum : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq x
      rw [hx1, one_pow, Fin.sum_univ_three] at h
      linarith
    have hw0 := hw 0
    have hw1 := hw 1
    rw [choCounterexample_inner0] at hw0
    rw [choCounterexample_inner1] at hw1
    have him : (w 0).im = 0 := by rw [hw0, Complex.neg_im, Complex.ofReal_im, neg_zero]
    have hre : (w 0).re = -(‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 / 2) := by
      rw [hw0, Complex.neg_re, Complex.ofReal_re]
    refine ⟨him, ?_⟩
    set u : ℝ := ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 / 2
    have hw1_sq : ‖w 1‖ ^ 2 = ‖x 0‖ ^ 2 * ‖x 1‖ ^ 2 := by
      rw [hw1, norm_mul, Complex.norm_conj, mul_pow]
    have h0_le : ‖x 0‖ ^ 2 ≤ 1 - u := by
      dsimp only [u]; linarith [sq_nonneg ‖x 2‖]
    have h1_le : ‖x 1‖ ^ 2 ≤ u := by
      dsimp only [u]; linarith [sq_nonneg ‖x 2‖]
    have hu1 : 0 ≤ 1 - u := by linarith [sq_nonneg ‖x 0‖, h0_le]
    have hprod : ‖x 0‖ ^ 2 * ‖x 1‖ ^ 2 ≤ (1 - u) * u :=
      mul_le_mul h0_le h1_le (sq_nonneg _) hu1
    have hball : (-u + 1 / 2) ^ 2 + (1 - u) * u = 1 / 4 := by ring
    nlinarith
  · rintro ⟨him, hball⟩
    set u : ℝ := -(w 0).re
    have hu_nn : 0 ≤ u := by dsimp only [u]; nlinarith [sq_nonneg ‖w 1‖]
    have hu_le : u ≤ 1 := by dsimp only [u]; nlinarith [sq_nonneg ‖w 1‖]
    have hw1_bd : ‖w 1‖ ^ 2 ≤ u * (1 - u) := by dsimp only [u]; nlinarith
    let f : ℝ → ℝ := fun t ↦ (u - t / 2) * (1 - u - t / 2)
    let T : ℝ := min (2 * u) (2 * (1 - u))
    have hT_nn : 0 ≤ T := le_min (by linarith) (by linarith)
    have hf0 : ‖w 1‖ ^ 2 ≤ f 0 := by simpa [f] using hw1_bd
    have hfT : f T ≤ ‖w 1‖ ^ 2 := by
      have hzero : f T = 0 := by
        dsimp only [f, T]
        rcases le_total (2 * u) (2 * (1 - u)) with h | h
        · rw [min_eq_left h]; ring
        · rw [min_eq_right h]; ring
      linarith [sq_nonneg ‖w 1‖]
    have hf_cont : ContinuousOn f (Icc 0 T) :=
      ((continuous_const.sub (continuous_id.div_const 2)).mul
        (continuous_const.sub (continuous_id.div_const 2))).continuousOn
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' hT_nn hf_cont ⟨hfT, hf0⟩
    set s : ℝ := u - t / 2
    set r : ℝ := 1 - u - t / 2
    have ht0 : 0 ≤ t := ht_mem.1
    have htT : t ≤ T := ht_mem.2
    have hs_nn : 0 ≤ s := by
      have : t ≤ 2 * u := htT.trans (min_le_left _ _)
      dsimp only [s]; linarith
    have hr_nn : 0 ≤ r := by
      have : t ≤ 2 * (1 - u) := htT.trans (min_le_right _ _)
      dsimp only [r]; linarith
    have hrs : r * s = ‖w 1‖ ^ 2 := by simpa [f, s, r, mul_comm] using ht_eq
    have hrs_sum : r + s + t = 1 := by dsimp [s, r]; ring
    let x1 : ℂ := if ‖w 1‖ = 0 then (Real.sqrt s : ℂ) else
      ((Real.sqrt s : ℂ) * conj (w 1)) / ((‖w 1‖ : ℝ) : ℂ)
    let x : EuclideanSpace ℂ (Fin 3) :=
      WithLp.toLp 2 ![(Real.sqrt r : ℂ), x1, (Real.sqrt t : ℂ)]
    have hx1_norm_sq : ‖x1‖ ^ 2 = s := by
      by_cases h0 : ‖w 1‖ = 0
      · simp [x1, h0, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt hs_nn]
      · simp only [x1, h0, ↓reduceIte, norm_div, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_conj,
          Real.norm_of_nonneg (norm_nonneg (w 1)), mul_div_cancel_right₀ _ h0,
          Real.sq_sqrt hs_nn]
    have hx_unit : ‖x‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      change ‖(Real.sqrt r : ℂ)‖ ^ 2 + ‖x1‖ ^ 2 + ‖(Real.sqrt t : ℂ)‖ ^ 2 = 1
      rw [hx1_norm_sq, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hr_nn, Real.sq_sqrt ht0, hrs_sum]
    refine ⟨x, hx_unit, fun j ↦ ?_⟩
    fin_cases j
    · dsimp
      rw [choCounterexample_inner0]
      have hx1' : x 1 = x1 := rfl
      have hx2' : x 2 = (Real.sqrt t : ℂ) := rfl
      rw [hx1', hx2', hx1_norm_sq, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt ht0]
      have hsu : s + t / 2 = u := by dsimp [s]; ring
      rw [hsu]
      apply Complex.ext
      · simp [u]
      · simpa using him
    · dsimp
      rw [choCounterexample_inner1]
      change w 1 = (Real.sqrt r : ℂ) * conj x1
      by_cases h0 : ‖w 1‖ = 0
      · have hw0 : w 1 = 0 := norm_eq_zero.mp h0
        have hrs0 : r * s = 0 := by rw [hrs, h0, zero_pow two_ne_zero]
        have hsrt0 : Real.sqrt r * Real.sqrt s = 0 := by
          rw [← Real.sqrt_mul hr_nn, hrs0, Real.sqrt_zero]
        rw [hw0]
        simp [x1, h0, ← Complex.ofReal_mul, hsrt0]
      · simp only [x1, h0, ↓reduceIte, map_div₀, map_mul, starRingEnd_self_apply,
          Complex.conj_ofReal]
        have hsqrt : (Real.sqrt r : ℂ) * (Real.sqrt s : ℂ) = ((‖w 1‖ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.sqrt_mul hr_nn, hrs,
            Real.sqrt_sq (norm_nonneg _)]
        have hwC : ((‖w 1‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
        calc w 1 = (w 1 * ((‖w 1‖ : ℝ) : ℂ)) / ((‖w 1‖ : ℝ) : ℂ) := by field_simp [hwC]
          _ = (Real.sqrt r : ℂ) * ((Real.sqrt s : ℂ) * w 1 / ((‖w 1‖ : ℝ) : ℂ)) := by
              rw [← hsqrt]; ring

/-- The joint numerical range $W(\boldsymbol{A})$ of `choCounterexampleTuple` is convex. -/
theorem convex_jointNumericalRange_choCounterexampleTuple :
    Convex ℝ (jointNumericalRange (matrixTupleCLM choCounterexampleTuple)) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_jointNumericalRange_choCounterexample_iff] at hw₁ hw₂ ⊢
  refine ⟨by simp [hw₁.1, hw₂.1], ?_⟩
  set p₁ : ℝ × ℂ := ((w₁ 0).re + 1 / 2, w₁ 1)
  set p₂ : ℝ × ℂ := ((w₂ 0).re + 1 / 2, w₂ 1)
  have h1 : ‖p₁.1‖ ^ 2 + ‖p₁.2‖ ^ 2 ≤ 1 / 4 := by
    simpa [p₁, Real.norm_eq_abs, sq_abs] using hw₁.2
  have h2 : ‖p₂.1‖ ^ 2 + ‖p₂.2‖ ^ 2 ≤ 1 / 4 := by
    simpa [p₂, Real.norm_eq_abs, sq_abs] using hw₂.2
  have hca : ((a • w₁ + b • w₂) 0).re + 1 / 2 = a * p₁.1 + b * p₂.1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, p₁, p₂]
    linear_combination (1 / 2 : ℝ) * hab.symm
  have hcb : (a • w₁ + b • w₂) 1 = a • p₁.2 + b • p₂.2 := by
    simp [p₁, p₂, PiLp.add_apply, PiLp.smul_apply]
  rw [hca, hcb]
  have htr₁ : |a * p₁.1 + b * p₂.1| ≤ a * ‖p₁.1‖ + b * ‖p₂.1‖ := by
    calc |a * p₁.1 + b * p₂.1|
        ≤ |a * p₁.1| + |b * p₂.1| := abs_add_le _ _
      _ = a * ‖p₁.1‖ + b * ‖p₂.1‖ := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, Real.norm_eq_abs,
            Real.norm_eq_abs]
  have htr₂ : ‖a • p₁.2 + b • p₂.2‖ ≤ a * ‖p₁.2‖ + b * ‖p₂.2‖ := by
    calc ‖a • p₁.2 + b • p₂.2‖
        ≤ ‖a • p₁.2‖ + ‖b • p₂.2‖ := norm_add_le _ _
      _ = a * ‖p₁.2‖ + b * ‖p₂.2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hcs : (‖p₁.1‖ * ‖p₂.1‖ + ‖p₁.2‖ * ‖p₂.2‖) ^ 2 ≤
      (‖p₁.1‖ ^ 2 + ‖p₁.2‖ ^ 2) * (‖p₂.1‖ ^ 2 + ‖p₂.2‖ ^ 2) := by
    nlinarith [sq_nonneg (‖p₁.1‖ * ‖p₂.2‖ - ‖p₂.1‖ * ‖p₁.2‖)]
  have hprod : ‖p₁.1‖ * ‖p₂.1‖ + ‖p₁.2‖ * ‖p₂.2‖ ≤ 1 / 4 := by
    have hsq : (‖p₁.1‖ * ‖p₂.1‖ + ‖p₁.2‖ * ‖p₂.2‖) ^ 2 ≤ (1 / 4) ^ 2 :=
      hcs.trans (mul_le_mul h1 h2 (by positivity) (by positivity) |>.trans_eq (by norm_num))
    nlinarith [norm_nonneg p₁.1, norm_nonneg p₂.1, norm_nonneg p₁.2, norm_nonneg p₂.2]
  calc (a * p₁.1 + b * p₂.1) ^ 2 + ‖a • p₁.2 + b • p₂.2‖ ^ 2
      = |a * p₁.1 + b * p₂.1| ^ 2 + ‖a • p₁.2 + b • p₂.2‖ ^ 2 := by rw [sq_abs]
    _ ≤ (a * ‖p₁.1‖ + b * ‖p₂.1‖) ^ 2 + (a * ‖p₁.2‖ + b * ‖p₂.2‖) ^ 2 :=
        add_le_add (pow_le_pow_left₀ (abs_nonneg _) htr₁ 2)
          (pow_le_pow_left₀ (norm_nonneg _) htr₂ 2)
    _ = a ^ 2 * (‖p₁.1‖ ^ 2 + ‖p₁.2‖ ^ 2) + b ^ 2 * (‖p₂.1‖ ^ 2 + ‖p₂.2‖ ^ 2) +
          2 * a * b * (‖p₁.1‖ * ‖p₂.1‖ + ‖p₁.2‖ * ‖p₂.2‖) := by ring
    _ ≤ a ^ 2 * (1 / 4) + b ^ 2 * (1 / 4) + 2 * a * b * (1 / 4) := by
        nlinarith [mul_nonneg ha hb]
    _ = (a + b) ^ 2 * (1 / 4) := by ring
    _ = 1 / 4 := by rw [hab, one_pow, one_mul]

/-- The maximal numerical range $W_0(\boldsymbol{A}) = \mathcal{V}(\boldsymbol{A})$ of
`choCounterexampleTuple` is **not** convex (`README.md#formalization-notes`). -/
theorem not_convex_jointMaximalNumericalRange_choCounterexampleTuple :
    ¬ Convex ℝ (jointMaximalNumericalRange (matrixTupleCLM choCounterexampleTuple)) := by
  rw [← normAttainingNumericalRange_eq_jointMaximalNumericalRange]
  have happly : ∀ x : EuclideanSpace ℂ (Fin 3),
      ‖columnOp (matrixTupleCLM choCounterexampleTuple) x‖ ^ 2 =
        ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + 1 / 4 * ‖x 2‖ ^ 2 := fun x ↦ by
    rw [norm_columnOp_apply_sq, Fin.sum_univ_two]
    have h0 : ‖matrixTupleCLM choCounterexampleTuple 0 x‖ ^ 2 =
        ‖x 1‖ ^ 2 + 1 / 4 * ‖x 2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, matrixTupleCLM_apply,
        Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply,
        Matrix.toEuclideanCLM_apply_apply]
      simp [choCounterexampleTuple, Fin.sum_univ_three, norm_neg]
      ring
    have h1 : ‖matrixTupleCLM choCounterexampleTuple 1 x‖ ^ 2 = ‖x 0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, matrixTupleCLM_apply,
        Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply,
        Matrix.toEuclideanCLM_apply_apply]
      simp [choCounterexampleTuple, Matrix.single_apply]
    rw [h0, h1]
    ring
  have hnorm : ‖columnOp (matrixTupleCLM choCounterexampleTuple)‖ = 1 := by
    refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
    · rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x),
        Real.sqrt_le_sqrt_iff (sq_nonneg _), happly, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      linarith [sq_nonneg ‖x 2‖]
    · let e0 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have h1 := (columnOp (matrixTupleCLM choCounterexampleTuple)).le_opNorm e0
      have hn : ‖columnOp (matrixTupleCLM choCounterexampleTuple) e0‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), happly]; simp [e0]
      rwa [he0, mul_one, hn] at h1
  intro hconv
  have hmem0 : WithLp.toLp 2 ![0, 0] ∈
      normAttainingNumericalRange (matrixTupleCLM choCounterexampleTuple) := by
    rw [mem_normAttainingNumericalRange_iff_norm_columnOp]
    refine ⟨EuclideanSpace.single 0 1, by simp, ?_, fun j ↦ ?_⟩
    · rw [← Real.sqrt_sq (norm_nonneg _), happly, hnorm]; simp
    · fin_cases j <;> dsimp
      · rw [choCounterexample_inner0]; simp
      · rw [choCounterexample_inner1]; simp
  have hmem1 : WithLp.toLp 2 ![-1, 0] ∈
      normAttainingNumericalRange (matrixTupleCLM choCounterexampleTuple) := by
    rw [mem_normAttainingNumericalRange_iff_norm_columnOp]
    refine ⟨EuclideanSpace.single 1 1, by simp, ?_, fun j ↦ ?_⟩
    · rw [← Real.sqrt_sq (norm_nonneg _), happly, hnorm]; simp
    · fin_cases j <;> dsimp
      · rw [choCounterexample_inner0]; simp
      · rw [choCounterexample_inner1]; simp
  have hmid := hconv hmem0 hmem1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [mem_normAttainingNumericalRange_iff_norm_columnOp] at hmid
  rcases hmid with ⟨x, hx1, hxnorm, hxw⟩
  have hx_sum : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq x
    rw [hx1, one_pow, Fin.sum_univ_three] at h
    linarith
  have hx2_zero : ‖x 2‖ ^ 2 = 0 := by
    have hsq := congrArg (· ^ 2) hxnorm
    rw [happly, hnorm, one_pow] at hsq
    linarith
  have hw0 := hxw 0
  have hw1 := hxw 1
  rw [choCounterexample_inner0, hx2_zero] at hw0
  rw [choCounterexample_inner1] at hw1
  have hw0_re := congrArg Complex.re hw0
  simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.zero_re, Complex.neg_re, Complex.one_re, mul_zero,
    Matrix.cons_val_zero, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat] at hw0_re
  norm_num at hw0_re
  have hx1_sq : ‖x 1‖ ^ 2 = 1 / 2 := by linarith
  have hx0_sq : ‖x 0‖ ^ 2 = 1 / 2 := by linarith
  have hw1_zero : x 0 * conj (x 1) = 0 := by simpa using hw1.symm
  have hprod : ‖x 0 * conj (x 1)‖ ^ 2 = 1 / 4 := by
    rw [norm_mul, Complex.norm_conj, mul_pow, hx0_sq, hx1_sq]; norm_num
  rw [hw1_zero, norm_zero, zero_pow two_ne_zero] at hprod
  norm_num at hprod

/-- Witness showing that $\mathcal{V}(\boldsymbol{A}) = W(P\boldsymbol{A}|_E)$ requires
compressing to the maximal eigenspace $E = \mathrm{ran}(P)$ rather than ambient space
(`main.tex:129`, `README.md#formalization-notes`). -/
def ambientCompressionWitness : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Matrix.diagonal ![2, (0 : ℂ)]]

theorem ambientCompressionWitness_zero_mem_W_not_V :
    WithLp.toLp 2 ![0] ∈ jointNumericalRange (matrixTupleCLM ambientCompressionWitness) ∧
      WithLp.toLp 2 ![0] ∉
        normAttainingNumericalRange (matrixTupleCLM ambientCompressionWitness) := by
  refine ⟨mem_jointNumericalRange_iff.mpr ⟨EuclideanSpace.single 1 1, by simp, fun j ↦ ?_⟩, ?_⟩
  · fin_cases j
    simp [ambientCompressionWitness, matrixTupleCLM_apply, PiLp.inner_apply, RCLike.inner_apply]
  · intro hmem
    rw [mem_normAttainingNumericalRange_iff_norm_columnOp] at hmem
    rcases hmem with ⟨x, hx1, hxnorm, hxw⟩
    have happly : ∀ y : EuclideanSpace ℂ (Fin 2),
        ‖columnOp (matrixTupleCLM ambientCompressionWitness) y‖ ^ 2 = 4 * ‖y 0‖ ^ 2 := fun y ↦ by
      rw [norm_columnOp_apply_sq, Fin.sum_univ_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [ambientCompressionWitness, matrixTupleCLM_apply, Matrix.mulVec_diagonal]
      ring
    have hnorm : ‖columnOp (matrixTupleCLM ambientCompressionWitness)‖ = 2 := by
      refine le_antisymm (opNorm_le_bound _ (by norm_num) fun y ↦ ?_) ?_
      · rw [← Real.sqrt_sq (norm_nonneg _), Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [happly, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        nlinarith [sq_nonneg ‖y 1‖]
      · let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
        have h1 := (columnOp (matrixTupleCLM ambientCompressionWitness)).le_opNorm e0
        have he0 : ‖e0‖ = 1 := by simp [e0]
        have hn : ‖columnOp (matrixTupleCLM ambientCompressionWitness) e0‖ = 2 := by
          have hsq : ‖columnOp (matrixTupleCLM ambientCompressionWitness) e0‖ ^ 2 = 4 := by
            rw [happly]; simp [e0]
          rw [← Real.sqrt_sq (norm_nonneg _), hsq, show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        rwa [he0, mul_one, hn] at h1
    have hsq := congrArg (· ^ 2) hxnorm
    rw [happly, hnorm] at hsq
    have hx0_sq : ‖x 0‖ ^ 2 = 1 := by linarith
    have hw0 := hxw 0
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hw0
    simp only [ambientCompressionWitness, matrixTupleCLM_apply, Matrix.toEuclideanCLM_apply_apply,
      Matrix.cons_val_zero, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, add_zero, zero_mul, Matrix.cons_val_one,
      RCLike.inner_apply] at hw0
    have h2 : (0 : ℂ) = 2 * ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [← conj_mul_self_eq_norm_sq]
      simpa [mul_comm, mul_left_comm] using hw0
    rw [hx0_sq, Complex.ofReal_one, mul_one] at h2
    norm_num at h2

/-- Literal ambient-space witness for `main.tex:129`: letting
`P = E.subtypeL ∘L E.orthogonalProjectionOnto` be the orthogonal projection onto the maximal
eigenspace `E`, `(0 : EuclideanSpace ℂ (Fin 1))` belongs to
`jointNumericalRange (fun j ↦ P ∘L matrixTupleCLM ambientCompressionWitness j ∘L P)` while lying
outside `normAttainingNumericalRange (matrixTupleCLM ambientCompressionWitness)`. -/
theorem ambientCompressionWitness_proj_zero_mem_W_not_V :
    let E := LinearMap.ker (ContinuousLinearMap.toLinearMap
      (((‖columnOp (matrixTupleCLM ambientCompressionWitness)‖ ^ 2 : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) -
        ∑ j, (matrixTupleCLM ambientCompressionWitness j).adjoint ∘L
          matrixTupleCLM ambientCompressionWitness j))
    let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      E.subtypeL ∘L E.orthogonalProjectionOnto
    WithLp.toLp 2 ![0] ∈
        jointNumericalRange (fun j ↦ P ∘L matrixTupleCLM ambientCompressionWitness j ∘L P) ∧
      WithLp.toLp 2 ![0] ∉
        normAttainingNumericalRange (matrixTupleCLM ambientCompressionWitness) := by
  intro E P
  refine ⟨mem_jointNumericalRange_iff.mpr ⟨EuclideanSpace.single 1 1, by simp, fun j ↦ ?_⟩,
    ambientCompressionWitness_zero_mem_W_not_V.2⟩
  fin_cases j
  set e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hPe1 : P e1 ∈ E := Submodule.coe_mem (E.orthogonalProjectionOnto e1)
  have hnorm : ‖columnOp (matrixTupleCLM ambientCompressionWitness)‖ = 2 := by
    have h_app : ∀ y : EuclideanSpace ℂ (Fin 2),
        ‖columnOp (matrixTupleCLM ambientCompressionWitness) y‖ ^ 2 = 4 * ‖y 0‖ ^ 2 := fun y ↦ by
      rw [norm_columnOp_apply_sq, Fin.sum_univ_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [ambientCompressionWitness, matrixTupleCLM_apply, Matrix.mulVec_diagonal]
      ring
    refine le_antisymm (opNorm_le_bound _ (by norm_num) fun y ↦ ?_) ?_
    · rw [← Real.sqrt_sq (norm_nonneg _), Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [h_app, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      nlinarith [sq_nonneg ‖y 1‖]
    · let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
      have h1 := (columnOp (matrixTupleCLM ambientCompressionWitness)).le_opNorm e0
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have hn : ‖columnOp (matrixTupleCLM ambientCompressionWitness) e0‖ = 2 := by
        have hsq : ‖columnOp (matrixTupleCLM ambientCompressionWitness) e0‖ ^ 2 = 4 := by
          rw [h_app]; simp [e0]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rwa [he0, mul_one, hn] at h1
  have hPe1_zero : P e1 = 0 := by
    have horth_e0 : ∀ u : EuclideanSpace ℂ (Fin 2), u ∈ E → u 1 = 0 := fun u hu ↦ by
      have hker_u := LinearMap.mem_ker.mp hu
      change (((‖columnOp (matrixTupleCLM ambientCompressionWitness)‖ ^ 2 : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) -
        ∑ j, (matrixTupleCLM ambientCompressionWitness j).adjoint ∘L
          matrixTupleCLM ambientCompressionWitness j) u = 0 at hker_u
      rw [sub_apply, smul_apply, id_apply, sub_eq_zero, Fin.sum_univ_one, comp_apply,
        hnorm, matrixTupleCLM_apply, Matrix.adjoint_toEuclideanCLM] at hker_u
      have h1 := congrFun (congrArg WithLp.ofLp hker_u) 1
      rw [PiLp.smul_apply, smul_eq_mul] at h1
      simp_rw [Matrix.toEuclideanCLM_apply_apply] at h1
      simpa [ambientCompressionWitness, Fin.sum_univ_two] using h1
    have hinner_0 : ⟪P e1, e1⟫_ℂ = ⟪P e1, P e1⟫_ℂ := by
      have hsub : e1 - P e1 ∈ Eᗮ := Submodule.sub_starProjection_mem_orthogonal e1
      have hperp : ⟪P e1, e1 - P e1⟫_ℂ = 0 := hsub (P e1) hPe1
      rwa [inner_sub_right, sub_eq_zero] at hperp
    have hlhs : ⟪P e1, e1⟫_ℂ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e1, horth_e0 (P e1) hPe1, RCLike.inner_apply]
    exact inner_self_eq_zero.mp (hlhs.symm.trans hinner_0).symm
  simp [hPe1_zero]

end ErrataWitnesses

end Papers.arxiv_2206_01503
