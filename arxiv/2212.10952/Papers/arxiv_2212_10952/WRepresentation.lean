module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Alexandrov, "On W-operators and
   superintegrability for dessins d'enfant", arXiv:2212.10952 (v1),
   https://arxiv.org/abs/2212.10952, DOI: https://doi.org/10.1140/epjc/s10052-023-11308-1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10952.FermionWRepresentation

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.MurnaghanNakayama

/-!
# Explicit Schur Action of $\widehat{W}_{-n}$ and W-Representation Theorem (Eqs. (6)–(7))

Establishes the content-product diagonal operator `phiContent` ($\mathcal{D}_N$), its
intertwining identities with `wZero`, `eOne`, `wNegOne`, and `wNeg` for $n \ge 2$:
$$
  \widehat{W}_{-n} \circ \mathcal{D}_N = \mathcal{D}_N \circ p_n \qquad (n \ge 2),
$$
the explicit action of $\widehat{W}_{-n}$ on time-variable Schur functions `timeSchur R lam`
and on monomials `p_n^m`, the graded operator exponential `expOpSeries`, and the W-representation
theorem (Eqs. (6)–(7) of `arXiv:2212.10952v1`):
$$
  \exp\Bigl(\frac{1}{n} \widehat{W}_{-n}\Bigr) \cdot 1 = Z_{-n}({\bf t}) \qquad (n \ge 2).
$$

## Main declarations

* `Papers.arxiv_2212_10952.phiContent`: content-product diagonal operator $\mathcal{D}_N$.
* `Papers.arxiv_2212_10952.wNegOne_comp_phiContent`:
  $\widehat{W}_{-1} \circ \mathcal{D}_N = \mathcal{D}_N \circ \widehat{E}_1$.
* `Papers.arxiv_2212_10952.wNeg_comp_phiContent`:
  $\widehat{W}_{-n} \circ \mathcal{D}_N = \mathcal{D}_N \circ p_n$ for all $n \ge 2$.
* `Papers.arxiv_2212_10952.wNeg_pow_one`, `Papers.arxiv_2212_10952.wNeg_timeSchur`:
  power action on `1` and explicit Murnaghan--Nakayama Schur action of $\widehat{W}_{-n}$.
* `Papers.arxiv_2212_10952.expOpSeries`,
  `Papers.arxiv_2212_10952.wNegExpSeries_eq_zPartFun`: Eqs. (6)–(7) for all $n \ge 2$.

## Source correspondence

`MM.tex` (`arXiv:2212.10952v1`), Section 2: Eqs. (6)–(7)
(and the WLZZ Schur action referenced before Eq. (7)).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10952

open Finset MvPolynomial TauCeti
open YoungDiagram (ofPartition)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Content-product diagonal operator `phiContent` ($\mathcal{D}_N$) -/

section PhiContent

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Diagonal content-product operator $\mathcal{D}_N$ on $R[{\bf t}]$ sending
$s_\lambda({\bf t}) \mapsto [N]^\lambda s_\lambda({\bf t})$, where
$[N]^\lambda = \prod_{(i,j)\in\lambda}(N + j - i)$. -/
def phiContent (N : R) : Module.End R (MvPolynomial ℕ+ R) where
  toFun p := ∑ d ∈ Finset.range (p.weightedTotalDegree PNat.val + 1), ∑ lam : d.Partition,
    (YoungDiagram.diagramRisingFactorial N (ofPartition lam) * timeSchurCoeff R lam p) •
      timeSchur R lam
  map_add' p q := by
    let D := max (p.weightedTotalDegree PNat.val) (q.weightedTotalDegree PNat.val)
    have hsum (r : MvPolynomial ℕ+ R) (hr : r.weightedTotalDegree PNat.val ≤ D) :
        (∑ d ∈ Finset.range (r.weightedTotalDegree PNat.val + 1), ∑ lam : d.Partition,
          (YoungDiagram.diagramRisingFactorial N (ofPartition lam) * timeSchurCoeff R lam r) •
            timeSchur R lam) =
        ∑ d ∈ Finset.range (D + 1), ∑ lam : d.Partition,
          (YoungDiagram.diagramRisingFactorial N (ofPartition lam) * timeSchurCoeff R lam r) •
            timeSchur R lam := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr)) fun d _ hnot ↦ ?_
      refine Finset.sum_eq_zero fun lam _ ↦ ?_
      have hdlt : r.weightedTotalDegree PNat.val < d := by
        simp only [Finset.mem_range, not_lt] at hnot; omega
      rw [timeSchurCoeff_eq_zero_of_weightedTotalDegree_lt R le_rfl hdlt lam, mul_zero, zero_smul]
    have hpq : (p + q).weightedTotalDegree PNat.val ≤ D := by
      rw [MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
      intro s hs
      rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
      · exact (MvPolynomial.le_weightedTotalDegree PNat.val h).trans (le_max_left _ _)
      · exact (MvPolynomial.le_weightedTotalDegree PNat.val h).trans (le_max_right _ _)
    rw [hsum (p + q) hpq, hsum p (le_max_left _ _), hsum q (le_max_right _ _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [← add_smul, ← mul_add, ← timeSchurCoeffLM_apply R lam (p + q),
      (timeSchurCoeffLM R lam).map_add, timeSchurCoeffLM_apply, timeSchurCoeffLM_apply]
  map_smul' c p := by
    let D := p.weightedTotalDegree PNat.val
    have hcp : (c • p).weightedTotalDegree PNat.val ≤ D := by
      rw [MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
      intro s hs
      refine MvPolynomial.le_weightedTotalDegree PNat.val ?_
      rw [MvPolynomial.mem_support_iff] at hs ⊢
      intro h0
      apply hs
      rw [MvPolynomial.coeff_smul, h0, smul_zero]
    have hsum : (∑ d ∈ Finset.range ((c • p).weightedTotalDegree PNat.val + 1), ∑ lam : d.Partition,
        (YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
          timeSchurCoeff R lam (c • p)) • timeSchur R lam) =
        ∑ d ∈ Finset.range (D + 1), ∑ lam : d.Partition,
          (YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
            timeSchurCoeff R lam (c • p)) • timeSchur R lam := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hcp)) fun d _ hnot ↦ ?_
      refine Finset.sum_eq_zero fun lam _ ↦ ?_
      have hdlt : (c • p).weightedTotalDegree PNat.val < d := by
        simp only [Finset.mem_range, not_lt] at hnot; omega
      rw [timeSchurCoeff_eq_zero_of_weightedTotalDegree_lt R le_rfl hdlt lam, mul_zero, zero_smul]
    rw [RingHom.id_apply, hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [smul_smul, ← timeSchurCoeffLM_apply R lam (c • p),
      (timeSchurCoeffLM R lam).map_smul, timeSchurCoeffLM_apply, smul_eq_mul]
    congr 1; ring

theorem phiContent_eq_sum (N : R) (p : MvPolynomial ℕ+ R) {D : ℕ}
    (hD : p.weightedTotalDegree PNat.val ≤ D) :
    phiContent R N p = ∑ d ∈ Finset.range (D + 1), ∑ lam : d.Partition,
      (YoungDiagram.diagramRisingFactorial N (ofPartition lam) * timeSchurCoeff R lam p) •
        timeSchur R lam := by
  change (∑ d ∈ Finset.range (p.weightedTotalDegree PNat.val + 1), _) = _
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hD)) fun d _ hnot ↦ ?_
  refine Finset.sum_eq_zero fun lam _ ↦ ?_
  have hdlt : p.weightedTotalDegree PNat.val < d := by
    simp only [Finset.mem_range, not_lt] at hnot; omega
  rw [timeSchurCoeff_eq_zero_of_weightedTotalDegree_lt R le_rfl hdlt lam, mul_zero, zero_smul]

@[simp] theorem phiContent_timeSchur (N : R) {d : ℕ} (lam : d.Partition) :
    phiContent R N (timeSchur R lam) =
      YoungDiagram.diagramRisingFactorial N (ofPartition lam) • timeSchur R lam := by
  have hD : (timeSchur R lam).weightedTotalDegree PNat.val ≤ d := by
    rw [MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
    intro s hs
    exact le_of_eq ((isWeightedHomogeneous_timeSchur R lam) (MvPolynomial.mem_support_iff.mp hs))
  rw [phiContent_eq_sum R N (timeSchur R lam) hD,
    Finset.sum_eq_single d
      (fun d' _ hne ↦ Finset.sum_eq_zero fun μ _ ↦ by
        rw [timeSchurCoeff_timeSchur, dite_eq_right hne, mul_zero, zero_smul])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le le_rfl)) hnot),
    Finset.sum_eq_single lam
      (fun μ _ hne ↦ by
        rw [timeSchurCoeff_timeSchur_same, ite_eq_right hne, mul_zero, zero_smul])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot),
    timeSchurCoeff_timeSchur_same, ite_eq_left rfl, mul_one]

@[simp] theorem phiContent_one (N : R) : phiContent R N 1 = 1 := by
  have h1 : (1 : MvPolynomial ℕ+ R) = timeSchur R (Nat.Partition.indiscrete 0) :=
    (timeSchur_zero R _).symm
  have hbot : ofPartition (Nat.Partition.indiscrete 0) = ⊥ :=
    YoungDiagram.ext (Finset.card_eq_zero.mp (by simp) |>.trans YoungDiagram.cells_bot.symm)
  rw [h1, phiContent_timeSchur, hbot, YoungDiagram.diagramRisingFactorial_bot, one_smul]

/-- Diagonal content operator `phiContent R N` preserves weighted homogeneity of degree `m`. -/
theorem isWeightedHomogeneous_phiContent (N : R) {m : ℕ} {p : MvPolynomial ℕ+ R}
    (hp : p.IsWeightedHomogeneous PNat.val m) :
    (phiContent R N p).IsWeightedHomogeneous PNat.val m := by
  obtain ⟨c, rfl⟩ := eq_sum_timeSchur_of_isWeightedHomogeneous R hp
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun lam _ ↦ ?_
  rw [map_smul, phiContent_timeSchur, smul_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  simpa only [zero_add] using
    (MvPolynomial.isWeightedHomogeneous_C _ _).mul (isWeightedHomogeneous_timeSchur R lam)

/-- Diagonal content operator `phiContent R N` commutes with `wZero R N`. -/
theorem phiContent_comm_wZero (N : R) :
    Commute (phiContent R N) (wZero R N) := by
  refine LinearMap.ext fun p ↦ ?_
  suffices hschur : ∀ (d : ℕ) (lam : d.Partition),
      phiContent R N (wZero R N (timeSchur R lam)) =
        wZero R N (phiContent R N (timeSchur R lam)) by
    conv_lhs =>
      rw [mul_apply_eq_comp, eq_sum_timeSchurCoeff_smul_timeSchur R p le_rfl]
      simp only [map_sum, map_smul, hschur]
    conv_rhs =>
      rw [mul_apply_eq_comp, eq_sum_timeSchurCoeff_smul_timeSchur R p le_rfl]
      simp only [map_sum, map_smul]
  intro d lam
  rw [wZero_timeSchur, map_smul, phiContent_timeSchur, map_smul, wZero_timeSchur, smul_comm]

/-- Key intertwining relation for $\widehat{E}_1$:
$\mathcal{D}_N \circ t_1 = \widehat{E}_1 \circ \mathcal{D}_N$. -/
theorem phiContent_comp_timeMul_one (N : R) :
    phiContent R N * timeMul R 1 = eOne R N * phiContent R N := by
  refine LinearMap.ext fun p ↦ ?_
  suffices hschur : ∀ (d : ℕ) (lam : d.Partition),
      phiContent R N (timeMul R 1 (timeSchur R lam)) =
        eOne R N (phiContent R N (timeSchur R lam)) by
    conv_lhs =>
      rw [mul_apply_eq_comp, eq_sum_timeSchurCoeff_smul_timeSchur R p le_rfl]
      simp only [map_sum, map_smul, hschur]
    conv_rhs =>
      rw [mul_apply_eq_comp, eq_sum_timeSchurCoeff_smul_timeSchur R p le_rfl]
      simp only [map_sum, map_smul]
  intro d lam
  rw [timeMul_one_timeSchur, map_sum, phiContent_timeSchur, map_smul, eOne_timeSchur,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [phiContent_timeSchur, smul_smul]
  congr 1
  obtain ⟨c, hc, herase, hsub⟩ := contentSum_sub_of_interlaced (Finset.mem_filter.mp hμ).2
  rw [hsub]
  rw [YoungDiagram.diagramRisingFactorial_def, YoungDiagram.diagramRisingFactorial_def,
    ← herase, hc.cells_erase, ← Finset.prod_erase_mul _ _ hc.mem, mul_comm,
    YoungDiagram.cellContent_mk]
  push_cast
  ring

end PhiContent

/-! ### 2. Intertwining $\widehat{W}_{-n} \circ \mathcal{D}_N = \mathcal{D}_N \circ p_n$ -/

section WNegIntertwining

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Intertwining for $\widehat{W}_{-1}$:
$\widehat{W}_{-1} \circ \mathcal{D}_N = \mathcal{D}_N \circ \widehat{E}_1$. -/
theorem wNegOne_comp_phiContent (N : R) :
    wNegOne R N * phiContent R N = phiContent R N * eOne R N := by
  have h1 : wNegOne R N * phiContent R N = phiContent R N * ⁅wZero R N, timeMul R 1⁆ := by
    rw [wNegOne_def, Ring.lie_def, sub_mul, Ring.lie_def, mul_sub]
    congr 1
    · rw [mul_assoc (wZero R N), ← phiContent_comp_timeMul_one R N, ← mul_assoc,
        ← (phiContent_comm_wZero R N).eq, mul_assoc]
    · rw [mul_assoc (eOne R N), ← (phiContent_comm_wZero R N).eq, ← mul_assoc,
        ← phiContent_comp_timeMul_one R N, mul_assoc]
  rwa [← eOne_eq_lie_wZero_timeMul R N] at h1

omit [Algebra ℚ R] in
private lemma lie_eOne_timePsumMul (N : R) (n : ℕ+) :
    ⁅eOne R N, timePsumMul R n⁆ = ((n : ℕ) : R) • timePsumMul R (n + 1) := by
  refine LinearMap.ext fun p ↦ ?_
  let B := max (polyMaxVar R p) (n : ℕ) + 1
  have hpB : polyMaxVar R p ≤ B := (le_max_left (polyMaxVar R p) (n : ℕ)).trans (by omega)
  have hnpB : polyMaxVar R (timePsum R n * p) ≤ B :=
    (polyMaxVar_mul_le R _ _).trans (max_le
      ((polyMaxVar_timePsum R n).trans ((le_max_right (polyMaxVar R p) (n : ℕ)).trans (by omega)))
      hpB)
  have hnB : n ∈ pnatIcc B :=
    mem_pnatIcc_iff.mpr ((le_max_right (polyMaxVar R p) (n : ℕ)).trans (by omega))
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    LinearMap.smul_apply, timePsumMul_apply, timePsumMul_apply,
    eOne_apply_eq_sum R N (timePsum R n * p) hnpB, eOne_apply_eq_sum R N p hpB]
  have hdiff : (∑ k ∈ pnatIcc B, timePsum R (k + 1) * MvPolynomial.pderiv k (timePsum R n * p)) -
      timePsum R n * ∑ k ∈ pnatIcc B, timePsum R (k + 1) * MvPolynomial.pderiv k p =
      ((n : ℕ) : R) • (timePsum R (n + 1) * p) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ pnatIcc B,
        timePsum R (k + 1) * MvPolynomial.pderiv k (timePsum R n * p) -
          timePsum R n * (timePsum R (k + 1) * MvPolynomial.pderiv k p) =
          if k = n then ((n : ℕ) : R) • (timePsum R (n + 1) * p) else 0 := fun k _ ↦ by
      rw [MvPolynomial.pderiv_mul, pderiv_timePsum]
      by_cases hk : k = n
      · subst hk; simp only [ite_true, smul_eq_C_mul]; ring
      · simp [hk]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hnB]
  rw [timePsumMul_apply]
  have hN : N • (MvPolynomial.X 1 * (timePsum R n * p)) =
      timePsum R n * (N • (MvPolynomial.X 1 * p)) := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    ring
  calc (∑ k ∈ pnatIcc B, timePsum R (k + 1) * MvPolynomial.pderiv k (timePsum R n * p)) +
        N • (MvPolynomial.X 1 * (timePsum R n * p)) -
      timePsum R n * ((∑ k ∈ pnatIcc B, timePsum R (k + 1) * MvPolynomial.pderiv k p) +
        N • (MvPolynomial.X 1 * p))
      = (∑ k ∈ pnatIcc B, timePsum R (k + 1) * MvPolynomial.pderiv k (timePsum R n * p)) -
          timePsum R n * ∑ k ∈ pnatIcc B, timePsum R (k + 1) * MvPolynomial.pderiv k p := by
        rw [mul_add, hN]; ring
    _ = ((n : ℕ) : R) • (timePsum R (n + 1) * p) := hdiff

omit [Algebra ℚ R] in
private lemma lie_eOne_timeMul_one (N : R) :
    ⁅eOne R N, timeMul R 1⁆ = timePsumMul R 2 := by
  have h1 : timeMul R 1 = timePsumMul R 1 := LinearMap.ext fun p ↦ by
    simp [timeMul_apply, timePsumMul_apply, timePsum_def]
  rw [h1]
  simpa only [PNat.one_coe, Nat.cast_one, one_smul, show (1 : ℕ+) + 1 = 2 from rfl] using
    lie_eOne_timePsumMul R N 1

/-- Key intertwining relation for the entire hierarchy $\widehat{W}_{-n}$ ($n \ge 2$):
$\widehat{W}_{-n} \circ \mathcal{D}_N = \mathcal{D}_N \circ p_n$. -/
theorem wNeg_comp_phiContent (N : R) {n : ℕ} (hn : 2 ≤ n) :
    wNeg R N n * phiContent R N = phiContent R N * timePsumMul R (Nat.toPNat n (by omega)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [wNeg_two, wNegTwo_def, Ring.lie_def, sub_mul]
    have h1 : wNegOne R N * (eOne R N * phiContent R N) -
        eOne R N * (wNegOne R N * phiContent R N) =
        phiContent R N * ⁅eOne R N, timeMul R 1⁆ := by
      rw [Ring.lie_def, mul_sub]
      congr 1
      · rw [← phiContent_comp_timeMul_one R N, ← mul_assoc, wNegOne_comp_phiContent R N, mul_assoc]
      · rw [wNegOne_comp_phiContent R N, ← mul_assoc, ← phiContent_comp_timeMul_one R N, mul_assoc]
    rw [mul_assoc, mul_assoc, h1, lie_eOne_timeMul_one R N]
    rfl
  | succ n hn ih =>
    have hterm1 : wNegOne R N * wNeg R N n * phiContent R N =
        phiContent R N * (eOne R N * timePsumMul R (Nat.toPNat n (by omega))) := by
      rw [mul_assoc (wNegOne R N), ih, ← mul_assoc, wNegOne_comp_phiContent R N, mul_assoc]
    have hterm2 : wNeg R N n * wNegOne R N * phiContent R N =
        phiContent R N * (timePsumMul R (Nat.toPNat n (by omega)) * eOne R N) := by
      rw [mul_assoc (wNeg R N n), wNegOne_comp_phiContent R N, ← mul_assoc (wNeg R N n), ih,
        mul_assoc]
    rw [wNeg_succ R N hn, smul_mul_assoc, Ring.lie_def, sub_mul, hterm1, hterm2, ← mul_sub,
      ← Ring.lie_def, lie_eOne_timePsumMul, mul_smul_comm]
    have hm : algebraMap ℚ R (n : ℚ)⁻¹ * ((n : ℕ) : R) = 1 := by
      have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show ((n : ℕ) : R) = algebraMap ℚ R (n : ℚ) by simp, ← map_mul,
        inv_mul_cancel₀ hn0, map_one]
    rw [smul_smul, show ((Nat.toPNat n (by omega) : ℕ+) : ℕ) = n from rfl, hm, one_smul]
    rfl

end WNegIntertwining

/-! ### 3. Explicit Schur action and power formula for $\widehat{W}_{-n}$ -/

section WNegAction

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Repeated application of $\widehat{W}_{-n}$ ($n \ge 2$) on `1`:
$\widehat{W}_{-n}^m(1) = \mathcal{D}_N(p_n^m)$. -/
theorem wNeg_pow_one (N : R) {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (wNeg R N n ^ m) 1 = phiContent R N (timePsum R (Nat.toPNat n (by omega)) ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, one_apply_eq_self, phiContent_one]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    have hc := LinearMap.congr_fun (wNeg_comp_phiContent R N hn)
      (timePsum R (Nat.toPNat n (by omega)) ^ m)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, timePsumMul_apply, ← pow_succ'] at hc
    exact hc

/-- Explicit action of $\widehat{W}_{-n}^m$ ($n \ge 2$) on `1` in the Schur basis:
$\bigl(\frac{1}{n}\widehat{W}_{-n}\bigr)^m(1) =
m! \sum_{\lambda \vdash nm} \Bigl(\prod_{(i,j)\in\lambda}(N + j - i)\Bigr)
s_\lambda(\delta_{k,n}) s_\lambda({\bf t})$. -/
theorem scaled_wNeg_pow_one_eq_sum_timeSchur (N : R) {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    ((algebraMap ℚ R (n : ℚ)⁻¹ • wNeg R N n) ^ m) 1 =
      (m.factorial : R) • ∑ lam : (n * m).Partition,
        (YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
          evalDelta R n (timeSchur R lam)) • timeSchur R lam := by
  have h1 : (algebraMap ℚ R (n : ℚ)⁻¹ • wNeg R N n) ^ m =
      (algebraMap ℚ R (n : ℚ)⁻¹ ^ m) • wNeg R N n ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, pow_succ, ih, smul_mul_smul_comm]
  rw [h1, LinearMap.smul_apply, wNeg_pow_one R N hn m]
  have hp_eq : algebraMap ℚ R (n : ℚ)⁻¹ ^ m • timePsum R (Nat.toPNat n (by omega)) ^ m =
      MvPolynomial.X (Nat.toPNat n (by omega)) ^ m := by
    rw [timePsum_def, smul_pow, smul_smul, ← mul_pow]
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1 : algebraMap ℚ R (n : ℚ)⁻¹ * ((Nat.toPNat n (by omega) : ℕ+) : R) = 1 := by
      rw [show (Nat.toPNat n (by omega) : ℕ) = n from rfl,
        show (n : R) = algebraMap ℚ R (n : ℚ) by simp, ← map_mul, inv_mul_cancel₀ hn0, map_one]
    rw [hm1, one_pow, one_smul]
  rw [← LinearMap.map_smul, hp_eq]
  have hcauchy := sum_evalDelta_smul_timeSchur R (by omega : 0 < n) m
  have hX : (m.factorial : R) • ∑ lam : (n * m).Partition,
      evalDelta R n (timeSchur R lam) • timeSchur R lam =
      MvPolynomial.X (Nat.toPNat n (by omega)) ^ m := by
    have hsm := congrArg ((m.factorial : R) • ·) hcauchy
    rw [smul_smul] at hsm
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hmf : (m.factorial : R) * algebraMap ℚ R (m.factorial : ℚ)⁻¹ = 1 := by
      rw [show (m.factorial : R) = algebraMap ℚ R (m.factorial : ℚ) by simp, ← map_mul,
        mul_inv_cancel₀ hm0, map_one]
    rw [hmf, one_smul] at hsm
    exact hsm
  rw [← hX, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [map_smul, phiContent_timeSchur, smul_smul, mul_comm]

/-- Explicit Murnaghan--Nakayama / WLZZ action of $\widehat{W}_{-n}$ ($n \ge 2$) on
`phiContent R N (timeSchur R lam)`:
$\widehat{W}_{-n}(\mathcal{D}_N(s_\lambda({\bf t}))) =
\sum_{\mu \vdash |\lambda| + n,\; \text{rim hook } \mu/\lambda}
(-1)^{\mathrm{ht}(\mu/\lambda)} \mathcal{D}_N(s_\mu({\bf t}))$. -/
theorem wNeg_phiContent_timeSchur (N : R) {n : ℕ} (hn : 2 ≤ n) {d : ℕ} (lam : d.Partition) :
    wNeg R N n (phiContent R N (timeSchur R lam)) =
      ∑ μ ∈ @Finset.filter (d + n).Partition
          (fun μ ↦ (ofPartition μ).IsRimHook (ofPartition lam))
          (Classical.decPred _) Finset.univ,
        ((-1 : R) ^ ((ofPartition μ).rimHookHeight (ofPartition lam)) *
          YoungDiagram.diagramRisingFactorial N (ofPartition μ)) • timeSchur R μ := by
  classical
  have hc := LinearMap.congr_fun (wNeg_comp_phiContent R N hn) (timeSchur R lam)
  rw [mul_apply_eq_comp, mul_apply_eq_comp] at hc
  rw [hc, timePsumMul_apply]
  have hmn : timePsum R (Nat.toPNat n (by omega)) * timeSchur R lam =
      ∑ μ ∈ @Finset.filter (d + n).Partition
          (fun μ ↦ (ofPartition μ).IsRimHook (ofPartition lam))
          (Classical.decPred _) Finset.univ,
        ((-1 : R) ^ ((ofPartition μ).rimHookHeight (ofPartition lam))) • timeSchur R μ := by
    refine (timeToSymmEquiv R).injective ?_
    rw [map_mul, timeToSymmEquiv_timePsum, timeToSymmEquiv_timeSchur, map_sum]
    refine TauCeti.SymmetricFunction.ext_specialization fun M ↦ ?_
    rw [map_mul, TauCeti.SymmetricFunction.specialization_of,
      TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stablePsum,
      TauCeti.coe_stableSymmetricProj_stableSchur,
      show (Nat.toPNat n (by omega) : ℕ) = n from rfl,
      TauCeti.psum_mul_schurPoly (σ := Fin M) (R := R) lam (by omega : 0 < n), map_sum]
    refine Finset.sum_congr (by ext μ; simp) fun μ _ ↦ ?_
    rw [map_smul, timeToSymmEquiv_timeSchur, map_smul, TauCeti.SymmetricFunction.specialization_of,
      TauCeti.coe_stableSymmetricProj_stableSchur, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simp
  rw [hmn, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_smul, phiContent_timeSchur, smul_smul]

/-- Explicit WLZZ Schur-basis action of $\widehat{W}_{-n}$ ($n \ge 2$) over any field $K$ of
characteristic zero where $[N]^\lambda \neq 0$ (e.g. generic $N \in \mathbb{Q}(N)$ or
$N \notin \{j - i : (i,j) \in \lambda\}$):
$\widehat{W}_{-n}(s_\lambda({\bf t})) = \sum_{\mu / \lambda \text{ rim hook}}
(-1)^{\mathrm{ht}(\mu/\lambda)} \frac{[N]^\mu}{[N]^\lambda} s_\mu({\bf t})$. -/
theorem wNeg_timeSchur {K : Type*} [Field K] [CharZero K] (N : K) {n : ℕ} (hn : 2 ≤ n)
    {d : ℕ} (lam : d.Partition)
    (hN : YoungDiagram.diagramRisingFactorial N (ofPartition lam) ≠ 0) :
    wNeg K N n (timeSchur K lam) =
      ∑ μ ∈ @Finset.filter (d + n).Partition
          (fun μ ↦ (ofPartition μ).IsRimHook (ofPartition lam))
          (Classical.decPred _) Finset.univ,
        ((-1 : K) ^ ((ofPartition μ).rimHookHeight (ofPartition lam)) *
          YoungDiagram.diagramRisingFactorial N (ofPartition μ) /
          YoungDiagram.diagramRisingFactorial N (ofPartition lam)) • timeSchur K μ := by
  have h := congrArg ((YoungDiagram.diagramRisingFactorial N (ofPartition lam))⁻¹ • ·)
    (wNeg_phiContent_timeSchur K N hn lam)
  rw [phiContent_timeSchur, map_smul, smul_smul, inv_mul_cancel₀ hN, one_smul] at h
  rw [h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [smul_smul]
  congr 1
  field_simp [hN]

end WNegAction

/-! ### 4. Graded operator exponential and W-representation (Eqs. (6)–(7)) -/

section WRepresentationTheorem

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Formal power series $\exp(T) \cdot 1 = \sum_{m \ge 0} \frac{1}{m!} T^m(1) \in R\llbracket
{\bf t}\rrbracket$ for any operator `T` of positive weighted homogeneous degree `n ≥ 1`. On each
monomial $\alpha$ of weight $d$, only the term $m = d / n$ (if $n \mid d$) can contribute. -/
def expOpSeries {n : ℕ} (_ : 1 ≤ n) (T : Module.End R (MvPolynomial ℕ+ R))
    (_ : OpWeightedDeg R n T) : TimeSeries R :=
  fun α ↦
    if n ∣ Finsupp.weight PNat.val α then
      algebraMap ℚ R ((Finsupp.weight PNat.val α / n).factorial : ℚ)⁻¹ *
        ((T ^ (Finsupp.weight PNat.val α / n)) 1).coeff α
    else 0

@[simp] lemma coeff_expOpSeries {n : ℕ} (hn : 1 ≤ n) (T : Module.End R (MvPolynomial ℕ+ R))
    (hT : OpWeightedDeg R n T) (α : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff α (expOpSeries R hn T hT) =
      if n ∣ Finsupp.weight PNat.val α then
        algebraMap ℚ R ((Finsupp.weight PNat.val α / n).factorial : ℚ)⁻¹ *
          ((T ^ (Finsupp.weight PNat.val α / n)) 1).coeff α
      else 0 := by
  rfl

omit [Algebra ℚ R] in
theorem isWeightedHomogeneous_pow_one_of_opWeightedDeg {n : ℕ}
    (T : Module.End R (MvPolynomial ℕ+ R)) (hT : OpWeightedDeg R n T) (m : ℕ) :
    ((T ^ m) 1).IsWeightedHomogeneous PNat.val (n * m) := by
  induction m with
  | zero =>
    rw [pow_zero, mul_zero, one_apply_eq_self]
    exact MvPolynomial.isWeightedHomogeneous_one R PNat.val
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.mul_succ]
    exact (opWeightedDeg_def R n T).mp hT ih

theorem coeff_expOpSeries_eq_coeff_sum {n : ℕ} (hn : 1 ≤ n)
    (T : Module.End R (MvPolynomial ℕ+ R)) (hT : OpWeightedDeg R n T)
    (M : ℕ) (α : ℕ+ →₀ ℕ) (hwt : Finsupp.weight PNat.val α ≤ n * M) :
    MvPowerSeries.coeff α (expOpSeries R hn T hT) =
      ∑ m ∈ Finset.range (M + 1),
        (algebraMap ℚ R (m.factorial : ℚ)⁻¹ • (T ^ m) 1).coeff α := by
  classical
  rw [coeff_expOpSeries]
  by_cases hd : n ∣ Finsupp.weight PNat.val α
  · obtain ⟨m₀, hm₀⟩ := hd
    have hq : Finsupp.weight PNat.val α / n = m₀ := by
      rw [hm₀, Nat.mul_div_cancel_left _ (by omega)]
    have hm₀M : m₀ ≤ M := by
      rw [hm₀] at hwt
      exact Nat.le_of_mul_le_mul_left hwt (by omega)
    rw [ite_eq_left ⟨m₀, hm₀⟩, hq]
    symm
    refine (Finset.sum_eq_single m₀ ?_ ?_).trans ?_
    · intro m _ hmne
      by_cases h0 : ((T ^ m) 1).coeff α = 0
      · rw [MvPolynomial.coeff_smul, h0, smul_zero]
      · exfalso
        have hhom := isWeightedHomogeneous_pow_one_of_opWeightedDeg R T hT m
        have hwm := hhom h0
        rw [hm₀] at hwm
        exact hmne (Nat.mul_left_cancel (by omega : 0 < n) hwm.symm)
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm₀M)) hnot
    · rw [MvPolynomial.coeff_smul, smul_eq_mul]
  · rw [ite_eq_right hd]
    symm
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases h0 : ((T ^ m) 1).coeff α = 0
    · rw [MvPolynomial.coeff_smul, h0, smul_zero]
    · exfalso
      have hhom := isWeightedHomogeneous_pow_one_of_opWeightedDeg R T hT m
      exact hd ⟨m, hhom h0⟩

/-- **Eqs. (6)–(7)** of `MM.tex` (W-representation of $Z_{-n}({\bf t})$):
for every $n \ge 2$ and every $N \in R$,
$$
  \exp\Bigl(\frac{1}{n} \widehat{W}_{-n}\Bigr) \cdot 1 =
    \sum_{\lambda} \frac{s_\lambda({\bf 1})}{s_\lambda(\delta_{k,1})}
      s_\lambda(\delta_{k,n}) s_\lambda({\bf t}) = Z_{-n}({\bf t}).
$$ -/
theorem wNegExpSeries_eq_zPartFun (N : R) {n : ℕ} (hn : 2 ≤ n) :
    expOpSeries R (by omega : 1 ≤ n)
        (algebraMap ℚ R (n : ℚ)⁻¹ • wNeg R N n)
        (opWeightedDeg_smul R _ (opWeightedDeg_wNeg R N n)) =
      zPartFun R N n := by
  ext α
  rw [coeff_expOpSeries, coeff_zPartFun]
  by_cases hd : n ∣ Finsupp.weight PNat.val α
  · obtain ⟨m, hm⟩ := hd
    have hq : Finsupp.weight PNat.val α / n = m := by
      rw [hm, Nat.mul_div_cancel_left _ (by omega)]
    rw [ite_eq_left ⟨m, hm⟩, hq, scaled_wNeg_pow_one_eq_sum_timeSchur R N hn m,
      MvPolynomial.coeff_smul, smul_eq_mul, ← mul_assoc]
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hfac : algebraMap ℚ R (m.factorial : ℚ)⁻¹ * (m.factorial : R) = 1 := by
      rw [show (m.factorial : R) = algebraMap ℚ R (m.factorial : ℚ) by simp, ← map_mul,
        inv_mul_cancel₀ hm0, map_one]
    rw [hfac, one_mul, MvPolynomial.coeff_sum]
    have hsum : ∀ {d : ℕ} (hd_eq : n * m = d),
        (∑ lam : (n * m).Partition,
          ((YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
            evalDelta R n (timeSchur R lam)) • timeSchur R lam).coeff α) =
        ∑ lam : d.Partition,
          YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
            evalDelta R n (timeSchur R lam) * (timeSchur R lam).coeff α := by
      rintro _ rfl
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
    exact hsum hm.symm
  · rw [ite_eq_right hd]
    symm
    refine Finset.sum_eq_zero fun lam _ ↦ ?_
    rw [evalDelta_timeSchur_eq R (by omega : 0 < n) lam, dite_eq_right hd, mul_zero, zero_mul]

end WRepresentationTheorem

end Papers.arxiv_2212_10952
