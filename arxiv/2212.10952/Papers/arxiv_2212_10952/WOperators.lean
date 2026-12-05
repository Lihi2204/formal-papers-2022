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

public import Papers.arxiv_2212_10952.TimeDiffOps

import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# W-Operators, Commutator Hierarchy, and Weighted Homogeneity

Formalizes the differential W-operators $\widehat{W}_0, \widehat{E}_1, \widehat{W}_{-1},
\widehat{W}_{-2}, \widehat{W}_{-n}$ of Section 2 of Alexander Alexandrov, *"On W-operators and
superintegrability for dessins d'enfant"* (`arXiv:2212.10952v1`), Eqs. (1)–(5), over any
commutative $\mathbb{Q}$-algebra `R`:

* `Papers.arxiv_2212_10952.wZero`, `Papers.arxiv_2212_10952.eOne`,
  `Papers.arxiv_2212_10952.wNegOne`, `Papers.arxiv_2212_10952.wNegTwo`,
  `Papers.arxiv_2212_10952.wNeg`: Eqs. (1)–(5).
* `Papers.arxiv_2212_10952.eOne_eq_lie_wZero_timeMul`: commutator relation
  $\widehat{E}_1 = [\widehat{W}_0, t_1]$.
* `Papers.arxiv_2212_10952.wNegOne_apply_eq_sum`: explicit differential formula of Eq. (3) for
  $\widehat{W}_{-1} = [\widehat{W}_0, \widehat{E}_1]$.
* `Papers.arxiv_2212_10952.opWeightedDeg_wNeg`,
  `Papers.arxiv_2212_10952.isWeightedHomogeneous_wNeg`: weighted degree
  $\deg \widehat{W}_{-n} = n$.

## Source correspondence

`MM.tex` (`arXiv:2212.10952v1`), Section 2: Eqs. (1)–(5).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10952

open Finset MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Differential W-operators (Eqs. (1)–(5)) -/

section WOperators

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- **Eq. (1)** of `MM.tex`: $N$-deformed cut-and-join operator
$\widehat{W}_0 = \frac{1}{2} \sum_{k,m \ge 1}(k m t_k t_m \partial_{k+m} +
(k+m) t_{k+m} \partial_k \partial_m) + N \sum_{k \ge 1} k t_k \partial_k$. -/
def wZero (N : R) : Module.End R (MvPolynomial ℕ+ R) :=
  cutJoinA R + cutJoinB R + N • eulerOp R

lemma wZero_def (N : R) : wZero R N = cutJoinA R + cutJoinB R + N • eulerOp R := by rfl

theorem wZero_apply_eq_sum (N : R) (p : MvPolynomial ℕ+ R) {B : ℕ} (hB : polyMaxVar R p ≤ B) :
    wZero R N p =
      algebraMap ℚ R (2 : ℚ)⁻¹ •
        ∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B,
          (timePsum R k * timePsum R m * MvPolynomial.pderiv (k + m) p +
            timePsum R (k + m) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p)) +
        N • ∑ k ∈ pnatIcc B, timePsum R k * MvPolynomial.pderiv k p := by
  rw [wZero_def, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
    cutJoinA_apply_eq_sum R p hB, cutJoinB_apply_eq_sum R p hB, eulerOp_apply_eq_sum R p hB,
    ← smul_add]
  congr 2
  simp_rw [← Finset.sum_add_distrib]

/-- **Eq. (2)** of `MM.tex`: raising operator
$\widehat{E}_1 = \sum_{k \ge 1} (k + 1) t_{k+1} \partial_k + N t_1$. -/
def eOne (N : R) : Module.End R (MvPolynomial ℕ+ R) :=
  shiftDerivOp R + N • timeMul R 1

omit [Algebra ℚ R] in
lemma eOne_def (N : R) : eOne R N = shiftDerivOp R + N • timeMul R 1 := by rfl

omit [Algebra ℚ R] in
theorem eOne_apply_eq_sum (N : R) (p : MvPolynomial ℕ+ R) {B : ℕ} (hB : polyMaxVar R p ≤ B) :
    eOne R N p =
      (∑ k ∈ pnatIcc B, timePsum R (k + 1) * MvPolynomial.pderiv k p) +
        N • (MvPolynomial.X 1 * p) := by
  rw [eOne_def, LinearMap.add_apply, LinearMap.smul_apply, shiftDerivOp_apply_eq_sum R p hB,
    timeMul_apply]

private lemma inv_two_mul_two : algebraMap ℚ R (2 : ℚ)⁻¹ * (2 : R) = 1 := by
  rw [← Nat.cast_two (R := R), ← map_natCast (algebraMap ℚ R) 2, ← map_mul,
    Nat.cast_two, inv_mul_cancel₀ (by norm_num), map_one]

private lemma lie_cutJoinA_timeMul_one : ⁅cutJoinA R, timeMul R 1⁆ = 0 := by
  refine LinearMap.ext fun p ↦ ?_
  let B := polyMaxVar R p + 1
  have hpB : polyMaxVar R p ≤ B := by omega
  have hx1 : polyMaxVar R (MvPolynomial.X 1) ≤ 1 := by simpa using (polyMaxVar_X R 1)
  have hxpB : polyMaxVar R (MvPolynomial.X 1 * p) ≤ B :=
    (polyMaxVar_mul_le R _ _).trans (max_le (hx1.trans (by omega)) hpB)
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, timeMul_apply,
    cutJoinA_apply_eq_sum R _ hxpB, cutJoinA_apply_eq_sum R _ hpB, timeMul_apply, mul_smul_comm,
    ← smul_sub]
  suffices h : (∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B,
      timePsum R k * timePsum R m * MvPolynomial.pderiv (k + m) (MvPolynomial.X 1 * p)) =
      MvPolynomial.X 1 * ∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B,
        timePsum R k * timePsum R m * MvPolynomial.pderiv (k + m) p by
    rw [h, sub_self, smul_zero, LinearMap.zero_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hne : (k + m : ℕ+) ≠ 1 := fun h ↦ by
    have := congrArg PNat.val h
    simp only [PNat.add_coe, PNat.one_coe] at this
    have := k.pos; have := m.pos; omega
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne.symm, zero_mul,
    zero_add]
  ring

private lemma lie_cutJoinB_timeMul_one : ⁅cutJoinB R, timeMul R 1⁆ = shiftDerivOp R := by
  refine LinearMap.ext fun p ↦ ?_
  let B := polyMaxVar R p + 1
  have hpB : polyMaxVar R p ≤ B := by omega
  have hx1 : polyMaxVar R (MvPolynomial.X 1) ≤ 1 := by simpa using (polyMaxVar_X R 1)
  have hxpB : polyMaxVar R (MvPolynomial.X 1 * p) ≤ B :=
    (polyMaxVar_mul_le R _ _).trans (max_le (hx1.trans (by omega)) hpB)
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, timeMul_apply,
    cutJoinB_apply_eq_sum R _ hxpB, cutJoinB_apply_eq_sum R _ hpB, timeMul_apply,
    shiftDerivOp_apply_eq_sum R _ hpB, mul_smul_comm, ← smul_sub]
  have h1mem : (1 : ℕ+) ∈ pnatIcc B := mem_pnatIcc_iff.mpr (by simp [B])
  have hterm : ∀ k ∈ pnatIcc B, ∀ m ∈ pnatIcc B,
      timePsum R (k + m) *
          MvPolynomial.pderiv k (MvPolynomial.pderiv m (MvPolynomial.X 1 * p)) -
        MvPolynomial.X 1 *
          (timePsum R (k + m) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p)) =
        (if m = 1 then timePsum R (k + 1) * MvPolynomial.pderiv k p else 0) +
          (if k = 1 then timePsum R (1 + m) * MvPolynomial.pderiv m p else 0) := by
    intro k _ m _
    have hpd_m : MvPolynomial.pderiv m (MvPolynomial.X 1 * p) =
        (if m = 1 then p else 0) + MvPolynomial.X 1 * MvPolynomial.pderiv m p := by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases hm : m = 1
      · subst hm; simp
      · simp [hm, Ne.symm hm]
    have hpd_km : MvPolynomial.pderiv k (MvPolynomial.pderiv m (MvPolynomial.X 1 * p)) =
        (if m = 1 then MvPolynomial.pderiv k p else 0) +
          (if k = 1 then MvPolynomial.pderiv m p else 0) +
          MvPolynomial.X 1 * MvPolynomial.pderiv k (MvPolynomial.pderiv m p) := by
      rw [hpd_m, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases hm : m = 1 <;> by_cases hk : k = 1 <;>
        simp [hm, hk, Ne.symm, add_assoc]
    rw [hpd_km]
    split_ifs with hm hk hk <;> simp [hm, hk] <;> ring
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun m hm ↦ hterm k hk m hm]
  simp_rw [Finset.sum_add_distrib]
  have hA : (∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B,
      if m = 1 then timePsum R (k + 1) * MvPolynomial.pderiv k p else 0) =
      ∑ k ∈ pnatIcc B, timePsum R (k + 1) * MvPolynomial.pderiv k p :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_ite_eq', ite_eq_left h1mem]
  have hB : (∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B,
      if k = 1 then timePsum R (1 + m) * MvPolynomial.pderiv m p else 0) =
      ∑ k ∈ pnatIcc B, timePsum R (k + 1) * MvPolynomial.pderiv k p := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Finset.sum_ite_eq', ite_eq_left h1mem, add_comm (1 : ℕ+) m]
  rw [hA, hB, ← two_smul R, smul_smul, inv_two_mul_two R, one_smul]

/-- Commutator relation $\widehat{E}_1 = [\widehat{W}_0, t_1]$. -/
theorem eOne_eq_lie_wZero_timeMul (N : R) :
    eOne R N = ⁅wZero R N, timeMul R 1⁆ := by
  rw [wZero_def, add_lie, add_lie, smul_lie, lie_cutJoinA_timeMul_one R,
    lie_cutJoinB_timeMul_one R, lie_eulerOp_timeMul_one R, zero_add, eOne_def]

/-- **Eq. (3)** of `MM.tex` (definitional commutator):
$\widehat{W}_{-1} = [\widehat{W}_0, \widehat{E}_1]$. -/
def wNegOne (N : R) : Module.End R (MvPolynomial ℕ+ R) :=
  ⁅wZero R N, eOne R N⁆

lemma wNegOne_def (N : R) : wNegOne R N = ⁅wZero R N, eOne R N⁆ := by rfl

private lemma lie_cutJoinA_shiftDerivOp (p : MvPolynomial ℕ+ R) :
    ⁅cutJoinA R, shiftDerivOp R⁆ p =
      ∑ k ∈ pnatIcc (polyMaxVar R p), ∑ m ∈ pnatIcc (polyMaxVar R p),
        timePsum R k * timePsum R m * MvPolynomial.pderiv (pnatAddSubOne k m) p := by
  let B₀ := polyMaxVar R p
  let B₁ := B₀ + 1
  let B := 2 * B₀ + 2
  have hsub1 : pnatIcc B₀ ⊆ pnatIcc B := fun k hk ↦ mem_pnatIcc_of_le (by omega) hk
  have hsub01 : pnatIcc B₀ ⊆ pnatIcc B₁ := fun k hk ↦ mem_pnatIcc_of_le (by omega) hk
  have hsub2 : pnatIcc B₁ ⊆ pnatIcc B := fun k hk ↦ mem_pnatIcc_of_le (by omega) hk
  have hspB : polyMaxVar R (shiftDerivOp R p) ≤ B := by
    rw [shiftDerivOp_apply_eq_sum R p le_rfl]
    refine polyMaxVar_sum_le _ _ fun k hk ↦ (polyMaxVar_mul_le R _ _).trans ?_
    exact max_le ((polyMaxVar_timePsum R (k + 1)).trans (by
      have := mem_pnatIcc_iff.mp hk; simp only [PNat.add_coe, PNat.one_coe]; omega))
      ((polyMaxVar_pderiv_le R k p).trans (by omega))
  have hcpB : polyMaxVar R (cutJoinA R p) ≤ B := by
    rw [cutJoinA_apply_eq_sum R p le_rfl]
    refine (polyMaxVar_smul_le R _ _).trans (polyMaxVar_sum_le _ _ fun k hk ↦ ?_)
    refine polyMaxVar_sum_le _ _ fun m hm ↦ (polyMaxVar_mul_le R _ _).trans ?_
    exact max_le ((polyMaxVar_mul_le R _ _).trans (max_le
      ((polyMaxVar_timePsum R k).trans (by have := mem_pnatIcc_iff.mp hk; omega))
      ((polyMaxVar_timePsum R m).trans (by have := mem_pnatIcc_iff.mp hm; omega))))
      ((polyMaxVar_pderiv_le R _ p).trans (by omega))
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    cutJoinA_apply_eq_sum R _ hspB, shiftDerivOp_apply_eq_sum R p le_rfl,
    shiftDerivOp_apply_eq_sum R _ hcpB, cutJoinA_apply_eq_sum R p le_rfl]
  simp_rw [Derivation.map_smul, mul_smul_comm]
  rw [← Finset.smul_sum, ← smul_sub]
  simp_rw [map_sum, Finset.mul_sum]
  have hAD_trim : (∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B, ∑ r ∈ pnatIcc B₀,
      timePsum R k * timePsum R m *
        MvPolynomial.pderiv (k + m) (timePsum R (r + 1) * MvPolynomial.pderiv r p)) =
      ∑ k ∈ pnatIcc B₁, ∑ m ∈ pnatIcc B₁, ∑ r ∈ pnatIcc B₀,
        timePsum R k * timePsum R m *
          MvPolynomial.pderiv (k + m) (timePsum R (r + 1) * MvPolynomial.pderiv r p) := by
    have hz : ∀ k m : ℕ+, (B₁ < (k : ℕ) ∨ B₁ < (m : ℕ)) → ∀ r ∈ pnatIcc B₀,
        MvPolynomial.pderiv (k + m) (timePsum R (r + 1) * MvPolynomial.pderiv r p) = 0 := by
      intro k m hgt r hr
      have hrb := mem_pnatIcc_iff.mp hr
      have hkm : B₁ < ((k + m : ℕ+) : ℕ) := by
        simp only [PNat.add_coe]; rcases hgt with h | h <;> [have := m.pos; have := k.pos] <;> omega
      have hne : k + m ≠ r + 1 := fun h ↦ by
        have := congrArg PNat.val h; simp only [PNat.add_coe, PNat.one_coe] at this; omega
      rw [MvPolynomial.pderiv_mul, pderiv_timePsum, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        zero_mul, zero_add,
        pderiv_eq_zero_of_lt ((polyMaxVar_pderiv_le R r p).trans_lt (by omega)), mul_zero]
    refine (Finset.sum_subset hsub2 fun k _ hk ↦ Finset.sum_eq_zero fun m _ ↦
      Finset.sum_eq_zero fun r hr ↦ by
        rw [hz k m (Or.inl (not_le.mp fun h ↦ hk (mem_pnatIcc_iff.mpr h))) r hr,
          mul_zero]).symm.trans ?_
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_subset hsub2 fun m _ hm ↦
      Finset.sum_eq_zero fun r hr ↦ by
        rw [hz k m (Or.inr (not_le.mp fun h ↦ hm (mem_pnatIcc_iff.mpr h))) r hr,
          mul_zero]).symm
  rw [hAD_trim]
  have hAD_exp : (∑ k ∈ pnatIcc B₁, ∑ m ∈ pnatIcc B₁, ∑ r ∈ pnatIcc B₀,
      timePsum R k * timePsum R m *
        MvPolynomial.pderiv (k + m) (timePsum R (r + 1) * MvPolynomial.pderiv r p)) =
      (∑ k ∈ pnatIcc B₁, ∑ m ∈ pnatIcc B₁, ((k : ℕ) + (m : ℕ) : R) •
        (timePsum R k * timePsum R m * MvPolynomial.pderiv (pnatAddSubOne k m) p)) +
      ∑ k ∈ pnatIcc B₀, ∑ m ∈ pnatIcc B₀, ∑ r ∈ pnatIcc B₀,
        timePsum R k * timePsum R m * timePsum R (r + 1) *
          MvPolynomial.pderiv (k + m) (MvPolynomial.pderiv r p) := by
    have hsplit : ∀ k m : ℕ+, (∑ r ∈ pnatIcc B₀, timePsum R k * timePsum R m *
        MvPolynomial.pderiv (k + m) (timePsum R (r + 1) * MvPolynomial.pderiv r p)) =
        (∑ r ∈ pnatIcc B₀, timePsum R k * timePsum R m *
          (if k + m = r + 1 then ((r + 1 : ℕ) : R) • MvPolynomial.pderiv r p else 0)) +
        ∑ r ∈ pnatIcc B₀, timePsum R k * timePsum R m * timePsum R (r + 1) *
          MvPolynomial.pderiv (k + m) (MvPolynomial.pderiv r p) := fun k m ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [MvPolynomial.pderiv_mul, pderiv_timePsum]
      by_cases h : k + m = r + 1
      · simp only [h, ite_true, PNat.add_coe, PNat.one_coe, smul_eq_C_mul]; ring
      · simp [h]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hmem : pnatAddSubOne k m ∈ pnatIcc B₀
      · have hterm : ∀ r ∈ pnatIcc B₀,
            timePsum R k * timePsum R m *
              (if k + m = r + 1 then ((r + 1 : ℕ) : R) • MvPolynomial.pderiv r p else 0) =
              if r = pnatAddSubOne k m then ((k : ℕ) + (m : ℕ) : R) •
                (timePsum R k * timePsum R m * MvPolynomial.pderiv (pnatAddSubOne k m) p)
              else 0 := fun r _ ↦ by
          have hiff : k + m = r + 1 ↔ r = pnatAddSubOne k m := by
            simp only [← PNat.coe_inj, PNat.add_coe, PNat.one_coe, pnatAddSubOne_val]
            have := k.pos; have := m.pos; omega
          by_cases h1 : k + m = r + 1 <;> by_cases h2 : r = pnatAddSubOne k m
          · subst h2
            have hr1 : (pnatAddSubOne k m : ℕ) + 1 = (k : ℕ) + (m : ℕ) := by
              rw [pnatAddSubOne_val]; have := k.pos; have := m.pos; omega
            simp only [h1, ite_true, hr1, Nat.cast_add, Algebra.smul_def]; ring
          · exact absurd (hiff.mp h1) h2
          · exact absurd (hiff.mpr h2) h1
          · simp [h1, h2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hmem]
      · have hgt : B₀ < (pnatAddSubOne k m : ℕ) :=
          not_le.mp fun h ↦ hmem (mem_pnatIcc_iff.mpr h)
        rw [pderiv_eq_zero_of_lt hgt, mul_zero, smul_zero]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hne : k + m ≠ r + 1 := fun heq ↦ by
          have := congrArg PNat.val heq; simp only [PNat.add_coe, PNat.one_coe] at this
          have := mem_pnatIcc_iff.mp hr; have := pnatAddSubOne_val k m; omega
        simp [hne]
    · have hzero : ∀ k m : ℕ+, (B₀ < (k : ℕ) ∨ B₀ < (m : ℕ)) →
          ∑ r ∈ pnatIcc B₀, timePsum R k * timePsum R m * timePsum R (r + 1) *
            MvPolynomial.pderiv (k + m) (MvPolynomial.pderiv r p) = 0 := fun k m hgt ↦
        Finset.sum_eq_zero fun r _ ↦ by
          have hkm : B₀ < ((k + m : ℕ+) : ℕ) := by
            simp only [PNat.add_coe]; rcases hgt with h | h <;>
              [have := m.pos; have := k.pos] <;> omega
          rw [pderiv_eq_zero_of_lt ((polyMaxVar_pderiv_le R r p).trans_lt hkm), mul_zero]
      refine (Finset.sum_subset hsub01 fun k _ hk ↦ Finset.sum_eq_zero fun m _ ↦
        hzero k m (Or.inl (not_le.mp fun h ↦ hk (mem_pnatIcc_iff.mpr h)))).symm.trans ?_
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_subset hsub01 fun m _ hm ↦
        hzero k m (Or.inr (not_le.mp fun h ↦ hm (mem_pnatIcc_iff.mpr h)))).symm
  have hDA_exp : (∑ r ∈ pnatIcc B, ∑ k ∈ pnatIcc B₀, ∑ m ∈ pnatIcc B₀,
      timePsum R (r + 1) *
        MvPolynomial.pderiv r (timePsum R k * timePsum R m * MvPolynomial.pderiv (k + m) p)) =
      (∑ k ∈ pnatIcc B₁, ∑ m ∈ pnatIcc B₁, (((k : ℕ) - 1 : R) + ((m : ℕ) - 1 : R)) •
        (timePsum R k * timePsum R m * MvPolynomial.pderiv (pnatAddSubOne k m) p)) +
      ∑ k ∈ pnatIcc B₀, ∑ m ∈ pnatIcc B₀, ∑ r ∈ pnatIcc B₀,
        timePsum R k * timePsum R m * timePsum R (r + 1) *
          MvPolynomial.pderiv (k + m) (MvPolynomial.pderiv r p) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := pnatIcc B) (t := pnatIcc B₀)]
    have hsplit : ∀ k ∈ pnatIcc B₀, ∀ m ∈ pnatIcc B₀,
        (∑ r ∈ pnatIcc B, timePsum R (r + 1) *
          MvPolynomial.pderiv r (timePsum R k * timePsum R m * MvPolynomial.pderiv (k + m) p)) =
        (((k : ℕ) : R) • (timePsum R (k + 1) * timePsum R m * MvPolynomial.pderiv (k + m) p) +
          ((m : ℕ) : R) • (timePsum R k * timePsum R (m + 1) * MvPolynomial.pderiv (k + m) p)) +
        ∑ r ∈ pnatIcc B₀, timePsum R k * timePsum R m * timePsum R (r + 1) *
          MvPolynomial.pderiv (k + m) (MvPolynomial.pderiv r p) := by
      intro k hk m hm
      have hterm : ∀ r ∈ pnatIcc B,
          timePsum R (r + 1) *
            MvPolynomial.pderiv r (timePsum R k * timePsum R m * MvPolynomial.pderiv (k + m) p) =
          (if r = k then ((k : ℕ) : R) •
              (timePsum R (k + 1) * timePsum R m * MvPolynomial.pderiv (k + m) p) else 0) +
          (if r = m then ((m : ℕ) : R) •
              (timePsum R k * timePsum R (m + 1) * MvPolynomial.pderiv (k + m) p) else 0) +
          timePsum R k * timePsum R m * timePsum R (r + 1) *
            MvPolynomial.pderiv (k + m) (MvPolynomial.pderiv r p) := by
        intro r _
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, pderiv_timePsum, pderiv_timePsum,
          MvPolynomial.pderiv_comm r (k + m)]
        by_cases hrk : r = k <;> by_cases hrm : r = m
        · subst hrk; subst hrm; simp only [ite_true, smul_eq_C_mul]; ring
        · subst hrk; simp only [ite_true, hrm, ite_false, smul_eq_C_mul]; ring
        · subst hrm; simp only [ite_true, hrk, ite_false, smul_eq_C_mul]; ring
        · simp [hrk, hrm]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq', ite_eq_left (hsub1 hk), Finset.sum_ite_eq', ite_eq_left (hsub1 hm)]
      congr 1
      refine (Finset.sum_subset hsub1 fun r _ hr ↦ ?_).symm
      have hrgt : B₀ < (r : ℕ) := not_le.mp fun h ↦ hr (mem_pnatIcc_iff.mpr h)
      rw [pderiv_eq_zero_of_lt hrgt, map_zero, mul_zero]
    rw [Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun m hm ↦ hsplit k hk m hm]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    have hre1 : (∑ k ∈ pnatIcc B₀, ∑ m ∈ pnatIcc B₀,
        ((k : ℕ) : R) • (timePsum R (k + 1) * timePsum R m * MvPolynomial.pderiv (k + m) p)) =
        ∑ a ∈ pnatIcc B₁, ∑ b ∈ pnatIcc B₁, (((a : ℕ) - 1 : R)) •
          (timePsum R a * timePsum R b * MvPolynomial.pderiv (pnatAddSubOne a b) p) := by
      have hdrop : (∑ a ∈ pnatIcc B₁, ∑ b ∈ pnatIcc B₁, (((a : ℕ) - 1 : R)) •
          (timePsum R a * timePsum R b * MvPolynomial.pderiv (pnatAddSubOne a b) p)) =
          ∑ a ∈ pnatIcc B₁, ∑ b ∈ pnatIcc B₀, (((a : ℕ) - 1 : R)) •
            (timePsum R a * timePsum R b * MvPolynomial.pderiv (pnatAddSubOne a b) p) := by
        refine Finset.sum_congr rfl fun a _ ↦
          (Finset.sum_subset hsub01 fun b _ hb ↦ ?_).symm
        have hbgt : B₀ < (b : ℕ) := not_le.mp fun h ↦ hb (mem_pnatIcc_iff.mpr h)
        have hgt : B₀ < (pnatAddSubOne a b : ℕ) := by
          rw [pnatAddSubOne_val]; have := a.pos; omega
        rw [pderiv_eq_zero_of_lt hgt, mul_zero, smul_zero]
      rw [hdrop, pnatIcc_succ B₀, Finset.sum_insert (one_notMem_image_add_one _)]
      have h1z : (∑ b ∈ pnatIcc B₀, (((1 : ℕ+) : ℕ) - 1 : R) •
          (timePsum R 1 * timePsum R b * MvPolynomial.pderiv (pnatAddSubOne 1 b) p)) = 0 := by
        simp
      rw [h1z, zero_add, Finset.sum_image (fun x _ y _ h ↦ add_one_injective h)]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [show ((k + 1 : ℕ+) : ℕ) = (k : ℕ) + 1 by simp only [PNat.add_coe, PNat.one_coe],
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
        show pnatAddSubOne (k + 1) b = k + b from PNat.coe_injective (by
          simp only [pnatAddSubOne_val, PNat.add_coe, PNat.one_coe]; omega)]
    have hre2 : (∑ k ∈ pnatIcc B₀, ∑ m ∈ pnatIcc B₀,
        ((m : ℕ) : R) • (timePsum R k * timePsum R (m + 1) * MvPolynomial.pderiv (k + m) p)) =
        ∑ a ∈ pnatIcc B₁, ∑ b ∈ pnatIcc B₁, (((b : ℕ) - 1 : R)) •
          (timePsum R a * timePsum R b * MvPolynomial.pderiv (pnatAddSubOne a b) p) := by
      rw [Finset.sum_comm]
      have hre1' : (∑ m ∈ pnatIcc B₀, ∑ k ∈ pnatIcc B₀,
          ((m : ℕ) : R) • (timePsum R (m + 1) * timePsum R k * MvPolynomial.pderiv (m + k) p)) =
          ∑ b ∈ pnatIcc B₁, ∑ a ∈ pnatIcc B₁, (((b : ℕ) - 1 : R)) •
            (timePsum R a * timePsum R b * MvPolynomial.pderiv (pnatAddSubOne a b) p) := by
        have hdrop : (∑ b ∈ pnatIcc B₁, ∑ a ∈ pnatIcc B₁, (((b : ℕ) - 1 : R)) •
            (timePsum R a * timePsum R b * MvPolynomial.pderiv (pnatAddSubOne a b) p)) =
            ∑ b ∈ pnatIcc B₁, ∑ a ∈ pnatIcc B₀, (((b : ℕ) - 1 : R)) •
              (timePsum R a * timePsum R b * MvPolynomial.pderiv (pnatAddSubOne a b) p) := by
          refine Finset.sum_congr rfl fun b _ ↦
            (Finset.sum_subset hsub01 fun a _ ha ↦ ?_).symm
          have hagt : B₀ < (a : ℕ) := not_le.mp fun h ↦ ha (mem_pnatIcc_iff.mpr h)
          have hgt : B₀ < (pnatAddSubOne a b : ℕ) := by
            rw [pnatAddSubOne_val]; have := b.pos; omega
          rw [pderiv_eq_zero_of_lt hgt, mul_zero, smul_zero]
        rw [hdrop, pnatIcc_succ B₀, Finset.sum_insert (one_notMem_image_add_one _)]
        have h1z : (∑ a ∈ pnatIcc B₀, (((1 : ℕ+) : ℕ) - 1 : R) •
            (timePsum R a * timePsum R 1 * MvPolynomial.pderiv (pnatAddSubOne a 1) p)) = 0 := by
          simp
        rw [h1z, zero_add, Finset.sum_image (fun x _ y _ h ↦ add_one_injective h)]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [show ((m + 1 : ℕ+) : ℕ) = (m : ℕ) + 1 by simp only [PNat.add_coe, PNat.one_coe],
          Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_comm (timePsum R a),
          show pnatAddSubOne a (m + 1) = m + a from PNat.coe_injective (by
            simp only [pnatAddSubOne_val, PNat.add_coe, PNat.one_coe]; omega)]
      refine (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_comm (timePsum R k) (timePsum R (m + 1)), add_comm k m]).trans ?_
      rw [hre1', Finset.sum_comm]
    rw [hre1, hre2]
    simp_rw [← Finset.sum_add_distrib, ← add_smul]
  rw [hAD_exp, hDA_exp, add_sub_add_right_eq_sub]
  have hfin : (∑ k ∈ pnatIcc B₁, ∑ m ∈ pnatIcc B₁, ((k : ℕ) + (m : ℕ) : R) •
      (timePsum R k * timePsum R m * MvPolynomial.pderiv (pnatAddSubOne k m) p)) -
      (∑ k ∈ pnatIcc B₁, ∑ m ∈ pnatIcc B₁, (((k : ℕ) - 1 : R) + ((m : ℕ) - 1 : R)) •
        (timePsum R k * timePsum R m * MvPolynomial.pderiv (pnatAddSubOne k m) p)) =
      (2 : R) • ∑ k ∈ pnatIcc B₁, ∑ m ∈ pnatIcc B₁,
        timePsum R k * timePsum R m * MvPolynomial.pderiv (pnatAddSubOne k m) p := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← sub_smul]
    congr 1
    ring
  rw [hfin, smul_smul, inv_two_mul_two R, one_smul]
  refine (Finset.sum_subset hsub01 fun k _ hk ↦ Finset.sum_eq_zero fun m _ ↦ ?_).symm.trans ?_
  · have hkgt : B₀ < (k : ℕ) := not_le.mp fun h ↦ hk (mem_pnatIcc_iff.mpr h)
    have hgt : B₀ < (pnatAddSubOne k m : ℕ) := by
      rw [pnatAddSubOne_val]; have := m.pos; omega
    rw [pderiv_eq_zero_of_lt hgt, mul_zero]
  · refine Finset.sum_congr rfl fun k _ ↦ (Finset.sum_subset hsub01 fun m _ hm ↦ ?_).symm
    have hmgt : B₀ < (m : ℕ) := not_le.mp fun h ↦ hm (mem_pnatIcc_iff.mpr h)
    have hgt : B₀ < (pnatAddSubOne k m : ℕ) := by
      rw [pnatAddSubOne_val]; have := k.pos; omega
    rw [pderiv_eq_zero_of_lt hgt, mul_zero]

private lemma lie_cutJoinB_shiftDerivOp (p : MvPolynomial ℕ+ R) :
    ⁅cutJoinB R, shiftDerivOp R⁆ p =
      ∑ k ∈ pnatIcc (polyMaxVar R p), ∑ m ∈ pnatIcc (polyMaxVar R p),
        timePsum R (k + m + 1) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p) := by
  let B₀ := polyMaxVar R p
  let B := 2 * B₀ + 2
  have hsub1 : pnatIcc B₀ ⊆ pnatIcc B := fun k hk ↦ mem_pnatIcc_of_le (by omega) hk
  have hspB : polyMaxVar R (shiftDerivOp R p) ≤ B := by
    rw [shiftDerivOp_apply_eq_sum R p le_rfl]
    refine polyMaxVar_sum_le _ _ fun k hk ↦ (polyMaxVar_mul_le R _ _).trans ?_
    exact max_le ((polyMaxVar_timePsum R (k + 1)).trans (by
      have := mem_pnatIcc_iff.mp hk; simp only [PNat.add_coe, PNat.one_coe]; omega))
      ((polyMaxVar_pderiv_le R k p).trans (by omega))
  have hcpB : polyMaxVar R (cutJoinB R p) ≤ B := by
    rw [cutJoinB_apply_eq_sum R p le_rfl]
    refine (polyMaxVar_smul_le R _ _).trans (polyMaxVar_sum_le _ _ fun k hk ↦ ?_)
    refine polyMaxVar_sum_le _ _ fun m hm ↦ (polyMaxVar_mul_le R _ _).trans ?_
    exact max_le ((polyMaxVar_timePsum R (k + m)).trans (by
      have := mem_pnatIcc_iff.mp hk; have := mem_pnatIcc_iff.mp hm
      simp only [PNat.add_coe]; omega))
      (((polyMaxVar_pderiv_le R k _).trans (polyMaxVar_pderiv_le R m p)).trans (by omega))
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    cutJoinB_apply_eq_sum R _ hspB, shiftDerivOp_apply_eq_sum R p le_rfl,
    shiftDerivOp_apply_eq_sum R _ hcpB, cutJoinB_apply_eq_sum R p le_rfl]
  simp_rw [Derivation.map_smul, mul_smul_comm]
  rw [← Finset.smul_sum, ← smul_sub]
  simp_rw [map_sum, Finset.mul_sum]
  have hBS_exp : (∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B, ∑ r ∈ pnatIcc B₀,
      timePsum R (k + m) * MvPolynomial.pderiv k
        (MvPolynomial.pderiv m (timePsum R (r + 1) * MvPolynomial.pderiv r p))) =
      (∑ k ∈ pnatIcc B₀, ∑ m ∈ pnatIcc B₀, ((m + 1 : ℕ) : R) •
        (timePsum R (k + m + 1) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p))) +
      (∑ k ∈ pnatIcc B₀, ∑ m ∈ pnatIcc B₀, ((k + 1 : ℕ) : R) •
        (timePsum R (k + m + 1) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p))) +
      ∑ k ∈ pnatIcc B₀, ∑ m ∈ pnatIcc B₀, ∑ r ∈ pnatIcc B₀,
        timePsum R (k + m) * timePsum R (r + 1) *
          MvPolynomial.pderiv k (MvPolynomial.pderiv m (MvPolynomial.pderiv r p)) := by
    have hterm : ∀ k m r : ℕ+, timePsum R (k + m) * MvPolynomial.pderiv k
        (MvPolynomial.pderiv m (timePsum R (r + 1) * MvPolynomial.pderiv r p)) =
        (if m = r + 1 then ((r + 1 : ℕ) : R) •
          (timePsum R (k + (r + 1)) * MvPolynomial.pderiv k (MvPolynomial.pderiv r p)) else 0) +
        (if k = r + 1 then ((r + 1 : ℕ) : R) •
          (timePsum R (r + 1 + m) * MvPolynomial.pderiv m (MvPolynomial.pderiv r p)) else 0) +
        timePsum R (k + m) * timePsum R (r + 1) *
          MvPolynomial.pderiv k (MvPolynomial.pderiv m (MvPolynomial.pderiv r p)) := fun k m r ↦ by
      rw [MvPolynomial.pderiv_mul, pderiv_timePsum]
      by_cases hm : m = r + 1
      · subst hm
        simp only [ite_true, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
          zero_mul, zero_add, pderiv_timePsum, PNat.add_coe, PNat.one_coe, smul_eq_C_mul]
        by_cases hk : k = r + 1
        · subst hk; simp only [ite_true]; ring
        · simp only [hk, ite_false]; ring
      · simp only [hm, ite_false, zero_mul, zero_add, MvPolynomial.pderiv_mul, pderiv_timePsum]
        by_cases hk : k = r + 1
        · subst hk; simp only [ite_true, PNat.add_coe, PNat.one_coe, smul_eq_C_mul]; ring
        · simp only [hk, ite_false]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · simp_rw [Finset.sum_comm (s := pnatIcc B) (t := pnatIcc B₀)]
        have hdrop : (∑ r ∈ pnatIcc B₀, ∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B,
            if m = r + 1 then ((r + 1 : ℕ) : R) •
              (timePsum R (k + (r + 1)) * MvPolynomial.pderiv k (MvPolynomial.pderiv r p))
            else 0) =
            ∑ r ∈ pnatIcc B₀, ∑ k ∈ pnatIcc B, ((r + 1 : ℕ) : R) •
              (timePsum R (k + (r + 1)) * MvPolynomial.pderiv k (MvPolynomial.pderiv r p)) :=
          Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun k _ ↦ by
            have hrp : r + 1 ∈ pnatIcc B := mem_pnatIcc_iff.mpr (by
              have := mem_pnatIcc_iff.mp hr; simp only [PNat.add_coe, PNat.one_coe]; omega)
            rw [Finset.sum_ite_eq', ite_eq_left hrp]
        rw [hdrop, Finset.sum_comm]
        refine (Finset.sum_subset hsub1 fun k _ hk ↦ Finset.sum_eq_zero fun r _ ↦ ?_).symm.trans
          ?_
        · have hkgt : B₀ < (k : ℕ) := not_le.mp fun h ↦ hk (mem_pnatIcc_iff.mpr h)
          rw [pderiv_eq_zero_of_lt ((polyMaxVar_pderiv_le R r p).trans_lt hkgt), mul_zero,
            smul_zero]
        · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          rw [add_assoc k m 1]
      · simp_rw [Finset.sum_comm (s := pnatIcc B) (t := pnatIcc B₀)]
        have hdrop : (∑ r ∈ pnatIcc B₀, ∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B,
            if k = r + 1 then ((r + 1 : ℕ) : R) •
              (timePsum R (r + 1 + m) * MvPolynomial.pderiv m (MvPolynomial.pderiv r p))
            else 0) =
            ∑ r ∈ pnatIcc B₀, ∑ m ∈ pnatIcc B, ((r + 1 : ℕ) : R) •
              (timePsum R (r + 1 + m) * MvPolynomial.pderiv m (MvPolynomial.pderiv r p)) :=
          Finset.sum_congr rfl fun r hr ↦ by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hrp : r + 1 ∈ pnatIcc B := mem_pnatIcc_iff.mpr (by
              have := mem_pnatIcc_iff.mp hr; simp only [PNat.add_coe, PNat.one_coe]; omega)
            rw [Finset.sum_ite_eq', ite_eq_left hrp]
        rw [hdrop]
        refine (Finset.sum_congr rfl fun k _ ↦
          (Finset.sum_subset hsub1 fun m _ hm ↦ ?_).symm).trans ?_
        · have hmgt : B₀ < (m : ℕ) := not_le.mp fun h ↦ hm (mem_pnatIcc_iff.mpr h)
          rw [pderiv_eq_zero_of_lt ((polyMaxVar_pderiv_le R k p).trans_lt hmgt),
            mul_zero, smul_zero]
        · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by
            rw [add_right_comm k 1 m, MvPolynomial.pderiv_comm m k]
    · have hz : ∀ k m : ℕ+, (B₀ < (k : ℕ) ∨ B₀ < (m : ℕ)) →
          ∑ r ∈ pnatIcc B₀, timePsum R (k + m) * timePsum R (r + 1) *
            MvPolynomial.pderiv k (MvPolynomial.pderiv m (MvPolynomial.pderiv r p)) = 0 :=
        fun k m hgt ↦ Finset.sum_eq_zero fun r _ ↦ by
          rcases hgt with hk | hm
          · rw [MvPolynomial.pderiv_comm m r, MvPolynomial.pderiv_comm k r,
              MvPolynomial.pderiv_comm k m, pderiv_eq_zero_of_lt hk, map_zero, map_zero, mul_zero]
          · rw [MvPolynomial.pderiv_comm m r, pderiv_eq_zero_of_lt hm, map_zero, map_zero,
              mul_zero]
      refine (Finset.sum_subset hsub1 fun k _ hk ↦ Finset.sum_eq_zero fun m _ ↦
        hz k m (Or.inl (not_le.mp fun h ↦ hk (mem_pnatIcc_iff.mpr h)))).symm.trans ?_
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_subset hsub1 fun m _ hm ↦
        hz k m (Or.inr (not_le.mp fun h ↦ hm (mem_pnatIcc_iff.mpr h)))).symm
  have hSB_exp : (∑ r ∈ pnatIcc B, ∑ k ∈ pnatIcc B₀, ∑ m ∈ pnatIcc B₀,
      timePsum R (r + 1) * MvPolynomial.pderiv r
        (timePsum R (k + m) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p))) =
      (∑ k ∈ pnatIcc B₀, ∑ m ∈ pnatIcc B₀, ((k + m : ℕ) : R) •
        (timePsum R (k + m + 1) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p))) +
      ∑ k ∈ pnatIcc B₀, ∑ m ∈ pnatIcc B₀, ∑ r ∈ pnatIcc B₀,
        timePsum R (k + m) * timePsum R (r + 1) *
          MvPolynomial.pderiv k (MvPolynomial.pderiv m (MvPolynomial.pderiv r p)) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := pnatIcc B) (t := pnatIcc B₀)]
    have hsplit : ∀ k ∈ pnatIcc B₀, ∀ m ∈ pnatIcc B₀,
        (∑ r ∈ pnatIcc B, timePsum R (r + 1) * MvPolynomial.pderiv r
          (timePsum R (k + m) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p))) =
        ((k + m : ℕ) : R) •
          (timePsum R (k + m + 1) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p)) +
        ∑ r ∈ pnatIcc B₀, timePsum R (k + m) * timePsum R (r + 1) *
          MvPolynomial.pderiv k (MvPolynomial.pderiv m (MvPolynomial.pderiv r p)) := by
      intro k hk m hm
      have hterm : ∀ r ∈ pnatIcc B,
          timePsum R (r + 1) * MvPolynomial.pderiv r
            (timePsum R (k + m) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p)) =
          (if r = k + m then ((k + m : ℕ) : R) •
            (timePsum R (k + m + 1) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p)) else 0) +
          timePsum R (k + m) * timePsum R (r + 1) *
            MvPolynomial.pderiv k (MvPolynomial.pderiv m (MvPolynomial.pderiv r p)) := fun r _ ↦ by
        rw [MvPolynomial.pderiv_mul, pderiv_timePsum, MvPolynomial.pderiv_comm r k,
          MvPolynomial.pderiv_comm r m]
        by_cases hr : r = k + m
        · subst hr; simp only [ite_true, PNat.add_coe, smul_eq_C_mul]; ring
        · simp [hr]; ring
      have hkmB : k + m ∈ pnatIcc B := mem_pnatIcc_iff.mpr (by
        have := mem_pnatIcc_iff.mp hk; have := mem_pnatIcc_iff.mp hm
        simp only [PNat.add_coe]; omega)
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left hkmB]
      congr 1
      refine (Finset.sum_subset hsub1 fun r _ hr ↦ ?_).symm
      have hrgt : B₀ < (r : ℕ) := not_le.mp fun h ↦ hr (mem_pnatIcc_iff.mpr h)
      rw [pderiv_eq_zero_of_lt hrgt, map_zero, map_zero, mul_zero]
    refine (Finset.sum_congr rfl fun k hk ↦
      Finset.sum_congr rfl fun m hm ↦ hsplit k hk m hm).trans ?_
    simp_rw [Finset.sum_add_distrib]
  rw [hBS_exp, hSB_exp, add_sub_add_right_eq_sub]
  have hfin : ((∑ k ∈ pnatIcc B₀, ∑ m ∈ pnatIcc B₀, ((m + 1 : ℕ) : R) •
      (timePsum R (k + m + 1) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p))) +
      ∑ k ∈ pnatIcc B₀, ∑ m ∈ pnatIcc B₀, ((k + 1 : ℕ) : R) •
        (timePsum R (k + m + 1) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p))) -
      (∑ k ∈ pnatIcc B₀, ∑ m ∈ pnatIcc B₀, ((k + m : ℕ) : R) •
        (timePsum R (k + m + 1) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p))) =
      (2 : R) • ∑ k ∈ pnatIcc B₀, ∑ m ∈ pnatIcc B₀,
        timePsum R (k + m + 1) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p) := by
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← add_smul, ← sub_smul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [hfin, smul_smul, inv_two_mul_two R, one_smul]

/-- **Eq. (3)** of `MM.tex` (explicit differential operator formula):
$\widehat{W}_{-1} = \sum_{k,m \ge 1}(k m t_k t_m \partial_{k+m-1} +
(k+m+1) t_{k+m+1} \partial_k \partial_m) + 2N \sum_{k \ge 1} (k+1) t_{k+1} \partial_k +
N^2 t_1$. -/
theorem wNegOne_apply_eq_sum (N : R) (p : MvPolynomial ℕ+ R) {B : ℕ} (hB : polyMaxVar R p ≤ B) :
    wNegOne R N p =
      (∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B,
        (timePsum R k * timePsum R m * MvPolynomial.pderiv (pnatAddSubOne k m) p +
          timePsum R (k + m + 1) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p))) +
        (2 * N) • (∑ k ∈ pnatIcc B, timePsum R (k + 1) * MvPolynomial.pderiv k p) +
        (N ^ 2) • (MvPolynomial.X 1 * p) := by
  have hcomm : wNegOne R N =
      (⁅cutJoinA R, shiftDerivOp R⁆ + ⁅cutJoinB R, shiftDerivOp R⁆) +
        (2 * N) • shiftDerivOp R + (N ^ 2) • timeMul R 1 := by
    rw [wNegOne_def, wZero_def, eOne_def]
    simp only [lie_add, add_lie, lie_smul, smul_lie, lie_cutJoinA_timeMul_one R,
      lie_cutJoinB_timeMul_one R, lie_eulerOp_timeMul_one R, lie_eulerOp_shiftDerivOp R,
      zero_add]
    refine LinearMap.ext fun q ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add]
    rw [two_mul, add_smul, sq, mul_smul]
    abel
  rw [hcomm, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, lie_cutJoinA_shiftDerivOp R, lie_cutJoinB_shiftDerivOp R,
    shiftDerivOp_apply_eq_sum R p hB, timeMul_apply]
  have hsub : pnatIcc (polyMaxVar R p) ⊆ pnatIcc B := fun k hk ↦ mem_pnatIcc_of_le hB hk
  have hA : (∑ k ∈ pnatIcc (polyMaxVar R p), ∑ m ∈ pnatIcc (polyMaxVar R p),
      timePsum R k * timePsum R m * MvPolynomial.pderiv (pnatAddSubOne k m) p) =
      ∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B,
        timePsum R k * timePsum R m * MvPolynomial.pderiv (pnatAddSubOne k m) p := by
    refine Finset.sum_subset hsub (fun k _ hk ↦ Finset.sum_eq_zero fun m _ ↦ ?_) |>.trans ?_
    · have hkgt : polyMaxVar R p < (k : ℕ) := not_le.mp fun h ↦ hk (mem_pnatIcc_iff.mpr h)
      have hgt : polyMaxVar R p < (pnatAddSubOne k m : ℕ) := by
        rw [pnatAddSubOne_val]; have := m.pos; omega
      rw [pderiv_eq_zero_of_lt hgt, mul_zero]
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_subset hsub fun m _ hm ↦ ?_
      have hmgt : polyMaxVar R p < (m : ℕ) := not_le.mp fun h ↦ hm (mem_pnatIcc_iff.mpr h)
      have hgt : polyMaxVar R p < (pnatAddSubOne k m : ℕ) := by
        rw [pnatAddSubOne_val]; have := k.pos; omega
      rw [pderiv_eq_zero_of_lt hgt, mul_zero]
  have hBsum : (∑ k ∈ pnatIcc (polyMaxVar R p), ∑ m ∈ pnatIcc (polyMaxVar R p),
      timePsum R (k + m + 1) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p)) =
      ∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B,
        timePsum R (k + m + 1) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p) := by
    refine Finset.sum_subset hsub (fun k _ hk ↦ Finset.sum_eq_zero fun m _ ↦ ?_) |>.trans ?_
    · have hkgt : polyMaxVar R p < (k : ℕ) := not_le.mp fun h ↦ hk (mem_pnatIcc_iff.mpr h)
      rw [MvPolynomial.pderiv_comm k m, pderiv_eq_zero_of_lt hkgt, map_zero, mul_zero]
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_subset hsub fun m _ hm ↦ ?_
      have hmgt : polyMaxVar R p < (m : ℕ) := not_le.mp fun h ↦ hm (mem_pnatIcc_iff.mpr h)
      rw [pderiv_eq_zero_of_lt hmgt, map_zero, mul_zero]
  rw [hA, hBsum]
  simp_rw [← Finset.sum_add_distrib]

/-- **Eq. (4)** of `MM.tex`: $\widehat{W}_{-2} = [\widehat{W}_{-1}, \widehat{E}_1]$. -/
def wNegTwo (N : R) : Module.End R (MvPolynomial ℕ+ R) :=
  ⁅wNegOne R N, eOne R N⁆

lemma wNegTwo_def (N : R) : wNegTwo R N = ⁅wNegOne R N, eOne R N⁆ := by rfl

/-- **Eq. (5)** of `MM.tex`: recursive hierarchy $\widehat{W}_{-n}$ for $n \ge 0$, with
$\widehat{W}_0$, $\widehat{W}_{-1} = [\widehat{W}_0, \widehat{E}_1]$,
$\widehat{W}_{-2} = [\widehat{W}_{-1}, \widehat{E}_1]$, and
$\widehat{W}_{-n-1} = \frac{1}{n} [\widehat{W}_{-1}, \widehat{W}_{-n}]$ for $n \ge 2$. -/
def wNeg (N : R) : ℕ → Module.End R (MvPolynomial ℕ+ R)
  | 0 => wZero R N
  | 1 => wNegOne R N
  | 2 => wNegTwo R N
  | n + 3 => algebraMap ℚ R ((n + 2 : ℕ) : ℚ)⁻¹ • ⁅wNegOne R N, wNeg N (n + 2)⁆

@[simp] lemma wNeg_zero (N : R) : wNeg R N 0 = wZero R N := by rfl

@[simp] lemma wNeg_one (N : R) : wNeg R N 1 = wNegOne R N := by rfl

@[simp] lemma wNeg_two (N : R) : wNeg R N 2 = wNegTwo R N := by rfl

/-- Recursive formula (Eq. (5) of `MM.tex`):
$\widehat{W}_{-n-1} = \frac{1}{n}[\widehat{W}_{-1}, \widehat{W}_{-n}]$ for $n \ge 2$. -/
theorem wNeg_succ (N : R) {n : ℕ} (hn : 2 ≤ n) :
    wNeg R N (n + 1) = algebraMap ℚ R (n : ℚ)⁻¹ • ⁅wNegOne R N, wNeg R N n⁆ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_assoc k 2 1, wNeg]

end WOperators

/-! ### 2. Weighted homogeneity $\deg \widehat{W}_{-n} = n$ -/

section WOpHomogeneity

variable (R : Type*) [CommRing R] [Algebra ℚ R]

theorem opWeightedDeg_wZero (N : R) : OpWeightedDeg R 0 (wZero R N) := by
  rw [wZero_def]
  exact opWeightedDeg_add R
    (opWeightedDeg_add R (opWeightedDeg_cutJoinA R) (opWeightedDeg_cutJoinB R))
    (opWeightedDeg_smul R N (opWeightedDeg_eulerOp R))

omit [Algebra ℚ R] in
theorem opWeightedDeg_eOne (N : R) : OpWeightedDeg R 1 (eOne R N) := by
  rw [eOne_def]
  exact opWeightedDeg_add R (opWeightedDeg_shiftDerivOp R)
    (opWeightedDeg_smul R N (opWeightedDeg_timeMul R 1))

theorem opWeightedDeg_wNegOne (N : R) : OpWeightedDeg R 1 (wNegOne R N) := by
  rw [wNegOne_def]
  exact opWeightedDeg_lie R (opWeightedDeg_wZero R N) (opWeightedDeg_eOne R N)

theorem opWeightedDeg_wNegTwo (N : R) : OpWeightedDeg R 2 (wNegTwo R N) := by
  rw [wNegTwo_def]
  exact opWeightedDeg_lie R (opWeightedDeg_wNegOne R N) (opWeightedDeg_eOne R N)

/-- All W-operators $\widehat{W}_{-n}$ are weighted homogeneous of degree $n$ with respect to
$\deg t_k = -\deg \partial/\partial t_k = k$. -/
theorem opWeightedDeg_wNeg (N : R) (n : ℕ) : OpWeightedDeg R n (wNeg R N n) := by
  match n with
  | 0 => simpa using opWeightedDeg_wZero R N
  | 1 => simpa using opWeightedDeg_wNegOne R N
  | 2 => simpa using opWeightedDeg_wNegTwo R N
  | k + 3 =>
    rw [wNeg_succ R N (by omega : 2 ≤ k + 2)]
    refine opWeightedDeg_smul R _ ?_
    have h1 := opWeightedDeg_wNegOne R N
    have hk := opWeightedDeg_wNeg N (k + 2)
    rw [show k + 3 = 1 + (k + 2) by omega]
    exact opWeightedDeg_lie R h1 hk

theorem isWeightedHomogeneous_wNeg (N : R) (n m : ℕ) {p : MvPolynomial ℕ+ R}
    (hp : p.IsWeightedHomogeneous PNat.val m) :
    (wNeg R N n p).IsWeightedHomogeneous PNat.val (m + n) :=
  (opWeightedDeg_def R n (wNeg R N n)).mp (opWeightedDeg_wNeg R N n) hp

omit [Algebra ℚ R] in
theorem isWeightedHomogeneous_eOne (N : R) (m : ℕ) {p : MvPolynomial ℕ+ R}
    (hp : p.IsWeightedHomogeneous PNat.val m) :
    (eOne R N p).IsWeightedHomogeneous PNat.val (m + 1) :=
  (opWeightedDeg_def R 1 (eOne R N)).mp (opWeightedDeg_eOne R N) hp

theorem isWeightedHomogeneous_wZero (N : R) (m : ℕ) {p : MvPolynomial ℕ+ R}
    (hp : p.IsWeightedHomogeneous PNat.val m) :
    (wZero R N p).IsWeightedHomogeneous PNat.val m := by
  simpa using (opWeightedDeg_def R 0 (wZero R N)).mp (opWeightedDeg_wZero R N) hp

end WOpHomogeneity

end Papers.arxiv_2212_10952
