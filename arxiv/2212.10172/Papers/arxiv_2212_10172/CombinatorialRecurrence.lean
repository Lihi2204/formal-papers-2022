module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "On Higher Partial Derivatives
   of Implicit Functions and their Combinatorics", arXiv:2212.10172,
   https://arxiv.org/abs/2212.10172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10172.PartitionIndex
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Operations and Recurrence

This module formalizes the combinatorial operations and recurrence of Section 3 of Shaul Zemel's
paper "On Higher Partial Derivatives of Implicit Functions and their Combinatorics"
(`arXiv:2212.10172v1`):

- Forward multiplicity operations `alphaPlus`, `alphaT`, and `alphaM` and their closure in
  `Ã_{I + e_k}` (combinatorial half of Lemma 10).
- Dual backward multiplicity operations `betaMinus`, `betaB`, and `betaD`, their closure and
  part-count tracking in `A_I`, and the three exact duality biconditionals (Lemma 11).
- The recurrence operators `indcombTermMinus`, `indcombTermB`, `indcombTermD1`, `indcombTermD2`,
  and the combinatorial recurrence for `C_β` (Proposition 14).

The ball-in-identical-boxes interpretation (Definition 13) is formalized separately in
`Papers.arxiv_2212_10172.BallBoxInterpretation`.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2212_10172

open scoped BigOperators
open Finset MultiIndex

public section

/-! ### Auxiliary Multiplicity Arithmetic -/

private theorem tsub_single_add_single {N : ℕ} {m : PartMult N} {p : PartPair N}
    (hp : 1 ≤ m p) :
    (m - Finsupp.single p 1) + Finsupp.single p 1 = m := by
  ext q
  simp only [Finsupp.add_apply, Finsupp.tsub_apply]
  by_cases hq : q = p
  · subst hq; simp only [Finsupp.single_eq_same]; omega
  · simp [Finsupp.single_eq_of_ne hq]

private theorem totalParts_tsub_single {N : ℕ} {m : PartMult N} {p : PartPair N}
    (hp : 1 ≤ m p) :
    totalParts (m - Finsupp.single p 1) + 1 = totalParts m := by
  simpa only [totalParts_add, totalParts_single] using
    congrArg totalParts (tsub_single_add_single hp)

private theorem totalYOrder_tsub_single {N : ℕ} {m : PartMult N} {p : PartPair N}
    (hp : 1 ≤ m p) :
    totalYOrder (m - Finsupp.single p 1) + p.2 = totalYOrder m := by
  simpa only [totalYOrder_add, totalYOrder_single, mul_one] using
    congrArg totalYOrder (tsub_single_add_single hp)

private theorem totalMultiIndex_tsub_single {N : ℕ} {m : PartMult N} {p : PartPair N}
    (hp : 1 ≤ m p) :
    totalMultiIndex (m - Finsupp.single p 1) + p.1 = totalMultiIndex m := by
  simpa only [totalMultiIndex_add, totalMultiIndex_single, one_smul] using
    congrArg totalMultiIndex (tsub_single_add_single hp)

private theorem single_le_of_one_le {N : ℕ} {J : MultiIndex N} {j : Fin N} (hj : 1 ≤ J j) :
    (Pi.single j 1 : MultiIndex N) ≤ J := by
  rw [MultiIndex.le_iff]
  intro i
  by_cases hi : i = j
  · subst hi; simp [hj]
  · simp [Pi.single_eq_of_ne hi]

private theorem sub_single_add_single_mi {N : ℕ} {J : MultiIndex N} {j : Fin N} (hj : 1 ≤ J j) :
    J - Pi.single j 1 + Pi.single j 1 = J :=
  MultiIndex.sub_add_cancel (single_le_of_one_le hj)

private theorem add_single_sub_single_mi {N : ℕ} (J : MultiIndex N) (k : Fin N) :
    J + Pi.single k 1 - Pi.single k 1 = J := by
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  by_cases hi : i = k
  · subst hi; simp
  · simp [Pi.single_eq_of_ne hi]

private theorem factorial_add_single_one {N : ℕ} (J : MultiIndex N) (k : Fin N) :
    (J + Pi.single k 1).factorial = (J k + 1) * J.factorial := by
  rw [add_comm, MultiIndex.factorial_single_one_add]

private theorem factorial_pair_single {N : ℕ} (j k : Fin N) :
    (Pi.single j 1 + Pi.single k 1 : MultiIndex N).factorial = if j = k then 2 else 1 := by
  rw [factorial_add_single_one, MultiIndex.factorial_single]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

private theorem aTilde_zero_one_eq {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree)
    (αt : ATilde I) :
    αt.1 (0, 1) = I.degree - 1 - totalParts (aTildeEquivA I hI αt).1 := by
  have hsym := congrArg (fun x : ATilde I ↦ x.1 (0, 1))
    ((aTildeEquivA I hI).symm_apply_apply αt)
  rw [aTildeEquivA_symm_apply] at hsym
  simpa only [↓reduceIte] using hsym.symm

private theorem combCoeffDenom_add_single {N : ℕ} (m : PartMult N) (p : PartPair N) :
    combCoeffDenom (m + Finsupp.single p 1) =
      p.2.factorial * (m p + 1) * p.1.factorial * combCoeffDenom m := by
  classical
  let m' : PartMult N := m + Finsupp.single p 1
  let f : PartPair N → ℕ → ℕ := fun q c ↦ q.2.factorial ^ c * c.factorial * q.1.factorial ^ c
  let S : Finset (PartPair N) := insert p m.support
  have hsub1 : m'.support ⊆ S := by
    intro q hq
    rw [Finset.mem_insert]
    by_cases hqp : q = p
    · exact Or.inl hqp
    · right
      rw [Finsupp.mem_support_iff] at hq ⊢
      simpa [m', Finsupp.add_apply, Finsupp.single_eq_of_ne hqp] using hq
  have hprod1 : combCoeffDenom m' = ∏ q ∈ S, f q (m' q) := by
    rw [combCoeffDenom_def, Finsupp.prod]
    exact Finset.prod_subset hsub1 fun q _ hq ↦ by rw [Finsupp.notMem_support_iff.mp hq]; simp
  have hprod2 : combCoeffDenom m = ∏ q ∈ S, f q (m q) := by
    rw [combCoeffDenom_def, Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_insert p m.support) fun q _ hq ↦ by
      rw [Finsupp.notMem_support_iff.mp hq]; simp
  change combCoeffDenom m' = _
  rw [hprod1, hprod2, ← Finset.mul_prod_erase S _ (Finset.mem_insert_self p m.support),
    ← Finset.mul_prod_erase S _ (Finset.mem_insert_self p m.support)]
  have hrest : ∏ q ∈ S.erase p, f q (m' q) = ∏ q ∈ S.erase p, f q (m q) :=
    Finset.prod_congr rfl fun q hq ↦ by
      simp [m', Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hq).1]
  have hmp : m' p = m p + 1 := by simp [m']
  rw [hrest, hmp]
  dsimp only [f]
  rw [pow_succ, pow_succ, Nat.factorial_succ]
  ring

private theorem combCoeffDenom_eq_of_tsub_single {N : ℕ} {m : PartMult N} {p : PartPair N}
    (hp : 1 ≤ m p) :
    combCoeffDenom m =
      p.2.factorial * m p * p.1.factorial * combCoeffDenom (m - Finsupp.single p 1) := by
  let m0 : PartMult N := m - Finsupp.single p 1
  have h := combCoeffDenom_add_single m0 p
  rw [tsub_single_add_single hp] at h
  have hval : m0 p + 1 = m p := by
    simp only [m0, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  rw [hval] at h
  exact h

/-! ### Forward Multiplicity Operations (Lemma 10 Combinatorial Closure) -/

/-- Forward operation `m_{+,J,r}^{k, Jt, rt}` adding `(0, 1)` and `(Jt + e_k, rt)` while
removing one copy of `(Jt, rt)`. -/
noncomputable def alphaPlus {N : ℕ} (m : PartMult N) (k : Fin N) (Jt : MultiIndex N) (rt : ℕ) :
    PartMult N :=
  (m - Finsupp.single (Jt, rt) 1) + Finsupp.single (0, 1) 1 +
    Finsupp.single (Jt + Pi.single k 1, rt) 1

/-- Unfolded definition of `alphaPlus`. -/
theorem alphaPlus_def {N : ℕ} (m : PartMult N) (k : Fin N) (Jt : MultiIndex N) (rt : ℕ) :
    alphaPlus m k Jt rt =
      (m - Finsupp.single (Jt, rt) 1) + Finsupp.single (0, 1) 1 +
        Finsupp.single (Jt + Pi.single k 1, rt) 1 := by rfl

/-- Pointwise evaluation of `alphaPlus`. -/
@[simp] theorem alphaPlus_apply {N : ℕ} (m : PartMult N) (k : Fin N) (Jt : MultiIndex N)
    (rt : ℕ) (p : PartPair N) :
    alphaPlus m k Jt rt p =
      (m p - if p = (Jt, rt) then 1 else 0) +
        (if p = (0, 1) then 1 else 0) +
        (if p = (Jt + Pi.single k 1, rt) then 1 else 0) := by
  rw [alphaPlus_def]
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, eq_comm]

/-- Forward operation `m_{t,J,r}^{k, Jt, rt, j}` replacing `(Jt, rt)` with
`(e_j + e_k, 0)` and `(Jt - e_j, rt + 1)`. -/
noncomputable def alphaT {N : ℕ} (m : PartMult N) (k : Fin N) (Jt : MultiIndex N) (rt : ℕ)
    (j : Fin N) : PartMult N :=
  (m - Finsupp.single (Jt, rt) 1) + Finsupp.single (Pi.single j 1 + Pi.single k 1, 0) 1 +
    Finsupp.single (Jt - Pi.single j 1, rt + 1) 1

/-- Unfolded definition of `alphaT`. -/
theorem alphaT_def {N : ℕ} (m : PartMult N) (k : Fin N) (Jt : MultiIndex N) (rt : ℕ) (j : Fin N) :
    alphaT m k Jt rt j =
      (m - Finsupp.single (Jt, rt) 1) + Finsupp.single (Pi.single j 1 + Pi.single k 1, 0) 1 +
        Finsupp.single (Jt - Pi.single j 1, rt + 1) 1 := by rfl

/-- Pointwise evaluation of `alphaT`. -/
@[simp] theorem alphaT_apply {N : ℕ} (m : PartMult N) (k : Fin N) (Jt : MultiIndex N)
    (rt : ℕ) (j : Fin N) (p : PartPair N) :
    alphaT m k Jt rt j p =
      (m p - if p = (Jt, rt) then 1 else 0) +
        (if p = (Pi.single j 1 + Pi.single k 1, 0) then 1 else 0) +
        (if p = (Jt - Pi.single j 1, rt + 1) then 1 else 0) := by
  rw [alphaT_def]
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, eq_comm]

/-- Forward operation `m_{m,J,r}^{k}` incrementing the multiplicity of `(e_k, 1)`. -/
noncomputable def alphaM {N : ℕ} (m : PartMult N) (k : Fin N) : PartMult N :=
  m + Finsupp.single (Pi.single k 1, 1) 1

/-- Unfolded definition of `alphaM`. -/
theorem alphaM_def {N : ℕ} (m : PartMult N) (k : Fin N) :
    alphaM m k = m + Finsupp.single (Pi.single k 1, 1) 1 := by rfl

/-- Pointwise evaluation of `alphaM`. -/
@[simp] theorem alphaM_apply {N : ℕ} (m : PartMult N) (k : Fin N) (p : PartPair N) :
    alphaM m k p = m p + if p = (Pi.single k 1, 1) then 1 else 0 := by
  rw [alphaM_def]
  simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]

/-- Closure of `alphaPlus` in `Ã_{I + e_k}`. -/
theorem isATilde_alphaPlus {N : ℕ} {I : MultiIndex N} {m : PartMult N} (hm : IsATilde I m)
    (hI : 2 ≤ I.degree) (k : Fin N) {Jt : MultiIndex N} {rt : ℕ}
    (hdeg : 2 ≤ Jt.degree + rt) (hpos : 1 ≤ m (Jt, rt)) :
    IsATilde (I + Pi.single k 1) (alphaPlus m k Jt rt) := by
  rcases (isATilde_iff I m).mp hm with ⟨hvan, hparts, hy, hmulti⟩
  rw [isATilde_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hr hple
    rw [alphaPlus_apply]
    have hne1 : p ≠ (0, 1) := by intro h; rw [h] at hr; exact Nat.one_ne_zero hr
    have hne2 : p ≠ (Jt + Pi.single k 1, rt) := by
      intro h
      have hrt : rt = 0 := by rw [← hr, h]
      have hJ : p.1 = Jt + Pi.single k 1 := by rw [h]
      rw [hJ, MultiIndex.degree_add, MultiIndex.degree_single] at hple; omega
    simp [hvan p hr hple, hne1, hne2]
  · rw [alphaPlus_def, totalParts_add, totalParts_add, totalParts_single, totalParts_single,
      MultiIndex.degree_add, MultiIndex.degree_single]
    have := totalParts_tsub_single hpos; omega
  · rw [alphaPlus_def, totalYOrder_add, totalYOrder_add, totalYOrder_single, totalYOrder_single,
      MultiIndex.degree_add, MultiIndex.degree_single]
    have hts := totalYOrder_tsub_single hpos
    simp only [mul_one] at hts ⊢; omega
  · rw [alphaPlus_def, totalMultiIndex_add, totalMultiIndex_add, totalMultiIndex_single,
      totalMultiIndex_single, one_smul, one_smul, add_zero]
    have hts := totalMultiIndex_tsub_single hpos
    rw [hmulti] at hts
    ext i
    have hi := congrFun hts i
    simp only [Pi.add_apply] at hi ⊢; omega

/-- Closure of `alphaT` in `Ã_{I + e_k}`. -/
theorem isATilde_alphaT {N : ℕ} {I : MultiIndex N} {m : PartMult N} (hm : IsATilde I m)
    (hI : 2 ≤ I.degree) (k : Fin N) {Jt : MultiIndex N} {rt : ℕ} {j : Fin N}
    (hj : 1 ≤ Jt j) (hpos : 1 ≤ m (Jt, rt)) :
    IsATilde (I + Pi.single k 1) (alphaT m k Jt rt j) := by
  rcases (isATilde_iff I m).mp hm with ⟨hvan, hparts, hy, hmulti⟩
  rw [isATilde_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hr hple
    rw [alphaT_apply]
    have hne1 : p ≠ (Pi.single j 1 + Pi.single k 1, 0) := by
      intro h; rw [h] at hple
      simp only [MultiIndex.degree_add, MultiIndex.degree_single] at hple; omega
    have hne2 : p ≠ (Jt - Pi.single j 1, rt + 1) := by
      intro h; rw [h] at hr; exact Nat.succ_ne_zero rt hr
    simp [hvan p hr hple, hne1, hne2]
  · rw [alphaT_def, totalParts_add, totalParts_add, totalParts_single, totalParts_single,
      MultiIndex.degree_add, MultiIndex.degree_single]
    have := totalParts_tsub_single hpos; omega
  · rw [alphaT_def, totalYOrder_add, totalYOrder_add, totalYOrder_single, totalYOrder_single,
      MultiIndex.degree_add, MultiIndex.degree_single]
    have hts := totalYOrder_tsub_single hpos
    simp only [mul_one, add_zero] at hts ⊢; omega
  · rw [alphaT_def, totalMultiIndex_add, totalMultiIndex_add, totalMultiIndex_single,
      totalMultiIndex_single, one_smul, one_smul]
    have hts := totalMultiIndex_tsub_single hpos
    rw [hmulti] at hts
    have hsub := sub_single_add_single_mi hj
    ext i
    have hi1 := congrFun hts i
    have hi2 := congrFun hsub i
    simp only [Pi.add_apply] at hi1 hi2 ⊢; omega

/-- Closure of `alphaM` in `Ã_{I + e_k}`. -/
theorem isATilde_alphaM {N : ℕ} {I : MultiIndex N} {m : PartMult N} (hm : IsATilde I m)
    (hI : 2 ≤ I.degree) (k : Fin N) :
    IsATilde (I + Pi.single k 1) (alphaM m k) := by
  rcases (isATilde_iff I m).mp hm with ⟨hvan, hparts, hy, hmulti⟩
  rw [isATilde_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hr hple
    rw [alphaM_apply]
    have hne : p ≠ (Pi.single k 1, 1) := by intro h; rw [h] at hr; exact Nat.one_ne_zero hr
    simp [hvan p hr hple, hne]
  · rw [alphaM_def, totalParts_add, totalParts_single, MultiIndex.degree_add,
      MultiIndex.degree_single]; omega
  · rw [alphaM_def, totalYOrder_add, totalYOrder_single, MultiIndex.degree_add,
      MultiIndex.degree_single]; omega
  · rw [alphaM_def, totalMultiIndex_add, totalMultiIndex_single, one_smul, hmulti]

/-! ### Dual Backward Multiplicity Operations and Lemma 11 (`dualnot`) -/

/-- Backward operation `μ_{-,J,r}^{k, Jh, rh}` replacing `(Jh, rh)` with `(Jh - e_k, rh)`. -/
noncomputable def betaMinus {N : ℕ} (μ : PartMult N) (k : Fin N) (Jh : MultiIndex N) (rh : ℕ) :
    PartMult N :=
  (μ - Finsupp.single (Jh, rh) 1) + Finsupp.single (Jh - Pi.single k 1, rh) 1

/-- Unfolded definition of `betaMinus`. -/
theorem betaMinus_def {N : ℕ} (μ : PartMult N) (k : Fin N) (Jh : MultiIndex N) (rh : ℕ) :
    betaMinus μ k Jh rh =
      (μ - Finsupp.single (Jh, rh) 1) + Finsupp.single (Jh - Pi.single k 1, rh) 1 := by rfl

/-- Pointwise evaluation of `betaMinus`. -/
@[simp] theorem betaMinus_apply {N : ℕ} (μ : PartMult N) (k : Fin N) (Jh : MultiIndex N)
    (rh : ℕ) (p : PartPair N) :
    betaMinus μ k Jh rh p =
      (μ p - if p = (Jh, rh) then 1 else 0) +
        (if p = (Jh - Pi.single k 1, rh) then 1 else 0) := by
  rw [betaMinus_def]
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, eq_comm]

/-- Backward operation `μ_{b,J,r}^{k, Jh, rh, j}` replacing `(Jh, rh)` and `(e_j + e_k, 0)` with
`(Jh + e_j, rh - 1)`. -/
noncomputable def betaB {N : ℕ} (μ : PartMult N) (k : Fin N) (Jh : MultiIndex N) (rh : ℕ)
    (j : Fin N) : PartMult N :=
  (μ - Finsupp.single (Jh, rh) 1 - Finsupp.single (Pi.single j 1 + Pi.single k 1, 0) 1) +
    Finsupp.single (Jh + Pi.single j 1, rh - 1) 1

/-- Unfolded definition of `betaB`. -/
theorem betaB_def {N : ℕ} (μ : PartMult N) (k : Fin N) (Jh : MultiIndex N) (rh : ℕ) (j : Fin N) :
    betaB μ k Jh rh j =
      (μ - Finsupp.single (Jh, rh) 1 - Finsupp.single (Pi.single j 1 + Pi.single k 1, 0) 1) +
        Finsupp.single (Jh + Pi.single j 1, rh - 1) 1 := by rfl

/-- Pointwise evaluation of `betaB`. -/
@[simp] theorem betaB_apply {N : ℕ} (μ : PartMult N) (k : Fin N) (Jh : MultiIndex N)
    (rh : ℕ) (j : Fin N) (p : PartPair N) :
    betaB μ k Jh rh j p =
      (μ p - (if p = (Jh, rh) then 1 else 0) -
        if p = (Pi.single j 1 + Pi.single k 1, 0) then 1 else 0) +
        (if p = (Jh + Pi.single j 1, rh - 1) then 1 else 0) := by
  rw [betaB_def]
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, eq_comm]

/-- Backward operation `μ_{d,J,r}^{k}` decrementing the multiplicity of `(e_k, 1)`. -/
noncomputable def betaD {N : ℕ} (μ : PartMult N) (k : Fin N) : PartMult N :=
  μ - Finsupp.single (Pi.single k 1, 1) 1

/-- Unfolded definition of `betaD`. -/
theorem betaD_def {N : ℕ} (μ : PartMult N) (k : Fin N) :
    betaD μ k = μ - Finsupp.single (Pi.single k 1, 1) 1 := by rfl

/-- Pointwise evaluation of `betaD`. -/
@[simp] theorem betaD_apply {N : ℕ} (μ : PartMult N) (k : Fin N) (p : PartPair N) :
    betaD μ k p = μ p - if p = (Pi.single k 1, 1) then 1 else 0 := by
  rw [betaD_def]
  simp only [Finsupp.tsub_apply, Finsupp.single_apply, eq_comm]

/-- `betaMinus` preserves `totalParts`. -/
theorem totalParts_betaMinus {N : ℕ} {μ : PartMult N} (k : Fin N) {Jh : MultiIndex N} {rh : ℕ}
    (hpos : 1 ≤ μ (Jh, rh)) :
    totalParts (betaMinus μ k Jh rh) = totalParts μ := by
  rw [betaMinus_def, totalParts_add, totalParts_single]
  exact totalParts_tsub_single hpos

/-- `betaB` decreases `totalParts` by `1`. -/
theorem totalParts_betaB {N : ℕ} {μ : PartMult N} (k : Fin N) {Jh : MultiIndex N} {rh : ℕ}
    {j : Fin N} (hjk : 1 ≤ μ (Pi.single j 1 + Pi.single k 1, 0)) (hrh : 1 ≤ rh)
    (hpos : 1 ≤ μ (Jh, rh)) :
    totalParts (betaB μ k Jh rh j) + 1 = totalParts μ := by
  have hne : (Pi.single j 1 + Pi.single k 1, 0) ≠ (Jh, rh) := by
    intro h; have := congrArg Prod.snd h; omega
  let μ1 : PartMult N := μ - Finsupp.single (Jh, rh) 1
  have hjk' : 1 ≤ μ1 (Pi.single j 1 + Pi.single k 1, 0) := by
    simpa [μ1, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne] using hjk
  rw [betaB_def, totalParts_add, totalParts_single]
  have h1 := totalParts_tsub_single hjk'
  have h2 : totalParts μ1 + 1 = totalParts μ := totalParts_tsub_single hpos
  change totalParts (μ1 - Finsupp.single (Pi.single j 1 + Pi.single k 1, 0) 1) + 1 + 1 = _
  omega

/-- `betaD` decreases `totalParts` by `1`. -/
theorem totalParts_betaD {N : ℕ} {μ : PartMult N} (k : Fin N)
    (hpos : 1 ≤ μ (Pi.single k 1, 1)) :
    totalParts (betaD μ k) + 1 = totalParts μ :=
  totalParts_tsub_single hpos

/-- Closure of `betaMinus` in `A_I`. -/
theorem isA_betaMinus {N : ℕ} {I : MultiIndex N} {k : Fin N} {μ : PartMult N}
    (hμ : IsA (I + Pi.single k 1) μ) {Jh : MultiIndex N} {rh : ℕ}
    (hk : 1 ≤ Jh k) (hdeg : 3 ≤ Jh.degree + rh) (hpos : 1 ≤ μ (Jh, rh)) :
    IsA I (betaMinus μ k Jh rh) := by
  rcases (isA_iff (I + Pi.single k 1) μ).mp hμ with ⟨hvan, hmulti, hbal⟩
  rw [isA_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [betaMinus_apply]
    have hne : p ≠ (Jh - Pi.single k 1, rh) := by
      intro h; rw [h] at hp
      have hd : (Jh - Pi.single k 1).degree = Jh.degree - 1 := by
        rw [MultiIndex.degree_sub (single_le_of_one_le hk), MultiIndex.degree_single]
      dsimp only at hp; omega
    simp [hvan p hp, hne]
  · rw [betaMinus_def, totalMultiIndex_add, totalMultiIndex_single, one_smul]
    have hts := totalMultiIndex_tsub_single hpos
    rw [hmulti] at hts
    have hsub := sub_single_add_single_mi hk
    ext i
    have hi1 := congrFun hts i
    have hi2 := congrFun hsub i
    simp only [Pi.add_apply] at hi1 hi2 ⊢; omega
  · rw [betaMinus_def, totalYOrder_add, totalYOrder_single, totalParts_add, totalParts_single,
      mul_one]
    have := totalYOrder_tsub_single hpos
    have := totalParts_tsub_single hpos
    omega

/-- Closure of `betaB` in `A_I`. -/
theorem isA_betaB {N : ℕ} {I : MultiIndex N} {k : Fin N} {μ : PartMult N}
    (hμ : IsA (I + Pi.single k 1) μ) {Jh : MultiIndex N} {rh : ℕ} {j : Fin N}
    (hjk : 1 ≤ μ (Pi.single j 1 + Pi.single k 1, 0)) (hrh : 1 ≤ rh)
    (hpos : 1 ≤ μ (Jh, rh)) :
    IsA I (betaB μ k Jh rh j) := by
  have hne : (Pi.single j 1 + Pi.single k 1, 0) ≠ (Jh, rh) := by
    intro h; have := congrArg Prod.snd h; omega
  let μ1 : PartMult N := μ - Finsupp.single (Jh, rh) 1
  have hjk' : 1 ≤ μ1 (Pi.single j 1 + Pi.single k 1, 0) := by
    simpa [μ1, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne] using hjk
  rcases (isA_iff (I + Pi.single k 1) μ).mp hμ with ⟨hvan, hmulti, hbal⟩
  have hJh_ge2 : 2 ≤ Jh.degree + rh := by
    by_contra hlt
    have h0 := hvan (Jh, rh) (by dsimp only; omega)
    omega
  rw [isA_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [betaB_apply]
    have hne1 : p ≠ (Jh + Pi.single j 1, rh - 1) := by
      intro h; rw [h] at hp; dsimp only at hp
      rw [MultiIndex.degree_add, MultiIndex.degree_single] at hp; omega
    simp [hvan p hp, hne1]
  · rw [betaB_def, totalMultiIndex_add, totalMultiIndex_single, one_smul]
    have h1 := totalMultiIndex_tsub_single hjk'
    have h2 : totalMultiIndex μ1 + Jh = I + Pi.single k 1 := by
      simpa [hmulti] using totalMultiIndex_tsub_single hpos
    ext i
    have hi1 := congrFun h1 i
    have hi2 := congrFun h2 i
    simp only [μ1, Pi.add_apply] at hi1 hi2 ⊢; omega
  · rw [betaB_def, totalYOrder_add, totalYOrder_single, totalParts_add, totalParts_single,
      mul_one]
    have hy1 := totalYOrder_tsub_single hjk'
    have hy2 : totalYOrder μ1 + rh = totalYOrder μ := totalYOrder_tsub_single hpos
    have hp1 := totalParts_tsub_single hjk'
    have hp2 : totalParts μ1 + 1 = totalParts μ := totalParts_tsub_single hpos
    dsimp only [μ1] at hy1 hy2 hp1 hp2
    omega

/-- Closure of `betaD` in `A_I`. -/
theorem isA_betaD {N : ℕ} {I : MultiIndex N} {k : Fin N} {μ : PartMult N}
    (hμ : IsA (I + Pi.single k 1) μ) (hpos : 1 ≤ μ (Pi.single k 1, 1)) :
    IsA I (betaD μ k) := by
  rcases (isA_iff (I + Pi.single k 1) μ).mp hμ with ⟨hvan, hmulti, hbal⟩
  rw [isA_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp; rw [betaD_apply, hvan p hp]; simp
  · rw [betaD_def]
    have hts := totalMultiIndex_tsub_single hpos
    rw [hmulti] at hts
    ext i
    have hi := congrFun hts i
    simp only [Pi.add_apply] at hi ⊢; omega
  · rw [betaD_def]
    have hty := totalYOrder_tsub_single hpos
    have htp := totalParts_tsub_single hpos
    dsimp only at hty; omega

/-- First duality biconditional between `alphaPlus` and `betaMinus`. -/
theorem lemma_dualnot_plus_minus {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (k : Fin N)
    (αt : ATilde I) (β : ASet (I + Pi.single k 1))
    {Jt Jh : MultiIndex N} {rt rh : ℕ}
    (hJh : Jh = Jt + Pi.single k 1) (hrh : rh = rt) :
    (2 ≤ Jt.degree + rt ∧ 1 ≤ αt.1 (Jt, rt) ∧
        alphaPlus αt.1 k Jt rt =
          ((aTildeEquivA (I + Pi.single k 1)
              (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega)).symm β).1) ↔
      (1 ≤ Jh k ∧ 3 ≤ Jh.degree + rh ∧ 1 ≤ β.1 (Jh, rh) ∧
        betaMinus β.1 k Jh rh = (aTildeEquivA I hI αt).1) := by
  rcases hJh with rfl
  rcases hrh with rfl
  have hIk : 2 ≤ (I + Pi.single k 1).degree := by
    rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega
  set α : ASet I := aTildeEquivA I hI αt
  have hβ01 : β.1 (0, 1) = 0 := ((isA_iff _ _).mp β.2).1 (0, 1) (by simp)
  have hne_pair : (Jt, rh) ≠ (Jt + Pi.single k 1, rh) := by
    intro h; have hk := congrArg (fun p : PartPair N ↦ p.1 k) h; simp at hk
  have hne_jh01 : (Jt + Pi.single k 1, rh) ≠ (0, 1) := by
    intro h; have hk := congrArg (fun p : PartPair N ↦ p.1 k) h; simp at hk
  have hsub_eq : Jt + Pi.single k 1 - Pi.single k 1 = Jt := add_single_sub_single_mi Jt k
  constructor
  · rintro ⟨hdeg, hpos, heq⟩
    have hne_jt01 : (Jt, rh) ≠ (0, 1) := by
      intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; rw [h1, h2] at hdeg; simp at hdeg
    have hβpos : 1 ≤ β.1 (Jt + Pi.single k 1, rh) := by
      have hv := congrArg (fun f : PartMult N ↦ f (Jt + Pi.single k 1, rh)) heq
      rw [alphaPlus_apply, aTildeEquivA_symm_apply] at hv
      simp only [hne_jh01, ↓reduceIte, hne_pair.symm] at hv; omega
    refine ⟨by simp, by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega, hβpos, ?_⟩
    ext p
    rw [betaMinus_apply, hsub_eq, aTildeEquivA_apply]
    by_cases hp01 : p = (0, 1)
    · subst hp01; simp [hβ01, hne_jh01.symm, hne_jt01.symm]
    · have hv := congrArg (fun f : PartMult N ↦ f p) heq
      rw [alphaPlus_apply, aTildeEquivA_symm_apply] at hv
      simp only [hp01, ↓reduceIte] at hv ⊢
      by_cases hp1 : p = (Jt, rh)
      · subst hp1; simp only [hne_pair, ↓reduceIte] at hv ⊢; omega
      · by_cases hp2 : p = (Jt + Pi.single k 1, rh)
        · subst hp2; simp only [hne_pair.symm, ↓reduceIte] at hv ⊢; omega
        · simp only [hp1, hp2, ↓reduceIte] at hv ⊢; omega
  · rintro ⟨_, hdeg3, hβpos, heq⟩
    have hdeg2 : 2 ≤ Jt.degree + rh := by
      rw [MultiIndex.degree_add, MultiIndex.degree_single] at hdeg3; omega
    have hne_jt01 : (Jt, rh) ≠ (0, 1) := by
      intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; rw [h1, h2] at hdeg2; simp at hdeg2
    have hαpos : 1 ≤ αt.1 (Jt, rh) := by
      have hv := congrArg (fun f : PartMult N ↦ f (Jt, rh)) heq
      rw [betaMinus_apply, hsub_eq, aTildeEquivA_apply] at hv
      simp only [hne_jt01, ↓reduceIte, hne_pair] at hv; omega
    refine ⟨hdeg2, hαpos, ?_⟩
    ext p
    rw [alphaPlus_apply, aTildeEquivA_symm_apply]
    by_cases hp01 : p = (0, 1)
    · subst hp01
      have htp_eq : totalParts α.1 = totalParts β.1 := by
        rw [← heq]; exact totalParts_betaMinus k hβpos
      have hle : totalParts α.1 ≤ I.degree - 1 := (lemma_AItilde_totalParts_le hI α.2).1
      dsimp only [α] at htp_eq hle
      simp only [hne_jt01.symm, hne_jh01.symm, ↓reduceIte, Nat.sub_zero, add_zero,
        aTilde_zero_one_eq hI αt, MultiIndex.degree_add, MultiIndex.degree_single]
      omega
    · have hv := congrArg (fun f : PartMult N ↦ f p) heq
      rw [betaMinus_apply, hsub_eq, aTildeEquivA_apply] at hv
      simp only [hp01, ↓reduceIte] at hv ⊢
      by_cases hp1 : p = (Jt, rh)
      · subst hp1; simp only [hne_pair, ↓reduceIte] at hv ⊢; omega
      · by_cases hp2 : p = (Jt + Pi.single k 1, rh)
        · subst hp2; simp only [hne_pair.symm, ↓reduceIte] at hv ⊢; omega
        · simp only [hp1, hp2, ↓reduceIte] at hv ⊢; omega

/-- Second duality biconditional between `alphaT` and `betaB`. -/
theorem lemma_dualnot_t_b {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (k : Fin N)
    (αt : ATilde I) (β : ASet (I + Pi.single k 1))
    {Jt Jh : MultiIndex N} {rt rh : ℕ} {j : Fin N}
    (hJt_j : 1 ≤ Jt j) (hJh : Jh = Jt - Pi.single j 1) (hrh : rh = rt + 1) :
    (1 ≤ αt.1 (Jt, rt) ∧ (Jt, rt) ≠ (Pi.single j 1 + Pi.single k 1, 0) ∧
        alphaT αt.1 k Jt rt j =
          ((aTildeEquivA (I + Pi.single k 1)
              (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega)).symm β).1) ↔
      (1 ≤ β.1 (Pi.single j 1 + Pi.single k 1, 0) ∧ 2 ≤ Jh.degree + rh ∧
        (Jh, rh) ≠ (Pi.single k 1, 1) ∧ 1 ≤ β.1 (Jh, rh) ∧
        betaB β.1 k Jh rh j = (aTildeEquivA I hI αt).1) := by
  rcases hJh with rfl
  rcases hrh with rfl
  have hIk : 2 ≤ (I + Pi.single k 1).degree := by
    rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega
  set α : ASet I := aTildeEquivA I hI αt
  have hβ01 : β.1 (0, 1) = 0 := ((isA_iff _ _).mp β.2).1 (0, 1) (by simp)
  have hαt_van := ((isATilde_iff I αt.1).mp αt.2).1
  have hsub_add : Jt - Pi.single j 1 + Pi.single j 1 = Jt := sub_single_add_single_mi hJt_j
  have hdeg_eq : (Jt - Pi.single j 1).degree + (rt + 1) = Jt.degree + rt := by
    have hd : (Jt - Pi.single j 1).degree = Jt.degree - 1 := by
      rw [MultiIndex.degree_sub (single_le_of_one_le hJt_j), MultiIndex.degree_single]
    have := le_trans hJt_j (MultiIndex.apply_le_degree Jt j); omega
  have hne_jt01 : (Jt, rt) ≠ (0, 1) := by
    intro h; have hj0 := congrArg (fun p : PartPair N ↦ p.1 j) h; simp at hj0; omega
  have hne_jk01 : ((Pi.single j 1 + Pi.single k 1 : MultiIndex N), (0 : ℕ)) ≠ (0, 1) := by
    intro h; exact Nat.zero_ne_one (congrArg Prod.snd h)
  have hne_jt_jh : (Jt, rt) ≠ (Jt - Pi.single j 1, rt + 1) := by
    intro h; have := congrArg Prod.snd h; omega
  have hne_jh_jk : (Jt - Pi.single j 1, rt + 1) ≠ (Pi.single j 1 + Pi.single k 1, 0) := by
    intro h; exact Nat.succ_ne_zero rt (congrArg Prod.snd h)
  have hne_iff :
      (Jt, rt) ≠ (Pi.single j 1 + Pi.single k 1, 0) ↔
        (Jt - Pi.single j 1, rt + 1) ≠ (Pi.single k 1, 1) := by
    constructor <;> intro h heq
    · apply h
      rcases Prod.mk.inj heq with ⟨hJ, hr⟩
      exact Prod.ext (by rw [← hsub_add, hJ, add_comm]) (by omega)
    · apply h
      rcases Prod.mk.inj heq with ⟨hJ, hr⟩
      exact Prod.ext (by rw [hJ, add_comm, add_single_sub_single_mi]) (by omega)
  constructor
  · rintro ⟨hpos, hne_jt_jk, heq⟩
    have hdeg2 : 2 ≤ (Jt - Pi.single j 1).degree + (rt + 1) := by
      rw [hdeg_eq]
      rcases Nat.eq_zero_or_pos rt with rfl | hrpos
      · by_contra hlt; have h0 := hαt_van (Jt, 0) rfl (by dsimp only; omega); omega
      · have := le_trans hJt_j (MultiIndex.apply_le_degree Jt j); omega
    have hne_jh01 : (Jt - Pi.single j 1, rt + 1) ≠ (0, 1) := by
      intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; rw [h1, h2] at hdeg2; simp at hdeg2
    have hβjk : 1 ≤ β.1 (Pi.single j 1 + Pi.single k 1, 0) := by
      have hv := congrArg (fun f : PartMult N ↦ f (Pi.single j 1 + Pi.single k 1, 0)) heq
      rw [alphaT_apply, aTildeEquivA_symm_apply] at hv
      simp only [hne_jk01, ↓reduceIte, hne_jt_jk.symm, hne_jh_jk.symm] at hv; omega
    have hβjh : 1 ≤ β.1 (Jt - Pi.single j 1, rt + 1) := by
      have hv := congrArg (fun f : PartMult N ↦ f (Jt - Pi.single j 1, rt + 1)) heq
      rw [alphaT_apply, aTildeEquivA_symm_apply] at hv
      simp only [hne_jh01, ↓reduceIte, hne_jt_jh.symm, hne_jh_jk] at hv; omega
    refine ⟨hβjk, hdeg2, hne_iff.mp hne_jt_jk, hβjh, ?_⟩
    ext p
    rw [betaB_apply, hsub_add, Nat.add_sub_cancel, aTildeEquivA_apply]
    by_cases hp01 : p = (0, 1)
    · subst hp01; simp [hβ01, hne_jh01.symm, hne_jk01.symm, hne_jt01.symm]
    · have hv := congrArg (fun f : PartMult N ↦ f p) heq
      rw [alphaT_apply, aTildeEquivA_symm_apply] at hv
      simp only [hp01, ↓reduceIte] at hv ⊢
      by_cases hp1 : p = (Jt, rt)
      · subst hp1; simp only [hne_jt_jk, hne_jt_jh, ↓reduceIte] at hv ⊢; omega
      · by_cases hp2 : p = (Pi.single j 1 + Pi.single k 1, 0)
        · subst hp2; simp only [hne_jt_jk.symm, hne_jh_jk.symm, ↓reduceIte] at hv ⊢; omega
        · by_cases hp3 : p = (Jt - Pi.single j 1, rt + 1)
          · subst hp3; simp only [hne_jt_jh.symm, hne_jh_jk, ↓reduceIte] at hv ⊢; omega
          · simp only [hp1, hp2, hp3, ↓reduceIte] at hv ⊢; omega
  · rintro ⟨hβjk, hdeg2, hne_jh_k1, hβjh, heq⟩
    have hne_jt_jk : (Jt, rt) ≠ (Pi.single j 1 + Pi.single k 1, 0) := hne_iff.mpr hne_jh_k1
    have hne_jh01 : (Jt - Pi.single j 1, rt + 1) ≠ (0, 1) := by
      intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; rw [h1, h2] at hdeg2; simp at hdeg2
    have hαpos : 1 ≤ αt.1 (Jt, rt) := by
      have hv := congrArg (fun f : PartMult N ↦ f (Jt, rt)) heq
      rw [betaB_apply, hsub_add, Nat.add_sub_cancel, aTildeEquivA_apply] at hv
      simp only [hne_jt01, ↓reduceIte, hne_jt_jh, hne_jt_jk] at hv; omega
    refine ⟨hαpos, hne_jt_jk, ?_⟩
    ext p
    rw [alphaT_apply, aTildeEquivA_symm_apply]
    by_cases hp01 : p = (0, 1)
    · subst hp01
      have htp_eq : totalParts α.1 + 1 = totalParts β.1 := by
        rw [← heq]; exact totalParts_betaB k hβjk (Nat.succ_pos rt) hβjh
      have hle : totalParts β.1 ≤ (I + Pi.single k 1).degree - 1 :=
        (lemma_AItilde_totalParts_le hIk β.2).1
      rw [MultiIndex.degree_add, MultiIndex.degree_single] at hle
      dsimp only [α] at htp_eq
      simp only [hne_jt01.symm, hne_jk01.symm, hne_jh01.symm, ↓reduceIte, Nat.sub_zero, add_zero,
        aTilde_zero_one_eq hI αt, MultiIndex.degree_add, MultiIndex.degree_single]
      omega
    · have hv := congrArg (fun f : PartMult N ↦ f p) heq
      rw [betaB_apply, hsub_add, Nat.add_sub_cancel, aTildeEquivA_apply] at hv
      simp only [hp01, ↓reduceIte] at hv ⊢
      by_cases hp1 : p = (Jt, rt)
      · subst hp1; simp only [hne_jt_jk, hne_jt_jh, ↓reduceIte] at hv ⊢; omega
      · by_cases hp2 : p = (Pi.single j 1 + Pi.single k 1, 0)
        · subst hp2; simp only [hne_jt_jk.symm, hne_jh_jk.symm, ↓reduceIte] at hv ⊢; omega
        · by_cases hp3 : p = (Jt - Pi.single j 1, rt + 1)
          · subst hp3; simp only [hne_jt_jh.symm, hne_jh_jk, ↓reduceIte] at hv ⊢; omega
          · simp only [hp1, hp2, hp3, ↓reduceIte] at hv ⊢; omega

/-- Third duality biconditional between `alphaM` and `betaD`. -/
theorem lemma_dualnot_m_d {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (k : Fin N)
    (αt : ATilde I) (β : ASet (I + Pi.single k 1)) :
    alphaM αt.1 k =
        ((aTildeEquivA (I + Pi.single k 1)
            (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega)).symm β).1 ↔
      (1 ≤ β.1 (Pi.single k 1, 1) ∧ betaD β.1 k = (aTildeEquivA I hI αt).1) := by
  have hIk : 2 ≤ (I + Pi.single k 1).degree := by
    rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega
  set α : ASet I := aTildeEquivA I hI αt
  have hβ01 : β.1 (0, 1) = 0 := ((isA_iff _ _).mp β.2).1 (0, 1) (by simp)
  have hne_k1_01 : ((Pi.single k 1 : MultiIndex N), (1 : ℕ)) ≠ (0, 1) := by
    intro h; have hk := congrArg (fun p : PartPair N ↦ p.1 k) h; simp at hk
  constructor
  · intro heq
    have hβpos : 1 ≤ β.1 (Pi.single k 1, 1) := by
      have hv := congrArg (fun f : PartMult N ↦ f (Pi.single k 1, 1)) heq
      rw [alphaM_apply, aTildeEquivA_symm_apply] at hv
      simp only [hne_k1_01, ↓reduceIte] at hv; omega
    refine ⟨hβpos, ?_⟩
    ext p
    rw [betaD_apply, aTildeEquivA_apply]
    by_cases hp01 : p = (0, 1)
    · subst hp01; simp [hβ01, hne_k1_01.symm]
    · have hv := congrArg (fun f : PartMult N ↦ f p) heq
      rw [alphaM_apply, aTildeEquivA_symm_apply] at hv
      simp only [hp01, ↓reduceIte] at hv ⊢
      split_ifs at hv ⊢ <;> omega
  · rintro ⟨hβpos, heq⟩
    ext p
    rw [alphaM_apply, aTildeEquivA_symm_apply]
    by_cases hp01 : p = (0, 1)
    · subst hp01
      have htp_eq : totalParts α.1 + 1 = totalParts β.1 := by
        rw [← heq]; exact totalParts_betaD k hβpos
      have hle : totalParts β.1 ≤ (I + Pi.single k 1).degree - 1 :=
        (lemma_AItilde_totalParts_le hIk β.2).1
      rw [MultiIndex.degree_add, MultiIndex.degree_single] at hle
      dsimp only [α] at htp_eq
      simp only [hne_k1_01.symm, ↓reduceIte, add_zero, aTilde_zero_one_eq hI αt,
        MultiIndex.degree_add, MultiIndex.degree_single]
      omega
    · have hv := congrArg (fun f : PartMult N ↦ f p) heq
      rw [betaD_apply, aTildeEquivA_apply] at hv
      simp only [hp01, ↓reduceIte] at hv ⊢
      by_cases hpk : p = (Pi.single k 1, 1)
      · subst hpk; simp only [↓reduceIte] at hv ⊢; omega
      · simp only [hpk, ↓reduceIte, Nat.sub_zero, add_zero] at hv ⊢; exact hv.symm

/-! ### Recurrence Operators and Proposition 14 (`indcomb`) -/

/-- First recurrence term corresponding to `betaMinus`. -/
noncomputable def indcombTermMinus {N : ℕ} (F : PartMult N → ℝ) (k : Fin N) (μ : PartMult N) :
    ℝ :=
  ∑ p ∈ μ.support,
    if 1 ≤ p.1 k ∧ 3 ≤ p.1.degree + p.2 then
      ((μ (p.1 - Pi.single k 1, p.2) + 1 : ℕ) : ℝ) * F (betaMinus μ k p.1 p.2)
    else 0

/-- Unfolded definition of `indcombTermMinus`. -/
theorem indcombTermMinus_def {N : ℕ} (F : PartMult N → ℝ) (k : Fin N) (μ : PartMult N) :
    indcombTermMinus F k μ =
      ∑ p ∈ μ.support,
        if 1 ≤ p.1 k ∧ 3 ≤ p.1.degree + p.2 then
          ((μ (p.1 - Pi.single k 1, p.2) + 1 : ℕ) : ℝ) * F (betaMinus μ k p.1 p.2)
        else 0 := by rfl

/-- Second recurrence term corresponding to `betaB`. -/
noncomputable def indcombTermB {N : ℕ} (F : PartMult N → ℝ) (k : Fin N) (μ : PartMult N) : ℝ :=
  ∑ p ∈ μ.support, ∑ j : Fin N,
    if 1 ≤ μ (Pi.single j 1 + Pi.single k 1, 0) ∧ 1 ≤ p.2 ∧ p ≠ (Pi.single k 1, 1) then
      (((p.1 j + 1) * (μ (p.1 + Pi.single j 1, p.2 - 1) + 1) : ℕ) : ℝ) *
        F (betaB μ k p.1 p.2 j)
    else 0

/-- Unfolded definition of `indcombTermB`. -/
theorem indcombTermB_def {N : ℕ} (F : PartMult N → ℝ) (k : Fin N) (μ : PartMult N) :
    indcombTermB F k μ =
      ∑ p ∈ μ.support, ∑ j : Fin N,
        if 1 ≤ μ (Pi.single j 1 + Pi.single k 1, 0) ∧ 1 ≤ p.2 ∧ p ≠ (Pi.single k 1, 1) then
          (((p.1 j + 1) * (μ (p.1 + Pi.single j 1, p.2 - 1) + 1) : ℕ) : ℝ) *
            F (betaB μ k p.1 p.2 j)
        else 0 := by rfl

/-- Third recurrence term corresponding to the pair-multiplicity contribution of `betaD`. -/
noncomputable def indcombTermD1 {N : ℕ} (F : PartMult N → ℝ) (k : Fin N) (μ : PartMult N) : ℝ :=
  if 1 ≤ μ (Pi.single k 1, 1) then
    (∑ j : Fin N,
      ((if j = k then 2 else 1 : ℕ) : ℝ) * (μ (Pi.single j 1 + Pi.single k 1, 0) : ℝ)) *
      F (betaD μ k)
  else 0

/-- Unfolded definition of `indcombTermD1`. -/
theorem indcombTermD1_def {N : ℕ} (F : PartMult N → ℝ) (k : Fin N) (μ : PartMult N) :
    indcombTermD1 F k μ =
      if 1 ≤ μ (Pi.single k 1, 1) then
        (∑ j : Fin N,
          ((if j = k then 2 else 1 : ℕ) : ℝ) * (μ (Pi.single j 1 + Pi.single k 1, 0) : ℝ)) *
          F (betaD μ k)
      else 0 := by rfl

/-- Fourth recurrence term corresponding to the `y`-order contribution of `betaD`. -/
noncomputable def indcombTermD2 {N : ℕ} (F : PartMult N → ℝ) (k : Fin N) (μ : PartMult N) : ℝ :=
  if 1 ≤ μ (Pi.single k 1, 1) then (totalYOrder μ : ℝ) * F (betaD μ k) else 0

/-- Unfolded definition of `indcombTermD2`. -/
theorem indcombTermD2_def {N : ℕ} (F : PartMult N → ℝ) (k : Fin N) (μ : PartMult N) :
    indcombTermD2 F k μ =
      if 1 ≤ μ (Pi.single k 1, 1) then (totalYOrder μ : ℝ) * F (betaD μ k) else 0 := by rfl

private theorem combCoeff_betaMinus_ratio {N : ℕ} {I : MultiIndex N} {k : Fin N} {μ : PartMult N}
    (hμ : IsA (I + Pi.single k 1) μ) {Jh : MultiIndex N} {rh : ℕ}
    (hk : 1 ≤ Jh k) (hdeg : 3 ≤ Jh.degree + rh) (hpos : 1 ≤ μ (Jh, rh)) :
    ((μ (Jh - Pi.single k 1, rh) + 1 : ℕ) : ℝ) * combCoeff (betaMinus μ k Jh rh) =
      ((Jh k * μ (Jh, rh) : ℕ) : ℝ) / ((I k + 1 : ℕ) : ℝ) * combCoeff μ := by
  have hA := (isA_iff I _).mp (isA_betaMinus hμ hk hdeg hpos)
  have hμ' := (isA_iff (I + Pi.single k 1) μ).mp hμ
  have hne : (Jh - Pi.single k 1, rh) ≠ (Jh, rh) := by
    intro h; have h0 := congrArg (fun p : PartPair N ↦ p.1 k) h
    simp only [Pi.sub_apply, Pi.single_eq_same] at h0; omega
  have hden1 : combCoeffDenom (betaMinus μ k Jh rh) =
      rh.factorial * (μ (Jh - Pi.single k 1, rh) + 1) * (Jh - Pi.single k 1).factorial *
        combCoeffDenom (μ - Finsupp.single (Jh, rh) 1) := by
    rw [betaMinus_def, combCoeffDenom_add_single, Finsupp.tsub_apply,
      Finsupp.single_eq_of_ne hne, Nat.sub_zero]
  have hJfac : Jh.factorial = Jh k * (Jh - Pi.single k 1).factorial := by
    have h := factorial_add_single_one (Jh - Pi.single k 1) k
    rw [sub_single_add_single_mi hk] at h
    have hk' : (Jh - Pi.single k 1 : MultiIndex N) k + 1 = Jh k := by simp; omega
    rw [hk'] at h; exact h
  have hden_rel :
      combCoeffDenom (betaMinus μ k Jh rh) * (Jh k * μ (Jh, rh)) =
        (μ (Jh - Pi.single k 1, rh) + 1) * combCoeffDenom μ := by
    rw [hden1, combCoeffDenom_eq_of_tsub_single hpos, hJfac]; ring
  have hy_eq : totalYOrder (betaMinus μ k Jh rh) = totalYOrder μ := by
    have := totalParts_betaMinus k hpos; have := hA.2.2; have := hμ'.2.2; omega
  rw [combCoeff_def, combCoeff_def, hA.2.1, hμ'.2.1, hy_eq, factorial_add_single_one]
  have h1 : (combCoeffDenom (betaMinus μ k Jh rh) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (combCoeffDenom_ne_zero _)
  have h2 : (combCoeffDenom μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (combCoeffDenom_ne_zero _)
  have h3 : ((I k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hden_relR :
      (combCoeffDenom (betaMinus μ k Jh rh) : ℝ) * ((Jh k : ℝ) * (μ (Jh, rh) : ℝ)) =
        ((μ (Jh - Pi.single k 1, rh) : ℝ) + 1) * (combCoeffDenom μ : ℝ) := by
    exact_mod_cast hden_rel
  field_simp [h1, h2, h3]
  push_cast
  linear_combination -((I.factorial : ℝ) * ((I k : ℝ) + 1)) * hden_relR

private theorem combCoeff_betaB_ratio {N : ℕ} {I : MultiIndex N} {k : Fin N} {μ : PartMult N}
    (hμ : IsA (I + Pi.single k 1) μ) {Jh : MultiIndex N} {rh : ℕ} {j : Fin N}
    (hjk : 1 ≤ μ (Pi.single j 1 + Pi.single k 1, 0)) (hrh : 1 ≤ rh)
    (hne_k1 : (Jh, rh) ≠ (Pi.single k 1, 1)) (hpos : 1 ≤ μ (Jh, rh)) :
    (((Jh j + 1) * (μ (Jh + Pi.single j 1, rh - 1) + 1) : ℕ) : ℝ) *
        combCoeff (betaB μ k Jh rh j) =
      (((if j = k then 2 else 1 : ℕ) * μ (Pi.single j 1 + Pi.single k 1, 0) * rh *
          μ (Jh, rh) : ℕ) : ℝ) /
        (((I k + 1 : ℕ) : ℝ) * (totalYOrder μ : ℝ)) * combCoeff μ := by
  have hA := (isA_iff I _).mp (isA_betaB hμ hjk hrh hpos)
  have hμ' := (isA_iff (I + Pi.single k 1) μ).mp hμ
  have hne1 : (Pi.single j 1 + Pi.single k 1, 0) ≠ (Jh, rh) := by
    intro h; have := congrArg Prod.snd h; omega
  have hne2 : (Jh + Pi.single j 1, rh - 1) ≠ (Jh, rh) := by
    intro h; have := congrArg Prod.snd h; omega
  have hne3 : (Jh + Pi.single j 1, rh - 1) ≠ (Pi.single j 1 + Pi.single k 1, 0) := by
    intro h; apply hne_k1
    rcases Prod.mk.inj h with ⟨hJ, hr⟩
    refine Prod.ext ?_ (by omega)
    have hsub := congrArg (fun v : MultiIndex N ↦ v - Pi.single j 1) hJ
    rw [add_single_sub_single_mi, add_comm (Pi.single j 1) (Pi.single k 1),
      add_single_sub_single_mi] at hsub
    exact hsub
  let μ1 : PartMult N := μ - Finsupp.single (Jh, rh) 1
  have hjk' : 1 ≤ μ1 (Pi.single j 1 + Pi.single k 1, 0) := by
    simpa [μ1, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne1] using hjk
  let μ0 : PartMult N := μ1 - Finsupp.single (Pi.single j 1 + Pi.single k 1, 0) 1
  have hden_b : combCoeffDenom (betaB μ k Jh rh j) =
      (rh - 1).factorial * (μ (Jh + Pi.single j 1, rh - 1) + 1) *
        (Jh + Pi.single j 1).factorial * combCoeffDenom μ0 := by
    rw [betaB_def]
    change combCoeffDenom (μ0 + Finsupp.single (Jh + Pi.single j 1, rh - 1) 1) = _
    rw [combCoeffDenom_add_single]
    have hval : μ0 (Jh + Pi.single j 1, rh - 1) = μ (Jh + Pi.single j 1, rh - 1) := by
      simp [μ0, μ1, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne2, Finsupp.single_eq_of_ne hne3]
    rw [hval]
  have hden_μ : combCoeffDenom μ =
      rh.factorial * μ (Jh, rh) * Jh.factorial *
        ((if j = k then 2 else 1) * μ (Pi.single j 1 + Pi.single k 1, 0)) *
        combCoeffDenom μ0 := by
    have h1 := combCoeffDenom_eq_of_tsub_single hpos
    have h2 := combCoeffDenom_eq_of_tsub_single hjk'
    have hval_jk :
        μ1 (Pi.single j 1 + Pi.single k 1, 0) = μ (Pi.single j 1 + Pi.single k 1, 0) := by
      simp [μ1, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne1]
    rw [hval_jk] at h2
    rw [h1, show combCoeffDenom (μ - Finsupp.single (Jh, rh) 1) = combCoeffDenom μ1 from rfl,
      h2, Nat.factorial_zero, factorial_pair_single]
    ring
  have hden_rel :
      combCoeffDenom (betaB μ k Jh rh j) *
          ((if j = k then 2 else 1) * μ (Pi.single j 1 + Pi.single k 1, 0) * rh * μ (Jh, rh)) =
        ((Jh j + 1) * (μ (Jh + Pi.single j 1, rh - 1) + 1)) * combCoeffDenom μ := by
    rw [hden_b, hden_μ, factorial_add_single_one Jh j,
      (Nat.mul_factorial_pred (by omega : rh ≠ 0)).symm]
    ring
  have hy_sub : totalYOrder (betaB μ k Jh rh j) + 1 = totalYOrder μ := by
    have := totalParts_betaB k hjk hrh hpos; have := hA.2.2; have := hμ'.2.2; omega
  have hy_pos : 0 < totalYOrder μ := by omega
  have hy_fac : (totalYOrder μ).factorial =
      totalYOrder μ * (totalYOrder (betaB μ k Jh rh j)).factorial := by
    rw [← hy_sub, Nat.factorial_succ]
  rw [combCoeff_def, combCoeff_def, hA.2.1, hμ'.2.1, hy_fac, factorial_add_single_one]
  have h1 : (combCoeffDenom (betaB μ k Jh rh j) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (combCoeffDenom_ne_zero _)
  have h2 : (combCoeffDenom μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (combCoeffDenom_ne_zero _)
  have h3 : ((I k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have h4 : (totalYOrder μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hy_pos)
  have hden_relR :
      (combCoeffDenom (betaB μ k Jh rh j) : ℝ) *
          (((if j = k then 2 else 1 : ℕ) : ℝ) * (μ (Pi.single j 1 + Pi.single k 1, 0) : ℝ) *
            (rh : ℝ) * (μ (Jh, rh) : ℝ)) =
        (((Jh j : ℝ) + 1) * ((μ (Jh + Pi.single j 1, rh - 1) : ℝ) + 1)) *
          (combCoeffDenom μ : ℝ) := by
    exact_mod_cast hden_rel
  field_simp [h1, h2, h3, h4]
  push_cast at hden_relR ⊢
  linear_combination
    -(((totalYOrder (betaB μ k Jh rh j)).factorial : ℝ) * (I.factorial : ℝ) *
      ((I k : ℝ) + 1) * (totalYOrder μ : ℝ)) * hden_relR

private theorem combCoeff_betaD_ratio {N : ℕ} {I : MultiIndex N} {k : Fin N} {μ : PartMult N}
    (hμ : IsA (I + Pi.single k 1) μ) (hpos : 1 ≤ μ (Pi.single k 1, 1)) :
    combCoeff (betaD μ k) =
      (μ (Pi.single k 1, 1) : ℝ) / (((I k + 1 : ℕ) : ℝ) * (totalYOrder μ : ℝ)) *
        combCoeff μ := by
  have hA := (isA_iff I _).mp (isA_betaD hμ hpos)
  have hμ' := (isA_iff (I + Pi.single k 1) μ).mp hμ
  have hden : combCoeffDenom μ = μ (Pi.single k 1, 1) * combCoeffDenom (betaD μ k) := by
    have h := combCoeffDenom_eq_of_tsub_single hpos
    rw [← betaD_def, Nat.factorial_one, MultiIndex.factorial_single, Nat.factorial_one,
      one_mul, mul_one] at h
    exact h
  have hy_sub : totalYOrder (betaD μ k) + 1 = totalYOrder μ := by
    have := totalParts_betaD k hpos; have := hA.2.2; have := hμ'.2.2; omega
  have hy_pos : 0 < totalYOrder μ := by omega
  have hy_fac :
      (totalYOrder μ).factorial = totalYOrder μ * (totalYOrder (betaD μ k)).factorial := by
    rw [← hy_sub, Nat.factorial_succ]
  rw [combCoeff_def, combCoeff_def, hA.2.1, hμ'.2.1, hy_fac, factorial_add_single_one, hden]
  have h1 : (combCoeffDenom (betaD μ k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (combCoeffDenom_ne_zero _)
  have h2 : (μ (Pi.single k 1, 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h3 : ((I k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have h4 : (totalYOrder μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hy_pos)
  push_cast
  field_simp [h1, h2, h3, h4]

private theorem sum_k_decomp {N : ℕ} {I : MultiIndex N} {k : Fin N} {μ : PartMult N}
    (hμ : IsA (I + Pi.single k 1) μ) :
    (∑ p ∈ μ.support, if 3 ≤ p.1.degree + p.2 then p.1 k * μ p else 0) +
      (∑ j : Fin N, (if j = k then 2 else 1) * μ (Pi.single j 1 + Pi.single k 1, 0)) +
      μ (Pi.single k 1, 1) = I k + 1 := by
  classical
  have hμ' := (isA_iff (I + Pi.single k 1) μ).mp hμ
  have htot : ∑ p ∈ μ.support, p.1 k * μ p = I k + 1 := by
    have h := congrFun hμ'.2.1 k
    rw [totalMultiIndex_apply, Finsupp.sum] at h
    simp only [Pi.add_apply, Pi.single_eq_same] at h
    simpa only [Nat.mul_comm] using h
  rw [← htot]
  have hsplit :
      ∑ p ∈ μ.support, p.1 k * μ p =
        (∑ p ∈ μ.support, if 3 ≤ p.1.degree + p.2 then p.1 k * μ p else 0) +
        (∑ p ∈ μ.support, if p.1.degree + p.2 = 2 then p.1 k * μ p else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hge2 : 2 ≤ p.1.degree + p.2 := by
      by_contra hlt; exact (Finsupp.mem_support_iff.mp hp) (hμ'.1 p (by omega))
    split_ifs <;> omega
  rw [hsplit]
  have hdeg2 :
      (∑ p ∈ μ.support, if p.1.degree + p.2 = 2 then p.1 k * μ p else 0) =
        (∑ j : Fin N, (if j = k then 2 else 1) * μ (Pi.single j 1 + Pi.single k 1, 0)) +
        μ (Pi.single k 1, 1) := by
    let f : Fin N → PartPair N := fun j ↦ (Pi.single j 1 + Pi.single k 1, 0)
    have hfinj : Function.Injective f := by
      intro j₁ j₂ h
      have hsub := congrArg (fun p : PartPair N ↦ p.1 - Pi.single k 1) h
      dsimp only [f] at hsub
      rw [add_single_sub_single_mi, add_single_sub_single_mi] at hsub
      by_contra hne
      have h1 := congrFun hsub j₁; simp [Pi.single_eq_of_ne hne] at h1
    let S : Finset (PartPair N) := insert (Pi.single k 1, 1) (Finset.univ.image f)
    have hk1_notMem : (Pi.single k 1, 1) ∉ Finset.univ.image f := by
      intro hm; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
      exact Nat.zero_ne_one (congrArg Prod.snd hj)
    have hsumS :
        ∑ p ∈ S, p.1 k * μ p =
          (∑ j : Fin N, (if j = k then 2 else 1) * μ (Pi.single j 1 + Pi.single k 1, 0)) +
          μ (Pi.single k 1, 1) := by
      rw [Finset.sum_insert hk1_notMem, Finset.sum_image (fun a _ b _ h ↦ hfinj h), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [f]; by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk]
      · simp
    rw [← hsumS]
    let T : Finset (PartPair N) := μ.support ∪ S
    have h1 : (∑ p ∈ μ.support, if p.1.degree + p.2 = 2 then p.1 k * μ p else 0) =
        ∑ p ∈ T, if p.1.degree + p.2 = 2 then p.1 k * μ p else 0 :=
      Finset.sum_subset Finset.subset_union_left fun p _ hp ↦ by
        rw [Finsupp.notMem_support_iff.mp hp, mul_zero, ite_self]
    have h2 : (∑ p ∈ S, p.1 k * μ p) =
        ∑ p ∈ T, if p.1.degree + p.2 = 2 then p.1 k * μ p else 0 := by
      calc ∑ p ∈ S, p.1 k * μ p
          = ∑ p ∈ S, if p.1.degree + p.2 = 2 then p.1 k * μ p else 0 := by
            refine Finset.sum_congr rfl fun p hpS ↦ ?_
            have hd : p.1.degree + p.2 = 2 := by
              rw [Finset.mem_insert] at hpS
              rcases hpS with rfl | hm
              · simp [MultiIndex.degree_single]
              · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
                simp [f, MultiIndex.degree_add, MultiIndex.degree_single]
            exact (ite_eq_left_iff.mpr fun h ↦ absurd hd h).symm
        _ = ∑ p ∈ T, if p.1.degree + p.2 = 2 then p.1 k * μ p else 0 := by
            refine Finset.sum_subset Finset.subset_union_right fun p _ hpS ↦ ?_
            by_cases hd : p.1.degree + p.2 = 2
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h]
              by_cases hpk : p.1 k = 0
              · simp [hpk]
              · exfalso; apply hpS
                rcases p with ⟨J, r⟩; dsimp only at hd hpk
                have hJk : 1 ≤ J k := by omega
                have := le_trans hJk (MultiIndex.apply_le_degree J k)
                rw [Finset.mem_insert]
                rcases Nat.eq_zero_or_pos r with rfl | hrpos
                · right
                  have hsub_deg : (J - Pi.single k 1).degree = 1 := by
                    rw [MultiIndex.degree_sub (single_le_of_one_le hJk), MultiIndex.degree_single]
                    omega
                  obtain ⟨j, hj⟩ := degree_eq_one_iff.mp hsub_deg
                  exact Finset.mem_image.mpr ⟨j, mem_univ j,
                    Prod.ext (by dsimp only [f]; rw [← hj, sub_single_add_single_mi hJk]) rfl⟩
                · left
                  obtain ⟨j, rfl⟩ := degree_eq_one_iff.mp (by omega : J.degree = 1)
                  have hjk : j = k := by
                    by_contra hne; simp [Pi.single_eq_of_ne (Ne.symm hne)] at hpk
                  subst hjk; exact Prod.ext rfl (by omega)
            · exact ite_eq_right_iff.mpr fun h ↦ absurd h hd
    rw [h1, h2]
  omega

/-- The combinatorial coefficients `C_β` satisfy the exact four-term recurrence on `A_{I + e_k}`
for `|I| ≥ 2`. -/
theorem prop_indcomb {N : ℕ} {I : MultiIndex N} (hI : 2 ≤ I.degree) (k : Fin N)
    {μ : PartMult N} (hμ : IsA (I + Pi.single k 1) μ) :
    combCoeff μ =
      indcombTermMinus combCoeff k μ + indcombTermB combCoeff k μ +
      indcombTermD1 combCoeff k μ + indcombTermD2 combCoeff k μ := by
  have hμ' := (isA_iff (I + Pi.single k 1) μ).mp hμ
  have hIk1 : ((I k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hT1 : indcombTermMinus combCoeff k μ =
      combCoeff μ / ((I k + 1 : ℕ) : ℝ) *
        ∑ p ∈ μ.support, if 3 ≤ p.1.degree + p.2 then ((p.1 k * μ p : ℕ) : ℝ) else 0 := by
    rw [indcombTermMinus_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hmp : 1 ≤ μ p := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
    split_ifs with h1 h2
    · rw [combCoeff_betaMinus_ratio hμ h1.1 h1.2 hmp]; ring
    · exact absurd h1.2 h2
    · have hpk0 : p.1 k = 0 := by omega
      simp [hpk0]
    · simp
  rcases Nat.eq_zero_or_pos (totalYOrder μ) with hy0 | hypos
  · have htp1 : totalParts μ = 1 := by have := hμ'.2.2; omega
    have hdeg_ge3 : 3 ≤ (I + Pi.single k 1).degree := by
      rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega
    have hsupp_eq : ∀ p ∈ μ.support, p = (I + Pi.single k 1, 0) := by
      intro p hp
      have hmp : 1 ≤ μ p := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
      have hpr0 : p.2 = 0 := by
        have hle : p.2 * μ p ≤ totalYOrder μ := by
          rw [totalYOrder_def, Finsupp.sum]
          exact Finset.single_le_sum (f := fun x ↦ x.2 * μ x) (fun _ _ ↦ Nat.zero_le _) hp
        have := Nat.le_mul_of_pos_right p.2 hmp; omega
      have hmp1 : μ p = 1 := by
        have hle : μ p ≤ totalParts μ := by
          rw [totalParts_def, Finsupp.sum]
          exact Finset.single_le_sum (f := fun x ↦ μ x) (fun _ _ ↦ Nat.zero_le _) hp
        omega
      have hsingle : μ = Finsupp.single p 1 := by
        ext q; by_cases hqp : q = p
        · subst hqp; simp [hmp1]
        · simp only [Finsupp.single_eq_of_ne hqp]
          by_contra hq0
          have hsub : ({p, q} : Finset (PartPair N)) ⊆ μ.support := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exacts [hp, Finsupp.mem_support_iff.mpr hq0]
          have hsum := Finset.sum_le_sum_of_subset (f := fun x ↦ μ x) hsub
          rw [Finset.sum_pair (Ne.symm hqp)] at hsum
          rw [totalParts_def, Finsupp.sum] at htp1; omega
      have hJ : p.1 = I + Pi.single k 1 := by
        have hm := hμ'.2.1; rw [hsingle, totalMultiIndex_single, one_smul] at hm; exact hm
      exact Prod.ext hJ hpr0
    have hμ_k1 : μ (Pi.single k 1, 1) = 0 := by
      by_contra hne
      exact Nat.one_ne_zero (congrArg Prod.snd (hsupp_eq _ (Finsupp.mem_support_iff.mpr hne)))
    have hT2 : indcombTermB combCoeff k μ = 0 := by
      rw [indcombTermB_def]
      exact Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun j _ ↦ by
        have hp0 : p.2 = 0 := by rw [hsupp_eq p hp]
        simp [hp0]
    have hT3 : indcombTermD1 combCoeff k μ = 0 := by rw [indcombTermD1_def]; simp [hμ_k1]
    have hT4 : indcombTermD2 combCoeff k μ = 0 := by rw [indcombTermD2_def]; simp [hμ_k1]
    have hsum_k :
        (∑ p ∈ μ.support, if 3 ≤ p.1.degree + p.2 then ((p.1 k * μ p : ℕ) : ℝ) else 0) =
          ((I k + 1 : ℕ) : ℝ) := by
      have hnat :
          (∑ p ∈ μ.support, if 3 ≤ p.1.degree + p.2 then p.1 k * μ p else 0) = I k + 1 := by
        have htot := congrFun hμ'.2.1 k
        rw [totalMultiIndex_apply, Finsupp.sum] at htot
        simp only [Pi.add_apply, Pi.single_eq_same] at htot
        rw [← htot]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpeq := hsupp_eq p hp
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [hpeq]; simpa using hdeg_ge3) h),
          Nat.mul_comm]
      rw [← hnat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
    rw [hT1, hT2, hT3, hT4, hsum_k]
    field_simp [hIk1]; ring
  · have hyR : (totalYOrder μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hypos)
    set S_jk : ℝ :=
      ∑ j : Fin N, ((if j = k then 2 else 1 : ℕ) : ℝ) * (μ (Pi.single j 1 + Pi.single k 1, 0) : ℝ)
    have hT2 : indcombTermB combCoeff k μ =
        combCoeff μ / (((I k + 1 : ℕ) : ℝ) * (totalYOrder μ : ℝ)) * S_jk *
          ∑ p ∈ μ.support, if p ≠ (Pi.single k 1, 1) then ((p.2 * μ p : ℕ) : ℝ) else 0 := by
      rw [indcombTermB_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hmp : 1 ≤ μ p := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hcond : 1 ≤ μ (Pi.single j 1 + Pi.single k 1, 0) ∧ 1 ≤ p.2 ∧
          p ≠ (Pi.single k 1, 1)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
          ite_eq_left_iff.mpr fun h ↦ absurd hcond.2.2 h,
          combCoeff_betaB_ratio hμ hcond.1 hcond.2.1 hcond.2.2 hmp]
        push_cast; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
        by_cases hne : p ≠ (Pi.single k 1, 1)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
          have hnot : ¬ (1 ≤ μ (Pi.single j 1 + Pi.single k 1, 0) ∧ 1 ≤ p.2) :=
            fun h ↦ hcond ⟨h.1, h.2, hne⟩
          by_cases hjk0 : μ (Pi.single j 1 + Pi.single k 1, 0) = 0
          · simp [hjk0]
          · have hp20 : p.2 = 0 := by omega
            simp [hp20]
        · simp [hne]
    have hT3 : indcombTermD1 combCoeff k μ =
        combCoeff μ / (((I k + 1 : ℕ) : ℝ) * (totalYOrder μ : ℝ)) * S_jk *
          (μ (Pi.single k 1, 1) : ℝ) := by
      rw [indcombTermD1_def]
      split_ifs with hk1
      · rw [combCoeff_betaD_ratio hμ hk1]; ring
      · have h0 : μ (Pi.single k 1, 1) = 0 := by omega
        simp [h0]
    have hT4 : indcombTermD2 combCoeff k μ =
        combCoeff μ / ((I k + 1 : ℕ) : ℝ) * (μ (Pi.single k 1, 1) : ℝ) := by
      rw [indcombTermD2_def]
      split_ifs with hk1
      · rw [combCoeff_betaD_ratio hμ hk1]; field_simp [hIk1, hyR]
      · have h0 : μ (Pi.single k 1, 1) = 0 := by omega
        simp [h0]
    have hy_split :
        (∑ p ∈ μ.support, if p ≠ (Pi.single k 1, 1) then ((p.2 * μ p : ℕ) : ℝ) else 0) +
          (μ (Pi.single k 1, 1) : ℝ) = (totalYOrder μ : ℝ) := by
      rw [totalYOrder_def, Finsupp.sum, Nat.cast_sum]
      by_cases hmem : (Pi.single k 1, 1) ∈ μ.support
      · have h1 := Finset.add_sum_erase μ.support
          (fun p ↦ if p ≠ (Pi.single k 1, 1) then ((p.2 * μ p : ℕ) : ℝ) else 0) hmem
        have h2 := Finset.add_sum_erase μ.support (fun p ↦ ((p.2 * μ p : ℕ) : ℝ)) hmem
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at h1
        have hcongr :
            ∑ p ∈ μ.support.erase (Pi.single k 1, 1),
                (if p ≠ (Pi.single k 1, 1) then ((p.2 * μ p : ℕ) : ℝ) else 0) =
              ∑ p ∈ μ.support.erase (Pi.single k 1, 1), ((p.2 * μ p : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun p hp ↦
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_erase.mp hp).1 h
        rw [← h1, hcongr, ← h2]; simp [add_comm]
      · rw [Finsupp.notMem_support_iff.mp hmem, Nat.cast_zero, add_zero]
        exact Finset.sum_congr rfl fun p hp ↦
          ite_eq_left_iff.mpr fun h ↦
            absurd (show p ≠ (Pi.single k 1, 1) from fun h' ↦ hmem (h' ▸ hp)) h
    have hT23 : indcombTermB combCoeff k μ + indcombTermD1 combCoeff k μ =
        combCoeff μ / ((I k + 1 : ℕ) : ℝ) * S_jk := by
      rw [hT2, hT3, ← mul_add, hy_split]; field_simp [hIk1, hyR]
    have hdecompR :
        (∑ p ∈ μ.support, if 3 ≤ p.1.degree + p.2 then ((p.1 k * μ p : ℕ) : ℝ) else 0) +
          S_jk + (μ (Pi.single k 1, 1) : ℝ) = ((I k + 1 : ℕ) : ℝ) := by
      have hcast :
          ((∑ p ∈ μ.support, if 3 ≤ p.1.degree + p.2 then p.1 k * μ p else 0) +
            (∑ j : Fin N, (if j = k then 2 else 1) * μ (Pi.single j 1 + Pi.single k 1, 0)) +
            μ (Pi.single k 1, 1) : ℝ) = ((I k + 1 : ℕ) : ℝ) := by
        exact_mod_cast sum_k_decomp hμ
      rw [← hcast]
      simp only [Nat.cast_sum, S_jk]
      congr 1; congr 1
      · exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
      · exact Finset.sum_congr rfl fun j _ ↦ (Nat.cast_mul _ _).symm
    calc combCoeff μ
        = combCoeff μ / ((I k + 1 : ℕ) : ℝ) * ((I k + 1 : ℕ) : ℝ) := by field_simp [hIk1]
      _ = combCoeff μ / ((I k + 1 : ℕ) : ℝ) *
            ((∑ p ∈ μ.support, if 3 ≤ p.1.degree + p.2 then ((p.1 k * μ p : ℕ) : ℝ) else 0) +
              S_jk + (μ (Pi.single k 1, 1) : ℝ)) := by rw [hdecompR]
      _ = indcombTermMinus combCoeff k μ +
            (indcombTermB combCoeff k μ + indcombTermD1 combCoeff k μ) +
            indcombTermD2 combCoeff k μ := by rw [hT1, hT23, hT4]; ring
      _ = indcombTermMinus combCoeff k μ + indcombTermB combCoeff k μ +
            indcombTermD1 combCoeff k μ + indcombTermD2 combCoeff k μ := by ring

end

end Papers.arxiv_2212_10172
