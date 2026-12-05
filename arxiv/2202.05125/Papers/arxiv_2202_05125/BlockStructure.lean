module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonas Berx, "Hierarchical deposition and scale-free networks: a visibility algorithm approach",
arXiv:2202.05125 (v1), https://arxiv.org/abs/2202.05125, published in Phys. Rev. E 106, 064305
(2022), https://doi.org/10.1103/PhysRevE.106.064305. Original paper copyright (c) 2022 Jonas Berx,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Nat.PadicValNat
public import Papers.arxiv_2202_05125.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Block-Tridiagonal Adjacency Structure and Eigenvalue Interlacing for the HDDM

This module formalizes Section II.C and the block-matrix and link-vector structure of Appendix A
from Jonas Berx, *"Hierarchical deposition and scale-free networks: a visibility algorithm
approach"* (`arXiv:2202.05125v1`):

1. **Ruler function and $2$-adic valuation**: `rulerFunc_pos`, `rulerFunc_eq_padicValNat`, and
   exact shift identities for `xiShiftTwice`.
2. **Closed-form link vector**: small-$n$ evaluations `hddmLinkVec_one`, `hddmLinkVec_two`, and the
   closed-form Kronecker-delta expansion `hddmLinkVec_eq_sum`.
3. **Block-tridiagonal adjacency matrix**: `hddmAdjMatrix_succ_apply` decomposing $A^{(n+1)}$ into
   $3 \times 3$ blocks of size $3^n \times 3^n$ with diagonal blocks $A^{(n)}$, subdiagonal blocks
   $C^{(n)}$ and $B^{(n)}$, and zero corner blocks, together with explicit matrix evaluations for
   $n = 1, 2$.
4. **Hermitian symmetry and Cauchy eigenvalue interlacing**: `hddmRealAdjMatrix`,
   `hddmRealAdjMatrix_isHermitian`, principal submatrix embeddings `hddmLeftEmbed`,
   `hddmMidEmbed`, `hddmRightEmbed`, and Cauchy eigenvalue interlacing between consecutive
   generations `n` and `n + 1`.

## Main declarations

- `Papers.arxiv_2202_05125.rulerFunc_eq_padicValNat`: equivalence $a(m) = \nu_2(2m)$ for
  $m \ge 1$.
- `Papers.arxiv_2202_05125.xiShiftTwice_mid_add`: midpoint shift identity for $\Xi_{k+1,i}$.
- `Papers.arxiv_2202_05125.hddmLinkVec_eq_sum`: closed-form formula for the link vector
  $v_j^{(n)}$ in terms of $\Xi_{n,i}$.
- `Papers.arxiv_2202_05125.hddmAdjMatrix_succ_apply`: block-tridiagonal recurrence for
  $A^{(n+1)}$.
- `Papers.arxiv_2202_05125.hddmRealAdjMatrix`: real-valued adjacency matrix of generation $n$.
- `Papers.arxiv_2202_05125.hddmRealAdjMatrix_isHermitian`: Hermitian symmetry of
  `hddmRealAdjMatrix n`.
- `Papers.arxiv_2202_05125.hddmRealAdjMatrix_eigenvalues₀_interlace`: Cauchy eigenvalue
  interlacing between `hddmRealAdjMatrix n` and `hddmRealAdjMatrix (n + 1)`.

## Source correspondence

- : `Papers.arxiv_2202_05125.rulerFunc_pos`,
  `Papers.arxiv_2202_05125.rulerFunc_eq_padicValNat`.
- : `Papers.arxiv_2202_05125.xiShiftTwice_zero`,
  `Papers.arxiv_2202_05125.xiShiftTwice_succ`,
  `Papers.arxiv_2202_05125.xiShiftTwice_two_pow_sub_one`,
  `Papers.arxiv_2202_05125.xiShiftTwice_mid_add`.
- : `Papers.arxiv_2202_05125.hddmLinkVec_one`,
  `Papers.arxiv_2202_05125.hddmLinkVec_two`.
- : `Papers.arxiv_2202_05125.hddmLinkVec_eq_sum`.
- : `Papers.arxiv_2202_05125.hddmAdjMatrix_one`.
- : `Papers.arxiv_2202_05125.hddmAdjMatrix_two`.
- : `Papers.arxiv_2202_05125.hddmBlockC_one`,
  `Papers.arxiv_2202_05125.hddmBlockC_one_transpose`,
  `Papers.arxiv_2202_05125.hddmBlockB_one`,
  `Papers.arxiv_2202_05125.hddmBlockB_one_transpose`.
- : `Papers.arxiv_2202_05125.exchangeMatrix_three`.
- : `Papers.arxiv_2202_05125.hddmAdjMatrix_succ_apply`,
  `Papers.arxiv_2202_05125.hddmRealAdjMatrix_eigenvalues₀_interlace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_05125

/-! ### 1. Ruler Function, $2$-Adic Valuation, and Shift Identities -/

/-- For every positive integer $m \ge 1$, the ruler function satisfies $a(m) \ge 1$. -/
theorem rulerFunc_pos {m : ℕ} (hm : 0 < m) : 1 ≤ rulerFunc m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [rulerFunc_def]
    have hne : m ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    split_ifs with hmod
    · exact le_rfl
    · have hlt : m / 2 < m := by omega
      have := ih (m / 2) hlt (by omega)
      omega

/-- For every $m \ge 1$, the ruler function $a(m)$ equals the $2$-adic valuation
$\nu_2(2m) = \mathrm{padicValNat}\,2\,(2m)$, the exponent of the highest power of $2$ dividing
$2m$. -/
theorem rulerFunc_eq_padicValNat {m : ℕ} (hm : 0 < m) : rulerFunc m = padicValNat 2 (2 * m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.mod_two_eq_zero_or_one m with heven | hodd
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      have hk : 0 < k := by omega
      rw [rulerFunc_two_mul hk, ih k (by omega) hk, Nat.padicValNat_def, Nat.padicValNat_def,
        multiplicity_base_mul (by decide : 1 < 2) (by omega : 2 * k ≠ 0), add_comm]
    · have hr : rulerFunc m = 1 := by
        rw [rulerFunc_def]; simp [show m ≠ 0 by omega, hodd]
      rw [hr, Nat.padicValNat_def, multiplicity_base_mul (by decide : 1 < 2) (by omega : m ≠ 0)]
      have hndvd : ¬ (2 ∣ m) := by omega
      have h0 : multiplicity 2 m = 0 := by
        rw [← Nat.fst_maxPowDvdDiv, Nat.maxPowDvdDiv_of_not_dvd hndvd]
      omega

private lemma rulerFunc_two_pow (k : ℕ) : rulerFunc (2 ^ k) = k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', rulerFunc_two_mul (Nat.two_pow_pos k), ih]
    ring

private lemma rulerFunc_two_pow_add {k m : ℕ} (hm0 : 0 < m) (hmk : m < 2 ^ k) :
    rulerFunc (2 ^ k + m) = rulerFunc m := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rcases Nat.mod_two_eq_zero_or_one m with heven | hodd
    · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
      have hr0 : 0 < r := by omega
      have hrk : r < 2 ^ k := by omega
      have hrew : 2 ^ (k + 1) + 2 * r = 2 * (2 ^ k + r) := by rw [hpow]; ring
      rw [hrew, rulerFunc_two_mul (by omega), rulerFunc_two_mul hr0, ih hr0 hrk]
    · have hmod : (2 ^ (k + 1) + m) % 2 = 1 := by rw [hpow]; omega
      have h1 : rulerFunc (2 ^ (k + 1) + m) = 1 := by
        rw [rulerFunc_def]; simp [hmod]
      have h2 : rulerFunc m = 1 := by
        rw [rulerFunc_def]; simp [show m ≠ 0 by omega, hodd]
      rw [h1, h2]

/-- Initial value $2\Xi_{k,0} = 3^k$. -/
@[simp] theorem xiShiftTwice_zero (k : ℕ) : xiShiftTwice k 0 = 3 ^ k := by
  simp [xiShiftTwice_def]

/-- Step recurrence $2\Xi_{k,i+1} = 2\Xi_{k,i} + 3 + 3^{a(i+1)}$. -/
theorem xiShiftTwice_succ (k i : ℕ) :
    xiShiftTwice k (i + 1) = xiShiftTwice k i + 3 + 3 ^ rulerFunc (i + 1) := by
  rw [xiShiftTwice_def, xiShiftTwice_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ i + 1)]
  ring

private lemma xiShiftTwice_mono_right (k : ℕ) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    xiShiftTwice k i₁ ≤ xiShiftTwice k i₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [xiShiftTwice_succ, add_assoc]
    exact le_trans ih (Nat.le_add_right _ _)

private lemma xiShiftTwice_succ_gen (k i : ℕ) :
    xiShiftTwice (k + 1) i = 2 * 3 ^ k + xiShiftTwice k i := by
  simp only [xiShiftTwice_def]
  have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  omega

private def rulerPowTerm (m : ℕ) : ℕ := if m = 0 then 0 else 3 ^ rulerFunc m

private lemma sum_Icc_rulerFunc_eq_range (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, 3 ^ rulerFunc m = ∑ m ∈ Finset.range (N + 1), rulerPowTerm m := by
  induction N with
  | zero => simp [rulerPowTerm]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), Finset.sum_range_succ, ih]
    simp [rulerPowTerm]

private lemma sum_range_two_mul_nat (f : ℕ → ℕ) (n : ℕ) :
    ∑ m ∈ Finset.range (2 * n), f m = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma sum_range_two_pow_rulerPowTerm (k : ℕ) :
    ∑ m ∈ Finset.range (2 ^ (k + 1)), rulerPowTerm m =
      3 * 2 ^ k + 3 * ∑ m ∈ Finset.range (2 ^ k), rulerPowTerm m := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [hpow, sum_range_two_mul_nat, Finset.sum_add_distrib]
  have heven : ∑ j ∈ Finset.range (2 ^ k), rulerPowTerm (2 * j) =
      3 * ∑ j ∈ Finset.range (2 ^ k), rulerPowTerm j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp [rulerPowTerm]
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
      have h2j : 2 * j ≠ 0 := by omega
      simp only [rulerPowTerm, h2j, hj, ↓reduceIte, rulerFunc_two_mul hjpos]
      ring
  have hodd : ∑ j ∈ Finset.range (2 ^ k), rulerPowTerm (2 * j + 1) = 3 * 2 ^ k := by
    have hconst : ∀ j ∈ Finset.range (2 ^ k), rulerPowTerm (2 * j + 1) = 3 := by
      intro j _
      simp [rulerPowTerm, rulerFunc_two_mul_add_one]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  rw [heven, hodd]
  ring

/-- Terminal value $2\Xi_{k, 2^{k-1}-1} = 2 \cdot 3^k - 3$ for every $k \ge 1$. -/
theorem xiShiftTwice_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    xiShiftTwice k (2 ^ (k - 1) - 1) = 2 * 3 ^ k - 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp [xiShiftTwice_def]
  | succ m ih =>
    rw [xiShiftTwice_def, sum_Icc_rulerFunc_eq_range]
    have h2 : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := by
      have := Nat.one_le_pow (m + 1) 2 (by decide)
      omega
    rw [h2, sum_range_two_pow_rulerPowTerm]
    have hprev := ih
    rw [xiShiftTwice_def, sum_Icc_rulerFunc_eq_range] at hprev
    have h2m : 2 ^ m - 1 + 1 = 2 ^ m := by
      have := Nat.one_le_pow m 2 (by decide)
      omega
    rw [h2m] at hprev
    have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hpow3 : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by ring
    have h3pos : 2 ≤ 3 ^ (m + 1) := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ m + 1)
      omega
    omega

/-- Midpoint shift identity $2\Xi_{k+1, 2^{k-1}+i} = 2 \cdot 3^k + 2\Xi_{k+1, i}$ for $k \ge 1$ and
$i < 2^{k-1}$. -/
theorem xiShiftTwice_mid_add {k i : ℕ} (hk : 1 ≤ k) (hi : i < 2 ^ (k - 1)) :
    xiShiftTwice (k + 1) (2 ^ (k - 1) + i) = 2 * 3 ^ k + xiShiftTwice (k + 1) i := by
  rw [xiShiftTwice_def, xiShiftTwice_def, sum_Icc_rulerFunc_eq_range, sum_Icc_rulerFunc_eq_range]
  have hsplit : 2 ^ (k - 1) + i + 1 = 2 ^ (k - 1) + (i + 1) := by ring
  rw [hsplit, Finset.sum_range_add]
  have htail : ∑ y ∈ Finset.range (i + 1), rulerPowTerm (2 ^ (k - 1) + y) =
      3 ^ k + ∑ y ∈ Finset.range (i + 1), rulerPowTerm y := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', add_zero]
    have h0 : rulerPowTerm (2 ^ (k - 1)) = 3 ^ k := by
      have hne : 2 ^ (k - 1) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
      simp only [rulerPowTerm, hne, ↓reduceIte, rulerFunc_two_pow]
      congr 1
      omega
    have h0' : rulerPowTerm 0 = 0 := by simp [rulerPowTerm]
    rw [h0, h0', add_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrlt : r < i := Finset.mem_range.mp hr
    have hr1 : r + 1 ≠ 0 := by omega
    have h2r : 2 ^ (k - 1) + (r + 1) ≠ 0 := by omega
    simp only [rulerPowTerm, h2r, hr1, ↓reduceIte]
    rw [rulerFunc_two_pow_add (by omega) (by omega)]
  rw [htail]
  have hterm := xiShiftTwice_two_pow_sub_one hk
  rw [xiShiftTwice_def, sum_Icc_rulerFunc_eq_range] at hterm
  have h2k : 2 ^ (k - 1) - 1 + 1 = 2 ^ (k - 1) := by
    have := Nat.one_le_pow (k - 1) 2 (by decide)
    omega
  rw [h2k] at hterm
  have h3pos : 2 ≤ 3 ^ k := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hk
    omega
  omega

/-! ### 2. Closed-Form Link Vector -/

/-- Explicit link vector $\vec{v}^{(1)} = (0, 1, 1)$. -/
theorem hddmLinkVec_one : hddmLinkVec 1 = ![0, 1, 1] := by
  ext j
  fin_cases j
  · exact hddmLinkVec_succ_left ⟨0, by decide⟩ (by decide)
  · exact (hddmLinkVec_succ_mid ⟨0, by decide⟩).trans (hddmLinkVec_zero _)
  · exact (hddmLinkVec_succ_right ⟨0, by decide⟩).trans (hddmLinkVec_zero _)

/-- Explicit link vector $\vec{v}^{(2)} = (0, 0, 0, 0, 1, 1, 0, 1, 1)$. -/
theorem hddmLinkVec_two : hddmLinkVec 2 = ![0, 0, 0, 0, 1, 1, 0, 1, 1] := by
  ext j
  fin_cases j
  · exact hddmLinkVec_succ_left ⟨0, by decide⟩ (by decide)
  · exact hddmLinkVec_succ_left ⟨1, by decide⟩ (by decide)
  · exact hddmLinkVec_succ_left ⟨2, by decide⟩ (by decide)
  · exact (hddmLinkVec_succ_mid ⟨0, by decide⟩).trans (by simp [hddmLinkVec_one])
  · exact (hddmLinkVec_succ_mid ⟨1, by decide⟩).trans (by simp [hddmLinkVec_one])
  · exact (hddmLinkVec_succ_mid ⟨2, by decide⟩).trans (by simp [hddmLinkVec_one])
  · exact (hddmLinkVec_succ_right ⟨0, by decide⟩).trans (by simp [hddmLinkVec_one])
  · exact (hddmLinkVec_succ_right ⟨1, by decide⟩).trans (by simp [hddmLinkVec_one])
  · exact (hddmLinkVec_succ_right ⟨2, by decide⟩).trans (by simp [hddmLinkVec_one])

/-- Closed-form Kronecker-delta expansion of $\vec{v}^{(n)}$ for all $n \ge 1$ and
$j \in \mathrm{Fin}(3^n)$:
$$v_{j+1}^{(n)} = \sum_{i=0}^{2^{n-1}-1}
  \left(\delta_{2j+1,\, 2\Xi_{n,i}} + \delta_{2j,\, 2\Xi_{n,i}+1}\right).$$ -/
theorem hddmLinkVec_eq_sum {n : ℕ} (hn : 1 ≤ n) (j : Fin (3 ^ n)) :
    hddmLinkVec n j =
      ∑ i ∈ Finset.range (2 ^ (n - 1)),
        ((if 2 * j.val + 1 = xiShiftTwice n i then 1 else 0) +
         (if 2 * j.val = xiShiftTwice n i + 1 then 1 else 0)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction k with
  | zero =>
    simp only [Nat.add_sub_cancel, pow_zero, Finset.range_one, Finset.sum_singleton,
      xiShiftTwice_zero]
    fin_cases j <;> simp [hddmLinkVec_one]
  | succ k ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    let N := 3 ^ (k + 1)
    have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have hpow3 : 3 ^ (k + 2) = 3 * N := by simp only [N]; ring
    have hNpos : 2 ≤ N := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ k + 1)
      simp only [N]
      omega
    have hlower_term : ∀ i ∈ Finset.range (2 ^ k),
        ((if 2 * j.val + 1 = xiShiftTwice (k + 2) i then 1 else 0) +
         (if 2 * j.val = xiShiftTwice (k + 2) i + 1 then 1 else 0)) =
        ((if 2 * j.val + 1 = 2 * N + xiShiftTwice (k + 1) i then 1 else 0) +
         (if 2 * j.val = 2 * N + xiShiftTwice (k + 1) i + 1 then 1 else 0)) := by
      intro i _
      rw [xiShiftTwice_succ_gen (k + 1) i]
    have hupper_term : ∀ i ∈ Finset.range (2 ^ k),
        ((if 2 * j.val + 1 = xiShiftTwice (k + 2) (2 ^ k + i) then 1 else 0) +
         (if 2 * j.val = xiShiftTwice (k + 2) (2 ^ k + i) + 1 then 1 else 0)) =
        ((if 2 * j.val + 1 = 4 * N + xiShiftTwice (k + 1) i then 1 else 0) +
         (if 2 * j.val = 4 * N + xiShiftTwice (k + 1) i + 1 then 1 else 0)) := by
      intro i hi
      have hilt : i < 2 ^ k := Finset.mem_range.mp hi
      have hmid := xiShiftTwice_mid_add (k := k + 1) (i := i) (by omega)
        (by simpa [Nat.add_sub_cancel] using hilt)
      simp only [Nat.add_sub_cancel] at hmid
      rw [hmid, xiShiftTwice_succ_gen (k + 1) i]
      have hrew : 2 * N + (2 * N + xiShiftTwice (k + 1) i) = 4 * N + xiShiftTwice (k + 1) i := by
        ring
      rw [hrew]
    have hbounds : ∀ i ∈ Finset.range (2 ^ k),
        N ≤ xiShiftTwice (k + 1) i ∧ xiShiftTwice (k + 1) i ≤ 2 * N - 3 := by
      intro i hi
      have hilt : i < 2 ^ k := Finset.mem_range.mp hi
      have hlo : N ≤ xiShiftTwice (k + 1) i := by
        simpa [N, xiShiftTwice_zero] using xiShiftTwice_mono_right (k + 1) (Nat.zero_le i)
      have hhi_step := xiShiftTwice_mono_right (k + 1) (show i ≤ 2 ^ k - 1 by omega)
      have hterm := xiShiftTwice_two_pow_sub_one (k := k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hterm
      rw [hterm] at hhi_step
      exact ⟨hlo, hhi_step⟩
    rw [hpow2, Finset.sum_range_add, Finset.sum_congr rfl hlower_term,
      Finset.sum_congr rfl hupper_term]
    by_cases hj1 : j.val < N
    · rw [hddmLinkVec_succ_left j hj1]
      have hs1 : ∑ i ∈ Finset.range (2 ^ k),
          ((if 2 * j.val + 1 = 2 * N + xiShiftTwice (k + 1) i then 1 else 0) +
           (if 2 * j.val = 2 * N + xiShiftTwice (k + 1) i + 1 then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        obtain ⟨hlo, _⟩ := hbounds i hi
        split_ifs <;> omega
      have hs2 : ∑ i ∈ Finset.range (2 ^ k),
          ((if 2 * j.val + 1 = 4 * N + xiShiftTwice (k + 1) i then 1 else 0) +
           (if 2 * j.val = 4 * N + xiShiftTwice (k + 1) i + 1 then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        obtain ⟨hlo, _⟩ := hbounds i hi
        split_ifs <;> omega
      rw [hs1, hs2]
    · by_cases hj2 : j.val < 2 * N
      · let r : Fin N := ⟨j.val - N, by omega⟩
        have hjeq : j = ⟨N + r.val, by dsimp [r]; omega⟩ := by ext; dsimp [r]; omega
        rw [hjeq, hddmLinkVec_succ_mid r, ih r]
        have hs2 : ∑ i ∈ Finset.range (2 ^ k),
            ((if 2 * (N + r.val) + 1 = 4 * N + xiShiftTwice (k + 1) i then 1 else 0) +
             (if 2 * (N + r.val) = 4 * N + xiShiftTwice (k + 1) i + 1 then 1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          obtain ⟨hlo, _⟩ := hbounds i hi
          have hrlt : r.val < N := r.isLt
          split_ifs <;> omega
        rw [hs2, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hc1 : (2 * (N + r.val) + 1 = 2 * N + xiShiftTwice (k + 1) i) ↔
            (2 * r.val + 1 = xiShiftTwice (k + 1) i) := by omega
        have hc2 : (2 * (N + r.val) = 2 * N + xiShiftTwice (k + 1) i + 1) ↔
            (2 * r.val = xiShiftTwice (k + 1) i + 1) := by omega
        simp only [hc1, hc2]
      · let r : Fin N := ⟨j.val - 2 * N, by omega⟩
        have hjeq : j = ⟨2 * N + r.val, by dsimp [r]; omega⟩ := by ext; dsimp [r]; omega
        rw [hjeq, hddmLinkVec_succ_right r, ih r]
        have hs1 : ∑ i ∈ Finset.range (2 ^ k),
            ((if 2 * (2 * N + r.val) + 1 = 2 * N + xiShiftTwice (k + 1) i then 1 else 0) +
             (if 2 * (2 * N + r.val) = 2 * N + xiShiftTwice (k + 1) i + 1 then 1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          obtain ⟨_, hhi⟩ := hbounds i hi
          split_ifs <;> omega
        rw [hs1, zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hc1 : (2 * (2 * N + r.val) + 1 = 4 * N + xiShiftTwice (k + 1) i) ↔
            (2 * r.val + 1 = xiShiftTwice (k + 1) i) := by omega
        have hc2 : (2 * (2 * N + r.val) = 4 * N + xiShiftTwice (k + 1) i + 1) ↔
            (2 * r.val = xiShiftTwice (k + 1) i + 1) := by omega
        simp only [hc1, hc2]

/-! ### 3. Block-Tridiagonal Adjacency Matrix -/

private lemma hddmLinkVec_le_one (n : ℕ) (j : Fin (3 ^ n)) : hddmLinkVec n j ≤ 1 := by
  induction n with
  | zero => simp [hddmLinkVec_zero]
  | succ n ih =>
    let N := 3 ^ n
    have hpow : 3 ^ (n + 1) = 3 * N := by simp only [N]; ring
    by_cases hj1 : j.val < N
    · rw [hddmLinkVec_succ_left j hj1]; exact Nat.zero_le 1
    · by_cases hj2 : j.val < 2 * N
      · let r : Fin N := ⟨j.val - N, by omega⟩
        have hjeq : j = ⟨N + r.val, by dsimp [r]; omega⟩ := by ext; dsimp [r]; omega
        rw [hjeq, hddmLinkVec_succ_mid r]; exact ih r
      · let r : Fin N := ⟨j.val - 2 * N, by omega⟩
        have hjeq : j = ⟨2 * N + r.val, by dsimp [r]; omega⟩ := by ext; dsimp [r]; omega
        rw [hjeq, hddmLinkVec_succ_right r]; exact ih r

private lemma hddmLinkVec_eq_one_iff (n : ℕ) (j : Fin (3 ^ n)) :
    hddmLinkVec n j = 1 ↔
      ∀ k : Fin (3 ^ n), j < k → hddmScaledHeight n k.val < hddmScaledHeight n j.val := by
  induction n with
  | zero =>
    fin_cases j
    simp only [hddmLinkVec_zero, true_iff]
    intro k hk
    fin_cases k
    exact (lt_irrefl _ hk).elim
  | succ n ih =>
    let N := 3 ^ n
    have hpow : 3 ^ (n + 1) = 3 * N := by simp only [N]; ring
    by_cases hj1 : j.val < N
    · rw [hddmLinkVec_succ_left j hj1]
      simp only [zero_ne_one, false_iff, not_forall, not_lt]
      let c := hddmCenter n
      have hclt : c < N := hddmCenter_lt n
      refine ⟨⟨N + c, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), ?_⟩
      rw [hddmScaledHeight_left hj1, hddmScaledHeight_mid hclt, hddmScaledHeight_center]
      have hle := hddmScaledHeight_le_center n j.val
      omega
    · by_cases hj2 : j.val < 2 * N
      · let r : Fin N := ⟨j.val - N, by omega⟩
        have hjeq : j = ⟨N + r.val, by dsimp [r]; omega⟩ := by ext; dsimp [r]; omega
        rw [hjeq, hddmLinkVec_succ_mid r, ih r]
        constructor
        · intro hr k hk
          rw [Fin.lt_def] at hk
          dsimp at hk
          by_cases hk2 : k.val < 2 * N
          · let s : Fin N := ⟨k.val - N, by omega⟩
            have hkeq : k.val = N + s.val := by dsimp [s]; omega
            rw [hkeq, hddmScaledHeight_mid s.isLt, hddmScaledHeight_mid r.isLt]
            have hlt := hr s (Fin.lt_def.mpr (by dsimp [s]; omega))
            omega
          · let s : Fin N := ⟨k.val - 2 * N, by omega⟩
            have hkeq : k.val = 2 * N + s.val := by dsimp [s]; omega
            rw [hkeq, hddmScaledHeight_right s.isLt, hddmScaledHeight_mid r.isLt]
            have hle := hddmScaledHeight_le_center n s.val
            have hclt : hddmCenter n < N := hddmCenter_lt n
            omega
        · intro h s hs
          let k : Fin (3 ^ (n + 1)) := ⟨N + s.val, by have := s.isLt; omega⟩
          have hrs : r.val < s.val := Fin.lt_def.mp hs
          have hlt := h k (Fin.lt_def.mpr (by dsimp [k]; omega))
          dsimp [k] at hlt
          rw [hddmScaledHeight_mid s.isLt, hddmScaledHeight_mid r.isLt] at hlt
          omega
      · let r : Fin N := ⟨j.val - 2 * N, by omega⟩
        have hjeq : j = ⟨2 * N + r.val, by dsimp [r]; omega⟩ := by ext; dsimp [r]; omega
        rw [hjeq, hddmLinkVec_succ_right r, ih r]
        constructor
        · intro hr k hk
          rw [Fin.lt_def] at hk
          dsimp at hk
          let s : Fin N := ⟨k.val - 2 * N, by omega⟩
          have hkeq : k.val = 2 * N + s.val := by dsimp [s]; omega
          rw [hkeq, hddmScaledHeight_right s.isLt, hddmScaledHeight_right r.isLt]
          exact hr s (Fin.lt_def.mpr (by dsimp [s]; omega))
        · intro h s hs
          let k : Fin (3 ^ (n + 1)) := ⟨2 * N + s.val, by have := s.isLt; omega⟩
          have hrs : r.val < s.val := Fin.lt_def.mp hs
          have hlt := h k (Fin.lt_def.mpr (by dsimp [k]; omega))
          dsimp [k] at hlt
          rw [hddmScaledHeight_right s.isLt, hddmScaledHeight_right r.isLt] at hlt
          exact hlt

private lemma hddmAdj_block_diag (n a : ℕ) (ha : a < 3) (i j : Fin (3 ^ n)) :
    hddmAdjMatrix (n + 1) ⟨a * 3 ^ n + i.val, by
        have := i.isLt; have : a * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
        have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩
      ⟨a * 3 ^ n + j.val, by
        have := j.isLt; have : a * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
        have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩ =
      hddmAdjMatrix n i j := by
  let N := 3 ^ n
  have hshift : ∀ u : Fin N,
      hddmScaledHeight (n + 1) (a * N + u.val) =
        (if a = 1 then N else 0) + hddmScaledHeight n u.val := by
    intro u
    have ha012 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha012 with rfl | rfl | rfl
    · simp [N, hddmScaledHeight_left u.isLt]
    · simp [N, hddmScaledHeight_mid u.isLt]
    · simp [N, hddmScaledHeight_right u.isLt]
  simp only [hddmAdjMatrix_apply, hddmGraph_adj, horizVisible_iff]
  congr 1
  apply propext
  constructor
  · rintro ⟨hne, hvis⟩
    refine ⟨fun heq ↦ hne (by ext; dsimp; rw [heq]), fun k hk1 hk2 ↦ ?_⟩
    let k' : Fin (3 ^ (n + 1)) := ⟨a * N + k.val, by
      have := k.isLt; have : a * N ≤ 2 * N := Nat.mul_le_mul_right _ (by omega)
      have : 3 ^ (n + 1) = 3 * N := (by ring); omega⟩
    let i' : Fin (3 ^ (n + 1)) := ⟨a * 3 ^ n + i.val, by
      have := i.isLt; have : a * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
      have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩
    let j' : Fin (3 ^ (n + 1)) := ⟨a * 3 ^ n + j.val, by
      have := j.isLt; have : a * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
      have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩
    have hmin : (min i' j').val = a * N + (min i j).val := by
      rcases le_total i j with hij | hji
      · rw [min_eq_left hij, min_eq_left (Fin.le_def.mpr (by
          dsimp [i', j']; have := Fin.le_def.mp hij; omega))]
      · rw [min_eq_right hji, min_eq_right (Fin.le_def.mpr (by
          dsimp [i', j']; have := Fin.le_def.mp hji; omega))]
    have hmax : (max i' j').val = a * N + (max i j).val := by
      rcases le_total i j with hij | hji
      · rw [max_eq_right hij, max_eq_right (Fin.le_def.mpr (by
          dsimp [i', j']; have := Fin.le_def.mp hij; omega))]
      · rw [max_eq_left hji, max_eq_left (Fin.le_def.mpr (by
          dsimp [i', j']; have := Fin.le_def.mp hji; omega))]
    have hk1' : min i' j' < k' := by
      rw [Fin.lt_def, hmin]
      exact Nat.add_lt_add_left (Fin.lt_def.mp hk1) (a * N)
    have hk2' : k' < max i' j' := by
      rw [Fin.lt_def, hmax]
      exact Nat.add_lt_add_left (Fin.lt_def.mp hk2) (a * N)
    obtain ⟨h1, h2⟩ := hvis k' hk1' hk2'
    have hsk := hshift k
    have hsi := hshift i
    have hsj := hshift j
    dsimp [k', i', j', N] at h1 h2 hsk hsi hsj
    rw [hsk, hsi] at h1
    rw [hsk, hsj] at h2
    exact ⟨by omega, by omega⟩
  · rintro ⟨hne, hvis⟩
    refine ⟨fun heq ↦ hne (by ext; have := congrArg Fin.val heq; dsimp at this; omega),
      fun k' hk1' hk2' ↦ ?_⟩
    let i' : Fin (3 ^ (n + 1)) := ⟨a * N + i.val, by
      have := i.isLt; have : a * N ≤ 2 * N := Nat.mul_le_mul_right _ (by omega)
      have : 3 ^ (n + 1) = 3 * N := (by ring); omega⟩
    let j' : Fin (3 ^ (n + 1)) := ⟨a * N + j.val, by
      have := j.isLt; have : a * N ≤ 2 * N := Nat.mul_le_mul_right _ (by omega)
      have : 3 ^ (n + 1) = 3 * N := (by ring); omega⟩
    have hmin : (min i' j').val = a * N + (min i j).val := by
      rcases le_total i j with hij | hji
      · rw [min_eq_left hij, min_eq_left (Fin.le_def.mpr (by
          dsimp [i', j']; have := Fin.le_def.mp hij; omega))]
      · rw [min_eq_right hji, min_eq_right (Fin.le_def.mpr (by
          dsimp [i', j']; have := Fin.le_def.mp hji; omega))]
    have hmax : (max i' j').val = a * N + (max i j).val := by
      rcases le_total i j with hij | hji
      · rw [max_eq_right hij, max_eq_right (Fin.le_def.mpr (by
          dsimp [i', j']; have := Fin.le_def.mp hij; omega))]
      · rw [max_eq_left hji, max_eq_left (Fin.le_def.mpr (by
          dsimp [i', j']; have := Fin.le_def.mp hji; omega))]
    have hk1'' : (min i' j').val < k'.val := Fin.lt_def.mp hk1'
    have hk2'' : k'.val < (max i' j').val := Fin.lt_def.mp hk2'
    rw [hmin] at hk1''
    rw [hmax] at hk2''
    have hmaxlt : (max i j).val < N := (max i j).isLt
    have hk_gt : (min i j).val < k'.val - a * N := by omega
    have hk_lt : k'.val - a * N < (max i j).val := by omega
    let k : Fin N := ⟨k'.val - a * N, by omega⟩
    have hkeq : k'.val = a * N + k.val := by dsimp [k]; omega
    obtain ⟨h1, h2⟩ := hvis k (Fin.lt_def.mpr hk_gt) (Fin.lt_def.mpr hk_lt)
    have hsk := hshift k
    have hsi := hshift i
    have hsj := hshift j
    dsimp [N] at hsk hsi hsj
    rw [hkeq, hsk, hsi, hsj]
    exact ⟨by omega, by omega⟩

private lemma hddmAdj_block_sub1 (n : ℕ) (i j : Fin (3 ^ n)) :
    hddmAdjMatrix (n + 1) ⟨3 ^ n + i.val, by
        have := i.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩
      ⟨j.val, by have := j.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩ =
      hddmBlockC n i j := by
  let N := 3 ^ n
  have hpow : 3 ^ (n + 1) = 3 * N := by simp only [N]; ring
  set row : Fin (3 ^ (n + 1)) := ⟨N + i.val, by have := i.isLt; omega⟩
  set col : Fin (3 ^ (n + 1)) := ⟨j.val, by have := j.isLt; omega⟩
  have hcollt : col < row := Fin.lt_def.mpr (by dsimp [col, row]; have := j.isLt; omega)
  simp only [hddmAdjMatrix_apply, hddmGraph_adj, horizVisible_iff, min_eq_right (le_of_lt hcollt),
    max_eq_left (le_of_lt hcollt), ne_of_gt hcollt, ne_eq, not_false_eq_true, true_and,
    hddmBlockC_apply]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]
    have hiff : (∀ k : Fin (3 ^ (n + 1)), col < k → k < row →
        hddmScaledHeight (n + 1) k.val < hddmScaledHeight (n + 1) row.val ∧
        hddmScaledHeight (n + 1) k.val < hddmScaledHeight (n + 1) col.val) ↔
        hddmLinkVec n j = 1 := by
      rw [hddmLinkVec_eq_one_iff]
      constructor
      · intro hvis k hk
        let k' : Fin (3 ^ (n + 1)) := ⟨k.val, by have := k.isLt; omega⟩
        have hlt := (hvis k' (Fin.lt_def.mpr (by dsimp [k', col]; exact Fin.lt_def.mp hk))
          (Fin.lt_def.mpr (by dsimp [k', row]; have := k.isLt; omega))).2
        dsimp [k', col] at hlt
        rw [hddmScaledHeight_left k.isLt, hddmScaledHeight_left j.isLt] at hlt
        exact hlt
      · intro hv k' hk1 hk2
        rw [Fin.lt_def] at hk1 hk2
        dsimp [col, row] at hk1 hk2
        let k : Fin N := ⟨k'.val, by omega⟩
        have hlt := hv k (Fin.lt_def.mpr (by dsimp [k]; omega))
        dsimp [k] at hlt
        rw [hddmScaledHeight_left (by omega : k'.val < N), hddmScaledHeight_left j.isLt]
        dsimp [row, col]
        rw [hi0, hddmScaledHeight_mid (by omega : 0 < N)]
        have hclt : hddmCenter n < N := hddmCenter_lt n
        have hle := hddmScaledHeight_le_center n k'.val
        exact ⟨by omega, hlt⟩
    by_cases hv : hddmLinkVec n j = 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h (hiff.mpr hv)).elim), hv]
    · have hnot : ¬ ∀ k : Fin (3 ^ (n + 1)), col < k → k < row →
          hddmScaledHeight (n + 1) k.val < hddmScaledHeight (n + 1) row.val ∧
          hddmScaledHeight (n + 1) k.val < hddmScaledHeight (n + 1) col.val :=
        fun h ↦ hv (hiff.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
      have hle := hddmLinkVec_le_one n j
      omega
  · simp only [hi0, ↓reduceIte]
    have hnot : ¬ ∀ k : Fin (3 ^ (n + 1)), col < k → k < row →
        hddmScaledHeight (n + 1) k.val < hddmScaledHeight (n + 1) row.val ∧
        hddmScaledHeight (n + 1) k.val < hddmScaledHeight (n + 1) col.val := by
      intro hvis
      let kN : Fin (3 ^ (n + 1)) := ⟨N, by omega⟩
      have hlt := (hvis kN (Fin.lt_def.mpr (by dsimp [kN, col]; exact j.isLt))
        (Fin.lt_def.mpr (by dsimp [kN, row]; omega))).2
      dsimp [kN, col] at hlt
      have hN0 : N = N + 0 := by ring
      rw [hN0, hddmScaledHeight_mid (by omega : 0 < N), hddmScaledHeight_left j.isLt] at hlt
      have hle := hddmScaledHeight_le_center n j.val
      have hclt : hddmCenter n < N := hddmCenter_lt n
      omega
    exact ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)

private lemma hddmAdj_block_sub2 (n : ℕ) (i j : Fin (3 ^ n)) :
    hddmAdjMatrix (n + 1) ⟨2 * 3 ^ n + i.val, by
        have := i.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩
      ⟨3 ^ n + j.val, by
        have := j.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩ =
      hddmBlockB n i j := by
  let N := 3 ^ n
  have hpow : 3 ^ (n + 1) = 3 * N := by simp only [N]; ring
  set row : Fin (3 ^ (n + 1)) := ⟨2 * N + i.val, by have := i.isLt; omega⟩
  set col : Fin (3 ^ (n + 1)) := ⟨N + j.val, by have := j.isLt; omega⟩
  have hcollt : col < row := Fin.lt_def.mpr (by dsimp [col, row]; have := j.isLt; omega)
  simp only [hddmAdjMatrix_apply, hddmGraph_adj, horizVisible_iff, min_eq_right (le_of_lt hcollt),
    max_eq_left (le_of_lt hcollt), ne_of_gt hcollt, ne_eq, not_false_eq_true, true_and,
    hddmBlockB_apply]
  by_cases hjN : j.val + 1 = N
  · simp only [N, hjN, ↓reduceIte]
    let iref : Fin N := ⟨N - 1 - i.val, by omega⟩
    have hiff : (∀ k : Fin (3 ^ (n + 1)), col < k → k < row →
        hddmScaledHeight (n + 1) k.val < hddmScaledHeight (n + 1) row.val ∧
        hddmScaledHeight (n + 1) k.val < hddmScaledHeight (n + 1) col.val) ↔
        hddmLinkVec n iref = 1 := by
      rw [hddmLinkVec_eq_one_iff]
      constructor
      · intro hvis s hs
        rw [Fin.lt_def] at hs
        dsimp [iref] at hs
        let r := N - 1 - s.val
        have hrlt : r < i.val := by omega
        let k' : Fin (3 ^ (n + 1)) := ⟨2 * N + r, by omega⟩
        have hlt := (hvis k' (Fin.lt_def.mpr (by dsimp [k', col]; omega))
          (Fin.lt_def.mpr (by dsimp [k', row]; omega))).1
        dsimp [k', row] at hlt
        rw [hddmScaledHeight_right (by omega : r < N), hddmScaledHeight_right i.isLt] at hlt
        have hs_ref : hddmScaledHeight n r = hddmScaledHeight n s.val :=
          hddmScaledHeight_reflect s.isLt
        have hi_ref : hddmScaledHeight n i.val = hddmScaledHeight n iref.val :=
          (hddmScaledHeight_reflect i.isLt).symm
        rw [hs_ref, hi_ref] at hlt
        exact hlt
      · intro hv k' hk1 hk2
        rw [Fin.lt_def] at hk1 hk2
        dsimp [col, row] at hk1 hk2
        let r := k'.val - 2 * N
        have hrlt : r < i.val := by omega
        have hkeq : k'.val = 2 * N + r := by omega
        let s : Fin N := ⟨N - 1 - r, by omega⟩
        have hlt := hv s (Fin.lt_def.mpr (by dsimp [s, iref]; omega))
        dsimp [s, iref] at hlt
        rw [hddmScaledHeight_reflect (by omega : r < N),
          hddmScaledHeight_reflect i.isLt] at hlt
        dsimp [row, col]
        have hjval : j.val = N - 1 := by omega
        rw [hkeq, hjval, hddmScaledHeight_right (by omega : r < N), hddmScaledHeight_right i.isLt,
          hddmScaledHeight_mid (by omega : N - 1 < N)]
        have hclt : hddmCenter n < N := hddmCenter_lt n
        have hle := hddmScaledHeight_le_center n r
        exact ⟨hlt, by omega⟩
    by_cases hv : hddmLinkVec n iref = 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h (hiff.mpr hv)).elim)]
      simpa [iref, N] using hv.symm
    · have hnot : ¬ ∀ k : Fin (3 ^ (n + 1)), col < k → k < row →
          hddmScaledHeight (n + 1) k.val < hddmScaledHeight (n + 1) row.val ∧
          hddmScaledHeight (n + 1) k.val < hddmScaledHeight (n + 1) col.val :=
        fun h ↦ hv (hiff.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
      have hle := hddmLinkVec_le_one n iref
      simp only [iref, N] at hv hle
      omega
  · simp only [N, hjN, ↓reduceIte]
    have hnot : ¬ ∀ k : Fin (3 ^ (n + 1)), col < k → k < row →
        hddmScaledHeight (n + 1) k.val < hddmScaledHeight (n + 1) row.val ∧
        hddmScaledHeight (n + 1) k.val < hddmScaledHeight (n + 1) col.val := by
      intro hvis
      let kM : Fin (3 ^ (n + 1)) := ⟨N + (N - 1), by omega⟩
      have hlt := (hvis kM (Fin.lt_def.mpr (by dsimp [kM, col]; have := j.isLt; omega))
        (Fin.lt_def.mpr (by dsimp [kM, row]; omega))).1
      dsimp [kM, row] at hlt
      rw [hddmScaledHeight_mid (by omega : N - 1 < N), hddmScaledHeight_right i.isLt] at hlt
      have hle := hddmScaledHeight_le_center n i.val
      have hclt : hddmCenter n < N := hddmCenter_lt n
      omega
    exact ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)

private lemma hddmAdj_block_corner (n : ℕ) (i j : Fin (3 ^ n)) :
    hddmAdjMatrix (n + 1) ⟨2 * 3 ^ n + i.val, by
        have := i.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩
      ⟨j.val, by have := j.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩ = 0 := by
  let N := 3 ^ n
  have hpow : 3 ^ (n + 1) = 3 * N := by simp only [N]; ring
  set row : Fin (3 ^ (n + 1)) := ⟨2 * N + i.val, by have := i.isLt; omega⟩
  set col : Fin (3 ^ (n + 1)) := ⟨j.val, by have := j.isLt; omega⟩
  have hcollt : col < row := Fin.lt_def.mpr (by dsimp [col, row]; have := j.isLt; omega)
  simp only [hddmAdjMatrix_apply, hddmGraph_adj, horizVisible_iff, min_eq_right (le_of_lt hcollt),
    max_eq_left (le_of_lt hcollt), ne_of_gt hcollt, ne_eq, not_false_eq_true, true_and]
  have hnot : ¬ ∀ k : Fin (3 ^ (n + 1)), col < k → k < row →
      hddmScaledHeight (n + 1) k.val < hddmScaledHeight (n + 1) row.val ∧
      hddmScaledHeight (n + 1) k.val < hddmScaledHeight (n + 1) col.val := by
    intro hvis
    let c := hddmCenter n
    have hclt : c < N := hddmCenter_lt n
    let kc : Fin (3 ^ (n + 1)) := ⟨N + c, by omega⟩
    have hlt := (hvis kc (Fin.lt_def.mpr (by dsimp [kc, col]; have := j.isLt; omega))
      (Fin.lt_def.mpr (by dsimp [kc, row]; omega))).2
    dsimp [kc, col] at hlt
    rw [hddmScaledHeight_mid hclt, hddmScaledHeight_center, hddmScaledHeight_left j.isLt] at hlt
    have hle := hddmScaledHeight_le_center n j.val
    omega
  exact ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)

private lemma hddmAdjMatrix_symm (n : ℕ) (x y : Fin (3 ^ n)) :
    hddmAdjMatrix n x y = hddmAdjMatrix n y x := by
  have hiff : (hddmGraph n).Adj x y ↔ (hddmGraph n).Adj y x :=
    ⟨fun h ↦ (hddmGraph n).symm.symm x y h, fun h ↦ (hddmGraph n).symm.symm y x h⟩
  simp only [hddmAdjMatrix_apply, hiff]

/-- Block-tridiagonal structure of $A^{(n+1)}$: for block indices $a, b \in \mathrm{Fin}\,3$ and
within-block indices $i, j \in \mathrm{Fin}(3^n)$, the $(a, b)$ block of $A^{(n+1)}$ equals
$A^{(n)}$ on the diagonal, $C^{(n)}$ and $(C^{(n)})^{\mathsf{T}}$ on the upper-left
sub/superdiagonal, $B^{(n)}$ and $(B^{(n)})^{\mathsf{T}}$ on the lower-right sub/superdiagonal,
and $0$ in the corners. -/
theorem hddmAdjMatrix_succ_apply (n : ℕ) (a b : Fin 3) (i j : Fin (3 ^ n)) :
    hddmAdjMatrix (n + 1)
        ⟨a.val * 3 ^ n + i.val, by
          have := a.isLt; have := i.isLt
          have : a.val * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
          have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩
        ⟨b.val * 3 ^ n + j.val, by
          have := b.isLt; have := j.isLt
          have : b.val * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
          have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩ =
      match a.val, b.val with
      | 0, 0 => hddmAdjMatrix n i j
      | 1, 1 => hddmAdjMatrix n i j
      | 2, 2 => hddmAdjMatrix n i j
      | 1, 0 => hddmBlockC n i j
      | 0, 1 => (hddmBlockC n).transpose i j
      | 2, 1 => hddmBlockB n i j
      | 1, 2 => (hddmBlockB n).transpose i j
      | _, _ => 0 := by
  fin_cases a <;> fin_cases b
  · exact hddmAdj_block_diag n 0 (by decide) i j
  · simp only [Matrix.transpose_apply, zero_mul, one_mul, zero_add]
    rw [hddmAdjMatrix_symm]
    exact hddmAdj_block_sub1 n j i
  · simp only [zero_mul, zero_add]
    rw [hddmAdjMatrix_symm]
    exact hddmAdj_block_corner n j i
  · simp only [zero_mul, one_mul, zero_add]
    exact hddmAdj_block_sub1 n i j
  · exact hddmAdj_block_diag n 1 (by decide) i j
  · simp only [Matrix.transpose_apply, one_mul]
    rw [hddmAdjMatrix_symm]
    exact hddmAdj_block_sub2 n j i
  · simp only [zero_mul, zero_add]
    exact hddmAdj_block_corner n i j
  · simp only [one_mul]
    exact hddmAdj_block_sub2 n i j
  · exact hddmAdj_block_diag n 2 (by decide) i j

/-- Explicit $3 \times 3$ unit-cell adjacency matrix $A^{(1)}$. -/
theorem hddmAdjMatrix_one :
    hddmAdjMatrix 1 = !![0, 1, 0; 1, 0, 1; 0, 1, 0] := by
  ext i j
  simp only [hddmAdjMatrix_apply, hddmGraph_adj, horizVisible_iff, hddmScaledHeight_def,
    ternaryDigit_def, Finset.sum_range_one]
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit $3 \times 3$ anti-diagonal exchange matrix $J^{(1)}$. -/
theorem exchangeMatrix_three :
    exchangeMatrix 3 = !![0, 0, 1; 0, 1, 0; 1, 0, 0] := by
  ext i j
  rw [exchangeMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit $3 \times 3$ coupling matrix $C^{(1)}$. -/
theorem hddmBlockC_one :
    hddmBlockC 1 = !![0, 1, 1; 0, 0, 0; 0, 0, 0] := by
  ext i j
  rw [hddmBlockC_apply]
  fin_cases i <;> fin_cases j <;> simp [hddmLinkVec_one]

/-- Explicit $3 \times 3$ transposed coupling matrix $(C^{(1)})^{\mathsf{T}}$. -/
theorem hddmBlockC_one_transpose :
    (hddmBlockC 1).transpose = !![0, 0, 0; 1, 0, 0; 1, 0, 0] := by
  ext i j
  rw [Matrix.transpose_apply, hddmBlockC_apply]
  fin_cases i <;> fin_cases j <;> simp [hddmLinkVec_one]

/-- Explicit $3 \times 3$ coupling matrix $B^{(1)} = J^{(1)} (C^{(1)})^{\mathsf{T}} J^{(1)}$. -/
theorem hddmBlockB_one :
    hddmBlockB 1 = !![0, 0, 1; 0, 0, 1; 0, 0, 0] := by
  ext i j
  rw [hddmBlockB_apply]
  fin_cases i <;> fin_cases j <;> simp [hddmLinkVec_one]

/-- Explicit $3 \times 3$ matrix $(B^{(1)})^{\mathsf{T}} = J^{(1)} C^{(1)} J^{(1)}$. -/
theorem hddmBlockB_one_transpose :
    (hddmBlockB 1).transpose = !![0, 0, 0; 0, 0, 0; 1, 1, 0] := by
  ext i j
  rw [Matrix.transpose_apply, hddmBlockB_apply]
  fin_cases i <;> fin_cases j <;> simp [hddmLinkVec_one]

/-- Explicit $9 \times 9$ adjacency matrix $A^{(2)}$ of generation $2$. -/
theorem hddmAdjMatrix_two :
    hddmAdjMatrix 2 =
      !![0, 1, 0, 0, 0, 0, 0, 0, 0;
         1, 0, 1, 1, 0, 0, 0, 0, 0;
         0, 1, 0, 1, 0, 0, 0, 0, 0;
         0, 1, 1, 0, 1, 0, 0, 0, 0;
         0, 0, 0, 1, 0, 1, 0, 0, 0;
         0, 0, 0, 0, 1, 0, 1, 1, 0;
         0, 0, 0, 0, 0, 1, 0, 1, 0;
         0, 0, 0, 0, 0, 1, 1, 0, 1;
         0, 0, 0, 0, 0, 0, 0, 1, 0] := by
  ext i j
  rw [show i = ⟨(i.val / 3) * 3 ^ 1 + i.val % 3, by omega⟩ from Fin.ext (by simp; omega),
    show j = ⟨(j.val / 3) * 3 ^ 1 + j.val % 3, by omega⟩ from Fin.ext (by simp; omega),
    hddmAdjMatrix_succ_apply 1 ⟨i.val / 3, by omega⟩ ⟨j.val / 3, by omega⟩
      ⟨i.val % 3, by omega⟩ ⟨j.val % 3, by omega⟩]
  fin_cases i <;> fin_cases j <;>
    simp only [hddmAdjMatrix_one, hddmBlockC_one, hddmBlockB_one] <;>
    decide

/-! ### 4. Hermitian Symmetry and Cauchy Eigenvalue Interlacing -/

/-- The real-valued $3^n \times 3^n$ adjacency matrix $A^{(n)}$ of `hddmGraph n`. -/
def hddmRealAdjMatrix (n : ℕ) : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℝ :=
  (hddmAdjMatrix n).map Nat.cast

/-- Definitional unfolding of `hddmRealAdjMatrix`. -/
theorem hddmRealAdjMatrix_def (n : ℕ) :
    hddmRealAdjMatrix n = (hddmAdjMatrix n).map Nat.cast := by rfl

@[simp] theorem hddmRealAdjMatrix_apply (n : ℕ) (i j : Fin (3 ^ n)) :
    hddmRealAdjMatrix n i j = (hddmAdjMatrix n i j : ℝ) := by rfl

/-- The real adjacency matrix `hddmRealAdjMatrix n` is Hermitian (symmetric) for every $n$. -/
theorem hddmRealAdjMatrix_isHermitian (n : ℕ) : (hddmRealAdjMatrix n).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, hddmRealAdjMatrix_apply,
    hddmAdjMatrix_symm]

/-- Canonical embedding of generation $n$ into the left diagonal block $\{0, \dots, 3^n - 1\}$ of
generation $n + 1$. -/
def hddmLeftEmbed (n : ℕ) : Fin (3 ^ n) ↪ Fin (3 ^ (n + 1)) where
  toFun i := ⟨i.val, by have := i.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩
  inj' _ _ h := by
    dsimp only at h
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

@[simp] theorem hddmLeftEmbed_apply (n : ℕ) (i : Fin (3 ^ n)) :
    (hddmLeftEmbed n i).val = i.val := by rfl

/-- Canonical embedding of generation $n$ into the middle diagonal block
$\{3^n, \dots, 2 \cdot 3^n - 1\}$ of generation $n + 1$. -/
def hddmMidEmbed (n : ℕ) : Fin (3 ^ n) ↪ Fin (3 ^ (n + 1)) where
  toFun i :=
    ⟨3 ^ n + i.val, by have := i.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩
  inj' _ _ h := by
    dsimp only at h
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

@[simp] theorem hddmMidEmbed_apply (n : ℕ) (i : Fin (3 ^ n)) :
    (hddmMidEmbed n i).val = 3 ^ n + i.val := by rfl

/-- Canonical embedding of generation $n$ into the right diagonal block
$\{2 \cdot 3^n, \dots, 3^{n+1} - 1\}$ of generation $n + 1$. -/
def hddmRightEmbed (n : ℕ) : Fin (3 ^ n) ↪ Fin (3 ^ (n + 1)) where
  toFun i :=
    ⟨2 * 3 ^ n + i.val, by have := i.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩
  inj' _ _ h := by
    dsimp only at h
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

@[simp] theorem hddmRightEmbed_apply (n : ℕ) (i : Fin (3 ^ n)) :
    (hddmRightEmbed n i).val = 2 * 3 ^ n + i.val := by rfl

/-- The principal submatrix of `hddmRealAdjMatrix (n + 1)` on the left block equals
`hddmRealAdjMatrix n`. -/
theorem hddmRealAdjMatrix_submatrix_left (n : ℕ) :
    (hddmRealAdjMatrix (n + 1)).submatrix (hddmLeftEmbed n) (hddmLeftEmbed n) =
      hddmRealAdjMatrix n := by
  ext i j
  simp only [Matrix.submatrix_apply, hddmRealAdjMatrix_apply]
  have hidx1 : hddmLeftEmbed n i = ⟨0 * 3 ^ n + i.val, by
      have := i.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩ :=
    Fin.ext (by simp)
  have hidx2 : hddmLeftEmbed n j = ⟨0 * 3 ^ n + j.val, by
      have := j.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩ :=
    Fin.ext (by simp)
  rw [hidx1, hidx2]
  exact congrArg Nat.cast (hddmAdj_block_diag n 0 (by decide) i j)

/-- The principal submatrix of `hddmRealAdjMatrix (n + 1)` on the middle block equals
`hddmRealAdjMatrix n`. -/
theorem hddmRealAdjMatrix_submatrix_mid (n : ℕ) :
    (hddmRealAdjMatrix (n + 1)).submatrix (hddmMidEmbed n) (hddmMidEmbed n) =
      hddmRealAdjMatrix n := by
  ext i j
  simp only [Matrix.submatrix_apply, hddmRealAdjMatrix_apply]
  have hidx1 : hddmMidEmbed n i = ⟨1 * 3 ^ n + i.val, by
      have := i.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩ :=
    Fin.ext (by simp)
  have hidx2 : hddmMidEmbed n j = ⟨1 * 3 ^ n + j.val, by
      have := j.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩ :=
    Fin.ext (by simp)
  rw [hidx1, hidx2]
  exact congrArg Nat.cast (hddmAdj_block_diag n 1 (by decide) i j)

/-- The principal submatrix of `hddmRealAdjMatrix (n + 1)` on the right block equals
`hddmRealAdjMatrix n`. -/
theorem hddmRealAdjMatrix_submatrix_right (n : ℕ) :
    (hddmRealAdjMatrix (n + 1)).submatrix (hddmRightEmbed n) (hddmRightEmbed n) =
      hddmRealAdjMatrix n := by
  ext i j
  simp only [Matrix.submatrix_apply, hddmRealAdjMatrix_apply]
  have hidx1 : hddmRightEmbed n i = ⟨2 * 3 ^ n + i.val, by
      have := i.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩ :=
    Fin.ext (by simp)
  have hidx2 : hddmRightEmbed n j = ⟨2 * 3 ^ n + j.val, by
      have := j.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩ :=
    Fin.ext (by simp)
  rw [hidx1, hidx2]
  exact congrArg Nat.cast (hddmAdj_block_diag n 2 (by decide) i j)

private lemma eigenvalues₀_congr {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A = B) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst hAB
  rfl

/-- Upper Cauchy eigenvalue interlacing bound between generations $n$ and $n + 1$: the $i$-th
largest eigenvalue of $A^{(n)}$ is bounded above by the $i$-th largest eigenvalue of $A^{(n+1)}$. -/
theorem hddmRealAdjMatrix_eigenvalues₀_le_succ (n : ℕ) (i : Fin (3 ^ n)) :
    (hddmRealAdjMatrix_isHermitian n).eigenvalues₀ (Fin.cast (Fintype.card_fin (3 ^ n)).symm i) ≤
      (hddmRealAdjMatrix_isHermitian (n + 1)).eigenvalues₀
        (Fin.cast (Fintype.card_fin (3 ^ (n + 1))).symm
          ⟨i.val, by have := i.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩) := by
  let ic := Fin.cast (Fintype.card_fin (3 ^ n)).symm i
  have hsub := (hddmRealAdjMatrix_isHermitian (n + 1)).eigenvalues₀_submatrix_le
    (hddmLeftEmbed n) ic
  have hcongr := congrFun
    (eigenvalues₀_congr ((hddmRealAdjMatrix_isHermitian (n + 1)).submatrix (hddmLeftEmbed n))
      (hddmRealAdjMatrix_isHermitian n) (hddmRealAdjMatrix_submatrix_left n)) ic
  rw [hcongr] at hsub
  refine hsub.trans_eq ?_
  congr 1

/-- Lower Cauchy eigenvalue interlacing bound between generations $n$ and $n + 1$: the
$(2 \cdot 3^n + i)$-th largest eigenvalue of $A^{(n+1)}$ is bounded above by the $i$-th largest
eigenvalue of $A^{(n)}$. -/
theorem hddmRealAdjMatrix_succ_eigenvalues₀_le (n : ℕ) (i : Fin (3 ^ n)) :
    (hddmRealAdjMatrix_isHermitian (n + 1)).eigenvalues₀
        (Fin.cast (Fintype.card_fin (3 ^ (n + 1))).symm
          ⟨2 * 3 ^ n + i.val, by
            have := i.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩) ≤
      (hddmRealAdjMatrix_isHermitian n).eigenvalues₀
        (Fin.cast (Fintype.card_fin (3 ^ n)).symm i) := by
  let ic := Fin.cast (Fintype.card_fin (3 ^ n)).symm i
  have hsub := (hddmRealAdjMatrix_isHermitian (n + 1)).eigenvalues₀_le_eigenvalues₀_submatrix
    (hddmLeftEmbed n) ic
  have hcongr := congrFun
    (eigenvalues₀_congr ((hddmRealAdjMatrix_isHermitian (n + 1)).submatrix (hddmLeftEmbed n))
      (hddmRealAdjMatrix_isHermitian n) (hddmRealAdjMatrix_submatrix_left n)) ic
  rw [hcongr] at hsub
  refine le_of_eq_of_le ?_ hsub
  congr 1
  ext
  simp only [Fintype.card_fin, Fin.val_cast, Fin.val_addNat, ic]
  have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring)
  omega

/-- Two-sided Cauchy eigenvalue interlacing between generations $n$ and $n + 1$ of the HDDM:
$$\lambda_{2 \cdot 3^n + i}\!\left(A^{(n+1)}\right) \le \lambda_i\!\left(A^{(n)}\right)
  \le \lambda_i\!\left(A^{(n+1)}\right) \qquad (0 \le i < 3^n).$$ -/
theorem hddmRealAdjMatrix_eigenvalues₀_interlace (n : ℕ) (i : Fin (3 ^ n)) :
    (hddmRealAdjMatrix_isHermitian (n + 1)).eigenvalues₀
        (Fin.cast (Fintype.card_fin (3 ^ (n + 1))).symm
          ⟨2 * 3 ^ n + i.val, by
            have := i.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩) ≤
      (hddmRealAdjMatrix_isHermitian n).eigenvalues₀
        (Fin.cast (Fintype.card_fin (3 ^ n)).symm i) ∧
    (hddmRealAdjMatrix_isHermitian n).eigenvalues₀
        (Fin.cast (Fintype.card_fin (3 ^ n)).symm i) ≤
      (hddmRealAdjMatrix_isHermitian (n + 1)).eigenvalues₀
        (Fin.cast (Fintype.card_fin (3 ^ (n + 1))).symm
          ⟨i.val, by have := i.isLt; have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega⟩) :=
  ⟨hddmRealAdjMatrix_succ_eigenvalues₀_le n i, hddmRealAdjMatrix_eigenvalues₀_le_succ n i⟩

end Papers.arxiv_2202_05125

end
