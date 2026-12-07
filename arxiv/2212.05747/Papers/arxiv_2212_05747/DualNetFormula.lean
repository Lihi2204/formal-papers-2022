module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Pillichshammer, "Optimal periodic
   $L_2$-discrepancy and diaphony bounds for higher order digital sequences",
   arXiv:2212.05747 (v1), https://arxiv.org/abs/2212.05747. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05747.DigitalSequence
public import Papers.arxiv_2212_05747.WalshSeries

import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Digital-Net Discrepancy Formulas, Bit Positions, and Dual-Net Level Sets

This module proves the exact dual-net Walsh-series formulas for the squared periodic
$L_2$-discrepancy of binary digital nets and digitally shifted digital nets, defines the
descending binary bit positions `nthBitPos` and multi-index weight `muWeight`, establishes the
uniform order-$\beta$ Dick-weight lower bound on nonzero dual-net elements for higher-order
digital sequences, and constructs the finite dual-net level sets.

## Main declarations

- `Papers.arxiv_2212_05747.digitalNetPoint_isDyadicRational`,
  `digitalSeqPoint_isDyadicRational`, `sum_walsh2Multi_digitalNetPoint`: dyadic rationality
  and real-valued Walsh character orthogonality for binary digital nets.
- `periodicL2Discrepancy_sq_shiftedDigitalNet`, `periodicL2Discrepancy_sq_digitalNet`:
  exact dual-net Walsh expansions for digitally shifted and unshifted binary digital nets.
- `nthBitPos`, `dickWeight_two_eq_sum_nthBitPos`, `muWeight`, `muWeight_eq_dickWeightMulti_one`:
  descending 1-indexed binary bit positions, Dick weight decomposition, and $\mu$-weight.
- `dickWeightMulti_gt_of_inDualNet`, `muWeight_gt_of_inDualNet`: uniform order-$\beta$
  Dick-weight lower bound on nonzero dual-net vectors.
- `dualNetNz`, `dualPairSet`, `dualNetLevel`, `dualPartnerLevel`, `dualPairLevel`:
  dual-net subsets and finite $\mu$-weight level sets.

## Source correspondence

- `main.tex` (`arXiv:2212.05747v1`, Section 3, lines 291--498):
  - Lemma 12 (`main.tex:380–393`): `periodicL2Discrepancy_sq_digitalNet`,
    `periodicL2Discrepancy_sq_shiftedDigitalNet`.
  - Proof of Theorem 9 (paper Theorem 2, `main.tex:474–495`): `muWeight`,
    `dickWeightMulti_gt_of_inDualNet`, `muWeight_gt_of_inDualNet`, `dualNetNz`, `dualPairSet`,
    `dualPairLevel`.

-/

public section

open scoped BigOperators Matrix
open MeasureTheory Set

namespace Papers.arxiv_2212_05747

/-! ### 1. Digital-Net and Digitally-Shifted-Net Discrepancy Formulas -/

/-- Every coordinate of a binary digital net point is a dyadic rational in `[0, 1)`. -/
theorem digitalNetPoint_isDyadicRational {p m d : ℕ} (C : DigitalNet p m d) (n : ℕ) (j : Fin d) :
    IsDyadicRational (digitalNetPoint C n j) :=
  (isDyadicRational_def _).mpr ⟨mem_unitCube.mp (digitalNetPoint_mem_unitCube C n) j, p,
    fun _ ha ↦ realDigit_digitalNetPoint_of_le C n j ha⟩

/-- Every coordinate of a binary digital sequence point is a dyadic rational in `[0, 1)`. -/
theorem digitalSeqPoint_isDyadicRational {d : ℕ} (C : DigitalSeqMatrix d) (n : ℕ) (j : Fin d) :
    IsDyadicRational (digitalSeqPoint C n j) := by
  obtain ⟨M, hM⟩ := digitalSeqPoint_exists_digits_zero C n
  exact (isDyadicRational_def _).mpr ⟨mem_unitCube.mp (digitalSeqPoint_mem_unitCube C n) j, M,
    fun a ha ↦ hM j a ha⟩

/-- Real-valued character property of a binary digital net over $\mathbb{Z}_2$. -/
theorem sum_walsh2Multi_digitalNetPoint {p m d : ℕ} (C : DigitalNet p m d) (k : Fin d → ℕ) :
    ∑ n : Fin (2 ^ m), walsh2Multi k (digitalNetPoint C n.1) =
      if inDualNet C k then (2 : ℝ) ^ m else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ walsh2Multi k (digitalNetPoint C n))]
  have hre : (∑ n ∈ Finset.range (2 ^ m),
      QMC.walshMulti 2 k (digitalNetPoint C n)).re =
      ∑ n ∈ Finset.range (2 ^ m), walsh2Multi k (digitalNetPoint C n) := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [walshMulti_two_eq_ofReal, Complex.ofReal_re]
  rw [← hre]
  by_cases hk : inDualNet C k
  · rw [sum_walshMulti_digitalNetPoint_of_mem C hk,
      ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    rw [← Complex.ofReal_natCast, Complex.ofReal_re]
    norm_cast
  · rw [sum_walshMulti_digitalNetPoint_of_not_mem C hk,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk, Complex.zero_re]

/-- Exact Walsh-series formula for the squared periodic $L_2$-discrepancy of a digitally shifted
binary digital net over $\mathbb{Z}_2$ (Lemma 12, `main.tex:380–393`). Following the paper's
definition (`main.tex:313–316, 380–381`), $\boldsymbol{\sigma} \in [0, 1)^d$ is restricted to
vectors with dyadic-rational components (`∀ j, IsDyadicRational (σ j)`). -/
theorem periodicL2Discrepancy_sq_shiftedDigitalNet {p m d : ℕ} (C : DigitalNet p m d)
    {σ : Fin d → ℝ} (hσ : ∀ j, IsDyadicRational (σ j)) :
    (periodicL2Discrepancy (fun n : Fin (2 ^ m) ↦ dyadicAddVec (digitalNetPoint C n.1) σ)) ^ 2 =
      (1 / (3 : ℝ) ^ d) *
        ∑' q : {q : (Fin d → ℕ) × (Fin d → ℕ) //
            (q.1 ≠ 0 ∧ inDualNet C q.1) ∧ (q.2 ≠ 0 ∧ inDualNet C q.2)},
          rhoMulti q.1.1 q.1.2 * walsh2Multi q.1.1 σ * walsh2Multi q.1.2 σ := by
  let P : Fin (2 ^ m) → Fin d → ℝ := fun n ↦ dyadicAddVec (digitalNetPoint C n.1) σ
  have hP : ∀ n, P n ∈ unitCube d := fun n ↦
    mem_unitCube.mpr fun j ↦ by
      dsimp only [P]
      rw [dyadicAddVec_apply]
      exact ((isDyadicRational_def _).mp
        (dyadicAdd_isDyadicRational (digitalNetPoint_isDyadicRational C n.1 j) (hσ j))).1
  have hwal (k : Fin d → ℕ) :
      ∑ n : Fin (2 ^ m), walsh2Multi k (P n) =
        if inDualNet C k then (2 : ℝ) ^ m * walsh2Multi k σ else 0 := by
    have hmul : ∀ n : Fin (2 ^ m),
        walsh2Multi k (P n) = walsh2Multi k (digitalNetPoint C n.1) * walsh2Multi k σ := fun n ↦
      walsh2Multi_dyadicAdd k (digitalNetPoint_isDyadicRational C n.1) hσ
    simp_rw [hmul, ← Finset.sum_mul, sum_walsh2Multi_digitalNetPoint]
    by_cases hk : inDualNet C k <;> simp [hk]
  rw [periodicL2Discrepancy_sq_eq_tsum_walsh2 hP]
  let f : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun q ↦
    rhoMulti q.1 q.2 * (∑ n : Fin (2 ^ m), walsh2Multi q.1 (P n)) *
      (∑ n : Fin (2 ^ m), walsh2Multi q.2 (P n))
  have hterm (q : (Fin d → ℕ) × (Fin d → ℕ)) :
      f q = if inDualNet C q.1 ∧ inDualNet C q.2 then
        ((2 : ℝ) ^ m) ^ 2 * (rhoMulti q.1 q.2 * walsh2Multi q.1 σ * walsh2Multi q.2 σ) else 0 := by
    simp only [f, hwal]
    by_cases h1 : inDualNet C q.1 <;> by_cases h2 : inDualNet C q.2 <;>
      simp [h1, h2]; ring
  have htsum_eq :
      ∑' q : {q : (Fin d → ℕ) × (Fin d → ℕ) // q.1 ≠ 0 ∧ q.2 ≠ 0}, f q.1 =
        ∑' q : {q : (Fin d → ℕ) × (Fin d → ℕ) //
            (q.1 ≠ 0 ∧ inDualNet C q.1) ∧ (q.2 ≠ 0 ∧ inDualNet C q.2)},
          ((2 : ℝ) ^ m) ^ 2 *
            (rhoMulti q.1.1 q.1.2 * walsh2Multi q.1.1 σ * walsh2Multi q.1.2 σ) := by
    let S₁ : Set ((Fin d → ℕ) × (Fin d → ℕ)) := {q | q.1 ≠ 0 ∧ q.2 ≠ 0}
    let S₂ : Set ((Fin d → ℕ) × (Fin d → ℕ)) :=
      {q | (q.1 ≠ 0 ∧ inDualNet C q.1) ∧ (q.2 ≠ 0 ∧ inDualNet C q.2)}
    have hsub : S₂ ⊆ S₁ := fun _ h ↦ ⟨h.1.1, h.2.1⟩
    have hzero : ∀ q ∈ S₁, q ∉ S₂ → f q = 0 := fun q hq1 hq2 ↦ by
      rw [hterm]
      have hnot : ¬ (inDualNet C q.1 ∧ inDualNet C q.2) := fun h ↦
        hq2 ⟨⟨hq1.1, h.1⟩, ⟨hq1.2, h.2⟩⟩
      simp [hnot]
    have h1 : ∑' q : S₁, f q.1 = ∑' q : S₂, f q.1 := by
      have hsupp : Function.support (S₁.indicator f) ⊆ S₂ := by
        intro q hq
        by_contra hq2
        apply hq
        by_cases hq1 : q ∈ S₁
        · simp [Set.indicator_of_mem hq1, hzero q hq1 hq2]
        · simp [Set.indicator_of_notMem hq1]
      rw [tsum_subtype S₁ f, ← tsum_subtype_eq_of_support_subset hsupp]
      refine tsum_congr fun q ↦ ?_
      simp [Set.indicator_of_mem (hsub q.2)]
    change ∑' q : S₁, f q.1 = ∑' q : S₂, _
    rw [h1]
    refine tsum_congr fun q ↦ ?_
    rw [hterm q.1, ite_eq_left_iff.mpr fun h ↦ absurd ⟨q.2.1.2, q.2.2.2⟩ h]
  have h2pos : ((2 : ℝ) ^ m) ^ 2 ≠ 0 := by positivity
  have hcast : (((2 ^ m : ℕ) : ℝ) ^ 2) = ((2 : ℝ) ^ m) ^ 2 := by push_cast; rfl
  change (1 / ((3 : ℝ) ^ d * ((2 ^ m : ℕ) : ℝ) ^ 2)) *
      (∑' q : {q : (Fin d → ℕ) × (Fin d → ℕ) // q.1 ≠ 0 ∧ q.2 ≠ 0}, f q.1) = _
  rw [hcast, htsum_eq, tsum_mul_left]
  field_simp [h2pos]

/-- Exact Walsh-series formula for the squared periodic $L_2$-discrepancy of an unshifted binary
digital net over $\mathbb{Z}_2$. -/
theorem periodicL2Discrepancy_sq_digitalNet {p m d : ℕ} (C : DigitalNet p m d) :
    (periodicL2Discrepancy (fun n : Fin (2 ^ m) ↦ digitalNetPoint C n.1)) ^ 2 =
      (1 / (3 : ℝ) ^ d) *
        ∑' q : {q : (Fin d → ℕ) × (Fin d → ℕ) //
            (q.1 ≠ 0 ∧ inDualNet C q.1) ∧ (q.2 ≠ 0 ∧ inDualNet C q.2)},
          rhoMulti q.1.1 q.1.2 := by
  have h0 : ∀ j : Fin d, IsDyadicRational ((0 : Fin d → ℝ) j) := fun _ ↦ isDyadicRational_zero
  have hshift := periodicL2Discrepancy_sq_shiftedDigitalNet C h0
  have hpt : (fun n : Fin (2 ^ m) ↦ dyadicAddVec (digitalNetPoint C n.1) 0) =
      fun n : Fin (2 ^ m) ↦ digitalNetPoint C n.1 := by
    ext n j
    rw [dyadicAddVec_apply, Pi.zero_apply]
    have hx := digitalNetPoint_isDyadicRational C n.1 j
    rcases (isDyadicRational_def _).mp hx with ⟨_, Mx, hMx⟩
    have hx_eq : digitalNetPoint C n.1 j =
        ∑ r ∈ Finset.range Mx,
          (QMC.realDigit 2 (digitalNetPoint C n.1 j) r : ℝ) / (2 : ℝ) ^ (r + 1) := by
      conv_lhs => rw [digitalNetPoint_def]
      have hsum_eq : ∑ r : Fin p,
          (((C j *ᵥ fun c : Fin m ↦ (QMC.digit 2 n.1 c.1 : ZMod 2)) r).val : ℝ) /
            (2 : ℝ) ^ (r.1 + 1) =
          ∑ r ∈ Finset.range (max p Mx),
            (QMC.realDigit 2 (digitalNetPoint C n.1 j) r : ℝ) / (2 : ℝ) ^ (r + 1) := by
        rw [← Finset.sum_subset (Finset.range_mono (le_max_left p Mx)) fun r _ hr ↦ by
            rw [Finset.mem_range, not_lt] at hr
            rw [realDigit_digitalNetPoint_of_le C n.1 j hr]; simp,
          ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [realDigit_digitalNetPoint_lt C n.1 j r.2]
      rw [hsum_eq]
      symm
      exact Finset.sum_subset (Finset.range_mono (le_max_right p Mx)) fun r _ hr ↦ by
        rw [Finset.mem_range, not_lt] at hr
        simp [hMx r hr]
    rw [dyadicAdd_def, tsum_eq_sum (s := Finset.range Mx) fun r hr ↦ by
      rw [Finset.mem_range, not_lt] at hr
      rw [hMx r hr, QMC.realDigit_zero]; simp]
    conv_rhs => rw [hx_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [QMC.realDigit_zero, add_zero, Nat.mod_eq_of_lt (QMC.realDigit_lt (by norm_num) _ r)]
  rw [hpt] at hshift
  rw [hshift]
  congr 1
  refine tsum_congr fun q ↦ ?_
  have hwal0 (k : Fin d → ℕ) : walsh2Multi k (0 : Fin d → ℝ) = 1 := by
    simp [walsh2Multi_def, walsh2_eq_neg_one_pow, QMC.realDigit_zero]
  rw [hwal0, hwal0, mul_one, mul_one]

/-! ### 2. Bit Positions, $\mu$-Weight, and Order-$\beta$ Dual-Net Lower Bounds -/

/-- The `(r + 1)`-st largest 1-indexed binary bit position of `k` (`0` if `k` has at most `r`
nonzero binary digits): `nthBitPos k 0 = topBit1 k`, `nthBitPos k 1 = secondBit1 k`, etc. -/
def nthBitPos : ℕ → ℕ → ℕ
  | k, 0 => topBit1 k
  | k, r + 1 => nthBitPos (topRem k) r

@[simp] theorem nthBitPos_zero_right (k : ℕ) : nthBitPos k 0 = topBit1 k := by
  simp [nthBitPos]

@[simp] theorem nthBitPos_succ_right (k r : ℕ) :
    nthBitPos k (r + 1) = nthBitPos (topRem k) r := by
  simp [nthBitPos]

@[simp] theorem nthBitPos_zero_left (r : ℕ) : nthBitPos 0 r = 0 := by
  induction r with
  | zero => simp [topBit1_def]
  | succ r ih =>
    have hrem : topRem 0 = 0 := by simp [topRem_def]
    rw [nthBitPos_succ_right, hrem, ih]

theorem nthBitPos_one_right (k : ℕ) : nthBitPos k 1 = secondBit1 k := by
  rw [nthBitPos_succ_right, nthBitPos_zero_right, topBit1_def, secondBit1_def]

theorem nthBitPos_two_right (k : ℕ) : nthBitPos k 2 = topBit1 (secondRem k) := by
  rw [nthBitPos_succ_right, nthBitPos_succ_right, nthBitPos_zero_right]
  rfl

theorem nthBitPos_succ_le (k r : ℕ) : nthBitPos k (r + 1) ≤ nthBitPos k r := by
  induction r generalizing k with
  | zero =>
    rw [nthBitPos_one_right, nthBitPos_zero_right]
    by_cases hk : k = 0
    · subst hk; simp [secondBit1_def, topRem_def, topBit1_def]
    · exact (secondBit1_lt_topBit1 (Nat.one_le_iff_ne_zero.mpr hk)).le
  | succ r ih =>
    rw [nthBitPos_succ_right, nthBitPos_succ_right]
    exact ih (topRem k)

theorem nthBitPos_antitone (k : ℕ) : Antitone (nthBitPos k) :=
  antitone_nat_of_succ_le (nthBitPos_succ_le k)

/-- Relation between `topRem k` and the remainder modulo the leading power of `2`. -/
private lemma topRem_eq_mod {k : ℕ} (hk : k ≠ 0) :
    topRem k = k % 2 ^ Nat.log 2 k := by
  have htb : topBit1 k - 1 = Nat.log 2 k := by
    rw [topBit1_def, QMC.digitLen_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk]; omega
  have hle : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hk
  have hlt : k < 2 ^ Nat.log 2 k + 2 ^ Nat.log 2 k := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
    rw [pow_succ] at this; omega
  rw [topRem_def, ← topBit1_def, htb]
  have hsub : k - 2 ^ Nat.log 2 k < 2 ^ Nat.log 2 k := by omega
  have hmod : (k - 2 ^ Nat.log 2 k + 2 ^ Nat.log 2 k) % 2 ^ Nat.log 2 k =
      (k - 2 ^ Nat.log 2 k) % 2 ^ Nat.log 2 k := Nat.add_mod_right _ _
  rw [Nat.sub_add_cancel hle, Nat.mod_eq_of_lt hsub] at hmod
  exact hmod.symm

/-- The base-2 Dick weight of order `β` equals the sum of the top `β` bit positions
`nthBitPos k 0, ..., nthBitPos k (β - 1)`. -/
theorem dickWeight_two_eq_sum_nthBitPos (β k : ℕ) :
    QMC.dickWeight 2 β k = ∑ r ∈ Finset.range β, nthBitPos k r := by
  induction β generalizing k with
  | zero => simp [QMC.dickWeight_zero_left]
  | succ β ih =>
    by_cases hk : k = 0
    · subst hk; simp [QMC.dickWeight_zero_right]
    · rw [QMC.dickWeight_succ_of_pos (by norm_num : 1 < 2) hk, ← topRem_eq_mod hk,
        Finset.sum_range_succ', add_comm (∑ _ ∈ _, _), nthBitPos_zero_right]
      congr 1
      · rw [topBit1_def, QMC.digitLen_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      · simp_rw [nthBitPos_succ_right]; exact ih (topRem k)

/-- The $\mu$-weight $\mu(\mathbf{k}) = \sum_{j=1}^d \mu(k_j)$ of a multi-index
$\mathbf{k} : \mathrm{Fin}\, d \to \mathbb{N}$. -/
def muWeight {d : ℕ} (k : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, topBit1 (k j)

theorem muWeight_def {d : ℕ} (k : Fin d → ℕ) :
    muWeight k = ∑ j : Fin d, topBit1 (k j) := by
  simp [muWeight]

@[simp] theorem muWeight_zero {d : ℕ} : muWeight (0 : Fin d → ℕ) = 0 := by
  simp [muWeight_def, topBit1_def]

theorem muWeight_eq_dickWeightMulti_one {d : ℕ} (k : Fin d → ℕ) :
    muWeight k = QMC.dickWeightMulti 2 1 k := by
  rw [muWeight_def, QMC.dickWeightMulti_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [dickWeight_two_eq_sum_nthBitPos, Finset.sum_range_one, nthBitPos_zero_right]

theorem muWeight_pos_of_ne_zero {d : ℕ} {k : Fin d → ℕ} (hk : k ≠ 0) :
    0 < muWeight k := by
  have hex : ∃ j : Fin d, k j ≠ 0 := by
    by_contra h; push Not at h; exact hk (funext h)
  obtain ⟨j, hj⟩ := hex
  have h1 : 1 ≤ topBit1 (k j) := topBit1_pos (Nat.one_le_iff_ne_zero.mpr hj)
  rw [muWeight_def]
  exact lt_of_lt_of_le (by omega)
    (Finset.single_le_sum (f := fun i : Fin d ↦ topBit1 (k i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))

/-- Order-$\beta$ Dick-weight lower bound on every nonzero dual-net vector of an order-$\alpha$
digital $(t, d)$-sequence over $\mathbb{Z}_2$, valid uniformly for all $m \in \mathbb{N}$
(including $m \le t / \alpha$) and all $1 \le \beta \le \alpha$. -/
theorem dickWeightMulti_gt_of_inDualNet {d α t β m : ℕ} {C : DigitalSeqMatrix d}
    (hC : IsOrderAlphaDigitalSeq α t C) (hβ1 : 1 ≤ β) (hβα : β ≤ α)
    {k : Fin d → ℕ} (hk0 : k ≠ 0) (hkD : inDualNet (C.truncNet (α * m) m) k) :
    β * m < QMC.dickWeightMulti 2 β k + t := by
  have hα1 : 1 ≤ α := ((isOrderAlphaDigitalSeq_def _ _ _).mp hC).1
  by_cases hm : m ≤ t / α
  · have hαm : α * m ≤ t := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < α)).mp hm
      linarith
    have hβm : β * m ≤ t := (Nat.mul_le_mul_right m hβα).trans hαm
    have hpos : 0 < QMC.dickWeightMulti 2 β k := by
      have hex : ∃ j : Fin d, k j ≠ 0 := by
        by_contra h; push Not at h; exact hk0 (funext h)
      obtain ⟨j, hj⟩ := hex
      have h1 : 1 ≤ QMC.dickWeight 2 β (k j) := by
        rw [dickWeight_two_eq_sum_nthBitPos]
        have h0 : 0 ∈ Finset.range β := Finset.mem_range.mpr (by omega)
        calc 1 ≤ topBit1 (k j) := topBit1_pos (Nat.one_le_iff_ne_zero.mpr hj)
          _ = nthBitPos (k j) 0 := (nthBitPos_zero_right (k j)).symm
          _ ≤ ∑ r ∈ Finset.range β, nthBitPos (k j) r :=
              Finset.single_le_sum (f := fun r ↦ nthBitPos (k j) r)
                (fun _ _ ↦ Nat.zero_le _) h0
      rw [QMC.dickWeightMulti_def]
      exact lt_of_lt_of_le (by omega)
        (Finset.single_le_sum (f := fun i : Fin d ↦ QMC.dickWeight 2 β (k i))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    omega
  · push Not at hm
    have hnet : IsOrderAlphaDigitalNet α t (C.truncNet (α * m) m) :=
      ((isOrderAlphaDigitalSeq_def _ _ _).mp hC).2 m hm
    have hnetβ := hnet.of_le_self hβ1 hβα
    set t' := (t * β + α - 1) / α
    have ht'_le : t' ≤ t := nat_ceil_mul_div_le hα1 hβα
    by_cases hbig : ∃ j : Fin d, 2 ^ (α * m) ≤ k j
    · obtain ⟨j, hj⟩ := hbig
      have htb : α * m < topBit1 (k j) := by
        by_contra hle; push Not at hle
        have hlt := lt_pow_topBit1 (k j)
        have hpow : 2 ^ topBit1 (k j) ≤ 2 ^ (α * m) := Nat.pow_le_pow_right (by norm_num) hle
        omega
      have hdw : topBit1 (k j) ≤ QMC.dickWeight 2 β (k j) := by
        rw [dickWeight_two_eq_sum_nthBitPos, ← nthBitPos_zero_right (k j)]
        exact Finset.single_le_sum (f := fun r ↦ nthBitPos (k j) r)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hdwm : QMC.dickWeight 2 β (k j) ≤ QMC.dickWeightMulti 2 β k := by
        rw [QMC.dickWeightMulti_def]
        exact Finset.single_le_sum (f := fun i : Fin d ↦ QMC.dickWeight 2 β (k i))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have hβm : β * m ≤ α * m := Nat.mul_le_mul_right m hβα
      omega
    · push Not at hbig
      let S : Fin d → Finset (Fin (α * m)) := fun j ↦
        Finset.univ.filter fun r : Fin (α * m) ↦ QMC.digit 2 (k j) r.1 = 1
      have hsum_pow (j : Fin d) : ∑ r ∈ S j, 2 ^ r.1 = k j := by
        have hsum := QMC.sum_digit_mul_pow (b := 2) (by norm_num) (hbig j)
        rw [← Fin.sum_univ_eq_sum_range (fun r ↦ QMC.digit 2 (k j) r * 2 ^ r)] at hsum
        rw [← hsum]
        have hsplit : ∑ r : Fin (α * m), QMC.digit 2 (k j) r.1 * 2 ^ r.1 =
            ∑ r ∈ S j, QMC.digit 2 (k j) r.1 * 2 ^ r.1 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have hlt := QMC.digit_lt (by norm_num : 0 < 2) (k j) r.1
          have h0 : QMC.digit 2 (k j) r.1 = 0 := by omega
          simp [h0]
        rw [hsplit]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp [hr]
      have hweight : ∑ j : Fin d, rowWeight β (S j) = QMC.dickWeightMulti 2 β k := by
        rw [QMC.dickWeightMulti_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← dickWeight_sum_two_pow_eq_rowWeight β (S j), hsum_pow j]
      have hnot_li : ¬ LinearIndependent (ZMod 2)
          (fun x : Σ j : Fin d, S j ↦ C.truncNet (α * m) m x.1 x.2.1) := by
        intro hli
        have hzero_sum : ∑ x : Σ j : Fin d, S j,
            (1 : ZMod 2) • C.truncNet (α * m) m x.1 x.2.1 = 0 := by
          ext c
          rw [Fintype.sum_sigma, Finset.sum_apply, Pi.zero_apply]
          have hdual := congr_fun ((inDualNet_def _ _).mp hkD) c
          rw [Finset.sum_apply, Pi.zero_apply] at hdual
          rw [← hdual]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
          simp only [one_smul, Matrix.transpose_apply]
          have hfilter : ∑ r : Fin (α * m),
              C.truncNet (α * m) m j r c * (QMC.digit 2 (k j) r.1 : ZMod 2) =
              ∑ r ∈ S j, C.truncNet (α * m) m j r c * (QMC.digit 2 (k j) r.1 : ZMod 2) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            have hlt := QMC.digit_lt (by norm_num : 0 < 2) (k j) r.1
            have h0 : QMC.digit 2 (k j) r.1 = 0 := by omega
            simp [h0]
          rw [hfilter, ← Finset.sum_coe_sort (S j)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hr1 : QMC.digit 2 (k j) r.1.1 = 1 :=
            (Finset.mem_filter.mp r.2).2
          simp [hr1]
        have hall := (Fintype.linearIndependent_iff.mp hli) (fun _ ↦ 1) hzero_sum
        have hex : ∃ j : Fin d, k j ≠ 0 := by
          by_contra h; push Not at h; exact hk0 (funext h)
        obtain ⟨j, hj⟩ := hex
        have hne : (S j).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have := hsum_pow j; simp [hempty] at this; exact hj this.symm
        obtain ⟨r, hr⟩ := hne
        exact one_ne_zero (hall ⟨j, ⟨r, hr⟩⟩)
      by_contra hle
      push Not at hle
      exact hnot_li (((isOrderAlphaDigitalNet_def _ _ _).mp hnetβ).2.2.2.2 S (by omega))

/-- Order-1 corollary: every nonzero dual-net vector satisfies `m < muWeight k + t`. -/
theorem muWeight_gt_of_inDualNet {d α t m : ℕ} {C : DigitalSeqMatrix d}
    (hC : IsOrderAlphaDigitalSeq α t C) {k : Fin d → ℕ}
    (hk0 : k ≠ 0) (hkD : inDualNet (C.truncNet (α * m) m) k) :
    m < muWeight k + t := by
  have h := dickWeightMulti_gt_of_inDualNet hC le_rfl
    ((isOrderAlphaDigitalSeq_def _ _ _).mp hC).1 hk0 hkD
  rwa [one_mul, ← muWeight_eq_dickWeightMulti_one] at h

/-! ### 3. Dual-Net Sets and Level Sets -/

/-- The nonzero dual net $\mathcal{D}_m^* = \mathcal{D}_m \setminus \{\mathbf{0}\}$ of the
$(\alpha m) \times m$ truncation of `C`. -/
def dualNetNz {d : ℕ} (C : DigitalSeqMatrix d) (α m : ℕ) : Set (Fin d → ℕ) :=
  {k | k ≠ 0 ∧ inDualNet (C.truncNet (α * m) m) k}

@[simp] theorem mem_dualNetNz {d : ℕ} {C : DigitalSeqMatrix d} {α m : ℕ} {k : Fin d → ℕ} :
    k ∈ dualNetNz C α m ↔ k ≠ 0 ∧ inDualNet (C.truncNet (α * m) m) k := by
  simp [dualNetNz]

/-- The coupled dual-net pair set
$\mathcal{E}_{m_1, m_2} = \{(\mathbf{k}, \mathbf{l}) \in \mathcal{D}_{m_1}^* \times
\mathcal{D}_{m_2}^* \mid \rho(\mathbf{k}, \mathbf{l}) \neq 0\}$. -/
def dualPairSet {d : ℕ} (C : DigitalSeqMatrix d) (α m₁ m₂ : ℕ) :
    Set ((Fin d → ℕ) × (Fin d → ℕ)) :=
  {p | p.1 ∈ dualNetNz C α m₁ ∧ p.2 ∈ dualNetNz C α m₂ ∧ rhoMulti p.1 p.2 ≠ 0}

@[simp] theorem mem_dualPairSet {d : ℕ} {C : DigitalSeqMatrix d} {α m₁ m₂ : ℕ}
    {p : (Fin d → ℕ) × (Fin d → ℕ)} :
    p ∈ dualPairSet C α m₁ m₂ ↔
      p.1 ∈ dualNetNz C α m₁ ∧ p.2 ∈ dualNetNz C α m₂ ∧ rhoMulti p.1 p.2 ≠ 0 := by
  simp [dualPairSet]

/-- Finite level set $\{\mathbf{k} \in \mathcal{D}_m^* \mid \mu(\mathbf{k}) = z\}$. -/
def dualNetLevel {d : ℕ} (C : DigitalSeqMatrix d) (α m z : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 ^ z)).filter
    fun k ↦ k ≠ 0 ∧ inDualNet (C.truncNet (α * m) m) k ∧ muWeight k = z

@[simp] theorem mem_dualNetLevel {d : ℕ} {C : DigitalSeqMatrix d} {α m z : ℕ}
    {k : Fin d → ℕ} :
    k ∈ dualNetLevel C α m z ↔ k ∈ dualNetNz C α m ∧ muWeight k = z := by
  simp only [dualNetLevel, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    mem_dualNetNz]
  constructor
  · rintro ⟨_, hk0, hkD, hmu⟩; exact ⟨⟨hk0, hkD⟩, hmu⟩
  · rintro ⟨⟨hk0, hkD⟩, hmu⟩
    refine ⟨fun j ↦ ?_, hk0, hkD, hmu⟩
    have hle : topBit1 (k j) ≤ z := by
      rw [← hmu, muWeight_def]
      exact Finset.single_le_sum (f := fun i : Fin d ↦ topBit1 (k i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    exact (lt_pow_topBit1 (k j)).trans_le (Nat.pow_le_pow_right (by norm_num) hle)

/-- Finite partner set
$R(\mathbf{k}, z_2) = \{\mathbf{l} \in \mathcal{D}_{m_2}^* \mid \rho(\mathbf{k}, \mathbf{l}) \neq 0
\land \mu(\mathbf{l}) = z_2\}$. -/
noncomputable def dualPartnerLevel {d : ℕ} (C : DigitalSeqMatrix d) (α m₂ : ℕ)
    (k : Fin d → ℕ) (z₂ : ℕ) : Finset (Fin d → ℕ) := by
  classical
  exact (dualNetLevel C α m₂ z₂).filter fun l ↦ rhoMulti k l ≠ 0

@[simp] theorem mem_dualPartnerLevel {d : ℕ} {C : DigitalSeqMatrix d} {α m₂ z₂ : ℕ}
    {k l : Fin d → ℕ} :
    l ∈ dualPartnerLevel C α m₂ k z₂ ↔
      l ∈ dualNetNz C α m₂ ∧ rhoMulti k l ≠ 0 ∧ muWeight l = z₂ := by
  classical
  simp only [dualPartnerLevel, Finset.mem_filter, mem_dualNetLevel]
  tauto

/-- Finite coupled level set
$\mathcal{E}_{m_1, m_2}(z) = \{(\mathbf{k}, \mathbf{l}) \in \mathcal{E}_{m_1, m_2} \mid
\mu(\mathbf{k}) + \mu(\mathbf{l}) = z\}$. -/
noncomputable def dualPairLevel {d : ℕ} (C : DigitalSeqMatrix d) (α m₁ m₂ z : ℕ) :
    Finset ((Fin d → ℕ) × (Fin d → ℕ)) := by
  classical
  exact ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 ^ z)) ×ˢ
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 ^ z))).filter
    fun p ↦ p ∈ dualPairSet C α m₁ m₂ ∧ muWeight p.1 + muWeight p.2 = z

@[simp] theorem mem_dualPairLevel {d : ℕ} {C : DigitalSeqMatrix d} {α m₁ m₂ z : ℕ}
    {p : (Fin d → ℕ) × (Fin d → ℕ)} :
    p ∈ dualPairLevel C α m₁ m₂ z ↔
      p ∈ dualPairSet C α m₁ m₂ ∧ muWeight p.1 + muWeight p.2 = z := by
  classical
  simp only [dualPairLevel, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · rintro ⟨_, hp⟩; exact hp
  · rintro ⟨hp, hmu⟩
    refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, hp, hmu⟩
    · have hle : topBit1 (p.1 j) ≤ z := by
        have h1 : topBit1 (p.1 j) ≤ muWeight p.1 := by
          rw [muWeight_def]
          exact Finset.single_le_sum (f := fun i : Fin d ↦ topBit1 (p.1 i))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      exact (lt_pow_topBit1 (p.1 j)).trans_le (Nat.pow_le_pow_right (by norm_num) hle)
    · have hle : topBit1 (p.2 j) ≤ z := by
        have h2 : topBit1 (p.2 j) ≤ muWeight p.2 := by
          rw [muWeight_def]
          exact Finset.single_le_sum (f := fun i : Fin d ↦ topBit1 (p.2 i))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      exact (lt_pow_topBit1 (p.2 j)).trans_le (Nat.pow_le_pow_right (by norm_num) hle)

end Papers.arxiv_2212_05747
