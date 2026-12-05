module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca, "Dyson's
   crank and unimodal compositions", arXiv:2203.02061 (v1), https://arxiv.org/abs/2203.02061.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RectangularPartition
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Topology.Instances.Int
public import Papers.arxiv_2203_02061.Defs

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Truncated Pentagonal Number Series Identities

This module formalizes the formal power-series and partition-generating-function identities
associated with the Andrews–Merca and Xia–Zhao truncated pentagonal number theorems in Sections 3,
4, and 6 of Cristina Ballantine and Mircea Merca, *Dyson's crank and unimodal compositions*
(`arXiv:2203.02061v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_02061.shiftedInfQPoch`, `finiteQPoch_mul_shiftedInfQPoch`,
  `coeff_ringInverse_shiftedInfQPoch`: shifted infinite $q$-Pochhammer power series
  $(X^{m+1}; X)_\infty \in \mathbb{Z}\llbracket X \rrbracket$, product relation with `finiteQPoch`
  (`Defs.lean`), and restricted-partition inverse expansion.
* `Papers.arxiv_2203_02061.rectPartitions_series_eq_qBinom`,
  `rectPartitions_series_mul_finiteQPoch`: Gaussian $q$-binomial generating function for
  partitions in an $M \times N$ box (Eq. ).
* `Papers.arxiv_2203_02061.hasSum_andrewsMercaSeries`, `andrewsMercaSeries_eq_tsum`:
  generating function for $M_k(n)$ (Eq. ).
* `Papers.arxiv_2203_02061.hasSum_xiaZhaoSeries`, `xiaZhaoSeries_eq_tsum`:
  generating function for $\widetilde{P}_k(n)$.
* `Papers.arxiv_2203_02061.xiaZhao_truncated_pentagonal_series`,
  `xiaZhao_truncated_pentagonal_series_tsum`: Xia–Zhao truncated pentagonal power-series identity
  (Eq. ).
* `Papers.arxiv_2203_02061.andrewsMercaSeries_add_xiaZhaoSeries`,
  `andrews_merca_truncated_pentagonal_series`, `andrews_merca_truncated_pentagonal_series_tsum`:
  Andrews–Merca truncated pentagonal number theorem (Theorem 3.1, , Eq. ).
* `Papers.arxiv_2203_02061.andrewsMercaCount_add_xiaZhaoCount`,
  `andrews_merca_combinatorial_sum`, `andrews_merca_combinatorial_sum_add`,
  `remark_two_printed_formula_counterexample`, `andrewsMercaCount_eq_card_xiaZhaoSet_notMem`:
  Remark 2 (repaired Eq. , counterexample to the printed sign/exponent slip at
  $k = 1, n = 1$, Eq. , and characterization of $M_k(n)$ inside
  $\widetilde{\mathcal{P}}_{k-1}(n)$).

## Source correspondence

* `main.tex` lines 418–443 (Theorem 3.1 , Eqs.  and ):
  `andrews_merca_truncated_pentagonal_series`, `andrews_merca_truncated_pentagonal_series_tsum`,
  `hasSum_andrewsMercaSeries`, `andrewsMercaSeries_eq_tsum`.
* `main.tex` lines 461–480 (Eq.  and $\widetilde{P}_k(n)$ generating series):
  `xiaZhao_truncated_pentagonal_series`, `xiaZhao_truncated_pentagonal_series_tsum`,
  `hasSum_xiaZhaoSeries`, `xiaZhaoSeries_eq_tsum`.
* `main.tex` lines 574–578 (Remark 2, Eqs. , , , and
  $\widetilde{\mathcal{P}}_{k-1}(n)$ characterization): `andrews_merca_combinatorial_sum`,
  `andrews_merca_combinatorial_sum_add`, `remark_two_printed_formula_counterexample`,
  `andrewsMercaCount_add_xiaZhaoCount`, `rectPartitions_series_eq_qBinom`,
  `andrewsMercaCount_eq_card_xiaZhaoSet_notMem`.

## Formalization Notes

* In `main.tex` line 574 (Remark 2, Eq. , `arXiv:2203.02061v1`), the combinatorial
  translation of Theorem 3.1 is printed as
  $(-1)^k \sum_{j=1-k}^k (-1)^j p(n - j(3j+1)/2) = M_k(n)$. At $k = 1, n = 1$, this printed sum
  evaluates to $-1 \ne 0 = M_1(1)$ (`remark_two_printed_formula_counterexample`). Extracting
  $[X^n]$ from Eq.  yields $(-1)^{k-1} \sum_{j=1-k}^k (-1)^j p(n - j(3j-1)/2) =
  M_k(n)$ (`andrews_merca_combinatorial_sum`), equivalently
  $(-1)^{k-1} \sum_{j=-k}^{k-1} (-1)^j p(n - j(3j+1)/2) = M_k(n)$
  (`andrews_merca_combinatorial_sum_add`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_02061

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Section 1: Shifted-infinite $q$-Pochhammer power series -/

/-- Shifted infinite $q$-Pochhammer power series
$(X^{m+1}; X)_\infty = \prod_{j=0}^\infty (1 - X^{m + 1 + j}) \in
\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def shiftedInfQPoch (m : ℕ) : ℤ⟦X⟧ :=
  ∏' j : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 1 + j))

/-- Definitional unfolding of `shiftedInfQPoch`. -/
theorem shiftedInfQPoch_def (m : ℕ) :
    shiftedInfQPoch m = ∏' j : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 1 + j)) := by rfl

private theorem shiftedInfQPoch_eq_tprod_mul_pow (m : ℕ) :
    shiftedInfQPoch m =
      ∏' j : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 1) * (PowerSeries.X : ℤ⟦X⟧) ^ j) := by
  rw [shiftedInfQPoch_def]
  exact tprod_congr fun j ↦ by rw [pow_add]

@[simp]
theorem constantCoeff_shiftedInfQPoch (m : ℕ) :
    PowerSeries.constantCoeff (shiftedInfQPoch m) = 1 := by
  rw [shiftedInfQPoch_eq_tprod_mul_pow,
    PowerSeries.constantCoeff_tprod_one_sub_mul_pow _ (PowerSeries.constantCoeff_X (R := ℤ))]
  simp [zero_pow (Nat.succ_ne_zero m)]

/-- Every shifted infinite $q$-Pochhammer series $(X^{m+1}; X)_\infty$ is a unit in
$\mathbb{Z}\llbracket X \rrbracket$. -/
theorem isUnit_shiftedInfQPoch (m : ℕ) : IsUnit (shiftedInfQPoch m) :=
  shiftedInfQPoch_eq_tprod_mul_pow m ▸
    PowerSeries.isUnit_tprod_one_sub_mul_pow (by simp [zero_pow (Nat.succ_ne_zero m)])
      (PowerSeries.constantCoeff_X (R := ℤ))

@[simp]
theorem shiftedInfQPoch_zero : shiftedInfQPoch 0 = PowerSeries.pentagonalSeries ℤ := by
  rw [shiftedInfQPoch_def, ← PowerSeries.WithPiTopology.tprod_one_sub_X_pow ℤ]
  exact tprod_congr fun j ↦ by rw [Nat.zero_add, Nat.add_comm]

/-- First-factor splitting $(X^{m+1}; X)_\infty = (1 - X^{m+1})(X^{m+2}; X)_\infty$. -/
theorem shiftedInfQPoch_eq_mul_succ (m : ℕ) :
    shiftedInfQPoch m = (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 1)) * shiftedInfQPoch (m + 1) := by
  have hm : Multipliable fun j : ℕ ↦ (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 1 + (j + 1))) := by
    have hf : (fun j : ℕ ↦ (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 1 + (j + 1)))) =
        fun j : ℕ ↦ (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 2) * (PowerSeries.X : ℤ⟦X⟧) ^ j) :=
      funext fun j ↦ by rw [← pow_add, show m + 2 + j = m + 1 + (j + 1) by omega]
    rw [hf]
    exact PowerSeries.multipliable_one_sub_mul_pow _ (PowerSeries.constantCoeff_X (R := ℤ))
  rw [shiftedInfQPoch_def, tprod_eq_zero_mul' hm, Nat.add_zero, shiftedInfQPoch_def]
  exact congrArg (_ * ·) (tprod_congr fun j ↦ by
    rw [show m + 1 + (j + 1) = m + 1 + 1 + j by omega])

/-- Product identity $(X; X)_m (X^{m+1}; X)_\infty = (X; X)_\infty$. -/
theorem finiteQPoch_mul_shiftedInfQPoch (m : ℕ) :
    finiteQPoch m * shiftedInfQPoch m = PowerSeries.pentagonalSeries ℤ := by
  induction m with
  | zero => simp
  | succ m ih => rw [finiteQPoch_succ, mul_assoc, ← shiftedInfQPoch_eq_mul_succ, ih]

private theorem ringInverse_eq_of_mul_eq_one {R : Type*} [CommRing R] {g u : R} (h : g * u = 1) :
    Ring.inverse u = g := by
  have hu : IsUnit u := ⟨Units.mkOfMulEqOne u g (mul_comm g u ▸ h), rfl⟩
  calc Ring.inverse u = (g * u) * Ring.inverse u := by rw [h, one_mul]
    _ = g * (u * Ring.inverse u) := mul_assoc g u _
    _ = g := by rw [Ring.mul_inverse_cancel u hu, mul_one]

private theorem mk_restricted_le_mul_ge (m : ℕ) :
    (PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n (· ≤ m)) : ℤ)) *
        (PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n (m + 1 ≤ ·)) : ℤ)) =
      Nat.Partition.partitionSeries ℤ := by
  have hmul := (Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (· ≤ m)).mul
    (Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (m + 1 ≤ ·))
  have hcongr :
      (fun i : ℕ ↦
        (if i + 1 ≤ m then ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) *
          (if m + 1 ≤ i + 1 then ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1)) =
        fun i : ℕ ↦ ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j) := by
    funext i
    rcases le_or_gt (i + 1) m with hle | hgt
    · have hnot : ¬ m + 1 ≤ i + 1 := by omega
      simp [hle, hnot]
    · have hnot : ¬ i + 1 ≤ m := by omega
      have hge : m + 1 ≤ i + 1 := by omega
      simp [hnot, hge]
  rw [hcongr] at hmul
  exact hmul.unique (Nat.Partition.hasProd_partitionSeries ℤ)

/-- Generating series identity $(X^{m+1}; X)_\infty^{-1} = \sum_{n=0}^\infty p_{\ge m+1}(n) X^n$. -/
theorem ringInverse_shiftedInfQPoch_eq_mk (m : ℕ) :
    Ring.inverse (shiftedInfQPoch m) =
      PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n (m + 1 ≤ ·)) : ℤ) := by
  refine ringInverse_eq_of_mul_eq_one ?_
  calc (PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n (m + 1 ≤ ·)) : ℤ)) * shiftedInfQPoch m
      = (Ring.inverse (finiteQPoch m) * finiteQPoch m) *
          ((PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n (m + 1 ≤ ·)) : ℤ)) *
            shiftedInfQPoch m) := by
          rw [Ring.inverse_mul_cancel _ (isUnit_finiteQPoch m), one_mul]
    _ = ((PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n (· ≤ m)) : ℤ)) *
          (PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n (m + 1 ≤ ·)) : ℤ))) *
          (finiteQPoch m * shiftedInfQPoch m) := by
          rw [ringInverse_finiteQPoch_eq_mk]; ring
    _ = Nat.Partition.partitionSeries ℤ * PowerSeries.pentagonalSeries ℤ := by
          rw [mk_restricted_le_mul_ge, finiteQPoch_mul_shiftedInfQPoch]
    _ = 1 := Nat.Partition.partitionSeries_mul_pentagonalSeries ℤ

/-- Coefficient of $(X^{m+1}; X)_\infty^{-1}$ as the count of partitions of $n$ into parts
$\ge m + 1$. -/
theorem coeff_ringInverse_shiftedInfQPoch (m n : ℕ) :
    PowerSeries.coeff n (Ring.inverse (shiftedInfQPoch m)) =
      (#(Nat.Partition.restricted n (m + 1 ≤ ·)) : ℤ) := by
  rw [ringInverse_shiftedInfQPoch_eq_mk, PowerSeries.coeff_mk]

/-! ### Section 2: Gaussian $q$-binomial generating series (Eq. ) -/

private theorem card_rectPartitions_succ_succ (M N n : ℕ) :
    #(rectPartitions (M + 1) (N + 1) n) =
      #(rectPartitions (M + 1) N n) +
        if N + 1 ≤ n then #(rectPartitions M (N + 1) (n - (N + 1))) else 0 := by
  rw [← Finset.card_filter_add_card_filter_not (fun lam : Fin (M + 1) → ℕ ↦ lam 0 ≤ N)]
  congr 1
  · congr 1; ext lam
    simp only [Finset.mem_filter, mem_rectPartitions_iff, isRectPartition_iff]
    exact ⟨fun ⟨⟨ha, _, hs⟩, h0⟩ ↦ ⟨ha, fun i ↦ (ha (Fin.zero_le i)).trans h0, hs⟩,
      fun ⟨ha, hb, hs⟩ ↦ ⟨⟨ha, fun i ↦ (hb i).trans (Nat.le_succ N), hs⟩, hb 0⟩⟩
  · split_ifs with hn
    · refine Finset.card_nbij' Fin.tail (fun mu ↦ Fin.cons (N + 1) mu) ?_ ?_ ?_ ?_
      · intro lam hlam
        simp only [Finset.mem_coe, Finset.mem_filter, mem_rectPartitions_iff,
          isRectPartition_iff] at hlam ⊢
        obtain ⟨⟨ha, hb, hs⟩, hnot⟩ := hlam
        have h0 : lam 0 = N + 1 := by have := hb 0; omega
        rw [Fin.sum_univ_succ, h0] at hs
        refine ⟨fun i j hij ↦ ha (Fin.succ_le_succ_iff.mpr hij), fun i ↦ hb i.succ, ?_⟩
        change ∑ i : Fin M, lam i.succ = n - (N + 1); omega
      · intro mu hmu
        simp only [Finset.mem_coe, Finset.mem_filter, mem_rectPartitions_iff,
          isRectPartition_iff] at hmu ⊢
        obtain ⟨ha, hb, hs⟩ := hmu
        refine ⟨⟨?_, ?_, ?_⟩, by simp⟩
        · intro i j
          refine Fin.cases ?_ (fun i' ↦ ?_) i
          · refine Fin.cases (fun _ ↦ le_rfl) (fun j' _ ↦ ?_) j
            simpa using hb j'
          · refine Fin.cases (fun hij ↦ absurd hij (not_le_of_gt (Fin.succ_pos i')))
              (fun j' hij ↦ ha (Fin.succ_le_succ_iff.mp hij)) j
        · intro i; refine Fin.cases le_rfl (fun i' ↦ hb i') i
        · rw [Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          rw [hs]; omega
      · intro lam hlam
        simp only [Finset.mem_coe, Finset.mem_filter, mem_rectPartitions_iff,
          isRectPartition_iff] at hlam
        have h0 : lam 0 = N + 1 := by have := hlam.1.2.1 0; omega
        ext i; refine Fin.cases h0.symm (fun _ ↦ rfl) i
      · intro _ _; rfl
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro lam hlam hnot
      obtain ⟨_, hb, hs⟩ := mem_rectPartitions_iff.mp hlam
      have h0 : lam 0 = N + 1 := by have := hb 0; omega
      rw [Fin.sum_univ_succ, h0] at hs
      omega

/-- Gaussian $q$-binomial generating function for rectangular partitions:
$\sum_{n=0}^\infty p(N, M, n) X^n = \binom{N + M}{M}_X$, where
$p(N, M, n) = |\mathrm{rectPartitions}(M, N, n)|$. -/
theorem rectPartitions_series_eq_qBinom (M N : ℕ) :
    PowerSeries.mk (fun n ↦ (#(rectPartitions M N n) : ℤ)) =
      QAnalogue.qBinom (PowerSeries.X : ℤ⟦X⟧) (N + M) M := by
  suffices ∀ s M N : ℕ, N + M = s →
      PowerSeries.mk (fun n ↦ (#(rectPartitions M N n) : ℤ)) =
        QAnalogue.qBinom (PowerSeries.X : ℤ⟦X⟧) (N + M) M from this (N + M) M N rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro M N hs
    rcases M with _ | M
    · rw [QAnalogue.qBinom_zero_right]
      ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
      rcases n with _ | n
      · simp only [↓reduceIte]
        have heq : rectPartitions 0 N 0 = {0} := by
          ext lam; simp [Subsingleton.elim lam 0, isRectPartition_iff, Antitone]
        rw [heq, Finset.card_singleton]; rfl
      · rw [card_rectPartitions_eq_zero_of_mul_lt (by simp)]; simp
    · rcases N with _ | N
      · rw [Nat.zero_add, QAnalogue.qBinom_self]
        ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
        rcases n with _ | n
        · simp only [↓reduceIte]
          have heq : rectPartitions (M + 1) 0 0 = {0} := by
            ext lam
            simp only [mem_rectPartitions_iff, isRectPartition_iff, Finset.mem_singleton]
            refine ⟨fun ⟨_, hb, _⟩ ↦ funext fun i ↦ Nat.eq_zero_of_le_zero (hb i), ?_⟩
            rintro rfl; exact ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl, by simp⟩
          rw [heq, Finset.card_singleton]; rfl
        · rw [card_rectPartitions_eq_zero_of_mul_lt (by simp)]; simp
      · have hsplit := QAnalogue.qBinom_succ_succ' (PowerSeries.X : ℤ⟦X⟧) (N + 1 + M) M
        rw [show N + 1 + M + 1 = (N + 1) + (M + 1) by omega,
          show N + 1 + M - M = N + 1 by omega] at hsplit
        rw [hsplit, show QAnalogue.qBinom (PowerSeries.X : ℤ⟦X⟧) (N + 1 + M) (M + 1) =
            QAnalogue.qBinom (PowerSeries.X : ℤ⟦X⟧) (N + (M + 1)) (M + 1) by
          rw [show N + 1 + M = N + (M + 1) by omega],
          ← ih (N + (M + 1)) (by omega) (M + 1) N rfl,
          ← ih ((N + 1) + M) (by omega) M (N + 1) rfl]
        ext n
        rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul',
          card_rectPartitions_succ_succ]
        split_ifs with hn <;> simp

/-- Denominator-cleared $q$-Pochhammer identity for rectangular partitions:
$(\sum_{n=0}^\infty p(N, M, n) X^n) (X; X)_N (X; X)_M = (X; X)_{N+M}$. -/
theorem rectPartitions_series_mul_finiteQPoch (M N : ℕ) :
    PowerSeries.mk (fun n ↦ (#(rectPartitions M N n) : ℤ)) * finiteQPoch N * finiteQPoch M =
      finiteQPoch (N + M) := by
  rw [rectPartitions_series_eq_qBinom, finiteQPoch_def, finiteQPoch_def, finiteQPoch_def]
  have h := QAnalogue.qBinom_mul_qPochhammer_mul_qPochhammer (PowerSeries.X : ℤ⟦X⟧)
    (by omega : M ≤ N + M)
  rw [Nat.add_sub_cancel] at h
  calc QAnalogue.qBinom (PowerSeries.X : ℤ⟦X⟧) (N + M) M *
          QAnalogue.qPochhammer X X N * QAnalogue.qPochhammer X X M
      = QAnalogue.qBinom (PowerSeries.X : ℤ⟦X⟧) (N + M) M *
          QAnalogue.qPochhammer X X M * QAnalogue.qPochhammer X X N := by ring
    _ = QAnalogue.qPochhammer (PowerSeries.X : ℤ⟦X⟧) (PowerSeries.X : ℤ⟦X⟧) (N + M) := h

/-- Quotient form of the rectangular-partition generating function via `Ring.inverse`:
$\sum_{n=0}^\infty p(N, M, n) X^n = (X; X)_{N+M} (X; X)_N^{-1} (X; X)_M^{-1}$. -/
theorem rectPartitions_series_eq_finiteQPoch_mul_inverse (M N : ℕ) :
    PowerSeries.mk (fun n ↦ (#(rectPartitions M N n) : ℤ)) =
      finiteQPoch (N + M) * Ring.inverse (finiteQPoch N) * Ring.inverse (finiteQPoch M) := by
  symm
  calc finiteQPoch (N + M) * Ring.inverse (finiteQPoch N) * Ring.inverse (finiteQPoch M)
      = (PowerSeries.mk (fun n ↦ (#(rectPartitions M N n) : ℤ)) * finiteQPoch N * finiteQPoch M) *
          Ring.inverse (finiteQPoch N) * Ring.inverse (finiteQPoch M) := by
            rw [rectPartitions_series_mul_finiteQPoch]
    _ = PowerSeries.mk (fun n ↦ (#(rectPartitions M N n) : ℤ)) *
          (finiteQPoch N * Ring.inverse (finiteQPoch N)) *
          (finiteQPoch M * Ring.inverse (finiteQPoch M)) := by ring
    _ = PowerSeries.mk (fun n ↦ (#(rectPartitions M N n) : ℤ)) := by
          rw [Ring.mul_inverse_cancel _ (isUnit_finiteQPoch N),
            Ring.mul_inverse_cancel _ (isUnit_finiteQPoch M), mul_one, mul_one]

/-! ### Section 3: Generating functions for $M_k(n)$ (Eq. ) and $\widetilde{P}_k(n)$ -/

private theorem hasSum_of_coeff_eventually_zero {f : ℕ → ℤ⟦X⟧} (B : ℕ → ℕ)
    (hB : ∀ d i, B d ≤ i → coeff d (f i) = 0) :
    HasSum f (mk fun d ↦ ∑ i ∈ Finset.range (B d), coeff d (f i)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [coeff_mk]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦
    hB d i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))

private theorem coeff_of_hasSum_range {f : ℕ → ℤ⟦X⟧} {g : ℤ⟦X⟧} (hf : HasSum f g) (d B : ℕ)
    (h0 : ∀ i, B ≤ i → coeff d (f i) = 0) :
    coeff d g = ∑ i ∈ Finset.range B, coeff d (f i) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff] at hf
  exact (hf d).unique
    (hasSum_sum_of_ne_finset_zero fun i hi ↦ h0 i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi)))

private theorem multiset_sum_map_sub {M : Multiset ℕ} {c : ℕ} (hc : ∀ x ∈ M, c ≤ x) :
    (M.map (· - c)).sum + c * M.card = M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have ha := hc a (Multiset.mem_cons_self a M)
    have hM := ih fun x hx ↦ hc x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ]; omega

private theorem multiset_sum_map_add (M : Multiset ℕ) (c : ℕ) :
    (M.map (· + c)).sum = M.sum + c * M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih, Nat.mul_succ]; omega

private theorem multiset_split_gt {M : Multiset ℕ} {c : ℕ} (hc : ∀ y ∈ M, c ≤ y) :
    M = M.filter (c < ·) + Multiset.replicate (M.count c) c := by
  ext x; rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · simp [show ¬ c < x by omega, show c ≠ x by omega,
      Multiset.count_eq_zero.mpr fun hx ↦ (hc x hx).not_gt hlt]
  · simp
  · simp [hgt, show c ≠ x by omega]

private theorem card_restricted_ge_card_eq (m s n : ℕ) :
    #{p ∈ Nat.Partition.restricted n (m + 1 ≤ ·) | p.parts.card = s} =
      if (m + 1) * s ≤ n then #{q : (n - (m + 1) * s).Partition | q.parts.card ≤ s} else 0 := by
  split_ifs with hle
  · refine Finset.card_bij
      (fun p hp ↦
        ⟨(p.parts.filter (m + 1 < ·)).map (· - (m + 1)),
          fun {x} hx ↦ by
            obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
            have := (Multiset.mem_filter.mp hy).2; omega,
          by
            obtain ⟨hpR, hpc⟩ := Finset.mem_filter.mp hp
            have hsp := multiset_split_gt (Finset.mem_filter.mp hpR).2
            have hcard : s = (p.parts.filter (m + 1 < ·)).card + p.parts.count (m + 1) := by
              simpa [hpc] using congrArg Multiset.card hsp
            have hsum : n = (p.parts.filter (m + 1 < ·)).sum + p.parts.count (m + 1) * (m + 1) := by
              simpa [p.parts_sum] using congrArg Multiset.sum hsp
            have hsub := multiset_sum_map_sub (M := p.parts.filter (m + 1 < ·)) (c := m + 1)
              fun y hy ↦ Nat.le_of_lt (Multiset.mem_filter.mp hy).2
            have htot :
                ((p.parts.filter (m + 1 < ·)).map (· - (m + 1))).sum + (m + 1) * s = n := by
              rw [hcard, Nat.mul_add, Nat.mul_comm (m + 1) (p.parts.count (m + 1))]; omega
            omega⟩)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Multiset.card_map]
        exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans
          (Finset.mem_filter.mp hp).2.le⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ Nat.Partition.ext <| by
        obtain ⟨hpR₁, hpc₁⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hpR₂, hpc₂⟩ := Finset.mem_filter.mp hp₂
        have hsp₁ := multiset_split_gt (Finset.mem_filter.mp hpR₁).2
        have hsp₂ := multiset_split_gt (Finset.mem_filter.mp hpR₂).2
        have hm := congrArg (fun q : (n - (m + 1) * s).Partition ↦ q.parts.map (· + (m + 1))) heq
        have hid : ∀ p : n.Partition,
            ((p.parts.filter (m + 1 < ·)).map (· - (m + 1))).map (· + (m + 1)) =
              p.parts.filter (m + 1 < ·) := fun p ↦ by
          rw [Multiset.map_map]
          exact (Multiset.map_congr rfl fun x hx ↦ by
            dsimp; have := (Multiset.mem_filter.mp hx).2; omega).trans (Multiset.map_id' _)
        dsimp only at hm; rw [hid p₁, hid p₂] at hm
        have hc₁ := congrArg Multiset.card hsp₁
        have hc₂ := congrArg Multiset.card hsp₂
        rw [Multiset.card_add, Multiset.card_replicate, hpc₁] at hc₁
        rw [Multiset.card_add, Multiset.card_replicate, hpc₂, ← hm] at hc₂
        rw [hsp₁, hsp₂, hm, show p₁.parts.count (m + 1) = p₂.parts.count (m + 1) by omega])
      fun q hq ↦ ?_
    have hq_le := (Finset.mem_filter.mp hq).2
    refine ⟨⟨q.parts.map (· + (m + 1)) + Multiset.replicate (s - q.parts.card) (m + 1),
      fun {x} hx ↦ by
        rcases Multiset.mem_add.mp hx with h1 | h2
        · obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp h1; omega
        · rw [(Multiset.mem_replicate.mp h2).2]; omega,
      by
        rw [Multiset.sum_add, multiset_sum_map_add, Multiset.sum_replicate, smul_eq_mul,
          Nat.mul_comm (s - q.parts.card), Nat.add_assoc, ← Nat.mul_add,
          Nat.add_sub_of_le hq_le, q.parts_sum]; omega⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy ↦ ?_⟩, ?_⟩
      · rcases Multiset.mem_add.mp hy with h1 | h2
        · obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp h1; omega
        · rw [(Multiset.mem_replicate.mp h2).2]
      · rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]; omega
    · apply Nat.Partition.ext; dsimp only
      rw [Multiset.filter_add,
        Multiset.filter_eq_self.mpr fun x hx ↦ by
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx; have := q.parts_pos hz; omega,
        Multiset.filter_eq_nil.mpr fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; omega,
        add_zero, Multiset.map_map]
      exact (Multiset.map_congr rfl fun _ _ ↦ by dsimp; omega).trans (Multiset.map_id' _)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p hp hcard
    have hs := multiset_sum_map_sub (Finset.mem_filter.mp hp).2
    rw [hcard, p.parts_sum] at hs; omega

/-- Euler's $q$-series expansion $\sum_{s=0}^\infty X^{(m+1)s} (X; X)_s^{-1} =
(X^{m+1}; X)_\infty^{-1}$ in $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem hasSum_pow_mul_ringInverse_finiteQPoch (m : ℕ) :
    HasSum (fun s : ℕ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * s) * Ring.inverse (finiteQPoch s))
      (Ring.inverse (shiftedInfQPoch m)) := by
  have hB : ∀ d s, d + 1 ≤ s →
      coeff d ((X : ℤ⟦X⟧) ^ ((m + 1) * s) * Ring.inverse (finiteQPoch s)) = 0 := by
    intro d s hs; rw [coeff_X_pow_mul']
    have : s ≤ (m + 1) * s := Nat.le_mul_of_pos_left s (Nat.succ_pos m)
    simp [show ¬ (m + 1) * s ≤ d by omega]
  convert hasSum_of_coeff_eventually_zero (· + 1) hB using 1
  ext n; rw [coeff_mk, coeff_ringInverse_shiftedInfQPoch]
  have hmaps : ∀ p ∈ Nat.Partition.restricted n (m + 1 ≤ ·),
      p.parts.card ∈ Finset.range (n + 1) := by
    intro p _; rw [Finset.mem_range]
    have hle : p.parts.card ≤ p.parts.sum := by
      simpa using Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) fun _ hx ↦ p.parts_pos hx
    rw [p.parts_sum] at hle; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [coeff_X_pow_mul', card_restricted_ge_card_eq]
  split_ifs with hle
  · rw [coeff_ringInverse_finiteQPoch_eq_card_parts_le]
  · rfl

private theorem finset_val_le_iff {S : Finset ℕ} {M : Multiset ℕ} :
    S.val ≤ M ↔ ∀ i ∈ S, i ∈ M := by
  rw [Multiset.le_iff_count]
  refine ⟨fun h i hi ↦ Multiset.one_le_count_iff_mem.mp
    ((Multiset.count_eq_one_of_mem S.nodup hi) ▸ h i), fun h x ↦ ?_⟩
  by_cases hx : x ∈ S
  · rw [Multiset.count_eq_one_of_mem S.nodup hx]; exact Multiset.one_le_count_iff_mem.mpr (h x hx)
  · rw [Multiset.count_eq_zero_of_notMem hx]; exact Nat.zero_le _

private theorem sum_Ico_one_eq_choose_two {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.Ico 1 k).val).sum = k.choose 2 := by
  have hrange : Finset.range k = insert 0 (Finset.Ico 1 k) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsum : ∑ i ∈ Finset.range k, i = ∑ i ∈ Finset.Ico 1 k, i := by
    rw [hrange, Finset.sum_insert (by simp)]; simp
  exact (congrArg Multiset.sum (Multiset.map_id' (Finset.Ico 1 k).val).symm).trans
    (hsum.symm.trans (Finset.sum_range_id k ▸ (Nat.choose_two_right k).symm))

private theorem sum_Icc_one_eq_tri (k : ℕ) :
    ((Finset.Icc 1 k).val).sum = k * (k + 1) / 2 := by
  have h : ∑ i ∈ Finset.Icc 1 k, i = k * (k + 1) / 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
      obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
      rw [show k * (k + 1) = 2 * t by linarith,
        show (k + 1) * (k + 2) = 2 * (t + k + 1) by linarith]; omega
  exact (congrArg Multiset.sum (Multiset.map_id' (Finset.Icc 1 k).val).symm).trans h

private theorem card_filter_base_le {P : ℕ → Prop} {Q : Multiset ℕ → Prop}
    [DecidablePred P] [DecidablePred Q] {M₀ : Multiset ℕ}
    (hpos : ∀ x ∈ M₀, 0 < x) (hP₀ : ∀ x ∈ M₀, P x) (n : ℕ) :
    #{q : n.Partition | (∀ x ∈ q.parts, P x) ∧ M₀ ≤ q.parts ∧ Q (q.parts - M₀)} =
      if M₀.sum ≤ n then
        #{r : (n - M₀.sum).Partition | (∀ x ∈ r.parts, P x) ∧ Q r.parts}
      else 0 := by
  split_ifs with hle
  · refine Finset.card_bij
      (fun q hq ↦ ⟨q.parts - M₀,
        fun {x} hx ↦ q.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx),
        by
          have hs := congrArg Multiset.sum
            (Multiset.sub_add_cancel (Finset.mem_filter.mp hq).2.2.1)
          rw [Multiset.sum_add, q.parts_sum] at hs; omega⟩)
      (fun q hq ↦ by
        obtain ⟨_, hP, _, hQ⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun x hx ↦ hP x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx), hQ⟩)
      (fun q₁ hq₁ q₂ hq₂ heq ↦ Nat.Partition.ext <| by
        have h1 := Multiset.sub_add_cancel (Finset.mem_filter.mp hq₁).2.2.1
        have h2 := Multiset.sub_add_cancel (Finset.mem_filter.mp hq₂).2.2.1
        have heq' : q₁.parts - M₀ = q₂.parts - M₀ := congrArg Nat.Partition.parts heq
        rw [← h1, heq', h2])
      fun r hr ↦ ?_
    obtain ⟨_, hPr, hQr⟩ := Finset.mem_filter.mp hr
    have hsub : M₀ + r.parts - M₀ = r.parts := by ext x; simp
    refine ⟨⟨M₀ + r.parts, fun {x} hx ↦ (Multiset.mem_add.mp hx).elim (hpos x) r.parts_pos,
      by rw [Multiset.sum_add, r.parts_sum]; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun x hx ↦ (Multiset.mem_add.mp hx).elim (hP₀ x) (hPr x),
        Multiset.le_add_right _ _, by rwa [hsub]⟩, Nat.Partition.ext hsub⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro q _ ⟨_, hM₀, _⟩
    have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hM₀)
    rw [Multiset.sum_add, q.parts_sum] at hs; omega

private theorem card_filter_split_le_gt (k n : ℕ) (P₁ P₂ : Multiset ℕ → Prop)
    [DecidablePred P₁] [DecidablePred P₂] :
    #{p : n.Partition | P₁ (p.parts.filter (· ≤ k)) ∧ P₂ (p.parts.filter (k < ·))} =
      ∑ ab ∈ Finset.antidiagonal n,
        #{p₁ : ab.1.Partition | (∀ x ∈ p₁.parts, x ≤ k) ∧ P₁ p₁.parts} *
          #{p₂ : ab.2.Partition | (∀ y ∈ p₂.parts, k < y) ∧ P₂ p₂.parts} := by
  have hpart : ∀ p : n.Partition, p.parts = p.parts.filter (· ≤ k) + p.parts.filter (k < ·) := by
    intro p; ext x; rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter]
    rcases le_or_gt x k with hle | hgt
    · simp [hle, show ¬ k < x by omega]
    · simp [hgt, show ¬ x ≤ k by omega]
  have hmaps : ∀ p ∈ Finset.univ.filter (fun p : n.Partition ↦
        P₁ (p.parts.filter (· ≤ k)) ∧ P₂ (p.parts.filter (k < ·))),
      ((p.parts.filter (· ≤ k)).sum, (p.parts.filter (k < ·)).sum) ∈ Finset.antidiagonal n := by
    intro p _; rw [Finset.mem_antidiagonal]
    simpa [p.parts_sum] using (congrArg Multiset.sum (hpart p)).symm
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab; rw [← Finset.card_product]
  refine Finset.card_bij
    (fun p hp ↦
      (⟨p.parts.filter (· ≤ k), fun {x} hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx),
         (Prod.mk.inj (Finset.mem_filter.mp hp).2).1⟩,
       ⟨p.parts.filter (k < ·), fun {y} hy ↦ p.parts_pos (Multiset.mem_of_mem_filter hy),
         (Prod.mk.inj (Finset.mem_filter.mp hp).2).2⟩))
    (fun p hp ↦ by
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx ↦ (Multiset.mem_filter.mp hx).2, h1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hy ↦ (Multiset.mem_filter.mp hy).2, h2⟩⟩)
    (fun p _ p' _ heq ↦ Nat.Partition.ext <| by
      have h1 : p.parts.filter (· ≤ k) = p'.parts.filter (· ≤ k) :=
        congrArg (fun x ↦ x.1.parts) heq
      have h2 : p.parts.filter (k < ·) = p'.parts.filter (k < ·) :=
        congrArg (fun x ↦ x.2.parts) heq
      rw [hpart p, hpart p', h1, h2])
    fun ⟨p₁, p₂⟩ hp₁₂ ↦ ?_
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp₁₂
  obtain ⟨_, hle₁, hP₁⟩ := Finset.mem_filter.mp hp₁
  obtain ⟨_, hgt₂, hP₂⟩ := Finset.mem_filter.mp hp₂
  have hf1 : (p₁.parts + p₂.parts).filter (· ≤ k) = p₁.parts := by
    rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hle₁,
      Multiset.filter_eq_nil.mpr fun y hy ↦ (hgt₂ y hy).not_ge, add_zero]
  have hf2 : (p₁.parts + p₂.parts).filter (k < ·) = p₂.parts := by
    rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr fun x hx ↦ (hle₁ x hx).not_gt,
      Multiset.filter_eq_self.mpr hgt₂, zero_add]
  exact ⟨⟨p₁.parts + p₂.parts,
      fun {x} hx ↦ (Multiset.mem_add.mp hx).elim p₁.parts_pos p₂.parts_pos,
      by rw [Multiset.sum_add, p₁.parts_sum, p₂.parts_sum, hab]⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1.symm ▸ hP₁,
      hf2.symm ▸ hP₂⟩, Prod.ext (hf1.symm ▸ p₁.parts_sum) (hf2.symm ▸ p₂.parts_sum)⟩,
    Prod.ext (Nat.Partition.ext hf1) (Nat.Partition.ext hf2)⟩

/-- Convergent generating-series expansion (`HasSum` form) for Andrews–Merca's $M_k(n)$ for
$k \ge 1$: $\sum_{n=0}^\infty M_k(n) X^n = \sum_{s=0}^\infty X^{\binom{k}{2} + (k+1)(k+s)}
(X; X)_{k+s}^{-1} \binom{k + s - 1}{k - 1}_X$. -/
theorem hasSum_andrewsMercaSeries {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun s : ℕ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (k.choose 2 + (k + 1) * (k + s)) *
      Ring.inverse (finiteQPoch (k + s)) *
      QAnalogue.qBinom (PowerSeries.X : ℤ⟦X⟧) (k + s - 1) (k - 1)) (andrewsMercaSeries k) := by
  classical
  have hB : ∀ d s, d + 1 ≤ s → coeff d ((X : ℤ⟦X⟧) ^ (k.choose 2 + (k + 1) * (k + s)) *
      Ring.inverse (finiteQPoch (k + s)) *
        QAnalogue.qBinom (X : ℤ⟦X⟧) (k + s - 1) (k - 1)) = 0 := by
    intro d s hs; rw [mul_assoc, coeff_X_pow_mul']
    have : k + s ≤ (k + 1) * (k + s) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    simp [show ¬ k.choose 2 + (k + 1) * (k + s) ≤ d by omega]
  convert hasSum_of_coeff_eventually_zero (· + 1) hB using 1
  ext n; symm; rw [coeff_mk, coeff_andrewsMercaSeries, andrewsMercaCount_def]
  have hk_le : ∀ p ∈ andrewsMercaSet k n, k ≤ (p.parts.filter (k < ·)).card := by
    intro p hp; have hp' := isAndrewsMercaPartition_iff.mp (mem_andrewsMercaSet_iff.mp hp)
    have hc := Multiset.card_le_card (finset_val_le_iff.mpr fun i hi ↦
      Multiset.mem_filter.mpr ⟨hp'.1 i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2,
        (Finset.mem_Ico.mp hi).2⟩ : (Finset.Ico 1 k).val ≤ p.parts.filter (· < k))
    rw [Finset.card_val, Nat.card_Ico] at hc; have := hp'.2.2; omega
  have hmaps : ∀ p ∈ andrewsMercaSet k n,
      (p.parts.filter (k < ·)).card - k ∈ Finset.range (n + 1) := by
    intro p _; rw [Finset.mem_range]
    have hc : (p.parts.filter (k < ·)).card ≤ p.parts.sum :=
      (Multiset.card_le_card (Multiset.filter_le _ _)).trans
        (by simpa using Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) fun _ ↦ p.parts_pos)
    rw [p.parts_sum] at hc; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let P₁ : Multiset ℕ → Prop := fun M ↦
    k ∉ M ∧ (Finset.Ico 1 k).val ≤ M ∧ (M - (Finset.Ico 1 k).val).card ≤ s
  let P₂ : Multiset ℕ → Prop := fun M ↦ M.card = k + s
  have hfib : #((andrewsMercaSet k n).filter fun p ↦ (p.parts.filter (k < ·)).card - k = s) =
      #{p : n.Partition | P₁ (p.parts.filter (· ≤ k)) ∧ P₂ (p.parts.filter (k < ·))} := by
    congr 1; ext p
    simp only [P₁, P₂, Finset.mem_filter, mem_andrewsMercaSet_iff, isAndrewsMercaPartition_iff,
      Finset.mem_univ, true_and, finset_val_le_iff, Finset.mem_Ico, Multiset.mem_filter]
    by_cases hnk : k ∈ p.parts
    · exact ⟨fun ⟨⟨_, h, _⟩, _⟩ ↦ False.elim (h hnk),
        fun ⟨⟨h, _⟩, _⟩ ↦ False.elim (h ⟨hnk, le_rfl⟩)⟩
    · have hflt_eq : p.parts.filter (· ≤ k) = p.parts.filter (· < k) :=
        Multiset.filter_congr fun x hx ↦ ⟨fun h ↦ lt_of_le_of_ne h fun he ↦ hnk (he ▸ hx), le_of_lt⟩
      constructor
      · rintro ⟨⟨hall, _, hlt⟩, hsub⟩
        have hkle :=
          hk_le p (mem_andrewsMercaSet_iff.mpr (isAndrewsMercaPartition_iff.mpr ⟨hall, hnk, hlt⟩))
        have hbase : (Finset.Ico 1 k).val ≤ p.parts.filter (· ≤ k) :=
          finset_val_le_iff.mpr fun i hi ↦ Multiset.mem_filter.mpr
            ⟨hall i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2, (Finset.mem_Ico.mp hi).2.le⟩
        have hcard_add := congrArg Multiset.card (Multiset.sub_add_cancel hbase)
        rw [Multiset.card_add, Finset.card_val, Nat.card_Ico, hflt_eq] at hcard_add
        exact ⟨⟨fun h ↦ hnk h.1, fun i ⟨h1, h2⟩ ↦ ⟨hall i h1 h2, h2.le⟩,
          by rw [hflt_eq]; omega⟩, by omega⟩
      · rintro ⟨⟨_, hall, hrem⟩, hc_eq⟩
        have hbase : (Finset.Ico 1 k).val ≤ p.parts.filter (· ≤ k) :=
          finset_val_le_iff.mpr fun i hi ↦ Multiset.mem_filter.mpr (hall i (Finset.mem_Ico.mp hi))
        have hcard_add := congrArg Multiset.card (Multiset.sub_add_cancel hbase)
        rw [Multiset.card_add, Finset.card_val, Nat.card_Ico, hflt_eq] at hcard_add
        rw [hflt_eq] at hrem
        exact ⟨⟨fun i h1 h2 ↦ (hall i ⟨h1, h2⟩).1, hnk, by rw [← hcard_add, hc_eq]; omega⟩,
          by omega⟩
  rw [hfib, card_filter_split_le_gt k n P₁ P₂, Nat.cast_sum]
  have hprod : (X : ℤ⟦X⟧) ^ (k.choose 2 + (k + 1) * (k + s)) * Ring.inverse (finiteQPoch (k + s)) *
        QAnalogue.qBinom (X : ℤ⟦X⟧) (k + s - 1) (k - 1) =
      ((X : ℤ⟦X⟧) ^ (k.choose 2) * QAnalogue.qBinom (X : ℤ⟦X⟧) (k + s - 1) (k - 1)) *
        ((X : ℤ⟦X⟧) ^ ((k + 1) * (k + s)) * Ring.inverse (finiteQPoch (k + s))) := by
    rw [pow_add]; ring
  rw [hprod, coeff_mul]; refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
  dsimp only; rw [Nat.cast_mul]; congr 1
  · have hrew : #{p₁ : a.Partition | (∀ x ∈ p₁.parts, x ≤ k) ∧ P₁ p₁.parts} =
        #{p₁ : a.Partition | (∀ x ∈ p₁.parts, x ≤ k - 1) ∧ (Finset.Ico 1 k).val ≤ p₁.parts ∧
          (p₁.parts - (Finset.Ico 1 k).val).card ≤ s} := by
      congr 1; ext p₁; simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hle, hnk, hb, hc⟩ ↦ ⟨fun x hx ↦ ?_, hb, hc⟩,
        fun ⟨hle, hb, hc⟩ ↦ ⟨fun x hx ↦ (hle x hx).trans (Nat.sub_le k 1), fun hkm ↦ ?_, hb, hc⟩⟩
      · have := hle x hx; have : x ≠ k := fun he ↦ hnk (he ▸ hx); omega
      · have := hle k hkm; omega
    have hqb : QAnalogue.qBinom (X : ℤ⟦X⟧) (k + s - 1) (k - 1) =
        mk fun m ↦ (#(rectPartitions s (k - 1) m) : ℤ) := by
      rw [rectPartitions_series_eq_qBinom, show (k - 1) + s = k + s - 1 by omega,
        ← QAnalogue.qBinom_sub_self (X : ℤ⟦X⟧) (by omega : k - 1 ≤ k + s - 1),
        show k + s - 1 - (k - 1) = s by omega]
    have hc := card_filter_base_le (P := (· ≤ k - 1)) (Q := fun M ↦ M.card ≤ s)
      (M₀ := (Finset.Ico 1 k).val) (fun x hx ↦ (Finset.mem_Ico.mp (Finset.mem_val.mp hx)).1)
      (fun x hx ↦ by have := (Finset.mem_Ico.mp (Finset.mem_val.mp hx)).2; omega) a
    rw [hrew, hc, sum_Ico_one_eq_choose_two hk, hqb, coeff_X_pow_mul']
    split_ifs with hle
    · rw [coeff_mk, card_rectPartitions_eq_card_partition]; congr 2; ext r; simp [and_comm]
    · rfl
  · have hrew : #{p₂ : b.Partition | (∀ y ∈ p₂.parts, k < y) ∧ P₂ p₂.parts} =
        #{p₂ ∈ Nat.Partition.restricted b (k + 1 ≤ ·) | p₂.parts.card = k + s} := by
      congr 1; ext p₂; simp [P₂, Nat.Partition.restricted]
    rw [hrew, card_restricted_ge_card_eq, coeff_X_pow_mul']
    split_ifs with hle
    · rw [coeff_ringInverse_finiteQPoch_eq_card_parts_le]
    · rfl

/-- Generating-series expansion (`tsum` form) for Andrews–Merca's $M_k(n)$ for $k \ge 1$. -/
theorem andrewsMercaSeries_eq_tsum {k : ℕ} (hk : 1 ≤ k) :
    andrewsMercaSeries k =
      ∑' s : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ (k.choose 2 + (k + 1) * (k + s)) *
        Ring.inverse (finiteQPoch (k + s)) *
        QAnalogue.qBinom (PowerSeries.X : ℤ⟦X⟧) (k + s - 1) (k - 1) :=
  (hasSum_andrewsMercaSeries hk).tsum_eq.symm

private def xiaZhaoMinGt (k : ℕ) {n : ℕ} (p : n.Partition) : ℕ :=
  (p.parts.filter (k < ·)).toFinset.min.getD 0

private theorem xiaZhaoMinGt_eq_iff {k n y : ℕ} {p : n.Partition} (hky : k < y) :
    xiaZhaoMinGt k p = y ↔ y ∈ p.parts ∧ ∀ z ∈ p.parts, k < z → y ≤ z := by
  constructor
  · intro heq
    have hne : (p.parts.filter (k < ·)).toFinset.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have : xiaZhaoMinGt k p = 0 := by rw [xiaZhaoMinGt, hempty, Finset.min_empty]; rfl
      omega
    have hmin : xiaZhaoMinGt k p = (p.parts.filter (k < ·)).toFinset.min' hne := by
      rw [xiaZhaoMinGt, ← Finset.coe_min' hne]; rfl
    rw [← heq, hmin]
    exact ⟨Multiset.mem_of_mem_filter (Multiset.mem_toFinset.mp (Finset.min'_mem _ hne)),
      fun z hz hkz ↦
        Finset.min'_le _ _ (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hz, hkz⟩))⟩
  · rintro ⟨hy, hle⟩
    have hmem : y ∈ (p.parts.filter (k < ·)).toFinset :=
      Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hy, hky⟩)
    have hne : (p.parts.filter (k < ·)).toFinset.Nonempty := ⟨y, hmem⟩
    have hmin : xiaZhaoMinGt k p = (p.parts.filter (k < ·)).toFinset.min' hne := by
      rw [xiaZhaoMinGt, ← Finset.coe_min' hne]; rfl
    rw [hmin]; apply le_antisymm (Finset.min'_le _ _ hmem)
    have hm := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp (Finset.min'_mem _ hne))
    exact hle _ hm.1 hm.2

private theorem isXiaZhaoPartition_iff_minGt {k n : ℕ} {p : n.Partition} :
    IsXiaZhaoPartition k p ↔
      (∀ i, 1 ≤ i → i ≤ k → i ∈ p.parts) ∧
        k < xiaZhaoMinGt k p ∧ k + 1 ≤ p.parts.count (xiaZhaoMinGt k p) := by
  rw [isXiaZhaoPartition_iff]
  refine and_congr Iff.rfl ⟨fun ⟨y, hy, hky, hmin, hcnt⟩ ↦ ?_, fun ⟨hky, hcnt⟩ ↦ ?_⟩
  · have heq : xiaZhaoMinGt k p = y := (xiaZhaoMinGt_eq_iff hky).mpr ⟨hy, hmin⟩
    exact ⟨heq ▸ hky, heq ▸ hcnt⟩
  · obtain ⟨hy, hmin⟩ := (xiaZhaoMinGt_eq_iff hky).mp rfl
    exact ⟨xiaZhaoMinGt k p, hy, hky, hmin, hcnt⟩

private noncomputable def xiaZhaoTerm (k r : ℕ) : ℤ⟦X⟧ :=
  (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2) * Ring.inverse (finiteQPoch k) *
    (X : ℤ⟦X⟧) ^ ((r + k + 1) * (k + 1)) * Ring.inverse (shiftedInfQPoch (r + k))

private theorem coeff_xiaZhaoTerm_eq_card_fiber (k r n : ℕ) :
    coeff n (xiaZhaoTerm k r) =
      (#((xiaZhaoSet k n).filter fun p ↦ xiaZhaoMinGt k p = r + k + 1) : ℤ) := by
  classical
  let P₁ : Multiset ℕ → Prop := fun M ↦ (Finset.Icc 1 k).val ≤ M
  let P₂ : Multiset ℕ → Prop := fun M ↦
    (∀ z ∈ M, r + k + 1 ≤ z) ∧ Multiset.replicate (k + 1) (r + k + 1) ≤ M
  have hfib : #((xiaZhaoSet k n).filter fun p ↦ xiaZhaoMinGt k p = r + k + 1) =
      #{p : n.Partition | P₁ (p.parts.filter (· ≤ k)) ∧ P₂ (p.parts.filter (k < ·))} := by
    congr 1; ext p
    simp only [P₁, P₂, Finset.mem_filter, mem_xiaZhaoSet_iff, isXiaZhaoPartition_iff_minGt,
      Finset.mem_univ, true_and, finset_val_le_iff, Finset.mem_Icc, Multiset.mem_filter]
    constructor
    · rintro ⟨⟨hall, _, hcnt⟩, hmin_eq⟩
      obtain ⟨_, hmin⟩ := (xiaZhaoMinGt_eq_iff (by omega : k < r + k + 1)).mp hmin_eq
      refine ⟨fun i ⟨h1, h2⟩ ↦ ⟨hall i h1 h2, h2⟩, fun z ⟨hz, hkz⟩ ↦ hmin z hz hkz, ?_⟩
      rw [Multiset.le_iff_count]; intro x; rw [Multiset.count_replicate]
      split_ifs with hx
      · subst hx; rw [Multiset.count_filter_of_pos (by omega)]; simpa [hmin_eq] using hcnt
      · exact Nat.zero_le _
    · rintro ⟨hall, hge, hrep⟩
      have hcnt : k + 1 ≤ p.parts.count (r + k + 1) := by
        have h := Multiset.le_iff_count.mp hrep (r + k + 1)
        rwa [Multiset.count_replicate_self, Multiset.count_filter_of_pos (by omega)] at h
      have hmin_eq : xiaZhaoMinGt k p = r + k + 1 := (xiaZhaoMinGt_eq_iff (by omega)).mpr
        ⟨Multiset.one_le_count_iff_mem.mp (by omega), fun z hz hkz ↦ hge z ⟨hz, hkz⟩⟩
      exact ⟨⟨fun i h1 h2 ↦ (hall i ⟨h1, h2⟩).1, by omega, hmin_eq ▸ hcnt⟩, hmin_eq⟩
  have hprod : xiaZhaoTerm k r = ((X : ℤ⟦X⟧) ^ (k * (k + 1) / 2) * Ring.inverse (finiteQPoch k)) *
      ((X : ℤ⟦X⟧) ^ ((r + k + 1) * (k + 1)) * Ring.inverse (shiftedInfQPoch (r + k))) := by
    simp only [xiaZhaoTerm]; ring
  rw [hfib, card_filter_split_le_gt k n P₁ P₂, Nat.cast_sum, hprod, coeff_mul]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
  dsimp only; rw [Nat.cast_mul]; congr 1
  · have hc := card_filter_base_le (P := (· ≤ k)) (Q := fun _ ↦ True) (M₀ := (Finset.Icc 1 k).val)
      (fun x hx ↦ (Finset.mem_Icc.mp (Finset.mem_val.mp hx)).1)
      (fun x hx ↦ (Finset.mem_Icc.mp (Finset.mem_val.mp hx)).2) a
    rw [← sum_Icc_one_eq_tri k, coeff_X_pow_mul',
      show #{p₁ : a.Partition | (∀ x ∈ p₁.parts, x ≤ k) ∧ P₁ p₁.parts} = _ from
        (by congr 1; ext p₁; simp [P₁] :
          #{p₁ : a.Partition | (∀ x ∈ p₁.parts, x ≤ k) ∧ P₁ p₁.parts} = _).trans hc]
    split_ifs with hle
    · rw [coeff_ringInverse_finiteQPoch]; congr 1; congr 1; ext r'; simp [Nat.Partition.restricted]
    · rfl
  · have hrew : #{p₂ : b.Partition | (∀ y ∈ p₂.parts, k < y) ∧ P₂ p₂.parts} =
        #{p₂ : b.Partition | (∀ z ∈ p₂.parts, (r + k) + 1 ≤ z) ∧
          Multiset.replicate (k + 1) (r + k + 1) ≤ p₂.parts ∧ True} := by
      congr 1; ext p₂; simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact ⟨fun ⟨_, hge, hr⟩ ↦ ⟨fun z hz ↦ by have := hge z hz; omega, hr⟩,
        fun ⟨hge, hr⟩ ↦ ⟨fun y hy ↦ by have := hge y hy; omega,
          fun z hz ↦ by have := hge z hz; omega, hr⟩⟩
    have hc := card_filter_base_le (P := ((r + k) + 1 ≤ ·)) (Q := fun _ ↦ True)
      (M₀ := Multiset.replicate (k + 1) (r + k + 1))
      (fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; omega)
      (fun x hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]) b
    rw [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm (k + 1)] at hc
    rw [coeff_X_pow_mul', hrew, hc]
    split_ifs with hle
    · rw [coeff_ringInverse_shiftedInfQPoch]
      exact congrArg Nat.cast (congrArg Finset.card (by ext r'; simp [Nat.Partition.restricted]))
    · rfl

/-- Convergent generating-series expansion (`HasSum` form) for Xia–Zhao's $\widetilde{P}_k(n)$:
$\sum_{n=0}^\infty \widetilde{P}_k(n) X^n = \sum_{r=0}^\infty X^{k(k+1)/2} (X; X)_k^{-1}
X^{(r+k+1)(k+1)} (X^{r+k+1}; X)_\infty^{-1}$. -/
theorem hasSum_xiaZhaoSeries (k : ℕ) :
    HasSum (fun r : ℕ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (k * (k + 1) / 2) * Ring.inverse (finiteQPoch k) *
      (PowerSeries.X : ℤ⟦X⟧) ^ ((r + k + 1) * (k + 1)) *
      Ring.inverse (shiftedInfQPoch (r + k))) (xiaZhaoSeries k) := by
  change HasSum (xiaZhaoTerm k) (xiaZhaoSeries k)
  have hB : ∀ d r, d + 1 ≤ r → coeff d (xiaZhaoTerm k r) = 0 := by
    intro d r hr
    have hterm : xiaZhaoTerm k r = (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2 + (r + k + 1) * (k + 1)) *
        (Ring.inverse (finiteQPoch k) * Ring.inverse (shiftedInfQPoch (r + k))) := by
      simp only [xiaZhaoTerm, pow_add]; ring
    rw [hterm, coeff_X_pow_mul']
    have : r + k + 1 ≤ (r + k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
    simp [show ¬ k * (k + 1) / 2 + (r + k + 1) * (k + 1) ≤ d by omega]
  convert hasSum_of_coeff_eventually_zero (· + 1) hB using 1
  ext n; symm; rw [coeff_mk, coeff_xiaZhaoSeries, xiaZhaoCount_def]
  have hmaps : ∀ p ∈ xiaZhaoSet k n, xiaZhaoMinGt k p - (k + 1) ∈ Finset.range (n + 1) := by
    intro p hp; rw [Finset.mem_range]
    have hky := (isXiaZhaoPartition_iff_minGt.mp (mem_xiaZhaoSet_iff.mp hp)).2.1
    have hle := p.le_of_mem_parts ((xiaZhaoMinGt_eq_iff hky).mp rfl).1; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [coeff_xiaZhaoTerm_eq_card_fiber]; congr 2; refine Finset.filter_congr fun p hp ↦ ?_
  have hky := (isXiaZhaoPartition_iff_minGt.mp (mem_xiaZhaoSet_iff.mp hp)).2.1; omega

/-- Generating-series expansion (`tsum` form) for Xia–Zhao's $\widetilde{P}_k(n)$. -/
theorem xiaZhaoSeries_eq_tsum (k : ℕ) :
    xiaZhaoSeries k =
      ∑' r : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ (k * (k + 1) / 2) * Ring.inverse (finiteQPoch k) *
        (PowerSeries.X : ℤ⟦X⟧) ^ ((r + k + 1) * (k + 1)) *
        Ring.inverse (shiftedInfQPoch (r + k)) :=
  (hasSum_xiaZhaoSeries k).tsum_eq.symm

/-! ### Section 4: Truncated pentagonal power-series identities and Remark 2 -/

private theorem pentagonal_natCast (k : ℕ) : pentagonal (k : ℤ) = k * (3 * k - 1) / 2 := by
  rcases k with _ | k
  · simp [pentagonal_def]
  · refine Nat.cast_injective (R := ℤ) ?_
    rw [natCast_pentagonal, Int.natCast_ediv]; congr 1
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 3 * (k + 1)), Nat.cast_mul]; rfl

private theorem pentagonal_neg_natCast (k : ℕ) : pentagonal (-(k : ℤ)) = k * (3 * k + 1) / 2 := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [natCast_pentagonal, Int.natCast_ediv]; congr 1; push_cast; ring

private theorem coe_negOnePow_natCast (n : ℕ) :
    (((n : ℤ).negOnePow : ℤˣ) : ℤ) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => push_cast [Int.negOnePow_add, pow_succ]; rw [ih]; simp

private theorem ringInverse_finiteQPoch_mul_shiftedInfQPoch (m : ℕ) :
    Ring.inverse (finiteQPoch m) * Ring.inverse (shiftedInfQPoch m) =
      Nat.Partition.partitionSeries ℤ := by
  rw [mul_comm, ← Ring.inverse_mul (Or.inl (isUnit_finiteQPoch m)), finiteQPoch_mul_shiftedInfQPoch]
  exact ringInverse_eq_of_mul_eq_one (Nat.Partition.partitionSeries_mul_pentagonalSeries ℤ)

private theorem xiaZhaoSeries_zero : xiaZhaoSeries 0 = Nat.Partition.partitionSeries ℤ - 1 := by
  ext n; rw [coeff_xiaZhaoSeries, map_sub, Nat.Partition.coeff_partitionSeries, coeff_one]
  rcases n with _ | n
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, xiaZhaoCount_def]
    have huniv : xiaZhaoSet 0 (n + 1) = Finset.univ := by
      ext p; simp only [mem_xiaZhaoSet_iff, Finset.mem_univ, iff_true, isXiaZhaoPartition_iff]
      exact ⟨fun i hi1 hi0 ↦ absurd (hi1.trans hi0) (by decide), p.smallestPart,
        Nat.Partition.smallestPart_mem_parts (Nat.succ_pos n) p,
        Nat.Partition.smallestPart_pos (Nat.succ_pos n) p,
        fun _ hz _ ↦ Nat.Partition.smallestPart_le_of_mem hz,
        Multiset.one_le_count_iff_mem.mpr (Nat.Partition.smallestPart_mem_parts (Nat.succ_pos n) p)⟩
    rw [huniv, Finset.card_univ]

private theorem xiaZhaoTerm_zero_right (k : ℕ) :
    xiaZhaoTerm k 0 =
      (X : ℤ⟦X⟧) ^ pentagonal ((k + 1 : ℕ) : ℤ) * Nat.Partition.partitionSeries ℤ := by
  have hexp : k * (k + 1) / 2 + (0 + k + 1) * (k + 1) = (k + 1) * (3 * (k + 1) - 1) / 2 := by
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
    have h1 : k * (k + 1) / 2 = t := by rw [ht]; omega
    have h2 : (k + 1) * (3 * (k + 1) - 1) = 2 * (t + (k + 1) * (k + 1)) := by
      rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega]; linarith
    rw [h1, h2, Nat.zero_add]; omega
  calc xiaZhaoTerm k 0
      = (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2 + (0 + k + 1) * (k + 1)) *
          (Ring.inverse (finiteQPoch k) * Ring.inverse (shiftedInfQPoch k)) := by
            simp only [xiaZhaoTerm, pow_add]; ring
    _ = _ := by rw [hexp, ← pentagonal_natCast, ringInverse_finiteQPoch_mul_shiftedInfQPoch]

private theorem summable_xiaZhaoTerm (k : ℕ) : Summable (xiaZhaoTerm k) :=
  (hasSum_xiaZhaoSeries k).summable

private theorem tsum_xiaZhaoTerm (k : ℕ) : ∑' r : ℕ, xiaZhaoTerm k r = xiaZhaoSeries k :=
  (hasSum_xiaZhaoSeries k).tsum_eq

private theorem xiaZhaoTerm_succ_add_xiaZhaoTerm (k r : ℕ) :
    xiaZhaoTerm k (r + 1) + xiaZhaoTerm (k + 1) r =
      (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2) * Ring.inverse (finiteQPoch (k + 1)) *
        ((X : ℤ⟦X⟧) ^ ((r + k + 2) * (k + 1)) * Ring.inverse (shiftedInfQPoch (r + k + 1)) -
          (X : ℤ⟦X⟧) ^ ((r + 1 + k + 2) * (k + 1)) *
            Ring.inverse (shiftedInfQPoch (r + 1 + k + 1))) := by
  have hfin : Ring.inverse (finiteQPoch k) =
      Ring.inverse (finiteQPoch (k + 1)) * (1 - (X : ℤ⟦X⟧) ^ (k + 1)) := by
    have hu : IsUnit (1 - (X : ℤ⟦X⟧) ^ (k + 1)) := by
      rw [isUnit_iff_constantCoeff]; simp [zero_pow (Nat.succ_ne_zero k)]
    calc Ring.inverse (finiteQPoch k)
        = (Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (k + 1)) * Ring.inverse (finiteQPoch k)) *
            (1 - X ^ (k + 1)) := by
              rw [mul_assoc, mul_comm (Ring.inverse (finiteQPoch k)), ← mul_assoc,
                Ring.inverse_mul_cancel _ hu, one_mul]
      _ = Ring.inverse (finiteQPoch (k + 1)) * (1 - X ^ (k + 1)) := by
            rw [← Ring.inverse_mul (Or.inl (isUnit_finiteQPoch k)), ← finiteQPoch_succ]
  have hsh : (1 - (X : ℤ⟦X⟧) ^ (r + k + 2)) * Ring.inverse (shiftedInfQPoch (r + k + 1)) =
      Ring.inverse (shiftedInfQPoch (r + 1 + k + 1)) := by
    have hu : IsUnit (1 - (X : ℤ⟦X⟧) ^ (r + k + 2)) := by
      rw [isUnit_iff_constantCoeff]; simp [zero_pow (by omega : r + k + 2 ≠ 0)]
    rw [shiftedInfQPoch_eq_mul_succ (r + k + 1), Ring.inverse_mul (Or.inl hu),
      show r + 1 + k + 1 = r + k + 2 by omega]
    calc (1 - (X : ℤ⟦X⟧) ^ (r + k + 2)) *
            (Ring.inverse (shiftedInfQPoch (r + k + 2)) * Ring.inverse (1 - X ^ (r + k + 2)))
        = Ring.inverse (shiftedInfQPoch (r + k + 2)) *
            ((1 - X ^ (r + k + 2)) * Ring.inverse (1 - X ^ (r + k + 2))) := by ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ hu, mul_one]
  have htri : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
    rw [show k * (k + 1) = 2 * t by linarith,
      show (k + 1) * (k + 2) = 2 * (t + k + 1) by linarith]; omega
  have hnum : (X : ℤ⟦X⟧) ^ ((r + k + 2) * (k + 1)) * (1 - (X : ℤ⟦X⟧) ^ (k + 1)) +
        (X : ℤ⟦X⟧) ^ (k + 1) * (X : ℤ⟦X⟧) ^ ((r + k + 2) * (k + 2)) =
      (X : ℤ⟦X⟧) ^ ((r + k + 2) * (k + 1)) -
        (X : ℤ⟦X⟧) ^ ((r + 1 + k + 2) * (k + 1)) * (1 - (X : ℤ⟦X⟧) ^ (r + k + 2)) := by
    have he1 : (r + k + 2) * (k + 1) + (k + 1) = (r + 1 + k + 2) * (k + 1) := by ring
    have he2 : (k + 1) + (r + k + 2) * (k + 2) = (r + 1 + k + 2) * (k + 1) + (r + k + 2) := by ring
    rw [mul_sub, mul_one, ← pow_add, he1, ← pow_add, he2, pow_add, mul_sub, mul_one]; ring
  have h1 : xiaZhaoTerm k (r + 1) = (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2) * Ring.inverse (finiteQPoch k) *
      X ^ ((r + k + 2) * (k + 1)) * Ring.inverse (shiftedInfQPoch (r + k + 1)) := by
    simp only [xiaZhaoTerm]
    rw [show r + 1 + k + 1 = r + k + 2 by omega, show r + 1 + k = r + k + 1 by omega]
  have h2 : xiaZhaoTerm (k + 1) r =
      (X : ℤ⟦X⟧) ^ ((k + 1) * (k + 2) / 2) * Ring.inverse (finiteQPoch (k + 1)) *
        X ^ ((r + k + 2) * (k + 2)) * Ring.inverse (shiftedInfQPoch (r + k + 1)) := by
    simp only [xiaZhaoTerm]
    rw [show r + (k + 1) + 1 = r + k + 2 by omega, show r + (k + 1) = r + k + 1 by omega]
  rw [h1, h2, hfin, htri, pow_add (X : ℤ⟦X⟧) (k * (k + 1) / 2) (k + 1)]
  calc (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2) * (Ring.inverse (finiteQPoch (k + 1)) * (1 - X ^ (k + 1))) *
          X ^ ((r + k + 2) * (k + 1)) * Ring.inverse (shiftedInfQPoch (r + k + 1)) +
        (X ^ (k * (k + 1) / 2) * X ^ (k + 1)) * Ring.inverse (finiteQPoch (k + 1)) *
          X ^ ((r + k + 2) * (k + 2)) * Ring.inverse (shiftedInfQPoch (r + k + 1))
      = X ^ (k * (k + 1) / 2) * Ring.inverse (finiteQPoch (k + 1)) *
          ((X ^ ((r + k + 2) * (k + 1)) * (1 - X ^ (k + 1)) +
              X ^ (k + 1) * X ^ ((r + k + 2) * (k + 2))) *
            Ring.inverse (shiftedInfQPoch (r + k + 1))) := by ring
    _ = _ := by rw [hnum, sub_mul, mul_assoc ((X : ℤ⟦X⟧) ^ ((r + 1 + k + 2) * (k + 1))), hsh]

private theorem tsum_xiaZhaoTerm_succ_add_xiaZhaoSeries (k : ℕ) :
    (∑' r : ℕ, xiaZhaoTerm k (r + 1)) + xiaZhaoSeries (k + 1) =
      (X : ℤ⟦X⟧) ^ pentagonal (-((k + 1 : ℕ) : ℤ)) * Nat.Partition.partitionSeries ℤ := by
  let U : ℕ → ℤ⟦X⟧ := fun r ↦ (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2) * Ring.inverse (finiteQPoch (k + 1)) *
    ((X : ℤ⟦X⟧) ^ ((r + k + 2) * (k + 1)) * Ring.inverse (shiftedInfQPoch (r + k + 1)))
  have hU_sum : Summable U := by
    refine (hasSum_of_coeff_eventually_zero (· + 1) fun d r hr ↦ ?_).summable
    have hU_eq : U r = (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2 + (r + k + 2) * (k + 1)) *
        (Ring.inverse (finiteQPoch (k + 1)) * Ring.inverse (shiftedInfQPoch (r + k + 1))) := by
      simp only [U, pow_add]; ring
    rw [hU_eq, coeff_X_pow_mul']
    have : r + k + 2 ≤ (r + k + 2) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
    have hgt : ¬ k * (k + 1) / 2 + (r + k + 2) * (k + 1) ≤ d := by omega
    simp [hgt]
  have hs1 : Summable (fun r : ℕ ↦ xiaZhaoTerm k (r + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_xiaZhaoTerm k)
  rw [← tsum_xiaZhaoTerm (k + 1), ← hs1.tsum_add (summable_xiaZhaoTerm (k + 1))]
  have hcongr : (fun r : ℕ ↦ xiaZhaoTerm k (r + 1) + xiaZhaoTerm (k + 1) r) =
      fun r : ℕ ↦ U r - U (r + 1) := by
    funext r; rw [xiaZhaoTerm_succ_add_xiaZhaoTerm]; simp only [U, mul_sub]
  rw [hcongr, hU_sum.tsum_sub ((summable_nat_add_iff 1).mpr hU_sum),
    hU_sum.tsum_eq_zero_add, add_sub_cancel_right]
  have hexp : k * (k + 1) / 2 + (0 + k + 2) * (k + 1) = (k + 1) * (3 * (k + 1) + 1) / 2 := by
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
    have h1 : k * (k + 1) / 2 = t := by rw [ht]; omega
    have h2 : (k + 1) * (3 * (k + 1) + 1) = 2 * (t + (k + 2) * (k + 1)) := by linarith
    rw [h1, h2, Nat.zero_add]; omega
  calc U 0 = (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2 + (0 + k + 2) * (k + 1)) *
        (Ring.inverse (finiteQPoch (k + 1)) * Ring.inverse (shiftedInfQPoch (k + 1))) := by
          simp only [U, pow_add]; ring
    _ = _ := by rw [hexp, ← pentagonal_neg_natCast, ringInverse_finiteQPoch_mul_shiftedInfQPoch]

private theorem xiaZhaoSeries_add_succ (k : ℕ) :
    xiaZhaoSeries k + xiaZhaoSeries (k + 1) =
      ((X : ℤ⟦X⟧) ^ pentagonal ((k + 1 : ℕ) : ℤ) + (X : ℤ⟦X⟧) ^ pentagonal (-((k + 1 : ℕ) : ℤ))) *
        Nat.Partition.partitionSeries ℤ := by
  have hk_eq : xiaZhaoSeries k = xiaZhaoTerm k 0 + ∑' r : ℕ, xiaZhaoTerm k (r + 1) := by
    rw [← tsum_xiaZhaoTerm k, (summable_xiaZhaoTerm k).tsum_eq_zero_add]
  rw [hk_eq, add_assoc, tsum_xiaZhaoTerm_succ_add_xiaZhaoSeries, xiaZhaoTerm_zero_right, add_mul]

/-- Xia–Zhao truncated pentagonal power-series identity:
$(X; X)_\infty^{-1} \sum_{j = -k}^k (-1)^j X^{j(3j-1)/2} = 1 + (-1)^k
\sum_{n=0}^\infty \widetilde{P}_k(n) X^n$. -/
theorem xiaZhao_truncated_pentagonal_series (k : ℕ) :
    Nat.Partition.partitionSeries ℤ *
        (∑ j ∈ Finset.Icc (-(k : ℤ)) k,
          (j.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal j) =
      1 + (-1 : ℤ⟦X⟧) ^ k * xiaZhaoSeries k := by
  induction k with
  | zero => simp [xiaZhaoSeries_zero, pentagonal_def]
  | succ k ih =>
    have hIcc : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k + 1 : ℕ) : ℤ)) (insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) k)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : (-((k + 1 : ℕ) : ℤ)) ∉
        insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) k) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(k : ℤ)) k := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Int.negOnePow_neg,
      coe_negOnePow_natCast]
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at ih ⊢
    calc Nat.Partition.partitionSeries ℤ *
            ((-1 : ℤ⟦X⟧) ^ (k + 1) * X ^ pentagonal (-((k + 1 : ℕ) : ℤ)) +
              ((-1 : ℤ⟦X⟧) ^ (k + 1) * X ^ pentagonal ((k + 1 : ℕ) : ℤ) +
                ∑ j ∈ Finset.Icc (-(k : ℤ)) k, (j.negOnePow : ℤ⟦X⟧) * X ^ pentagonal j))
        = Nat.Partition.partitionSeries ℤ *
              (∑ j ∈ Finset.Icc (-(k : ℤ)) k, (j.negOnePow : ℤ⟦X⟧) * X ^ pentagonal j) +
            (-1 : ℤ⟦X⟧) ^ (k + 1) *
              ((X ^ pentagonal ((k + 1 : ℕ) : ℤ) + X ^ pentagonal (-((k + 1 : ℕ) : ℤ))) *
                Nat.Partition.partitionSeries ℤ) := by ring
      _ = (1 + (-1 : ℤ⟦X⟧) ^ k * xiaZhaoSeries k) +
            (-1 : ℤ⟦X⟧) ^ (k + 1) * (xiaZhaoSeries k + xiaZhaoSeries (k + 1)) := by
            rw [ih, xiaZhaoSeries_add_succ]
      _ = 1 + (-1 : ℤ⟦X⟧) ^ (k + 1) * xiaZhaoSeries (k + 1) := by
            rw [pow_succ (-1 : ℤ⟦X⟧) k]; ring

/-- Expanded `tsum` form of the Xia–Zhao truncated pentagonal power-series identity. -/
theorem xiaZhao_truncated_pentagonal_series_tsum (k : ℕ) :
    Nat.Partition.partitionSeries ℤ *
        (∑ j ∈ Finset.Icc (-(k : ℤ)) k,
          (j.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal j) =
      1 + (-1 : ℤ⟦X⟧) ^ k *
        ∑' r : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ (k * (k + 1) / 2) * Ring.inverse (finiteQPoch k) *
          (PowerSeries.X : ℤ⟦X⟧) ^ ((r + k + 1) * (k + 1)) *
          Ring.inverse (shiftedInfQPoch (r + k)) := by
  rw [xiaZhao_truncated_pentagonal_series, ← xiaZhaoSeries_eq_tsum]

private theorem ringInverse_finiteQPoch_mul_qBinom {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    Ring.inverse (finiteQPoch (k + s)) * QAnalogue.qBinom (X : ℤ⟦X⟧) (k + s - 1) (k - 1) =
      Ring.inverse (finiteQPoch (k - 1)) * Ring.inverse (finiteQPoch s) *
        Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (k + s)) := by
  have hpoch : finiteQPoch (k + s) = finiteQPoch (k + s - 1) * (1 - (X : ℤ⟦X⟧) ^ (k + s)) := by
    conv_lhs => rw [show k + s = (k + s - 1) + 1 by omega]
    rw [finiteQPoch_succ, show k + s - 1 + 1 = k + s by omega]
  have hqb : QAnalogue.qBinom (X : ℤ⟦X⟧) (k + s - 1) (k - 1) *
      finiteQPoch (k - 1) * finiteQPoch s = finiteQPoch (k + s - 1) := by
    rw [finiteQPoch_def, finiteQPoch_def, finiteQPoch_def]
    simpa [show k + s - 1 - (k - 1) = s by omega] using
      QAnalogue.qBinom_mul_qPochhammer_mul_qPochhammer (X : ℤ⟦X⟧) (by omega : k - 1 ≤ k + s - 1)
  refine ((isUnit_finiteQPoch (k - 1)).mul (isUnit_finiteQPoch s)).mul_right_cancel ?_
  calc Ring.inverse (finiteQPoch (k + s)) *
          QAnalogue.qBinom X (k + s - 1) (k - 1) * (finiteQPoch (k - 1) * finiteQPoch s)
      = Ring.inverse (finiteQPoch (k + s)) *
          (QAnalogue.qBinom X (k + s - 1) (k - 1) * finiteQPoch (k - 1) * finiteQPoch s) := by ring
    _ = Ring.inverse (1 - X ^ (k + s)) *
          (Ring.inverse (finiteQPoch (k + s - 1)) * finiteQPoch (k + s - 1)) := by
          rw [hqb, hpoch, Ring.inverse_mul (Or.inl (isUnit_finiteQPoch _)), mul_assoc]
    _ = Ring.inverse (1 - X ^ (k + s)) := by
          rw [Ring.inverse_mul_cancel _ (isUnit_finiteQPoch _), mul_one]
    _ = (Ring.inverse (finiteQPoch (k - 1)) * finiteQPoch (k - 1)) *
          (Ring.inverse (finiteQPoch s) * finiteQPoch s) * Ring.inverse (1 - X ^ (k + s)) := by
          rw [Ring.inverse_mul_cancel _ (isUnit_finiteQPoch _),
            Ring.inverse_mul_cancel _ (isUnit_finiteQPoch _), one_mul, one_mul]
    _ = _ := by ring

private theorem andrewsMercaSeries_eq_tsum_xiaZhaoTerm_succ {k : ℕ} (hk : 1 ≤ k) :
    andrewsMercaSeries k = ∑' r : ℕ, xiaZhaoTerm (k - 1) (r + 1) := by
  let F : ℕ → ℕ → ℤ⟦X⟧ := fun s r ↦ (X : ℤ⟦X⟧) ^ (k.choose 2) * Ring.inverse (finiteQPoch (k - 1)) *
    ((X : ℤ⟦X⟧) ^ ((r + k + 1) * (k + s)) * Ring.inverse (finiteQPoch s))
  have hF0 : ∀ d s r, d + 1 ≤ s ∨ d + 1 ≤ r → coeff d (F s r) = 0 := by
    intro d s r hsr
    have hF_eq : F s r = (X : ℤ⟦X⟧) ^ (k.choose 2 + (r + k + 1) * (k + s)) *
        (Ring.inverse (finiteQPoch (k - 1)) * Ring.inverse (finiteQPoch s)) := by
      simp only [F, pow_add]; ring
    rw [hF_eq, coeff_X_pow_mul']
    have h1 : k + s ≤ (r + k + 1) * (k + s) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h2 : r + k + 1 ≤ (r + k + 1) * (k + s) := Nat.le_mul_of_pos_right _ (by omega)
    have hgt : ¬ k.choose 2 + (r + k + 1) * (k + s) ≤ d := by rcases hsr with hs | hr <;> omega
    simp [hgt]
  have hrow : ∀ s : ℕ, HasSum (fun r : ℕ ↦ F s r)
      ((X : ℤ⟦X⟧) ^ (k.choose 2 + (k + 1) * (k + s)) * Ring.inverse (finiteQPoch (k + s)) *
        QAnalogue.qBinom (X : ℤ⟦X⟧) (k + s - 1) (k - 1)) := by
    intro s
    have hgeom : Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (k + s)) =
        ∑' r : ℕ, (X : ℤ⟦X⟧) ^ ((k + s) * r) := by
      refine ringInverse_eq_of_mul_eq_one ?_
      simpa only [pow_mul] using
        WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
          (by simp [zero_pow (by omega : k + s ≠ 0)] : constantCoeff ((X : ℤ⟦X⟧) ^ (k + s)) = 0)
    have hsum_geom : HasSum (fun r : ℕ ↦ (X : ℤ⟦X⟧) ^ ((k + s) * r))
        (Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (k + s))) := by
      rw [hgeom]
      exact (hasSum_of_coeff_eventually_zero (· + 1) fun d r hr ↦ by
        rw [coeff_X_pow]
        have : r ≤ (k + s) * r := Nat.le_mul_of_pos_left _ (by omega)
        simp [show d ≠ (k + s) * r by omega]).summable.hasSum
    have hmul := hsum_geom.mul_left ((X : ℤ⟦X⟧) ^ (k.choose 2 + (k + 1) * (k + s)) *
      Ring.inverse (finiteQPoch (k - 1)) * Ring.inverse (finiteQPoch s))
    have hlim : (X : ℤ⟦X⟧) ^ (k.choose 2 + (k + 1) * (k + s)) *
          Ring.inverse (finiteQPoch (k - 1)) * Ring.inverse (finiteQPoch s) *
          Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (k + s)) =
        (X : ℤ⟦X⟧) ^ (k.choose 2 + (k + 1) * (k + s)) * Ring.inverse (finiteQPoch (k + s)) *
          QAnalogue.qBinom (X : ℤ⟦X⟧) (k + s - 1) (k - 1) := by
      calc (X : ℤ⟦X⟧) ^ (k.choose 2 + (k + 1) * (k + s)) *
              Ring.inverse (finiteQPoch (k - 1)) * Ring.inverse (finiteQPoch s) *
              Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (k + s))
          = (X : ℤ⟦X⟧) ^ (k.choose 2 + (k + 1) * (k + s)) *
              (Ring.inverse (finiteQPoch (k - 1)) * Ring.inverse (finiteQPoch s) *
                Ring.inverse (1 - (X : ℤ⟦X⟧) ^ (k + s))) := by ring
        _ = _ := by rw [← ringInverse_finiteQPoch_mul_qBinom hk s, ← mul_assoc]
    rw [hlim] at hmul
    refine hmul.congr_fun fun r ↦ ?_
    simp only [F]; rw [pow_add (X : ℤ⟦X⟧) (k.choose 2),
      show (r + k + 1) * (k + s) = (k + 1) * (k + s) + (k + s) * r by ring, pow_add]; ring
  have hcol : ∀ r : ℕ, HasSum (fun s : ℕ ↦ F s r) (xiaZhaoTerm (k - 1) (r + 1)) := by
    intro r
    have heul := (hasSum_pow_mul_ringInverse_finiteQPoch (r + k)).mul_left
      ((X : ℤ⟦X⟧) ^ (k.choose 2) * Ring.inverse (finiteQPoch (k - 1)) *
        (X : ℤ⟦X⟧) ^ ((r + k + 1) * k))
    have htri : (k - 1) * (k - 1 + 1) / 2 = k.choose 2 := by
      rw [show k - 1 + 1 = k by omega, Nat.mul_comm, ← Nat.choose_two_right]
    have hlim : (X : ℤ⟦X⟧) ^ (k.choose 2) * Ring.inverse (finiteQPoch (k - 1)) *
          (X : ℤ⟦X⟧) ^ ((r + k + 1) * k) * Ring.inverse (shiftedInfQPoch (r + k)) =
        xiaZhaoTerm (k - 1) (r + 1) := by
      simp only [xiaZhaoTerm]; rw [htri, show r + 1 + (k - 1) + 1 = r + k + 1 by omega,
        show k - 1 + 1 = k by omega, show r + 1 + (k - 1) = r + k by omega]
    rw [hlim] at heul
    refine heul.congr_fun fun s ↦ ?_
    simp only [F]
    rw [show (r + k + 1) * (k + s) = (r + k + 1) * k + (r + k + 1) * s by ring, pow_add]; ring
  ext d
  have hLHS : coeff d (andrewsMercaSeries k) =
      ∑ s ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (d + 1), coeff d (F s r) := by
    rw [coeff_of_hasSum_range (hasSum_andrewsMercaSeries hk) d (d + 1) fun s hs ↦ by
      rw [mul_assoc, coeff_X_pow_mul']
      have : k + s ≤ (k + 1) * (k + s) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
      simp [show ¬ k.choose 2 + (k + 1) * (k + s) ≤ d by omega]]
    exact Finset.sum_congr rfl fun s _ ↦
      coeff_of_hasSum_range (hrow s) d (d + 1) fun r hr ↦ hF0 d s r (Or.inr hr)
  have hRHS : coeff d (∑' r : ℕ, xiaZhaoTerm (k - 1) (r + 1)) =
      ∑ r ∈ Finset.range (d + 1), ∑ s ∈ Finset.range (d + 1), coeff d (F s r) := by
    have hs_tail := ((summable_nat_add_iff 1).mpr (summable_xiaZhaoTerm (k - 1))).hasSum
    rw [coeff_of_hasSum_range hs_tail d (d + 1) fun r hr ↦ by
      rw [coeff_of_hasSum_range (hcol r) d (d + 1) fun s hs ↦ hF0 d s r (Or.inl hs)]
      exact Finset.sum_eq_zero fun s _ ↦ hF0 d s r (Or.inr hr)]
    exact Finset.sum_congr rfl fun r _ ↦
      coeff_of_hasSum_range (hcol r) d (d + 1) fun s hs ↦ hF0 d s r (Or.inl hs)
  rw [hLHS, hRHS, Finset.sum_comm]

/-- Generating-series sum identity for $k \ge 1$:
$\sum_{n=0}^\infty M_k(n) X^n + \sum_{n=0}^\infty \widetilde{P}_k(n) X^n =
X^{k(3k+1)/2} (X; X)_\infty^{-1}$. -/
theorem andrewsMercaSeries_add_xiaZhaoSeries {k : ℕ} (hk : 1 ≤ k) :
    andrewsMercaSeries k + xiaZhaoSeries k =
      (PowerSeries.X : ℤ⟦X⟧) ^ (k * (3 * k + 1) / 2) * Nat.Partition.partitionSeries ℤ := by
  rw [andrewsMercaSeries_eq_tsum_xiaZhaoTerm_succ hk]
  have h := tsum_xiaZhaoTerm_succ_add_xiaZhaoSeries (k - 1)
  rwa [show k - 1 + 1 = k by omega, pentagonal_neg_natCast] at h

/-- Andrews–Merca truncated pentagonal power-series identity: for $k \ge 1$,
$(-1)^{k-1} (X; X)_\infty^{-1} \sum_{j = 1 - k}^k (-1)^j X^{j(3j-1)/2} = (-1)^{k-1} +
\sum_{n=0}^\infty M_k(n) X^n$. -/
theorem andrews_merca_truncated_pentagonal_series {k : ℕ} (hk : 1 ≤ k) :
    (-1 : ℤ⟦X⟧) ^ (k - 1) * Nat.Partition.partitionSeries ℤ *
        (∑ j ∈ Finset.Icc (1 - (k : ℤ)) k,
          (j.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal j) =
      (-1 : ℤ⟦X⟧) ^ (k - 1) + andrewsMercaSeries k := by
  have hIcc : Finset.Icc (-(k : ℤ)) k = insert (-(k : ℤ)) (Finset.Icc (1 - (k : ℤ)) k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (-(k : ℤ)) ∉ Finset.Icc (1 - (k : ℤ)) k := by simp only [Finset.mem_Icc]; omega
  have hxz := xiaZhao_truncated_pentagonal_series k
  rw [hIcc, Finset.sum_insert hnot, Int.negOnePow_neg, coe_negOnePow_natCast,
    pentagonal_neg_natCast, zsmul_eq_mul] at hxz
  push_cast at hxz
  have hsub : Nat.Partition.partitionSeries ℤ *
      (∑ j ∈ Finset.Icc (1 - (k : ℤ)) k, (j.negOnePow : ℤ) • (X : ℤ⟦X⟧) ^ pentagonal j) =
      1 - (-1 : ℤ⟦X⟧) ^ k * andrewsMercaSeries k := by
    linear_combination hxz + (-1 : ℤ⟦X⟧) ^ k * andrewsMercaSeries_add_xiaZhaoSeries hk
  have hsign : (-1 : ℤ⟦X⟧) ^ (k - 1) * (-1 : ℤ⟦X⟧) ^ k = -1 := by
    calc (-1 : ℤ⟦X⟧) ^ (k - 1) * (-1 : ℤ⟦X⟧) ^ k
        = (-1 : ℤ⟦X⟧) ^ (k - 1) * ((-1 : ℤ⟦X⟧) ^ (k - 1) * (-1)) := by
            rw [← pow_succ, show k - 1 + 1 = k by omega]
      _ = -(((-1 : ℤ⟦X⟧) ^ (k - 1)) ^ 2) := by ring
      _ = -1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  calc (-1 : ℤ⟦X⟧) ^ (k - 1) * Nat.Partition.partitionSeries ℤ *
          (∑ j ∈ Finset.Icc (1 - (k : ℤ)) k, (j.negOnePow : ℤ) • (X : ℤ⟦X⟧) ^ pentagonal j)
      = (-1 : ℤ⟦X⟧) ^ (k - 1) * (1 - (-1 : ℤ⟦X⟧) ^ k * andrewsMercaSeries k) := by
          rw [mul_assoc, hsub]
    _ = (-1 : ℤ⟦X⟧) ^ (k - 1) -
          ((-1 : ℤ⟦X⟧) ^ (k - 1) * (-1 : ℤ⟦X⟧) ^ k) * andrewsMercaSeries k := by ring
    _ = (-1 : ℤ⟦X⟧) ^ (k - 1) + andrewsMercaSeries k := by rw [hsign]; ring

/-- Expanded `tsum` form of the Andrews–Merca truncated pentagonal power-series identity for
$k \ge 1$. -/
theorem andrews_merca_truncated_pentagonal_series_tsum {k : ℕ} (hk : 1 ≤ k) :
    (-1 : ℤ⟦X⟧) ^ (k - 1) * Nat.Partition.partitionSeries ℤ *
        (∑ j ∈ Finset.Icc (1 - (k : ℤ)) k,
          (j.negOnePow : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal j) =
      (-1 : ℤ⟦X⟧) ^ (k - 1) +
        ∑' s : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ (k.choose 2 + (k + 1) * (k + s)) *
          Ring.inverse (finiteQPoch (k + s)) *
          QAnalogue.qBinom (PowerSeries.X : ℤ⟦X⟧) (k + s - 1) (k - 1) := by
  rw [andrews_merca_truncated_pentagonal_series hk, ← andrewsMercaSeries_eq_tsum hk]

private theorem coeff_X_pow_mul_partitionSeries (m n : ℕ) :
    coeff n ((X : ℤ⟦X⟧) ^ m * Nat.Partition.partitionSeries ℤ) =
      Int.extendZero (fun r ↦ (Fintype.card r.Partition : ℤ)) ((n : ℤ) - (m : ℤ)) := by
  rw [coeff_X_pow_mul']
  split_ifs with hle
  · rw [Nat.Partition.coeff_partitionSeries, Int.extendZero_of_nonneg _ (by omega),
      show (n : ℤ) - (m : ℤ) = ((n - m : ℕ) : ℤ) by omega, Int.toNat_natCast]
  · rw [Int.extendZero_of_neg _ (by omega)]

/-- Partition-count decomposition $p(n - k(3k+1)/2) = M_k(n) + \widetilde{P}_k(n)$ for all
$k \ge 1$ and $n \ge 0$. -/
theorem andrewsMercaCount_add_xiaZhaoCount {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Int.extendZero (fun r ↦ (Fintype.card r.Partition : ℤ))
        ((n : ℤ) - (k : ℤ) * (3 * (k : ℤ) + 1) / 2) =
      (andrewsMercaCount k n : ℤ) + (xiaZhaoCount k n : ℤ) := by
  have hc := congrArg (coeff n) (andrewsMercaSeries_add_xiaZhaoSeries hk)
  rw [map_add, coeff_andrewsMercaSeries, coeff_xiaZhaoSeries, coeff_X_pow_mul_partitionSeries] at hc
  have hexp : ((k * (3 * k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * (3 * (k : ℤ) + 1) / 2 := by
    rw [← pentagonal_neg_natCast, natCast_pentagonal]; congr 1; ring
  rw [← hexp]; exact hc.symm

/-- Truncated pentagonal partition-count formula for $M_k(n)$: for $k \ge 1$ and $n \ge 1$,
$(-1)^{k-1} \sum_{j = 1 - k}^k (-1)^j p(n - j(3j-1)/2) = M_k(n)$. -/
theorem andrews_merca_combinatorial_sum {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (-1 : ℤ) ^ (k - 1) *
        ∑ j ∈ Finset.Icc (1 - (k : ℤ)) k,
          (j.negOnePow : ℤ) *
            Int.extendZero (fun r ↦ (Fintype.card r.Partition : ℤ))
              ((n : ℤ) - j * (3 * j - 1) / 2) =
      (andrewsMercaCount k n : ℤ) := by
  have hc := congrArg (coeff n) (andrews_merca_truncated_pentagonal_series hk)
  have hC : (C ((-1 : ℤ) ^ (k - 1)) : ℤ⟦X⟧) = (-1 : ℤ⟦X⟧) ^ (k - 1) := by simp
  have hc_const : coeff n ((-1 : ℤ⟦X⟧) ^ (k - 1)) = 0 := by
    rw [← hC, coeff_C]; simp [show n ≠ 0 by omega]
  rw [map_add, hc_const, zero_add, coeff_andrewsMercaSeries, mul_assoc, ← hC, coeff_C_mul,
    Finset.mul_sum, map_sum] at hc
  rw [← hc]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : Nat.Partition.partitionSeries ℤ * ((j.negOnePow : ℤ) • (X : ℤ⟦X⟧) ^ pentagonal j) =
      C (j.negOnePow : ℤ) * ((X : ℤ⟦X⟧) ^ pentagonal j * Nat.Partition.partitionSeries ℤ) := by
    rw [zsmul_eq_mul, show ((j.negOnePow : ℤ) : ℤ⟦X⟧) = C (j.negOnePow : ℤ) by simp]; ring
  rw [hterm, coeff_C_mul, coeff_X_pow_mul_partitionSeries, natCast_pentagonal]

/-- Negated-index truncated pentagonal formula for $M_k(n)$: for $k \ge 1$ and $n \ge 1$,
$(-1)^{k-1} \sum_{j = -k}^{k - 1} (-1)^j p(n - j(3j+1)/2) = M_k(n)$. -/
theorem andrews_merca_combinatorial_sum_add {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (-1 : ℤ) ^ (k - 1) *
        ∑ j ∈ Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1),
          (j.negOnePow : ℤ) *
            Int.extendZero (fun r ↦ (Fintype.card r.Partition : ℤ))
              ((n : ℤ) - j * (3 * j + 1) / 2) =
      (andrewsMercaCount k n : ℤ) := by
  rw [← andrews_merca_combinatorial_sum hk hn]; congr 1
  refine Finset.sum_nbij' (fun j ↦ -j) (fun j ↦ -j)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) fun j _ ↦ ?_
  rw [Int.negOnePow_neg]; congr 3; ring

/-- Counterexample showing that at $k = 1, n = 1$, the unadjusted sum
$(-1)^k \sum_{j=1-k}^k (-1)^j p(n - j(3j+1)/2)$ evaluates to $-1$, whereas $M_1(1) = 0$. -/
theorem remark_two_printed_formula_counterexample :
    ((-1 : ℤ) ^ (1 : ℕ) *
        ∑ j ∈ Finset.Icc (1 - ((1 : ℕ) : ℤ)) (1 : ℕ),
          (j.negOnePow : ℤ) *
            Int.extendZero (fun r ↦ (Fintype.card r.Partition : ℤ))
              (((1 : ℕ) : ℤ) - j * (3 * j + 1) / 2) = -1) ∧
      andrewsMercaCount 1 1 = 0 ∧
      (-1 : ℤ) ^ (1 : ℕ) *
        ∑ j ∈ Finset.Icc (1 - ((1 : ℕ) : ℤ)) (1 : ℕ),
          (j.negOnePow : ℤ) *
            Int.extendZero (fun r ↦ (Fintype.card r.Partition : ℤ))
              (((1 : ℕ) : ℤ) - j * (3 * j + 1) / 2) ≠
        (andrewsMercaCount 1 1 : ℤ) := by
  have hp1 : Fintype.card (1 : ℕ).Partition = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨Nat.Partition.indiscrete 1, fun p ↦ Nat.Partition.ext
      (by rw [Nat.Partition.partition_one_parts p, Nat.Partition.indiscrete_parts (by decide)])⟩
  have hsum : (-1 : ℤ) ^ (1 : ℕ) * ∑ j ∈ Finset.Icc (1 - ((1 : ℕ) : ℤ)) (1 : ℕ),
      (j.negOnePow : ℤ) * Int.extendZero (fun r ↦ (Fintype.card r.Partition : ℤ))
        (((1 : ℕ) : ℤ) - j * (3 * j + 1) / 2) = -1 := by
    rw [show Finset.Icc (1 - ((1 : ℕ) : ℤ)) (1 : ℕ) = {0, 1} by decide, Finset.sum_pair (by decide),
      show (((1 : ℕ) : ℤ) - (0 : ℤ) * (3 * 0 + 1) / 2) = ((1 : ℕ) : ℤ) by decide,
      show (((1 : ℕ) : ℤ) - (1 : ℤ) * (3 * 1 + 1) / 2) = -1 by decide,
      Int.extendZero_natCast, hp1, Int.extendZero_of_neg _ (by decide)]
    decide
  have ham : andrewsMercaCount 1 1 = 0 := by
    rw [andrewsMercaCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hnk := (isAndrewsMercaPartition_iff.mp (mem_andrewsMercaSet_iff.mp hp)).2.1
    rw [Nat.Partition.partition_one_parts p] at hnk
    exact hnk (Multiset.mem_singleton_self 1)
  exact ⟨hsum, ham, by rw [hsum, ham]; decide⟩

/-- Characterization of $M_k(n)$ inside $\widetilde{\mathcal{P}}_{k-1}(n)$: for $k \ge 2$,
$M_k(n)$ equals the number of partitions in $\widetilde{\mathcal{P}}_{k-1}(n)$ that do not have
parts equal to $k$. -/
theorem andrewsMercaCount_eq_card_xiaZhaoSet_notMem {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    andrewsMercaCount k n = #{μ ∈ xiaZhaoSet (k - 1) n | k ∉ μ.parts} := by
  have hk1 : 1 ≤ k := by omega
  have hseries := congrArg (coeff n) (andrewsMercaSeries_eq_tsum_xiaZhaoTerm_succ hk1)
  rw [coeff_andrewsMercaSeries] at hseries
  have hs_tail := ((summable_nat_add_iff 1).mpr (summable_xiaZhaoTerm (k - 1))).hasSum
  have hc_rhs : coeff n (∑' r : ℕ, xiaZhaoTerm (k - 1) (r + 1)) =
      ∑ r ∈ Finset.range (n + 1), coeff n (xiaZhaoTerm (k - 1) (r + 1)) :=
    coeff_of_hasSum_range hs_tail n (n + 1) fun r hr ↦ by
      have hterm : xiaZhaoTerm (k - 1) (r + 1) = (X : ℤ⟦X⟧) ^ ((k - 1) * k / 2 + (r + k + 1) * k) *
          (Ring.inverse (finiteQPoch (k - 1)) * Ring.inverse (shiftedInfQPoch (r + k))) := by
        simp only [xiaZhaoTerm, pow_add]
        rw [show k - 1 + 1 = k by omega, show r + 1 + (k - 1) + 1 = r + k + 1 by omega,
          show r + 1 + (k - 1) = r + k by omega]; ring
      rw [hterm, coeff_X_pow_mul']
      have : r + k + 1 ≤ (r + k + 1) * k := Nat.le_mul_of_pos_right _ hk1
      simp [show ¬ (k - 1) * k / 2 + (r + k + 1) * k ≤ n by omega]
  rw [hc_rhs] at hseries
  have hmaps : ∀ μ ∈ (xiaZhaoSet (k - 1) n).filter (fun μ ↦ k ∉ μ.parts),
      xiaZhaoMinGt (k - 1) μ - (k + 1) ∈ Finset.range (n + 1) := by
    intro μ hμ; obtain ⟨hμX, _⟩ := Finset.mem_filter.mp hμ
    have hgt := (isXiaZhaoPartition_iff_minGt.mp (mem_xiaZhaoSet_iff.mp hμX)).2.1
    have hle := μ.le_of_mem_parts ((xiaZhaoMinGt_eq_iff hgt).mp rfl).1
    rw [Finset.mem_range]; omega
  have hcard : #{μ ∈ xiaZhaoSet (k - 1) n | k ∉ μ.parts} =
      ∑ r ∈ Finset.range (n + 1),
        #((xiaZhaoSet (k - 1) n).filter fun μ ↦ xiaZhaoMinGt (k - 1) μ = r + 1 + (k - 1) + 1) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1; ext μ; simp only [Finset.mem_filter]; constructor
    · rintro ⟨⟨hμX, hnk⟩, _⟩
      have hgt := (isXiaZhaoPartition_iff_minGt.mp (mem_xiaZhaoSet_iff.mp hμX)).2.1
      have hne : xiaZhaoMinGt (k - 1) μ ≠ k :=
        fun heq ↦ hnk (heq ▸ ((xiaZhaoMinGt_eq_iff hgt).mp rfl).1)
      exact ⟨hμX, by omega⟩
    · rintro ⟨hμX, heq⟩
      have hgt := (isXiaZhaoPartition_iff_minGt.mp (mem_xiaZhaoSet_iff.mp hμX)).2.1
      refine ⟨⟨hμX, fun hk_mem ↦ ?_⟩, by omega⟩
      have hle := ((xiaZhaoMinGt_eq_iff hgt).mp rfl).2 k hk_mem (by omega); omega
  refine Nat.cast_injective (R := ℤ) ?_
  rw [hseries, hcard, Nat.cast_sum]
  exact Finset.sum_congr rfl fun r _ ↦ coeff_xiaZhaoTerm_eq_card_fiber (k - 1) (r + 1) n

end Papers.arxiv_2203_02061
