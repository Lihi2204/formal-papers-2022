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

public import Papers.arxiv_2212_05747.DyadicBlocks

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Optimal Periodic $L_2$-Discrepancy and Diaphony Bounds for Higher-Order Digital Sequences

This module proves the main theorems of Pillichshammer (`arXiv:2212.05747v1`):

1. **General order-$\alpha$ ($\alpha \ge 5$) upper-triangular bound**: combines the coupled
   dual-net discrepancy estimate (`seqPeriodicL2Discrepancy_sq_le_dualPairSum`) with geometric
   decay (`exists_dualPairSum_const`) to bound $L_{2,N}^{\mathrm{per}}(\mathcal{S}_d)$ by
   $K_d N^{-1} (\log N)^{(d-1)/2} \sqrt{S(N)}$.
2. **Theorems 1 and 2**: proves Theorem 2 for digit-interlaced Sobol'/Niederreiter sequences
   of order $\alpha \ge 5$ (generalized to all $d \ge 1$) and deduces Theorem 1 for the explicit
   sequence `interlacedSobolSeq d 5` in $[0, 1)^d$.
3. **Zinterhof diaphony equivalence and corollaries**: defines Zinterhof's $\rho(\mathbf{h})$-
   weighted diaphony $F_N$, proves $L_{2,N}^{\mathrm{per}}(\mathcal{P}) \asymp_d
   F_N(\mathcal{P})$ with explicit constants, and derives optimal diaphony bounds for both
   Zinterhof diaphony and `NumberTheory.Discrepancy.diaphony`.

## Main declarations

- `Papers.arxiv_2212_05747.seqPeriodicL2Discrepancy_le_of_orderFive`: general order-$\alpha$
  ($\alpha \ge 5$) upper-triangular periodic $L_2$-discrepancy upper bound.
- `theorem_two_periodicL2Discrepancy`, `theorem_one_periodicL2Discrepancy`: main periodic
  $L_2$-discrepancy theorems (compiled Theorem 9 / paper Theorem 2, and compiled Theorem 2 /
  paper Theorem 1).
- `zinterhofRho1D`, `zinterhofRho`, `zinterhofDiaphony`, `seqZinterhofDiaphony`,
  `periodicL2Discrepancy_asymp_zinterhofDiaphony`, `theorem_one_diaphony`: Zinterhof diaphony
  equivalence and optimal diaphony bounds.
- `mainTheorems_witness_dimTwo`: joint intended-domain witness in dimension $d = 2$.

## Source correspondence

- `main.tex` (`arXiv:2212.05747v1`):
  - Section 1 (lines 111--131): `zinterhofRho1D`, `zinterhofRho`, `zinterhofDiaphony`,
    `periodicL2Discrepancy_asymp_zinterhofDiaphony`.
  - Section 1, compiled Theorem 2 / paper Theorem 1 (lines 153--159):
    `theorem_one_periodicL2Discrepancy`, `theorem_one_diaphony`.
  - Section 2, compiled Theorem 9 / paper Theorem 2 (lines 282--287):
    `theorem_two_periodicL2Discrepancy`.
  - Section 3, proof of compiled Theorem 9 / paper Theorem 2 (lines 491--498):
    `seqPeriodicL2Discrepancy_le_of_orderFive`.

-/

public section

open scoped BigOperators Polynomial
open MeasureTheory Set

namespace Papers.arxiv_2212_05747

/-! ### 1. General Order-5 Upper-Triangular Discrepancy Bound and Theorems 1 & 2 -/

private lemma sum_inv_two_pow_div_sixteen_le (K : ℕ) :
    ∑ a ∈ Finset.range (16 * K), (1 : ℝ) / (2 : ℝ) ^ (a / 16) ≤ 32 := by
  have hsplit : ∑ a ∈ Finset.range (16 * K), (1 : ℝ) / (2 : ℝ) ^ (a / 16) =
      16 * ∑ q ∈ Finset.range K, (1 / 2 : ℝ) ^ q := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih,
        Finset.sum_range_succ (f := fun q ↦ (1 / 2 : ℝ) ^ q) k, mul_add]
      congr 1
      have hconst : ∑ x ∈ Finset.range 16, (1 : ℝ) / (2 : ℝ) ^ ((16 * k + x) / 16) =
          ∑ _x ∈ Finset.range 16, (1 / 2 : ℝ) ^ k := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hlt : x < 16 := Finset.mem_range.mp hx
        have hdiv : (16 * k + x) / 16 = k := by omega
        rw [hdiv, one_div_pow]
      rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num
  have hgeom : ∑ q ∈ Finset.range K, (1 / 2 : ℝ) ^ q ≤ 2 := by
    have hs : Summable (fun q : ℕ ↦ (1 / 2 : ℝ) ^ q) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (hs.sum_le_tsum (Finset.range K) (fun _ _ ↦ by positivity)).trans
      (by rw [tsum_geometric_two])
  linarith

/-- General periodic $L_2$-discrepancy upper bound for any order-$\alpha$ ($\alpha \ge 5$)
digital $(t, d)$-sequence over $\mathbb{Z}_2$ whose generating matrices satisfy the
upper-triangular sparsity condition $c_{j, k, l} = 0$ for $k \ge \alpha (l + 1)$. -/
theorem seqPeriodicL2Discrepancy_le_of_orderFive {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {α : ℕ} {C : DigitalSeqMatrix d}, 5 ≤ α → IsOrderAlphaDigitalSeq α t C →
        (∀ (j : Fin d) (k l : ℕ), α * (l + 1) ≤ k → C.entry j k l = 0) →
        ∀ N : ℕ, 2 ≤ N →
          seqPeriodicL2Discrepancy (digitalSeqPoint C) N ≤
            K * ((Real.log N) ^ (((d : ℝ) - 1) / 2) / (N : ℝ)) *
              Real.sqrt (binaryDigitSum N) := by
  obtain ⟨M, hMpos, hM⟩ := exists_dualPairSum_const hd t
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Csq : ℝ := ((2 : ℝ) ^ d / (3 : ℝ) ^ d) * (64 * M * (2 / Real.log 2) ^ (d - 1))
  have hCsq_pos : 0 < Csq := by positivity
  refine ⟨Real.sqrt Csq, Real.sqrt_pos.mpr hCsq_pos, ?_⟩
  intro α C hα hC hzero N hN
  let B := QMC.nonzeroDigitPositions 2 N
  let F : ℕ → ℕ → ℝ := fun m₁ m₂ ↦
    (2 : ℝ) ^ (m₁ + m₂) *
      ∑' p : dualPairSet C α m₁ m₂, (1 : ℝ) / (2 : ℝ) ^ (muWeight p.1.1 + muWeight p.1.2)
  have hF_nn (m₁ m₂ : ℕ) : 0 ≤ F m₁ m₂ :=
    mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
  have hF_symm (m₁ m₂ : ℕ) : F m₁ m₂ = F m₂ m₁ := by
    let sw : dualPairSet C α m₁ m₂ ≃ dualPairSet C α m₂ m₁ :=
      ⟨fun p ↦ ⟨p.1.swap, by
          obtain ⟨h1, h2, hr⟩ := mem_dualPairSet.mp p.2
          exact mem_dualPairSet.mpr ⟨h2, h1, by rw [rhoMulti_symm]; exact hr⟩⟩,
       fun p ↦ ⟨p.1.swap, by
          obtain ⟨h1, h2, hr⟩ := mem_dualPairSet.mp p.2
          exact mem_dualPairSet.mpr ⟨h2, h1, by rw [rhoMulti_symm]; exact hr⟩⟩,
       fun p ↦ Subtype.ext (Prod.swap_swap p.1),
       fun p ↦ Subtype.ext (Prod.swap_swap p.1)⟩
    simp only [F, add_comm m₁ m₂]
    congr 1
    have h1 := sw.tsum_eq (fun p : dualPairSet C α m₂ m₁ ↦
      (1 : ℝ) / (2 : ℝ) ^ (muWeight p.1.1 + muWeight p.1.2))
    rw [← h1]
    exact tsum_congr fun p ↦ by simp [sw, add_comm]
  have hdouble_split :
      ∑ m₁ ∈ B, ∑ m₂ ∈ B, F m₁ m₂ ≤
        2 * ∑ m₁ ∈ B, ∑ m₂ ∈ B.filter (fun m₂ ↦ m₂ ≤ m₁), F m₁ m₂ := by
    have hsplit_inner : ∑ m₁ ∈ B, ∑ m₂ ∈ B, F m₁ m₂ ≤
        (∑ m₁ ∈ B, ∑ m₂ ∈ B.filter (fun m₂ ↦ m₂ ≤ m₁), F m₁ m₂) +
        (∑ m₁ ∈ B, ∑ m₂ ∈ B.filter (fun m₂ ↦ m₁ ≤ m₂), F m₁ m₂) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m₁ _ ↦ ?_
      have h1 : ∑ m₂ ∈ B, F m₁ m₂ =
          (∑ m₂ ∈ B.filter (fun m₂ ↦ m₂ ≤ m₁), F m₁ m₂) +
          (∑ m₂ ∈ B.filter (fun m₂ ↦ ¬ m₂ ≤ m₁), F m₁ m₂) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [h1]
      refine add_le_add le_rfl ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m₂ hm₂ ↦ ?_) (fun _ _ _ ↦ hF_nn _ _)
      obtain ⟨hm₂B, hnot⟩ := Finset.mem_filter.mp hm₂
      exact Finset.mem_filter.mpr ⟨hm₂B, by omega⟩
    have hswap : ∑ m₁ ∈ B, ∑ m₂ ∈ B.filter (fun m₂ ↦ m₁ ≤ m₂), F m₁ m₂ =
        ∑ m₁ ∈ B, ∑ m₂ ∈ B.filter (fun m₂ ↦ m₂ ≤ m₁), F m₁ m₂ := by
      have h1 : ∀ a b : ℕ, ∑ x ∈ B, ∑ y ∈ B.filter (fun y ↦ x ≤ y), F x y =
          ∑ y ∈ B, ∑ x ∈ B.filter (fun x ↦ x ≤ y), F y x := fun _ _ ↦ by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
          split_ifs <;> [exact hF_symm x y; rfl]
      exact h1 0 0
    linarith [hsplit_inner, hswap]
  have hinner_bd (m₁ : ℕ) (hm₁ : m₁ ∈ B) :
      ∑ m₂ ∈ B.filter (fun m₂ ↦ m₂ ≤ m₁), F m₁ m₂ ≤
        32 * M * ((2 / Real.log 2) ^ (d - 1) * (Real.log N) ^ (d - 1)) := by
    have hm₁_le : m₁ ≤ Nat.log 2 N := by
      have hm₁' : m₁ ∈ QMC.nonzeroDigitPositions 2 N := hm₁
      rw [QMC.nonzeroDigitPositions_def] at hm₁'
      have hlt : m₁ < QMC.digitLen 2 N := Finset.mem_range.mp (Finset.mem_filter.mp hm₁').1
      rw [QMC.digitLen_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at hlt
      omega
    have hm₁_log : (m₁ + 1 : ℝ) ≤ (2 / Real.log 2) * Real.log N := by
      have hcast : (m₁ + 1 : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m₁ + 1 ≤ Nat.log 2 N + 1)
      exact hcast.trans (natLog_add_one_le_const_mul_log hN)
    have hm₁_pow :
        (m₁ + 1 : ℝ) ^ (d - 1) ≤ (2 / Real.log 2) ^ (d - 1) * (Real.log N) ^ (d - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hm₁_log _
    have hgeom32 :
        ∑ m₂ ∈ B.filter (fun m₂ ↦ m₂ ≤ m₁), (1 : ℝ) / (2 : ℝ) ^ ((m₁ - m₂) / 16) ≤ 32 := by
      have hsub : ∑ m₂ ∈ B.filter (fun m₂ ↦ m₂ ≤ m₁), (1 : ℝ) / (2 : ℝ) ^ ((m₁ - m₂) / 16) =
          ∑ a ∈ (B.filter (fun m₂ ↦ m₂ ≤ m₁)).image (fun m₂ ↦ m₁ - m₂),
            (1 : ℝ) / (2 : ℝ) ^ (a / 16) := by
        symm
        refine Finset.sum_image fun x hx y hy hxy ↦ ?_
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        omega
      rw [hsub]
      have hsub_rng : (B.filter (fun m₂ ↦ m₂ ≤ m₁)).image (fun m₂ ↦ m₁ - m₂) ⊆
          Finset.range (16 * (m₁ + 1)) := by
        intro a ha
        obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_range.mpr (by omega)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_rng (fun _ _ _ ↦ by positivity)).trans
        (sum_inv_two_pow_div_sixteen_le (m₁ + 1))
    calc ∑ m₂ ∈ B.filter (fun m₂ ↦ m₂ ≤ m₁), F m₁ m₂
        ≤ ∑ m₂ ∈ B.filter (fun m₂ ↦ m₂ ≤ m₁),
            M * ((m₁ + 1 : ℝ) ^ (d - 1) / (2 : ℝ) ^ ((m₁ - m₂) / 16)) := by
          refine Finset.sum_le_sum fun m₂ hm₂ ↦ ?_
          exact (hM hα hC (Finset.mem_filter.mp hm₂).2).2.2
      _ = M * (m₁ + 1 : ℝ) ^ (d - 1) *
            ∑ m₂ ∈ B.filter (fun m₂ ↦ m₂ ≤ m₁), (1 : ℝ) / (2 : ℝ) ^ ((m₁ - m₂) / 16) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₂ _ ↦ by ring
      _ ≤ M * ((2 / Real.log 2) ^ (d - 1) * (Real.log N) ^ (d - 1)) * 32 := by
          have h1 : M * (m₁ + 1 : ℝ) ^ (d - 1) ≤
              M * ((2 / Real.log 2) ^ (d - 1) * (Real.log N) ^ (d - 1)) := by gcongr
          have h2 : ∑ m₂ ∈ B.filter (fun m₂ ↦ m₂ ≤ m₁),
              (1 : ℝ) / (2 : ℝ) ^ ((m₁ - m₂) / 16) ≥ 0 :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          have h3 : 0 ≤ M * ((2 / Real.log 2) ^ (d - 1) * (Real.log N) ^ (d - 1)) := by
            have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
            positivity
          nlinarith
      _ = 32 * M * ((2 / Real.log 2) ^ (d - 1) * (Real.log N) ^ (d - 1)) := by ring
  have hsq_bd : (seqPeriodicL2Discrepancy (digitalSeqPoint C) N) ^ 2 ≤
      Csq * ((Real.log N) ^ (d - 1) / (N : ℝ) ^ 2) * (binaryDigitSum N : ℝ) := by
    have hstep1 := seqPeriodicL2Discrepancy_sq_le_dualPairSum hd hα hC hzero N
    have hdouble_bd : ∑ m₁ ∈ B, ∑ m₂ ∈ B, F m₁ m₂ ≤
        (64 * M * (2 / Real.log 2) ^ (d - 1)) * (Real.log N) ^ (d - 1) *
          (binaryDigitSum N : ℝ) := by
      have hsum_m1 : ∑ m₁ ∈ B, ∑ m₂ ∈ B.filter (fun m₂ ↦ m₂ ≤ m₁), F m₁ m₂ ≤
          ∑ _m₁ ∈ B, 32 * M * ((2 / Real.log 2) ^ (d - 1) * (Real.log N) ^ (d - 1)) :=
        Finset.sum_le_sum fun m₁ hm₁ ↦ hinner_bd m₁ hm₁
      rw [Finset.sum_const, nsmul_eq_mul, ← binaryDigitSum_def] at hsum_m1
      linarith [hdouble_split, hsum_m1]
    calc (seqPeriodicL2Discrepancy (digitalSeqPoint C) N) ^ 2
        ≤ ((2 : ℝ) ^ d / ((3 : ℝ) ^ d * (N : ℝ) ^ 2)) * ∑ m₁ ∈ B, ∑ m₂ ∈ B, F m₁ m₂ := hstep1
      _ ≤ ((2 : ℝ) ^ d / ((3 : ℝ) ^ d * (N : ℝ) ^ 2)) *
            ((64 * M * (2 / Real.log 2) ^ (d - 1)) * (Real.log N) ^ (d - 1) *
              (binaryDigitSum N : ℝ)) := by gcongr
      _ = Csq * ((Real.log N) ^ (d - 1) / (N : ℝ) ^ 2) * (binaryDigitSum N : ℝ) := by
          simp only [Csq]; ring
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hrpow_sq : ((Real.log N) ^ (((d : ℝ) - 1) / 2)) ^ 2 = (Real.log N) ^ (d - 1) := by
    rw [← Real.rpow_natCast ((Real.log N) ^ (((d : ℝ) - 1) / 2)) 2,
      ← Real.rpow_mul hlogN_pos.le]
    have hexp : (((d : ℝ) - 1) / 2) * (2 : ℕ) = ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hd, Nat.cast_one]; push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hsqrt_rhs :
      Real.sqrt (Csq * ((Real.log N) ^ (d - 1) / (N : ℝ) ^ 2) * (binaryDigitSum N : ℝ)) =
        Real.sqrt Csq * ((Real.log N) ^ (((d : ℝ) - 1) / 2) / (N : ℝ)) *
          Real.sqrt (binaryDigitSum N) := by
    rw [← hrpow_sq, ← div_pow, Real.sqrt_mul (by positivity), Real.sqrt_mul hCsq_pos.le,
      Real.sqrt_sq (by positivity)]
  calc seqPeriodicL2Discrepancy (digitalSeqPoint C) N
      = Real.sqrt ((seqPeriodicL2Discrepancy (digitalSeqPoint C) N) ^ 2) :=
        (Real.sqrt_sq (seqPeriodicL2Discrepancy_nonneg _ _)).symm
    _ ≤ Real.sqrt (Csq * ((Real.log N) ^ (d - 1) / (N : ℝ) ^ 2) * (binaryDigitSum N : ℝ)) :=
        Real.sqrt_le_sqrt hsq_bd
    _ = Real.sqrt Csq * ((Real.log N) ^ (((d : ℝ) - 1) / 2) / (N : ℝ)) *
          Real.sqrt (binaryDigitSum N) := hsqrt_rhs

/-- Optimal periodic $L_2$-discrepancy bound for digit-interlaced Sobol'/Niederreiter
higher-order digital sequences: for every $d \ge 1$ and $\alpha \ge 5$, there is a constant
$K > 0$ depending only on $d$ and $\alpha$ such that for any Sobol' generating-polynomial tuple
`p` of length $\alpha d$, the interlaced sequence $\mathscr{D}_\alpha^d(\mathcal{S}_{\alpha d})$
satisfies $L_{2,N}^{\mathrm{per}} \le K N^{-1} (\log N)^{(d-1)/2} \sqrt{S(N)}$ for all
$N \ge 2$. -/
theorem theorem_two_periodicL2Discrepancy {d α : ℕ} (hd : 1 ≤ d) (hα : 5 ≤ α) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (p : Fin (α * d) → (ZMod 2)[X]), IsSobolPrimitiveTuple p →
        ∀ N : ℕ, 2 ≤ N →
          seqPeriodicL2Discrepancy
              (fun n ↦ QMC.digitInterlaceMulti 2 α (digitalSeqPoint (niederreiterSeq p) n)) N ≤
            K * ((Real.log N) ^ (((d : ℝ) - 1) / 2) / (N : ℝ)) *
              Real.sqrt (binaryDigitSum N) := by
  let t : ℕ := α * (∑ j : Fin (α * d), ((sobolPoly j.1).natDegree - 1)) + d * α.choose 2
  obtain ⟨K, hKpos, hK⟩ := seqPeriodicL2Discrepancy_le_of_orderFive hd t
  refine ⟨K, hKpos, fun p hp N hN ↦ ?_⟩
  have hpt : (fun n ↦ QMC.digitInterlaceMulti 2 α (digitalSeqPoint (niederreiterSeq p) n)) =
      digitalSeqPoint (interlaceSeqMatrix α (niederreiterSeq p)) :=
    funext fun n ↦ (digitalSeqPoint_interlaceSeqMatrix (by omega : 1 ≤ α) _ n).symm
  rw [hpt]
  have hp_spec := (isSobolPrimitiveTuple_def p).mp hp
  have hαd_pos : 0 < α * d := Nat.mul_pos (by omega) hd
  have hord1 : IsOrderAlphaDigitalSeq 1 (∑ j : Fin (α * d), ((p j).natDegree - 1))
      (niederreiterSeq p) := by
    refine niederreiterSeq_isOrderOne p (fun j ↦ ?_) (fun j ↦ ?_) (fun a b hab ↦ ?_)
    · by_cases hj : j.1 = 0
      · have hj0 : j = ⟨0, hαd_pos⟩ := Fin.ext hj
        rw [hj0, hp_spec.1 hαd_pos]; simp
      · exact ((isPrimitivePoly_def _).mp (hp_spec.2.1 j hj)).1
    · by_cases hj : j.1 = 0
      · have hj0 : j = ⟨0, hαd_pos⟩ := Fin.ext hj
        rw [hj0, hp_spec.1 hαd_pos]; exact Polynomial.irreducible_X
      · exact ((isPrimitivePoly_def _).mp (hp_spec.2.1 j hj)).2.2.1
    · exact hp_spec.2.2.1 hab
  have hordα := interlaceSeqMatrix_isOrderAlpha (by omega : 1 ≤ α) hord1
  have ht_eq : α * (∑ j : Fin (α * d), ((p j).natDegree - 1)) + d * α.choose 2 = t := by
    dsimp [t]
    congr 2
    exact hp.sum_natDegree_sub_one_eq (sobolPoly_isSobolPrimitiveTuple (α * d))
  rw [ht_eq] at hordα
  exact hK hα hordα (fun j k l hkl ↦ interlace_niederreiter_entry_eq_zero (by omega) p j hkl) N hN

/-- Optimal periodic $L_2$-discrepancy bound for explicit higher-order digital sequences: for every
dimension $d \ge 1$, the explicitly constructed interlaced Sobol' sequence `interlacedSobolSeq d 5`
lies in $[0, 1)^d$ and achieves the optimal periodic $L_2$-discrepancy order
$$L_{2,N}^{\mathrm{per}}(\mathcal{S}_d) \lesssim_d
  \frac{(\log N)^{(d-1)/2}}{N} \sqrt{S(N)} \lesssim_d \frac{(\log N)^{d/2}}{N}$$
for all $N \ge 2$. -/
theorem theorem_one_periodicL2Discrepancy {d : ℕ} (hd : 1 ≤ d) :
    let S : ℕ → Fin d → ℝ := digitalSeqPoint (interlacedSobolSeq d 5)
    (∀ n, S n ∈ unitCube d) ∧
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ N : ℕ, 2 ≤ N →
        seqPeriodicL2Discrepancy S N ≤
            C₁ * ((Real.log N) ^ (((d : ℝ) - 1) / 2) / (N : ℝ)) *
              Real.sqrt (binaryDigitSum N) ∧
          ((Real.log N) ^ (((d : ℝ) - 1) / 2) / (N : ℝ)) * Real.sqrt (binaryDigitSum N) ≤
            C₂ * ((Real.log N) ^ ((d : ℝ) / 2) / (N : ℝ)) := by
  intro S
  refine ⟨fun n ↦ digitalSeqPoint_mem_unitCube _ n, ?_⟩
  obtain ⟨K, hKpos, hK⟩ := seqPeriodicL2Discrepancy_le_of_orderFive hd
    (5 * (∑ j : Fin (5 * d), ((sobolPoly j.1).natDegree - 1)) + d * Nat.choose 5 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K, Real.sqrt (2 / Real.log 2), hKpos, by positivity, fun N hN ↦ ⟨?_, ?_⟩⟩
  · exact hK le_rfl (interlacedSobolSeq_isOrderAlpha d 5 (by omega))
      (fun j k l hkl ↦ interlacedSobolSeq_entry_eq_zero (by omega) j hkl) N hN
  · have hlogN_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hsqrt_le : Real.sqrt (binaryDigitSum N) ≤
        Real.sqrt (2 / Real.log 2) * Real.sqrt (Real.log N) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (binaryDigitSum_le_const_mul_log hN)
    have hrpow : (Real.log N) ^ (((d : ℝ) - 1) / 2) * Real.sqrt (Real.log N) =
        (Real.log N) ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlogN_pos]
      congr 1; ring
    calc ((Real.log N) ^ (((d : ℝ) - 1) / 2) / (N : ℝ)) * Real.sqrt (binaryDigitSum N)
        ≤ ((Real.log N) ^ (((d : ℝ) - 1) / 2) / (N : ℝ)) *
            (Real.sqrt (2 / Real.log 2) * Real.sqrt (Real.log N)) := by gcongr
      _ = Real.sqrt (2 / Real.log 2) *
            (((Real.log N) ^ (((d : ℝ) - 1) / 2) * Real.sqrt (Real.log N)) / (N : ℝ)) := by ring
      _ = Real.sqrt (2 / Real.log 2) * ((Real.log N) ^ ((d : ℝ) / 2) / (N : ℝ)) := by rw [hrpow]

/-! ### 2. Zinterhof Diaphony Equivalence and Optimal Diaphony Bounds -/

/-- One-dimensional Zinterhof weight $\rho(h) = \max(1, |h|)$ for $h \in \mathbb{Z}$. -/
def zinterhofRho1D (h : ℤ) : ℝ :=
  max 1 |(h : ℝ)|

theorem zinterhofRho1D_def (h : ℤ) : zinterhofRho1D h = max 1 |(h : ℝ)| := by
  simp [zinterhofRho1D]

/-- Multidimensional Zinterhof weight $\rho(\mathbf{h}) = \prod_{j=1}^d \max(1, |h_j|)$. -/
def zinterhofRho {d : ℕ} (h : Fin d → ℤ) : ℝ :=
  ∏ j : Fin d, zinterhofRho1D (h j)

theorem zinterhofRho_def {d : ℕ} (h : Fin d → ℤ) :
    zinterhofRho h = ∏ j : Fin d, zinterhofRho1D (h j) := by
  simp [zinterhofRho]

/-- Classical Zinterhof diaphony $F_N(\mathcal{P})$ weighted by
$\rho(\mathbf{h}) = \prod_{j=1}^d \max(1, |h_j|)$. -/
noncomputable def zinterhofDiaphony {d N : ℕ} (P : Fin N → Fin d → ℝ) : ℝ :=
  Real.sqrt ((1 / (N : ℝ) ^ 2) *
    ∑' h : {h : Fin d → ℤ // h ≠ 0}, (1 / (zinterhofRho h.1) ^ 2) *
      ‖∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (∑ j : Fin d, (h.1 j : ℝ) * P n j))‖ ^ 2)

theorem zinterhofDiaphony_def {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    zinterhofDiaphony P =
      Real.sqrt ((1 / (N : ℝ) ^ 2) *
        ∑' h : {h : Fin d → ℤ // h ≠ 0}, (1 / (zinterhofRho h.1) ^ 2) *
          ‖∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I *
            (∑ j : Fin d, (h.1 j : ℝ) * P n j))‖ ^ 2) := by
  simp [zinterhofDiaphony]

/-- Zinterhof diaphony $F_N(\mathcal{S})$ of the initial $N$ terms of an infinite sequence. -/
noncomputable def seqZinterhofDiaphony {d : ℕ} (S : ℕ → Fin d → ℝ) (N : ℕ) : ℝ :=
  zinterhofDiaphony (fun n : Fin N ↦ S n.1)

theorem seqZinterhofDiaphony_def {d : ℕ} (S : ℕ → Fin d → ℝ) (N : ℕ) :
    seqZinterhofDiaphony S N = zinterhofDiaphony (fun n : Fin N ↦ S n.1) := by
  simp [seqZinterhofDiaphony]

theorem zinterhofDiaphony_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ zinterhofDiaphony P :=
  Real.sqrt_nonneg _

private lemma zinterhofWeight1D_bounds (h : ℤ) :
    zinterhofRho1D h ≤ NumberTheory.Discrepancy.zinterhofWeight1D h ∧
      NumberTheory.Discrepancy.zinterhofWeight1D h ≤
        (2 * Real.pi / Real.sqrt 6) * zinterhofRho1D h := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hc_ge : (1 : ℝ) ≤ 2 * Real.pi / Real.sqrt 6 := by
    rw [le_div_iff₀ hsqrt6, one_mul]
    have h6 : Real.sqrt 6 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  by_cases hh : h = 0
  · subst hh
    rw [zinterhofRho1D_def, NumberTheory.Discrepancy.zinterhofWeight1D_zero]
    simp [hc_ge]
  · rw [zinterhofRho1D_def, NumberTheory.Discrepancy.zinterhofWeight1D_of_ne_zero hh]
    have habs_ge : (1 : ℝ) ≤ |(h : ℝ)| := by
      have : (1 : ℤ) ≤ |h| := Int.one_le_abs hh
      exact_mod_cast this
    rw [max_eq_right habs_ge]
    constructor
    · calc |(h : ℝ)| = 1 * |(h : ℝ)| := (one_mul _).symm
        _ ≤ (2 * Real.pi / Real.sqrt 6) * |(h : ℝ)| := by gcongr
        _ = 2 * Real.pi * |(h : ℝ)| / Real.sqrt 6 := by ring
    · exact le_of_eq (by ring)

/-- Exact two-sided equivalence $L_{2,N}^{\mathrm{per}}(\mathcal{P}) \asymp_d F_N(\mathcal{P})$
between normalized periodic $L_2$-discrepancy and Zinterhof's $\rho(\mathbf{h})$-weighted
diaphony for every nonempty point set in $[0, 1)^d$. -/
theorem periodicL2Discrepancy_asymp_zinterhofDiaphony {d N : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ unitCube d) :
    (1 / (Real.sqrt 2 * Real.pi) ^ d) * zinterhofDiaphony P ≤ periodicL2Discrepancy P ∧
      periodicL2Discrepancy P ≤ (1 / Real.sqrt ((3 : ℝ) ^ d)) * zinterhofDiaphony P := by
  have hsqrt6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < 2 * Real.pi / Real.sqrt 6 := by positivity
  have hrho_pos (h : Fin d → ℤ) : 0 < zinterhofRho h := by
    rw [zinterhofRho_def]
    exact Finset.prod_pos fun j _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hwt_bd (h : Fin d → ℤ) :
      zinterhofRho h ≤ NumberTheory.Discrepancy.zinterhofWeight h ∧
        NumberTheory.Discrepancy.zinterhofWeight h ≤
          (2 * Real.pi / Real.sqrt 6) ^ d * zinterhofRho h := by
    rw [zinterhofRho_def, NumberTheory.Discrepancy.zinterhofWeight_def]
    constructor
    · exact Finset.prod_le_prod₀ (fun j _ ↦ le_trans zero_le_one (le_max_left 1 _))
        (fun j _ ↦ (zinterhofWeight1D_bounds (h j)).1)
    · calc ∏ j : Fin d, NumberTheory.Discrepancy.zinterhofWeight1D (h j)
          ≤ ∏ j : Fin d, ((2 * Real.pi / Real.sqrt 6) * zinterhofRho1D (h j)) :=
            Finset.prod_le_prod₀ (fun j _ ↦ (NumberTheory.Discrepancy.zinterhofWeight1D_pos _).le)
              (fun j _ ↦ (zinterhofWeight1D_bounds (h j)).2)
        _ = (2 * Real.pi / Real.sqrt 6) ^ d * ∏ j : Fin d, zinterhofRho1D (h j) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let E : (Fin d → ℤ) → ℝ := fun h ↦
    ‖∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I *
      (∑ j : Fin d, (h j : ℝ) * P n j))‖ ^ 2
  have hE_nn (h : Fin d → ℤ) : 0 ≤ E h := sq_nonneg _
  have hsumm_r : Summable fun h : {h : Fin d → ℤ // h ≠ 0} ↦
      (1 / (NumberTheory.Discrepancy.zinterhofWeight h.1) ^ 2) * E h.1 :=
    NumberTheory.Discrepancy.summable_zinterhof_exp P
  have hinv_bd (h : Fin d → ℤ) :
      (1 / ((2 * Real.pi / Real.sqrt 6) ^ d) ^ 2) * ((1 / (zinterhofRho h) ^ 2) * E h) ≤
        (1 / (NumberTheory.Discrepancy.zinterhofWeight h) ^ 2) * E h ∧
      (1 / (NumberTheory.Discrepancy.zinterhofWeight h) ^ 2) * E h ≤
        (1 / (zinterhofRho h) ^ 2) * E h := by
    have h1 := hwt_bd h
    have hrp := hrho_pos h
    have hwp := NumberTheory.Discrepancy.zinterhofWeight_pos h
    constructor
    · have hsq : (NumberTheory.Discrepancy.zinterhofWeight h) ^ 2 ≤
          ((2 * Real.pi / Real.sqrt 6) ^ d) ^ 2 * (zinterhofRho h) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hwp.le h1.2 2
      have hdiv : 1 / (((2 * Real.pi / Real.sqrt 6) ^ d) ^ 2 * (zinterhofRho h) ^ 2) ≤
          1 / (NumberTheory.Discrepancy.zinterhofWeight h) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hwp) hsq
      calc (1 / ((2 * Real.pi / Real.sqrt 6) ^ d) ^ 2) * ((1 / (zinterhofRho h) ^ 2) * E h)
          = (1 / (((2 * Real.pi / Real.sqrt 6) ^ d) ^ 2 * (zinterhofRho h) ^ 2)) * E h := by
              ring
        _ ≤ (1 / (NumberTheory.Discrepancy.zinterhofWeight h) ^ 2) * E h :=
            mul_le_mul_of_nonneg_right hdiv (hE_nn h)
    · have hsq : (zinterhofRho h) ^ 2 ≤ (NumberTheory.Discrepancy.zinterhofWeight h) ^ 2 :=
        pow_le_pow_left₀ hrp.le h1.1 2
      exact mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (sq_pos_of_pos hrp) hsq) (hE_nn h)
  have hsumm_rho : Summable fun h : {h : Fin d → ℤ // h ≠ 0} ↦
      (1 / (zinterhofRho h.1) ^ 2) * E h.1 := by
    have hmul := hsumm_r.mul_left (((2 * Real.pi / Real.sqrt 6) ^ d) ^ 2)
    refine hmul.of_nonneg_of_le (fun h ↦ mul_nonneg (by positivity) (hE_nn h.1)) fun h ↦ ?_
    have hle := (hinv_bd h.1).1
    have hpos : (0 : ℝ) < ((2 * Real.pi / Real.sqrt 6) ^ d) ^ 2 := by positivity
    have hmul_le := mul_le_mul_of_nonneg_left hle hpos.le
    rw [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at hmul_le
    exact hmul_le
  have htsum_lo : (1 / ((2 * Real.pi / Real.sqrt 6) ^ d) ^ 2) *
      ∑' h : {h : Fin d → ℤ // h ≠ 0}, (1 / (zinterhofRho h.1) ^ 2) * E h.1 ≤
      ∑' h : {h : Fin d → ℤ // h ≠ 0},
        (1 / (NumberTheory.Discrepancy.zinterhofWeight h.1) ^ 2) * E h.1 := by
    rw [← tsum_mul_left]
    exact (hsumm_rho.mul_left _).tsum_le_tsum (fun h ↦ (hinv_bd h.1).1) hsumm_r
  have htsum_hi :
      ∑' h : {h : Fin d → ℤ // h ≠ 0},
        (1 / (NumberTheory.Discrepancy.zinterhofWeight h.1) ^ 2) * E h.1 ≤
      ∑' h : {h : Fin d → ℤ // h ≠ 0}, (1 / (zinterhofRho h.1) ^ 2) * E h.1 :=
    hsumm_r.tsum_le_tsum (fun h ↦ (hinv_bd h.1).2) hsumm_rho
  have heq := periodicL2Discrepancy_eq_diaphony hN hP
  rw [heq, NumberTheory.Discrepancy.diaphony_def, zinterhofDiaphony_def]
  constructor
  · have hconst : (1 / (Real.sqrt 2 * Real.pi) ^ d) =
        (1 / ((2 * Real.pi / Real.sqrt 6) ^ d)) / Real.sqrt ((3 : ℝ) ^ d) := by
      have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have h3d : Real.sqrt ((3 : ℝ) ^ d) = (Real.sqrt 3) ^ d := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast 3 d,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 2 : ℝ)) d,
          ← Real.rpow_mul (by norm_num), mul_comm]
      have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
      rw [h3d, div_div, ← mul_pow]
      congr 1
      have hstep : 2 * Real.pi / Real.sqrt 6 * Real.sqrt 3 = Real.sqrt 2 * Real.pi := by
        rw [h6]
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        calc 2 * Real.pi / (Real.sqrt 2 * Real.sqrt 3) * Real.sqrt 3
            = (Real.sqrt 2 * Real.sqrt 2) * Real.pi / (Real.sqrt 2 * Real.sqrt 3) *
                Real.sqrt 3 := by rw [← h2]
          _ = Real.sqrt 2 * Real.pi := by field_simp [hs2, hs3]
      rw [hstep]
    rw [hconst, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi / Real.sqrt 6) ^ d),
      ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hsq1 : (1 / (2 * Real.pi / Real.sqrt 6) ^ d) ^ 2 =
        1 / ((2 * Real.pi / Real.sqrt 6) ^ d) ^ 2 := by rw [one_div_pow]
    rw [hsq1]
    calc (1 / ((2 * Real.pi / Real.sqrt 6) ^ d) ^ 2) *
          ((1 / (N : ℝ) ^ 2) * ∑' h : {h : Fin d → ℤ // h ≠ 0},
            (1 / (zinterhofRho h.1) ^ 2) * E h.1)
        = (1 / (N : ℝ) ^ 2) * ((1 / ((2 * Real.pi / Real.sqrt 6) ^ d) ^ 2) *
            ∑' h : {h : Fin d → ℤ // h ≠ 0}, (1 / (zinterhofRho h.1) ^ 2) * E h.1) := by ring
      _ ≤ (1 / (N : ℝ) ^ 2) * ∑' h : {h : Fin d → ℤ // h ≠ 0},
            (1 / (NumberTheory.Discrepancy.zinterhofWeight h.1) ^ 2) * E h.1 := by gcongr
  · rw [one_div_mul_eq_div (Real.sqrt ((3 : ℝ) ^ d))]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htsum_hi (by positivity))

/-- Optimal diaphony corollary for `interlacedSobolSeq d 5`: for every dimension $d \ge 1$, both
Zinterhof's $\rho(\mathbf{h})$-weighted diaphony and `NumberTheory.Discrepancy.diaphony` satisfy
the optimal bound $\lesssim_d N^{-1} (\log N)^{(d-1)/2} \sqrt{S(N)} \lesssim_d
N^{-1} (\log N)^{d/2}$ for all $N \ge 2$. -/
theorem theorem_one_diaphony {d : ℕ} (hd : 1 ≤ d) :
    let S : ℕ → Fin d → ℝ := digitalSeqPoint (interlacedSobolSeq d 5)
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ N : ℕ, 2 ≤ N →
      seqZinterhofDiaphony S N ≤
          C₁ * ((Real.log N) ^ (((d : ℝ) - 1) / 2) / (N : ℝ)) * Real.sqrt (binaryDigitSum N) ∧
        NumberTheory.Discrepancy.diaphony (fun n : Fin N ↦ S n.1) ≤
          C₁ * ((Real.log N) ^ (((d : ℝ) - 1) / 2) / (N : ℝ)) * Real.sqrt (binaryDigitSum N) ∧
        ((Real.log N) ^ (((d : ℝ) - 1) / 2) / (N : ℝ)) * Real.sqrt (binaryDigitSum N) ≤
          C₂ * ((Real.log N) ^ ((d : ℝ) / 2) / (N : ℝ)) := by
  intro S
  obtain ⟨hcube, C₁, C₂, hC₁, hC₂, hmain⟩ := theorem_one_periodicL2Discrepancy hd
  let c := max ((Real.sqrt 2 * Real.pi) ^ d) (Real.sqrt ((3 : ℝ) ^ d))
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c * C₁, C₂, by positivity, hC₂, fun N hN ↦ ?_⟩
  have hP : ∀ k : Fin N, S k.1 ∈ unitCube d := fun k ↦ hcube k.1
  have hasymp := periodicL2Discrepancy_asymp_zinterhofDiaphony (by omega : 1 ≤ N) hP
  have heq := periodicL2Discrepancy_eq_diaphony (by omega : 1 ≤ N) hP
  obtain ⟨hbd1, hbd2⟩ := hmain N hN
  refine ⟨?_, ?_, hbd2⟩
  · have hpos : 0 < (Real.sqrt 2 * Real.pi) ^ d := by positivity
    have h1 : seqZinterhofDiaphony S N ≤
        (Real.sqrt 2 * Real.pi) ^ d * seqPeriodicL2Discrepancy S N := by
      rw [seqZinterhofDiaphony_def, seqPeriodicL2Discrepancy_def]
      have hmul := mul_le_mul_of_nonneg_left hasymp.1 hpos.le
      rwa [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at hmul
    calc seqZinterhofDiaphony S N
        ≤ (Real.sqrt 2 * Real.pi) ^ d * seqPeriodicL2Discrepancy S N := h1
      _ ≤ c * seqPeriodicL2Discrepancy S N :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (seqPeriodicL2Discrepancy_nonneg _ _)
      _ ≤ c * (C₁ * ((Real.log N) ^ (((d : ℝ) - 1) / 2) / (N : ℝ)) *
            Real.sqrt (binaryDigitSum N)) := by gcongr
      _ = (c * C₁) * ((Real.log N) ^ (((d : ℝ) - 1) / 2) / (N : ℝ)) *
            Real.sqrt (binaryDigitSum N) := by ring
  · have h1 : NumberTheory.Discrepancy.diaphony (fun n : Fin N ↦ S n.1) =
        Real.sqrt ((3 : ℝ) ^ d) * seqPeriodicL2Discrepancy S N := by
      rw [seqPeriodicL2Discrepancy_def, heq]
      have hpos : Real.sqrt ((3 : ℝ) ^ d) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hpos]
    calc NumberTheory.Discrepancy.diaphony (fun n : Fin N ↦ S n.1)
        = Real.sqrt ((3 : ℝ) ^ d) * seqPeriodicL2Discrepancy S N := h1
      _ ≤ c * seqPeriodicL2Discrepancy S N :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (seqPeriodicL2Discrepancy_nonneg _ _)
      _ ≤ c * (C₁ * ((Real.log N) ^ (((d : ℝ) - 1) / 2) / (N : ℝ)) *
            Real.sqrt (binaryDigitSum N)) := by gcongr
      _ = (c * C₁) * ((Real.log N) ^ (((d : ℝ) - 1) / 2) / (N : ℝ)) *
            Real.sqrt (binaryDigitSum N) := by ring

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain witness in dimension $d = 2$ with interlacing order $\alpha = 5$: the
Sobol' primitive-polynomial tuple is inhabited, the interlaced sequence lies in $[0, 1)^2$, and
$S(8) = 1$, $S(7) = 3$. -/
theorem mainTheorems_witness_dimTwo :
    IsSobolPrimitiveTuple (fun j : Fin (5 * 2) ↦ sobolPoly j.1) ∧
      (∀ n, digitalSeqPoint (interlacedSobolSeq 2 5) n ∈ unitCube 2) ∧
      binaryDigitSum 8 = 1 ∧ binaryDigitSum 7 = 3 :=
  ⟨sobolPoly_isSobolPrimitiveTuple 10,
   fun n ↦ digitalSeqPoint_mem_unitCube _ n,
   binaryDigitSum_two_pow 3,
   binaryDigitSum_two_pow_sub_one 3⟩

end Papers.arxiv_2212_05747
