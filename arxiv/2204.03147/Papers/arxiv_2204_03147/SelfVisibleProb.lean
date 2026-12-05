module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, Cristian Cobeli,
   Alexandru Zaharescu, "Visibility phenomena in hypercubes", arXiv:2204.03147v1,
   https://arxiv.org/abs/2204.03147v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2204_03147.Defs
public import Papers.arxiv_2204_03147.SelfVisibleConst

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 7: Self-Visibility Probability Asymptotics and $N = 1$ Evaluation

This module formalizes the quantitative asymptotic probability that a random $K$-polytope in
$\mathcal{W}^K = ([0, N]^d \cap \mathbb{Z}^d)^K$ is self-visible, its $N \to \infty$ limit
$\Lambda_{d, K}$ (analyzed in `Papers.«arxiv-2204.03147».SelfVisibleConst`), and the exact $N = 1$
evaluation.

## Main declarations

- `theoremSelfVisible`, `tendsto_selfVisible_prob`, `selfVisible_eq_zero_of_gt`: quantitative
  self-visibility probability estimate and its $N \to \infty$ limit.
- `selfVisible_prob_one_eq`, `selfVisible_prob_one_counterexample`,
  `selfVisible_distinct_prob_one`, `selfVisible_distinct_ratio_one`: exact probability at $N = 1$,
  counterexample at $(d, N, K) = (2, 1, 2)$, and repaired statement for distinct tuples.

## Source correspondence & errata

- `main.tex` (`arXiv:2204.03147`), Section 1 (`TheoremSelfVisible`,
  lines 431–482) and Section 7 (`SectionProbabilityOK`, lines 1809–2100).
- Erratum (Section 1, lines 476–477): the source states $\#\Omega_K / \#\mathcal{W}^K = 1$ for
  $N = 1$ and $2 \le K \le 2^d$; for ordered $K$-tuples in $\mathcal{W}^K = \{0, 1\}^{dK}$ the
  exact ratio is $\prod_{k=1}^{K-1}(1 - k / 2^d)$ (`selfVisible_prob_one_eq`, giving $3/4 \ne 1$ at
  $d = K = 2$), while ratio $1$ holds among distinct tuples (`selfVisible_distinct_ratio_one`).
- Erratum (Section 7, line 1854): `eqOmegaBoundjk` claims $0$ pairs for $m \ge N$; at $m = N$ the
  pair $(0,\dots,0), (N,\dots,N)$ differs by $N$, and vanishing holds for $m > N$.
-/

public section

namespace Papers.arxiv_2204_03147

open scoped BigOperators

/-! ### 1D congruent-pair bound and tail prime bound -/

private lemma card_pair1D_le (N m : ℕ) (hm : 1 ≤ m) :
    (((Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
        fun ab ↦ (m : ℤ) ∣ ab.1 - ab.2).card : ℝ) ≤
      (N + 1 : ℝ) ^ 2 / m + (m : ℝ) / 4 := by
  classical
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
  let fib : Fin m → Finset ℤ := fun r ↦
    (Finset.Icc (0 : ℤ) N).filter fun a ↦ a % (m : ℤ) = (r.1 : ℤ)
  have hpart : (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
      (fun ab ↦ (m : ℤ) ∣ ab.1 - ab.2) = Finset.univ.biUnion fun r : Fin m ↦ fib r ×ˢ fib r := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ,
      true_and, fib]
    constructor
    · rintro ⟨⟨ha, hb⟩, hdvd⟩
      have hlt : a % (m : ℤ) < m := Int.emod_lt_of_pos a hm0
      have hnn : 0 ≤ a % (m : ℤ) := Int.emod_nonneg a hm0.ne'
      refine ⟨⟨(a % (m : ℤ)).toNat, by omega⟩, ⟨ha, ?_⟩, hb, ?_⟩
      · simp [Int.toNat_of_nonneg hnn]
      · have hmod : b % (m : ℤ) = a % (m : ℤ) := Int.modEq_iff_dvd.mpr hdvd
        simp [hmod, Int.toNat_of_nonneg hnn]
    · rintro ⟨r, ⟨ha, har⟩, hb, hbr⟩
      refine ⟨⟨ha, hb⟩, Int.modEq_iff_dvd.mp ?_⟩
      change b % (m : ℤ) = a % (m : ℤ); rw [hbr, har]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) fun r ↦ fib r ×ˢ fib r := by
    intro r _ s _ hrs; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro ab hr hs
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hr).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hs).1).2
    exact hrs (Fin.ext (by exact_mod_cast h1.symm.trans h2))
  have hcard_sum : ((Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
      fun ab ↦ (m : ℤ) ∣ ab.1 - ab.2).card = ∑ r : Fin m, (fib r).card ^ 2 := by
    rw [hpart, Finset.card_biUnion fun r _ s _ hrs ↦ hdisj (Finset.mem_univ r)
      (Finset.mem_univ s) hrs]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.card_product, sq]
  have hsum_fib : ∑ r : Fin m, (fib r).card = N + 1 := by
    have hIcc_part : Finset.Icc (0 : ℤ) N = Finset.univ.biUnion fib := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fib, Finset.mem_filter,
        Finset.mem_Icc]
      refine ⟨fun ha ↦ ?_, fun ⟨_, ha, _⟩ ↦ ha⟩
      have hlt : a % (m : ℤ) < m := Int.emod_lt_of_pos a hm0
      have hnn : 0 ≤ a % (m : ℤ) := Int.emod_nonneg a hm0.ne'
      exact ⟨⟨(a % (m : ℤ)).toNat, by omega⟩, ha, by simp [Int.toNat_of_nonneg hnn]⟩
    have hdisj1 : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) fib := by
      intro r _ s _ hrs; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro a hr hs
      exact hrs (Fin.ext (by
        exact_mod_cast (Finset.mem_filter.mp hr).2.symm.trans (Finset.mem_filter.mp hs).2))
    rw [← Finset.card_biUnion (fun r _ s _ hrs ↦ hdisj1 (Finset.mem_univ r)
      (Finset.mem_univ s) hrs), ← hIcc_part, Int.card_Icc]
    omega
  let q : ℕ := (N + 1) / m
  have hqm : q * m ≤ N + 1 := Nat.div_mul_le_self (N + 1) m
  have hqm_lt : N + 1 < (q + 1) * m := by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
  have hfib_bounds : ∀ r : Fin m, q ≤ (fib r).card ∧ (fib r).card ≤ q + 1 := fun r ↦ by
    refine ⟨?_, ?_⟩
    · rw [← Finset.card_range q]
      refine Finset.card_le_card_of_injOn (fun k ↦ (k : ℤ) * m + r.1) (fun k hk ↦ ?_)
        (fun k₁ _ k₂ _ heq ↦ by
          have : (k₁ : ℤ) * m = (k₂ : ℤ) * m := by linarith
          exact_mod_cast mul_right_cancel₀ hm0.ne' this)
      simp only [Finset.coe_range, Set.mem_Iio] at hk
      have hle : (k : ℤ) * m + r.1 ≤ N := by
        have h1 : (k + 1 : ℤ) * m ≤ q * m := by exact_mod_cast Nat.mul_le_mul_right m hk
        have h2 : (r.1 : ℤ) < m := by exact_mod_cast r.2
        have h3 : (q : ℤ) * m ≤ N + 1 := by exact_mod_cast hqm
        linarith
      refine Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by positivity, hle⟩, ?_⟩)
      dsimp only
      rw [mul_comm (k : ℤ) m, Int.mul_add_emod_self_left,
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r.2)]
    · rw [← Finset.card_range (q + 1)]
      refine Finset.card_le_card_of_injOn (fun a ↦ (a / (m : ℤ)).toNat) (fun a ha ↦ ?_)
        (fun a ha b hb heq ↦ ?_)
      · simp only [fib, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha
        have hd0 : 0 ≤ a / (m : ℤ) := Int.ediv_nonneg ha.1.1 hm0.le
        have hlt : a / (m : ℤ) < (q + 1 : ℤ) := by
          have h1 : (N + 1 : ℤ) < (q + 1 : ℤ) * m := by exact_mod_cast hqm_lt
          have h2 := Int.mul_ediv_add_emod a m
          have h3 := Int.emod_nonneg a hm0.ne'
          nlinarith only [ha.1.2, h1, h2, h3, hm0]
        rw [Finset.coe_range, Set.mem_Iio, Int.toNat_lt hd0]
        exact_mod_cast hlt
      · simp only [fib, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
        dsimp only at heq
        have ha0 := Int.ediv_nonneg ha.1.1 hm0.le
        have hb0 := Int.ediv_nonneg hb.1.1 hm0.le
        have hd_eq : a / (m : ℤ) = b / (m : ℤ) := by
          rw [← Int.toNat_of_nonneg ha0, ← Int.toNat_of_nonneg hb0, heq]
        rw [← Int.mul_ediv_add_emod a m, ← Int.mul_ediv_add_emod b m, hd_eq, ha.2, hb.2]
  have hsum_le : (∑ r : Fin m, ((fib r).card : ℝ) ^ 2) ≤
      (2 * (q : ℝ) + 1) * (N + 1 : ℝ) - (m : ℝ) * q * (q + 1) := by
    have hterm : ∀ r ∈ (Finset.univ : Finset (Fin m)), ((fib r).card : ℝ) ^ 2 ≤
        (2 * (q : ℝ) + 1) * (fib r).card - (q : ℝ) * (q + 1) := fun r _ ↦ by
      have hqR : (q : ℝ) ≤ (fib r).card := by exact_mod_cast (hfib_bounds r).1
      have hqR1 : ((fib r).card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast (hfib_bounds r).2
      nlinarith only [hqR, hqR1]
    calc ∑ r : Fin m, ((fib r).card : ℝ) ^ 2
        ≤ ∑ r : Fin m, ((2 * (q : ℝ) + 1) * (fib r).card - (q : ℝ) * (q + 1)) :=
          Finset.sum_le_sum hterm
      _ = (2 * (q : ℝ) + 1) * (∑ r : Fin m, ((fib r).card : ℝ)) - (m : ℝ) * q * (q + 1) := by
          simp [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.card_univ, Fintype.card_fin]; ring
      _ = (2 * (q : ℝ) + 1) * (N + 1 : ℝ) - (m : ℝ) * q * (q + 1) := by
          have : (∑ r : Fin m, ((fib r).card : ℝ)) = N + 1 := by exact_mod_cast hsum_fib
          rw [this]
  have hm_posR : (0 : ℝ) < m := by exact_mod_cast hm
  have halg : (m : ℝ) * ((2 * (q : ℝ) + 1) * (N + 1 : ℝ) - (m : ℝ) * q * (q + 1)) ≤
      (N + 1 : ℝ) ^ 2 + (m : ℝ) ^ 2 / 4 := by
    have hsq : 0 ≤ (2 * ((N + 1 : ℝ) - (q : ℝ) * m) - m) ^ 2 := sq_nonneg _
    have hid : (m : ℝ) * ((2 * (q : ℝ) + 1) * (N + 1 : ℝ) - (m : ℝ) * q * (q + 1)) =
        (N + 1 : ℝ) ^ 2 + (m : ℝ) ^ 2 / 4 -
          (2 * ((N + 1 : ℝ) - (q : ℝ) * m) - m) ^ 2 / 4 := by ring
    linarith
  have hmul_sum : (m : ℝ) * (∑ r : Fin m, ((fib r).card : ℝ) ^ 2) ≤
      (N + 1 : ℝ) ^ 2 + (m : ℝ) ^ 2 / 4 :=
    (mul_le_mul_of_nonneg_left hsum_le hm_posR.le).trans halg
  rw [hcard_sum]; push_cast
  have hrhs : (N + 1 : ℝ) ^ 2 / m + (m : ℝ) / 4 = ((N + 1 : ℝ) ^ 2 + (m : ℝ) ^ 2 / 4) / m := by
    field_simp [hm_posR.ne']
  rw [hrhs, le_div_iff₀ hm_posR, mul_comm]
  exact hmul_sum

private lemma sum_Ioc_inv_pow_le {d M n : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Ioc M n, (1 : ℝ) / (m : ℝ) ^ d ≤ 1 / (M : ℝ) ^ (d - 1) := by
  by_cases hMn : M ≤ n
  · have hbound : ∀ m ∈ Finset.Ioc M n,
        (1 : ℝ) / (m : ℝ) ^ d ≤ (1 / (M : ℝ) ^ (d - 2)) * ((m : ℝ) ^ 2)⁻¹ := fun m hm ↦ by
      have hm_ge : (M : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ioc.mp hm).1.le
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
      have hm_pos : (0 : ℝ) < m := hM_pos.trans_le hm_ge
      calc (1 : ℝ) / (m : ℝ) ^ d = 1 / ((m : ℝ) ^ (d - 2) * (m : ℝ) ^ 2) := by
            rw [← pow_add, Nat.sub_add_cancel hd]
        _ ≤ 1 / ((M : ℝ) ^ (d - 2) * (m : ℝ) ^ 2) := by gcongr
        _ = (1 / (M : ℝ) ^ (d - 2)) * ((m : ℝ) ^ 2)⁻¹ := by ring
    calc ∑ m ∈ Finset.Ioc M n, (1 : ℝ) / (m : ℝ) ^ d
        ≤ (1 / (M : ℝ) ^ (d - 2)) * ∑ m ∈ Finset.Ioc M n, ((m : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hbound
      _ ≤ (1 / (M : ℝ) ^ (d - 2)) * ((M : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
          gcongr; exact sum_Ioc_inv_sq_le_sub (by omega) hMn
      _ ≤ (1 / (M : ℝ) ^ (d - 2)) * (M : ℝ)⁻¹ := by
          gcongr; linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n)]
      _ = 1 / (M : ℝ) ^ (d - 1) := by
          rw [one_div, ← mul_inv, ← pow_succ, show d - 2 + 1 = d - 1 by omega, one_div]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity

private def omegaKBounded (d N K M : ℕ) : Finset (Fin K → Fin d → ℤ) :=
  (cubeFinset d N K).filter fun P ↦
    ∀ p ∈ (Finset.range (M + 1)).filter Nat.Prime,
      ∀ i j : Fin K, i ≠ j → ¬ ∀ l : Fin d, (p : ℤ) ∣ P i l - P j l

private lemma selfVisiblePolytopes_subset_omegaKBounded (d N K M : ℕ) :
    selfVisiblePolytopes d N K ⊆ omegaKBounded d N K M := fun P hP ↦ by
  rw [mem_selfVisiblePolytopes] at hP
  exact Finset.mem_filter.mpr ⟨mem_cubeFinset.mpr hP.1,
    fun p hp i j hij ↦ (isVisible_iff_forall_dvd.mp (hP.2 i j hij)).2 p
      (Finset.mem_filter.mp hp).2.two_le⟩

private lemma exp_large_N_bounds {N : ℕ} (hN_log : 100 ≤ Real.log N) :
    64 < Real.sqrt N ∧
      (Real.log N) ^ 4 ≤ Real.sqrt N ∧
      ((primorial (Nat.floor (Real.log N / 5)) : ℝ)) * (Real.log N) ^ 2 ≤ Real.sqrt N := by
  let L : ℝ := Real.log N
  have hN_pos : (0 : ℝ) < N := by
    by_contra h
    have h0 : N = 0 := by exact_mod_cast le_antisymm (not_lt.mp h) (Nat.cast_nonneg N)
    subst h0; simp only [Nat.cast_zero, Real.log_zero] at hN_log; linarith
  have hsqrtN : Real.sqrt N = Real.exp (L / 2) := by rw [← Real.exp_log hN_pos, Real.exp_half]
  have hexp_ge : ∀ {u : ℝ} (hu : 0 ≤ u) (k : ℕ), u ^ k / (k.factorial : ℝ) ≤ Real.exp u :=
    fun hu k ↦ (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (Real.sum_le_exp_of_nonneg hu (k + 1))
  have h64 : 64 < Real.sqrt N := by
    rw [hsqrtN]
    have h50 : Real.exp 50 ≤ Real.exp (L / 2) := Real.exp_le_exp.mpr (by dsimp [L]; linarith)
    have h2pow : (2 : ℝ) ^ 50 < Real.exp 50 := by
      have : (2 : ℝ) ^ 50 < (Real.exp 1) ^ 50 :=
        pow_lt_pow_left₀ Real.exp_one_gt_two (by positivity) (by omega)
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at this
    linarith [show (64 : ℝ) < (2 : ℝ) ^ 50 by norm_num]
  have hL4 : L ^ 4 ≤ Real.sqrt N := by
    rw [hsqrtN]
    have hexp7 := hexp_ge (show 0 ≤ L / 2 by dsimp [L]; linarith) 7
    rw [show (Nat.factorial 7 : ℝ) = 5040 by norm_num [Nat.factorial]] at hexp7
    have hv3 : 80640 ≤ (L / 2) ^ 3 := by
      calc (80640 : ℝ) ≤ 50 ^ 3 := by norm_num
        _ ≤ (L / 2) ^ 3 := by gcongr; dsimp [L]; linarith
    calc L ^ 4 = (80640 * (L / 2) ^ 4) / 5040 := by ring
      _ ≤ ((L / 2) ^ 3 * (L / 2) ^ 4) / 5040 := by gcongr
      _ = (L / 2) ^ 7 / 5040 := by ring
      _ ≤ Real.exp (L / 2) := hexp7
  have hB1 : ((primorial (Nat.floor (L / 5)) : ℝ)) * L ^ 2 ≤ Real.sqrt N := by
    let M₁ : ℕ := Nat.floor (L / 5)
    have hprim : (primorial M₁ : ℝ) ≤ (4 : ℝ) ^ M₁ := by exact_mod_cast primorial_le_four_pow M₁
    have h4pow : (4 : ℝ) ^ M₁ ≤ Real.exp ((3 / 10 : ℝ) * L) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hM₁_le : (M₁ : ℝ) ≤ L / 5 := Nat.floor_le (by dsimp [L]; linarith)
      have hlog4 : Real.log 4 < 3 / 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [Real.log_two_lt_d9]
      calc (M₁ : ℝ) * Real.log 4 ≤ (L / 5) * (3 / 2) := by gcongr
        _ = (3 / 10 : ℝ) * L := by ring
    have hexp5 := hexp_ge (show 0 ≤ L / 5 by dsimp [L]; linarith) 5
    rw [show (Nat.factorial 5 : ℝ) = 120 by norm_num [Nat.factorial]] at hexp5
    have hL2 : L ^ 2 ≤ Real.exp (L / 5) := by
      have hu3 : 3000 ≤ (L / 5) ^ 3 := by
        calc (3000 : ℝ) ≤ 20 ^ 3 := by norm_num
          _ ≤ (L / 5) ^ 3 := by gcongr; dsimp [L]; linarith
      calc L ^ 2 = (3000 * (L / 5) ^ 2) / 120 := by ring
        _ ≤ ((L / 5) ^ 3 * (L / 5) ^ 2) / 120 := by gcongr
        _ = (L / 5) ^ 5 / 120 := by ring
        _ ≤ Real.exp (L / 5) := hexp5
    calc (primorial M₁ : ℝ) * L ^ 2
        ≤ Real.exp ((3 / 10 : ℝ) * L) * Real.exp (L / 5) :=
          mul_le_mul (hprim.trans h4pow) hL2 (by positivity) (by positivity)
      _ = Real.exp (L / 2) := by rw [← Real.exp_add]; ring_nf
      _ = Real.sqrt N := hsqrtN.symm
  exact ⟨h64, hL4, hB1⟩

private lemma badM_card_le {d N K : ℕ} (hK2 : 2 ≤ K) (m : ℕ) :
    (((cubeFinset d N K).filter fun P ↦
        ∃ i j : Fin K, i ≠ j ∧ ∀ l : Fin d, (m : ℤ) ∣ P i l - P j l).card : ℝ) /
        ((hypercubeLattice d N).card : ℝ) ^ K ≤
      (K : ℝ) ^ 2 * ((((Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
        fun ab ↦ (m : ℤ) ∣ ab.1 - ab.2).card : ℝ) / (N + 1 : ℝ) ^ 2) ^ d := by
  classical
  let badPair : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
    (hypercubeLattice d N ×ˢ hypercubeLattice d N).filter fun vw ↦
      ∀ l : Fin d, (m : ℤ) ∣ vw.1 l - vw.2 l
  let pair1D := (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
    fun ab ↦ (m : ℤ) ∣ ab.1 - ab.2
  have hbadPair_card : badPair.card = pair1D.card ^ d := by
    have : badPair.card = (Fintype.piFinset fun _ : Fin d ↦ pair1D).card := by
      refine Finset.card_bij (fun vw _ l ↦ (vw.1 l, vw.2 l)) (fun vw hvw ↦ ?_)
        (fun _ _ _ _ h ↦ by ext l <;> [exact (Prod.ext_iff.mp (congr_fun h l)).1;
          exact (Prod.ext_iff.mp (congr_fun h l)).2]) (fun f hf ↦ ?_)
      · simp only [badPair, Finset.mem_filter, Finset.mem_product, mem_hypercubeLattice] at hvw
        exact Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr (hvw.1.1 l), Finset.mem_Icc.mpr (hvw.1.2 l)⟩, hvw.2 l⟩
      · refine ⟨(fun l ↦ (f l).1, fun l ↦ (f l).2), ?_, rfl⟩
        have hf' := Fintype.mem_piFinset.mp hf
        simp only [badPair, Finset.mem_filter, Finset.mem_product, mem_hypercubeLattice]
        exact ⟨⟨fun l ↦ Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp
          (hf' l)).1).1, fun l ↦ Finset.mem_Icc.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp (hf' l)).1).2⟩, fun l ↦ (Finset.mem_filter.mp (hf' l)).2⟩
    simpa [Fintype.card_piFinset] using this
  let badPairIJ : Fin K × Fin K → Finset (Fin K → Fin d → ℤ) := fun ij ↦
    (cubeFinset d N K).filter fun P ↦ ∀ l : Fin d, (m : ℤ) ∣ P ij.1 l - P ij.2 l
  let offPairs := (Finset.univ : Finset (Fin K × Fin K)).filter fun ij ↦ ij.1 ≠ ij.2
  have hbadM_sub : ((cubeFinset d N K).filter fun P ↦
      ∃ i j : Fin K, i ≠ j ∧ ∀ l : Fin d, (m : ℤ) ∣ P i l - P j l) ⊆
      offPairs.biUnion badPairIJ := fun P hP ↦ by
    obtain ⟨hP_c, i, j, hij, hdvd⟩ := Finset.mem_filter.mp hP
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
      Finset.mem_filter.mpr ⟨hP_c, hdvd⟩⟩
  have hpairIJ_card : ∀ ij ∈ offPairs,
      (badPairIJ ij).card ≤ badPair.card * (N + 1) ^ (d * (K - 2)) := by
    rintro ⟨i, j⟩ hij
    have hij' : i ≠ j := (Finset.mem_filter.mp hij).2
    let rest : Finset (Fin K) := (Finset.univ.erase i).erase j
    have hrest_card : rest.card = K - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij'.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
    let target := badPair ×ˢ (Fintype.piFinset fun _ : rest ↦ hypercubeLattice d N)
    have hcard_target : target.card = badPair.card * (N + 1) ^ (d * (K - 2)) := by
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, hrest_card, card_hypercubeLattice, ← pow_mul]
    rw [← hcard_target]
    refine Finset.card_le_card_of_injOn (fun P ↦ ((P i, P j), fun r ↦ P r.1))
      (fun P hP ↦ ?_) (fun P₁ _ P₂ _ heq ↦ ?_)
    · simp only [badPairIJ, Finset.mem_coe, Finset.mem_filter, mem_cubeFinset] at hP
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hP.1 i, hP.1 j⟩, hP.2⟩,
        Fintype.mem_piFinset.mpr fun r ↦ hP.1 r.1⟩)
    · funext k
      by_cases hki : k = i
      · subst hki; exact (Prod.ext_iff.mp (Prod.ext_iff.mp heq).1).1
      · by_cases hkj : k = j
        · subst hkj; exact (Prod.ext_iff.mp (Prod.ext_iff.mp heq).1).2
        · exact congr_fun (Prod.ext_iff.mp heq).2
            ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩⟩
  have hsum_ij : ((cubeFinset d N K).filter fun P ↦
      ∃ i j : Fin K, i ≠ j ∧ ∀ l : Fin d, (m : ℤ) ∣ P i l - P j l).card ≤
      K ^ 2 * (pair1D.card ^ d * (N + 1) ^ (d * (K - 2))) := by
    calc _ ≤ (offPairs.biUnion badPairIJ).card := Finset.card_le_card hbadM_sub
      _ ≤ ∑ ij ∈ offPairs, (badPairIJ ij).card := Finset.card_biUnion_le
      _ ≤ ∑ _ij ∈ offPairs, (badPair.card * (N + 1) ^ (d * (K - 2))) :=
          Finset.sum_le_sum hpairIJ_card
      _ ≤ K ^ 2 * (pair1D.card ^ d * (N + 1) ^ (d * (K - 2))) := by
          rw [Finset.sum_const, smul_eq_mul, hbadPair_card]
          refine Nat.mul_le_mul_right _ ?_
          simpa [sq] using Finset.card_filter_le (Finset.univ : Finset (Fin K × Fin K))
            (fun ij ↦ ij.1 ≠ ij.2)
  have hden_eq : ((hypercubeLattice d N).card : ℝ) ^ K =
      (N + 1 : ℝ) ^ (2 * d) * (N + 1 : ℝ) ^ (d * (K - 2)) := by
    rw [card_hypercubeLattice]; push_cast; rw [← pow_mul, ← pow_add]
    congr 1; have : d * K = d * (2 + (K - 2)) := by rw [Nat.add_sub_cancel' hK2]
    linarith
  rw [hden_eq]
  have hpos_tail : (0 : ℝ) < (N + 1 : ℝ) ^ (d * (K - 2)) := by positivity
  calc _ ≤ ((K : ℝ) ^ 2 * ((pair1D.card : ℝ) ^ d * (N + 1 : ℝ) ^ (d * (K - 2)))) /
          ((N + 1 : ℝ) ^ (2 * d) * (N + 1 : ℝ) ^ (d * (K - 2))) := by
        gcongr; exact_mod_cast hsum_ij
    _ = (K : ℝ) ^ 2 * ((pair1D.card : ℝ) / (N + 1 : ℝ) ^ 2) ^ d := by
        rw [← mul_assoc, mul_div_mul_right _ _ hpos_tail.ne', div_pow, ← pow_mul, mul_comm 2 d,
          mul_div_assoc]

private lemma omegaKBounded_sdiff_subset {d N K M₂ : ℕ} (hM2 : 2 ≤ M₂) :
    omegaKBounded d N K M₂ \ selfVisiblePolytopes d N K ⊆ (Finset.Ioc M₂ N).biUnion fun m ↦
      (cubeFinset d N K).filter fun P ↦
        ∃ i j : Fin K, i ≠ j ∧ ∀ l : Fin d, (m : ℤ) ∣ P i l - P j l := by
  intro P hP
  rw [Finset.mem_sdiff] at hP
  have hP_mem : P ∈ cubeFinset d N K := (Finset.mem_filter.mp hP.1).1
  have hP_bnd := (Finset.mem_filter.mp hP.1).2
  have hP_cube : ∀ k, P k ∈ hypercubeLattice d N := mem_cubeFinset.mp hP_mem
  have hnot : ¬ ∀ i j : Fin K, i ≠ j → IsVisible (P i) (P j) := fun hvis ↦
    hP.2 (mem_selfVisiblePolytopes.mpr ⟨hP_cube, hvis⟩)
  push Not at hnot
  obtain ⟨i, j, hij, hnvis⟩ := hnot
  have h2mem : 2 ∈ (Finset.range (M₂ + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hne : P i ≠ P j := fun heq ↦
    (hP_bnd 2 h2mem i j hij) fun l ↦ by rw [heq, sub_self]; exact dvd_zero _
  have hb_ex : ∃ b : ℕ, 2 ≤ b ∧ ∀ l : Fin d, (b : ℤ) ∣ P i l - P j l := by
    rw [isVisible_iff_forall_dvd] at hnvis; push Not at hnvis; exact hnvis hne
  obtain ⟨b, hb2, hb⟩ := hb_ex
  let p : ℕ := b.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : ∀ l : Fin d, (p : ℤ) ∣ P i l - P j l := fun l ↦
    dvd_trans (Int.natCast_dvd_natCast.mpr b.minFac_dvd) (hb l)
  have hp_gt : M₂ < p := by
    by_contra! hle
    exact hP_bnd p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prime⟩)
      i j hij hp_dvd
  have hl0 : ∃ l₀ : Fin d, P i l₀ ≠ P j l₀ := by
    by_contra! hsame; exact hne (funext hsame)
  obtain ⟨l₀, hl0⟩ := hl0
  have h0_lt : 0 < Int.natAbs (P i l₀ - P j l₀) := Int.natAbs_pos.mpr (sub_ne_zero.mpr hl0)
  have h_leN : Int.natAbs (P i l₀ - P j l₀) ≤ N := by
    have hi := mem_hypercubeLattice.mp (hP_cube i) l₀
    have hj := mem_hypercubeLattice.mp (hP_cube j) l₀
    omega
  have hp_le : p ≤ N := (Nat.le_of_dvd h0_lt (Int.natCast_dvd.mp (hp_dvd l₀))).trans h_leN
  exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Ioc.mpr ⟨hp_gt, hp_le⟩,
    Finset.mem_filter.mpr ⟨hP_mem, i, j, hij, hp_dvd⟩⟩

private lemma tail_small_sum_le {d N K M₂ : ℕ} (hd : 2 ≤ d) (hM2 : 1 ≤ M₂) :
    ∑ m ∈ (Finset.Ioc M₂ N).filter (fun m : ℕ ↦ (m : ℝ) ≤ (N + 1 : ℝ) / Real.sqrt d),
        (K : ℝ) ^ 2 * ((((Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
          fun ab ↦ (m : ℤ) ∣ ab.1 - ab.2).card : ℝ) / (N + 1 : ℝ) ^ 2) ^ d ≤
      2 * (K : ℝ) ^ 2 / (M₂ : ℝ) ^ (d - 1) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hM_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hexp_quarter : Real.exp (1 / 4) ≤ 2 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
    rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
  have hterm : ∀ m ∈ (Finset.Ioc M₂ N).filter
      (fun m : ℕ ↦ (m : ℝ) ≤ (N + 1 : ℝ) / Real.sqrt d),
      (K : ℝ) ^ 2 * ((((Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
        fun ab ↦ (m : ℤ) ∣ ab.1 - ab.2).card : ℝ) / (N + 1 : ℝ) ^ 2) ^ d ≤
      2 * (K : ℝ) ^ 2 * ((1 : ℝ) / (m : ℝ) ^ d) := fun m hm ↦ by
    obtain ⟨hm_Ioc, hm_le⟩ := Finset.mem_filter.mp hm
    have hm1 : 1 ≤ m := (hM2.trans_lt (Finset.mem_Ioc.mp hm_Ioc).1).le
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have h1d := card_pair1D_le N m hm1
    have hm_sq : (m : ℝ) ^ 2 * d ≤ (N + 1 : ℝ) ^ 2 := by
      have h1 : (m : ℝ) * Real.sqrt d ≤ N + 1 := (le_div_iff₀ (Real.sqrt_pos.mpr hd_pos)).mp hm_le
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rwa [mul_pow, Real.sq_sqrt hd_pos.le] at h2
    have hq_le : (m : ℝ) / (4 * (N + 1 : ℝ) ^ 2) ≤ 1 / (4 * (d : ℝ) * m) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hbase : (((Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
        fun ab ↦ (m : ℤ) ∣ ab.1 - ab.2).card : ℝ) / (N + 1 : ℝ) ^ 2 ≤
        (1 / (m : ℝ)) * (1 + 1 / (4 * (d : ℝ))) := by
      have hdiv := div_le_div_of_nonneg_right h1d (sq_nonneg (N + 1 : ℝ))
      have heq1 : ((N + 1 : ℝ) ^ 2 / m + (m : ℝ) / 4) / (N + 1 : ℝ) ^ 2 =
          1 / (m : ℝ) + (m : ℝ) / (4 * (N + 1 : ℝ) ^ 2) := by
        field_simp [hM_pos.ne', hm_pos.ne']
      have heq2 : (1 / (m : ℝ)) * (1 + 1 / (4 * (d : ℝ))) =
          1 / (m : ℝ) + 1 / (4 * (d : ℝ) * m) := by ring
      linarith
    have hpow : ((((Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
        fun ab ↦ (m : ℤ) ∣ ab.1 - ab.2).card : ℝ) / (N + 1 : ℝ) ^ 2) ^ d ≤
        2 * ((1 : ℝ) / (m : ℝ) ^ d) := by
      have hp1 := pow_le_pow_left₀ (by positivity) hbase d
      have hp2 : (1 + 1 / (4 * (d : ℝ))) ^ d ≤ 2 := by
        have hlexp : 1 + 1 / (4 * (d : ℝ)) ≤ Real.exp (1 / (4 * (d : ℝ))) := by
          linarith [Real.add_one_le_exp (1 / (4 * (d : ℝ)))]
        calc (1 + 1 / (4 * (d : ℝ))) ^ d
            ≤ (Real.exp (1 / (4 * (d : ℝ)))) ^ d := pow_le_pow_left₀ (by positivity) hlexp d
          _ = Real.exp (1 / 4) := by
              rw [← Real.exp_nat_mul]; congr 1; field_simp [hd_pos.ne']
          _ ≤ 2 := hexp_quarter
      rw [mul_pow, one_div_pow] at hp1
      calc _ ≤ (1 / (m : ℝ) ^ d) * 2 :=
            hp1.trans (mul_le_mul_of_nonneg_left hp2 (by positivity))
        _ = 2 * (1 / (m : ℝ) ^ d) := mul_comm _ _
    calc (K : ℝ) ^ 2 * _ ≤ (K : ℝ) ^ 2 * (2 * ((1 : ℝ) / (m : ℝ) ^ d)) := by gcongr
      _ = 2 * (K : ℝ) ^ 2 * ((1 : ℝ) / (m : ℝ) ^ d) := by ring
  calc _ ≤ ∑ m ∈ (Finset.Ioc M₂ N).filter
          (fun m : ℕ ↦ (m : ℝ) ≤ (N + 1 : ℝ) / Real.sqrt d),
          2 * (K : ℝ) ^ 2 * ((1 : ℝ) / (m : ℝ) ^ d) := Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ Finset.Ioc M₂ N, 2 * (K : ℝ) ^ 2 * ((1 : ℝ) / (m : ℝ) ^ d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = 2 * (K : ℝ) ^ 2 * ∑ m ∈ Finset.Ioc M₂ N, (1 : ℝ) / (m : ℝ) ^ d := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * (K : ℝ) ^ 2 * (1 / (M₂ : ℝ) ^ (d - 1)) := by gcongr; exact sum_Ioc_inv_pow_le hd hM2
    _ = 2 * (K : ℝ) ^ 2 / (M₂ : ℝ) ^ (d - 1) := by ring

private lemma tail_large_sum_le {d N K M₂ : ℕ} (hd : 2 ≤ d) (hK2 : 2 ≤ K) (hK : K ≤ 2 ^ d)
    (hN_log : 100 ≤ Real.log N) (hd_lt : (d : ℝ) < Real.sqrt N) :
    ∑ m ∈ (Finset.Ioc M₂ N).filter (fun m : ℕ ↦ ¬ (m : ℝ) ≤ (N + 1 : ℝ) / Real.sqrt d),
        (K : ℝ) ^ 2 * ((((Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
          fun ab ↦ (m : ℤ) ∣ ab.1 - ab.2).card : ℝ) / (N + 1 : ℝ) ^ 2) ^ d ≤
      16 * ((d : ℝ) * K / Real.sqrt N) := by
  obtain ⟨h64, _, _⟩ := exp_large_N_bounds hN_log
  have hsqrtN_pos : 0 < Real.sqrt N := by linarith
  have hN_pos : (0 : ℝ) < N := by
    have hsq : (64 : ℝ) ^ 2 < (Real.sqrt N) ^ 2 := by gcongr
    rw [Real.sq_sqrt (Nat.cast_nonneg N)] at hsq; linarith
  have hd_pos : (0 : ℝ) < d := by positivity
  have h8_lt : 8 * Real.sqrt d < Real.sqrt N := by
    refine lt_of_pow_lt_pow_left₀ 2 hsqrtN_pos.le ?_
    rw [mul_pow, Real.sq_sqrt hd_pos.le, show (8 : ℝ) ^ 2 = 64 by norm_num]
    calc 64 * (d : ℝ) < 64 * Real.sqrt N := by gcongr
      _ < Real.sqrt N * Real.sqrt N := by gcongr
      _ = (Real.sqrt N) ^ 2 := (sq _).symm
  have hratio_le : 8 * Real.sqrt d / (N + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hsqrt_le : Real.sqrt N ≤ N := by
      calc Real.sqrt N = Real.sqrt N * 1 := (mul_one _).symm
        _ ≤ Real.sqrt N * Real.sqrt N := by gcongr; linarith
        _ = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
    linarith
  have hterm : ∀ m ∈ (Finset.Ioc M₂ N).filter
      (fun m : ℕ ↦ ¬ (m : ℝ) ≤ (N + 1 : ℝ) / Real.sqrt d),
      (K : ℝ) ^ 2 * ((((Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
        fun ab ↦ (m : ℤ) ∣ ab.1 - ab.2).card : ℝ) / (N + 1 : ℝ) ^ 2) ^ d ≤
      64 / ((N : ℝ) * Real.sqrt N) := fun m hm ↦ by
    obtain ⟨hm_Ioc, hm_gt⟩ := Finset.mem_filter.mp hm
    rw [not_le] at hm_gt
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm_Ioc).1; omega
    have hm_leN : (m : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Ioc.mp hm_Ioc).2
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have h1d := card_pair1D_le N m hm1
    have hsqrt_d1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ d))
    have hbase : (((Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
        fun ab ↦ (m : ℤ) ∣ ab.1 - ab.2).card : ℝ) / (N + 1 : ℝ) ^ 2 ≤
        2 * Real.sqrt d / (N + 1 : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right h1d (sq_nonneg (N + 1 : ℝ))
      have heq1 : ((N + 1 : ℝ) ^ 2 / m + (m : ℝ) / 4) / (N + 1 : ℝ) ^ 2 =
          1 / (m : ℝ) + (m : ℝ) / (4 * (N + 1 : ℝ) ^ 2) := by
        field_simp [hm_pos.ne']
      have h_inv : 1 / (m : ℝ) ≤ Real.sqrt d / (N + 1 : ℝ) := by
        rw [div_le_div_iff₀ hm_pos (by positivity)]
        have := (div_lt_iff₀ (Real.sqrt_pos.mpr hd_pos)).mp hm_gt
        linarith
      have h_tail : (m : ℝ) / (4 * (N + 1 : ℝ) ^ 2) ≤ Real.sqrt d / (N + 1 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h_n1 : (N + 1 : ℝ) ≤ 4 * (N + 1 : ℝ) * Real.sqrt d := by
          calc (N + 1 : ℝ) = (N + 1 : ℝ) * 1 := (mul_one _).symm
            _ ≤ 4 * (N + 1 : ℝ) * Real.sqrt d := by nlinarith only [hsqrt_d1, hN_pos]
        calc (m : ℝ) * (N + 1 : ℝ) ≤ (N + 1 : ℝ) * (N + 1 : ℝ) := by gcongr; linarith
          _ ≤ Real.sqrt d * (4 * (N + 1 : ℝ) ^ 2) := by nlinarith only [h_n1, hN_pos]
      have hsum2 : Real.sqrt d / (N + 1 : ℝ) + Real.sqrt d / (N + 1 : ℝ) =
          2 * Real.sqrt d / (N + 1 : ℝ) := by ring
      linarith
    have hK_sq : (K : ℝ) ^ 2 ≤ (4 : ℝ) ^ d := by
      have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hK
      have h2 := pow_le_pow_left₀ (by positivity) hK_le 2
      rwa [← pow_mul, mul_comm d 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2
    calc (K : ℝ) ^ 2 * _ ≤ (4 : ℝ) ^ d * (2 * Real.sqrt d / (N + 1 : ℝ)) ^ d := by gcongr
      _ = (8 * Real.sqrt d / (N + 1 : ℝ)) ^ d := by
          rw [← mul_pow]; congr 1; ring
      _ ≤ (8 * Real.sqrt d / (N + 1 : ℝ)) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) hratio_le hd
      _ = 64 * (d : ℝ) / (N + 1 : ℝ) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hd_pos.le]; ring
      _ ≤ 64 * Real.sqrt N / (N : ℝ) ^ 2 := by gcongr; linarith
      _ = 64 / ((N : ℝ) * Real.sqrt N) := by
          field_simp [hN_pos.ne', hsqrtN_pos.ne']
          exact Real.sq_sqrt (Nat.cast_nonneg N)
  calc _ ≤ ∑ _m ∈ (Finset.Ioc M₂ N).filter
          (fun m : ℕ ↦ ¬ (m : ℝ) ≤ (N + 1 : ℝ) / Real.sqrt d),
          64 / ((N : ℝ) * Real.sqrt N) := Finset.sum_le_sum hterm
    _ ≤ (N : ℝ) * (64 / ((N : ℝ) * Real.sqrt N)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        have hsub : (Finset.Ioc M₂ N).filter
            (fun m : ℕ ↦ ¬ (m : ℝ) ≤ (N + 1 : ℝ) / Real.sqrt d) ⊆ Finset.Ioc 0 N :=
          (Finset.filter_subset _ _).trans (Finset.Ioc_subset_Ioc (Nat.zero_le M₂) le_rfl)
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    _ = 64 / Real.sqrt N := by field_simp [hN_pos.ne']
    _ ≤ 16 * ((d : ℝ) * K / Real.sqrt N) := by
        have hdK : (4 : ℝ) ≤ (d : ℝ) * K := by exact_mod_cast Nat.mul_le_mul hd hK2
        rw [show 16 * ((d : ℝ) * K / Real.sqrt N) = (16 * ((d : ℝ) * K)) / Real.sqrt N by ring]
        gcongr; linarith

private lemma inv_M2_pow_le {d N : ℕ} (hN_log : 100 ≤ Real.log N) :
    (1 : ℝ) / ((Nat.floor (Real.log N) : ℝ)) ^ (d - 1) ≤
      (2 : ℝ) ^ (d - 1) / (Real.log N) ^ (d - 1) := by
  have hM2_pos : (1 : ℝ) ≤ Nat.floor (Real.log N) := by
    exact_mod_cast Nat.le_floor (by norm_num; linarith)
  have hlt : Real.log N < Nat.floor (Real.log N) + 1 := Nat.lt_floor_add_one _
  have hle : Real.log N / 2 ≤ Nat.floor (Real.log N) := by linarith
  calc (1 : ℝ) / ((Nat.floor (Real.log N) : ℝ)) ^ (d - 1)
      ≤ 1 / (Real.log N / 2) ^ (d - 1) := by gcongr
    _ = (2 : ℝ) ^ (d - 1) / (Real.log N) ^ (d - 1) := by rw [div_pow, one_div_div]

private lemma tail_primes_card_bound {d N K : ℕ} (hd : 2 ≤ d) (hK2 : 2 ≤ K) (hK : K ≤ 2 ^ d)
    (hN_log : 100 ≤ Real.log N) (hd_lt : (d : ℝ) < Real.sqrt N) :
    let M₂ := Nat.floor (Real.log N)
    |((omegaKBounded d N K M₂).card : ℝ) / ((hypercubeLattice d N).card : ℝ) ^ K -
        ((selfVisiblePolytopes d N K).card : ℝ) / ((hypercubeLattice d N).card : ℝ) ^ K| ≤
      16 * ((d : ℝ) * K / Real.sqrt N) + (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) := by
  intro M₂
  have hM2 : 2 ≤ M₂ := Nat.le_floor (by norm_num; linarith)
  have hsub := selfVisiblePolytopes_subset_omegaKBounded d N K M₂
  have hdiff_eq : ((omegaKBounded d N K M₂).card : ℝ) - ((selfVisiblePolytopes d N K).card : ℝ) =
      ((omegaKBounded d N K M₂ \ selfVisiblePolytopes d N K).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  have hden_pos : (0 : ℝ) < ((hypercubeLattice d N).card : ℝ) ^ K := by
    rw [card_hypercubeLattice]; positivity
  have hnonneg : 0 ≤ ((omegaKBounded d N K M₂).card : ℝ) / ((hypercubeLattice d N).card : ℝ) ^ K -
      ((selfVisiblePolytopes d N K).card : ℝ) / ((hypercubeLattice d N).card : ℝ) ^ K := by
    rw [← sub_div, hdiff_eq]; positivity
  rw [abs_of_nonneg hnonneg, ← sub_div, hdiff_eq]
  let P_small := fun m : ℕ ↦ (m : ℝ) ≤ (N + 1 : ℝ) / Real.sqrt d
  have hcard_split : ((omegaKBounded d N K M₂ \ selfVisiblePolytopes d N K).card : ℝ) ≤
      ∑ m ∈ (Finset.Ioc M₂ N).filter P_small,
        (((cubeFinset d N K).filter fun P ↦
          ∃ i j : Fin K, i ≠ j ∧ ∀ l : Fin d, (m : ℤ) ∣ P i l - P j l).card : ℝ) +
      ∑ m ∈ (Finset.Ioc M₂ N).filter (fun m ↦ ¬ P_small m),
        (((cubeFinset d N K).filter fun P ↦
          ∃ i j : Fin K, i ≠ j ∧ ∀ l : Fin d, (m : ℤ) ∣ P i l - P j l).card : ℝ) := by
    have h1 : (omegaKBounded d N K M₂ \ selfVisiblePolytopes d N K).card ≤
        ∑ m ∈ Finset.Ioc M₂ N, ((cubeFinset d N K).filter fun P ↦
          ∃ i j : Fin K, i ≠ j ∧ ∀ l : Fin d, (m : ℤ) ∣ P i l - P j l).card :=
      (Finset.card_le_card (omegaKBounded_sdiff_subset hM2)).trans Finset.card_biUnion_le
    have h1R := Nat.cast_le (α := ℝ).mpr h1
    push_cast at h1R
    rwa [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc M₂ N) P_small] at h1R
  have hsplit_div :
      ((omegaKBounded d N K M₂ \ selfVisiblePolytopes d N K).card : ℝ) /
        ((hypercubeLattice d N).card : ℝ) ^ K ≤
      16 * ((d : ℝ) * K / Real.sqrt N) + 2 * (K : ℝ) ^ 2 / (M₂ : ℝ) ^ (d - 1) := by
    calc _ ≤ (∑ m ∈ (Finset.Ioc M₂ N).filter P_small,
            (((cubeFinset d N K).filter fun P ↦
              ∃ i j : Fin K, i ≠ j ∧ ∀ l : Fin d, (m : ℤ) ∣ P i l - P j l).card : ℝ) /
              ((hypercubeLattice d N).card : ℝ) ^ K) +
          (∑ m ∈ (Finset.Ioc M₂ N).filter (fun m ↦ ¬ P_small m),
            (((cubeFinset d N K).filter fun P ↦
              ∃ i j : Fin K, i ≠ j ∧ ∀ l : Fin d, (m : ℤ) ∣ P i l - P j l).card : ℝ) /
              ((hypercubeLattice d N).card : ℝ) ^ K) := by
          rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
          exact div_le_div_of_nonneg_right hcard_split hden_pos.le
      _ ≤ 2 * (K : ℝ) ^ 2 / (M₂ : ℝ) ^ (d - 1) + 16 * ((d : ℝ) * K / Real.sqrt N) := by
          refine add_le_add
            ((Finset.sum_le_sum fun m _ ↦ badM_card_le hK2 m).trans
              (tail_small_sum_le hd (by omega)))
            ((Finset.sum_le_sum fun m _ ↦ badM_card_le hK2 m).trans
              (tail_large_sum_le hd hK2 hK hN_log hd_lt))
      _ = _ := add_comm _ _
  have hlog_tail : 2 * (K : ℝ) ^ 2 / (M₂ : ℝ) ^ (d - 1) ≤
      (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) := by
    calc 2 * (K : ℝ) ^ 2 / (M₂ : ℝ) ^ (d - 1)
        = (2 * (K : ℝ) ^ 2) * (1 / (M₂ : ℝ) ^ (d - 1)) := by ring
      _ ≤ (2 * (K : ℝ) ^ 2) * ((2 : ℝ) ^ (d - 1) / (Real.log N) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left (inv_M2_pow_le hN_log) (by positivity)
      _ = (2 * (2 : ℝ) ^ (d - 1)) * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) := by ring
      _ = (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
  linarith

private lemma bonferroni_sdiff_bounds {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (A₀ : Finset α) (S : Finset ι) (E : ι → Finset α) :
    (A₀.card : ℝ) - ∑ p ∈ S, ((A₀ ∩ E p).card : ℝ) ≤ ((A₀ \ S.biUnion E).card : ℝ) ∧
      ((A₀ \ S.biUnion E).card : ℝ) ≤
        (A₀.card : ℝ) - ∑ p ∈ S, ((A₀ ∩ E p).card : ℝ) +
          ∑ p ∈ S, ∑ q ∈ S, if p = q then 0 else ((E p ∩ E q).card : ℝ) := by
  let c : α → ℕ := fun x ↦ (S.filter fun p ↦ x ∈ E p).card
  have hc0 : ∀ x, x ∉ S.biUnion E → c x = 0 := fun x hx ↦ by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hpS hpE; exact hx (Finset.mem_biUnion.mpr ⟨p, hpS, hpE⟩)
  have hcard_sdiff : ((A₀ \ S.biUnion E).card : ℝ) =
      ∑ x ∈ A₀, if x ∉ S.biUnion E then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]; norm_cast; congr 1; ext x; simp [Finset.mem_sdiff, Finset.mem_filter]
  have hsum_c : ∑ x ∈ A₀, (c x : ℝ) = ∑ p ∈ S, ((A₀ ∩ E p).card : ℝ) := by
    calc ∑ x ∈ A₀, (c x : ℝ)
        = ∑ x ∈ A₀, ∑ p ∈ S, if x ∈ E p then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_boole]
      _ = ∑ p ∈ S, ∑ x ∈ A₀, if x ∈ E p then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ p ∈ S, ((A₀ ∩ E p).card : ℝ) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
  have hsum_pairs : ∑ x ∈ A₀, (c x : ℝ) * ((c x : ℝ) - 1) ≤
      ∑ p ∈ S, ∑ q ∈ S, if p = q then 0 else ((E p ∩ E q).card : ℝ) := by
    have hpt : ∀ x ∈ A₀, (c x : ℝ) * ((c x : ℝ) - 1) =
        ∑ p ∈ S, ∑ q ∈ S, if p = q then 0 else if x ∈ E p ∩ E q then (1 : ℝ) else 0 := fun x _ ↦ by
      have hid : ∀ p q,
          (if p = q then (0 : ℝ) else if x ∈ E p ∩ E q then 1 else 0) =
          (if x ∈ E p then (1 : ℝ) else 0) * (if x ∈ E q then (1 : ℝ) else 0) -
            if p = q then (if x ∈ E p then (1 : ℝ) else 0) else 0 := fun p q ↦ by
        by_cases hpq : p = q <;> by_cases hp : x ∈ E p <;> by_cases hq : x ∈ E q <;>
          simp [hpq, hp, hq]
      simp_rw [hid, Finset.sum_sub_distrib, ← Finset.sum_mul_sum, Finset.sum_ite_eq]
      have hsub : ∑ p ∈ S, (if p ∈ S then (if x ∈ E p then (1 : ℝ) else 0) else 0) =
          (c x : ℝ) := by
        rw [Finset.sum_congr rfl (g := fun p ↦ if x ∈ E p then (1 : ℝ) else 0)
          fun p hp ↦ by simp only [hp, ↓reduceIte], Finset.sum_boole]
      have hsq : ∑ p ∈ S, (if x ∈ E p then (1 : ℝ) else 0) = (c x : ℝ) := by
        rw [Finset.sum_boole]
      rw [hsq, hsub]; ring
    calc ∑ x ∈ A₀, (c x : ℝ) * ((c x : ℝ) - 1)
        = ∑ x ∈ A₀, ∑ p ∈ S, ∑ q ∈ S,
            if p = q then 0 else if x ∈ E p ∩ E q then (1 : ℝ) else 0 := Finset.sum_congr rfl hpt
      _ = ∑ p ∈ S, ∑ q ∈ S, ∑ x ∈ A₀,
            if p = q then 0 else if x ∈ E p ∩ E q then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ ≤ ∑ p ∈ S, ∑ q ∈ S, if p = q then 0 else ((E p ∩ E q).card : ℝ) := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          by_cases hpq : p = q
          · simp [hpq]
          · simp only [hpq, ↓reduceIte, Finset.sum_boole]
            exact_mod_cast Finset.card_le_card (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
  refine ⟨?_, ?_⟩
  · calc (A₀.card : ℝ) - ∑ p ∈ S, ((A₀ ∩ E p).card : ℝ)
        = ∑ x ∈ A₀, ((1 : ℝ) - (c x : ℝ)) := by
          rw [Finset.sum_sub_distrib, hsum_c]; simp
      _ ≤ ∑ x ∈ A₀, (if x ∉ S.biUnion E then (1 : ℝ) else 0) := Finset.sum_le_sum fun x _ ↦ by
          by_cases hx : x ∈ S.biUnion E
          · obtain ⟨p, hpS, hpE⟩ := Finset.mem_biUnion.mp hx
            have hc1 : (1 : ℝ) ≤ c x := by
              exact_mod_cast Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hpE⟩⟩
            simp only [hx, not_true_eq_false, ↓reduceIte]; linarith
          · simp only [hx, not_false_eq_true, ↓reduceIte, hc0 x hx]; norm_num
      _ = ((A₀ \ S.biUnion E).card : ℝ) := hcard_sdiff.symm
  · calc ((A₀ \ S.biUnion E).card : ℝ)
        = ∑ x ∈ A₀, (if x ∉ S.biUnion E then (1 : ℝ) else 0) := hcard_sdiff
      _ ≤ ∑ x ∈ A₀, ((1 : ℝ) - (c x : ℝ) + (c x : ℝ) * ((c x : ℝ) - 1)) :=
          Finset.sum_le_sum fun x _ ↦ by
            by_cases hx : x ∈ S.biUnion E
            · simp only [hx, not_true_eq_false, ↓reduceIte]; linarith [sq_nonneg ((c x : ℝ) - 1)]
            · simp only [hx, not_false_eq_true, ↓reduceIte, hc0 x hx]; norm_num
      _ = (A₀.card : ℝ) - ∑ p ∈ S, ((A₀ ∩ E p).card : ℝ) +
            ∑ x ∈ A₀, (c x : ℝ) * ((c x : ℝ) - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_c]; simp
      _ ≤ _ := add_le_add le_rfl hsum_pairs

private lemma sum_Ioc_primes_one_sub_localFactor_le {d K M₁ M₂ : ℕ} (hd : 2 ≤ d)
    (hK : K ≤ 2 ^ d) (hM1 : 1 ≤ M₁) :
    ∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, (1 - localFactor d K p) ≤
      (K : ℝ) ^ 2 / (2 * (M₁ : ℝ) ^ (d - 1)) := by
  calc _ ≤ ∑ m ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, (K : ℝ) ^ 2 / (2 * (m : ℝ) ^ d) :=
        Finset.sum_le_sum fun p hp ↦ one_sub_localFactor_le_half
          (Finset.mem_filter.mp hp).2.two_le
          (hK.trans (Nat.pow_le_pow_left (Finset.mem_filter.mp hp).2.two_le d))
    _ ≤ ∑ m ∈ Finset.Ioc M₁ M₂, (K : ℝ) ^ 2 / (2 * (m : ℝ) ^ d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = ((K : ℝ) ^ 2 / 2) * ∑ m ∈ Finset.Ioc M₁ M₂, (1 : ℝ) / (m : ℝ) ^ d := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ ≤ ((K : ℝ) ^ 2 / 2) * (1 / (M₁ : ℝ) ^ (d - 1)) := by
        gcongr; exact sum_Ioc_inv_pow_le hd hM1
    _ = (K : ℝ) ^ 2 / (2 * (M₁ : ℝ) ^ (d - 1)) := by ring

private lemma sum_Ioc_primes_one_sub_localFactor_sq_le {d N K : ℕ} (hd : 2 ≤ d)
    (hK : K ≤ 2 ^ d) (hN_log : 100 ≤ Real.log N) (M₂ : ℕ) :
    let M₁ := Nat.floor (Real.log N / 5)
    (∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, (1 - localFactor d K p)) ^ 2 ≤
      (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) := by
  intro M₁
  have hM1_ge : Real.log N / 6 ≤ M₁ := by
    have h1 : Real.log N / 5 - 1 < M₁ := Nat.sub_one_lt_floor _
    linarith
  have hM1_pos : 1 ≤ M₁ := Nat.le_floor (by norm_num; linarith)
  have hsum := sum_Ioc_primes_one_sub_localFactor_le (K := K) (M₂ := M₂) hd hK hM1_pos
  have hsq : (∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, (1 - localFactor d K p)) ^ 2 ≤
      ((K : ℝ) ^ 2 / (2 * (M₁ : ℝ) ^ (d - 1))) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun p hp ↦ sub_nonneg.mpr
      (localFactor_nonneg_le_one (Finset.mem_filter.mp hp).2.two_le).2) hsum 2
  have hM1_sq : (2 * Real.log N) ^ (d - 1) ≤ ((M₁ : ℝ) ^ (d - 1)) ^ 2 := by
    rw [← pow_mul, mul_comm (d - 1) 2, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ (d - 1)
    have hL : (Real.log N / 6) ^ 2 ≤ (M₁ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hM1_ge 2
    have h72 : 2 * Real.log N ≤ (Real.log N / 6) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by norm_num)]
      calc 2 * Real.log N * 6 ^ 2 = 72 * Real.log N := by ring
        _ ≤ Real.log N * Real.log N := by gcongr; linarith
        _ = (Real.log N) ^ 2 := (sq _).symm
    exact h72.trans hL
  have hK_sq : (K : ℝ) ^ 2 ≤ 4 * (4 : ℝ) ^ (d - 1) := by
    have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hK
    calc (K : ℝ) ^ 2 ≤ ((2 : ℝ) ^ d) ^ 2 := pow_le_pow_left₀ (by positivity) hK_le 2
      _ = (4 : ℝ) ^ d := by rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
      _ = 4 * (4 : ℝ) ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hL_pos : 0 < Real.log N := by linarith
  calc _ ≤ ((K : ℝ) ^ 2 / (2 * (M₁ : ℝ) ^ (d - 1))) ^ 2 := hsq
    _ = ((K : ℝ) ^ 2 / 4) * ((K : ℝ) ^ 2 / ((M₁ : ℝ) ^ (d - 1)) ^ 2) := by ring
    _ ≤ ((K : ℝ) ^ 2 / 4) * (4 * (4 : ℝ) ^ (d - 1) / (2 * Real.log N) ^ (d - 1)) := by gcongr
    _ = (2 : ℝ) ^ (d - 1) * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) := by
        rw [mul_pow, show (4 : ℝ) ^ (d - 1) = (2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d - 1) by
          rw [← mul_pow]; norm_num]
        field_simp [hL_pos.ne']
    _ ≤ (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by omega)) (sq_nonneg _)) (by positivity)

private lemma box_err_le_sqrt {d N K : ℕ} {B : ℝ} (hN_log : 100 ≤ Real.log N)
    (hB_le : B ≤ Real.sqrt N) :
    2 * (d : ℝ) * K * B / (N + 1 : ℝ) ≤ 2 * ((d : ℝ) * K / Real.sqrt N) := by
  obtain ⟨h64, _, _⟩ := exp_large_N_bounds hN_log
  have hsqrtN_pos : 0 < Real.sqrt N := by linarith
  have hsqrt_div : Real.sqrt N / (N + 1 : ℝ) ≤ 1 / Real.sqrt N := by
    rw [div_le_div_iff₀ (by positivity) hsqrtN_pos, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    linarith
  calc 2 * (d : ℝ) * K * B / (N + 1 : ℝ)
      ≤ 2 * (d : ℝ) * K * Real.sqrt N / (N + 1 : ℝ) := by gcongr
    _ = 2 * ((d : ℝ) * K * (Real.sqrt N / (N + 1 : ℝ))) := by ring
    _ ≤ 2 * ((d : ℝ) * K * (1 / Real.sqrt N)) := by gcongr
    _ = 2 * ((d : ℝ) * K / Real.sqrt N) := by ring

private lemma primes_range_union_split {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    (Finset.range (M₂ + 1)).filter Nat.Prime =
      (Finset.range (M₁ + 1)).filter Nat.Prime ∪ (Finset.Ioc M₁ M₂).filter Nat.Prime ∧
    Disjoint ((Finset.range (M₁ + 1)).filter Nat.Prime) ((Finset.Ioc M₁ M₂).filter Nat.Prime) := by
  refine ⟨?_, Finset.disjoint_left.mpr fun p h0 h1 ↦ by
    have := Finset.mem_range.mp (Finset.mem_filter.mp h0).1
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).1; omega⟩
  ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨hp, hpr⟩; by_cases h : p < M₁ + 1
    · exact Or.inl ⟨h, hpr⟩
    · exact Or.inr ⟨⟨by omega, by omega⟩, hpr⟩
  · rintro (⟨h, hpr⟩ | ⟨⟨_, h⟩, hpr⟩) <;> exact ⟨by omega, hpr⟩

private lemma omegaKBounded_bonferroni_bound {d N K : ℕ} (hd : 2 ≤ d) (hK2 : 2 ≤ K)
    (hK : K ≤ 2 ^ d) (hN_log : 100 ≤ Real.log N) :
    let M₁ := Nat.floor (Real.log N / 5)
    let M₂ := Nat.floor (Real.log N)
    let S₀ := (Finset.range (M₁ + 1)).filter Nat.Prime
    let S₁ := (Finset.Ioc M₁ M₂).filter Nat.Prime
    |((omegaKBounded d N K M₂).card : ℝ) / ((hypercubeLattice d N).card : ℝ) ^ K -
        (∏ p ∈ S₀, localFactor d K p) * (1 - ∑ p ∈ S₁, (1 - localFactor d K p))| ≤
      6 * ((d : ℝ) * K / Real.sqrt N) + (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) := by
  intro M₁ M₂ S₀ S₁
  obtain ⟨_, hL4, hB1⟩ := exp_large_N_bounds hN_log
  have hL_pos : 1 ≤ Real.log N := by linarith
  have hM1_le : M₁ ≤ M₂ := Nat.floor_mono (by linarith)
  let A₀ := (cubeFinset d N K).filter fun x ↦
    ∀ p ∈ S₀, ∀ i j : Fin K, i ≠ j → ¬ ∀ l : Fin d, (p : ℤ) ∣ x i l - x j l
  let E : ℕ → Finset (Fin K → Fin d → ℤ) := fun p ↦
    (cubeFinset d N K).filter fun x ↦ ∃ i j : Fin K, i ≠ j ∧ ∀ l : Fin d, (p : ℤ) ∣ x i l - x j l
  have hS01 : (Finset.range (M₂ + 1)).filter Nat.Prime = S₀ ∪ S₁ :=
    (primes_range_union_split hM1_le).1
  have hdisj : Disjoint S₀ S₁ := (primes_range_union_split hM1_le).2
  have h_omega_eq : omegaKBounded d N K M₂ = A₀ \ S₁.biUnion E := by
    ext x
    simp only [omegaKBounded, A₀, E, hS01, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union,
      Finset.mem_biUnion]
    constructor
    · rintro ⟨hx, hall⟩
      refine ⟨⟨hx, fun p hp ↦ hall p (Or.inl hp)⟩, ?_⟩
      rintro ⟨p, hp, _, i, j, hij, hdvd⟩
      exact hall p (Or.inr hp) i j hij hdvd
    · rintro ⟨⟨hx, h0⟩, h1⟩
      refine ⟨hx, fun p hp i j hij hdvd ↦ ?_⟩
      rcases hp with hp0 | hp1
      · exact h0 p hp0 i j hij hdvd
      · exact h1 ⟨p, hp1, hx, i, j, hij, hdvd⟩
  have hS₀_prime : ∀ p ∈ S₀, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hS₁_prime : ∀ p ∈ S₁, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hprim : ∏ p ∈ S₀, p = primorial M₁ := rfl
  let den : ℝ := ((hypercubeLattice d N).card : ℝ) ^ K
  have hden_pos : 0 < den := by dsimp [den]; rw [card_hypercubeLattice]; positivity
  let P₀ : ℝ := ∏ p ∈ S₀, localFactor d K p
  let a : ℕ → ℝ := fun p ↦ 1 - localFactor d K p
  have hA₀_err : |((A₀.card : ℝ) / den) - P₀| ≤ 2 * ((d : ℝ) * K / Real.sqrt N) := by
    have hb := periodic_crt_box_bound (d := d) (N := N) (K := K) (by omega) (by omega) hK S₀ ∅
      hS₀_prime (fun _ h ↦ absurd h (Finset.notMem_empty _)) (Finset.disjoint_empty_right _)
    have hfilt : (cubeFinset d N K).filter (fun x ↦
        (∀ p ∈ S₀, ∀ i j : Fin K, i ≠ j → ¬ ∀ l : Fin d, (p : ℤ) ∣ x i l - x j l) ∧
        (∀ p ∈ (∅ : Finset ℕ), ∃ i j : Fin K, i ≠ j ∧ ∀ l : Fin d, (p : ℤ) ∣ x i l - x j l)) =
        A₀ := by ext x; simp [A₀]
    rw [hfilt, Finset.prod_empty, mul_one, Finset.union_empty, hprim] at hb
    refine hb.trans (box_err_le_sqrt hN_log ?_)
    calc (primorial M₁ : ℝ) = (primorial M₁ : ℝ) * 1 := (mul_one _).symm
      _ ≤ (primorial M₁ : ℝ) * (Real.log N) ^ 2 := by gcongr; nlinarith [hL_pos]
      _ ≤ Real.sqrt N := hB1
  have hS1_card : (S₁.card : ℝ) ≤ Real.log N := by
    have h1 : S₁.card ≤ M₂ :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [Nat.card_Ioc])
    exact (by exact_mod_cast h1 : (S₁.card : ℝ) ≤ M₂).trans (Nat.floor_le (by linarith))
  have hAE_err : |∑ p ∈ S₁, ((A₀ ∩ E p).card : ℝ) / den - ∑ p ∈ S₁, P₀ * a p| ≤
      2 * ((d : ℝ) * K / Real.sqrt N) := by
    have hpt : ∀ p ∈ S₁, |((A₀ ∩ E p).card : ℝ) / den - P₀ * a p| ≤
        2 * (d : ℝ) * K * ((primorial M₁ : ℝ) * (p : ℝ)) / (N + 1 : ℝ) := fun p hp ↦ by
      have hp_prime := hS₁_prime p hp
      have hdisj_p : Disjoint S₀ {p} := Finset.disjoint_singleton_right.mpr
        (Finset.disjoint_right.mp hdisj hp)
      have hb := periodic_crt_box_bound (d := d) (N := N) (K := K) (by omega) (by omega) hK S₀ {p}
        hS₀_prime (fun q hq ↦ (Finset.mem_singleton.mp hq) ▸ hp_prime) hdisj_p
      have hfilt : (cubeFinset d N K).filter (fun x ↦
          (∀ q ∈ S₀, ∀ i j : Fin K, i ≠ j → ¬ ∀ l : Fin d, (q : ℤ) ∣ x i l - x j l) ∧
          (∀ q ∈ ({p} : Finset ℕ), ∃ i j : Fin K, i ≠ j ∧ ∀ l : Fin d, (q : ℤ) ∣ x i l - x j l)) =
          A₀ ∩ E p := by
        ext x; simp only [A₀, E, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton,
          forall_eq]; tauto
      rw [hfilt, Finset.prod_singleton, Finset.union_comm] at hb
      have hprod_p : ∏ q ∈ {p} ∪ S₀, q = primorial M₁ * p := by
        rw [Finset.prod_union hdisj_p.symm, Finset.prod_singleton, hprim, mul_comm]
      rwa [hprod_p, Nat.cast_mul] at hb
    calc |∑ p ∈ S₁, ((A₀ ∩ E p).card : ℝ) / den - ∑ p ∈ S₁, P₀ * a p|
        = |∑ p ∈ S₁, (((A₀ ∩ E p).card : ℝ) / den - P₀ * a p)| := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ p ∈ S₁, |((A₀ ∩ E p).card : ℝ) / den - P₀ * a p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ S₁, 2 * (d : ℝ) * K * ((primorial M₁ : ℝ) * p) / (N + 1 : ℝ) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ _p ∈ S₁, 2 * (d : ℝ) * K * ((primorial M₁ : ℝ) * Real.log N) / (N + 1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_le : (p : ℝ) ≤ Real.log N :=
            (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2 :
              (p : ℝ) ≤ M₂).trans (Nat.floor_le (by linarith))
          gcongr
      _ = (S₁.card : ℝ) * (2 * (d : ℝ) * K * ((primorial M₁ : ℝ) * Real.log N) / (N + 1 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (d : ℝ) * K * ((primorial M₁ : ℝ) * (Real.log N) ^ 2) / (N + 1 : ℝ) := by
          have h1 : (S₁.card : ℝ) * (2 * (d : ℝ) * K * ((primorial M₁ : ℝ) * Real.log N) /
              (N + 1 : ℝ)) ≤
              Real.log N * (2 * (d : ℝ) * K * ((primorial M₁ : ℝ) * Real.log N) / (N + 1 : ℝ)) := by
            gcongr
          linarith [show Real.log N * (2 * (d : ℝ) * K * ((primorial M₁ : ℝ) * Real.log N) /
              (N + 1 : ℝ)) =
            2 * (d : ℝ) * K * ((primorial M₁ : ℝ) * (Real.log N) ^ 2) / (N + 1 : ℝ) by ring]
      _ ≤ 2 * ((d : ℝ) * K / Real.sqrt N) := box_err_le_sqrt hN_log hB1
  have hEE_err : ∑ p ∈ S₁, ∑ q ∈ S₁, (if p = q then (0 : ℝ) else ((E p ∩ E q).card : ℝ) / den) ≤
      2 * ((d : ℝ) * K / Real.sqrt N) + (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) := by
    have hpt : ∀ p ∈ S₁, ∀ q ∈ S₁,
        (if p = q then (0 : ℝ) else ((E p ∩ E q).card : ℝ) / den) ≤
        a p * a q + 2 * (d : ℝ) * K * (Real.log N) ^ 2 / (N + 1 : ℝ) := fun p hp q hq ↦ by
      by_cases hpq : p = q
      · simp only [hpq, ↓reduceIte]
        have hap : 0 ≤ a p := sub_nonneg.mpr (localFactor_nonneg_le_one (hS₁_prime p hp).two_le).2
        have haq : 0 ≤ a q := sub_nonneg.mpr (localFactor_nonneg_le_one (hS₁_prime q hq).two_le).2
        positivity
      · simp only [hpq, ↓reduceIte]
        have hb := periodic_crt_box_bound (d := d) (N := N) (K := K) (by omega) (by omega) hK
          ∅ {p, q} (fun _ h ↦ absurd h (Finset.notMem_empty _)) (fun r hr ↦ by
            rcases Finset.mem_insert.mp hr with h | hr'
            · rw [h]; exact hS₁_prime p hp
            · rw [Finset.mem_singleton.mp hr']; exact hS₁_prime q hq) (Finset.disjoint_empty_left _)
        have hfilt : (cubeFinset d N K).filter (fun x ↦
            (∀ r ∈ (∅ : Finset ℕ), ∀ i j : Fin K, i ≠ j → ¬ ∀ l : Fin d, (r : ℤ) ∣ x i l - x j l) ∧
            (∀ r ∈ ({p, q} : Finset ℕ),
              ∃ i j : Fin K, i ≠ j ∧ ∀ l : Fin d, (r : ℤ) ∣ x i l - x j l)) =
            E p ∩ E q := by
          ext x; simp only [E, Finset.mem_inter, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton, Finset.notMem_empty, IsEmpty.forall_iff,
            forall_eq_or_imp, forall_eq]; tauto
        rw [hfilt, Finset.prod_empty, one_mul, Finset.empty_union, Finset.prod_pair hpq,
          Finset.prod_pair hpq] at hb
        have h1 := (abs_le.mp hb).2
        have hp_le : (p : ℝ) ≤ Real.log N :=
          (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2 :
            (p : ℝ) ≤ M₂).trans (Nat.floor_le (by linarith))
        have hq_le : (q : ℝ) ≤ Real.log N :=
          (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2 :
            (q : ℝ) ≤ M₂).trans (Nat.floor_le (by linarith))
        have hbox_le : 2 * (d : ℝ) * K * (((p * q : ℕ) : ℝ)) / (N + 1 : ℝ) ≤
            2 * (d : ℝ) * K * (Real.log N) ^ 2 / (N + 1 : ℝ) := by
          rw [Nat.cast_mul]; gcongr; rw [sq]
          exact mul_le_mul hp_le hq_le (by positivity) (by positivity)
        linarith
    calc ∑ p ∈ S₁, ∑ q ∈ S₁, (if p = q then (0 : ℝ) else ((E p ∩ E q).card : ℝ) / den)
        ≤ ∑ p ∈ S₁, ∑ q ∈ S₁, (a p * a q + 2 * (d : ℝ) * K * (Real.log N) ^ 2 / (N + 1 : ℝ)) :=
          Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hpt p hp q hq
      _ = (∑ p ∈ S₁, a p) ^ 2 + (S₁.card : ℝ) ^ 2 *
            (2 * (d : ℝ) * K * (Real.log N) ^ 2 / (N + 1 : ℝ)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
            ← Finset.sum_mul, sq]; ring
      _ ≤ (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) +
            (Real.log N) ^ 2 * (2 * (d : ℝ) * K * (Real.log N) ^ 2 / (N + 1 : ℝ)) := by
          gcongr; exact sum_Ioc_primes_one_sub_localFactor_sq_le hd hK hN_log M₂
      _ ≤ (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) + 2 * ((d : ℝ) * K / Real.sqrt N) := by
          have hbox : (Real.log N) ^ 2 * (2 * (d : ℝ) * K * (Real.log N) ^ 2 / (N + 1 : ℝ)) ≤
              2 * ((d : ℝ) * K / Real.sqrt N) := by
            rw [show (Real.log N) ^ 2 * (2 * (d : ℝ) * K * (Real.log N) ^ 2 / (N + 1 : ℝ)) =
                2 * (d : ℝ) * K * (Real.log N) ^ 4 / (N + 1 : ℝ) by ring]
            exact box_err_le_sqrt hN_log hL4
          linarith
      _ = _ := add_comm _ _
  have hbon := bonferroni_sdiff_bounds A₀ S₁ E
  rw [← h_omega_eq] at hbon
  have hlow_div : (A₀.card : ℝ) / den - ∑ p ∈ S₁, ((A₀ ∩ E p).card : ℝ) / den ≤
      ((omegaKBounded d N K M₂).card : ℝ) / den := by
    rw [← Finset.sum_div, ← sub_div]; exact div_le_div_of_nonneg_right hbon.1 hden_pos.le
  have hupp_div : ((omegaKBounded d N K M₂).card : ℝ) / den ≤
      (A₀.card : ℝ) / den - ∑ p ∈ S₁, ((A₀ ∩ E p).card : ℝ) / den +
        ∑ p ∈ S₁, ∑ q ∈ S₁, if p = q then (0 : ℝ) else ((E p ∩ E q).card : ℝ) / den := by
    have hsum_div : ∑ p ∈ S₁, ∑ q ∈ S₁, (if p = q then (0 : ℝ) else ((E p ∩ E q).card : ℝ) / den) =
        (∑ p ∈ S₁, ∑ q ∈ S₁, if p = q then (0 : ℝ) else ((E p ∩ E q).card : ℝ)) / den := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> simp
    rw [hsum_div, ← Finset.sum_div, ← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right hbon.2 hden_pos.le
  have hmain_eq : P₀ * (1 - ∑ p ∈ S₁, a p) = P₀ - ∑ p ∈ S₁, P₀ * a p := by
    rw [mul_sub, mul_one, Finset.mul_sum]
  rw [hmain_eq]
  have h1 := abs_le.mp hA₀_err
  have h2 := abs_le.mp hAE_err
  have hpos_tail : 0 ≤ 2 * ((d : ℝ) * K / Real.sqrt N) +
      (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) := by positivity
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩ <;> linarith

private lemma finite_euler_prod_diff_bound {d N K : ℕ} (hd : 2 ≤ d) (hK : K ≤ 2 ^ d)
    (hN_log : 100 ≤ Real.log N) :
    let M₁ := Nat.floor (Real.log N / 5)
    let M₂ := Nat.floor (Real.log N)
    let S₀ := (Finset.range (M₁ + 1)).filter Nat.Prime
    let S₁ := (Finset.Ioc M₁ M₂).filter Nat.Prime
    |(∏ p ∈ S₀, localFactor d K p) * (1 - ∑ p ∈ S₁, (1 - localFactor d K p)) -
        selfVisibleConst d K| ≤
      2 * ((2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1)) := by
  intro M₁ M₂ S₀ S₁
  have hM1_le : M₁ ≤ M₂ := Nat.floor_mono (by linarith)
  have hM2_pos : 1 ≤ M₂ := Nat.le_floor (by norm_num; linarith)
  let P₀ := ∏ p ∈ S₀, localFactor d K p
  let P₁ := ∏ p ∈ S₁, localFactor d K p
  let a : ℕ → ℝ := fun p ↦ 1 - localFactor d K p
  have hP0_bounds : 0 ≤ P₀ ∧ P₀ ≤ 1 := ⟨Finset.prod_nonneg fun p hp ↦
      (localFactor_nonneg_le_one (Finset.mem_filter.mp hp).2.two_le).1,
    Finset.prod_le_one₀ (fun p hp ↦
        (localFactor_nonneg_le_one (Finset.mem_filter.mp hp).2.two_le).1)
      fun p hp ↦ (localFactor_nonneg_le_one (Finset.mem_filter.mp hp).2.two_le).2⟩
  have ha_bounds : ∀ p ∈ S₁, 0 ≤ a p ∧ a p ≤ 1 := fun p hp ↦
    ⟨sub_nonneg.mpr (localFactor_nonneg_le_one (d := d) (K := K)
        (Finset.mem_filter.mp hp).2.two_le).2,
      by dsimp only [a]
         linarith [(localFactor_nonneg_le_one (d := d) (K := K)
           (Finset.mem_filter.mp hp).2.two_le).1]⟩
  have hP1_low : 1 - ∑ p ∈ S₁, a p ≤ P₁ := by
    simpa [P₁, a, sub_sub_cancel] using prod_one_sub_ge_one_sub_sum S₁ a ha_bounds
  have hP1_upp : P₁ ≤ 1 - ∑ p ∈ S₁, a p + (∑ p ∈ S₁, a p) ^ 2 := by
    simpa [P₁, a, sub_sub_cancel] using prod_one_sub_le_add_sq S₁ a ha_bounds
  have hstep1 : |P₀ * (1 - ∑ p ∈ S₁, a p) - P₀ * P₁| ≤
      (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) := by
    have hdiff : |(1 - ∑ p ∈ S₁, a p) - P₁| ≤ (∑ p ∈ S₁, a p) ^ 2 :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc |P₀ * (1 - ∑ p ∈ S₁, a p) - P₀ * P₁|
        = P₀ * |(1 - ∑ p ∈ S₁, a p) - P₁| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hP0_bounds.1]
      _ ≤ 1 * (∑ p ∈ S₁, a p) ^ 2 := mul_le_mul hP0_bounds.2 hdiff (abs_nonneg _) zero_le_one
      _ ≤ (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) := by
          rw [one_mul]; exact sum_Ioc_primes_one_sub_localFactor_sq_le hd hK hN_log M₂
  have hS01 : (Finset.range (M₂ + 1)).filter Nat.Prime = S₀ ∪ S₁ :=
    (primes_range_union_split hM1_le).1
  have hdisj : Disjoint S₀ S₁ := (primes_range_union_split hM1_le).2
  let primesUpTo : ℕ → Finset Nat.Primes := fun n ↦
    ((Finset.range (n + 1)).filter Nat.Prime).attach.map
      ⟨fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hmem_upTo : ∀ n (p : Nat.Primes), p ∈ primesUpTo n ↔ (p : ℕ) ≤ n := fun n p ↦ by
    simp only [primesUpTo, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨q, ⟨hq, _⟩, hqp⟩ ↦ by
        have hval : q = (p : ℕ) := congr_arg (fun r : Nat.Primes ↦ (r : ℕ)) hqp; omega,
      fun hp ↦ ⟨p.1, ⟨by omega, p.prop⟩, Subtype.ext rfl⟩⟩
  have hprod_upTo : ∀ n, ∏ p ∈ primesUpTo n, localFactor d K p =
      ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, localFactor d K p := fun n ↦ by
    simp only [primesUpTo, Finset.prod_map]
    exact Finset.prod_attach _ _
  have hP01 : P₀ * P₁ = ∏ p ∈ primesUpTo M₂, localFactor d K p := by
    rw [hprod_upTo M₂, hS01, Finset.prod_union hdisj]
  have htail_n : ∀ n ≥ M₂,
      |∏ p ∈ primesUpTo M₂, localFactor d K p - ∏ p ∈ primesUpTo n, localFactor d K p| ≤
        (K : ℝ) ^ 2 / (2 * (M₂ : ℝ) ^ (d - 1)) := fun n hn ↦ by
    have hsub_n : primesUpTo M₂ ⊆ primesUpTo n := fun p hp ↦
      (hmem_upTo n p).mpr (((hmem_upTo M₂ p).mp hp).trans hn)
    let rem := primesUpTo n \ primesUpTo M₂
    have hsplit : ∏ p ∈ primesUpTo n, localFactor d K p =
        (∏ p ∈ primesUpTo M₂, localFactor d K p) * ∏ p ∈ rem, localFactor d K p := by
      rw [← Finset.prod_sdiff hsub_n, mul_comm]
    have hrem_ge : 1 - ∑ p ∈ rem, a p ≤ ∏ p ∈ rem, localFactor d K p := by
      simpa [a, sub_sub_cancel] using
        prod_one_sub_ge_one_sub_sum rem (fun p : Nat.Primes ↦ a p) fun p _ ↦
          ⟨sub_nonneg.mpr (localFactor_nonneg_le_one (d := d) (K := K) p.prop.two_le).2,
            by dsimp only [a]; linarith [(localFactor_nonneg_le_one (d := d) (K := K)
              p.prop.two_le).1]⟩
    have hrem_le1 : ∏ p ∈ rem, localFactor d K p ≤ 1 :=
      Finset.prod_le_one₀ (fun p _ ↦ (localFactor_nonneg_le_one p.prop.two_le).1)
        fun p _ ↦ (localFactor_nonneg_le_one p.prop.two_le).2
    have hPM2_bounds : 0 ≤ ∏ p ∈ primesUpTo M₂, localFactor d K p ∧
        ∏ p ∈ primesUpTo M₂, localFactor d K p ≤ 1 :=
      ⟨Finset.prod_nonneg fun p _ ↦ (localFactor_nonneg_le_one p.prop.two_le).1,
        Finset.prod_le_one₀ (fun p _ ↦ (localFactor_nonneg_le_one p.prop.two_le).1)
          fun p _ ↦ (localFactor_nonneg_le_one p.prop.two_le).2⟩
    have hsum_rem : ∑ p ∈ rem, a p ≤ (K : ℝ) ^ 2 / (2 * (M₂ : ℝ) ^ (d - 1)) := by
      let toNat : Nat.Primes → ℕ := fun p ↦ p
      have hsub_img : rem.image toNat ⊆ (Finset.Ioc M₂ n).filter Nat.Prime := fun m hm ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
        rw [Finset.mem_sdiff, hmem_upTo, hmem_upTo] at hp; dsimp only [toNat]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hp.1⟩, p.prop⟩
      calc ∑ p ∈ rem, a (p : ℕ)
          = ∑ m ∈ rem.image toNat, a m := (Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)).symm
        _ ≤ ∑ m ∈ (Finset.Ioc M₂ n).filter Nat.Prime, a m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun m hm _ ↦
              sub_nonneg.mpr (localFactor_nonneg_le_one (Finset.mem_filter.mp hm).2.two_le).2
        _ ≤ (K : ℝ) ^ 2 / (2 * (M₂ : ℝ) ^ (d - 1)) :=
            sum_Ioc_primes_one_sub_localFactor_le hd hK hM2_pos
    have hdiff_n : |∏ p ∈ primesUpTo M₂, localFactor d K p -
        ∏ p ∈ primesUpTo n, localFactor d K p| ≤ 1 - ∏ p ∈ rem, localFactor d K p := by
      rw [hsplit]
      have h1 : (∏ p ∈ primesUpTo M₂, localFactor d K p) * (1 - ∏ p ∈ rem, localFactor d K p) =
          (∏ p ∈ primesUpTo M₂, localFactor d K p) -
            (∏ p ∈ primesUpTo M₂, localFactor d K p) * ∏ p ∈ rem, localFactor d K p := by ring
      rw [← h1, abs_mul, abs_of_nonneg hPM2_bounds.1, abs_of_nonneg (sub_nonneg.mpr hrem_le1)]
      exact mul_le_of_le_one_left (sub_nonneg.mpr hrem_le1) hPM2_bounds.2
    linarith
  have htend : Filter.Tendsto (fun n ↦ ∏ p ∈ primesUpTo n, localFactor d K p)
      Filter.atTop (nhds (selfVisibleConst d K)) := by
    have hp := (multipliable_selfVisibleConst (d := d) (K := K) hd).hasProd
    rw [← selfVisibleConst_def] at hp; simp_rw [← localFactor_def] at hp
    exact hp.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦
      ⟨s.sup Subtype.val, fun n hn p hps ↦ (hmem_upTo n p).mpr ((Finset.le_sup hps).trans hn)⟩)
  have hstep2 : |∏ p ∈ primesUpTo M₂, localFactor d K p - selfVisibleConst d K| ≤
      (K : ℝ) ^ 2 / (2 * (M₂ : ℝ) ^ (d - 1)) := by
    have hcont : Filter.Tendsto
        (fun n ↦ |∏ p ∈ primesUpTo M₂, localFactor d K p - ∏ p ∈ primesUpTo n, localFactor d K p|)
        Filter.atTop (nhds |∏ p ∈ primesUpTo M₂, localFactor d K p - selfVisibleConst d K|) :=
      (continuous_abs.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp htend
    exact le_of_tendsto hcont (Filter.eventually_atTop.mpr ⟨M₂, htail_n⟩)
  have hstep2_log : (K : ℝ) ^ 2 / (2 * (M₂ : ℝ) ^ (d - 1)) ≤
      (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) := by
    have h2pow : (2 : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (K : ℝ) ^ 2 / (2 * (M₂ : ℝ) ^ (d - 1))
        = ((K : ℝ) ^ 2 / 2) * (1 / (M₂ : ℝ) ^ (d - 1)) := by ring
      _ ≤ ((K : ℝ) ^ 2 / 2) * ((2 : ℝ) ^ (d - 1) / (Real.log N) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left (inv_M2_pow_le hN_log) (by positivity)
      _ ≤ (K : ℝ) ^ 2 * ((2 : ℝ) ^ (d - 1) / (Real.log N) ^ (d - 1)) := by
          gcongr; linarith [sq_nonneg (K : ℝ)]
      _ = (2 : ℝ) ^ (d - 1) * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) := by ring
      _ ≤ (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) := by gcongr
  rw [hP01] at hstep1
  linarith [abs_sub_le (P₀ * (1 - ∑ p ∈ S₁, a p)) (∏ p ∈ primesUpTo M₂, localFactor d K p)
    (selfVisibleConst d K), hstep1, hstep2, hstep2_log]

/-! ### Main self-visibility probability theorem and $N = 1$ exact evaluation -/

/-- Quantitative asymptotic formula for the probability that a random $K$-polytope in
$\mathcal{W}^K = ([0, N]^d \cap \mathbb{Z}^d)^K$ is self-visible, with an absolute implied
constant. -/
theorem theoremSelfVisible :
    ∃ C : ℝ, 0 < C ∧ ∀ {d N K : ℕ}, 2 ≤ d → 2 ≤ N → 2 ≤ K → K ≤ 2 ^ d →
      |((selfVisiblePolytopes d N K).card : ℝ) / ((hypercubeLattice d N).card : ℝ) ^ K -
          selfVisibleConst d K| ≤
        C * ((d : ℝ) * K / Real.sqrt N + (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1)) := by
  refine ⟨Real.exp 50 / 4, by positivity, fun {d N K} hd hN hK2 hK ↦ ?_⟩
  have h2_50 : (2 : ℝ) ^ 50 < Real.exp 50 := by
    have : (2 : ℝ) ^ 50 < (Real.exp 1) ^ 50 :=
      pow_lt_pow_left₀ Real.exp_one_gt_two (by positivity) (by omega)
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at this
  have hC_ge22 : 22 ≤ Real.exp 50 / 4 := by
    have : (88 : ℝ) ≤ (2 : ℝ) ^ 50 := by norm_num
    linarith
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log N := Real.log_pos hN_gt1
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by positivity)
  have hlog_term_nn : 0 ≤ (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1) := by positivity
  have hprob_bounds : 0 ≤ ((selfVisiblePolytopes d N K).card : ℝ) /
      ((hypercubeLattice d N).card : ℝ) ^ K ∧
      ((selfVisiblePolytopes d N K).card : ℝ) / ((hypercubeLattice d N).card : ℝ) ^ K ≤ 1 := by
    refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
    have hsub : selfVisiblePolytopes d N K ⊆ cubeFinset d N K := fun P hP ↦
      mem_cubeFinset.mpr (mem_selfVisiblePolytopes.mp hP).1
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (card_cubeFinset d N K)
  have hlam_bounds : 0 ≤ selfVisibleConst d K ∧ selfVisibleConst d K ≤ 1 :=
    ⟨(selfVisibleConst_pos hd hK).le, selfVisibleConst_le_one d K hd⟩
  have hdiff_le1 : |((selfVisiblePolytopes d N K).card : ℝ) /
      ((hypercubeLattice d N).card : ℝ) ^ K - selfVisibleConst d K| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hdK4 : (4 : ℝ) ≤ (d : ℝ) * K := by exact_mod_cast Nat.mul_le_mul hd hK2
  by_cases hlog : Real.log N < 100
  · have hsqrt_lt : Real.sqrt N < Real.exp 50 := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < N), ← Real.exp_half]
      exact Real.exp_lt_exp.mpr (by linarith)
    have h1 : 1 ≤ (Real.exp 50 / 4) * ((d : ℝ) * K / Real.sqrt N) := by
      rw [show (Real.exp 50 / 4) * ((d : ℝ) * K / Real.sqrt N) =
          (Real.exp 50 / Real.sqrt N) * ((d : ℝ) * K / 4) by ring]
      have hratio : 1 ≤ Real.exp 50 / Real.sqrt N := (one_le_div hsqrtN_pos).mpr hsqrt_lt.le
      have hdk : 1 ≤ (d : ℝ) * K / 4 := (one_le_div (by norm_num)).mpr hdK4
      nlinarith only [hratio, hdk]
    nlinarith only [hdiff_le1, h1, hlog_term_nn, hC_ge22]
  · rw [not_lt] at hlog
    by_cases hdl : Real.sqrt N ≤ d
    · have h1 : 1 ≤ (d : ℝ) * K / Real.sqrt N := by
        rw [one_le_div hsqrtN_pos]
        calc Real.sqrt N ≤ d := hdl
          _ ≤ (d : ℝ) * 2 := by linarith [show (0 : ℝ) ≤ d by positivity]
          _ ≤ (d : ℝ) * K := by gcongr; exact_mod_cast hK2
      have h2 : (d : ℝ) * K / Real.sqrt N ≤ (Real.exp 50 / 4) * ((d : ℝ) * K / Real.sqrt N) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      nlinarith only [hdiff_le1, h1, h2, hlog_term_nn, hC_ge22]
    · rw [not_le] at hdl
      have htail := tail_primes_card_bound hd hK2 hK hlog hdl
      have hbon := omegaKBounded_bonferroni_bound hd hK2 hK hlog
      have heuler := finite_euler_prod_diff_bound hd hK hlog
      dsimp only at htail hbon heuler
      rw [abs_sub_comm] at htail
      let x₀ := ((selfVisiblePolytopes d N K).card : ℝ) / ((hypercubeLattice d N).card : ℝ) ^ K
      let x₁ := ((omegaKBounded d N K (Nat.floor (Real.log N))).card : ℝ) /
        ((hypercubeLattice d N).card : ℝ) ^ K
      let x₂ := (∏ p ∈ (Finset.range (Nat.floor (Real.log N / 5) + 1)).filter Nat.Prime,
        localFactor d K p) * (1 - ∑ p ∈ (Finset.Ioc (Nat.floor (Real.log N / 5))
          (Nat.floor (Real.log N))).filter Nat.Prime, (1 - localFactor d K p))
      have htri : |x₀ - selfVisibleConst d K| ≤
          |x₀ - x₁| + |x₁ - x₂| + |x₂ - selfVisibleConst d K| := by
        linarith [abs_sub_le x₀ x₁ (selfVisibleConst d K), abs_sub_le x₁ x₂ (selfVisibleConst d K)]
      have hcomb : |x₀ - selfVisibleConst d K| ≤
          22 * ((d : ℝ) * K / Real.sqrt N) +
            4 * ((2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1)) := by linarith
      have h4le : 4 ≤ Real.exp 50 / 4 := by linarith
      calc _ ≤ 22 * ((d : ℝ) * K / Real.sqrt N) +
              4 * ((2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1)) := hcomb
        _ ≤ (Real.exp 50 / 4) * ((d : ℝ) * K / Real.sqrt N) +
              (Real.exp 50 / 4) * ((2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1)) := by gcongr
        _ = _ := by ring

/-- For fixed $d \ge 2$ and $2 \le K \le 2^d$, the probability that a random $K$-polytope in
$\mathcal{W}^K = ([0, N]^d \cap \mathbb{Z}^d)^K$ is self-visible converges to $\Lambda_{d, K}$
as $N \to \infty$. -/
theorem tendsto_selfVisible_prob {d K : ℕ} (hd : 2 ≤ d) (hK2 : 2 ≤ K) (hK : K ≤ 2 ^ d) :
    Filter.Tendsto
      (fun N ↦ ((selfVisiblePolytopes d N K).card : ℝ) / ((hypercubeLattice d N).card : ℝ) ^ K)
      Filter.atTop (nhds (selfVisibleConst d K)) := by
  obtain ⟨C, _, hbound⟩ := theoremSelfVisible
  let err : ℕ → ℝ := fun N ↦
    C * ((d : ℝ) * K / Real.sqrt N + (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1))
  have hsqrt_atTop : Filter.Tendsto (fun N : ℕ ↦ Real.sqrt N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (max b 0 ^ 2), fun n hn ↦ by
      have hb : max b 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hb)⟩
  have hlog_atTop : Filter.Tendsto (fun N : ℕ ↦ (Real.log N) ^ (d - 1))
      Filter.atTop Filter.atTop :=
    ((Filter.tendsto_pow_atTop (by omega : d - 1 ≠ 0)).comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop
  have herr_tendsto : Filter.Tendsto err Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ (d : ℝ) * K / Real.sqrt N) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqrt_atTop
    have h2 : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ d * (K : ℝ) ^ 2 / (Real.log N) ^ (d - 1))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hlog_atTop
    simpa [err] using (h1.add h2).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := selfVisibleConst d K)).sub herr_tendsto)
    (by simpa using (tendsto_const_nhds (x := selfVisibleConst d K)).add herr_tendsto) ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨2, fun N hN ↦
      (by linarith [(abs_sub_le_iff.mp (hbound hd hN hK2 hK)).2] :
        selfVisibleConst d K - err N ≤ _)⟩
  · exact Filter.eventually_atTop.mpr ⟨2, fun N hN ↦
      (by linarith [(abs_sub_le_iff.mp (hbound hd hN hK2 hK)).1] :
        _ ≤ selfVisibleConst d K + err N)⟩

/-- When $K > 2^d$, both the finite-box self-visibility probability (for every $N \in \mathbb{N}$)
and the limiting constant $\Lambda_{d, K}$ vanish. -/
theorem selfVisible_eq_zero_of_gt {d N K : ℕ} (hK : 2 ^ d < K) :
    ((selfVisiblePolytopes d N K).card : ℝ) / ((hypercubeLattice d N).card : ℝ) ^ K = 0 ∧
      selfVisibleConst d K = 0 :=
  ⟨by rw [selfVisiblePolytopes_eq_empty_of_gt hK, Finset.card_empty, Nat.cast_zero, zero_div],
    selfVisibleConst_eq_zero_of_gt hK⟩

/-- For $N = 1$, every $K$-tuple of *distinct* vertices in $\{0, 1\}^d$ is self-visible. -/
theorem selfVisible_distinct_prob_one {d K : ℕ} :
    ∀ P : Fin K → Fin d → ℤ,
      (∀ i, P i ∈ hypercubeLattice d 1) → Function.Injective P →
      P ∈ selfVisiblePolytopes d 1 K := by
  intro P hP hinj
  refine mem_selfVisiblePolytopes.mpr ⟨hP, fun i j hij ↦ ?_⟩
  have hne : P i ≠ P j := fun heq ↦ hij (hinj heq)
  have hl : ∃ l : Fin d, P i l ≠ P j l := by
    by_contra! hsame; exact hne (funext hsame)
  obtain ⟨l, hl⟩ := hl
  have hi := mem_hypercubeLattice.mp (hP i) l
  have hj := mem_hypercubeLattice.mp (hP j) l
  have habs : Int.natAbs (P i l - P j l) = 1 := by omega
  rw [isVisible_def]
  exact Nat.dvd_one.mp (habs ▸ Finset.gcd_dvd (Finset.mem_univ l))

private lemma selfVisiblePolytopes_one_eq_inj (d K : ℕ) :
    selfVisiblePolytopes d 1 K =
      (Fintype.piFinset fun _ : Fin K ↦ hypercubeLattice d 1).filter Function.Injective := by
  ext P
  simp only [mem_selfVisiblePolytopes, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun ⟨hP, hvis⟩ ↦ ⟨hP, fun i j hij ↦ by
      by_contra hne; exact (ne_of_isVisible (hvis i j hne)) hij⟩,
    fun ⟨hP, hinj⟩ ↦ mem_selfVisiblePolytopes.mp (selfVisible_distinct_prob_one P hP hinj)⟩

/-- Among $K$-tuples of distinct vertices in $\{0, 1\}^d$ ($K \le 2^d$), the self-visibility
proportion equals $1$. -/
theorem selfVisible_distinct_ratio_one {d K : ℕ} (hK : K ≤ 2 ^ d) :
    ((selfVisiblePolytopes d 1 K).card : ℝ) /
        (((Fintype.piFinset fun _ : Fin K ↦ hypercubeLattice d 1).filter
          Function.Injective).card : ℝ) = 1 := by
  rw [selfVisiblePolytopes_one_eq_inj]
  have hne : (selfVisiblePolytopes d 1 K).Nonempty := selfVisiblePolytopes_nonempty le_rfl hK
  rw [selfVisiblePolytopes_one_eq_inj] at hne
  exact div_self (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne')

/-- For $N = 1$ and $K \le 2^d$, the exact proportion of ordered $K$-tuples in
$\mathcal{W}^K = \{0, 1\}^{dK}$ that are self-visible is $\prod_{k=1}^{K-1}(1 - k / 2^d)$. -/
theorem selfVisible_prob_one_eq {d K : ℕ} (hK : K ≤ 2 ^ d) :
    ((selfVisiblePolytopes d 1 K).card : ℝ) / ((hypercubeLattice d 1).card : ℝ) ^ K =
      ∏ k ∈ Finset.Ico 1 K, (1 - (k : ℝ) / (2 : ℝ) ^ d) := by
  have hcard_eq : (selfVisiblePolytopes d 1 K).card = ((boxFinset d K 2).filter
      (fun x ↦ Function.Injective (fun k i ↦ (x k i : ZMod 2)))).card := by
    rw [selfVisiblePolytopes_one_eq_inj, ← cubeFinset_def, cubeFinset_eq_boxFinset d 1 K]
    congr 1; ext x; simp only [Finset.mem_filter]
    refine and_congr_right fun hx ↦ ⟨fun hinj k₁ k₂ hmod ↦ hinj (funext fun i ↦ ?_),
      fun hinj k₁ k₂ heq ↦ hinj (by dsimp only; rw [heq])⟩
    have h1 := mem_boxFinset.mp hx k₁ i; have h2 := mem_boxFinset.mp hx k₂ i
    have hv : ((x k₁ i : ZMod 2).val : ℤ) = ((x k₂ i : ZMod 2).val : ℤ) := by
      dsimp only at hmod; rw [congr_fun hmod i]
    rwa [ZMod.val_intCast, ZMod.val_intCast, Int.emod_eq_of_lt h1.1 h1.2,
      Int.emod_eq_of_lt h2.1 h2.2] at hv
  have hden : ((hypercubeLattice d 1).card : ℝ) ^ K = (2 : ℝ) ^ (d * K) := by
    rw [card_hypercubeLattice]; push_cast; rw [← pow_mul]
  rw [hcard_eq, hden]
  simpa [localFactor_def] using card_box_injective_zmod_eq (d := d) (K := K) (p := 2) le_rfl hK

/-- Counterexample to the claim $\#\Omega_K / \#\mathcal{W}^K = 1$ at $N = 1$: for $d = 2$ and
$K = 2$, the actual proportion is $3 / 4 \ne 1$. -/
theorem selfVisible_prob_one_counterexample :
    ((selfVisiblePolytopes 2 1 2).card : ℝ) / ((hypercubeLattice 2 1).card : ℝ) ^ 2 = 3 / 4 ∧
      (3 / 4 : ℝ) ≠ 1 := by
  have h := selfVisible_prob_one_eq (d := 2) (K := 2) (by decide)
  rw [show Finset.Ico 1 2 = {1} from by decide, Finset.prod_singleton] at h
  exact ⟨h.trans (by norm_num), by norm_num⟩

/-- Counterexample to the Section 7 remark (`main.tex` line 1854) claiming zero distinct pairs
with $m \mid \gcd(v_1 - w_1, \dots, v_d - w_d)$ when $m \ge N$: at $m = N$ ($d \ge 1, N \ge 1$),
the opposite corners $\mathbf{0}$ and $(N, \dots, N)$ form a distinct pair divisible by $N$. -/
theorem exists_distinct_pair_dvd_self {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    ∃ v ∈ hypercubeLattice d N, ∃ w ∈ hypercubeLattice d N,
      v ≠ w ∧ N ∣ Finset.univ.gcd (fun i : Fin d ↦ Int.natAbs (v i - w i)) := by
  refine ⟨0, zero_mem_hypercubeLattice d N, fun _ ↦ (N : ℤ),
    mem_hypercubeLattice.mpr fun _ ↦ ⟨Nat.cast_nonneg N, le_rfl⟩, ?_, ?_⟩
  · intro heq
    have h0 := congr_fun heq ⟨0, hd⟩
    simp only [Pi.zero_apply] at h0
    omega
  · refine Finset.dvd_gcd fun i _ ↦ ?_
    simp [Int.natAbs_neg, Int.natAbs_natCast]

/-- Sharp repair of the Section 7 remark (`main.tex` line 1854): for $m > N$, no distinct pair
in $\mathcal{W} = [0, N]^d \cap \mathbb{Z}^d$ satisfies
$m \mid \gcd(v_1 - w_1, \dots, v_d - w_d)$. -/
theorem not_exists_distinct_pair_dvd_of_gt {d N m : ℕ} (hm : N < m) :
    ¬ ∃ v ∈ hypercubeLattice d N, ∃ w ∈ hypercubeLattice d N,
      v ≠ w ∧ m ∣ Finset.univ.gcd (fun i : Fin d ↦ Int.natAbs (v i - w i)) := by
  rintro ⟨v, hv, w, hw, hne, hdvd⟩
  have hex : ∃ i : Fin d, v i ≠ w i := by
    by_contra! hsame; exact hne (funext hsame)
  obtain ⟨i, hi⟩ := hex
  have hvi := mem_hypercubeLattice.mp hv i
  have hwi := mem_hypercubeLattice.mp hw i
  have hdvd_i : m ∣ Int.natAbs (v i - w i) := dvd_trans hdvd (Finset.gcd_dvd (Finset.mem_univ i))
  have hpos : 0 < Int.natAbs (v i - w i) := Int.natAbs_pos.mpr (sub_ne_zero.mpr hi)
  have hle : Int.natAbs (v i - w i) ≤ N := by omega
  exact absurd (Nat.le_of_dvd hpos hdvd_i) (by omega)

/-- At $N = 0$, $\mathcal{W}^K$ consists of a single $K$-tuple $(\mathbf{0}, \dots, \mathbf{0})$. -/
theorem card_cubeFinset_zero (d K : ℕ) : (cubeFinset d 0 K).card = 1 := by
  rw [card_cubeFinset, card_hypercubeLattice]
  simp

/-- Counterexample and sharp correction to the Section 1 remark (`main.tex` lines 471–472)
claiming that $\Omega_K$ is reduced to a single point when $N = 0$: for any $K \ge 2$ (and any
$d$), every $P \in \mathcal{W}^K$ has $P(0) = P(1) = \mathbf{0}$, which is not visible from itself,
so $\Omega_K = \emptyset$. -/
theorem selfVisiblePolytopes_zero_eq_empty {d K : ℕ} (hK : 2 ≤ K) :
    selfVisiblePolytopes d 0 K = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  obtain ⟨hP_mem, hP_vis⟩ := mem_selfVisiblePolytopes.mp hP
  have h0 : P ⟨0, by omega⟩ = 0 := by
    ext i
    have hi := mem_hypercubeLattice.mp (hP_mem ⟨0, by omega⟩) i
    simp only [Nat.cast_zero, Pi.zero_apply] at hi ⊢
    omega
  have h1 : P ⟨1, by omega⟩ = 0 := by
    ext i
    have hi := mem_hypercubeLattice.mp (hP_mem ⟨1, by omega⟩) i
    simp only [Nat.cast_zero, Pi.zero_apply] at hi ⊢
    omega
  have hne : (⟨0, by omega⟩ : Fin K) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne Nat.zero_ne_one
  have hvis := hP_vis ⟨0, by omega⟩ ⟨1, by omega⟩ hne
  rw [h0, h1] at hvis
  exact not_isVisible_self 0 hvis

end Papers.arxiv_2204_03147

end
