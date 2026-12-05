module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Recurrence and transience of Rademacher series", arXiv:2205.14996,
   https://arxiv.org/abs/2205.14996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14996.Basic
public import Papers.arxiv_2205_14996.SublinearHelpers
public import Papers.arxiv_2205_14996.SublinearIntegral

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2205_14996.IntegerWalks

/-!
# Transience of Sublinear Polynomial-Floor $\mathbf{a}$-Walks $a_k = \lfloor k^\beta \rfloor$

This module formalizes Section 5 (`prop:SUL`, `thm:beta`, Remark 4) and Section 2 Remark 2(b) of
Bhattacharya and Volkov (`arXiv:2205.14996`), proving that for every $\beta > 0$, the Rademacher
walk with polynomial-floor integer step sizes $a_k = \lfloor k^\beta \rfloor$ is almost surely
transient:

1. **Polynomial-decay local concentration** (Section 5, Proposition `prop:SUL`;
   `prob_aWalk_floor_rpow_eq_le`, `prob_abs_aWalk_floor_rpow_eq_le`): there exists $\nu > 0$ such
   that for all sufficiently large $n$ and all $z \in \mathbb{Z}$,
   $\mathbb{P}(S(n) = z) \le \nu / n^{\beta + 1/2}$ and
   $\mathbb{P}(|S(n)| = z) \le \nu / n^{\beta + 1/2}$.
2. **Almost sure transience for $0 < \beta < 1$, $\beta \ge 1$, and all $\beta > 0$** (Section 5
   Theorem `thm:beta`, Section 2 Remark 2(b), and Abstract; `ae_isTransientAt_floor_rpow`,
   `ae_isTransientAt_floor_rpow_of_one_le`, `ae_isTransientAt_floor_rpow_of_pos`): for
   $1/2 < \beta < 1$, transience follows directly from Proposition `prop:SUL` and Corollary 1
   (`ae_isTransientAt_of_summable_integral_abs_prod_cos`); for $0 < \beta \le 1/2$, partitioning
   into constant blocks $I_M = \{n : \lfloor (n + 1)^\beta \rfloor = M\}$ and combining
   Azuma–Hoeffding (`lem:AH`) with Proposition `prop:SUL` on the modular residue condition
   $S(k_M) \equiv z \pmod M$ yields $\sum_M \mathbb{P}(\exists n \in I_M, S(n) = z) < \infty$ for
   every $z \in \mathbb{Z}$; for $\beta \ge 1$, strict monotonicity of `floorRpowSeq β` gives
   transience via Theorem 4 (`ae_isTransientAt_of_injective_int`).

## Main declarations

- `Papers.arxiv_2205_14996.prob_aWalk_floor_rpow_eq_le`,
  `Papers.arxiv_2205_14996.prob_abs_aWalk_floor_rpow_eq_le`: Proposition 3 (`prop:SUL`).
- `Papers.arxiv_2205_14996.ae_isTransientAt_floor_rpow`: Theorem 7 (`thm:beta`, $0 < \beta < 1$).
- `Papers.arxiv_2205_14996.ae_isTransientAt_floor_rpow_of_one_le`: Remark 2(b) ($\beta \ge 1$).
- `Papers.arxiv_2205_14996.ae_isTransientAt_floor_rpow_of_pos`: full $\beta > 0$ classification.
- `Papers.arxiv_2205_14996.ae_eventually_rpow_lt_abs_aWalk_floor_rpow`: Remark 4.

## Source correspondence

- `main.tex` (`arXiv:2205.14996`, Abstract, Section 2 Remark 2(b),
  Section 5 , , Remark 4).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_14996

private noncomputable def floorRpowCosProd (β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∏ k ∈ Finset.range n, |Real.cos (t * (floorRpowSeq β k : ℝ))|

private lemma continuous_floorRpowCosProd (β : ℝ) (n : ℕ) :
    Continuous (floorRpowCosProd β n) :=
  continuous_prod_finset_sub (Finset.range n) _ fun _ _ ↦
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).abs

private lemma floorRpowCosProd_nonneg (β : ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ floorRpowCosProd β n t :=
  Finset.prod_nonneg fun _ _ ↦ abs_nonneg _

/-- **Proposition 3 (`prop:SUL`, signed visit bound)**: for $a_k = \lfloor k^\beta \rfloor$ with
$0 < \beta < 1$, there exist $\nu > 0$ and $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$ and
every $z \in \mathbb{Z}$, $\mathbb{P}(S(n) = z) \le \nu / n^{\beta + 1/2}$. -/
theorem prob_aWalk_floor_rpow_eq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRademacherSeq X P) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ ν > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ z : ℤ,
      P.real {ω | aWalk (fun k ↦ (floorRpowSeq β k : ℝ)) X n ω = (z : ℝ)} ≤
        ν / (n : ℝ) ^ (β + 1 / 2) := by
  let L : ℝ := Real.sqrt (8 * Real.pi * (1 + 2 * β))
  let ν : ℝ := (L + 1) / (2 * Real.pi)
  have hν_pos : 0 < ν := by dsimp [ν, L]; positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_integral_abs_prod_cos_floor_rpow hβ0 hβ1)).2 (L + 1) (by linarith))
  refine ⟨ν, hν_pos, max N₁ 1, fun n hn z ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_fourier := prob_aWalk_eq_int_integral_cos hX (floorRpowSeq β) n z
  have h_cos_le :
      ∫ t in (0 : ℝ)..Real.pi,
        Real.cos (t * (z : ℝ)) * ∏ k ∈ Finset.range n, Real.cos (t * (floorRpowSeq β k : ℝ)) ≤
      ∫ t in (0 : ℝ)..Real.pi,
        ∏ k ∈ Finset.range n, |Real.cos (t * (floorRpowSeq β k : ℝ))| := by
    have hcont1 : Continuous fun t : ℝ ↦
        Real.cos (t * (z : ℝ)) * ∏ k ∈ Finset.range n, Real.cos (t * (floorRpowSeq β k : ℝ)) :=
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul
        (continuous_prod_finset_sub (Finset.range n) _ fun _ _ ↦
          Real.continuous_cos.comp (continuous_id.mul continuous_const))
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      (hcont1.intervalIntegrable 0 Real.pi)
      ((continuous_floorRpowCosProd β n).intervalIntegrable 0 Real.pi) fun t _ ↦ ?_
    calc Real.cos (t * (z : ℝ)) * ∏ k ∈ Finset.range n, Real.cos (t * (floorRpowSeq β k : ℝ))
        ≤ |Real.cos (t * (z : ℝ)) * ∏ k ∈ Finset.range n, Real.cos (t * (floorRpowSeq β k : ℝ))| :=
          le_abs_self _
      _ = |Real.cos (t * (z : ℝ))| *
            ∏ k ∈ Finset.range n, |Real.cos (t * (floorRpowSeq β k : ℝ))| := by
          rw [abs_mul, Finset.abs_prod]
      _ ≤ 1 * ∏ k ∈ Finset.range n, |Real.cos (t * (floorRpowSeq β k : ℝ))| :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (floorRpowCosProd_nonneg β n t)
      _ = ∏ k ∈ Finset.range n, |Real.cos (t * (floorRpowSeq β k : ℝ))| := one_mul _
  have h_symm2 :
      ∫ t in (0 : ℝ)..Real.pi,
        ∏ k ∈ Finset.range n, |Real.cos (t * (floorRpowSeq β k : ℝ))| =
      (1 / 2) * ∫ t in (-Real.pi)..Real.pi,
        ∏ k ∈ Finset.range n, |Real.cos (t * (floorRpowSeq β k : ℝ))| := by
    let f : ℝ → ℝ := floorRpowCosProd β n
    have hcomp := intervalIntegral.integral_comp_neg f (a := -Real.pi) (b := 0)
    simp only [neg_zero, neg_neg] at hcomp
    have heven : ∀ t : ℝ, f (-t) = f t := fun t ↦ by
      dsimp [f, floorRpowCosProd]
      refine Finset.prod_congr rfl fun k _ ↦ by rw [neg_mul, Real.cos_neg]
    have hneg_eq : ∫ t in (-Real.pi)..0, f t = ∫ t in (0 : ℝ)..Real.pi, f t :=
      (intervalIntegral.integral_congr fun t _ ↦ (heven t).symm).trans hcomp
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((continuous_floorRpowCosProd β n).intervalIntegrable (-Real.pi) 0)
      ((continuous_floorRpowCosProd β n).intervalIntegrable 0 Real.pi)).symm
    change ∫ t in (0 : ℝ)..Real.pi, f t = (1 / 2) * ∫ t in (-Real.pi)..Real.pi, f t
    linarith
  have h_bound_n := (hN₁ n (le_trans (le_max_left _ _) hn)).le
  have hden_pos : 0 < (n : ℝ) ^ (β + 1 / 2) := Real.rpow_pos_of_pos hn_pos _
  rw [h_fourier]
  calc (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
          Real.cos (t * (z : ℝ)) * ∏ k ∈ Finset.range n, Real.cos (t * (floorRpowSeq β k : ℝ))
      ≤ (1 / Real.pi) * ((1 / 2) * ∫ t in (-Real.pi)..Real.pi,
          ∏ k ∈ Finset.range n, |Real.cos (t * (floorRpowSeq β k : ℝ))|) := by
          gcongr; linarith
    _ ≤ (1 / Real.pi) * ((1 / 2) * ((L + 1) / (n : ℝ) ^ (β + 1 / 2))) := by
          gcongr
          exact (le_div_iff₀' hden_pos).mpr h_bound_n
    _ = ν / (n : ℝ) ^ (β + 1 / 2) := by
          dsimp [ν]; ring

/-- **Proposition 3 (`prop:SUL`, absolute-value form)**: for $a_k = \lfloor k^\beta \rfloor$ with
$0 < \beta < 1$, there exist $\nu > 0$ and $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$ and
every $z \in \mathbb{Z}$, $\mathbb{P}(|S(n)| = z) \le \nu / n^{\beta + 1/2}$. -/
theorem prob_abs_aWalk_floor_rpow_eq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRademacherSeq X P) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ ν > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ z : ℤ,
      P.real {ω | |aWalk (fun k ↦ (floorRpowSeq β k : ℝ)) X n ω| = (z : ℝ)} ≤
        ν / (n : ℝ) ^ (β + 1 / 2) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨ν₁, hν₁_pos, N₀, hN₀⟩ := prob_aWalk_floor_rpow_eq_le hX hβ0 hβ1
  refine ⟨2 * ν₁, by positivity, N₀, fun n hn z ↦ ?_⟩
  let S_pos : Set Ω := {ω | aWalk (fun k ↦ (floorRpowSeq β k : ℝ)) X n ω = (z : ℝ)}
  let S_neg : Set Ω := {ω | aWalk (fun k ↦ (floorRpowSeq β k : ℝ)) X n ω = ((-z : ℤ) : ℝ)}
  have hsub : {ω | |aWalk (fun k ↦ (floorRpowSeq β k : ℝ)) X n ω| = (z : ℝ)} ⊆ S_pos ∪ S_neg := by
    intro ω hω
    simp only [S_pos, S_neg, Set.mem_ofPred_eq, Set.mem_union, Int.cast_neg] at hω ⊢
    by_cases hz : 0 ≤ (z : ℝ)
    · rcases (abs_eq hz).mp hω with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    · exfalso; linarith [abs_nonneg (aWalk (fun k ↦ (floorRpowSeq β k : ℝ)) X n ω)]
  calc P.real {ω | |aWalk (fun k ↦ (floorRpowSeq β k : ℝ)) X n ω| = (z : ℝ)}
      ≤ P.real (S_pos ∪ S_neg) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real S_pos + P.real S_neg := measureReal_union_le S_pos S_neg
    _ ≤ ν₁ / (n : ℝ) ^ (β + 1 / 2) + ν₁ / (n : ℝ) ^ (β + 1 / 2) :=
        add_le_add (hN₀ n hn z) (hN₀ n hn (-z))
    _ = (2 * ν₁) / (n : ℝ) ^ (β + 1 / 2) := by ring

private lemma summable_rpow_mul_exp_neg_rpow {A c p : ℝ} (hc : 0 < c) (hp : 0 < p)
    (M₀ : ℕ) (hM₀ : 1 ≤ M₀) :
    Summable fun j : ℕ ↦
      (((j + M₀ : ℕ) : ℝ) ^ A) * Real.exp (-c * ((j + M₀ : ℕ) : ℝ) ^ p) := by
  let K : ℕ := Nat.ceil ((max A 0 + 2) / p) + 2
  have hK_exp : 2 ≤ (K : ℝ) * p - A := by
    have h1 := Nat.le_ceil ((max A 0 + 2) / p)
    have h2 : max A 0 + 2 ≤ (Nat.ceil ((max A 0 + 2) / p) : ℝ) * p := (div_le_iff₀ hp).mp h1
    have hA : A ≤ max A 0 := le_max_left A 0
    dsimp [K]; push_cast; nlinarith
  have hp2 : Summable fun j : ℕ ↦ ((K.factorial : ℝ) / c ^ K) * (((j + M₀ : ℕ) : ℝ) ^ (-2 : ℝ)) :=
    ((Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective
      fun _ _ h ↦ by omega).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hp2
  let M : ℕ := j + M₀
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by dsimp [M]; omega)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by dsimp [M]; omega)
  let u : ℝ := c * (M : ℝ) ^ p
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hexp_le : Real.exp (-u) ≤ (K.factorial : ℝ) / u ^ K := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (pow_pos hu_pos K)]
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le (K + 1)
    have hterm := Finset.single_le_sum (f := fun r ↦ u ^ r / (r.factorial : ℝ))
      (fun r _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self K))
    have hM_le : u ^ K / (K.factorial : ℝ) ≤ Real.exp u := le_trans hterm hsum
    have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos K))).mp hM_le
    linarith
  have hu_pow : u ^ K = c ^ K * (M : ℝ) ^ ((K : ℝ) * p) := by
    dsimp [u]
    rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ p) K, ← Real.rpow_mul hM_pos.le]
    congr 2; ring
  have hpow_le : (M : ℝ) ^ A ≤ (M : ℝ) ^ ((K : ℝ) * p - 2) :=
    Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
  calc (M : ℝ) ^ A * Real.exp (-c * (M : ℝ) ^ p)
      ≤ (M : ℝ) ^ ((K : ℝ) * p - 2) * ((K.factorial : ℝ) / u ^ K) := by
        rw [neg_mul]; change (M : ℝ) ^ A * Real.exp (-u) ≤ _; gcongr
    _ = ((K.factorial : ℝ) / c ^ K) * ((M : ℝ) ^ ((K : ℝ) * p - 2) / (M : ℝ) ^ ((K : ℝ) * p)) := by
        rw [hu_pow]; ring
    _ = ((K.factorial : ℝ) / c ^ K) * ((M : ℝ) ^ (-2 : ℝ)) := by
        congr 1; rw [← Real.rpow_sub hM_pos]; congr 1; ring

private lemma prob_floor_rpow_block_hit_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRademacherSeq X P) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {ν : ℝ} (hν_pos : 0 < ν) {N₀ : ℕ}
    (hprop3 : ∀ n ≥ N₀, ∀ z : ℤ,
      P.real {ω | aWalk (fun k ↦ (floorRpowSeq β k : ℝ)) X n ω = (z : ℝ)} ≤
        ν / (n : ℝ) ^ (β + 1 / 2))
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (z : ℤ) {M : ℕ} (hM_ge2 : 2 ≤ M)
    (hM_N0 : Nat.ceil ((N₀ + 2 : ℝ) ^ β) + 1 ≤ M)
    (hQz : 2 * (|z| : ℝ) + 2 ≤ (M : ℝ) ^ (1 / (2 * β) + 1 - ε)) :
    P.real {ω | ∃ n ∈ Finset.Ico (Nat.ceil ((M : ℝ) ^ (1 / β)) - 1)
      (Nat.ceil (((M + 1 : ℕ) : ℝ) ^ (1 / β)) - 1),
      aWalk (fun k ↦ (floorRpowSeq β k : ℝ)) X n ω = (z : ℝ)} ≤
      (2 * ((1 / β) * (2 : ℝ) ^ (1 / β - 1) + 1)) *
        ((M : ℝ) ^ (1 / β - 1) *
          Real.exp (-(β / (16 * (2 : ℝ) ^ (1 / β - 1))) * (M : ℝ) ^ (1 - 2 * ε))) +
      (ν * 2 ^ (β + 1 / 2) * 13) * ((M : ℝ) ^ (-(1 + ε))) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let a : ℕ → ℤ := floorRpowSeq β
  let aR : ℕ → ℝ := fun k ↦ (a k : ℝ)
  let s : ℕ → ℕ := fun K ↦ Nat.ceil ((K : ℝ) ^ (1 / β)) - 1
  have hs_char : ∀ K : ℕ, 1 ≤ K → ∀ k : ℕ, (K : ℤ) ≤ a k ↔ s K ≤ k := by
    intro K hK k
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hceil_pos : 1 ≤ Nat.ceil ((K : ℝ) ^ (1 / β)) :=
      Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hK_pos _)
    dsimp [a, s]; rw [floorRpowSeq_def]
    rw [Int.le_floor, Int.cast_natCast]
    constructor
    · intro hKk
      have h1 : (K : ℝ) ^ (1 / β) ≤ (((k + 1 : ℕ) : ℝ) ^ β) ^ (1 / β) :=
        Real.rpow_le_rpow hK_pos.le hKk (by positivity)
      rw [← Real.rpow_mul hk1_pos.le, mul_one_div_cancel hβ0.ne', Real.rpow_one] at h1
      have h2 : Nat.ceil ((K : ℝ) ^ (1 / β)) ≤ k + 1 := Nat.ceil_le.mpr h1
      omega
    · intro hsk
      have h2 : Nat.ceil ((K : ℝ) ^ (1 / β)) ≤ k + 1 := by omega
      have h1 : (K : ℝ) ^ (1 / β) ≤ ((k + 1 : ℕ) : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h2)
      have h3 : ((K : ℝ) ^ (1 / β)) ^ β ≤ ((k + 1 : ℕ) : ℝ) ^ β :=
        Real.rpow_le_rpow (Real.rpow_nonneg hK_pos.le _) h1 hβ0.le
      rwa [← Real.rpow_mul hK_pos.le, one_div_mul_cancel hβ0.ne', Real.rpow_one] at h3
  let Q : ℕ → ℝ := fun K ↦ (K : ℝ) ^ (1 / (2 * β) + 1 - ε)
  let C_gap : ℝ := (1 / β) * (2 : ℝ) ^ (1 / β - 1) + 1
  have hC_gap_pos : 0 < C_gap := by dsimp [C_gap]; positivity
  let c_ah : ℝ := β / (16 * (2 : ℝ) ^ (1 / β - 1))
  have hc_ah_pos : 0 < c_ah := by dsimp [c_ah]; positivity
  let C_mod : ℝ := ν * 2 ^ (β + 1 / 2) * 13
  have hC_mod_pos : 0 < C_mod := by dsimp [C_mod]; positivity
  let E_M : Set Ω := {ω | ∃ n ∈ Finset.Ico (s M) (s (M + 1)), aWalk aR X n ω = (z : ℝ)}
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hgap_le : ((s (M + 1) - s M : ℕ) : ℝ) ≤ C_gap * (M : ℝ) ^ (1 / β - 1) := by
    have hdiff_s : ((s (M + 1) - s M : ℕ) : ℝ) =
        ((Nat.ceil (((M + 1 : ℕ) : ℝ) ^ (1 / β)) -
          Nat.ceil ((M : ℝ) ^ (1 / β)) : ℕ) : ℝ) := by
      have hc1 : 1 ≤ Nat.ceil (((M + 1 : ℕ) : ℝ) ^ (1 / β)) :=
        Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
      have hc0 : 1 ≤ Nat.ceil ((M : ℝ) ^ (1 / β)) :=
        Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hM_pos _)
      dsimp [s]; congr 1; omega
    rw [hdiff_s]
    have hb := (rpow_plateau_diff_bounds hβ0 hβ1 M (by omega)).2
    have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by push_cast; linarith
    have hpow1 : ((M + 1 : ℕ) : ℝ) ^ (1 / β - 1) ≤
        (2 : ℝ) ^ (1 / β - 1) * (M : ℝ) ^ (1 / β - 1) := by
      calc ((M + 1 : ℕ) : ℝ) ^ (1 / β - 1)
          ≤ (2 * (M : ℝ)) ^ (1 / β - 1) :=
            Real.rpow_le_rpow (by positivity) hM1_le (by linarith [one_lt_one_div hβ0 hβ1])
        _ = (2 : ℝ) ^ (1 / β - 1) * (M : ℝ) ^ (1 / β - 1) :=
            Real.mul_rpow (by norm_num) hM_pos.le
    have h1_le : (1 : ℝ) ≤ (M : ℝ) ^ (1 / β - 1) :=
      Real.one_le_rpow hM_ge1 (by linarith [one_lt_one_div hβ0 hβ1])
    dsimp [C_gap]; nlinarith [show 0 < 1 / β by positivity]
  have hQ_ge_z : 2 * (|z| : ℝ) + 2 ≤ Q M := hQz
  have hsM_ge_N0 : N₀ ≤ s M := by
    have h1 : (N₀ + 2 : ℝ) ^ β ≤ (M : ℝ) := by
      have hceil : Nat.ceil ((N₀ + 2 : ℝ) ^ β) + 1 ≤ M :=
        hM_N0
      have := Nat.le_ceil ((N₀ + 2 : ℝ) ^ β)
      have : (Nat.ceil ((N₀ + 2 : ℝ) ^ β) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hM_N0
      linarith
    have h2 : (N₀ + 2 : ℝ) ≤ (M : ℝ) ^ (1 / β) := by
      have h3 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ 1 / β by positivity)
      rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hβ0.ne', Real.rpow_one] at h3
    have h3 : N₀ + 2 ≤ Nat.ceil ((M : ℝ) ^ (1 / β)) := by
      exact_mod_cast (le_trans h2 (Nat.le_ceil _))
    dsimp [s]; omega
  have hsM_ge_half : (M : ℝ) ^ (1 / β) / 2 ≤ (s M : ℝ) := by
    have h1 : (2 : ℝ) ≤ (M : ℝ) ^ (1 / β) := by
      have : (2 : ℝ) ^ (1 : ℝ) ≤ (M : ℝ) ^ (1 / β) :=
        le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [one_lt_one_div hβ0 hβ1]))
          (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hM_ge2) (by positivity))
      simpa using this
    have hceil_pos : 1 ≤ Nat.ceil ((M : ℝ) ^ (1 / β)) :=
      Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hM_pos _)
    dsimp [s]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    linarith [Nat.le_ceil ((M : ℝ) ^ (1 / β))]
  let BadR : Set Ω := {ω | ∃ n ∈ Finset.Ico (s M) (s (M + 1)),
    Q M - (|z| : ℝ) ≤ |aWalk aR X n ω - aWalk aR X (s M) ω|}
  let GoodMod : Set Ω := {ω | |aWalk aR X (s M) ω| < Q M ∧
    ∃ q : ℤ, aWalk aR X (s M) ω = (z : ℝ) + (M : ℝ) * (q : ℝ)}
  have hX_pm : ∀ᵐ ω ∂P, ∀ k : ℕ, X k ω = 1 ∨ X k ω = -1 :=
    ae_all_iff.mpr fun k ↦ IsRademacherSeq.ae_eq_one_or_neg_one hX k
  have hEM_ae_sub : ∀ᵐ ω ∂P, ω ∈ E_M → ω ∈ BadR ∪ GoodMod := by
    filter_upwards [hX_pm] with ω hpm hω
    obtain ⟨n, hn_mem, hn_eq⟩ := hω
    by_cases hbad : ω ∈ BadR
    · exact Or.inl hbad
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [BadR, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hbad
        have hR_lt := hbad n hn_mem
        have hS_eq : aWalk aR X (s M) ω =
            (z : ℝ) - (aWalk aR X n ω - aWalk aR X (s M) ω) := by linarith
        rw [hS_eq]
        calc |(z : ℝ) - (aWalk aR X n ω - aWalk aR X (s M) ω)|
            ≤ |(z : ℝ)| + |aWalk aR X n ω - aWalk aR X (s M) ω| := abs_sub _ _
          _ < (|z| : ℝ) + (Q M - (|z| : ℝ)) := by
              have : |(z : ℝ)| = (|z| : ℝ) := rfl
              linarith
          _ = Q M := by ring
      · simp only [Finset.mem_Ico] at hn_mem
        have hR_sum : aWalk aR X n ω - aWalk aR X (s M) ω =
            (M : ℝ) * (∑ i ∈ Finset.Ico (s M) n, X i ω) := by
          dsimp [aWalk_def]
          rw [← Finset.sum_range_add_sum_Ico _ hn_mem.1, Finset.mul_sum]
          have hcongr : ∑ i ∈ Finset.Ico (s M) n, aR i * X i ω =
              ∑ i ∈ Finset.Ico (s M) n, (M : ℝ) * X i ω := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp only [Finset.mem_Ico] at hi
            have hge : (M : ℤ) ≤ a i := (hs_char M (by omega) i).mpr hi.1
            have hlt : ¬ (((M + 1 : ℕ) : ℤ) ≤ a i) := fun h ↦ by
              have := (hs_char (M + 1) (by omega) i).mp h; omega
            have hai : aR i = (M : ℝ) := by
              dsimp [aR]; exact_mod_cast (show a i = (M : ℤ) by omega)
            rw [hai]
          rw [hcongr]; ring
        let q : ℤ := -∑ i ∈ Finset.Ico (s M) n, if X i ω = 1 then (1 : ℤ) else -1
        refine ⟨q, ?_⟩
        have hsum_int : ∑ i ∈ Finset.Ico (s M) n, X i ω =
            ((∑ i ∈ Finset.Ico (s M) n, if X i ω = 1 then (1 : ℤ) else -1 : ℤ) : ℝ) := by
          rw [Int.cast_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases hpm i with h1 | hm1
          · simp [h1]
          · simp [hm1]
        have hq_cast : (q : ℝ) = -(∑ i ∈ Finset.Ico (s M) n, X i ω) := by
          dsimp [q]; rw [Int.cast_neg, hsum_int]
        rw [hq_cast]
        linarith
  have hBadR_prob : P.real BadR ≤
      (2 * C_gap) * ((M : ℝ) ^ (1 / β - 1) *
        Real.exp (-c_ah * (M : ℝ) ^ (1 - 2 * ε))) := by
    have hBadR_eq : BadR = ⋃ n ∈ Finset.Ico (s M) (s (M + 1)),
        {ω | Q M - (|z| : ℝ) ≤ |aWalk aR X n ω - aWalk aR X (s M) ω|} := by
      ext ω; simp [BadR]
    have h_each_n : ∀ n ∈ Finset.Ico (s M) (s (M + 1)),
        P.real {ω | Q M - (|z| : ℝ) ≤ |aWalk aR X n ω - aWalk aR X (s M) ω|} ≤
          2 * Real.exp (-c_ah * (M : ℝ) ^ (1 - 2 * ε)) := by
      intro n hn
      simp only [Finset.mem_Ico] at hn
      rcases eq_or_lt_of_le hn.1 with rfl | hlt
      · have hemp : {ω | Q M - (|z| : ℝ) ≤ |aWalk aR X (s M) ω - aWalk aR X (s M) ω|} = ∅ := by
          ext ω; simp only [sub_self, abs_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_le]
          linarith [show (0 : ℝ) ≤ (|z| : ℝ) by positivity]
        rw [hemp, measureReal_empty]; positivity
      · have hR_eq : (fun ω ↦ aWalk aR X n ω - aWalk aR X (s M) ω) =
            fun ω ↦ ∑ i ∈ Finset.Ico (s M) n, (M : ℝ) * X i ω := by
          ext ω; dsimp [aWalk_def]
          rw [← Finset.sum_range_add_sum_Ico _ hn.1]
          have hcongr : ∑ i ∈ Finset.Ico (s M) n, aR i * X i ω =
              ∑ i ∈ Finset.Ico (s M) n, (M : ℝ) * X i ω := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp only [Finset.mem_Ico] at hi
            have hge : (M : ℤ) ≤ a i := (hs_char M (by omega) i).mpr hi.1
            have hlt' : ¬ (((M + 1 : ℕ) : ℤ) ≤ a i) := fun h ↦ by
              have := (hs_char (M + 1) (by omega) i).mp h; omega
            have hai : aR i = (M : ℝ) := by
              dsimp [aR]; exact_mod_cast (show a i = (M : ℤ) by omega)
            rw [hai]
          rw [hcongr]; ring
        have hsub_half :
            {ω | Q M - (|z| : ℝ) ≤ |aWalk aR X n ω - aWalk aR X (s M) ω|} ⊆
              {ω | Q M / 2 ≤ |∑ i ∈ Finset.Ico (s M) n, (M : ℝ) * X i ω|} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          rw [← congrFun hR_eq ω]
          linarith
        have hah := azuma_hoeffding_rademacher hX (Finset.Ico (s M) n) (fun _ ↦ (M : ℝ))
          (show 0 < Q M / 2 by dsimp [Q]; positivity)
        have hvar_pos : 0 < ∑ _i ∈ Finset.Ico (s M) n, ((M : ℝ)) ^ 2 := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have : (0 : ℝ) < ((n - s M : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        have hvar_le : ∑ _i ∈ Finset.Ico (s M) n, ((M : ℝ)) ^ 2 ≤
            (2 * (2 : ℝ) ^ (1 / β - 1) / β) * (M : ℝ) ^ (1 / β + 1) := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have hcard_le : ((n - s M : ℕ) : ℝ) ≤ ((s (M + 1) - s M : ℕ) : ℝ) :=
            Nat.cast_le.mpr (by omega)
          have hC_le : C_gap ≤ 2 * (2 : ℝ) ^ (1 / β - 1) / β := by
            have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / β - 1) :=
              Real.one_le_rpow one_le_two (by linarith [one_lt_one_div hβ0 hβ1])
            dsimp [C_gap]
            rw [le_div_iff₀ hβ0]
            have hβ_cancel : (1 / β * (2 : ℝ) ^ (1 / β - 1) + 1) * β =
                (2 : ℝ) ^ (1 / β - 1) + β := by field_simp
            linarith
          have hsplit : (M : ℝ) ^ (1 / β + 1) = (M : ℝ) ^ (1 / β - 1) * (M : ℝ) ^ 2 := by
            have heq : 1 / β + 1 = (1 / β - 1) + 2 := by ring
            rw [heq, Real.rpow_add hM_pos, Real.rpow_two]
          rw [hsplit]
          have h1 : ((n - s M : ℕ) : ℝ) ≤
              (2 * (2 : ℝ) ^ (1 / β - 1) / β) * (M : ℝ) ^ (1 / β - 1) :=
            le_trans (le_trans hcard_le hgap_le)
              (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hM_pos.le _))
          nlinarith [sq_nonneg (M : ℝ)]
        have hexp_le : -((Q M / 2) ^ 2 /
            (2 * ∑ _i ∈ Finset.Ico (s M) n, ((M : ℝ)) ^ 2)) ≤
            -c_ah * (M : ℝ) ^ (1 - 2 * ε) := by
          have hnum : (Q M / 2) ^ 2 = (1 / 4) * (M : ℝ) ^ (1 / β + 2 - 2 * ε) := by
            dsimp [Q]
            rw [div_pow, ← Real.rpow_natCast ((M : ℝ) ^ _) 2, ← Real.rpow_mul hM_pos.le]
            have heq : (1 / (2 * β) + 1 - ε) * (2 : ℕ) = 1 / β + 2 - 2 * ε := by
              push_cast; field_simp
            rw [heq]; ring
          rw [hnum]
          have hdiv1 : ((1 / 4) * (M : ℝ) ^ (1 / β + 2 - 2 * ε)) /
              (2 * ((2 * (2 : ℝ) ^ (1 / β - 1) / β) * (M : ℝ) ^ (1 / β + 1))) ≤
              ((1 / 4) * (M : ℝ) ^ (1 / β + 2 - 2 * ε)) /
              (2 * ∑ _i ∈ Finset.Ico (s M) n, ((M : ℝ)) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
          have hsplit_num : (M : ℝ) ^ (1 / β + 2 - 2 * ε) =
              (M : ℝ) ^ (1 / β + 1) * (M : ℝ) ^ (1 - 2 * ε) := by
            have heq : 1 / β + 2 - 2 * ε = (1 / β + 1) + (1 - 2 * ε) := by ring
            rw [heq, Real.rpow_add hM_pos]
          have hdiv2 : ((1 / 4) * (M : ℝ) ^ (1 / β + 2 - 2 * ε)) /
              (2 * ((2 * (2 : ℝ) ^ (1 / β - 1) / β) * (M : ℝ) ^ (1 / β + 1))) =
              c_ah * (M : ℝ) ^ (1 - 2 * ε) := by
            rw [hsplit_num]
            dsimp [c_ah]
            have hne1 : (M : ℝ) ^ (1 / β + 1) ≠ 0 :=
              (Real.rpow_pos_of_pos hM_pos _).ne'
            have hne2 : (2 : ℝ) ^ (1 / β - 1) ≠ 0 :=
              (Real.rpow_pos_of_pos two_pos _).ne'
            field_simp; norm_num
          linarith
        calc P.real {ω | Q M - (|z| : ℝ) ≤ |aWalk aR X n ω - aWalk aR X (s M) ω|}
            ≤ P.real {ω | Q M / 2 ≤ |∑ i ∈ Finset.Ico (s M) n, (M : ℝ) * X i ω|} :=
              measureReal_mono hsub_half (measure_ne_top P _)
          _ ≤ 2 * Real.exp (-((Q M / 2) ^ 2 /
                (2 * ∑ _i ∈ Finset.Ico (s M) n, ((M : ℝ)) ^ 2))) := by
              simpa [neg_div] using hah
          _ ≤ 2 * Real.exp (-c_ah * (M : ℝ) ^ (1 - 2 * ε)) := by gcongr
    rw [hBadR_eq]
    calc P.real (⋃ n ∈ Finset.Ico (s M) (s (M + 1)),
            {ω | Q M - (|z| : ℝ) ≤ |aWalk aR X n ω - aWalk aR X (s M) ω|})
        ≤ ∑ n ∈ Finset.Ico (s M) (s (M + 1)),
            P.real {ω | Q M - (|z| : ℝ) ≤ |aWalk aR X n ω - aWalk aR X (s M) ω|} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _n ∈ Finset.Ico (s M) (s (M + 1)),
            2 * Real.exp (-c_ah * (M : ℝ) ^ (1 - 2 * ε)) :=
          Finset.sum_le_sum h_each_n
      _ = ((s (M + 1) - s M : ℕ) : ℝ) * (2 * Real.exp (-c_ah * (M : ℝ) ^ (1 - 2 * ε))) := by
          simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (C_gap * (M : ℝ) ^ (1 / β - 1)) * (2 * Real.exp (-c_ah * (M : ℝ) ^ (1 - 2 * ε))) :=
          mul_le_mul_of_nonneg_right hgap_le (by positivity)
      _ = (2 * C_gap) * ((M : ℝ) ^ (1 / β - 1) *
            Real.exp (-c_ah * (M : ℝ) ^ (1 - 2 * ε))) := by ring
  have hGoodMod_prob : P.real GoodMod ≤ C_mod * ((M : ℝ) ^ (-(1 + ε))) := by
    let K_q : ℕ := 2 * Nat.ceil (Q M / (M : ℝ)) + 2
    let QSet : Finset ℤ := Finset.Icc (-(K_q : ℤ)) (K_q : ℤ)
    have hGoodMod_sub : GoodMod ⊆ ⋃ q ∈ QSet,
        {ω | aWalk aR X (s M) ω = ((z + (M : ℤ) * q : ℤ) : ℝ)} := by
      intro ω hω
      obtain ⟨hS_lt, q, hq_eq⟩ := hω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, QSet, Finset.mem_Icc, Int.cast_add,
        Int.cast_mul, Int.cast_natCast]
      refine ⟨q, ?_, hq_eq⟩
      have hMq_le : |(M : ℝ) * (q : ℝ)| ≤ 2 * Q M := by
        have h1 : (M : ℝ) * (q : ℝ) = aWalk aR X (s M) ω - (z : ℝ) := by linarith
        have hz_nonneg : (0 : ℝ) ≤ (|z| : ℝ) := by positivity
        rw [h1]
        calc |aWalk aR X (s M) ω - (z : ℝ)|
            ≤ |aWalk aR X (s M) ω| + |(z : ℝ)| := abs_sub _ _
          _ ≤ Q M + (|z| : ℝ) := by
              have : |(z : ℝ)| = (|z| : ℝ) := rfl
              linarith
          _ ≤ 2 * Q M := by linarith
      rw [abs_mul, abs_of_pos hM_pos] at hMq_le
      have hq_abs_r : |(q : ℝ)| ≤ (K_q : ℝ) := by
        have h1 : |(q : ℝ)| ≤ 2 * (Q M / (M : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀' hM_pos]; linarith
        have h2 : 1 ≤ Q M / (M : ℝ) := by
          rw [le_div_iff₀ hM_pos, one_mul]
          dsimp [Q]
          have h2β : (1 / 2 : ℝ) ≤ 1 / (2 * β) := by
            have := one_lt_one_div hβ0 hβ1
            have : (1 / (2 * β)) = (1 / β) / 2 := by ring
            linarith
          have h1_le : (M : ℝ) ^ (1 : ℝ) ≤ (M : ℝ) ^ (1 / (2 * β) + 1 - ε) :=
            Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
          simpa using h1_le
        have h3 := Nat.le_ceil (Q M / (M : ℝ))
        dsimp [K_q]; push_cast; linarith
      have hq_abs_z : |q| ≤ (K_q : ℤ) := by
        exact_mod_cast (show ((|q| : ℤ) : ℝ) ≤ ((K_q : ℤ) : ℝ) by push_cast; exact hq_abs_r)
      exact abs_le.mp hq_abs_z
    have h_each_q : ∀ q ∈ QSet,
        P.real {ω | aWalk aR X (s M) ω = ((z + (M : ℤ) * q : ℤ) : ℝ)} ≤
          (ν * 2 ^ (β + 1 / 2)) * (M : ℝ) ^ (-(1 + 1 / (2 * β))) := by
      intro q _
      have h1 := hprop3 (s M) hsM_ge_N0 (z + (M : ℤ) * q)
      have hsM_pow : ((M : ℝ) ^ (1 / β) / 2) ^ (β + 1 / 2) ≤ (s M : ℝ) ^ (β + 1 / 2) :=
        Real.rpow_le_rpow (by positivity) hsM_ge_half (by positivity)
      have hbase_pos : 0 < ((M : ℝ) ^ (1 / β) / 2) ^ (β + 1 / 2) := by positivity
      have hdiv : ν / (s M : ℝ) ^ (β + 1 / 2) ≤
          ν / ((M : ℝ) ^ (1 / β) / 2) ^ (β + 1 / 2) :=
        div_le_div_of_nonneg_left hν_pos.le hbase_pos hsM_pow
      have hpow_eq : ((M : ℝ) ^ (1 / β) / 2) ^ (β + 1 / 2) =
          (M : ℝ) ^ (1 + 1 / (2 * β)) / 2 ^ (β + 1 / 2) := by
        rw [div_rpow (Real.rpow_nonneg hM_pos.le _) zero_le_two,
          ← Real.rpow_mul hM_pos.le]
        have hexp : (1 / β) * (β + 1 / 2) = 1 + 1 / (2 * β) := by field_simp
        rw [hexp]
      have hdiv_eq : ν / ((M : ℝ) ^ (1 / β) / 2) ^ (β + 1 / 2) =
          (ν * 2 ^ (β + 1 / 2)) * (M : ℝ) ^ (-(1 + 1 / (2 * β))) := by
        rw [hpow_eq, Real.rpow_neg hM_pos.le]
        have hne1 : (M : ℝ) ^ (1 + 1 / (2 * β)) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
        have hne2 : (2 : ℝ) ^ (β + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
        field_simp
      exact le_trans h1 (hdiv.trans_eq hdiv_eq)
    have hcard_le : (QSet.card : ℝ) ≤ 13 * (Q M / (M : ℝ)) := by
      have hcard : QSet.card = 2 * K_q + 1 := by
        dsimp [QSet]; rw [Int.card_Icc]; omega
      rw [hcard]
      have h1 : 1 ≤ Q M / (M : ℝ) := by
        rw [le_div_iff₀ hM_pos, one_mul]
        dsimp [Q]
        have h2β : (1 / 2 : ℝ) ≤ 1 / (2 * β) := by
          have := one_lt_one_div hβ0 hβ1
          have : (1 / (2 * β)) = (1 / β) / 2 := by ring
          linarith
        have h1_le : (M : ℝ) ^ (1 : ℝ) ≤ (M : ℝ) ^ (1 / (2 * β) + 1 - ε) :=
          Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
        simpa using h1_le
      have h2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Q M / (M : ℝ))).le
      dsimp [K_q]; push_cast; linarith
    have hM_mul : (M : ℝ) ^ (1 / (2 * β) + 1 - ε + -1) *
        (M : ℝ) ^ (-(1 + 1 / (2 * β))) = (M : ℝ) ^ (-(1 + ε)) := by
      rw [← Real.rpow_add hM_pos]; congr 1; ring
    calc P.real GoodMod
        ≤ P.real (⋃ q ∈ QSet,
            {ω | aWalk aR X (s M) ω = ((z + (M : ℤ) * q : ℤ) : ℝ)}) :=
          measureReal_mono hGoodMod_sub (measure_ne_top P _)
      _ ≤ ∑ q ∈ QSet, P.real {ω | aWalk aR X (s M) ω = ((z + (M : ℤ) * q : ℤ) : ℝ)} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ QSet, (ν * 2 ^ (β + 1 / 2)) * (M : ℝ) ^ (-(1 + 1 / (2 * β))) :=
          Finset.sum_le_sum h_each_q
      _ = (QSet.card : ℝ) * ((ν * 2 ^ (β + 1 / 2)) * (M : ℝ) ^ (-(1 + 1 / (2 * β)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (13 * (Q M / (M : ℝ))) *
            ((ν * 2 ^ (β + 1 / 2)) * (M : ℝ) ^ (-(1 + 1 / (2 * β)))) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (ν * 2 ^ (β + 1 / 2) * 13) *
            (((M : ℝ) ^ (1 / (2 * β) + 1 - ε) * (M : ℝ)⁻¹) *
              (M : ℝ) ^ (-(1 + 1 / (2 * β)))) := by
          dsimp [Q]; rw [div_eq_mul_inv]; ring
      _ = C_mod * ((M : ℝ) ^ (-(1 + ε))) := by
          rw [← Real.rpow_neg_one (M : ℝ), ← Real.rpow_add hM_pos, hM_mul]
  have hEM_le_union : P.real E_M ≤ P.real (BadR ∪ GoodMod) :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hEM_ae_sub)
  exact calc P.real E_M
      ≤ P.real (BadR ∪ GoodMod) := hEM_le_union
    _ ≤ P.real BadR + P.real GoodMod := measureReal_union_le BadR GoodMod
    _ ≤ (2 * C_gap) * ((M : ℝ) ^ (1 / β - 1) *
          Real.exp (-c_ah * (M : ℝ) ^ (1 - 2 * ε))) +
        C_mod * ((M : ℝ) ^ (-(1 + ε))) := add_le_add hBadR_prob hGoodMod_prob

/-- **Theorem 7 (`thm:beta`, Section 5)**: for $a_k = \lfloor k^\beta \rfloor$ with $0 < \beta < 1$,
the $\mathbf{a}$-walk is almost surely transient. -/
theorem ae_isTransientAt_floor_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRademacherSeq X P) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ᵐ ω ∂P, IsTransientAt (fun k ↦ (floorRpowSeq β k : ℝ)) X ω := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let a : ℕ → ℤ := floorRpowSeq β
  let aR : ℕ → ℝ := fun k ↦ (a k : ℝ)
  obtain ⟨ν, hν_pos, N₀, hprop3⟩ := prob_aWalk_floor_rpow_eq_le hX hβ0 hβ1
  by_cases hβ_half : 1 / 2 < β
  · refine ae_isTransientAt_of_summable_integral_abs_prod_cos hX a ?_
    rw [← summable_nat_add_iff (max N₀ 1)]
    let C_int : ℝ := (Real.sqrt (8 * Real.pi * (1 + 2 * β)) + 1) / 2
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((tendsto_order.mp (tendsto_integral_abs_prod_cos_floor_rpow hβ0 hβ1)).2
        (Real.sqrt (8 * Real.pi * (1 + 2 * β)) + 1) (by linarith))
    rw [← summable_nat_add_iff N₁]
    have hp : Summable fun m : ℕ ↦
        C_int * (((m + N₁ + max N₀ 1 : ℕ) : ℝ) ^ (-(β + 1 / 2))) :=
      (((Real.summable_nat_rpow.mpr (by linarith : -(β + 1 / 2) < -1)).comp_injective
        fun _ _ h ↦ by omega).mul_left C_int)
    refine Summable.of_nonneg_of_le (fun _ ↦ ?_) (fun m ↦ ?_) hp
    · exact intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ abs_nonneg _
    · let n : ℕ := m + N₁ + max N₀ 1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by dsimp [n]; omega)
      have hden_pos : 0 < (n : ℝ) ^ (β + 1 / 2) := Real.rpow_pos_of_pos hn_pos _
      have h_symm2 :
          ∫ t in (0 : ℝ)..Real.pi, |∏ k ∈ Finset.range n, Real.cos (t * (a k : ℝ))| =
          (1 / 2) * ∫ t in (-Real.pi)..Real.pi,
            ∏ k ∈ Finset.range n, |Real.cos (t * (a k : ℝ))| := by
        simp_rw [Finset.abs_prod]
        let f : ℝ → ℝ := floorRpowCosProd β n
        have hcomp := intervalIntegral.integral_comp_neg f (a := -Real.pi) (b := 0)
        simp only [neg_zero, neg_neg] at hcomp
        have heven : ∀ t : ℝ, f (-t) = f t := fun t ↦ by
          dsimp [f, floorRpowCosProd]
          refine Finset.prod_congr rfl fun k _ ↦ by rw [neg_mul, Real.cos_neg]
        have hneg_eq : ∫ t in (-Real.pi)..0, f t = ∫ t in (0 : ℝ)..Real.pi, f t :=
          (intervalIntegral.integral_congr fun t _ ↦ (heven t).symm).trans hcomp
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((continuous_floorRpowCosProd β n).intervalIntegrable (-Real.pi) 0)
          ((continuous_floorRpowCosProd β n).intervalIntegrable 0 Real.pi)).symm
        change ∫ t in (0 : ℝ)..Real.pi, f t = (1 / 2) * ∫ t in (-Real.pi)..Real.pi, f t
        linarith
      have hb := (hN₁ n (by dsimp [n]; omega)).le
      rw [h_symm2]
      calc (1 / 2) * ∫ t in (-Real.pi)..Real.pi, ∏ k ∈ Finset.range n, |Real.cos (t * (a k : ℝ))|
          ≤ (1 / 2) * ((Real.sqrt (8 * Real.pi * (1 + 2 * β)) + 1) / (n : ℝ) ^ (β + 1 / 2)) := by
            gcongr; exact (le_div_iff₀' hden_pos).mpr hb
        _ = C_int * ((n : ℝ) ^ (-(β + 1 / 2))) := by
            dsimp [C_int]; rw [div_eq_mul_inv, Real.rpow_neg hn_pos.le]; ring
  · push Not at hβ_half
    let s : ℕ → ℕ := fun M ↦ Nat.ceil ((M : ℝ) ^ (1 / β)) - 1
    have hs_char : ∀ M : ℕ, 1 ≤ M → ∀ k : ℕ, (M : ℤ) ≤ a k ↔ s M ≤ k := by
      intro M hM k
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hceil_pos : 1 ≤ Nat.ceil ((M : ℝ) ^ (1 / β)) :=
        Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hM_pos _)
      dsimp [a, s]; rw [floorRpowSeq_def]
      rw [Int.le_floor, Int.cast_natCast]
      constructor
      · intro hMk
        have h1 : (M : ℝ) ^ (1 / β) ≤ (((k + 1 : ℕ) : ℝ) ^ β) ^ (1 / β) :=
          Real.rpow_le_rpow hM_pos.le hMk (by positivity)
        rw [← Real.rpow_mul hk1_pos.le, mul_one_div_cancel hβ0.ne', Real.rpow_one] at h1
        have h2 : Nat.ceil ((M : ℝ) ^ (1 / β)) ≤ k + 1 := Nat.ceil_le.mpr h1
        omega
      · intro hsk
        have h2 : Nat.ceil ((M : ℝ) ^ (1 / β)) ≤ k + 1 := by omega
        have h1 : (M : ℝ) ^ (1 / β) ≤ ((k + 1 : ℕ) : ℝ) :=
          le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h2)
        have h3 : ((M : ℝ) ^ (1 / β)) ^ β ≤ ((k + 1 : ℕ) : ℝ) ^ β :=
          Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _) h1 hβ0.le
        rwa [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hβ0.ne', Real.rpow_one] at h3
    have hs_mono : Monotone s := fun _ _ h12 ↦
      Nat.sub_le_sub_right (Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr h12) (by positivity))) 1
    have h_ae_finite_z : ∀ z : ℤ, ∀ᵐ ω ∂P,
        ∀ᶠ n in atTop, aWalk aR X n ω ≠ (z : ℝ) := by
      intro z
      let E_M : ℕ → Set Ω := fun M ↦
        {ω | ∃ n ∈ Finset.Ico (s M) (s (M + 1)), aWalk aR X n ω = (z : ℝ)}
      have hE_meas : ∀ M, MeasurableSet (E_M M) := fun M ↦ by
        have heq : E_M M = ⋃ n ∈ Finset.Ico (s M) (s (M + 1)),
            {ω | aWalk aR X n ω = (z : ℝ)} := by ext ω; simp [E_M]
        rw [heq]
        exact MeasurableSet.biUnion (Finset.Ico (s M) (s (M + 1))).countable_toSet fun n _ ↦
          measurableSet_eq_fun (measurable_aWalk aR hX.1 n) measurable_const
      let ε : ℝ := 1 / 4
      let Q : ℕ → ℝ := fun M ↦ (M : ℝ) ^ (1 / (2 * β) + 1 - ε)
      let M₀ : ℕ := max 2 (max (Nat.ceil ((N₀ + 2 : ℝ) ^ β) + 1)
        (Nat.ceil ((2 * (|z| : ℝ) + 4) ^ (2 * β)) + 1))
      have h_summable_EM : Summable fun M : ℕ ↦ P.real (E_M M) := by
        rw [← summable_nat_add_iff M₀]
        let C_gap : ℝ := (1 / β) * (2 : ℝ) ^ (1 / β - 1) + 1
        let c_ah : ℝ := β / (16 * (2 : ℝ) ^ (1 / β - 1))
        have hc_ah_pos : 0 < c_ah := by dsimp [c_ah]; positivity
        let C_mod : ℝ := ν * 2 ^ (β + 1 / 2) * 13
        have h_dom : Summable fun j : ℕ ↦
            (2 * C_gap) * (((j + M₀ : ℕ) : ℝ) ^ (1 / β - 1) *
              Real.exp (-c_ah * ((j + M₀ : ℕ) : ℝ) ^ (1 / 2 : ℝ))) +
            C_mod * (((j + M₀ : ℕ) : ℝ) ^ (-(1 + ε))) := by
          have h1 := (summable_rpow_mul_exp_neg_rpow (A := 1 / β - 1) hc_ah_pos
            (by norm_num : (0 : ℝ) < 1 / 2) M₀ (by dsimp [M₀]; omega)).mul_left (2 * C_gap)
          have h2 : Summable fun j : ℕ ↦ C_mod * (((j + M₀ : ℕ) : ℝ) ^ (-(1 + ε))) :=
            ((Real.summable_nat_rpow.mpr (by dsimp [ε]; norm_num : -(1 + ε) < -1)).comp_injective
              fun _ _ h ↦ by omega).mul_left C_mod
          exact h1.add h2
        refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun j ↦ ?_) h_dom
        let M : ℕ := j + M₀
        have hM_ge2' : 2 ≤ M := le_trans (le_max_left _ _) (Nat.le_add_left M₀ j)
        have hM_N0' : Nat.ceil ((N₀ + 2 : ℝ) ^ β) + 1 ≤ M :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_add_left M₀ j)
        have hM_z' : Nat.ceil ((2 * (|z| : ℝ) + 4) ^ (2 * β)) + 1 ≤ M :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_add_left M₀ j)
        have hQz' : 2 * (|z| : ℝ) + 2 ≤ (M : ℝ) ^ (1 / (2 * β) + 1 - 1 / 4) := by
          have hM_ge1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
          have h1 : (2 * (|z| : ℝ) + 4) ^ (2 * β) ≤ (M : ℝ) := by
            have := Nat.le_ceil ((2 * (|z| : ℝ) + 4) ^ (2 * β))
            have hceil_le : (Nat.ceil ((2 * (|z| : ℝ) + 4) ^ (2 * β)) : ℝ) ≤ (M : ℝ) := by
              exact_mod_cast le_trans (Nat.le_succ _) hM_z'
            linarith
          have h2 : 2 * (|z| : ℝ) + 4 ≤ (M : ℝ) ^ (1 / (2 * β)) := by
            have h3 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ 1 / (2 * β) by positivity)
            rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity : 2 * β ≠ 0),
              Real.rpow_one] at h3
          have hpow_ge : (M : ℝ) ^ (1 / (2 * β)) ≤ (M : ℝ) ^ (1 / (2 * β) + 1 - 1 / 4) :=
            Real.rpow_le_rpow_of_exponent_le hM_ge1' (by linarith)
          linarith
        have hres := prob_floor_rpow_block_hit_le hX hβ0 hβ1 hν_pos hprop3
          (show (0 : ℝ) < 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
          z hM_ge2' hM_N0' hQz'
        have hexp_eq : (1 : ℝ) - 2 * (1 / 4 : ℝ) = 1 / 2 := by norm_num
        rw [hexp_eq] at hres
        exact hres
      have h_lim0 := ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal
        h_summable_EM
      have h_ae_not_limsup : ∀ᵐ ω ∂P, ω ∉ Filter.limsup E_M atTop := by
        rw [ae_iff]; simp only [not_not]
        exact h_lim0
      filter_upwards [h_ae_not_limsup] with ω hω
      rw [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter] at hω
      simp only [iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hω
      obtain ⟨M₁, hM₁⟩ := hω
      rw [Filter.eventually_atTop]
      refine ⟨s M₁, fun n hn hnz ↦ ?_⟩
      let M_n : ℕ := Int.toNat (a n)
      have han_pos : 1 ≤ a n := one_le_floorRpowSeq hβ0.le n
      have hMn_cast : (M_n : ℤ) = a n := Int.toNat_of_nonneg (by omega)
      have hMn_ge1 : 1 ≤ M_n := by exact_mod_cast (hMn_cast ▸ han_pos)
      have hn_in_IM : n ∈ Finset.Ico (s M_n) (s (M_n + 1)) := by
        refine Finset.mem_Ico.mpr ⟨(hs_char M_n hMn_ge1 n).mp (by omega), ?_⟩
        by_contra hge
        have h1 : ((M_n + 1 : ℕ) : ℤ) ≤ a n := (hs_char (M_n + 1) (by omega) n).mpr (by omega)
        omega
      have hM1_le_Mn : M₁ ≤ M_n := by
        by_contra hlt
        have h1 : s (M_n + 1) ≤ s M₁ := hs_mono (by omega)
        have h2 := (Finset.mem_Ico.mp hn_in_IM).2
        omega
      exact hM₁ M_n hM1_le_Mn ⟨n, hn_in_IM, hnz⟩
    have hX_pm : ∀ᵐ ω ∂P, ∀ k : ℕ, X k ω = 1 ∨ X k ω = -1 :=
      ae_all_iff.mpr fun k ↦ IsRademacherSeq.ae_eq_one_or_neg_one hX k
    filter_upwards [ae_all_iff.mpr h_ae_finite_z, hX_pm] with ω h_all_z hpm
    intro C hC hrec
    rw [isCRecurrentAt_def, Filter.frequently_atTop] at hrec
    let B : ℤ := Int.ceil C
    let S_B : Finset ℤ := Finset.Icc (-B) B
    have h_ev_all : ∀ᶠ n in atTop, ∀ z ∈ S_B, aWalk aR X n ω ≠ (z : ℝ) :=
      Filter.eventually_all_finset S_B |>.mpr fun z _ ↦ h_all_z z
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h_ev_all
    obtain ⟨n, hnN₁, hnC⟩ := hrec N₁
    let z_n : ℤ := ∑ k ∈ Finset.range n, a k * (if X k ω = 1 then (1 : ℤ) else -1)
    have hwalk_int : aWalk aR X n ω = (z_n : ℝ) := by
      dsimp [aWalk_def, aR, z_n]
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Int.cast_mul]
      rcases hpm k with h1 | hm1
      · simp [h1]
      · simp [hm1]; norm_num
    have hzn_mem : z_n ∈ S_B := by
      simp only [S_B, Finset.mem_Icc]
      have habs : |(z_n : ℝ)| ≤ (B : ℝ) := by
        rw [← hwalk_int]
        exact le_trans hnC (Int.le_ceil C)
      have hcast : |z_n| ≤ B := by
        exact_mod_cast (show ((|z_n| : ℤ) : ℝ) ≤ (B : ℝ) by push_cast; exact habs)
      exact abs_le.mp hcast
    exact hN₁ n hnN₁ z_n hzn_mem hwalk_int

/-- **Remark 2(b) (Section 2)**: for $a_k = \lfloor k^\beta \rfloor$ with $1 \le \beta$, the
$\mathbf{a}$-walk is almost surely transient (by Theorem 4 `thm:SAR`, since `floorRpowSeq β` is
strictly increasing and hence injective). -/
theorem ae_isTransientAt_floor_rpow_of_one_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRademacherSeq X P) {β : ℝ} (hβ : 1 ≤ β) :
    ∀ᵐ ω ∂P, IsTransientAt (fun k ↦ (floorRpowSeq β k : ℝ)) X ω :=
  ae_isTransientAt_of_injective_int hX (floorRpowSeq_strictMono hβ).injective

/-- **Full $\beta > 0$ polynomial-floor transience classification** (Abstract, Section 2 Remark
2(b), and Section 5 Theorem 7 `thm:beta`): for every $\beta > 0$, the $\mathbf{a}$-walk with step
sizes $a_k = \lfloor k^\beta \rfloor$ is almost surely transient. -/
theorem ae_isTransientAt_floor_rpow_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRademacherSeq X P) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ ω ∂P, IsTransientAt (fun k ↦ (floorRpowSeq β k : ℝ)) X ω := by
  rcases lt_or_ge β 1 with hβ1 | hβ1
  · exact ae_isTransientAt_floor_rpow hX hβ hβ1
  · exact ae_isTransientAt_floor_rpow_of_one_le hX hβ1

/-- **Remark 4 (Section 5)**: for $a_k = \lfloor k^\beta \rfloor$ with $0 < \beta < 1$ and any
$\delta > 0$, almost surely eventually $|S(n)| > n^{\beta/2 - \delta}$. -/
theorem ae_eventually_rpow_lt_abs_aWalk_floor_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsRademacherSeq X P)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (β / 2 - δ) < |aWalk (fun k ↦ (floorRpowSeq β k : ℝ)) X n ω| := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let a : ℕ → ℤ := floorRpowSeq β
  let aR : ℕ → ℝ := fun k ↦ (a k : ℝ)
  obtain ⟨ν, hν_pos, N₀, hprop3⟩ := prob_aWalk_floor_rpow_eq_le hX hβ0 hβ1
  let δ₁ : ℝ := min δ (1 / 4)
  have hδ₁0 : 0 < δ₁ := lt_min hδ (by norm_num)
  have hδ₁_le_δ : δ₁ ≤ δ := min_le_left _ _
  have hδ₁_le_q : δ₁ ≤ 1 / 4 := min_le_right _ _
  let ε : ℝ := 1 / 2 - δ₁ / 2
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have hε_half : ε < 1 / 2 := by dsimp [ε]; linarith
  have h1m2ε : 1 - 2 * ε = δ₁ := by dsimp [ε]; ring
  let s : ℕ → ℕ := fun M ↦ Nat.ceil ((M : ℝ) ^ (1 / β)) - 1
  have hs_char : ∀ M : ℕ, 1 ≤ M → ∀ k : ℕ, (M : ℤ) ≤ a k ↔ s M ≤ k := by
    intro M hM k
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hceil_pos : 1 ≤ Nat.ceil ((M : ℝ) ^ (1 / β)) :=
      Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hM_pos _)
    dsimp [a, s]; rw [floorRpowSeq_def]
    rw [Int.le_floor, Int.cast_natCast]
    constructor
    · intro hMk
      have h1 : (M : ℝ) ^ (1 / β) ≤ (((k + 1 : ℕ) : ℝ) ^ β) ^ (1 / β) :=
        Real.rpow_le_rpow hM_pos.le hMk (by positivity)
      rw [← Real.rpow_mul hk1_pos.le, mul_one_div_cancel hβ0.ne', Real.rpow_one] at h1
      have h2 : Nat.ceil ((M : ℝ) ^ (1 / β)) ≤ k + 1 := Nat.ceil_le.mpr h1
      omega
    · intro hsm
      have h2 : Nat.ceil ((M : ℝ) ^ (1 / β)) ≤ k + 1 := by omega
      have h1 : (M : ℝ) ^ (1 / β) ≤ ((k + 1 : ℕ) : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h2)
      have h3 : ((M : ℝ) ^ (1 / β)) ^ β ≤ ((k + 1 : ℕ) : ℝ) ^ β :=
        Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _) h1 hβ0.le
      rwa [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hβ0.ne', Real.rpow_one] at h3
  have hs_mono : Monotone s := by
    intro m₁ m₂ hm
    dsimp [s]
    have hpow : (m₁ : ℝ) ^ (1 / β) ≤ (m₂ : ℝ) ^ (1 / β) :=
      Real.rpow_le_rpow (Nat.cast_nonneg m₁) (Nat.cast_le.mpr hm) (by positivity)
    exact Nat.sub_le_sub_right (Nat.ceil_mono hpow) 1
  let F_M : ℕ → Set Ω := fun M ↦
    {ω | ∃ n ∈ Finset.Ico (s M) (s (M + 1)), |aWalk aR X n ω| ≤ (M : ℝ) ^ (1 / 2 - δ₁)}
  let M₀ : ℕ := max 18 (Nat.ceil ((N₀ + 2 : ℝ) ^ β) + 1)
  have hX_pm : ∀ᵐ ω ∂P, ∀ k : ℕ, X k ω = 1 ∨ X k ω = -1 :=
    ae_all_iff.mpr fun k ↦ IsRademacherSeq.ae_eq_one_or_neg_one hX k
  have h_summable_FM : Summable fun M : ℕ ↦ P.real (F_M M) := by
    rw [← summable_nat_add_iff M₀]
    let C_gap : ℝ := (1 / β) * (2 : ℝ) ^ (1 / β - 1) + 1
    let c_ah : ℝ := β / (16 * (2 : ℝ) ^ (1 / β - 1))
    have hc_ah_pos : 0 < c_ah := by dsimp [c_ah]; positivity
    let C_mod : ℝ := ν * 2 ^ (β + 1 / 2) * 13
    have h_dom : Summable fun j : ℕ ↦
        (6 * C_gap) * (((j + M₀ : ℕ) : ℝ) ^ (1 / β - 1 / 2 - δ₁) *
          Real.exp (-c_ah * ((j + M₀ : ℕ) : ℝ) ^ δ₁)) +
        (3 * C_mod) * (((j + M₀ : ℕ) : ℝ) ^ (-(1 + δ₁ / 2))) := by
      have h1 := (summable_rpow_mul_exp_neg_rpow (A := 1 / β - 1 / 2 - δ₁) hc_ah_pos
        hδ₁0 M₀ (by dsimp [M₀]; omega)).mul_left (6 * C_gap)
      have h2 : Summable fun j : ℕ ↦ (3 * C_mod) * (((j + M₀ : ℕ) : ℝ) ^ (-(1 + δ₁ / 2))) :=
        ((Real.summable_nat_rpow.mpr (by linarith : -(1 + δ₁ / 2) < -1)).comp_injective
          fun _ _ h ↦ by omega).mul_left (3 * C_mod)
      exact h1.add h2
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun j ↦ ?_) h_dom
    let M : ℕ := j + M₀
    have hM_ge18 : 18 ≤ M := le_trans (le_max_left _ _) (Nat.le_add_left M₀ j)
    have hM_N0 : Nat.ceil ((N₀ + 2 : ℝ) ^ β) + 1 ≤ M :=
      le_trans (le_max_right _ _) (Nat.le_add_left M₀ j)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    let B_M : ℕ := Nat.floor ((M : ℝ) ^ (1 / 2 - δ₁))
    let ZSet : Finset ℤ := Finset.Icc (-(B_M : ℤ)) (B_M : ℤ)
    let E_M : ℤ → Set Ω := fun z ↦
      {ω | ∃ n ∈ Finset.Ico (s M) (s (M + 1)), aWalk aR X n ω = (z : ℝ)}
    have hFM_ae_sub : ∀ᵐ ω ∂P, ω ∈ F_M M → ω ∈ ⋃ z ∈ ZSet, E_M z := by
      filter_upwards [hX_pm] with ω hpm hω
      obtain ⟨n, hn_mem, hn_le⟩ := hω
      let z_n : ℤ := ∑ k ∈ Finset.range n, a k * (if X k ω = 1 then (1 : ℤ) else -1)
      have hwalk_int : aWalk aR X n ω = (z_n : ℝ) := by
        dsimp [aWalk_def, aR, z_n]
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Int.cast_mul]
        rcases hpm k with h1 | hm1
        · simp [h1]
        · simp [hm1]; norm_num
      have hzn_le_BM : |z_n| ≤ (B_M : ℤ) := by
        have habs : ((|z_n| : ℤ) : ℝ) ≤ (M : ℝ) ^ (1 / 2 - δ₁) := by
          push_cast; rw [← hwalk_int]; exact hn_le
        have h_abs_eq : |z_n| = (z_n.natAbs : ℤ) := Int.abs_eq_natAbs z_n
        have hnat : z_n.natAbs ≤ B_M :=
          Nat.le_floor (by rw [← Int.cast_natCast, ← h_abs_eq]; exact habs)
        omega
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, ZSet, Finset.mem_Icc, E_M]
      exact ⟨z_n, abs_le.mp hzn_le_BM, n, hn_mem, hwalk_int⟩
    have h_each_z : ∀ z ∈ ZSet,
        P.real (E_M z) ≤
          (2 * C_gap) * ((M : ℝ) ^ (1 / β - 1) * Real.exp (-c_ah * (M : ℝ) ^ δ₁)) +
          C_mod * ((M : ℝ) ^ (-(1 + ε))) := by
      intro z hz
      simp only [ZSet, Finset.mem_Icc] at hz
      have hz_abs : (|z| : ℝ) ≤ (M : ℝ) ^ (1 / 2 - δ₁) := by
        have h1 : |z| ≤ (B_M : ℤ) := abs_le.mpr hz
        have h2 : ((|z| : ℤ) : ℝ) ≤ (B_M : ℝ) := by exact_mod_cast h1
        push_cast at h2
        exact le_trans h2 (Nat.floor_le (by positivity))
      have hQz : 2 * (|z| : ℝ) + 2 ≤ (M : ℝ) ^ (1 / (2 * β) + 1 - ε) := by
        have hM_18r : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 16 ≤ M by omega)
        have h4_le : (4 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
          have hsq : (4 : ℝ) ^ 2 ≤ (M : ℝ) := by linarith
          have h3 := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          rwa [← Real.rpow_natCast (4 : ℝ) 2, ← Real.rpow_mul (by norm_num),
            show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h3
        have hexp_gap : (1 / 2 : ℝ) ≤ (1 / (2 * β) + 1 - ε) - (1 / 2 - δ₁) := by
          have h2β : (1 / 2 : ℝ) ≤ 1 / (2 * β) := by
            have := one_lt_one_div hβ0 hβ1
            have : 1 / (2 * β) = (1 / β) / 2 := by ring
            linarith
          dsimp [ε]; linarith
        have hgap_pow : (4 : ℝ) ≤ (M : ℝ) ^ ((1 / (2 * β) + 1 - ε) - (1 / 2 - δ₁)) :=
          le_trans h4_le (Real.rpow_le_rpow_of_exponent_le hM_ge1 hexp_gap)
        have h1_le_mp : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 2 - δ₁) :=
          Real.one_le_rpow hM_ge1 (by linarith)
        have hmul_pow : (M : ℝ) ^ (1 / (2 * β) + 1 - ε) =
            (M : ℝ) ^ ((1 / (2 * β) + 1 - ε) - (1 / 2 - δ₁)) * (M : ℝ) ^ (1 / 2 - δ₁) := by
          rw [← Real.rpow_add hM_pos]; congr 1; ring
        nlinarith
      have hres := prob_floor_rpow_block_hit_le hX hβ0 hβ1 hν_pos hprop3 hε0 hε_half
        z (by omega) hM_N0 hQz
      rw [h1m2ε] at hres
      exact hres
    have hcard_le : (ZSet.card : ℝ) ≤ 3 * (M : ℝ) ^ (1 / 2 - δ₁) := by
      have hcard : ZSet.card = 2 * B_M + 1 := by
        dsimp [ZSet]; rw [Int.card_Icc]; omega
      rw [hcard]
      have h1_le_mp : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 2 - δ₁) :=
        Real.one_le_rpow hM_ge1 (by linarith)
      have hBM_le : (B_M : ℝ) ≤ (M : ℝ) ^ (1 / 2 - δ₁) := Nat.floor_le (by positivity)
      push_cast; linarith
    have hFM_le_union : P.real (F_M M) ≤ P.real (⋃ z ∈ ZSet, E_M z) :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hFM_ae_sub)
    calc P.real (F_M M)
        ≤ P.real (⋃ z ∈ ZSet, E_M z) := hFM_le_union
      _ ≤ ∑ z ∈ ZSet, P.real (E_M z) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ ZSet,
            ((2 * C_gap) * ((M : ℝ) ^ (1 / β - 1) * Real.exp (-c_ah * (M : ℝ) ^ δ₁)) +
              C_mod * ((M : ℝ) ^ (-(1 + ε)))) := Finset.sum_le_sum h_each_z
      _ = (ZSet.card : ℝ) *
            ((2 * C_gap) * ((M : ℝ) ^ (1 / β - 1) * Real.exp (-c_ah * (M : ℝ) ^ δ₁)) +
              C_mod * ((M : ℝ) ^ (-(1 + ε)))) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_add]
      _ ≤ (3 * (M : ℝ) ^ (1 / 2 - δ₁)) *
            ((2 * C_gap) * ((M : ℝ) ^ (1 / β - 1) * Real.exp (-c_ah * (M : ℝ) ^ δ₁)) +
              C_mod * ((M : ℝ) ^ (-(1 + ε)))) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (6 * C_gap) *
            (((M : ℝ) ^ (1 / 2 - δ₁) * (M : ℝ) ^ (1 / β - 1)) * Real.exp (-c_ah * (M : ℝ) ^ δ₁)) +
          (3 * C_mod) * ((M : ℝ) ^ (1 / 2 - δ₁) * (M : ℝ) ^ (-(1 + ε))) := by ring
      _ = (6 * C_gap) * ((M : ℝ) ^ (1 / β - 1 / 2 - δ₁) * Real.exp (-c_ah * (M : ℝ) ^ δ₁)) +
          (3 * C_mod) * ((M : ℝ) ^ (-(1 + δ₁ / 2))) := by
          rw [← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]
          have he1 : 1 / 2 - δ₁ + (1 / β - 1) = 1 / β - 1 / 2 - δ₁ := by ring
          have he2 : 1 / 2 - δ₁ + -(1 + ε) = -(1 + δ₁ / 2) := by dsimp [ε]; ring
          rw [he1, he2]
  have h_lim0 := ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal h_summable_FM
  have h_ae_not_limsup : ∀ᵐ ω ∂P, ω ∉ Filter.limsup F_M atTop := by
    rw [ae_iff]; simp only [not_not]
    exact h_lim0
  filter_upwards [h_ae_not_limsup] with ω hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter] at hω
  simp only [iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hω
  obtain ⟨M₁, hM₁⟩ := hω
  have h_exp_pos : 0 < δ - β * δ₁ := by nlinarith
  let N_pow : ℕ := Nat.ceil ((2 : ℝ) ^ ((1 / 2 - δ₁) / (δ - β * δ₁))) + 1
  rw [Filter.eventually_atTop]
  refine ⟨max (max (s M₁) 1) N_pow, fun n hn ↦ ?_⟩
  have hn_sM1 : s M₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_ge1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_Npow : N_pow ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge1
  have hn_ge1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
  let M_n : ℕ := Int.toNat (a n)
  have han_pos : 1 ≤ a n := one_le_floorRpowSeq hβ0.le n
  have hMn_cast : (M_n : ℤ) = a n := Int.toNat_of_nonneg (by omega)
  have hMn_ge1 : 1 ≤ M_n := by exact_mod_cast (hMn_cast ▸ han_pos)
  have hMn_pos : (0 : ℝ) < (M_n : ℝ) := Nat.cast_pos.mpr hMn_ge1
  have hn_in_IM : n ∈ Finset.Ico (s M_n) (s (M_n + 1)) := by
    refine Finset.mem_Ico.mpr ⟨(hs_char M_n hMn_ge1 n).mp (by omega), ?_⟩
    by_contra hge
    have h1 : ((M_n + 1 : ℕ) : ℤ) ≤ a n := (hs_char (M_n + 1) (by omega) n).mpr (by omega)
    omega
  have hM1_le_Mn : M₁ ≤ M_n := by
    by_contra hlt
    have h1 : s (M_n + 1) ≤ s M₁ := hs_mono (by omega)
    have h2 := (Finset.mem_Ico.mp hn_in_IM).2
    omega
  have hMn_gt : (M_n : ℝ) ^ (1 / 2 - δ₁) < |aWalk aR X n ω| := by
    by_contra hle
    push Not at hle
    exact hM₁ M_n hM1_le_Mn ⟨n, hn_in_IM, hle⟩
  have hn_lt_pow : (n : ℝ) ≤ (2 * (M_n : ℝ)) ^ (1 / β) := by
    have h2 : n < Nat.ceil (((M_n + 1 : ℕ) : ℝ) ^ (1 / β)) - 1 := (Finset.mem_Ico.mp hn_in_IM).2
    have h3 : (n : ℝ) ≤ ((M_n + 1 : ℕ) : ℝ) ^ (1 / β) :=
      (Nat.lt_ceil.mp (by omega : n < Nat.ceil (((M_n + 1 : ℕ) : ℝ) ^ (1 / β)))).le
    have h4 : ((M_n + 1 : ℕ) : ℝ) ≤ 2 * (M_n : ℝ) := by
      have : (1 : ℝ) ≤ (M_n : ℝ) := by exact_mod_cast hMn_ge1
      push_cast; linarith
    exact le_trans h3 (Real.rpow_le_rpow (by positivity) h4 (by positivity))
  have hn_beta_le_Mn : (n : ℝ) ^ β / 2 ≤ (M_n : ℝ) := by
    have h1 := Real.rpow_le_rpow hn_pos.le hn_lt_pow hβ0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one] at h1
    linarith
  have h_const_le_n : (2 : ℝ) ^ (1 / 2 - δ₁) ≤ (n : ℝ) ^ (δ - β * δ₁) := by
    have h1 : (2 : ℝ) ^ ((1 / 2 - δ₁) / (δ - β * δ₁)) ≤ (n : ℝ) := by
      have hceil := Nat.le_ceil ((2 : ℝ) ^ ((1 / 2 - δ₁) / (δ - β * δ₁)))
      have hn_cast : (N_pow : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_Npow
      dsimp [N_pow] at hn_cast; push_cast at hn_cast; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 h_exp_pos.le
    rwa [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ h_exp_pos.ne'] at h2
  have h_rpow_le_Mn : (n : ℝ) ^ (β / 2 - δ) ≤ (M_n : ℝ) ^ (1 / 2 - δ₁) := by
    calc (n : ℝ) ^ (β / 2 - δ)
        ≤ ((n : ℝ) ^ (β / 2 - δ) * (n : ℝ) ^ (δ - β * δ₁)) / (2 : ℝ) ^ (1 / 2 - δ₁) := by
          rw [le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left h_const_le_n (by positivity)
      _ = (n : ℝ) ^ (β / 2 - β * δ₁) / (2 : ℝ) ^ (1 / 2 - δ₁) := by
          congr 1; rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ = ((n : ℝ) ^ β / 2) ^ (1 / 2 - δ₁) := by
          rw [div_rpow (by positivity) zero_le_two, ← Real.rpow_mul hn_pos.le]
          congr 2; ring
      _ ≤ (M_n : ℝ) ^ (1 / 2 - δ₁) :=
          Real.rpow_le_rpow (by positivity) hn_beta_le_Mn (by linarith)
  exact lt_of_le_of_lt h_rpow_le_Mn hMn_gt

end Papers.arxiv_2205_14996
