module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Long, Laurentiu Ploscaru, "A bipartite
   version of the Erd\H{o}s $-$ McKay conjecture", arXiv:2207.12874,
   https://arxiv.org/abs/2207.12874v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12874.Observations

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Density Control and Private Neighborhoods for Bipartite Ramsey Graphs

This module formalizes Section 2.1 ("Density control") of Eoin Long and Laurențiu Ploscaru
(`main.tex`, `arXiv:2207.12874v2`), proving all results under
standard Lean axioms:

- `density_lemma` (`\ref{density-lemma}`): any sufficiently large `C`-bipartite-Ramsey graph
  (`C > 1`) has edge density between `(16 * C)⁻¹` and `1 - (16 * C)⁻¹`, proved via oriented
  Kővári–Sós–Turán star-counting and convexity (`Real.pow_arith_mean_le_arith_mean_pow`).
- `increasing_set_corr` (`\ref{increasing-set-corr}`): any sufficiently large `C`-bipartite-Ramsey
  graph has at least `2 / 3` of its left vertices with degree between `(32 * C)⁻¹ |V₂|` and
  `(1 - (32 * C)⁻¹) |V₂|`.
- `private_ngh_lemma` (`\ref{private-ngh-lemma}`): any sufficiently large `C`-bipartite-Ramsey
  graph contains `L` vertices in `V₁` whose private neighborhoods in `V₂` and remaining common
  non-neighborhood in `V₂` each have size at least `(64 * C)⁻¹ ^ i * |V₂|`.

## Source correspondence

Corresponds to Section 2.1 of `main.tex` (`arXiv:2207.12874v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_12874

open Finset SimpleGraph

/-! ### 1. Density Lemma (`\ref{density-lemma}`) -/

section DensityLemma

private lemma mul_logb_two_le_sqrt {K x : ℝ} (hK : 0 < K) (hx : 1 ≤ x)
    (hbound : (4 * K / Real.log 2) ^ 4 ≤ x) :
    K * Real.logb 2 x ≤ x ^ ((1 : ℝ) / 2) := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4K_nonneg : 0 ≤ 4 * K / Real.log 2 := by positivity
  have hlog_lt : Real.log (x ^ ((1 : ℝ) / 4)) < x ^ ((1 : ℝ) / 4) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)).trans_lt (by linarith)
  have hlog_eq : Real.log x = 4 * Real.log (x ^ ((1 : ℝ) / 4)) := by
    rw [Real.log_rpow hx_pos]; ring
  have hlogb_lt : Real.logb 2 x < (4 / Real.log 2) * x ^ ((1 : ℝ) / 4) := by
    calc
      Real.logb 2 x = (4 / Real.log 2) * Real.log (x ^ ((1 : ℝ) / 4)) := by
        rw [Real.logb, hlog_eq]; ring
      _ < (4 / Real.log 2) * x ^ ((1 : ℝ) / 4) :=
        mul_lt_mul_of_pos_left hlog_lt (by positivity)
  have hrpow4 : 4 * K / Real.log 2 ≤ x ^ ((1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg h4K_nonneg 4) hbound
      (by positivity : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((4 * K / Real.log 2) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 4 * K / Real.log 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h4K_nonneg]
      norm_num
    rwa [h2] at h1
  have hmul : K * Real.logb 2 x < (4 * K / Real.log 2) * x ^ ((1 : ℝ) / 4) := by
    calc
      K * Real.logb 2 x < K * ((4 / Real.log 2) * x ^ ((1 : ℝ) / 4)) :=
        mul_lt_mul_of_pos_left hlogb_lt hK
      _ = (4 * K / Real.log 2) * x ^ ((1 : ℝ) / 4) := by ring
  calc
    K * Real.logb 2 x ≤ (4 * K / Real.log 2) * x ^ ((1 : ℝ) / 4) := hmul.le
    _ ≤ x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right hrpow4 (Real.rpow_nonneg hx_pos.le _)
    _ = x ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hx_pos]
      norm_num

private lemma two_rpow_neg_inv_four_mul_lt {C : ℝ} (hC : 1 < C) :
    (2 : ℝ) ^ (-(1 / (4 * C))) < 1 - (8 * C)⁻¹ := by
  set x : ℝ := (4 * C)⁻¹
  have hx_pos : 0 < x := by positivity
  have hx_lt : x < 1 / 4 := by
    dsimp [x]
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hexp_eq : (2 : ℝ) ^ (-x) = (Real.exp (x * Real.log 2))⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_neg, Real.exp_neg, mul_comm]
  have hadd_pos : 0 < 1 + x * Real.log 2 := by positivity
  have hinv_le : (Real.exp (x * Real.log 2))⁻¹ ≤ (1 + x * Real.log 2)⁻¹ := by
    have h := Real.add_one_le_exp (x * Real.log 2)
    have h' : 1 + x * Real.log 2 ≤ Real.exp (x * Real.log 2) := by linarith
    exact (inv_le_inv₀ (Real.exp_pos _) hadd_pos).mpr h'
  have hmul_gt : 1 < (1 - x / 2) * (1 + x * Real.log 2) := by
    have hcoef : (Real.log 2 / 2) * x < Real.log 2 - 1 / 2 := by
      have h1 : (Real.log 2 / 2) * x < (1 / 2 : ℝ) * (1 / 4) := by nlinarith
      linarith
    have hdiff : (1 - x / 2) * (1 + x * Real.log 2) - 1 =
        x * ((Real.log 2 - 1 / 2) - (Real.log 2 / 2) * x) := by ring
    nlinarith
  have hinv_lt : (1 + x * Real.log 2)⁻¹ < 1 - x / 2 := by
    rw [inv_lt_iff_one_lt_mul₀ hadd_pos]
    exact hmul_gt
  have hx2 : x / 2 = (8 * C)⁻¹ := by
    dsimp [x]
    field_simp
    ring
  have hx1 : -(1 / (4 * C)) = -x := by
    dsimp [x]
    rw [one_div]
  rw [hx1, hexp_eq, ← hx2]
  exact hinv_le.trans_lt hinv_lt

private lemma nat_pow_sub_pred_le_factorial_mul_choose {s : ℕ} (hs : 1 ≤ s) (d : ℕ) :
    (d - (s - 1)) ^ s ≤ s.factorial * d.choose s := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  calc
    (d - (s - 1)) ^ s = ∏ _i ∈ Finset.range s, (d - (s - 1)) := by simp
    _ ≤ ∏ i ∈ Finset.range s, (d - i) :=
      Finset.prod_le_prod fun i hi ↦ by
        have := Finset.mem_range.mp hi
        omega

private lemma sum_choose_bipDeg_right_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {t₁ t₂ : ℕ} (hfree : IsBipartiteHomoFree G t₁ t₂) :
    ∑ v : V₂, (bipDeg (bipartiteSwap G) Finset.univ v).choose t₁ ≤
      (t₂ - 1) * (Fintype.card V₁).choose t₁ := by
  classical
  have hnbr_eq : ∀ v : V₂,
      bipNbr (bipartiteSwap G) Finset.univ v =
        Finset.univ.filter fun u : V₁ ↦ G.Adj (Sum.inl u) (Sum.inr v) := by
    intro v
    ext u
    simp [SimpleGraph.adj_comm]
  have hcount :
      ∑ v : V₂, (bipDeg (bipartiteSwap G) Finset.univ v).choose t₁ =
        ∑ S ∈ (Finset.univ : Finset V₁).powersetCard t₁,
          #(Finset.univ.filter fun v : V₂ ↦ ∀ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)) := by
    have hrhs :
        ∑ S ∈ (Finset.univ : Finset V₁).powersetCard t₁,
            #(Finset.univ.filter fun v : V₂ ↦ ∀ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)) =
          ∑ v : V₂,
            #(((Finset.univ : Finset V₁).powersetCard t₁).filter
              fun S ↦ ∀ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)) := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hfilt :
        ((Finset.univ : Finset V₁).powersetCard t₁).filter
            (fun S ↦ ∀ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)) =
          (Finset.univ.filter fun u : V₁ ↦ G.Adj (Sum.inl u) (Sum.inr v)).powersetCard t₁ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rw [Finset.subset_iff]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hcard, hadj⟩ ↦ ⟨hadj, hcard⟩, fun ⟨hadj, hcard⟩ ↦ ⟨hcard, hadj⟩⟩
    rw [hfilt, Finset.card_powersetCard, bipDeg_def, hnbr_eq v]
  rw [hcount]
  have hterm : ∀ S ∈ (Finset.univ : Finset V₁).powersetCard t₁,
      #(Finset.univ.filter fun v : V₂ ↦ ∀ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)) ≤ t₂ - 1 := by
    intro S hS
    by_contra hlt
    have hge :
        t₂ ≤ #(Finset.univ.filter fun v : V₂ ↦ ∀ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v)) := by
      omega
    obtain ⟨A₂, hA₂sub, hA₂card⟩ := Finset.exists_subset_card_eq hge
    rw [isBipartiteHomoFree_def] at hfree
    exact hfree.1 ⟨S, A₂, (Finset.mem_powersetCard.mp hS).2, hA₂card,
      fun u hu v hv ↦ (Finset.mem_filter.mp (hA₂sub hv)).2 u hu⟩
  calc
    ∑ S ∈ (Finset.univ : Finset V₁).powersetCard t₁,
        #(Finset.univ.filter fun v : V₂ ↦ ∀ u ∈ S, G.Adj (Sum.inl u) (Sum.inr v))
      ≤ ∑ _S ∈ (Finset.univ : Finset V₁).powersetCard t₁, (t₂ - 1) := Finset.sum_le_sum hterm
    _ = (t₂ - 1) * (Fintype.card V₁).choose t₁ := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, mul_comm]

private noncomputable def densityThreshold (C : ℝ) : ℕ :=
  max 2 ⌈(128 * C ^ 2 / Real.log 2) ^ 4⌉₊

private lemma density_upper_of_card_le {C : ℝ} (hC : 1 < C)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    (hG_ram : IsBipartiteRamsey G C)
    (hV₁ : densityThreshold C ≤ Fintype.card V₁)
    (hV₂ : densityThreshold C ≤ Fintype.card V₂)
    (hV₁₂ : Fintype.card V₁ ≤ Fintype.card V₂) :
    bipartiteEdgeDensity G Finset.univ Finset.univ ≤ 1 - (16 * C)⁻¹ := by
  rw [densityThreshold] at hV₁ hV₂
  set m : ℕ := Fintype.card V₁
  set n : ℕ := Fintype.card V₂
  set ε : ℝ := (16 * C)⁻¹
  have hm2 : 2 ≤ m := (le_max_left 2 _).trans hV₁
  have hn2 : 2 ≤ n := hm2.trans hV₁₂
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_m_ge : 1 ≤ Real.logb 2 (m : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hm2)
  have hlog_n_ge : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hn2)
  have hlog_mn : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two hm_pos (by exact_mod_cast hV₁₂)
  set t₁ : ℕ := ⌈C * Real.logb 2 (m : ℝ)⌉₊
  set t₂ : ℕ := ⌈C * Real.logb 2 (n : ℝ)⌉₊
  have ht₁_ge : 2 ≤ t₁ := by
    by_contra hlt
    have hle : (t₁ : ℝ) ≤ 1 := by exact_mod_cast (by omega : t₁ ≤ 1)
    have h1 : C * Real.logb 2 (m : ℝ) ≤ (t₁ : ℝ) := Nat.le_ceil _
    nlinarith
  have ht₂_ge : 2 ≤ t₂ := by
    by_contra hlt
    have hle : (t₂ : ℝ) ≤ 1 := by exact_mod_cast (by omega : t₂ ≤ 1)
    have h1 : C * Real.logb 2 (n : ℝ) ≤ (t₂ : ℝ) := Nat.le_ceil _
    nlinarith
  have ht₁_pos : 0 < t₁ := by omega
  have ht₁_cast_pos : (0 : ℝ) < (t₁ : ℝ) := Nat.cast_pos.mpr ht₁_pos
  have ht₁_lt_two_mul : (t₁ : ℝ) < 2 * C * Real.logb 2 (m : ℝ) := by
    have hceil : (t₁ : ℝ) < C * Real.logb 2 (m : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) < C * Real.logb 2 (m : ℝ) := by nlinarith
    linarith
  have ht₁_le_two_n : (t₁ : ℝ) ≤ 2 * C * Real.logb 2 (n : ℝ) :=
    ht₁_lt_two_mul.le.trans (mul_le_mul_of_nonneg_left hlog_mn (by positivity))
  have hm_bound : (4 * (32 * C ^ 2) / Real.log 2) ^ 4 ≤ (m : ℝ) := by
    have hceil : (128 * C ^ 2 / Real.log 2) ^ 4 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hV₁)
    simpa [show 4 * (32 * C ^ 2) = 128 * C ^ 2 by ring] using hceil
  have h32m : 32 * C ^ 2 * Real.logb 2 (m : ℝ) ≤ (m : ℝ) := by
    have hsqrt := mul_logb_two_le_sqrt (by positivity : 0 < 32 * C ^ 2) hm_ge1 hm_bound
    have hrpow : (m : ℝ) ^ ((1 : ℝ) / 2) ≤ (m : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
    simpa using hsqrt.trans hrpow
  have ht₁_le_eps_m : (t₁ : ℝ) ≤ ε * (m : ℝ) := by
    have h16 : (16 * C) * (t₁ : ℝ) ≤ (m : ℝ) := by
      calc
        (16 * C) * (t₁ : ℝ) ≤ (16 * C) * (2 * C * Real.logb 2 (m : ℝ)) :=
          mul_le_mul_of_nonneg_left ht₁_lt_two_mul.le (by positivity)
        _ = 32 * C ^ 2 * Real.logb 2 (m : ℝ) := by ring
        _ ≤ (m : ℝ) := h32m
    dsimp [ε]
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hn_bound : (4 * C / Real.log 2) ^ 4 ≤ (n : ℝ) := by
    have hceil : (128 * C ^ 2 / Real.log 2) ^ 4 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hV₂)
    have hle : 4 * C / Real.log 2 ≤ 128 * C ^ 2 / Real.log 2 := by
      rw [div_le_div_iff_of_pos_right hlog2_pos]
      nlinarith
    exact (pow_le_pow_left₀ (by positivity) hle 4).trans hceil
  have ht₂_sub_le : (t₂ : ℝ) - 1 < (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hceil : (t₂ : ℝ) < C * Real.logb 2 (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hsqrt := mul_logb_two_le_sqrt (by positivity : 0 < C) hn_ge1 hn_bound
    linarith
  have hfree : IsBipartiteHomoFree G t₁ t₂ :=
    hG_ram t₁ t₂ (by omega) (by omega) (Nat.le_ceil _) (Nat.le_ceil _)
  by_contra hdens
  push Not at hdens
  set e : ℕ := bipartiteEdgeCount G Finset.univ Finset.univ
  have he_gt : (1 - ε) * ((m : ℝ) * (n : ℝ)) < (e : ℝ) := by
    rw [bipartiteEdgeDensity_def] at hdens
    simpa [m, n, e] using (lt_div_iff₀ (mul_pos hm_pos hn_pos)).mp hdens
  let d : V₂ → ℕ := fun v ↦ bipDeg (bipartiteSwap G) Finset.univ v
  let g : V₂ → ℝ := fun v ↦ ((d v - (t₁ - 1) : ℕ) : ℝ)
  have hsum_deg : ∑ v : V₂, (d v : ℝ) = (e : ℝ) := by
    exact_mod_cast (bipartiteEdgeCount_eq_sum_bipDeg_right G Finset.univ Finset.univ).symm
  have hdeg_le : ∀ v : V₂, (d v : ℝ) ≤ g v + ((t₁ : ℝ) - 1) := fun v ↦ by
    have hnat : d v ≤ (d v - (t₁ - 1)) + (t₁ - 1) := by omega
    have hcast : (d v : ℝ) ≤ ((d v - (t₁ - 1) : ℕ) : ℝ) + ((t₁ - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega : 1 ≤ t₁), Nat.cast_one] at hcast
  have hsum_le : (e : ℝ) ≤ (∑ v : V₂, g v) + (n : ℝ) * ((t₁ : ℝ) - 1) := by
    rw [← hsum_deg]
    calc
      ∑ v : V₂, (d v : ℝ) ≤ ∑ v : V₂, (g v + ((t₁ : ℝ) - 1)) :=
        Finset.sum_le_sum fun v _ ↦ hdeg_le v
      _ = (∑ v : V₂, g v) + (n : ℝ) * ((t₁ : ℝ) - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h12eps_pos : 0 < 1 - 2 * ε := by
    have hlt : 2 * ε < 1 := by
      dsimp [ε]
      rw [show 2 * (16 * C)⁻¹ = (8 * C)⁻¹ by ring, inv_lt_one_iff₀]
      right; linarith
    linarith
  have hmean_ge : (1 - 2 * ε) * (m : ℝ) ≤ ∑ v : V₂, (n : ℝ)⁻¹ * g v := by
    rw [← Finset.mul_sum]
    have hnt : (n : ℝ) * ((t₁ : ℝ) - 1) ≤ (n : ℝ) * (ε * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
    have hsum_g : (n : ℝ) * ((1 - 2 * ε) * (m : ℝ)) ≤ ∑ v : V₂, g v := by
      nlinarith
    calc
      (1 - 2 * ε) * (m : ℝ) = (n : ℝ)⁻¹ * ((n : ℝ) * ((1 - 2 * ε) * (m : ℝ))) := by field_simp
      _ ≤ (n : ℝ)⁻¹ * ∑ v : V₂, g v := mul_le_mul_of_nonneg_left hsum_g (by positivity)
  have hjensen :
      (∑ v : V₂, (n : ℝ)⁻¹ * g v) ^ t₁ ≤ ∑ v : V₂, (n : ℝ)⁻¹ * (g v) ^ t₁ :=
    Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ ↦ (n : ℝ)⁻¹) g
      (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
      (fun _ _ ↦ Nat.cast_nonneg _) t₁
  have hlower_pow : (n : ℝ) * ((1 - 2 * ε) * (m : ℝ)) ^ t₁ ≤ ∑ v : V₂, (g v) ^ t₁ := by
    have hpow : ((1 - 2 * ε) * (m : ℝ)) ^ t₁ ≤ (n : ℝ)⁻¹ * ∑ v : V₂, (g v) ^ t₁ := by
      rw [Finset.mul_sum]
      exact (pow_le_pow_left₀ (by positivity) hmean_ge t₁).trans hjensen
    calc
      (n : ℝ) * ((1 - 2 * ε) * (m : ℝ)) ^ t₁ ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ v : V₂, (g v) ^ t₁) :=
        mul_le_mul_of_nonneg_left hpow hn_pos.le
      _ = ∑ v : V₂, (g v) ^ t₁ := by field_simp
  have hupper_pow : ∑ v : V₂, (g v) ^ t₁ ≤ ((t₂ : ℝ) - 1) * (m : ℝ) ^ t₁ := by
    have hterm : ∀ v : V₂, (g v) ^ t₁ ≤ (t₁.factorial : ℝ) * ((d v).choose t₁ : ℝ) := fun v ↦ by
      dsimp [g]
      exact_mod_cast nat_pow_sub_pred_le_factorial_mul_choose (by omega : 1 ≤ t₁) (d v)
    have hchoose :
        ∑ v : V₂, ((d v).choose t₁ : ℝ) ≤ ((t₂ : ℝ) - 1) * (m.choose t₁ : ℝ) := by
      have hcast :
          ∑ v : V₂, ((d v).choose t₁ : ℝ) ≤ ((t₂ - 1 : ℕ) : ℝ) * (m.choose t₁ : ℝ) := by
        exact_mod_cast sum_choose_bipDeg_right_le hfree
      rwa [Nat.cast_sub (by omega : 1 ≤ t₂), Nat.cast_one] at hcast
    have hdesc : (t₁.factorial : ℝ) * (m.choose t₁ : ℝ) ≤ (m : ℝ) ^ t₁ := by
      have hnat : t₁.factorial * m.choose t₁ ≤ m ^ t₁ := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow m t₁
      exact_mod_cast hnat
    have ht₂_nonneg : (0 : ℝ) ≤ (t₂ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast ht₂_ge
      linarith
    calc
      ∑ v : V₂, (g v) ^ t₁ ≤ ∑ v : V₂, (t₁.factorial : ℝ) * ((d v).choose t₁ : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ hterm v
      _ = (t₁.factorial : ℝ) * ∑ v : V₂, ((d v).choose t₁ : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ (t₁.factorial : ℝ) * (((t₂ : ℝ) - 1) * (m.choose t₁ : ℝ)) := by gcongr
      _ = ((t₂ : ℝ) - 1) * ((t₁.factorial : ℝ) * (m.choose t₁ : ℝ)) := by ring
      _ ≤ ((t₂ : ℝ) - 1) * (m : ℝ) ^ t₁ := by gcongr
  have hm_pow_pos : 0 < (m : ℝ) ^ t₁ := pow_pos hm_pos t₁
  have hdiv_pow : (1 - 2 * ε) ^ t₁ ≤ ((t₂ : ℝ) - 1) / (n : ℝ) := by
    have hmul_le : (n : ℝ) * (1 - 2 * ε) ^ t₁ * (m : ℝ) ^ t₁ ≤ ((t₂ : ℝ) - 1) * (m : ℝ) ^ t₁ := by
      calc
        (n : ℝ) * (1 - 2 * ε) ^ t₁ * (m : ℝ) ^ t₁ = (n : ℝ) * ((1 - 2 * ε) * (m : ℝ)) ^ t₁ := by
          rw [mul_pow]; ring
        _ ≤ ∑ v : V₂, (g v) ^ t₁ := hlower_pow
        _ ≤ ((t₂ : ℝ) - 1) * (m : ℝ) ^ t₁ := hupper_pow
    have hle1 : (n : ℝ) * (1 - 2 * ε) ^ t₁ ≤ (t₂ : ℝ) - 1 :=
      le_of_mul_le_mul_right hmul_le hm_pow_pos
    exact (le_div_iff₀' hn_pos).mpr hle1
  have ht₂_sub_pos : 0 < (t₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast ht₂_ge
    linarith
  have hrhs_le_rpow : ((t₂ : ℝ) - 1) / (n : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) := by
    have hdiv : ((t₂ : ℝ) - 1) / (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) :=
      div_le_div_of_nonneg_right ht₂_sub_le.le hn_pos.le
    have heq : (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) = (n : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
      norm_num
    rwa [heq] at hdiv
  have hroot_le : 1 - 2 * ε ≤ ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ ((1 : ℝ) / (t₁ : ℝ)) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg h12eps_pos.le t₁) (hdiv_pow.trans hrhs_le_rpow)
      (by positivity : (0 : ℝ) ≤ 1 / (t₁ : ℝ))
    have h2 : ((1 - 2 * ε) ^ t₁) ^ ((1 : ℝ) / (t₁ : ℝ)) = 1 - 2 * ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h12eps_pos.le, mul_one_div_cancel ht₁_cast_pos.ne',
        Real.rpow_one]
    rwa [h2] at h1
  have hn_logb : (n : ℝ) = (2 : ℝ) ^ Real.logb 2 (n : ℝ) :=
    (Real.rpow_logb zero_lt_two (by norm_num) hn_pos).symm
  have hexp_le : -(Real.logb 2 (n : ℝ) / (2 * (t₁ : ℝ))) ≤ -(1 / (4 * C)) := by
    have hpos_div : 1 / (4 * C) ≤ Real.logb 2 (n : ℝ) / (2 * (t₁ : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hrpow_two_le :
      ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ ((1 : ℝ) / (t₁ : ℝ)) ≤ (2 : ℝ) ^ (-(1 / (4 * C))) := by
    conv_lhs => rw [hn_logb]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have heq : Real.logb 2 (n : ℝ) * (-(1 : ℝ) / 2) * ((1 : ℝ) / (t₁ : ℝ)) =
        -(Real.logb 2 (n : ℝ) / (2 * (t₁ : ℝ))) := by ring
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hcontra : 1 - 2 * ε < 1 - (8 * C)⁻¹ :=
    hroot_le.trans_lt (hrpow_two_le.trans_lt (two_rpow_neg_inv_four_mul_lt hC))
  have h2eps : 2 * ε = (8 * C)⁻¹ := by
    dsimp [ε]
    field_simp
    ring
  linarith

private lemma density_upper {C : ℝ} (hC : 1 < C)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    (hG_ram : IsBipartiteRamsey G C)
    (hV₁ : densityThreshold C ≤ Fintype.card V₁)
    (hV₂ : densityThreshold C ≤ Fintype.card V₂) :
    bipartiteEdgeDensity G Finset.univ Finset.univ ≤ 1 - (16 * C)⁻¹ := by
  rcases le_total (Fintype.card V₁) (Fintype.card V₂) with hle | hle
  · exact density_upper_of_card_le hC G hG_ram hV₁ hV₂ hle
  · rw [← bipartiteEdgeDensity_bipartiteSwap G Finset.univ Finset.univ]
    exact density_upper_of_card_le hC (bipartiteSwap G) hG_ram.bipartiteSwap hV₂ hV₁ hle

/-- **Density Lemma** (`\ref{density-lemma}`): for every `C > 1`, there exists `n_C` such that any
`C`-bipartite-Ramsey graph `G` with `|V₁|, |V₂| ≥ n_C` has edge density between `(16 * C)⁻¹` and
`1 - (16 * C)⁻¹`. -/
theorem density_lemma {C : ℝ} (hC : 1 < C) :
    ∃ n_C : ℕ, ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)),
      G ≤ completeBipartiteGraph V₁ V₂ → IsBipartiteRamsey G C →
      n_C ≤ Fintype.card V₁ → n_C ≤ Fintype.card V₂ →
      (16 * C)⁻¹ ≤ bipartiteEdgeDensity G Finset.univ Finset.univ ∧
        bipartiteEdgeDensity G Finset.univ Finset.univ ≤ 1 - (16 * C)⁻¹ := by
  refine ⟨densityThreshold C, fun {V₁ V₂} _ _ G _ hG_ram hV₁ hV₂ ↦ ?_⟩
  have hnC_pos : 1 ≤ densityThreshold C := by
    rw [densityThreshold]
    exact le_trans (by norm_num) (le_max_left 2 _)
  have hne₁ : (Finset.univ : Finset V₁).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; have := hnC_pos.trans hV₁; omega)
  have hne₂ : (Finset.univ : Finset V₂).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; have := hnC_pos.trans hV₂; omega)
  have hcomp := density_upper hC (bipartiteCompl G) hG_ram.bipartiteCompl hV₁ hV₂
  rw [bipartiteEdgeDensity_bipartiteCompl G hne₁ hne₂] at hcomp
  exact ⟨by linarith, density_upper hC G hG_ram hV₁ hV₂⟩

end DensityLemma

/-! ### 2. Degree-Bounded Large Subset (`\ref{increasing-set-corr}`) -/

section IncreasingSetCorr

private lemma bipartiteEdgeDensity_lt_of_forall_bipDeg_lt {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) {U : Finset V₁} (hU : U.Nonempty) (hV₂ : 1 ≤ Fintype.card V₂)
    {δ : ℝ} (hdeg : ∀ u ∈ U, (bipDeg G Finset.univ u : ℝ) < δ * (Fintype.card V₂ : ℝ)) :
    bipartiteEdgeDensity G U Finset.univ < δ := by
  have hsum_lt :
      (bipartiteEdgeCount G U Finset.univ : ℝ) <
        (U.card : ℝ) * (δ * (Fintype.card V₂ : ℝ)) := by
    rw [bipartiteEdgeCount_eq_sum_bipDeg, Nat.cast_sum]
    calc
      ∑ u ∈ U, (bipDeg G Finset.univ u : ℝ)
        < ∑ _u ∈ U, δ * (Fintype.card V₂ : ℝ) := Finset.sum_lt_sum_of_nonempty hU hdeg
      _ = (U.card : ℝ) * (δ * (Fintype.card V₂ : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hden_pos : (0 : ℝ) < (U.card : ℝ) * (Fintype.card V₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hU.card_pos) (Nat.cast_pos.mpr hV₂)
  rw [bipartiteEdgeDensity_def]
  simpa [Finset.card_univ] using (div_lt_iff₀ hden_pos).mpr (by linarith)

/-- **Increasing Set Corollary** (`\ref{increasing-set-corr}`): for every `C > 1`, there exists
`n_C` such that any `C`-bipartite-Ramsey graph `G` with `|V₁|, |V₂| ≥ n_C` has a subset
`S ⊆ V₁` of size at least `(2 / 3) |V₁|` whose vertices all have degree between `(32 * C)⁻¹ |V₂|`
and `(1 - (32 * C)⁻¹) |V₂|`. -/
theorem increasing_set_corr {C : ℝ} (hC : 1 < C) :
    ∃ n_C : ℕ, ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)),
      G ≤ completeBipartiteGraph V₁ V₂ → IsBipartiteRamsey G C →
      n_C ≤ Fintype.card V₁ → n_C ≤ Fintype.card V₂ →
      ∃ S : Finset V₁, (2 / 3 : ℝ) * (Fintype.card V₁ : ℝ) ≤ (S.card : ℝ) ∧
        ∀ u ∈ S, (32 * C)⁻¹ * (Fintype.card V₂ : ℝ) ≤ (bipDeg G Finset.univ u : ℝ) ∧
          (bipDeg G Finset.univ u : ℝ) ≤ (1 - (32 * C)⁻¹) * (Fintype.card V₂ : ℝ) := by
  classical
  obtain ⟨n₂, hdens⟩ := density_lemma (show 1 < 2 * C by linarith)
  refine ⟨max 36 (6 * n₂), fun {V₁ V₂} _ _ G hG_le hG_ram hV₁ hV₂ ↦ ?_⟩
  have hV₁_36 : 36 ≤ Fintype.card V₁ := (le_max_left _ _).trans hV₁
  have hV₁_n₂ : 6 * n₂ ≤ Fintype.card V₁ := (le_max_right _ _).trans hV₁
  have hV₂_36 : 36 ≤ Fintype.card V₂ := (le_max_left _ _).trans hV₂
  have hV₂_n₂ : n₂ ≤ Fintype.card V₂ :=
    (Nat.le_mul_of_pos_left n₂ (by norm_num : 0 < 6)).trans ((le_max_right _ _).trans hV₂)
  have hV₂_1 : 1 ≤ Fintype.card V₂ := by omega
  have hbranch : ∀ (G' : SimpleGraph (V₁ ⊕ V₂)),
      G' ≤ completeBipartiteGraph V₁ V₂ → IsBipartiteRamsey G' C →
      ∀ U : Finset V₁, (Fintype.card V₁ : ℝ) ≤ 6 * (U.card : ℝ) →
      (∀ u ∈ U, (bipDeg G' Finset.univ u : ℝ) < (32 * C)⁻¹ * (Fintype.card V₂ : ℝ)) →
      False := by
    intro G' hG'_le hG'_ram U hU_card hU_deg
    have hU_nonempty : U.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hU_card
      have : (36 : ℝ) ≤ (Fintype.card V₁ : ℝ) := by exact_mod_cast hV₁_36
      linarith
    have hU_n₂ : n₂ ≤ Fintype.card U := by
      rw [Fintype.card_coe]
      have hnat : Fintype.card V₁ ≤ 6 * U.card := by exact_mod_cast hU_card
      omega
    have hV₂_card : n₂ ≤ Fintype.card (Finset.univ : Finset V₂) := by simpa using hV₂_n₂
    have hV₁_sq : (6 : ℝ) ^ 2 ≤ (Fintype.card V₁ : ℝ) := by
      have : (36 : ℝ) ≤ (Fintype.card V₁ : ℝ) := by exact_mod_cast hV₁_36
      linarith
    have hV₂_sq : (1 : ℝ) ^ 2 ≤ (Fintype.card V₂ : ℝ) := by
      have : (1 : ℝ) ≤ (Fintype.card V₂ : ℝ) := by exact_mod_cast hV₂_1
      linarith
    have hV₂_univ : (Fintype.card V₂ : ℝ) ≤ (1 : ℝ) * ((Finset.univ : Finset V₂).card : ℝ) := by
      simp
    have hG'_ind_ram : IsBipartiteRamsey (bipartiteInduce G' U Finset.univ) (2 * C) :=
      hG'_ram.bipartiteInduce_of_card_le (by linarith) (by norm_num) (by norm_num)
        hV₁_sq hV₂_sq hU_card hV₂_univ
    have hG'_dens := (hdens (bipartiteInduce G' U Finset.univ)
      (bipartiteInduce_le_completeBipartiteGraph hG'_le U Finset.univ)
      hG'_ind_ram hU_n₂ hV₂_card).1
    rw [bipartiteEdgeDensity_bipartiteInduce_univ,
      show (16 * (2 * C))⁻¹ = (32 * C)⁻¹ by ring] at hG'_dens
    have hdens_lt :=
      bipartiteEdgeDensity_lt_of_forall_bipDeg_lt G' hU_nonempty hV₂_1 hU_deg
    linarith
  let S : Finset V₁ := Finset.univ.filter fun u : V₁ ↦
    (32 * C)⁻¹ * (Fintype.card V₂ : ℝ) ≤ (bipDeg G Finset.univ u : ℝ) ∧
      (bipDeg G Finset.univ u : ℝ) ≤ (1 - (32 * C)⁻¹) * (Fintype.card V₂ : ℝ)
  refine ⟨S, ?_, fun u hu ↦ (Finset.mem_filter.mp hu).2⟩
  by_contra hS_lt
  push Not at hS_lt
  let L : Finset V₁ := Finset.univ.filter fun u : V₁ ↦
    (bipDeg G Finset.univ u : ℝ) < (32 * C)⁻¹ * (Fintype.card V₂ : ℝ)
  let H : Finset V₁ := Finset.univ.filter fun u : V₁ ↦
    (1 - (32 * C)⁻¹) * (Fintype.card V₂ : ℝ) < (bipDeg G Finset.univ u : ℝ)
  have hcover : (Finset.univ : Finset V₁) ⊆ S ∪ (L ∪ H) := by
    intro u _
    by_cases h1 : (bipDeg G Finset.univ u : ℝ) < (32 * C)⁻¹ * (Fintype.card V₂ : ℝ)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, h1⟩))
    · by_cases h2 : (1 - (32 * C)⁻¹) * (Fintype.card V₂ : ℝ) < (bipDeg G Finset.univ u : ℝ)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ u, h2⟩))
      · push Not at h1 h2
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1, h2⟩)
  have hcard_sum : Fintype.card V₁ ≤ S.card + L.card + H.card := by
    calc
      Fintype.card V₁ = (Finset.univ : Finset V₁).card := Finset.card_univ.symm
      _ ≤ (S ∪ (L ∪ H)).card := Finset.card_le_card hcover
      _ ≤ S.card + (L ∪ H).card := Finset.card_union_le _ _
      _ ≤ S.card + (L.card + H.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = S.card + L.card + H.card := by ring
  have hLH : (1 / 3 : ℝ) * (Fintype.card V₁ : ℝ) < (L.card : ℝ) + (H.card : ℝ) := by
    have hcast : (Fintype.card V₁ : ℝ) ≤ (S.card : ℝ) + (L.card : ℝ) + (H.card : ℝ) := by
      exact_mod_cast hcard_sum
    linarith
  rcases le_or_gt (L.card : ℝ) (H.card : ℝ) with hLH_cmp | hLH_cmp
  · have hH_card : (Fintype.card V₁ : ℝ) ≤ 6 * (H.card : ℝ) := by linarith
    refine hbranch (bipartiteCompl G) (bipartiteCompl_le G)
      hG_ram.bipartiteCompl H hH_card (fun u hu ↦ ?_)
    have hdeg_gt := (Finset.mem_filter.mp hu).2
    have hcomp : (bipDeg (bipartiteCompl G) Finset.univ u : ℝ) =
        (Fintype.card V₂ : ℝ) - (bipDeg G Finset.univ u : ℝ) := by
      rw [bipDeg_bipartiteCompl, Nat.cast_sub (by simpa using bipDeg_le_card G Finset.univ u),
        Finset.card_univ]
    linarith
  · have hL_card : (Fintype.card V₁ : ℝ) ≤ 6 * (L.card : ℝ) := by linarith
    exact hbranch G hG_le hG_ram L hL_card (fun u hu ↦ (Finset.mem_filter.mp hu).2)

end IncreasingSetCorr

/-! ### 3. Private Neighborhood Sequence (`\ref{private-ngh-lemma}`) -/

section PrivateNghLemma

/-- **Private Neighborhood Lemma** (`\ref{private-ngh-lemma}`): for every `C > 1` and `L : ℕ`,
there exists `n₀` such that any `C`-bipartite-Ramsey graph `G` with `|V₁|, |V₂| ≥ n₀` admits `L`
distinct vertices `u₀, ..., u_{L-1} ∈ V₁` whose private neighborhoods in `V₂` and remaining
common non-neighborhood in `V₂` at step `i` each have size at least `(64 * C)⁻¹ ^ (i + 1) |V₂|`.
-/
theorem private_ngh_lemma {C : ℝ} (hC : 1 < C) (L : ℕ) :
    ∃ n₀ : ℕ, ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
      (G : SimpleGraph (V₁ ⊕ V₂)),
      G ≤ completeBipartiteGraph V₁ V₂ → IsBipartiteRamsey G C →
      n₀ ≤ Fintype.card V₁ → n₀ ≤ Fintype.card V₂ →
      ∃ u : Fin L → V₁, Function.Injective u ∧ ∀ i : Fin L,
        let ε_i : ℝ := (64 * C)⁻¹ ^ (i.val + 1);
        ε_i * (Fintype.card V₂ : ℝ) ≤
          ((bipNbr G Finset.univ (u i) \
            (Finset.univ.filter (fun j : Fin L ↦ j < i)).biUnion
              (fun j ↦ bipNbr G Finset.univ (u j))).card : ℝ) ∧
        ε_i * (Fintype.card V₂ : ℝ) ≤
          ((Finset.univ \
            (Finset.univ.filter (fun j : Fin L ↦ j ≤ i)).biUnion
              (fun j ↦ bipNbr G Finset.univ (u j))).card : ℝ) := by
  induction L with
  | zero =>
    refine ⟨0, fun _ _ _ _ _ ↦ ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i⟩⟩
  | succ L ih =>
    obtain ⟨n₀, hn₀⟩ := ih
    obtain ⟨n₂, hcorr⟩ := increasing_set_corr (show 1 < 2 * C by linarith)
    let m₂ : ℕ := max n₂ 1
    let n₀_step : ℕ :=
      max (2 * (m₂ + L) + 4) (max ⌈(64 * C) ^ (2 * L)⌉₊ (⌈(64 * C) ^ L⌉₊ * m₂))
    refine ⟨max n₀ n₀_step, fun {V₁ V₂} _ _ _ G hG_le hG_ram hV₁ hV₂ ↦ ?_⟩
    have hn₀_V₁ : n₀ ≤ Fintype.card V₁ := (le_max_left _ _).trans hV₁
    have hn₀_V₂ : n₀ ≤ Fintype.card V₂ := (le_max_left _ _).trans hV₂
    have hstep_V₁ : n₀_step ≤ Fintype.card V₁ := (le_max_right _ _).trans hV₁
    have hstep_V₂ : n₀_step ≤ Fintype.card V₂ := (le_max_right _ _).trans hV₂
    obtain ⟨u, hu_inj, hu_spec⟩ := hn₀ G hG_le hG_ram hn₀_V₁ hn₀_V₂
    let _ := Classical.decEq V₁
    let S : Finset V₁ := Finset.univ \ (Finset.univ : Finset (Fin L)).image u
    let T : Finset V₂ :=
      Finset.univ \ (Finset.univ : Finset (Fin L)).biUnion (fun j ↦ bipNbr G Finset.univ (u j))
    have hS_sub : Fintype.card V₁ - L ≤ S.card := by
      have himg : ((Finset.univ : Finset (Fin L)).image u).card ≤ L := by
        simpa using Finset.card_image_le (f := u) (s := Finset.univ)
      have hcard : S.card + ((Finset.univ : Finset (Fin L)).image u).card = Fintype.card V₁ := by
        simpa [S] using Finset.card_sdiff_add_card_eq_card
          (Finset.subset_univ ((Finset.univ : Finset (Fin L)).image u))
      omega
    have hT_ge : (64 * C)⁻¹ ^ L * (Fintype.card V₂ : ℝ) ≤ (T.card : ℝ) := by
      cases L with
      | zero =>
        have hT_eq : T = Finset.univ := by ext v; simp [T]
        simp [hT_eq]
      | succ k =>
        have hspec_last := hu_spec (Fin.last k)
        have hfilt_univ :
            (Finset.univ.filter fun j : Fin (k + 1) ↦ j ≤ Fin.last k) = Finset.univ := by
          ext j; simp [Fin.le_last j]
        dsimp only at hspec_last
        rw [Fin.val_last, hfilt_univ] at hspec_last
        exact hspec_last.2
    have hV₁_ge_4 : (2 : ℝ) ^ 2 ≤ (Fintype.card V₁ : ℝ) := by
      exact_mod_cast (by omega : 4 ≤ 2 * (m₂ + L) + 4).trans ((le_max_left _ _).trans hstep_V₁)
    have hV₂_ge_pow : ((64 * C) ^ L) ^ 2 ≤ (Fintype.card V₂ : ℝ) := by
      have hceil : ⌈(64 * C) ^ (2 * L)⌉₊ ≤ Fintype.card V₂ :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hstep_V₂)
      have hr : (64 * C) ^ (2 * L) ≤ (Fintype.card V₂ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      simpa [← pow_mul, mul_comm] using hr
    have hS_double : (Fintype.card V₁ : ℝ) ≤ 2 * (S.card : ℝ) := by
      have h2L : 2 * L ≤ Fintype.card V₁ :=
        (by omega : 2 * L ≤ 2 * (m₂ + L) + 4).trans ((le_max_left _ _).trans hstep_V₁)
      exact_mod_cast (by omega : Fintype.card V₁ ≤ 2 * S.card)
    have hT_scale : (Fintype.card V₂ : ℝ) ≤ (64 * C) ^ L * (T.card : ℝ) := by
      calc
        (Fintype.card V₂ : ℝ) = (64 * C) ^ L * ((64 * C)⁻¹ ^ L * (Fintype.card V₂ : ℝ)) := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul]
        _ ≤ (64 * C) ^ L * (T.card : ℝ) := mul_le_mul_of_nonneg_left hT_ge (by positivity)
    have hS_m₂ : m₂ ≤ S.card := by
      have h1 : m₂ + L ≤ Fintype.card V₁ :=
        (by omega : m₂ + L ≤ 2 * (m₂ + L) + 4).trans ((le_max_left _ _).trans hstep_V₁)
      omega
    have hS_n₂ : n₂ ≤ Fintype.card S := by
      rw [Fintype.card_coe]; exact (le_max_left n₂ 1).trans hS_m₂
    have hS_pos : 1 ≤ Fintype.card S := by
      rw [Fintype.card_coe]; exact (le_max_right n₂ 1).trans hS_m₂
    have hT_n₂ : n₂ ≤ Fintype.card T := by
      rw [Fintype.card_coe]
      have hceil : ⌈(64 * C) ^ L⌉₊ * m₂ ≤ Fintype.card V₂ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hstep_V₂)
      have hprod : (64 * C) ^ L * (m₂ : ℝ) ≤ (Fintype.card V₂ : ℝ) := by
        have h2 : (⌈(64 * C) ^ L⌉₊ : ℝ) * (m₂ : ℝ) ≤ (Fintype.card V₂ : ℝ) := by
          exact_mod_cast hceil
        exact (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg m₂)).trans h2
      have hT_real : (m₂ : ℝ) ≤ (T.card : ℝ) := by
        calc
          (m₂ : ℝ) = (64 * C)⁻¹ ^ L * ((64 * C) ^ L * (m₂ : ℝ)) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul]
          _ ≤ (64 * C)⁻¹ ^ L * (Fintype.card V₂ : ℝ) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
          _ ≤ (T.card : ℝ) := hT_ge
      have hm₂_le_T : m₂ ≤ T.card := by exact_mod_cast hT_real
      exact (le_max_left n₂ 1).trans hm₂_le_T
    have hG'_ram : IsBipartiteRamsey (bipartiteInduce G S T) (2 * C) :=
      hG_ram.bipartiteInduce_of_card_le (by linarith) (by norm_num) (by positivity)
        hV₁_ge_4 hV₂_ge_pow hS_double hT_scale
    obtain ⟨W, hW_card, hW_deg⟩ := hcorr (bipartiteInduce G S T)
      (bipartiteInduce_le_completeBipartiteGraph hG_le S T) hG'_ram hS_n₂ hT_n₂
    have hW_ne : W.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, Finset.card_empty, Nat.cast_zero] at hW_card
      have hS_real : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hS_pos
      linarith
    obtain ⟨w, hwW⟩ := hW_ne
    have hw_deg := hW_deg w hwW
    rw [bipDeg_bipartiteInduce_univ, Fintype.card_coe,
      show 32 * (2 * C) = 64 * C by ring] at hw_deg
    let u_new : V₁ := w.1
    have hu_fresh : ∀ j : Fin L, u j ≠ u_new := by
      intro j hj
      have hwS : u_new ∈ S := w.2
      simp only [S, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and] at hwS
      exact hwS ⟨j, hj⟩
    let u' : Fin (L + 1) → V₁ := Fin.snoc u u_new
    refine ⟨u', ?_, ?_⟩
    · intro a b
      refine Fin.lastCases ?_ (fun i ↦ ?_) a <;>
        refine Fin.lastCases ?_ (fun j ↦ ?_) b <;> intro hab
      · rfl
      · simp only [u', Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact False.elim (hu_fresh j hab.symm)
      · simp only [u', Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact False.elim (hu_fresh i hab)
      · simp only [u', Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (hu_inj hab)
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hpriv_eq :
            bipNbr G Finset.univ (u' (Fin.last L)) \
              (Finset.univ.filter fun k : Fin (L + 1) ↦ k < Fin.last L).biUnion
                (fun k ↦ bipNbr G Finset.univ (u' k)) =
              bipNbr G T u_new := by
          ext v
          simp only [Finset.mem_sdiff, mem_bipNbr, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_filter, T, not_exists, not_and]
          have hlast : u' (Fin.last L) = u_new := by simp [u']
          rw [hlast]
          constructor
          · rintro ⟨hadj, hnot⟩
            refine ⟨fun k hv ↦ hnot k.castSucc (Fin.castSucc_lt_last k) ?_, hadj⟩
            dsimp [u']; rwa [Fin.snoc_castSucc]
          · rintro ⟨hnot, hadj⟩
            refine ⟨hadj, fun k hk hv ↦ ?_⟩
            revert hk hv
            refine Fin.lastCases (fun hlt _ ↦ absurd hlt (lt_irrefl _)) (fun k' _ hv ↦ ?_) k
            dsimp [u'] at hv; rw [Fin.snoc_castSucc] at hv
            exact hnot k' hv
        have hrem_eq :
            Finset.univ \
              (Finset.univ.filter fun k : Fin (L + 1) ↦ k ≤ Fin.last L).biUnion
                (fun k ↦ bipNbr G Finset.univ (u' k)) =
              T \ bipNbr G T u_new := by
          ext v
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_filter, Fin.le_last, T, mem_bipNbr, not_exists, not_and]
          have hlast : u' (Fin.last L) = u_new := by simp [u']
          constructor
          · intro hnot
            refine ⟨fun k hv ↦ hnot k.castSucc (by dsimp [u']; rwa [Fin.snoc_castSucc]), ?_⟩
            intro _ hadj; exact hnot (Fin.last L) (by rwa [hlast])
          · rintro ⟨hT, hnot⟩ k hadj
            revert hadj
            refine Fin.lastCases ?_ (fun k' hadj ↦ ?_) k
            · intro hadj; rw [hlast] at hadj; exact hnot hT hadj
            · dsimp [u'] at hadj; rw [Fin.snoc_castSucc] at hadj; exact hT k' hadj
        have hinv_nonneg : (0 : ℝ) ≤ (64 * C)⁻¹ := by positivity
        have hstep_pow :
            (64 * C)⁻¹ ^ (L + 1) * (Fintype.card V₂ : ℝ) ≤ (64 * C)⁻¹ * (T.card : ℝ) := by
          calc
            (64 * C)⁻¹ ^ (L + 1) * (Fintype.card V₂ : ℝ)
              = (64 * C)⁻¹ * ((64 * C)⁻¹ ^ L * (Fintype.card V₂ : ℝ)) := by
                rw [pow_succ', mul_assoc]
            _ ≤ (64 * C)⁻¹ * (T.card : ℝ) := mul_le_mul_of_nonneg_left hT_ge hinv_nonneg
        have hcard_rem : ((T \ bipNbr G T u_new).card : ℝ) =
            (T.card : ℝ) - (bipDeg G T u_new : ℝ) := by
          rw [Finset.card_sdiff_of_subset (bipNbr_subset G T u_new), ← bipDeg_def,
            Nat.cast_sub (bipDeg_le_card G T u_new)]
        dsimp only
        rw [Fin.val_last, hpriv_eq, hrem_eq, hcard_rem]
        exact ⟨hstep_pow.trans hw_deg.1, hstep_pow.trans (by linarith [hw_deg.2])⟩
      · have hfilt_lt :
            (Finset.univ.filter fun k : Fin (L + 1) ↦ k < j.castSucc).biUnion
                (fun k ↦ bipNbr G Finset.univ (u' k)) =
              (Finset.univ.filter fun k : Fin L ↦ k < j).biUnion
                (fun k ↦ bipNbr G Finset.univ (u k)) := by
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, hk, hv⟩
            revert hk hv
            refine Fin.lastCases (fun hlt _ ↦ absurd hlt (not_lt.mpr (Fin.le_last _)))
              (fun k' hk hv ↦ ⟨k', Fin.castSucc_lt_castSucc_iff.mp hk, ?_⟩) k
            dsimp [u'] at hv; rwa [Fin.snoc_castSucc] at hv
          · rintro ⟨k, hk, hv⟩
            refine ⟨k.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hk, ?_⟩
            dsimp [u']; rwa [Fin.snoc_castSucc]
        have hfilt_le :
            (Finset.univ.filter fun k : Fin (L + 1) ↦ k ≤ j.castSucc).biUnion
                (fun k ↦ bipNbr G Finset.univ (u' k)) =
              (Finset.univ.filter fun k : Fin L ↦ k ≤ j).biUnion
                (fun k ↦ bipNbr G Finset.univ (u k)) := by
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, hk, hv⟩
            revert hk hv
            refine Fin.lastCases (fun hle _ ↦ absurd (Fin.castSucc_lt_last j) (not_lt.mpr hle))
              (fun k' hk hv ↦ ⟨k', Fin.castSucc_le_castSucc_iff.mp hk, ?_⟩) k
            dsimp [u'] at hv; rwa [Fin.snoc_castSucc] at hv
          · rintro ⟨k, hk, hv⟩
            refine ⟨k.castSucc, Fin.castSucc_le_castSucc_iff.mpr hk, ?_⟩
            dsimp [u']; rwa [Fin.snoc_castSucc]
        dsimp only
        rw [Fin.val_castSucc, show u' j.castSucc = u j by simp [u'], hfilt_lt, hfilt_le]
        exact hu_spec j

end PrivateNghLemma

end Papers.arxiv_2207_12874
