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

public import Papers.arxiv_2207_12874.Neighborhoods

import Mathlib.Combinatorics.Pigeonhole

/-!
# Introductory Observations and Non-Vacuity Witness for Bipartite Ramsey Graphs

This module proves Observations 1 and 2 from Section 2 of Eoin Long and Laurențiu Ploscaru
(`main.tex`, `arXiv:2207.12874v2`) together with a concrete
non-vacuity witness on `Fin 4 ⊕ Fin 4`.

## Main declarations

- **Observation 1 (induced subgraphs preserve the bipartite Ramsey property)**:
  `IsBipartiteRamsey.bipartiteInduce_rpow`, `IsBipartiteRamsey.bipartiteInduce_of_card_le`,
  `IsBipartiteRamsey.bipartiteInduce_of_rpow_div_le`.
- **Observation 2 (pigeonhole bound relating vertex class sizes)**:
  `IsBipartiteRamsey.card_le_of_card_le`, `exists_card_le_of_isBipartiteRamsey`,
  `exists_card_le_rpow_of_isBipartiteRamsey`, `exists_card_le_mul_rpow_of_isBipartiteRamsey`.
- **Concrete non-vacuity witness**: `bipartiteRamseyWitness` on `Fin 4 ⊕ Fin 4`,
  `bipartiteRamseyWitness_isBipartiteRamsey`, `bipartiteRamseyWitness_edgeCount_and_density`,
  `bipartiteRamseyWitness_diversity_check`.

## Source correspondence

Corresponds to the two collected observations (lines 212–221) in Section 2 of
`main.tex` (`arXiv:2207.12874v2`; moved from Section 1 in `v1`).

## Formalization notes

See `Papers/arxiv_2207_12874/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2207_12874/Errata.lean` for the pigeonhole threshold condition
`2 ≤ |V₂| → 2 * ⌈C * log₂ |V₂|⌉₊ ≤ |V₂|` required in Observation 2.
-/

public section

namespace Papers.arxiv_2207_12874

open Finset SimpleGraph

/-! ### 1. Observation 1: Induced Subgraphs Preserve Bipartite Ramseyness -/

section ObservationOne

private lemma scale_log_rpow_le {V : Type*} [Fintype V] {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    {U : Finset V} {t : ℕ} (hUpos : 0 < U.card)
    (hU : (Fintype.card V : ℝ) ^ α ≤ (U.card : ℝ))
    (hlog : (C / α) * Real.logb 2 (Fintype.card U : ℝ) ≤ (t : ℝ)) :
    C * Real.logb 2 (Fintype.card V : ℝ) ≤ (t : ℝ) := by
  obtain ⟨u, _⟩ := Finset.card_pos.mp hUpos
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨u⟩)
  have h1 : α * Real.logb 2 (Fintype.card V : ℝ) ≤ Real.logb 2 (U.card : ℝ) := by
    rw [← Real.logb_rpow_eq_mul_logb_of_pos hVpos]
    exact Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos hVpos α) hU
  have h2 : C * Real.logb 2 (Fintype.card V : ℝ) =
      (C / α) * (α * Real.logb 2 (Fintype.card V : ℝ)) := by
    field_simp
  rw [h2]
  refine (mul_le_mul_of_nonneg_left h1 (div_nonneg hC.le hα.le)).trans ?_
  simpa [Fintype.card_coe] using hlog

/-- **Observation 1** (power subsets): if `G` is `C`-bipartite-Ramsey and `U₁ ⊆ V₁`, `U₂ ⊆ V₂`
satisfy `|Uᵢ| ≥ |Vᵢ|^α` for `C > 0` and `α > 0`, then `G[U₁, U₂]` is `(C / α)`-bipartite-Ramsey.
-/
theorem IsBipartiteRamsey.bipartiteInduce_rpow {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hG : IsBipartiteRamsey G C) {U₁ : Finset V₁} {U₂ : Finset V₂}
    (hU₁ : (Fintype.card V₁ : ℝ) ^ α ≤ (U₁.card : ℝ))
    (hU₂ : (Fintype.card V₂ : ℝ) ^ α ≤ (U₂.card : ℝ)) :
    IsBipartiteRamsey (bipartiteInduce G U₁ U₂) (C / α) := by
  intro t₁ t₂ ht₁ ht₂ hlog₁ hlog₂
  by_cases h0 : U₁.card = 0 ∨ U₂.card = 0
  · exact isBipartiteHomoFree_of_card_zero (bipartiteInduce G U₁ U₂) ht₁ ht₂ (by simpa using h0)
  · push Not at h0
    exact (hG t₁ t₂ ht₁ ht₂
      (scale_log_rpow_le hC hα (Nat.pos_of_ne_zero h0.1) hU₁ hlog₁)
      (scale_log_rpow_le hC hα (Nat.pos_of_ne_zero h0.2) hU₂ hlog₂)).bipartiteInduce U₁ U₂

/-- **Observation 1** (linear subsets): if `G` is `C`-bipartite-Ramsey (`C > 0`) and
`Mᵢ ^ 2 ≤ |Vᵢ| ≤ Mᵢ * |Uᵢ|` with `Mᵢ > 0`, then `G[U₁, U₂]` is `(2 * C)`-bipartite-Ramsey. -/
theorem IsBipartiteRamsey.bipartiteInduce_of_card_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {C M₁ M₂ : ℝ} (hC : 0 < C) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hG : IsBipartiteRamsey G C) {U₁ : Finset V₁} {U₂ : Finset V₂}
    (hV₁ : M₁ ^ 2 ≤ (Fintype.card V₁ : ℝ)) (hV₂ : M₂ ^ 2 ≤ (Fintype.card V₂ : ℝ))
    (hU₁ : (Fintype.card V₁ : ℝ) ≤ M₁ * (U₁.card : ℝ))
    (hU₂ : (Fintype.card V₂ : ℝ) ≤ M₂ * (U₂.card : ℝ)) :
    IsBipartiteRamsey (bipartiteInduce G U₁ U₂) (2 * C) := by
  have half_card : ∀ {n m : ℕ} {M : ℝ}, 0 < M → M ^ 2 ≤ (n : ℝ) → (n : ℝ) ≤ M * (m : ℝ) →
      (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (m : ℝ) := fun {n m M} hM hn hm ↦ by
    have hmul : M * Real.sqrt (n : ℝ) ≤ M * (m : ℝ) := by
      calc M * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hn) (Real.sqrt_nonneg _)
        _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
        _ ≤ M * (m : ℝ) := hm
    rw [← Real.sqrt_eq_rpow]
    exact (mul_le_mul_iff_right₀ hM).mp hmul
  simpa [div_div_eq_mul_div, mul_comm] using hG.bipartiteInduce_rpow hC
    (by norm_num : (0 : ℝ) < 1 / 2) (half_card hM₁ hV₁ hU₁) (half_card hM₂ hV₂ hU₂)

/-- **Observation 1** (sub-polynomial with constant factor): if `G` is `C`-bipartite-Ramsey
(`C > 0`), `0 < α < β`, `0 < d₁, d₂`, `dᵢ ^ (1 / (β - α)) ≤ |Vᵢ|`, and `|Vᵢ|^β / dᵢ ≤ |Uᵢ|`,
then `G[U₁, U₂]` is `(C / α)`-bipartite-Ramsey (for instance `α = 1/6, β = 1/5, dᵢ = 2` gives
`6 * C`-bipartite-Ramsey when `|Vᵢ| ≥ 2 ^ 30`). -/
theorem IsBipartiteRamsey.bipartiteInduce_of_rpow_div_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {C α β d₁ d₂ : ℝ} (hC : 0 < C) (hα : 0 < α) (hαβ : α < β)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hG : IsBipartiteRamsey G C) {U₁ : Finset V₁} {U₂ : Finset V₂}
    (hV₁ : d₁ ^ (1 / (β - α)) ≤ (Fintype.card V₁ : ℝ))
    (hV₂ : d₂ ^ (1 / (β - α)) ≤ (Fintype.card V₂ : ℝ))
    (hU₁ : (Fintype.card V₁ : ℝ) ^ β / d₁ ≤ (U₁.card : ℝ))
    (hU₂ : (Fintype.card V₂ : ℝ) ^ β / d₂ ≤ (U₂.card : ℝ)) :
    IsBipartiteRamsey (bipartiteInduce G U₁ U₂) (C / α) := by
  have hsub : 0 < β - α := sub_pos.mpr hαβ
  have rpow_div : ∀ {n m : ℕ} {d : ℝ}, 0 < d → d ^ (1 / (β - α)) ≤ (n : ℝ) →
      (n : ℝ) ^ β / d ≤ (m : ℝ) → (n : ℝ) ^ α ≤ (m : ℝ) := fun {n m d} hd hn hm ↦ by
    have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hd _) hn
    have hpow : d ≤ (n : ℝ) ^ (β - α) := by
      have hr : (d ^ (1 / (β - α))) ^ (β - α) ≤ (n : ℝ) ^ (β - α) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hd.le _) hn hsub.le
      rwa [← Real.rpow_mul hd.le, one_div_mul_cancel hsub.ne', Real.rpow_one] at hr
    have hdiv : (n : ℝ) ^ α ≤ (n : ℝ) ^ β / d := by
      rw [le_div_iff₀ hd]
      calc (n : ℝ) ^ α * d ≤ (n : ℝ) ^ α * (n : ℝ) ^ (β - α) :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hnpos.le _)
        _ = (n : ℝ) ^ (α + (β - α)) := (Real.rpow_add hnpos _ _).symm
        _ = (n : ℝ) ^ β := by ring_nf
    exact hdiv.trans hm
  exact hG.bipartiteInduce_rpow hC hα (rpow_div hd₁ hV₁ hU₁) (rpow_div hd₂ hV₂ hU₂)

end ObservationOne

/-! ### 2. Observation 2: Pigeonhole Bound Relating Vertex Class Sizes -/

section ObservationTwo

private lemma logb_two_le_two_div_log_two_mul_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x < (2 / Real.log 2) * Real.sqrt x := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hlog_lt : Real.log (Real.sqrt x) < Real.sqrt x :=
    (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)).trans_lt (by linarith)
  have hlog_eq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx_pos.le, Real.log_pow]; norm_num
  calc Real.logb 2 x = (2 / Real.log 2) * Real.log (Real.sqrt x) := by
        rw [Real.logb, hlog_eq]; ring
    _ < (2 / Real.log 2) * Real.sqrt x :=
        mul_lt_mul_of_pos_left hlog_lt (div_pos two_pos (Real.log_pos one_lt_two))

private lemma nat_le_of_lt_const_mul_logb_two {n : ℕ} {K : ℝ} (hK : 0 < K)
    (h : (n : ℝ) < K * Real.logb 2 (n : ℝ)) : n ≤ ⌊(2 * K / Real.log 2) ^ 2⌋₊ := by
  by_cases hn0 : n = 0
  · subst hn0; exact Nat.zero_le _
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (zero_lt_one.trans_le hn1)
    have hlt1 : (n : ℝ) < K * ((2 / Real.log 2) * Real.sqrt (n : ℝ)) :=
      h.trans (mul_lt_mul_of_pos_left (logb_two_le_two_div_log_two_mul_sqrt hn1) hK)
    have hsq :
        Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) < (2 * K / Real.log 2) * Real.sqrt (n : ℝ) := by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]; exact hlt1.trans_eq (by ring)
    have hsqrt_lt : Real.sqrt (n : ℝ) < 2 * K / Real.log 2 :=
      (mul_lt_mul_iff_left₀ hsqrt_pos).mp hsq
    have hn_lt : (n : ℝ) < (2 * K / Real.log 2) ^ 2 := by
      rw [← Real.mul_self_sqrt (Nat.cast_nonneg n), ← sq]
      exact pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) two_ne_zero
    exact Nat.le_floor hn_lt.le

/-- **Observation 2** (explicit bound): if `G` is `C`-bipartite-Ramsey (`0 < C`), `1 ≤ |V₂|`,
and `2 ≤ |V₂| → 2 * ⌈C * log₂ |V₂|⌉₊ ≤ |V₂|`, then `|V₁|` is bounded explicitly in terms of `C`
and `|V₂|` via pigeonhole on `u ↦ bipNbr G W u`. -/
theorem IsBipartiteRamsey.card_le_of_card_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {C : ℝ} (hC : 0 < C) (hG : IsBipartiteRamsey G C)
    (hV₂ : 1 ≤ Fintype.card V₂)
    (hW_le : 2 ≤ Fintype.card V₂ →
      2 * ⌈C * Real.logb 2 (Fintype.card V₂ : ℝ)⌉₊ ≤ Fintype.card V₂) :
    Fintype.card V₁ ≤
      ⌊(2 * (2 ^ (2 * max 1 ⌈C * Real.logb 2 (Fintype.card V₂ : ℝ)⌉₊ - 1) * C) /
        Real.log 2) ^ 2⌋₊ := by
  classical
  set k : ℕ := Fintype.card V₂
  set t₂ : ℕ := max 1 ⌈C * Real.logb 2 (k : ℝ)⌉₊
  set m : ℕ := 2 * t₂ - 1
  have ht₂_one : 1 ≤ t₂ := le_max_left _ _
  have ht₂_log : C * Real.logb 2 (k : ℝ) ≤ (t₂ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hm_le : m ≤ k := by
    by_cases hk2 : 2 ≤ k
    · have hceil_pos : 1 ≤ ⌈C * Real.logb 2 (k : ℝ)⌉₊ := Nat.ceil_pos.mpr
        (mul_pos hC (Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < k))))
      have : t₂ = ⌈C * Real.logb 2 (k : ℝ)⌉₊ := max_eq_right hceil_pos
      have := hW_le hk2; omega
    · have hk1 : k = 1 := by omega
      have : t₂ = 1 := by simp [t₂, hk1]
      omega
  have hm_univ : m ≤ (Finset.univ : Finset V₂).card := by simpa using hm_le
  obtain ⟨W, hWcard⟩ := Finset.exists_subset_card_eq hm_univ
  have hWcard_eq : W.card = m := hWcard.2
  by_cases hn0 : Fintype.card V₁ = 0
  · rw [hn0]; exact Nat.zero_le _
  · have hfib : ∃ W' ∈ W.powerset,
        Fintype.card V₁ ≤ 2 ^ m * (Finset.univ.filter fun u : V₁ ↦ bipNbr G W u = W').card := by
      let Ufib (W' : Finset V₂) : Finset V₁ := Finset.univ.filter fun u : V₁ ↦ bipNbr G W u = W'
      have hsum : ∑ W' ∈ W.powerset, (Ufib W').card = Fintype.card V₁ := by
        rw [← Finset.card_univ (α := V₁)]
        exact (Finset.sum_card_fiberwise_eq_card_filter Finset.univ W.powerset
          (fun u ↦ bipNbr G W u)).trans (by
            rw [Finset.filter_true_of_mem]
            exact fun u _ ↦ Finset.mem_powerset.mpr (bipNbr_subset G W u))
      by_contra hlt; push Not at hlt
      have hsum_lt : ∑ W' ∈ W.powerset, 2 ^ m * (Ufib W').card <
          ∑ _W' ∈ W.powerset, Fintype.card V₁ :=
        Finset.sum_lt_sum (fun W' hW' ↦ (hlt W' hW').le)
          ⟨∅, Finset.empty_mem_powerset W, hlt ∅ (Finset.empty_mem_powerset W)⟩
      rw [← Finset.mul_sum, hsum, Finset.sum_const, smul_eq_mul, Finset.card_powerset,
        hWcard_eq] at hsum_lt
      exact hsum_lt.ne rfl
    obtain ⟨W', hW'mem, hU_card⟩ := hfib
    set U : Finset V₁ := Finset.univ.filter fun u : V₁ ↦ bipNbr G W u = W'
    have hU_pos : 1 ≤ U.card := by
      by_contra h0
      have hU0 : U.card = 0 := by omega
      rw [hU0, mul_zero] at hU_card; exact hn0 (Nat.le_zero.mp hU_card)
    have hW'sub : W' ⊆ W := Finset.mem_powerset.mp hW'mem
    have hnot_homo : ¬ IsBipartiteHomoFree G U.card t₂ := by
      rw [isBipartiteHomoFree_def]
      have hsplit : W'.card + (W \ W').card = m := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card hW'sub, hWcard_eq]
      by_cases hW'ge : t₂ ≤ W'.card
      · obtain ⟨A₂, hA₂sub, hA₂card⟩ := Finset.exists_subset_card_eq hW'ge
        refine fun h ↦ h.1 ⟨U, A₂, rfl, hA₂card, fun u hu v hv ↦ ?_⟩
        have hnbr : bipNbr G W u = W' := (Finset.mem_filter.mp hu).2
        exact (mem_bipNbr G W u v).mp (hnbr.symm ▸ hA₂sub hv) |>.2
      · obtain ⟨A₂, hA₂sub, hA₂card⟩ := Finset.exists_subset_card_eq (by omega : t₂ ≤ (W \ W').card)
        refine fun h ↦ h.2 ⟨U, A₂, rfl, hA₂card, fun u hu v hv ↦ ?_⟩
        have hnbr : bipNbr G W u = W' := (Finset.mem_filter.mp hu).2
        have hvdiff := hA₂sub hv
        rw [Finset.mem_sdiff, ← hnbr, mem_bipNbr] at hvdiff
        exact fun hadj ↦ hvdiff.2 ⟨hvdiff.1, hadj⟩
    have hU_lt : (U.card : ℝ) < C * Real.logb 2 (Fintype.card V₁ : ℝ) := by
      by_contra hge; push Not at hge
      exact hnot_homo (hG U.card t₂ hU_pos ht₂_one hge ht₂_log)
    have hV₁_lt :
        (Fintype.card V₁ : ℝ) < ((2 : ℝ) ^ m * C) * Real.logb 2 (Fintype.card V₁ : ℝ) := by
      calc (Fintype.card V₁ : ℝ) ≤ (2 : ℝ) ^ m * (U.card : ℝ) := by exact_mod_cast hU_card
        _ < (2 : ℝ) ^ m * (C * Real.logb 2 (Fintype.card V₁ : ℝ)) :=
          mul_lt_mul_of_pos_left hU_lt (by positivity)
        _ = ((2 : ℝ) ^ m * C) * Real.logb 2 (Fintype.card V₁ : ℝ) := by ring
    exact nat_le_of_lt_const_mul_logb_two (by positivity) hV₁_lt

/-- **Observation 2** (existential uniform bound): for fixed `C > 0` and `k ≥ 1` satisfying
`2 ≤ k → 2 * ⌈C * log₂ k⌉₊ ≤ k`, there exists `N₀ : ℕ` bounding `|V₁|` for every
`C`-bipartite-Ramsey graph on `V₁ ⊕ V₂` with `|V₂| = k`. -/
theorem exists_card_le_of_isBipartiteRamsey {C : ℝ} (hC : 0 < C) (k : ℕ) (hk₁ : 1 ≤ k)
    (hk₂ : 2 ≤ k → 2 * ⌈C * Real.logb 2 (k : ℝ)⌉₊ ≤ k) :
    ∃ N₀ : ℕ, ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)),
      IsBipartiteRamsey G C → Fintype.card V₂ = k → Fintype.card V₁ ≤ N₀ := by
  refine ⟨⌊(2 * (2 ^ (2 * max 1 ⌈C * Real.logb 2 (k : ℝ)⌉₊ - 1) * C) / Real.log 2) ^ 2⌋₊, ?_⟩
  intro V₁ V₂ _ _ G hG hcard
  simpa only [hcard] using hG.card_le_of_card_le hC (hcard ▸ hk₁) (hcard ▸ hk₂)

/-- **Observation 2** (polynomial bound for `|V₂| ≥ 2`): for every `C > 0`, there exists `K > 0`
such that every `C`-bipartite-Ramsey graph `G` on `V₁ ⊕ V₂` with `2 ≤ |V₂|` and
`2 * ⌈C * log₂ |V₂|⌉₊ ≤ |V₂|` satisfies `(|V₁| : ℝ) ≤ (|V₂| : ℝ) ^ K`. -/
theorem exists_card_le_rpow_of_isBipartiteRamsey {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)),
        IsBipartiteRamsey G C → 2 ≤ Fintype.card V₂ →
        2 * ⌈C * Real.logb 2 (Fintype.card V₂ : ℝ)⌉₊ ≤ Fintype.card V₂ →
        (Fintype.card V₁ : ℝ) ≤ (Fintype.card V₂ : ℝ) ^ K := by
  let M : ℕ := ⌈(2 * C / Real.log 2) ^ 2⌉₊
  refine ⟨(M : ℝ) + 4 * (C + 1), by positivity, ?_⟩
  intro V₁ V₂ _ _ G hG hk2 hW_le
  set k : ℕ := Fintype.card V₂
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_one : 1 ≤ k := by omega
  have hcard : Fintype.card V₁ ≤
      ⌊(2 * (2 ^ (2 * max 1 ⌈C * Real.logb 2 (k : ℝ)⌉₊ - 1) * C) / Real.log 2) ^ 2⌋₊ :=
    hG.card_le_of_card_le hC hk_one (fun _ ↦ hW_le)
  have hcast : (Fintype.card V₁ : ℝ) ≤
      (2 * C / Real.log 2) ^ 2 *
        ((2 : ℝ) ^ (2 * max 1 ⌈C * Real.logb 2 (k : ℝ)⌉₊ - 1)) ^ 2 := by
    have hfl : (Fintype.card V₁ : ℝ) ≤
        (2 * (2 ^ (2 * max 1 ⌈C * Real.logb 2 (k : ℝ)⌉₊ - 1) * C) / Real.log 2) ^ 2 :=
      (Nat.cast_le.mpr hcard).trans (Nat.floor_le (sq_nonneg _))
    refine hfl.trans_eq (by ring)
  have hc_le_M : (2 * C / Real.log 2) ^ 2 ≤ (k : ℝ) ^ (M : ℝ) := by
    have hM1 : (2 * C / Real.log 2) ^ 2 ≤ (M : ℝ) := Nat.le_ceil _
    have hM2 : (M : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.lt_pow_self one_lt_two).le
    have hM3 : (2 : ℝ) ^ M ≤ (k : ℝ) ^ M := by
      exact_mod_cast Nat.pow_le_pow_left hk2 M
    calc (2 * C / Real.log 2) ^ 2 ≤ (M : ℝ) := hM1
      _ ≤ ((2 ^ M : ℕ) : ℝ) := hM2
      _ = (2 : ℝ) ^ M := by push_cast; rfl
      _ ≤ (k : ℝ) ^ M := hM3
      _ = (k : ℝ) ^ (M : ℝ) := (Real.rpow_natCast (k : ℝ) M).symm
  have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hk2)
  have hceil_pos : 1 ≤ ⌈C * Real.logb 2 (k : ℝ)⌉₊ :=
    Nat.ceil_pos.mpr (mul_pos hC (zero_lt_one.trans_le hlog_ge_one))
  have hexp_le : ((2 * max 1 ⌈C * Real.logb 2 (k : ℝ)⌉₊ - 1 : ℕ) : ℝ) ≤
      2 * (C + 1) * Real.logb 2 (k : ℝ) := by
    rw [max_eq_right hceil_pos]
    have hsub : ((2 * ⌈C * Real.logb 2 (k : ℝ)⌉₊ - 1 : ℕ) : ℝ) ≤
        (2 * ⌈C * Real.logb 2 (k : ℝ)⌉₊ : ℕ) :=
      Nat.cast_le.mpr (Nat.sub_le _ 1)
    have hceil_lt : (⌈C * Real.logb 2 (k : ℝ)⌉₊ : ℝ) < C * Real.logb 2 (k : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hC.le (zero_le_one.trans hlog_ge_one))
    have hceil_le : (⌈C * Real.logb 2 (k : ℝ)⌉₊ : ℝ) ≤ (C + 1) * Real.logb 2 (k : ℝ) := by
      nlinarith
    push_cast at hsub ⊢
    linarith
  have hpow_le : (2 : ℝ) ^ (2 * max 1 ⌈C * Real.logb 2 (k : ℝ)⌉₊ - 1) ≤
      (k : ℝ) ^ (2 * (C + 1)) := by
    rw [← Real.rpow_natCast (2 : ℝ)]
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    refine h1.trans_eq ?_
    rw [show 2 * (C + 1) * Real.logb 2 (k : ℝ) = Real.logb 2 (k : ℝ) * (2 * (C + 1)) by ring,
      Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two one_lt_two.ne' hk_pos]
  have hpow_sq : ((2 : ℝ) ^ (2 * max 1 ⌈C * Real.logb 2 (k : ℝ)⌉₊ - 1)) ^ 2 ≤
      (k : ℝ) ^ (4 * (C + 1)) := by
    have hsq := pow_le_pow_left₀ (by positivity) hpow_le 2
    refine hsq.trans_eq ?_
    rw [sq, ← Real.rpow_add hk_pos]
    ring_nf
  calc (Fintype.card V₁ : ℝ)
      ≤ (2 * C / Real.log 2) ^ 2 *
          ((2 : ℝ) ^ (2 * max 1 ⌈C * Real.logb 2 (k : ℝ)⌉₊ - 1)) ^ 2 := hcast
    _ ≤ (k : ℝ) ^ (M : ℝ) * (k : ℝ) ^ (4 * (C + 1)) :=
        mul_le_mul hc_le_M hpow_sq (by positivity) (by positivity)
    _ = (k : ℝ) ^ ((M : ℝ) + 4 * (C + 1)) := (Real.rpow_add hk_pos _ _).symm

/-- **Observation 2** (multiplicative polynomial bound for `1 ≤ |V₂|`): for every `C > 0`, there
exist `A, K > 0` such that every `C`-bipartite-Ramsey graph `G` on `V₁ ⊕ V₂` with `1 ≤ |V₂|`
and `2 ≤ |V₂| → 2 * ⌈C * log₂ |V₂|⌉₊ ≤ |V₂|` satisfies `(|V₁| : ℝ) ≤ A * (|V₂| : ℝ) ^ K`. -/
theorem exists_card_le_mul_rpow_of_isBipartiteRamsey {C : ℝ} (hC : 0 < C) :
    ∃ A K : ℝ, 0 < A ∧ 0 < K ∧
      ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)),
        IsBipartiteRamsey G C → 1 ≤ Fintype.card V₂ →
        (2 ≤ Fintype.card V₂ →
          2 * ⌈C * Real.logb 2 (Fintype.card V₂ : ℝ)⌉₊ ≤ Fintype.card V₂) →
        (Fintype.card V₁ : ℝ) ≤ A * (Fintype.card V₂ : ℝ) ^ K := by
  obtain ⟨K, hKpos, hK⟩ := exists_card_le_rpow_of_isBipartiteRamsey hC
  refine ⟨max 1 ((4 * C / Real.log 2) ^ 2), K, by positivity, hKpos, ?_⟩
  intro V₁ V₂ _ _ G hG hk₁ hW_le
  by_cases hk₂ : 2 ≤ Fintype.card V₂
  · calc (Fintype.card V₁ : ℝ)
        ≤ (Fintype.card V₂ : ℝ) ^ K := hK G hG hk₂ (hW_le hk₂)
      _ = 1 * (Fintype.card V₂ : ℝ) ^ K := (one_mul _).symm
      _ ≤ max 1 ((4 * C / Real.log 2) ^ 2) * (Fintype.card V₂ : ℝ) ^ K :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hk_eq : Fintype.card V₂ = 1 := by omega
    have hcard := hG.card_le_of_card_le hC hk₁ (fun h ↦ absurd h hk₂)
    have hfl : (Fintype.card V₁ : ℝ) ≤ (4 * C / Real.log 2) ^ 2 := by
      have hcast : (Fintype.card V₁ : ℝ) ≤
          (2 * (2 ^ (2 * max 1 ⌈C * Real.logb 2 (Fintype.card V₂ : ℝ)⌉₊ - 1) * C) /
            Real.log 2) ^ 2 :=
        (Nat.cast_le.mpr hcard).trans (Nat.floor_le (sq_nonneg _))
      rw [hk_eq] at hcast
      norm_num at hcast
      refine hcast.trans_eq ?_
      ring
    calc (Fintype.card V₁ : ℝ)
        ≤ (4 * C / Real.log 2) ^ 2 := hfl
      _ ≤ max 1 ((4 * C / Real.log 2) ^ 2) := le_max_right _ _
      _ = max 1 ((4 * C / Real.log 2) ^ 2) * (Fintype.card V₂ : ℝ) ^ K := by simp [hk_eq]

end ObservationTwo

/-! ### 3. Concrete Non-Vacuity Witness on `Fin 4 ⊕ Fin 4` -/

section Witness

/-- Adjacency predicate for the concrete 8-cycle bipartite Ramsey witness on `Fin 4 ⊕ Fin 4`. -/
@[expose] def witnessAdj (u v : Fin 4) : Bool :=
  match u, v with
  | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 3, 3 => true
  | _, _ => false

/-- Concrete 8-edge `1`-bipartite-Ramsey subgraph of `K_{4, 4}` on `Fin 4 ⊕ Fin 4` (an 8-cycle
with degree 2 at every vertex and no `K_{2, 2}` or `K_{2, 2}ᶜ`). -/
@[expose] def bipartiteRamseyWitness : SimpleGraph (Fin 4 ⊕ Fin 4) where
  Adj
    | .inl u, .inr v => witnessAdj u v = true
    | .inr v, .inl u => witnessAdj u v = true
    | _, _ => False
  symm := ⟨by rintro (u | v) (u' | v') h <;> exact h⟩
  loopless := ⟨by rintro (u | v) h <;> exact h⟩

private lemma bipartiteRamseyWitness_adj_inl_inr (u v : Fin 4) :
    bipartiteRamseyWitness.Adj (Sum.inl u) (Sum.inr v) ↔ witnessAdj u v = true :=
  Iff.rfl

/-- Decidability of adjacency for `bipartiteRamseyWitness`. -/
local instance instDecidableRelBipartiteRamseyWitnessAdj :
    DecidableRel bipartiteRamseyWitness.Adj := fun x y ↦ by
  cases x <;> cases y <;> dsimp [bipartiteRamseyWitness] <;> infer_instance

/-- `bipartiteRamseyWitness` has only cross-part edges. -/
theorem bipartiteRamseyWitness_le_completeBipartiteGraph :
    bipartiteRamseyWitness ≤ completeBipartiteGraph (Fin 4) (Fin 4) := by
  rintro (u | v) (u' | v') h <;> simp [bipartiteRamseyWitness, completeBipartiteGraph_adj] at h ⊢

private lemma witnessAdj_no_homo_pair :
    ∀ u₁ u₂ v₁ v₂ : Fin 4, u₁ ≠ u₂ → v₁ ≠ v₂ →
      ¬ (witnessAdj u₁ v₁ = true ∧ witnessAdj u₁ v₂ = true ∧
         witnessAdj u₂ v₁ = true ∧ witnessAdj u₂ v₂ = true) ∧
      ¬ (witnessAdj u₁ v₁ ≠ true ∧ witnessAdj u₁ v₂ ≠ true ∧
         witnessAdj u₂ v₁ ≠ true ∧ witnessAdj u₂ v₂ ≠ true) := by decide

/-- `bipartiteRamseyWitness` is `1`-bipartite-Ramsey (neither `K_{2, 2}` nor `K_{2, 2}ᶜ` appears).
-/
theorem bipartiteRamseyWitness_isBipartiteRamsey :
    IsBipartiteRamsey bipartiteRamseyWitness 1 := by
  have hfree22 : IsBipartiteHomoFree bipartiteRamseyWitness 2 2 := by
    rw [isBipartiteHomoFree_def]
    refine ⟨?_, ?_⟩
    · rintro ⟨A₁, A₂, hA₁, hA₂, hadj⟩
      obtain ⟨u₁, u₂, hu, rfl⟩ := Finset.card_eq_two.mp hA₁
      obtain ⟨v₁, v₂, hv, rfl⟩ := Finset.card_eq_two.mp hA₂
      exact (witnessAdj_no_homo_pair u₁ u₂ v₁ v₂ hu hv).1
        ⟨hadj u₁ (by simp) v₁ (by simp), hadj u₁ (by simp) v₂ (by simp),
         hadj u₂ (by simp) v₁ (by simp), hadj u₂ (by simp) v₂ (by simp)⟩
    · rintro ⟨A₁, A₂, hA₁, hA₂, hnadj⟩
      obtain ⟨u₁, u₂, hu, rfl⟩ := Finset.card_eq_two.mp hA₁
      obtain ⟨v₁, v₂, hv, rfl⟩ := Finset.card_eq_two.mp hA₂
      exact (witnessAdj_no_homo_pair u₁ u₂ v₁ v₂ hu hv).2
        ⟨hnadj u₁ (by simp) v₁ (by simp), hnadj u₁ (by simp) v₂ (by simp),
         hnadj u₂ (by simp) v₁ (by simp), hnadj u₂ (by simp) v₂ (by simp)⟩
  intro t₁ t₂ _ _ ht₁ ht₂
  have hlog4 : Real.logb 2 (Fintype.card (Fin 4) : ℝ) = 2 := by
    rw [Fintype.card_fin, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [one_mul, hlog4] at ht₁ ht₂
  exact hfree22.mono (Nat.cast_le.mp ht₁) (Nat.cast_le.mp ht₂)

private lemma witness_bipDeg (u : Fin 4) : bipDeg bipartiteRamseyWitness Finset.univ u = 2 := by
  rw [bipDeg_def]
  have heq : bipNbr bipartiteRamseyWitness Finset.univ u =
      Finset.univ.filter fun v : Fin 4 ↦ witnessAdj u v = true := by
    ext v; simp only [mem_bipNbr, Finset.mem_univ, true_and, Finset.mem_filter]; rfl
  rw [heq]; fin_cases u <;> decide

/-- `bipartiteRamseyWitness` has `8` edges (and edge density `1 / 2`), and `8` lies in
`inducedEdgeSizes`. -/
theorem bipartiteRamseyWitness_edgeCount_and_density :
    bipartiteEdgeCount bipartiteRamseyWitness Finset.univ Finset.univ = 8 ∧
      bipartiteEdgeDensity bipartiteRamseyWitness Finset.univ Finset.univ = 1 / 2 ∧
      8 ∈ inducedEdgeSizes bipartiteRamseyWitness := by
  have hcount : bipartiteEdgeCount bipartiteRamseyWitness Finset.univ Finset.univ = 8 := by
    rw [bipartiteEdgeCount_eq_sum_bipDeg]; simp [witness_bipDeg]
  refine ⟨hcount, by rw [bipartiteEdgeDensity_def, hcount]; norm_num, ?_⟩
  rw [← hcount]
  exact bipartiteEdgeCount_mem_inducedEdgeSizes
    bipartiteRamseyWitness_le_completeBipartiteGraph Finset.univ Finset.univ

/-- Concrete diversity, biased-diversity, and ordered-pair check on `bipartiteRamseyWitness`:
`(0, 1)` is an ordered pair with `|div(0, 1)| = 2`, `|divb(0, 1)| = 1`, and `deg-diff(0, 1) = 0`.
-/
theorem bipartiteRamseyWitness_diversity_check :
    IsOrderedPair bipartiteRamseyWitness 0 1 ∧
      (bipDiv bipartiteRamseyWitness 0 1).card = 2 ∧
      (bipDivb bipartiteRamseyWitness 0 1).card = 1 ∧
      bipDegDiff bipartiteRamseyWitness Finset.univ 0 1 = 0 := by
  have hord : IsOrderedPair bipartiteRamseyWitness 0 1 := by
    rw [isOrderedPair_iff, witness_bipDeg 0, witness_bipDeg 1]
  have hdiv : bipDiv bipartiteRamseyWitness 0 1 = {1, 2} := by
    ext v; simp only [mem_bipDiv, Finset.mem_insert, Finset.mem_singleton]
    change (witnessAdj 0 v = true ∧ witnessAdj 1 v ≠ true) ∨
        (witnessAdj 1 v = true ∧ witnessAdj 0 v ≠ true) ↔ v = 1 ∨ v = 2
    fin_cases v <;> decide
  have hdivb : bipDivb bipartiteRamseyWitness 0 1 = {1} := by
    ext v; rw [mem_bipDivb_of_isOrderedPair hord]; simp only [Finset.mem_singleton]
    change (witnessAdj 0 v = true ∧ witnessAdj 1 v ≠ true) ↔ v = 1
    fin_cases v <;> decide
  refine ⟨hord, by rw [hdiv]; decide, by rw [hdivb]; decide, ?_⟩
  rw [bipDegDiff_def, witness_bipDeg 0, witness_bipDeg 1]; norm_num

end Witness

end Papers.arxiv_2207_12874
