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

public import Papers.arxiv_2212_05747.DualNetCounting

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Order-5 Vanishing Bound and Geometric Decay of Coupled Dual-Net Sums

This module combines the Step I and Step II dual-net cardinality bounds from `DualNetCounting`
with the order-5 vanishing bound (Step III) to prove the combined cardinality bound on
$\mathcal{E}_{m_1, m_2}(z)$ and the geometric decay estimate
$$2^{m_1 + m_2} \sum_{(\mathbf{k}, \mathbf{l}) \in \mathcal{E}_{m_1, m_2}}
  \frac{1}{2^{\mu(\mathbf{k}) + \mu(\mathbf{l})}}
  \le M_{d, t} \frac{(m_1 + 1)^{d - 1}}{2^{\lfloor (m_1 - m_2) / 16 \rfloor}}$$
for all $m_2 \le m_1$.

## Main declarations

- `Papers.arxiv_2212_05747.dualPairLevel_weight_lower`: Step III order-5 vanishing bounds
  $5 m_1 + 3 m_2 + 4 \le 4 (z + t)$ and $3 m_1 + 5 m_2 + 4 \le 4 (z + t)$ for coupled pairs.
- `card_dualPairLevel_le`: combined cardinality bound on `(dualPairLevel C α m₁ m₂ z).card`.
- `exists_dualPairSum_const`: summability, level-set identity, and geometric decay bound in
  $m_1 - m_2$ for coupled dual-net sums.

## Source correspondence

- `main.tex` (`arXiv:2212.05747v1`, Section 3, proof of Theorem 9 / paper Theorem 2 at
  lines 489--498, and the cited coupled dual-net decay bounds of Dick--Pillichshammer (2014)):
  `dualPairLevel_weight_lower`, `card_dualPairLevel_le`, `exists_dualPairSum_const`.

-/

public section

open scoped BigOperators
open Filter

namespace Papers.arxiv_2212_05747

/-! ### 1. Step III: Order-5 Vanishing Bound and Combined Level Bound -/

/-- Order-5 vanishing bounds for every coupled dual-net pair `(k, l)`. -/
theorem dualPairLevel_weight_lower {d α t m₁ m₂ z : ℕ} {C : DigitalSeqMatrix d}
    (hα : 5 ≤ α) (hC : IsOrderAlphaDigitalSeq α t C)
    {p : (Fin d → ℕ) × (Fin d → ℕ)} (hp : p ∈ dualPairLevel C α m₁ m₂ z) :
    5 * m₁ + 3 * m₂ + 4 ≤ 4 * (z + t) ∧
      3 * m₁ + 5 * m₂ + 4 ≤ 4 * (z + t) ∧
      m₁ + m₂ + 2 ≤ z + 2 * t := by
  obtain ⟨hp_pair, hmu⟩ := mem_dualPairLevel.mp hp
  obtain ⟨hk, hl, hrho⟩ := mem_dualPairSet.mp hp_pair
  have h1k := muWeight_gt_of_inDualNet hC (mem_dualNetNz.mp hk).1 (mem_dualNetNz.mp hk).2
  have h1l := muWeight_gt_of_inDualNet hC (mem_dualNetNz.mp hl).1 (mem_dualNetNz.mp hl).2
  have h5_bound : ∀ {mA mB : ℕ} {a b : Fin d → ℕ},
      a ∈ dualNetNz C α mA → b ∈ dualNetNz C α mB → rhoMulti a b ≠ 0 →
      5 * mA + 3 * mB + 4 ≤ 4 * (muWeight a + muWeight b + t) := by
    intro mA mB a b ha hb hr
    have ha' := mem_dualNetNz.mp ha
    have hb' := mem_dualNetNz.mp hb
    have hdw5 := dickWeightMulti_gt_of_inDualNet hC (by norm_num : 1 ≤ 5) hα ha'.1 ha'.2
    have h1b := muWeight_gt_of_inDualNet hC hb'.1 hb'.2
    have hcoord (j : Fin d) : QMC.dickWeight 2 5 (a j) ≤ 4 * topBit1 (a j) + topBit1 (b j) := by
      rw [dickWeight_two_eq_sum_nthBitPos]
      have h5 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
      rw [h5]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
        nthBitPos_zero_right]
      have hle1 : nthBitPos (a j) 1 ≤ topBit1 (a j) := by
        rw [← nthBitPos_zero_right (a j)]; exact nthBitPos_antitone (a j) (by norm_num)
      have hle2 : nthBitPos (a j) 2 ≤ topBit1 (a j) := by
        rw [← nthBitPos_zero_right (a j)]; exact nthBitPos_antitone (a j) (by norm_num)
      have hle3 : nthBitPos (a j) 3 ≤ topBit1 (a j) := by
        rw [← nthBitPos_zero_right (a j)]; exact nthBitPos_antitone (a j) (by norm_num)
      have hrhoj : rho1D (a j) (b j) ≠ 0 := fun h0 ↦
        hr (by rw [rhoMulti_def]; exact Finset.prod_eq_zero (Finset.mem_univ j) h0)
      have hle4 : nthBitPos (a j) 4 ≤ topBit1 (b j) := by
        rw [← nthBitPos_zero_right (b j)]
        exact (nthBitPos_four_le_two_of_rho1D_ne_zero hrhoj).trans
          (nthBitPos_antitone (b j) (Nat.zero_le 2))
      omega
    have hsum : QMC.dickWeightMulti 2 5 a ≤ 4 * muWeight a + muWeight b := by
      rw [QMC.dickWeightMulti_def, muWeight_def, muWeight_def, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hcoord j
    omega
  refine ⟨?_, ?_, by omega⟩
  · rw [← hmu]; exact h5_bound hk hl hrho
  · rw [← hmu, add_comm (muWeight p.1) (muWeight p.2)]
    have hsymm : rhoMulti p.2 p.1 ≠ 0 := by rw [rhoMulti_symm]; exact hrho
    have h := h5_bound hl hk hsymm
    omega

/-- Combined cardinality upper bound for a coupled dual-net level set $\mathcal{E}_{m_1, m_2}(z)$
with $m_2 \le m_1$ and $z + 2t = m_1 + m_2 + \kappa$. -/
theorem card_dualPairLevel_le {d α t m₁ m₂ z κ : ℕ} {C : DigitalSeqMatrix d}
    (hd : 1 ≤ d) (hα : 3 ≤ α) (hC : IsOrderAlphaDigitalSeq α t C)
    (hm : m₂ ≤ m₁) (hκ : z + 2 * t = m₁ + m₂ + κ) :
    (dualPairLevel C α m₁ m₂ z).card ≤
      2 * 18 ^ d * (m₁ + 1) ^ (d - 1) * (κ + 1) ^ (3 * d) * 2 ^ (κ / 2) := by
  classical
  let E := dualPairLevel C α m₁ m₂ z
  let E₁ := E.filter fun p ↦ muWeight p.1 + t - m₁ ≤ muWeight p.2 + t - m₂
  let E₂ := E.filter fun p ↦ muWeight p.2 + t - m₂ < muWeight p.1 + t - m₁
  have hE_card : E.card ≤ E₁.card + E₂.card := by
    have hsub : E ⊆ E₁ ∪ E₂ := fun p hp ↦ by
      rw [Finset.mem_union]
      by_cases h : muWeight p.1 + t - m₁ ≤ muWeight p.2 + t - m₂
      · exact Or.inl (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hp, Nat.lt_of_not_ge h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le E₁ E₂)
  have hhalf_bound : ∀ {mA mB : ℕ}, mA ≤ m₁ → z + 2 * t = mA + mB + κ →
      ((dualPairLevel C α mA mB z).filter
          fun p ↦ muWeight p.1 + t - mA ≤ muWeight p.2 + t - mB).card ≤
        18 ^ d * (m₁ + 1) ^ (d - 1) * (κ + 1) ^ (3 * d) * 2 ^ (κ / 2) := by
    intro mA mB hmA hκAB
    let H := (dualPairLevel C α mA mB z).filter
      fun p ↦ muWeight p.1 + t - mA ≤ muWeight p.2 + t - mB
    let idx := (Finset.range (κ / 2 + 1)).filter fun z₁' ↦ t < mA + z₁' ∧ mA + z₁' - t < z
    have hH_sub : H ⊆ idx.biUnion fun z₁' ↦
        (dualNetLevel C α mA (mA + z₁' - t)).biUnion fun k ↦
          (dualPartnerLevel C α mB k (z - (mA + z₁' - t))).map
            ⟨fun l ↦ (k, l), fun _ _ h ↦ congr_arg Prod.snd h⟩ := by
      intro p hp
      obtain ⟨hpE, hle⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_pair, hmu⟩ := mem_dualPairLevel.mp hpE
      obtain ⟨hk, hl, hrho⟩ := mem_dualPairSet.mp hp_pair
      have h1k := muWeight_gt_of_inDualNet hC (mem_dualNetNz.mp hk).1 (mem_dualNetNz.mp hk).2
      have h1l := muWeight_gt_of_inDualNet hC (mem_dualNetNz.mp hl).1 (mem_dualNetNz.mp hl).2
      have hposk := muWeight_pos_of_ne_zero (mem_dualNetNz.mp hk).1
      have hposl := muWeight_pos_of_ne_zero (mem_dualNetNz.mp hl).1
      set z₁' := muWeight p.1 + t - mA
      have hz₁'_le : z₁' ≤ κ / 2 := by omega
      have ht_lt : t < mA + z₁' := by omega
      have hmu1 : mA + z₁' - t = muWeight p.1 := by omega
      have hz_lt : mA + z₁' - t < z := by omega
      have hmu2 : z - (mA + z₁' - t) = muWeight p.2 := by omega
      rw [Finset.mem_biUnion]
      refine ⟨z₁', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht_lt, hz_lt⟩,
        Finset.mem_biUnion.mpr ⟨p.1, ?_, ?_⟩⟩
      · exact mem_dualNetLevel.mpr ⟨hk, hmu1.symm⟩
      · rw [Finset.mem_map]
        exact ⟨p.2, mem_dualPartnerLevel.mpr ⟨hl, hrho, hmu2.symm⟩, rfl⟩
    have hidx_card : idx.card ≤ κ + 1 := by
      calc idx.card ≤ (Finset.range (κ / 2 + 1)).card := Finset.card_filter_le _ _
        _ = κ / 2 + 1 := Finset.card_range _
        _ ≤ κ + 1 := by omega
    calc H.card
        ≤ ∑ z₁' ∈ idx, ∑ k ∈ dualNetLevel C α mA (mA + z₁' - t),
            (dualPartnerLevel C α mB k (z - (mA + z₁' - t))).card := by
          refine (Finset.card_le_card hH_sub).trans ?_
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z₁' _ ↦ ?_)
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ ↦ ?_)
          simp
      _ ≤ ∑ z₁' ∈ idx,
            ((mA + z₁' - t + 1) ^ (d - 1) * 2 ^ (mA + z₁' - t + t - mA)) *
              (18 ^ d * (z - (mA + z₁' - t) + t - mB) ^ (2 * d)) := by
          refine Finset.sum_le_sum fun z₁' _ ↦ ?_
          calc ∑ k ∈ dualNetLevel C α mA (mA + z₁' - t),
                (dualPartnerLevel C α mB k (z - (mA + z₁' - t))).card
              ≤ ∑ _k ∈ dualNetLevel C α mA (mA + z₁' - t),
                  18 ^ d * (z - (mA + z₁' - t) + t - mB) ^ (2 * d) :=
                Finset.sum_le_sum fun k _ ↦ card_dualPartnerLevel_le hα hC k
            _ = (dualNetLevel C α mA (mA + z₁' - t)).card *
                  (18 ^ d * (z - (mA + z₁' - t) + t - mB) ^ (2 * d)) := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ((mA + z₁' - t + 1) ^ (d - 1) * 2 ^ (mA + z₁' - t + t - mA)) *
                  (18 ^ d * (z - (mA + z₁' - t) + t - mB) ^ (2 * d)) :=
                Nat.mul_le_mul_right _ (card_dualNetLevel_le hd hC)
      _ ≤ ∑ _z₁' ∈ idx,
            ((m₁ + 1) ^ (d - 1) * (κ + 1) ^ (d - 1) * 2 ^ (κ / 2)) *
              (18 ^ d * (κ + 1) ^ (2 * d)) := by
          refine Finset.sum_le_sum fun z₁' hz₁' ↦ ?_
          obtain ⟨hrng, ht_lt, hz_lt⟩ := Finset.mem_filter.mp hz₁'
          have hz₁'_le : z₁' ≤ κ / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrng)
          have h1 : mA + z₁' - t + 1 ≤ (m₁ + 1) * (κ + 1) := by
            have : mA + z₁' - t + 1 ≤ m₁ + κ + 1 := by omega
            nlinarith
          have h1p : (mA + z₁' - t + 1) ^ (d - 1) ≤ (m₁ + 1) ^ (d - 1) * (κ + 1) ^ (d - 1) := by
            rw [← mul_pow]; exact Nat.pow_le_pow_left h1 _
          have h2p : 2 ^ (mA + z₁' - t + t - mA) ≤ 2 ^ (κ / 2) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have h3p : (z - (mA + z₁' - t) + t - mB) ^ (2 * d) ≤ (κ + 1) ^ (2 * d) :=
            Nat.pow_le_pow_left (by omega) _
          exact Nat.mul_le_mul (Nat.mul_le_mul h1p h2p) (Nat.mul_le_mul_left _ h3p)
      _ = idx.card * (((m₁ + 1) ^ (d - 1) * (κ + 1) ^ (d - 1) * 2 ^ (κ / 2)) *
            (18 ^ d * (κ + 1) ^ (2 * d))) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (κ + 1) * (((m₁ + 1) ^ (d - 1) * (κ + 1) ^ (d - 1) * 2 ^ (κ / 2)) *
            (18 ^ d * (κ + 1) ^ (2 * d))) :=
          Nat.mul_le_mul_right _ hidx_card
      _ = 18 ^ d * (m₁ + 1) ^ (d - 1) * (κ + 1) ^ (3 * d) * 2 ^ (κ / 2) := by
          have hexp : (κ + 1) * ((κ + 1) ^ (d - 1) * (κ + 1) ^ (2 * d)) = (κ + 1) ^ (3 * d) := by
            rw [← pow_add, ← pow_succ']
            congr 1; omega
          calc (κ + 1) * (((m₁ + 1) ^ (d - 1) * (κ + 1) ^ (d - 1) * 2 ^ (κ / 2)) *
                  (18 ^ d * (κ + 1) ^ (2 * d)))
              = 18 ^ d * (m₁ + 1) ^ (d - 1) *
                  ((κ + 1) * ((κ + 1) ^ (d - 1) * (κ + 1) ^ (2 * d))) * 2 ^ (κ / 2) := by ring
            _ = 18 ^ d * (m₁ + 1) ^ (d - 1) * (κ + 1) ^ (3 * d) * 2 ^ (κ / 2) := by rw [hexp]
  have hE1 : E₁.card ≤ 18 ^ d * (m₁ + 1) ^ (d - 1) * (κ + 1) ^ (3 * d) * 2 ^ (κ / 2) :=
    hhalf_bound le_rfl hκ
  have hE2 : E₂.card ≤ 18 ^ d * (m₁ + 1) ^ (d - 1) * (κ + 1) ^ (3 * d) * 2 ^ (κ / 2) := by
    let E₂' := (dualPairLevel C α m₂ m₁ z).filter
      fun p ↦ muWeight p.1 + t - m₂ ≤ muWeight p.2 + t - m₁
    have hswap : E₂.card ≤ E₂'.card := by
      refine Finset.card_le_card_of_injOn Prod.swap (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
      obtain ⟨hpE, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_pair, hmu⟩ := mem_dualPairLevel.mp hpE
      obtain ⟨hk, hl, hrho⟩ := mem_dualPairSet.mp hp_pair
      refine Finset.mem_filter.mpr
        ⟨mem_dualPairLevel.mpr ⟨mem_dualPairSet.mpr ⟨hl, hk, ?_⟩, ?_⟩, hlt.le⟩
      · rw [rhoMulti_symm]; exact hrho
      · simp only [Prod.fst_swap, Prod.snd_swap]; omega
    exact hswap.trans (hhalf_bound hm (by omega))
  linarith

/-! ### 2. Polynomial-Exponential Dominance and Geometric Decay Sum -/

private lemma exists_poly_div_two_pow_bound (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ κ : ℕ, ((κ + 1 : ℝ) ^ k) / (2 : ℝ) ^ (κ / 4) ≤ B := by
  have hlim : Tendsto (fun q : ℕ ↦ ((q : ℝ) ^ k) / (2 : ℝ) ^ q) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt k one_lt_two
  have hlim1 : Tendsto (fun q : ℕ ↦ ((q + 1 : ℝ) ^ k) / (2 : ℝ) ^ q) atTop (nhds 0) := by
    have hshift : Tendsto (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ (q + 1)) atTop (nhds 0) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have hmul := hshift.const_mul (2 : ℝ)
    rw [mul_zero] at hmul
    refine hmul.congr fun q ↦ ?_
    push_cast; rw [pow_succ]; ring
  rw [Metric.tendsto_atTop] at hlim1
  obtain ⟨Q, hQ⟩ := hlim1 1 zero_lt_one
  let M := (Finset.range (Q + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos Q)⟩
    fun q ↦ ((q + 1 : ℝ) ^ k) / (2 : ℝ) ^ q
  refine ⟨(4 : ℝ) ^ k * max M 1, by positivity, fun κ ↦ ?_⟩
  set q := κ / 4
  have hκle : (κ + 1 : ℝ) ≤ 4 * (q + 1 : ℝ) := by
    have : κ + 1 ≤ 4 * (q + 1) := by omega
    exact_mod_cast this
  have hq_bd : ((q + 1 : ℝ) ^ k) / (2 : ℝ) ^ q ≤ max M 1 := by
    by_cases hq : q ≤ Q
    · exact le_trans (Finset.le_sup' (f := fun i : ℕ ↦ ((i + 1 : ℝ) ^ k) / (2 : ℝ) ^ i)
        (Finset.mem_range.mpr (by omega))) (le_max_left M 1)
    · have hd := hQ q (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact hd.le.trans (le_max_right M 1)
  calc ((κ + 1 : ℝ) ^ k) / (2 : ℝ) ^ q
      ≤ ((4 * (q + 1 : ℝ)) ^ k) / (2 : ℝ) ^ q := by gcongr
    _ = (4 : ℝ) ^ k * (((q + 1 : ℝ) ^ k) / (2 : ℝ) ^ q) := by rw [mul_pow]; ring
    _ ≤ (4 : ℝ) ^ k * max M 1 := by gcongr

private lemma summable_prod_fin_const {β : Type*} [Fintype β] {g : ℕ → ℝ}
    (hg : Summable g) (hgnn : ∀ q, 0 ≤ g q) :
    Summable (fun p : ℕ × β ↦ g p.1) ∧
      ∑' p : ℕ × β, g p.1 = (Fintype.card β : ℝ) * ∑' q : ℕ, g q := by
  have hs : Summable (fun p : ℕ × β ↦ g p.1) := by
    rw [summable_prod_of_nonneg (fun p ↦ hgnn p.1)]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    simpa [tsum_fintype] using hg.mul_left (Fintype.card β : ℝ)
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod' (fun _ ↦ (hasSum_fintype _).summable)]
  simp [tsum_fintype, tsum_mul_left]

private lemma tsum_inv_two_pow_div_four_ge (L : ℕ) :
    Summable (fun κ : ℕ ↦ if L ≤ κ then (1 : ℝ) / (2 : ℝ) ^ (κ / 4) else 0) ∧
      ∑' κ : ℕ, (if L ≤ κ then (1 : ℝ) / (2 : ℝ) ^ (κ / 4) else 0) ≤
        8 / (2 : ℝ) ^ (L / 4) := by
  have hgeom : Summable (fun q : ℕ ↦ (1 / 2 : ℝ) ^ q) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let e : ℕ ≃ ℕ × Fin 4 :=
    ⟨fun κ ↦ (κ / 4, ⟨κ % 4, Nat.mod_lt κ (by norm_num)⟩),
     fun p ↦ 4 * p.1 + p.2.1,
     fun κ ↦ by dsimp; omega,
     fun p ↦ Prod.ext (by dsimp; omega) (Fin.ext (by dsimp; omega))⟩
  have hbase : Summable (fun κ : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (κ / 4)) := by
    have hprod := (summable_prod_fin_const (β := Fin 4) hgeom (fun _ ↦ by positivity)).1
    exact (e.summable_iff.mpr hprod).congr fun κ ↦ by simp [e]
  have hsumm : Summable (fun κ : ℕ ↦ if L ≤ κ then (1 : ℝ) / (2 : ℝ) ^ (κ / 4) else 0) :=
    hbase.of_nonneg_of_le (fun κ ↦ by split_ifs <;> positivity)
      (fun κ ↦ by split_ifs <;> [exact le_rfl; positivity])
  refine ⟨hsumm, ?_⟩
  have h1 : ∑' κ : ℕ, (if L ≤ κ then (1 : ℝ) / (2 : ℝ) ^ (κ / 4) else 0) ≤
      ∑' κ : ℕ, (if L / 4 ≤ κ / 4 then (1 : ℝ) / (2 : ℝ) ^ (κ / 4) else 0) := by
    have hsumm2 : Summable (fun κ : ℕ ↦
        if L / 4 ≤ κ / 4 then (1 : ℝ) / (2 : ℝ) ^ (κ / 4) else 0) :=
      hbase.of_nonneg_of_le (fun κ ↦ by split_ifs <;> positivity)
        (fun κ ↦ by split_ifs <;> [exact le_rfl; positivity])
    refine hsumm.tsum_le_tsum (fun κ ↦ ?_) hsumm2
    by_cases hL : L ≤ κ
    · have hdiv : L / 4 ≤ κ / 4 := Nat.div_le_div_right hL
      simp [hL, hdiv]
    · simp only [hL, ↓reduceIte]; split_ifs <;> positivity
  have h2 : ∑' κ : ℕ, (if L / 4 ≤ κ / 4 then (1 : ℝ) / (2 : ℝ) ^ (κ / 4) else 0) =
      4 * ∑' q : ℕ, (if L / 4 ≤ q then (1 / 2 : ℝ) ^ q else 0) := by
    have hsumm_q : Summable (fun q : ℕ ↦ if L / 4 ≤ q then (1 / 2 : ℝ) ^ q else 0) :=
      hgeom.of_nonneg_of_le (fun q ↦ by split_ifs <;> positivity)
        (fun q ↦ by split_ifs <;> [exact le_rfl; positivity])
    have he := e.tsum_eq (fun p : ℕ × Fin 4 ↦ if L / 4 ≤ p.1 then (1 / 2 : ℝ) ^ p.1 else 0)
    have hcongr : ∑' κ : ℕ, (if L / 4 ≤ κ / 4 then (1 : ℝ) / (2 : ℝ) ^ (κ / 4) else 0) =
        ∑' κ : ℕ, (if L / 4 ≤ (e κ).1 then (1 / 2 : ℝ) ^ (e κ).1 else 0) :=
      tsum_congr fun κ ↦ by simp [e]
    rw [hcongr, he, (summable_prod_fin_const (β := Fin 4) hsumm_q
      (fun _ ↦ by split_ifs <;> positivity)).2]
    simp
  have h3 : ∑' q : ℕ, (if L / 4 ≤ q then (1 / 2 : ℝ) ^ q else 0) =
      2 / (2 : ℝ) ^ (L / 4) := by
    have hshift : ∑' q : ℕ, (if L / 4 ≤ q then (1 / 2 : ℝ) ^ q else 0) =
        ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + L / 4) := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun n ↦ n.1 + L / 4)
        (fun _ _ h ↦ Subtype.ext (by dsimp at h; omega)) (fun q hq ↦ ?_)
        (fun n ↦ by simp)
      simp only [Function.mem_support, ne_eq] at hq
      have hle : L / 4 ≤ q := by by_contra h; exact hq (by simp [h])
      refine ⟨⟨q - L / 4, ?_⟩, by dsimp; omega⟩
      simp only [Function.mem_support, ne_eq]; positivity
    rw [hshift]
    simp_rw [pow_add, tsum_mul_right, tsum_geometric_two]
    rw [one_div_pow]; ring
  calc ∑' κ : ℕ, (if L ≤ κ then (1 : ℝ) / (2 : ℝ) ^ (κ / 4) else 0)
      ≤ 4 * (2 / (2 : ℝ) ^ (L / 4)) := by rw [← h3, ← h2]; exact h1
    _ = 8 / (2 : ℝ) ^ (L / 4) := by ring

/-- Summability and level-set decomposition of $\sum_{(\mathbf{k}, \mathbf{l}) \in
\mathcal{E}_{m_1, m_2}} 2^{-(\mu(\mathbf{k}) + \mu(\mathbf{l}))}$, together with the
geometric decay bound in $m_1 - m_2$ for $m_2 \le m_1$. -/
theorem exists_dualPairSum_const {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {α : ℕ} {C : DigitalSeqMatrix d}, 5 ≤ α → IsOrderAlphaDigitalSeq α t C →
        ∀ {m₁ m₂ : ℕ}, m₂ ≤ m₁ →
          Summable (fun p : dualPairSet C α m₁ m₂ ↦
              (1 : ℝ) / (2 : ℝ) ^ (muWeight p.1.1 + muWeight p.1.2)) ∧
          (∑' p : dualPairSet C α m₁ m₂,
              (1 : ℝ) / (2 : ℝ) ^ (muWeight p.1.1 + muWeight p.1.2) =
            ∑' z : ℕ, ((dualPairLevel C α m₁ m₂ z).card : ℝ) / (2 : ℝ) ^ z) ∧
          (2 : ℝ) ^ (m₁ + m₂) *
              ∑' p : dualPairSet C α m₁ m₂,
                (1 : ℝ) / (2 : ℝ) ^ (muWeight p.1.1 + muWeight p.1.2) ≤
            M * ((m₁ + 1 : ℝ) ^ (d - 1) / (2 : ℝ) ^ ((m₁ - m₂) / 16)) := by
  obtain ⟨B, hBpos, hB⟩ := exists_poly_div_two_pow_bound (3 * d)
  refine ⟨(2 : ℝ) ^ (2 * t) * (2 * (18 : ℝ) ^ d) * B * 8, by positivity, ?_⟩
  intro α C hα hC m₁ m₂ hm
  set L := (m₁ - m₂) / 4
  have htail := tsum_inv_two_pow_div_four_ge L
  let g : ℕ → ℝ := fun κ ↦ if L ≤ κ then (1 : ℝ) / (2 : ℝ) ^ (κ / 4) else 0
  let h : ℕ → ℝ := fun z ↦
    if m₁ + m₂ ≤ z + 2 * t then g (z + 2 * t - (m₁ + m₂)) else 0
  have hlevel_bd (z : ℕ) :
      ((dualPairLevel C α m₁ m₂ z).card : ℝ) / (2 : ℝ) ^ z ≤
        (2 : ℝ) ^ (2 * t) / (2 : ℝ) ^ (m₁ + m₂) *
          (2 * (18 : ℝ) ^ d * (m₁ + 1 : ℝ) ^ (d - 1) * B) * h z := by
    by_cases hne : (dualPairLevel C α m₁ m₂ z).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hlow := dualPairLevel_weight_lower hα hC hp₀
      set κ := z + 2 * t - (m₁ + m₂)
      have hκ_eq : z + 2 * t = m₁ + m₂ + κ := by omega
      have hL_le : L ≤ κ := by
        have h1 : m₁ - m₂ ≤ 4 * κ := by omega
        exact Nat.div_le_of_le_mul h1
      have hhz : h z = (1 : ℝ) / (2 : ℝ) ^ (κ / 4) := by
        simp only [h, g, show m₁ + m₂ ≤ z + 2 * t by omega, ↓reduceIte,
          show z + 2 * t - (m₁ + m₂) = κ from rfl, hL_le]
      rw [hhz]
      have hcard : ((dualPairLevel C α m₁ m₂ z).card : ℝ) ≤
          2 * (18 : ℝ) ^ d * (m₁ + 1 : ℝ) ^ (d - 1) * ((κ + 1 : ℝ) ^ (3 * d)) *
            (2 : ℝ) ^ (κ / 2) := by
        exact_mod_cast card_dualPairLevel_le hd (by omega) hC hm hκ_eq
      have hpow_z : (1 : ℝ) / (2 : ℝ) ^ z =
          (2 : ℝ) ^ (2 * t) / (2 : ℝ) ^ (m₁ + m₂) * ((1 : ℝ) / (2 : ℝ) ^ κ) := by
        have h1 : (2 : ℝ) ^ z * (2 : ℝ) ^ (2 * t) = (2 : ℝ) ^ (m₁ + m₂) * (2 : ℝ) ^ κ := by
          rw [← pow_add, ← pow_add, hκ_eq]
        have hpos1 : (2 : ℝ) ^ z ≠ 0 := by positivity
        have hpos2 : (2 : ℝ) ^ (m₁ + m₂) ≠ 0 := by positivity
        have hpos3 : (2 : ℝ) ^ κ ≠ 0 := by positivity
        field_simp [hpos1, hpos2, hpos3]
        linarith
      have hκ_split : (2 : ℝ) ^ (κ / 2) / (2 : ℝ) ^ κ ≤
          ((1 : ℝ) / (2 : ℝ) ^ (κ / 4)) * ((1 : ℝ) / (2 : ℝ) ^ (κ / 4)) := by
        have hexp : κ / 2 + κ / 4 + κ / 4 ≤ κ := by omega
        rw [div_mul_div_comm, one_mul, ← pow_add, div_le_div_iff₀ (by positivity) (by positivity),
          one_mul, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc ((dualPairLevel C α m₁ m₂ z).card : ℝ) / (2 : ℝ) ^ z
          = ((dualPairLevel C α m₁ m₂ z).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ z) := by ring
        _ ≤ (2 * (18 : ℝ) ^ d * (m₁ + 1 : ℝ) ^ (d - 1) * ((κ + 1 : ℝ) ^ (3 * d)) *
              (2 : ℝ) ^ (κ / 2)) *
              ((2 : ℝ) ^ (2 * t) / (2 : ℝ) ^ (m₁ + m₂) * ((1 : ℝ) / (2 : ℝ) ^ κ)) := by
            rw [← hpow_z]; gcongr
        _ = (2 : ℝ) ^ (2 * t) / (2 : ℝ) ^ (m₁ + m₂) *
              (2 * (18 : ℝ) ^ d * (m₁ + 1 : ℝ) ^ (d - 1)) *
              (((κ + 1 : ℝ) ^ (3 * d)) * ((2 : ℝ) ^ (κ / 2) / (2 : ℝ) ^ κ)) := by ring
        _ ≤ (2 : ℝ) ^ (2 * t) / (2 : ℝ) ^ (m₁ + m₂) *
              (2 * (18 : ℝ) ^ d * (m₁ + 1 : ℝ) ^ (d - 1)) *
              (((κ + 1 : ℝ) ^ (3 * d)) *
                (((1 : ℝ) / (2 : ℝ) ^ (κ / 4)) * ((1 : ℝ) / (2 : ℝ) ^ (κ / 4)))) := by
            gcongr
        _ = (2 : ℝ) ^ (2 * t) / (2 : ℝ) ^ (m₁ + m₂) *
              (2 * (18 : ℝ) ^ d * (m₁ + 1 : ℝ) ^ (d - 1)) *
              ((((κ + 1 : ℝ) ^ (3 * d)) / (2 : ℝ) ^ (κ / 4)) * ((1 : ℝ) / (2 : ℝ) ^ (κ / 4))) := by
            ring
        _ ≤ (2 : ℝ) ^ (2 * t) / (2 : ℝ) ^ (m₁ + m₂) *
              (2 * (18 : ℝ) ^ d * (m₁ + 1 : ℝ) ^ (d - 1)) *
              (B * ((1 : ℝ) / (2 : ℝ) ^ (κ / 4))) := by
            gcongr; exact hB κ
        _ = (2 : ℝ) ^ (2 * t) / (2 : ℝ) ^ (m₁ + m₂) *
              (2 * (18 : ℝ) ^ d * (m₁ + 1 : ℝ) ^ (d - 1) * B) *
              ((1 : ℝ) / (2 : ℝ) ^ (κ / 4)) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp only [hne, Finset.card_empty, Nat.cast_zero, zero_div]
      have hhnn : 0 ≤ h z := by dsimp [h, g]; split_ifs <;> positivity
      positivity
  set z₀ := m₁ + m₂ - 2 * t
  set κ₀ := z₀ + 2 * t - (m₁ + m₂)
  have hshift_eq (n : ℕ) : h (n + z₀) = g (n + κ₀) := by
    have h1 : m₁ + m₂ ≤ (n + z₀) + 2 * t := by omega
    have h2 : (n + z₀) + 2 * t - (m₁ + m₂) = n + κ₀ := by omega
    simp only [h, h1, ↓reduceIte, h2]
  have hshift_summ : Summable h := by
    rw [← summable_nat_add_iff z₀]
    refine (htail.1.comp_injective (add_left_injective κ₀)).congr fun n ↦ (hshift_eq n).symm
  have hshift_le : ∑' z : ℕ, h z ≤ 8 / (2 : ℝ) ^ (L / 4) := by
    have h1 : ∑' z : ℕ, h z = ∑' n : ℕ, g (n + κ₀) := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun n ↦ n.1 + z₀)
        (fun _ _ he ↦ Subtype.ext (by dsimp at he; omega)) (fun z hz ↦ ?_)
        (fun n ↦ hshift_eq n.1)
      simp only [Function.mem_support, ne_eq] at hz
      have hzge : z₀ ≤ z := by
        by_contra hlt
        have hnot : ¬ (m₁ + m₂ ≤ z + 2 * t) := by omega
        exact hz (by simp [h, hnot])
      refine ⟨⟨z - z₀, ?_⟩, by dsimp; omega⟩
      simp only [Function.mem_support, ne_eq]
      rw [← hshift_eq (z - z₀), Nat.sub_add_cancel hzge]
      exact hz
    have h2 : ∑' n : ℕ, g (n + κ₀) ≤ ∑' κ : ℕ, g κ := by
      have hle : ∑' κ : ℕ, (if κ₀ ≤ κ then g κ else 0) = ∑' n : ℕ, g (n + κ₀) := by
        refine tsum_eq_tsum_of_ne_zero_bij (fun n ↦ n.1 + κ₀)
          (fun _ _ he ↦ Subtype.ext (by dsimp at he; omega)) (fun κ hκ ↦ ?_)
          (fun n ↦ by simp)
        simp only [Function.mem_support, ne_eq] at hκ
        have hκge : κ₀ ≤ κ := by
          by_contra hlt; exact hκ (by simp [hlt])
        refine ⟨⟨κ - κ₀, ?_⟩, by dsimp; omega⟩
        simp only [Function.mem_support, ne_eq]
        rw [Nat.sub_add_cancel hκge]
        intro h0; exact hκ (by simp [hκge, h0])
      rw [← hle]
      have hsumm_if : Summable (fun κ : ℕ ↦ if κ₀ ≤ κ then g κ else 0) :=
        htail.1.of_nonneg_of_le (fun κ ↦ by dsimp [g]; split_ifs <;> positivity)
          (fun κ ↦ by dsimp [g]; split_ifs <;> first | exact le_rfl | positivity)
      exact hsumm_if.tsum_le_tsum
        (fun κ ↦ by dsimp [g]; split_ifs <;> first | exact le_rfl | positivity) htail.1
    exact (h1.le.trans h2).trans htail.2
  have hlevel_summ : Summable (fun z : ℕ ↦ ((dualPairLevel C α m₁ m₂ z).card : ℝ) / (2 : ℝ) ^ z) :=
    (hshift_summ.mul_left _).of_nonneg_of_le (fun _ ↦ by positivity) hlevel_bd
  let e : dualPairSet C α m₁ m₂ ≃ Σ z : ℕ, dualPairLevel C α m₁ m₂ z :=
    ⟨fun p ↦ ⟨muWeight p.1.1 + muWeight p.1.2, ⟨p.1, mem_dualPairLevel.mpr ⟨p.2, rfl⟩⟩⟩,
     fun q ↦ ⟨q.2.1, (mem_dualPairLevel.mp q.2.2).1⟩,
     fun _ ↦ rfl,
     fun ⟨z, ⟨p, hp⟩⟩ ↦ by
       have hmu := (mem_dualPairLevel.mp hp).2
       cases hmu; rfl⟩
  have hsigma_summ : Summable (fun q : Σ z : ℕ, dualPairLevel C α m₁ m₂ z ↦
      (1 : ℝ) / (2 : ℝ) ^ (muWeight q.2.1.1 + muWeight q.2.1.2)) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    refine hlevel_summ.congr fun z ↦ ?_
    rw [tsum_fintype]
    have hcongr : ∑ q : dualPairLevel C α m₁ m₂ z,
        (1 : ℝ) / (2 : ℝ) ^ (muWeight q.1.1 + muWeight q.1.2) =
        ∑ _q : dualPairLevel C α m₁ m₂ z, (1 : ℝ) / (2 : ℝ) ^ z :=
      Finset.sum_congr rfl fun q _ ↦ by rw [(mem_dualPairLevel.mp q.2).2]
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  have hp_summ : Summable (fun p : dualPairSet C α m₁ m₂ ↦
      (1 : ℝ) / (2 : ℝ) ^ (muWeight p.1.1 + muWeight p.1.2)) :=
    e.summable_iff.mpr hsigma_summ
  have hp_eq : ∑' p : dualPairSet C α m₁ m₂,
      (1 : ℝ) / (2 : ℝ) ^ (muWeight p.1.1 + muWeight p.1.2) =
      ∑' z : ℕ, ((dualPairLevel C α m₁ m₂ z).card : ℝ) / (2 : ℝ) ^ z := by
    have he := e.tsum_eq (fun q : Σ z : ℕ, dualPairLevel C α m₁ m₂ z ↦
      (1 : ℝ) / (2 : ℝ) ^ (muWeight q.2.1.1 + muWeight q.2.1.2))
    have hcongr : ∑' p : dualPairSet C α m₁ m₂,
        (1 : ℝ) / (2 : ℝ) ^ (muWeight p.1.1 + muWeight p.1.2) =
        ∑' p : dualPairSet C α m₁ m₂,
          (1 : ℝ) / (2 : ℝ) ^ (muWeight (e p).2.1.1 + muWeight (e p).2.1.2) :=
      tsum_congr fun _ ↦ rfl
    rw [hcongr, he, hsigma_summ.tsum_sigma]
    refine tsum_congr fun z ↦ ?_
    rw [tsum_fintype]
    have hcongr2 : ∑ q : dualPairLevel C α m₁ m₂ z,
        (1 : ℝ) / (2 : ℝ) ^ (muWeight q.1.1 + muWeight q.1.2) =
        ∑ _q : dualPairLevel C α m₁ m₂ z, (1 : ℝ) / (2 : ℝ) ^ z :=
      Finset.sum_congr rfl fun q _ ↦ by rw [(mem_dualPairLevel.mp q.2).2]
    rw [hcongr2, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  refine ⟨hp_summ, hp_eq, ?_⟩
  rw [hp_eq]
  have htsum_bd : ∑' z : ℕ, ((dualPairLevel C α m₁ m₂ z).card : ℝ) / (2 : ℝ) ^ z ≤
      (2 : ℝ) ^ (2 * t) / (2 : ℝ) ^ (m₁ + m₂) *
        (2 * (18 : ℝ) ^ d * (m₁ + 1 : ℝ) ^ (d - 1) * B) * (8 / (2 : ℝ) ^ (L / 4)) := by
    calc ∑' z : ℕ, ((dualPairLevel C α m₁ m₂ z).card : ℝ) / (2 : ℝ) ^ z
        ≤ ∑' z : ℕ, ((2 : ℝ) ^ (2 * t) / (2 : ℝ) ^ (m₁ + m₂) *
            (2 * (18 : ℝ) ^ d * (m₁ + 1 : ℝ) ^ (d - 1) * B) * h z) :=
          hlevel_summ.tsum_le_tsum hlevel_bd (hshift_summ.mul_left _)
      _ = (2 : ℝ) ^ (2 * t) / (2 : ℝ) ^ (m₁ + m₂) *
            (2 * (18 : ℝ) ^ d * (m₁ + 1 : ℝ) ^ (d - 1) * B) * ∑' z : ℕ, h z :=
          tsum_mul_left
      _ ≤ (2 : ℝ) ^ (2 * t) / (2 : ℝ) ^ (m₁ + m₂) *
            (2 * (18 : ℝ) ^ d * (m₁ + 1 : ℝ) ^ (d - 1) * B) * (8 / (2 : ℝ) ^ (L / 4)) := by
          gcongr
  have hL4 : L / 4 = (m₁ - m₂) / 16 := Nat.div_div_eq_div_mul (m₁ - m₂) 4 4
  have hpos : (2 : ℝ) ^ (m₁ + m₂) ≠ 0 := by positivity
  calc (2 : ℝ) ^ (m₁ + m₂) * ∑' z : ℕ, ((dualPairLevel C α m₁ m₂ z).card : ℝ) / (2 : ℝ) ^ z
      ≤ (2 : ℝ) ^ (m₁ + m₂) * ((2 : ℝ) ^ (2 * t) / (2 : ℝ) ^ (m₁ + m₂) *
          (2 * (18 : ℝ) ^ d * (m₁ + 1 : ℝ) ^ (d - 1) * B) * (8 / (2 : ℝ) ^ (L / 4))) := by
        gcongr
    _ = (2 : ℝ) ^ (2 * t) * (2 * (18 : ℝ) ^ d) * B * 8 *
          ((m₁ + 1 : ℝ) ^ (d - 1) / (2 : ℝ) ^ ((m₁ - m₂) / 16)) := by
        rw [hL4]; field_simp [hpos]

end Papers.arxiv_2212_05747
