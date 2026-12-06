module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinrui Jia, Ola Svensson, Weiqiang Yuan,
   "The Exact Bipartite Matching Polytope Has Exponential Extension Complexity",
   arXiv:2211.09106, https://arxiv.org/abs/2211.09106. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09106.BadTriplesSetup
import Papers.arxiv_2211_09106.Tools
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contributions of Bad Triples (Section 4.6)

This module completes Section 4.6 (`subsec:bad`, `parts/proof.tex:912-1041`) of `arXiv:2211.09106`
unconditionally under standard Lean axioms, building on `BadTriplesSetup`:

* **Lemma `lem:Lbad`** (`parts/proof.tex:987-992`) and **Lemma `lem:Mbad`**
  (`parts/proof.tex:993-998`): for every `3`-violation pair `(M, L)` in the support of `μ₃`,
  the balanced `L`-bad and `M`-bad triple fractions are each at most `ε / 2`, proved via
  Lemma `lem:biased` (`Tools.lemma_biased`) and double-counting over block-swap involutions.
* **Equation `eqn:bad`** (`parts/proof.tex:396, 916`): the total contribution of bad triples to
  `μ₃(R)` is at most `ε * μ₃(R) + 2^(-η m)`.

## Main results

* `Papers.arxiv_2211_09106.exists_bad_params`: joint existence of `(δ, m₀)` validating both
  `lem:Lbad` and `lem:Mbad`.
* `Papers.arxiv_2211_09106.lemma_Lbad`: Lemma `lem:Lbad` (`parts/proof.tex:987-992`).
* `Papers.arxiv_2211_09106.lemma_Mbad`: Lemma `lem:Mbad` (`parts/proof.tex:993-998`).
* `Papers.arxiv_2211_09106.bad_triples_bound`: Equation `eqn:bad` (`parts/proof.tex:396`).
-/

public section

namespace Papers.arxiv_2211_09106

open Finset

/-- Explicit `δ` constant and `m`-threshold for `lem:Lbad` and `lem:Mbad`, extracted directly from
`lemma_biased` (`Tools.lean`). -/
theorem exists_bad_params {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε < 1 / 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ m₀ : ℕ, 20 * Nat.factorial (4 * k) ≤ m₀ ∧
      ∀ {m : ℕ}, m₀ ≤ m →
        ∀ (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool),
          (∀ [DecidablePred (IsLBad hk uM vL ε δ)] [DecidablePred (IsBalancedA k m)]
              (M : OddRedMatching (nParam k m)) (L : ValidLabeling (nParam k m)),
            (genSet hk m M L).Nonempty →
            (((genSet hk m M L).filter fun p ↦
                IsLBad hk uM vL ε δ p.1 ∧ IsBalancedA k m p.2.2).card : ℝ) /
              ((genSet hk m M L).card : ℝ) ≤ ε / 2) ∧
          (∀ [DecidablePred (IsMBad hk uM vL ε δ)] [DecidablePred (IsBalancedB k m)]
              (M : OddRedMatching (nParam k m)) (L : ValidLabeling (nParam k m)),
            (genSet hk m M L).Nonempty →
            (((genSet hk m M L).filter fun p ↦
                IsMBad hk uM vL ε δ p.1 ∧ IsBalancedB k m p.2.1).card : ℝ) /
              ((genSet hk m M L).card : ℝ) ≤ ε / 2) := by
  classical
  let ck : ℕ := Nat.factorial (4 * k)
  have hck_pos : (0 : ℝ) < (ck : ℝ) := by exact_mod_cast Nat.factorial_pos (4 * k)
  have h2_le_ck : 2 ^ (4 * k) ≤ ck := two_pow_four_mul_le_factorial hk
  have hβ_pos : 0 < ε / (5 * (ck : ℝ)) := div_pos hε0 (by positivity)
  rcases lemma_biased (α := ε / 3) (β := ε / (5 * (ck : ℝ))) (by linarith) hβ_pos ck with
    ⟨δ₀, hδ₀_pos, hbiased⟩
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt ((ck : ℝ) / δ)
  let m₀ : ℕ := max (20 * ck) (max m₁ 4)
  refine ⟨δ, hδ_pos, m₀, le_max_left _ _, fun {m} hm uM vL ↦ ?_⟩
  have hm_4 : 4 ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hm_m1 : (ck : ℝ) / δ < (m : ℝ) :=
    lt_of_lt_of_le hm₁ (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hm)
  have hck_le_pow : (ck : ℝ) ≤ (2 : ℝ) ^ (δ * (m : ℝ)) := by
    have hgt : (ck : ℝ) < δ * (m : ℝ) := by linarith [(div_lt_iff₀ hδ_pos).mp hm_m1]
    have hlin : δ * (m : ℝ) ≤ (2 : ℝ) ^ (δ * (m : ℝ)) := by
      have hlog : Real.log 2 ≥ 1 / 2 := by linarith [Real.log_two_gt_d9]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hck_ge4 : (4 : ℝ) ≤ (ck : ℝ) := by
        have : 4 ≤ Nat.factorial (4 * k) := by
          calc 4 ≤ 2 ^ (4 * k) := by
                calc 4 = 2 ^ 2 := by norm_num
                  _ ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ ≤ Nat.factorial (4 * k) := two_pow_four_mul_le_factorial hk
        exact_mod_cast this
      have hy4 : (4 : ℝ) ≤ δ * (m : ℝ) := by linarith
      have hz2 : (2 : ℝ) ≤ Real.log 2 * (δ * (m : ℝ)) := by nlinarith
      have hquad := Real.sum_le_exp_of_nonneg
        (by positivity : (0 : ℝ) ≤ Real.log 2 * (δ * (m : ℝ))) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hquad
      nlinarith
    linarith
  have h1eps_sq : (1 + ε / 3) ^ 2 ≤ 1 + ε := by nlinarith
  have hpow_step : (2 : ℝ) ^ (-δ₀ * ((m + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-δ * (m : ℝ)) / (ck : ℝ) := by
    rw [le_div_iff₀ hck_pos]
    have hmul : (2 : ℝ) ^ (-δ₀ * ((m + 1 : ℕ) : ℝ)) * (ck : ℝ) ≤
        (2 : ℝ) ^ (-δ₀ * ((m + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (δ * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hck_le_pow (Real.rpow_pos_of_pos (by norm_num) _).le
    refine hmul.trans ?_
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    dsimp only [δ]
    linarith
  have hβ_bound : (ε / (5 * (ck : ℝ))) * ((m + 1 : ℕ) : ℝ) ≤
      (ε / 2) * ((m : ℝ) / (2 * (ck : ℝ))) := by
    have hm4' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_4
    push_cast
    have h1 : (m : ℝ) + 1 ≤ (5 / 4 : ℝ) * (m : ℝ) := by linarith
    calc (ε / (5 * (ck : ℝ))) * ((m : ℝ) + 1)
        ≤ (ε / (5 * (ck : ℝ))) * ((5 / 4 : ℝ) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (ε / 2) * ((m : ℝ) / (2 * (ck : ℝ))) := by field_simp [hck_pos.ne']; ring
  -- Part 1: Proof of `lem:Lbad`
  constructor
  · intro _ _ M L hPne
    let P := genSet hk m M L
    let JL (bitsA : Fin m → Fin (4 * k) → Bool) : Finset (Option (Fin m)) :=
      Finset.univ.filter fun idx : Option (Fin m) ↦
        match idx with
        | none => True
        | some i₀ => bitsA i₀ = lbBit k
    have hJL_pos : ∀ bitsA, 0 < (JL bitsA).card := fun bitsA ↦
      Finset.card_pos.mpr ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩⟩
    have hexchange : ∀ p ∈ P,
        (((JL p.2.2).filter fun idx ↦
          IsLBad hk uM vL ε δ ((swapSlotAD hk m idx).trans p.1) ∧
            IsBalancedA k m p.2.2).card : ℝ) /
          ((JL p.2.2).card : ℝ) ≤ ε / 2 := by
      intro ⟨τ, πB, bitsA⟩ _
      by_cases hbal : IsBalancedA k m bitsA
      · let badIdx := (JL bitsA).filter fun idx ↦
          IsLBad hk uM vL ε δ ((swapSlotAD hk m idx).trans τ) ∧ IsBalancedA k m bitsA
        by_cases hne_bad : badIdx.Nonempty
        · rcases hne_bad with ⟨j, hj⟩
          have hj_bad : IsLBad hk uM vL ε δ ((swapSlotAD hk m j).trans τ) :=
            (Finset.mem_filter.mp hj).2.1
          have hnot_small : ¬ IsSmall hk uM vL δ ((swapSlotAD hk m j).trans τ) :=
            ((isLBad_iff hk uM vL ε δ _).mp hj_bad).2
          have hpL_gt : (2 : ℝ) ^ (-δ * (m : ℝ)) <
              pL hk vL ((swapSlotAD hk m j).trans τ) (l3Local k) (l3Local_isOddParityValid k) := by
            rw [isSmall_iff] at hnot_small
            push Not at hnot_small
            exact hnot_small.2
          let Y : Finset (Fin (m + 1) → Fin (4 * k) → Bool) :=
            Finset.univ.filter fun x ↦ vL (buildLabelingProd hk τ x) = true
          have hY_ge : (2 : ℝ) ^ (-δ₀ * ((m + 1 : ℕ) : ℝ)) *
              (Fintype.card (Fin (m + 1) → Fin (4 * k) → Bool) : ℝ) ≤ (Y.card : ℝ) := by
            have hslice := card_filter_pL_swapAD_eq_slice hk vL τ j (lbBit k)
            have hsub : (Y.filter fun x ↦ x (optFinEquiv m j) = lbBit k).card ≤ Y.card :=
              Finset.card_filter_le _ _
            have hpL_eq : pL hk vL ((swapSlotAD hk m j).trans τ) (l3Local k)
                (l3Local_isOddParityValid k) =
                ((Y.filter fun x ↦ x (optFinEquiv m j) = lbBit k).card : ℝ) /
                (((2 ^ (4 * k)) ^ m : ℕ) : ℝ) := by
              rw [← hslice, pL_eq_card_div]
              congr 3
              ext bA
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have heq : (⟨buildLabeling hk ((swapSlotAD hk m j).trans τ) bA (l3Local k),
                  buildLabeling_isOddParityValid hk _ bA (l3Local_isOddParityValid k)⟩ :
                  ValidLabeling (nParam k m)) =
                ⟨buildLabeling hk ((swapSlotAD hk m j).trans τ) bA (localLOfBits k (lbBit k)),
                  buildLabeling_isOddParityValid hk _ bA
                    (isOddParityValid_of_consistentLocalL
                      (isConsistentLocalL_localLOfBits k (lbBit k)))⟩ :=
                Subtype.ext (congrArg (buildLabeling hk _ bA) (localLOfBits_lbBit k).symm)
              rw [heq]
            have hcardX : (Fintype.card (Fin (m + 1) → Fin (4 * k) → Bool) : ℝ) =
                ((2 ^ (4 * k) : ℕ) : ℝ) * (((2 ^ (4 * k)) ^ m : ℕ) : ℝ) := by
              simp [pow_succ', Nat.cast_mul, Nat.cast_pow]
            have h2k_le : ((2 ^ (4 * k) : ℕ) : ℝ) ≤ (ck : ℝ) := by exact_mod_cast h2_le_ck
            have hslice_ge : (2 : ℝ) ^ (-δ * (m : ℝ)) * (((2 ^ (4 * k)) ^ m : ℕ) : ℝ) ≤
                ((Y.filter fun x ↦ x (optFinEquiv m j) = lbBit k).card : ℝ) := by
              rw [hpL_eq] at hpL_gt
              have hden : (0 : ℝ) < (((2 ^ (4 * k)) ^ m : ℕ) : ℝ) := by positivity
              exact ((lt_div_iff₀ hden).mp hpL_gt).le
            calc (2 : ℝ) ^ (-δ₀ * ((m + 1 : ℕ) : ℝ)) *
                  (Fintype.card (Fin (m + 1) → Fin (4 * k) → Bool) : ℝ)
                = (2 : ℝ) ^ (-δ₀ * ((m + 1 : ℕ) : ℝ)) * ((2 ^ (4 * k) : ℕ) : ℝ) *
                    (((2 ^ (4 * k)) ^ m : ℕ) : ℝ) := by rw [hcardX]; ring
              _ ≤ ((2 : ℝ) ^ (-δ * (m : ℝ)) / (ck : ℝ)) * (ck : ℝ) *
                    (((2 ^ (4 * k)) ^ m : ℕ) : ℝ) := by
                  have h1 : (2 : ℝ) ^ (-δ₀ * ((m + 1 : ℕ) : ℝ)) * ((2 ^ (4 * k) : ℕ) : ℝ) ≤
                      ((2 : ℝ) ^ (-δ * (m : ℝ)) / (ck : ℝ)) * (ck : ℝ) :=
                    mul_le_mul hpow_step h2k_le (by positivity) (by positivity)
                  exact mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = (2 : ℝ) ^ (-δ * (m : ℝ)) * (((2 ^ (4 * k)) ^ m : ℕ) : ℝ) := by
                  field_simp [hck_pos.ne']
              _ ≤ ((Y.filter fun x ↦ x (optFinEquiv m j) = lbBit k).card : ℝ) := hslice_ge
              _ ≤ (Y.card : ℝ) := by exact_mod_cast hsub
          let B : Finset (Fin (m + 1)) := badIdx.image (optFinEquiv m)
          have hB_biased : ∀ r ∈ B, ¬ IsUnbiasedCoord Y (ε / 3) r := by
            intro r hr
            rcases Finset.mem_image.mp hr with ⟨idx, hidx, rfl⟩
            intro hunb
            have hbad_idx : ¬ IsLGood hk vL ε ((swapSlotAD hk m idx).trans τ) :=
              ((isLBad_iff hk uM vL ε δ _).mp (Finset.mem_filter.mp hidx).2.1).1
            apply hbad_idx
            rw [isLGood_iff]
            intro LC hLC
            let b : Fin (4 * k) → Bool := fun s ↦ LC.u ⟨3 + s.val, by omega⟩
            have hLC_eq : LC = localLOfBits k b := eq_localLOfBits_of_consistent hLC
            have hpL_b : pL hk vL ((swapSlotAD hk m idx).trans τ) LC
                (isOddParityValid_of_consistentLocalL hLC) =
                ((Y.filter fun x ↦ x (optFinEquiv m idx) = b).card : ℝ) /
                  (((2 ^ (4 * k)) ^ m : ℕ) : ℝ) := by
              rw [← card_filter_pL_swapAD_eq_slice hk vL τ idx b, pL_eq_card_div]
              congr 3
              ext bA
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have heq : (⟨buildLabeling hk ((swapSlotAD hk m idx).trans τ) bA LC,
                  buildLabeling_isOddParityValid hk _ bA
                    (isOddParityValid_of_consistentLocalL hLC)⟩ : ValidLabeling (nParam k m)) =
                ⟨buildLabeling hk ((swapSlotAD hk m idx).trans τ) bA (localLOfBits k b),
                  buildLabeling_isOddParityValid hk _ bA
                    (isOddParityValid_of_consistentLocalL
                      (isConsistentLocalL_localLOfBits k b))⟩ :=
                Subtype.ext (congrArg (buildLabeling hk _ bA) hLC_eq)
              rw [heq]
            have hpL_l3 : pL hk vL ((swapSlotAD hk m idx).trans τ) (l3Local k)
                (l3Local_isOddParityValid k) =
                ((Y.filter fun x ↦ x (optFinEquiv m idx) = lbBit k).card : ℝ) /
                  (((2 ^ (4 * k)) ^ m : ℕ) : ℝ) := by
              rw [← card_filter_pL_swapAD_eq_slice hk vL τ idx (lbBit k), pL_eq_card_div]
              congr 3
              ext bA
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have heq : (⟨buildLabeling hk ((swapSlotAD hk m idx).trans τ) bA (l3Local k),
                  buildLabeling_isOddParityValid hk _ bA (l3Local_isOddParityValid k)⟩ :
                  ValidLabeling (nParam k m)) =
                ⟨buildLabeling hk ((swapSlotAD hk m idx).trans τ) bA (localLOfBits k (lbBit k)),
                  buildLabeling_isOddParityValid hk _ bA
                    (isOddParityValid_of_consistentLocalL
                      (isConsistentLocalL_localLOfBits k (lbBit k)))⟩ :=
                Subtype.ext (congrArg (buildLabeling hk _ bA) (localLOfBits_lbBit k).symm)
              rw [heq]
            have hY_pos : (0 : ℝ) < (Y.card : ℝ) :=
              lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
                (by exact_mod_cast Fintype.card_pos)) hY_ge
            rw [isUnbiasedCoord_iff] at hunb
            rcases hunb b with ⟨hb_lo, hb_hi⟩
            rcases hunb (lbBit k) with ⟨hl_lo, hl_hi⟩
            let cf : ℝ := (Fintype.card (Fin (4 * k) → Bool) : ℝ)
            let cb : ℝ := ((Y.filter fun x ↦ x (optFinEquiv m idx) = b).card : ℝ)
            let cl : ℝ := ((Y.filter fun x ↦ x (optFinEquiv m idx) = lbBit k).card : ℝ)
            let den : ℝ := (((2 ^ (4 * k)) ^ m : ℕ) : ℝ)
            have hcard_f : 0 < cf := by
              dsimp only [cf]
              exact_mod_cast Fintype.card_pos (α := Fin (4 * k) → Bool)
            have hden : 0 < den := by positivity
            have h1eps3 : (0 : ℝ) < 1 + ε / 3 := by linarith
            have h1eps : (0 : ℝ) < 1 + ε := by linarith
            have hcb_pos : 0 < cb := by
              by_contra hle; push Not at hle
              have h0 : cb = 0 := le_antisymm hle (Nat.cast_nonneg _)
              have hY0 : (Y.card : ℝ) ≤ 0 := by
                calc (Y.card : ℝ) ≤ (1 + ε / 3) * (cf * cb) := hb_lo
                  _ = 0 := by rw [h0, mul_zero, mul_zero]
              linarith
            have hcb_le : cb ≤ (1 + ε) * cl := by
              have h1 : cf * cb ≤ (1 + ε) * (cf * cl) := by
                calc cf * cb ≤ (1 + ε / 3) * (Y.card : ℝ) := hb_hi
                  _ ≤ (1 + ε / 3) * ((1 + ε / 3) * (cf * cl)) :=
                      mul_le_mul_of_nonneg_left hl_lo h1eps3.le
                  _ = (1 + ε / 3) ^ 2 * (cf * cl) := by ring
                  _ ≤ (1 + ε) * (cf * cl) :=
                      mul_le_mul_of_nonneg_right h1eps_sq
                        (mul_nonneg hcard_f.le (Nat.cast_nonneg _))
              exact le_of_mul_le_mul_left (by simpa only [mul_left_comm cf] using h1) hcard_f
            have hcl_le : cl ≤ (1 + ε) * cb := by
              have h1 : cf * cl ≤ (1 + ε) * (cf * cb) := by
                calc cf * cl ≤ (1 + ε / 3) * (Y.card : ℝ) := hl_hi
                  _ ≤ (1 + ε / 3) * ((1 + ε / 3) * (cf * cb)) :=
                      mul_le_mul_of_nonneg_left hb_lo h1eps3.le
                  _ = (1 + ε / 3) ^ 2 * (cf * cb) := by ring
                  _ ≤ (1 + ε) * (cf * cb) :=
                      mul_le_mul_of_nonneg_right h1eps_sq (mul_nonneg hcard_f.le hcb_pos.le)
              exact le_of_mul_le_mul_left (by simpa only [mul_left_comm cf] using h1) hcard_f
            rw [hpL_b, hpL_l3]
            refine ⟨mul_pos (div_pos one_pos h1eps) (div_pos hcb_pos hden), ?_, ?_⟩
            · change (1 / (1 + ε)) * (cb / den) ≤ cl / den
              rw [one_div, inv_mul_eq_div, div_div, div_le_div_iff₀ (mul_pos hden h1eps) hden]
              calc cb * den ≤ ((1 + ε) * cl) * den := mul_le_mul_of_nonneg_right hcb_le hden.le
                _ = cl * (den * (1 + ε)) := by ring
            · change cl / den ≤ (1 + ε) * (cb / den)
              rw [mul_div_assoc', div_le_div_iff₀ hden hden]
              exact mul_le_mul_of_nonneg_right hcl_le hden.le
          have hB_card := hbiased (m + 1) (fun _ ↦ Fin (4 * k) → Bool)
            (fun _ ↦ by simpa using h2_le_ck) Y hY_ge B hB_biased
          have hbad_eq_B : badIdx.card = B.card :=
            (Finset.card_image_of_injective badIdx (optFinEquiv m).injective).symm
          have hJL_ge : (m : ℝ) / (2 * (ck : ℝ)) ≤ ((JL bitsA).card : ℝ) := by
            have hsub : (Finset.univ.filter fun i : Fin m ↦ bitsA i = lbBit k).card ≤
                (JL bitsA).card := by
              refine Finset.card_le_card_of_injOn some (fun i hi ↦ ?_)
                (fun _ _ _ _ h ↦ Option.some.inj h)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
            rw [isBalancedA_iff] at hbal
            exact hbal.trans (by exact_mod_cast hsub)
          have hJL_pos_r : (0 : ℝ) < ((JL bitsA).card : ℝ) := by exact_mod_cast hJL_pos bitsA
          rw [div_le_iff₀ hJL_pos_r]
          calc (badIdx.card : ℝ)
              = (B.card : ℝ) := by exact_mod_cast hbad_eq_B
            _ ≤ (ε / (5 * (ck : ℝ))) * ((m + 1 : ℕ) : ℝ) := hB_card
            _ ≤ (ε / 2) * ((m : ℝ) / (2 * (ck : ℝ))) := hβ_bound
            _ ≤ (ε / 2) * ((JL bitsA).card : ℝ) := mul_le_mul_of_nonneg_left hJL_ge (by positivity)
        · have h0 : badIdx.card = 0 :=
            Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne_bad)
          change (badIdx.card : ℝ) / ((JL bitsA).card : ℝ) ≤ ε / 2
          rw [h0, Nat.cast_zero, zero_div]
          positivity
      · have h0 : ((JL bitsA).filter fun idx ↦
            IsLBad hk uM vL ε δ ((swapSlotAD hk m idx).trans τ) ∧
              IsBalancedA k m bitsA).card = 0 := by
          simp [hbal]
        rw [h0, Nat.cast_zero, zero_div]
        positivity
    let ind (p : Equiv.Perm (Fin (nParam k m)) × (Fin m → Equiv.Perm (Fin (4 * k))) ×
        (Fin m → Fin (4 * k) → Bool)) : ℝ :=
      if IsLBad hk uM vL ε δ p.1 ∧ IsBalancedA k m p.2.2 then 1 else 0
    have hswap_sum : ∑ p ∈ P, ind p =
        ∑ p ∈ P, (∑ idx ∈ JL p.2.2, ind ((swapSlotAD hk m idx).trans p.1, p.2.1, p.2.2)) /
          ((JL p.2.2).card : ℝ) := by
      have hLHS : ∑ p ∈ P, ind p =
          ∑ p ∈ P, ∑ _idx ∈ JL p.2.2, ind p / ((JL p.2.2).card : ℝ) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hpos : ((JL p.2.2).card : ℝ) ≠ 0 := by exact_mod_cast (hJL_pos p.2.2).ne'
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hpos]
      rw [hLHS]
      simp_rw [Finset.sum_div]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij
        (fun x _ ↦ ⟨((swapSlotAD hk m x.2).trans x.1.1, x.1.2.1, x.1.2.2), x.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨⟨τ, πB, bitsA⟩, idx⟩ hx
        rcases Finset.mem_sigma.mp hx with ⟨hp, hidx⟩
        have hP' := (mem_genSet_iff hk m M L _).mp hp
        have hidx_eq : ∀ i₀, idx = some i₀ → bitsA i₀ = lbBit k := by
          intro i₀ h
          have hm := (Finset.mem_filter.mp hidx).2
          rw [h] at hm
          exact hm
        refine Finset.mem_sigma.mpr ⟨(mem_genSet_iff hk m M L _).mpr ⟨?_, ?_⟩, hidx⟩
        · rw [buildMatching_swapSlotAD_m3]; exact hP'.1
        · rw [buildLabeling_swapSlotAD_l3 hk τ bitsA idx hidx_eq]; exact hP'.2
      · rintro ⟨⟨τ₁, πB₁, bitsA₁⟩, idx₁⟩ _ ⟨⟨τ₂, πB₂, bitsA₂⟩, idx₂⟩ _ heq
        have hidx : idx₁ = idx₂ := by simpa using congrArg Sigma.snd heq
        subst hidx
        have hfst : ((swapSlotAD hk m idx₁).trans τ₁, πB₁, bitsA₁) =
            ((swapSlotAD hk m idx₁).trans τ₂, πB₂, bitsA₂) := by
          simpa using congrArg Sigma.fst heq
        have hτ : τ₁ = τ₂ := by
          have := congrArg (fun σ ↦ (swapSlotAD hk m idx₁).trans σ) (congrArg Prod.fst hfst)
          simpa [swapSlotAD_involutive] using this
        have h2 := congrArg Prod.snd hfst
        exact Sigma.ext (Prod.ext hτ h2) (HEq.rfl)
      · rintro ⟨⟨τ, πB, bitsA⟩, idx⟩ hx
        rcases Finset.mem_sigma.mp hx with ⟨hp, hidx⟩
        have hP' := (mem_genSet_iff hk m M L _).mp hp
        have hidx_eq : ∀ i₀, idx = some i₀ → bitsA i₀ = lbBit k := by
          intro i₀ h
          have hm := (Finset.mem_filter.mp hidx).2
          rw [h] at hm
          exact hm
        refine ⟨⟨((swapSlotAD hk m idx).trans τ, πB, bitsA), idx⟩,
          Finset.mem_sigma.mpr ⟨(mem_genSet_iff hk m M L _).mpr ⟨?_, ?_⟩, hidx⟩, ?_⟩
        · rw [buildMatching_swapSlotAD_m3]; exact hP'.1
        · rw [buildLabeling_swapSlotAD_l3 hk τ bitsA idx hidx_eq]; exact hP'.2
        · simp [swapSlotAD_involutive]
      · rintro ⟨⟨τ, πB, bitsA⟩, idx⟩ _
        simp [swapSlotAD_involutive]
    have hPpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hPne
    have hcard_ind :
        ((P.filter fun p ↦ IsLBad hk uM vL ε δ p.1 ∧ IsBalancedA k m p.2.2).card : ℝ) =
        ∑ p ∈ P, ind p := by
      simp [ind, Finset.sum_boole]
    rw [hcard_ind, hswap_sum, div_le_iff₀ hPpos]
    calc ∑ p ∈ P, (∑ idx ∈ JL p.2.2, ind ((swapSlotAD hk m idx).trans p.1, p.2.1, p.2.2)) /
            ((JL p.2.2).card : ℝ)
        ≤ ∑ _p ∈ P, (ε / 2) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hsum_eq : ∑ idx ∈ JL p.2.2, ind ((swapSlotAD hk m idx).trans p.1, p.2.1, p.2.2) =
              (((JL p.2.2).filter fun idx ↦
                IsLBad hk uM vL ε δ ((swapSlotAD hk m idx).trans p.1) ∧
                IsBalancedA k m p.2.2).card : ℝ) := by
            simp [ind, Finset.sum_boole]
          rw [hsum_eq]
          exact hexchange p hp
      _ = (ε / 2) * (P.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Part 2: Symmetric proof of `lem:Mbad`
  · intro _ _ M L hPne
    let P := genSet hk m M L
    let JM (πB : Fin m → Equiv.Perm (Fin (4 * k))) : Finset (Option (Fin m)) :=
      Finset.univ.filter fun idx : Option (Fin m) ↦
        match idx with
        | none => True
        | some i₀ => πB i₀ = flipHalf k
    have hJM_pos : ∀ πB, 0 < (JM πB).card := fun πB ↦
      Finset.card_pos.mpr ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩⟩
    have hexchange : ∀ p ∈ P,
        (((JM p.2.1).filter fun idx ↦
          IsMBad hk uM vL ε δ ((swapSlotBD hk m idx).trans p.1) ∧
            IsBalancedB k m p.2.1).card : ℝ) /
          ((JM p.2.1).card : ℝ) ≤ ε / 2 := by
      intro ⟨τ, πB, bitsA⟩ _
      by_cases hbal : IsBalancedB k m πB
      · let badIdx := (JM πB).filter fun idx ↦
          IsMBad hk uM vL ε δ ((swapSlotBD hk m idx).trans τ) ∧ IsBalancedB k m πB
        by_cases hne_bad : badIdx.Nonempty
        · rcases hne_bad with ⟨j, hj⟩
          have hj_bad : IsMBad hk uM vL ε δ ((swapSlotBD hk m j).trans τ) :=
            (Finset.mem_filter.mp hj).2.1
          have hnot_small : ¬ IsSmall hk uM vL δ ((swapSlotBD hk m j).trans τ) :=
            ((isMBad_iff hk uM vL ε δ _).mp hj_bad).2
          have hpM_gt : (2 : ℝ) ^ (-δ * (m : ℝ)) <
              pM hk uM ((swapSlotBD hk m j).trans τ) (m3Local k) (m3Local_isOddRed k) := by
            rw [isSmall_iff] at hnot_small
            push Not at hnot_small
            exact hnot_small.1
          let Y : Finset (Fin (m + 1) → Equiv.Perm (Fin (4 * k))) :=
            Finset.univ.filter fun x ↦ uM (buildMatchingProd hk τ x) = true
          have hY_ge : (2 : ℝ) ^ (-δ₀ * ((m + 1 : ℕ) : ℝ)) *
              (Fintype.card (Fin (m + 1) → Equiv.Perm (Fin (4 * k))) : ℝ) ≤ (Y.card : ℝ) := by
            have hslice := card_filter_pM_swapBD_eq_slice hk uM τ j (flipHalf k)
            have hsub : (Y.filter fun x ↦ x (optFinEquiv m j) = flipHalf k).card ≤ Y.card :=
              Finset.card_filter_le _ _
            have hpM_eq : pM hk uM ((swapSlotBD hk m j).trans τ) (m3Local k)
                (m3Local_isOddRed k) =
                ((Y.filter fun x ↦ x (optFinEquiv m j) = flipHalf k).card : ℝ) /
                ((ck ^ m : ℕ) : ℝ) := by
              rw [← hslice, pM_eq_card_div]
              congr 3
              ext pB
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have heq : (⟨buildMatching hk ((swapSlotBD hk m j).trans τ) pB (m3Local k),
                  buildMatching_isOddRed hk _ pB (m3Local_isOddRed k)⟩ :
                  OddRedMatching (nParam k m)) =
                ⟨buildMatching hk ((swapSlotBD hk m j).trans τ) pB (localMOfPerm k (flipHalf k)),
                  buildMatching_isOddRed hk _ pB
                    (isOddRed_of_consistentLocalM
                      (isConsistentLocalM_localMOfPerm k (flipHalf k)))⟩ :=
                Subtype.ext (congrArg (buildMatching hk _ pB) (localMOfPerm_flipHalf k).symm)
              rw [heq]
            have hcardX : (Fintype.card (Fin (m + 1) → Equiv.Perm (Fin (4 * k))) : ℝ) =
                (ck : ℝ) * ((ck ^ m : ℕ) : ℝ) := by
              simp [ck, Fintype.card_perm, pow_succ', Nat.cast_mul, Nat.cast_pow]
            have hslice_ge : (2 : ℝ) ^ (-δ * (m : ℝ)) * ((ck ^ m : ℕ) : ℝ) ≤
                ((Y.filter fun x ↦ x (optFinEquiv m j) = flipHalf k).card : ℝ) := by
              rw [hpM_eq] at hpM_gt
              have hden : (0 : ℝ) < ((ck ^ m : ℕ) : ℝ) := by positivity
              exact ((lt_div_iff₀ hden).mp hpM_gt).le
            calc (2 : ℝ) ^ (-δ₀ * ((m + 1 : ℕ) : ℝ)) *
                  (Fintype.card (Fin (m + 1) → Equiv.Perm (Fin (4 * k))) : ℝ)
                = (2 : ℝ) ^ (-δ₀ * ((m + 1 : ℕ) : ℝ)) * (ck : ℝ) * ((ck ^ m : ℕ) : ℝ) := by
                  rw [hcardX]; ring
              _ ≤ ((2 : ℝ) ^ (-δ * (m : ℝ)) / (ck : ℝ)) * (ck : ℝ) * ((ck ^ m : ℕ) : ℝ) := by
                  have h1 : (2 : ℝ) ^ (-δ₀ * ((m + 1 : ℕ) : ℝ)) * (ck : ℝ) ≤
                      ((2 : ℝ) ^ (-δ * (m : ℝ)) / (ck : ℝ)) * (ck : ℝ) :=
                    mul_le_mul_of_nonneg_right hpow_step hck_pos.le
                  exact mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = (2 : ℝ) ^ (-δ * (m : ℝ)) * ((ck ^ m : ℕ) : ℝ) := by field_simp [hck_pos.ne']
              _ ≤ ((Y.filter fun x ↦ x (optFinEquiv m j) = flipHalf k).card : ℝ) := hslice_ge
              _ ≤ (Y.card : ℝ) := by exact_mod_cast hsub
          let B : Finset (Fin (m + 1)) := badIdx.image (optFinEquiv m)
          have hB_biased : ∀ r ∈ B, ¬ IsUnbiasedCoord Y (ε / 3) r := by
            intro r hr
            rcases Finset.mem_image.mp hr with ⟨idx, hidx, rfl⟩
            intro hunb
            have hbad_idx : ¬ IsMGood hk uM ε ((swapSlotBD hk m idx).trans τ) :=
              ((isMBad_iff hk uM vL ε δ _).mp (Finset.mem_filter.mp hidx).2.1).1
            apply hbad_idx
            rw [isMGood_iff]
            intro MC hMC
            rcases exists_eq_localMOfPerm_of_consistent hMC with ⟨π, hMC_eq⟩
            have hpM_π : pM hk uM ((swapSlotBD hk m idx).trans τ) MC
                (isOddRed_of_consistentLocalM hMC) =
                ((Y.filter fun x ↦ x (optFinEquiv m idx) = π).card : ℝ) / ((ck ^ m : ℕ) : ℝ) := by
              rw [← card_filter_pM_swapBD_eq_slice hk uM τ idx π, pM_eq_card_div]
              congr 3
              ext pB
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have heq : (⟨buildMatching hk ((swapSlotBD hk m idx).trans τ) pB MC,
                  buildMatching_isOddRed hk _ pB
                    (isOddRed_of_consistentLocalM hMC)⟩ : OddRedMatching (nParam k m)) =
                ⟨buildMatching hk ((swapSlotBD hk m idx).trans τ) pB (localMOfPerm k π),
                  buildMatching_isOddRed hk _ pB
                    (isOddRed_of_consistentLocalM (isConsistentLocalM_localMOfPerm k π))⟩ :=
                Subtype.ext (congrArg (buildMatching hk _ pB) hMC_eq)
              rw [heq]
            have hpM_m3 : pM hk uM ((swapSlotBD hk m idx).trans τ) (m3Local k)
                (m3Local_isOddRed k) =
                ((Y.filter fun x ↦ x (optFinEquiv m idx) = flipHalf k).card : ℝ) /
                  ((ck ^ m : ℕ) : ℝ) := by
              rw [← card_filter_pM_swapBD_eq_slice hk uM τ idx (flipHalf k), pM_eq_card_div]
              congr 3
              ext pB
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have heq : (⟨buildMatching hk ((swapSlotBD hk m idx).trans τ) pB (m3Local k),
                  buildMatching_isOddRed hk _ pB (m3Local_isOddRed k)⟩ :
                  OddRedMatching (nParam k m)) =
                ⟨buildMatching hk ((swapSlotBD hk m idx).trans τ) pB (localMOfPerm k (flipHalf k)),
                  buildMatching_isOddRed hk _ pB
                    (isOddRed_of_consistentLocalM
                      (isConsistentLocalM_localMOfPerm k (flipHalf k)))⟩ :=
                Subtype.ext (congrArg (buildMatching hk _ pB) (localMOfPerm_flipHalf k).symm)
              rw [heq]
            have hY_pos : (0 : ℝ) < (Y.card : ℝ) :=
              lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
                (by exact_mod_cast Fintype.card_pos)) hY_ge
            rw [isUnbiasedCoord_iff] at hunb
            rcases hunb π with ⟨hb_lo, hb_hi⟩
            rcases hunb (flipHalf k) with ⟨hl_lo, hl_hi⟩
            let cf : ℝ := (Fintype.card (Equiv.Perm (Fin (4 * k))) : ℝ)
            let cb : ℝ := ((Y.filter fun x ↦ x (optFinEquiv m idx) = π).card : ℝ)
            let cl : ℝ := ((Y.filter fun x ↦ x (optFinEquiv m idx) = flipHalf k).card : ℝ)
            let den : ℝ := ((ck ^ m : ℕ) : ℝ)
            have hcard_f : 0 < cf := by
              dsimp only [cf]
              exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin (4 * k)))
            have hden : 0 < den := by positivity
            have h1eps3 : (0 : ℝ) < 1 + ε / 3 := by linarith
            have h1eps : (0 : ℝ) < 1 + ε := by linarith
            have hcb_pos : 0 < cb := by
              by_contra hle; push Not at hle
              have h0 : cb = 0 := le_antisymm hle (Nat.cast_nonneg _)
              have hY0 : (Y.card : ℝ) ≤ 0 := by
                calc (Y.card : ℝ) ≤ (1 + ε / 3) * (cf * cb) := hb_lo
                  _ = 0 := by rw [h0, mul_zero, mul_zero]
              linarith
            have hcb_le : cb ≤ (1 + ε) * cl := by
              have h1 : cf * cb ≤ (1 + ε) * (cf * cl) := by
                calc cf * cb ≤ (1 + ε / 3) * (Y.card : ℝ) := hb_hi
                  _ ≤ (1 + ε / 3) * ((1 + ε / 3) * (cf * cl)) :=
                      mul_le_mul_of_nonneg_left hl_lo h1eps3.le
                  _ = (1 + ε / 3) ^ 2 * (cf * cl) := by ring
                  _ ≤ (1 + ε) * (cf * cl) :=
                      mul_le_mul_of_nonneg_right h1eps_sq
                        (mul_nonneg hcard_f.le (Nat.cast_nonneg _))
              exact le_of_mul_le_mul_left (by simpa only [mul_left_comm cf] using h1) hcard_f
            have hcl_le : cl ≤ (1 + ε) * cb := by
              have h1 : cf * cl ≤ (1 + ε) * (cf * cb) := by
                calc cf * cl ≤ (1 + ε / 3) * (Y.card : ℝ) := hl_hi
                  _ ≤ (1 + ε / 3) * ((1 + ε / 3) * (cf * cb)) :=
                      mul_le_mul_of_nonneg_left hb_lo h1eps3.le
                  _ = (1 + ε / 3) ^ 2 * (cf * cb) := by ring
                  _ ≤ (1 + ε) * (cf * cb) :=
                      mul_le_mul_of_nonneg_right h1eps_sq (mul_nonneg hcard_f.le hcb_pos.le)
              exact le_of_mul_le_mul_left (by simpa only [mul_left_comm cf] using h1) hcard_f
            rw [hpM_π, hpM_m3]
            refine ⟨mul_pos (div_pos one_pos h1eps) (div_pos hcb_pos hden), ?_, ?_⟩
            · change (1 / (1 + ε)) * (cb / den) ≤ cl / den
              rw [one_div, inv_mul_eq_div, div_div, div_le_div_iff₀ (mul_pos hden h1eps) hden]
              calc cb * den ≤ ((1 + ε) * cl) * den := mul_le_mul_of_nonneg_right hcb_le hden.le
                _ = cl * (den * (1 + ε)) := by ring
            · change cl / den ≤ (1 + ε) * (cb / den)
              rw [mul_div_assoc', div_le_div_iff₀ hden hden]
              exact mul_le_mul_of_nonneg_right hcl_le hden.le
          have hB_card := hbiased (m + 1) (fun _ ↦ Equiv.Perm (Fin (4 * k)))
            (fun _ ↦ by simp [ck, Fintype.card_perm]) Y hY_ge B hB_biased
          have hbad_eq_B : badIdx.card = B.card :=
            (Finset.card_image_of_injective badIdx (optFinEquiv m).injective).symm
          have hJM_ge : (m : ℝ) / (2 * (ck : ℝ)) ≤ ((JM πB).card : ℝ) := by
            have hsub : (Finset.univ.filter fun i : Fin m ↦ πB i = flipHalf k).card ≤
                (JM πB).card := by
              refine Finset.card_le_card_of_injOn some (fun i hi ↦ ?_)
                (fun _ _ _ _ h ↦ Option.some.inj h)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
            rw [isBalancedB_iff] at hbal
            exact hbal.trans (by exact_mod_cast hsub)
          have hJM_pos_r : (0 : ℝ) < ((JM πB).card : ℝ) := by exact_mod_cast hJM_pos πB
          rw [div_le_iff₀ hJM_pos_r]
          calc (badIdx.card : ℝ)
              = (B.card : ℝ) := by exact_mod_cast hbad_eq_B
            _ ≤ (ε / (5 * (ck : ℝ))) * ((m + 1 : ℕ) : ℝ) := hB_card
            _ ≤ (ε / 2) * ((m : ℝ) / (2 * (ck : ℝ))) := hβ_bound
            _ ≤ (ε / 2) * ((JM πB).card : ℝ) := mul_le_mul_of_nonneg_left hJM_ge (by positivity)
        · have h0 : badIdx.card = 0 :=
            Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne_bad)
          change (badIdx.card : ℝ) / ((JM πB).card : ℝ) ≤ ε / 2
          rw [h0, Nat.cast_zero, zero_div]
          positivity
      · have h0 : ((JM πB).filter fun idx ↦
            IsMBad hk uM vL ε δ ((swapSlotBD hk m idx).trans τ) ∧
              IsBalancedB k m πB).card = 0 := by
          simp [hbal]
        rw [h0, Nat.cast_zero, zero_div]
        positivity
    let ind (p : Equiv.Perm (Fin (nParam k m)) × (Fin m → Equiv.Perm (Fin (4 * k))) ×
        (Fin m → Fin (4 * k) → Bool)) : ℝ :=
      if IsMBad hk uM vL ε δ p.1 ∧ IsBalancedB k m p.2.1 then 1 else 0
    have hswap_sum : ∑ p ∈ P, ind p =
        ∑ p ∈ P, (∑ idx ∈ JM p.2.1, ind ((swapSlotBD hk m idx).trans p.1, p.2.1, p.2.2)) /
          ((JM p.2.1).card : ℝ) := by
      have hLHS : ∑ p ∈ P, ind p =
          ∑ p ∈ P, ∑ _idx ∈ JM p.2.1, ind p / ((JM p.2.1).card : ℝ) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hpos : ((JM p.2.1).card : ℝ) ≠ 0 := by exact_mod_cast (hJM_pos p.2.1).ne'
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hpos]
      rw [hLHS]
      simp_rw [Finset.sum_div]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij
        (fun x _ ↦ ⟨((swapSlotBD hk m x.2).trans x.1.1, x.1.2.1, x.1.2.2), x.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨⟨τ, πB, bitsA⟩, idx⟩ hx
        rcases Finset.mem_sigma.mp hx with ⟨hp, hidx⟩
        have hP' := (mem_genSet_iff hk m M L _).mp hp
        have hidx_eq : ∀ i₀, idx = some i₀ → πB i₀ = flipHalf k := by
          intro i₀ h
          have hm := (Finset.mem_filter.mp hidx).2
          rw [h] at hm
          exact hm
        refine Finset.mem_sigma.mpr ⟨(mem_genSet_iff hk m M L _).mpr ⟨?_, ?_⟩, hidx⟩
        · rw [buildMatching_swapSlotBD_m3 hk τ πB idx hidx_eq]; exact hP'.1
        · rw [buildLabeling_swapSlotBD_l3]; exact hP'.2
      · rintro ⟨⟨τ₁, πB₁, bitsA₁⟩, idx₁⟩ _ ⟨⟨τ₂, πB₂, bitsA₂⟩, idx₂⟩ _ heq
        have hidx : idx₁ = idx₂ := by simpa using congrArg Sigma.snd heq
        subst hidx
        have hfst : ((swapSlotBD hk m idx₁).trans τ₁, πB₁, bitsA₁) =
            ((swapSlotBD hk m idx₁).trans τ₂, πB₂, bitsA₂) := by
          simpa using congrArg Sigma.fst heq
        have hτ : τ₁ = τ₂ := by
          have := congrArg (fun σ ↦ (swapSlotBD hk m idx₁).trans σ) (congrArg Prod.fst hfst)
          simpa [swapSlotBD_involutive] using this
        have h2 := congrArg Prod.snd hfst
        exact Sigma.ext (Prod.ext hτ h2) (HEq.rfl)
      · rintro ⟨⟨τ, πB, bitsA⟩, idx⟩ hx
        rcases Finset.mem_sigma.mp hx with ⟨hp, hidx⟩
        have hP' := (mem_genSet_iff hk m M L _).mp hp
        have hidx_eq : ∀ i₀, idx = some i₀ → πB i₀ = flipHalf k := by
          intro i₀ h
          have hm := (Finset.mem_filter.mp hidx).2
          rw [h] at hm
          exact hm
        refine ⟨⟨((swapSlotBD hk m idx).trans τ, πB, bitsA), idx⟩,
          Finset.mem_sigma.mpr ⟨(mem_genSet_iff hk m M L _).mpr ⟨?_, ?_⟩, hidx⟩, ?_⟩
        · rw [buildMatching_swapSlotBD_m3 hk τ πB idx hidx_eq]; exact hP'.1
        · rw [buildLabeling_swapSlotBD_l3]; exact hP'.2
        · simp [swapSlotBD_involutive]
      · rintro ⟨⟨τ, πB, bitsA⟩, idx⟩ _
        simp [swapSlotBD_involutive]
    have hPpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hPne
    have hcard_ind :
        ((P.filter fun p ↦ IsMBad hk uM vL ε δ p.1 ∧ IsBalancedB k m p.2.1).card : ℝ) =
        ∑ p ∈ P, ind p := by
      simp [ind, Finset.sum_boole]
    rw [hcard_ind, hswap_sum, div_le_iff₀ hPpos]
    calc ∑ p ∈ P, (∑ idx ∈ JM p.2.1, ind ((swapSlotBD hk m idx).trans p.1, p.2.1, p.2.2)) /
            ((JM p.2.1).card : ℝ)
        ≤ ∑ _p ∈ P, (ε / 2) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hsum_eq : ∑ idx ∈ JM p.2.1, ind ((swapSlotBD hk m idx).trans p.1, p.2.1, p.2.2) =
              (((JM p.2.1).filter fun idx ↦
                IsMBad hk uM vL ε δ ((swapSlotBD hk m idx).trans p.1) ∧
                IsBalancedB k m p.2.1).card : ℝ) := by
            simp [ind, Finset.sum_boole]
          rw [hsum_eq]
          exact hexchange p hp
      _ = (ε / 2) * (P.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Lemma `lem:Lbad` (`parts/proof.tex:987-992`)**:
for any `k > 0` and `0 < ε < 1 / 3`, there exist `δ > 0` and `m₀` such that for all `m ≥ m₀`,
every rectangle `(uM, vL)`, and every `3`-violation pair `(M, L)` in the support of `μ₃`, the
proportion of balanced `L`-bad generator triples in `P(M, L)` is at most `ε / 2`. -/
theorem lemma_Lbad {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε < 1 / 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ m₀ : ℕ, ∀ {m : ℕ}, m₀ ≤ m →
      ∀ (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool)
        [DecidablePred (IsLBad hk uM vL ε δ)] [DecidablePred (IsBalancedA k m)]
        (M : OddRedMatching (nParam k m)) (L : ValidLabeling (nParam k m)),
        (genSet hk m M L).Nonempty →
        (((genSet hk m M L).filter fun p ↦
            IsLBad hk uM vL ε δ p.1 ∧ IsBalancedA k m p.2.2).card : ℝ) /
          ((genSet hk m M L).card : ℝ) ≤ ε / 2 := by
  rcases exists_bad_params hk hε0 hε3 with ⟨δ, hδ, m₀, _, hLM⟩
  exact ⟨δ, hδ, m₀, fun hm uM vL _ _ M L hne ↦ (hLM hm uM vL).1 M L hne⟩

/-- **Lemma `lem:Mbad` (`parts/proof.tex:993-998`)**:
for any `k > 0` and `0 < ε < 1 / 3`, there exist `δ > 0` and `m₀` such that for all `m ≥ m₀`,
every rectangle `(uM, vL)`, and every `3`-violation pair `(M, L)` in the support of `μ₃`, the
proportion of balanced `M`-bad generator triples in `P(M, L)` is at most `ε / 2`. -/
theorem lemma_Mbad {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε < 1 / 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ m₀ : ℕ, ∀ {m : ℕ}, m₀ ≤ m →
      ∀ (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool)
        [DecidablePred (IsMBad hk uM vL ε δ)] [DecidablePred (IsBalancedB k m)]
        (M : OddRedMatching (nParam k m)) (L : ValidLabeling (nParam k m)),
        (genSet hk m M L).Nonempty →
        (((genSet hk m M L).filter fun p ↦
            IsMBad hk uM vL ε δ p.1 ∧ IsBalancedB k m p.2.1).card : ℝ) /
          ((genSet hk m M L).card : ℝ) ≤ ε / 2 := by
  rcases exists_bad_params hk hε0 hε3 with ⟨δ, hδ, m₀, _, hLM⟩
  exact ⟨δ, hδ, m₀, fun hm uM vL _ _ M L hne ↦ (hLM hm uM vL).2 M L hne⟩

/-- Rewriting the average over bad `τ` of `pM(M_3) * pL(L_3)` as the fraction of sample tuples
`(τ, πB, bitsA)` with `IsBad τ` and `(M, L) ∈ R`. -/
private theorem bad_triples_lhs_eq {k m : ℕ} (hk : 0 < k)
    (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool)
    (ε δ : ℝ) [DecidablePred (IsBad hk uM vL ε δ)] :
    (∑ τ : Equiv.Perm (Fin (nParam k m)),
      if IsBad hk uM vL ε δ τ then
        pM hk uM τ (m3Local k) (m3Local_isOddRed k) *
        pL hk vL τ (l3Local k) (l3Local_isOddParityValid k)
      else 0) / (Nat.factorial (nParam k m) : ℝ) =
    ((Finset.univ.filter fun p : Equiv.Perm (Fin (nParam k m)) ×
        (Fin m → Equiv.Perm (Fin (4 * k))) × (Fin m → Fin (4 * k) → Bool) ↦
        IsBad hk uM vL ε δ p.1 ∧
        uM ⟨buildMatching hk p.1 p.2.1 (m3Local k),
            buildMatching_isOddRed hk p.1 p.2.1 (m3Local_isOddRed k)⟩ = true ∧
        vL ⟨buildLabeling hk p.1 p.2.2 (l3Local k),
            buildLabeling_isOddParityValid hk p.1 p.2.2 (l3Local_isOddParityValid k)⟩ = true).card :
      ℝ) / (sampleSpaceCard k m : ℝ) := by
  classical
  let Ω := Equiv.Perm (Fin (nParam k m)) × (Fin m → Equiv.Perm (Fin (4 * k))) ×
    (Fin m → Fin (4 * k) → Bool)
  let inRect (p : Ω) : Prop :=
    uM ⟨buildMatching hk p.1 p.2.1 (m3Local k),
        buildMatching_isOddRed hk p.1 p.2.1 (m3Local_isOddRed k)⟩ = true ∧
    vL ⟨buildLabeling hk p.1 p.2.2 (l3Local k),
        buildLabeling_isOddParityValid hk p.1 p.2.2 (l3Local_isOddParityValid k)⟩ = true
  have hnum_nat : (Finset.univ.filter fun p : Ω ↦ IsBad hk uM vL ε δ p.1 ∧ inRect p).card =
      ∑ τ : Equiv.Perm (Fin (nParam k m)),
        if IsBad hk uM vL ε δ τ then
          (Finset.univ.filter fun πB : Fin m → Equiv.Perm (Fin (4 * k)) ↦
            uM ⟨buildMatching hk τ πB (m3Local k),
              buildMatching_isOddRed hk τ πB (m3Local_isOddRed k)⟩ = true).card *
          (Finset.univ.filter fun bitsA : Fin m → Fin (4 * k) → Bool ↦
            vL ⟨buildLabeling hk τ bitsA (l3Local k),
              buildLabeling_isOddParityValid hk τ bitsA (l3Local_isOddParityValid k)⟩ = true).card
        else 0 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (s := Finset.univ.filter fun p : Ω ↦ IsBad hk uM vL ε δ p.1 ∧ inRect p)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hbad : IsBad hk uM vL ε δ τ
    · simp only [hbad, ↓reduceIte]
      rw [← Finset.card_product]
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, rfl⟩
        rcases (Finset.mem_filter.mp hp1).2.2 with ⟨hu, hv⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      · intro a ha b hb heq
        exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) heq
      · rintro ⟨πB, bitsA⟩ hmem
        rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
        exact ⟨(τ, πB, bitsA), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hbad, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩, rfl⟩, rfl⟩
    · simp only [hbad, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp heq
      rw [← heq] at hbad
      exact hbad (Finset.mem_filter.mp hp).2.1
  have hnum_real :
      ((Finset.univ.filter fun p : Ω ↦ IsBad hk uM vL ε δ p.1 ∧ inRect p).card : ℝ) =
      ∑ τ : Equiv.Perm (Fin (nParam k m)),
        if IsBad hk uM vL ε δ τ then
          ((Finset.univ.filter fun πB : Fin m → Equiv.Perm (Fin (4 * k)) ↦
            uM ⟨buildMatching hk τ πB (m3Local k),
              buildMatching_isOddRed hk τ πB (m3Local_isOddRed k)⟩ = true).card : ℝ) *
          ((Finset.univ.filter fun bitsA : Fin m → Fin (4 * k) → Bool ↦
            vL ⟨buildLabeling hk τ bitsA (l3Local k),
              buildLabeling_isOddParityValid hk τ bitsA
                (l3Local_isOddParityValid k)⟩ = true).card : ℝ)
        else 0 := by
    rw [hnum_nat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    split_ifs <;> simp
  change _ = ((Finset.univ.filter fun p : Ω ↦ IsBad hk uM vL ε δ p.1 ∧ inRect p).card : ℝ) /
    (sampleSpaceCard k m : ℝ)
  rw [hnum_real]
  simp only [pM_eq_card_div, pL_eq_card_div, sampleSpaceCard_eq, Nat.cast_mul, div_mul_div_comm]
  have hite : ∀ τ : Equiv.Perm (Fin (nParam k m)),
      (if IsBad hk uM vL ε δ τ then
        ((Finset.univ.filter fun πB : Fin m → Equiv.Perm (Fin (4 * k)) ↦
          uM ⟨buildMatching hk τ πB (m3Local k),
            buildMatching_isOddRed hk τ πB (m3Local_isOddRed k)⟩ = true).card : ℝ) *
        ((Finset.univ.filter fun bitsA : Fin m → Fin (4 * k) → Bool ↦
          vL ⟨buildLabeling hk τ bitsA (l3Local k),
            buildLabeling_isOddParityValid hk τ bitsA
              (l3Local_isOddParityValid k)⟩ = true).card : ℝ) /
        ((((Nat.factorial (4 * k)) ^ m : ℕ) : ℝ) * (((2 ^ (4 * k)) ^ m : ℕ) : ℝ))
      else 0) =
      (if IsBad hk uM vL ε δ τ then
        ((Finset.univ.filter fun πB : Fin m → Equiv.Perm (Fin (4 * k)) ↦
          uM ⟨buildMatching hk τ πB (m3Local k),
            buildMatching_isOddRed hk τ πB (m3Local_isOddRed k)⟩ = true).card : ℝ) *
        ((Finset.univ.filter fun bitsA : Fin m → Fin (4 * k) → Bool ↦
          vL ⟨buildLabeling hk τ bitsA (l3Local k),
            buildLabeling_isOddParityValid hk τ bitsA
              (l3Local_isOddParityValid k)⟩ = true).card : ℝ)
      else 0) / ((((Nat.factorial (4 * k)) ^ m : ℕ) : ℝ) * (((2 ^ (4 * k)) ^ m : ℕ) : ℝ)) := by
    intro τ; split_ifs <;> simp
  simp_rw [hite, ← Finset.sum_div, div_div]
  ring

/-- **Equation `eqn:bad` (`parts/proof.tex:396, 916`)**:
for any `k > 0` and `0 < ε < 1 / 3`, there exist `δ > 0`, `η = 1 / (16 * (4k)!) > 0`, and `m₀`
such that for all `m ≥ m₀` and every rectangle `(uM, vL)`, the contribution of bad triples to
`μ₃(R)` is at most `ε * μ₃(R) + 2 ^ (-η * m)`. -/
theorem bad_triples_bound {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε < 1 / 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ,
      ∀ {m : ℕ}, m₀ ≤ m →
        ∀ (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool)
          [DecidablePred (IsBad hk uM vL ε δ)],
          (∑ τ : Equiv.Perm (Fin (nParam k m)),
            if IsBad hk uM vL ε δ τ then
              pM hk uM τ (m3Local k) (m3Local_isOddRed k) *
              pL hk vL τ (l3Local k) (l3Local_isOddParityValid k)
            else 0) / (Nat.factorial (nParam k m) : ℝ) ≤
            ε * rectProb (mu3 hk m) uM vL + (2 : ℝ) ^ (-η * (m : ℝ)) := by
  classical
  rcases exists_bad_params hk hε0 hε3 with ⟨δ, hδ_pos, m₀, hm₀_20, hLM⟩
  let η : ℝ := 1 / (16 * (Nat.factorial (4 * k) : ℝ))
  have hη_pos : 0 < η :=
    div_pos one_pos (by exact_mod_cast Nat.mul_pos (by norm_num) (Nat.factorial_pos (4 * k)))
  refine ⟨δ, hδ_pos, η, hη_pos, m₀, fun {m} hm uM vL _ ↦ ?_⟩
  rcases hLM hm uM vL with ⟨hLbad, hMbad⟩
  let Ω := Equiv.Perm (Fin (nParam k m)) × (Fin m → Equiv.Perm (Fin (4 * k))) ×
    (Fin m → Fin (4 * k) → Bool)
  let inRect (p : Ω) : Prop :=
    uM ⟨buildMatching hk p.1 p.2.1 (m3Local k),
        buildMatching_isOddRed hk p.1 p.2.1 (m3Local_isOddRed k)⟩ = true ∧
    vL ⟨buildLabeling hk p.1 p.2.2 (l3Local k),
        buildLabeling_isOddParityValid hk p.1 p.2.2 (l3Local_isOddParityValid k)⟩ = true
  have hden_pos : (0 : ℝ) < (sampleSpaceCard k m : ℝ) := by exact_mod_cast sampleSpaceCard_pos k m
  rw [bad_triples_lhs_eq hk uM vL ε δ]
  change ((Finset.univ.filter fun p : Ω ↦ IsBad hk uM vL ε δ p.1 ∧ inRect p).card : ℝ) /
      (sampleSpaceCard k m : ℝ) ≤ _
  let balSet := Finset.univ.filter fun p : Ω ↦
    IsBad hk uM vL ε δ p.1 ∧ inRect p ∧ IsBalancedB k m p.2.1 ∧ IsBalancedA k m p.2.2
  let unbalSet := Finset.univ.filter fun p : Ω ↦
    ¬ IsBalancedB k m p.2.1 ∨ ¬ IsBalancedA k m p.2.2
  have hsplit_sub : (Finset.univ.filter fun p : Ω ↦ IsBad hk uM vL ε δ p.1 ∧ inRect p) ⊆
      balSet ∪ unbalSet := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hbad, hrect⟩
    by_cases hb : IsBalancedB k m p.2.1 ∧ IsBalancedA k m p.2.2
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad, hrect, hb.1, hb.2⟩)
    · rw [not_and_or] at hb
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
  have hsplit_le :
      ((Finset.univ.filter fun p : Ω ↦ IsBad hk uM vL ε δ p.1 ∧ inRect p).card : ℝ) /
        (sampleSpaceCard k m : ℝ) ≤
      (balSet.card : ℝ) / (sampleSpaceCard k m : ℝ) +
      (unbalSet.card : ℝ) / (sampleSpaceCard k m : ℝ) := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    exact_mod_cast (Finset.card_le_card hsplit_sub).trans (Finset.card_union_le _ _)
  have hunbal_le : (unbalSet.card : ℝ) / (sampleSpaceCard k m : ℝ) ≤ (2 : ℝ) ^ (-η * (m : ℝ)) := by
    have hcard_eq : unbalSet.card =
        Nat.factorial (nParam k m) *
          (Finset.univ.filter fun q : (Fin m → Equiv.Perm (Fin (4 * k))) ×
            (Fin m → Fin (4 * k) → Bool) ↦ ¬ IsBalancedB k m q.1 ∨ ¬ IsBalancedA k m q.2).card := by
      have heq : unbalSet = (Finset.univ : Finset (Equiv.Perm (Fin (nParam k m)))) ×ˢ
          (Finset.univ.filter fun q : (Fin m → Equiv.Perm (Fin (4 * k))) ×
            (Fin m → Fin (4 * k) → Bool) ↦ ¬ IsBalancedB k m q.1 ∨ ¬ IsBalancedA k m q.2) := by
        ext ⟨τ, q⟩
        dsimp only [unbalSet, Ω]
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]
        simp
      rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [hcard_eq, Nat.cast_mul]
    simp only [sampleSpaceCard_eq, Nat.cast_mul]
    have hfac_ne : (Nat.factorial (nParam k m) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos _).ne'
    have hsimp : (Nat.factorial (nParam k m) : ℝ) *
        ((Finset.univ.filter fun q : (Fin m → Equiv.Perm (Fin (4 * k))) ×
          (Fin m → Fin (4 * k) → Bool) ↦ ¬ IsBalancedB k m q.1 ∨ ¬ IsBalancedA k m q.2).card : ℝ) /
        ((Nat.factorial (nParam k m) : ℝ) * (((Nat.factorial (4 * k)) ^ m : ℕ) : ℝ) *
          (((2 ^ (4 * k)) ^ m : ℕ) : ℝ)) =
        ((Finset.univ.filter fun q : (Fin m → Equiv.Perm (Fin (4 * k))) ×
          (Fin m → Fin (4 * k) → Bool) ↦ ¬ IsBalancedB k m q.1 ∨ ¬ IsBalancedA k m q.2).card : ℝ) /
        ((((Nat.factorial (4 * k)) ^ m : ℕ) : ℝ) * (((2 ^ (4 * k)) ^ m : ℕ) : ℝ)) := by
      field_simp [hfac_ne]
    rw [hsimp]
    exact unbalanced_prob_le hk (hm₀_20.trans hm)
  have hbal_le :
      (balSet.card : ℝ) / (sampleSpaceCard k m : ℝ) ≤ ε * rectProb (mu3 hk m) uM vL := by
    let f : Ω → OddRedMatching (nParam k m) × ValidLabeling (nParam k m) := fun p ↦
      (⟨buildMatching hk p.1 p.2.1 (m3Local k),
          buildMatching_isOddRed hk p.1 p.2.1 (m3Local_isOddRed k)⟩,
        ⟨buildLabeling hk p.1 p.2.2 (l3Local k),
          buildLabeling_isOddParityValid hk p.1 p.2.2 (l3Local_isOddParityValid k)⟩)
    have hfib := Finset.card_eq_sum_card_fiberwise (f := f)
      (s := balSet) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [hfib, Fintype.sum_prod_type, Nat.cast_sum]
    simp_rw [Nat.cast_sum, Finset.sum_div]
    rw [rectProb_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun M _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun L _ ↦ ?_
    by_cases hML : uM M = true ∧ vL L = true
    · simp only [hML, and_self, ↓reduceIte, mu3_apply]
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      rw [← genSet_eq_filter hk m M L]
      by_cases hPne : (genSet hk m M L).Nonempty
      · have hfib_sub : (balSet.filter fun p ↦ f p = (M, L)) ⊆
            ((genSet hk m M L).filter fun p ↦
              IsLBad hk uM vL ε δ p.1 ∧ IsBalancedA k m p.2.2) ∪
            ((genSet hk m M L).filter fun p ↦
              IsMBad hk uM vL ε δ p.1 ∧ IsBalancedB k m p.2.1) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpb, hfp⟩
          rcases (Finset.mem_filter.mp hpb).2 with ⟨hbad, _, hbalB, hbalA⟩
          rcases (isBad_iff hk uM vL ε δ p.1).mp hbad with ⟨hnotG, hnotS⟩
          have hpP : p ∈ genSet hk m M L := (mem_genSet_iff hk m M L p).mpr
            ⟨congrArg Subtype.val (congrArg Prod.fst hfp),
              congrArg Subtype.val (congrArg Prod.snd hfp)⟩
          have hdisj : ¬ IsMGood hk uM ε p.1 ∨ ¬ IsLGood hk vL ε p.1 := by
            rw [isGood_iff] at hnotG
            exact not_and_or.mp hnotG
          rcases hdisj with hnm | hnl
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hpP, (isMBad_iff hk uM vL ε δ p.1).mpr ⟨hnm, hnotS⟩, hbalB⟩)
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hpP, (isLBad_iff hk uM vL ε δ p.1).mpr ⟨hnl, hnotS⟩, hbalA⟩)
        have hPpos : (0 : ℝ) < ((genSet hk m M L).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hPne
        have hL := (div_le_iff₀ hPpos).mp (hLbad M L hPne)
        have hM := (div_le_iff₀ hPpos).mp (hMbad M L hPne)
        have hcard_le : ((balSet.filter fun p ↦ f p = (M, L)).card : ℝ) ≤
            (((genSet hk m M L).filter fun p ↦
              IsLBad hk uM vL ε δ p.1 ∧ IsBalancedA k m p.2.2).card : ℝ) +
            (((genSet hk m M L).filter fun p ↦
              IsMBad hk uM vL ε δ p.1 ∧ IsBalancedB k m p.2.1).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hfib_sub).trans (Finset.card_union_le _ _)
        linarith
      · have h0 : (balSet.filter fun p ↦ f p = (M, L)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p _ hfp
          apply hPne
          exact ⟨p, (mem_genSet_iff hk m M L p).mpr
            ⟨congrArg Subtype.val (congrArg Prod.fst hfp),
              congrArg Subtype.val (congrArg Prod.snd hfp)⟩⟩
        rw [h0, Nat.cast_zero]
        positivity
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hML), mul_zero]
      have h0 : (balSet.filter fun p ↦ f p = (M, L)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hfp
        have hrect := (Finset.mem_filter.mp hp).2.2.1
        have hM1 : (f p).1 = M := congrArg Prod.fst hfp
        have hL1 : (f p).2 = L := congrArg Prod.snd hfp
        exact hML ⟨hM1 ▸ hrect.1, hL1 ▸ hrect.2⟩
      rw [h0, Nat.cast_zero, zero_div]
  linarith

end Papers.arxiv_2211_09106
