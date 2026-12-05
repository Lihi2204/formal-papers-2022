/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work): Deepak Bal, Alan Frieze, and Paweł Prałat,
"Rainbow spanning trees in randomly coloured $G_{k-out}$", arXiv:2210.01327 (v1),
https://arxiv.org/abs/2210.01327. Copyright © 2022 Deepak Bal, Alan Frieze, and Paweł Prałat.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). This Lean 4 formalization is an
AI-generated adaptation with modifications of the original preprint, provided without warranties
(CC BY 4.0 Section 5) and without endorsement by the authors.
-/

public import Papers.arxiv_2210_01327.Defs
public import Papers.arxiv_2210_01327.BadColorEvents
public import Papers.arxiv_2210_01327.ExpansionSmall

import Papers.arxiv_2210_01327.CyclesAndStructure
import Papers.arxiv_2210_01327.OutGraphProb
import Papers.arxiv_2210_01327.SmallBadColors
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Generalized Medium Bad-Colour Regime for $G_{k,q}(n)$ ($k \ge 3$)

Formalizes the generalized medium bad-colour regime for fixed $k \ge 3$ uniformly over
$n - 1 \le q < k n$ and $\lfloor n / (200 k^2) \rfloor + 1 \le \ell' \le n - m_0(n, k)$
from Deepak Bal, Alan Frieze, and Paweł Prałat, *Rainbow spanning trees in randomly coloured
$G_{k-out}$* (`arXiv:2210.01327v1`), establishing `choose_pow_le_choose_mul`,
`medium_regime_general_tendsto_zero`, and `not_mem_badColorEvent_medium_general_whp`.

## Source correspondence

- `Rkout.tex` (generalized medium regime for $k \ge 3$).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Graph

namespace Papers.arxiv_2210_01327

open Graph
open scoped Papers.arxiv_2210_01327

/-! ### Binomial Inequalities and Token-Slot Avoidance Probability -/

section Combinatorics

/-- Binomial power inequality `(n.choose w) ^ k ≤ (k * n).choose (k * w)` via `k`-tuple
subset embedding into `Fin n × Fin k`. -/
theorem choose_pow_le_choose_mul (n k w : ℕ) :
    (n.choose w) ^ k ≤ (k * n).choose (k * w) := by
  classical
  let Dom := Fin k → {s : Finset (Fin n) // s ∈ (univ : Finset (Fin n)).powersetCard w}
  let Cod := {T : Finset (Fin n × Fin k) //
    T ∈ (univ : Finset (Fin n × Fin k)).powersetCard (k * w)}
  let φ (g : Dom) : Cod :=
    ⟨univ.filter fun p : Fin n × Fin k ↦ p.1 ∈ (g p.2).1,
      mem_powersetCard.mpr ⟨subset_univ _, by
        rw [card_filter, Fintype.sum_prod_type_right]
        calc ∑ j : Fin k, ∑ x : Fin n, (if x ∈ (g j).1 then 1 else 0)
            = ∑ j : Fin k, (g j).1.card := sum_congr rfl fun j _ ↦ by
              rw [← card_filter]; congr 1; ext x; simp
          _ = k * w := by
              rw [sum_congr rfl fun j _ ↦ (mem_powersetCard.mp (g j).2).2,
                sum_const, card_univ, Fintype.card_fin, smul_eq_mul]⟩⟩
  have hφ_inj : Function.Injective φ := fun g₁ g₂ h ↦ funext fun j ↦
    Subtype.ext <| Finset.ext fun x ↦ by
      have hp := congrArg (fun T : Cod ↦ (x, j) ∈ T.1) h
      simpa [φ] using hp
  have hcard := Fintype.card_le_of_injective φ hφ_inj
  rwa [Fintype.card_fun, Fintype.card_coe, card_powersetCard, card_univ,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, card_powersetCard,
    card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm n k] at hcard

private lemma nat_pow_le_choose_mul_pow {n r : ℕ} (hr : r ≤ n) :
    n ^ r ≤ n.choose r * r ^ r := by
  have hfac : r.factorial = ∏ i ∈ range r, (r - i) := by
    induction r with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, ih (by omega), prod_range_succ', Nat.sub_zero, mul_comm]
      exact congrArg (· * (m + 1)) (prod_congr rfl fun _ _ ↦ by omega)
  have hprod : n ^ r * r.factorial ≤ r ^ r * n.descFactorial r := by
    have hr1 : n ^ r = ∏ _i ∈ range r, n := by simp
    have hr2 : r ^ r = ∏ _i ∈ range r, r := by simp
    rw [hfac, hr1, hr2, Nat.descFactorial_eq_prod_range, ← prod_mul_distrib, ← prod_mul_distrib]
    refine Finset.prod_le_prod fun i hi ↦ ?_
    have hi_lt : i < r := mem_range.mp hi
    zify [hi_lt.le, hi_lt.le.trans hr]; nlinarith
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod
  exact Nat.le_of_mul_le_mul_right (hprod.trans_eq (by ring)) (Nat.factorial_pos r)

private lemma colorAssign_superset_prob_le {n k w d : ℕ} (hw : w ≤ n)
    (K : Finset (Fin (k * n))) (hK : K.card = k * w + d)
    (W : Finset (Fin n)) (hW : W.card = w) :
    ((univ.filter fun π : ColorAssign n k ↦
        W ×ˢ (univ : Finset (Fin k)) ⊆ K.image π).card : ℝ) /
      (Fintype.card (ColorAssign n k) : ℝ) ≤
      ((k * n).choose d : ℝ) / ((n.choose w : ℝ) ^ k) := by
  classical
  let U : Finset (Fin n × Fin k) := W ×ˢ (univ : Finset (Fin k))
  have hU : U.card = k * w := by rw [card_product, hW, card_univ, Fintype.card_fin, mul_comm]
  have hkn_u : k * w + d ≤ k * n := hK ▸ (card_le_univ K).trans_eq (Fintype.card_fin _)
  have hkw_kn : k * w ≤ k * n := by omega
  have hsub : univ.filter (fun π : ColorAssign n k ↦ U ⊆ K.image π) ⊆
      (K.powersetCard (k * w)).biUnion fun A ↦
        univ.filter fun π : ColorAssign n k ↦ A.image π = U := fun π hπ ↦ by
    refine mem_biUnion.mpr ⟨U.image π.symm, mem_powersetCard.mpr ⟨fun i hi ↦ ?_, by
      rw [card_image_of_injective _ π.symm.injective, hU]⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      obtain ⟨j, hj, hjx⟩ := mem_image.mp ((mem_filter.mp hπ).2 hx)
      simpa [← hjx] using hj
    · ext x; simp only [mem_image]
      refine ⟨fun ⟨i, ⟨y, hy, hyi⟩, hix⟩ ↦ ?_, fun hx ↦ ⟨π.symm x, ⟨x, hx, rfl⟩, by simp⟩⟩
      rw [← hyi, Equiv.apply_symm_apply] at hix; subst hix; exact hy
  have hfib (A : Finset (Fin (k * n))) (hA : A ∈ K.powersetCard (k * w)) :
      (univ.filter fun π : ColorAssign n k ↦ A.image π = U).card ≤
        (k * w).factorial * (k * n - k * w).factorial := by
    have hAc := (mem_powersetCard.mp hA).2
    have hinj : (univ.filter fun π : ColorAssign n k ↦ A.image π = U).card ≤
        (univ.filter fun g : Fin (k * n) ↪ Fin n × Fin k ↦
          (∀ a ∈ A, g a ∈ U) ∧ (∀ a ∉ A, g a ∉ U)).card :=
      card_le_card_of_injOn Equiv.toEmbedding (fun π hπ ↦ mem_filter.mpr ⟨mem_univ _,
        fun a ha ↦ (mem_filter.mp hπ).2 ▸ mem_image_of_mem _ ha, fun a ha hm ↦ by
          rw [← (mem_filter.mp hπ).2] at hm
          obtain ⟨b, hb, heq⟩ := mem_image.mp hm; exact ha (π.injective heq ▸ hb)⟩)
        (fun _ _ _ _ h ↦ Equiv.toEmbedding_injective h)
    have hsp := card_filter_emb_split_le A U
    simp only [hAc, hU, Fintype.card_prod, Fintype.card_fin, mul_comm n k,
      Nat.descFactorial_self] at hsp
    exact hinj.trans (by convert hsp)
  have hnum_kn : (univ.filter fun π : ColorAssign n k ↦ U ⊆ K.image π).card ≤
      (k * n).choose d * ((k * w).factorial * (k * n - k * w).factorial) := by
    calc (univ.filter fun π : ColorAssign n k ↦ U ⊆ K.image π).card
        ≤ ∑ A ∈ K.powersetCard (k * w),
            (univ.filter fun π : ColorAssign n k ↦ A.image π = U).card :=
          (Finset.card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _A ∈ K.powersetCard (k * w), (k * w).factorial * (k * n - k * w).factorial :=
          sum_le_sum hfib
      _ = (k * w + d).choose d * ((k * w).factorial * (k * n - k * w).factorial) := by
          rw [sum_const, smul_eq_mul, card_powersetCard, hK,
            ← Nat.choose_symm (by omega : d ≤ k * w + d), Nat.add_sub_cancel_right]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_le_choose d hkn_u)
  have hden : Fintype.card (ColorAssign n k) =
      (k * n).choose (k * w) * ((k * w).factorial * (k * n - k * w).factorial) := by
    let e₀ : Fin n × Fin k ≃ Fin (k * n) := Fintype.equivOfCardEq (by simp [mul_comm])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e₀), Fintype.card_perm,
      Fintype.card_fin, ← Nat.choose_mul_factorial_mul_factorial hkw_kn, mul_assoc]
  have hfac_pos : (0 : ℝ) < (((k * w).factorial * (k * n - k * w).factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have hpow : (n.choose w : ℝ) ^ k ≤ ((k * n).choose (k * w) : ℝ) := by
    exact_mod_cast choose_pow_le_choose_mul n k w
  have hch_pos : (0 : ℝ) < (n.choose w : ℝ) ^ k :=
    pow_pos (Nat.cast_pos.mpr (Nat.choose_pos hw)) k
  calc ((univ.filter fun π : ColorAssign n k ↦ U ⊆ K.image π).card : ℝ) /
        (Fintype.card (ColorAssign n k) : ℝ)
      ≤ (((k * n).choose d : ℝ) *
          (((k * w).factorial * (k * n - k * w).factorial : ℕ) : ℝ)) /
          (((k * n).choose (k * w) : ℝ) *
            (((k * w).factorial * (k * n - k * w).factorial : ℕ) : ℝ)) := by
          rw [hden, Nat.cast_mul]; gcongr; exact_mod_cast hnum_kn
    _ = ((k * n).choose d : ℝ) / ((k * n).choose (k * w) : ℝ) :=
          mul_div_mul_right _ _ hfac_pos.ne'
    _ ≤ ((k * n).choose d : ℝ) / ((n.choose w : ℝ) ^ k) := by gcongr

private lemma nat_choose_down_ratio_le {n j w r : ℕ} (hjw : j ≤ w) (hwr : w + r ≤ n)
    (hr : 1 ≤ r) (M : ℕ) (hM : n ≤ M * r) :
    n.choose j ≤ M ^ (w - j) * n.choose w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjw; clear hjw
  rw [show j + d - j = d by omega]
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : n.choose (j + d) ≤ M * n.choose (j + d + 1) := by
      have hmul : n.choose (j + d) * (n - (j + d)) = n.choose (j + d + 1) * (j + d + 1) :=
        (Nat.choose_succ_right_eq n (j + d)).symm
      have h1 : n.choose (j + d) * (n - (j + d)) ≤ (M * n.choose (j + d + 1)) * (n - (j + d)) :=
        calc n.choose (j + d) * (n - (j + d)) = n.choose (j + d + 1) * (j + d + 1) := hmul
          _ ≤ n.choose (j + d + 1) * n := Nat.mul_le_mul_left _ (by omega)
          _ ≤ n.choose (j + d + 1) * (M * r) := Nat.mul_le_mul_left _ hM
          _ ≤ n.choose (j + d + 1) * (M * (n - (j + d))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left M (by omega))
          _ = (M * n.choose (j + d + 1)) * (n - (j + d)) := by ring
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
    calc n.choose j ≤ M ^ d * n.choose (j + d) := ih (by omega)
      _ ≤ M ^ d * (M * n.choose (j + d + 1)) := Nat.mul_le_mul_left _ hstep
      _ = M ^ (d + 1) * n.choose (j + d + 1) := by rw [pow_succ]; ring

private lemma nat_choose_up_ratio_le {n w j : ℕ} (hw1 : 1 ≤ w) (hwj : w ≤ j) (hjn : j ≤ n)
    {G : ℝ} (hGw : (n : ℝ) ≤ G * (w : ℝ)) :
    (n.choose j : ℝ) ≤ G ^ (j - w) * (n.choose w : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hwj; clear hwj
  rw [show w + d - w = d by omega]
  induction d with
  | zero => simp
  | succ d ih =>
    have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw1
    have hG_nonneg : 0 ≤ G := by nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    have hmul : (n.choose (w + d + 1) : ℝ) * ((w + d + 1 : ℕ) : ℝ) =
        (n.choose (w + d) : ℝ) * ((n - (w + d) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n (w + d)
    have hstep : (n.choose (w + d + 1) : ℝ) ≤ G * (n.choose (w + d) : ℝ) := by
      have h1 : (n.choose (w + d + 1) : ℝ) * (w : ℝ) ≤
          (n.choose (w + d + 1) : ℝ) * ((w + d + 1 : ℕ) : ℝ) := by
        gcongr; exact_mod_cast (by omega : w ≤ w + d + 1)
      have h2 : (n.choose (w + d) : ℝ) * ((n - (w + d) : ℕ) : ℝ) ≤
          (n.choose (w + d) : ℝ) * (n : ℝ) := by gcongr; exact_mod_cast Nat.sub_le n (w + d)
      have h3 : (n.choose (w + d + 1) : ℝ) * (w : ℝ) ≤
          (G * (n.choose (w + d) : ℝ)) * (w : ℝ) :=
        calc (n.choose (w + d + 1) : ℝ) * (w : ℝ) ≤ (n.choose (w + d) : ℝ) * (n : ℝ) :=
              h1.trans (hmul.symm ▸ h2)
          _ ≤ (n.choose (w + d) : ℝ) * (G * (w : ℝ)) := by gcongr
          _ = (G * (n.choose (w + d) : ℝ)) * (w : ℝ) := by ring
      exact le_of_mul_le_mul_right h3 hw_pos
    calc (n.choose (w + d + 1) : ℝ) ≤ G * (n.choose (w + d) : ℝ) := hstep
      _ ≤ G * (G ^ d * (n.choose w : ℝ)) := mul_le_mul_of_nonneg_left (ih (by omega)) hG_nonneg
      _ = G ^ (d + 1) * (n.choose w : ℝ) := by rw [pow_succ]; ring

end Combinatorics

/-! ### Isolated-Vertex Extraction and Equitable Colour Counts -/

section Extraction

private abbrev colorTokens (N q : ℕ) (hq : 0 < q) (S : Finset (Fin q)) : Finset (Fin N) :=
  univ.filter fun i ↦ equitableColor N q hq i ∈ S

private def cycGoodEvent (n k : ℕ) : Set (OutChoice n k) :=
  {S | ∀ F : Finset (Finset (Fin n)), (F : Set (Finset (Fin n))).PairwiseDisjoint id →
    (∀ C ∈ F, ∃ (v : Fin n) (p : (outGraph S).Walk v v), p.IsCycle ∧ p.support.toFinset ⊆ C) →
    (F.card : ℝ) ≤ 3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / Real.log (n : ℝ)}

private def Jset (n k q j₁ j₂ : ℕ) : Finset (Finset (Fin q)) :=
  if q ≤ n then (if j₁ = 0 then (univ : Finset (Fin q)).powersetCard j₂ else ∅)
  else ((univ : Finset (Fin q)).powersetCard (j₁ + j₂)).filter fun J ↦
    (J.filter fun c : Fin q ↦ c.1 < (k * n) % q).card = j₂ ∧
    (J.filter fun c : Fin q ↦ (k * n) % q ≤ c.1).card = j₁

private lemma card_Jset_le {n k q j₁ j₂ : ℕ} (hk : 3 ≤ k) (hq : 0 < q)
    (hq_rho : k - 1 ≤ (k * n) / q) :
    (Jset n k q j₁ j₂).card ≤ n.choose j₂ * (2 * n).choose j₁ := by
  classical
  dsimp [Jset]
  split_ifs with hqn hj1
  · subst j₁; rw [card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_zero_right, mul_one]
    exact Nat.choose_le_choose j₂ hqn
  · simp
  · have hq_gt : n < q := Nat.lt_of_not_ge hqn
    have hq_mod_lt : (k * n) % q < q := Nat.mod_lt _ hq
    have hq_div_lt : (k * n) / q < k := Nat.div_lt_of_lt_mul
      ((Nat.mul_lt_mul_of_pos_left hq_gt (by omega)).trans_eq (mul_comm k q))
    have hq_div_eq : (k * n) / q = k - 1 := by omega
    have hmul_le : (k - 1) * q ≤ k * n := by
      rw [← hq_div_eq]; exact Nat.div_mul_le_self (k * n) q
    have hq2_le : (k * n) % q ≤ n := by
      have hdiv_add := Nat.div_add_mod (k * n) q
      rw [hq_div_eq] at hdiv_add
      have h1 : (k - 1) * (n + 1) ≤ (k - 1) * q := Nat.mul_le_mul_left _ hq_gt
      zify [show 1 ≤ k by omega] at hdiv_add h1 ⊢; nlinarith
    have hq_le_2n : q ≤ 2 * n := by
      by_contra hgt; push Not at hgt
      zify [show 1 ≤ k by omega] at hmul_le hgt
      have : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      nlinarith
    let Pop : Finset (Fin q) := univ.filter fun c ↦ c.1 < (k * n) % q
    let Unpop : Finset (Fin q) := univ.filter fun c ↦ (k * n) % q ≤ c.1
    have hPop_card : Pop.card = (k * n) % q :=
      (card_bij (fun c _ ↦ c.1) (fun c hc ↦ mem_range.mpr (mem_filter.mp hc).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ⟨⟨i, (mem_range.mp hi).trans hq_mod_lt⟩,
          mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩, rfl⟩)).trans (card_range _)
    have hUnpop_card : Unpop.card ≤ 2 * n :=
      ((card_le_univ _).trans_eq (Fintype.card_fin q)).trans hq_le_2n
    have hinj : (((univ : Finset (Fin q)).powersetCard (j₁ + j₂)).filter fun J ↦
        (J.filter fun c : Fin q ↦ c.1 < (k * n) % q).card = j₂ ∧
        (J.filter fun c : Fin q ↦ (k * n) % q ≤ c.1).card = j₁).card ≤
        (Pop.powersetCard j₂ ×ˢ Unpop.powersetCard j₁).card := by
      refine card_le_card_of_injOn (fun J ↦ (J ∩ Pop, J ∩ Unpop))
        (fun J hJ ↦ by
          obtain ⟨_, h2, h1⟩ := mem_filter.mp hJ
          refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, ?_⟩,
            mem_powersetCard.mpr ⟨inter_subset_right, ?_⟩⟩
          · convert h2 using 2; ext c; simp [Pop, and_comm]
          · convert h1 using 2; ext c; simp [Unpop, and_comm])
        (fun J₁ _ J₂ _ heq ↦ by
          have h1 := Prod.ext_iff.mp heq; dsimp only at h1
          have hunion (J : Finset (Fin q)) : (J ∩ Pop) ∪ (J ∩ Unpop) = J := by
            ext c; simp only [mem_union, mem_inter, Pop, Unpop, mem_filter, mem_univ, true_and]
            by_cases hc : c ∈ J <;> by_cases hlt : c.1 < (k * n) % q <;>
              simp [hc, hlt, Nat.le_of_not_lt]
          rw [← hunion J₁, ← hunion J₂, h1.1, h1.2])
    refine hinj.trans ?_
    rw [card_product, card_powersetCard, card_powersetCard, hPop_card]
    exact Nat.mul_le_mul (Nat.choose_le_choose j₂ hq2_le) (Nat.choose_le_choose j₁ hUnpop_card)

private lemma card_colorTokens_general {n k q : ℕ} (hk : 3 ≤ k) (hn : k + 2 ≤ n)
    (hq : 0 < q) (hnq : n - 1 ≤ q) (J : Finset (Fin q)) :
    (q ≤ n → k * J.card ≤ (colorTokens (k * n) q hq J).card ∧
      (colorTokens (k * n) q hq J).card ≤ k * J.card + k) ∧
    (n < q → (k * n) / q ≤ k - 1 ∧
      ((k * n) / q ≤ k - 2 → (colorTokens (k * n) q hq J).card ≤ (k - 1) * J.card) ∧
      ((k * n) / q = k - 1 →
        (colorTokens (k * n) q hq J).card +
          (J.filter fun c : Fin q ↦ (k * n) % q ≤ c.1).card = k * J.card)) := by
  classical
  have hsum : (colorTokens (k * n) q hq J).card =
      ∑ c ∈ J, (univ.filter fun i : Fin (k * n) ↦ equitableColor (k * n) q hq i = c).card := by
    refine (card_eq_sum_card_fiberwise (f := equitableColor (k * n) q hq) fun i hi ↦
      (mem_filter.mp hi).2).trans (sum_congr rfl fun c hc ↦ congrArg card ?_)
    ext i; simp only [mem_filter]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨mem_univ _, h⟩, fun ⟨_, h⟩ ↦ ⟨⟨mem_univ _, h ▸ hc⟩, h⟩⟩
  constructor
  · intro hqn
    by_cases hqn' : q = n
    · subst q
      have hdiv : (k * n) / n = k := Nat.mul_div_left k hq
      have hmod : (k * n) % n = 0 := Nat.mul_mod_left k n
      have heq : (colorTokens (k * n) n hq J).card = k * J.card := by
        rw [hsum]
        calc _ = ∑ _c ∈ J, k := sum_congr rfl fun c _ ↦ by
              rw [card_filter_equitableColor, hdiv, hmod]; simp
          _ = k * J.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    · have hqn1 : q = n - 1 := by omega
      subst q
      have hk_lt : k < n - 1 := by omega
      have hkn : k * n = (n - 1) * k + k := by zify [show 1 ≤ n by omega]; ring
      have hdiv : (k * n) / (n - 1) = k := by
        rw [hkn, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk_lt, add_zero]
      have hmod : (k * n) % (n - 1) = k := by rw [hkn, Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]
      have hpop : (J.filter fun c : Fin (n - 1) ↦ c.1 < k).card ≤ k :=
        (Finset.card_le_card (filter_subset_filter _ (subset_univ _))).trans
          ((card_le_card_of_injOn (fun c : Fin (n - 1) ↦ c.1)
            (fun _ hc ↦ mem_range.mpr (mem_filter.mp hc).2)
            (fun _ _ _ _ h ↦ Fin.ext h)).trans (card_range k).le)
      have heq : (colorTokens (k * n) (n - 1) hq J).card =
          k * J.card + (J.filter fun c : Fin (n - 1) ↦ c.1 < k).card := by
        rw [hsum]
        calc ∑ c ∈ J, (univ.filter fun i : Fin (k * n) ↦
                equitableColor (k * n) (n - 1) hq i = c).card
            = ∑ c ∈ J, (k + if c.1 < k then 1 else 0) :=
              sum_congr rfl fun c _ ↦ by
                rw [card_filter_equitableColor, hdiv, hmod]; split_ifs <;> omega
          _ = k * J.card + (J.filter fun c : Fin (n - 1) ↦ c.1 < k).card := by
              rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm J.card k, ← card_filter]
      omega
  · intro hnq'
    have hdiv_lt : (k * n) / q < k := Nat.div_lt_of_lt_mul
      ((Nat.mul_lt_mul_of_pos_left hnq' (by omega)).trans_eq (mul_comm k q))
    refine ⟨by omega, fun hρ ↦ ?_, fun hρ ↦ ?_⟩
    · rw [hsum]
      refine (sum_le_sum (g := fun _ ↦ k - 1) fun c _ ↦ ?_).trans_eq
        (by rw [sum_const, smul_eq_mul, mul_comm])
      rw [card_filter_equitableColor]; split_ifs <;> omega
    · rw [hsum]
      calc ∑ c ∈ J, (univ.filter fun i : Fin (k * n) ↦ equitableColor (k * n) q hq i = c).card
            + (J.filter fun c : Fin q ↦ (k * n) % q ≤ c.1).card
          = ∑ c ∈ J, (k - if (k * n) % q ≤ c.1 then 1 else 0) +
              ∑ c ∈ J, (if (k * n) % q ≤ c.1 then 1 else 0) := by
            congr 1
            · refine sum_congr rfl fun c _ ↦ ?_
              rw [card_filter_equitableColor, hρ]; split_ifs <;> omega
            · rw [card_filter]
        _ = ∑ _c ∈ J, k := by
            rw [← sum_add_distrib]; exact sum_congr rfl fun c _ ↦ by split_ifs <;> omega
        _ = k * J.card := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma isolated_componentCount_le {n k : ℕ} (S : OutChoice n k)
    (H : Graph (Fin n) (Fin n × Fin k)) (hHS : H ≤ outGraph S) (hV : V(H) = Set.univ) :
    H.componentCount ≤ {v : Fin n | v ∉ nonTrivialVerts H}.ncard +
      {C : H.ConnectedComponent | 2 ≤ V(C.1).ncard}.ncard := by
  classical
  have _ : Finite V(H) := by rw [hV]; infer_instance
  have _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let isoCs : Finset H.ConnectedComponent := univ.filter fun C ↦ V(C.1).ncard = 1
  let ge2Cs : Finset H.ConnectedComponent := univ.filter fun C ↦ 2 ≤ V(C.1).ncard
  have hge2_eq : {C : H.ConnectedComponent | 2 ≤ V(C.1).ncard}.ncard = ge2Cs.card := by
    rw [show {C : H.ConnectedComponent | 2 ≤ V(C.1).ncard} = (ge2Cs : Set _) from by
      ext C; simp [ge2Cs], Set.ncard_coe_finset]
  have hpart : (univ : Finset H.ConnectedComponent) = isoCs ∪ ge2Cs := by
    ext C; simp only [isoCs, ge2Cs, Finset.mem_union, mem_filter, mem_univ, true_and, true_iff]
    obtain ⟨x, hx⟩ := C.property.nonempty
    have := (Set.ncard_pos ((Set.toFinite V(H)).subset C.property.le.vertexSet_mono)).mpr ⟨x, hx⟩
    omega
  let W_iso : Finset (Fin n) := univ.filter fun v : Fin n ↦ v ∉ nonTrivialVerts H
  have hW_eq : {v : Fin n | v ∉ nonTrivialVerts H}.ncard = W_iso.card := by
    rw [show {v : Fin n | v ∉ nonTrivialVerts H} = (W_iso : Set (Fin n)) from by
      ext v; simp [W_iso], Set.ncard_coe_finset]
  rw [hge2_eq, hW_eq, componentCount_def, Nat.card_eq_fintype_card, ← card_univ, hpart,
    card_union_of_disjoint (disjoint_left.mpr fun C h1 h2 ↦ by
      have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2; omega)]
  refine Nat.add_le_add_right ?_ _
  let pickV (C : ↥isoCs) : ↥W_iso := by
    let x : Fin n := Classical.choose C.1.property.nonempty
    have hxC : x ∈ V(C.1.1) := Classical.choose_spec C.1.property.nonempty
    have hx_not_nt : x ∉ nonTrivialVerts H := fun hnt ↦ by
      obtain ⟨e, y, hlk⟩ := (mem_nonTrivialVerts_iff H x).mp hnt
      have hxy : x ≠ y := fun heq ↦ (instLooplessOutGraph S).not_isLoopAt e x
        (isLink_self_iff.mpr (Graph.IsLink.mono hHS (heq ▸ hlk)))
      have hyC : y ∈ V(C.1.1) := C.1.eq_connectedComponentOf hxC ▸
        (mem_vertexSet_connectedComponentOf_iff (hV ▸ Set.mem_univ x)).mpr hlk.reachable
      have h2 : 2 ≤ V(C.1.1).ncard := (Set.ncard_pair hxy).symm.le.trans
        (Set.ncard_le_ncard (fun z hz ↦ by rcases hz with rfl | rfl <;> assumption)
          ((Set.toFinite V(H)).subset C.1.property.le.vertexSet_mono))
      have h1 := (mem_filter.mp C.2).2; omega
    exact ⟨x, mem_filter.mpr ⟨Finset.mem_univ _, hx_not_nt⟩⟩
  rw [← Fintype.card_coe isoCs, ← Fintype.card_coe W_iso]
  exact Fintype.card_le_of_injective pickV fun C₁ C₂ heq ↦ Subtype.ext <| by
    have hx1 : (pickV C₁).1 ∈ V(C₁.1.1) := Classical.choose_spec C₁.1.property.nonempty
    have hx2 : (pickV C₂).1 ∈ V(C₂.1.1) := Classical.choose_spec C₂.1.property.nonempty
    rw [Subtype.ext_iff.mp heq] at hx1
    exact (C₁.1.eq_connectedComponentOf hx1).trans (C₂.1.eq_connectedComponentOf hx2).symm

private lemma extract_isolated_slots {n k q ℓ' : ℕ} (hk : 3 ≤ k) (hn : k + 2 ≤ n)
    (hq : 0 < q) (hnq : n - 1 ≤ q) (B : ℕ) (hB1 : 1 ≤ B) (hBm0 : k * B + B + 2 ≤ mZero n k)
    (hℓ' : ℓ' ∈ Finset.Icc (n / (200 * k ^ 2) + 1) (n - mZero n k))
    {ω : ColouredOutConfig n k}
    (hB_floor : ∀ H : Graph (Fin n) (Fin n × Fin k), H ≤ outGraph ω.1 →
      (∀ e ∈ E(H), ¬ H.IsBridge e) →
      {C : H.ConnectedComponent | 2 ≤ V(C.1).ncard}.ncard ≤ B)
    (hbad : ω ∈ badColorEvent n k q (q + ℓ' - (n - 1)) hq \
      badColorEvent n k q (q + ℓ' - (n - 1) - 1) hq) :
    k - 1 ≤ (k * n) / q ∧
    ∃ (w j₁ j₂ d : ℕ) (W : Finset (Fin n)) (J : Finset (Fin q)),
      w ∈ Finset.Icc (mZero n k + 1 - B) (n - 1 - n / (200 * k ^ 2)) ∧
      j₁ ≤ k * B ∧ j₂ ≤ n - 1 - n / (200 * k ^ 2) ∧ w ≤ j₂ + k * B ∧ j₂ ≤ w + B ∧
      d ≤ k * B ∧ W.card = w ∧ J ∈ Jset n k q j₁ j₂ ∧
      (colorTokens (k * n) q hq J).card = k * w + d ∧
      W ×ˢ (univ : Finset (Fin k)) ⊆ (colorTokens (k * n) q hq J).image ω.2 := by
  classical
  rcases Finset.mem_Icc.mp hℓ' with ⟨hℓ'_lb, hℓ'_ub⟩
  have hℓ'_pos : 1 ≤ ℓ' := Nat.succ_le_of_lt (lt_of_lt_of_le (Nat.zero_lt_succ _) hℓ'_lb)
  have hm0_lt_n : mZero n k < n := by omega
  set ℓ := q + ℓ' - (n - 1)
  have hℓ_eq : ℓ = q - (n - 1) + ℓ' := by dsimp [ℓ]; omega
  set m := n - 1 - ℓ'
  have hqm : q - ℓ = m := by dsimp [m]; rw [hℓ_eq]; omega
  obtain ⟨⟨I, hIc, hcomp⟩, hprev⟩ := hbad
  let H := (outGraph ω.1).restrict
    ((outGraph ω.1).colorEdges (colouredOutColoring hq ω) (I : Set (Fin q)))
  have hnb := no_bridges_of_min_badColorEvent hq (by omega : 1 ≤ ℓ) ω hprev hIc hcomp
  have hη : {C : H.ConnectedComponent | 2 ≤ V(C.1).ncard}.ncard ≤ B := hB_floor H restrict_le hnb
  let W : Finset (Fin n) := univ.filter fun v : Fin n ↦ v ∉ nonTrivialVerts H
  let w := W.card
  have hw_ncard : {v : Fin n | v ∉ nonTrivialVerts H}.ncard = w := by
    rw [show {v : Fin n | v ∉ nonTrivialVerts H} = (W : Set (Fin n)) from by
      ext v; simp [W], Set.ncard_coe_finset]
  have hcomp_ub := (isolated_componentCount_le ω.1 H restrict_le
    (by rw [vertexSet_restrict, vertexSet_outGraph])).trans
    (hw_ncard ▸ Nat.add_le_add_left hη w)
  have hcomp_lb : m + 2 ≤ H.componentCount := by
    change q - I.card + 2 ≤ H.componentCount at hcomp; rwa [hIc, hqm] at hcomp
  have hw_lb : mZero n k + 1 - B ≤ w := by omega
  let J : Finset (Fin q) := Iᶜ
  have hJc : J.card = m := by rw [card_compl, Fintype.card_fin, hIc, hqm]
  have hW_sub : W ×ˢ (univ : Finset (Fin k)) ⊆ (colorTokens (k * n) q hq J).image ω.2 := by
    rintro ⟨v, j⟩ hvj
    have hv_not : v ∉ nonTrivialVerts H := (mem_filter.mp (mem_product.mp hvj).1).2
    have hnot_colI : colouredOutColoring hq ω (v, j) ∉ I := fun hcI ↦ by
      have hlink : H.IsLink (v, j) v (outNeighbor ω.1 v j) := by
        rw [restrict_isLink]
        exact ⟨mem_colorEdges_iff.mpr ⟨by simp [edgeSet_outGraph], hcI⟩,
          (outGraph_isLink ω.1 (v, j) v _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      exact hv_not ((mem_nonTrivialVerts_iff H v).mpr ⟨(v, j), hlink.inc_left⟩)
    refine mem_image.mpr ⟨ω.2.symm (v, j), mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    simpa [colouredOutColoring_def, J] using hnot_colI
  have hkw_le_KJ : k * w ≤ (colorTokens (k * n) q hq J).card := by
    have hc := Finset.card_le_card hW_sub
    rwa [card_product, card_univ, Fintype.card_fin, mul_comm,
      card_image_of_injective _ ω.2.injective] at hc
  have hct := card_colorTokens_general hk hn hq hnq J
  by_cases hqn : q ≤ n
  · have hρ : k - 1 ≤ (k * n) / q := by
      have h1 : k ≤ (k * n) / q := (Nat.le_div_iff_mul_le hq).mpr (Nat.mul_le_mul_left k hqn)
      omega
    obtain ⟨_, hKJ_ub⟩ := hct.1 hqn
    rw [hJc] at hKJ_ub
    have hw_m1 : w ≤ m + 1 := by
      have hkw1 : k * w ≤ k * (m + 1) := by rw [mul_add, mul_one]; exact hkw_le_KJ.trans hKJ_ub
      exact Nat.le_of_mul_le_mul_left hkw1 (by omega : 0 < k)
    have hw_ub : w ≤ n - 1 - n / (200 * k ^ 2) := by omega
    let d := (colorTokens (k * n) q hq J).card - k * w
    have hd_le : d ≤ k * B := by
      have h1 : k * w + d ≤ k * (w + B - 1) := by
        dsimp [d]; rw [Nat.add_sub_cancel' hkw_le_KJ]
        refine hKJ_ub.trans ((by rw [mul_add, mul_one] : k * m + k = k * (m + 1)).trans_le ?_)
        exact Nat.mul_le_mul_left k (by omega)
      have h2 : k * (w + B - 1) ≤ k * w + k * B :=
        (Nat.mul_le_mul_left k (by omega : w + B - 1 ≤ w + B)).trans_eq (mul_add k w B)
      exact Nat.le_of_add_le_add_left (h1.trans h2)
    have h1kB : 1 ≤ k * B := by nlinarith
    have hJmem : J ∈ Jset n k q 0 m := by
      simp [Jset, hqn, hJc]
    have hw_le_mB : w ≤ m + k * B := hw_m1.trans (Nat.add_le_add_left h1kB m)
    have hm_le_wB : m ≤ w + B := by omega
    exact ⟨hρ, w, 0, m, d, W, J, Finset.mem_Icc.mpr ⟨hw_lb, hw_ub⟩, Nat.zero_le _, by omega,
      hw_le_mB, hm_le_wB, hd_le, rfl, hJmem, (Nat.add_sub_cancel' hkw_le_KJ).symm, hW_sub⟩
  · have hnq' : n < q := Nat.lt_of_not_ge hqn
    obtain ⟨hρ_ub, hρ_small, hρ_eq⟩ := hct.2 hnq'
    by_cases hρ_le : (k * n) / q ≤ k - 2
    · exfalso
      have hKJ := hρ_small hρ_le; rw [hJc] at hKJ
      have h1 : k * w ≤ (k - 1) * (w + B) :=
        hkw_le_KJ.trans (hKJ.trans (Nat.mul_le_mul_left _ (by omega : m ≤ w + B)))
      have hkB_eq : (k - 1) * B + B = k * B := by
        calc (k - 1) * B + B = (k - 1) * B + 1 * B := by rw [one_mul]
          _ = (k - 1 + 1) * B := (add_mul _ _ _).symm
          _ = k * B := by rw [Nat.sub_add_cancel (by omega)]
      have hw_le : w ≤ (k - 1) * B := by
        rw [show k * w = (k - 1) * w + w by zify [show 1 ≤ k by omega]; ring, mul_add] at h1
        omega
      omega
    · have hρ : (k * n) / q = k - 1 := by omega
      have heq_KJ := hρ_eq hρ; rw [hJc] at heq_KJ
      let j₂ := (J.filter fun c : Fin q ↦ c.1 < (k * n) % q).card
      let j₁ := (J.filter fun c : Fin q ↦ (k * n) % q ≤ c.1).card
      have hj12 : j₂ + j₁ = m := by
        rw [← hJc]; simpa [j₁, j₂, not_lt] using card_filter_add_card_filter_not (s := J)
          (p := fun c : Fin q ↦ c.1 < (k * n) % q)
      have hKJ_eq : (colorTokens (k * n) q hq J).card = k * m - j₁ := by omega
      have hw_le_m : w ≤ m := Nat.le_of_mul_le_mul_left
        (hkw_le_KJ.trans (hKJ_eq ▸ Nat.sub_le _ _)) (by omega : 0 < k)
      have hj1_le : j₁ ≤ k * B := by
        have h1 : j₁ ≤ k * m - k * w := by omega
        have h2 : k * m - k * w = k * (m - w) := (Nat.mul_sub k m w).symm
        exact (h1.trans_eq h2).trans (Nat.mul_le_mul_left k (by omega))
      let d := (colorTokens (k * n) q hq J).card - k * w
      have hd_le : d ≤ k * B := by
        have h1 : k * w + d ≤ k * m := by rw [Nat.add_sub_cancel' hkw_le_KJ, hKJ_eq]; omega
        have h2 : d ≤ k * m - k * w := by omega
        have h3 : k * m - k * w = k * (m - w) := (Nat.mul_sub k m w).symm
        exact (h2.trans_eq h3).trans (Nat.mul_le_mul_left k (by omega))
      have hJmem : J ∈ Jset n k q j₁ j₂ := by
        simp only [Jset, hqn, ↓reduceIte, mem_filter, mem_powersetCard]
        exact ⟨⟨subset_univ _, by omega⟩, rfl, rfl⟩
      exact ⟨by omega, w, j₁, j₂, d, W, J, Finset.mem_Icc.mpr ⟨hw_lb, by omega⟩, hj1_le,
        by omega, by omega, by omega, hd_le, rfl, hJmem,
        (Nat.add_sub_cancel' hkw_le_KJ).symm, hW_sub⟩

end Extraction

/-! ### Analytic Bounds and Main Uniform Convergence Theorems -/

section AnalyticAndMain

private lemma log_growth_arith {n k : ℕ} (hk : 3 ≤ k)
    (hn : max (200 * k ^ 2) 1000 ≤ n)
    (hG : 200 * (k : ℝ) ^ 2 ≤ Real.log (n : ℝ))
    (hL : 5400000 * (k : ℝ) ^ 2 * Real.log (2 * (k : ℝ)) ≤ Real.log (Real.log (n : ℝ))) :
    let G := Real.log (n : ℝ)
    let L := Real.log G
    0 < (n : ℝ) ∧ 0 < G ∧ 1800 ≤ G ∧ 1 ≤ Real.log (2 * (k : ℝ)) ∧ 48600000 ≤ L ∧
      300 * G ≤ (n : ℝ) / G ∧ 5 * G ≤ (n : ℝ) * L / G ∧ 10003 * L ≤ Real.exp (L / 2) ∧
      4500 / (k : ℝ) * (L ^ 2 / G) ≤ 1 / (200 * (k : ℝ) ^ 2) ∧
      ((n : ℝ) + 1) ^ 4 ≤ Real.exp (5 * G) ∧
      (15 * (k : ℝ) * Real.log (2 * (k : ℝ)) + 2) * ((n : ℝ) * L / G) ≤
        4500 / (k : ℝ) * ((n : ℝ) * L ^ 2 / G) := by
  intro G L
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG_ge : 1800 ≤ G := by linarith [show (1800 : ℝ) ≤ 200 * (k : ℝ) ^ 2 by nlinarith]
  have hG_pos : 0 < G := by linarith
  have hlog2k_ge : 1 ≤ Real.log (2 * (k : ℝ)) := by
    have h6 : Real.exp 1 ≤ 2 * (k : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_le_log (Real.exp_pos 1) h6
  have hL_ge : 48600000 ≤ L := by
    linarith [show (48600000 : ℝ) ≤ 5400000 * (k : ℝ) ^ 2 * Real.log (2 * (k : ℝ)) by nlinarith]
  have hL_pos : 0 < L := by linarith
  have hG3 : G ^ 3 / 6 ≤ (n : ℝ) := by
    have h := Real.pow_div_factorial_le_exp G hG_pos.le 3
    rw [Real.exp_log hn_pos] at h; simpa [Nat.factorial] using h
  have hnG_300 : 300 * G ≤ (n : ℝ) / G := by rw [le_div_iff₀ hG_pos]; nlinarith [sq_nonneg G]
  have h5G : 5 * G ≤ (n : ℝ) * L / G := by
    rw [le_div_iff₀ hG_pos]
    have : 5 * G ^ 2 ≤ (n : ℝ) := by nlinarith
    nlinarith [show (1 : ℝ) ≤ L by linarith]
  have hL_exp : 10003 * L ≤ Real.exp (L / 2) := by
    have h := Real.pow_div_factorial_le_exp (L / 2) (by positivity) 2
    simp only [Nat.factorial] at h
    have : L ^ 2 / 8 ≤ Real.exp (L / 2) := by
      linarith [show (L / 2) ^ 2 / ↑(2 : ℕ) = L ^ 2 / 8 by ring]
    nlinarith
  have hL3 : L ^ 3 / 6 ≤ G := by
    have h := Real.pow_div_factorial_le_exp L hL_pos.le 3
    rw [Real.exp_log hG_pos] at h; simpa [Nat.factorial] using h
  have hL2_G : 4500 / (k : ℝ) * (L ^ 2 / G) ≤ 1 / (200 * (k : ℝ) ^ 2) := by
    have h1 : 900000 * (k : ℝ) * L ^ 2 ≤ G := by
      have : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      calc 900000 * (k : ℝ) * L ^ 2 ≤ (L / 6) * L ^ 2 := by gcongr; nlinarith
        _ = L ^ 3 / 6 := by ring
        _ ≤ G := hL3
    rw [show 4500 / (k : ℝ) * (L ^ 2 / G) = (4500 * L ^ 2) / ((k : ℝ) * G) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hn1_pow4 : ((n : ℝ) + 1) ^ 4 ≤ Real.exp (5 * G) := by
    have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)]
    have h16 : (16 : ℝ) ≤ Real.exp G := by
      have h3 : (16 : ℝ) ≤ Real.exp 3 := by
        have h271 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hp := pow_le_pow_left₀ (by norm_num) h271 3
        rw [← Real.exp_nat_mul, mul_one] at hp; push_cast at hp; linarith
      exact h3.trans (Real.exp_le_exp.mpr (by linarith))
    have hn4 : (n : ℝ) ^ 4 = Real.exp (4 * G) := by
      rw [show (4 : ℝ) * G = ((4 : ℕ) : ℝ) * G by norm_num, Real.exp_nat_mul, Real.exp_log hn_pos]
    calc ((n : ℝ) + 1) ^ 4 ≤ (2 * (n : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hn1 4
      _ = 16 * (n : ℝ) ^ 4 := by ring
      _ ≤ Real.exp G * Real.exp (4 * G) := by rw [hn4]; gcongr
      _ = Real.exp (5 * G) := by rw [← Real.exp_add]; ring_nf
  have hexp_cmp : (15 * (k : ℝ) * Real.log (2 * (k : ℝ)) + 2) * ((n : ℝ) * L / G) ≤
      4500 / (k : ℝ) * ((n : ℝ) * L ^ 2 / G) := by
    have hcoef : (k : ℝ) * (15 * (k : ℝ) * Real.log (2 * (k : ℝ)) + 2) ≤ 4500 * L := by
      have : (k : ℝ) ≤ (k : ℝ) ^ 2 * Real.log (2 * (k : ℝ)) := by nlinarith
      nlinarith
    have hcoef' : 15 * (k : ℝ) * Real.log (2 * (k : ℝ)) + 2 ≤ 4500 / (k : ℝ) * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    calc (15 * (k : ℝ) * Real.log (2 * (k : ℝ)) + 2) * ((n : ℝ) * L / G)
        ≤ (4500 / (k : ℝ) * L) * ((n : ℝ) * L / G) := by gcongr
      _ = 4500 / (k : ℝ) * ((n : ℝ) * L ^ 2 / G) := by ring
  exact ⟨hn_pos, hG_pos, hG_ge, hlog2k_ge, hL_ge, hnG_300, h5G, hL_exp, hL2_G, hn1_pow4, hexp_cmp⟩

private lemma log_growth_B {n k : ℕ} (hk : 3 ≤ k)
    (hn : max (200 * k ^ 2) 1000 ≤ n)
    (hG : 200 * (k : ℝ) ^ 2 ≤ Real.log (n : ℝ))
    (hL : 5400000 * (k : ℝ) ^ 2 * Real.log (2 * (k : ℝ)) ≤ Real.log (Real.log (n : ℝ))) :
    let G := Real.log (n : ℝ)
    let L := Real.log G
    let B := Nat.floor (3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / G)
    1 ≤ B ∧ (B : ℝ) ≤ 3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / G ∧
      3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / G ≤ 2 * (B : ℝ) ∧
      k * B + B + 2 ≤ mZero n k ∧ 2 * k * B ≤ n ∧
      9000 * (n : ℝ) * L / ((k : ℝ) * G) ≤ ((mZero n k + 1 - B : ℕ) : ℝ) ∧
      ((mZero n k + 1 - B : ℕ) : ℝ) ≤ 10003 * (n : ℝ) * L / ((k : ℝ) * G) ∧
      (n : ℝ) / G ≤ ((mZero n k + 1 - B : ℕ) : ℝ) ∧
      mZero n k + 1 - B ≤ n - 1 - n / (200 * k ^ 2) := by
  intro G L B
  obtain ⟨hn_pos, hG_pos, hG_ge, hlog2k_ge, hL_ge, hnG_300, -, -, -, -, -⟩ :=
    log_growth_arith hk hn hG hL
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hL_pos : 0 < L := by linarith
  let B_real := 3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / G
  have hBreal_ge : 2 ≤ B_real := by
    have : 540000 ≤ (n : ℝ) / G := by linarith
    calc (2 : ℝ) ≤ 3 * 540000 * 1 := by norm_num
      _ ≤ 3 * ((n : ℝ) / G) * Real.log (2 * (k : ℝ)) := by gcongr
      _ = B_real := by dsimp [B_real]; ring
  have hB_le : (B : ℝ) ≤ B_real := Nat.floor_le (by positivity)
  have hB_lt : B_real < (B : ℝ) + 1 := Nat.lt_floor_add_one B_real
  have hB1 : 1 ≤ B := Nat.floor_pos.mpr (by linarith)
  let X := (n : ℝ) * L / ((k : ℝ) * G)
  have hX_ge : 1 ≤ X := by
    dsimp [X]; rw [le_div_iff₀ (by positivity)]
    have h1 : 300 * G ^ 2 ≤ (n : ℝ) := by
      rw [sq]; simpa [mul_assoc] using (le_div_iff₀ hG_pos).mp hnG_300
    have h2 : (k : ℝ) * G ≤ G ^ 2 := by nlinarith
    nlinarith [show (1 : ℝ) ≤ L by linarith]
  have hm0_gt : 10002 * X - 1 < (mZero n k : ℝ) := by
    rw [mZero_def, show 10002 * X = 10002 * (n : ℝ) * L / ((k : ℝ) * G) by dsimp [X]; ring]
    exact sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
  have hm0_le : (mZero n k : ℝ) ≤ 10002 * X := by
    rw [mZero_def, show 10002 * X = 10002 * (n : ℝ) * L / ((k : ℝ) * G) by dsimp [X]; ring]
    exact Nat.floor_le (by positivity)
  have hB_small : ((k : ℝ) * (B : ℝ) + (B : ℝ) + 2) ≤ 1000 * X := by
    have hk_r1 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
    have hmul : ((k : ℝ) + 1) * (B : ℝ) ≤
        6 * (k : ℝ) ^ 2 * Real.log (2 * (k : ℝ)) * ((n : ℝ) / ((k : ℝ) * G)) :=
      calc ((k : ℝ) + 1) * (B : ℝ) ≤ (2 * (k : ℝ)) * B_real := by gcongr
        _ = 6 * (k : ℝ) ^ 2 * Real.log (2 * (k : ℝ)) * ((n : ℝ) / ((k : ℝ) * G)) := by
            dsimp [B_real]; field_simp [hG_pos.ne']; ring
    have hn_div : 1 ≤ (n : ℝ) / ((k : ℝ) * G) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 300 * G ^ 2 ≤ (n : ℝ) := by
        rw [sq]; simpa [mul_assoc] using (le_div_iff₀ hG_pos).mp hnG_300
      linarith [show (k : ℝ) * G ≤ G ^ 2 by nlinarith]
    have hLX : 1 ≤ L * ((n : ℝ) / ((k : ℝ) * G)) := by nlinarith
    calc (k : ℝ) * (B : ℝ) + (B : ℝ) + 2 = ((k : ℝ) + 1) * (B : ℝ) + 2 := by ring
      _ ≤ 998 * L * ((n : ℝ) / ((k : ℝ) * G)) + 2 * (L * ((n : ℝ) / ((k : ℝ) * G))) := by
          have hp1 : ((k : ℝ) + 1) * (B : ℝ) ≤ 998 * L * ((n : ℝ) / ((k : ℝ) * G)) :=
            hmul.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          linarith
      _ = 1000 * X := by dsimp [X]; ring
  have hkB_m0 : k * B + B + 2 ≤ mZero n k := by
    have hlt : ((k * B + B + 2 : ℕ) : ℝ) < (mZero n k : ℝ) := by
      push_cast; linarith [hm0_gt, hB_small, hX_ge]
    exact_mod_cast hlt.le
  have hwmin_ge : 9000 * X ≤ ((mZero n k + 1 - B : ℕ) : ℝ) := by
    have : (B : ℝ) ≤ 1000 * X := by linarith [show 0 ≤ (k : ℝ) * (B : ℝ) by positivity]
    rw [Nat.cast_sub (by omega : B ≤ mZero n k + 1), Nat.cast_add, Nat.cast_one]
    linarith [hm0_gt, hX_ge]
  have hwmin_le : ((mZero n k + 1 - B : ℕ) : ℝ) ≤ 10003 * X := by
    rw [Nat.cast_sub (by omega : B ≤ mZero n k + 1), Nat.cast_add, Nat.cast_one]
    linarith [hm0_le, hX_ge, show (0 : ℝ) ≤ (B : ℝ) by positivity]
  have hwmin_nG : (n : ℝ) / G ≤ ((mZero n k + 1 - B : ℕ) : ℝ) := by
    refine le_trans ?_ hwmin_ge
    rw [show (n : ℝ) / G = 1 * ((n : ℝ) / G) by ring,
      show 9000 * X = (9000 * L / (k : ℝ)) * ((n : ℝ) / G) by dsimp [X]; ring]
    refine mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr ?_) (by positivity)
    have : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hwmin_wmax : mZero n k + 1 - B ≤ n - 1 - n / (200 * k ^ 2) := by
    have hL3 : L ^ 3 / 6 ≤ G := by
      have h := Real.pow_div_factorial_le_exp L hL_pos.le 3
      rw [Real.exp_log hG_pos] at h; simpa [Nat.factorial] using h
    have hLG : 13340 * L ≤ G := by
      have : 80040 ≤ L ^ 2 := by nlinarith
      nlinarith
    have hhalf : ((mZero n k + 1 - B : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
      refine hwmin_le.trans ?_
      rw [show 10003 * X = (10003 / (k : ℝ)) * ((n : ℝ) * (L / G)) by dsimp [X]; ring]
      have h1 : 10003 / (k : ℝ) ≤ 3335 := by rw [div_le_iff₀ (by positivity)]; linarith
      have h2 : L / G ≤ 1 / (4 * 3335) := by rw [div_le_div_iff₀ hG_pos (by norm_num)]; linarith
      calc (10003 / (k : ℝ)) * ((n : ℝ) * (L / G)) ≤ 3335 * ((n : ℝ) * (1 / (4 * 3335))) := by
            gcongr
        _ = (n : ℝ) / 4 := by ring
    rw [le_div_iff₀ (by norm_num)] at hhalf
    have h4 : 4 * (mZero n k + 1 - B) ≤ n := by
      exact_mod_cast (by push_cast; linarith : ((4 * (mZero n k + 1 - B) : ℕ) : ℝ) ≤ (n : ℝ))
    have h_div : n / (200 * k ^ 2) ≤ n / 1800 := Nat.div_le_div_left (by nlinarith) (by positivity)
    omega
  have h2kB_n : 2 * k * B ≤ n := by
    have h2 : 6 * (k : ℝ) * Real.log (2 * (k : ℝ)) ≤ G := by
      have : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      nlinarith [Real.log_le_self hG_pos.le]
    have h3 : ((2 * k * B : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      calc 2 * (k : ℝ) * (B : ℝ) ≤ 6 * (k : ℝ) * Real.log (2 * (k : ℝ)) * ((n : ℝ) / G) := by
            calc _ ≤ 2 * (k : ℝ) * B_real := by gcongr
              _ = _ := by dsimp [B_real]; ring
        _ ≤ G * ((n : ℝ) / G) := by gcongr
        _ = (n : ℝ) := mul_div_cancel₀ _ hG_pos.ne'
    exact_mod_cast h3
  refine ⟨hB1, hB_le, by linarith, hkB_m0, h2kB_n, ?_, ?_, hwmin_nG, hwmin_wmax⟩
  · convert hwmin_ge using 1; dsimp [X]; ring
  · convert hwmin_le using 1; dsimp [X]; ring

private lemma endpoint_choose_ge {n k w : ℕ} (hk : 3 ≤ k)
    (hn : max (200 * k ^ 2) 1000 ≤ n)
    (hG : 200 * (k : ℝ) ^ 2 ≤ Real.log (n : ℝ))
    (hL : 5400000 * (k : ℝ) ^ 2 * Real.log (2 * (k : ℝ)) ≤ Real.log (Real.log (n : ℝ)))
    (hw_mem : w ∈ Finset.Icc (mZero n k + 1 - Nat.floor (3 * (n : ℝ) * Real.log (2 * (k : ℝ)) /
      Real.log (n : ℝ))) (n - 1 - n / (200 * k ^ 2))) :
    Real.exp (4500 / (k : ℝ) * ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 /
      Real.log (n : ℝ))) ≤ (n.choose w : ℝ) := by
  obtain ⟨hn_pos, hG_pos, -, -, hL_ge, -, -, hL_exp, hL2_G, -, -⟩ := log_growth_arith hk hn hG hL
  obtain ⟨-, -, -, -, -, hwmin_ge, hwmin_le, -, hwmin_wmax⟩ := log_growth_B hk hn hG hL
  let G := Real.log (n : ℝ); let L := Real.log G
  let a := mZero n k + 1 - Nat.floor (3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / G)
  let b := n - 1 - n / (200 * k ^ 2)
  rcases Finset.mem_Icc.mp hw_mem with ⟨haw, hwb⟩
  have hb_le_n : b ≤ n := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hmin_le : min (n.choose a) (n.choose b) ≤ n.choose w := by
    by_cases hw2 : 2 * w ≤ n
    · exact (min_le_left _ _).trans (nat_choose_mono_le_half haw hw2)
    · rw [min_le_iff]; right; rw [← Nat.choose_symm hb_le_n, ← Nat.choose_symm (hwb.trans hb_le_n)]
      exact nat_choose_mono_le_half (by omega) (by omega)
  have ha_ge : Real.exp (4500 / (k : ℝ) * ((n : ℝ) * L ^ 2 / G)) ≤ (n.choose a : ℝ) := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by
      have : 0 < 9000 * (n : ℝ) * L / ((k : ℝ) * G) := by positivity
      linarith
    have hpow_r : ((n : ℝ) / (a : ℝ)) ^ a ≤ (n.choose a : ℝ) := by
      rw [div_pow, div_le_iff₀ (pow_pos ha_pos a)]
      exact_mod_cast (nat_pow_le_choose_mul_pow (hwmin_wmax.trans hb_le_n) :
        n ^ a ≤ n.choose a * a ^ a)
    have hratio : Real.exp (L / 2) ≤ (n : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos, mul_comm]
      have h2 : Real.exp (L / 2) * Real.exp (L / 2) = G := by
        rw [← Real.exp_add, add_halves, Real.exp_log hG_pos]
      calc (a : ℝ) * Real.exp (L / 2)
          ≤ (10003 * (n : ℝ) * L / ((k : ℝ) * G)) * Real.exp (L / 2) := by gcongr
        _ = (10003 * L) * ((n : ℝ) * Real.exp (L / 2) / ((k : ℝ) * G)) := by ring
        _ ≤ Real.exp (L / 2) * ((n : ℝ) * Real.exp (L / 2) / ((k : ℝ) * G)) := by gcongr
        _ = (n : ℝ) * (Real.exp (L / 2) * Real.exp (L / 2)) / ((k : ℝ) * G) := by ring
        _ = (n : ℝ) / (k : ℝ) := by
            rw [h2, show (n : ℝ) * G / ((k : ℝ) * G) = (n : ℝ) * G / ((k : ℝ) * G) from rfl]
            rw [mul_div_mul_right _ _ hG_pos.ne']
        _ ≤ (n : ℝ) := div_le_self hn_pos.le (by exact_mod_cast (by omega : 1 ≤ k))
    have hexp_a : Real.exp (4500 / (k : ℝ) * ((n : ℝ) * L ^ 2 / G)) ≤ (Real.exp (L / 2)) ^ a := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right hwmin_ge (by positivity : 0 ≤ L / 2)
      linarith [show 4500 / (k : ℝ) * ((n : ℝ) * L ^ 2 / G) =
        9000 * (n : ℝ) * L / ((k : ℝ) * G) * (L / 2) by ring]
    exact hexp_a.trans ((pow_le_pow_left₀ (Real.exp_pos _).le hratio a).trans hpow_r)
  have hb_ge : Real.exp (4500 / (k : ℝ) * ((n : ℝ) * L ^ 2 / G)) ≤ (n.choose b : ℝ) := by
    let r := n - b
    have h200k : 200 * k ^ 2 ≤ n := le_trans (le_max_left _ _) hn
    have h_div1800 : n / (200 * k ^ 2) ≤ n / 1800 :=
      Nat.div_le_div_left (by nlinarith) (by positivity)
    have hr_eq : r = n / (200 * k ^ 2) + 1 := by dsimp [r, b]; omega
    have hr_le_div : r ≤ n / (100 * k ^ 2) := by
      have hdiv_ge : 1 ≤ n / (200 * k ^ 2) := Nat.div_pos h200k (by positivity)
      have h2 : 2 * (n / (200 * k ^ 2)) ≤ n / (100 * k ^ 2) := by
        rw [Nat.le_div_iff_mul_le (by positivity), mul_right_comm,
          show 2 * (100 * k ^ 2) = 200 * k ^ 2 by ring, mul_comm]
        exact Nat.div_mul_le_self n (200 * k ^ 2)
      omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by rw [hr_eq]; positivity)
    have hpow_r : ((n : ℝ) / (r : ℝ)) ^ r ≤ (n.choose r : ℝ) := by
      rw [div_pow, div_le_iff₀ (pow_pos hr_pos r)]
      exact_mod_cast nat_pow_le_choose_mul_pow (Nat.sub_le _ _)
    have hratio : Real.exp 1 ≤ (n : ℝ) / (r : ℝ) := by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have hr_r : (r : ℝ) ≤ (n : ℝ) / (100 * (k : ℝ) ^ 2) :=
        (Nat.cast_le.mpr hr_le_div).trans (by exact_mod_cast (Nat.cast_div_le :
          ((n / (100 * k ^ 2) : ℕ) : ℝ) ≤ (n : ℝ) / ((100 * k ^ 2 : ℕ) : ℝ)))
      have he_le : Real.exp 1 ≤ 100 * (k : ℝ) ^ 2 := by
        linarith [Real.exp_one_lt_d9, show (100 : ℝ) * (k : ℝ) ^ 2 ≥ 900 by nlinarith]
      rw [le_div_iff₀ hr_pos, mul_comm]
      calc (r : ℝ) * Real.exp 1 ≤ ((n : ℝ) / (100 * (k : ℝ) ^ 2)) * (100 * (k : ℝ) ^ 2) :=
            mul_le_mul hr_r he_le (Real.exp_pos 1).le (by positivity)
        _ = (n : ℝ) := div_mul_cancel₀ _ (by positivity)
    have hr_ge_div : (n : ℝ) / (200 * (k : ℝ) ^ 2) ≤ (r : ℝ) := by
      rw [hr_eq, div_le_iff₀ (by positivity)]
      have := Nat.div_add_mod n (200 * k ^ 2)
      have := Nat.mod_lt n (by positivity : 0 < 200 * k ^ 2)
      exact_mod_cast (by nlinarith : n ≤ (n / (200 * k ^ 2) + 1) * (200 * k ^ 2))
    have hexp_b : Real.exp (4500 / (k : ℝ) * ((n : ℝ) * L ^ 2 / G)) ≤ (Real.exp 1) ^ r := by
      rw [← Real.exp_nat_mul, mul_one]; refine Real.exp_le_exp.mpr ?_
      have h1 : 4500 / (k : ℝ) * ((n : ℝ) * L ^ 2 / G) =
          (n : ℝ) * (4500 / (k : ℝ) * (L ^ 2 / G)) := by ring
      have h2 : (n : ℝ) * (4500 / (k : ℝ) * (L ^ 2 / G)) ≤ (n : ℝ) / (200 * (k : ℝ) ^ 2) :=
        calc (n : ℝ) * (4500 / (k : ℝ) * (L ^ 2 / G))
            ≤ (n : ℝ) * (1 / (200 * (k : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hL2_G hn_pos.le
          _ = (n : ℝ) / (200 * (k : ℝ) ^ 2) := by ring
      exact h1.symm ▸ h2.trans hr_ge_div
    rw [← Nat.choose_symm hb_le_n]
    exact hexp_b.trans ((pow_le_pow_left₀ (Real.exp_pos 1).le hratio r).trans hpow_r)
  exact (le_min ha_ge hb_ge).trans (by exact_mod_cast hmin_le)

private lemma kn_choose_kB_le {n k : ℕ} (hk : 3 ≤ k) (hn : max (200 * k ^ 2) 1000 ≤ n)
    (hG : 200 * (k : ℝ) ^ 2 ≤ Real.log (n : ℝ))
    (hL : 5400000 * (k : ℝ) ^ 2 * Real.log (2 * (k : ℝ)) ≤ Real.log (Real.log (n : ℝ))) :
    let G := Real.log (n : ℝ)
    let L := Real.log G
    let B := Nat.floor (3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / G)
    ((k * n).choose (k * B) : ℝ) ≤
      Real.exp (6 * (k : ℝ) * Real.log (2 * (k : ℝ)) * ((n : ℝ) * L / G)) := by
  intro G L B
  obtain ⟨-, hG_pos, hG_ge, hlog2k_ge, hL_ge, -, -, -, -, -, -⟩ := log_growth_arith hk hn hG hL
  obtain ⟨hB1, hB_le, hBreal_2B, -, -, -, -, -, -⟩ := log_growth_B hk hn hG hL
  have hkB_pos : 0 < k * B := by nlinarith
  have hrat : Real.exp 1 * ((k * n : ℕ) : ℝ) / ((k * B : ℕ) : ℝ) ≤ G ^ 2 := by
    have h1 : ((k * n : ℕ) : ℝ) / ((k * B : ℕ) : ℝ) = (n : ℝ) / (B : ℝ) := by
      push_cast; field_simp [(by positivity : (k : ℝ) ≠ 0)]
    rw [mul_div_assoc, h1, ← mul_div_assoc,
      div_le_iff₀ (show (0 : ℝ) < (B : ℝ) from Nat.cast_pos.mpr hB1)]
    have h3 : (n : ℝ) ≤ (2 * G / (3 * Real.log (2 * (k : ℝ)))) * (B : ℝ) := by
      have : 3 * (n : ℝ) * Real.log (2 * (k : ℝ)) ≤ 2 * (B : ℝ) * G :=
        (div_le_iff₀ hG_pos).mp hBreal_2B
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have h4 : Real.exp 1 * (2 * G / (3 * Real.log (2 * (k : ℝ)))) ≤ 2 * G := by
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      rw [show Real.exp 1 * (2 * G / (3 * Real.log (2 * (k : ℝ)))) =
        (Real.exp 1 / (3 * Real.log (2 * (k : ℝ)))) * (2 * G) by ring]
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [div_le_one (by positivity)]; linarith
    calc Real.exp 1 * (n : ℝ)
        ≤ Real.exp 1 * ((2 * G / (3 * Real.log (2 * (k : ℝ)))) * (B : ℝ)) := by gcongr
      _ = (Real.exp 1 * (2 * G / (3 * Real.log (2 * (k : ℝ))))) * (B : ℝ) := by ring
      _ ≤ (2 * G) * (B : ℝ) := by gcongr
      _ ≤ G ^ 2 * (B : ℝ) := by gcongr; nlinarith
  calc ((k * n).choose (k * B) : ℝ)
      ≤ (Real.exp 1 * ((k * n : ℕ) : ℝ) / ((k * B : ℕ) : ℝ)) ^ (k * B) :=
        nat_choose_le_exp_pow (k * n) (k * B) hkB_pos
    _ ≤ (G ^ 2) ^ (k * B) := pow_le_pow_left₀ (by positivity) hrat _
    _ = Real.exp (((2 * (k * B) : ℕ) : ℝ) * L) := by
        rw [← pow_mul, mul_comm 2 (k * B),
          show G = Real.exp L from (Real.exp_log hG_pos).symm, ← Real.exp_nat_mul]
    _ ≤ Real.exp (6 * (k : ℝ) * Real.log (2 * (k : ℝ)) * ((n : ℝ) * L / G)) := by
        refine Real.exp_le_exp.mpr ?_
        have hL0 : 0 ≤ L := by linarith
        have hB_r : (k : ℝ) * (B : ℝ) ≤ 3 * (k : ℝ) * Real.log (2 * (k : ℝ)) * ((n : ℝ) / G) :=
          calc (k : ℝ) * (B : ℝ) ≤ (k : ℝ) * (3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / G) := by
                gcongr
            _ = _ := by ring
        push_cast
        calc 2 * ((k : ℝ) * (B : ℝ)) * L
            ≤ 2 * (3 * (k : ℝ) * Real.log (2 * (k : ℝ)) * ((n : ℝ) / G)) * L := by gcongr
          _ = 6 * (k : ℝ) * Real.log (2 * (k : ℝ)) * ((n : ℝ) * L / G) := by ring

private lemma colBad_term_le {n k q w j₁ j₂ d : ℕ} (hk : 3 ≤ k)
    (hn : max (200 * k ^ 2) 1000 ≤ n) (hq : 0 < q) (hrho : k - 1 ≤ (k * n) / q)
    (hG : 200 * (k : ℝ) ^ 2 ≤ Real.log (n : ℝ))
    (hL : 5400000 * (k : ℝ) ^ 2 * Real.log (2 * (k : ℝ)) ≤ Real.log (Real.log (n : ℝ)))
    (hw : w ∈ Finset.Icc (mZero n k + 1 - Nat.floor (3 * (n : ℝ) * Real.log (2 * (k : ℝ)) /
      Real.log (n : ℝ))) (n - 1 - n / (200 * k ^ 2)))
    (hj1 : j₁ ≤ k * Nat.floor (3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / Real.log (n : ℝ)))
    (hj2 : j₂ ≤ n - 1 - n / (200 * k ^ 2))
    (hwj : w ≤ j₂ + k * Nat.floor (3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / Real.log (n : ℝ)))
    (hjw : j₂ ≤ w + Nat.floor (3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / Real.log (n : ℝ)))
    (hd : d ≤ k * Nat.floor (3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / Real.log (n : ℝ))) :
    ∑ W ∈ (univ : Finset (Fin n)).powersetCard w,
      ∑ J ∈ (Jset n k q j₁ j₂).filter (fun J ↦ (colorTokens (k * n) q hq J).card = k * w + d),
        (colorAssignProb n k).real {π : ColorAssign n k |
          W ×ˢ (univ : Finset (Fin k)) ⊆ (colorTokens (k * n) q hq J).image π} ≤
      Real.exp (15 * (k : ℝ) * Real.log (2 * (k : ℝ)) *
        ((n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) -
        4500 / (k : ℝ) * ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ))) := by
  classical
  let G := Real.log (n : ℝ); let L := Real.log G
  let B := Nat.floor (3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / G)
  obtain ⟨hn_pos, hG_pos, hG_ge, _, hL_ge, _, _, _, _, _, _⟩ := log_growth_arith hk hn hG hL
  obtain ⟨-, hB_le, -, -, h2kB_n, -, -, hwmin_nG, -⟩ := log_growth_B hk hn hG hL
  have hkn_ch := kn_choose_kB_le hk hn hG hL
  have hw_icc := Finset.mem_Icc.mp hw
  have hw_le_n : w ≤ n := hw_icc.2.trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
  have hch_w_pos : (0 : ℝ) < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hw_le_n)
  have hch_w_ge1 : (1 : ℝ) ≤ (n.choose w : ℝ) := by exact_mod_cast Nat.choose_pos hw_le_n
  let J_sub := (Jset n k q j₁ j₂).filter fun J ↦ (colorTokens (k * n) q hq J).card = k * w + d
  have hJsub_le : (J_sub.card : ℝ) ≤ (n.choose j₂ : ℝ) * ((2 * n).choose j₁ : ℝ) := by
    exact_mod_cast (Finset.card_le_card (filter_subset _ _)).trans (card_Jset_le hk hq hrho)
  have hprob_each : ∀ W ∈ (univ : Finset (Fin n)).powersetCard w, ∀ J ∈ J_sub,
      (colorAssignProb n k).real {π : ColorAssign n k |
        W ×ˢ (univ : Finset (Fin k)) ⊆ (colorTokens (k * n) q hq J).image π} ≤
        ((k * n).choose d : ℝ) / ((n.choose w : ℝ) ^ k) := fun W hW J hJ ↦ by
    rw [show {π : ColorAssign n k | W ×ˢ (univ : Finset (Fin k)) ⊆
        (colorTokens (k * n) q hq J).image π} =
        ((univ.filter fun π : ColorAssign n k ↦
          W ×ˢ (univ : Finset (Fin k)) ⊆ (colorTokens (k * n) q hq J).image π : Finset _) :
          Set _) from by ext π; simp, colorAssignProb_real_finset]
    exact colorAssign_superset_prob_le hw_le_n (colorTokens (k * n) q hq J)
      (mem_filter.mp hJ).2 W (mem_powersetCard.mp hW).2
  have hsum_le : ∑ W ∈ (univ : Finset (Fin n)).powersetCard w, ∑ J ∈ J_sub,
        (colorAssignProb n k).real {π : ColorAssign n k |
          W ×ˢ (univ : Finset (Fin k)) ⊆ (colorTokens (k * n) q hq J).image π} ≤
      ((n.choose j₂ : ℝ) / (n.choose w : ℝ)) * ((2 * n).choose j₁ : ℝ) *
        ((k * n).choose d : ℝ) * (1 / (n.choose w : ℝ)) := by
    have h1 := calc ∑ W ∈ (univ : Finset (Fin n)).powersetCard w, ∑ J ∈ J_sub,
            (colorAssignProb n k).real {π : ColorAssign n k |
              W ×ˢ (univ : Finset (Fin k)) ⊆ (colorTokens (k * n) q hq J).image π}
          ≤ ∑ _W ∈ (univ : Finset (Fin n)).powersetCard w, ∑ _J ∈ J_sub,
              (((k * n).choose d : ℝ) / ((n.choose w : ℝ) ^ k)) :=
            sum_le_sum fun W hW ↦ sum_le_sum fun J hJ ↦ hprob_each W hW J hJ
        _ = (n.choose w : ℝ) * (J_sub.card : ℝ) *
              (((k * n).choose d : ℝ) / ((n.choose w : ℝ) ^ k)) := by
            rw [sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, card_powersetCard,
              card_univ, Fintype.card_fin]; ring
        _ ≤ (n.choose w : ℝ) * ((n.choose j₂ : ℝ) * ((2 * n).choose j₁ : ℝ)) *
              (((k * n).choose d : ℝ) / ((n.choose w : ℝ) ^ k)) := by gcongr
    have hk3_pow : (n.choose w : ℝ) ^ 3 ≤ (n.choose w : ℝ) ^ k :=
      pow_le_pow_right₀ hch_w_ge1 hk
    have hdiv : (n.choose w : ℝ) / ((n.choose w : ℝ) ^ k) ≤
        1 / ((n.choose w : ℝ) * (n.choose w : ℝ)) := by
      rw [div_le_div_iff₀ (pow_pos hch_w_pos k) (by positivity), one_mul]
      linarith [hk3_pow, show (n.choose w : ℝ) ^ 3 =
        (n.choose w : ℝ) * (n.choose w : ℝ) * (n.choose w : ℝ) by ring]
    calc _ ≤ _ := h1
      _ = ((n.choose w : ℝ) / ((n.choose w : ℝ) ^ k)) *
            ((n.choose j₂ : ℝ) * ((2 * n).choose j₁ : ℝ) * ((k * n).choose d : ℝ)) := by ring
      _ ≤ (1 / ((n.choose w : ℝ) * (n.choose w : ℝ))) *
            ((n.choose j₂ : ℝ) * ((2 * n).choose j₁ : ℝ) * ((k * n).choose d : ℝ)) := by gcongr
      _ = _ := by ring
  have hr1 : (n.choose j₂ : ℝ) / (n.choose w : ℝ) ≤
      Real.exp (3 * (k : ℝ) * Real.log (2 * (k : ℝ)) * ((n : ℝ) * L / G)) := by
    have hG1 : 1 ≤ G := by linarith
    have hratio_G : (n.choose j₂ : ℝ) / (n.choose w : ℝ) ≤ G ^ (k * B) := by
      rw [div_le_iff₀ hch_w_pos]
      by_cases hle : j₂ ≤ w
      · have h200k : 200 * k ^ 2 ≤ n := le_trans (le_max_left _ _) hn
        have hM : n ≤ (200 * k ^ 2) * (n / (200 * k ^ 2) + 1) := by
          have := Nat.div_add_mod n (200 * k ^ 2)
          have := Nat.mod_lt n (by positivity : 0 < 200 * k ^ 2); nlinarith
        have hdiv_le : n / (200 * k ^ 2) ≤ n / 1800 :=
          Nat.div_le_div_left (by nlinarith) (by positivity)
        have hwr : w + (n / (200 * k ^ 2) + 1) ≤ n := by
          have := hw_icc.2; omega
        have hnat := nat_choose_down_ratio_le hle hwr (Nat.le_add_left 1 _) (200 * k ^ 2) hM
        have hcast : (n.choose j₂ : ℝ) ≤ ((200 * (k : ℝ) ^ 2) ^ (w - j₂)) * (n.choose w : ℝ) := by
          exact_mod_cast hnat
        refine hcast.trans (mul_le_mul_of_nonneg_right ?_ hch_w_pos.le)
        have hwj' : w - j₂ ≤ k * B := by change w ≤ j₂ + k * B at hwj; omega
        exact (pow_le_pow_left₀ (by positivity) hG _).trans (pow_le_pow_right₀ hG1 hwj')
      · have hw_r : ((mZero n k + 1 - B : ℕ) : ℝ) ≤ (w : ℝ) := Nat.cast_le.mpr hw_icc.1
        have hw1 : 1 ≤ w := by
          have : (0 : ℝ) < (n : ℝ) / G := div_pos hn_pos hG_pos
          exact_mod_cast (by linarith : (0 : ℝ) < (w : ℝ))
        have hGw : (n : ℝ) ≤ G * (w : ℝ) := by
          rw [mul_comm]; exact (div_le_iff₀ hG_pos).mp (hwmin_nG.trans hw_r)
        have hj2_le_n : j₂ ≤ n := hj2.trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
        have hup := nat_choose_up_ratio_le hw1 (Nat.lt_of_not_ge hle).le hj2_le_n hGw
        refine hup.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG1 ?_) hch_w_pos.le)
        have hle_B : j₂ - w ≤ B := by change j₂ ≤ w + B at hjw; omega
        exact hle_B.trans (Nat.le_mul_of_pos_left B (by omega))
    refine hratio_G.trans ?_
    conv_lhs => rw [show G = Real.exp L from (Real.exp_log hG_pos).symm, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hL0 : 0 ≤ L := by linarith
    have hB_r : (k : ℝ) * (B : ℝ) ≤ 3 * (k : ℝ) * Real.log (2 * (k : ℝ)) * ((n : ℝ) / G) :=
      calc (k : ℝ) * (B : ℝ) ≤ (k : ℝ) * (3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / G) := by gcongr
        _ = _ := by ring
    push_cast
    calc ((k : ℝ) * (B : ℝ)) * L
        ≤ (3 * (k : ℝ) * Real.log (2 * (k : ℝ)) * ((n : ℝ) / G)) * L := by gcongr
      _ = 3 * (k : ℝ) * Real.log (2 * (k : ℝ)) * ((n : ℝ) * L / G) := by ring
  have hr2 : ((2 * n).choose j₁ : ℝ) ≤
      Real.exp (6 * (k : ℝ) * Real.log (2 * (k : ℝ)) * ((n : ℝ) * L / G)) := by
    have hj1' : j₁ ≤ k * B := hj1
    have hkB_n : k * B ≤ n := by nlinarith
    have hnat : (2 * n).choose j₁ ≤ (k * n).choose (k * B) :=
      (nat_choose_mono_le_half hj1' (by omega)).trans (Nat.choose_le_choose (k * B) (by nlinarith))
    exact (Nat.cast_le.mpr hnat).trans hkn_ch
  have hr3 : ((k * n).choose d : ℝ) ≤
      Real.exp (6 * (k : ℝ) * Real.log (2 * (k : ℝ)) * ((n : ℝ) * L / G)) :=
    (Nat.cast_le.mpr (nat_choose_mono_le_half hd (by nlinarith))).trans hkn_ch
  have hr4 : 1 / (n.choose w : ℝ) ≤ Real.exp (- (4500 / (k : ℝ) * ((n : ℝ) * L ^ 2 / G))) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) (endpoint_choose_ge hk hn hG hL hw)
  calc _ ≤ ((n.choose j₂ : ℝ) / (n.choose w : ℝ)) * ((2 * n).choose j₁ : ℝ) *
          ((k * n).choose d : ℝ) * (1 / (n.choose w : ℝ)) := hsum_le
    _ ≤ Real.exp (3 * (k : ℝ) * Real.log (2 * (k : ℝ)) * ((n : ℝ) * L / G)) *
          Real.exp (6 * (k : ℝ) * Real.log (2 * (k : ℝ)) * ((n : ℝ) * L / G)) *
          Real.exp (6 * (k : ℝ) * Real.log (2 * (k : ℝ)) * ((n : ℝ) * L / G)) *
          Real.exp (- (4500 / (k : ℝ) * ((n : ℝ) * L ^ 2 / G))) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

private lemma medium_general_prob_le {n k q : ℕ} (hk : 3 ≤ k)
    (hn : max (200 * k ^ 2) 1000 ≤ n) (hq : 0 < q) (hnq : n - 1 ≤ q)
    (hG : 200 * (k : ℝ) ^ 2 ≤ Real.log (n : ℝ))
    (hL : 5400000 * (k : ℝ) ^ 2 * Real.log (2 * (k : ℝ)) ≤ Real.log (Real.log (n : ℝ))) :
    (colouredOutProb n k).real (⋃ ℓ' ∈ Finset.Icc (n / (200 * k ^ 2) + 1) (n - mZero n k),
      badColorEvent n k q (q + ℓ' - (n - 1)) hq \
        badColorEvent n k q (q + ℓ' - (n - 1) - 1) hq) ≤
      (1 - (kOutProb n k).real (cycGoodEvent n k)) +
        Real.exp (- ((n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) := by
  classical
  have hnk : k ≤ n - 1 := by
    have : k + 1 ≤ 200 * k ^ 2 := by nlinarith
    have : 200 * k ^ 2 ≤ n := le_trans (le_max_left _ _) hn; omega
  have hk2n : k + 2 ≤ n := by
    have : k + 2 ≤ 200 * k ^ 2 := by nlinarith
    have : 200 * k ^ 2 ≤ n := le_trans (le_max_left _ _) hn; omega
  have : IsProbabilityMeasure (colouredOutProb n k) := isProbabilityMeasure_colouredOutProb hnk
  have : IsProbabilityMeasure (kOutProb n k) := isProbabilityMeasure_kOutProb hnk
  have : IsProbabilityMeasure (colorAssignProb n k) := isProbabilityMeasure_colorAssignProb n k
  obtain ⟨hn_pos, hG_pos, _, _, _, _, h5G, _, _, hn1_pow4, hexp_cmp⟩ :=
    log_growth_arith hk hn hG hL
  obtain ⟨hB1, _, _, hkB_m0, h2kB_n, _, _, _, _⟩ := log_growth_B hk hn hG hL
  let G := Real.log (n : ℝ); let L := Real.log G
  let B := Nat.floor (3 * (n : ℝ) * Real.log (2 * (k : ℝ)) / G)
  let wMin := mZero n k + 1 - B; let wMax := n - 1 - n / (200 * k ^ 2)
  let Bad := ⋃ ℓ' ∈ Finset.Icc (n / (200 * k ^ 2) + 1) (n - mZero n k),
    badColorEvent n k q (q + ℓ' - (n - 1)) hq \ badColorEvent n k q (q + ℓ' - (n - 1) - 1) hq
  have h1_cyc : (colouredOutProb n k).real {ω : ColouredOutConfig n k | ω.1 ∉ cycGoodEvent n k} =
      1 - (kOutProb n k).real (cycGoodEvent n k) := by
    rw [colouredOutProb_real_fst hnk (fun S ↦ S ∉ cycGoodEvent n k),
      show {S : OutChoice n k | S ∉ cycGoodEvent n k} = (cycGoodEvent n k)ᶜ from rfl,
      measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
      ENNReal.toReal_one]
  by_cases hrho : k - 1 ≤ (k * n) / q
  · let ColBad : Set (ColorAssign n k) :=
      ⋃ w ∈ Finset.Icc wMin wMax,
      ⋃ j₁ ∈ Finset.Icc 0 (k * B),
      ⋃ j₂ ∈ (Finset.Icc 0 wMax).filter (fun j₂ ↦ w ≤ j₂ + k * B ∧ j₂ ≤ w + B),
      ⋃ d ∈ Finset.Icc 0 (k * B),
      ⋃ W ∈ (univ : Finset (Fin n)).powersetCard w,
      ⋃ J ∈ (Jset n k q j₁ j₂).filter (fun J ↦ (colorTokens (k * n) q hq J).card = k * w + d),
        {π : ColorAssign n k | W ×ˢ (univ : Finset (Fin k)) ⊆ (colorTokens (k * n) q hq J).image π}
    have hsub : Bad ⊆ {ω : ColouredOutConfig n k | ω.1 ∉ cycGoodEvent n k} ∪
        {ω : ColouredOutConfig n k | ω.2 ∈ ColBad} := fun ω hω ↦ by
      by_cases hcyc : ω.1 ∈ cycGoodEvent n k
      · right; obtain ⟨ℓ', hℓ', hbad_ℓ⟩ := Set.mem_iUnion₂.mp hω
        have hB_fl : ∀ H : Graph (Fin n) (Fin n × Fin k), H ≤ outGraph ω.1 →
            (∀ e ∈ E(H), ¬ H.IsBridge e) →
            {C : H.ConnectedComponent | 2 ≤ V(C.1).ncard}.ncard ≤ B := fun H hHS hnb ↦
          Nat.le_floor (ncard_nonTrivialComponents_le_of_bridgeless ω.1 H hHS hnb hcyc)
        obtain ⟨-, w, j₁, j₂, d, W, J, hw, hj1, hj2, hwj, hjw, hd, hWc, hJ, hKJ, hW_sub⟩ :=
          extract_isolated_slots hk hk2n hq hnq B hB1 hkB_m0 hℓ' hB_fl hbad_ℓ
        exact Set.mem_biUnion hw (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj1⟩)
          (Set.mem_biUnion (mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj2⟩, hwj, hjw⟩)
            (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hd⟩)
              (Set.mem_biUnion (mem_powersetCard.mpr ⟨subset_univ _, hWc⟩)
                (Set.mem_biUnion (mem_filter.mpr ⟨hJ, hKJ⟩) hW_sub)))))
      · exact Or.inl hcyc
    have h2_snd : (colouredOutProb n k).real {ω : ColouredOutConfig n k | ω.2 ∈ ColBad} =
        (colorAssignProb n k).real ColBad := by
      have hCol_rhs : (colorAssignProb n k).real ColBad =
          ((univ.filter fun π : ColorAssign n k ↦ π ∈ ColBad).card : ℝ) /
            (Fintype.card (ColorAssign n k) : ℝ) := by
        convert colorAssignProb_real_finset n k (univ.filter fun π : ColorAssign n k ↦ π ∈ ColBad)
        ext π; simp
      rw [colouredOutProb_real_setOf hnk, hCol_rhs,
        show (univ.filter fun ω : ColouredOutConfig n k ↦ ω.2 ∈ ColBad) =
          (univ : Finset (OutChoice n k)) ×ˢ (univ.filter fun π : ColorAssign n k ↦ π ∈ ColBad)
          from by ext ⟨_, _⟩; simp,
        card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, card_univ]
      exact mul_div_mul_left _ _
        (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr (nonempty_outChoice hnk)).ne')
    let Ebound := Real.exp (15 * (k : ℝ) * Real.log (2 * (k : ℝ)) * ((n : ℝ) * L / G) -
      4500 / (k : ℝ) * ((n : ℝ) * L ^ 2 / G))
    have hsum_const {s : Finset ℕ} (hs : s.card ≤ n + 1) {c : ℝ} (hc : 0 ≤ c) :
        ∑ _x ∈ s, c ≤ ((n : ℝ) + 1) * c := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hc
    have hwMax_le : wMax ≤ n := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    have h_w_le : (Finset.Icc wMin wMax).card ≤ n + 1 := by
      rw [Nat.card_Icc]; exact (Nat.sub_le _ _).trans (Nat.add_le_add_right hwMax_le 1)
    have hkB_le : k * B ≤ n := by nlinarith
    have h_kB_le : (Finset.Icc 0 (k * B)).card ≤ n + 1 := by
      rw [Nat.card_Icc]; exact Nat.add_le_add_right hkB_le 1
    have hCol_le : (colorAssignProb n k).real ColBad ≤ Real.exp (- ((n : ℝ) * L / G)) := by
      calc (colorAssignProb n k).real ColBad
          ≤ ∑ w ∈ Finset.Icc wMin wMax, ∑ j₁ ∈ Finset.Icc 0 (k * B),
              ∑ j₂ ∈ (Finset.Icc 0 wMax).filter (fun j₂ ↦ w ≤ j₂ + k * B ∧ j₂ ≤ w + B),
              ∑ d ∈ Finset.Icc 0 (k * B),
              ∑ W ∈ (univ : Finset (Fin n)).powersetCard w,
              ∑ J ∈ (Jset n k q j₁ j₂).filter
                (fun J ↦ (colorTokens (k * n) q hq J).card = k * w + d),
                (colorAssignProb n k).real {π : ColorAssign n k |
                  W ×ˢ (univ : Finset (Fin k)) ⊆ (colorTokens (k * n) q hq J).image π} := by
            refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun w _ ↦ ?_)
            refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun j₁ _ ↦ ?_)
            refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun j₂ _ ↦ ?_)
            refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun d _ ↦ ?_)
            exact (measureReal_biUnion_finset_le _ _).trans
              (sum_le_sum fun W _ ↦ measureReal_biUnion_finset_le _ _)
        _ ≤ ∑ w ∈ Finset.Icc wMin wMax, ∑ j₁ ∈ Finset.Icc 0 (k * B),
              ∑ j₂ ∈ (Finset.Icc 0 wMax).filter (fun j₂ ↦ w ≤ j₂ + k * B ∧ j₂ ≤ w + B),
              ∑ _d ∈ Finset.Icc 0 (k * B), Ebound :=
            sum_le_sum fun w hw ↦ sum_le_sum fun j₁ hj1 ↦ sum_le_sum fun j₂ hj2 ↦
              sum_le_sum fun d hd ↦ colBad_term_le hk hn hq hrho hG hL hw
                (Finset.mem_Icc.mp hj1).2 (Finset.mem_Icc.mp (mem_filter.mp hj2).1).2
                (mem_filter.mp hj2).2.1 (mem_filter.mp hj2).2.2 (Finset.mem_Icc.mp hd).2
        _ ≤ ((n : ℝ) + 1) ^ 4 * Ebound := by
            have hE : 0 ≤ Ebound := (Real.exp_pos _).le
            have h1 : ∀ w : ℕ, ∑ _j₁ ∈ Finset.Icc 0 (k * B),
                ∑ _j₂ ∈ (Finset.Icc 0 wMax).filter (fun j₂ ↦ w ≤ j₂ + k * B ∧ j₂ ≤ w + B),
                ∑ _d ∈ Finset.Icc 0 (k * B), Ebound ≤ ((n : ℝ) + 1) ^ 3 * Ebound := fun w ↦ by
              have hj2c : ((Finset.Icc 0 wMax).filter
                  (fun j₂ ↦ w ≤ j₂ + k * B ∧ j₂ ≤ w + B)).card ≤ n + 1 :=
                (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
              have hinner : ∑ _j₂ ∈ (Finset.Icc 0 wMax).filter
                    (fun j₂ ↦ w ≤ j₂ + k * B ∧ j₂ ≤ w + B),
                    ∑ _d ∈ Finset.Icc 0 (k * B), Ebound ≤ ((n : ℝ) + 1) ^ 2 * Ebound :=
                calc ∑ _j₂ ∈ (Finset.Icc 0 wMax).filter
                        (fun j₂ ↦ w ≤ j₂ + k * B ∧ j₂ ≤ w + B),
                        ∑ _d ∈ Finset.Icc 0 (k * B), Ebound
                    ≤ ∑ _j₂ ∈ (Finset.Icc 0 wMax).filter
                        (fun j₂ ↦ w ≤ j₂ + k * B ∧ j₂ ≤ w + B), ((n : ℝ) + 1) * Ebound :=
                      sum_le_sum fun _ _ ↦ hsum_const h_kB_le hE
                  _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * Ebound) :=
                      hsum_const hj2c (by positivity : 0 ≤ ((n : ℝ) + 1) * Ebound)
                  _ = ((n : ℝ) + 1) ^ 2 * Ebound := by ring
              calc _ ≤ ∑ _j₁ ∈ Finset.Icc 0 (k * B), ((n : ℝ) + 1) ^ 2 * Ebound :=
                    sum_le_sum fun _ _ ↦ hinner
                _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 * Ebound) :=
                    hsum_const h_kB_le (by positivity : 0 ≤ ((n : ℝ) + 1) ^ 2 * Ebound)
                _ = ((n : ℝ) + 1) ^ 3 * Ebound := by ring
            calc _ ≤ ∑ _w ∈ Finset.Icc wMin wMax, ((n : ℝ) + 1) ^ 3 * Ebound :=
                  sum_le_sum fun w _ ↦ h1 w
              _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 3 * Ebound) :=
                  hsum_const h_w_le (by positivity : 0 ≤ ((n : ℝ) + 1) ^ 3 * Ebound)
              _ = ((n : ℝ) + 1) ^ 4 * Ebound := by ring
        _ ≤ Real.exp (5 * G) * Ebound := by gcongr
        _ = Real.exp (5 * G + (15 * (k : ℝ) * Real.log (2 * (k : ℝ)) * ((n : ℝ) * L / G) -
              4500 / (k : ℝ) * ((n : ℝ) * L ^ 2 / G))) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (- ((n : ℝ) * L / G)) := Real.exp_le_exp.mpr (by linarith)
    have hunion :=
      (measureReal_mono (μ := colouredOutProb n k) hsub (measure_ne_top _ _)).trans
        (measureReal_union_le _ _)
    rw [h1_cyc, h2_snd] at hunion; linarith [hCol_le]
  · have hsub : Bad ⊆ {ω : ColouredOutConfig n k | ω.1 ∉ cycGoodEvent n k} := fun ω hω hcyc ↦ by
      obtain ⟨ℓ', hℓ', hbad_ℓ⟩ := Set.mem_iUnion₂.mp hω
      have hB_fl : ∀ H : Graph (Fin n) (Fin n × Fin k), H ≤ outGraph ω.1 →
          (∀ e ∈ E(H), ¬ H.IsBridge e) →
          {C : H.ConnectedComponent | 2 ≤ V(C.1).ncard}.ncard ≤ B := fun H hHS hnb ↦
        Nat.le_floor (ncard_nonTrivialComponents_le_of_bridgeless ω.1 H hHS hnb hcyc)
      exact hrho (extract_isolated_slots hk hk2n hq hnq B hB1 hkB_m0 hℓ' hB_fl hbad_ℓ).1
    have hle := (measureReal_mono hsub (measure_ne_top _ _)).trans_eq h1_cyc
    linarith [Real.exp_pos (- ((n : ℝ) * L / G))]

/-- Uniformly over all $q$ with $n - 1 \le q < k n$ (for fixed $k \ge 3$), the probability in
$G_{k, q}(n)$ of the union of minimal bad-colour events $\mathcal{A}_{q + \ell' - (n - 1)} \setminus
\mathcal{A}_{q + \ell' - (n - 1) - 1}$ across the generalized medium regime
$\lfloor n / (200 k^2) \rfloor + 1 \le \ell' \le n - m_0(n, k)$ tends to $0$ as $n \to \infty$. -/
theorem medium_regime_general_tendsto_zero (k : ℕ) (hk : 3 ≤ k) : Filter.Tendsto
    (fun n : ℕ ↦ sSup {p : ℝ | ∃ (q : ℕ) (hq : 0 < q), n - 1 ≤ q ∧ q < k * n ∧
      p = (colouredOutProb n k).real
        (⋃ ℓ' ∈ Finset.Icc (n / (200 * k ^ 2) + 1) (n - mZero n k),
          badColorEvent n k q (q + ℓ' - (n - 1)) hq \
            badColorEvent n k q (q + ℓ' - (n - 1) - 1) hq)})
    Filter.atTop (nhds 0) := by
  have hcyc0 : Tendsto (fun n : ℕ ↦ 1 - (kOutProb n k).real (cycGoodEvent n k)) atTop (nhds 0) := by
    simpa [cycGoodEvent] using
      tendsto_const_nhds (x := (1 : ℝ)) |>.sub (disjoint_cycles_bound_whp k (by omega))
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hexp0 : Tendsto (fun n : ℕ ↦
      Real.exp (- ((n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))))
      atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp
      (tendsto_atBot_mono' _ ?_ (tendsto_neg_atTop_atBot.comp hlog))
    filter_upwards [eventually_ge_atTop (max (200 * k ^ 2) 1000),
      hlog.eventually_ge_atTop (200 * (k : ℝ) ^ 2),
      hloglog.eventually_ge_atTop (5400000 * (k : ℝ) ^ 2 * Real.log (2 * (k : ℝ)))]
      with n hn hG hL
    obtain ⟨-, hG_pos, -, -, -, -, h5G, -, -, -, -⟩ := log_growth_arith hk hn hG hL
    change - ((n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤ - Real.log (n : ℝ)
    linarith
  have hsum0 : Tendsto (fun n : ℕ ↦ (1 - (kOutProb n k).real (cycGoodEvent n k)) +
      Real.exp (- ((n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))) atTop (nhds 0) := by
    simpa only [add_zero] using hcyc0.add hexp0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0 ?_ ?_
  · filter_upwards [eventually_ge_atTop (k + 2)] with n hn
    have : IsProbabilityMeasure (colouredOutProb n k) :=
      isProbabilityMeasure_colouredOutProb (by omega)
    refine le_trans measureReal_nonneg (le_csSup ⟨1, ?_⟩ ⟨n, by omega, by omega, by nlinarith, rfl⟩)
    rintro p ⟨q, hq, -, -, rfl⟩; exact measureReal_le_one
  · filter_upwards [eventually_ge_atTop (max (200 * k ^ 2) 1000),
      hlog.eventually_ge_atTop (200 * (k : ℝ) ^ 2),
      hloglog.eventually_ge_atTop (5400000 * (k : ℝ) ^ 2 * Real.log (2 * (k : ℝ)))]
      with n hn hG hL
    have : 200 * k ^ 2 ≤ n := le_trans (le_max_left _ _) hn
    have : k + 2 ≤ n := by nlinarith
    have : IsProbabilityMeasure (colouredOutProb n k) :=
      isProbabilityMeasure_colouredOutProb (by omega)
    refine csSup_le ⟨_, ⟨n, by omega, by omega, by nlinarith, rfl⟩⟩ ?_
    rintro p ⟨q, hq, hnq, hqk, rfl⟩
    exact medium_general_prob_le hk hn hq hnq hG hL

/-- For every fixed $k \ge 3$ and colour sequence $q(n)$ satisfying $n - 1 \le q(n) < k n$
eventually, w.h.p. $G_{k, q(n)}(n)$ avoids $\bigcup_{\ell' = \lfloor n / (200 k^2) \rfloor +
1}^{n - m_0(n, k)} (\mathcal{A}_{q(n) + \ell' - (n - 1)} \setminus
\mathcal{A}_{q(n) + \ell' - (n - 1) - 1})$. -/
theorem not_mem_badColorEvent_medium_general_whp (k : ℕ) (hk : 3 ≤ k) (qn : ℕ → ℕ)
    (hqn : ∀ n, 0 < qn n) (hq_range : ∀ᶠ n in Filter.atTop, n - 1 ≤ qn n ∧ qn n < k * n) :
    Whp fun n ↦ (colouredOutProb n k).real
      (⋃ ℓ' ∈ Finset.Icc (n / (200 * k ^ 2) + 1) (n - mZero n k),
        badColorEvent n k (qn n) (qn n + ℓ' - (n - 1)) (hqn n) \
          badColorEvent n k (qn n) (qn n + ℓ' - (n - 1) - 1) (hqn n))ᶜ := by
  apply Whp.of_one_sub_tendsto_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (medium_regime_general_tendsto_zero k hk) ?_ ?_
  · filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have : IsProbabilityMeasure (colouredOutProb n k) :=
      isProbabilityMeasure_colouredOutProb (by omega)
    exact sub_nonneg.mpr measureReal_le_one
  · filter_upwards [eventually_ge_atTop (k + 1), hq_range] with n hn ⟨hnq, hqk⟩
    have : IsProbabilityMeasure (colouredOutProb n k) :=
      isProbabilityMeasure_colouredOutProb (by omega)
    rw [measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
      ENNReal.toReal_one, sub_sub_cancel]
    refine le_csSup ⟨1, ?_⟩ ⟨qn n, hqn n, hnq, hqk, rfl⟩
    rintro p ⟨q, hq, -, -, rfl⟩; exact measureReal_le_one

end AnalyticAndMain

end Papers.arxiv_2210_01327
