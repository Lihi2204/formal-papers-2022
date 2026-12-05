module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Hannah E. Burson,
   Amanda Folsom, Chi-Yun Hsu, Isabella Negrini, Boya Wen, "Mock theta functions and related
   combinatorics", arXiv:2202.03329, https://arxiv.org/abs/2202.03329. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03329.OmegaSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.PathConnected

/-!
# Mock Theta Function $\omega(q)$: Beck-Type Excess Theorems and Corollaries

Lean 4 formalization (under standard Lean axioms) of the $B_\omega$ and $A_\omega$ bivariate
power-series expansions, Theorem 3.2 (`excess_parts_aOmega_bOmega`), the four proof derivatives,
and Corollaries 3.4 and 3.5 (`arXiv:2202.03329v1`, Section 3).

## Formalization Notes

In Corollaries 3.4 and 3.5 (`main.tex`, lines 372--376), the prose
restatement omits the bound $2j + 1 < 2k$ from `\eqref{eqn_d(A-B)dz2}` (line 349): inserting
$(2j + 1)^b$ as $2$-modular rows requires $\eta_1 < 2\xi_1$ (Cor. 3.4) and $\eta_1 < 2\lambda_1$
(Cor. 3.5). Both the repaired corollaries and the $n = 4$ counterexamples are formalized below.
-/

public section

open scoped BigOperators Finset
open Finset Filter Metric
open TauCeti (qPochhammer qPochhammerInf qPochhammer_zero qPochhammer_one qPochhammer_succ
  qPochhammer_succ_left qPochhammer_def qPochhammer_pos qPochhammer_ne_zero_iff
  qPochhammerInf_ne_zero_of_norm_lt_one qPochhammerInf_eq_mul_shift
  qPochhammerInf_eq_qPochhammer_mul tendsto_qPochhammer tendsto_qPochhammerInf_of_tendsto_zero)

namespace Papers.arxiv_2202_03329

private abbrev mulLeL := @mul_le_mul_of_nonneg_left
private abbrev mulLeR := @mul_le_mul_of_nonneg_right
private abbrev mulLe1 := @mul_le_of_le_one_right
private lemma nsq_lt1 {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]
private lemma prod_map_const_one {α : Type*} [CommMonoid α] (m : Multiset ℕ) {c : α}
    (hc : c = 1) : (m.map fun _ ↦ c).prod = 1 :=
  Multiset.prod_eq_one fun _ hx ↦ by obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx; exact hc

/-- Power-series expansion of $A_\omega(z; q)$ in terms of part counts $a_\omega(m, n)$ for
`‖q‖ < 1`, `‖z * q‖ < 1`, and `‖z ^ 2 * q ^ 3‖ < 1`. -/
theorem aOmegaBivarSeries_eq_tsum_bivar {z q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1)
    (hz2q3 : ‖z ^ 2 * q ^ 3‖ < 1) :
    aOmegaBivarSeries z q =
      ∑' n : ℕ, (∑ m ∈ range (n + 1), (aOmegaBivar m n : ℂ) * z ^ m) * q ^ n := by
  let wt : ℕ → ℂ := fun a ↦ if a = 1 then z else z ^ 2
  have hq2_r : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
  have hprod : ∀ {α : Type} [Field α] (f : ℕ → α) (c₁ c₂ Q : α) (k : ℕ), f 1 = c₁ →
      (∀ j, f (2 * (j + 1) + 1) = c₂) →
      (∏ a ∈ oddPartsUpTo k, (1 - f a * Q ^ a)⁻¹) =
        ((1 - c₁ * Q) * qPochhammer (c₂ * Q ^ 3) (Q ^ 2) k)⁻¹ := fun f c₁ c₂ Q k h1 h2 ↦ by
    rw [oddPartsUpTo_def, prod_image fun _ _ _ _ h ↦ by omega, prod_range_succ',
      mul_comm _ (1 - f _ * _)⁻¹, mul_inv]
    congr 1; · rw [h1, pow_one]
    · rw [prod_inv_distrib, qPochhammer_def]; congr 1
      exact prod_congr rfl fun j _ ↦ by rw [h2 j]; ring
  have hprodR k : (∏ a ∈ oddPartsUpTo k, (1 - ‖wt a‖ * ‖q‖ ^ a)⁻¹) =
      ((1 - ‖z * q‖) * qPochhammer ‖z ^ 2 * q ^ 3‖ (‖q‖ ^ 2) k)⁻¹ := by
    rw [hprod (fun a ↦ ‖wt a‖) ‖z‖ ‖z ^ 2‖ ‖q‖ k (by simp [wt]) (fun j ↦ by simp [wt]),
      norm_mul, norm_mul, norm_pow, norm_pow]
  have hc := qPInf_pos (norm_nonneg _) hz2q3 (by positivity) hq2_r
  have h1mq : 0 < 1 - ‖z * q‖ := sub_pos.mpr hzq
  have hcol : Summable fun k : ℕ ↦ ‖z‖ * ‖q‖ ^ (k + 1) *
      ∏ a ∈ oddPartsUpTo k, (1 - ‖wt a‖ * ‖q‖ ^ a)⁻¹ :=
    Summable.of_nonneg_of_le (fun k ↦ by
      rw [hprodR k]; exact mul_nonneg (by positivity) (inv_nonneg.mpr (mul_nonneg h1mq.le
        (qPochhammer_pos hz2q3 (by positivity) hq2_r.le k).le)))
      (fun k ↦ by
        rw [hprodR k, ← div_eq_mul_inv, pow_succ', ← mul_assoc]
        exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ ‖z‖ * ‖q‖ * ‖q‖ ^ k)
          (mul_pos h1mq hc) (mulLeL (qP_real_ge_inf (norm_nonneg _)
            hz2q3 (by positivity) hq2_r le_rfl k) h1mq.le)).trans_eq (by ring))
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
        (‖z‖ * ‖q‖ / ((1 - ‖z * q‖) * qPochhammerInf ‖z ^ 2 * q ^ 3‖ (‖q‖ ^ 2))))
  have hmain := (tsum_oddFerrers_wt (fun _ ↦ z) wt (fun k a ha ↦ by
    obtain ⟨j, _, rfl⟩ := mem_image.mp (oddPartsUpTo_def k ▸ ha); rcases j with _ | j
    · simpa [wt] using hzq
    · dsimp only [wt]; rw [ite_eq_right_iff.mpr (by omega), show 2 * (j + 1) + 1 = 3 + 2 * j by
        omega, pow_add, ← mul_assoc, pow_mul, norm_mul, norm_pow]
      exact (mulLe1 (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (nsq_lt1 hq).le)).trans_lt hz2q3)
    hcol).2
  rw [aOmegaBivarSeries_def, tsum_congr fun k ↦ by
      rw [div_eq_mul_inv, ← hprod wt z (z ^ 2) q k rfl (fun j ↦ by simp [wt])], hmain]
  refine tsum_congr fun n ↦ congrArg (· * q ^ n) ?_
  have hm (m : Multiset ℕ) (hm_pos : ∀ a ∈ m, 0 < a) :
      (m.map wt).prod = z ^ (m.card + (m.filter (1 < ·)).card) := by
    induction m using Multiset.induction_on with | empty => simp | cons a s ih =>
      have := hm_pos a (Multiset.mem_cons_self a s)
      rw [Multiset.map_cons, Multiset.prod_cons, ih fun b hb ↦
        hm_pos b (Multiset.mem_cons_of_mem hb), Multiset.card_cons]
      by_cases ha1 : a = 1
      · subst ha1; simp only [wt, ↓reduceIte, lt_irrefl, not_false_eq_true,
          Multiset.filter_cons_of_neg]; rw [← pow_succ']; congr 1; omega
      · rw [Multiset.filter_cons_of_pos s (by omega), Multiset.card_cons]
        simp only [wt, ha1, ↓reduceIte]; rw [← pow_add]; congr 1; omega
  have heq : ∑ F ∈ aOmegaTwoSet n, z * (F.rest.parts.map wt).prod =
      ∑ p ∈ aOmegaSet n, z ^ p.parts.card := by
    have hF : ∀ F ∈ aOmegaTwoSet n, z * (F.rest.parts.map wt).prod =
        z ^ (F.numRows + F.numRowsWithTwo) := fun F _ ↦ by
      rw [F.numRows_def, F.numRowsWithTwo_def, hm F.rest.parts fun _ ↦ F.rest.parts_pos,
        ← pow_succ']; congr 1; omega
    rw [sum_congr rfl hF, ← sum_coe_sort (aOmegaSet n), ← sum_coe_sort (aOmegaTwoSet n)]
    exact (Fintype.sum_equiv (aOmegaEquivAOmegaTwo n) _ _ fun p ↦ by
      rw [card_parts_eq_numRows_add_numRowsWithTwo]).symm
  rw [heq, sum_fib_bivar (aOmegaSet n) (n + 1) (fun p ↦ p.parts.card)
    (fun p _ ↦ Nat.lt_succ_of_le (card_parts_le_n p))]
  exact sum_congr rfl fun m _ ↦ by rw [aOmegaBivar_def]
private def bOmegaSmallestSet (k M : ℕ) : Finset ℕ :=
  Ico (k + 1) (2 * k + 3) ∪ (range M).image (fun j ↦ 2 * (k + 1) + 2 + 2 * j)
private lemma bOmegaSmallestSet_pos (k M a : ℕ) (ha : a ∈ bOmegaSmallestSet k M) : 0 < a :=
  (mem_union.mp ha).elim (fun h ↦ by have := mem_Ico.mp h; omega)
    (fun h ↦ by obtain ⟨j, _, rfl⟩ := mem_image.mp h; omega)
private lemma bOmegaSmallestSet_prod {α : Type} [Field α] (w Q : α) (k M : ℕ) :
    (∏ a ∈ bOmegaSmallestSet k M, (1 - w * Q ^ a)⁻¹) =
      (qPochhammer (w * Q ^ (k + 1)) Q (k + 2) *
        qPochhammer (w * Q ^ (2 * (k + 1) + 2)) (Q ^ 2) M)⁻¹ := by
  have hdisj : Disjoint (Ico (k + 1) (2 * k + 3))
      ((range M).image (fun j ↦ 2 * (k + 1) + 2 + 2 * j)) := disjoint_left.mpr fun a ha1 ha2 ↦ by
    obtain ⟨j, _, rfl⟩ := mem_image.mp ha2; have := mem_Ico.mp ha1; omega
  rw [bOmegaSmallestSet, prod_union hdisj, mul_inv]; congr 1
  · have hico : Ico (k + 1) (2 * k + 3) = (range (k + 2)).image (fun j ↦ k + 1 + j) := by
      ext a; simp only [mem_Ico, mem_image, mem_range]
      exact ⟨fun h ↦ ⟨a - (k + 1), by omega, by omega⟩, fun ⟨j, hj, ha⟩ ↦ by omega⟩
    rw [hico, prod_image fun _ _ _ _ h ↦ by omega, prod_inv_distrib, qPochhammer_def]
    congr 1; exact prod_congr rfl fun j _ ↦ by rw [pow_add]; ring
  · rw [prod_image fun _ _ _ _ h ↦ by omega, prod_inv_distrib, qPochhammer_def]
    congr 1; exact prod_congr rfl fun j _ ↦ by rw [pow_add]; ring
private def bOmegaSmallestEquiv {k n M : ℕ} (hkn : k + 1 ≤ n) (hnM : n ≤ M) :
    ((bOmegaSet n).filter fun p ↦ p.smallestPart = k + 1) ≃
      restrictedParts (bOmegaSmallestSet k M) (n - (k + 1)) where
  toFun p :=
    have hm : k + 1 ∈ p.1.parts := by
      have hm₀ := p.1.smallestPart_mem_parts (mem_bOmegaSet.mp (Finset.mem_filter.mp p.2).1).1
      rwa [(Finset.mem_filter.mp p.2).2] at hm₀
    let q : (n - (k + 1)).Partition := ⟨p.1.parts.erase (k + 1),
      fun ha ↦ p.1.parts_pos (Multiset.mem_of_mem_erase ha), by
        have hs := congrArg Multiset.sum (Multiset.cons_erase hm)
        rw [Multiset.sum_cons, p.1.parts_sum] at hs; omega⟩
    have hq : q ∈ restrictedParts (bOmegaSmallestSet k M) (n - (k + 1)) := by
      rw [restrictedParts_def, Finset.mem_filter]; refine ⟨mem_univ _, fun a ha ↦ ?_⟩
      obtain ⟨hb, hsp⟩ := Finset.mem_filter.mp p.2; have ham := Multiset.mem_of_mem_erase ha
      have hale : k + 1 ≤ a := hsp ▸ p.1.smallestPart_le_of_mem ham
      have han : a ≤ n := p.1.parts_sum ▸ Multiset.le_sum_of_mem ham
      rcases Nat.even_or_odd a with ⟨j, rfl⟩ | ha_odd
      · exact (lt_or_ge (j + j) (2 * k + 3)).elim
          (fun hlt ↦ mem_union_left _ (mem_Ico.mpr ⟨hale, hlt⟩))
          (fun _ ↦ mem_union_right _
            (mem_image.mpr ⟨j - (k + 2), mem_range.mpr (by omega), by omega⟩))
      · have := (mem_bOmegaSet.mp hb).2 a ham ha_odd
        exact mem_union_left _ (mem_Ico.mpr ⟨hale, by omega⟩)
    ⟨q, hq⟩
  invFun r :=
    let p : n.Partition := ⟨(k + 1) ::ₘ r.1.parts,
      fun ha ↦ (Multiset.mem_cons.mp ha).elim (fun _ ↦ by omega) r.1.parts_pos,
      by rw [Multiset.sum_cons, r.1.parts_sum]; omega⟩
    have hr2 : ∀ a ∈ r.1.parts, a ∈ bOmegaSmallestSet k M := fun a ha ↦ by
      let q : (n - (k + 1)).Partition := r.1
      have h' : q ∈ restrictedParts (bOmegaSmallestSet k M) (n - (k + 1)) := r.2
      rw [restrictedParts_def, Finset.mem_filter] at h'; exact h'.2 a ha
    have hsp_p : p.smallestPart = k + 1 := (Nat.Partition.smallestPart_eq_iff (by omega)).mpr
      ⟨Multiset.mem_cons_self _ _, fun a ha ↦ (Multiset.mem_cons.mp ha).elim (·.ge)
        fun har ↦ (mem_union.mp (hr2 a har)).elim
          (fun h1 ↦ (mem_Ico.mp h1).1) (fun h2 ↦ by obtain ⟨j, _, rfl⟩ := mem_image.mp h2; omega)⟩
    ⟨p, Finset.mem_filter.mpr ⟨mem_bOmegaSet.mpr ⟨by omega, fun a ha ha_odd ↦ by
      rw [hsp_p]; rcases Multiset.mem_cons.mp ha with rfl | har
      · omega
      · rcases mem_union.mp (hr2 a har) with h1 | h2
        · have := (mem_Ico.mp h1).2; rcases ha_odd with ⟨m, rfl⟩; omega
        · obtain ⟨j, _, rfl⟩ := mem_image.mp h2; rcases ha_odd with ⟨m, _⟩; omega⟩, hsp_p⟩⟩
  left_inv p := Subtype.ext <| Nat.Partition.ext <| Multiset.cons_erase <| by
    have hm₀ := p.1.smallestPart_mem_parts (mem_bOmegaSet.mp (Finset.mem_filter.mp p.2).1).1
    rwa [(Finset.mem_filter.mp p.2).2] at hm₀
  right_inv r := Subtype.ext <| Nat.Partition.ext <| Multiset.erase_cons_head (k + 1) r.1.parts
private lemma sum_bOmegaSmallest_fiber {α : Type} [CommSemiring α] (k n M : ℕ) (hnM : n ≤ M)
    (x : α) :
    (∑ p ∈ (bOmegaSet n).filter (fun p ↦ p.smallestPart = k + 1), x ^ p.parts.card) =
      if k + 1 ≤ n then
        x * ∑ r ∈ restrictedParts (bOmegaSmallestSet k M) (n - (k + 1)),
          (r.parts.map fun _ ↦ x).prod
      else 0 := by
  by_cases hkn : k + 1 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), mul_sum]
    refine sum_bij (fun p hp ↦ (bOmegaSmallestEquiv hkn hnM ⟨p, hp⟩).1)
      (fun p hp ↦ (bOmegaSmallestEquiv hkn hnM ⟨p, hp⟩).2)
      (fun _ _ _ _ h ↦ congrArg Subtype.val
        ((bOmegaSmallestEquiv hkn hnM).injective (Subtype.ext h)))
      (fun r hr ↦ ⟨((bOmegaSmallestEquiv hkn hnM).symm ⟨r, hr⟩).1,
        ((bOmegaSmallestEquiv hkn hnM).symm ⟨r, hr⟩).2,
        congrArg Subtype.val ((bOmegaSmallestEquiv hkn hnM).apply_symm_apply ⟨r, hr⟩)⟩)
      fun p hp ↦ ?_
    have hm : k + 1 ∈ p.parts := by
      rw [← (Finset.mem_filter.mp hp).2]
      exact p.smallestPart_mem_parts (mem_bOmegaSet.mp (Finset.mem_filter.mp hp).1).1
    have hc : p.parts.card = (p.parts.erase (k + 1)).card + 1 := by
      conv_lhs => rw [← Multiset.cons_erase hm, Multiset.card_cons]
    dsimp [bOmegaSmallestEquiv]; simp [hc, pow_succ']
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn]
    exact sum_eq_zero fun p hp ↦ absurd (p.parts_sum ▸ Multiset.le_sum_of_mem (by
      rw [← (Finset.mem_filter.mp hp).2]
      exact p.smallestPart_mem_parts (mem_bOmegaSet.mp (Finset.mem_filter.mp hp).1).1)) hkn
private lemma bOmegaBivar_sum_eq {z q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    (Summable fun n : ℕ ↦ (∑ m ∈ range (n + 1), (bOmegaBivar m n : ℝ) * ‖z‖ ^ m) * ‖q‖ ^ n) ∧
      bOmegaBivarSeries z q =
        ∑' n : ℕ, (∑ m ∈ range (n + 1), (bOmegaBivar m n : ℂ) * z ^ m) * q ^ n := by
  have hq2 := nsq_lt1 hq; have hq2_r : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
  have hSB k M a (ha : a ∈ bOmegaSmallestSet k M) : ‖z * q ^ a‖ < 1 :=
    (norm_mpow_le hq le_rfl (bOmegaSmallestSet_pos k M a ha)).trans_lt hzq
  let fk : ℕ → ℕ → ℂ := fun k n ↦
    (∑ p ∈ (bOmegaSet n).filter (fun p ↦ p.smallestPart = k + 1), z ^ p.parts.card) * q ^ n
  let rk : ℕ → ℕ → ℝ := fun k n ↦
    (∑ p ∈ (bOmegaSet n).filter (fun p ↦ p.smallestPart = k + 1), ‖z‖ ^ p.parts.card) * ‖q‖ ^ n
  have hrk_nn k n : 0 ≤ rk k n := mul_nonneg (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  set c₁ := qPochhammerInf ‖z * q‖ ‖q‖; set c₂ := qPochhammerInf ‖z * q‖ (‖q‖ ^ 2)
  obtain ⟨hc₁, _⟩ := norm_qP_ge_inf (norm_nonneg _) hzq hq le_rfl 0
  have hc₂ := qPInf_pos (norm_nonneg _) hzq (by positivity) hq2_r
  have hterm_r k N : ∑ n ∈ range N, rk k n ≤ ‖z‖ * ‖q‖ ^ (k + 1) / (c₁ * c₂) := by
    let g : ℕ → ℝ := fun n ↦ (if k + 1 ≤ n then ‖z‖ * ∑ r ∈ restrictedParts
      (bOmegaSmallestSet k N) (n - (k + 1)), (r.parts.map fun _ ↦ ‖z‖).prod else 0) * ‖q‖ ^ n
    have hg_nn n : 0 ≤ g n := by
      dsimp only [g]; split_ifs <;> [exact mul_nonneg (mul_nonneg (norm_nonneg _) (sum_nonneg
        fun _ _ ↦ Multiset.prod_nonneg fun a ha ↦ by
          obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp ha; exact norm_nonneg _)) (by positivity);
        exact mul_nonneg le_rfl (by positivity)]
    obtain ⟨hs_g, he_g0⟩ := real_tsum_restrictedParts (bOmegaSmallestSet k N)
      (bOmegaSmallestSet_pos k N) (fun _ ↦ ‖z‖) (norm_nonneg q)
      (fun a ha ↦ by simpa [Real.norm_of_nonneg, norm_mul, norm_pow] using hSB k N a ha)
      (fun _ _ ↦ norm_nonneg _) (k + 1) (norm_nonneg z)
    have hrk_eq : ∑ n ∈ range N, rk k n = ∑ n ∈ range N, g n := sum_congr rfl fun n hn ↦ by
      dsimp only [rk, g]; rw [sum_bOmegaSmallest_fiber k n N (mem_range.mp hn).le ‖z‖]
    have hd1 : c₁ ≤ qPochhammer (‖z‖ * ‖q‖ ^ (k + 1)) ‖q‖ (k + 2) :=
      qP_real_ge_inf (norm_nonneg _) hzq (norm_nonneg q) hq
        (by simpa [norm_mul, norm_pow] using norm_mpow_le hq le_rfl (by omega : 1 ≤ k + 1)) (k +
          2)
    have hd2 : c₂ ≤ qPochhammer (‖z‖ * ‖q‖ ^ (2 * (k + 1) + 2)) (‖q‖ ^ 2) N :=
      qP_real_ge_inf (norm_nonneg _) hzq (by positivity) hq2_r
        (by simpa [norm_mul, norm_pow] using
          norm_mpow_le hq le_rfl (by omega : 1 ≤ 2 * (k + 1) + 2)) N
    rw [hrk_eq]; refine (hs_g.sum_le_tsum (range N) fun n _ ↦ hg_nn n).trans
      ((he_g0.trans (congrArg _ (bOmegaSmallestSet_prod ‖z‖ ‖q‖ k N))) ▸ ?_)
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity : 0 ≤ ‖z‖ * ‖q‖ ^ (k + 1)) (mul_pos hc₁ hc₂)
      (mul_le_mul hd1 hd2 hc₂.le (hc₁.le.trans hd1))
  have hrk_row k : Summable (rk k) ∧ (∑' n : ℕ, rk k n) ≤ ‖z‖ * ‖q‖ ^ (k + 1) / (c₁ * c₂) :=
    have hs := summable_of_sum_range_le (hrk_nn k) (hterm_r k)
    ⟨hs, hs.tsum_le_of_sum_range_le (hterm_r k)⟩
  have hcol_r : Summable fun k ↦ ∑' n : ℕ, rk k n :=
    Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg (hrk_nn k)) (fun k ↦ (hrk_row k).2) <|
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖z‖ * ‖q‖ / (c₁ * c₂))).congr
        fun k ↦ by rw [pow_succ']; ring
  have hPR k n : ‖fk k n‖ ≤ rk k n := by
    dsimp only [fk, rk]; rw [norm_mul, norm_pow]
    refine mulLeR ((norm_sum_le _ _).trans_eq (sum_congr rfl fun p _ ↦ by rw [norm_pow]))
      (by positivity)
  obtain ⟨hRn, hcomm⟩ := double_tsum_comm hrk_nn hPR (fun k ↦ (hrk_row k).1) hcol_r
  have hfib_sum {α : Type} [CommSemiring α] (x : α) (n : ℕ) :
      (∑ k ∈ range n, ∑ p ∈ (bOmegaSet n).filter (fun p ↦ p.smallestPart = k + 1),
        x ^ p.parts.card) = ∑ p ∈ bOmegaSet n, x ^ p.parts.card := by
    have hflt k : (bOmegaSet n).filter (fun p ↦ p.smallestPart - 1 = k) =
        (bOmegaSet n).filter (fun p ↦ p.smallestPart = k + 1) := by
      ext p; simp only [Finset.mem_filter]; exact and_congr_right fun hp ↦ by
        have := p.smallestPart_pos (mem_bOmegaSet.mp hp).1; omega
    simpa [hflt] using sum_fib_filt (bOmegaSet n) n (fun p ↦ p.smallestPart - 1)
      (fun p hp ↦ mem_range.mpr (by
        have h1 := p.smallestPart_pos (mem_bOmegaSet.mp hp).1
        have h2 := p.parts_sum ▸ Multiset.le_sum_of_mem
          (p.smallestPart_mem_parts (mem_bOmegaSet.mp hp).1); omega))
      fun _ p ↦ x ^ p.parts.card
  have hfk_sum k : (∑' n : ℕ, fk k n) = z * q ^ (k + 1) / (qPochhammer (z * q ^ (k + 1)) q
      (k + 2) * qPochhammerInf (z * q ^ (2 * (k + 1) + 2)) (q ^ 2)) := by
    refine tendsto_nhds_unique (Summable.of_norm <| (hrk_row k).1.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (hPR k)).hasSum.tendsto_sum_nat ?_
    let tail : ℕ → ℂ := fun M ↦ ∑' n : ℕ, (if M ≤ n then
      (if k + 1 ≤ n then z * ∑ r ∈ restrictedParts (bOmegaSmallestSet k M) (n - (k + 1)),
        (r.parts.map fun _ ↦ z).prod else 0) * q ^ n else 0)
    have hts M : (∑ n ∈ range M, fk k n) = z * q ^ (k + 1) / (qPochhammer (z * q ^ (k + 1)) q
        (k + 2) * qPochhammer (z * q ^ (2 * (k + 1) + 2)) (q ^ 2) M) - tail M := by
      have h1 := tsum_restrictedParts (bOmegaSmallestSet k M) (bOmegaSmallestSet_pos k M)
        (fun _ ↦ z) (hSB k M) (k + 1) z
      have hsum_t : Summable fun n ↦ (if k + 1 ≤ n then
          z * ∑ r ∈ restrictedParts (bOmegaSmallestSet k M) (n - (k + 1)),
            (r.parts.map fun _ ↦ z).prod else 0) * q ^ n :=
        Summable.of_norm_bounded h1.1 fun n ↦ by
          rw [norm_mul, norm_pow]; refine mulLeR ?_ (by positivity)
          split_ifs
          · rw [norm_mul]; exact mulLeL ((norm_sum_le _ _).trans (sum_le_sum fun r _ ↦
              (norm_multiset_map_prod _ _).le)) (norm_nonneg _)
          · simp
      have hsp := hsum_t.sum_add_tsum_nat_add M
      rw [h1.2, bOmegaSmallestSet_prod, mul_inv, ← div_eq_mul_inv] at hsp
      have heq : (∑ n ∈ range M, fk k n) = ∑ n ∈ range M, (if k + 1 ≤ n then z *
          ∑ r ∈ restrictedParts (bOmegaSmallestSet k M) (n - (k + 1)),
            (r.parts.map fun _ ↦ z).prod else 0) * q ^ n := sum_congr rfl fun n hn ↦ by
        dsimp only [fk]; rw [sum_bOmegaSmallest_fiber k n M (mem_range.mp hn).le z]
      rw [heq, show tail M = _ from tsum_ite_ge_shift M _]; linear_combination hsp
    have htail_lim : Tendsto tail atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun M ↦ ∑' m : ℕ, rk k (m + M)) (fun M ↦ ?_)
        (tendsto_sum_nat_add (rk k))
      rw [← tsum_ite_ge_shift M (rk k)]
      have hterm_le n : ‖if M ≤ n then (if k + 1 ≤ n then z *
          ∑ r ∈ restrictedParts (bOmegaSmallestSet k M) (n - (k + 1)),
            (r.parts.map fun _ ↦ z).prod else 0) * q ^ n else 0‖ ≤
          if M ≤ n then rk k n else 0 := by
        by_cases hMn : M ≤ n
        · simp only [hMn, ↓reduceIte]; dsimp only [rk]
          rw [sum_bOmegaSmallest_fiber k n n le_rfl ‖z‖, norm_mul, norm_pow]
          refine mulLeR ?_ (by positivity); split_ifs with hkn
          · rw [norm_mul]; refine mulLeL ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
            have hsub' : restrictedParts (bOmegaSmallestSet k M) (n - (k + 1)) ⊆
                restrictedParts (bOmegaSmallestSet k n) (n - (k + 1)) := fun r hr ↦ by
              rw [restrictedParts_def, Finset.mem_filter] at hr ⊢
              exact ⟨mem_univ _, fun a ha ↦
                (mem_union.mp (hr.2 a ha)).elim (mem_union_left _)
                  fun h2 ↦ let ⟨j, hj, hje⟩ := mem_image.mp h2
                    mem_union_right _ (mem_image.mpr
                      ⟨j, mem_range.mpr ((mem_range.mp hj).trans_le hMn), hje⟩)⟩
            exact (sum_le_sum fun r _ ↦ (norm_multiset_map_prod r.parts _).le).trans
              (sum_le_sum_of_subset_of_nonneg hsub' fun _ _ _ ↦ Multiset.prod_nonneg fun _ hx ↦ by
                obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _)
          · simp
        · simp [hMn]
      have hs_tail : Summable fun n ↦ if M ≤ n then rk k n else 0 :=
        (hrk_row k).1.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact hrk_nn k _; exact le_rfl])
          fun n ↦ by split_ifs <;> [exact le_rfl; exact hrk_nn k n]
      have hs_P := hs_tail.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      exact (norm_tsum_le_tsum_norm hs_P).trans (hs_P.tsum_le_tsum hterm_le hs_tail)
    have hprod_lim : Tendsto (fun M ↦ z * q ^ (k + 1) / (qPochhammer (z * q ^ (k + 1)) q
        (k + 2) * qPochhammer (z * q ^ (2 * (k + 1) + 2)) (q ^ 2) M)) atTop
        (nhds (z * q ^ (k + 1) / (qPochhammer (z * q ^ (k + 1)) q (k + 2) *
          qPochhammerInf (z * q ^ (2 * (k + 1) + 2)) (q ^ 2)))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_qPochhammer hq2 _))
        (mul_ne_zero (qP_mul_pow_ne0 hq hzq (by omega) (k + 2))
          (qPochhammerInf_ne_zero_of_norm_lt_one hq2
            ((norm_mpow_le hq le_rfl (by omega : 1 ≤ 2 * (k + 1) + 2)).trans_lt hzq)))
    exact ((hprod_lim.sub htail_lim).congr fun M ↦ (hts M).symm).trans_eq
      (congrArg nhds (sub_zero _))
  have hzero (n k : ℕ) (hk : k ∉ range n) :
      (bOmegaSet n).filter (fun p ↦ p.smallestPart = k + 1) = ∅ :=
    filter_eq_empty_iff.mpr fun p hp he ↦ by
      rw [mem_range] at hk
      have := p.parts_sum ▸ Multiset.le_sum_of_mem
        (p.smallestPart_mem_parts (mem_bOmegaSet.mp hp).1); omega
  refine ⟨hRn.congr fun n ↦ ?_, ?_⟩
  · rw [tsum_eq_sum (s := range n) fun k hk ↦ by dsimp only [rk]; rw [hzero n k hk, sum_empty,
        zero_mul], ← sum_mul, hfib_sum ‖z‖ n, sum_fib_bivar (bOmegaSet n) (n + 1) (·.parts.card)
        (fun p _ ↦ Nat.lt_succ_of_le (card_parts_le_n p)) ‖z‖]
    exact congrArg (· * ‖q‖ ^ n) (sum_congr rfl fun m _ ↦ by rw [bOmegaBivar_def])
  · rw [bOmegaBivarSeries_def, tsum_congr fun k ↦ (hfk_sum k).symm, hcomm]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_eq_sum (s := range n) fun k hk ↦ by dsimp only [fk]; rw [hzero n k hk, sum_empty,
        zero_mul], ← sum_mul, hfib_sum z n, sum_fib_bivar (bOmegaSet n) (n + 1) (·.parts.card)
        (fun p _ ↦ Nat.lt_succ_of_le (card_parts_le_n p)) z]
    exact congrArg (· * q ^ n) (sum_congr rfl fun m _ ↦ by rw [bOmegaBivar_def])

/-- Power-series expansion of $B_\omega(z; q)$ in terms of part counts $b_\omega(m, n)$ for
`‖q‖ < 1` and `‖z * q‖ < 1`. -/
theorem bOmegaBivarSeries_eq_tsum_bivar {z q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    bOmegaBivarSeries z q =
      ∑' n : ℕ, (∑ m ∈ range (n + 1), (bOmegaBivar m n : ℂ) * z ^ m) * q ^ n :=
  (bOmegaBivar_sum_eq hq hzq).2

/-- Equality of bivariate combinatorial counts $b_\omega(m, n) = a_{\omega,2}(m, n)$ for all
`m, n : ℕ`. -/
theorem bOmegaBivar_eq_aOmegaTwoBivar (m n : ℕ) : bOmegaBivar m n = aOmegaTwoBivar m n := by
  have hhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hsB1 := (bOmegaBivar_sum_eq (z := 1) hhalf (by simpa using hhalf)).1
  have hsA1 := (aOmegaTwoTilde_sum_eq (z := 1) hhalf (by simpa using hhalf)).1
  have hpoly (z : ℂ) (hz : ‖z‖ < 1) :
      (∑ j ∈ range (n + 1), (bOmegaBivar j n : ℂ) * z ^ j) =
        ∑ j ∈ range (n + 1), (aOmegaTwoBivar j n : ℂ) * z ^ j := by
    have hbd (coeff : ℕ → ℕ → ℕ) (hs : Summable fun k : ℕ ↦
        (∑ j ∈ range (k + 1), (coeff j k : ℝ) * ‖(1 : ℂ)‖ ^ j) * ‖(1 / 2 : ℂ)‖ ^ k) :
        Summable fun k : ℕ ↦
          ‖∑ j ∈ range (k + 1), (coeff j k : ℂ) * z ^ j‖ * (1 / 2 : ℝ) ^ k := by
      rw [show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at hs
      exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦
        mulLeR ((norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ by
          rw [norm_mul, Complex.norm_natCast, norm_pow, norm_one, one_pow]
          exact mulLeL (pow_le_one₀ (norm_nonneg z) hz.le) (Nat.cast_nonneg _)))
          (by positivity)) hs
    exact congrFun (omega_eq_tsum_eq (r := 1 / 2) (by norm_num) (hbd bOmegaBivar hsB1)
      (hbd aOmegaTwoBivar (by simpa [aOmegaTwoColBivar_eq_aOmegaTwoBivar] using hsA1))
      fun q hq_lt ↦ by
        have hq1 : ‖q‖ < 1 := hq_lt.trans (by norm_num)
        have hzq : ‖z * q‖ < 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg q) hz.le).trans_lt hq1
        rw [← bOmegaBivarSeries_eq_tsum_bivar hq1 hzq,
          ← aOmegaTwoBivarSeries_eq_tsum_bivar hq1 hzq,
          bOmegaBivarSeries_eq_aOmegaTwoBivarSeries hq1 hzq]) n
  have hb0 j (hj : j ∉ range (n + 1)) : (bOmegaBivar j n : ℂ) = 0 := by
    rw [mem_range] at hj; rw [Nat.cast_eq_zero, bOmegaBivar_def]
    exact Finset.card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have := card_parts_le_n p; have := (Finset.mem_filter.mp hp).2; omega)
  have ha0 j (hj : j ∉ range (n + 1)) : (aOmegaTwoBivar j n : ℂ) = 0 := by
    rw [mem_range] at hj; rw [Nat.cast_eq_zero, aOmegaTwoBivar_def]
    exact Finset.card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun F hF ↦ by
      obtain ⟨hmF, hrow⟩ := Finset.mem_filter.mp hF
      have := mem_aOmegaTwoSet.mp hmF; have := card_parts_le_n F.rest; have := F.firstRow_le
      rw [F.numRows_def] at hrow; omega)
  exact Nat.cast_injective <| congrFun (omega_eq_tsum_eq (c₁ := fun j ↦ (bOmegaBivar j n : ℂ))
    (c₂ := fun j ↦ (aOmegaTwoBivar j n : ℂ)) (r := 1) one_pos
    (summable_of_ne_finset_zero (s := range (n + 1)) fun j hj ↦ by simp [hb0 j hj])
    (summable_of_ne_finset_zero (s := range (n + 1)) fun j hj ↦ by simp [ha0 j hj])
    fun z hz ↦ by
      rw [tsum_eq_sum (s := range (n + 1)) fun j hj ↦ by simp [hb0 j hj],
        tsum_eq_sum (s := range (n + 1)) fun j hj ↦ by simp [ha0 j hj], hpoly z hz]) m

/-- Univariate partition identity $b_\omega(n) = a_\omega(n)$ for every `n : ℕ`. -/
theorem bOmegaCount_eq_aOmegaCount (n : ℕ) : bOmegaCount n = aOmegaCount n := by
  rw [bOmegaCount_def, aOmegaCount_eq_aOmegaTwoCount, aOmegaTwoCount_def]
  have hB := sum_fib_bivar (bOmegaSet n) (n + 1) (fun p ↦ p.parts.card)
    (fun p _ ↦ Nat.lt_succ_of_le (card_parts_le_n p)) (1 : ℕ)
  have hA := sum_fib_bivar (aOmegaTwoSet n) (n + 1) (·.numRows)
    (fun F hF ↦ by
      have := mem_aOmegaTwoSet.mp hF; have := card_parts_le_n F.rest; have := F.firstRow_le
      rw [F.numRows_def]; omega) (1 : ℕ)
  simp only [one_pow, mul_one, sum_const, smul_eq_mul, ← bOmegaBivar_def,
    ← aOmegaTwoBivar_def] at hB hA
  rw [hB, hA]; exact sum_congr rfl fun m _ ↦ bOmegaBivar_eq_aOmegaTwoBivar m n

/-! ### Beck-Type Excess Theorem, Four-Proof Intermediates, and Rectangular-Pair Corollaries -/

private lemma numRows_le_n {n : ℕ} {F : OddFerrersDiagram n} (hF : F ∈ aOmegaTwoSet n) :
    F.numRows ≤ n := by
  have := mem_aOmegaTwoSet.mp hF; have := card_parts_le_n F.rest; have := F.firstRow_le
  rw [F.numRows_def]; omega
private lemma sum_parts_aOmegaSet_eq_numRows_add_withTwo (n : ℕ) :
    ∑ p ∈ aOmegaSet n, p.parts.card =
      (∑ F ∈ aOmegaTwoSet n, F.numRows) + ∑ F ∈ aOmegaTwoSet n, F.numRowsWithTwo := by
  rw [← sum_add_distrib, ← sum_coe_sort (aOmegaSet n), ← sum_coe_sort (aOmegaTwoSet n)]
  exact Fintype.sum_equiv (aOmegaEquivAOmegaTwo n) _ _ card_parts_eq_numRows_add_numRowsWithTwo
private lemma sum_wt_bivar {α : Type*} (S : Finset α) (N : ℕ) (key : α → ℕ)
    (hmaps : ∀ x ∈ S, key x < N) :
    ∑ x ∈ S, key x = ∑ m ∈ range N, m * (S.filter fun x ↦ key x = m).card := by
  simpa [sum_const, smul_eq_mul, mul_comm] using
    (sum_fib_filt S N key (fun x hx ↦ mem_range.mpr (hmaps x hx)) fun m _ ↦ m).symm

/-- The total number of parts across `bOmegaSet n` equals the total number of rows across
`aOmegaTwoSet n`. -/
theorem sum_parts_bOmegaSet_eq_sum_numRows_aOmegaTwoSet (n : ℕ) :
    ∑ p ∈ bOmegaSet n, p.parts.card = ∑ F ∈ aOmegaTwoSet n, F.numRows := by
  have hB := sum_wt_bivar (bOmegaSet n) (n + 1) (·.parts.card)
    fun p _ ↦ Nat.lt_succ_of_le (card_parts_le_n p)
  have hA := sum_wt_bivar (aOmegaTwoSet n) (n + 1) (·.numRows)
    fun F hF ↦ Nat.lt_succ_of_le (numRows_le_n hF)
  simp_rw [← bOmegaBivar_def] at hB; simp_rw [← aOmegaTwoBivar_def] at hA
  rw [hB, hA]; exact sum_congr rfl fun m _ ↦ by rw [bOmegaBivar_eq_aOmegaTwoBivar]

/-- The excess of total parts in $\mathcal{A}_\omega(n)$ over $\mathcal{B}_\omega(n)$ equals the
total number of rows containing at least a `2` across all odd Ferrers diagrams of size `n`. -/
theorem excess_parts_aOmega_bOmega (n : ℕ) :
    (∑ p ∈ aOmegaSet n, (p.parts.card : ℤ)) - (∑ p ∈ bOmegaSet n, (p.parts.card : ℤ)) =
      ∑ F ∈ aOmegaTwoSet n, (F.numRowsWithTwo : ℤ) := by
  have ha : (∑ p ∈ aOmegaSet n, (p.parts.card : ℤ)) =
      (∑ F ∈ aOmegaTwoSet n, (F.numRows : ℤ)) + ∑ F ∈ aOmegaTwoSet n, (F.numRowsWithTwo : ℤ) := by
    exact_mod_cast sum_parts_aOmegaSet_eq_numRows_add_withTwo n
  have hb : (∑ p ∈ bOmegaSet n, (p.parts.card : ℤ)) = ∑ F ∈ aOmegaTwoSet n, (F.numRows : ℤ) := by
    exact_mod_cast sum_parts_bOmegaSet_eq_sum_numRows_aOmegaTwoSet n
  rw [ha, hb]; ring

/-- Equivalent formulation of the part-count excess between $\mathcal{A}_\omega(n)$ and
$\mathcal{B}_\omega(n)$ in terms of parts strictly greater than `1` in `F.rest`. -/
theorem excess_parts_aOmega_bOmega_eq_filter_gt_one (n : ℕ) :
    (∑ p ∈ aOmegaSet n, (p.parts.card : ℤ)) - (∑ p ∈ bOmegaSet n, (p.parts.card : ℤ)) =
      ∑ F ∈ aOmegaTwoSet n, ((F.rest.parts.filter (1 < ·)).card : ℤ) := by
  rw [excess_parts_aOmega_bOmega]; exact sum_congr rfl fun F _ ↦ by rw [F.numRowsWithTwo_def]

private def addRepToDiagram {k n : ℕ} (hk : k ≤ n) (F : OddFerrersDiagram k) (a : ℕ)
    (ha_odd : Odd a) (ha_lt : a < 2 * F.firstRow)
    (r : { r : Multiset ℕ // r.sum = n - k ∧ ∀ c ∈ r, c = a }) : OddFerrersDiagram n :=
  ⟨F.firstRow, ⟨F.rest.parts + r.1, fun hc ↦ (Multiset.mem_add.mp hc).elim F.rest.parts_pos
      fun hc' ↦ by rw [r.2.2 _ hc']; exact ha_odd.pos,
    by have := F.firstRow_le; rw [Multiset.sum_add, F.rest.parts_sum, r.2.1]; omega⟩,
   F.firstRow_le.trans hk, fun c hc ↦ (Multiset.mem_add.mp hc).elim (F.rest_odd c)
     fun hc' ↦ by rw [r.2.2 c hc']; exact ha_odd,
   fun c hc ↦ (Multiset.mem_add.mp hc).elim (F.rest_bound c)
     fun hc' ↦ by rw [r.2.2 c hc']; exact ha_lt⟩
private def subRepFromDiagram {n d : ℕ} (G : OddFerrersDiagram n) (a b : ℕ)
    (hd : d = b * a) (hb_cnt : b ≤ G.rest.parts.count a) : OddFerrersDiagram (n - d) :=
  have hs := congrArg Multiset.sum
    (tsub_add_cancel_of_le (Multiset.le_count_iff_replicate_le.mp hb_cnt))
  have hs' : (G.rest.parts - Multiset.replicate b a).sum + d = n - G.firstRow := by
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, G.rest.parts_sum, ← hd] at hs
    have := G.firstRow_le; omega
  ⟨G.firstRow, ⟨G.rest.parts - Multiset.replicate b a,
      fun hc ↦ G.rest.parts_pos (Multiset.mem_of_le tsub_le_self hc), by omega⟩,
    by have := G.firstRow_le; omega,
    fun c hc ↦ G.rest_odd c (Multiset.mem_of_le tsub_le_self hc),
    fun c hc ↦ G.rest_bound c (Multiset.mem_of_le tsub_le_self hc)⟩

/-- Bijective counting identity between pairs `(F, 1^b)` of total size `n` and odd Ferrers
diagrams `G` of size `n` weighted by `m_λ(1) + 1`. -/
theorem card_aOmegaTwo_ones_pairs (n : ℕ) :
    ∑ b ∈ range (n + 1), (aOmegaTwoSet (n - b)).card =
      ∑ F ∈ aOmegaTwoSet n, (F.rest.parts.count 1 + 1) := by
  rw [← card_sigma, show ∑ F ∈ aOmegaTwoSet n, (F.rest.parts.count 1 + 1) =
    ((aOmegaTwoSet n).sigma fun G ↦ range (G.rest.parts.count 1 + 1)).card from by
      rw [card_sigma]; exact sum_congr rfl fun _ _ ↦ (card_range _).symm]
  refine card_bij'
    (fun x hx ↦
      have hb := Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp hx).1)
      have h1 := mem_aOmegaTwoSet.mp (mem_sigma.mp hx).2
      ⟨addRepToDiagram (Nat.sub_le n x.1) x.2 1 odd_one (by omega)
        ⟨Multiset.replicate x.1 1, by simp [Nat.sub_sub_self hb],
          fun _ h ↦ (Multiset.mem_replicate.mp h).2⟩, x.1⟩)
    (fun y hy ↦ ⟨y.2, subRepFromDiagram y.1 1 y.2 (mul_one y.2).symm
      (Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp hy).2))⟩)
    (fun x hx ↦ by
      have h1 := mem_aOmegaTwoSet.mp (mem_sigma.mp hx).2
      refine mem_sigma.mpr ⟨mem_aOmegaTwoSet.mpr (by dsimp only [addRepToDiagram]; exact h1),
        mem_range.mpr ?_⟩
      dsimp only [addRepToDiagram]; rw [Multiset.count_add, Multiset.count_replicate_self]; omega)
    (fun y hy ↦ by
      have h1 := mem_aOmegaTwoSet.mp (mem_sigma.mp hy).1
      have hs := congrArg Multiset.sum (tsub_add_cancel_of_le
        (Multiset.le_count_iff_replicate_le.mp (Nat.le_of_lt_succ
          (mem_range.mp (mem_sigma.mp hy).2))))
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, y.1.rest.parts_sum] at hs
      have := y.1.firstRow_le
      exact mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega), mem_aOmegaTwoSet.mpr h1⟩)
    (fun ⟨b, F⟩ _ ↦ Sigma.ext rfl (heq_of_eq (OddFerrersDiagram.ext rfl
      (add_tsub_cancel_right F.rest.parts (Multiset.replicate b 1)))))
    (fun ⟨G, b⟩ hy ↦ Sigma.ext (OddFerrersDiagram.ext rfl (tsub_add_cancel_of_le
      (Multiset.le_count_iff_replicate_le.mp
        (Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp hy).2))))) (heq_of_eq rfl))

/-- Conjugation symmetry identifying the total weight `k - (m_λ(1) + 1)` across `aOmegaTwoSet n`
with the total count of rows containing at least a `2`. -/
theorem sum_numCols_sub_count_one_eq_sum_numRowsWithTwo (n : ℕ) :
    ∑ F ∈ aOmegaTwoSet n, ((F.numCols : ℤ) - (F.rest.parts.count 1 + 1)) =
      ∑ F ∈ aOmegaTwoSet n, (F.numRowsWithTwo : ℤ) := by
  have hconj : ∑ F ∈ aOmegaTwoSet n, (F.numCols : ℤ) = ∑ F ∈ aOmegaTwoSet n, (F.numRows : ℤ) :=
    sum_bij (fun F _ ↦ F.conjugate) (fun _ hF ↦ mem_aOmegaTwoSet_conjugate.mpr hF)
      (fun F₁ _ F₂ _ h ↦ by rw [← F₁.conjugate_conjugate, ← F₂.conjugate_conjugate, h])
      (fun G hG ↦ ⟨G.conjugate, mem_aOmegaTwoSet_conjugate.mpr hG, G.conjugate_conjugate⟩)
      (fun F hF ↦ by rw [F.numRows_conjugate (mem_aOmegaTwoSet.mp hF)])
  rw [sum_sub_distrib, hconj, ← sum_sub_distrib]
  refine sum_congr rfl fun F _ ↦ ?_; have h := F.numRowsWithTwo_add_count_one; omega

/-- Weighted bivariate difference identity
$\sum_{m=0}^n (m a_\omega(m,n) - m b_\omega(m,n)) =
\sum_{m=0}^n (m a_\omega(m,n) - m a_{\omega,2}(m,n))$. -/
theorem sum_mul_aOmegaBivar_sub_bOmegaBivar_eq (n : ℕ) :
    (∑ m ∈ range (n + 1), ((m : ℤ) * aOmegaBivar m n - (m : ℤ) * bOmegaBivar m n)) =
      ∑ m ∈ range (n + 1), ((m : ℤ) * aOmegaBivar m n - (m : ℤ) * aOmegaTwoBivar m n) :=
  sum_congr rfl fun m _ ↦ by rw [bOmegaBivar_eq_aOmegaTwoBivar]

private lemma summable_succ_mul_pow {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) * s ^ k :=
  ((hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hs0])).summable.add
    (summable_geometric_of_lt_one hs0 hs1)).congr fun _ ↦ by ring
private lemma radius_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ((5 - ‖q‖) / 4) ^ 2 * ‖q‖ < 1 := by
  have : 16 - (5 - ‖q‖) ^ 2 * ‖q‖ = (1 - ‖q‖) * (‖q‖ ^ 2 + 9 * (1 - ‖q‖) + 7) := by ring
  nlinarith [norm_nonneg q]
private lemma norm_natCast_add_one (k : ℕ) : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
  rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)]

/-- First analytic derivative formula at `z = 1` for $A_\omega(z; q) - B_\omega(z; q)$ when
`‖q‖ < 1`. -/
theorem deriv_aOmega_sub_bOmega_eq_proof_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (fun z ↦ aOmegaBivarSeries z q - bOmegaBivarSeries z q)
      ((∑' k : ℕ, ((k + 1 : ℂ) * q ^ (k + 1)) / qPochhammer q (q ^ 2) (k + 1)) -
        aOmegaSeries q / (1 - q)) 1 := by
  by_cases hq0 : q = 0
  · subst hq0
    have hz : (fun z ↦ aOmegaBivarSeries z 0 - bOmegaBivarSeries z 0) = fun _ ↦ 0 :=
      funext fun z ↦ by simp [aOmegaBivarSeries_def, bOmegaBivarSeries_def]
    simpa [hz, aOmegaSeries_def] using hasDerivAt_const (1 : ℂ) (0 : ℂ)
  · let δ : ℝ := (1 - ‖q‖) / 4; let R : ℝ := (5 - ‖q‖) / 4
    have h1mq : 0 < 1 - ‖q‖ := sub_pos.mpr hq; have hR2q : R ^ 2 * ‖q‖ < 1 := radius_lt_one hq
    set c := qPochhammerInf ‖q‖ ‖q ^ 2‖
    obtain ⟨hc, _⟩ := norm_qP_ge_inf (norm_nonneg q) hq (nsq_lt1 hq) le_rfl 0
    let g' : ℕ → ℂ → ℂ := fun k w ↦ ((k + 1 : ℂ) * w ^ k * q ^ (k + 1)) /
      qPochhammer q (q ^ 2) (k + 1)
    have hW_deriv : ∀ w ∈ ball (0 : ℂ) (R ^ 2),
        HasDerivAt (fun u ↦ aOmegaTwoTildeBivarSeries u q) (∑' k : ℕ, g' k w) w := fun w hw ↦ by
      have hpos : 0 < R ^ 2 := by dsimp [R]; nlinarith
      simpa only [aOmegaTwoTildeBivarSeries_def] using hasDerivAt_tsum_of_isPreconnected
        ((summable_succ_mul_pow (by positivity) hR2q).mul_left (‖q‖ / c))
        isOpen_ball (convex_ball (0 : ℂ) (R ^ 2)).isPreconnected
        (fun k y _ ↦ by
          rw [show (fun u ↦ u ^ (k + 1) * q ^ (k + 1) / qPochhammer q (q ^ 2) (k + 1)) =
            fun u ↦ u ^ (k + 1) * (q ^ (k + 1) / qPochhammer q (q ^ 2) (k + 1)) from
            funext fun _ ↦ mul_div_assoc _ _ _]
          convert (hasDerivAt_pow (k + 1) y).mul_const
            (q ^ (k + 1) / qPochhammer q (q ^ 2) (k + 1)) using 1
          dsimp only [g']; rw [Nat.add_sub_cancel]; push_cast; ring)
        (fun k y hy ↦ by
          have hy_le : ‖y‖ ≤ R ^ 2 := (dist_zero_right y ▸ mem_ball.mp hy).le
          have hp : ‖y * q‖ ^ k ≤ (R ^ 2 * ‖q‖) ^ k := pow_le_pow_left₀ (norm_nonneg _)
            (by rw [norm_mul]; exact mulLeR hy_le (norm_nonneg q)) k
          have hnum : ‖((k + 1 : ℂ) * y ^ k * q ^ (k + 1))‖ ≤
              ‖q‖ * (((k : ℝ) + 1) * (R ^ 2 * ‖q‖) ^ k) := by
            rw [show ((k + 1 : ℂ) * y ^ k * q ^ (k + 1)) = q * (((k : ℂ) + 1) * (y * q) ^ k) by
              rw [pow_succ', mul_pow]; ring, norm_mul, norm_mul, norm_pow, norm_natCast_add_one]
            exact mulLeL (mulLeL hp (by positivity)) (norm_nonneg q)
          dsimp only [g']; rw [norm_div, div_mul_eq_mul_div]
          exact (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans <|
            div_le_div_of_nonneg_left (by positivity) hc
              (norm_qP_ge_inf (norm_nonneg q) hq (nsq_lt1 hq) le_rfl (k + 1)).2)
        (mem_ball_self hpos) (by simp [summable_zero]) hw
    set S' : ℂ := ∑' k : ℕ, ((k + 1 : ℂ) * q ^ (k + 1)) / qPochhammer q (q ^ 2) (k + 1)
    have hd1 : HasDerivAt (fun z ↦ aOmegaTwoTildeBivarSeries z q) S' 1 := by
      simpa only [g', one_pow, mul_one] using hW_deriv 1
        (by rw [mem_ball, dist_zero_right, norm_one]; dsimp [R]; nlinarith)
    have hd2 : HasDerivAt (fun z ↦ aOmegaTwoTildeBivarSeries (z ^ 2) q) (2 * S') 1 := by
      simpa only [Function.comp_def, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one,
        mul_comm S' 2] using hd1.comp_of_eq (1 : ℂ) (hasDerivAt_pow 2 (1 : ℂ)) (by norm_num)
    have h1mq_ne : 1 - q ≠ 0 := one_sub_ne0 hq
    have hd_rat :
        HasDerivAt (fun z : ℂ ↦ (1 - z ^ 2 * q) / (z * (1 - z * q))) (-1 / (1 - q)) 1 := by
      convert (((hasDerivAt_const (1 : ℂ) (1 : ℂ)).fun_sub
          ((hasDerivAt_pow 2 (1 : ℂ)).mul_const q)).fun_div ((hasDerivAt_id' (1 : ℂ)).fun_mul
          ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).fun_sub
            ((hasDerivAt_id' (1 : ℂ)).mul_const q))) (by simpa using h1mq_ne)) using 1
      field_simp [h1mq_ne]; ring
    have hd_comb : HasDerivAt (fun z : ℂ ↦
        aOmegaTwoTildeBivarSeries (z ^ 2) q * ((1 - z ^ 2 * q) / (z * (1 - z * q))) -
          aOmegaTwoTildeBivarSeries z q) (S' - aOmegaSeries q / (1 - q)) 1 := by
      convert (hd2.fun_mul hd_rat).fun_sub hd1 using 1
      rw [one_pow, aOmegaTwoTildeBivarSeries_one]; field_simp [h1mq_ne]; ring
    refine hd_comb.congr_of_eventuallyEq (eventually_of_mem
      (ball_mem_nhds 1 (by positivity : 0 < δ)) fun z hz ↦ ?_)
    have hz_sub : ‖z - 1‖ < δ := dist_eq_norm z 1 ▸ mem_ball.mp hz
    have hz_pos : 0 < ‖z‖ := by
      have := norm_add_le z (1 - z); rw [add_sub_cancel, norm_one, norm_sub_rev] at this
      dsimp [δ] at hz_sub; linarith [norm_nonneg q]
    have hz_lt : ‖z‖ < R := by
      have := norm_add_le (1 : ℂ) (z - 1); rw [add_sub_cancel, norm_one] at this
      dsimp [δ, R] at hz_sub ⊢; linarith
    have hR1 : 1 < R := by dsimp [R]; linarith
    have hzq : ‖z * q‖ < 1 := by
      rw [norm_mul]; exact (mulLeR hz_lt.le (norm_nonneg q)).trans_lt
        ((mulLeR (by nlinarith) (norm_nonneg q)).trans_lt hR2q)
    have hz2q : ‖z ^ 2 * q‖ < 1 := by
      rw [norm_mul, norm_pow]; exact (mulLeR (sq_le_sq' (by linarith) hz_lt.le)
        (norm_nonneg q)).trans_lt hR2q
    dsimp only
    rw [aOmegaBivarSeries_eq_aOmegaTwoBivarSeries_mul (norm_pos_iff.mp hz_pos)
        (one_sub_ne0 hzq) (one_sub_ne0 hz2q),
      ← aOmegaTwoTildeBivarSeries_eq_aOmegaTwoBivarSeries hq hz2q,
      bOmegaBivarSeries_eq_aOmegaTwoTildeBivarSeries hq hzq]

/-- Generating-series derivative identity at `z = 1` equating
$\frac{\partial}{\partial z}(A_\omega(z; q) - B_\omega(z; q))\big|_{z=1}$ to the generating series
of rows containing at least a `2` across odd Ferrers diagrams. -/
theorem hasDerivAt_aOmega_sub_bOmega_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (fun z ↦ aOmegaBivarSeries z q - bOmegaBivarSeries z q)
      (∑' n : ℕ, ((∑ F ∈ aOmegaTwoSet n, F.numRowsWithTwo : ℕ) : ℂ) * q ^ n) 1 := by
  have hq2_r : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
  have hc := qPInf_pos (norm_nonneg q) hq (by positivity) hq2_r
  have hcol := summable_oddPartsUpTo_const_wt hq
    ((summable_succ_mul_pow (norm_nonneg q) hq).mul_left (‖q‖ / qPochhammerInf ‖q‖ (‖q‖ ^ 2)))
    (fun k ↦ (k : ℂ) + 1) fun k ↦ by
      rw [norm_natCast_add_one, pow_succ']; exact le_of_eq (by field_simp [hc.ne'])
  obtain ⟨hs₁_r, hmain₁⟩ := tsum_oddFerrers_wt (fun k ↦ (k : ℂ) + 1) (fun _ ↦ 1)
    (fun k a ha ↦ by
      rw [one_mul, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (oddPartsUpTo_pos k a ha).ne')
    hcol
  have hT₁_eq : (∑' k : ℕ, ((k + 1 : ℂ) * q ^ (k + 1)) / qPochhammer q (q ^ 2) (k + 1)) =
      ∑' n : ℕ, (∑ F ∈ aOmegaTwoSet n, (F.numCols : ℂ)) * q ^ n := by
    have hlhs : (∑' k : ℕ, ((k + 1 : ℂ) * q ^ (k + 1)) / qPochhammer q (q ^ 2) (k + 1)) =
        ∑' k : ℕ, ((k : ℂ) + 1) * q ^ (k + 1) * ∏ a ∈ oddPartsUpTo k, (1 - (1 : ℂ) * q ^ a)⁻¹ :=
      tsum_congr fun k ↦ by
        rw [div_eq_mul_inv, ← prod_odd_inv_eq_qP_inv q k]; congr 1
        exact prod_congr rfl fun _ _ ↦ by rw [one_mul]
    rw [hlhs, hmain₁]; refine tsum_congr fun n ↦ congrArg (· * q ^ n) (sum_congr rfl fun F hF ↦
      ?_)
    rw [prod_map_const_one _ rfl, mul_one, F.numCols_def]
    exact_mod_cast Nat.sub_add_cancel (mem_aOmegaTwoSet.mp hF)
  have hs₁ : Summable fun n : ℕ ↦ (∑ F ∈ aOmegaTwoSet n, (F.numCols : ℂ)) * q ^ n :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_mul, norm_pow]; refine mulLeR ((norm_sum_le _ _).trans (sum_le_sum fun F hF ↦ ?_))
        (by positivity)
      rw [prod_map_const_one _ norm_one, mul_one, norm_natCast_add_one, F.numCols_def,
        Complex.norm_natCast]
      exact le_of_eq (by exact_mod_cast (Nat.sub_add_cancel (mem_aOmegaTwoSet.mp hF)).symm)) hs₁_r
  have hcard_col n : ∑ m ∈ range (n + 1), aOmegaTwoColBivar m n = (aOmegaTwoSet n).card := by
    have h := sum_fib_bivar (aOmegaTwoSet n) (n + 1) (·.numCols)
      (fun F _ ↦ by rw [F.numCols_def]; exact Nat.lt_succ_of_le F.firstRow_le) (1 : ℕ)
    simp only [one_pow, mul_one, sum_const, smul_eq_mul, ← aOmegaTwoColBivar_def] at h;
      exact h.symm
  obtain ⟨hsA_r, hA_eq⟩ := aOmegaTwoTilde_sum_eq (z := 1) hq (by simpa using hq)
  have hsA_norm : Summable fun n : ℕ ↦ ‖((aOmegaTwoSet n).card : ℂ) * q ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_mul, Complex.norm_natCast, norm_pow, ← hcard_col n]
      exact mulLeR (le_of_eq (by push_cast; simp)) (by positivity)) hsA_r
  have hA_ser : aOmegaSeries q = ∑' n : ℕ, ((aOmegaTwoSet n).card : ℂ) * q ^ n := by
    rw [← aOmegaTwoTildeBivarSeries_one, hA_eq]
    refine tsum_congr fun n ↦ congrArg (· * q ^ n) ?_
    have hc := congrArg (Nat.cast (R := ℂ)) (hcard_col n); push_cast at hc; simpa using hc
  have hq_norm : Summable fun b : ℕ ↦ ‖q ^ b‖ := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg q) hq
  have hconv_eq n :
      (∑ kl ∈ antidiagonal n, (((aOmegaTwoSet kl.1).card : ℂ) * q ^ kl.1) * q ^ kl.2) =
        (∑ F ∈ aOmegaTwoSet n, ((F.rest.parts.count 1 + 1 : ℕ) : ℂ)) * q ^ n := by
    have h1 : (∑ kl ∈ antidiagonal n, (((aOmegaTwoSet kl.1).card : ℂ) * q ^ kl.1) * q ^ kl.2) =
        (∑ kl ∈ antidiagonal n, ((aOmegaTwoSet kl.1).card : ℂ)) * q ^ n := by
      rw [sum_mul]; refine sum_congr rfl fun kl hkl ↦ ?_
      rw [mul_assoc, ← pow_add, mem_antidiagonal.mp hkl]
    have h2 : ∑ kl ∈ antidiagonal n, (aOmegaTwoSet kl.1).card =
        ∑ b ∈ range (n + 1), (aOmegaTwoSet (n - b)).card :=
      sum_bij (fun kl _ ↦ kl.2)
        (fun kl hkl ↦ mem_range.mpr (by have := mem_antidiagonal.mp hkl; omega))
        (fun _ h₁ _ h₂ h ↦ Prod.ext
          (by have := mem_antidiagonal.mp h₁; have := mem_antidiagonal.mp h₂; omega) h)
        (fun b hb ↦ ⟨(n - b, b), mem_antidiagonal.mpr
          (Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hb))), rfl⟩)
        (fun kl hkl ↦ by have := mem_antidiagonal.mp hkl; rw [show kl.1 = n - kl.2 by omega])
    rw [h1]; congr 1; exact_mod_cast h2.trans (card_aOmegaTwo_ones_pairs n)
  have hT₂_eq : aOmegaSeries q / (1 - q) =
      ∑' n : ℕ, (∑ F ∈ aOmegaTwoSet n, ((F.rest.parts.count 1 + 1 : ℕ) : ℂ)) * q ^ n := by
    rw [div_eq_mul_inv, hA_ser, ← tsum_geometric_of_norm_lt_one hq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsA_norm hq_norm]
    exact tsum_congr hconv_eq
  have hs₂ : Summable fun n : ℕ ↦
      (∑ F ∈ aOmegaTwoSet n, ((F.rest.parts.count 1 + 1 : ℕ) : ℂ)) * q ^ n :=
    ((summable_norm_sum_mul_antidiagonal_of_summable_norm hsA_norm hq_norm).congr fun n ↦
      congrArg norm (hconv_eq n)).of_norm
  convert deriv_aOmega_sub_bOmega_eq_proof_one hq using 1
  rw [hT₁_eq, hT₂_eq, ← hs₁.tsum_sub hs₂]; refine tsum_congr fun n ↦ ?_; rw [← sub_mul]; congr 1
  have hcast := congrArg (Int.cast (R := ℂ)) (sum_numCols_sub_count_one_eq_sum_numRowsWithTwo n)
  push_cast at hcast ⊢; rw [sum_sub_distrib] at hcast; exact hcast.symm

private def oddDivisorPairsCard (k d : ℕ) : ℕ :=
  ((range k ×ˢ Icc 1 d).filter fun x ↦ x.2 * (2 * x.1 + 3) = d).card
private lemma oddDivisorPairsCard_le (k d : ℕ) : oddDivisorPairsCard k d ≤ k :=
  (card_le_card_of_injOn Prod.fst
    (fun _ hx ↦ mem_coe.mpr (mem_product.mp (Finset.mem_filter.mp hx).1).1)
    fun _ h₁ _ h₂ hf ↦ Prod.ext hf (Nat.mul_right_cancel (by omega)
      (((hf ▸ (Finset.mem_filter.mp h₁).2)).trans (Finset.mem_filter.mp h₂).2.symm))).trans
    (by simp)
private lemma summable_oddDivPairs_real {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    Summable fun d : ℕ ↦ (oddDivisorPairsCard k d : ℝ) * ‖q‖ ^ d :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun d ↦ mulLeR (Nat.cast_le.mpr (oddDivisorPairsCard_le k d)) (by positivity))
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (k : ℝ))
private lemma sum_geom_oddGeThree_eq_tsum {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    (∑ j ∈ range k, q ^ (2 * j + 3) / (1 - q ^ (2 * j + 3))) =
      ∑' d : ℕ, (oddDivisorPairsCard k d : ℂ) * q ^ d := by
  have hsum_d j (_ : j ∈ range k) : q ^ (2 * j + 3) / (1 - q ^ (2 * j + 3)) =
      ∑' d : ℕ, if 2 * j + 3 ∣ d ∧ 0 < d then q ^ d else 0 := by
    have h1 : ‖q ^ (2 * j + 3)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hgeom : q ^ (2 * j + 3) / (1 - q ^ (2 * j + 3)) =
        ∑' b : ℕ, q ^ ((b + 1) * (2 * j + 3)) := by
      rw [div_eq_mul_inv, ← tsum_geometric_of_norm_lt_one h1, ← tsum_mul_left]
      exact tsum_congr fun b ↦ by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hinj : Function.Injective fun b : ℕ ↦ (b + 1) * (2 * j + 3) := fun a b h ↦ by
      have := Nat.mul_right_cancel (by omega : 0 < 2 * j + 3) h; omega
    have hsup : Function.support (fun d ↦ if 2 * j + 3 ∣ d ∧ 0 < d then q ^ d else 0) ⊆
        Set.range (fun b : ℕ ↦ (b + 1) * (2 * j + 3)) := fun d hd ↦ by
      by_cases hc : 2 * j + 3 ∣ d ∧ 0 < d
      · obtain ⟨b, rfl⟩ := hc.1
        rcases b with _ | b
        · simp at hc
        · exact ⟨b, by ring⟩
      · exact False.elim (Function.mem_support.mp hd (ite_eq_right_iff.mpr fun h ↦ absurd h hc))
    rw [hgeom, ← hinj.tsum_eq hsup]
    exact tsum_congr fun b ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd ⟨⟨b + 1, by ring⟩, by positivity⟩ h).symm
  have hsj j (_ : j ∈ range k) :
      Summable fun d : ℕ ↦ if 2 * j + 3 ∣ d ∧ 0 < d then q ^ d else 0 :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun d ↦ by split_ifs <;> [exact (norm_pow q d).le; simp])
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
  rw [sum_congr rfl hsum_d, ← Summable.tsum_finsetSum hsj]; refine tsum_congr fun d ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]; congr 2; rw [oddDivisorPairsCard]
  refine card_bij' (fun j _ ↦ (j, d / (2 * j + 3))) (fun x _ ↦ x.1)
    (fun j hj ↦ let ⟨hjk, hdiv, hd0⟩ := Finset.mem_filter.mp hj
      Finset.mem_filter.mpr ⟨mem_product.mpr ⟨hjk, mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hd0 hdiv) (by omega), Nat.div_le_self _ _⟩⟩,
        Nat.div_mul_cancel hdiv⟩)
    (fun x hx ↦ let ⟨hp, hm⟩ := Finset.mem_filter.mp hx
      have := (mem_Icc.mp (mem_product.mp hp).2).1
      Finset.mem_filter.mpr ⟨(mem_product.mp hp).1, ⟨x.2, by linarith⟩, by nlinarith⟩)
    (fun _ _ ↦ rfl)
    (fun x hx ↦ Prod.ext rfl
      (by rw [← (Finset.mem_filter.mp hx).2, Nat.mul_div_cancel _ (by omega)]))
private lemma sum_numRowsWithTwo_eq_card_oddGe3_sigma (n : ℕ) :
    ∑ G ∈ aOmegaTwoSet n, G.numRowsWithTwo = ((range (n + 1)).sigma fun d ↦
      (aOmegaTwoSet (n - d)).sigma fun ξ ↦
        (range (ξ.firstRow - 1) ×ˢ Icc 1 d).filter fun x ↦ x.2 * (2 * x.1 + 3) = d).card := by
  have hR : ∑ G ∈ aOmegaTwoSet n, G.numRowsWithTwo =
      ((aOmegaTwoSet n).sigma fun G ↦ (G.rest.parts.toFinset.filter (1 < ·)).sigma
        fun a ↦ Icc 1 (G.rest.parts.count a)).card := by
    rw [card_sigma]; refine sum_congr rfl fun G _ ↦ ?_
    rw [card_sigma, G.numRowsWithTwo_def,
      ← Multiset.toFinset_sum_count_eq (G.rest.parts.filter (1 < ·)),
      show (G.rest.parts.filter (1 < ·)).toFinset = G.rest.parts.toFinset.filter (1 < ·) from by
        ext; simp]
    exact sum_congr rfl fun a ha ↦ by
      rw [Multiset.count_filter_of_pos (Finset.mem_filter.mp ha).2, Nat.card_Icc]; omega
  rw [hR]; refine card_bij'
    (fun x hx ↦ ⟨x.2.2 * x.2.1, ⟨subRepFromDiagram x.1 x.2.1 x.2.2 rfl
      (mem_Icc.mp (mem_sigma.mp (mem_sigma.mp hx).2).2).2, ((x.2.1 - 3) / 2, x.2.2)⟩⟩)
    (fun y hy ↦
      have hd := Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp hy).1)
      have hy2 := mem_sigma.mp (mem_sigma.mp hy).2; have hjb := Finset.mem_filter.mp hy2.2
      have := mem_range.mp (mem_product.mp hjb.1).1
      ⟨addRepToDiagram (Nat.sub_le n y.1) y.2.1 (2 * y.2.2.1 + 3) ⟨y.2.2.1 + 1, by ring⟩
        (by have := mem_aOmegaTwoSet.mp hy2.1; omega)
        ⟨Multiset.replicate y.2.2.2 (2 * y.2.2.1 + 3),
          by rw [Multiset.sum_replicate, smul_eq_mul, hjb.2, Nat.sub_sub_self hd],
          fun _ h ↦ (Multiset.mem_replicate.mp h).2⟩, ⟨2 * y.2.2.1 + 3, y.2.2.2⟩⟩)
    (fun ⟨G, ⟨a, b⟩⟩ hx ↦ by
      obtain ⟨hG, hx2⟩ := mem_sigma.mp hx; obtain ⟨ha_f, hb_i⟩ := mem_sigma.mp hx2
      dsimp only at hG ha_f hb_i; have hG1 := mem_aOmegaTwoSet.mp hG; have := G.firstRow_le
      have ha_m := Multiset.mem_toFinset.mp (Finset.mem_filter.mp ha_f).1
      have := (Finset.mem_filter.mp ha_f).2; obtain ⟨m, rfl⟩ := G.rest_odd a ha_m
      have := G.rest_bound (2 * m + 1) ha_m; obtain ⟨hb1, hb_c⟩ := mem_Icc.mp hb_i
      have hs := congrArg Multiset.sum
        (tsub_add_cancel_of_le (Multiset.le_count_iff_replicate_le.mp hb_c))
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, G.rest.parts_sum] at hs
      have hm : (2 * m + 1 - 3) / 2 = m - 1 := by omega
      exact mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega), mem_sigma.mpr
        ⟨mem_aOmegaTwoSet.mpr hG1, Finset.mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_range.mpr (by dsimp only [subRepFromDiagram]; rw [hm]; omega),
           mem_Icc.mpr ⟨hb1, Nat.le_mul_of_pos_right b (by dsimp only; omega)⟩⟩,
          by dsimp only; rw [hm, show 2 * (m - 1) + 3 = 2 * m + 1 by omega]⟩⟩⟩)
    (fun y hy ↦ by
      have hy2 := mem_sigma.mp (mem_sigma.mp hy).2; have hfr1 := mem_aOmegaTwoSet.mp hy2.1
      have hb1 := (mem_Icc.mp (mem_product.mp (Finset.mem_filter.mp hy2.2).1).2).1
      refine mem_sigma.mpr ⟨mem_aOmegaTwoSet.mpr (by dsimp only [addRepToDiagram]; exact hfr1),
        ?_⟩
      exact (mem_sigma (t := fun a ↦ Icc 1
        ((y.2.1.rest.parts + Multiset.replicate y.2.2.2 (2 * y.2.2.1 + 3)).count a))).mpr
        ⟨Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))), by dsimp [addRepToDiagram]; omega⟩,
         mem_Icc.mpr ⟨hb1, by
           dsimp [addRepToDiagram]; rw [Multiset.count_add, Multiset.count_replicate_self]
           omega⟩⟩)
    (fun ⟨G, ⟨a, b⟩⟩ hx ↦ by
      obtain ⟨_, hx2⟩ := mem_sigma.mp hx; obtain ⟨ha_f, hb_i⟩ := mem_sigma.mp hx2
      have ha_m := Multiset.mem_toFinset.mp (Finset.mem_filter.mp ha_f).1
      obtain ⟨m, rfl⟩ := G.rest_odd a ha_m
      have hgt1 : 1 < 2 * m + 1 := (Finset.mem_filter.mp ha_f).2
      have h2eq : 2 * ((2 * m + 1 - 3) / 2) + 3 = 2 * m + 1 := by omega
      exact Sigma.ext (OddFerrersDiagram.ext rfl (by
        dsimp only [addRepToDiagram, subRepFromDiagram]; rw [h2eq]
        exact tsub_add_cancel_of_le (Multiset.le_count_iff_replicate_le.mp (mem_Icc.mp hb_i).2)))
        (heq_of_eq (Sigma.ext h2eq (heq_of_eq rfl))))
    (fun ⟨d, ⟨ξ, ⟨j, b⟩⟩⟩ hy ↦ by
      have hm : b * (2 * j + 3) = d :=
        (Finset.mem_filter.mp (mem_sigma.mp (mem_sigma.mp hy).2).2).2
      subst hm
      exact Sigma.ext rfl (heq_of_eq (Sigma.ext (OddFerrersDiagram.ext rfl (by
        dsimp only [addRepToDiagram, subRepFromDiagram]
        exact add_tsub_cancel_right ξ.rest.parts (Multiset.replicate b (2 * j + 3))))
        (heq_of_eq (Prod.ext (by dsimp only; omega) rfl)))))
private def logSumCoeff (k n : ℕ) : ℕ :=
  ∑ kl ∈ antidiagonal n,
    (if k + 1 ≤ kl.1 then (restrictedParts (oddPartsUpTo k) (kl.1 - (k + 1))).card else 0) *
      oddDivisorPairsCard k kl.2
private lemma sum_logSumCoeff_eq_sum_numRowsWithTwo (n : ℕ) :
    ∑ k ∈ range n, logSumCoeff k n = ∑ F ∈ aOmegaTwoSet n, F.numRowsWithTwo := by
  have hc k m : (if k + 1 ≤ m then (restrictedParts (oddPartsUpTo k) (m - (k + 1))).card else 0) =
      ((aOmegaTwoSet m).filter fun ξ ↦ ξ.firstRow = k + 1).card := by
    by_cases hm : k + 1 ≤ m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), ← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_congr (oddFerrersRowEquiv hm).symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), eq_comm, card_eq_zero,
        eq_empty_iff_forall_notMem]
      intro ξ hξ; have := (Finset.mem_filter.mp hξ).2; have := ξ.firstRow_le; omega
  have hlog k : logSumCoeff k n = ∑ d ∈ range (n + 1),
      ((aOmegaTwoSet (n - d)).filter fun ξ ↦ ξ.firstRow = k + 1).card * oddDivisorPairsCard k d :=
    sum_bij' (fun kl _ ↦ kl.2) (fun d _ ↦ (n - d, d))
      (fun kl hkl ↦ mem_range.mpr (by have := mem_antidiagonal.mp hkl; omega))
      (fun d hd ↦ mem_antidiagonal.mpr (Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hd))))
      (fun kl hkl ↦ Prod.ext (by have := mem_antidiagonal.mp hkl; omega) rfl) (fun _ _ ↦ rfl)
      fun kl hkl ↦ by have := mem_antidiagonal.mp hkl; rw [show kl.1 = n - kl.2 by omega, hc]
  simp_rw [hlog]; rw [sum_comm]
  have hswap : (∑ d ∈ range (n + 1), ∑ k ∈ range n,
      ((aOmegaTwoSet (n - d)).filter fun ξ ↦ ξ.firstRow = k + 1).card * oddDivisorPairsCard k d) =
      ∑ d ∈ range (n + 1), ∑ ξ ∈ aOmegaTwoSet (n - d), oddDivisorPairsCard (ξ.firstRow - 1) d :=
    sum_congr rfl fun d _ ↦ by
      have hflt k : (aOmegaTwoSet (n - d)).filter (fun ξ ↦ ξ.firstRow - 1 = k) =
          (aOmegaTwoSet (n - d)).filter (fun ξ ↦ ξ.firstRow = k + 1) := by
        ext ξ; simp only [Finset.mem_filter]
        exact and_congr_right fun hξ ↦ by have := mem_aOmegaTwoSet.mp hξ; omega
      simpa [hflt, sum_const, smul_eq_mul] using sum_fib_filt (aOmegaTwoSet (n - d)) n
        (fun ξ ↦ ξ.firstRow - 1) (fun ξ hξ ↦ mem_range.mpr (by
          have := mem_aOmegaTwoSet.mp hξ; have := ξ.firstRow_le; omega))
        fun k _ ↦ oddDivisorPairsCard k d
  rw [hswap, sum_numRowsWithTwo_eq_card_oddGe3_sigma, card_sigma]
  exact sum_congr rfl fun d _ ↦ (card_sigma ..).symm
private lemma hconv_logSumCoeff {α : Type*} [CommRing α] (k : ℕ) (x : α) (f g : ℕ → α)
    (hf : ∀ m, f m = if k + 1 ≤ m then
      ((restrictedParts (oddPartsUpTo k) (m - (k + 1))).card : α) * x ^ m else 0)
    (hg : ∀ d, g d = (oddDivisorPairsCard k d : α) * x ^ d) (n : ℕ) :
    (∑ kl ∈ antidiagonal n, f kl.1 * g kl.2) = (logSumCoeff k n : α) * x ^ n := by
  rw [logSumCoeff]; push_cast; rw [sum_mul (s := antidiagonal n)]
  refine sum_congr rfl fun kl hkl ↦ ?_; rw [hf, hg]; split_ifs
  · have hx : x ^ kl.1 * x ^ kl.2 = x ^ n := by rw [← pow_add, mem_antidiagonal.mp hkl]
    rw [← mul_assoc, mul_comm (_ * x ^ kl.1), ← mul_assoc, mul_assoc _ (x ^ kl.1), hx]; ring
  · ring
private lemma tsum_ite_card_oddPartsUpTo (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun m : ℕ ↦ ‖if k + 1 ≤ m then
      ((restrictedParts (oddPartsUpTo k) (m - (k + 1))).card : ℂ) * q ^ m else 0‖) ∧
      (∑' m : ℕ, if k + 1 ≤ m then
        ((restrictedParts (oddPartsUpTo k) (m - (k + 1))).card : ℂ) * q ^ m else 0) =
      q ^ (k + 1) / qPochhammer q (q ^ 2) (k + 1) := by
  obtain ⟨hs, heq⟩ := tsum_restrictedParts (oddPartsUpTo k) (oddPartsUpTo_pos k)
    (fun _ ↦ (1 : ℂ)) (q := q) (fun a ha ↦ by
      rw [one_mul, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (oddPartsUpTo_pos k a ha).ne')
    (k + 1) (1 : ℂ)
  have hf m : (if k + 1 ≤ m then
      ((restrictedParts (oddPartsUpTo k) (m - (k + 1))).card : ℂ) * q ^ m else 0) =
      (if k + 1 ≤ m then (1 : ℂ) * (∑ r ∈ restrictedParts (oddPartsUpTo k) (m - (k + 1)),
        (r.parts.map fun _ ↦ (1 : ℂ)).prod) else 0) * q ^ m := by split_ifs <;> [simp; simp]
  refine ⟨hs.congr fun m ↦ by split_ifs <;> simp, (tsum_congr hf).trans (heq.trans ?_)⟩
  rw [one_mul, div_eq_mul_inv, ← prod_odd_inv_eq_qP_inv q k]
  congr 1; exact prod_congr rfl fun _ _ ↦ by rw [one_mul]
private lemma deriv_log_sum_aux {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' k : ℕ, (q ^ (k + 1) / qPochhammer q (q ^ 2) (k + 1)) *
        ∑ j ∈ range k, q ^ (2 * j + 3) / (1 - q ^ (2 * j + 3))) =
      ∑' n : ℕ, ((∑ F ∈ aOmegaTwoSet n, F.numRowsWithTwo : ℕ) : ℂ) * q ^ n := by
  have hq2_r : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
  set c := qPochhammerInf ‖q‖ (‖q‖ ^ 2)
  have hc := qPInf_pos (norm_nonneg q) hq (by positivity) hq2_r
  have hP_k k : (q ^ (k + 1) / qPochhammer q (q ^ 2) (k + 1)) *
      (∑ j ∈ range k, q ^ (2 * j + 3) / (1 - q ^ (2 * j + 3))) =
      ∑' n : ℕ, (logSumCoeff k n : ℂ) * q ^ n := by
    obtain ⟨hs_c, heq_c⟩ := tsum_ite_card_oddPartsUpTo k hq
    rw [← heq_c, sum_geom_oddGeThree_eq_tsum hq k,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs_c
        ((summable_oddDivPairs_real hq k).congr fun d ↦ by
          rw [norm_mul, Complex.norm_natCast, norm_pow])]
    exact tsum_congr fun n ↦ hconv_logSumCoeff k q _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) n
  have hs_col : Summable fun k : ℕ ↦ (‖q‖ ^ (k + 1) / qPochhammer ‖q‖ (‖q‖ ^ 2) (k + 1)) *
      ∑' d : ℕ, (oddDivisorPairsCard k d : ℝ) * ‖q‖ ^ d := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (div_nonneg (by positivity)
        (qPochhammer_pos hq (by positivity) hq2_r.le (k + 1)).le)
        (tsum_nonneg fun _ ↦ by positivity))
      (fun k ↦ ?_) ((summable_succ_mul_pow (norm_nonneg q) hq).mul_left (‖q‖ / (c * (1 - ‖q‖))))
    have hts : (∑' d : ℕ, (oddDivisorPairsCard k d : ℝ) * ‖q‖ ^ d) ≤ (k : ℝ) / (1 - ‖q‖) :=
      ((summable_oddDivPairs_real hq k).tsum_le_tsum (fun d ↦ mulLeR
        (Nat.cast_le.mpr (oddDivisorPairsCard_le k d)) (by positivity))
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (k : ℝ))).trans_eq <| by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq, div_eq_mul_inv]
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ ‖q‖ ^ (k + 1)) hc
      (qP_real_ge_inf (norm_nonneg q) hq (by positivity) hq2_r le_rfl (k + 1))
    have h1mq : 1 - ‖q‖ ≠ 0 := (sub_pos.mpr hq).ne'
    refine (mul_le_mul h1 hts (tsum_nonneg fun _ ↦ by positivity) (by positivity)).trans ?_
    calc (‖q‖ ^ (k + 1) / c) * ((k : ℝ) / (1 - ‖q‖))
        = (‖q‖ * ‖q‖ ^ k / (c * (1 - ‖q‖))) * (k : ℝ) := by
            rw [pow_succ']; field_simp [hc.ne', h1mq]
      _ ≤ (‖q‖ * ‖q‖ ^ k / (c * (1 - ‖q‖))) * ((k : ℝ) + 1) := mulLeL
          (le_add_of_nonneg_right zero_le_one)
          (div_nonneg (by positivity) (mul_pos hc (sub_pos.mpr hq)).le)
      _ = (‖q‖ / (c * (1 - ‖q‖))) * (((k : ℝ) + 1) * ‖q‖ ^ k) := by ring
  have hR_row k : Summable (fun n ↦ (logSumCoeff k n : ℝ) * ‖q‖ ^ n) ∧
      (∑' n : ℕ, (logSumCoeff k n : ℝ) * ‖q‖ ^ n) =
        (‖q‖ ^ (k + 1) / qPochhammer ‖q‖ (‖q‖ ^ 2) (k + 1)) *
          ∑' d : ℕ, (oddDivisorPairsCard k d : ℝ) * ‖q‖ ^ d := by
    obtain ⟨hs_c, heq_c⟩ := tsum_ite_card_oddPartsUpTo k (q := (‖q‖ : ℂ))
      (by rwa [Complex.norm_of_nonneg (norm_nonneg q)])
    let f : ℕ → ℝ := fun m ↦ if k + 1 ≤ m then
      ((restrictedParts (oddPartsUpTo k) (m - (k + 1))).card : ℝ) * ‖q‖ ^ m else 0
    have hf_cast m : (f m : ℂ) = if k + 1 ≤ m then
        ((restrictedParts (oddPartsUpTo k) (m - (k + 1))).card : ℂ) * (‖q‖ : ℂ) ^ m else 0 := by
      dsimp only [f]; split_ifs <;> [push_cast; rfl]; rfl
    have hf_norm : Summable fun m ↦ ‖f m‖ :=
      hs_c.congr fun m ↦ by rw [← hf_cast m, Complex.norm_real]
    have ha_r : (∑' m : ℕ, f m) = ‖q‖ ^ (k + 1) / qPochhammer ‖q‖ (‖q‖ ^ 2) (k + 1) :=
      Complex.ofReal_injective <| by
        rw [Complex.ofReal_tsum, tsum_congr hf_cast, heq_c, qPochhammer_def, qPochhammer_def]
        push_cast; rfl
    let g : ℕ → ℝ := fun d ↦ (oddDivisorPairsCard k d : ℝ) * ‖q‖ ^ d
    have hg_norm : Summable fun d ↦ ‖g d‖ :=
      (summable_oddDivPairs_real hq k).congr fun d ↦ (Real.norm_of_nonneg (by positivity)).symm
    have heq_n n : (∑ kl ∈ antidiagonal n, f kl.1 * g kl.2) = (logSumCoeff k n : ℝ) * ‖q‖ ^ n :=
      hconv_logSumCoeff k ‖q‖ f g (fun _ ↦ rfl) (fun _ ↦ rfl) n
    exact ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hf_norm hg_norm).congr fun n ↦ by
        rw [heq_n n, Real.norm_of_nonneg (by positivity)],
      (tsum_congr fun n ↦ (heq_n n).symm).trans
        ((tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm).symm.trans
          (congrArg (· * _) ha_r))⟩
  rw [tsum_congr hP_k, (double_tsum_comm (P := fun k n ↦ (logSumCoeff k n : ℂ) * q ^ n)
    (R := fun k n ↦ (logSumCoeff k n : ℝ) * ‖q‖ ^ n) (fun _ _ ↦ by positivity)
    (fun k n ↦ by rw [norm_mul, Complex.norm_natCast, norm_pow])
    (fun k ↦ (hR_row k).1) (hs_col.congr fun k ↦ ((hR_row k).2).symm)).2]
  refine tsum_congr fun n ↦ ?_
  have hz k (hk : k ∉ range n) : (logSumCoeff k n : ℂ) * q ^ n = 0 := by
    rw [mem_range] at hk
    have : logSumCoeff k n = 0 := sum_eq_zero fun kl hkl ↦ by
      have := mem_antidiagonal.mp hkl; rw [ite_eq_right_iff.mpr (by omega), zero_mul]
    simp [this]
  rw [tsum_eq_sum hz, ← sum_mul, ← sum_logSumCoeff_eq_sum_numRowsWithTwo n]; push_cast; rfl

/-- Logarithmic-derivative $q$-series formula at `z = 1` for $A_\omega(z; q) - B_\omega(z; q)$
when `‖q‖ < 1`. -/
theorem deriv_aOmega_sub_bOmega_eq_log_sum {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (fun z ↦ aOmegaBivarSeries z q - bOmegaBivarSeries z q)
      (∑' k : ℕ, (q ^ (k + 1) / qPochhammer q (q ^ 2) (k + 1)) *
        ∑ j ∈ range k, q ^ (2 * j + 3) / (1 - q ^ (2 * j + 3))) 1 := by
  rw [deriv_log_sum_aux hq]; exact hasDerivAt_aOmega_sub_bOmega_one hq

private lemma card_sigma_rectPairs_aOmegaTwo_eq_aOmega (n : ℕ)
    (P : ∀ {k : ℕ}, OddFerrersDiagram k → (n - k).Partition → Prop)
    (Q : ∀ {k : ℕ}, k.Partition → (n - k).Partition → Prop)
    [∀ k, DecidablePred (fun x : OddFerrersDiagram k × (n - k).Partition ↦ P x.1 x.2)]
    [∀ k, DecidablePred (fun x : k.Partition × (n - k).Partition ↦ Q x.1 x.2)]
    (hPQ : ∀ (k : ℕ) (p : aOmegaSet k) (η : (n - k).Partition),
      P (aOmegaEquivAOmegaTwo k p).1 η ↔ Q p.1 η) :
    ((range (n + 1)).sigma fun k ↦
      ((aOmegaTwoSet k) ×ˢ (univ : Finset (n - k).Partition)).filter fun x ↦ P x.1 x.2).card =
    ((range (n + 1)).sigma fun k ↦
      ((aOmegaSet k) ×ˢ (univ : Finset (n - k).Partition)).filter fun x ↦ Q x.1 x.2).card := by
  simp only [card_sigma]; refine sum_congr rfl fun k _ ↦ card_bij'
    (fun x hx ↦ (((aOmegaEquivAOmegaTwo k).symm ⟨x.1, (mem_product.mp
      (Finset.mem_filter.mp hx).1).1⟩).1, x.2))
    (fun y hy ↦ ((aOmegaEquivAOmegaTwo k ⟨y.1, (mem_product.mp
      (Finset.mem_filter.mp hy).1).1⟩).1, y.2))
    (fun x hx ↦ let ⟨hp, _⟩ := Finset.mem_filter.mp hx
      let p := (aOmegaEquivAOmegaTwo k).symm ⟨x.1, (mem_product.mp hp).1⟩
      Finset.mem_filter.mpr ⟨mem_product.mpr ⟨p.2, mem_univ _⟩,
        (hPQ k p x.2).mp (by rwa [(aOmegaEquivAOmegaTwo k).apply_symm_apply])⟩)
    (fun y hy ↦ let ⟨hp, hQ⟩ := Finset.mem_filter.mp hy
      Finset.mem_filter.mpr ⟨mem_product.mpr ⟨(aOmegaEquivAOmegaTwo k
        ⟨y.1, (mem_product.mp hp).1⟩).2, mem_univ _⟩,
        (hPQ k ⟨y.1, (mem_product.mp hp).1⟩ y.2).mpr hQ⟩)
    (fun _ _ ↦ Prod.ext (congrArg Subtype.val ((aOmegaEquivAOmegaTwo k).apply_symm_apply _)) rfl)
    (fun _ _ ↦ Prod.ext (congrArg Subtype.val ((aOmegaEquivAOmegaTwo k).symm_apply_apply _)) rfl)

/-- Combinatorial interpretation of the part-row excess between $\mathcal{A}_\omega(n)$ and
$\mathcal{A}_{\omega,2}(n)$ as the number of pairs $(\xi, \eta) \vdash n$ with
$\xi \in \mathcal{A}_{\omega,2}$ and $\eta$ a rectangular partition into odd parts $\ge 3$
satisfying $\eta_1 < 2 \xi_1$. -/
theorem excess_parts_aOmega_aOmegaTwo_eq_card_rectPairs (n : ℕ) :
    (∑ p ∈ aOmegaSet n, (p.parts.card : ℤ)) - (∑ F ∈ aOmegaTwoSet n, (F.numRows : ℤ)) =
      (((range (n + 1)).sigma fun k ↦
        ((aOmegaTwoSet k) ×ˢ (univ : Finset (n - k).Partition)).filter fun x ↦
          IsOddAtLeastThreeRectangular x.2 ∧ x.2.largestPart < 2 * x.1.firstRow).card : ℤ) := by
  have ha : (∑ p ∈ aOmegaSet n, (p.parts.card : ℤ)) =
      (∑ F ∈ aOmegaTwoSet n, (F.numRows : ℤ)) + ∑ F ∈ aOmegaTwoSet n, (F.numRowsWithTwo : ℤ) := by
    exact_mod_cast sum_parts_aOmegaSet_eq_numRows_add_withTwo n
  rw [show (∑ p ∈ aOmegaSet n, (p.parts.card : ℤ)) - (∑ F ∈ aOmegaTwoSet n, (F.numRows : ℤ)) =
      ((∑ G ∈ aOmegaTwoSet n, G.numRowsWithTwo : ℕ) : ℤ) by rw [ha]; push_cast; ring,
    sum_numRowsWithTwo_eq_card_oddGe3_sigma]
  refine congrArg Nat.cast ?_
  have hreidx : ((range (n + 1)).sigma fun d ↦ (aOmegaTwoSet (n - d)).sigma fun ξ ↦
        (range (ξ.firstRow - 1) ×ˢ Icc 1 d).filter fun x ↦ x.2 * (2 * x.1 + 3) = d).card =
      ((range (n + 1)).sigma fun k ↦ (aOmegaTwoSet k).sigma fun ξ ↦
        (range (ξ.firstRow - 1) ×ˢ Icc 1 (n - k)).filter fun x ↦
          x.2 * (2 * x.1 + 3) = n - k).card := by
    simp only [card_sigma]; rw [← sum_range_reflect]; refine sum_congr rfl fun k hk ↦ ?_
    have hk' := mem_range.mp hk
    rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]
  rw [hreidx]; simp only [card_sigma]; refine sum_congr rfl fun k _ ↦ ?_; rw [← card_sigma]
  refine card_bij (fun x hx ↦
    let hjb := Finset.mem_filter.mp (mem_sigma.mp hx).2
    (x.1, (⟨Multiset.replicate x.2.2 (2 * x.2.1 + 3),
      fun hc ↦ by rw [(Multiset.mem_replicate.mp hc).2]; omega,
      by rw [Multiset.sum_replicate, smul_eq_mul, hjb.2]⟩ : (n - k).Partition)))
    (fun x hx ↦ by
      obtain ⟨hξ, hjb⟩ := mem_sigma.mp hx; obtain ⟨hpr, hmul⟩ := Finset.mem_filter.mp hjb
      have hj := mem_range.mp (mem_product.mp hpr).1
      have hb1 := (mem_Icc.mp (mem_product.mp hpr).2).1
      let η : (n - k).Partition := ⟨Multiset.replicate x.2.2 (2 * x.2.1 + 3),
        fun hc ↦ by rw [(Multiset.mem_replicate.mp hc).2]; omega,
        by rw [Multiset.sum_replicate, smul_eq_mul, hmul]⟩
      have hlp : η.largestPart = 2 * x.2.1 + 3 :=
        (Nat.Partition.largestPart_eq_iff (p := η) (by omega : 0 < 2 * x.2.1 + 3)).mpr
          ⟨Multiset.mem_replicate.mpr ⟨Nat.ne_of_gt hb1, rfl⟩,
            fun c hc ↦ (Multiset.mem_replicate.mp hc).2.le⟩
      refine Finset.mem_filter.mpr ⟨mem_product.mpr ⟨hξ, mem_univ _⟩,
        isOddAtLeastThreeRectangular_iff.mpr ⟨x.2.1 + 1, x.2.2, by omega, hb1, by ring_nf⟩, ?_⟩
      change η.largestPart < 2 * x.1.firstRow; rw [hlp]; have := mem_aOmegaTwoSet.mp hξ; omega)
    (fun ⟨ξ₁, ⟨j₁, b₁⟩⟩ h₁ ⟨ξ₂, ⟨j₂, b₂⟩⟩ _ heq ↦ by
      obtain ⟨hξ, hη⟩ := Prod.mk.inj heq; dsimp only at hξ hη; subst hξ
      have hp := congrArg Nat.Partition.parts hη; dsimp only at hp
      have hb : b₁ = b₂ := by simpa using congrArg Multiset.card hp
      subst hb
      have hb1 : 1 ≤ b₁ := (mem_Icc.mp (mem_product.mp (Finset.mem_filter.mp
        (mem_sigma.mp h₁).2).1).2).1
      have hm : 2 * j₁ + 3 ∈ Multiset.replicate b₁ (2 * j₂ + 3) :=
        hp ▸ Multiset.mem_replicate.mpr ⟨Nat.ne_of_gt hb1, rfl⟩
      have h2 := (Multiset.mem_replicate.mp hm).2
      have hj : j₁ = j₂ := by omega
      subst hj; rfl)
    (fun x hy ↦ by
      obtain ⟨hp, hr, hlt⟩ := Finset.mem_filter.mp hy
      obtain ⟨hb1, ⟨j, hj⟩, h3, hrep⟩ := isOddAtLeastThreeRectangular_iff_largestPart.mp hr
      have hsum : x.2.parts.card * x.2.largestPart = n - k := by
        have hs := x.2.parts_sum; rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hs; exact hs
      have hξ1 := mem_aOmegaTwoSet.mp (mem_product.mp hp).1
      have hj_eq : 2 * ((x.2.largestPart - 3) / 2) + 3 = x.2.largestPart := by omega
      have hlt' : x.2.largestPart < 2 * x.1.firstRow := hlt
      refine ⟨⟨x.1, ((x.2.largestPart - 3) / 2, x.2.parts.card)⟩,
        mem_sigma.mpr ⟨(mem_product.mp hp).1,
          Finset.mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp only; omega),
            mem_Icc.mpr ⟨hb1, by
              have : x.2.parts.card ≤ x.2.parts.card * x.2.largestPart :=
                Nat.le_mul_of_pos_right _ (by omega)
              dsimp only; omega⟩⟩,
            by dsimp only; rw [hj_eq, hsum]⟩⟩,
        Prod.ext rfl (Nat.Partition.ext (by dsimp only; rw [hj_eq, ← hrep]))⟩)

/-- Combinatorial interpretation of the part-count excess between $\mathcal{A}_\omega(n)$ and
$\mathcal{B}_\omega(n)$ as the number of pairs $(\lambda, \eta) \vdash n$ with
$\lambda \in \mathcal{A}_\omega$ and $\eta$ a rectangular partition into odd parts $\ge 3$
satisfying $\eta_1 < 2 \lambda_1$. -/
theorem excess_parts_aOmega_bOmega_eq_card_rectPairs (n : ℕ) :
    (∑ p ∈ aOmegaSet n, (p.parts.card : ℤ)) - (∑ p ∈ bOmegaSet n, (p.parts.card : ℤ)) =
      (((range (n + 1)).sigma fun k ↦ ((aOmegaSet k) ×ˢ (univ : Finset (n - k).Partition)).filter
        fun x ↦ IsOddAtLeastThreeRectangular x.2 ∧ x.2.largestPart < 2 * x.1.largestPart).card :
          ℤ) := by
  have hb : (∑ p ∈ bOmegaSet n, (p.parts.card : ℤ)) = ∑ F ∈ aOmegaTwoSet n, (F.numRows : ℤ) := by
    exact_mod_cast sum_parts_bOmegaSet_eq_sum_numRows_aOmegaTwoSet n
  rw [hb, excess_parts_aOmega_aOmegaTwo_eq_card_rectPairs]
  exact congrArg Nat.cast <| card_sigma_rectPairs_aOmegaTwo_eq_aOmega n
    (fun ξ η ↦ IsOddAtLeastThreeRectangular η ∧ η.largestPart < 2 * ξ.firstRow)
    (fun p η ↦ IsOddAtLeastThreeRectangular η ∧ η.largestPart < 2 * p.largestPart)
    (fun _ _ _ ↦ by rw [firstRow_aOmegaEquivAOmegaTwo])

private lemma excess_four_eq_zero : ∑ F ∈ aOmegaTwoSet 4, F.numRowsWithTwo = 0 :=
  sum_eq_zero fun F _ ↦ by
    rw [F.numRowsWithTwo_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro a ha _; obtain ⟨j, rfl⟩ := F.rest_odd a ha
    have := F.rest_bound (2 * j + 1) ha; have := Multiset.le_sum_of_mem ha
    have := F.firstRow_add_sum_rest; omega

/-- At `n = 4`, the part-row excess between `aOmegaSet 4` and `aOmegaTwoSet 4` is `0`, whereas
omitting `η.largestPart < 2 * ξ.firstRow` yields `1` pair `(ξ = (1, ∅), η = (3))`. -/
theorem counterexample_unguarded_corollary_c1_at_four :
    (∑ p ∈ aOmegaSet 4, (p.parts.card : ℤ)) - (∑ F ∈ aOmegaTwoSet 4, (F.numRows : ℤ)) = 0 ∧
      ((range (4 + 1)).sigma fun k ↦
        ((aOmegaTwoSet k) ×ˢ (univ : Finset (4 - k).Partition)).filter fun x ↦
          IsOddAtLeastThreeRectangular x.2).card = 1 := by
  refine ⟨?_, ?_⟩
  · have hb : (∑ F ∈ aOmegaTwoSet 4, (F.numRows : ℤ)) =
        ∑ p ∈ bOmegaSet 4, (p.parts.card : ℤ) := by
      exact_mod_cast (sum_parts_bOmegaSet_eq_sum_numRows_aOmegaTwoSet 4).symm
    rw [hb]; exact (excess_parts_aOmega_bOmega 4).trans (by exact_mod_cast excess_four_eq_zero)
  · let ξ₀ : OddFerrersDiagram 1 := ⟨1, default, le_rfl, by simp, by simp⟩
    let η₀ : (4 - 1).Partition := ⟨{3}, by decide, by decide⟩
    have hs : ((range (4 + 1)).sigma fun k ↦
        ((aOmegaTwoSet k) ×ˢ (univ : Finset (4 - k).Partition)).filter fun x ↦
          IsOddAtLeastThreeRectangular x.2) = {⟨1, (ξ₀, η₀)⟩} := by
      ext ⟨k, ⟨ξ, η⟩⟩; simp only [mem_singleton]; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
      · obtain ⟨hk_rng, hp_flt⟩ := mem_sigma.mp hy; dsimp only at hk_rng hp_flt
        obtain ⟨hp, hr⟩ := Finset.mem_filter.mp hp_flt
        have hξ1 : 1 ≤ ξ.firstRow := mem_aOmegaTwoSet.mp (mem_product.mp hp).1
        have hξle : ξ.firstRow ≤ k := ξ.firstRow_le
        obtain ⟨j, b, hj, hb, hparts⟩ := isOddAtLeastThreeRectangular_iff.mp hr
        have hsum : b * (2 * j + 1) = 4 - k := by
          have hs := η.parts_sum; rw [hparts, Multiset.sum_replicate, smul_eq_mul] at hs; exact hs
        have hge3 : 3 ≤ b * (2 * j + 1) :=
          (by norm_num : 3 = 1 * 3).trans_le (Nat.mul_le_mul hb (by omega))
        have hk1 : k = 1 := by omega
        subst hk1
        have hb1 : b = 1 := by
          have h3b : b * 3 ≤ b * (2 * j + 1) := Nat.mul_le_mul_left b (by omega : 3 ≤ 2 * j + 1)
          omega
        have hjb : b = 1 ∧ j = 1 := ⟨hb1, by subst hb1; omega⟩
        have hfr1 : ξ.firstRow = 1 := by omega
        have hξ : ξ = ξ₀ := OddFerrersDiagram.ext hfr1 (by
          have := ξ.firstRow_add_sum_rest; have hs0 : ξ.rest.parts.sum = 0 := by omega
          exact (Multiset.eq_zero_of_forall_notMem fun c hc ↦ (ξ.rest.parts_pos hc).ne'
            (Multiset.sum_eq_zero_iff.mp hs0 c hc)).trans (by simp [ξ₀]))
        have hη : η = η₀ := Nat.Partition.ext (by rw [hparts, hjb.1, hjb.2]; rfl)
        rw [hξ, hη]
      · rw [hy]; exact mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega), Finset.mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_aOmegaTwoSet.mpr le_rfl, mem_univ _⟩,
            isOddAtLeastThreeRectangular_iff.mpr ⟨1, 1, le_rfl, le_rfl, rfl⟩⟩⟩
    exact (congrArg card hs).trans (card_singleton _)

/-- At `n = 4`, the part-count excess between `aOmegaSet 4` and `bOmegaSet 4` is `0`, whereas
omitting `η.largestPart < 2 * λ.largestPart` yields `1` pair `(λ = (1), η = (3))`. -/
theorem counterexample_unguarded_corollary_c2_at_four :
    (∑ p ∈ aOmegaSet 4, (p.parts.card : ℤ)) - (∑ p ∈ bOmegaSet 4, (p.parts.card : ℤ)) = 0 ∧
      ((range (4 + 1)).sigma fun k ↦
        ((aOmegaSet k) ×ˢ (univ : Finset (4 - k).Partition)).filter fun x ↦
          IsOddAtLeastThreeRectangular x.2).card = 1 := by
  obtain ⟨_, hc1⟩ := counterexample_unguarded_corollary_c1_at_four
  refine ⟨(excess_parts_aOmega_bOmega 4).trans (by exact_mod_cast excess_four_eq_zero),
    Eq.trans ?_ hc1⟩
  exact (card_sigma_rectPairs_aOmegaTwo_eq_aOmega 4 (fun _ η ↦ IsOddAtLeastThreeRectangular η)
    (fun _ η ↦ IsOddAtLeastThreeRectangular η) (fun _ _ _ ↦ Iff.rfl)).symm

end Papers.arxiv_2202_03329

