module

public import Papers.arxiv_2203_06268.BucketSizes
public import Papers.arxiv_2203_06268.Defs
public import Papers.arxiv_2203_06268.EntropyBound
public import Papers.arxiv_2203_06268.PrimeConstant

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Sah, Mehtaab Sawhney, "Enumerating
   coprime permutations", arXiv:2203.06268, https://arxiv.org/abs/2203.06268, DOI:
   https://doi.org/10.1112/mtk.12159. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Upper Bound for Coprime Permutations

This module completes the upper bound of Section 2.2 of Ashwin Sah and Mehtaab Sawhney,
*Enumerating coprime permutations* (arXiv:2203.06268), proving the upper half of `thm:main`:
$$C(n) \le n!\,\bigl(c + \exp(-2^{-11}\sqrt{\log n \log\log n})\bigr)^n$$
for all sufficiently large $n$.

## Main declarations

- `Papers.arxiv_2203_06268.eventually_prod_card_classA_factorial_le`: Stirling product upper bound
over
  divisibility buckets $A_S$ with $|S| < k(n)$, relating $\prod_{|S| < k} |A_S|!$ to
  $\exp(2 n \alpha^{1/3}) (n/e)^n (\prod_{p \in \mathcal{P}_W} (1 - 1/p)^{1 - 1/p} (1/p)^{1/p})^n$.
- `Papers.arxiv_2203_06268.coprimePermCount_upper_bound_W`: intermediate asymptotic upper bound
  $C(n) \le n!\,(\exp(13 / W(n))\,c)^n$ for sufficiently large $n$.
- `Papers.arxiv_2203_06268.coprimePermCount_upper_bound`: final upper bound of the main theorem,
  $C(n) \le n!\,(c + \exp(-2^{-11}\sqrt{\log n \log\log n}))^n$ for sufficiently large $n$.

## Source correspondence

Formalizes Section 2.2 (lines 278–304) and the upper half of  (lines 172–174)
of `main.tex` (arXiv:2203.06268):
- Stirling product bound over $|S| < k$ (lines 278–283):
  `Papers.arxiv_2203_06268.eventually_prod_card_classA_factorial_le`.
- Profile, factorial, entropy, and Euler-product combination (lines 296–303):
  `Papers.arxiv_2203_06268.coprimePermCount_upper_bound_W`,
  `Papers.arxiv_2203_06268.coprimePermCount_upper_bound`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_06268

open Filter Finset

public section

/-! ### Elementary Analytic and Algebraic Helpers -/

private lemma pow_div_exp_rpow_le_of_one_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a / Real.exp 1) ^ a ≤ (b / Real.exp 1) ^ b := by
  let g : ℝ → ℝ := fun x ↦ x * Real.log x - x
  have hcont : ContinuousOn g (Set.Ici 1) := fun x hx ↦ by
    have hx_ne : x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    exact (((continuousAt_id.mul (Real.continuousAt_log hx_ne)).sub
      continuousAt_id)).continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Ici (1 : ℝ)),
      HasDerivWithinAt g (Real.log x) (interior (Set.Ici (1 : ℝ))) x := fun x hx ↦ by
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx_pos.ne')
    have h2 : HasDerivAt g (1 * Real.log x + x * x⁻¹ - 1) x := h1.sub (hasDerivAt_id x)
    exact (h2.congr_deriv (by field_simp [hx_pos.ne']; ring)).hasDerivWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ Real.log x := fun x hx ↦ by
    rw [interior_Ici] at hx; exact Real.log_nonneg hx.le
  have hmono : MonotoneOn g (Set.Ici 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) hcont hderiv hnonneg
  have hb : 1 ≤ b := ha.trans hab
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hrw : ∀ x : ℝ, 0 < x → (x / Real.exp 1) ^ x = Real.exp (g x) := fun x hx ↦ by
    rw [Real.rpow_def_of_pos (div_pos hx (Real.exp_pos 1)),
      Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp]
    simp only [g]; ring_nf
  rw [hrw a ha_pos, hrw b hb_pos, Real.exp_le_exp]
  exact hmono ha hb hab

private lemma neg_log_one_sub_inv_le {p : ℕ} (hp : 2 ≤ p) :
    -Real.log (1 - (1 : ℝ) / p) ≤ 2 / (p : ℝ) := by
  have hp_ge : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have h1p : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp_ge
  have hsub_ge : (1 / 2 : ℝ) ≤ 1 - (1 : ℝ) / p := by linarith
  have hsub_pos : (0 : ℝ) < 1 - (1 : ℝ) / p := by linarith
  have hlog : Real.log ((1 - (1 : ℝ) / p)⁻¹) ≤ (1 - (1 : ℝ) / p)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hsub_pos)
  rw [Real.log_inv] at hlog
  refine hlog.trans ?_
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have heq : (1 - (1 : ℝ) / p)⁻¹ - 1 = ((1 : ℝ) / p) / (1 - (1 : ℝ) / p) := by
    field_simp [hsub_pos.ne', hp_pos.ne', hp1]; ring
  rw [heq]
  calc ((1 : ℝ) / p) / (1 - (1 : ℝ) / p) ≤ ((1 : ℝ) / p) / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hsub_ge
    _ = 2 / (p : ℝ) := by ring

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
  have hpow_pos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
  have h1 := Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hx] at h1
  linarith

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [← inv_inv (Real.exp x)]; exact inv_anti₀ hpos h1
  refine h2.trans ?_
  rw [← one_div, div_le_iff₀ hpos]
  nlinarith

private lemma factorial_le_pow_of_le {m n : ℕ} (hmn : m ≤ n) :
    (m.factorial : ℝ) ≤ (n : ℝ) ^ m := by
  exact_mod_cast (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left hmn m)

private lemma pow_div_factorial_le_exp_bound_local (x : ℝ) (hx : 0 ≤ x) (m : ℕ) (hm : 1 ≤ m) :
    x ^ m / (m.factorial : ℝ) ≤ (Real.exp 1 * x / (m : ℝ)) ^ m := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hexp_ge : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    (Finset.single_le_sum (f := fun i : ℕ ↦ (m : ℝ) ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_self m))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1))
  have hfac_ge : ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) m), ← Real.exp_nat_mul, mul_one]
    linarith [(div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hexp_ge]
  calc x ^ m / (m.factorial : ℝ)
      ≤ x ^ m / ((m : ℝ) / Real.exp 1) ^ m :=
        div_le_div_of_nonneg_left (pow_nonneg hx m) (pow_pos (div_pos hmR (Real.exp_pos 1)) m)
          hfac_ge
    _ = (Real.exp 1 * x / (m : ℝ)) ^ m := by
        rw [div_pow, div_pow, mul_pow]; field_simp [(Real.exp_pos 1).ne', hmR.ne']

/-! ### Weight Tail Bounds for $|S| \ge k$ -/

private lemma primeClassWeight_insert_insert_local {P S : Finset ℕ} {a : ℕ}
    (haP : a ∉ P) (hS : S ⊆ P) :
    primeClassWeight (insert a P) (insert a S) = ((1 : ℝ) / a) * primeClassWeight P S := by
  have hsdiff : insert a P \ insert a S = P \ S := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
    exact ⟨fun ⟨hx, hne, hxn⟩ ↦ ⟨hx.resolve_left hne, hxn⟩,
      fun ⟨hxP, hxn⟩ ↦ ⟨Or.inr hxP, fun h ↦ haP (h ▸ hxP), hxn⟩⟩
  rw [primeClassWeight_def, primeClassWeight_def, prod_insert (fun h ↦ haP (hS h)), hsdiff]; ring

private lemma primeClassWeight_sdiff_union {Q R T : Finset ℕ} (hT : T ⊆ Q \ R) :
    primeClassWeight Q (R ∪ T) = (∏ q ∈ R, (1 : ℝ) / q) * primeClassWeight (Q \ R) T := by
  have hdisj : Disjoint R T := Finset.disjoint_left.mpr fun x hxR hxT ↦
    (Finset.mem_sdiff.mp (hT hxT)).2 hxR
  have hsdiff : Q \ (R ∪ T) = (Q \ R) \ T := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  rw [primeClassWeight_def, primeClassWeight_def, prod_union hdisj, hsdiff]; ring

private lemma sum_primeClassWeight_filter_superset (Q R : Finset ℕ) (hRQ : R ⊆ Q) :
    ∑ T ∈ Q.powerset with R ⊆ T, primeClassWeight Q T = ∏ q ∈ R, (1 : ℝ) / q := by
  classical
  have hbij : ∑ T ∈ Q.powerset with R ⊆ T, primeClassWeight Q T =
      ∑ T' ∈ (Q \ R).powerset, (∏ q ∈ R, (1 : ℝ) / q) * primeClassWeight (Q \ R) T' := by
    refine Finset.sum_bij (fun T _ ↦ T \ R) (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ heq ↦ ?_)
      (fun T' hT' ↦ ?_) (fun T hT ↦ ?_)
    · rw [mem_filter, mem_powerset] at hT
      exact mem_powerset.mpr (sdiff_subset_sdiff hT.1 Subset.rfl)
    · rw [mem_filter] at hT₁ hT₂
      rw [← Finset.union_sdiff_of_subset hT₁.2, ← Finset.union_sdiff_of_subset hT₂.2, heq]
    · rw [mem_powerset] at hT'
      refine ⟨R ∪ T', mem_filter.mpr ⟨mem_powerset.mpr
        (Finset.union_subset hRQ (hT'.trans sdiff_subset)), Finset.subset_union_left⟩, ?_⟩
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hx, hnx⟩ ↦ hx.resolve_left hnx,
        fun hx ↦ ⟨Or.inr hx, (Finset.mem_sdiff.mp (hT' hx)).2⟩⟩
    · rw [mem_filter] at hT
      have hTsub : T \ R ⊆ Q \ R := sdiff_subset_sdiff (mem_powerset.mp hT.1) Subset.rfl
      conv_lhs => rw [← Finset.union_sdiff_of_subset hT.2]
      exact primeClassWeight_sdiff_union hTsub
  rw [hbij, ← mul_sum, sum_primeClassWeight, mul_one]

private lemma sum_powersetCard_prod_le_pow_div_factorial_local (V : Finset ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ p ∈ V, 0 ≤ f p) (m : ℕ) :
    ∑ T ∈ V.powersetCard m, ∏ p ∈ T, f p ≤ (∑ p ∈ V, f p) ^ m / (m.factorial : ℝ) := by
  have hm : (m.factorial : ℝ) * ∑ T ∈ V.powersetCard m, ∏ p ∈ T, f p ≤ (∑ p ∈ V, f p) ^ m := by
    induction m generalizing V with
    | zero => simp
    | succ k ih =>
      have hperm : ((k + 1 : ℕ) : ℝ) * ∑ T ∈ V.powersetCard (k + 1), ∏ p ∈ T, f p =
          ∑ p ∈ V, f p * ∑ T ∈ (V.erase p).powersetCard k, ∏ q ∈ T, f q := by
        classical
        have h1 : ∀ T ∈ V.powersetCard (k + 1),
            ((k + 1 : ℕ) : ℝ) * (∏ q ∈ T, f q) =
              ∑ p ∈ T, f p * (∏ q ∈ T.erase p, f q) := fun T hT ↦ by
          have hTcard : T.card = k + 1 := (mem_powersetCard.mp hT).2
          calc ((k + 1 : ℕ) : ℝ) * (∏ q ∈ T, f q)
              = ∑ _p ∈ T, ∏ q ∈ T, f q := by simp [hTcard, nsmul_eq_mul]
            _ = ∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q :=
                sum_congr rfl fun p hp ↦ (Finset.mul_prod_erase T f hp).symm
        calc ((k + 1 : ℕ) : ℝ) * ∑ T ∈ V.powersetCard (k + 1), ∏ q ∈ T, f q
            = ∑ T ∈ V.powersetCard (k + 1), ((k + 1 : ℕ) : ℝ) * ∏ q ∈ T, f q := mul_sum _ _ _
          _ = ∑ T ∈ V.powersetCard (k + 1), ∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q :=
              sum_congr rfl h1
          _ = ∑ p ∈ V, ∑ T ∈ (V.erase p).powersetCard k, f p * ∏ q ∈ T, f q := by
              have hswap :
                  (∑ T ∈ V.powersetCard (k + 1), ∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q) =
                    ∑ p ∈ V, ∑ T ∈ V.powersetCard (k + 1) with p ∈ T,
                      f p * ∏ q ∈ T.erase p, f q := by
                simp_rw [sum_filter]
                rw [sum_comm]
                refine sum_congr rfl fun T hT ↦ ?_
                rw [← sum_filter, filter_mem_eq_inter,
                  inter_eq_right.mpr (mem_powersetCard.mp hT).1]
              rw [hswap]
              refine sum_congr rfl fun p hp ↦ ?_
              refine sum_nbij' (fun T ↦ T.erase p) (fun B ↦ insert p B) ?_ ?_ ?_ ?_ ?_
              · intro T hT
                rcases mem_filter.mp hT with ⟨hT1, hpT⟩
                rcases mem_powersetCard.mp hT1 with ⟨hTV, hTcard⟩
                refine mem_powersetCard.mpr ⟨erase_subset_erase p hTV, ?_⟩
                rw [card_erase_of_mem hpT, hTcard]; omega
              · intro B hB
                rcases mem_powersetCard.mp hB with ⟨hBV, hBcard⟩
                refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr
                  ⟨hp, hBV.trans (erase_subset _ _)⟩, ?_⟩, mem_insert_self p B⟩
                rw [card_insert_of_notMem fun h ↦ notMem_erase p V (hBV h), hBcard]
              · intro T hT; exact insert_erase (mem_filter.mp hT).2
              · intro B hB
                exact erase_insert fun h ↦ notMem_erase p V ((mem_powersetCard.mp hB).1 h)
              · intro _ _; rfl
          _ = ∑ p ∈ V, f p * ∑ T ∈ (V.erase p).powersetCard k, ∏ q ∈ T, f q :=
              sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
      rw [Nat.factorial_succ, Nat.cast_mul, mul_right_comm, hperm,
        mul_comm _ (k.factorial : ℝ), mul_sum]
      calc ∑ p ∈ V, (k.factorial : ℝ) * (f p * ∑ T ∈ (V.erase p).powersetCard k, ∏ q ∈ T, f q)
          = ∑ p ∈ V, f p * ((k.factorial : ℝ) *
              ∑ T ∈ (V.erase p).powersetCard k, ∏ q ∈ T, f q) :=
            sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ p ∈ V, f p * (∑ q ∈ V.erase p, f q) ^ k :=
            sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
              (ih (V.erase p) fun q hq ↦ hf0 q (mem_of_mem_erase hq)) (hf0 p hp)
        _ ≤ ∑ p ∈ V, f p * (∑ q ∈ V, f q) ^ k :=
            sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (sum_nonneg fun q hq ↦ hf0 q (mem_of_mem_erase hq))
                (sum_le_sum_of_subset_of_nonneg (erase_subset p V) fun q hq _ ↦ hf0 q hq) k)
              (hf0 p hp)
        _ = (∑ p ∈ V, f p) ^ (k + 1) := by rw [← sum_mul, pow_succ']
  exact (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos m)).mpr ((mul_comm _ _).trans_le hm)

private lemma sum_primeClassWeight_ge_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 < q) (m : ℕ) :
    ∑ T ∈ Q.powerset with m ≤ T.card, primeClassWeight Q T ≤
      (∑ q ∈ Q, (1 : ℝ) / q) ^ m / (m.factorial : ℝ) := by
  classical
  have hpt : ∀ T ∈ Q.powerset.filter (fun T ↦ m ≤ T.card),
      primeClassWeight Q T ≤ ∑ R ∈ Q.powersetCard m,
        if R ⊆ T then primeClassWeight Q T else 0 := fun T hT ↦ by
    rw [mem_filter, mem_powerset] at hT
    obtain ⟨R, hRT, hRm⟩ := Finset.exists_subset_card_eq hT.2
    have hRmem : R ∈ Q.powersetCard m := mem_powersetCard.mpr ⟨hRT.trans hT.1, hRm⟩
    have hnn : ∀ R ∈ Q.powersetCard m, 0 ≤ if R ⊆ T then primeClassWeight Q T else 0 :=
      fun _ _ ↦ by split_ifs <;> [exact (primeClassWeight_pos hQ hT.1).le; exact le_rfl]
    calc primeClassWeight Q T = if R ⊆ T then primeClassWeight Q T else 0 := by simp [hRT]
      _ ≤ ∑ R' ∈ Q.powersetCard m, if R' ⊆ T then primeClassWeight Q T else 0 :=
          Finset.single_le_sum hnn hRmem
  calc ∑ T ∈ Q.powerset with m ≤ T.card, primeClassWeight Q T
      ≤ ∑ T ∈ Q.powerset with m ≤ T.card, ∑ R ∈ Q.powersetCard m,
          if R ⊆ T then primeClassWeight Q T else 0 := sum_le_sum hpt
    _ = ∑ R ∈ Q.powersetCard m, ∑ T ∈ Q.powerset with m ≤ T.card,
          if R ⊆ T then primeClassWeight Q T else 0 := sum_comm
    _ ≤ ∑ R ∈ Q.powersetCard m, ∑ T ∈ Q.powerset with R ⊆ T, primeClassWeight Q T := by
        refine sum_le_sum fun R hR ↦ ?_
        rw [mem_powersetCard] at hR
        rw [sum_filter, sum_filter]
        refine sum_le_sum fun T hT ↦ ?_
        have hw : 0 ≤ primeClassWeight Q T := (primeClassWeight_pos hQ (mem_powerset.mp hT)).le
        split_ifs <;> [exact le_rfl; exact le_rfl; exact hw; exact le_rfl]
    _ = ∑ R ∈ Q.powersetCard m, ∏ q ∈ R, (1 : ℝ) / q :=
        sum_congr rfl fun R hR ↦ sum_primeClassWeight_filter_superset Q R (mem_powersetCard.mp hR).1
    _ ≤ (∑ q ∈ Q, (1 : ℝ) / q) ^ m / (m.factorial : ℝ) :=
        sum_powersetCard_prod_le_pow_div_factorial_local Q _ (fun _ _ ↦ by positivity) m

private lemma sum_expectedWeightA_ge_mul_neg_log_le {n : ℕ} (hk : 1 ≤ paramK n) (hW : 1 ≤ paramW n)
    {ε : ℝ}
    (htail0 : (∑ p ∈ primesW n, (1 : ℝ) / p) ^ (paramK n) / ((paramK n).factorial : ℝ) ≤ ε)
    (htail1 :
      (∑ p ∈ primesW n, (1 : ℝ) / p) ^ (paramK n - 1) / ((paramK n - 1).factorial : ℝ) ≤ ε) :
    ∑ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
        -(expectedWeightA n S * Real.log (expectedWeightA n S)) ≤
      (Real.log (paramW n) + 2) * (∑ p ∈ primesW n, (1 : ℝ) / p) * ε := by
  classical
  have hP1 : ∀ p ∈ primesW n, 1 < p := fun p hp ↦ (mem_primesW.mp hp).1.one_lt
  have hlogW_nn : 0 ≤ Real.log (paramW n) := Real.log_nonneg hW
  have hneglog : ∀ S ∈ (primesW n).powerset.filter (fun S ↦ ¬ S.card < paramK n),
      -Real.log (expectedWeightA n S) ≤
        (S.card : ℝ) * Real.log (paramW n) + 2 * ∑ p ∈ primesW n, (1 : ℝ) / p := fun S hS ↦ by
    have hSsub : S ⊆ primesW n := mem_powerset.mp (mem_filter.mp hS).1
    have hp1 : ∀ p ∈ S, (0 : ℝ) < (1 : ℝ) / p := fun p hp ↦
      one_div_pos.mpr (Nat.cast_pos.mpr (mem_primesW.mp (hSsub hp)).1.pos)
    have hp2 : ∀ p ∈ primesW n \ S, (0 : ℝ) < 1 - (1 : ℝ) / p := fun p hp ↦ by
      have h2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (mem_primesW.mp (Finset.mem_sdiff.mp hp).1).1.two_le
      have hle : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      linarith
    rw [expectedWeightA_def, Real.log_mul (prod_pos hp1).ne' (prod_pos hp2).ne',
      Real.log_prod fun p hp ↦ (hp1 p hp).ne', Real.log_prod fun p hp ↦ (hp2 p hp).ne']
    have hsum1 : -(∑ p ∈ S, Real.log ((1 : ℝ) / p)) ≤ (S.card : ℝ) * Real.log (paramW n) := by
      rw [← sum_neg_distrib, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun p hp ↦ ?_
      rw [one_div, Real.log_inv, neg_neg]
      exact Real.log_le_log (Nat.cast_pos.mpr (mem_primesW.mp (hSsub hp)).1.pos)
        (mem_primesW.mp (hSsub hp)).2
    have hsum2 : -(∑ p ∈ primesW n \ S, Real.log (1 - (1 : ℝ) / p)) ≤
        2 * ∑ p ∈ primesW n, (1 : ℝ) / p := by
      rw [← sum_neg_distrib]
      calc ∑ p ∈ primesW n \ S, -Real.log (1 - (1 : ℝ) / p)
          ≤ ∑ p ∈ primesW n \ S, 2 / (p : ℝ) := sum_le_sum fun p hp ↦
            neg_log_one_sub_inv_le (mem_primesW.mp (Finset.mem_sdiff.mp hp).1).1.two_le
        _ ≤ ∑ p ∈ primesW n, 2 / (p : ℝ) :=
            sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ by positivity
        _ = 2 * ∑ p ∈ primesW n, (1 : ℝ) / p := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ (mul_one_div 2 _).symm
    linarith
  have hsum_ge : ∑ S ∈ (primesW n).powerset with ¬ S.card < paramK n, expectedWeightA n S ≤ ε := by
    have heq : (primesW n).powerset.filter (fun S ↦ ¬ S.card < paramK n) =
        (primesW n).powerset.filter (fun S ↦ paramK n ≤ S.card) := by
      ext S; simp only [mem_filter, not_lt]
    rw [heq]
    have h1 := sum_primeClassWeight_ge_le (primesW n) hP1 (paramK n)
    simp_rw [← expectedWeightA_eq_primeClassWeight] at h1
    exact h1.trans htail0
  have hsum_card : ∑ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
      (S.card : ℝ) * expectedWeightA n S ≤ (∑ p ∈ primesW n, (1 : ℝ) / p) * ε := by
    have hsplit : ∑ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
          (S.card : ℝ) * expectedWeightA n S =
        ∑ p ∈ primesW n, ∑ S ∈ ((primesW n).powerset.filter (fun S ↦ ¬ S.card < paramK n))
          with p ∈ S, expectedWeightA n S := by
      calc ∑ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
              (S.card : ℝ) * expectedWeightA n S
          = ∑ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
              ∑ p ∈ S, expectedWeightA n S :=
            sum_congr rfl fun S _ ↦ by rw [sum_const, nsmul_eq_mul]
        _ = ∑ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
              ∑ p ∈ primesW n, if p ∈ S then expectedWeightA n S else 0 :=
            sum_congr rfl fun S hS ↦ by
              rw [← sum_filter, filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (mem_powerset.mp (mem_filter.mp hS).1)]
        _ = ∑ p ∈ primesW n, ∑ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
              if p ∈ S then expectedWeightA n S else 0 := sum_comm
        _ = ∑ p ∈ primesW n, ∑ S ∈ ((primesW n).powerset.filter (fun S ↦ ¬ S.card < paramK n))
              with p ∈ S, expectedWeightA n S :=
            sum_congr rfl fun _ _ ↦ by rw [← sum_filter]
    rw [hsplit, sum_mul]
    refine sum_le_sum fun p hp ↦ ?_
    have hbij : ∑ S ∈ ((primesW n).powerset.filter (fun S ↦ ¬ S.card < paramK n)) with p ∈ S,
          expectedWeightA n S =
        ((1 : ℝ) / p) *
          ∑ T ∈ ((primesW n).erase p).powerset with paramK n - 1 ≤ T.card,
            primeClassWeight ((primesW n).erase p) T := by
      rw [mul_sum]
      refine Finset.sum_bij (fun S _ ↦ S.erase p) (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
        (fun T hT ↦ ?_) (fun S hS ↦ ?_)
      · rw [mem_filter, mem_filter, mem_powerset] at hS
        have hkS : paramK n ≤ S.card := Nat.le_of_not_lt hS.1.2
        have hcard : S.card - 1 = (S.erase p).card := (Finset.card_erase_of_mem hS.2).symm
        exact mem_filter.mpr ⟨mem_powerset.mpr (Finset.erase_subset_erase p hS.1.1), by omega⟩
      · rw [mem_filter] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
      · rw [mem_filter, mem_powerset] at hT
        have hpT : p ∉ T := fun hm ↦ (Finset.mem_erase.mp (hT.1 hm)).1 rfl
        refine ⟨insert p T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
          (Finset.insert_subset_iff.mpr ⟨hp, hT.1.trans (Finset.erase_subset _ _)⟩), ?_⟩,
          Finset.mem_insert_self p T⟩, Finset.erase_insert hpT⟩
        rw [Finset.card_insert_of_notMem hpT]; omega
      · rw [mem_filter, mem_filter, mem_powerset] at hS
        rw [expectedWeightA_eq_primeClassWeight]
        have hTsub : S.erase p ⊆ (primesW n).erase p := Finset.erase_subset_erase p hS.1.1
        have hp_not : p ∉ (primesW n).erase p := Finset.notMem_erase p (primesW n)
        conv_lhs =>
          rw [← Finset.insert_erase hp, ← Finset.insert_erase hS.2,
            primeClassWeight_insert_insert_local hp_not hTsub]
    rw [hbij]
    have hPe : ∀ q ∈ (primesW n).erase p, 1 < q := fun q hq ↦ hP1 q (Finset.erase_subset _ _ hq)
    have hbound := sum_primeClassWeight_ge_le ((primesW n).erase p) hPe (paramK n - 1)
    have hsum_sub : ∑ q ∈ (primesW n).erase p, (1 : ℝ) / q ≤ ∑ q ∈ primesW n, (1 : ℝ) / q :=
      sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity
    have hpow_le : (∑ q ∈ (primesW n).erase p, (1 : ℝ) / q) ^ (paramK n - 1) /
        ((paramK n - 1).factorial : ℝ) ≤ ε :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀
        (sum_nonneg fun _ _ ↦ by positivity) hsum_sub _) (Nat.cast_nonneg _)).trans htail1
    exact mul_le_mul_of_nonneg_left (hbound.trans hpow_le) (by positivity)
  have h_assoc : ∀ S, expectedWeightA n S *
      ((S.card : ℝ) * Real.log (paramW n) + 2 * ∑ p ∈ primesW n, (1 : ℝ) / p) =
      Real.log (paramW n) * ((S.card : ℝ) * expectedWeightA n S) +
        (2 * ∑ p ∈ primesW n, (1 : ℝ) / p) * expectedWeightA n S := fun _ ↦ by ring
  calc ∑ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
          -(expectedWeightA n S * Real.log (expectedWeightA n S))
      = ∑ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
          expectedWeightA n S * (-Real.log (expectedWeightA n S)) :=
        sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
          expectedWeightA n S *
            ((S.card : ℝ) * Real.log (paramW n) + 2 * ∑ p ∈ primesW n, (1 : ℝ) / p) :=
        sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left (hneglog S hS)
          (expectedWeightA_nonneg (mem_powerset.mp (mem_filter.mp hS).1))
    _ = Real.log (paramW n) *
          (∑ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
            (S.card : ℝ) * expectedWeightA n S) +
          (2 * ∑ p ∈ primesW n, (1 : ℝ) / p) *
          (∑ S ∈ (primesW n).powerset with ¬ S.card < paramK n, expectedWeightA n S) := by
        rw [sum_congr rfl fun S _ ↦ h_assoc S, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ Real.log (paramW n) * ((∑ p ∈ primesW n, (1 : ℝ) / p) * ε) +
          (2 * ∑ p ∈ primesW n, (1 : ℝ) / p) * ε :=
        add_le_add (mul_le_mul_of_nonneg_left hsum_card hlogW_nn)
          (mul_le_mul_of_nonneg_left hsum_ge (by positivity))
    _ = (Real.log (paramW n) + 2) * (∑ p ∈ primesW n, (1 : ℝ) / p) * ε := by ring

/-! ### Asymptotic Parameter Comparison Lemmas -/

private lemma eventually_log_le_mul_ub {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x := by
  filter_upwards [(isLittleO_log_rpow_atTop zero_lt_one).bound hc,
    eventually_ge_atTop (1 : ℝ)] with x hx h1
  simpa [Real.rpow_one, Real.norm_of_nonneg (Real.log_nonneg h1),
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ x)] using hx

private lemma eventually_paramW_le_n :
    ∀ᶠ n : ℕ in atTop, paramW n ≤ (n : ℝ) := by
  filter_upwards [eventually_paramW_pow_paramK_le,
    tendsto_paramK.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1]
    with n hpow hk1 hn1
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have h1 : paramW n ≤ (2 * paramW n) ^ (5 * paramK n) :=
    ((by linarith [paramW_pos n] : paramW n ≤ 2 * paramW n).trans_eq (pow_one _).symm).trans
      (pow_le_pow_right₀ (by linarith [one_le_paramW n]) (by omega))
  have h2 : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1R (by norm_num : (1/8:ℝ) ≤ 1)
  exact h1.trans (hpow.trans h2)

lemma eventually_log_n_le_paramW :
    ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ paramW n := by
  have hlog_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_tend : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  filter_upwards [hlog_tend.eventually (eventually_gt_atTop (0 : ℝ)),
    hll_tend.eventually (eventually_gt_atTop (0 : ℝ)),
    hlog_tend.eventually (eventually_log_le_mul_ub (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹ ^ 20))]
    with n hlu hlv hbound
  have hsq : Real.log (Real.log (n : ℝ)) ^ 2 ≤
      ((2 : ℝ)⁻¹ ^ 10 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hlu.le hlv.le),
      show ((2 : ℝ)⁻¹ ^ 10) ^ 2 = (2 : ℝ)⁻¹ ^ 20 by norm_num]
    nlinarith [mul_le_mul_of_nonneg_right hbound hlv.le]
  have hle_logW : Real.log (Real.log (n : ℝ)) ≤ Real.log (paramW n) := by
    rw [log_paramW]; exact le_of_sq_le_sq hsq (by positivity)
  rw [← Real.exp_log hlu, paramW_def]
  rw [log_paramW] at hle_logW
  exact Real.exp_le_exp.mpr hle_logW

private lemma eventually_sum_inv_primesW_le_ub :
    ∀ᶠ n : ℕ in atTop, ∑ p ∈ primesW n, (1 : ℝ) / p ≤ 2 * Real.log (Real.log (n : ℝ)) := by
  filter_upwards [tendsto_paramW.eventually eventually_sum_inv_prime_le,
    eventually_paramW_le_n, tendsto_paramW.eventually (eventually_ge_atTop (Real.exp 1))]
    with n hsum hWn hW
  have hlogW_pos : 0 < Real.log (paramW n) := by
    have := Real.log_le_log (Real.exp_pos 1) hW; rw [Real.log_exp] at this; linarith
  have hll := Real.log_le_log hlogW_pos (Real.log_le_log (paramW_pos n) hWn)
  rw [primesW_def]; linarith

private lemma eventually_pow_div_factorial_le_alpha_half :
    ∀ᶠ n : ℕ in atTop,
      (∑ p ∈ primesW n, (1 : ℝ) / p) ^ (paramK n) / ((paramK n).factorial : ℝ) ≤
        (paramAlpha n) ^ (1 / 2 : ℝ) ∧
      (∑ p ∈ primesW n, (1 : ℝ) / p) ^ (paramK n - 1) / ((paramK n - 1).factorial : ℝ) ≤
        (paramAlpha n) ^ (1 / 2 : ℝ) := by
  have hlog_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_tend : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  filter_upwards [eventually_sum_inv_primesW_le_ub,
    tendsto_paramKReal.eventually (eventually_ge_atTop (Real.exp 4)),
    hlog_tend.eventually (eventually_gt_atTop (0 : ℝ)),
    hll_tend.eventually (eventually_ge_atTop (200 : ℝ)),
    hll_tend.eventually (eventually_log_le_mul_ub (by norm_num : (0 : ℝ) < 1 / 32))]
    with n hsum hkR hlu hlv200 hlogv
  have hlv : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hkR_pos : 0 < paramKReal n := lt_of_lt_of_le (Real.exp_pos 4) hkR
  have hkR_ge4 : (4 : ℝ) ≤ paramKReal n := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hlogkR_ge4 : 4 ≤ Real.log (paramKReal n) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hkR
  have hk_ge4 : 4 ≤ paramK n := by exact_mod_cast hkR_ge4.trans (paramKReal_le_paramK n)
  have hlogkR_eq : Real.log (paramKReal n) =
      -5 * Real.log 2 + (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) -
        (1 / 2 : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) := by
    rw [paramKReal_def, Real.log_mul (by positivity) (Real.sqrt_pos.mpr (div_pos hlu hlv)).ne',
      Real.log_pow, Real.log_inv, Real.log_sqrt (div_nonneg hlu.le hlv.le),
      Real.log_div hlu.ne' hlv.ne']; ring
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log zero_lt_two h2e
  have hlog23 : -Real.log (2 / 3 : ℝ) ≤ 1 := by
    have h1 : (1 / Real.exp 1 : ℝ) ≤ 2 / 3 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]; linarith
    have h2 := Real.log_le_log (inv_pos.mpr (Real.exp_pos 1)) (by simpa [one_div] using h1)
    rw [Real.log_inv, Real.log_exp] at h2; linarith
  have hmain : ∀ m : ℕ, 1 ≤ m → (2 / 3 : ℝ) * paramKReal n ≤ (m : ℝ) →
      (∑ p ∈ primesW n, (1 : ℝ) / p) ^ m / (m.factorial : ℝ) ≤ (paramAlpha n) ^ (1 / 2 : ℝ) := by
    intro m hm1 hm_lb
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hratio : Real.exp 1 * (2 * Real.log (Real.log (n : ℝ))) / (m : ℝ) ≤
        Real.exp (-(3 / 4 : ℝ) * Real.log (paramKReal n)) := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hm_lb).trans ?_
      rw [← Real.exp_log (by positivity :
          0 < Real.exp 1 * (2 * Real.log (Real.log (n : ℝ))) / ((2 / 3 : ℝ) * paramKReal n)),
        Real.exp_le_exp, Real.log_div (by positivity) (by positivity),
        Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
        Real.log_mul two_ne_zero hlv.ne', Real.log_mul (by norm_num) hkR_pos.ne']
      linarith
    calc (∑ p ∈ primesW n, (1 : ℝ) / p) ^ m / (m.factorial : ℝ)
        ≤ (Real.exp 1 * (2 * Real.log (Real.log (n : ℝ))) / (m : ℝ)) ^ m :=
          (pow_div_factorial_le_exp_bound_local _
            (sum_nonneg fun _ _ ↦ by positivity) m hm1).trans
            (pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (Real.exp_pos 1).le)
                hm_pos.le) _)
      _ ≤ (Real.exp (-(3 / 4 : ℝ) * Real.log (paramKReal n))) ^ m :=
          pow_le_pow_left₀ (by positivity) hratio _
      _ = Real.exp ((m : ℝ) * (-(3 / 4 : ℝ) * Real.log (paramKReal n))) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-(1 / 2 : ℝ) * (paramKReal n * Real.log (paramKReal n))) := by
          refine Real.exp_le_exp.mpr ?_; nlinarith
      _ = (paramAlpha n) ^ (1 / 2 : ℝ) := by
          rw [paramAlpha_def, ← Real.exp_mul]; congr 1; ring
  have hk_lb : (2 / 3 : ℝ) * paramKReal n ≤ (paramK n : ℝ) := by
    linarith [paramKReal_le_paramK n, hkR_pos]
  have hk1_lb : (2 / 3 : ℝ) * paramKReal n ≤ ((paramK n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ paramK n), Nat.cast_one]
    linarith [paramKReal_le_paramK n]
  exact ⟨hmain (paramK n) (by omega) hk_lb, hmain (paramK n - 1) (by omega) hk1_lb⟩

lemma eventually_rpow_le_alpha_one_third :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (paramAlpha n) ^ (1 / 3 : ℝ) := by
  have hlog_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_exp_neg_sqrt_le_paramAlpha,
    hlog_tend.eventually (eventually_gt_atTop (0 : ℝ)),
    hlog_tend.eventually (eventually_log_le_mul_ub (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 2] with n hlb hlu hlog_u hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤ Real.log (n : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans (le_of_eq (Real.sqrt_sq hlu.le))
  have h1 : (n : ℝ) ^ (-(3 / 8 : ℝ)) ≤ paramAlpha n := by
    calc (n : ℝ) ^ (-(3 / 8 : ℝ))
        = Real.exp (Real.log (n : ℝ) * (-(3 / 8 : ℝ))) := Real.rpow_def_of_pos hn_pos _
      _ ≤ Real.exp (-(2 : ℝ)⁻¹ ^ 5 *
            Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
          refine Real.exp_le_exp.mpr ?_
          have hcoeff : (2 : ℝ)⁻¹ ^ 5 ≤ (3 / 8 : ℝ) := by norm_num
          nlinarith [Real.sqrt_nonneg (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))]
      _ ≤ paramAlpha n := hlb
  have h2 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hn_pos _).le h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hexp : -(3 / 8 : ℝ) * (1 / 3 : ℝ) = -(1 / 8 : ℝ) := by norm_num
  rw [← Real.rpow_mul hn_pos.le, hexp] at h2
  exact h2

private lemma rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)), ← Real.rpow_mul hx,
    show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]

lemma eventually_alpha_one_sixth_budgets :
    ∀ᶠ n : ℕ in atTop,
      (2 * (paramAlpha n) ^ 2 ≤ (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) ∧
      ((paramAlpha n) ^ 2 * Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) ∧
      ((Real.log (paramW n) + 2) * (∑ p ∈ primesW n, (1 : ℝ) / p) * (paramAlpha n) ^ (1 / 2 : ℝ) ≤
        (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) ∧
      (2 * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log ((n : ℝ) ^ 2 + 1) ≤
        (paramAlpha n) ^ (1 / 3 : ℝ)) ∧
      (2 * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ (paramAlpha n) ^ (1 / 3 : ℝ)) ∧
      (8 * (paramAlpha n) ^ (1 / 3 : ℝ) ≤ 1 / paramW n) := by
  have hW13_tend : Tendsto (fun n : ℕ ↦ (paramW n) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_paramW
  filter_upwards [eventually_paramAlpha_le_inv_paramW_pow, eventually_log_n_le_paramW,
    eventually_sum_inv_primesW_le_ub,
    tendsto_paramAlpha.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    tendsto_paramW.eventually (eventually_ge_atTop (Real.exp 2)),
    hW13_tend.eventually (eventually_ge_atTop (64 : ℝ)), eventually_ge_atTop 4]
    with n haW hlognW hsum ha_half hW_exp2 hW13 hn4
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hW_pos : 0 < paramW n := paramW_pos n
  have hW_ge1 : 1 ≤ paramW n := one_le_paramW n
  have ha13_nn : 0 ≤ (paramAlpha n) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (paramAlpha_pos n).le _
  have ha12_nn : 0 ≤ (paramAlpha n) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (paramAlpha_pos n).le _
  have ha16_le : (paramAlpha n) ^ (1 / 6 : ℝ) ≤ (paramW n) ^ (-(4 / 3 : ℝ)) := by
    refine (Real.rpow_le_rpow (paramAlpha_pos n).le haW (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast (paramW n)⁻¹, ← Real.rpow_mul (by positivity),
      Real.inv_rpow hW_pos.le, ← Real.rpow_neg hW_pos.le]
    congr 1; norm_num
  have hW_cancel : paramW n * (paramAlpha n) ^ (1 / 6 : ℝ) ≤ 1 / 64 :=
    calc paramW n * (paramAlpha n) ^ (1 / 6 : ℝ)
        ≤ paramW n * (paramW n) ^ (-(4 / 3 : ℝ)) := mul_le_mul_of_nonneg_left ha16_le hW_pos.le
      _ = ((paramW n) ^ (1 / 3 : ℝ))⁻¹ := by
          nth_rw 1 [← Real.rpow_one (paramW n)]
          rw [← Real.rpow_add hW_pos, ← Real.rpow_neg hW_pos.le]; congr 1; norm_num
      _ ≤ (64 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hW13
      _ = 1 / 64 := by norm_num
  have ha_split_half : (paramAlpha n) ^ (1 / 2 : ℝ) =
      (paramAlpha n) ^ (1 / 6 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add (paramAlpha_pos n)]; norm_num
  have ha_split_sq : (paramAlpha n) ^ 2 ≤
      (paramAlpha n) ^ (1 / 6 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
    have h1 : (paramAlpha n) ^ (2 : ℝ) ≤ (paramAlpha n) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (paramAlpha_pos n) (by linarith) (by norm_num)
    rw [Real.rpow_two] at h1
    exact h1.trans_eq ha_split_half
  have h2 : 2 * (paramAlpha n) ^ 2 ≤ (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
    have hW_ge : (8 : ℝ) ≤ (paramW n) ^ (4 / 3 : ℝ) := by
      have : (paramW n) ^ (4 / 3 : ℝ) = ((paramW n) ^ (1 / 3 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hW_pos.le]; norm_num
      rw [this]
      exact (by norm_num : (8 : ℝ) ≤ 64 ^ 4).trans (pow_le_pow_left₀ (by positivity) hW13 4)
    have h16 : (paramAlpha n) ^ (1 / 6 : ℝ) ≤ 1 / 8 :=
      ha16_le.trans (by rw [Real.rpow_neg hW_pos.le, one_div]; exact inv_anti₀ (by norm_num) hW_ge)
    calc 2 * (paramAlpha n) ^ 2
        ≤ 2 * ((paramAlpha n) ^ (1 / 6 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left ha_split_sq (by norm_num)
      _ ≤ 2 * ((1 / 8 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h16 ha13_nn) (by norm_num)
      _ = (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by ring
  have h3 : (paramAlpha n) ^ 2 * Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) :=
    calc (paramAlpha n) ^ 2 * Real.log (n : ℝ)
        ≤ ((paramAlpha n) ^ (1 / 6 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) * paramW n :=
          mul_le_mul ha_split_sq hlognW (Real.log_nonneg hn1)
            (mul_nonneg (Real.rpow_nonneg (paramAlpha_pos n).le _) ha13_nn)
      _ = (paramW n * (paramAlpha n) ^ (1 / 6 : ℝ)) * (paramAlpha n) ^ (1 / 3 : ℝ) := by ring
      _ ≤ (1 / 64 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right hW_cancel ha13_nn
      _ ≤ (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (by norm_num) ha13_nn
  have h4 : (Real.log (paramW n) + 2) * (∑ p ∈ primesW n, (1 : ℝ) / p) *
      (paramAlpha n) ^ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
    have hlogW_ge2 : 2 ≤ Real.log (paramW n) := by
      have := Real.log_le_log (Real.exp_pos 2) hW_exp2; rwa [Real.log_exp] at this
    have hsumW : ∑ p ∈ primesW n, (1 : ℝ) / p ≤ 2 * Real.log (paramW n) := by
      have h1n : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      linarith [Real.log_le_log (Real.log_pos h1n) hlognW]
    have hlogW_sq : Real.log (paramW n) ^ 2 ≤ 4 * paramW n := by
      have hsq : Real.log (paramW n) ^ 2 ≤ (2 * (paramW n) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (log_le_two_sqrt hW_pos) 2
      have hrw : (2 * (paramW n) ^ (1 / 2 : ℝ)) ^ 2 = 4 * paramW n := by
        rw [mul_pow, ← Real.rpow_natCast ((paramW n) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hW_pos.le]
        norm_num
      linarith
    have hcoeff : (Real.log (paramW n) + 2) * (∑ p ∈ primesW n, (1 : ℝ) / p) ≤ 16 * paramW n := by
      have hsum_nn : 0 ≤ ∑ p ∈ primesW n, (1 : ℝ) / p := sum_nonneg fun _ _ ↦ by positivity
      calc (Real.log (paramW n) + 2) * (∑ p ∈ primesW n, (1 : ℝ) / p)
          ≤ (2 * Real.log (paramW n)) * (2 * Real.log (paramW n)) :=
            mul_le_mul (by linarith) hsumW hsum_nn (by linarith)
        _ = 4 * Real.log (paramW n) ^ 2 := by ring
        _ ≤ 4 * (4 * paramW n) := mul_le_mul_of_nonneg_left hlogW_sq (by norm_num)
        _ = 16 * paramW n := by ring
    calc (Real.log (paramW n) + 2) * (∑ p ∈ primesW n, (1 : ℝ) / p) * (paramAlpha n) ^ (1 / 2 : ℝ)
        ≤ (16 * paramW n) * (paramAlpha n) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff ha12_nn
      _ = 16 * (paramW n * (paramAlpha n) ^ (1 / 6 : ℝ)) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
          rw [ha_split_half]; ring
      _ ≤ 16 * (1 / 64 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_cancel (by norm_num)) ha13_nn
      _ = (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by ring
  have h6 : 2 * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log ((n : ℝ) ^ 2 + 1) ≤
      (paramAlpha n) ^ (1 / 3 : ℝ) := by
    have hlogn21 : Real.log ((n : ℝ) ^ 2 + 1) ≤ 3 * Real.log (n : ℝ) := by
      have h4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have h := Real.log_le_log (by positivity) (by nlinarith : (n : ℝ) ^ 2 + 1 ≤ (n : ℝ) ^ 3)
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    calc 2 * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log ((n : ℝ) ^ 2 + 1)
        ≤ 2 * (paramAlpha n) ^ (1 / 2 : ℝ) * (3 * paramW n) :=
          mul_le_mul_of_nonneg_left (hlogn21.trans (by linarith)) (by positivity)
      _ = 6 * (paramW n * (paramAlpha n) ^ (1 / 6 : ℝ)) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
          rw [ha_split_half]; ring
      _ ≤ 6 * (1 / 64 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_cancel (by norm_num)) ha13_nn
      _ ≤ (paramAlpha n) ^ (1 / 3 : ℝ) := by nlinarith [ha13_nn]
  have h7 : 2 * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ (paramAlpha n) ^ (1 / 3 : ℝ) :=
    calc 2 * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)
        ≤ 2 * (paramAlpha n) ^ (1 / 2 : ℝ) * paramW n :=
          mul_le_mul_of_nonneg_left hlognW (by positivity)
      _ = 2 * (paramW n * (paramAlpha n) ^ (1 / 6 : ℝ)) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
          rw [ha_split_half]; ring
      _ ≤ 2 * (1 / 64 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_cancel (by norm_num)) ha13_nn
      _ ≤ (paramAlpha n) ^ (1 / 3 : ℝ) := by nlinarith [ha13_nn]
  have h9 : 8 * (paramAlpha n) ^ (1 / 3 : ℝ) ≤ 1 / paramW n := by
    have h6_le_8 : (paramW n)⁻¹ ^ 8 ≤ (paramW n)⁻¹ ^ 6 :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hW_ge1) (by omega)
    have hcubed : ((paramAlpha n) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ ((paramW n)⁻¹ ^ 2) ^ (3 : ℕ) := by
      rw [rpow_one_third_cube (paramAlpha_pos n).le]
      calc paramAlpha n ≤ (paramW n)⁻¹ ^ 8 := haW
        _ ≤ (paramW n)⁻¹ ^ 6 := h6_le_8
        _ = ((paramW n)⁻¹ ^ 2) ^ 3 := by ring
    have ha13_le : (paramAlpha n) ^ (1 / 3 : ℝ) ≤ (paramW n)⁻¹ ^ 2 := by
      by_contra hlt; push Not at hlt
      linarith [pow_lt_pow_left₀ hlt (by positivity) (by omega : 3 ≠ 0)]
    have hW_ge8 : (8 : ℝ) ≤ paramW n := by
      have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 64) hW13 3
      rw [rpow_one_third_cube hW_pos.le] at h1; linarith
    have h8W : 8 * (paramW n)⁻¹ ^ 2 ≤ 1 / paramW n := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos hW_pos) hW_pos]; nlinarith
    linarith
  exact ⟨h2, h3, h4, h6, h7, h9⟩

private lemma eventually_polylog_budgets :
    ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) ^ (1 / 4 : ℝ) * Real.log (3 * ((n : ℝ) + 1)) ≤
        (1 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) ∧
      ((n : ℝ) ^ (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1) ≤
        (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) ∧
      (((primesW n).card : ℝ) * (2 * Real.log (n : ℝ) + 4) ≤
        (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := by
  have hn18_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_rpow_le_alpha_one_third, eventually_paramW_pow_paramK_le,
    tendsto_paramK.eventually (eventually_ge_atTop 1),
    hn18_tend.eventually (eventually_ge_atTop (100 : ℝ)), eventually_ge_atTop 4]
    with n haLb hWpow hk1 hn18 hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hn_alpha_lb : (n : ℝ) ^ (7 / 8 : ℝ) ≤ (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
    calc (n : ℝ) ^ (7 / 8 : ℝ) = (n : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
          nth_rw 2 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left haLb hn_pos.le
  have hsplit78 : (n : ℝ) ^ (7 / 8 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have h1 : (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (3 * ((n : ℝ) + 1)) ≤
      (1 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
    have hlog3n1 : Real.log (3 * ((n : ℝ) + 1)) ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hle := Real.log_le_log (by positivity) (by linarith : 3 * ((n : ℝ) + 1) ≤ 4 * (n : ℝ))
      have h2 := log_le_two_sqrt (by positivity : 0 < 4 * (n : ℝ))
      have h4_eq : (4 * (n : ℝ)) ^ (1 / 2 : ℝ) = 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hn_pos.le,
          show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num]
      linarith
    have hmul : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hp : (n : ℝ) ^ (1 / 4 : ℝ) * (4 * (n : ℝ) ^ (1 / 2 : ℝ)) ≤
        (1 / 4 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) := by
      rw [show (n : ℝ) ^ (1 / 4 : ℝ) * (4 * (n : ℝ) ^ (1 / 2 : ℝ)) =
        4 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) by ring, hmul, hsplit78]
      nlinarith [Real.rpow_pos_of_pos hn_pos (3 / 4 : ℝ)]
    calc (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (3 * ((n : ℝ) + 1))
        ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (4 * (n : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog3n1 (by positivity)
      _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) := hp
      _ ≤ (1 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn_alpha_lb (by norm_num)
  have h5 : (n : ℝ) ^ (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1) ≤
      (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
    have hlogn1 : Real.log ((n : ℝ) + 1) ≤ 6 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1a := Real.log_le_log (by positivity) (by linarith [hn1] : (n : ℝ) + 1 ≤ 2 * (n : ℝ))
      have h2a : Real.log (2 * (n : ℝ)) = 2 * Real.log ((2 * (n : ℝ)) ^ (1 / 2 : ℝ)) := by
        rw [Real.log_rpow (by positivity)]; ring
      have h3a := log_le_two_sqrt (by positivity : 0 < (2 * (n : ℝ)) ^ (1 / 2 : ℝ))
      have h4a : ((2 * (n : ℝ)) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) ≤
          (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num,
          Real.mul_rpow (by norm_num) hn_pos.le]
        have h214 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 / 2 := by
          rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 4),
            ← Real.rpow_mul (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right h214 (Real.rpow_pos_of_pos hn_pos _).le
      linarith
    have hmul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hp : (n : ℝ) ^ (1 / 2 : ℝ) * (6 * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (7 / 8 : ℝ) := by
      rw [show (n : ℝ) ^ (1 / 2 : ℝ) * (6 * (n : ℝ) ^ (1 / 4 : ℝ)) =
        6 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) by ring, hmul, hsplit78]
      nlinarith [Real.rpow_pos_of_pos hn_pos (3 / 4 : ℝ)]
    exact (mul_le_mul_of_nonneg_left hlogn1 (by positivity)).trans (hp.trans hn_alpha_lb)
  have h8 : ((primesW n).card : ℝ) * (2 * Real.log (n : ℝ) + 4) ≤
      (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
    have hW18 : paramW n ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
      (((by linarith [paramW_pos n] : paramW n ≤ 2 * paramW n).trans_eq (pow_one _).symm).trans
        (pow_le_pow_right₀ (by linarith [one_le_paramW n]) (by omega))).trans hWpow
    have hcard_le : ((primesW n).card : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
      (card_primesW_le n).trans hW18
    have hlog_le : 2 * Real.log (n : ℝ) + 4 ≤ 8 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hlog := log_le_two_sqrt hn_pos
      have hsqrt1 : 1 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
      linarith
    have hmul : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (5 / 8 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hsplit58 : (n : ℝ) ^ (7 / 8 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (5 / 8 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hn14 : (8 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hsq : ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)), ← Real.rpow_mul hn_pos.le]; norm_num
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hn18 2]
    have hp : (n : ℝ) ^ (1 / 8 : ℝ) * (8 * (n : ℝ) ^ (1 / 2 : ℝ)) ≤ (n : ℝ) ^ (7 / 8 : ℝ) := by
      rw [show (n : ℝ) ^ (1 / 8 : ℝ) * (8 * (n : ℝ) ^ (1 / 2 : ℝ)) =
        8 * ((n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) by ring, hmul, hsplit58]
      exact mul_le_mul_of_nonneg_right hn14 (by positivity)
    exact (mul_le_mul hcard_le hlog_le (by positivity) (by positivity)).trans
      (hp.trans hn_alpha_lb)
  exact ⟨h1, h5, h8⟩

/-! ### Stirling Product Bound over Small Buckets -/

private lemma card_classA_factorial_le_of_approx {n : ℕ} {c : ℝ} (hc : 0 < c) (hn1 : 1 ≤ n)
    (hW2 : 2 ≤ paramW n) (ha_half : paramAlpha n ≤ 1 / 2)
    (hW_prod : (paramW n) ^ paramK n * Real.log (paramW n) ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    (hprodW : c / Real.log (paramW n) ≤ ∏ p ∈ primesW n, (1 - (1 : ℝ) / p))
    (hn34 : 2 / c ≤ (n : ℝ) ^ (3 / 4 : ℝ))
    (hA_approx : ∀ S ∈ (primesW n).powerset, S.card < paramK n →
      |((classA n S).card : ℝ) - (n : ℝ) * expectedWeightA n S| ≤
        (paramAlpha n) ^ 2 * ((n : ℝ) * expectedWeightA n S))
    {S : Finset ℕ} (hS : S ∈ (primesW n).powerset.filter (fun S ↦ S.card < paramK n)) :
    ((classA n S).card.factorial : ℝ) ≤
      (3 * ((n : ℝ) + 1)) *
        ((1 + (paramAlpha n) ^ 2) ^ (2 * ((n : ℝ) * expectedWeightA n S)) *
         ((n : ℝ) ^ ((paramAlpha n) ^ 2 * ((n : ℝ) * expectedWeightA n S)) *
         ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ ((n : ℝ) * expectedWeightA n S))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hSsub : S ⊆ primesW n := mem_powerset.mp (mem_filter.mp hS).1
  have hScard : S.card < paramK n := (mem_filter.mp hS).2
  have hw_pos : 0 < expectedWeightA n S := expectedWeightA_pos hSsub
  have hw_le1 : expectedWeightA n S ≤ 1 := by
    rw [expectedWeightA_eq_primeClassWeight]
    exact primeClassWeight_le_one (fun _ hp ↦ (mem_primesW.mp hp).1.one_lt) hSsub
  have hprod_S : ((paramW n) ^ paramK n)⁻¹ ≤ ∏ p ∈ S, (1 : ℝ) / p := by
    have hle : ∏ p ∈ S, (p : ℝ) ≤ (paramW n) ^ paramK n :=
      ((prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun p hp ↦
        (mem_primesW.mp (hSsub hp)).2).trans_eq (prod_const _)).trans
        (pow_le_pow_right₀ (one_le_paramW n) hScard.le)
    have hpos : 0 < ∏ p ∈ S, (p : ℝ) :=
      prod_pos fun p hp ↦ Nat.cast_pos.mpr (mem_primesW.mp (hSsub hp)).1.pos
    exact (inv_anti₀ hpos hle).trans_eq (by
      rw [← prod_inv_distrib]; exact prod_congr rfl fun _ _ ↦ (one_div _).symm)
  have hprod_sdiff : c / Real.log (paramW n) ≤ ∏ p ∈ primesW n \ S, (1 - (1 : ℝ) / p) := by
    refine hprodW.trans ?_
    rw [show ∏ p ∈ primesW n, (1 - (1 : ℝ) / p) =
        (∏ p ∈ primesW n \ S, (1 - (1 : ℝ) / p)) * (∏ p ∈ S, (1 - (1 : ℝ) / p)) by
      rw [← prod_union disjoint_sdiff_self_left, sdiff_union_of_subset hSsub]]
    have hnn : 0 ≤ ∏ p ∈ primesW n \ S, (1 - (1 : ℝ) / p) := prod_nonneg fun p hp ↦ by
      have h2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (mem_primesW.mp (Finset.mem_sdiff.mp hp).1).1.two_le
      linarith [(div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith : (1 : ℝ) ≤ p)]
    have hle1 : ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ 1 :=
      (prod_le_prod₀ (fun p hp ↦ by
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesW.mp (hSsub hp)).1.two_le
        linarith [(div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith : (1 : ℝ) ≤ p)])
        (fun p _ ↦ sub_le_self 1 (by positivity))).trans_eq prod_const_one
    nlinarith
  have hw_lb : c / ((paramW n) ^ paramK n * Real.log (paramW n)) ≤ expectedWeightA n S := by
    rw [expectedWeightA_def]
    have hlogW_pos : 0 < Real.log (paramW n) := Real.log_pos (by linarith)
    refine (le_of_eq ?_).trans (mul_le_mul hprod_S hprod_sdiff (by positivity) (by positivity))
    rw [inv_mul_eq_div, div_div, mul_comm (Real.log (paramW n)) _]
  have hnw_lb : c * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) * expectedWeightA n S := by
    have hden_pos : 0 < (paramW n) ^ paramK n * Real.log (paramW n) :=
      mul_pos (pow_pos (by linarith) _) (Real.log_pos (by linarith))
    have hdiv : c / (n : ℝ) ^ (1 / 4 : ℝ) ≤ expectedWeightA n S :=
      (div_le_div_of_nonneg_left hc.le hden_pos hW_prod).trans hw_lb
    have hsplit : (n : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h14_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    calc c * (n : ℝ) ^ (3 / 4 : ℝ)
        = ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) * (c / (n : ℝ) ^ (1 / 4 : ℝ)) := by
          field_simp [h14_pos.ne']
      _ = (n : ℝ) * (c / (n : ℝ) ^ (1 / 4 : ℝ)) := by rw [← hsplit]
      _ ≤ (n : ℝ) * expectedWeightA n S := mul_le_mul_of_nonneg_left hdiv hn_pos.le
  have happrox := abs_le.mp (hA_approx S (mem_powerset.mpr hSsub) hScard)
  have ha_sq : (paramAlpha n) ^ 2 ≤ 1 / 2 := by
    have hnn := (paramAlpha_pos n).le; nlinarith
  have hcard_ge1 : (1 : ℝ) ≤ ((classA n S).card : ℝ) := by
    have h2 : 1 ≤ (1 / 2 : ℝ) * (c * (n : ℝ) ^ (3 / 4 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hn34 hc.le
      rw [mul_div_cancel₀ _ hc.ne'] at hmul
      linarith
    have h3 : (1 / 2 : ℝ) * ((n : ℝ) * expectedWeightA n S) ≤
        (1 - (paramAlpha n) ^ 2) * ((n : ℝ) * expectedWeightA n S) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hnw_lb (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hcard_le : ((classA n S).card : ℝ) ≤
      (1 + (paramAlpha n) ^ 2) * ((n : ℝ) * expectedWeightA n S) := by linarith
  have hcard_le_n : ((classA n S).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast ((card_le_card (classA_subset_Icc n S)).trans (by simp))
  let x : ℝ := (n : ℝ) * expectedWeightA n S
  let a2 : ℝ := (paramAlpha n) ^ 2
  have hrpow_le : (((classA n S).card : ℝ) / Real.exp 1) ^ (classA n S).card ≤
      ((1 + a2) * x / Real.exp 1) ^ ((1 + a2) * x) := by
    rw [← Real.rpow_natCast]; exact pow_div_exp_rpow_le_of_one_le hcard_ge1 hcard_le
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hx_div_pos : 0 < x / Real.exp 1 := by positivity
  have ha1_pos : 0 < 1 + a2 := by dsimp only [a2]; positivity
  have hexpand : ((1 + a2) * x / Real.exp 1) ^ ((1 + a2) * x) =
      (1 + a2) ^ ((1 + a2) * x) * (x / Real.exp 1) ^ (a2 * x) * (x / Real.exp 1) ^ x := by
    rw [show (1 + a2) * x / Real.exp 1 = (1 + a2) * (x / Real.exp 1) by ring,
      Real.mul_rpow ha1_pos.le hx_div_pos.le,
      show (1 + a2) * x = a2 * x + x by ring, Real.rpow_add hx_div_pos, mul_assoc]
  have hsub1 : (1 + a2) ^ ((1 + a2) * x) ≤ (1 + a2) ^ (2 * x) :=
    Real.rpow_le_rpow_of_exponent_le (by dsimp only [a2]; linarith [sq_nonneg (paramAlpha n)])
      (mul_le_mul_of_nonneg_right (by dsimp only [a2]; linarith) hx_pos.le)
  have hsub2 : (x / Real.exp 1) ^ (a2 * x) ≤ (n : ℝ) ^ (a2 * x) := by
    refine Real.rpow_le_rpow hx_div_pos.le ?_ (by dsimp only [a2]; positivity)
    have h1 : x ≤ (n : ℝ) := by dsimp only [x]; nlinarith
    exact (div_le_self hn_pos.le (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans'
      (div_le_div_of_nonneg_right h1 (Real.exp_pos 1).le)
  refine (factorial_le_three_mul_pow_div_exp (classA n S).card).trans ?_
  calc 3 * (((classA n S).card : ℝ) + 1) *
          (((classA n S).card : ℝ) / Real.exp 1) ^ (classA n S).card
      ≤ (3 * ((n : ℝ) + 1)) *
          (((1 + (paramAlpha n) ^ 2) * ((n : ℝ) * expectedWeightA n S) / Real.exp 1) ^
            ((1 + (paramAlpha n) ^ 2) * ((n : ℝ) * expectedWeightA n S))) :=
        mul_le_mul (by linarith) hrpow_le (by positivity) (by positivity)
    _ ≤ (3 * ((n : ℝ) + 1)) *
          ((1 + (paramAlpha n) ^ 2) ^ (2 * ((n : ℝ) * expectedWeightA n S)) *
           ((n : ℝ) ^ ((paramAlpha n) ^ 2 * ((n : ℝ) * expectedWeightA n S)) *
           ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ ((n : ℝ) * expectedWeightA n S))) := by
        rw [hexpand]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_assoc]
        exact mul_le_mul hsub1 (mul_le_mul_of_nonneg_right hsub2 (by positivity))
          (by positivity) (by positivity)

private lemma prod_tail_expectedWeightA_le {n : ℕ} (hn : 0 < n) (hk : 1 ≤ paramK n)
    (hW : 1 ≤ paramW n) (hlog1 : 1 ≤ Real.log (n : ℝ))
    (htail0 : (∑ p ∈ primesW n, (1 : ℝ) / p) ^ (paramK n) / ((paramK n).factorial : ℝ) ≤
      (paramAlpha n) ^ (1 / 2 : ℝ))
    (htail1 : (∑ p ∈ primesW n, (1 : ℝ) / p) ^ (paramK n - 1) / ((paramK n - 1).factorial : ℝ) ≤
      (paramAlpha n) ^ (1 / 2 : ℝ))
    (hbud : (Real.log (paramW n) + 2) * (∑ p ∈ primesW n, (1 : ℝ) / p) *
        (paramAlpha n) ^ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) :
    ∏ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
        ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ (-((n : ℝ) * expectedWeightA n S)) ≤
      Real.exp ((1 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_eq : ∀ S ∈ (primesW n).powerset.filter (fun S ↦ ¬ S.card < paramK n),
      ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ (-((n : ℝ) * expectedWeightA n S)) =
        Real.exp (-((n : ℝ) * expectedWeightA n S *
          Real.log ((n : ℝ) * expectedWeightA n S / Real.exp 1))) := fun S hS ↦ by
    have hw := expectedWeightA_pos (mem_powerset.mp (mem_filter.mp hS).1)
    rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
  rw [prod_congr rfl hlog_eq, ← Real.exp_sum, Real.exp_le_exp]
  have hterm_le : ∀ S ∈ (primesW n).powerset.filter (fun S ↦ ¬ S.card < paramK n),
      -((n : ℝ) * expectedWeightA n S *
        Real.log ((n : ℝ) * expectedWeightA n S / Real.exp 1)) ≤
        (n : ℝ) * -(expectedWeightA n S * Real.log (expectedWeightA n S)) := fun S hS ↦ by
    have hw := expectedWeightA_pos (mem_powerset.mp (mem_filter.mp hS).1)
    rw [Real.log_div (by positivity) (Real.exp_pos 1).ne',
      Real.log_mul hn_pos.ne' hw.ne', Real.log_exp]
    have hnn : 0 ≤ (n : ℝ) * expectedWeightA n S * (Real.log (n : ℝ) - 1) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hsum_neg := sum_expectedWeightA_ge_mul_neg_log_le hk hW htail0 htail1
  calc ∑ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
          -((n : ℝ) * expectedWeightA n S *
            Real.log ((n : ℝ) * expectedWeightA n S / Real.exp 1))
      ≤ ∑ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
          (n : ℝ) * -(expectedWeightA n S * Real.log (expectedWeightA n S)) :=
        sum_le_sum hterm_le
    _ = (n : ℝ) * ∑ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
          -(expectedWeightA n S * Real.log (expectedWeightA n S)) := (mul_sum _ _ _).symm
    _ ≤ (n : ℝ) * ((Real.log (paramW n) + 2) * (∑ p ∈ primesW n, (1 : ℝ) / p) *
          (paramAlpha n) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hsum_neg hn_pos.le
    _ ≤ (n : ℝ) * ((1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hbud hn_pos.le
    _ = (1 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by ring

private lemma prod_coprime_base_nonneg (n : ℕ) :
    0 ≤ ((n : ℝ) / Real.exp 1) ^ n *
      (∏ p ∈ primesW n,
        ((1 - 1 / (p : ℝ)) ^ (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (1 / (p : ℝ)))) ^ n := by
  refine mul_nonneg (by positivity) (pow_nonneg (prod_nonneg fun p hp ↦ ?_) _)
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesW.mp hp).1.two_le
  have h1p : 0 ≤ 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2; linarith
  exact mul_nonneg (Real.rpow_nonneg h1p _) (Real.rpow_nonneg (by positivity) _)

private lemma prod_scaled_expectedWeightA_lt_le {n : ℕ} (hn1 : 0 < n) (hk1 : 1 ≤ paramK n)
    (hlog1 : 1 ≤ Real.log (n : ℝ))
    (htail0 : (∑ p ∈ primesW n, (1 : ℝ) / p) ^ (paramK n) / ((paramK n).factorial : ℝ) ≤
      (paramAlpha n) ^ (1 / 2 : ℝ))
    (htail1 : (∑ p ∈ primesW n, (1 : ℝ) / p) ^ (paramK n - 1) / ((paramK n - 1).factorial : ℝ) ≤
      (paramAlpha n) ^ (1 / 2 : ℝ))
    (hbud4 : (Real.log (paramW n) + 2) * (∑ p ∈ primesW n, (1 : ℝ) / p) *
        (paramAlpha n) ^ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) :
    ∏ S ∈ (primesW n).powerset with S.card < paramK n,
        ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ ((n : ℝ) * expectedWeightA n S) ≤
      Real.exp ((1 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
        ((n : ℝ) / Real.exp 1) ^ n *
        (∏ p ∈ primesW n,
          ((1 - 1 / (p : ℝ)) ^ (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (1 / (p : ℝ)))) ^ n := by
  have hsplit := prod_filter_mul_prod_filter_not (primesW n).powerset (fun S ↦ S.card < paramK n)
    (fun S ↦ ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ ((n : ℝ) * expectedWeightA n S))
  have hge_pos : 0 < ∏ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
      ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ ((n : ℝ) * expectedWeightA n S) :=
    prod_pos fun S hS ↦ by
      have hw := expectedWeightA_pos (mem_powerset.mp (mem_filter.mp hS).1)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      exact Real.rpow_pos_of_pos (by positivity) _
  have hrec : (∏ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
        ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ ((n : ℝ) * expectedWeightA n S))⁻¹ =
      ∏ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
        ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ (-((n : ℝ) * expectedWeightA n S)) := by
    rw [← prod_inv_distrib]
    refine prod_congr rfl fun S hS ↦ ?_
    have hw := expectedWeightA_pos (mem_powerset.mp (mem_filter.mp hS).1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact (Real.rpow_neg (by positivity) _).symm
  have hinv_eq : ∏ S ∈ (primesW n).powerset with S.card < paramK n,
        ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ ((n : ℝ) * expectedWeightA n S) =
      (∏ S ∈ (primesW n).powerset with ¬ S.card < paramK n,
        ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ (-((n : ℝ) * expectedWeightA n S))) *
      ∏ S ∈ (primesW n).powerset,
        ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ ((n : ℝ) * expectedWeightA n S) := by
    rw [← hrec, ← hsplit, mul_comm (∏ S ∈ (primesW n).powerset with S.card < paramK n, _),
      ← mul_assoc, inv_mul_cancel₀ hge_pos.ne', one_mul]
  have htail_ge := prod_tail_expectedWeightA_le hn1 hk1 (one_le_paramW n) hlog1 htail0 htail1 hbud4
  rw [hinv_eq, prod_expectedWeightA_scaled_rpow hn1, mul_assoc]
  exact mul_le_mul_of_nonneg_right htail_ge (prod_coprime_base_nonneg n)

private lemma prod_factorial_combine_factors {n : ℕ} (hn1 : 0 < n) (hk1 : 1 ≤ paramK n)
    (hlog1 : 1 ≤ Real.log (n : ℝ))
    (hP_lt : (((primesW n).powerset.filter (fun S ↦ S.card < paramK n)).card : ℝ) ≤
      (n : ℝ) ^ (1 / 4 : ℝ))
    (htail0 : (∑ p ∈ primesW n, (1 : ℝ) / p) ^ (paramK n) / ((paramK n).factorial : ℝ) ≤
      (paramAlpha n) ^ (1 / 2 : ℝ))
    (htail1 : (∑ p ∈ primesW n, (1 : ℝ) / p) ^ (paramK n - 1) / ((paramK n - 1).factorial : ℝ) ≤
      (paramAlpha n) ^ (1 / 2 : ℝ))
    (hbud1 : (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (3 * ((n : ℝ) + 1)) ≤
      (1 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ))
    (hbud2 : 2 * (paramAlpha n) ^ 2 ≤ (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ))
    (hbud3 : (paramAlpha n) ^ 2 * Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ))
    (hbud4 : (Real.log (paramW n) + 2) * (∑ p ∈ primesW n, (1 : ℝ) / p) *
        (paramAlpha n) ^ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) :
    (∏ _S ∈ (primesW n).powerset with _S.card < paramK n, (3 * ((n : ℝ) + 1))) *
      ((∏ S ∈ (primesW n).powerset with S.card < paramK n,
          (1 + (paramAlpha n) ^ 2) ^ (2 * ((n : ℝ) * expectedWeightA n S))) *
        ((∏ S ∈ (primesW n).powerset with S.card < paramK n,
            (n : ℝ) ^ ((paramAlpha n) ^ 2 * ((n : ℝ) * expectedWeightA n S))) *
          ∏ S ∈ (primesW n).powerset with S.card < paramK n,
            ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ ((n : ℝ) * expectedWeightA n S))) ≤
      Real.exp (2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
        (∏ p ∈ primesW n,
          ((1 - 1 / (p : ℝ)) ^ (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (1 / (p : ℝ)))) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hsum_w_le : ∑ S ∈ (primesW n).powerset with S.card < paramK n, expectedWeightA n S ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S hS _ ↦
      expectedWeightA_nonneg (mem_powerset.mp hS)).trans_eq (sum_expectedWeightA n)
  let E14 : ℝ := Real.exp ((1 / 4 : ℝ) * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ))
  have hf1 : ∏ _S ∈ (primesW n).powerset with _S.card < paramK n, (3 * ((n : ℝ) + 1)) ≤ E14 := by
    have h3n_ge1 : (1 : ℝ) ≤ 3 * ((n : ℝ) + 1) := by linarith
    calc ∏ _S ∈ (primesW n).powerset with _S.card < paramK n, (3 * ((n : ℝ) + 1))
        = (3 * ((n : ℝ) + 1)) ^ ((primesW n).powerset.filter (fun S ↦ S.card < paramK n)).card :=
          prod_const _
      _ = (3 * ((n : ℝ) + 1)) ^
            (((primesW n).powerset.filter (fun S ↦ S.card < paramK n)).card : ℝ) :=
          (Real.rpow_natCast _ _).symm
      _ ≤ (3 * ((n : ℝ) + 1)) ^ ((n : ℝ) ^ (1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h3n_ge1 hP_lt
      _ = Real.exp ((n : ℝ) ^ (1 / 4 : ℝ) * Real.log (3 * ((n : ℝ) + 1))) := by
          rw [Real.rpow_def_of_pos (by positivity), mul_comm]
      _ ≤ E14 := Real.exp_le_exp.mpr hbud1
  have hf2 : ∏ S ∈ (primesW n).powerset with S.card < paramK n,
        (1 + (paramAlpha n) ^ 2) ^ (2 * ((n : ℝ) * expectedWeightA n S)) ≤ E14 := by
    have ha1_ge1 : 1 ≤ 1 + (paramAlpha n) ^ 2 := by linarith [sq_nonneg (paramAlpha n)]
    have hexp_eq : ∑ S ∈ (primesW n).powerset with S.card < paramK n,
          2 * ((n : ℝ) * expectedWeightA n S) =
        2 * (n : ℝ) * ∑ S ∈ (primesW n).powerset with S.card < paramK n, expectedWeightA n S := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    have hsum_bd : 2 * (n : ℝ) * ∑ S ∈ (primesW n).powerset with S.card < paramK n,
        expectedWeightA n S ≤ 2 * (n : ℝ) := by nlinarith
    calc ∏ S ∈ (primesW n).powerset with S.card < paramK n,
            (1 + (paramAlpha n) ^ 2) ^ (2 * ((n : ℝ) * expectedWeightA n S))
        = (1 + (paramAlpha n) ^ 2) ^ (∑ S ∈ (primesW n).powerset with S.card < paramK n,
            2 * ((n : ℝ) * expectedWeightA n S)) :=
          (Real.rpow_sum_of_pos (by positivity) _ _).symm
      _ ≤ (1 + (paramAlpha n) ^ 2) ^ (2 * (n : ℝ)) := by
          rw [hexp_eq]; exact Real.rpow_le_rpow_of_exponent_le ha1_ge1 hsum_bd
      _ ≤ (Real.exp ((paramAlpha n) ^ 2)) ^ (2 * (n : ℝ)) :=
          Real.rpow_le_rpow (by positivity)
            (by linarith [Real.add_one_le_exp ((paramAlpha n) ^ 2)]) (by positivity)
      _ = Real.exp (2 * (n : ℝ) * (paramAlpha n) ^ 2) := by
          rw [← Real.exp_mul]; congr 1; ring
      _ ≤ E14 := Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_left hbud2 hn_pos.le; linarith)
  have hf3 : ∏ S ∈ (primesW n).powerset with S.card < paramK n,
        (n : ℝ) ^ ((paramAlpha n) ^ 2 * ((n : ℝ) * expectedWeightA n S)) ≤ E14 := by
    have hexp_eq : ∑ S ∈ (primesW n).powerset with S.card < paramK n,
          (paramAlpha n) ^ 2 * ((n : ℝ) * expectedWeightA n S) =
        (n : ℝ) * (paramAlpha n) ^ 2 *
          ∑ S ∈ (primesW n).powerset with S.card < paramK n, expectedWeightA n S := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    have hsum_bd : (n : ℝ) * (paramAlpha n) ^ 2 *
        ∑ S ∈ (primesW n).powerset with S.card < paramK n, expectedWeightA n S ≤
        (n : ℝ) * (paramAlpha n) ^ 2 := by
      have hnn : 0 ≤ (n : ℝ) * (paramAlpha n) ^ 2 := by positivity
      nlinarith
    calc ∏ S ∈ (primesW n).powerset with S.card < paramK n,
            (n : ℝ) ^ ((paramAlpha n) ^ 2 * ((n : ℝ) * expectedWeightA n S))
        = (n : ℝ) ^ (∑ S ∈ (primesW n).powerset with S.card < paramK n,
            (paramAlpha n) ^ 2 * ((n : ℝ) * expectedWeightA n S)) :=
          (Real.rpow_sum_of_pos hn_pos _ _).symm
      _ ≤ (n : ℝ) ^ ((n : ℝ) * (paramAlpha n) ^ 2) := by
          rw [hexp_eq]; exact Real.rpow_le_rpow_of_exponent_le hn1R hsum_bd
      _ = Real.exp ((n : ℝ) * ((paramAlpha n) ^ 2 * Real.log (n : ℝ))) := by
          rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
      _ ≤ E14 := Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_left hbud3 hn_pos.le; linarith)
  have hf4 := prod_scaled_expectedWeightA_lt_le hn1 hk1 hlog1 htail0 htail1 hbud4
  have hexp4 : E14 * (E14 * (E14 * E14)) ≤
      Real.exp (2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := by
    dsimp only [E14]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have ha13 : 0 ≤ (paramAlpha n) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (paramAlpha_pos n).le _
    nlinarith
  have h14_pos : 0 ≤ E14 := (Real.exp_pos _).le
  have hf4_nn : 0 ≤ ∏ S ∈ (primesW n).powerset with S.card < paramK n,
      ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ ((n : ℝ) * expectedWeightA n S) :=
    prod_nonneg fun S hS ↦ by
      have hw := expectedWeightA_pos (mem_powerset.mp (mem_filter.mp hS).1)
      exact Real.rpow_nonneg (by positivity) _
  have hf34_nn : 0 ≤ (∏ S ∈ (primesW n).powerset with S.card < paramK n,
        (n : ℝ) ^ ((paramAlpha n) ^ 2 * ((n : ℝ) * expectedWeightA n S))) *
      ∏ S ∈ (primesW n).powerset with S.card < paramK n,
        ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ ((n : ℝ) * expectedWeightA n S) :=
    mul_nonneg (prod_nonneg fun _ _ ↦ Real.rpow_nonneg hn_pos.le _) hf4_nn
  have hf234_nn : 0 ≤ (∏ S ∈ (primesW n).powerset with S.card < paramK n,
        (1 + (paramAlpha n) ^ 2) ^ (2 * ((n : ℝ) * expectedWeightA n S))) *
      ((∏ S ∈ (primesW n).powerset with S.card < paramK n,
          (n : ℝ) ^ ((paramAlpha n) ^ 2 * ((n : ℝ) * expectedWeightA n S))) *
        ∏ S ∈ (primesW n).powerset with S.card < paramK n,
          ((n : ℝ) * expectedWeightA n S / Real.exp 1) ^ ((n : ℝ) * expectedWeightA n S)) :=
    mul_nonneg (prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _) hf34_nn
  have hmul34 := mul_le_mul hf3 hf4 hf4_nn (by positivity)
  have hmul234 := mul_le_mul hf2 hmul34 hf34_nn h14_pos
  refine (mul_le_mul hf1 hmul234 hf234_nn h14_pos).trans ?_
  calc E14 * (E14 * (E14 * (E14 * ((n : ℝ) / Real.exp 1) ^ n *
          (∏ p ∈ primesW n,
            ((1 - 1 / (p : ℝ)) ^ (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (1 / (p : ℝ)))) ^ n)))
      = (E14 * (E14 * (E14 * E14))) * (((n : ℝ) / Real.exp 1) ^ n *
          (∏ p ∈ primesW n,
            ((1 - 1 / (p : ℝ)) ^ (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (1 / (p : ℝ)))) ^ n) := by
        ring
    _ ≤ Real.exp (2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
          (∏ p ∈ primesW n,
            ((1 - 1 / (p : ℝ)) ^ (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (1 / (p : ℝ)))) ^ n :=
        (mul_le_mul_of_nonneg_right hexp4 (prod_coprime_base_nonneg n)).trans_eq (by ring)

/-- Stirling upper bound on the product of factorials over divisibility classes $A_S$ with
$|S| < k(n)$ (lines 278–283 of Sah–Sawhney). -/
theorem eventually_prod_card_classA_factorial_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∏ S ∈ (primesW n).powerset with S.card < paramK n, ((classA n S).card.factorial : ℝ) ≤
        Real.exp (2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
          ((n : ℝ) / Real.exp 1) ^ n *
          (∏ p ∈ primesW n,
            ((1 - 1 / (p : ℝ)) ^ (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (1 / (p : ℝ)))) ^ n := by
  obtain ⟨c, hc, hprod_lb⟩ := eventually_prod_one_sub_inv_prime_ge
  have hn34_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
  have hlog_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_card_classA_approx, eventually_card_powerset_lt_k_le_rpow,
    eventually_paramW_pow_paramK_le, tendsto_paramW.eventually hprod_lb,
    eventually_pow_div_factorial_le_alpha_half, eventually_alpha_one_sixth_budgets,
    eventually_polylog_budgets, tendsto_paramK.eventually (eventually_ge_atTop 1),
    tendsto_paramW.eventually (eventually_ge_atTop (2 : ℝ)),
    tendsto_paramAlpha.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hn34_tend.eventually (eventually_ge_atTop (2 / c)),
    hlog_tend.eventually (eventually_ge_atTop (1 : ℝ)), eventually_ge_atTop 1]
    with n hA_approx hP_lt hWpow hprodW htail haBud hpBud hk1 hW2 ha_half hn34 hlog1 hn1
  obtain ⟨hbud2, hbud3, hbud4, _, _, _⟩ := haBud
  obtain ⟨hbud1, _, _⟩ := hpBud
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hW_pos : 0 < paramW n := paramW_pos n
  have hlogW_pos : 0 < Real.log (paramW n) := Real.log_pos (by linarith)
  have hW_prod_le : (paramW n) ^ paramK n * Real.log (paramW n) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hWk : (paramW n) ^ paramK n ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
      ((pow_le_pow_left₀ hW_pos.le (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (by omega))).trans hWpow
    have hlogW_le : Real.log (paramW n) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
      (Real.log_le_sub_one_of_pos hW_pos).trans (by linarith) |>.trans
        (((by linarith : paramW n ≤ 2 * paramW n).trans_eq (pow_one _).symm).trans
          ((pow_le_pow_right₀ (by linarith) (by omega)).trans hWpow))
    calc (paramW n) ^ paramK n * Real.log (paramW n)
        ≤ (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) :=
          mul_le_mul hWk hlogW_le hlogW_pos.le (by positivity)
      _ = (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hprodW' : c / Real.log (paramW n) ≤ ∏ p ∈ primesW n, (1 - (1 : ℝ) / p) := by
    simpa [primesW_def] using hprodW
  have hprod_le := prod_le_prod₀ (fun _ _ ↦ by positivity) fun S hS ↦
    card_classA_factorial_le_of_approx hc hn1 hW2 ha_half hW_prod_le hprodW' hn34 hA_approx hS
  rw [prod_mul_distrib] at hprod_le
  conv at hprod_le =>
    rhs
    arg 2
    rw [prod_mul_distrib]
    arg 2
    rw [prod_mul_distrib]
  exact hprod_le.trans (prod_factorial_combine_factors hn1 hk1 hlog1 hP_lt htail.1 htail.2
    hbud1 hbud2 hbud3 hbud4)

/-! ### Full Upper Bound for `coprimePermCount` -/

private lemma card_image_permProfile_eventually_le :
    ∀ᶠ n : ℕ in atTop,
      ((let _dec : DecidableEq (Finset ℕ → Finset ℕ → ℕ) := Classical.decEq _;
        (Finset.univ.image (permProfile n)).card : ℕ) : ℝ) ≤
        Real.exp (2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := by
  filter_upwards [eventually_card_powerset_lt_k_le_rpow, eventually_card_classAGe_le,
    eventually_alpha_one_sixth_budgets, eventually_polylog_budgets, eventually_ge_atTop 1]
    with n hP_lt hAGe haBud hpBud hn1
  obtain ⟨_, _, _, hbud6, _, _⟩ := haBud
  obtain ⟨_, hbud5, _⟩ := hpBud
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have himgR : ((let _dec : DecidableEq (Finset ℕ → Finset ℕ → ℕ) := Classical.decEq _;
        (Finset.univ.image (permProfile n)).card : ℕ) : ℝ) ≤
      ((n : ℝ) + 1) ^ (((primesW n).powerset.filter (fun S ↦ S.card < paramK n)).card ^ 2) *
        ((n : ℝ) ^ 2 + 1) ^ (2 * (classAGe n).card) := by
    exact_mod_cast card_image_permProfile_le n
  let m1 : ℕ := ((primesW n).powerset.filter (fun S ↦ S.card < paramK n)).card ^ 2
  have ht1 : ((n : ℝ) + 1) ^ m1 ≤ Real.exp ((n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := by
    have hcard_sq : (m1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp only [m1]; push_cast
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hP_lt 2).trans_eq ?_
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hn_pos.le]; norm_num
    rw [← Real.rpow_natCast]
    calc ((n : ℝ) + 1) ^ (m1 : ℝ)
        ≤ ((n : ℝ) + 1) ^ ((n : ℝ) ^ (1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le
            (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]) hcard_sq
      _ = Real.exp ((n : ℝ) ^ (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1)) := by
          rw [Real.rpow_def_of_pos (by positivity), mul_comm]
      _ ≤ Real.exp ((n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := Real.exp_le_exp.mpr hbud5
  have ht2 : ((n : ℝ) ^ 2 + 1) ^ (2 * (classAGe n).card) ≤
      Real.exp ((n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast]
    calc ((n : ℝ) ^ 2 + 1) ^ ((2 * (classAGe n).card : ℕ) : ℝ)
        ≤ ((n : ℝ) ^ 2 + 1) ^ (2 * (n : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ)) := by
          push_cast
          exact Real.rpow_le_rpow_of_exponent_le
            (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]) (by nlinarith)
      _ = Real.exp ((n : ℝ) * (2 * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log ((n : ℝ) ^ 2 + 1))) :=
          by rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
      _ ≤ Real.exp ((n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbud6 hn_pos.le)
  refine himgR.trans ((mul_le_mul ht1 ht2 (by positivity) (by positivity)).trans_eq ?_)
  rw [← Real.exp_add]; congr 1; ring

private lemma card_filter_permProfile_eventually_le :
    ∀ᶠ n : ℕ in atTop, ∀ σ : Equiv.Perm (Finset.Icc 1 n), IsCoprimePerm σ →
      ((let _decp : DecidablePred (fun τ : Equiv.Perm (Finset.Icc 1 n) ↦
          permProfile n τ = permProfile n σ) := Classical.decPred _;
        (Finset.univ.filter (fun τ : Equiv.Perm (Finset.Icc 1 n) ↦
          permProfile n τ = permProfile n σ)).card : ℕ) : ℝ) ≤
        Real.exp (6 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
          ((n : ℝ) / Real.exp 1) ^ n * (∏ p ∈ primesW n, coprimeConstFactor p) ^ n := by
  filter_upwards [eventually_prod_card_classA_factorial_le, eventually_card_classAGe_le,
    eventually_alpha_one_sixth_budgets, eventually_polylog_budgets, eventually_ge_atTop 1]
    with n hprod_fac hAGe haBud hpBud hn1 σ hσ
  obtain ⟨_, _, _, _, hbud7, _⟩ := haBud
  obtain ⟨_, _, hbud8⟩ := hpBud
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hfib := card_filter_permProfile_le_num_trunc n (permProfile n σ)
  have hAGe_fac : ((classAGe n).card.factorial : ℝ) ^ 2 ≤
      Real.exp ((n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := by
    have h1 : ((classAGe n).card.factorial : ℝ) ≤ (n : ℝ) ^ (classAGe n).card :=
      factorial_le_pow_of_le ((card_le_card (classAGe_subset_Icc n)).trans (by simp))
    have h2 : ((classAGe n).card.factorial : ℝ) ^ 2 ≤ ((n : ℝ) ^ (classAGe n).card) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_natCast (n : ℝ),
      ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat] at h2
    refine h2.trans ?_
    calc (n : ℝ) ^ ((classAGe n).card * (2 : ℝ))
        ≤ (n : ℝ) ^ (2 * (n : ℝ) * (paramAlpha n) ^ (1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by nlinarith)
      _ = Real.exp ((n : ℝ) * (2 * (paramAlpha n) ^ (1 / 2 : ℝ) * Real.log (n : ℝ))) := by
          rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
      _ ≤ Real.exp ((n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbud7 hn_pos.le)
  have hnum_sq : (∏ S ∈ (primesW n).powerset with S.card < paramK n,
        ((classA n S).card.factorial : ℝ)) ^ 2 ≤
      Real.exp (4 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
        ((n : ℝ) / Real.exp 1) ^ (2 * n) *
        (∏ S ∈ (primesW n).powerset, (expectedWeightA n S) ^ (expectedWeightA n S)) ^ (2 * n) := by
    have hsq := pow_le_pow_left₀ (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hprod_fac 2
    rw [← prod_expectedWeightA_rpow_self] at hsq
    refine hsq.trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← pow_mul, ← pow_mul]
    congr 2 <;> [congr 1; ring; ring]
    push_cast; ring
  have hden' : (∏ S₁ ∈ (primesW n).powerset, ∏ S₂ ∈ (primesW n).powerset,
        ((permProfile n σ S₁ S₂).factorial : ℝ))⁻¹ ≤
      Real.exp ((n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
        (Real.exp 1 / (n : ℝ)) ^ n *
        (∏ p ∈ primesW n, Real.exp (idealPrimeEntropy p)) ^ n :=
    (prod_inv_factorial_permProfile_le hn1 hσ).trans <|
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbud8) (by positivity))
        (by positivity)).trans_eq (by ring)
  have hpow_ne : ((n : ℝ) / Real.exp 1) ^ (2 * n) * (Real.exp 1 / (n : ℝ)) ^ n =
      ((n : ℝ) / Real.exp 1) ^ n := by
    rw [show 2 * n = n + n by omega, pow_add, mul_assoc, ← mul_pow,
      show ((n : ℝ) / Real.exp 1) * (Real.exp 1 / (n : ℝ)) = 1 by
        field_simp [hn_pos.ne', (Real.exp_pos 1).ne'], one_pow, mul_one]
  have hpow_const : (∏ S ∈ (primesW n).powerset, (expectedWeightA n S) ^ (expectedWeightA n S)) ^
        (2 * n) * (∏ p ∈ primesW n, Real.exp (idealPrimeEntropy p)) ^ n =
      (∏ p ∈ primesW n, coprimeConstFactor p) ^ n := by
    rw [pow_mul, ← mul_pow, prod_expectedWeightA_sq_mul_exp_idealPrimeEntropy]
  let E1 : ℝ := Real.exp ((n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ))
  let E4 : ℝ := Real.exp (4 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ))
  have hnum_sq_nn : 0 ≤ E4 * ((n : ℝ) / Real.exp 1) ^ (2 * n) *
      (∏ S ∈ (primesW n).powerset, (expectedWeightA n S) ^ (expectedWeightA n S)) ^ (2 * n) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))
      (pow_nonneg (prod_nonneg fun S hS ↦
        Real.rpow_nonneg (expectedWeightA_nonneg (mem_powerset.mp hS)) _) _)
  refine (hfib.trans_eq (div_eq_mul_inv _ _)).trans <|
    (mul_le_mul (mul_le_mul hAGe_fac hnum_sq (by positivity) (Real.exp_pos _).le)
      hden' (by positivity) (mul_nonneg (Real.exp_pos _).le hnum_sq_nn)).trans_eq ?_
  have hexp6 : E1 * E4 * E1 = Real.exp (6 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := by
    dsimp only [E1, E4]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc E1 * (E4 * ((n : ℝ) / Real.exp 1) ^ (2 * n) *
          (∏ S ∈ (primesW n).powerset, (expectedWeightA n S) ^ (expectedWeightA n S)) ^ (2 * n)) *
        (E1 * (Real.exp 1 / (n : ℝ)) ^ n *
          (∏ p ∈ primesW n, Real.exp (idealPrimeEntropy p)) ^ n)
      = (E1 * E4 * E1) * (((n : ℝ) / Real.exp 1) ^ (2 * n) * (Real.exp 1 / (n : ℝ)) ^ n) *
        ((∏ S ∈ (primesW n).powerset, (expectedWeightA n S) ^ (expectedWeightA n S)) ^ (2 * n) *
          (∏ p ∈ primesW n, Real.exp (idealPrimeEntropy p)) ^ n) := by ring
    _ = Real.exp (6 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
          ((n : ℝ) / Real.exp 1) ^ n * (∏ p ∈ primesW n, coprimeConstFactor p) ^ n := by
        rw [hexp6, hpow_ne, hpow_const]

/-- Intermediate upper bound in terms of $W(n)$: eventually
$C(n) \le n!\,(\exp(13 / W(n))\, c)^n$. -/
theorem coprimePermCount_upper_bound_W :
    ∀ᶠ n : ℕ in Filter.atTop,
      (coprimePermCount n : ℝ) ≤
        (n.factorial : ℝ) * (Real.exp (13 / paramW n) * coprimeConst) ^ n := by
  filter_upwards [card_image_permProfile_eventually_le, card_filter_permProfile_eventually_le,
    eventually_alpha_one_sixth_budgets,
    tendsto_paramW.eventually (eventually_ge_atTop (2 : ℝ)), eventually_ge_atTop 1]
    with n himg hfib_all haBud hW2 hn1
  obtain ⟨_, _, _, _, _, hbud9⟩ := haBud
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨σ, hσ, hcount_nat⟩ := coprimePermCount_le_exists_profile n
  have hcount : (coprimePermCount n : ℝ) ≤
      ((let _dec : DecidableEq (Finset ℕ → Finset ℕ → ℕ) := Classical.decEq _;
        (Finset.univ.image (permProfile n)).card : ℕ) : ℝ) *
      ((let _decp : DecidablePred (fun τ : Equiv.Perm (Finset.Icc 1 n) ↦
          permProfile n τ = permProfile n σ) := Classical.decPred _;
        (Finset.univ.filter (fun τ : Equiv.Perm (Finset.Icc 1 n) ↦
          permProfile n τ = permProfile n σ)).card : ℕ) : ℝ) := by
    exact_mod_cast hcount_nat
  have hprod_f : ∏ p ∈ primesW n, coprimeConstFactor p ≤
      Real.exp (12 / paramW n) * coprimeConst := by
    rw [primesW_def]; exact prod_coprimeConstFactor_le_exp_mul hW2
  have hconst_pow_nn : 0 ≤ (Real.exp (12 / paramW n) * coprimeConst) ^ n :=
    pow_nonneg (mul_nonneg (Real.exp_pos _).le coprimeConst_pos.le) _
  let E2 : ℝ := Real.exp (2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ))
  let E6 : ℝ := Real.exp (6 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ))
  have hexp8 : E2 * E6 = Real.exp (8 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := by
    dsimp only [E2, E6]; rw [← Real.exp_add]; congr 1; ring
  have htotal : (coprimePermCount n : ℝ) ≤
      ((n : ℝ) / Real.exp 1) ^ n *
        (Real.exp (8 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
          (Real.exp (12 / paramW n) * coprimeConst) ^ n) := by
    refine (hcount.trans (mul_le_mul himg (hfib_all σ hσ) (by positivity) (by positivity))).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (prod_nonneg fun p _ ↦ (coprimeConstFactor_pos p).le) hprod_f n) (by positivity))
      (by positivity)).trans_eq ?_
    calc E2 * (E6 * ((n : ℝ) / Real.exp 1) ^ n * (Real.exp (12 / paramW n) * coprimeConst) ^ n)
        = ((n : ℝ) / Real.exp 1) ^ n *
            ((E2 * E6) * (Real.exp (12 / paramW n) * coprimeConst) ^ n) := by ring
      _ = ((n : ℝ) / Real.exp 1) ^ n *
            (Real.exp (8 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
              (Real.exp (12 / paramW n) * coprimeConst) ^ n) := by rw [hexp8]
  have hexp_n : Real.exp (8 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
      (Real.exp (12 / paramW n) * coprimeConst) ^ n ≤
      (Real.exp (13 / paramW n) * coprimeConst) ^ n := by
    have h1 : Real.exp (8 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) ≤
        (Real.exp (1 / paramW n)) ^ n := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_left hbud9 hn_pos.le).trans_eq' (by ring))
    refine (mul_le_mul_of_nonneg_right h1 hconst_pow_nn).trans_eq ?_
    rw [← mul_pow, show Real.exp (1 / paramW n) * (Real.exp (12 / paramW n) * coprimeConst) =
        (Real.exp (1 / paramW n) * Real.exp (12 / paramW n)) * coprimeConst by ring,
      ← Real.exp_add, show 1 / paramW n + 12 / paramW n = 13 / paramW n by ring]
  exact htotal.trans (mul_le_mul (pow_div_exp_le_factorial n) hexp_n
    (mul_nonneg (Real.exp_pos _).le hconst_pow_nn) (by positivity))

/-- Upper half of the main asymptotic theorem: eventually
$C(n) \le n!\,\bigl(c + \exp(-2^{-11}\sqrt{\log n \log\log n})\bigr)^n$. -/
theorem coprimePermCount_upper_bound :
    ∀ᶠ n : ℕ in Filter.atTop,
      (coprimePermCount n : ℝ) ≤
        (n.factorial : ℝ) *
          (coprimeConst +
            Real.exp (-(2 : ℝ)⁻¹ ^ 11 * Real.sqrt (Real.log n * Real.log (Real.log n)))) ^ n := by
  have hlog_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_tend : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  have hS_tend : Tendsto (fun n : ℕ ↦
      Real.exp ((2 : ℝ)⁻¹ ^ 11 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))))
      atTop atTop :=
    Real.tendsto_exp_atTop.comp <| Filter.Tendsto.const_mul_atTop (by positivity) <|
      Real.tendsto_sqrt_atTop.comp (hlog_tend.atTop_mul_atTop₀ hll_tend)
  filter_upwards [coprimePermCount_upper_bound_W,
    tendsto_paramW.eventually (eventually_ge_atTop (26 : ℝ)),
    hS_tend.eventually (eventually_ge_atTop (26 : ℝ))] with n hW_bound hW26 hS26
  have hW_pos : 0 < paramW n := paramW_pos n
  have hexp_le : Real.exp (13 / paramW n) ≤ 1 + 26 / paramW n := by
    have h1 : 13 / paramW n ≤ 1 / 2 := by rw [div_le_iff₀ hW_pos]; linarith
    simpa [show 2 * (13 / paramW n) = 26 / paramW n by ring] using
      exp_le_one_add_two_mul (by positivity) h1
  have h26_le : 26 / paramW n ≤
      Real.exp (-(2 : ℝ)⁻¹ ^ 11 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
    rw [div_le_iff₀ hW_pos, paramW_def, ← Real.exp_add]
    refine hS26.trans_eq ?_; congr 1; ring
  have hbase : Real.exp (13 / paramW n) * coprimeConst ≤
      coprimeConst +
        Real.exp
          (-(2 : ℝ)⁻¹ ^ 11 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
    have hmul := mul_le_mul_of_nonneg_right hexp_le coprimeConst_pos.le
    have hconst : (26 / paramW n) * coprimeConst ≤ 26 / paramW n :=
      mul_le_of_le_one_right (by positivity) coprimeConst_le_one
    linarith
  have hlhs_nn : 0 ≤ Real.exp (13 / paramW n) * coprimeConst :=
    mul_nonneg (Real.exp_pos _).le coprimeConst_pos.le
  exact hW_bound.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hlhs_nn hbase n) (Nat.cast_nonneg _))

end

end Papers.arxiv_2203_06268
