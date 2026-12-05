module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zikang Dong, Bin Wei, "A note on the large
   values of $|\zeta^{(\ell)}(1+{\rm i}t)|$", arXiv:2203.16086,
   https://arxiv.org/abs/2203.16086. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2203_16086.ResonatorMertens

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import PaperLib.NumberTheory.EulerProduct.PrimeSupport
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Prime-Bucket Lower Bounds and Large-$\ell$ Squarefree Powerset Bounds

Building on `Papers.arxiv_2203_16086.ResonatorMertens`, this module proves the uniform
prime-bucket asymptotic estimate (`abs_bucket_sum_div_card_sub_le`), the large-$\ell$ squarefree
powerset lower bound
(`Papers.arxiv_2203_16086.exists_resonatorWeightedSum_div_card_ge_of_powerset`),
and the uniform lower bound for $|\mathcal{M}|^{-1} \mathcal{S}(x; b, \ell)$ (`\ref{prop531}`).

## Main declarations

- `Papers.arxiv_2203_16086.abs_bucket_sum_div_card_sub_le`: uniform bucket estimate for
  $\sum_{k \in \mathcal{M}_i} \frac{1}{k} \sum_{m \in \mathcal{M}, k \mid m} 1$ valid for all
  $0 \le i \le J$ (`\eqref{Mi}`).
- `Papers.arxiv_2203_16086.exists_resonatorWeightedSum_div_card_ge_of_powerset`: large-$\ell$
  lower bound via $r$-element prime subsets in $(x^{1/2}, x]$.
- `Papers.arxiv_2203_16086.resonatorWeightedSum_div_card_ge`: uniform lower bound for
  $|\mathcal{M}|^{-1} \mathcal{S}(x; b, \ell)$ (`\ref{prop531}`).

## Source correspondence

- `main.tex`:
  - Equation `\eqref{Mi}` (lines 335–338):
    `Papers.arxiv_2203_16086.abs_bucket_sum_div_card_sub_le`.
  - Proposition `\ref{prop531}` (lines 248–257, 298–362):
    `Papers.arxiv_2203_16086.resonatorWeightedSum_div_card_ge`.

## Formalization Notes

- `main.tex` (lines 241–244, 302–304): omits $\mathcal{M}_0 = \{1\}$
  from $\bigsqcup_{j=1}^J (\mathcal{M}_j \setminus \mathcal{M}_{j-1})$ (making equality fail at
  $\ell = 0$); repaired via `≤` over $1 \le j \le J$.
- `main.tex` (lines 335–338, `\eqref{Mi}`): places $i/J$ outside
  $\{1 + O(\dots)\}$ (giving $0$ at $i = 0$); repaired in `abs_bucket_sum_div_card_sub_le`.
- `main.tex` (lines 347–362): Riemann-sum step gives
  $O((\ell + 1)/J)$ rather than $O(1/J)$; repaired for $\ell \ge 16$ via
  `exists_resonatorWeightedSum_div_card_ge_of_powerset` (see `README.md#formalization-notes`).
-/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2203_16086

/-! ### Bucket Difference Bounds, Integral Lower Bounds, and Large-$\ell$ Prime Subsets -/

section Proposition12AndLargeEll

/-- Auxiliary uniform estimate for
$\sum_{k \in \mathcal{M}_i} \frac{1}{k} \sum_{m \in \mathcal{M}, k \mid m} 1$
valid for all $0 \le i \le J$, including $i = 0$ and small $x^{i/J} < 3$. -/
theorem abs_bucket_sum_div_card_sub_le :
    ∃ C > 0, ∀ (x : ℝ) (b J i : ℕ), 3 ≤ x → 1 ≤ b → 1 ≤ J → i ≤ J →
      |((∑ k ∈ resonatorBucket x b J i, (1 / (k : ℝ)) *
            (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ)) /
          ((resonatorSet x b).card : ℝ)) -
        ((i : ℝ) / (J : ℝ)) * Real.exp Real.eulerMascheroniConstant * Real.log x| ≤
        C * (Real.log (Real.log x) / (b : ℝ) + (J : ℝ) / Real.log x) *
          (Real.exp Real.eulerMascheroniConstant * Real.log x) := by
  obtain ⟨C₂, hC₂_pos, hlm21⟩ := prod_prime_weighted_recip_asymp
  set C : ℝ := max C₂ (3 + Real.log 3)
  refine ⟨C, by positivity, fun x b J i hx hb hJ hiJ ↦ ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hcard_pos : (0 : ℝ) < ((resonatorSet x b).card : ℝ) := by
    rw [resonatorSet_card hb]
    exact Nat.cast_pos.mpr (pow_pos (by omega) _)
  set y : ℝ := x ^ ((i : ℝ) / (J : ℝ))
  have hy_le_x : y ≤ x := by
    have hexp : (i : ℝ) / (J : ℝ) ≤ 1 := (div_le_one hJ_pos).mpr (by exact_mod_cast hiJ)
    calc y = x ^ ((i : ℝ) / (J : ℝ)) := rfl
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hexp
      _ = x := Real.rpow_one x
  have hA_sub : resonatorPrimes y ⊆ resonatorPrimes x := resonatorPrimes_mono hy_le_x
  have hbucket_eq : resonatorBucket x b J i = (∏ p ∈ resonatorPrimes y, p ^ (b - 1)).divisors := by
    rw [resonatorBucket_def, resonatorSet_def, resonatorModulus_def]
  have hsum_eq := sum_divisors_mul_card_eq_card_mul_prod hb hA_sub
  rw [← hbucket_eq] at hsum_eq
  rw [hsum_eq, mul_div_cancel_left₀ _ hcard_pos.ne']
  have hlogy : Real.log y = ((i : ℝ) / (J : ℝ)) * Real.log x :=
    Real.log_rpow (by linarith) _
  by_cases hy3 : 3 ≤ y
  · have hi_pos : 1 ≤ i := by
      by_contra hi0
      have hi_eq : i = 0 := by omega
      simp only [y, hi_eq, Nat.cast_zero, zero_div, Real.rpow_zero] at hy3
      linarith
    have hbound := hlm21 y b hy3 hb
    rw [hlogy] at hbound
    have hloglogy : Real.log (Real.log y) ≤ Real.log (Real.log x) :=
      Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hy_le_x)
    have hinv_logy : 1 / (((i : ℝ) / (J : ℝ)) * Real.log x) ≤ (J : ℝ) / Real.log x := by
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi_pos
      have hi_posR : (0 : ℝ) < (i : ℝ) := by linarith
      rw [div_le_div_iff₀ (mul_pos (div_pos hi_posR hJ_pos) hlogx_pos) hlogx_pos]
      have hsub_le : (1 : ℝ) * Real.log x ≤ (J : ℝ) * (((i : ℝ) / (J : ℝ)) * Real.log x) := by
        have heq : (J : ℝ) * (((i : ℝ) / (J : ℝ)) * Real.log x) = (i : ℝ) * Real.log x := by
          field_simp [hJ_pos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_right hi1 hlogx_pos.le
      exact hsub_le
    have heq_rhs : Real.exp Real.eulerMascheroniConstant * (((i : ℝ) / (J : ℝ)) * Real.log x) =
        ((i : ℝ) / (J : ℝ)) * Real.exp Real.eulerMascheroniConstant * Real.log x := by ring
    rw [heq_rhs] at hbound
    refine hbound.trans ?_
    have hloglogy_pos : 0 < Real.log (Real.log y) := by
      have he : Real.exp 1 < y := Real.exp_one_lt_d9.trans_le (by linarith)
      have h1 : (1 : ℝ) < Real.log y := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he
      exact Real.log_pos h1
    have hfac1 : Real.log (Real.log y) / (b : ℝ) + 1 / (((i : ℝ) / (J : ℝ)) * Real.log x) ≤
        Real.log (Real.log x) / (b : ℝ) + (J : ℝ) / Real.log x :=
      add_le_add (div_le_div_of_nonneg_right hloglogy (Nat.cast_nonneg b)) hinv_logy
    have hfac2 : ((i : ℝ) / (J : ℝ)) * Real.exp Real.eulerMascheroniConstant * Real.log x ≤
        Real.exp Real.eulerMascheroniConstant * Real.log x := by
      have hiJ_le : (i : ℝ) / (J : ℝ) ≤ 1 := (div_le_one hJ_pos).mpr (by exact_mod_cast hiJ)
      nlinarith [mul_pos (Real.exp_pos Real.eulerMascheroniConstant) hlogx_pos]
    have hC2_le : C₂ ≤ C := le_max_left _ _
    have hpos_left : 0 ≤ Real.log (((i : ℝ) / (J : ℝ)) * Real.log x) / (b : ℝ) +
        1 / (((i : ℝ) / (J : ℝ)) * Real.log x) := by
      rw [← hlogy]
      have hy_pos : 0 < y := Real.rpow_pos_of_pos (by linarith) _
      have hly_pos : 0 < Real.log y := Real.log_pos (by linarith)
      have hll_nn : 0 ≤ Real.log (Real.log y) := by
        have he : Real.exp 1 < y := Real.exp_one_lt_d9.trans_le (by linarith)
        have h1 : (1 : ℝ) < Real.log y := by
          simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he
        exact (Real.log_pos h1).le
      positivity
    have hpos_right : 0 ≤ ((i : ℝ) / (J : ℝ)) *
        Real.exp Real.eulerMascheroniConstant * Real.log x := by positivity
    rw [hlogy] at hfac1
    calc C₂ * (Real.log (((i : ℝ) / (J : ℝ)) * Real.log x) / (b : ℝ) +
            1 / (((i : ℝ) / (J : ℝ)) * Real.log x)) *
          (((i : ℝ) / (J : ℝ)) * Real.exp Real.eulerMascheroniConstant * Real.log x)
        ≤ C * (Real.log (Real.log x) / (b : ℝ) + (J : ℝ) / Real.log x) *
            (((i : ℝ) / (J : ℝ)) * Real.exp Real.eulerMascheroniConstant * Real.log x) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hC2_le hfac1 hpos_left (by positivity)) hpos_right
      _ ≤ C * (Real.log (Real.log x) / (b : ℝ) + (J : ℝ) / Real.log x) *
            (Real.exp Real.eulerMascheroniConstant * Real.log x) := by
          refine mul_le_mul_of_nonneg_left hfac2 (mul_nonneg (by positivity) ?_)
          have hllx_nn : 0 ≤ Real.log (Real.log x) :=
            hloglogy_pos.le.trans (hlogy ▸ hloglogy)
          positivity
  · push Not at hy3
    have hprod_le_three :
        ∏ p ∈ resonatorPrimes y, ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν ≤ 3 := by
      have hterm_le : ∀ p ∈ resonatorPrimes y,
          ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν ≤ (p : ℝ) / ((p : ℝ) - 1) := by
        intro p hp
        have hp_prime := (mem_resonatorPrimes.mp hp).2.2
        have hpos_p : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
        have h1_lt_p : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
        have hgeom_sum : ∑ ν ∈ range b, (1 / (p : ℝ)) ^ ν ≤ (p : ℝ) / ((p : ℝ) - 1) := by
          have hinv : ∑ ν ∈ range b, (1 / (p : ℝ)) ^ ν =
              ((1 / (p : ℝ)) ^ b - 1) / (1 / (p : ℝ) - 1) :=
            geom_sum_eq (x := 1 / (p : ℝ))
              (by rw [one_div]; exact (inv_lt_one_of_one_lt₀ h1_lt_p).ne) b
          have h1p_ne : (1 : ℝ) - (p : ℝ) ≠ 0 := by linarith
          have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
          have heq : ((1 / (p : ℝ)) ^ b - 1) / (1 / (p : ℝ) - 1) =
              ((p : ℝ) / ((p : ℝ) - 1)) * (1 - (1 / (p : ℝ)) ^ b) := by
            field_simp [hpos_p.ne', hp1_ne, h1p_ne]
            ring
          rw [hinv, heq]
          refine mul_le_of_le_one_right (div_nonneg hpos_p.le (by linarith)) ?_
          have hpow_nn : 0 ≤ (1 / (p : ℝ)) ^ b := by positivity
          linarith
        have hle_sum : ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν ≤
            ∑ ν ∈ range b, (1 / (p : ℝ)) ^ ν := by
          refine sum_le_sum fun ν _ ↦ ?_
          rw [one_div_pow, div_eq_mul_inv, div_eq_mul_inv]
          have h1 : 1 - (ν : ℝ) / (b : ℝ) ≤ 1 := by
            have hnn : 0 ≤ (ν : ℝ) / (b : ℝ) := by positivity
            linarith
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        exact hle_sum.trans hgeom_sum
      have hterm_nn : ∀ p ∈ resonatorPrimes y,
          0 ≤ ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν := fun p _ ↦
        sum_nonneg fun ν hν ↦ div_nonneg (sub_nonneg.mpr
          ((div_le_one (by exact_mod_cast hb)).mpr (by exact_mod_cast (mem_range.mp hν).le)))
          (pow_nonneg (Nat.cast_nonneg p) ν)
      have hsub_3 : resonatorPrimes y ⊆ (Icc 1 3).filter Nat.Prime := by
        intro p hp
        rw [mem_resonatorPrimes] at hp
        have hp3 : p < 3 := by
          have hp_le_y : (p : ℝ) ≤ y := (Nat.le_floor_iff' hp.2.2.ne_zero).mp hp.2.1
          exact_mod_cast hp_le_y.trans_lt hy3
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.1, by omega⟩, hp.2.2⟩
      have hprod_p : ∏ p ∈ resonatorPrimes y, ((p : ℝ) / ((p : ℝ) - 1)) ≤
          ∏ p ∈ (Icc 1 3).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) := by
        refine prod_le_prod_of_subset_of_one_le₀ hsub_3 ?_ ?_
        · intro p hp
          have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_lt
          positivity
        · intro p hp _
          have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_lt
          exact (one_le_div (sub_pos.mpr hp1)).mpr (by linarith)
      have hval3 : ∏ p ∈ (Icc 1 3).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) = 3 := by
        have hset : (Icc 1 3).filter Nat.Prime = {2, 3} := by decide
        rw [hset, prod_pair (by decide)]
        norm_num
      have hprod1 : ∏ p ∈ resonatorPrimes y,
            ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν ≤
          ∏ p ∈ resonatorPrimes y, ((p : ℝ) / ((p : ℝ) - 1)) :=
        Finset.prod_le_prod₀ (fun p hp ↦ hterm_nn p hp) (fun p hp ↦ hterm_le p hp)
      exact hprod1.trans (hprod_p.trans_eq hval3)
    have hprod_nn : 0 ≤ ∏ p ∈ resonatorPrimes y,
        ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν :=
      prod_nonneg fun p _ ↦ sum_nonneg fun ν hν ↦ div_nonneg (sub_nonneg.mpr
        ((div_le_one (by exact_mod_cast hb)).mpr (by exact_mod_cast (mem_range.mp hν).le)))
        (pow_nonneg (Nat.cast_nonneg p) ν)
    have hlin_nn :
        0 ≤ ((i : ℝ) / (J : ℝ)) * Real.exp Real.eulerMascheroniConstant * Real.log x := by
      positivity
    have hlin_lt : ((i : ℝ) / (J : ℝ)) * Real.exp Real.eulerMascheroniConstant * Real.log x ≤
        Real.exp Real.eulerMascheroniConstant * Real.log 3 := by
      have heq : ((i : ℝ) / (J : ℝ)) * Real.exp Real.eulerMascheroniConstant * Real.log x =
          Real.exp Real.eulerMascheroniConstant * (((i : ℝ) / (J : ℝ)) * Real.log x) := by ring
      rw [heq, ← hlogy]
      have hy_pos : 0 < y := Real.rpow_pos_of_pos (by linarith) _
      have hly : Real.log y ≤ Real.log 3 := Real.log_le_log hy_pos hy3.le
      nlinarith [Real.exp_pos Real.eulerMascheroniConstant]
    have hexp_ge1 : 1 ≤ Real.exp Real.eulerMascheroniConstant :=
      Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    have habs_le : |∏ p ∈ resonatorPrimes y,
          ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν -
          ((i : ℝ) / (J : ℝ)) * Real.exp Real.eulerMascheroniConstant * Real.log x| ≤
        (3 + Real.log 3) * Real.exp Real.eulerMascheroniConstant := by
      rw [abs_le]
      constructor <;> nlinarith
    have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    calc |∏ p ∈ resonatorPrimes y,
            ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν -
            ((i : ℝ) / (J : ℝ)) * Real.exp Real.eulerMascheroniConstant * Real.log x|
        ≤ (3 + Real.log 3) * Real.exp Real.eulerMascheroniConstant := habs_le
      _ ≤ C * (1 / Real.log x) * (Real.exp Real.eulerMascheroniConstant * Real.log x) := by
          have hC_ge : 3 + Real.log 3 ≤ C := le_max_right _ _
          have hcancel : (1 / Real.log x) * (Real.exp Real.eulerMascheroniConstant * Real.log x) =
              Real.exp Real.eulerMascheroniConstant := by field_simp [hlogx_pos.ne']
          rw [mul_assoc, hcancel]
          exact mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le
      _ ≤ C * (Real.log (Real.log x) / (b : ℝ) + (J : ℝ) / Real.log x) *
            (Real.exp Real.eulerMascheroniConstant * Real.log x) := by
          have hll_pos : 0 ≤ Real.log (Real.log x) / (b : ℝ) := by
            have he : Real.exp 1 < x := Real.exp_one_lt_d9.trans_le (by linarith)
            have h1 : (1 : ℝ) < Real.log x := by
              simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he
            exact div_nonneg (Real.log_pos h1).le (Nat.cast_nonneg b)
          have h1_le_J : 1 / Real.log x ≤ (J : ℝ) / Real.log x :=
            div_le_div_of_nonneg_right hJ_ge1 hlogx_pos.le
          gcongr
          linarith

/-- Elementary Riemann lower bound: $\frac{1}{J} \sum_{j=1}^J \left(\frac{j-1}{J}\right)^\ell \ge
\frac{1}{\ell + 1} - \frac{1}{J}$ for all $J \ge 1$ and $\ell \ge 0$. -/
private lemma riemann_lower_pow_sum {J ℓ : ℕ} (hJ : 1 ≤ J) :
    1 / ((ℓ : ℝ) + 1) - 1 / (J : ℝ) ≤
      (1 / (J : ℝ)) * ∑ j ∈ Icc 1 J, (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp only [Nat.cast_zero, zero_add, div_one, pow_zero, sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    rw [one_div_mul_cancel hJ_pos.ne']
    linarith [show (0 : ℝ) ≤ 1 / (J : ℝ) by positivity]
  · have hint_eq : ∫ u in (0 : ℝ)..1, u ^ ℓ = 1 / ((ℓ : ℝ) + 1) := by
      rw [integral_pow]
      norm_num
    have hsplit : ∀ M : ℕ, ∫ u in (0 : ℝ)..((M : ℝ) / (J : ℝ)), u ^ ℓ =
        ∑ j ∈ Icc 1 M, ∫ u in (((j : ℝ) - 1) / (J : ℝ))..((j : ℝ) / (J : ℝ)), u ^ ℓ := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        rw [sum_Icc_succ_top (by omega), ← ih]
        push_cast
        have hsub : ((m + 1 : ℝ) - 1) / (J : ℝ) = (m : ℝ) / (J : ℝ) := by ring
        rw [hsub]
        exact (intervalIntegral.integral_add_adjacent_intervals
          ((continuous_pow ℓ).intervalIntegrable _ _)
          ((continuous_pow ℓ).intervalIntegrable _ _)).symm
    have hint_sum : 1 / ((ℓ : ℝ) + 1) =
        ∑ j ∈ Icc 1 J, ∫ u in (((j : ℝ) - 1) / (J : ℝ))..((j : ℝ) / (J : ℝ)), u ^ ℓ := by
      have h1 := hsplit J
      rw [div_self hJ_pos.ne', hint_eq] at h1
      exact h1
    have hcell : ∀ j ∈ Icc 1 J,
        ∫ u in (((j : ℝ) - 1) / (J : ℝ))..((j : ℝ) / (J : ℝ)), u ^ ℓ ≤
          (1 / (J : ℝ)) * ((j : ℝ) / (J : ℝ)) ^ ℓ := by
      intro j hj
      rw [mem_Icc] at hj
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      have hlo_nn : 0 ≤ ((j : ℝ) - 1) / (J : ℝ) := div_nonneg (by linarith) hJ_pos.le
      have hle : ((j : ℝ) - 1) / (J : ℝ) ≤ (j : ℝ) / (J : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hJ_pos.le
      have hbound := intervalIntegral.integral_mono_on hle
        ((continuous_pow ℓ).intervalIntegrable _ _)
        (intervalIntegrable_const (μ := MeasureTheory.volume)) fun u hu ↦
          pow_le_pow_left₀ (hlo_nn.trans hu.1) hu.2 ℓ
      rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
      refine hbound.trans_eq ?_
      have hlen : (j : ℝ) / (J : ℝ) - ((j : ℝ) - 1) / (J : ℝ) = 1 / (J : ℝ) := by ring
      rw [hlen]
    have hupper : 1 / ((ℓ : ℝ) + 1) ≤
        (1 / (J : ℝ)) * ∑ j ∈ Icc 1 J, ((j : ℝ) / (J : ℝ)) ^ ℓ := by
      rw [hint_sum, mul_sum]
      exact sum_le_sum hcell
    have h0 : ∑ j ∈ Icc 1 J, ((j : ℝ) / (J : ℝ)) ^ ℓ =
        ∑ j ∈ Icc 2 (J + 1), (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ :=
      sum_nbij (· + 1) (fun j hj ↦ by simp only [mem_Icc] at hj ⊢; omega)
        (fun a _ b _ h ↦ by dsimp only at h; omega)
        (fun j hj ↦ by
          simp only [mem_coe, mem_Icc] at hj
          refine ⟨j - 1, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
          dsimp only
          omega)
        fun j _ ↦ by push_cast; ring_nf
    have hIcc_split : Icc 1 (J + 1) = insert 1 (Icc 2 (J + 1)) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have h1 : ∑ j ∈ Icc 1 (J + 1), (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ =
        (∑ j ∈ Icc 1 J, (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ) + 1 := by
      rw [sum_Icc_succ_top (by omega : 1 ≤ J + 1)]
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, div_self hJ_pos.ne', one_pow]
    have hbot : ((((1 : ℕ) : ℝ) - 1) / (J : ℝ)) ^ ℓ = 0 := by simp [hℓ.ne']
    have hstep : ∑ j ∈ Icc 1 J, ((j : ℝ) / (J : ℝ)) ^ ℓ =
        (∑ j ∈ Icc 1 J, (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ) + 1 := by
      rw [hIcc_split, sum_insert (by simp), hbot, zero_add] at h1
      rw [h0, h1]
    rw [hstep, mul_add, mul_one] at hupper
    linarith

/-- Inductive double-counting lower bound on elementary symmetric reciprocal sums over
$r$-element subsets of a finite set of primes $S$. -/
private lemma sum_powersetCard_prod_inv_ge {S : Finset ℕ} {M s : ℝ} (hM : 0 < M) (hs : 0 ≤ s)
    (hS_min : ∀ p ∈ S, M ≤ (p : ℝ))
    (r : ℕ) (hsum : s ≤ (∑ p ∈ S, 1 / (p : ℝ)) - (r : ℝ) / M) :
    s ^ r / (r.factorial : ℝ) ≤ ∑ A ∈ S.powersetCard r, ∏ p ∈ A, (1 / (p : ℝ)) := by
  have hrec : ∀ k : ℕ, k ≤ r →
      s ^ k / (k.factorial : ℝ) ≤ ∑ A ∈ S.powersetCard k, ∏ p ∈ A, (1 / (p : ℝ)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have ihm := ih (by omega)
      have hdouble :
          (m + 1 : ℝ) * ∑ B ∈ S.powersetCard (m + 1), ∏ p ∈ B, (1 / (p : ℝ)) =
            ∑ A ∈ S.powersetCard m,
              (∏ p ∈ A, (1 / (p : ℝ))) * ∑ q ∈ S \ A, (1 / (q : ℝ)) := by
        have hLHS_eq :
            (m + 1 : ℝ) * ∑ B ∈ S.powersetCard (m + 1), ∏ p ∈ B, (1 / (p : ℝ)) =
              ∑ B ∈ S.powersetCard (m + 1),
                ∑ q ∈ B, (∏ p ∈ B.erase q, (1 / (p : ℝ))) * (1 / (q : ℝ)) := by
          rw [mul_sum]
          refine sum_congr rfl fun B hB ↦ ?_
          have hcardB : B.card = m + 1 := (mem_powersetCard.mp hB).2
          have hterm : ∀ q ∈ B,
              (∏ p ∈ B.erase q, (1 / (p : ℝ))) * (1 / (q : ℝ)) =
                ∏ p ∈ B, (1 / (p : ℝ)) := fun q hq ↦
            mul_comm (1 / (q : ℝ)) _ ▸ prod_erase_mul B (fun p ↦ (1 / (p : ℝ))) hq
          rw [sum_congr rfl hterm, sum_const, hcardB, nsmul_eq_mul]
          push_cast
          rfl
        have hRHS_eq :
            ∑ A ∈ S.powersetCard m,
                (∏ p ∈ A, (1 / (p : ℝ))) * ∑ q ∈ S \ A, (1 / (q : ℝ)) =
              ∑ x ∈ (S.powersetCard m).sigma (fun A ↦ S \ A),
                (∏ p ∈ x.1, (1 / (p : ℝ))) * (1 / (x.2 : ℝ)) := by
          simp_rw [mul_sum]
          exact sum_sigma' (S.powersetCard m) (fun A ↦ S \ A)
            (fun A q ↦ (∏ p ∈ A, (1 / (p : ℝ))) * (1 / (q : ℝ)))
        have hLHS_sigma :
            ∑ B ∈ S.powersetCard (m + 1),
                ∑ q ∈ B, (∏ p ∈ B.erase q, (1 / (p : ℝ))) * (1 / (q : ℝ)) =
              ∑ y ∈ (S.powersetCard (m + 1)).sigma (fun B ↦ B),
                (∏ p ∈ y.1.erase y.2, (1 / (p : ℝ))) * (1 / (y.2 : ℝ)) :=
          sum_sigma' (S.powersetCard (m + 1)) (fun B ↦ B)
            (fun B q ↦ (∏ p ∈ B.erase q, (1 / (p : ℝ))) * (1 / (q : ℝ)))
        rw [hLHS_eq, hRHS_eq, hLHS_sigma]
        refine sum_nbij' (fun y ↦ ⟨y.1.erase y.2, y.2⟩) (fun x ↦ ⟨insert x.2 x.1, x.2⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro y hy
          rw [mem_sigma, mem_powersetCard] at hy ⊢
          refine ⟨⟨(erase_subset y.2 y.1).trans hy.1.1, ?_⟩,
            Finset.mem_sdiff.mpr ⟨hy.1.1 hy.2, notMem_erase _ _⟩⟩
          rw [card_erase_of_mem hy.2, hy.1.2]
          omega
        · intro x hx
          rw [mem_sigma, mem_powersetCard] at hx
          rw [Finset.mem_sdiff] at hx
          rw [mem_sigma, mem_powersetCard]
          refine ⟨⟨insert_subset_iff.mpr ⟨hx.2.1, hx.1.1⟩, ?_⟩, mem_insert_self _ _⟩
          rw [card_insert_of_notMem hx.2.2, hx.1.2]
        · intro y hy
          rw [mem_sigma] at hy
          dsimp only
          ext <;> simp [insert_erase hy.2]
        · intro x hx
          rw [mem_sigma, Finset.mem_sdiff] at hx
          dsimp only
          ext <;> simp [erase_insert hx.2.2]
        · intro _ _; rfl
      have hinner : ∀ A ∈ S.powersetCard m, s ≤ ∑ q ∈ S \ A, (1 / (q : ℝ)) := by
        intro A hA
        rw [mem_powersetCard] at hA
        have hsub_sdiff : ∑ q ∈ S \ A, (1 / (q : ℝ)) =
            (∑ q ∈ S, (1 / (q : ℝ))) - ∑ q ∈ A, (1 / (q : ℝ)) :=
          sum_sdiff_eq_sub hA.1
        have hA_le : ∑ q ∈ A, (1 / (q : ℝ)) ≤ (r : ℝ) / M := by
          have hterm : ∀ q ∈ A, (1 / (q : ℝ)) ≤ 1 / M := fun q hq ↦
            one_div_le_one_div_of_le hM (hS_min q (hA.1 hq))
          calc ∑ q ∈ A, (1 / (q : ℝ)) ≤ ∑ _q ∈ A, (1 / M) := sum_le_sum hterm
            _ = (A.card : ℝ) * (1 / M) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ (r : ℝ) * (1 / M) := by
                gcongr
                exact_mod_cast (hA.2.le.trans (Nat.le_of_lt hk))
            _ = (r : ℝ) / M := by ring
        rw [hsub_sdiff]
        linarith
      have hprod_nn : ∀ A ∈ S.powersetCard m, 0 ≤ ∏ p ∈ A, (1 / (p : ℝ)) := fun A _ ↦
        prod_nonneg fun _ _ ↦ by positivity
      have hge_s : s * ∑ A ∈ S.powersetCard m, ∏ p ∈ A, (1 / (p : ℝ)) ≤
          (m + 1 : ℝ) * ∑ B ∈ S.powersetCard (m + 1), ∏ p ∈ B, (1 / (p : ℝ)) := by
        rw [hdouble, mul_sum]
        exact sum_le_sum fun A hA ↦
          (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (hinner A hA) (hprod_nn A hA))
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      calc s ^ (m + 1) / ((m + 1).factorial : ℝ)
          = (s * (s ^ m / (m.factorial : ℝ))) / ((m : ℝ) + 1) := by
              rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
              field_simp [hm1_pos.ne']
        _ ≤ (s * ∑ A ∈ S.powersetCard m, ∏ p ∈ A, (1 / (p : ℝ))) / ((m : ℝ) + 1) := by
              gcongr
        _ ≤ ((m + 1 : ℝ) * ∑ B ∈ S.powersetCard (m + 1), ∏ p ∈ B, (1 / (p : ℝ))) /
              ((m : ℝ) + 1) := by
              gcongr
        _ = ∑ B ∈ S.powersetCard (m + 1), ∏ p ∈ B, (1 / (p : ℝ)) := by
              field_simp [hm1_pos.ne']
  exact hrec r le_rfl

/-- Helper rewriting `resonatorWeightedSum x b ℓ` by swapping `m` and `k`. -/
private lemma resonatorWeightedSum_eq_sum_k (x : ℝ) (b ℓ : ℕ) :
    resonatorWeightedSum x b ℓ =
      ∑ k ∈ resonatorSet x b,
        ((Real.log (k : ℝ)) ^ ℓ / (k : ℝ)) *
          (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ) := by
  classical
  rw [resonatorWeightedSum_def]
  have h1 : ∑ m ∈ resonatorSet x b, ∑ k ∈ m.divisors, (Real.log (k : ℝ)) ^ ℓ / (k : ℝ) =
      ∑ m ∈ resonatorSet x b, ∑ k ∈ resonatorSet x b,
        if k ∣ m then (Real.log (k : ℝ)) ^ ℓ / (k : ℝ) else 0 := by
    refine sum_congr rfl fun m hm ↦ ?_
    have hm_ne : m ≠ 0 := (pos_of_mem_resonatorSet hm).ne'
    rw [← sum_filter]
    refine sum_congr (by
      ext k
      rw [mem_filter, mem_resonatorSet_iff, Nat.mem_divisors]
      exact ⟨fun ⟨hkm, _⟩ ↦ ⟨hkm.trans (mem_resonatorSet_iff.mp hm), hkm⟩,
        fun ⟨_, hkm⟩ ↦ ⟨hkm, hm_ne⟩⟩) fun _ _ ↦ rfl
  rw [h1, sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- Large-$\ell$ lower bound via $r$-element squarefree prime subsets in $(x^{1/2}, x]$:
there exist absolute constants $X_0 \ge \exp(600)$ and $B_0 > 0$ such that whenever $x \ge X_0$,
$B_0 \log_2 x \le b$ (with $2 \le b$), $1 \le r$, and $r \le x^{1/3}$,
`resonatorWeightedSum x b ℓ / (resonatorSet x b).card` is at least
$\frac{1}{8} e^\gamma \log x \cdot \frac{(1/4)^r}{r!} \cdot (\frac{r}{2} \log x)^\ell$. -/
theorem exists_resonatorWeightedSum_div_card_ge_of_powerset :
    ∃ X₀ ≥ Real.exp 600, ∃ B₀ > (0 : ℝ), ∀ (x : ℝ) (b r ℓ : ℕ),
      X₀ ≤ x → B₀ * Real.log (Real.log x) ≤ (b : ℝ) → 2 ≤ b →
      1 ≤ r → (r : ℝ) ≤ x ^ (1 / 3 : ℝ) →
      (1 / 8 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log x *
          ((1 / 4 : ℝ) ^ r / (r.factorial : ℝ)) * (((r : ℝ) / 2) * Real.log x) ^ ℓ ≤
        resonatorWeightedSum x b ℓ / ((resonatorSet x b).card : ℝ) := by
  classical
  obtain ⟨C₂, hC₂_pos, hlm21⟩ := prod_prime_weighted_recip_asymp
  set X₀ : ℝ := Real.exp (max (600 : ℝ) (8 * C₂))
  set B₀ : ℝ := 4 * C₂
  have hX₀_ge : Real.exp 600 ≤ X₀ := Real.exp_le_exp.mpr (le_max_left (600 : ℝ) (8 * C₂))
  refine ⟨X₀, hX₀_ge, B₀, by positivity, fun x b r ℓ hxX hB hb2 hr1 hr_le ↦ ?_⟩
  have hx : Real.exp 600 ≤ x := hX₀_ge.trans hxX
  have hb1 : 1 ≤ b := by omega
  have hx_pos : 0 < x := (Real.exp_pos 600).trans_le hx
  have hlogx_geX : max (600 : ℝ) (8 * C₂) ≤ Real.log x := by
    simpa [X₀, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hxX
  have hlogx_ge : 600 ≤ Real.log x := (le_max_left (600 : ℝ) (8 * C₂)).trans hlogx_geX
  have hlogx_ge_C2 : 8 * C₂ ≤ Real.log x := (le_max_right (600 : ℝ) (8 * C₂)).trans hlogx_geX
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx1 : 1 ≤ x := by
    have : (1 : ℝ) ≤ Real.exp 600 := Real.one_le_exp (by norm_num)
    exact this.trans hx
  set y : ℝ := x ^ (1 / 2 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos _
  have hlogy : Real.log y = Real.log x / 2 := by
    rw [Real.log_rpow hx_pos]; ring
  have hlogy_ge : 300 ≤ Real.log y := by linarith
  have hy_ge3 : 3 ≤ y := by
    have h1 : Real.exp 300 ≤ y := by
      rw [← Real.exp_log hy_pos]
      exact Real.exp_le_exp.mpr hlogy_ge
    have h2 : (3 : ℝ) ≤ Real.exp 300 := by
      linarith [Real.add_one_le_exp 300]
    exact h2.trans h1
  have hy_le_x : y ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x)
  set P_y := resonatorPrimes y
  set P_x := resonatorPrimes x
  set S := P_x \ P_y
  have hPy_sub : P_y ⊆ P_x := resonatorPrimes_mono hy_le_x
  have hS_min : ∀ p ∈ S, y ≤ (p : ℝ) := by
    intro p hp
    rw [Finset.mem_sdiff, mem_resonatorPrimes, mem_resonatorPrimes] at hp
    by_contra! hlt
    exact hp.2 ⟨hp.1.1, Nat.le_floor hlt.le, hp.1.2.2⟩
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ (mem_resonatorPrimes.mp (sdiff_subset hp)).2.2
  have hS_sum_ge : (1 / 2 : ℝ) ≤ (∑ p ∈ S, 1 / (p : ℝ)) - (r : ℝ) / y := by
    have h_hi :=
      EulerProduct.abs_sum_sdiff_prime_one_div_sub_log_div_le (by linarith : 2 ≤ y) hy_le_x
    have hlog_ratio : Real.log (Real.log x / Real.log y) = Real.log 2 := by
      rw [hlogy]
      congr 1
      field_simp [hlogx_pos.ne']
    rw [← resonatorPrimes_def, ← resonatorPrimes_def, hlog_ratio] at h_hi
    have hlog2_ge : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have herr_le : 30 / Real.log y ≤ 0.1 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hr_div_y : (r : ℝ) / y ≤ 0.01 := by
      have h_pow : x ^ (1 / 3 : ℝ) / x ^ (1 / 2 : ℝ) = x ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_sub hx_pos]
        congr 1; norm_num
      have hneg_le : x ^ (-(1 / 6 : ℝ)) ≤ 0.01 := by
        have hexp_neg : Real.exp (-100) ≤ 0.01 := by
          have h3 : (100 : ℝ) + 1 ≤ Real.exp 100 := Real.add_one_le_exp 100
          rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 100)]
          linarith
        calc x ^ (-(1 / 6 : ℝ)) = Real.exp (Real.log x * -(1 / 6 : ℝ)) :=
              Real.rpow_def_of_pos hx_pos _
          _ ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 0.01 := hexp_neg
      calc (r : ℝ) / y ≤ x ^ (1 / 3 : ℝ) / x ^ (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_right hr_le hy_pos.le
        _ = x ^ (-(1 / 6 : ℝ)) := h_pow
        _ ≤ 0.01 := hneg_le
    have hsum_lo : Real.log 2 - 30 / Real.log y ≤ ∑ p ∈ S, 1 / (p : ℝ) := by
      linarith [(abs_le.mp h_hi).1]
    linarith
  have hpow_ge := sum_powersetCard_prod_inv_ge hy_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hS_min r hS_sum_ge
  have hPy_prod_ge : (1 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log x ≤
      ∏ p ∈ P_y, ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν := by
    have hbd := hlm21 y b hy_ge3 hb1
    have hlogy_pos : 0 < Real.log y := by linarith
    have hloglogy_le : Real.log (Real.log y) ≤ Real.log (Real.log x) :=
      Real.log_le_log hlogy_pos (by linarith)
    have herr1 : C₂ * (Real.log (Real.log y) / (b : ℝ)) ≤ 1 / 4 := by
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
      calc C₂ * (Real.log (Real.log y) / (b : ℝ))
          ≤ C₂ * (Real.log (Real.log x) / (b : ℝ)) := by gcongr
        _ = (B₀ * Real.log (Real.log x)) / (4 * (b : ℝ)) := by dsimp only [B₀]; ring
        _ ≤ (b : ℝ) / (4 * (b : ℝ)) := div_le_div_of_nonneg_right hB (by positivity)
        _ = 1 / 4 := by field_simp [hb_pos.ne']
    have herr2 : C₂ * (1 / Real.log y) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ hlogy_pos, hlogy]
      linarith
    have hL_pos : 0 < Real.exp Real.eulerMascheroniConstant * Real.log y :=
      mul_pos (Real.exp_pos _) hlogy_pos
    have hlow := (abs_le.mp hbd).1
    have hcomb : C₂ * (Real.log (Real.log y) / (b : ℝ) + 1 / Real.log y) ≤ 1 / 2 := by
      linarith [mul_add C₂ (Real.log (Real.log y) / (b : ℝ)) (1 / Real.log y)]
    have hprod_lo : (1 / 2 : ℝ) * (Real.exp Real.eulerMascheroniConstant * Real.log y) ≤
        ∏ p ∈ P_y, ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν := by
      nlinarith
    calc (1 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log x
        = (1 / 2 : ℝ) * (Real.exp Real.eulerMascheroniConstant * Real.log y) := by
            rw [hlogy]; ring
      _ ≤ ∏ p ∈ P_y, ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν := hprod_lo
  set P_y_pow := ∏ q ∈ P_y, q ^ (b - 1)
  set P_S := ∏ p ∈ S, p ^ (b - 1)
  have hPy_ne : P_y_pow ≠ 0 :=
    prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (mem_resonatorPrimes.mp (hPy_sub hq)).2.2.ne_zero
  have hPS_ne : P_S ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hS_prime p hp).ne_zero
  have hcop_yS : P_y_pow.Coprime P_S := by
    refine Nat.Coprime.prod_left fun q hq ↦ Nat.Coprime.prod_right fun p hp ↦ ?_
    refine Nat.Coprime.pow (b - 1) (b - 1) ?_
    exact ((mem_resonatorPrimes.mp (hPy_sub hq)).2.2.coprime_iff_not_dvd).mpr fun hdvd ↦ by
      have hqp : q = p :=
        (Nat.prime_dvd_prime_iff_eq (mem_resonatorPrimes.mp (hPy_sub hq)).2.2 (hS_prime p hp)).mp
          hdvd
      exact (Finset.mem_sdiff.mp hp).2 (hqp ▸ hq)
  have hP_eq : resonatorModulus x b = P_y_pow * P_S := by
    rw [resonatorModulus_def, ← prod_sdiff hPy_sub, mul_comm]
  have hk_mem_set : ∀ k₀ ∈ P_y_pow.divisors, ∀ A ∈ S.powersetCard r,
      k₀ * (∏ p ∈ A, p) ∈ resonatorSet x b := by
    intro k₀ hk₀ A hA
    rw [mem_resonatorSet_iff, hP_eq]
    have hA_sub : A ⊆ S := (mem_powersetCard.mp hA).1
    have hkA_dvd : (∏ p ∈ A, p) ∣ P_S := by
      calc (∏ p ∈ A, p) ∣ ∏ p ∈ A, p ^ (b - 1) :=
            Finset.prod_dvd_prod_of_dvd id (fun p ↦ p ^ (b - 1))
              fun p _ ↦ dvd_pow_self p (by omega : b - 1 ≠ 0)
        _ ∣ ∏ p ∈ S, p ^ (b - 1) := Finset.prod_dvd_prod_of_subset _ _ _ hA_sub
    exact Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hk₀) hkA_dvd
  have h_inj : Set.InjOn (fun p : ℕ × Finset ℕ ↦ p.1 * ∏ q ∈ p.2, q)
      ((P_y_pow.divisors ×ˢ S.powersetCard r : Finset _) : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [mem_coe, mem_product, mem_powersetCard] at hp₁ hp₂
    have hnot_dvd_Py : ∀ {q : ℕ}, q ∈ S → ¬ q ∣ P_y_pow := by
      intro q hq hdvd
      have hq_pr := hS_prime q hq
      obtain ⟨t, ht, hqt⟩ := hq_pr.prime.dvd_finsetProd_iff _ |>.mp hdvd
      have hq_dvd_t := hq_pr.prime.dvd_of_dvd_pow hqt
      have hqt_eq := (Nat.prime_dvd_prime_iff_eq hq_pr
        (mem_resonatorPrimes.mp (hPy_sub ht)).2.2).mp hq_dvd_t
      exact (Finset.mem_sdiff.mp hq).2 (hqt_eq ▸ ht)
    have hfilt : ∀ {k₀ : ℕ} {A : Finset ℕ}, k₀ ∈ P_y_pow.divisors → A ⊆ S →
        S.filter (fun q ↦ q ∣ k₀ * ∏ t ∈ A, t) = A := by
      intro k₀ A hk₀ hAS
      ext q
      simp only [mem_filter]
      constructor
      · rintro ⟨hqS, hqdvd⟩
        have hq_pr := hS_prime q hqS
        rcases hq_pr.dvd_mul.mp hqdvd with h1 | h2
        · exact absurd (h1.trans (Nat.dvd_of_mem_divisors hk₀)) (hnot_dvd_Py hqS)
        · obtain ⟨t, htA, hqt⟩ := hq_pr.prime.dvd_finsetProd_iff _ |>.mp h2
          exact ((Nat.prime_dvd_prime_iff_eq hq_pr (hS_prime t (hAS htA))).mp hqt) ▸ htA
      · intro hqA
        exact ⟨hAS hqA, dvd_mul_of_dvd_right (dvd_prod_of_mem _ hqA) k₀⟩
    have hA_eq : p₁.2 = p₂.2 := by
      have heq' : p₁.1 * ∏ q ∈ p₁.2, q = p₂.1 * ∏ q ∈ p₂.2, q := heq
      calc p₁.2 = S.filter (fun q ↦ q ∣ p₁.1 * ∏ t ∈ p₁.2, t) :=
            (hfilt hp₁.1 hp₁.2.1).symm
        _ = S.filter (fun q ↦ q ∣ p₂.1 * ∏ t ∈ p₂.2, t) := by rw [heq']
        _ = p₂.2 := hfilt hp₂.1 hp₂.2.1
    have hprod_pos : 0 < ∏ t ∈ p₁.2, t :=
      prod_pos fun t ht ↦ (hS_prime t (hp₁.2.1 ht)).pos
    have hk_eq : p₁.1 = p₂.1 := by
      have heq' : p₁.1 * ∏ q ∈ p₁.2, q = p₂.1 * ∏ q ∈ p₂.2, q := heq
      rw [← hA_eq] at heq'
      exact Nat.mul_right_cancel hprod_pos heq'
    exact Prod.ext hk_eq hA_eq
  have hcard_rel : ∀ k₀ ∈ P_y_pow.divisors, ∀ A ∈ S.powersetCard r,
      (1 / 2 : ℝ) ^ r * (((resonatorSet x b).filter (fun m ↦ k₀ ∣ m)).card : ℝ) ≤
        (((resonatorSet x b).filter (fun m ↦ k₀ * (∏ p ∈ A, p) ∣ m)).card : ℝ) := by
    intro k₀ hk₀ A hA
    have hA_sub : A ⊆ S := (mem_powersetCard.mp hA).1
    have hA_card : A.card = r := (mem_powersetCard.mp hA).2
    set k_A := ∏ p ∈ A, p
    have hkA_pos : 0 < k_A := prod_pos fun p hp ↦ (hS_prime p (hA_sub hp)).pos
    set P_A_pow := ∏ p ∈ A, p ^ (b - 1)
    set P_A_sub := ∏ p ∈ A, p ^ (b - 2)
    set P_SA := ∏ p ∈ S \ A, p ^ (b - 1)
    have hPA_ne : P_A_pow ≠ 0 :=
      prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hS_prime p (hA_sub hp)).ne_zero
    have hPA_sub_ne : P_A_sub ≠ 0 :=
      prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hS_prime p (hA_sub hp)).ne_zero
    have hPSA_ne : P_SA ≠ 0 :=
      prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hS_prime p (sdiff_subset hp)).ne_zero
    have hPA_eq : P_A_pow = k_A * P_A_sub := by
      have hterm : ∀ p ∈ A, p ^ (b - 1) = p * p ^ (b - 2) := fun p _ ↦ by
        rw [← pow_succ']
        congr 1
        omega
      calc P_A_pow = ∏ p ∈ A, (p * p ^ (b - 2)) := prod_congr rfl hterm
        _ = k_A * P_A_sub := prod_mul_distrib
    have hPS_split : P_S = P_A_pow * P_SA := by
      dsimp only [P_S, P_A_pow, P_SA]
      rw [← prod_sdiff hA_sub, mul_comm]
    have hcop_ASA : P_A_pow.Coprime P_SA := by
      refine Nat.Coprime.prod_left fun p hp ↦ Nat.Coprime.prod_right fun q hq ↦ ?_
      refine Nat.Coprime.pow (b - 1) (b - 1) ?_
      exact ((hS_prime p (hA_sub hp)).coprime_iff_not_dvd).mpr fun hdvd ↦ by
        have hpq := (Nat.prime_dvd_prime_iff_eq (hS_prime p (hA_sub hp))
          (hS_prime q (sdiff_subset hq))).mp hdvd
        exact (Finset.mem_sdiff.mp hq).2 (hpq ▸ hp)
    have hkA_dvd_PA : k_A ∣ P_A_pow := hPA_eq ▸ dvd_mul_right k_A P_A_sub
    have hkA_dvd_PS : k_A ∣ P_S := hPS_split ▸ dvd_mul_of_dvd_left hkA_dvd_PA P_SA
    have hcard_PA_filt :
        (P_A_pow.divisors.filter (fun m ↦ k_A ∣ m)).card = P_A_sub.divisors.card := by
      refine card_nbij' (fun m ↦ m / k_A) (fun d ↦ k_A * d) ?_ ?_ ?_ ?_
      · intro m hm
        rw [mem_coe, mem_filter, Nat.mem_divisors] at hm
        have hm_eq : k_A * (m / k_A) = m := Nat.mul_div_cancel' hm.2
        have hd_dvd : k_A * (m / k_A) ∣ k_A * P_A_sub := by
          rw [hm_eq, ← hPA_eq]
          exact hm.1.1
        exact mem_coe.mpr (Nat.mem_divisors.mpr
          ⟨(Nat.mul_dvd_mul_iff_left hkA_pos).mp hd_dvd, hPA_sub_ne⟩)
      · intro d hd
        rw [mem_coe, Nat.mem_divisors] at hd
        exact mem_coe.mpr (mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hPA_eq ▸ Nat.mul_dvd_mul_left k_A hd.1, hPA_ne⟩,
            dvd_mul_right k_A d⟩)
      · intro m hm
        rw [mem_coe, mem_filter] at hm
        exact Nat.mul_div_cancel' hm.2
      · intro d _
        exact Nat.mul_div_right d hkA_pos
    have hcard_PA_sub : P_A_sub.divisors.card = (b - 1) ^ r := by
      have hsum := EulerProduct.sum_divisors_prod_pow_eq_prod_Iic
        (f := fun _ : ℕ ↦ (1 : ℕ)) rfl (fun _ ↦ (mul_one 1).symm)
        (F := A) (fun p hp ↦ hS_prime p (hA_sub hp)) (fun _ ↦ b - 2)
      simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Iic, prod_const] at hsum
      rwa [show b - 2 + 1 = b - 1 by omega, hA_card] at hsum
    have hcard_PSA : P_SA.divisors.card = b ^ (S \ A).card := by
      have hsum := EulerProduct.sum_divisors_prod_pow_eq_prod_Iic
        (f := fun _ : ℕ ↦ (1 : ℕ)) rfl (fun _ ↦ (mul_one 1).symm)
        (F := S \ A) (fun p hp ↦ hS_prime p (sdiff_subset hp)) (fun _ ↦ b - 1)
      simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Iic, prod_const] at hsum
      rwa [show b - 1 + 1 = b by omega] at hsum
    have hcard_PS : P_S.divisors.card = b ^ S.card := by
      have hsum := EulerProduct.sum_divisors_prod_pow_eq_prod_Iic
        (f := fun _ : ℕ ↦ (1 : ℕ)) rfl (fun _ ↦ (mul_one 1).symm)
        (F := S) (fun p hp ↦ hS_prime p hp) (fun _ ↦ b - 1)
      simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Iic, prod_const] at hsum
      rwa [show b - 1 + 1 = b by omega] at hsum
    have hsplit_num := card_divisors_filter_mul_dvd hcop_yS hPy_ne hPS_ne
      (Nat.dvd_of_mem_divisors hk₀) hkA_dvd_PS
    have hsplit_den := card_divisors_filter_mul_dvd hcop_yS hPy_ne hPS_ne
      (Nat.dvd_of_mem_divisors hk₀) (one_dvd P_S)
    have hsplit_PS := card_divisors_filter_mul_dvd hcop_ASA hPA_ne hPSA_ne hkA_dvd_PA (one_dvd P_SA)
    rw [← hP_eq, ← resonatorSet_def] at hsplit_num hsplit_den
    rw [← hPS_split, mul_one] at hsplit_PS
    simp only [one_dvd, filter_true, hcard_PA_filt, hcard_PA_sub, hcard_PSA] at hsplit_PS
    simp only [mul_one, one_dvd, filter_true, hcard_PS] at hsplit_den
    rw [hsplit_PS] at hsplit_num
    have hcard_S : S.card = r + (S \ A).card := by
      have := card_sdiff_add_card_eq_card hA_sub
      omega
    have hnat_eq : b ^ r * ((resonatorSet x b).filter (fun m ↦ k₀ * k_A ∣ m)).card =
        (b - 1) ^ r * ((resonatorSet x b).filter (fun m ↦ k₀ ∣ m)).card := by
      rw [hsplit_num, hsplit_den, hcard_S, pow_add]
      ring
    have hreal_eq : ((b : ℝ) ^ r) *
          (((resonatorSet x b).filter (fun m ↦ k₀ * k_A ∣ m)).card : ℝ) =
        (((b : ℝ) - 1) ^ r) * (((resonatorSet x b).filter (fun m ↦ k₀ ∣ m)).card : ℝ) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hnat_eq
      push_cast [hb2, (by omega : 1 ≤ b)] at hcast
      exact hcast
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have hratio : (1 / 2 : ℝ) ^ r ≤ (((b : ℝ) - 1) / (b : ℝ)) ^ r := by
      refine pow_le_pow_left₀ (by norm_num) ?_ r
      rw [le_div_iff₀ hb_pos]
      have hb2R : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
      linarith
    have hdiv_eq : (((resonatorSet x b).filter (fun m ↦ k₀ * k_A ∣ m)).card : ℝ) =
        (((b : ℝ) - 1) / (b : ℝ)) ^ r *
          (((resonatorSet x b).filter (fun m ↦ k₀ ∣ m)).card : ℝ) := by
      rw [div_pow]
      have hbr_ne : (b : ℝ) ^ r ≠ 0 := pow_ne_zero r hb_pos.ne'
      field_simp [hbr_ne]
      linarith [hreal_eq]
    rw [hdiv_eq]
    gcongr
  have hlog_ge : ∀ k₀ ∈ P_y_pow.divisors, ∀ A ∈ S.powersetCard r,
      (((r : ℝ) / 2) * Real.log x) ^ ℓ ≤
        (Real.log ((k₀ * ∏ p ∈ A, p : ℕ) : ℝ)) ^ ℓ := by
    intro k₀ hk₀ A hA
    have hk₀_ge1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hk₀
    have hA_sub : A ⊆ S := (mem_powersetCard.mp hA).1
    have hA_card : A.card = r := (mem_powersetCard.mp hA).2
    have hyr_le : y ^ r ≤ ((∏ p ∈ A, p : ℕ) : ℝ) := by
      have hprod_le : ∏ _p ∈ A, y ≤ ∏ p ∈ A, (p : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hy_pos.le) fun p hp ↦ hS_min p (hA_sub hp)
      calc y ^ r = ∏ _p ∈ A, y := by rw [prod_const, hA_card]
        _ ≤ ∏ p ∈ A, (p : ℝ) := hprod_le
        _ = ((∏ p ∈ A, p : ℕ) : ℝ) := by push_cast; rfl
    have hyr_eq : y ^ r = x ^ ((r : ℝ) / 2) := by
      dsimp only [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      congr 1; ring
    have hxr_pos : 0 < x ^ ((r : ℝ) / 2) := Real.rpow_pos_of_pos hx_pos _
    have hxr_le : x ^ ((r : ℝ) / 2) ≤ ((k₀ * ∏ p ∈ A, p : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      calc x ^ ((r : ℝ) / 2) = 1 * y ^ r := by rw [one_mul, hyr_eq]
        _ ≤ (k₀ : ℝ) * ((∏ p ∈ A, p : ℕ) : ℝ) :=
            mul_le_mul hk₀_ge1 hyr_le (pow_nonneg hy_pos.le r) (by positivity)
    have hlog_sub : ((r : ℝ) / 2) * Real.log x ≤ Real.log ((k₀ * ∏ p ∈ A, p : ℕ) : ℝ) := by
      calc ((r : ℝ) / 2) * Real.log x = Real.log (x ^ ((r : ℝ) / 2)) :=
            (Real.log_rpow hx_pos _).symm
        _ ≤ Real.log ((k₀ * ∏ p ∈ A, p : ℕ) : ℝ) := Real.log_le_log hxr_pos hxr_le
    exact pow_le_pow_left₀ (by positivity) hlog_sub ℓ
  set T_img := (P_y_pow.divisors ×ˢ S.powersetCard r).image
    (fun p : ℕ × Finset ℕ ↦ p.1 * ∏ q ∈ p.2, q)
  have hT_sub : T_img ⊆ resonatorSet x b := by
    intro k hk
    rw [mem_image] at hk
    rcases hk with ⟨⟨k₀, A⟩, hp, rfl⟩
    rw [mem_product] at hp
    exact hk_mem_set k₀ hp.1 A hp.2
  have hsum_img_le : ∑ k ∈ T_img, ((Real.log (k : ℝ)) ^ ℓ / (k : ℝ)) *
        (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ) ≤
      resonatorWeightedSum x b ℓ := by
    rw [resonatorWeightedSum_eq_sum_k]
    refine sum_le_sum_of_subset_of_nonneg hT_sub fun k _ _ ↦ ?_
    exact mul_nonneg (div_nonneg (pow_nonneg (Real.log_natCast_nonneg k) ℓ) (Nat.cast_nonneg k))
      (Nat.cast_nonneg _)
  have hsum_prod :
      ∑ k ∈ T_img, ((Real.log (k : ℝ)) ^ ℓ / (k : ℝ)) *
          (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ) =
        ∑ k₀ ∈ P_y_pow.divisors, ∑ A ∈ S.powersetCard r,
          ((Real.log ((k₀ * ∏ p ∈ A, p : ℕ) : ℝ)) ^ ℓ / ((k₀ * ∏ p ∈ A, p : ℕ) : ℝ)) *
            (((resonatorSet x b).filter (fun m ↦ k₀ * (∏ p ∈ A, p) ∣ m)).card : ℝ) := by
    rw [sum_image h_inj, sum_product]
  have hterm_ge :
      ∑ k₀ ∈ P_y_pow.divisors, ∑ A ∈ S.powersetCard r,
          ((Real.log ((k₀ * ∏ p ∈ A, p : ℕ) : ℝ)) ^ ℓ / ((k₀ * ∏ p ∈ A, p : ℕ) : ℝ)) *
            (((resonatorSet x b).filter (fun m ↦ k₀ * (∏ p ∈ A, p) ∣ m)).card : ℝ) ≥
        (((r : ℝ) / 2) * Real.log x) ^ ℓ * (1 / 2 : ℝ) ^ r *
          (∑ k₀ ∈ P_y_pow.divisors, (1 / (k₀ : ℝ)) *
            (((resonatorSet x b).filter (fun m ↦ k₀ ∣ m)).card : ℝ)) *
          (∑ A ∈ S.powersetCard r, ∏ p ∈ A, (1 / (p : ℝ))) := by
    have hfac : (((r : ℝ) / 2) * Real.log x) ^ ℓ * (1 / 2 : ℝ) ^ r *
          (∑ k₀ ∈ P_y_pow.divisors, (1 / (k₀ : ℝ)) *
            (((resonatorSet x b).filter (fun m ↦ k₀ ∣ m)).card : ℝ)) *
          (∑ A ∈ S.powersetCard r, ∏ p ∈ A, (1 / (p : ℝ))) =
        ∑ k₀ ∈ P_y_pow.divisors, ∑ A ∈ S.powersetCard r,
          ((((r : ℝ) / 2) * Real.log x) ^ ℓ / ((k₀ * ∏ p ∈ A, p : ℕ) : ℝ)) *
            ((1 / 2 : ℝ) ^ r * (((resonatorSet x b).filter (fun m ↦ k₀ ∣ m)).card : ℝ)) := by
      rw [mul_assoc ((((r : ℝ) / 2) * Real.log x) ^ ℓ * (1 / 2 : ℝ) ^ r), sum_mul]
      simp_rw [mul_sum]
      refine sum_congr rfl fun k₀ _ ↦ sum_congr rfl fun A _ ↦ ?_
      have hprod_cast : ((∏ p ∈ A, p : ℕ) : ℝ) = ∏ p ∈ A, (p : ℝ) := by push_cast; rfl
      rw [Nat.cast_mul, hprod_cast, one_div, Finset.prod_div_distrib]
      simp only [prod_const_one, one_div]
      ring
    rw [hfac]
    refine sum_le_sum fun k₀ hk₀ ↦ sum_le_sum fun A hA ↦ ?_
    have hlog := hlog_ge k₀ hk₀ A hA
    have hcard := hcard_rel k₀ hk₀ A hA
    have hk_pos : (0 : ℝ) < ((k₀ * ∏ p ∈ A, p : ℕ) : ℝ) := by
      refine Nat.cast_pos.mpr (mul_pos (Nat.pos_of_mem_divisors hk₀) ?_)
      exact prod_pos fun p hp ↦ (hS_prime p ((mem_powersetCard.mp hA).1 hp)).pos
    have hdiv_le : (((r : ℝ) / 2) * Real.log x) ^ ℓ / ((k₀ * ∏ p ∈ A, p : ℕ) : ℝ) ≤
        (Real.log ((k₀ * ∏ p ∈ A, p : ℕ) : ℝ)) ^ ℓ / ((k₀ * ∏ p ∈ A, p : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hlog hk_pos.le
    exact mul_le_mul hdiv_le hcard (by positivity) (by positivity)
  have hsum_y_eq := sum_divisors_mul_card_eq_card_mul_prod hb1 hPy_sub
  change ∑ k₀ ∈ P_y_pow.divisors, (1 / (k₀ : ℝ)) *
      (((resonatorSet x b).filter (fun m ↦ k₀ ∣ m)).card : ℝ) =
    ((resonatorSet x b).card : ℝ) *
      ∏ p ∈ P_y, ∑ ν ∈ range b, (1 - (ν : ℝ) / (b : ℝ)) / (p : ℝ) ^ ν at hsum_y_eq
  have hcard_pos : (0 : ℝ) < ((resonatorSet x b).card : ℝ) := by
    rw [resonatorSet_card hb1]
    exact Nat.cast_pos.mpr (pow_pos (by omega) _)
  have hcomb : ((resonatorSet x b).card : ℝ) *
      ((1 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log x *
        ((1 / 4 : ℝ) ^ r / (r.factorial : ℝ)) * (((r : ℝ) / 2) * Real.log x) ^ ℓ) ≤
      resonatorWeightedSum x b ℓ := by
    have hprod1 :
        ((resonatorSet x b).card : ℝ) *
            ((1 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log x) ≤
          ∑ k₀ ∈ P_y_pow.divisors, (1 / (k₀ : ℝ)) *
            (((resonatorSet x b).filter (fun m ↦ k₀ ∣ m)).card : ℝ) := by
      rw [hsum_y_eq]
      exact mul_le_mul_of_nonneg_left hPy_prod_ge hcard_pos.le
    have hquarter : (1 / 4 : ℝ) ^ r = (1 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ r := by
      rw [← mul_pow]; norm_num
    have hmid1 :
        (((r : ℝ) / 2) * Real.log x) ^ ℓ * (1 / 2 : ℝ) ^ r *
            (((resonatorSet x b).card : ℝ) *
              ((1 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log x)) *
            ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ)) ≤
          (((r : ℝ) / 2) * Real.log x) ^ ℓ * (1 / 2 : ℝ) ^ r *
            (∑ k₀ ∈ P_y_pow.divisors, (1 / (k₀ : ℝ)) *
              (((resonatorSet x b).filter (fun m ↦ k₀ ∣ m)).card : ℝ)) *
            ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ)) := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod1 (by positivity)) (by positivity)
    have hmid2 :
        (((r : ℝ) / 2) * Real.log x) ^ ℓ * (1 / 2 : ℝ) ^ r *
            (∑ k₀ ∈ P_y_pow.divisors, (1 / (k₀ : ℝ)) *
              (((resonatorSet x b).filter (fun m ↦ k₀ ∣ m)).card : ℝ)) *
            ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ)) ≤
          (((r : ℝ) / 2) * Real.log x) ^ ℓ * (1 / 2 : ℝ) ^ r *
            (∑ k₀ ∈ P_y_pow.divisors, (1 / (k₀ : ℝ)) *
              (((resonatorSet x b).filter (fun m ↦ k₀ ∣ m)).card : ℝ)) *
            (∑ A ∈ S.powersetCard r, ∏ p ∈ A, (1 / (p : ℝ))) := by
      refine mul_le_mul_of_nonneg_left hpow_ge ?_
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ by positivity)
    calc ((resonatorSet x b).card : ℝ) *
          ((1 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log x *
            ((1 / 4 : ℝ) ^ r / (r.factorial : ℝ)) * (((r : ℝ) / 2) * Real.log x) ^ ℓ)
        = (((r : ℝ) / 2) * Real.log x) ^ ℓ * (1 / 2 : ℝ) ^ r *
            (((resonatorSet x b).card : ℝ) *
              ((1 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log x)) *
            ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ)) := by
          rw [hquarter]; ring
      _ ≤ (((r : ℝ) / 2) * Real.log x) ^ ℓ * (1 / 2 : ℝ) ^ r *
            (∑ k₀ ∈ P_y_pow.divisors, (1 / (k₀ : ℝ)) *
              (((resonatorSet x b).filter (fun m ↦ k₀ ∣ m)).card : ℝ)) *
            (∑ A ∈ S.powersetCard r, ∏ p ∈ A, (1 / (p : ℝ))) := hmid1.trans hmid2
      _ ≤ resonatorWeightedSum x b ℓ := hterm_ge.trans (hsum_prod ▸ hsum_img_le)
  have h8_le : (1 / 8 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log x *
        ((1 / 4 : ℝ) ^ r / (r.factorial : ℝ)) * (((r : ℝ) / 2) * Real.log x) ^ ℓ ≤
      (1 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log x *
        ((1 / 4 : ℝ) ^ r / (r.factorial : ℝ)) * (((r : ℝ) / 2) * Real.log x) ^ ℓ := by
    have hfactor_nn : 0 ≤ Real.exp Real.eulerMascheroniConstant * Real.log x *
        ((1 / 4 : ℝ) ^ r / (r.factorial : ℝ)) * (((r : ℝ) / 2) * Real.log x) ^ ℓ := by positivity
    linarith
  have hdiv : ((1 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log x *
        ((1 / 4 : ℝ) ^ r / (r.factorial : ℝ)) * (((r : ℝ) / 2) * Real.log x) ^ ℓ) ≤
      resonatorWeightedSum x b ℓ / ((resonatorSet x b).card : ℝ) := by
    refine (le_div_iff₀ hcard_pos).mpr ?_
    rw [mul_comm]
    exact hcomb
  exact h8_le.trans hdiv

private lemma sum_Icc_bucket_sdiff_telescope (x : ℝ) (b J : ℕ) (hx : 1 ≤ x) (f : ℕ → ℝ) :
    ∀ N : ℕ, (∑ j ∈ Icc 1 N, ∑ k ∈ resonatorBucket x b J j \ resonatorBucket x b J (j - 1), f k) =
      (∑ k ∈ resonatorBucket x b J N, f k) - ∑ k ∈ resonatorBucket x b J 0, f k := by
  intro N
  induction N with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    have hsub := resonatorBucket_subset_of_le hx b J (by omega : m ≤ m + 1)
    have hsdiff := sum_sdiff_eq_sub hsub (f := f)
    simp only [Nat.add_sub_cancel] at hsdiff ⊢
    linarith

/-- Uniformly for $x \ge 3$, $b \ge 1$, $J \ge 1$, and $\ell \ge 0$, there exists an absolute
constant $C > 0$ such that
$\frac{1}{|\mathcal{M}|} \mathcal{S}(x; b, \ell) \ge
\frac{e^\gamma}{\ell + 1} (1 - C (\frac{1}{J} + \frac{J \log_2 x}{b} + \frac{J^2}{\log x}))
(\log x)^{\ell + 1}$. -/
theorem resonatorWeightedSum_div_card_ge :
    ∃ C > (0 : ℝ), ∀ (x : ℝ) (b J ℓ : ℕ),
      3 ≤ x → 1 ≤ b → 1 ≤ J →
      (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) *
          (1 - C * (1 / (J : ℝ) + (J : ℝ) * Real.log (Real.log x) / (b : ℝ) +
            (J : ℝ) ^ 2 / Real.log x)) * (Real.log x) ^ (ℓ + 1) ≤
        resonatorWeightedSum x b ℓ / ((resonatorSet x b).card : ℝ) := by
  obtain ⟨X₀, hX₀_ge, B₀, hB₀_pos, hpowerset⟩ :=
    exists_resonatorWeightedSum_div_card_ge_of_powerset
  obtain ⟨C_diff, hC_diff_pos, hbucket⟩ := abs_bucket_sum_div_card_sub_le
  set C : ℝ := max (Real.log X₀) (max (max B₀ 1) (max 16 (2 * C_diff)))
  have hlogX₀_ge : 600 ≤ Real.log X₀ := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 600) hX₀_ge
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun x b J ℓ hx3 hb1 hJ1 ↦ ?_⟩
  set err : ℝ := 1 / (J : ℝ) + (J : ℝ) * Real.log (Real.log x) / (b : ℝ) +
    (J : ℝ) ^ 2 / Real.log x
  have hlogx_gt1 : 1 < Real.log x := by
    have he : Real.exp 1 < x := Real.exp_one_lt_d9.trans_le (by linarith)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he
  have hlogx_pos : 0 < Real.log x := by linarith
  have hloglogx_pos : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have herr_pos : 0 < err := by positivity
  by_cases hsign : 1 - C * err ≤ 0
  · have hLHS_le : (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * (1 - C * err) *
        (Real.log x) ^ (ℓ + 1) ≤ 0 := by
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (pow_nonneg hlogx_pos.le _)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsign
    have hRHS_nn : 0 ≤ resonatorWeightedSum x b ℓ / ((resonatorSet x b).card : ℝ) :=
      div_nonneg (resonatorWeightedSum_nonneg x b ℓ) (Nat.cast_nonneg _)
    exact hLHS_le.trans hRHS_nn
  · push Not at hsign
    have hCerr_lt : C * err < 1 := by linarith
    have hC_logX₀ : Real.log X₀ ≤ C := le_max_left _ _
    have hC_B₀ : B₀ ≤ C := (le_max_left B₀ 1).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hC_1 : 1 ≤ C := (le_max_right B₀ 1).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hC_16 : 16 ≤ C := (le_max_left 16 _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hC_2Cdiff : 2 * C_diff ≤ C :=
      (le_max_right 16 _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hJ_ge16 : (16 : ℝ) < (J : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ (J : ℝ) * Real.log (Real.log x) / (b : ℝ) +
          (J : ℝ) ^ 2 / Real.log x := by positivity
      have h1 : C * (1 / (J : ℝ)) < 1 := by
        have hpart : 1 / (J : ℝ) ≤ err := by dsimp only [err]; linarith
        linarith [mul_le_mul_of_nonneg_left hpart hC_pos.le]
      rw [mul_one_div, div_lt_one hJ_pos] at h1
      linarith
    have hX₀_le_x : X₀ ≤ x := by
      have hnonneg : (0 : ℝ) ≤ 1 / (J : ℝ) + (J : ℝ) * Real.log (Real.log x) / (b : ℝ) := by
        positivity
      have h1 : C * ((J : ℝ) ^ 2 / Real.log x) < 1 := by
        have hpart : (J : ℝ) ^ 2 / Real.log x ≤ err := by dsimp only [err]; linarith
        linarith [mul_le_mul_of_nonneg_left hpart hC_pos.le]
      have hJ_sq : (1 : ℝ) ≤ (J : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
        nlinarith
      have h2 : C / Real.log x ≤ C * ((J : ℝ) ^ 2 / Real.log x) := by
        rw [← mul_one_div C]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hJ_sq hlogx_pos.le) hC_pos.le
      have h3 : Real.log X₀ ≤ Real.log x := by
        have : C < Real.log x := (div_lt_one hlogx_pos).mp (h2.trans_lt h1)
        linarith
      rw [← Real.exp_log ((Real.exp_pos 600).trans_le hX₀_ge),
        ← Real.exp_log (by linarith : 0 < x)]
      exact Real.exp_le_exp.mpr h3
    have hB_le_b : B₀ * Real.log (Real.log x) ≤ (b : ℝ) ∧ 2 ≤ b := by
      have hnonneg : (0 : ℝ) ≤ 1 / (J : ℝ) + (J : ℝ) ^ 2 / Real.log x := by positivity
      have h1 : C * ((J : ℝ) * Real.log (Real.log x) / (b : ℝ)) < 1 := by
        have hpart : (J : ℝ) * Real.log (Real.log x) / (b : ℝ) ≤ err := by
          dsimp only [err]; linarith
        linarith [mul_le_mul_of_nonneg_left hpart hC_pos.le]
      have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      have h2 : max B₀ 1 * Real.log (Real.log x) ≤ C * ((J : ℝ) * Real.log (Real.log x)) := by
        have hC_max : max B₀ 1 ≤ C := max_le hC_B₀ hC_1
        calc max B₀ 1 * Real.log (Real.log x)
            ≤ C * Real.log (Real.log x) := by gcongr
          _ = C * (1 * Real.log (Real.log x)) := by ring
          _ ≤ C * ((J : ℝ) * Real.log (Real.log x)) := by gcongr
      have hlt_b : max B₀ 1 * Real.log (Real.log x) < (b : ℝ) := by
        rw [mul_div_assoc', div_lt_one hb_pos] at h1
        linarith
      have hlogx600 : 600 ≤ Real.log x := by
        have := Real.log_le_log (Real.exp_pos 600) (hX₀_ge.trans hX₀_le_x)
        simpa [Real.log_exp] using this
      have hexp2 : Real.exp 2 < 600 := by
        have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have h2eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        have hpos1 : 0 < Real.exp 1 := Real.exp_pos 1
        rw [h2eq]
        nlinarith
      have hll_gt2 : 2 < Real.log (Real.log x) := by
        have : Real.exp 2 < Real.log x := hexp2.trans_le hlogx600
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) this
      have hb2R : (2 : ℝ) < (b : ℝ) := by
        have : 1 * Real.log (Real.log x) ≤ max B₀ 1 * Real.log (Real.log x) :=
          mul_le_mul_of_nonneg_right (le_max_right B₀ 1) hloglogx_pos.le
        linarith
      have hb2 : 2 ≤ b := by
        by_contra hb_lt
        have hb_eq : b = 1 := by omega
        rw [hb_eq] at hb2R
        norm_num at hb2R
      exact ⟨(mul_le_mul_of_nonneg_right (le_max_left B₀ 1) hloglogx_pos.le).trans hlt_b.le, hb2⟩
    by_cases hℓ : 16 ≤ ℓ
    · have h4_le : (4 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
        have hx600 : Real.exp 600 ≤ x := hX₀_ge.trans hX₀_le_x
        have hx_pos : 0 < x := (Real.exp_pos 600).trans_le hx600
        have hlogx600 : 600 ≤ Real.log x := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 600) hx600
        have hexp200 : Real.exp 200 ≤ x ^ (1 / 3 : ℝ) := by
          rw [Real.rpow_def_of_pos hx_pos]
          exact Real.exp_le_exp.mpr (by linarith)
        linarith [Real.add_one_le_exp 200]
      have hpow := hpowerset x b 4 ℓ hX₀_le_x hB_le_b.1 hB_le_b.2 (by omega) h4_le
      have hnum_ge : (49152 : ℝ) ≤ ((ℓ : ℝ) + 1) * (2 : ℝ) ^ ℓ := by
        have h2pow : (2 : ℝ) ^ (16 : ℕ) ≤ (2 : ℝ) ^ ℓ :=
          pow_le_pow_right₀ (by norm_num) hℓ
        have hℓ17 : (17 : ℝ) ≤ (ℓ : ℝ) + 1 := by exact_mod_cast (by omega : 17 ≤ ℓ + 1)
        calc (49152 : ℝ) ≤ 17 * (2 : ℝ) ^ (16 : ℕ) := by norm_num
          _ ≤ ((ℓ : ℝ) + 1) * (2 : ℝ) ^ ℓ := mul_le_mul hℓ17 h2pow (by positivity) (by positivity)
      have hmain :
          (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * (Real.log x) ^ (ℓ + 1) ≤
          (1 / 8 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log x *
            ((1 / 4 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) * (((4 : ℕ) : ℝ) / 2 * Real.log x) ^ ℓ := by
        have hfact4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
        have hℓ1_ne : (ℓ : ℝ) + 1 ≠ 0 := by positivity
        have heq_rhs : (1 / 8 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log x *
              ((1 / 4 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) *
              (((4 : ℕ) : ℝ) / 2 * Real.log x) ^ ℓ =
            (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) *
              ((((ℓ : ℝ) + 1) * (2 : ℝ) ^ ℓ) / 49152) * (Real.log x) ^ (ℓ + 1) := by
          rw [hfact4]
          have h4div : (((4 : ℕ) : ℝ) / 2) = 2 := by norm_num
          rw [h4div, mul_pow, pow_succ']
          field_simp [hℓ1_ne]
          ring
        rw [heq_rhs]
        have hge1 : 1 ≤ (((ℓ : ℝ) + 1) * (2 : ℝ) ^ ℓ) / 49152 :=
          (one_le_div (by norm_num)).mpr hnum_ge
        calc (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * (Real.log x) ^ (ℓ + 1)
            = (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * 1 *
                (Real.log x) ^ (ℓ + 1) := by ring
          _ ≤ (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) *
                ((((ℓ : ℝ) + 1) * (2 : ℝ) ^ ℓ) / 49152) * (Real.log x) ^ (ℓ + 1) := by gcongr
      have h1_ge : 1 - C * err ≤ 1 := by linarith [mul_pos hC_pos herr_pos]
      have hLHS_le : (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * (1 - C * err) *
            (Real.log x) ^ (ℓ + 1) ≤
          (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * (Real.log x) ^ (ℓ + 1) := by
        have hpos1 : 0 ≤ Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1) := by positivity
        have hpos2 : 0 ≤ (Real.log x) ^ (ℓ + 1) := pow_nonneg hlogx_pos.le _
        calc (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * (1 - C * err) *
              (Real.log x) ^ (ℓ + 1)
            ≤ (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * 1 *
                (Real.log x) ^ (ℓ + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_ge hpos1) hpos2
          _ = (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * (Real.log x) ^ (ℓ + 1) := by
              ring
      exact hLHS_le.trans (hmain.trans hpow)
    · have hℓ_le15 : ℓ ≤ 15 := by omega
      have hcard_pos : (0 : ℝ) < ((resonatorSet x b).card : ℝ) := by
        rw [resonatorSet_card hb1]
        exact Nat.cast_pos.mpr (pow_pos (by omega) _)
      set L : ℝ := Real.exp Real.eulerMascheroniConstant * Real.log x
      have hL_pos : 0 < L := mul_pos (Real.exp_pos _) hlogx_pos
      set F : ℕ → ℝ := fun i ↦ (∑ k ∈ resonatorBucket x b J i, (1 / (k : ℝ)) *
        (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ)) / ((resonatorSet x b).card : ℝ)
      set δ : ℝ := 2 * C_diff * ((J : ℝ) * Real.log (Real.log x) / (b : ℝ) +
        (J : ℝ) ^ 2 / Real.log x)
      have hF_diff : ∀ j ∈ Icc 1 J, (1 / (J : ℝ)) * (1 - δ) * L ≤ F j - F (j - 1) := by
        intro j hj
        rw [mem_Icc] at hj
        have hb1_i := abs_le.mp (hbucket x b J j hx3 hb1 hJ1 hj.2)
        have hb2_i := abs_le.mp (hbucket x b J (j - 1) hx3 hb1 hJ1 (by omega))
        have hF1 : -(C_diff * (Real.log (Real.log x) / (b : ℝ) + (J : ℝ) / Real.log x) * L) ≤
            F j - ((j : ℝ) / (J : ℝ)) * L := by
          simpa only [F, L, mul_assoc] using hb1_i.1
        have hF2 : F (j - 1) - (((j - 1 : ℕ) : ℝ) / (J : ℝ)) * L ≤
            C_diff * (Real.log (Real.log x) / (b : ℝ) + (J : ℝ) / Real.log x) * L := by
          simpa only [F, L, mul_assoc] using hb2_i.2
        have hj_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by simp [hj.1]
        rw [hj_cast] at hF2
        have hdiff_sub : ((j : ℝ) / (J : ℝ)) * L - ((j : ℝ) - 1) / (J : ℝ) * L =
            (1 / (J : ℝ)) * L := by ring
        have herr_eq :
            2 * C_diff * (Real.log (Real.log x) / (b : ℝ) + (J : ℝ) / Real.log x) * L =
              (1 / (J : ℝ)) * δ * L := by
          dsimp only [δ]
          field_simp [hJ_pos.ne']
        have hlo : (1 / (J : ℝ)) * L - (1 / (J : ℝ)) * δ * L ≤ F j - F (j - 1) := by
          calc (1 / (J : ℝ)) * L - (1 / (J : ℝ)) * δ * L
              = (((j : ℝ) / (J : ℝ)) * L - C_diff * (Real.log (Real.log x) / (b : ℝ) +
                  (J : ℝ) / Real.log x) * L) -
                ((((j : ℝ) - 1) / (J : ℝ)) * L + C_diff * (Real.log (Real.log x) / (b : ℝ) +
                  (J : ℝ) / Real.log x) * L) := by
                rw [← herr_eq]; ring
            _ ≤ F j - F (j - 1) := sub_le_sub (by linarith) (by linarith)
        linarith
      have hx1 : 1 ≤ x := by linarith
      have hF_diff_eq : ∀ j ∈ Icc 1 J, F j - F (j - 1) =
          (∑ k ∈ resonatorBucket x b J j \ resonatorBucket x b J (j - 1), (1 / (k : ℝ)) *
            (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ)) /
            ((resonatorSet x b).card : ℝ) := by
        intro j hj
        rw [mem_Icc] at hj
        have hsub := resonatorBucket_subset_of_le hx1 b J (by omega : j - 1 ≤ j)
        rw [← sub_div, ← sum_sdiff_eq_sub hsub]
      have hS_lower :
          (Real.log x) ^ ℓ * ∑ j ∈ Icc 1 J, (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ * (F j - F (j - 1)) ≤
            resonatorWeightedSum x b ℓ / ((resonatorSet x b).card : ℝ) := by
        have htel := sum_Icc_bucket_sdiff_telescope x b J hx1
          (fun k ↦ ((Real.log (k : ℝ)) ^ ℓ / (k : ℝ)) *
            (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ)) J
        rw [resonatorBucket_self x b hJ1, resonatorBucket_zero] at htel
        have hM0_nn : 0 ≤ ∑ k ∈ ({1} : Finset ℕ), ((Real.log (k : ℝ)) ^ ℓ / (k : ℝ)) *
            (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ) := by
          refine sum_nonneg fun k _ ↦ mul_nonneg (div_nonneg (pow_nonneg
            (Real.log_natCast_nonneg k) ℓ) (Nat.cast_nonneg k)) (Nat.cast_nonneg _)
        have hsum_ge :
            ∑ j ∈ Icc 1 J, ∑ k ∈ resonatorBucket x b J j \ resonatorBucket x b J (j - 1),
                ((Real.log (k : ℝ)) ^ ℓ / (k : ℝ)) *
                  (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ) ≤
              resonatorWeightedSum x b ℓ := by
          rw [resonatorWeightedSum_eq_sum_k]
          linarith
        have hbucket_pow : ∀ j ∈ Icc 1 J,
            (Real.log x) ^ ℓ * (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ * (F j - F (j - 1)) *
                ((resonatorSet x b).card : ℝ) ≤
              ∑ k ∈ resonatorBucket x b J j \ resonatorBucket x b J (j - 1),
                ((Real.log (k : ℝ)) ^ ℓ / (k : ℝ)) *
                  (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ) := by
          intro j hj
          have hj_mem := hj
          rw [mem_Icc] at hj
          rw [hF_diff_eq j hj_mem, mul_assoc ((Real.log x) ^ ℓ * (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ),
            div_mul_cancel₀ _ hcard_pos.ne', mul_sum]
          refine sum_le_sum fun k hk ↦ ?_
          have hk_gt := rpow_lt_of_mem_resonatorBucket_sdiff hx1 hj.1 hk
          have hexp_nn : 0 ≤ ((j : ℝ) - 1) / (J : ℝ) :=
            div_nonneg (by exact_mod_cast (by omega : 0 ≤ (j : ℤ) - 1)) hJ_pos.le
          have hrpow_ge1 : 1 ≤ x ^ (((j : ℝ) - 1) / (J : ℝ)) :=
            Real.one_le_rpow hx1 hexp_nn
          have hlog_ge : (((j : ℝ) - 1) / (J : ℝ)) * Real.log x ≤ Real.log (k : ℝ) := by
            calc (((j : ℝ) - 1) / (J : ℝ)) * Real.log x
                = Real.log (x ^ (((j : ℝ) - 1) / (J : ℝ))) := (Real.log_rpow (by linarith) _).symm
              _ ≤ Real.log (k : ℝ) := Real.log_le_log (zero_lt_one.trans_le hrpow_ge1) hk_gt.le
          have hpow_ge : (Real.log x) ^ ℓ * (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ ≤
              (Real.log (k : ℝ)) ^ ℓ := by
            rw [← mul_pow, mul_comm]
            exact pow_le_pow_left₀ (by positivity) hlog_ge ℓ
          have hterm_le : ((Real.log x) ^ ℓ * (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ) *
                ((1 / (k : ℝ)) * (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ)) ≤
              ((Real.log (k : ℝ)) ^ ℓ / (k : ℝ)) *
                (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ) := by
            rw [show ((Real.log (k : ℝ)) ^ ℓ / (k : ℝ)) *
                  (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ) =
                (Real.log (k : ℝ)) ^ ℓ *
                  ((1 / (k : ℝ)) * (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ)) by ring]
            exact mul_le_mul_of_nonneg_right hpow_ge (by positivity)
          exact hterm_le
        refine (le_div_iff₀ hcard_pos).mpr ?_
        calc ((Real.log x) ^ ℓ * ∑ j ∈ Icc 1 J, (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ * (F j - F (j - 1))) *
              ((resonatorSet x b).card : ℝ)
            = ∑ j ∈ Icc 1 J, (Real.log x) ^ ℓ * (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ *
                (F j - F (j - 1)) * ((resonatorSet x b).card : ℝ) := by
              rw [mul_sum, sum_mul]
              refine sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ∑ j ∈ Icc 1 J, ∑ k ∈ resonatorBucket x b J j \ resonatorBucket x b J (j - 1),
                ((Real.log (k : ℝ)) ^ ℓ / (k : ℝ)) *
                  (((resonatorSet x b).filter (fun m ↦ k ∣ m)).card : ℝ) :=
              sum_le_sum hbucket_pow
          _ ≤ resonatorWeightedSum x b ℓ := hsum_ge
      have hδ_le_C : δ ≤ C * ((J : ℝ) * Real.log (Real.log x) / (b : ℝ) +
          (J : ℝ) ^ 2 / Real.log x) := by
        dsimp only [δ]
        exact mul_le_mul_of_nonneg_right hC_2Cdiff (by positivity)
      have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
      have hδ_le1 : δ ≤ 1 := by
        have h1J_nn : (0 : ℝ) ≤ 1 / (J : ℝ) := by positivity
        have hpart :
            (J : ℝ) * Real.log (Real.log x) / (b : ℝ) + (J : ℝ) ^ 2 / Real.log x ≤ err := by
          dsimp only [err]; linarith
        exact (hδ_le_C.trans (mul_le_mul_of_nonneg_left hpart hC_pos.le)).trans hCerr_lt.le
      have hriem := riemann_lower_pow_sum (ℓ := ℓ) hJ1
      have hriem_mul : (1 / ((ℓ : ℝ) + 1)) * (1 - 16 / (J : ℝ)) ≤
          (1 / (J : ℝ)) * ∑ j ∈ Icc 1 J, (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ := by
        have hℓ_le16 : (ℓ : ℝ) + 1 ≤ 16 := by exact_mod_cast (by omega : ℓ + 1 ≤ 16)
        have h1 : (1 / ((ℓ : ℝ) + 1)) * (1 - 16 / (J : ℝ)) ≤ 1 / ((ℓ : ℝ) + 1) - 1 / (J : ℝ) := by
          have : (1 : ℝ) ≤ 16 / ((ℓ : ℝ) + 1) := (one_le_div (by positivity)).mpr hℓ_le16
          have hsub_eq : (1 / ((ℓ : ℝ) + 1)) * (1 - 16 / (J : ℝ)) =
              1 / ((ℓ : ℝ) + 1) - (16 / ((ℓ : ℝ) + 1)) / (J : ℝ) := by ring
          rw [hsub_eq]
          gcongr
        exact h1.trans hriem
      have hprod_ge : 1 - C * err ≤ (1 - δ) * (1 - 16 / (J : ℝ)) := by
        have hprod_sub : 1 - (δ + 16 / (J : ℝ)) ≤ (1 - δ) * (1 - 16 / (J : ℝ)) := by
          nlinarith [mul_nonneg hδ_nn (by positivity : 0 ≤ 16 / (J : ℝ))]
        have hsum_le : δ + 16 / (J : ℝ) ≤ C * err := by
          have h16_le : 16 / (J : ℝ) ≤ C * (1 / (J : ℝ)) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right hC_16 hJ_pos.le
          have herr_expand : C * err = C * (1 / (J : ℝ)) +
              C * ((J : ℝ) * Real.log (Real.log x) / (b : ℝ) + (J : ℝ) ^ 2 / Real.log x) := by
            dsimp only [err]; ring
          linarith
        linarith
      calc (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) * (1 - C * err) *
            (Real.log x) ^ (ℓ + 1)
          ≤ (Real.exp Real.eulerMascheroniConstant / ((ℓ : ℝ) + 1)) *
              ((1 - δ) * (1 - 16 / (J : ℝ))) * (Real.log x) ^ (ℓ + 1) := by gcongr
        _ = (Real.log x) ^ ℓ * ((1 - δ) * L *
              ((1 / ((ℓ : ℝ) + 1)) * (1 - 16 / (J : ℝ)))) := by
            dsimp only [L]
            rw [pow_succ']
            ring
        _ ≤ (Real.log x) ^ ℓ * ((1 - δ) * L *
              ((1 / (J : ℝ)) * ∑ j ∈ Icc 1 J, (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hriem_mul
              (mul_nonneg (sub_nonneg.mpr hδ_le1) hL_pos.le)) (pow_nonneg hlogx_pos.le ℓ)
        _ = (Real.log x) ^ ℓ * ∑ j ∈ Icc 1 J,
              (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ * ((1 / (J : ℝ)) * (1 - δ) * L) := by
            have hsum_eq : (1 - δ) * L *
                  ((1 / (J : ℝ)) * ∑ j ∈ Icc 1 J, (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ) =
                ∑ j ∈ Icc 1 J, (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ * ((1 / (J : ℝ)) * (1 - δ) * L) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine sum_congr rfl fun _ _ ↦ by ring
            rw [hsum_eq]
        _ ≤ (Real.log x) ^ ℓ * ∑ j ∈ Icc 1 J,
              (((j : ℝ) - 1) / (J : ℝ)) ^ ℓ * (F j - F (j - 1)) := by
            gcongr with j hj
            · exact pow_nonneg (div_nonneg (by
                rw [mem_Icc] at hj; exact_mod_cast (by omega : 0 ≤ (j : ℤ) - 1)) hJ_pos.le) ℓ
            · exact hF_diff j hj
        _ ≤ resonatorWeightedSum x b ℓ / ((resonatorSet x b).card : ℝ) := hS_lower

end Proposition12AndLargeEll

end Papers.arxiv_2203_16086
