module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2203_06268.Defs
public import Papers.arxiv_2203_06268.PrimeConstant

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_06268.Assignment
import Papers.arxiv_2203_06268.BucketSizes
import Papers.arxiv_2203_06268.LowerBound
import Papers.arxiv_2203_06268.LowerBoundProcedure
import Papers.arxiv_2203_06268.OddEntropyBound
import Papers.arxiv_2203_06268.PairFactorialBound
import Papers.arxiv_2203_06268.UpperBound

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
# Lower Bound and Main Asymptotic Theorem for Coprime Permutations

This module completes the proof of the main theorem (, lines 172–174) of
Ashwin Sah and Mehtaab Sawhney, *Enumerating coprime permutations* (arXiv:2203.06268), by
combining the procedure reconstruction upper bound and the
matching lower bound with Stirling approximations, odd-prime
entropy identities (`OddEntropyBound`), and Pomerance's even-odd reduction:

- **Asymptotic lower bound for coprime odd bijections $C_0(n)$**:
  `Papers.arxiv_2203_06268.coprimeOddCount_lower_bound_W` and
  `Papers.arxiv_2203_06268.coprimeOddCount_lower_bound`.
- **Asymptotic lower bound and main theorem for $C(n)$**:
  `Papers.arxiv_2203_06268.coprimePermCount_lower_bound`,
  `Papers.arxiv_2203_06268.coprimePermCount_main_bounds`, and
  `Papers.arxiv_2203_06268.coprimePermCount_asymptotic`.

## Source correspondence

Formalizes Section 3.2 (lines 458–460) and Theorem  (lines 172–174) of
`main.tex` (arXiv:2203.06268):
- Lower bound for $C_0(n)$ from  and
  (lines 458–459): `coprimeOddCount_lower_bound_W`, `coprimeOddCount_lower_bound`.
- Deduction of Theorem  via  (line 460 and
  lines 172–174): `coprimePermCount_lower_bound`, `coprimePermCount_main_bounds`,
  `coprimePermCount_asymptotic`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_06268

open Filter Finset

attribute [local irreducible] oddPrimesW primesW paramW paramK paramAlpha

@[expose] public section

/-! ### Main Lower Bound and Asymptotic Theorems -/

/-- Truncated lower bound for the number $C_0(n)$ of coprime bijections $[n]_{\mathrm{o}} \to [n]$:
there exists $C > 0$ such that eventually
$$C_0(n) \ge \exp\bigl(-C\, n\, W(n)^{-1/4}\bigr)
  \Bigl(\prod_{2 < p \le W(n)} \mathrm{coprimeOddConstFactor}(p)\Bigr)^n
  \Bigl(\frac{n}{e}\Bigr)^n.$$ -/
theorem coprimeOddCount_lower_bound_W :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-C * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
          (∏ p ∈ oddPrimesW n, coprimeOddConstFactor p) ^ n * ((n : ℝ) / Real.exp 1) ^ n ≤
        (coprimeOddCount n : ℝ) := by
  refine ⟨8, by norm_num, ?_⟩
  filter_upwards [eventually_exists_isBalancedTemplate, eventually_card_procedureRun_ge,
    eventually_prod_card_classB_factorial_ge, eventually_prod_card_classC_factorial_ge,
    eventually_prod_beta_factorial_ratio_ge, eventually_odd_weight_and_pair_budgets,
    tendsto_paramK.eventually (eventually_ge_atTop 1), eventually_ge_atTop 4]
    with n hexA hrun_ge hB_fac hC_fac hβ_rat hoddBud hk1 hn4
  obtain ⟨A, hA⟩ := hexA
  obtain ⟨_, hw2, _, h14a, _, hnW14⟩ := hoddBud
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrec : (Fintype.card (ProcedureRun n A) : ℝ) ≤
      (coprimeOddCount n : ℝ) *
        ((n : ℝ) ^ (A.betaStar₁ + A.betaStar₂) *
          (A.betaStar₁.factorial : ℝ) * (A.betaStar₂.factorial : ℝ) *
          ((∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial : ℕ) : ℝ) ^ 2) := by
    have hnat := card_procedureRun_le_reconstruction hA hk1
    have hcast : (Fintype.card (ProcedureRun n A) : ℝ) ≤
        ((coprimeOddCount n * n ^ (A.betaStar₁ + A.betaStar₂) *
          A.betaStar₁.factorial * A.betaStar₂.factorial *
          (∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [mul_assoc] using hcast
  set M_β : ℝ := ∏ p ∈ disjSmallOddPairs n,
    ((A.β p.1 p.2 : ℝ) / Real.exp 1) ^ (A.β p.1 p.2) *
      Real.exp (-4 * (4 * (paramW n) ^ (-(1 / 2 : ℝ)) + (paramAlpha n) ^ (1 / 3 : ℝ)) *
        (A.β p.1 p.2 : ℝ))
  have hM_β_pos : 0 < M_β := by
    dsimp only [M_β]
    refine Finset.prod_pos fun p hp ↦ mul_pos ?_ (Real.exp_pos _)
    have hβ_pos : (0 : ℝ) < (A.β p.1 p.2 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (1 - 2 * (paramAlpha n) ^ 2) * ((n : ℝ) * jointOddWeight n p.1 p.2) :=
        hw2 p hp
      obtain ⟨⟨h1s, h1c⟩, ⟨h2s, h2c⟩, hd⟩ := mem_disjSmallOddPairs.mp hp
      have habs := (abs_le.mp (hA.2.2.2.2.2.2.1 p.1 p.2 h1s h2s h1c h2c hd)).1
      linarith
    exact pow_pos (div_pos hβ_pos (Real.exp_pos 1)) _
  set H₁ : ℝ := ∏ S ∈ (oddPrimesW n).powerset, (expectedWeightOdd n S) ^ (expectedWeightOdd n S)
  set H₂ : ℝ := ∏ p ∈ disjPairs n,
    (jointOddWeight n p.1 p.2) ^ (jointOddWeight n p.1 p.2)
  have hH₁_nn : 0 ≤ H₁ := Finset.prod_nonneg fun S hS ↦
    Real.rpow_nonneg (expectedWeightOdd_nonneg (mem_powerset.mp hS)) _
  have hH₂_pos : 0 < H₂ := Finset.prod_pos fun p hp ↦
    Real.rpow_pos_of_pos (jointOddWeight_pos (mem_disjPairs.mp hp).1 (mem_disjPairs.mp hp).2.1) _
  have hH₂_nn : 0 ≤ H₂ := hH₂_pos.le
  have hH₂_inv :
      H₂⁻¹ = ∏ S₁ ∈ (oddPrimesW n).powerset, ∏ S₂ ∈ (oddPrimesW n \ S₁).powerset,
        (jointOddWeight n S₁ S₂) ^ (-jointOddWeight n S₁ S₂) := by
    dsimp only [H₂]
    rw [← Finset.prod_inv_distrib]
    have hprod_eq :
        ∏ p ∈ disjPairs n, ((jointOddWeight n p.1 p.2) ^ (jointOddWeight n p.1 p.2))⁻¹ =
          ∏ p ∈ disjPairs n, (jointOddWeight n p.1 p.2) ^ (-jointOddWeight n p.1 p.2) :=
      Finset.prod_congr rfl fun p hp ↦ by
        rw [← Real.rpow_neg
          (jointOddWeight_nonneg (mem_disjPairs.mp hp).1 (mem_disjPairs.mp hp).2.1)]
    rw [hprod_eq, disjPairs_def, Finset.prod_filter, Finset.prod_product]
    refine Finset.prod_congr rfl fun S₁ _ ↦ ?_
    rw [← Finset.prod_filter]
    congr 1; ext S₂
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
    exact ⟨fun ⟨h2, hd⟩ ↦ ⟨h2, hd.symm⟩, fun ⟨h2, hd⟩ ↦ ⟨h2, hd.symm⟩⟩
  have hH_id :
      H₁ ^ (2 * n) * (H₂⁻¹) ^ n = (∏ p ∈ oddPrimesW n, coprimeOddConstFactor p) ^ n := by
    have hsq : H₁ ^ 2 * H₂⁻¹ = ∏ p ∈ oddPrimesW n, coprimeOddConstFactor p := by
      dsimp only [H₁]
      rw [hH₂_inv, prod_expectedWeightOdd_sq_mul_jointOddWeight n]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hmem := mem_oddPrimesW.mp hp
      have hp2 : p ≠ 2 := by omega
      rw [coprimeConstFactor_def, coprimeOddConstFactor_def]
      simp [hmem.1, hmem.2.1, hp2]
    calc H₁ ^ (2 * n) * (H₂⁻¹) ^ n = (H₁ ^ 2 * H₂⁻¹) ^ n := by
          rw [mul_pow, ← pow_mul, mul_comm 2 n]
      _ = (∏ p ∈ oddPrimesW n, coprimeOddConstFactor p) ^ n := by rw [hsq]
  have hstep1 :
      (3 / 4 : ℝ) ^ 2 * Real.exp (-7 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
          (∏ p ∈ oddPrimesW n, coprimeOddConstFactor p) ^ n * ((n : ℝ) / Real.exp 1) ^ n * M_β ≤
        (coprimeOddCount n : ℝ) * M_β := by
    have hBC' :
        Real.exp (-4 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
            (((n : ℝ) / Real.exp 1) ^ n) ^ 2 * H₁ ^ (2 * n) ≤
          ((∏ S ∈ smallOddSubsets n, (classB n S).card.factorial : ℕ) : ℝ) *
            ((∏ S ∈ smallOddSubsets n, (classC n S).card.factorial : ℕ) : ℝ) := by
      calc Real.exp (-4 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
            (((n : ℝ) / Real.exp 1) ^ n) ^ 2 * H₁ ^ (2 * n)
          = (Real.exp (-2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
              ((n : ℝ) / Real.exp 1) ^ n * H₁ ^ n) *
            (Real.exp (-2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
              ((n : ℝ) / Real.exp 1) ^ n * H₁ ^ n) := by
            have hexp : Real.exp (-4 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) =
                Real.exp (-2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
                  Real.exp (-2 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
            have hpowH : H₁ ^ (2 * n) = H₁ ^ n * H₁ ^ n := by
              rw [two_mul, pow_add]
            rw [hexp, sq, hpowH]; ring
        _ ≤ ((∏ S ∈ smallOddSubsets n, (classB n S).card.factorial : ℕ) : ℝ) *
              ((∏ S ∈ smallOddSubsets n, (classC n S).card.factorial : ℕ) : ℝ) :=
            mul_le_mul hB_fac hC_fac
              (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by positivity) _))
                (pow_nonneg hH₁_nn _))
              (Nat.cast_nonneg _)
    have h4a : Real.exp (-4 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) ≤
        Real.exp (-4 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) := by
      rw [Real.exp_le_exp]
      have hlin : -4 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ)) ≤
          -4 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ) := by
        have h1 : (paramAlpha n) ^ (1 / 3 : ℝ) ≤ (paramW n) ^ (-(1 / 4 : ℝ)) := by
          linarith only [h14a, Real.rpow_pos_of_pos (paramAlpha_pos n) (1 / 3 : ℝ)]
        have h2 : (4 * (n : ℝ)) * (paramAlpha n) ^ (1 / 3 : ℝ) ≤
            (4 * (n : ℝ)) * (paramW n) ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith only [h2]
      exact hlin
    have htail_nn :
        0 ≤ Real.exp (-3 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) * (H₂⁻¹) ^ n *
          (((n : ℝ) / Real.exp 1) ^ n)⁻¹ * M_β :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (inv_nonneg.mpr hH₂_nn) _))
        (inv_nonneg.mpr (pow_nonneg (by positivity) _))) hM_β_pos.le
    have hright_nn : 0 ≤ (((n : ℝ) / Real.exp 1) ^ n)⁻¹ * (H₂⁻¹) ^ n :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg (by positivity) _))
        (pow_nonneg (inv_nonneg.mpr hH₂_nn) _)
    calc (3 / 4 : ℝ) ^ 2 * Real.exp (-7 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
          (∏ p ∈ oddPrimesW n, coprimeOddConstFactor p) ^ n * ((n : ℝ) / Real.exp 1) ^ n * M_β
        = (3 / 4 : ℝ) ^ 2 * Real.exp (-7 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
            (H₁ ^ (2 * n) * (H₂⁻¹) ^ n) * ((n : ℝ) / Real.exp 1) ^ n * M_β := by rw [hH_id]
      _ ≤ (3 / 4 : ℝ) ^ 2 *
            (Real.exp (-4 * (n : ℝ) * (paramAlpha n) ^ (1 / 3 : ℝ)) *
              (((n : ℝ) / Real.exp 1) ^ n) ^ 2 * H₁ ^ (2 * n)) *
            (Real.exp (-3 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) * (H₂⁻¹) ^ n *
              (((n : ℝ) / Real.exp 1) ^ n)⁻¹ * M_β) := by
          have heq :
              (3 / 4 : ℝ) ^ 2 * Real.exp (-7 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
                (H₁ ^ (2 * n) * (H₂⁻¹) ^ n) * ((n : ℝ) / Real.exp 1) ^ n * M_β =
              (3 / 4 : ℝ) ^ 2 *
                (Real.exp (-4 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
                  (((n : ℝ) / Real.exp 1) ^ n) ^ 2 * H₁ ^ (2 * n)) *
                (Real.exp (-3 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) * (H₂⁻¹) ^ n *
                  (((n : ℝ) / Real.exp 1) ^ n)⁻¹ * M_β) := by
            have hne : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
            calc (3 / 4 : ℝ) ^ 2 * Real.exp (-7 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
                  (H₁ ^ (2 * n) * (H₂⁻¹) ^ n) * ((n : ℝ) / Real.exp 1) ^ n * M_β
                = (3 / 4 : ℝ) ^ 2 *
                    Real.exp (-4 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ)) +
                      -3 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
                    (H₁ ^ (2 * n) * (H₂⁻¹) ^ n) * ((n : ℝ) / Real.exp 1) ^ n * M_β := by
                  congr 4; congr 1; ring
              _ = (3 / 4 : ℝ) ^ 2 *
                    (Real.exp (-4 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
                      (((n : ℝ) / Real.exp 1) ^ n) ^ 2 * H₁ ^ (2 * n)) *
                    (Real.exp (-3 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) * (H₂⁻¹) ^ n *
                      (((n : ℝ) / Real.exp 1) ^ n)⁻¹ * M_β) := by
                  rw [Real.exp_add, sq]; field_simp [hne]
          rw [heq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h4a (sq_nonneg _)) (pow_nonneg hH₁_nn _))
              (sq_nonneg _))
            htail_nn
      _ ≤ (3 / 4 : ℝ) ^ 2 *
            (((∏ S ∈ smallOddSubsets n, (classB n S).card.factorial : ℕ) : ℝ) *
              ((∏ S ∈ smallOddSubsets n, (classC n S).card.factorial : ℕ) : ℝ)) *
            (Real.exp (-3 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) * (H₂⁻¹) ^ n *
              (((n : ℝ) / Real.exp 1) ^ n)⁻¹ * M_β) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBC' (sq_nonneg _)) htail_nn
      _ = (Real.exp (-3 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
            ((3 / 4 : ℝ) ^ 2 *
              ((∏ S ∈ smallOddSubsets n, (classB n S).card.factorial : ℕ) : ℝ) *
              ((∏ S ∈ smallOddSubsets n, (classC n S).card.factorial : ℕ) : ℝ) * M_β)) *
          ((((n : ℝ) / Real.exp 1) ^ n)⁻¹ * (H₂⁻¹) ^ n) := by ring
      _ ≤ (Real.exp (-3 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
            (Fintype.card (ProcedureRun n A) : ℝ)) *
          ((((n : ℝ) / Real.exp 1) ^ n)⁻¹ * (H₂⁻¹) ^ n) := by
          have hrunA : (3 / 4 : ℝ) ^ 2 *
              ((∏ S ∈ smallOddSubsets n, (classB n S).card.factorial : ℕ) : ℝ) *
              ((∏ S ∈ smallOddSubsets n, (classC n S).card.factorial : ℕ) : ℝ) * M_β ≤
              (Fintype.card (ProcedureRun n A) : ℝ) := hrun_ge A hA
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrunA (Real.exp_pos _).le) hright_nn
      _ ≤ (Real.exp (-3 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
            ((coprimeOddCount n : ℝ) *
              ((n : ℝ) ^ (A.betaStar₁ + A.betaStar₂) *
                (A.betaStar₁.factorial : ℝ) * (A.betaStar₂.factorial : ℝ) *
                ((∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial : ℕ) : ℝ) ^ 2))) *
          ((((n : ℝ) / Real.exp 1) ^ n)⁻¹ * (H₂⁻¹) ^ n) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrec (Real.exp_pos _).le) hright_nn
      _ = (coprimeOddCount n : ℝ) *
            (Real.exp (-3 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
              ((n : ℝ) ^ (A.betaStar₁ + A.betaStar₂) *
                (A.betaStar₁.factorial : ℝ) * (A.betaStar₂.factorial : ℝ) *
                ((∏ p ∈ disjSmallOddPairs n, (A.β p.1 p.2).factorial : ℕ) : ℝ) ^ 2)) *
            ((((n : ℝ) / Real.exp 1) ^ n)⁻¹ * (H₂⁻¹) ^ n) := by ring
      _ ≤ (coprimeOddCount n : ℝ) *
            (((n : ℝ) / Real.exp 1) ^ n * H₂ ^ n * M_β) *
            ((((n : ℝ) / Real.exp 1) ^ n)⁻¹ * (H₂⁻¹) ^ n) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hβ_rat A hA) (Nat.cast_nonneg _)) hright_nn
      _ = (coprimeOddCount n : ℝ) * M_β := by
          have hne : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
          have hH₂_cancel : H₂ ^ n * (H₂⁻¹) ^ n = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hH₂_pos.ne', one_pow]
          calc (coprimeOddCount n : ℝ) * (((n : ℝ) / Real.exp 1) ^ n * H₂ ^ n * M_β) *
                ((((n : ℝ) / Real.exp 1) ^ n)⁻¹ * (H₂⁻¹) ^ n)
              = (coprimeOddCount n : ℝ) * M_β * (H₂ ^ n * (H₂⁻¹) ^ n) := by field_simp [hne]
            _ = (coprimeOddCount n : ℝ) * M_β * 1 := by rw [hH₂_cancel]
            _ = (coprimeOddCount n : ℝ) * M_β := mul_one _
  have hcancel :
      (3 / 4 : ℝ) ^ 2 * Real.exp (-7 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
          (∏ p ∈ oddPrimesW n, coprimeOddConstFactor p) ^ n * ((n : ℝ) / Real.exp 1) ^ n ≤
        (coprimeOddCount n : ℝ) :=
    le_of_mul_le_mul_right hstep1 hM_β_pos
  have h34 : Real.exp (-1) ≤ (3 / 4 : ℝ) ^ 2 := by
    have hlog : Real.log ((16 / 9 : ℝ)) ≤ (16 / 9 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hinv : Real.log ((3 / 4 : ℝ) ^ 2) = -Real.log ((16 / 9 : ℝ)) := by
      rw [← Real.log_inv]; norm_num
    have hexp := Real.exp_le_exp.mpr
      (by linarith only [hlog, hinv] : -1 ≤ Real.log ((3 / 4 : ℝ) ^ 2))
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < (3 / 4 : ℝ) ^ 2)] at hexp
  have hexp1 : Real.exp (-(n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) ≤ Real.exp (-1) := by
    rw [Real.exp_le_exp]; linarith only [hnW14]
  have hprod_nn : 0 ≤ (∏ p ∈ oddPrimesW n, coprimeOddConstFactor p) ^ n :=
    pow_nonneg (Finset.prod_nonneg fun p _ ↦ (coprimeOddConstFactor_pos p).le) n
  calc Real.exp (-8 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
        (∏ p ∈ oddPrimesW n, coprimeOddConstFactor p) ^ n * ((n : ℝ) / Real.exp 1) ^ n
      = Real.exp (-(n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
          Real.exp (-7 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
          (∏ p ∈ oddPrimesW n, coprimeOddConstFactor p) ^ n * ((n : ℝ) / Real.exp 1) ^ n := by
        rw [← Real.exp_add]; congr 3; ring
    _ ≤ (3 / 4 : ℝ) ^ 2 * Real.exp (-7 * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
          (∏ p ∈ oddPrimesW n, coprimeOddConstFactor p) ^ n * ((n : ℝ) / Real.exp 1) ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hexp1.trans h34) (Real.exp_pos _).le)
            hprod_nn)
          (pow_nonneg (div_nonneg hn_pos.le (Real.exp_pos 1).le) n)
    _ ≤ (coprimeOddCount n : ℝ) := hcancel

/-- Asymptotic lower bound for $C_0(n)$: there exists $C > 0$ such that eventually
$$C_0(n) \ge \exp\bigl(-C\, n\, W(n)^{-1/4}\bigr)\, c_0^n \Bigl(\frac{n}{e}\Bigr)^n.$$ -/
theorem coprimeOddCount_lower_bound :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-C * (n : ℝ) * (paramW n) ^ (-(1 / 4 : ℝ))) *
          coprimeOddConst ^ n * ((n : ℝ) / Real.exp 1) ^ n ≤
        (coprimeOddCount n : ℝ) := by
  obtain ⟨C, hC, hW⟩ := coprimeOddCount_lower_bound_W
  refine ⟨C, hC, ?_⟩
  filter_upwards [hW] with n hn
  have hprod : coprimeOddConst ≤ ∏ p ∈ oddPrimesW n, coprimeOddConstFactor p := by
    rw [oddPrimesW_def, primesW_def]
    exact coprimeOddConst_le_prod_coprimeOddConstFactor (paramW n)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ coprimeOddConst_pos.le hprod n) (Real.exp_pos _).le) (by positivity)).trans hn

/-- Lower half of the main asymptotic theorem: eventually
$$C(n) \ge n!\,\Bigl(c - \exp\bigl(-2^{-13}\sqrt{\log n\,\log\log n}\bigr)\Bigr)^n.$$ -/
theorem coprimePermCount_lower_bound :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n.factorial : ℝ) *
          (coprimeConst -
            Real.exp (-(2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log n * Real.log (Real.log n)))) ^ n ≤
        (coprimePermCount n : ℝ) := by
  obtain ⟨C, hC, hodd⟩ := coprimeOddCount_lower_bound
  have hlog_tend : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_tend : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  have hS13_tend : Tendsto (fun N : ℕ ↦
      Real.exp ((2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))))
      atTop atTop :=
    Real.tendsto_exp_atTop.comp <| Filter.Tendsto.const_mul_atTop (by positivity) <|
      Real.tendsto_sqrt_atTop.comp (hlog_tend.atTop_mul_atTop₀ hll_tend)
  have hS14_tend : Tendsto (fun N : ℕ ↦
      Real.exp ((2 : ℝ)⁻¹ ^ 14 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))))
      atTop atTop :=
    Real.tendsto_exp_atTop.comp <| Filter.Tendsto.const_mul_atTop (by positivity) <|
      Real.tendsto_sqrt_atTop.comp (hlog_tend.atTop_mul_atTop₀ hll_tend)
  have hm_tend : Tendsto (fun N : ℕ ↦ N / 2 - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun b ↦ ⟨2 * (b + 1), fun N hN ↦ by omega⟩
  have hm1_tend : Tendsto (fun N : ℕ ↦ N / 2 - 1 + 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun b ↦ ⟨2 * b, fun N hN ↦ by omega⟩
  filter_upwards [hm_tend.eventually hodd, hm1_tend.eventually hodd,
    hlog_tend.eventually (eventually_ge_atTop (5 * Real.log 4)),
    hll_tend.eventually (eventually_ge_atTop (4 * Real.log 4)),
    hS13_tend.eventually (eventually_ge_atTop (2 / coprimeConst)),
    hS14_tend.eventually (eventually_ge_atTop (C + 2)),
    eventually_ge_atTop 12]
    with N hodd_m hodd_m1 hlogN hllN hS13_big hS14_big hN12
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  set m : ℕ := N / 2 - 1
  have hm_ge_N4 : (N : ℝ) / 4 ≤ (m : ℝ) := by
    have hnat : N ≤ 4 * m := by dsimp only [m]; omega
    have hcast : (N : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hnat
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hexp1_lt3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp1_lt3
  have hlog4_ge1 : (1 : ℝ) ≤ Real.log 4 :=
    hlog3_ge1.trans (Real.log_le_log (by norm_num) (by norm_num))
  have hW_mono : paramW m ≤ paramW (N / 2) := by
    rw [paramW_def, paramW_def]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Real.sqrt_le_sqrt ?_
    have hm_le : (m : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ N / 2)
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by
      have : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN12
      linarith only [hm_ge_N4, this]
    have hlog_m_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) :=
      hlog3_ge1.trans (Real.log_le_log (by norm_num) hm3)
    have hlog_m : 0 < Real.log (m : ℝ) := lt_of_lt_of_le zero_lt_one hlog_m_ge1
    have h1 := Real.log_le_log hm_pos hm_le
    have h2 := Real.log_le_log hlog_m h1
    exact mul_le_mul h1 h2 (Real.log_nonneg hlog_m_ge1)
      (by linarith only [h1, hlog_m_ge1])
  have hW_sqrt :
      3 * (2 : ℝ)⁻¹ ^ 14 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
        (1 / 4 : ℝ) * Real.log (paramW m) := by
    have hlog_m_ge : (3 / 4 : ℝ) * Real.log (N : ℝ) ≤ Real.log (m : ℝ) := by
      have h1 : Real.log ((N : ℝ) / 4) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by positivity) hm_ge_N4
      rw [Real.log_div hN_pos.ne' (by norm_num)] at h1
      linarith only [h1, hlogN, hlog4_ge1]
    have hll_m_ge :
        (3 / 4 : ℝ) * Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (m : ℝ)) := by
      have h1 : Real.log ((3 / 4 : ℝ) * Real.log (N : ℝ)) ≤ Real.log (Real.log (m : ℝ)) :=
        Real.log_le_log (by linarith only [hlogN, hlog4_ge1]) hlog_m_ge
      have hlog34 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      rw [Real.log_mul (by norm_num) (by linarith only [hlogN, hlog4_ge1] : Real.log (N : ℝ) ≠ 0),
        hlog34] at h1
      have hlog43 : Real.log (4 / 3 : ℝ) ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
      linarith only [h1, hlog43, hllN, hlog4_ge1]
    have hprod_ge : (9 / 16 : ℝ) * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
        Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)) := by
      have hlog_m_nn : 0 ≤ Real.log (m : ℝ) := by linarith only [hlog_m_ge, hlogN, hlog4_ge1]
      calc (9 / 16 : ℝ) * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))
          = ((3 / 4 : ℝ) * Real.log (N : ℝ)) * ((3 / 4 : ℝ) * Real.log (Real.log (N : ℝ))) := by
            ring
        _ ≤ Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)) :=
            mul_le_mul hlog_m_ge hll_m_ge (by linarith only [hllN, hlog4_ge1]) hlog_m_nn
    have hsqrt_ge : (3 / 4 : ℝ) * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
        Real.sqrt (Real.log (m : ℝ) * Real.log (Real.log (m : ℝ))) := by
      have h1 := Real.sqrt_le_sqrt hprod_ge
      rw [Real.sqrt_mul (by norm_num),
        show Real.sqrt (9 / 16 : ℝ) = 3 / 4 by
          rw [show (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      exact h1
    rw [log_paramW]
    calc 3 * (2 : ℝ)⁻¹ ^ 14 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))
        = (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ 10 *
            ((3 / 4 : ℝ) * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))) := by
          norm_num; ring
      _ ≤ (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ 10 *
            Real.sqrt (Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)))) := by gcongr
  have hW_inv_le : (paramW m) ^ (-(1 / 4 : ℝ)) ≤
      Real.exp (-3 * (2 : ℝ)⁻¹ ^ 14 *
        Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
    rw [Real.rpow_def_of_pos (paramW_pos m), Real.exp_le_exp]
    linarith only [hW_sqrt]
  have h5_le_N14 : (5 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h4 : (5 : ℝ) ^ (4 : ℕ) ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hN_pos.le]; norm_num
      have hN625 : (625 : ℝ) ≤ (N : ℝ) := by
        have h625_log : Real.log 625 ≤ 5 * Real.log 4 := by
          have hle := Real.log_le_log (by norm_num) (by norm_num : (625 : ℝ) ≤ 4 ^ (5 : ℕ))
          rw [Real.log_pow] at hle; norm_num at hle
          exact hle
        by_contra hlt; push Not at hlt
        have hlt_real : (N : ℝ) < 625 := by exact_mod_cast hlt
        have hlt2 := Real.log_lt_log hN_pos hlt_real
        linarith only [h625_log, hlogN, hlt2]
      have hN625_nat : 625 ≤ N := by exact_mod_cast hN625
      exact_mod_cast hN625_nat
    by_contra hlt; push Not at hlt
    have hlt2 := pow_lt_pow_left₀ hlt (by positivity) (by omega : 4 ≠ 0)
    linarith only [h4, hlt2]
  have hpoly_le : Real.log (3 * ((N : ℝ) + 1) * (N : ℝ) ^ 3) ≤
      (N : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ)) := by
    have h1 : 3 * ((N : ℝ) + 1) * (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 5 := by
      have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
      have hlin : 3 * ((N : ℝ) + 1) ≤ (N : ℝ) ^ 2 := by
        have hmul : 4 * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hN4 hN_pos.le
        rw [← sq] at hmul
        linarith only [hN4, hmul]
      have h3 : (N : ℝ) ^ 3 * (3 * ((N : ℝ) + 1)) ≤ (N : ℝ) ^ 3 * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hlin (by positivity)
      calc 3 * ((N : ℝ) + 1) * (N : ℝ) ^ 3 = (N : ℝ) ^ 3 * (3 * ((N : ℝ) + 1)) := by ring
        _ ≤ (N : ℝ) ^ 3 * (N : ℝ) ^ 2 := h3
        _ = (N : ℝ) ^ 5 := by ring
    have hlog5 : Real.log (3 * ((N : ℝ) + 1) * (N : ℝ) ^ 3) ≤ 5 * Real.log (N : ℝ) := by
      calc Real.log (3 * ((N : ℝ) + 1) * (N : ℝ) ^ 3) ≤ Real.log ((N : ℝ) ^ 5) :=
            Real.log_le_log (by positivity) h1
        _ = 5 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
    have hlogN_le : Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h14 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hN_pos] at h14
      have h4N14 : 4 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        calc 4 * (N : ℝ) ^ (1 / 4 : ℝ)
            ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith only [h5_le_N14]) (by positivity)
          _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      linarith only [h14, h4N14]
    have hW_le_N14 : (paramW m) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      refine Real.rpow_le_rpow (paramW_pos m).le ?_ (by norm_num)
      have hm_le_N : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : m ≤ N)
      have hWm_le : paramW m ≤ (m : ℝ) := by
        have hm3 : (3 : ℝ) ≤ (m : ℝ) := by
          have : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN12
          linarith only [hm_ge_N4, this]
        have hlogm_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) :=
          hlog3_ge1.trans (Real.log_le_log (by norm_num) hm3)
        have hlogm_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le zero_lt_one hlogm_ge1
        have hll_m : Real.log (Real.log (m : ℝ)) ≤ Real.log (m : ℝ) :=
          (Real.log_le_sub_one_of_pos hlogm_pos).trans (by linarith only [hlogm_pos])
        have hsq : ((2 : ℝ)⁻¹ ^ 10 *
            Real.sqrt (Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)))) ^ 2 ≤
            (Real.log (m : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hlogm_pos.le (Real.log_nonneg hlogm_ge1)),
            sq (Real.log (m : ℝ))]
          calc ((2 : ℝ)⁻¹ ^ 10) ^ 2 * (Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)))
              ≤ 1 * (Real.log (m : ℝ) * Real.log (m : ℝ)) :=
                mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hll_m hlogm_pos.le)
                  (mul_nonneg hlogm_pos.le (Real.log_nonneg hlogm_ge1)) zero_le_one
            _ = Real.log (m : ℝ) * Real.log (m : ℝ) := one_mul _
        calc paramW m
            = Real.exp ((2 : ℝ)⁻¹ ^ 10 *
                Real.sqrt (Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)))) := paramW_def m
          _ ≤ Real.exp (Real.log (m : ℝ)) :=
              Real.exp_le_exp.mpr (le_of_sq_le_sq hsq hlogm_pos.le)
          _ = (m : ℝ) := Real.exp_log hm_pos
      exact hWm_le.trans hm_le_N
    have hN34 : 5 * (N : ℝ) ^ (1 / 2 : ℝ) * (paramW m) ^ (1 / 4 : ℝ) ≤ (N : ℝ) := by
      calc 5 * (N : ℝ) ^ (1 / 2 : ℝ) * (paramW m) ^ (1 / 4 : ℝ)
          ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right h5_le_N14 (Real.rpow_nonneg hN_pos.le _))
              hW_le_N14 (Real.rpow_nonneg (paramW_pos m).le _)
              (mul_nonneg (Real.rpow_nonneg hN_pos.le _) (Real.rpow_nonneg hN_pos.le _))
        _ = (N : ℝ) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
    rw [Real.rpow_neg (paramW_pos m).le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (paramW_pos m) _)]
    calc Real.log (3 * ((N : ℝ) + 1) * (N : ℝ) ^ 3) * (paramW m) ^ (1 / 4 : ℝ)
        ≤ (5 * (N : ℝ) ^ (1 / 2 : ℝ)) * (paramW m) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hlog5, hlogN_le])
            (Real.rpow_nonneg (paramW_pos m).le _)
      _ ≤ (N : ℝ) := hN34
  have hmain_W :
      (N.factorial : ℝ) * Real.exp (-(C + 2) * (N : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ))) *
          coprimeConst ^ N ≤
        (coprimePermCount N : ℝ) := by
    have hfac_N : (N.factorial : ℝ) ≤
        (3 * ((N : ℝ) + 1) * (N : ℝ) ^ 3) * ((N : ℝ) / Real.exp 1) ^ N := by
      refine (factorial_le_three_mul_pow_div_exp N).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hN1_pow : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
      have hmul : ((N : ℝ) + 1) * 1 ≤ ((N : ℝ) + 1) * (N : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hN1_pow (by positivity)
      linarith only [hmul, hN_pos]
    rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk_eq : k = m + 1 := by dsimp only [m]; omega
      have hk2 : k + k = 2 * k := by omega
      rw [hk2, coprimePermCount_two_mul, Nat.cast_pow, hk_eq]
      have hodd_sq :
          Real.exp (-2 * C * ((m + 1 : ℕ) : ℝ) * (paramW (m + 1)) ^ (-(1 / 4 : ℝ))) *
              coprimeOddConst ^ (2 * (m + 1)) *
              (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (2 * (m + 1)) ≤
            (coprimeOddCount (m + 1) : ℝ) ^ 2 := by
        calc Real.exp (-2 * C * ((m + 1 : ℕ) : ℝ) * (paramW (m + 1)) ^ (-(1 / 4 : ℝ))) *
              coprimeOddConst ^ (2 * (m + 1)) *
              (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (2 * (m + 1))
            = (Real.exp (-C * ((m + 1 : ℕ) : ℝ) * (paramW (m + 1)) ^ (-(1 / 4 : ℝ))) *
                coprimeOddConst ^ (m + 1) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) ^ 2 := by
              rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← pow_mul, ← pow_mul, mul_comm (m + 1) 2]
              congr 2; congr 1; ring
          _ ≤ (coprimeOddCount (m + 1) : ℝ) ^ 2 :=
              pow_le_pow_left₀
                (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg coprimeOddConst_pos.le _))
                  (by positivity))
                hodd_m1 2
      have h2m1_eq : (m + 1) + (m + 1) = 2 * (m + 1) := by omega
      have hW_m1_le : (paramW (m + 1)) ^ (-(1 / 4 : ℝ)) ≤ (paramW m) ^ (-(1 / 4 : ℝ)) := by
        have hm1_eq : m + 1 = (k + k) / 2 := by omega
        rw [Real.rpow_neg (paramW_pos _).le, Real.rpow_neg (paramW_pos _).le]
        refine inv_anti₀ (Real.rpow_pos_of_pos (paramW_pos m) _)
          (Real.rpow_le_rpow (paramW_pos m).le ?_ (by norm_num))
        rw [hm1_eq]; exact hW_mono
      have hconst_scale :
          coprimeOddConst ^ (2 * (m + 1)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (2 * (m + 1)) =
            coprimeConst ^ ((m + 1) + (m + 1)) *
              ((((m + 1) + (m + 1) : ℕ) : ℝ) / Real.exp 1) ^ ((m + 1) + (m + 1)) := by
        rw [h2m1_eq, coprimeConst_eq_half_mul_odd, mul_pow,
          show ((((2 * (m + 1) : ℕ) : ℝ) / Real.exp 1)) =
            2 * (((m + 1 : ℕ) : ℝ) / Real.exp 1) by push_cast; ring,
          mul_pow]
        have h2half : (1 / 2 : ℝ) ^ (2 * (m + 1)) * 2 ^ (2 * (m + 1)) = 1 := by
          rw [← mul_pow]; norm_num
        calc coprimeOddConst ^ (2 * (m + 1)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (2 * (m + 1))
            = ((1 / 2 : ℝ) ^ (2 * (m + 1)) * 2 ^ (2 * (m + 1))) *
                (coprimeOddConst ^ (2 * (m + 1)) *
                  (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (2 * (m + 1))) := by
              rw [h2half, one_mul]
          _ = (1 / 2 : ℝ) ^ (2 * (m + 1)) * coprimeOddConst ^ (2 * (m + 1)) *
                (2 ^ (2 * (m + 1)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (2 * (m + 1))) := by
              ring
      have hexp_even :
          (((m + 1) + (m + 1) : ℕ).factorial : ℝ) *
              Real.exp (-(C + 2) * (((m + 1) + (m + 1) : ℕ) : ℝ) *
                (paramW m) ^ (-(1 / 4 : ℝ))) ≤
            Real.exp (-2 * C * ((m + 1 : ℕ) : ℝ) * (paramW (m + 1)) ^ (-(1 / 4 : ℝ))) *
              ((((m + 1) + (m + 1) : ℕ) : ℝ) / Real.exp 1) ^ ((m + 1) + (m + 1)) := by
        have h1 : (((m + 1) + (m + 1) : ℕ).factorial : ℝ) ≤
            Real.exp ((((m + 1) + (m + 1) : ℕ) : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ))) *
              ((((m + 1) + (m + 1) : ℕ) : ℝ) / Real.exp 1) ^ ((m + 1) + (m + 1)) := by
          calc (((m + 1) + (m + 1) : ℕ).factorial : ℝ)
              ≤ (3 * ((((m + 1) + (m + 1) : ℕ) : ℝ) + 1) *
                  ((((m + 1) + (m + 1) : ℕ) : ℝ)) ^ 3) *
                  ((((m + 1) + (m + 1) : ℕ) : ℝ) / Real.exp 1) ^ ((m + 1) + (m + 1)) := by
                simpa [hk_eq] using hfac_N
            _ ≤ Real.exp ((((m + 1) + (m + 1) : ℕ) : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ))) *
                  ((((m + 1) + (m + 1) : ℕ) : ℝ) / Real.exp 1) ^
                    ((m + 1) + (m + 1)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [← Real.exp_log (show 0 < 3 * ((((m + 1) + (m + 1) : ℕ) : ℝ) + 1) *
                  ((((m + 1) + (m + 1) : ℕ) : ℝ)) ^ 3 by positivity), Real.exp_le_exp]
                simpa [hk_eq] using hpoly_le
        calc (((m + 1) + (m + 1) : ℕ).factorial : ℝ) *
              Real.exp (-(C + 2) * (((m + 1) + (m + 1) : ℕ) : ℝ) *
                (paramW m) ^ (-(1 / 4 : ℝ)))
            ≤ (Real.exp ((((m + 1) + (m + 1) : ℕ) : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ))) *
                ((((m + 1) + (m + 1) : ℕ) : ℝ) / Real.exp 1) ^ ((m + 1) + (m + 1))) *
              Real.exp (-(C + 2) * (((m + 1) + (m + 1) : ℕ) : ℝ) *
                (paramW m) ^ (-(1 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp (-(C + 1) * (((m + 1) + (m + 1) : ℕ) : ℝ) *
                (paramW m) ^ (-(1 / 4 : ℝ))) *
                ((((m + 1) + (m + 1) : ℕ) : ℝ) / Real.exp 1) ^ ((m + 1) + (m + 1)) := by
              rw [mul_right_comm (Real.exp _) _ _, ← Real.exp_add]
              congr 2; ring
          _ ≤ Real.exp (-2 * C * ((m + 1 : ℕ) : ℝ) * (paramW (m + 1)) ^ (-(1 / 4 : ℝ))) *
                ((((m + 1) + (m + 1) : ℕ) : ℝ) / Real.exp 1) ^ ((m + 1) + (m + 1)) := by
              refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
              have hcast2 : (((m + 1) + (m + 1) : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by
                push_cast; ring
              rw [hcast2]
              have hW_cmp :
                  (2 * C * ((m + 1 : ℕ) : ℝ)) * (paramW (m + 1)) ^ (-(1 / 4 : ℝ)) ≤
                    (2 * C * ((m + 1 : ℕ) : ℝ)) * (paramW m) ^ (-(1 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_left hW_m1_le (by positivity)
              have hnonneg :
                  0 ≤ 2 * ((m + 1 : ℕ) : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ)) :=
                mul_nonneg (by positivity) (Real.rpow_nonneg (paramW_pos m).le _)
              calc -(C + 1) * (2 * ((m + 1 : ℕ) : ℝ)) * (paramW m) ^ (-(1 / 4 : ℝ))
                  = -((2 * C * ((m + 1 : ℕ) : ℝ)) * (paramW m) ^ (-(1 / 4 : ℝ))) -
                      2 * ((m + 1 : ℕ) : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ)) := by ring
                _ ≤ -((2 * C * ((m + 1 : ℕ) : ℝ)) * (paramW (m + 1)) ^ (-(1 / 4 : ℝ))) - 0 := by
                    linarith only [hW_cmp, hnonneg]
                _ = -2 * C * ((m + 1 : ℕ) : ℝ) * (paramW (m + 1)) ^ (-(1 / 4 : ℝ)) := by ring
      rw [← h2m1_eq]
      calc (((m + 1) + (m + 1) : ℕ).factorial : ℝ) *
            Real.exp (-(C + 2) * (((m + 1) + (m + 1) : ℕ) : ℝ) *
              (paramW m) ^ (-(1 / 4 : ℝ))) *
            coprimeConst ^ ((m + 1) + (m + 1))
          ≤ (Real.exp (-2 * C * ((m + 1 : ℕ) : ℝ) * (paramW (m + 1)) ^ (-(1 / 4 : ℝ))) *
              ((((m + 1) + (m + 1) : ℕ) : ℝ) / Real.exp 1) ^ ((m + 1) + (m + 1))) *
            coprimeConst ^ ((m + 1) + (m + 1)) :=
            mul_le_mul_of_nonneg_right hexp_even (pow_nonneg coprimeConst_pos.le _)
        _ = Real.exp (-2 * C * ((m + 1 : ℕ) : ℝ) * (paramW (m + 1)) ^ (-(1 / 4 : ℝ))) *
              (coprimeConst ^ ((m + 1) + (m + 1)) *
                ((((m + 1) + (m + 1) : ℕ) : ℝ) / Real.exp 1) ^ ((m + 1) + (m + 1))) := by ring
        _ = Real.exp (-2 * C * ((m + 1 : ℕ) : ℝ) * (paramW (m + 1)) ^ (-(1 / 4 : ℝ))) *
              coprimeOddConst ^ (2 * (m + 1)) *
              (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (2 * (m + 1)) := by
            rw [← hconst_scale]; ring
        _ ≤ (coprimeOddCount (m + 1) : ℝ) ^ 2 := hodd_sq
    · have hk_eq : k = m + 1 := by dsimp only [m]; omega
      rw [hk_eq]
      have h2m3 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      have hodd_step :
          (2 : ℝ) * (coprimeOddCount m : ℝ) ^ 2 ≤ (coprimePermCount (2 * (m + 1) + 1) : ℝ) := by
        exact_mod_cast coprimePermCount_two_mul_add_one (m + 1) (by omega)
      have hodd_sq :
          Real.exp (-2 * C * (m : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ))) *
              coprimeOddConst ^ (2 * m) * ((m : ℝ) / Real.exp 1) ^ (2 * m) ≤
            (coprimeOddCount m : ℝ) ^ 2 := by
        calc Real.exp (-2 * C * (m : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ))) *
              coprimeOddConst ^ (2 * m) * ((m : ℝ) / Real.exp 1) ^ (2 * m)
            = (Real.exp (-C * (m : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ))) *
                coprimeOddConst ^ m * ((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
              rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← pow_mul, ← pow_mul, mul_comm m 2]
              congr 2; congr 1; ring
          _ ≤ (coprimeOddCount m : ℝ) ^ 2 :=
              pow_le_pow_left₀
                (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg coprimeOddConst_pos.le _))
                  (pow_nonneg (div_nonneg hm_pos.le (Real.exp_pos 1).le) _))
                hodd_m 2
      have hratio_odd :
          (((2 * (m + 1) + 1 : ℕ) : ℝ) / Real.exp 1) ^ (2 * (m + 1) + 1) ≤
            (((2 * (m + 1) + 1 : ℕ) : ℝ)) ^ 3 *
              ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m) := by
        set M : ℝ := ((2 * (m + 1) + 1 : ℕ) : ℝ)
        have hM_eq : M = 2 * (m : ℝ) + 3 := by dsimp only [M]; push_cast; ring
        have h2m_pos : 0 < 2 * (m : ℝ) := by positivity
        have h1 : (M / (2 * (m : ℝ))) ^ (2 * m) ≤ Real.exp 3 := by
          calc (M / (2 * (m : ℝ))) ^ (2 * m)
              = (1 + 3 / (2 * (m : ℝ))) ^ (2 * m) := by
                congr 1; rw [hM_eq]; field_simp [h2m_pos.ne']
            _ ≤ (Real.exp (3 / (2 * (m : ℝ)))) ^ (2 * m) :=
                pow_le_pow_left₀ (by positivity)
                  (by linarith only [Real.add_one_le_exp (3 / (2 * (m : ℝ)))]) _
            _ = Real.exp (((2 * m : ℕ) : ℝ) * (3 / (2 * (m : ℝ)))) := by rw [← Real.exp_nat_mul]
            _ = Real.exp 3 := by congr 1; push_cast; field_simp [h2m_pos.ne']
        have h2 : M ^ (2 * (m + 1) + 1) ≤ M ^ 3 * (Real.exp 3 * (2 * (m : ℝ)) ^ (2 * m)) := by
          calc M ^ (2 * (m + 1) + 1) = M ^ 3 * M ^ (2 * m) := by
                rw [h2m3, add_comm (2 * m) 3, pow_add]
            _ = M ^ 3 * ((M / (2 * (m : ℝ))) ^ (2 * m) * (2 * (m : ℝ)) ^ (2 * m)) := by
                rw [div_pow, div_mul_cancel₀ _ (by positivity)]
            _ ≤ M ^ 3 * (Real.exp 3 * (2 * (m : ℝ)) ^ (2 * m)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
        rw [div_pow, div_pow, ← mul_div_assoc (M ^ 3),
          div_le_div_iff₀ (pow_pos (Real.exp_pos 1) _) (pow_pos (Real.exp_pos 1) _),
          show (Real.exp 1) ^ (2 * (m + 1) + 1) = Real.exp 3 * (Real.exp 1) ^ (2 * m) by
            rw [h2m3, add_comm (2 * m) 3, pow_add, ← Real.exp_nat_mul]; norm_num]
        calc M ^ (2 * (m + 1) + 1) * (Real.exp 1) ^ (2 * m)
            ≤ (M ^ 3 * (Real.exp 3 * (2 * (m : ℝ)) ^ (2 * m))) * (Real.exp 1) ^ (2 * m) :=
              mul_le_mul_of_nonneg_right h2 (pow_nonneg (Real.exp_pos 1).le _)
          _ = M ^ 3 * (2 * (m : ℝ)) ^ (2 * m) * (Real.exp 3 * (Real.exp 1) ^ (2 * m)) := by ring
      have hc_pow : coprimeConst ^ (2 * (m + 1) + 1) ≤ coprimeConst ^ (2 * m) :=
        pow_le_pow_of_le_one coprimeConst_pos.le coprimeConst_le_one (by omega)
      have hc_2m :
          coprimeConst ^ (2 * m) * ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m) =
            coprimeOddConst ^ (2 * m) * ((m : ℝ) / Real.exp 1) ^ (2 * m) := by
        rw [coprimeConst_eq_half_mul_odd, mul_pow,
          show (2 * (m : ℝ)) / Real.exp 1 = 2 * ((m : ℝ) / Real.exp 1) by ring, mul_pow]
        have h2half : (1 / 2 : ℝ) ^ (2 * m) * 2 ^ (2 * m) = 1 := by rw [← mul_pow]; norm_num
        calc (1 / 2 : ℝ) ^ (2 * m) * coprimeOddConst ^ (2 * m) *
              (2 ^ (2 * m) * ((m : ℝ) / Real.exp 1) ^ (2 * m))
            = ((1 / 2 : ℝ) ^ (2 * m) * 2 ^ (2 * m)) *
                (coprimeOddConst ^ (2 * m) * ((m : ℝ) / Real.exp 1) ^ (2 * m)) := by ring
          _ = coprimeOddConst ^ (2 * m) * ((m : ℝ) / Real.exp 1) ^ (2 * m) := by
              rw [h2half, one_mul]
      have hexp_odd :
          (((2 * (m + 1) + 1 : ℕ).factorial : ℝ)) *
              Real.exp (-(C + 2) * (((2 * (m + 1) + 1 : ℕ) : ℝ)) *
                (paramW m) ^ (-(1 / 4 : ℝ))) ≤
            (2 : ℝ) * Real.exp (-2 * C * (m : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ))) *
              ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m) := by
        set M : ℝ := ((2 * (m + 1) + 1 : ℕ) : ℝ)
        have hM_eq : M = 2 * (m : ℝ) + 3 := by dsimp only [M]; push_cast; ring
        have hM1 : (1 : ℝ) ≤ M := by
          dsimp only [M]; exact_mod_cast (by omega : 1 ≤ 2 * (m + 1) + 1)
        have hsq_poly : 3 * (M + 1) * M ^ 6 ≤ (3 * (M + 1) * M ^ 3) ^ 2 := by
          have h1 : 3 * (M + 1) * M ^ 6 = (3 * (M + 1) * M ^ 3) * M ^ 3 := by ring
          have h2 : M ^ 3 ≤ 3 * (M + 1) * M ^ 3 := by
            calc M ^ 3 = 1 * M ^ 3 := (one_mul _).symm
              _ ≤ (3 * (M + 1)) * M ^ 3 :=
                  mul_le_mul_of_nonneg_right (by linarith only [hM1]) (by positivity)
          rw [h1, sq]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
        have hfac_M : (((2 * (m + 1) + 1 : ℕ).factorial : ℝ)) ≤
            (3 * (M + 1) * M ^ 3) * (M / Real.exp 1) ^ (2 * (m + 1) + 1) := by
          dsimp only [M]; simpa [hk_eq] using hfac_N
        have hpoly_M : Real.log (3 * (M + 1) * M ^ 3) ≤ M * (paramW m) ^ (-(1 / 4 : ℝ)) := by
          dsimp only [M]; simpa [hk_eq] using hpoly_le
        have h1 : (((2 * (m + 1) + 1 : ℕ).factorial : ℝ)) ≤
            Real.exp (2 * M * (paramW m) ^ (-(1 / 4 : ℝ))) *
              ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m) := by
          calc (((2 * (m + 1) + 1 : ℕ).factorial : ℝ))
              ≤ (3 * (M + 1) * M ^ 3) * (M / Real.exp 1) ^ (2 * (m + 1) + 1) := hfac_M
            _ ≤ (3 * (M + 1) * M ^ 3) * (M ^ 3 * ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m)) :=
                mul_le_mul_of_nonneg_left hratio_odd (by positivity)
            _ = (3 * (M + 1) * M ^ 6) * ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m) := by ring
            _ ≤ Real.exp (2 * M * (paramW m) ^ (-(1 / 4 : ℝ))) *
                  ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [← Real.exp_log (show 0 < 3 * (M + 1) * M ^ 6 by positivity), Real.exp_le_exp]
                calc Real.log (3 * (M + 1) * M ^ 6)
                    ≤ Real.log ((3 * (M + 1) * M ^ 3) ^ 2) :=
                      Real.log_le_log (by positivity) hsq_poly
                  _ = 2 * Real.log (3 * (M + 1) * M ^ 3) := by rw [Real.log_pow]; norm_num
                  _ ≤ 2 * (M * (paramW m) ^ (-(1 / 4 : ℝ))) :=
                      mul_le_mul_of_nonneg_left hpoly_M (by norm_num)
                  _ = 2 * M * (paramW m) ^ (-(1 / 4 : ℝ)) := by ring
        calc (((2 * (m + 1) + 1 : ℕ).factorial : ℝ)) *
              Real.exp (-(C + 2) * M * (paramW m) ^ (-(1 / 4 : ℝ)))
            ≤ (Real.exp (2 * M * (paramW m) ^ (-(1 / 4 : ℝ))) *
                ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m)) *
              Real.exp (-(C + 2) * M * (paramW m) ^ (-(1 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp (-C * M * (paramW m) ^ (-(1 / 4 : ℝ))) *
                ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m) := by
              rw [mul_right_comm (Real.exp (2 * M * (paramW m) ^ (-(1 / 4 : ℝ)))) _ _,
                ← Real.exp_add]
              congr 2; ring
          _ ≤ (2 : ℝ) * Real.exp (-2 * C * (m : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ))) *
                ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m) := by
              have hexp_le : Real.exp (-C * M * (paramW m) ^ (-(1 / 4 : ℝ))) ≤
                  Real.exp (-2 * C * (m : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ))) := by
                rw [Real.exp_le_exp, hM_eq]
                have hlin : -C * (2 * (m : ℝ) + 3) ≤ -2 * C * (m : ℝ) := by linarith only [hC]
                calc -C * (2 * (m : ℝ) + 3) * (paramW m) ^ (-(1 / 4 : ℝ))
                    ≤ (-2 * C * (m : ℝ)) * (paramW m) ^ (-(1 / 4 : ℝ)) :=
                      mul_le_mul_of_nonneg_right hlin (Real.rpow_nonneg (paramW_pos m).le _)
                  _ = -2 * C * (m : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ)) := by ring
              have h1_le2 :
                  Real.exp (-C * M * (paramW m) ^ (-(1 / 4 : ℝ))) ≤
                    (2 : ℝ) * Real.exp (-2 * C * (m : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ))) := by
                linarith only
                  [hexp_le, Real.exp_pos (-2 * C * (m : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ)))]
              exact mul_le_mul_of_nonneg_right h1_le2
                (pow_nonneg (div_nonneg (by positivity) (Real.exp_pos 1).le) _)
      calc (((2 * (m + 1) + 1 : ℕ).factorial : ℝ)) *
            Real.exp (-(C + 2) * (((2 * (m + 1) + 1 : ℕ) : ℝ)) *
              (paramW m) ^ (-(1 / 4 : ℝ))) *
            coprimeConst ^ (2 * (m + 1) + 1)
          ≤ (((2 * (m + 1) + 1 : ℕ).factorial : ℝ)) *
              Real.exp (-(C + 2) * (((2 * (m + 1) + 1 : ℕ) : ℝ)) *
                (paramW m) ^ (-(1 / 4 : ℝ))) *
              coprimeConst ^ (2 * m) :=
            mul_le_mul_of_nonneg_left hc_pow (by positivity)
        _ ≤ ((2 : ℝ) * Real.exp (-2 * C * (m : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ))) *
              ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m)) * coprimeConst ^ (2 * m) :=
            mul_le_mul_of_nonneg_right hexp_odd (pow_nonneg coprimeConst_pos.le _)
        _ = (2 : ℝ) * Real.exp (-2 * C * (m : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ))) *
              (coprimeConst ^ (2 * m) * ((2 * (m : ℝ)) / Real.exp 1) ^ (2 * m)) := by ring
        _ = (2 : ℝ) * (Real.exp (-2 * C * (m : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ))) *
              coprimeOddConst ^ (2 * m) * ((m : ℝ) / Real.exp 1) ^ (2 * m)) := by
            rw [hc_2m]; ring
        _ ≤ (2 : ℝ) * (coprimeOddCount m : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hodd_sq (by norm_num)
        _ ≤ (coprimePermCount (2 * (m + 1) + 1) : ℝ) := hodd_step
  set δ : ℝ :=
    Real.exp (-(2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_le_half : δ ≤ coprimeConst / 2 := by
    have h1 : (2 / coprimeConst) ≤ δ⁻¹ := by
      dsimp only [δ]; rw [← Real.exp_neg]
      have heq_neg :
          -(-(2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) =
            (2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by ring
      rw [heq_neg]
      exact hS13_big
    have h2 : δ * (2 / coprimeConst) ≤ 1 := by
      calc δ * (2 / coprimeConst) ≤ δ * δ⁻¹ := mul_le_mul_of_nonneg_left h1 hδ_pos.le
        _ = 1 := mul_inv_cancel₀ hδ_pos.ne'
    have h3 : δ * 2 ≤ coprimeConst := by
      rwa [mul_div_assoc', div_le_one coprimeConst_pos] at h2
    linarith only [h3]
  have hbase_nn : 0 ≤ coprimeConst - δ := by linarith only [hδ_le_half, coprimeConst_pos]
  have hC2_le : (C + 2) * (paramW m) ^ (-(1 / 4 : ℝ)) ≤ δ := by
    have hC_ratio : (C + 2) ≤
        Real.exp ((2 : ℝ)⁻¹ ^ 14 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) :=
      hS14_big
    calc (C + 2) * (paramW m) ^ (-(1 / 4 : ℝ))
        ≤ Real.exp ((2 : ℝ)⁻¹ ^ 14 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) *
            Real.exp (-3 * (2 : ℝ)⁻¹ ^ 14 *
              Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) :=
          mul_le_mul hC_ratio hW_inv_le (Real.rpow_nonneg (paramW_pos m).le _) (Real.exp_pos _).le
      _ = δ := by
          have hcoeff : (2 : ℝ)⁻¹ ^ 14 - 3 * (2 : ℝ)⁻¹ ^ 14 = -(2 : ℝ)⁻¹ ^ 13 := by norm_num
          dsimp only [δ]; rw [← Real.exp_add]; congr 1
          calc (2 : ℝ)⁻¹ ^ 14 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) +
                -3 * (2 : ℝ)⁻¹ ^ 14 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))
              = ((2 : ℝ)⁻¹ ^ 14 - 3 * (2 : ℝ)⁻¹ ^ 14) *
                  Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by ring
            _ = -(2 : ℝ)⁻¹ ^ 13 *
                  Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by rw [hcoeff]
  have hstep_base :
      coprimeConst - δ ≤
        Real.exp (-(C + 2) * (paramW m) ^ (-(1 / 4 : ℝ))) * coprimeConst := by
    have h1 : 1 - (C + 2) * (paramW m) ^ (-(1 / 4 : ℝ)) ≤
        Real.exp (-(C + 2) * (paramW m) ^ (-(1 / 4 : ℝ))) := by
      linarith only [Real.add_one_le_exp (-(C + 2) * (paramW m) ^ (-(1 / 4 : ℝ)))]
    have h2 : coprimeConst * (1 - (C + 2) * (paramW m) ^ (-(1 / 4 : ℝ))) ≤
        Real.exp (-(C + 2) * (paramW m) ^ (-(1 / 4 : ℝ))) * coprimeConst := by
      rw [mul_comm (Real.exp _) coprimeConst]
      exact mul_le_mul_of_nonneg_left h1 coprimeConst_pos.le
    have h3 : coprimeConst * ((C + 2) * (paramW m) ^ (-(1 / 4 : ℝ))) ≤ δ := by
      calc coprimeConst * ((C + 2) * (paramW m) ^ (-(1 / 4 : ℝ)))
          ≤ 1 * δ := mul_le_mul coprimeConst_le_one hC2_le
              (mul_nonneg (by linarith only [hC]) (Real.rpow_nonneg (paramW_pos m).le _))
              zero_le_one
        _ = δ := one_mul δ
    linarith only [h2, h3]
  have hpow_base :
      (coprimeConst - δ) ^ N ≤
        Real.exp (-(C + 2) * (N : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ))) * coprimeConst ^ N := by
    calc (coprimeConst - δ) ^ N
        ≤ (Real.exp (-(C + 2) * (paramW m) ^ (-(1 / 4 : ℝ))) * coprimeConst) ^ N :=
          pow_le_pow_left₀ hbase_nn hstep_base N
      _ = Real.exp (-(C + 2) * (N : ℝ) * (paramW m) ^ (-(1 / 4 : ℝ))) * coprimeConst ^ N := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  exact (mul_le_mul_of_nonneg_left hpow_base (Nat.cast_nonneg _)).trans
    (by simpa [mul_assoc] using hmain_W)

/-- **Main Theorem (, lines 172–174)**: for $n$ sufficiently large,
$$n!\,\Bigl(c - \exp\bigl(-2^{-13}\sqrt{\log n\,\log\log n}\bigr)\Bigr)^n \le C(n) \le
  n!\,\Bigl(c + \exp\bigl(-2^{-13}\sqrt{\log n\,\log\log n}\bigr)\Bigr)^n,$$
where $c = \frac{1}{2}\prod_{p > 2} \frac{(p-1)^{2(1-1/p)}}{p(p-2)^{1-2/p}}$. -/
theorem coprimePermCount_main_bounds :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n.factorial : ℝ) *
          (coprimeConst -
            Real.exp (-(2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log n * Real.log (Real.log n)))) ^ n ≤
        (coprimePermCount n : ℝ) ∧
      (coprimePermCount n : ℝ) ≤
        (n.factorial : ℝ) *
          (coprimeConst +
            Real.exp (-(2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log n * Real.log (Real.log n)))) ^ n := by
  have hc_pos : 0 < coprimeConst := coprimeConst_pos
  filter_upwards [coprimePermCount_lower_bound, coprimePermCount_upper_bound] with n hlo hhi
  refine ⟨hlo, hhi.trans ?_⟩
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) (Nat.cast_nonneg _)
  have hexp :
      Real.exp (-(2 : ℝ)⁻¹ ^ 11 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) ≤
        Real.exp
          (-(2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
    rw [Real.exp_le_exp]
    have hsqrt_nn := Real.sqrt_nonneg (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))
    have hmul : (2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
        (2 : ℝ)⁻¹ ^ 11 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
      mul_le_mul_of_nonneg_right (by norm_num) hsqrt_nn
    linarith only [hmul]
  linarith only [hexp]

/-- **Asymptotic limit**: $(C(n) / n!)^{1/n} \to c$ as $n \to \infty$,
settling Pomerance's conjecture. -/
theorem coprimePermCount_asymptotic :
    Filter.Tendsto
      (fun n : ℕ ↦ ((coprimePermCount n : ℝ) / (n.factorial : ℝ)) ^ ((1 : ℝ) / n))
      Filter.atTop (nhds coprimeConst) := by
  have hlog_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_tend : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  have hδ_tend : Tendsto (fun n : ℕ ↦
      Real.exp (-(2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))))
      atTop (nhds 0) := by
    have hneg : Tendsto (fun n : ℕ ↦
        -(2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))
        atTop atBot := by
      have hpos : Tendsto (fun n : ℕ ↦
          (2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))
          atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity) <|
          Real.tendsto_sqrt_atTop.comp (hlog_tend.atTop_mul_atTop₀ hll_tend)
      have hcomp :
          (fun n : ℕ ↦
            -(2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) =
          Neg.neg ∘ (fun n : ℕ ↦
            (2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
        ext n; simp [neg_mul]
      rw [hcomp]
      exact tendsto_neg_atTop_atBot.comp hpos
    exact Real.tendsto_exp_atBot.comp hneg
  have hlo_tend : Tendsto (fun n : ℕ ↦
      coprimeConst -
        Real.exp (-(2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))))
      atTop (nhds coprimeConst) := by
    simpa using tendsto_const_nhds.sub hδ_tend
  have hhi_tend : Tendsto (fun n : ℕ ↦
      coprimeConst +
        Real.exp (-(2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))))
      atTop (nhds coprimeConst) := by
    simpa using tendsto_const_nhds.add hδ_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend ?_ ?_
  · filter_upwards [coprimePermCount_main_bounds,
      hδ_tend.eventually (eventually_le_nhds (half_pos coprimeConst_pos)),
      eventually_ge_atTop 1] with n ⟨hlo, _⟩ hδ hn1
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    set base := coprimeConst -
      Real.exp (-(2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))
    have hbase_nn : 0 ≤ base := by dsimp only [base]; linarith only [hδ, coprimeConst_pos]
    have hdiv : base ^ n ≤ (coprimePermCount n : ℝ) / (n.factorial : ℝ) :=
      (le_div_iff₀' hfac_pos).mpr hlo
    calc base = (base ^ n) ^ ((1 : ℝ) / n) := by
          rw [← Real.rpow_natCast base n, ← Real.rpow_mul hbase_nn, one_div,
            mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
      _ ≤ ((coprimePermCount n : ℝ) / (n.factorial : ℝ)) ^ ((1 : ℝ) / n) :=
          Real.rpow_le_rpow (pow_nonneg hbase_nn _) hdiv (by positivity)
  · filter_upwards [coprimePermCount_main_bounds, eventually_ge_atTop 1] with n ⟨_, hhi⟩ hn1
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hc_pos : 0 < coprimeConst := coprimeConst_pos
    set base := coprimeConst +
      Real.exp (-(2 : ℝ)⁻¹ ^ 13 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))
    have hbase_nn : 0 ≤ base := by dsimp only [base]; positivity
    have hdiv : (coprimePermCount n : ℝ) / (n.factorial : ℝ) ≤ base ^ n :=
      (div_le_iff₀' hfac_pos).mpr hhi
    calc ((coprimePermCount n : ℝ) / (n.factorial : ℝ)) ^ ((1 : ℝ) / n)
        ≤ (base ^ n) ^ ((1 : ℝ) / n) :=
          Real.rpow_le_rpow (by positivity) hdiv (by positivity)
      _ = base := by
          rw [← Real.rpow_natCast base n, ← Real.rpow_mul hbase_nn, one_div,
            mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]

end

end Papers.arxiv_2203_06268
