module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Duverney, Iekata Shiokawa,
   "Irrationality exponents of semi-regular continued fractions", arXiv:2202.10738,
   https://arxiv.org/abs/2202.10738. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10738.AdamsDavisonFormula
public import Papers.arxiv_2202_10738.GaloisPeriodic

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Section 7 Example 3: Golden Ratio, Liouville Criterion, and Reduced Quadratic Specializations

Formalizes the specializations and structural consequences of Section 7 Example 3
(`main.tex:1774-1924`) of Daniel Duverney and Iekata Shiokawa,
*"Irrationality exponents of semi-regular continued fractions"* (`arXiv:2202.10738`):

1. Exact golden-ratio evaluation `α = (1 + √5) / 2` (`main.tex:1774-1836, 1863-1868`), including
   `adDen_goldenRatio_eq_fib`, the explicit `(-1)^{F_{k+1}}` signs of `S_{-2}(α)`, the Case-1
   `IsSRCFBase` counterexample `not_isSRCFBase_ad_goldenRatio_neg_two`, and `(\ref{NbreOr})`:
   `μ(S₂(α)) = μ(S_{-2}(α)) = (3 + √5) / 2`.
2. Quotient bounds `c_{n+1} ≤ q_{n+1} / q_n ≤ c_{n+1} + 1` (strict `<` for all `n ≥ 2`, with
   exact Case-1 equality counterexamples at `n = 0, 1`), the Liouville characterization
   `Liouville (S_b(α)) ↔ ¬ BddAbove (Set.range (adDigit α))`, the `2 < μ(α) → Liouville (S_b(α))`
   implication, and the universal golden lower bound `(3 + √5) / 2 ≤ μ(S_b(α))`.
3. Reduced quadratic irrational evaluation `μ = 1 + max(β₁, …, β_H)` via `GaloisPeriodic` and the
   two-periodic formula `1 + max(α, α d / c)` (`main.tex:1880-1923`).

## Main declarations

- `Papers.arxiv_2202_10738.adDen_goldenRatio_eq_fib`,
  `Papers.arxiv_2202_10738.adSignA_goldenRatio_neg_two`,
  `Papers.arxiv_2202_10738.not_isSRCFBase_ad_goldenRatio_neg_two`,
  `Papers.arxiv_2202_10738.irrationalityExponent_adamsDavisonSeries_goldenRatio`:
  golden-ratio formulas, `S_{-2}` counterexample, and `(\ref{NbreOr})`.
- `Papers.arxiv_2202_10738.adDigit_le_adDen_div_le`,
  `Papers.arxiv_2202_10738.not_adDen_ratio_strict_at_zero_and_one`,
  `Papers.arxiv_2202_10738.liouville_adamsDavisonSeries_iff`,
  `Papers.arxiv_2202_10738.liouville_adamsDavisonSeries_of_two_lt`,
  `Papers.arxiv_2202_10738.goldenRatio_add_one_le_irrationalityExponent_adamsDavisonSeries`:
  ratio bounds, Liouville criterion, and universal golden lower bound.
- `Papers.arxiv_2202_10738.irrationalityExponent_adamsDavison_general_of_reduced_quad`,
  `Papers.arxiv_2202_10738.irrationalityExponent_adamsDavisonSeries_of_reduced_quad`,
  `Papers.arxiv_2202_10738.irrationalityExponent_adamsDavisonSeries_twoPeriodic`:
  reduced quadratic and two-periodic evaluations.

## Source correspondence

- `main.tex`, Section 7 Example 3 (`main.tex:1774-1836`,
  `1863-1924`).

## Formalization Notes

- `main.tex:1810, 1845-1863`: for `α = (1 + √5) / 2` and `b = -2`, `adNatB α (-2) 0 = 1` and
  `adSignA α (-2) 1 = -1`, so `IsSRCFBase` fails at `n = 1`
  (`not_isSRCFBase_ad_goldenRatio_neg_two`).
  Shifting from index `3` onward repairs this unconditionally.
- `main.tex:1871`: `c_{n+1} < q_{n+1} / q_n < c_{n+1} + 1` is asserted for all `n ≥ 0`, whereas
  `q₁ / q₀ = c₁` holds at `n = 0` and `q₂ / q₁ = c₂ + 1` holds at `n = 1` whenever `c₁ = 1`
  (`not_adDen_ratio_strict_at_zero_and_one`); both strict bounds hold for all `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2202_10738

open Filter Finset
open scoped ENNReal Topology

/-! ### Golden ratio specialization and `(\ref{NbreOr})` (`main.tex:1774-1868`) -/

/-- For `α = Real.goldenRatio`, `adHead α = 0`. -/
@[simp]
theorem adHead_goldenRatio : adHead Real.goldenRatio = 0 :=
  (adHead_eq_zero_iff Real.goldenRatio_pos).mpr Real.one_lt_goldenRatio

/-- For `α = Real.goldenRatio`, `adDigit α (k + 1) = 1` for every `k : ℕ`. -/
@[simp]
theorem adDigit_goldenRatio (k : ℕ) : adDigit Real.goldenRatio (k + 1) = 1 := by
  rw [adDigit_succ_eq_partialQuotient Real.goldenRatio_irrational k,
    ← Real.ofContFract_zero_one, Real.partialQuotient_ofContFract 0 fun _ ↦ le_rfl]

/-- For `α = Real.goldenRatio`, `adDen α n = Nat.fib (n + 1)` for all `n : ℕ`. -/
@[simp]
theorem adDen_goldenRatio_eq_fib (n : ℕ) : adDen Real.goldenRatio n = Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · rw [adDen_add_two, adDigit_goldenRatio, one_mul, ih (k + 1) (by omega), ih k (by omega)]
      conv_rhs => rw [show k + 2 + 1 = (k + 1) + 2 by omega, Nat.fib_add_two, add_comm]

/-- For `α = Real.goldenRatio`, `adCoeff α b 0 = 1` and
`adCoeff α b (k + 1) = b ^ Nat.fib (k + 1)`. -/
theorem adCoeff_goldenRatio (b : ℤ) :
    adCoeff Real.goldenRatio b 0 = 1 ∧
      ∀ k : ℕ, adCoeff Real.goldenRatio b (k + 1) = b ^ Nat.fib (k + 1) := by
  refine ⟨by simp [adCoeff_zero], fun k ↦ ?_⟩
  simp [adCoeff_succ]

/-- Explicit sign sequence for `S_{-2}(Real.goldenRatio)`: `adSignA φ (-2) 0 = 1` and
`adSignA φ (-2) (k + 1) = (-1) ^ Nat.fib (k + 2)` (`main.tex:1810-1835`). -/
theorem adSignA_goldenRatio_neg_two :
    adSignA Real.goldenRatio (-2) 0 = 1 ∧
      ∀ k : ℕ, adSignA Real.goldenRatio (-2) (k + 1) = (-1) ^ Nat.fib (k + 2) := by
  have hsign : ∀ m : ℕ, adSignSeq Real.goldenRatio (-2) (m + 2) = (-1) ^ Nat.fib (m + 1) := by
    intro m
    rw [adSignSeq_succ, (adCoeff_goldenRatio (-2)).2 m,
      show (-2 : ℤ) = (-1 : ℤ) * 2 by ring, mul_pow]
    have h2 : (0 : ℤ) < (2 : ℤ) ^ Nat.fib (m + 1) := pow_pos (by decide) _
    rcases Nat.even_or_odd (Nat.fib (m + 1)) with h | h
    · have hp : (-1 : ℤ) ^ Nat.fib (m + 1) = 1 := h.neg_one_pow
      rw [hp, one_mul]
      split_ifs with hle
      · rfl
      · omega
    · have hp : (-1 : ℤ) ^ Nat.fib (m + 1) = -1 := h.neg_one_pow
      rw [hp, neg_one_mul]
      split_ifs with hle
      · omega
      · rfl
  have hs1 : adSignSeq Real.goldenRatio (-2) 1 = 1 := by
    rw [adSignSeq_succ, (adCoeff_goldenRatio (-2)).1]; decide
  refine ⟨by rw [adSignA_def, adSignSeq_zero, hs1, one_mul], fun k ↦ ?_⟩
  cases k with
  | zero =>
    rw [adSignA_def, hs1, hsign 0, one_mul]; decide
  | succ m =>
    rw [adSignA_def, hsign m, hsign (m + 1), ← pow_add,
      show Nat.fib (m + 1) + Nat.fib (m + 1 + 1) = Nat.fib (m + 1 + 2) from
        (Nat.fib_add_two (n := m + 1)).symm]

/-- **Case-1 boundary counterexample for `S_{-2}((1 + √5) / 2)` (`main.tex:1810, 1845-1863`)**:
`IsSRCFBase` fails at `k = 0` (`n = 1`) because `b₁ + a₂ = 1 + (-1) = 0 < 1`. -/
theorem not_isSRCFBase_ad_goldenRatio_neg_two :
    ¬ IsSRCFBase (adSignA Real.goldenRatio (-2)) (adNatB Real.goldenRatio (-2)) := by
  intro h
  have h0 := h.one_le_add 0
  have hb0 : adNatB Real.goldenRatio (-2) 0 = 1 := by
    rw [adNatB_def, (adCoeff_goldenRatio (-2)).1]; decide
  have ha1 : adSignA Real.goldenRatio (-2) 1 = -1 := by
    simpa using adSignA_goldenRatio_neg_two.2 0
  rw [Nat.zero_add, hb0, ha1] at h0; omega

/-- **Golden-ratio Adams–Davison evaluation (`(\ref{NbreOr})`, `main.tex:1863-1868`)**: for every
integer `|b| ≥ 2` (and in particular `b = 2` and `b = -2`),
`TauCeti.irrationalityExponent (adamsDavisonSeries Real.goldenRatio b) =
  ENNReal.ofReal ((3 + √5) / 2)`. -/
theorem irrationalityExponent_adamsDavisonSeries_goldenRatio {b : ℤ} (hb : 1 < b.natAbs) :
    TauCeti.irrationalityExponent (adamsDavisonSeries Real.goldenRatio b) =
      ENNReal.ofReal ((3 + √5) / 2) := by
  rw [irrationalityExponent_adamsDavisonSeries Real.goldenRatio_pos Real.goldenRatio_irrational hb]
  have htend_fib : Tendsto (fun n : ℕ ↦ (adDen Real.goldenRatio (n + 1) : ℝ) /
      (adDen Real.goldenRatio n : ℝ)) atTop (𝓝 Real.goldenRatio) := by
    have hdiff : Tendsto (fun n : ℕ ↦ (Nat.fib (n + 2) : ℝ) / (Nat.fib (n + 1) : ℝ) -
        Real.goldenRatio) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ ↦ |Real.goldenConj| ^ (n + 1)) ?_ ?_
      · refine Eventually.of_forall fun n ↦ ?_
        have hfib : (Nat.fib (n + 2) : ℝ) - Real.goldenRatio * (Nat.fib (n + 1) : ℝ) =
            Real.goldenConj ^ (n + 1) := by
          simpa only [show n + 1 + 1 = n + 2 from rfl] using
            Real.fib_succ_sub_goldenRatio_mul_fib (n + 1)
        have hpos : (1 : ℝ) ≤ (Nat.fib (n + 1) : ℝ) := by
          exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
        have hfib_pos : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) := by linarith
        have heq : (Nat.fib (n + 2) : ℝ) / (Nat.fib (n + 1) : ℝ) - Real.goldenRatio =
            Real.goldenConj ^ (n + 1) / (Nat.fib (n + 1) : ℝ) := by
          calc (Nat.fib (n + 2) : ℝ) / (Nat.fib (n + 1) : ℝ) - Real.goldenRatio
              = ((Nat.fib (n + 2) : ℝ) - Real.goldenRatio * (Nat.fib (n + 1) : ℝ)) /
                  (Nat.fib (n + 1) : ℝ) := by field_simp [hfib_pos.ne']
            _ = Real.goldenConj ^ (n + 1) / (Nat.fib (n + 1) : ℝ) := by rw [hfib]
        rw [Real.norm_eq_abs, heq, abs_div, abs_pow, abs_of_pos hfib_pos]
        exact div_le_self (by positivity) hpos
      · have hlt : |Real.goldenConj| < 1 :=
          abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩
        exact (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hlt).comp
          (tendsto_add_atTop_nat 1)
    have hadd := hdiff.add_const Real.goldenRatio
    rw [zero_add] at hadd
    refine hadd.congr fun n ↦ ?_
    simp only [adDen_goldenRatio_eq_fib, sub_add_cancel]
  rw [(ENNReal.tendsto_ofReal htend_fib).limsup_eq,
    show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
    ← ENNReal.ofReal_add zero_le_one Real.goldenRatio_pos.le]
  congr 1; rw [Real.goldenRatio]; ring

/-! ### Ratio bounds, Liouville characterization, and universal golden lower bound -/

private lemma adDen_le_succ' {α : ℝ} (hα : Irrational α) (n : ℕ) :
    adDen α n ≤ adDen α (n + 1) := by
  rw [adDen_succ_eq_mul_add_pred]
  nlinarith [one_le_adDigit_succ hα n, one_le_adDen hα n]

/-- Bounds `c_{n+1} ≤ q_{n+1} / q_n ≤ c_{n+1} + 1` for all `n ≥ 0`, and strict inequalities
`c_{n+1} < q_{n+1} / q_n < c_{n+1} + 1` for all `n ≥ 2` (`main.tex:1871`, repaired). -/
theorem adDigit_le_adDen_div_le {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (adDigit α (n + 1) : ℝ) ≤ (adDen α (n + 1) : ℝ) / (adDen α n : ℝ) ∧
      (adDen α (n + 1) : ℝ) / (adDen α n : ℝ) ≤ (adDigit α (n + 1) : ℝ) + 1 ∧
      (2 ≤ n →
        (adDigit α (n + 1) : ℝ) < (adDen α (n + 1) : ℝ) / (adDen α n : ℝ) ∧
        (adDen α (n + 1) : ℝ) / (adDen α n : ℝ) < (adDigit α (n + 1) : ℝ) + 1) := by
  have hqn_pos : (0 : ℝ) < (adDen α n : ℝ) := Nat.cast_pos.mpr (one_le_adDen hα n)
  have hrec : (adDen α (n + 1) : ℝ) / (adDen α n : ℝ) =
      (adDigit α (n + 1) : ℝ) + (adPredDen α n : ℝ) / (adDen α n : ℝ) := by
    have hZ : (adDen α (n + 1) : ℝ) =
        (adDigit α (n + 1) : ℝ) * (adDen α n : ℝ) + (adPredDen α n : ℝ) := by
      exact_mod_cast adDen_succ_eq_mul_add_pred α n
    field_simp [hqn_pos.ne']; linarith
  have hpred_le : (adPredDen α n : ℝ) ≤ (adDen α n : ℝ) := by
    cases n with
    | zero => simp [adPredDen_zero]
    | succ m => rw [adPredDen_succ]; exact_mod_cast adDen_le_succ' hα m
  have hdiv_le : (adPredDen α n : ℝ) / (adDen α n : ℝ) ≤ 1 := (div_le_one hqn_pos).mpr hpred_le
  have hdiv_nn : 0 ≤ (adPredDen α n : ℝ) / (adDen α n : ℝ) := by positivity
  refine ⟨by linarith, by linarith, fun hn2 ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
  have hm1_pos : (0 : ℝ) < (adDen α (m + 1) : ℝ) := Nat.cast_pos.mpr (one_le_adDen hα (m + 1))
  have hm2_pos : (0 : ℝ) < (adDen α (m + 2) : ℝ) := Nat.cast_pos.mpr (one_le_adDen hα (m + 2))
  have hlt : adDen α (m + 1) < adDen α (m + 2) := by
    rw [adDen_add_two]
    nlinarith [one_le_adDigit_succ hα (m + 1), one_le_adDen hα (m + 1), one_le_adDen hα m]
  have hdiv_pos : 0 < (adPredDen α (m + 2) : ℝ) / (adDen α (m + 2) : ℝ) := by
    rw [adPredDen_succ]; exact div_pos hm1_pos hm2_pos
  have hdiv_lt1 : (adPredDen α (m + 2) : ℝ) / (adDen α (m + 2) : ℝ) < 1 := by
    rw [adPredDen_succ]; exact (div_lt_one hm2_pos).mpr (by exact_mod_cast hlt)
  exact ⟨by linarith, by linarith⟩

/-- **Case-1 boundary counterexample for `main.tex:1871`**: at `n = 0`, `q₁ / q₀ = c₁` holds for
every `α`, and at `n = 1` when `c₁ = 1` (e.g., `α = Real.goldenRatio`), `q₂ / q₁ = c₂ + 1`. -/
theorem not_adDen_ratio_strict_at_zero_and_one :
    ((adDen Real.goldenRatio 1 : ℝ) / (adDen Real.goldenRatio 0 : ℝ) =
      (adDigit Real.goldenRatio 1 : ℝ)) ∧
    ((adDen Real.goldenRatio 2 : ℝ) / (adDen Real.goldenRatio 1 : ℝ) =
      (adDigit Real.goldenRatio 2 : ℝ) + 1) := by
  simp only [adDen_goldenRatio_eq_fib, adDigit_goldenRatio]
  norm_num [Nat.fib_add_two]

/-- **Liouville characterization (`main.tex:1869-1873`)**: for irrational `α > 0` and integer
`|b| ≥ 2`, `adamsDavisonSeries α b` is a Liouville number if and only if `adDigit α` is
unbounded. -/
theorem liouville_adamsDavisonSeries_iff {α : ℝ} (hα_pos : 0 < α) (hα : Irrational α)
    {b : ℤ} (hb : 1 < b.natAbs) :
    Liouville (adamsDavisonSeries α b) ↔ ¬ BddAbove (Set.range (adDigit α)) := by
  rw [← TauCeti.irrationalityExponent_eq_top_iff,
    irrationalityExponent_adamsDavisonSeries hα_pos hα hb, ENNReal.add_eq_top,
    or_iff_right ENNReal.one_ne_top]
  constructor
  · rintro htop ⟨M, hM⟩
    have hle : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((adDen α (n + 1) : ℝ) / (adDen α n : ℝ)) ≤
          ENNReal.ofReal ((M : ℝ) + 1) :=
      Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal
        ((adDigit_le_adDen_div_le hα n).2.1.trans (by
          have : (adDigit α (n + 1) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM ⟨n + 1, rfl⟩
          linarith))
    have hlim_le := limsup_le_of_le (by isBoundedDefault) hle
    rw [htop] at hlim_le
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hlim_le)
  · intro hunb
    refine eq_top_iff.mpr (le_of_forall_lt fun y hy ↦ ?_)
    obtain ⟨z, hyz, hz⟩ := exists_between hy
    refine lt_of_lt_of_le hyz (le_limsup_of_frequently_le (frequently_atTop.mpr fun N ↦ ?_)
      (by isBoundedDefault))
    have hz_ne : z ≠ ⊤ := ne_top_of_lt hz
    have hnot : ¬ BddAbove (Set.range fun k : ℕ ↦ adDigit α (k + N + 1)) := fun ⟨M, hM⟩ ↦ by
      apply hunb
      refine ⟨max M (Finset.sup (Finset.range (N + 1)) (adDigit α)), ?_⟩
      rintro _ ⟨j, rfl⟩
      by_cases hj : j < N + 1
      · exact le_trans (Finset.le_sup (Finset.mem_range.mpr hj)) (le_max_right _ _)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : N + 1 ≤ j)
        rw [show k + (N + 1) = k + N + 1 by omega]
        exact le_trans (hM ⟨k, rfl⟩) (le_max_left _ _)
    rw [not_bddAbove_iff] at hnot
    obtain ⟨m, ⟨k, rfl⟩, hm⟩ := hnot (Nat.ceil z.toReal + 1)
    refine ⟨k + N, by omega, ?_⟩
    have hz_le : z ≤ ENNReal.ofReal (adDigit α (k + N + 1) : ℝ) := by
      calc z = ENNReal.ofReal z.toReal := (ENNReal.ofReal_toReal hz_ne).symm
        _ ≤ ENNReal.ofReal (Nat.ceil z.toReal + 1 : ℕ) :=
            ENNReal.ofReal_le_ofReal (by push_cast; linarith [Nat.le_ceil z.toReal])
        _ ≤ ENNReal.ofReal (adDigit α (k + N + 1) : ℝ) :=
            ENNReal.ofReal_le_ofReal (by exact_mod_cast hm.le)
    exact hz_le.trans (ENNReal.ofReal_le_ofReal (adDigit_le_adDen_div_le hα (k + N)).1)

private lemma inv_eq_ofContFract_adHead_adDigit {α : ℝ} (hα : Irrational α) :
    α⁻¹ = Real.ofContFract (adHead α) (fun k ↦ adDigit α (k + 1)) := by
  have ha_dig : ∀ j, 1 ≤ j → 1 ≤ GenContFract.cfDigit (Int.fract α⁻¹) j := fun j hj ↦
    adDigit_def α ▸ one_le_adDigit_of_pos hα hj
  have ha_pos : ∀ k : ℕ, 1 ≤ adDigit α (k + 1) := fun k ↦ one_le_adDigit_succ hα k
  have hcf : Int.fract α⁻¹ = GenContFract.infEvalInt 0 (adDigit α) := by
    rw [adDigit_def]
    exact GenContFract.eq_infEvalInt_of_one_le_cfDigit ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      ha_dig
  have hinf : α⁻¹ = GenContFract.infEvalInt (adHead α) (adDigit α) := by
    rw [← Int.floor_add_fract α⁻¹, ← adHead_def, hcf,
      ← GenContFract.infEvalInt_eq_add (adHead α) fun j hj ↦ one_le_adDigit_of_pos hα hj]
  have hfin_tend := GenContFract.tendsto_finEvalInt (adHead α)
    (fun j hj ↦ one_le_adDigit_of_pos hα hj)
  have hof_tend := Real.tendsto_ofContFract_convs (adHead α) ha_pos
  have hden_eq : ∀ n : ℕ,
      GenContFract.cfDenSeq (adDigit α) n = Real.contDen (fun k ↦ adDigit α (k + 1)) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | k
      · simp
      · simp
      · rw [GenContFract.cfDenSeq_add_two, Real.contDen_add_two, ih (k + 1) (by omega),
          ih k (by omega)]
  have hnum_eq : ∀ n : ℕ,
      GenContFract.cfNumSeqInt (adHead α) (adDigit α) n =
        Real.contNum (adHead α) (fun k ↦ adDigit α (k + 1)) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | k
      · simp
      · simp
      · rw [GenContFract.cfNumSeqInt_add_two, Real.contNum_add_two, ih (k + 1) (by omega),
          ih k (by omega)]
  have hfin_congr : ∀ n : ℕ,
      GenContFract.finEvalInt (adHead α) (adDigit α) n =
        (GenContFract.ofSeq (adHead α) (fun k ↦ adDigit α (k + 1))).convs n := fun n ↦ by
    rw [GenContFract.finEvalInt_eq_div (adHead α) (fun j hj _ ↦ one_le_adDigit_of_pos hα hj),
      GenContFract.ofSeq_convs, hnum_eq, hden_eq]
  rw [hinf]
  exact tendsto_nhds_unique hfin_tend (hof_tend.congr fun n ↦ (hfin_congr n).symm)

/-- If `2 < TauCeti.irrationalityExponent α`, then `adamsDavisonSeries α b` is a Liouville number
(`main.tex:1872-1873`). -/
theorem liouville_adamsDavisonSeries_of_two_lt {α : ℝ} (hα_pos : 0 < α) (hα : Irrational α)
    {b : ℤ} (hb : 1 < b.natAbs) (hmu : 2 < TauCeti.irrationalityExponent α) :
    Liouville (adamsDavisonSeries α b) := by
  rw [liouville_adamsDavisonSeries_iff hα_pos hα hb]
  intro ⟨M, hM⟩
  have ha_pos : ∀ k : ℕ, 1 ≤ adDigit α (k + 1) := fun k ↦ one_le_adDigit_succ hα k
  have hmu_inv : TauCeti.irrationalityExponent α⁻¹ = 2 := by
    rw [inv_eq_ofContFract_adHead_adDigit hα]
    exact Real.irrationalityExponent_ofContFract_of_bdd (adHead α) ha_pos
      ⟨M, fun k ↦ hM ⟨k + 1, rfl⟩⟩
  rw [TauCeti.irrationalityExponent_inv] at hmu_inv
  rw [hmu_inv] at hmu; exact lt_irrefl 2 hmu

private lemma limsup_shift_one (f : ℕ → ℝ≥0∞) :
    limsup (fun n : ℕ ↦ f (n + 1)) atTop = limsup f atTop := by
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ limsup_le_of_le (by isBoundedDefault) ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hc)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ (hN (n + 1) (by omega)).le⟩
  · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦
      le_limsup_of_frequently_le (frequently_atTop.mpr fun N ↦ ?_) (by isBoundedDefault)
    obtain ⟨m, hm, hmc⟩ := frequently_atTop.mp
      (frequently_lt_of_lt_limsup (by isBoundedDefault) hc) (N + 1)
    refine ⟨m - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega)]; exact hmc.le

/-- **Universal golden lower bound (`main.tex:1875-1879`)**: for every irrational `α > 0` and
integer `|b| ≥ 2`, `(3 + √5) / 2 ≤ TauCeti.irrationalityExponent (adamsDavisonSeries α b)`. -/
theorem goldenRatio_add_one_le_irrationalityExponent_adamsDavisonSeries
    {α : ℝ} (hα_pos : 0 < α) (hα : Irrational α) {b : ℤ} (hb : 1 < b.natAbs) :
    ENNReal.ofReal ((3 + √5) / 2) ≤ TauCeti.irrationalityExponent (adamsDavisonSeries α b) := by
  rw [irrationalityExponent_adamsDavisonSeries hα_pos hα hb]
  let r : ℕ → ℝ := fun n ↦ (adDen α (n + 1) : ℝ) / (adDen α n : ℝ)
  let L := limsup (fun n ↦ ENNReal.ofReal (r n)) atTop
  by_cases hL : L = ⊤
  · change 1 + L ≥ _; rw [hL, add_top]; exact le_top
  · have hr_ge1 : ∀ n : ℕ, 1 ≤ r n := fun n ↦
      (one_le_div (Nat.cast_pos.mpr (one_le_adDen hα n))).mpr
        (by exact_mod_cast adDen_le_succ' hα n)
    have hr_rec : ∀ n : ℕ, 1 + (r n)⁻¹ ≤ r (n + 1) := fun n ↦ by
      have hqn : (0 : ℝ) < (adDen α n : ℝ) := Nat.cast_pos.mpr (one_le_adDen hα n)
      have hqn1 : (0 : ℝ) < (adDen α (n + 1) : ℝ) := Nat.cast_pos.mpr (one_le_adDen hα (n + 1))
      have hc : (1 : ℝ) ≤ (adDigit α (n + 2) : ℝ) := by
        exact_mod_cast one_le_adDigit_succ hα (n + 1)
      have hrec : (adDen α (n + 2) : ℝ) =
          (adDigit α (n + 2) : ℝ) * (adDen α (n + 1) : ℝ) + (adDen α n : ℝ) := by
        exact_mod_cast adDen_add_two α n
      dsimp only [r]; rw [inv_div]
      calc 1 + (adDen α n : ℝ) / (adDen α (n + 1) : ℝ)
          ≤ (adDigit α (n + 2) : ℝ) + (adDen α n : ℝ) / (adDen α (n + 1) : ℝ) := by gcongr
        _ = (adDen α (n + 2) : ℝ) / (adDen α (n + 1) : ℝ) := by
            field_simp [hqn1.ne']; linarith
    have hL_ge1 : 1 ≤ L.toReal := by
      have h1 : 1 ≤ L := le_limsup_of_frequently_le
        (frequently_atTop.mpr fun n ↦
          ⟨n, le_rfl, by simpa using ENNReal.ofReal_le_ofReal (hr_ge1 n)⟩)
        (by isBoundedDefault)
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hL).mpr h1
    have hquad : L.toReal ^ 2 ≥ L.toReal + 1 := by
      have hstep : ∀ ε : ℝ, 0 < ε → 1 + 1 / (L.toReal + ε) ≤ L.toReal := fun ε hε ↦ by
        have hlt : L < ENNReal.ofReal (L.toReal + ε) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hL]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
        have hev : ∀ᶠ n : ℕ in atTop, r n < L.toReal + ε := by
          filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
          exact (ENNReal.ofReal_lt_ofReal_iff'.mp hn).1
        have hev2 : ∀ᶠ n : ℕ in atTop,
            ENNReal.ofReal (1 + 1 / (L.toReal + ε)) ≤ ENNReal.ofReal (r (n + 1)) := by
          filter_upwards [hev] with n hn
          apply ENNReal.ofReal_le_ofReal
          calc 1 + 1 / (L.toReal + ε) ≤ 1 + 1 / r n := by
                gcongr; linarith [hr_ge1 n]
            _ = 1 + (r n)⁻¹ := by rw [one_div]
            _ ≤ r (n + 1) := hr_rec n
        have hle' : ENNReal.ofReal (1 + 1 / (L.toReal + ε)) ≤ L := by
          change ENNReal.ofReal (1 + 1 / (L.toReal + ε)) ≤
            limsup (fun n ↦ ENNReal.ofReal (r n)) atTop
          rw [← limsup_shift_one (fun k ↦ ENNReal.ofReal (r k))]
          exact le_limsup_of_frequently_le hev2.frequently (by isBoundedDefault)
        have h0 := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hL).mpr hle'
        rwa [ENNReal.toReal_ofReal (by positivity)] at h0
      have hmul_eps : ∀ ε : ℝ, 0 < ε → L.toReal + 1 - L.toReal ^ 2 ≤ ε * (L.toReal - 1) := by
        intro ε hε
        have hs := hstep ε hε
        have hpos : 0 < L.toReal + ε := by linarith
        have h1 : (1 + 1 / (L.toReal + ε)) * (L.toReal + ε) ≤ L.toReal * (L.toReal + ε) :=
          mul_le_mul_of_nonneg_right hs hpos.le
        have h2 : (1 + 1 / (L.toReal + ε)) * (L.toReal + ε) = L.toReal + ε + 1 := by
          field_simp [hpos.ne']
        linarith
      by_contra! hlt
      rcases eq_or_lt_of_le hL_ge1 with h1 | hgt1
      · have h2 := hmul_eps 1 one_pos; rw [← h1] at h2; linarith
      · have hε : 0 < (L.toReal + 1 - L.toReal ^ 2) / (2 * (L.toReal - 1)) := by positivity
        have h2 := hmul_eps _ hε
        have hid : ((L.toReal + 1 - L.toReal ^ 2) / (2 * (L.toReal - 1))) * (L.toReal - 1) =
            (L.toReal + 1 - L.toReal ^ 2) / 2 := by
          field_simp [show L.toReal - 1 ≠ 0 by linarith]
        linarith
    have hsq : 5 ≤ (2 * L.toReal - 1) ^ 2 := by linarith
    have hsqrt : √5 ≤ 2 * L.toReal - 1 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * L.toReal - 1)]
      exact Real.sqrt_le_sqrt hsq
    calc ENNReal.ofReal ((3 + √5) / 2)
        ≤ ENNReal.ofReal (1 + L.toReal) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 1 + L := by
          rw [ENNReal.ofReal_add zero_le_one (by linarith), ENNReal.ofReal_one,
            ENNReal.ofReal_toReal hL]

/-! ### Reduced quadratic and two-periodic specializations (`main.tex:1880-1923`) -/

/-- **Reduced quadratic irrational specialization (`main.tex:1880-1915`, arbitrary signs)**:
if `α` is a reduced quadratic irrational (`1 < α`, `-1 < α* < 0`) with pure period `H ≥ 1`, then
for any integer `|b| ≥ 2`, head `b₀ : ℤ`, and sign sequence `a : ℕ → ℤ` with `a k ∈ {-1, 1}`,
`b₀ + a₁/b₁ + a₂/b₂ + …` converges to a limit `L` with
`TauCeti.irrationalityExponent L = ENNReal.ofReal (1 + max(β₁, …, β_H))`. -/
theorem irrationalityExponent_adamsDavison_general_of_reduced_quad
    {α : ℝ} (hqi : Real.IsQuadraticIrrational α) (h1 : 1 < α) (hlo : -1 < hqi.conj)
    (hhi : hqi.conj < 0) {H : ℕ} (hper : Real.IsPurelyPeriodicWith α H)
    {b : ℤ} (hb : 1 < b.natAbs) (b₀ : ℤ) {a : ℕ → ℤ} (ha : ∀ k : ℕ, a k = -1 ∨ a k = 1) :
    (∃ L : ℝ, Tendsto (srcfGCF b₀ a (adNatB α b)).convs atTop (𝓝 L) ∧
      TauCeti.irrationalityExponent L =
        ENNReal.ofReal (1 + Finset.sup' Finset.univ ⟨⟨0, hper.period_pos⟩, Finset.mem_univ _⟩
          fun i : Fin H ↦ galoisBeta hqi i.1)) ∧
      (IsSRCFBase a (adNatB α b) →
        TauCeti.irrationalityExponent (srcfVal b₀ a (adNatB α b)) =
          ENNReal.ofReal (1 + Finset.sup' Finset.univ ⟨⟨0, hper.period_pos⟩, Finset.mem_univ _⟩
            fun i : Fin H ↦ galoisBeta hqi i.1)) := by
  have h0_mem : (⟨0, hper.period_pos⟩ : Fin H) ∈ (Finset.univ : Finset (Fin H)) :=
    Finset.mem_univ _
  have hM_nn : 0 ≤ Finset.sup' Finset.univ ⟨⟨0, hper.period_pos⟩, h0_mem⟩
      fun i : Fin H ↦ galoisBeta hqi i.1 := by
    refine le_trans ?_ (Finset.le_sup' (fun i : Fin H ↦ galoisBeta hqi i.1) h0_mem)
    rw [galoisBeta_zero, ← inv_neg]
    exact (inv_pos.mpr (by linarith)).le
  have hsup : 1 + limsup (fun n : ℕ ↦ ENNReal.ofReal ((adDen α (n + 1) : ℝ) / (adDen α n : ℝ)))
        atTop =
      ENNReal.ofReal (1 + Finset.sup' Finset.univ ⟨⟨0, hper.period_pos⟩, h0_mem⟩
        fun i : Fin H ↦ galoisBeta hqi i.1) := by
    rw [limsup_adDen_succ_div_eq_max hqi h1 hlo hhi hper,
      show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num, ← ENNReal.ofReal_add zero_le_one hM_nn]
  obtain ⟨⟨L, ht, hmu⟩, hbase⟩ := irrationalityExponent_adamsDavison_general hqi.irrational hb b₀ ha
  refine ⟨⟨L, ht, hmu.trans hsup⟩, fun hsr ↦ (hbase hsr).trans hsup⟩

/-- **Reduced quadratic irrational specialization (`main.tex:1880-1915`, `S_b(α)`)**: if `α` is
a reduced quadratic irrational (`1 < α`, `-1 < α* < 0`) with pure period `H ≥ 1`, then for any
integer `|b| ≥ 2`,
`TauCeti.irrationalityExponent (adamsDavisonSeries α b) = ENNReal.ofReal (1 + max(β₁, …, β_H))`.
-/
theorem irrationalityExponent_adamsDavisonSeries_of_reduced_quad
    {α : ℝ} (hqi : Real.IsQuadraticIrrational α) (h1 : 1 < α) (hlo : -1 < hqi.conj)
    (hhi : hqi.conj < 0) {H : ℕ} (hper : Real.IsPurelyPeriodicWith α H)
    {b : ℤ} (hb : 1 < b.natAbs) :
    TauCeti.irrationalityExponent (adamsDavisonSeries α b) =
      ENNReal.ofReal (1 + Finset.sup' Finset.univ ⟨⟨0, hper.period_pos⟩, Finset.mem_univ _⟩
        fun i : Fin H ↦ galoisBeta hqi i.1) := by
  have hα_pos : 0 < α := zero_lt_one.trans h1
  rw [irrationalityExponent_adamsDavisonSeries hα_pos hqi.irrational hb,
    limsup_adDen_succ_div_eq_max hqi h1 hlo hhi hper]
  have h0_mem : (⟨0, hper.period_pos⟩ : Fin H) ∈ (Finset.univ : Finset (Fin H)) :=
    Finset.mem_univ _
  have hM_nn : 0 ≤ Finset.sup' Finset.univ ⟨⟨0, hper.period_pos⟩, h0_mem⟩
      fun i : Fin H ↦ galoisBeta hqi i.1 := by
    refine le_trans ?_ (Finset.le_sup' (fun i : Fin H ↦ galoisBeta hqi i.1) h0_mem)
    rw [galoisBeta_zero, ← inv_neg]
    exact (inv_pos.mpr (by linarith)).le
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num, ← ENNReal.ofReal_add zero_le_one hM_nn]

/-- **Two-periodic quadratic irrational specialization (`main.tex:1915-1923`)**: for positive
integers `c, d ≥ 1`, `α = Real.ofContFract c (if k % 2 = 0 then d else c)` satisfies
`d α² - c d α - c = 0`, and for any integer `|b| ≥ 2`,
`TauCeti.irrationalityExponent (adamsDavisonSeries α b) = ENNReal.ofReal (1 + max α (α * d / c))`.
-/
theorem irrationalityExponent_adamsDavisonSeries_twoPeriodic {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d)
    {b : ℤ} (hb : 1 < b.natAbs) :
    let α := Real.ofContFract (c : ℤ) (fun k ↦ if k % 2 = 0 then d else c)
    (d : ℝ) * α ^ 2 - (c * d : ℝ) * α - (c : ℝ) = 0 ∧
      TauCeti.irrationalityExponent (adamsDavisonSeries α b) =
        ENNReal.ofReal (1 + max α (α * (d : ℝ) / (c : ℝ))) := by
  intro α
  obtain ⟨hper, hqi, hquad, hfun⟩ := twoPeriodic_quad_and_beta hc hd
  obtain ⟨h1, hlo, hhi, hb0, hb1⟩ := hfun hqi
  have hspec := irrationalityExponent_adamsDavisonSeries_of_reduced_quad hqi h1 hlo hhi hper hb
  have hsup : Finset.sup' Finset.univ ⟨⟨0, hper.period_pos⟩, Finset.mem_univ _⟩
      (fun i : Fin 2 ↦ galoisBeta hqi i.1) = max α (α * (d : ℝ) / (c : ℝ)) := by
    have hmem0 : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ _
    have hmem1 : (1 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ _
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i
      · change galoisBeta hqi 0 ≤ _; rw [hb0]; exact le_max_right _ _
      · change galoisBeta hqi 1 ≤ _; rw [hb1]; exact le_max_left _ _
    · refine max_le ?_ ?_
      · have hle1 : galoisBeta hqi 1 ≤ Finset.sup' Finset.univ ⟨⟨0, hper.period_pos⟩,
            Finset.mem_univ _⟩ (fun i : Fin 2 ↦ galoisBeta hqi i.1) :=
          Finset.le_sup' (fun i : Fin 2 ↦ galoisBeta hqi i.1) hmem1
        rwa [hb1] at hle1
      · have hle0 : galoisBeta hqi 0 ≤ Finset.sup' Finset.univ ⟨⟨0, hper.period_pos⟩,
            Finset.mem_univ _⟩ (fun i : Fin 2 ↦ galoisBeta hqi i.1) :=
          Finset.le_sup' (fun i : Fin 2 ↦ galoisBeta hqi i.1) hmem0
        rwa [hb0] at hle0
  exact ⟨hquad, by rw [hspec, hsup]⟩

end Papers.arxiv_2202_10738
