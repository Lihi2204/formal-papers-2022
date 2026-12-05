module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Sadani, "Stability of a new
   generalized reciprocal type functional equation", arXiv:2206.03561,
   https://arxiv.org/abs/2206.03561. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03561.RealStability

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Stability Corollaries in Non-Zero Real Numbers (`arXiv:2206.03561`, Section 3)

This module formalizes Section 3 (`Corollaries 1–4`, `main.tex` lines 226–282) of Idir Sadani,
*"Stability of a new generalized reciprocal type functional equation"* (`arXiv:2206.03561`),
together with non-vacuous constant-bound witnesses, strictly positive reciprocal counterexamples
for negative exponents $\alpha < -l$ / $p + q < -l$, and unified repaired forms for all
$\alpha \ne -l$ / $p + q \ne -l$.

## Main declarations

- `Papers.arxiv_2206_03561.real_stability_cor1_of_not_four_dvd`,
  `Papers.arxiv_2206_03561.real_stability_cor1_of_pos`,
  `Papers.arxiv_2206_03561.real_stability_cor1_const_witness`:
  Section 3 `Corollary 1` (`main.tex` lines 226–240) with explicit limit formula and non-vacuous
  constant-error witness.
- `Papers.arxiv_2206_03561.counterexample_cor2_neg_exponent`,
  `Papers.arxiv_2206_03561.counterexample_cor3_neg_exponent`,
  `Papers.arxiv_2206_03561.counterexample_cor4_neg_exponent`:
  strictly positive counterexamples to `Corollaries 2–4` when $\alpha < -l$ or $p + q < -l$.
- `Papers.arxiv_2206_03561.real_stability_cor2_gt`,
  `Papers.arxiv_2206_03561.real_stability_cor3_gt`,
  `Papers.arxiv_2206_03561.real_stability_cor4_gt`,
  `Papers.arxiv_2206_03561.real_stability_cor2_repaired`,
  `Papers.arxiv_2206_03561.real_stability_cor2_repaired_of_pos`,
  `Papers.arxiv_2206_03561.real_stability_cor3_repaired`,
  `Papers.arxiv_2206_03561.real_stability_cor3_repaired_of_pos`,
  `Papers.arxiv_2206_03561.real_stability_cor4_repaired`,
  `Papers.arxiv_2206_03561.real_stability_cor4_repaired_of_pos`,
  `Papers.arxiv_2206_03561.real_stability_cor2_4_witness`:
  exact $\alpha > -l$ forms, repaired $\alpha \ne -l$ / $p + q \ne -l$ stability bounds, and
  joint non-vacuous witness.

## Source correspondence

- `main.tex` (`arXiv:2206.03561`), Section 3:
  - `Corollary 1` (lines 226–240): `real_stability_cor1_of_not_four_dvd`,
    `real_stability_cor1_of_pos`, `real_stability_cor1_const_witness`.
  - `Corollary 2` (lines 244–254): `counterexample_cor2_neg_exponent`,
    `real_stability_cor2_gt`, `real_stability_cor2_repaired`,
    `real_stability_cor2_repaired_of_pos`.
  - `Corollary 3` (lines 259–267): `counterexample_cor3_neg_exponent`,
    `real_stability_cor3_gt`, `real_stability_cor3_repaired`,
    `real_stability_cor3_repaired_of_pos`.
  - `Corollary 4` (lines 271–279): `counterexample_cor4_neg_exponent`,
    `real_stability_cor4_gt`, `real_stability_cor4_repaired`,
    `real_stability_cor4_repaired_of_pos`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2206_03561/README.md` for the domain, sign, and
negative-exponent conditions in Section 3 `Corollaries 1–4`.
-/

public section

namespace Papers.arxiv_2206_03561

open Finset Filter Topology

/-! ### Section 3 Corollaries 1–4 (`Corollaries 1–4`, `main.tex` lines 226–282) -/

/-- Exact geometric evaluation of `∑' s : ℕ, (1 / 3 ^ (l * s)) * ε = (3 ^ l / (3 ^ l - 1)) * ε`. -/
private theorem tsum_cor1_series {l : ℕ} (hl : 0 < l) (ε : ℝ) :
    (∑' s : ℕ, (1 / (3 : ℝ) ^ (l * s)) * ε) = ((3 : ℝ) ^ l / ((3 : ℝ) ^ l - 1)) * ε := by
  have heq : (fun s : ℕ ↦ (1 / (3 : ℝ) ^ (l * s)) * ε) =
      fun s : ℕ ↦ ε * (1 / (3 : ℝ) ^ l) ^ s := by
    ext s
    rw [one_div_pow, ← pow_mul, mul_comm]
  have hr_nonneg : (0 : ℝ) ≤ 1 / (3 : ℝ) ^ l := by positivity
  have h3gt : (1 : ℝ) < (3 : ℝ) ^ l := one_lt_pow₀ (by norm_num) hl.ne'
  have hr_lt_one : (1 / (3 : ℝ) ^ l : ℝ) < 1 :=
    (one_div_lt (by positivity) zero_lt_one).mpr (by simpa using h3gt)
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt_one]
  have hsub_ne : (3 : ℝ) ^ l - 1 ≠ 0 := by linarith
  have h3_ne : (3 : ℝ) ^ l ≠ 0 := by positivity
  field_simp

/-- Section 3 `Corollary 1` (`main.tex` lines 226–240) for `¬ 4 ∣ l`. -/
theorem real_stability_cor1_of_not_four_dvd {l : ℕ} (hl : 0 < l) (h4 : ¬ 4 ∣ l)
    (ε : ℝ) (_hε : 0 < ε) (f : ℝˣ → ℝ) (hf_ne : ∀ x : ℝˣ, f x ≠ 0)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ ε) :
    ∃ g : ℝˣ → ℝ,
      (∀ x : ℝˣ, Tendsto (fun m : ℕ ↦
        (1 / (3 : ℝ) ^ (l * m)) * f ((nzReal 3 (by norm_num))⁻¹ ^ m * x))
        atTop (nhds (g x))) ∧
      IsReciprocalEqReal l g ∧
      (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
      (∀ x : ℝˣ, |f x - g x| ≤ ((3 : ℝ) ^ l / ((3 : ℝ) ^ l - 1)) * ε) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal l g' →
        (∀ x : ℝˣ, g' (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g' x) →
        (∀ x : ℝˣ, |f x - g' x| ≤ ((3 : ℝ) ^ l / ((3 : ℝ) ^ l - 1)) * ε) →
        g' = g) := by
  have hr_nonneg : (0 : ℝ) ≤ 1 / (3 : ℝ) ^ l := by positivity
  have h3gt : (1 : ℝ) < (3 : ℝ) ^ l := one_lt_pow₀ (by norm_num) hl.ne'
  have hr_lt_one : (1 / (3 : ℝ) ^ l : ℝ) < 1 :=
    (one_div_lt (by positivity) zero_lt_one).mpr (by simpa using h3gt)
  have hQ : ∀ _ _ : ℝˣ, Summable (fun s : ℕ ↦ (1 / (3 : ℝ) ^ (l * s)) * ε) := fun _ _ ↦ by
    have heq : (fun s : ℕ ↦ (1 / (3 : ℝ) ^ (l * s)) * ε) =
        fun s : ℕ ↦ ε * (1 / (3 : ℝ) ^ l) ^ s := by ext s; rw [one_div_pow, ← pow_mul, mul_comm]
    rw [heq]
    exact (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left ε
  simpa only [tsum_cor1_series hl ε] using
    real_stability_general_of_not_four_dvd hl h4 (fun _ _ ↦ ε) hQ f hf_ne hf

/-- Section 3 `Corollary 1` (`main.tex` lines 226–240) for all `l ≥ 1` (including `4 ∣ l`)
when `∀ x : ℝˣ, 0 < f x`. -/
theorem real_stability_cor1_of_pos {l : ℕ} (hl : 0 < l)
    (ε : ℝ) (_hε : 0 < ε) (f : ℝˣ → ℝ) (hf_pos : ∀ x : ℝˣ, 0 < f x)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ ε) :
    ∃ g : ℝˣ → ℝ,
      (∀ x : ℝˣ, Tendsto (fun m : ℕ ↦
        (1 / (3 : ℝ) ^ (l * m)) * f ((nzReal 3 (by norm_num))⁻¹ ^ m * x))
        atTop (nhds (g x))) ∧
      (∀ x : ℝˣ, 0 ≤ g x) ∧
      IsReciprocalEqReal l g ∧
      (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
      (∀ x : ℝˣ, |f x - g x| ≤ ((3 : ℝ) ^ l / ((3 : ℝ) ^ l - 1)) * ε) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal l g' →
        (∀ x : ℝˣ, g' (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g' x) →
        (∀ x : ℝˣ, |f x - g' x| ≤ ((3 : ℝ) ^ l / ((3 : ℝ) ^ l - 1)) * ε) →
        g' = g) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal l g' →
        (∀ x : ℝˣ, |f x - g' x| ≤ ((3 : ℝ) ^ l / ((3 : ℝ) ^ l - 1)) * ε) →
        (¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < g' x) →
        (∀ x : ℝˣ, g' x ≠ 0) →
        g' = g) := by
  have hr_nonneg : (0 : ℝ) ≤ 1 / (3 : ℝ) ^ l := by positivity
  have h3gt : (1 : ℝ) < (3 : ℝ) ^ l := one_lt_pow₀ (by norm_num) hl.ne'
  have hr_lt_one : (1 / (3 : ℝ) ^ l : ℝ) < 1 :=
    (one_div_lt (by positivity) zero_lt_one).mpr (by simpa using h3gt)
  have hQ : ∀ _ _ : ℝˣ, Summable (fun s : ℕ ↦ (1 / (3 : ℝ) ^ (l * s)) * ε) := fun _ _ ↦ by
    have heq : (fun s : ℕ ↦ (1 / (3 : ℝ) ^ (l * s)) * ε) =
        fun s : ℕ ↦ ε * (1 / (3 : ℝ) ^ l) ^ s := by ext s; rw [one_div_pow, ← pow_mul, mul_comm]
    rw [heq]
    exact (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left ε
  simpa only [tsum_cor1_series hl ε] using
    real_stability_general_of_pos hl (fun _ _ ↦ ε) hQ f hf_pos hf

/-- The constant function `f ≡ 1` fails `IsReciprocalEqReal l` for every `l ≥ 1`. -/
private theorem not_isReciprocalEqReal_const_one {l : ℕ} (hl : 0 < l) :
    ¬ IsReciprocalEqReal l (fun _ : ℝˣ ↦ (1 : ℝ)) := by
  intro hrec
  have hp : 2 * ((1 : ℝˣ) : ℝ) + ((1 : ℝˣ) : ℝ) ≠ 0 := by norm_num
  have hm : 2 * ((1 : ℝˣ) : ℝ) - ((1 : ℝˣ) : ℝ) ≠ 0 := by norm_num
  have hrp1 : realRatPow (1 : ℝ) 2 l = 1 := by simp [realRatPow_of_nonneg]
  have hden : 4 * realRatPow ((1 : ℝ)) 2 l - realRatPow ((1 : ℝ)) 2 l ≠ 0 := by
    rw [hrp1]; norm_num
  have h0 := hrec 1 1 hp hm hden
  rw [diffOpReal_self_of_pos hl (fun _ : ℝˣ ↦ (1 : ℝ)) zero_lt_one] at h0
  have h3gt : (1 : ℝ) < (3 : ℝ) ^ l := one_lt_pow₀ (by norm_num) hl.ne'
  have h3lt : (1 / (3 : ℝ) ^ l : ℝ) < 1 :=
    (one_div_lt (by positivity) zero_lt_one).mpr (by simpa using h3gt)
  linarith

/-- Uniform difference-operator bound `|diffOpReal l (fun _ ↦ 1) x y| ≤ 2` for all `l ≥ 1`. -/
private theorem abs_diffOpReal_const_one_le_two {l : ℕ} (hl : 0 < l) (x y : ℝˣ) :
    |diffOpReal l (fun _ : ℝˣ ↦ (1 : ℝ)) x y| ≤ 2 := by
  rw [diffOpReal_def]
  have hsum_eq : ∑ k ∈ (Finset.range (l + 1)).filter Even,
      (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) * realRatPow 1 k l * realRatPow 1 (l - k) l =
      ((3 : ℝ) ^ l + 1) / 2 := by
    have h1 : ∑ k ∈ (Finset.range (l + 1)).filter Even,
        (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) *
          realRatPow 1 k l * realRatPow 1 (l - k) l =
        ∑ k ∈ (Finset.range (l + 1)).filter Even, (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [realRatPow_of_nonneg]
    rw [h1, sum_even_choose_two_pow_div (K := ℝ) (by norm_num) l]
  have hrp2 : realRatPow (1 : ℝ) 2 l = 1 := by simp [realRatPow_of_nonneg]
  set t1 : ℝ := if hplus : 2 * (x : ℝ) + (y : ℝ) = 0 then 0 else 1
  set t2 : ℝ := if hminus : 2 * (x : ℝ) - (y : ℝ) = 0 then 0 else 1
  have ht1_lo : 0 ≤ t1 := by dsimp [t1]; split_ifs <;> norm_num
  have ht1_hi : t1 ≤ 1 := by dsimp [t1]; split_ifs <;> norm_num
  have ht2_lo : 0 ≤ t2 := by dsimp [t2]; split_ifs <;> norm_num
  have ht2_hi : t2 ≤ 1 := by dsimp [t2]; split_ifs <;> norm_num
  have h3ge : (3 : ℝ) ≤ (3 : ℝ) ^ l := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hl
  have hk_eq : (2 * (1 : ℝ) * 1 * (((3 : ℝ) ^ l + 1) / 2)) / (4 * 1 - 1) ^ l =
      1 + 1 / (3 : ℝ) ^ l := by
    have h41 : (4 * (1 : ℝ) - 1) ^ l = (3 : ℝ) ^ l := by ring_nf
    rw [h41]
    field_simp
  have hk_le : 1 / (3 : ℝ) ^ l ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3ge
  have h3pos : (0 : ℝ) < 1 / (3 : ℝ) ^ l := by positivity
  change |t1 + t2 - (2 * (1 : ℝ) * 1 *
    ∑ k ∈ (Finset.range (l + 1)).filter Even,
      (2 : ℝ) ^ (l - k) * (Nat.choose l k : ℝ) * realRatPow 1 k l * realRatPow 1 (l - k) l) /
    (4 * realRatPow 1 2 l - realRatPow 1 2 l) ^ l| ≤ 2
  rw [hsum_eq, hrp2, hk_eq, abs_le]
  constructor <;> linarith

/-- The zero function trivially satisfies `IsReciprocalEqReal l` (its denominator vanishes). -/
private theorem isReciprocalEqReal_const_zero {l : ℕ} (hl : 0 < l) :
    IsReciprocalEqReal l (fun _ : ℝˣ ↦ (0 : ℝ)) := by
  rw [isReciprocalEqReal_def]
  intro x y _ _ hden
  have hrp : realRatPow (0 : ℝ) 2 l = 0 := by
    rw [realRatPow_of_nonneg le_rfl]
    exact Real.zero_rpow (div_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hl.ne'))
  simp only [hrp] at hden
  norm_num at hden

/-- Non-vacuous witness instantiating `real_stability_cor1_of_pos` on `f(x) = 1` with `ε = 2`,
producing the unique reciprocal limit `g(x) = 0`. -/
theorem real_stability_cor1_const_witness {l : ℕ} (hl : 0 < l) :
    let f : ℝˣ → ℝ := fun _ ↦ 1
    let g : ℝˣ → ℝ := fun _ ↦ 0
    (∀ x : ℝˣ, 0 < f x) ∧
    ¬ IsReciprocalEqReal l f ∧
    (∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ 2) ∧
    (∀ x : ℝˣ, Tendsto (fun m : ℕ ↦
      (1 / (3 : ℝ) ^ (l * m)) * f ((nzReal 3 (by norm_num))⁻¹ ^ m * x))
      atTop (nhds (g x))) ∧
    IsReciprocalEqReal l g ∧
    (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
    (∀ x : ℝˣ, |f x - g x| ≤ ((3 : ℝ) ^ l / ((3 : ℝ) ^ l - 1)) * 2) := by
  intro f g
  have hf_pos : ∀ x : ℝˣ, 0 < f x := fun _ ↦ zero_lt_one
  have hdiff : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ 2 := fun x y _ _ _ ↦ abs_diffOpReal_const_one_le_two hl x y
  obtain ⟨g₀, hg₀_lim, _, hg₀_rec, hg₀_sc, hg₀_bnd, hg₀_uniq, _⟩ :=
    real_stability_cor1_of_pos hl 2 (by norm_num) f hf_pos hdiff
  have hg_rec : IsReciprocalEqReal l g := isReciprocalEqReal_const_zero hl
  have hg_sc : ∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x := fun _ ↦ by
    simp [g]
  have hg_bnd : ∀ x : ℝˣ, |f x - g x| ≤ ((3 : ℝ) ^ l / ((3 : ℝ) ^ l - 1)) * 2 := fun _ ↦ by
    have h3gt : (1 : ℝ) < (3 : ℝ) ^ l := one_lt_pow₀ (by norm_num) hl.ne'
    have h1le : (1 : ℝ) ≤ (3 : ℝ) ^ l / ((3 : ℝ) ^ l - 1) :=
      (one_le_div (by linarith)).mpr (by linarith)
    have hle : (1 : ℝ) ≤ ((3 : ℝ) ^ l / ((3 : ℝ) ^ l - 1)) * 2 := by linarith
    simpa [f, g] using hle
  have hgeq : g = g₀ := hg₀_uniq g hg_rec hg_sc hg_bnd
  exact ⟨hf_pos, not_isReciprocalEqReal_const_one hl, hdiff, hgeq ▸ hg₀_lim,
    hg_rec, hg_sc, hg_bnd⟩

/-- Positivity and reciprocal-equation property of `f(x) = 1 / x^2` for `l = 2`. -/
private lemma inv_sq_pos_and_recip :
    let f : ℝˣ → ℝ := fun x ↦ 1 / (x : ℝ) ^ 2
    (∀ x : ℝˣ, 0 < f x) ∧ IsReciprocalEqReal 2 f :=
  ⟨fun x ↦ div_pos zero_lt_one (sq_pos_of_ne_zero x.ne_zero),
    isReciprocalEqReal_const_div_pow (by norm_num : 0 < 2) zero_lt_one⟩

/-- Shared counterexample core for Section 3 `Corollaries 2–4` when `l = 2` and the upper bound
constant `C` at `x = 1` is negative. -/
private lemma neg_exp_counterexample_core (Q : ℝˣ → ℝˣ → ℝ)
    (hQ : ∀ x y : ℝˣ, 0 ≤ Q x y) {C : ℝ} (hC : C < 0) :
    let f : ℝˣ → ℝ := fun x ↦ 1 / (x : ℝ) ^ 2
    (∀ x : ℝˣ, 0 < f x) ∧
    (∀ x y : ℝˣ, 2 * (x : ℝ) + (y : ℝ) ≠ 0 → 2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 2 - realRatPow (f x) 2 2 ≠ 0 → |diffOpReal 2 f x y| ≤ Q x y) ∧
    ¬ ∃ g : ℝˣ → ℝ, |f 1 - g 1| ≤ C := by
  intro f
  obtain ⟨hf_pos, hrec⟩ := inv_sq_pos_and_recip
  refine ⟨hf_pos, fun x y hp hm hd ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · rw [hrec x y hp hm hd, abs_zero]
    exact hQ x y
  · linarith [abs_nonneg (f 1 - g 1)]

/-- Counterexample to Section 3 `Corollary 2` (`main.tex` lines 244–254) when `α < -l`, using
the strictly positive reciprocal function `f(x) = 1 / x^2`. -/
theorem counterexample_cor2_neg_exponent :
    let l : ℕ := 2
    let α : ℝ := -3
    let ε : ℝ := 1
    let Q : ℝˣ → ℝˣ → ℝ := fun x y ↦ ε * (|(x : ℝ)| ^ α + |(y : ℝ)| ^ α)
    let f : ℝˣ → ℝ := fun x ↦ 1 / (x : ℝ) ^ 2
    (∀ x : ℝˣ, 0 < f x) ∧
    (∀ x y : ℝˣ, 2 * (x : ℝ) + (y : ℝ) ≠ 0 → 2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 → |diffOpReal l f x y| ≤ Q x y) ∧
    ¬ Summable (fun s : ℕ ↦
      (1 / (3 : ℝ) ^ (l * s)) *
        Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * 1)
          ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * 1)) ∧
    ¬ ∃ g : ℝˣ → ℝ,
      |f 1 - g 1| ≤ ((2 * (3 : ℝ) ^ l * ε) / ((3 : ℝ) ^ (α + (l : ℝ)) - 1)) * |(1 : ℝ)| ^ α := by
  intro l α ε Q f
  have hQ : ∀ x y : ℝˣ, 0 ≤ Q x y := fun x y ↦ by dsimp only [Q]; positivity
  have hC : ((2 * (3 : ℝ) ^ l * ε) / ((3 : ℝ) ^ (α + (l : ℝ)) - 1)) * |(1 : ℝ)| ^ α < 0 := by
    have hrp : (3 : ℝ) ^ ((-3 : ℝ) + ((2 : ℕ) : ℝ)) = 1 / 3 := by
      have hexp : (-3 : ℝ) + ((2 : ℕ) : ℝ) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one, one_div]
    simp only [l, α, ε]; rw [hrp]; norm_num
  obtain ⟨hf_pos, hdiff, hno⟩ := neg_exp_counterexample_core Q hQ hC
  refine ⟨hf_pos, hdiff, fun hsum ↦ ?_, hno⟩
  have hterm : ∀ s : ℕ, (1 / (3 : ℝ) ^ (l * s)) *
      Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * 1)
        ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * 1) = 54 * (3 : ℝ) ^ s := by
    intro s
    have habs : |(((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * (1 : ℝˣ) : ℝˣ) : ℝ)| =
        (3 : ℝ) ^ (-((s + 1 : ℕ) : ℝ)) := by
      simp only [mul_one, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val, coe_nzReal, abs_pow, abs_inv]
      rw [abs_of_pos (by norm_num), inv_pow, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hrp : ((3 : ℝ) ^ (-((s + 1 : ℕ) : ℝ))) ^ (-3 : ℝ) = (3 : ℝ) ^ (3 * s + 3) := by
      rw [← Real.rpow_mul (by norm_num)]
      have hexp : -((s + 1 : ℕ) : ℝ) * (-3 : ℝ) = ((3 * s + 3 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    simp only [Q, ε, l, α]
    rw [habs, hrp]
    have hp3 : (3 : ℝ) ^ (3 * s + 3) = 27 * (3 : ℝ) ^ (2 * s) * (3 : ℝ) ^ s := by
      have he : 3 * s + 3 = 3 + 2 * s + s := by ring
      rw [he, pow_add, pow_add]
      norm_num
    have h3ne : (3 : ℝ) ^ (2 * s) ≠ 0 := by positivity
    rw [hp3]
    field_simp
    ring
  have hnot : ¬ Summable (fun s : ℕ ↦ (54 : ℝ) * (3 : ℝ) ^ s) := fun hs ↦ by
    have hle0 : (54 : ℝ) ≤ 0 := ge_of_tendsto hs.tendsto_atTop_zero
      (Eventually.of_forall fun s ↦ by
        nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := s)])
    norm_num at hle0
  exact hnot (by simpa only [hterm] using hsum)

/-- Counterexample to Section 3 `Corollary 3` (`main.tex` lines 259–267) when `α < -l`, using
the strictly positive reciprocal function `f(x) = 1 / x^2`. -/
theorem counterexample_cor3_neg_exponent :
    let l : ℕ := 2
    let α : ℝ := -3
    let ε : ℝ := 1
    let Q : ℝˣ → ℝˣ → ℝ := fun x y ↦
      ε * (|(x : ℝ)| ^ (α / 2) * |(y : ℝ)| ^ (α / 2) + |(x : ℝ)| ^ α + |(y : ℝ)| ^ α)
    let f : ℝˣ → ℝ := fun x ↦ 1 / (x : ℝ) ^ 2
    (∀ x : ℝˣ, 0 < f x) ∧
    (∀ x y : ℝˣ, 2 * (x : ℝ) + (y : ℝ) ≠ 0 → 2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 → |diffOpReal l f x y| ≤ Q x y) ∧
    ¬ ∃ g : ℝˣ → ℝ,
      |f 1 - g 1| ≤ ((ε * (3 : ℝ) ^ (l + 1)) / ((3 : ℝ) ^ (α + (l : ℝ)) - 1)) * |(1 : ℝ)| ^ α := by
  intro l α ε Q f
  refine neg_exp_counterexample_core Q (fun x y ↦ by dsimp only [Q]; positivity) ?_
  have hrp : (3 : ℝ) ^ ((-3 : ℝ) + ((2 : ℕ) : ℝ)) = 1 / 3 := by
    have hexp : (-3 : ℝ) + ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, one_div]
  simp only [l, α, ε]; rw [hrp]; norm_num

/-- Counterexample to Section 3 `Corollary 4` (`main.tex` lines 271–279) when `p + q < -l`, using
the strictly positive reciprocal function `f(x) = 1 / x^2`. -/
theorem counterexample_cor4_neg_exponent :
    let l : ℕ := 2
    let p : ℝ := -1
    let q : ℝ := -2
    let ε : ℝ := 1
    let Q : ℝˣ → ℝˣ → ℝ := fun x y ↦ ε * |(x : ℝ)| ^ p * |(y : ℝ)| ^ q
    let f : ℝˣ → ℝ := fun x ↦ 1 / (x : ℝ) ^ 2
    (∀ x : ℝˣ, 0 < f x) ∧
    (∀ x y : ℝˣ, 2 * (x : ℝ) + (y : ℝ) ≠ 0 → 2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 → |diffOpReal l f x y| ≤ Q x y) ∧
    ¬ ∃ g : ℝˣ → ℝ,
      |f 1 - g 1| ≤
        (((3 : ℝ) ^ l * ε) / ((3 : ℝ) ^ (p + q + (l : ℝ)) - 1)) * |(1 : ℝ)| ^ (p + q) := by
  intro l p q ε Q f
  refine neg_exp_counterexample_core Q (fun x y ↦ by dsimp only [Q]; positivity) ?_
  have hrp : (3 : ℝ) ^ ((-1 : ℝ) + (-2 : ℝ) + ((2 : ℕ) : ℝ)) = 1 / 3 := by
    have hexp : (-1 : ℝ) + (-2 : ℝ) + ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, one_div]
  simp only [l, p, q, ε]; rw [hrp]; norm_num

/-- Helper scaling `|((u ^ m * x : ℝˣ) : ℝ)| ^ α = (|(u : ℝ)| ^ α) ^ m * |(x : ℝ)| ^ α`. -/
private theorem abs_unit_mul_rpow (u : ℝˣ) (m : ℕ) (α : ℝ) (x : ℝˣ) :
    |((u ^ m * x : ℝˣ) : ℝ)| ^ α = (|(u : ℝ)| ^ α) ^ m * |(x : ℝ)| ^ α := by
  have hu : 0 < |(u : ℝ)| := abs_pos.mpr u.ne_zero
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, abs_mul, abs_pow]
  rw [Real.mul_rpow (pow_nonneg hu.le m) (abs_nonneg _), ← Real.rpow_natCast,
    ← Real.rpow_mul hu.le, mul_comm (m : ℝ) α, Real.rpow_mul hu.le, Real.rpow_natCast]

/-- Exact series summation for degree-`α` homogeneous error bounds when `-(l : ℝ) < α`. -/
private theorem tsum_homog_bwd {l : ℕ} {α M : ℝ} (hα : -((l : ℝ)) < α)
    (Q : ℝˣ → ℝˣ → ℝ)
    (hQ_inv : ∀ (m : ℕ) (x y : ℝˣ),
      Q ((nzReal 3 (by norm_num))⁻¹ ^ m * x) ((nzReal 3 (by norm_num))⁻¹ ^ m * y) =
        ((3 : ℝ) ^ α)⁻¹ ^ m * Q x y)
    (hQ_diag : ∀ x : ℝˣ, Q x x = M * |(x : ℝ)| ^ α) :
    (∀ x y : ℝˣ, Summable (fun s : ℕ ↦
      (1 / (3 : ℝ) ^ (l * s)) *
        Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
          ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * y))) ∧
    (∀ x : ℝˣ, (∑' s : ℕ,
      (1 / (3 : ℝ) ^ (l * s)) *
        Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
          ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)) =
      ((3 : ℝ) ^ l * M / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) * |(x : ℝ)| ^ α) := by
  set r : ℝ := (1 / (3 : ℝ) ^ l) * ((3 : ℝ) ^ α)⁻¹
  have h3_pos : (0 : ℝ) < 3 := by norm_num
  have h3al_gt : (1 : ℝ) < (3 : ℝ) ^ (α + (l : ℝ)) :=
    Real.one_lt_rpow (by norm_num) (by linarith)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := by
    have hr_eq : r = ((3 : ℝ) ^ (α + (l : ℝ)))⁻¹ := by
      rw [Real.rpow_add h3_pos, Real.rpow_natCast]
      simp only [r, one_div]
      ring
    rw [hr_eq]
    exact inv_lt_one_of_one_lt₀ h3al_gt
  have hterm : ∀ x y : ℝˣ, (fun s : ℕ ↦
      (1 / (3 : ℝ) ^ (l * s)) *
        Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
          ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * y)) =
      fun s : ℕ ↦ (((3 : ℝ) ^ α)⁻¹ * Q x y) * r ^ s := fun x y ↦ by
    ext s
    rw [hQ_inv (s + 1) x y, pow_succ']
    have h1 : (1 / (3 : ℝ) ^ (l * s)) * (((3 : ℝ) ^ α)⁻¹ * ((3 : ℝ) ^ α)⁻¹ ^ s * Q x y) =
        (((3 : ℝ) ^ α)⁻¹ * Q x y) * ((1 / (3 : ℝ) ^ l) * ((3 : ℝ) ^ α)⁻¹) ^ s := by
      rw [mul_pow, one_div_pow, ← pow_mul]
      ring
    exact h1
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [hterm x y]
    exact (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _
  · rw [hterm x x, tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt_one, hQ_diag x]
    rw [abs_of_pos (by linarith : (0 : ℝ) < (3 : ℝ) ^ (α + (l : ℝ)) - 1)]
    have hprod : (3 : ℝ) ^ (α + (l : ℝ)) = (3 : ℝ) ^ α * (3 : ℝ) ^ l := by
      rw [Real.rpow_add h3_pos, Real.rpow_natCast]
    have h3a_ne : (3 : ℝ) ^ α ≠ 0 := by positivity
    have h3l_ne : (3 : ℝ) ^ l ≠ 0 := by positivity
    have hr1 : 1 - r ≠ 0 := by linarith
    have hsub1 : (3 : ℝ) ^ (α + (l : ℝ)) - 1 ≠ 0 := by linarith
    simp only [r]
    rw [hprod]
    field_simp

/-- Exact series summation for degree-`α` homogeneous error bounds when `α < -(l : ℝ)`. -/
private theorem tsum_homog_fwd {l : ℕ} {α M : ℝ} (hα : α < -((l : ℝ)))
    (Q : ℝˣ → ℝˣ → ℝ)
    (hQ_fwd : ∀ (m : ℕ) (x y : ℝˣ),
      Q (nzReal 3 (by norm_num) ^ m * x) (nzReal 3 (by norm_num) ^ m * y) =
        ((3 : ℝ) ^ α) ^ m * Q x y)
    (hQ_diag : ∀ x : ℝˣ, Q x x = M * |(x : ℝ)| ^ α) :
    (∀ x y : ℝˣ, Summable (fun s : ℕ ↦
      (3 : ℝ) ^ (l * (s + 1)) *
        Q (nzReal 3 (by norm_num) ^ s * x) (nzReal 3 (by norm_num) ^ s * y))) ∧
    (∀ x : ℝˣ, (∑' s : ℕ,
      (3 : ℝ) ^ (l * (s + 1)) *
        Q (nzReal 3 (by norm_num) ^ s * x) (nzReal 3 (by norm_num) ^ s * x)) =
      ((3 : ℝ) ^ l * M / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) * |(x : ℝ)| ^ α) := by
  set r : ℝ := (3 : ℝ) ^ l * (3 : ℝ) ^ α
  have h3_pos : (0 : ℝ) < 3 := by norm_num
  have h3al_lt : (3 : ℝ) ^ (α + (l : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_eq : r = (3 : ℝ) ^ (α + (l : ℝ)) := by
    rw [Real.rpow_add h3_pos, Real.rpow_natCast, mul_comm]
  have hr_lt_one : r < 1 := hr_eq ▸ h3al_lt
  have hterm : ∀ x y : ℝˣ, (fun s : ℕ ↦
      (3 : ℝ) ^ (l * (s + 1)) *
        Q (nzReal 3 (by norm_num) ^ s * x) (nzReal 3 (by norm_num) ^ s * y)) =
      fun s : ℕ ↦ ((3 : ℝ) ^ l * Q x y) * r ^ s := fun x y ↦ by
    ext s
    rw [hQ_fwd s x y]
    have h1 : (3 : ℝ) ^ (l * (s + 1)) * (((3 : ℝ) ^ α) ^ s * Q x y) =
        ((3 : ℝ) ^ l * Q x y) * ((3 : ℝ) ^ l * (3 : ℝ) ^ α) ^ s := by
      rw [mul_pow, ← pow_mul, mul_add, mul_one, pow_add]
      ring
    exact h1
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [hterm x y]
    exact (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _
  · rw [hterm x x, tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt_one, hQ_diag x, ← hr_eq]
    have habs_eq : |r - 1| = 1 - r := by
      rw [abs_of_neg (sub_neg.mpr hr_lt_one)]
      ring
    have hmul : (3 : ℝ) ^ l * (M * |(x : ℝ)| ^ α) * (1 - r)⁻¹ =
        ((3 : ℝ) ^ l * M / |r - 1|) * |(x : ℝ)| ^ α := by
      rw [habs_eq]
      ring
    exact hmul

/-- Unified homogeneous stability theorem for `¬ 4 ∣ l` and all `α ≠ -l` (`Corollaries 2–4`). -/
private theorem real_stability_homog_of_not_four_dvd {l : ℕ} (hl : 0 < l) (h4 : ¬ 4 ∣ l)
    {α M : ℝ} (hα : α ≠ -((l : ℝ)))
    (Q : ℝˣ → ℝˣ → ℝ)
    (hQ_inv : ∀ (m : ℕ) (x y : ℝˣ),
      Q ((nzReal 3 (by norm_num))⁻¹ ^ m * x) ((nzReal 3 (by norm_num))⁻¹ ^ m * y) =
        ((3 : ℝ) ^ α)⁻¹ ^ m * Q x y)
    (hQ_fwd : ∀ (m : ℕ) (x y : ℝˣ),
      Q (nzReal 3 (by norm_num) ^ m * x) (nzReal 3 (by norm_num) ^ m * y) =
        ((3 : ℝ) ^ α) ^ m * Q x y)
    (hQ_diag : ∀ x : ℝˣ, Q x x = M * |(x : ℝ)| ^ α)
    (f : ℝˣ → ℝ) (hf_ne : ∀ x : ℝˣ, f x ≠ 0)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ Q x y) :
    ∃! g : ℝˣ → ℝ,
      IsReciprocalEqReal l g ∧
        (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
        (∀ x : ℝˣ, |f x - g x| ≤
          ((3 : ℝ) ^ l * M / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) * |(x : ℝ)| ^ α) := by
  rcases lt_trichotomy α (-((l : ℝ))) with hlt | heq | hgt
  · obtain ⟨hQ, htsum⟩ := tsum_homog_fwd hlt Q hQ_fwd hQ_diag
    obtain ⟨g, _, hg1, hg2, hg3, hg4⟩ :=
      real_stability_forward_of_not_four_dvd hl h4 Q hQ f hf_ne hf
    simp only [htsum] at hg3 hg4
    exact ⟨g, ⟨hg1, hg2, hg3⟩, fun g' ⟨hg'1, hg'2, hg'3⟩ ↦ hg4 g' hg'1 hg'2 hg'3⟩
  · exact False.elim (hα heq)
  · obtain ⟨hQ, htsum⟩ := tsum_homog_bwd hgt Q hQ_inv hQ_diag
    obtain ⟨g, _, hg1, hg2, hg3, hg4⟩ :=
      real_stability_general_of_not_four_dvd hl h4 Q hQ f hf_ne hf
    simp only [htsum] at hg3 hg4
    exact ⟨g, ⟨hg1, hg2, hg3⟩, fun g' ⟨hg'1, hg'2, hg'3⟩ ↦ hg4 g' hg'1 hg'2 hg'3⟩

/-- Unified homogeneous stability theorem for all `l ≥ 1` when `∀ x : ℝˣ, 0 < f x` and
`α ≠ -l` (`Corollaries 2–4`). -/
private theorem real_stability_homog_of_pos {l : ℕ} (hl : 0 < l)
    {α M : ℝ} (hα : α ≠ -((l : ℝ)))
    (Q : ℝˣ → ℝˣ → ℝ)
    (hQ_inv : ∀ (m : ℕ) (x y : ℝˣ),
      Q ((nzReal 3 (by norm_num))⁻¹ ^ m * x) ((nzReal 3 (by norm_num))⁻¹ ^ m * y) =
        ((3 : ℝ) ^ α)⁻¹ ^ m * Q x y)
    (hQ_fwd : ∀ (m : ℕ) (x y : ℝˣ),
      Q (nzReal 3 (by norm_num) ^ m * x) (nzReal 3 (by norm_num) ^ m * y) =
        ((3 : ℝ) ^ α) ^ m * Q x y)
    (hQ_diag : ∀ x : ℝˣ, Q x x = M * |(x : ℝ)| ^ α)
    (f : ℝˣ → ℝ) (hf_pos : ∀ x : ℝˣ, 0 < f x)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ Q x y) :
    ∃ g : ℝˣ → ℝ,
      (∀ x : ℝˣ, 0 ≤ g x) ∧
      IsReciprocalEqReal l g ∧
      (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
      (∀ x : ℝˣ, |f x - g x| ≤
        ((3 : ℝ) ^ l * M / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) * |(x : ℝ)| ^ α) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal l g' →
        (∀ x : ℝˣ, g' (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g' x) →
        (∀ x : ℝˣ, |f x - g' x| ≤
          ((3 : ℝ) ^ l * M / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) * |(x : ℝ)| ^ α) →
        g' = g) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal l g' →
        (∀ x : ℝˣ, |f x - g' x| ≤
          ((3 : ℝ) ^ l * M / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) * |(x : ℝ)| ^ α) →
        (¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < g' x) →
        (∀ x : ℝˣ, g' x ≠ 0) →
        g' = g) := by
  rcases lt_trichotomy α (-((l : ℝ))) with hlt | heq | hgt
  · obtain ⟨hQ, htsum⟩ := tsum_homog_fwd hlt Q hQ_fwd hQ_diag
    obtain ⟨g, _, hg0, hg1, hg2, hg3, hg4, hg5⟩ :=
      real_stability_forward_of_pos hl Q hQ f hf_pos hf
    simp only [htsum] at hg3 hg4 hg5
    exact ⟨g, hg0, hg1, hg2, hg3, hg4, hg5⟩
  · exact False.elim (hα heq)
  · obtain ⟨hQ, htsum⟩ := tsum_homog_bwd hgt Q hQ_inv hQ_diag
    obtain ⟨g, _, hg0, hg1, hg2, hg3, hg4, hg5⟩ :=
      real_stability_general_of_pos hl Q hQ f hf_pos hf
    simp only [htsum] at hg3 hg4 hg5
    exact ⟨g, hg0, hg1, hg2, hg3, hg4, hg5⟩

/-- Scaling identity for the Corollary 2 kernel `Q(x, y) = ε * (|x|^α + |y|^α)`. -/
private theorem cor2_kernel_scale (ε α : ℝ) :
    (∀ (m : ℕ) (x y : ℝˣ),
      ε * (|(((nzReal 3 (by norm_num))⁻¹ ^ m * x : ℝˣ) : ℝ)| ^ α +
        |(((nzReal 3 (by norm_num))⁻¹ ^ m * y : ℝˣ) : ℝ)| ^ α) =
        ((3 : ℝ) ^ α)⁻¹ ^ m * (ε * (|(x : ℝ)| ^ α + |(y : ℝ)| ^ α))) ∧
    (∀ (m : ℕ) (x y : ℝˣ),
      ε * (|((nzReal 3 (by norm_num) ^ m * x : ℝˣ) : ℝ)| ^ α +
        |((nzReal 3 (by norm_num) ^ m * y : ℝˣ) : ℝ)| ^ α) =
        ((3 : ℝ) ^ α) ^ m * (ε * (|(x : ℝ)| ^ α + |(y : ℝ)| ^ α))) := by
  have h3pos : (0 : ℝ) < 3 := by norm_num
  refine ⟨fun m x y ↦ ?_, fun m x y ↦ ?_⟩
  · rw [abs_unit_mul_rpow _ m α x, abs_unit_mul_rpow _ m α y]
    simp only [Units.val_inv_eq_inv_val, coe_nzReal, abs_inv, abs_of_pos h3pos,
      Real.inv_rpow h3pos.le]
    ring
  · rw [abs_unit_mul_rpow _ m α x, abs_unit_mul_rpow _ m α y]
    simp only [coe_nzReal, abs_of_pos h3pos]
    ring

/-- Repaired Section 3 `Corollary 2` (`main.tex` lines 244–254) for `¬ 4 ∣ l` and
all `α ≠ -l`. -/
theorem real_stability_cor2_repaired {l : ℕ} (hl : 0 < l) (h4 : ¬ 4 ∣ l)
    (ε α : ℝ) (_hε : 0 < ε) (hα : α ≠ -((l : ℝ)))
    (f : ℝˣ → ℝ) (hf_ne : ∀ x : ℝˣ, f x ≠ 0)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ ε * (|(x : ℝ)| ^ α + |(y : ℝ)| ^ α)) :
    ∃! g : ℝˣ → ℝ,
      IsReciprocalEqReal l g ∧
        (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
        (∀ x : ℝˣ, |f x - g x| ≤
          ((2 * (3 : ℝ) ^ l * ε) / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) * |(x : ℝ)| ^ α) := by
  obtain ⟨hinv, hfwd⟩ := cor2_kernel_scale ε α
  obtain ⟨g, hg, hg_uniq⟩ := real_stability_homog_of_not_four_dvd hl h4 hα (M := 2 * ε)
    (fun x y ↦ ε * (|(x : ℝ)| ^ α + |(y : ℝ)| ^ α)) hinv hfwd (fun x ↦ by ring) f hf_ne hf
  have hmul : ((3 : ℝ) ^ l * (2 * ε) / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) =
      ((2 * (3 : ℝ) ^ l * ε) / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) := by ring
  refine ⟨g, ⟨hg.1, hg.2.1, fun x ↦ ?_⟩, fun g' ⟨hg'1, hg'2, hg'3⟩ ↦
    hg_uniq g' ⟨hg'1, hg'2, fun x ↦ ?_⟩⟩
  · simpa only [hmul] using hg.2.2 x
  · simpa only [hmul] using hg'3 x

/-- Repaired Section 3 `Corollary 2` (`main.tex` lines 244–254) for all `l ≥ 1` when
`∀ x : ℝˣ, 0 < f x` and `α ≠ -l`. -/
theorem real_stability_cor2_repaired_of_pos {l : ℕ} (hl : 0 < l)
    (ε α : ℝ) (_hε : 0 < ε) (hα : α ≠ -((l : ℝ)))
    (f : ℝˣ → ℝ) (hf_pos : ∀ x : ℝˣ, 0 < f x)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ ε * (|(x : ℝ)| ^ α + |(y : ℝ)| ^ α)) :
    ∃ g : ℝˣ → ℝ,
      (∀ x : ℝˣ, 0 ≤ g x) ∧
      IsReciprocalEqReal l g ∧
      (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
      (∀ x : ℝˣ, |f x - g x| ≤
        ((2 * (3 : ℝ) ^ l * ε) / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) * |(x : ℝ)| ^ α) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal l g' →
        (∀ x : ℝˣ, g' (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g' x) →
        (∀ x : ℝˣ, |f x - g' x| ≤
          ((2 * (3 : ℝ) ^ l * ε) / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) * |(x : ℝ)| ^ α) →
        g' = g) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal l g' →
        (∀ x : ℝˣ, |f x - g' x| ≤
          ((2 * (3 : ℝ) ^ l * ε) / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) * |(x : ℝ)| ^ α) →
        (¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < g' x) →
        (∀ x : ℝˣ, g' x ≠ 0) →
        g' = g) := by
  obtain ⟨hinv, hfwd⟩ := cor2_kernel_scale ε α
  obtain ⟨g, hg0, hg1, hg2, hg3, hg4, hg5⟩ := real_stability_homog_of_pos hl hα (M := 2 * ε)
    (fun x y ↦ ε * (|(x : ℝ)| ^ α + |(y : ℝ)| ^ α)) hinv hfwd (fun x ↦ by ring) f hf_pos hf
  have hmul : ((3 : ℝ) ^ l * (2 * ε) / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) =
      ((2 * (3 : ℝ) ^ l * ε) / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) := by ring
  refine ⟨g, hg0, hg1, hg2, fun x ↦ ?_, fun g' h1 h2 h3 ↦ hg4 g' h1 h2 fun x ↦ ?_,
    fun g' h1 h2 h3 h4 ↦ hg5 g' h1 (fun x ↦ ?_) h3 h4⟩
  · simpa only [hmul] using hg3 x
  · simpa only [hmul] using h3 x
  · simpa only [hmul] using h2 x

/-- Exact source Section 3 `Corollary 2` (`main.tex` lines 244–254) for `¬ 4 ∣ l` and `α > -l`. -/
theorem real_stability_cor2_gt {l : ℕ} (hl : 0 < l) (h4 : ¬ 4 ∣ l)
    (ε α : ℝ) (hε : 0 < ε) (hα : -((l : ℝ)) < α)
    (f : ℝˣ → ℝ) (hf_ne : ∀ x : ℝˣ, f x ≠ 0)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ ε * (|(x : ℝ)| ^ α + |(y : ℝ)| ^ α)) :
    ∃! g : ℝˣ → ℝ,
      IsReciprocalEqReal l g ∧
        (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
        (∀ x : ℝˣ, |f x - g x| ≤
          ((2 * (3 : ℝ) ^ l * ε) / ((3 : ℝ) ^ (α + (l : ℝ)) - 1)) * |(x : ℝ)| ^ α) := by
  have hgt1 : (1 : ℝ) < (3 : ℝ) ^ (α + (l : ℝ)) := Real.one_lt_rpow (by norm_num) (by linarith)
  have habs : |(3 : ℝ) ^ (α + (l : ℝ)) - 1| = (3 : ℝ) ^ (α + (l : ℝ)) - 1 :=
    abs_of_pos (by linarith)
  simpa only [habs] using real_stability_cor2_repaired hl h4 ε α hε hα.ne' f hf_ne hf

/-- Scaling identity for the Corollary 3 kernel. -/
private theorem cor3_kernel_scale (ε α : ℝ) :
    (∀ (m : ℕ) (x y : ℝˣ),
      ε * (|(((nzReal 3 (by norm_num))⁻¹ ^ m * x : ℝˣ) : ℝ)| ^ (α / 2) *
          |(((nzReal 3 (by norm_num))⁻¹ ^ m * y : ℝˣ) : ℝ)| ^ (α / 2) +
          |(((nzReal 3 (by norm_num))⁻¹ ^ m * x : ℝˣ) : ℝ)| ^ α +
          |(((nzReal 3 (by norm_num))⁻¹ ^ m * y : ℝˣ) : ℝ)| ^ α) =
        ((3 : ℝ) ^ α)⁻¹ ^ m *
          (ε * (|(x : ℝ)| ^ (α / 2) * |(y : ℝ)| ^ (α / 2) + |(x : ℝ)| ^ α + |(y : ℝ)| ^ α))) ∧
    (∀ (m : ℕ) (x y : ℝˣ),
      ε * (|((nzReal 3 (by norm_num) ^ m * x : ℝˣ) : ℝ)| ^ (α / 2) *
          |((nzReal 3 (by norm_num) ^ m * y : ℝˣ) : ℝ)| ^ (α / 2) +
          |((nzReal 3 (by norm_num) ^ m * x : ℝˣ) : ℝ)| ^ α +
          |((nzReal 3 (by norm_num) ^ m * y : ℝˣ) : ℝ)| ^ α) =
        ((3 : ℝ) ^ α) ^ m *
          (ε * (|(x : ℝ)| ^ (α / 2) * |(y : ℝ)| ^ (α / 2) + |(x : ℝ)| ^ α + |(y : ℝ)| ^ α))) := by
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have hprod : (3 : ℝ) ^ (α / 2) * (3 : ℝ) ^ (α / 2) = (3 : ℝ) ^ α := by
    rw [← Real.rpow_add h3pos, add_halves]
  refine ⟨fun m x y ↦ ?_, fun m x y ↦ ?_⟩
  · rw [abs_unit_mul_rpow _ m (α / 2) x, abs_unit_mul_rpow _ m (α / 2) y,
      abs_unit_mul_rpow _ m α x, abs_unit_mul_rpow _ m α y]
    simp only [Units.val_inv_eq_inv_val, coe_nzReal, abs_inv, abs_of_pos h3pos,
      Real.inv_rpow h3pos.le]
    have hm : ((3 : ℝ) ^ (α / 2))⁻¹ ^ m * ((3 : ℝ) ^ (α / 2))⁻¹ ^ m =
        ((3 : ℝ) ^ α)⁻¹ ^ m := by rw [← mul_pow, ← mul_inv, hprod]
    calc
      ε * (((3 : ℝ) ^ (α / 2))⁻¹ ^ m * |(x : ℝ)| ^ (α / 2) *
          (((3 : ℝ) ^ (α / 2))⁻¹ ^ m * |(y : ℝ)| ^ (α / 2)) +
          ((3 : ℝ) ^ α)⁻¹ ^ m * |(x : ℝ)| ^ α + ((3 : ℝ) ^ α)⁻¹ ^ m * |(y : ℝ)| ^ α)
          = ε * ((((3 : ℝ) ^ (α / 2))⁻¹ ^ m * ((3 : ℝ) ^ (α / 2))⁻¹ ^ m) *
              (|(x : ℝ)| ^ (α / 2) * |(y : ℝ)| ^ (α / 2)) +
              ((3 : ℝ) ^ α)⁻¹ ^ m * |(x : ℝ)| ^ α + ((3 : ℝ) ^ α)⁻¹ ^ m * |(y : ℝ)| ^ α) := by
            ring
      _ = ((3 : ℝ) ^ α)⁻¹ ^ m *
            (ε * (|(x : ℝ)| ^ (α / 2) * |(y : ℝ)| ^ (α / 2) + |(x : ℝ)| ^ α + |(y : ℝ)| ^ α)) := by
          rw [hm]; ring
  · rw [abs_unit_mul_rpow _ m (α / 2) x, abs_unit_mul_rpow _ m (α / 2) y,
      abs_unit_mul_rpow _ m α x, abs_unit_mul_rpow _ m α y]
    simp only [coe_nzReal, abs_of_pos h3pos]
    have hm : ((3 : ℝ) ^ (α / 2)) ^ m * ((3 : ℝ) ^ (α / 2)) ^ m = ((3 : ℝ) ^ α) ^ m := by
      rw [← mul_pow, hprod]
    calc
      ε * (((3 : ℝ) ^ (α / 2)) ^ m * |(x : ℝ)| ^ (α / 2) *
          (((3 : ℝ) ^ (α / 2)) ^ m * |(y : ℝ)| ^ (α / 2)) +
          ((3 : ℝ) ^ α) ^ m * |(x : ℝ)| ^ α + ((3 : ℝ) ^ α) ^ m * |(y : ℝ)| ^ α)
          = ε * ((((3 : ℝ) ^ (α / 2)) ^ m * ((3 : ℝ) ^ (α / 2)) ^ m) *
              (|(x : ℝ)| ^ (α / 2) * |(y : ℝ)| ^ (α / 2)) +
              ((3 : ℝ) ^ α) ^ m * |(x : ℝ)| ^ α + ((3 : ℝ) ^ α) ^ m * |(y : ℝ)| ^ α) := by ring
      _ = ((3 : ℝ) ^ α) ^ m *
            (ε * (|(x : ℝ)| ^ (α / 2) * |(y : ℝ)| ^ (α / 2) + |(x : ℝ)| ^ α + |(y : ℝ)| ^ α)) := by
          rw [hm]; ring

/-- Repaired Section 3 `Corollary 3` (`main.tex` lines 259–267) for `¬ 4 ∣ l` and all `α ≠ -l`. -/
theorem real_stability_cor3_repaired {l : ℕ} (hl : 0 < l) (h4 : ¬ 4 ∣ l)
    (ε α : ℝ) (_hε : 0 < ε) (hα : α ≠ -((l : ℝ)))
    (f : ℝˣ → ℝ) (hf_ne : ∀ x : ℝˣ, f x ≠ 0)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤
        ε * (|(x : ℝ)| ^ (α / 2) * |(y : ℝ)| ^ (α / 2) + |(x : ℝ)| ^ α + |(y : ℝ)| ^ α)) :
    ∃! g : ℝˣ → ℝ,
      IsReciprocalEqReal l g ∧
        (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
        (∀ x : ℝˣ, |f x - g x| ≤
          ((ε * (3 : ℝ) ^ (l + 1)) / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) * |(x : ℝ)| ^ α) := by
  obtain ⟨hinv, hfwd⟩ := cor3_kernel_scale ε α
  have hdiag : ∀ x : ℝˣ,
      ε * (|(x : ℝ)| ^ (α / 2) * |(x : ℝ)| ^ (α / 2) + |(x : ℝ)| ^ α + |(x : ℝ)| ^ α) =
        (3 * ε) * |(x : ℝ)| ^ α := fun x ↦ by
    rw [← Real.rpow_add (abs_pos.mpr x.ne_zero), add_halves]; ring
  obtain ⟨g, hg, hg_uniq⟩ := real_stability_homog_of_not_four_dvd hl h4 hα (M := 3 * ε)
    (fun x y ↦ ε * (|(x : ℝ)| ^ (α / 2) * |(y : ℝ)| ^ (α / 2) + |(x : ℝ)| ^ α + |(y : ℝ)| ^ α))
    hinv hfwd hdiag f hf_ne hf
  have hmul : ((3 : ℝ) ^ l * (3 * ε) / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) =
      ((ε * (3 : ℝ) ^ (l + 1)) / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) := by rw [pow_succ']; ring
  refine ⟨g, ⟨hg.1, hg.2.1, fun x ↦ ?_⟩, fun g' ⟨hg'1, hg'2, hg'3⟩ ↦
    hg_uniq g' ⟨hg'1, hg'2, fun x ↦ ?_⟩⟩
  · simpa only [hmul] using hg.2.2 x
  · simpa only [hmul] using hg'3 x

/-- Repaired Section 3 `Corollary 3` (`main.tex` lines 259–267) for all `l ≥ 1` when
`∀ x : ℝˣ, 0 < f x` and `α ≠ -l`. -/
theorem real_stability_cor3_repaired_of_pos {l : ℕ} (hl : 0 < l)
    (ε α : ℝ) (_hε : 0 < ε) (hα : α ≠ -((l : ℝ)))
    (f : ℝˣ → ℝ) (hf_pos : ∀ x : ℝˣ, 0 < f x)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤
        ε * (|(x : ℝ)| ^ (α / 2) * |(y : ℝ)| ^ (α / 2) + |(x : ℝ)| ^ α + |(y : ℝ)| ^ α)) :
    ∃ g : ℝˣ → ℝ,
      (∀ x : ℝˣ, 0 ≤ g x) ∧
      IsReciprocalEqReal l g ∧
      (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
      (∀ x : ℝˣ, |f x - g x| ≤
        ((ε * (3 : ℝ) ^ (l + 1)) / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) * |(x : ℝ)| ^ α) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal l g' →
        (∀ x : ℝˣ, g' (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g' x) →
        (∀ x : ℝˣ, |f x - g' x| ≤
          ((ε * (3 : ℝ) ^ (l + 1)) / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) * |(x : ℝ)| ^ α) →
        g' = g) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal l g' →
        (∀ x : ℝˣ, |f x - g' x| ≤
          ((ε * (3 : ℝ) ^ (l + 1)) / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) * |(x : ℝ)| ^ α) →
        (¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < g' x) →
        (∀ x : ℝˣ, g' x ≠ 0) →
        g' = g) := by
  obtain ⟨hinv, hfwd⟩ := cor3_kernel_scale ε α
  have hdiag : ∀ x : ℝˣ,
      ε * (|(x : ℝ)| ^ (α / 2) * |(x : ℝ)| ^ (α / 2) + |(x : ℝ)| ^ α + |(x : ℝ)| ^ α) =
        (3 * ε) * |(x : ℝ)| ^ α := fun x ↦ by
    rw [← Real.rpow_add (abs_pos.mpr x.ne_zero), add_halves]; ring
  obtain ⟨g, hg0, hg1, hg2, hg3, hg4, hg5⟩ := real_stability_homog_of_pos hl hα (M := 3 * ε)
    (fun x y ↦ ε * (|(x : ℝ)| ^ (α / 2) * |(y : ℝ)| ^ (α / 2) + |(x : ℝ)| ^ α + |(y : ℝ)| ^ α))
    hinv hfwd hdiag f hf_pos hf
  have hmul : ((3 : ℝ) ^ l * (3 * ε) / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) =
      ((ε * (3 : ℝ) ^ (l + 1)) / |(3 : ℝ) ^ (α + (l : ℝ)) - 1|) := by rw [pow_succ']; ring
  refine ⟨g, hg0, hg1, hg2, fun x ↦ ?_, fun g' h1 h2 h3 ↦ hg4 g' h1 h2 fun x ↦ ?_,
    fun g' h1 h2 h3 h4 ↦ hg5 g' h1 (fun x ↦ ?_) h3 h4⟩
  · simpa only [hmul] using hg3 x
  · simpa only [hmul] using h3 x
  · simpa only [hmul] using h2 x

/-- Exact source Section 3 `Corollary 3` (`main.tex` lines 259–267) for `¬ 4 ∣ l` and `α > -l`. -/
theorem real_stability_cor3_gt {l : ℕ} (hl : 0 < l) (h4 : ¬ 4 ∣ l)
    (ε α : ℝ) (hε : 0 < ε) (hα : -((l : ℝ)) < α)
    (f : ℝˣ → ℝ) (hf_ne : ∀ x : ℝˣ, f x ≠ 0)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤
        ε * (|(x : ℝ)| ^ (α / 2) * |(y : ℝ)| ^ (α / 2) + |(x : ℝ)| ^ α + |(y : ℝ)| ^ α)) :
    ∃! g : ℝˣ → ℝ,
      IsReciprocalEqReal l g ∧
        (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
        (∀ x : ℝˣ, |f x - g x| ≤
          ((ε * (3 : ℝ) ^ (l + 1)) / ((3 : ℝ) ^ (α + (l : ℝ)) - 1)) * |(x : ℝ)| ^ α) := by
  have hgt1 : (1 : ℝ) < (3 : ℝ) ^ (α + (l : ℝ)) := Real.one_lt_rpow (by norm_num) (by linarith)
  have habs : |(3 : ℝ) ^ (α + (l : ℝ)) - 1| = (3 : ℝ) ^ (α + (l : ℝ)) - 1 :=
    abs_of_pos (by linarith)
  simpa only [habs] using real_stability_cor3_repaired hl h4 ε α hε hα.ne' f hf_ne hf

/-- Scaling identity for the Corollary 4 kernel `Q(x, y) = ε * |x|^p * |y|^q`. -/
private theorem cor4_kernel_scale (ε p q : ℝ) :
    (∀ (m : ℕ) (x y : ℝˣ),
      ε * |(((nzReal 3 (by norm_num))⁻¹ ^ m * x : ℝˣ) : ℝ)| ^ p *
          |(((nzReal 3 (by norm_num))⁻¹ ^ m * y : ℝˣ) : ℝ)| ^ q =
        ((3 : ℝ) ^ (p + q))⁻¹ ^ m * (ε * |(x : ℝ)| ^ p * |(y : ℝ)| ^ q)) ∧
    (∀ (m : ℕ) (x y : ℝˣ),
      ε * |((nzReal 3 (by norm_num) ^ m * x : ℝˣ) : ℝ)| ^ p *
          |((nzReal 3 (by norm_num) ^ m * y : ℝˣ) : ℝ)| ^ q =
        ((3 : ℝ) ^ (p + q)) ^ m * (ε * |(x : ℝ)| ^ p * |(y : ℝ)| ^ q)) := by
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have hprod : (3 : ℝ) ^ p * (3 : ℝ) ^ q = (3 : ℝ) ^ (p + q) := (Real.rpow_add h3pos p q).symm
  refine ⟨fun m x y ↦ ?_, fun m x y ↦ ?_⟩
  · rw [abs_unit_mul_rpow _ m p x, abs_unit_mul_rpow _ m q y]
    simp only [Units.val_inv_eq_inv_val, coe_nzReal, abs_inv, abs_of_pos h3pos,
      Real.inv_rpow h3pos.le]
    have hm : ((3 : ℝ) ^ p)⁻¹ ^ m * ((3 : ℝ) ^ q)⁻¹ ^ m = ((3 : ℝ) ^ (p + q))⁻¹ ^ m := by
      rw [← mul_pow, ← mul_inv, hprod]
    calc
      ε * (((3 : ℝ) ^ p)⁻¹ ^ m * |(x : ℝ)| ^ p) * (((3 : ℝ) ^ q)⁻¹ ^ m * |(y : ℝ)| ^ q)
          = (((3 : ℝ) ^ p)⁻¹ ^ m * ((3 : ℝ) ^ q)⁻¹ ^ m) * (ε * |(x : ℝ)| ^ p * |(y : ℝ)| ^ q) := by
            ring
      _ = ((3 : ℝ) ^ (p + q))⁻¹ ^ m * (ε * |(x : ℝ)| ^ p * |(y : ℝ)| ^ q) := by rw [hm]
  · rw [abs_unit_mul_rpow _ m p x, abs_unit_mul_rpow _ m q y]
    simp only [coe_nzReal, abs_of_pos h3pos]
    have hm : ((3 : ℝ) ^ p) ^ m * ((3 : ℝ) ^ q) ^ m = ((3 : ℝ) ^ (p + q)) ^ m := by
      rw [← mul_pow, hprod]
    calc
      ε * (((3 : ℝ) ^ p) ^ m * |(x : ℝ)| ^ p) * (((3 : ℝ) ^ q) ^ m * |(y : ℝ)| ^ q)
          = (((3 : ℝ) ^ p) ^ m * ((3 : ℝ) ^ q) ^ m) * (ε * |(x : ℝ)| ^ p * |(y : ℝ)| ^ q) := by
            ring
      _ = ((3 : ℝ) ^ (p + q)) ^ m * (ε * |(x : ℝ)| ^ p * |(y : ℝ)| ^ q) := by rw [hm]

/-- Repaired Section 3 `Corollary 4` (`main.tex` lines 271–279) for `¬ 4 ∣ l` and
all `p + q ≠ -l`. -/
theorem real_stability_cor4_repaired {l : ℕ} (hl : 0 < l) (h4 : ¬ 4 ∣ l)
    (p q ε : ℝ) (_hε : 0 ≤ ε) (hpq : p + q ≠ -((l : ℝ)))
    (f : ℝˣ → ℝ) (hf_ne : ∀ x : ℝˣ, f x ≠ 0)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ ε * |(x : ℝ)| ^ p * |(y : ℝ)| ^ q) :
    ∃! g : ℝˣ → ℝ,
      IsReciprocalEqReal l g ∧
        (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
        (∀ x : ℝˣ, |f x - g x| ≤
          (((3 : ℝ) ^ l * ε) / |(3 : ℝ) ^ (p + q + (l : ℝ)) - 1|) * |(x : ℝ)| ^ (p + q)) := by
  obtain ⟨hinv, hfwd⟩ := cor4_kernel_scale ε p q
  exact real_stability_homog_of_not_four_dvd hl h4 hpq (M := ε)
    (fun x y ↦ ε * |(x : ℝ)| ^ p * |(y : ℝ)| ^ q) hinv hfwd
    (fun x ↦ by rw [mul_assoc, ← Real.rpow_add (abs_pos.mpr x.ne_zero)]) f hf_ne hf

/-- Repaired Section 3 `Corollary 4` (`main.tex` lines 271–279) for all `l ≥ 1` when
`∀ x : ℝˣ, 0 < f x` and `p + q ≠ -l`. -/
theorem real_stability_cor4_repaired_of_pos {l : ℕ} (hl : 0 < l)
    (p q ε : ℝ) (_hε : 0 ≤ ε) (hpq : p + q ≠ -((l : ℝ)))
    (f : ℝˣ → ℝ) (hf_pos : ∀ x : ℝˣ, 0 < f x)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ ε * |(x : ℝ)| ^ p * |(y : ℝ)| ^ q) :
    ∃ g : ℝˣ → ℝ,
      (∀ x : ℝˣ, 0 ≤ g x) ∧
      IsReciprocalEqReal l g ∧
      (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
      (∀ x : ℝˣ, |f x - g x| ≤
        (((3 : ℝ) ^ l * ε) / |(3 : ℝ) ^ (p + q + (l : ℝ)) - 1|) * |(x : ℝ)| ^ (p + q)) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal l g' →
        (∀ x : ℝˣ, g' (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g' x) →
        (∀ x : ℝˣ, |f x - g' x| ≤
          (((3 : ℝ) ^ l * ε) / |(3 : ℝ) ^ (p + q + (l : ℝ)) - 1|) * |(x : ℝ)| ^ (p + q)) →
        g' = g) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal l g' →
        (∀ x : ℝˣ, |f x - g' x| ≤
          (((3 : ℝ) ^ l * ε) / |(3 : ℝ) ^ (p + q + (l : ℝ)) - 1|) * |(x : ℝ)| ^ (p + q)) →
        (¬ 4 ∣ l ∨ ∀ x : ℝˣ, 0 < g' x) →
        (∀ x : ℝˣ, g' x ≠ 0) →
        g' = g) := by
  obtain ⟨hinv, hfwd⟩ := cor4_kernel_scale ε p q
  exact real_stability_homog_of_pos hl hpq (M := ε)
    (fun x y ↦ ε * |(x : ℝ)| ^ p * |(y : ℝ)| ^ q) hinv hfwd
    (fun x ↦ by rw [mul_assoc, ← Real.rpow_add (abs_pos.mpr x.ne_zero)]) f hf_pos hf

/-- Exact source Section 3 `Corollary 4` (`main.tex` lines 271–279) for `¬ 4 ∣ l` and
`p + q > -l`. -/
theorem real_stability_cor4_gt {l : ℕ} (hl : 0 < l) (h4 : ¬ 4 ∣ l)
    (p q ε : ℝ) (hε : 0 ≤ ε) (hpq : -((l : ℝ)) < p + q)
    (f : ℝˣ → ℝ) (hf_ne : ∀ x : ℝˣ, f x ≠ 0)
    (hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ ε * |(x : ℝ)| ^ p * |(y : ℝ)| ^ q) :
    ∃! g : ℝˣ → ℝ,
      IsReciprocalEqReal l g ∧
        (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
        (∀ x : ℝˣ, |f x - g x| ≤
          (((3 : ℝ) ^ l * ε) / ((3 : ℝ) ^ (p + q + (l : ℝ)) - 1)) * |(x : ℝ)| ^ (p + q)) := by
  have hgt1 : (1 : ℝ) < (3 : ℝ) ^ (p + q + (l : ℝ)) := Real.one_lt_rpow (by norm_num) (by linarith)
  have habs : |(3 : ℝ) ^ (p + q + (l : ℝ)) - 1| = (3 : ℝ) ^ (p + q + (l : ℝ)) - 1 :=
    abs_of_pos (by linarith)
  simpa only [habs] using real_stability_cor4_repaired hl h4 p q ε hε hpq.ne' f hf_ne hf

/-- Non-vacuous witness instantiating Corollaries 2, 3, and 4 on `f(x) = 1` (`l ≥ 1`,
`α = 0 > -l`, `p = 0`, `q = 0`) with `ε = 1`, `ε = 1`, and `ε = 2`, respectively, recovering
the unique reciprocal limit `g(x) = 0`. -/
theorem real_stability_cor2_4_witness {l : ℕ} (hl : 0 < l) :
    let f : ℝˣ → ℝ := fun _ ↦ 1
    let g : ℝˣ → ℝ := fun _ ↦ 0
    (∀ x : ℝˣ, 0 < f x) ∧
    ¬ IsReciprocalEqReal l f ∧
    (-((l : ℝ)) < (0 : ℝ)) ∧
    (-((l : ℝ)) < (0 : ℝ) + (0 : ℝ)) ∧
    (∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ (1 : ℝ) * (|(x : ℝ)| ^ (0 : ℝ) + |(y : ℝ)| ^ (0 : ℝ))) ∧
    (∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤
        (1 : ℝ) * (|(x : ℝ)| ^ ((0 : ℝ) / 2) * |(y : ℝ)| ^ ((0 : ℝ) / 2) +
          |(x : ℝ)| ^ (0 : ℝ) + |(y : ℝ)| ^ (0 : ℝ))) ∧
    (∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ (2 : ℝ) * |(x : ℝ)| ^ (0 : ℝ) * |(y : ℝ)| ^ (0 : ℝ)) ∧
    IsReciprocalEqReal l g ∧
    (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x) ∧
    (∀ x : ℝˣ, |f x - g x| ≤
      ((2 * (3 : ℝ) ^ l * 1) / |(3 : ℝ) ^ ((0 : ℝ) + (l : ℝ)) - 1|) * |(x : ℝ)| ^ (0 : ℝ)) ∧
    (∀ x : ℝˣ, |f x - g x| ≤
      ((1 * (3 : ℝ) ^ (l + 1)) / |(3 : ℝ) ^ ((0 : ℝ) + (l : ℝ)) - 1|) * |(x : ℝ)| ^ (0 : ℝ)) ∧
    (∀ x : ℝˣ, |f x - g x| ≤
      (((3 : ℝ) ^ l * 2) / |(3 : ℝ) ^ ((0 : ℝ) + (0 : ℝ) + (l : ℝ)) - 1|) *
        |(x : ℝ)| ^ ((0 : ℝ) + (0 : ℝ))) := by
  intro f g
  have hf_pos : ∀ x : ℝˣ, 0 < f x := fun _ ↦ zero_lt_one
  have hl_pos : -((l : ℝ)) < (0 : ℝ) := by
    have : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
    linarith
  have hcor2_ineq : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ (1 : ℝ) * (|(x : ℝ)| ^ (0 : ℝ) + |(y : ℝ)| ^ (0 : ℝ)) := by
    intro x y _ _ _
    simp only [Real.rpow_zero]
    linarith [abs_diffOpReal_const_one_le_two hl x y]
  have hcor3_ineq : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤
        (1 : ℝ) * (|(x : ℝ)| ^ ((0 : ℝ) / 2) * |(y : ℝ)| ^ ((0 : ℝ) / 2) +
          |(x : ℝ)| ^ (0 : ℝ) + |(y : ℝ)| ^ (0 : ℝ)) := by
    intro x y _ _ _
    have hzero : (0 : ℝ) / 2 = 0 := by norm_num
    rw [hzero]
    simp only [Real.rpow_zero]
    linarith [abs_diffOpReal_const_one_le_two hl x y]
  have hcor4_ineq : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 l - realRatPow (f x) 2 l ≠ 0 →
      |diffOpReal l f x y| ≤ (2 : ℝ) * |(x : ℝ)| ^ (0 : ℝ) * |(y : ℝ)| ^ (0 : ℝ) := by
    intro x y _ _ _
    simp only [Real.rpow_zero]
    linarith [abs_diffOpReal_const_one_le_two hl x y]
  obtain ⟨g₂, _, _, _, _, hg₂_uniq, _⟩ :=
    real_stability_cor2_repaired_of_pos hl 1 0 zero_lt_one hl_pos.ne' f hf_pos hcor2_ineq
  obtain ⟨g₃, _, _, _, _, hg₃_uniq, _⟩ :=
    real_stability_cor3_repaired_of_pos hl 1 0 zero_lt_one hl_pos.ne' f hf_pos hcor3_ineq
  obtain ⟨g₄, _, _, _, _, hg₄_uniq, _⟩ :=
    real_stability_cor4_repaired_of_pos hl 0 0 2 (by norm_num)
      (by simpa using hl_pos.ne') f hf_pos hcor4_ineq
  have hg_rec : IsReciprocalEqReal l g := isReciprocalEqReal_const_zero hl
  have hg_sc : ∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ l) * g x := fun _ ↦ by
    simp [g]
  have h3gt : (1 : ℝ) < (3 : ℝ) ^ l := one_lt_pow₀ (by norm_num) hl.ne'
  have h3_0l : (3 : ℝ) ^ ((0 : ℝ) + (l : ℝ)) = (3 : ℝ) ^ l := by
    rw [zero_add, Real.rpow_natCast]
  have h3_00l : (3 : ℝ) ^ ((0 : ℝ) + (0 : ℝ) + (l : ℝ)) = (3 : ℝ) ^ l := by
    rw [add_zero, zero_add, Real.rpow_natCast]
  have habs_l : |(3 : ℝ) ^ l - 1| = (3 : ℝ) ^ l - 1 := abs_of_pos (by linarith)
  have h1le : (1 : ℝ) ≤ (3 : ℝ) ^ l / ((3 : ℝ) ^ l - 1) :=
    (one_le_div (by linarith)).mpr (by linarith)
  have hb2 : ∀ x : ℝˣ, |f x - g x| ≤
      ((2 * (3 : ℝ) ^ l * 1) / |(3 : ℝ) ^ ((0 : ℝ) + (l : ℝ)) - 1|) * |(x : ℝ)| ^ (0 : ℝ) := by
    intro x
    rw [h3_0l, habs_l, Real.rpow_zero]
    have hle : (1 : ℝ) ≤ ((2 * (3 : ℝ) ^ l * 1) / ((3 : ℝ) ^ l - 1)) * 1 := by
      have heq : ((2 * (3 : ℝ) ^ l * 1) / ((3 : ℝ) ^ l - 1)) * 1 =
          2 * ((3 : ℝ) ^ l / ((3 : ℝ) ^ l - 1)) := by ring
      rw [heq]
      linarith
    simpa [f, g] using hle
  have hb3 : ∀ x : ℝˣ, |f x - g x| ≤
      ((1 * (3 : ℝ) ^ (l + 1)) / |(3 : ℝ) ^ ((0 : ℝ) + (l : ℝ)) - 1|) * |(x : ℝ)| ^ (0 : ℝ) := by
    intro x
    rw [h3_0l, habs_l, Real.rpow_zero, pow_succ']
    have hle : (1 : ℝ) ≤ ((1 * (3 * (3 : ℝ) ^ l)) / ((3 : ℝ) ^ l - 1)) * 1 := by
      have heq : ((1 * (3 * (3 : ℝ) ^ l)) / ((3 : ℝ) ^ l - 1)) * 1 =
          3 * ((3 : ℝ) ^ l / ((3 : ℝ) ^ l - 1)) := by ring
      rw [heq]
      linarith
    simpa [f, g] using hle
  have hb4 : ∀ x : ℝˣ, |f x - g x| ≤
      (((3 : ℝ) ^ l * 2) / |(3 : ℝ) ^ ((0 : ℝ) + (0 : ℝ) + (l : ℝ)) - 1|) *
        |(x : ℝ)| ^ ((0 : ℝ) + (0 : ℝ)) := by
    intro x
    rw [h3_00l, habs_l, add_zero, Real.rpow_zero]
    have hle : (1 : ℝ) ≤ (((3 : ℝ) ^ l * 2) / ((3 : ℝ) ^ l - 1)) * 1 := by
      have heq : (((3 : ℝ) ^ l * 2) / ((3 : ℝ) ^ l - 1)) * 1 =
          2 * ((3 : ℝ) ^ l / ((3 : ℝ) ^ l - 1)) := by ring
      rw [heq]
      linarith
    simpa [f, g] using hle
  have _ : g = g₂ := hg₂_uniq g hg_rec hg_sc hb2
  have _ : g = g₃ := hg₃_uniq g hg_rec hg_sc hb3
  have _ : g = g₄ := hg₄_uniq g hg_rec hg_sc hb4
  exact ⟨hf_pos, not_isReciprocalEqReal_const_one hl, hl_pos, by simpa using hl_pos,
    hcor2_ineq, hcor3_ineq, hcor4_ineq, hg_rec, hg_sc, hb2, hb3, hb4⟩

end Papers.arxiv_2206_03561
