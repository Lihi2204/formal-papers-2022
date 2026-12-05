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

public import Papers.arxiv_2202_10738.AdamsDavison
public import Papers.arxiv_2202_10738.GeneralFormula

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Section 7 Example 3: General Adams–Davison Irrationality Exponent Formula (`(\ref{Formule})`)

Formalizes the asymptotic growth bounds and the general Adams–Davison irrationality exponent
formula (`(\ref{Formule})`, `main.tex:1837-1863`) of Daniel Duverney and Iekata Shiokawa,
*"Irrationality exponents of semi-regular continued fractions"* (`arXiv:2202.10738`):

1. Two-sided exponential bounds on `adNatB α b n` and exponential lower growth `2 ^ (n / 2) ≤ q_n`,
   yielding `n / q_n → 0`.
2. Shifted product-logarithmic comparison `limsup_{n → ∞} log |b_{n+1}| / log |b₁ ⋯ b_n| =
   limsup_{n → ∞} (q_{n+1} / q_n) - 1`.
3. Unconditional irrationality exponent formula `(\ref{Formule})`:
   `μ(b₀ + a₁/b₁ + a₂/b₂ + …) = 1 + limsup_{n → ∞} (q_{n+1} / q_n)` for every irrational
   `α > 0`, integer `|b| ≥ 2`, head `b₀ : ℤ`, and arbitrary sign sequence `a_n ∈ {-1, 1}`,
   together with `TauCeti.irrationalityExponent (adamsDavisonSeries α b)`.

## Main declarations

- `Papers.arxiv_2202_10738.irrationalityExponent_adamsDavison_general`: general `(\ref{Formule})`
  for arbitrary sign sequences `a : ℕ → ℤ` with `a k ∈ {-1, 1}`.
- `Papers.arxiv_2202_10738.irrationalityExponent_adamsDavisonSeries`: `(\ref{Formule})` for
  `adamsDavisonSeries α b`.

## Source correspondence

- `main.tex`, Section 7 Example 3 (`main.tex:1837-1863`).

## Formalization Notes

None for `(\ref{Formule})` once shifted past `n = 1` when `b = -2` and `c₁ = 1`.
-/

public section

namespace Papers.arxiv_2202_10738

open Filter Finset
open scoped ENNReal Topology

/-! ### Exponential bounds and the general Adams–Davison formula (`(\ref{Formule})`) -/

private lemma adDen_le_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    adDen α n ≤ adDen α (n + 1) := by
  rw [adDen_succ_eq_mul_add_pred]
  nlinarith [one_le_adDigit_succ hα n, one_le_adDen hα n]

private lemma pow_le_adNatB_succ {α : ℝ} (hα : Irrational α) {b : ℤ}
    (hb : 1 < b.natAbs) (n : ℕ) : b.natAbs ^ adDen α n ≤ adNatB α b (n + 1) := by
  have hne := adCoeff_ne_zero hα hb (n + 1)
  rw [adCoeff_succ] at hne
  rw [adNatB_def, adCoeff_succ]
  have hS : 1 ≤ (∑ j ∈ range (adDigit α (n + 2)), b ^ (j * adDen α (n + 1))).natAbs :=
    Int.natAbs_pos.mpr fun h0 ↦ hne (by rw [h0, mul_zero])
  rw [Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.le_mul_of_pos_right _ hS

private lemma prod_range_le_prod_range {f g : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hfg : ∀ k, f k ≤ g k) (n : ℕ) :
    ∏ k ∈ range n, f k ≤ ∏ k ∈ range n, g k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul ih (hfg m) (hf m) (Finset.prod_nonneg fun k _ ↦ (hf k).trans (hfg k))

private lemma adNatB_bounds {α : ℝ} (hα : Irrational α) {b : ℤ} (hb : 1 < b.natAbs) (n : ℕ) :
    (1 / 4 : ℝ) * (b.natAbs : ℝ) ^ (adDen α (n + 1) - adDen α n) ≤ (adNatB α b n : ℝ) ∧
      (adNatB α b n : ℝ) ≤ 4 * (b.natAbs : ℝ) ^ (adDen α (n + 1) - adDen α n) := by
  let B : ℝ := (b.natAbs : ℝ)
  have hB2 : (2 : ℝ) ≤ B := by dsimp only [B]; exact_mod_cast (by omega : 2 ≤ b.natAbs)
  have habs_b : |(b : ℝ)| = B := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have habs_pow : ∀ m : ℕ, |(b : ℝ) ^ m| = B ^ m := fun m ↦ by rw [abs_pow, habs_b]
  have hmul : (adNatB α b n : ℝ) * |(b : ℝ) ^ adDen α n - 1| =
      |(b : ℝ) ^ adDen α (n + 1) - (b : ℝ) ^ adPredDen α n| := by
    have hz : (adCoeff α b n * (b ^ adDen α n - 1)).natAbs =
        (b ^ adDen α (n + 1) - b ^ adPredDen α n).natAbs :=
      congrArg Int.natAbs (adCoeff_mul_sub_one α b n)
    rw [Int.natAbs_mul, ← adNatB_def] at hz
    have hr := congrArg (Nat.cast : ℕ → ℝ) hz
    rw [Nat.cast_mul] at hr
    have hnatAbsR : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z ↦ by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    rw [hnatAbsR, hnatAbsR] at hr
    push_cast at hr
    exact hr
  have hqn1 : 1 ≤ adDen α n := one_le_adDen hα n
  have hBq_ge2 : 2 ≤ B ^ adDen α n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ B ^ 1 := by gcongr
      _ ≤ B ^ adDen α n := pow_right_mono₀ (by linarith) hqn1
  have hD_lo : (1 / 2 : ℝ) * B ^ adDen α n ≤ |(b : ℝ) ^ adDen α n - 1| := by
    have h := abs_sub_abs_le_abs_sub ((b : ℝ) ^ adDen α n) 1
    rw [habs_pow, abs_one] at h; linarith
  have hD_hi : |(b : ℝ) ^ adDen α n - 1| ≤ 2 * B ^ adDen α n := by
    have h := abs_sub ((b : ℝ) ^ adDen α n) (1 : ℝ)
    rw [habs_pow, abs_one] at h; linarith
  have hk1 : 1 ≤ adDigit α (n + 1) * adDen α n :=
    Nat.mul_pos (one_le_adDigit_succ hα n) hqn1
  have hB_k_ge2 : 2 ≤ B ^ (adDigit α (n + 1) * adDen α n) := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ B ^ 1 := by gcongr
      _ ≤ B ^ (adDigit α (n + 1) * adDen α n) := pow_right_mono₀ (by linarith) hk1
  have hN_lo : (1 / 2 : ℝ) * B ^ adDen α (n + 1) ≤
      |(b : ℝ) ^ adDen α (n + 1) - (b : ℝ) ^ adPredDen α n| := by
    have hfact : (b : ℝ) ^ adDen α (n + 1) - (b : ℝ) ^ adPredDen α n =
        (b : ℝ) ^ adPredDen α n * ((b : ℝ) ^ (adDigit α (n + 1) * adDen α n) - 1) := by
      rw [mul_sub, mul_one, ← pow_add, add_comm (adPredDen α n), ← adDen_succ_eq_mul_add_pred]
    have hsub_ge : (1 / 2 : ℝ) * B ^ (adDigit α (n + 1) * adDen α n) ≤
        |(b : ℝ) ^ (adDigit α (n + 1) * adDen α n) - 1| := by
      have h := abs_sub_abs_le_abs_sub ((b : ℝ) ^ (adDigit α (n + 1) * adDen α n)) 1
      rw [habs_pow, abs_one] at h; linarith
    rw [hfact, abs_mul, habs_pow]
    calc (1 / 2 : ℝ) * B ^ adDen α (n + 1)
        = B ^ adPredDen α n * ((1 / 2 : ℝ) * B ^ (adDigit α (n + 1) * adDen α n)) := by
          rw [adDen_succ_eq_mul_add_pred, add_comm, pow_add]; ring
      _ ≤ B ^ adPredDen α n * |(b : ℝ) ^ (adDigit α (n + 1) * adDen α n) - 1| :=
          mul_le_mul_of_nonneg_left hsub_ge (by positivity)
  have hN_hi : |(b : ℝ) ^ adDen α (n + 1) - (b : ℝ) ^ adPredDen α n| ≤
      2 * B ^ adDen α (n + 1) := by
    have htri := abs_sub ((b : ℝ) ^ adDen α (n + 1)) ((b : ℝ) ^ adPredDen α n)
    have hpow_le : B ^ adPredDen α n ≤ B ^ adDen α (n + 1) :=
      pow_right_mono₀ (by linarith) (adPredDen_lt_adDen_succ hα n).le
    rw [habs_pow, habs_pow] at htri; linarith
  have hpow_eq : B ^ adDen α (n + 1) = B ^ (adDen α (n + 1) - adDen α n) * B ^ adDen α n := by
    rw [← pow_add, Nat.sub_add_cancel (adDen_le_succ hα n)]
  have hnn : (0 : ℝ) ≤ (adNatB α b n : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · have h1 : (1 / 2 : ℝ) * B ^ adDen α (n + 1) ≤ (adNatB α b n : ℝ) * (2 * B ^ adDen α n) :=
      hN_lo.trans (hmul ▸ mul_le_mul_of_nonneg_left hD_hi hnn)
    rw [hpow_eq] at h1
    have h2 : (1 / 4 : ℝ) * B ^ (adDen α (n + 1) - adDen α n) * (2 * B ^ adDen α n) ≤
        (adNatB α b n : ℝ) * (2 * B ^ adDen α n) := by linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  · have h1 : (adNatB α b n : ℝ) * ((1 / 2 : ℝ) * B ^ adDen α n) ≤ 2 * B ^ adDen α (n + 1) :=
      (mul_le_mul_of_nonneg_left hD_lo hnn).trans (hmul.symm ▸ hN_hi)
    rw [hpow_eq] at h1
    have h2 : (adNatB α b n : ℝ) * ((1 / 2 : ℝ) * B ^ adDen α n) ≤
        (4 * B ^ (adDen α (n + 1) - adDen α n)) * ((1 / 2 : ℝ) * B ^ adDen α n) := by linarith
    exact le_of_mul_le_mul_right h2 (by positivity)

private lemma two_pow_div_two_le_adDen {α : ℝ} (hα : Irrational α) (n : ℕ) :
    2 ^ (n / 2) ≤ adDen α n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simpa using one_le_adDen hα 1
    · have ihk := ih k (by omega)
      have hrec := adDen_add_two α k
      have hle := adDen_le_succ hα k
      have hmul : adDen α k ≤ adDigit α (k + 2) * adDen α (k + 1) :=
        hle.trans (Nat.le_mul_of_pos_left _ (one_le_adDigit_succ hα (k + 1)))
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      have h2pow : 2 * 2 ^ (k / 2) ≤ 2 * adDen α k := Nat.mul_le_mul_left 2 ihk
      change 2 ^ ((k + 2) / 2) ≤ adDen α (k + 2)
      rw [hdiv, pow_succ']; omega

private lemma tendsto_nat_div_adDen_zero {α : ℝ} (hα : Irrational α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (adDen α n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 : ℝ) ^ (n / 2 : ℕ)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ k)) atTop (𝓝 0) := by
      have ht' : Tendsto (fun k : ℕ ↦ (k : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
        simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
      have h2 := (ht'.const_mul 2).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
      rw [mul_zero, zero_add] at h2
      exact h2.congr fun k ↦ by push_cast; ring
    have hhalf : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M ↦ ⟨2 * M, fun n hn ↦ by omega⟩
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) (hsub.comp hhalf)
    have hle : (n : ℝ) ≤ ((2 * (n / 2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    exact div_le_div_of_nonneg_right hle (by positivity)
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) h1
  have hle : (2 : ℝ) ^ (n / 2) ≤ (adDen α n : ℝ) := by
    exact_mod_cast two_pow_div_two_le_adDen hα n
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hle

private lemma limsup_shift_nat (f : ℕ → ℝ≥0∞) (k : ℕ) :
    limsup (fun n : ℕ ↦ f (n + k)) atTop = limsup f atTop := by
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ limsup_le_of_le (by isBoundedDefault) ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hc)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ (hN (n + k) (by omega)).le⟩
  · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦
      le_limsup_of_frequently_le (frequently_atTop.mpr fun N ↦ ?_) (by isBoundedDefault)
    obtain ⟨m, hm, hmc⟩ := frequently_atTop.mp
      (frequently_lt_of_lt_limsup (by isBoundedDefault) hc) (N + k)
    refine ⟨m - k, by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega)]; exact hmc.le

private lemma ennreal_limsup_const_mul' {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) (v : ℕ → ℝ≥0∞) :
    limsup (fun n : ℕ ↦ a * v n) atTop = a * limsup v atTop := by
  apply le_antisymm
  · by_cases hv : limsup v atTop = ⊤
    · rw [hv, ENNReal.mul_top ha0]; exact le_top
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ limsup_le_of_le (by isBoundedDefault) ?_
    have hlt : limsup v atTop < c / a := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl ha0) (Or.inl hat), mul_comm]; exact hc
    refine (eventually_lt_of_limsup_lt hlt).mono fun n hn ↦ ?_
    have hle := mul_le_mul_right hn.le a
    rwa [mul_comm a (c / a), ENNReal.div_mul_cancel ha0 hat] at hle
  · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦
      le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    have hlt : c / a < limsup v atTop := by
      rw [ENNReal.div_lt_iff (Or.inl ha0) (Or.inl hat), mul_comm]; exact hc
    refine (frequently_lt_of_lt_limsup (by isBoundedDefault) hlt).mono fun n hn ↦ ?_
    have hle := mul_le_mul_right hn.le a
    rwa [mul_comm a (c / a), ENNReal.div_mul_cancel ha0 hat] at hle

private lemma ennreal_limsup_eq_of_linear_sand {u v : ℕ → ℝ≥0∞}
    (hsand : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ENNReal.ofReal (1 - δ) * limsup v atTop ≤ limsup u atTop + ENNReal.ofReal δ ∧
      limsup u atTop ≤ ENNReal.ofReal (1 + δ) * limsup v atTop + ENNReal.ofReal δ) :
    limsup u atTop = limsup v atTop := by
  by_cases hv : limsup v atTop = ⊤
  · obtain ⟨h1, _⟩ := hsand (1 / 4) (by norm_num) (by norm_num)
    have hne0 : ENNReal.ofReal (1 - (1 / 4 : ℝ)) ≠ 0 := by norm_num
    rw [hv, ENNReal.mul_top hne0, top_le_iff] at h1
    by_contra hne
    have htop : limsup u atTop = ⊤ := by
      by_contra hut
      exact absurd h1 (ENNReal.add_ne_top.mpr ⟨hut, ENNReal.ofReal_ne_top⟩)
    rw [hv, htop] at hne; exact hne rfl
  · obtain ⟨_, h2⟩ := hsand (1 / 4) (by norm_num) (by norm_num)
    have hu : limsup u atTop ≠ ⊤ := fun hut ↦ by
      rw [hut, top_le_iff] at h2
      exact absurd h2 (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv, ENNReal.ofReal_ne_top⟩)
    have hR : (limsup u atTop).toReal = (limsup v atTop).toReal := by
      have hdiff : ∀ η : ℝ, 0 < η →
          (limsup u atTop).toReal < (limsup v atTop).toReal + η ∧
          (limsup v atTop).toReal < (limsup u atTop).toReal + η := fun η hη ↦ by
        set V : ℝ := max 1 (limsup v atTop).toReal
        have hV : 0 < V := lt_max_of_lt_left zero_lt_one
        set δ : ℝ := min (1 / 4 : ℝ) (η / (4 * V))
        have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hη (by positivity))
        have hδ1 : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
        obtain ⟨hlo, hhi⟩ := hsand δ hδ0 hδ1
        have hloR := (ENNReal.toReal_le_toReal
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv)
          (ENNReal.add_ne_top.mpr ⟨hu, ENNReal.ofReal_ne_top⟩)).mpr hlo
        have hhiR := (ENNReal.toReal_le_toReal hu
          (ENNReal.add_ne_top.mpr
            ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv, ENNReal.ofReal_ne_top⟩)).mpr hhi
        rw [ENNReal.toReal_add hu ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hδ0.le] at hloR
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv) ENNReal.ofReal_ne_top,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
          ENNReal.toReal_ofReal hδ0.le] at hhiR
        have hδV : δ * (limsup v atTop).toReal ≤ η / 4 := calc
          δ * (limsup v atTop).toReal ≤ (η / (4 * V)) * V :=
            mul_le_mul (min_le_right _ _) (le_max_right _ _) ENNReal.toReal_nonneg (by positivity)
          _ = η / 4 := by field_simp [hV.ne']
        have hδ_le : δ ≤ η / 4 := calc
          δ ≤ η / (4 * V) := min_le_right _ _
          _ ≤ η / (4 * 1) := div_le_div_of_nonneg_left hη.le (by norm_num)
              (by linarith [le_max_left 1 (limsup v atTop).toReal])
          _ = η / 4 := by ring
        exact ⟨by linarith, by linarith⟩
      exact le_antisymm
        (le_of_forall_pos_lt_add fun η hη ↦ (hdiff η hη).1)
        (le_of_forall_pos_lt_add fun η hη ↦ (hdiff η hη).2)
    rw [← ENNReal.ofReal_toReal hu, ← ENNReal.ofReal_toReal hv, hR]

private lemma limsup_adNatB_shift_three {α : ℝ} (hα : Irrational α) {b : ℤ} (hb : 1 < b.natAbs) :
    let b' := fun k ↦ adNatB α b (k + 3)
    Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (∏ k ∈ range n, (b' k : ℝ))) atTop (𝓝 0) ∧
    2 + limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (b' n : ℝ) / Real.log (∏ k ∈ range n, (b' k : ℝ)))) atTop =
      1 + limsup (fun n : ℕ ↦
        ENNReal.ofReal ((adDen α (n + 1) : ℝ) / (adDen α n : ℝ))) atTop := by
  let b' : ℕ → ℕ := fun k ↦ adNatB α b (k + 3)
  let B : ℝ := (b.natAbs : ℝ)
  have hB2 : (2 : ℝ) ≤ B := by dsimp only [B]; exact_mod_cast (by omega : 2 ≤ b.natAbs)
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  have hq3_le : ∀ m : ℕ, adDen α 3 ≤ adDen α (m + 3) := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (adDen_le_succ hα (j + 3))
  have hprod_two_eq : ∀ n : ℕ, ∏ k ∈ range n, (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (n * (n + 3) / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, ← pow_add]; congr 1
      have : m * (m + 3) + 2 * (m + 2) = (m + 1) * (m + 1 + 3) := by ring
      omega
  have hP_ge_pow : ∀ n : ℕ, (2 : ℝ) ^ (n * (n + 3) / 2) ≤ ∏ k ∈ range n, (b' k : ℝ) := fun n ↦ by
    have hsingle : ∀ k : ℕ, (2 : ℝ) ^ (k + 2) ≤ (b' k : ℝ) := fun k ↦ by
      have h1 : 2 ^ (k + 2) ≤ b.natAbs ^ adDen α (k + 2) := calc
        2 ^ (k + 2) ≤ b.natAbs ^ (k + 2) := Nat.pow_le_pow_left hb _
        _ ≤ b.natAbs ^ adDen α (k + 2) := Nat.pow_le_pow_right (by omega) (le_adDen hα (k + 2))
      exact_mod_cast h1.trans (pow_le_adNatB_succ hα hb (k + 2))
    have hprod_ge := prod_range_le_prod_range (fun _ ↦ by positivity) hsingle n
    exact (hprod_two_eq n) ▸ hprod_ge
  have hlim_zero :
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (∏ k ∈ range n, (b' k : ℝ))) atTop (𝓝 0) := by
    have hhi :
        Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n * (n + 3) / 2 : ℕ) * Real.log 2)) atTop (𝓝 0) := by
      have hdiv_ge : ∀ n : ℕ, 1 ≤ n → ((n : ℝ) * (n + 3) / 4 : ℝ) * Real.log 2 ≤
          ((n * (n + 3) / 2 : ℕ) : ℝ) * Real.log 2 := fun n hn ↦ by
        have h1 : n * (n + 3) ≤ 2 * (n * (n + 3) / 2) + 1 := by omega
        have h2 : 4 ≤ n * (n + 3) := by nlinarith
        have h3 : (n * (n + 3) : ℝ) / 4 ≤ ((n * (n + 3) / 2 : ℕ) : ℝ) := by
          have : (n * (n + 3) : ℝ) ≤ 2 * ((n * (n + 3) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
          have : (4 : ℝ) ≤ n * (n + 3) := by exact_mod_cast h2
          linarith
        exact mul_le_mul_of_nonneg_right h3 (Real.log_pos one_lt_two).le
      have hn3 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 3) atTop atTop :=
        tendsto_atTop_atTop.mpr fun R ↦ ⟨Nat.ceil R, fun n hn ↦ by
          have hle : R ≤ (n : ℝ) := (Nat.le_ceil R).trans (Nat.cast_le.mpr hn)
          linarith⟩
      have hzero : Tendsto (fun n : ℕ ↦ (4 : ℝ) / (((n : ℝ) + 3) * Real.log 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hn3.atTop_mul_const (Real.log_pos one_lt_two))
      refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hzero
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hnum := div_le_div_of_nonneg_left (Nat.cast_nonneg n)
        (by positivity : 0 < ((n : ℝ) * (n + 3) / 4) * Real.log 2) (hdiv_ge n hn)
      have hid : (n : ℝ) / (((n : ℝ) * (n + 3) / 4) * Real.log 2) =
          4 / (((n : ℝ) + 3) * Real.log 2) := by field_simp [hn0, hl2.ne']
      exact hid ▸ hnum
    refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ hhi
    · have h1 : (1 : ℝ) ≤ ∏ k ∈ range n, (b' k : ℝ) :=
        (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ (n * (n + 3) / 2)).trans (hP_ge_pow n)
      exact div_nonneg (Nat.cast_nonneg n) (Real.log_nonneg h1)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h4 : 4 ≤ n * (n + 3) := by nlinarith
      have hidx : 0 < n * (n + 3) / 2 := by omega
      have hlog_ge : ((n * (n + 3) / 2 : ℕ) : ℝ) * Real.log 2 ≤
          Real.log (∏ k ∈ range n, (b' k : ℝ)) := by
        have h := Real.log_le_log (by positivity) (hP_ge_pow n)
        rwa [Real.log_pow] at h
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg n)
        (mul_pos (by exact_mod_cast hidx) (Real.log_pos one_lt_two)) hlog_ge
  have hP_bounds : ∀ n : ℕ,
      (1 / 4 : ℝ) ^ n * B ^ (adDen α (n + 3) - adDen α 3) ≤ ∏ k ∈ range n, (b' k : ℝ) ∧
      ∏ k ∈ range n, (b' k : ℝ) ≤ (4 : ℝ) ^ n * B ^ (adDen α (n + 3) - adDen α 3) := fun n ↦ by
    have hprod_pow : ∏ k ∈ range n, B ^ (adDen α (k + 4) - adDen α (k + 3)) =
        B ^ (adDen α (n + 3) - adDen α 3) := by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ih, ← pow_add]; congr 1
        have hle1 := hq3_le m
        have hle2 := adDen_le_succ hα (m + 3)
        rw [show m + 1 + 3 = m + 4 by omega, show m + 3 + 1 = m + 4 by omega] at hle2 ⊢
        omega
    have hprod_lo := prod_range_le_prod_range (fun _ ↦ by positivity)
      (fun k ↦ (adNatB_bounds hα hb (k + 3)).1) n
    have hprod_hi := prod_range_le_prod_range (fun _ ↦ Nat.cast_nonneg _)
      (fun k ↦ (adNatB_bounds hα hb (k + 3)).2) n
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hprod_pow]
      at hprod_lo hprod_hi
    exact ⟨hprod_lo, hprod_hi⟩
  let u : ℕ → ℝ := fun n ↦ Real.log (b' n : ℝ) / Real.log (∏ k ∈ range n, (b' k : ℝ))
  let v : ℕ → ℝ := fun n ↦ (adDen α (n + 4) : ℝ) / (adDen α (n + 3) : ℝ) - 1
  let d : ℕ → ℝ := fun n ↦
    Real.log (∏ k ∈ range n, (b' k : ℝ)) / ((adDen α (n + 3) : ℝ) * Real.log B)
  let e : ℕ → ℝ := fun n ↦
    (Real.log (b' n : ℝ) -
      ((adDen α (n + 4) : ℝ) - (adDen α (n + 3) : ℝ)) * Real.log B) /
      ((adDen α (n + 3) : ℝ) * Real.log B)
  have hd_tend : Tendsto d atTop (𝓝 1) := by
    let err : ℕ → ℝ := fun n ↦
      ((adDen α 3 : ℝ) / (adDen α (n + 3) : ℝ)) +
        ((n : ℝ) / (adDen α (n + 3) : ℝ)) * (Real.log 4 / Real.log B)
    have herr_tend : Tendsto err atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (adDen α 3 : ℝ) / (adDen α (n + 3) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (le_adDen hα) tendsto_id)).comp
            (tendsto_add_atTop_nat 3))
      have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (adDen α (n + 3) : ℝ)) atTop (𝓝 0) := by
        refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) (tendsto_nat_div_adDen_zero hα)
        have hq_le : adDen α n ≤ adDen α (n + 3) :=
          (adDen_le_succ hα n).trans ((adDen_le_succ hα (n + 1)).trans (adDen_le_succ hα (n + 2)))
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg n)
          (Nat.cast_pos.mpr (one_le_adDen hα n)) (by exact_mod_cast hq_le)
      simpa only [err, zero_mul, add_zero] using h1.add (h2.mul_const _)
    have hle_both : (∀ᶠ n in atTop, 1 - err n ≤ d n) ∧ (∀ᶠ n in atTop, d n ≤ 1 + err n) := by
      have hev : ∀ᶠ n : ℕ in atTop, 1 - err n ≤ d n ∧ d n ≤ 1 + err n := by
        filter_upwards [eventually_ge_atTop 1] with n _
        have hqn3_pos : (0 : ℝ) < (adDen α (n + 3) : ℝ) :=
          Nat.cast_pos.mpr (one_le_adDen hα (n + 3))
        have hP_pos : 0 < ∏ k ∈ range n, (b' k : ℝ) := lt_of_lt_of_le (by positivity) (hP_ge_pow n)
        have hlog_lo := Real.log_le_log (by positivity) (hP_bounds n).1
        have hlog_hi := Real.log_le_log hP_pos (hP_bounds n).2
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
          show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv] at hlog_lo
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog_hi
        have hdiff : ((adDen α (n + 3) - adDen α 3 : ℕ) : ℝ) =
            (adDen α (n + 3) : ℝ) - (adDen α 3 : ℝ) := Nat.cast_sub (hq3_le n)
        rw [hdiff] at hlog_lo hlog_hi
        have hden_pos : 0 < (adDen α (n + 3) : ℝ) * Real.log B := mul_pos hqn3_pos hlogB_pos
        have hcalc1 : ((adDen α (n + 3) : ℝ) - (adDen α 3 : ℝ)) * Real.log B -
              (n : ℝ) * Real.log 4 =
            ((adDen α (n + 3) : ℝ) * Real.log B) * (1 - err n) := by
          dsimp only [err]; field_simp [hqn3_pos.ne', hlogB_pos.ne']; ring
        have hcalc2 : ((adDen α (n + 3) : ℝ) - (adDen α 3 : ℝ)) * Real.log B +
              (n : ℝ) * Real.log 4 ≤
            ((adDen α (n + 3) : ℝ) * Real.log B) * (1 + err n) := by
          have : 0 ≤ 2 * (adDen α 3 : ℝ) * Real.log B := by positivity
          dsimp only [err]; field_simp [hqn3_pos.ne', hlogB_pos.ne']; linarith
        dsimp only [d]
        exact ⟨(le_div_iff₀ hden_pos).mpr (by linarith [hlog_lo, hcalc1]),
          (div_le_iff₀ hden_pos).mpr (by linarith [hlog_hi, hcalc2])⟩
      exact ⟨hev.mono fun _ h ↦ h.1, hev.mono fun _ h ↦ h.2⟩
    have hlo_t : Tendsto (fun n ↦ 1 - err n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub herr_tend
    have hhi_t : Tendsto (fun n ↦ 1 + err n) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add herr_tend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t hle_both.1 hle_both.2
  have he_tend : Tendsto e atTop (𝓝 0) := by
    have hq_tend : Tendsto (fun n : ℕ ↦
        Real.log 4 / ((adDen α (n + 3) : ℝ) * Real.log B)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (le_adDen hα) tendsto_id)).comp
          (tendsto_add_atTop_nat 3)).atTop_mul_const hlogB_pos)
    refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_) hq_tend
    have hqn3_pos : (0 : ℝ) < (adDen α (n + 3) : ℝ) := Nat.cast_pos.mpr (one_le_adDen hα (n + 3))
    have hb'_pos : (0 : ℝ) < (b' n : ℝ) := by
      have : 2 ≤ b' n := by
        dsimp only [b']; rw [adNatB_def]; exact two_le_natAbs_adCoeff_succ hα hb (n + 2)
      positivity
    have hlo := Real.log_le_log (by positivity) (adNatB_bounds hα hb (n + 3)).1
    have hhi := Real.log_le_log hb'_pos (adNatB_bounds hα hb (n + 3)).2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv] at hlo
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hhi
    have hdiff : ((adDen α (n + 4) - adDen α (n + 3) : ℕ) : ℝ) =
        (adDen α (n + 4) : ℝ) - (adDen α (n + 3) : ℝ) := Nat.cast_sub (adDen_le_succ hα (n + 3))
    rw [hdiff] at hlo hhi
    dsimp only [e]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hqn3_pos hlogB_pos)]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩)
      (mul_pos hqn3_pos hlogB_pos).le
  have hlimsup_uv :
      limsup (fun n ↦ ENNReal.ofReal (u n)) atTop =
        limsup (fun n ↦ ENNReal.ofReal (v n)) atTop := by
    refine ennreal_limsup_eq_of_linear_sand fun δ hδ0 hδ1 ↦ ?_
    have hd_inv : Tendsto (fun n ↦ (d n)⁻¹) atTop (𝓝 1) := by simpa using hd_tend.inv₀ one_ne_zero
    have he_d : Tendsto (fun n ↦ e n / d n) atTop (𝓝 0) := by
      have h := he_tend.div hd_tend one_ne_zero; rw [zero_div] at h; exact h
    have hev_ineq : ∀ᶠ n in atTop,
        ENNReal.ofReal (1 - δ) * ENNReal.ofReal (v n) ≤ ENNReal.ofReal (u n) + ENNReal.ofReal δ ∧
        ENNReal.ofReal (u n) ≤
          ENNReal.ofReal (1 + δ) * ENNReal.ofReal (v n) + ENNReal.ofReal δ := by
      filter_upwards [hd_inv.eventually (Metric.ball_mem_nhds 1 hδ0),
        he_d.eventually (Metric.ball_mem_nhds 0 hδ0),
        hd_tend.eventually (lt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with n hd_b he_b hd_p _
      have hqn3_pos : (0 : ℝ) < (adDen α (n + 3) : ℝ) := Nat.cast_pos.mpr (one_le_adDen hα (n + 3))
      have hlogP_ne : Real.log (∏ k ∈ range n, (b' k : ℝ)) ≠ 0 := fun h0 ↦ by
        dsimp only [d] at hd_p; rw [h0, zero_div] at hd_p; exact lt_irrefl 0 hd_p
      have hu_eq : u n = (v n + e n) / d n := by
        dsimp only [u, v, d, e]; field_simp [hqn3_pos.ne', hlogB_pos.ne', hlogP_ne]; ring
      have hd_abs := abs_lt.mp (by rwa [Real.dist_eq] at hd_b)
      have he_abs := abs_lt.mp (by rwa [Real.dist_eq, sub_zero] at he_b)
      have hv_nn : 0 ≤ v n := by
        dsimp only [v]; rw [sub_nonneg, le_div_iff₀ hqn3_pos, one_mul]
        exact_mod_cast adDen_le_succ hα (n + 3)
      have hu_lo : (1 - δ) * v n - δ ≤ u n := by
        rw [hu_eq, add_div, div_eq_mul_inv (v n)]
        have h1 : (1 - δ) * v n ≤ v n * (d n)⁻¹ :=
          (mul_le_mul_of_nonneg_right (by linarith) hv_nn).trans_eq (mul_comm _ _)
        linarith
      have hu_hi : u n ≤ (1 + δ) * v n + δ := by
        rw [hu_eq, add_div, div_eq_mul_inv (v n)]
        have h1 : v n * (d n)⁻¹ ≤ (1 + δ) * v n :=
          (mul_le_mul_of_nonneg_left (by linarith) hv_nn).trans_eq (mul_comm _ _)
        linarith
      constructor
      · have hof := ENNReal.ofReal_le_ofReal (show (1 - δ) * v n ≤ u n + δ by linarith)
        rw [ENNReal.ofReal_mul (by linarith)] at hof; exact hof.trans ENNReal.ofReal_add_le
      · have hof := (ENNReal.ofReal_le_ofReal hu_hi).trans ENNReal.ofReal_add_le
        rwa [ENNReal.ofReal_mul (by linarith)] at hof
    have hc0 : ENNReal.ofReal (1 - δ) ≠ 0 := by
      simpa [ENNReal.ofReal_eq_zero] using show 0 < 1 - δ by linarith
    have hc1 : ENNReal.ofReal (1 + δ) ≠ 0 := by
      simpa [ENNReal.ofReal_eq_zero] using show 0 < 1 + δ by linarith
    refine ⟨?_, ?_⟩
    · calc ENNReal.ofReal (1 - δ) * limsup (fun n ↦ ENNReal.ofReal (v n)) atTop
          = limsup (fun n ↦ ENNReal.ofReal (1 - δ) * ENNReal.ofReal (v n)) atTop :=
              (ennreal_limsup_const_mul' hc0 ENNReal.ofReal_ne_top _).symm
        _ ≤ limsup (fun n ↦ ENNReal.ofReal δ + ENNReal.ofReal (u n)) atTop :=
              limsup_le_limsup (hev_ineq.mono fun _ h ↦ by simpa only [add_comm] using h.1)
        _ = ENNReal.ofReal δ + limsup (fun n ↦ ENNReal.ofReal (u n)) atTop :=
              limsup_const_add atTop _ (ENNReal.ofReal δ)
                (by isBoundedDefault) (by isBoundedDefault)
        _ = limsup (fun n ↦ ENNReal.ofReal (u n)) atTop + ENNReal.ofReal δ := add_comm _ _
    · calc limsup (fun n ↦ ENNReal.ofReal (u n)) atTop
          ≤ limsup (fun n ↦ ENNReal.ofReal δ +
              ENNReal.ofReal (1 + δ) * ENNReal.ofReal (v n)) atTop :=
              limsup_le_limsup (hev_ineq.mono fun _ h ↦ by simpa only [add_comm] using h.2)
        _ = ENNReal.ofReal δ + limsup (fun n ↦
              ENNReal.ofReal (1 + δ) * ENNReal.ofReal (v n)) atTop :=
              limsup_const_add atTop _ (ENNReal.ofReal δ)
                (by isBoundedDefault) (by isBoundedDefault)
        _ = ENNReal.ofReal (1 + δ) * limsup (fun n ↦ ENNReal.ofReal (v n)) atTop +
              ENNReal.ofReal δ := by
              rw [ennreal_limsup_const_mul' hc1 ENNReal.ofReal_ne_top, add_comm]
  refine ⟨hlim_zero, ?_⟩
  change 2 + limsup (fun n ↦ ENNReal.ofReal (u n)) atTop = _
  rw [hlimsup_uv]
  have hsh : limsup (fun n : ℕ ↦ ENNReal.ofReal (v n)) atTop =
      limsup (fun n : ℕ ↦ ENNReal.ofReal
        ((adDen α (n + 1) : ℝ) / (adDen α n : ℝ) - 1)) atTop :=
    limsup_shift_nat (fun n ↦ ENNReal.ofReal ((adDen α (n + 1) : ℝ) / (adDen α n : ℝ) - 1)) 3
  have hplus1 : (fun n : ℕ ↦ ENNReal.ofReal ((adDen α (n + 1) : ℝ) / (adDen α n : ℝ))) =
      fun n ↦ 1 + ENNReal.ofReal ((adDen α (n + 1) : ℝ) / (adDen α n : ℝ) - 1) := by
    ext n
    have hqn_pos : (0 : ℝ) < (adDen α n : ℝ) := Nat.cast_pos.mpr (one_le_adDen hα n)
    have hge1 : 1 ≤ (adDen α (n + 1) : ℝ) / (adDen α n : ℝ) :=
      (one_le_div hqn_pos).mpr (by exact_mod_cast adDen_le_succ hα n)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith), add_sub_cancel]
  rw [hsh, hplus1, limsup_const_add atTop _ 1 (by isBoundedDefault) (by isBoundedDefault),
    show (2 : ℝ≥0∞) = 1 + 1 by norm_num, add_assoc]

/-- **General Adams–Davison irrationality exponent formula (`(\ref{Formule})`,
`main.tex:1844-1863`)**: for every irrational `α > 0`, integer `|b| ≥ 2`, head `b₀ : ℤ`, and
arbitrary sign sequence `a : ℕ → ℤ` with `a k ∈ {-1, 1}`, the generalized continued fraction
`b₀ + a₁/b₁ + a₂/b₂ + …` converges to a real limit `L` with
`TauCeti.irrationalityExponent L = 1 + limsup_{n → ∞} (q_{n+1} / q_n)`. Whenever
`IsSRCFBase a (adNatB α b)` holds, `L = srcfVal b₀ a (adNatB α b)`. -/
theorem irrationalityExponent_adamsDavison_general {α : ℝ} (hα : Irrational α) {b : ℤ}
    (hb : 1 < b.natAbs) (b₀ : ℤ) {a : ℕ → ℤ} (ha : ∀ k : ℕ, a k = -1 ∨ a k = 1) :
    (∃ L : ℝ, Tendsto (srcfGCF b₀ a (adNatB α b)).convs atTop (𝓝 L) ∧
      TauCeti.irrationalityExponent L =
        1 + limsup (fun n : ℕ ↦ ENNReal.ofReal ((adDen α (n + 1) : ℝ) / (adDen α n : ℝ)))
          atTop) ∧
      (IsSRCFBase a (adNatB α b) →
        TauCeti.irrationalityExponent (srcfVal b₀ a (adNatB α b)) =
          1 + limsup (fun n : ℕ ↦ ENNReal.ofReal ((adDen α (n + 1) : ℝ) / (adDen α n : ℝ)))
            atTop) := by
  let a' : ℕ → ℤ := fun k ↦ a (k + 3)
  let b' : ℕ → ℕ := fun k ↦ adNatB α b (k + 3)
  have hnicf' : IsNICF a' b' := by
    rw [isNICF_def]
    refine ⟨(isSRCFBase_def _ _).mpr fun k ↦ ⟨ha (k + 3), ?_, ?_⟩, fun k ↦ ?_⟩ <;>
    · have hb4 : 4 ≤ b' k := by
        dsimp only [b']; rw [adNatB_def]; exact four_le_natAbs_adCoeff_ge_three hα hb k
      have ha1 : -1 ≤ a' (k + 1) := by dsimp only [a']; rcases ha (k + 1 + 3) with h | h <;> omega
      omega
  obtain ⟨hlim_zero, hlimsup⟩ := limsup_adNatB_shift_three hα hb
  have hmu_v : TauCeti.irrationalityExponent (srcfVal (adNatB α b 2 : ℤ) a' b') =
      1 + limsup (fun n : ℕ ↦ ENNReal.ofReal ((adDen α (n + 1) : ℝ) / (adDen α n : ℝ)))
        atTop := by
    rw [irrationalityExponent_srcfVal_eq_prod_of_cor1 (adNatB α b 2 : ℤ) hnicf'.isSRCF
      ((isTh1Hyp_def a' b').mpr (Or.inr (Or.inr (Or.inr hnicf'.isTailNICF)))) hlim_zero,
      hlimsup]
  let P : ℤ := srcfNum b₀ a (adNatB α b) 2
  let P' : ℤ := a 2 * srcfNum b₀ a (adNatB α b) 1
  let Q : ℤ := srcfDen a (adNatB α b) 2
  let Q' : ℤ := a 2 * srcfDen a (adNatB α b) 1
  have hdet : (P : ℚ) * (Q' : ℚ) - (P' : ℚ) * (Q : ℚ) ≠ 0 := by
    have hcass := srcfNum_succ_mul_srcfDen_sub b₀ a (adNatB α b) 1
    rw [Fin.prod_univ_two] at hcass
    simp only [Fin.val_zero, Fin.val_one] at hcass
    rw [show (1 + 1 : ℕ) = 2 by rfl] at hcass
    have hdetZ : P * Q' - P' * Q = (-1 : ℤ) ^ 1 * (a 0 * a 1) * a 2 := by
      dsimp only [P, P', Q, Q']; linear_combination a 2 * hcass
    have hne : P * Q' - P' * Q ≠ 0 := by
      rw [hdetZ]
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> rcases ha 2 with h2 | h2 <;>
        simp [h0, h1, h2]
    exact_mod_cast hne
  let v : ℝ := srcfVal (adNatB α b 2 : ℤ) a' b'
  have hv_irr : Irrational v := irrational_srcfVal (adNatB α b 2 : ℤ) hnicf'.isSRCF
  have hden_ne : (Q : ℝ) * v + (Q' : ℝ) ≠ 0 := fun h0 ↦ by
    by_cases hQ0 : Q = 0
    · have hQ'0 : Q' = 0 := by
        rw [hQ0, Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0; exact h0
      apply hdet; simp [hQ0, hQ'0]
    · apply hv_irr; refine ⟨-(Q' : ℚ) / (Q : ℚ), ?_⟩
      have hQR : (Q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ0
      push_cast; field_simp [hQR]; linarith
  have hrel : ∀ n : ℕ,
      srcfNum b₀ a (adNatB α b) (n + 3) =
        P * srcfNum (adNatB α b 2 : ℤ) a' b' n + P' * srcfDen a' b' n ∧
      srcfDen a (adNatB α b) (n + 3) =
        Q * srcfNum (adNatB α b 2 : ℤ) a' b' n + Q' * srcfDen a' b' n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | k
      · refine ⟨?_, ?_⟩
        · simp only [Nat.zero_add, srcfNum_add_two, srcfNum_zero, srcfDen_zero, mul_one, P, P']
          ring
        · simp only [Nat.zero_add, srcfDen_add_two, srcfNum_zero, srcfDen_zero, mul_one, Q, Q']
          ring
      · have ih0 := ih 0 (by omega)
        refine ⟨?_, ?_⟩
        · rw [show (1 + 3 : ℕ) = 2 + 2 by rfl, srcfNum_add_two, srcfNum_one, srcfDen_one]
          have h12 : b' 0 = adNatB α b 3 := rfl
          have ha3 : a' 0 = a 3 := rfl
          dsimp only [P, P']; rw [h12, ha3, show (2 + 1 : ℕ) = 0 + 3 by rfl, ih0.1]
          simp only [srcfNum_zero, srcfDen_zero, mul_one, P, P']; ring
        · rw [show (1 + 3 : ℕ) = 2 + 2 by rfl, srcfDen_add_two, srcfNum_one, srcfDen_one]
          have h12 : b' 0 = adNatB α b 3 := rfl
          have ha3 : a' 0 = a 3 := rfl
          dsimp only [Q, Q']; rw [h12, ha3, show (2 + 1 : ℕ) = 0 + 3 by rfl, ih0.2]
          simp only [srcfNum_zero, srcfDen_zero, mul_one, Q, Q']; ring
      · have ih1 := ih (k + 1) (by omega); have ih0 := ih k (by omega)
        rw [show k + 2 + 3 = (k + 3) + 2 by omega, srcfNum_add_two b₀ a (adNatB α b),
          srcfDen_add_two a (adNatB α b), srcfNum_add_two (adNatB α b 2 : ℤ) a' b',
          srcfDen_add_two a' b']
        have ha_eq : a (k + 4) = a' (k + 1) := rfl
        have hb_eq : adNatB α b (k + 4) = b' (k + 1) := rfl
        rw [ha_eq, hb_eq, show k + 3 + 1 = k + 1 + 3 by omega, ih1.1, ih1.2, ih0.1, ih0.2]
        refine ⟨by ring, by ring⟩
  have hw := tendsto_srcfGCF_convs (adNatB α b 2 : ℤ) hnicf'.isSRCF.base
  have hden_ev : ∀ᶠ n : ℕ in atTop,
      (Q : ℝ) * (srcfGCF (adNatB α b 2 : ℤ) a' b').convs n + (Q' : ℝ) ≠ 0 :=
    ((hw.const_mul (Q : ℝ)).add_const (Q' : ℝ)).eventually_ne hden_ne
  have ht_mob : Tendsto (fun n : ℕ ↦
      ((P : ℝ) * (srcfGCF (adNatB α b 2 : ℤ) a' b').convs n + (P' : ℝ)) /
        ((Q : ℝ) * (srcfGCF (adNatB α b 2 : ℤ) a' b').convs n + (Q' : ℝ))) atTop
      (𝓝 (((P : ℝ) * v + (P' : ℝ)) / ((Q : ℝ) * v + (Q' : ℝ)))) :=
    ((hw.const_mul (P : ℝ)).add_const (P' : ℝ)).div
      ((hw.const_mul (Q : ℝ)).add_const (Q' : ℝ)) hden_ne
  have ht_shift : Tendsto (fun n : ℕ ↦ (srcfGCF b₀ a (adNatB α b)).convs (n + 3)) atTop
      (𝓝 (((P : ℝ) * v + (P' : ℝ)) / ((Q : ℝ) * v + (Q' : ℝ)))) := by
    refine ht_mob.congr' ?_
    filter_upwards [hden_ev] with n hn
    have hq'_ne : (srcfDen a' b' n : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr (srcfDen_ne_zero hnicf'.isSRCF.base n)
    rw [srcfGCF_convs, srcfGCF_convs, (hrel n).1, (hrel n).2]
    rw [srcfGCF_convs] at hn
    have hden2 : (Q : ℝ) * (srcfNum (adNatB α b 2 : ℤ) a' b' n : ℝ) +
        (Q' : ℝ) * (srcfDen a' b' n : ℝ) ≠ 0 := by
      intro h0; apply hn; field_simp [hq'_ne]; linear_combination h0
    push_cast; field_simp [hq'_ne, hden2]
  have ht := (tendsto_add_atTop_iff_nat 3).mp ht_shift
  have hmu_mob := TauCeti.irrationalityExponent_mul_add_div_mul_add (ξ := v)
    (a := (P : ℚ)) (b := (P' : ℚ)) (c := (Q : ℚ)) (d := (Q' : ℚ)) hdet
  have hmu_eq : TauCeti.irrationalityExponent
      (((P : ℝ) * v + (P' : ℝ)) / ((Q : ℝ) * v + (Q' : ℝ))) =
      1 + limsup (fun n : ℕ ↦ ENNReal.ofReal ((adDen α (n + 1) : ℝ) / (adDen α n : ℝ)))
        atTop := by
    simpa [← hmu_v] using hmu_mob
  refine ⟨⟨_, ht, hmu_eq⟩, fun hbase ↦ ?_⟩
  rwa [← tendsto_nhds_unique (tendsto_srcfGCF_convs b₀ hbase) ht] at hmu_eq

/-- **Adams–Davison irrationality exponent formula (`(\ref{Formule})` for `S_b(α)`,
`main.tex:1844-1863`)**: for every irrational `α > 0` and integer `|b| ≥ 2`,
`TauCeti.irrationalityExponent (adamsDavisonSeries α b) =
  1 + limsup (adDen α (n + 1) / adDen α n)`. -/
theorem irrationalityExponent_adamsDavisonSeries {α : ℝ} (hα_pos : 0 < α) (hα : Irrational α)
    {b : ℤ} (hb : 1 < b.natAbs) :
    TauCeti.irrationalityExponent (adamsDavisonSeries α b) =
      1 + limsup (fun n : ℕ ↦ ENNReal.ofReal ((adDen α (n + 1) : ℝ) / (adDen α n : ℝ)))
        atTop := by
  obtain ⟨_, ht, hmu⟩ :=
    (irrationalityExponent_adamsDavison_general hα hb (adHead α * b) (adSignA_pm α b)).1
  rwa [← tendsto_nhds_unique (tendsto_adamsDavison_convs hα_pos hα hb) ht] at hmu

end Papers.arxiv_2202_10738
