module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Gao Chen, Yuchen Ding, "Quantitative
   results of the Romanov type representation functions", arXiv:2204.12287 (v1),
   https://arxiv.org/abs/2204.12287, DOI: https://doi.org/10.1093/qmath/haad022. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.IrrationalityType
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.Analysis.Asymptotics.EulerMaclaurin
import Papers.arxiv_2204_12287.BeattyExponentialSum
import Papers.arxiv_2204_12287.BeattyProgression

/-!
# Shifted Beatty von Mangoldt Estimates for Finite-Type Irrational Slopes

This module formalizes the shifted Beatty von Mangoldt asymptotic estimates from Section 5 of
Yong-Gao Chen and Yuchen Ding, *Quantitative results of the Romanov type representation functions*
(`arXiv:2204.12287`), inside `Papers.arxiv_2204_12287.Beatty`:

- **Uniform shifted Beatty von Mangoldt estimate**
  (`Beatty.exists_kappa_sum_shiftedSeq_modEq_vonMangoldt_sub_le_uniform`): for any positive
  irrational slope $\beta > 0$ of finite type $t \ge 1$, there exist $\kappa_1 > 0$ and $C > 0$
  depending only on $\beta$ such that uniformly for all shifts $0 \le \gamma < \beta$, all
  $N \ge 2$, and all moduli $1 \le q_1, q_2 \le N^{\kappa_1}$, residues $a_1 \in \mathbb{Z}$, and
  $a_2 \le q_2$,
  $$
    \sum_{\substack{1 \le n \le N \\ \lfloor \beta n + \gamma \rfloor \equiv a_1 \pmod{q_1}}}
      \Lambda\bigl(q_2 \lfloor \beta n + \gamma \rfloor + a_2\bigr)
      = \beta^{-1} \sum_{\substack{1 \le m \le \lfloor \beta N + \gamma \rfloor \\
          m \equiv a_1 \pmod{q_1}}} \Lambda(q_2 m + a_2) + O_\beta(N^{1 - \kappa_1}).
  $$
- **Fixed-shift Beatty von Mangoldt theorem**
  (`Beatty.exists_kappa_sum_shiftedSeq_modEq_vonMangoldt_sub_le`): the fixed-$\gamma \in \mathbb{R}$
  version corresponding to Theorem `\ref{th5}`, proved for all $\beta > 0$ of finite type and
  arbitrary $a_1 \in \mathbb{Z}$, $0 \le a_2 \le q_2$ via modulo-$\beta$ shift reduction
  (`Beatty.shiftQuot`, `Beatty.shiftRem`).
- **Banks--Shparlinski Beatty von Mangoldt specializations**
  (`Beatty.exists_kappa_sum_shiftedSeq_linear_vonMangoldt_sub_le` and
  `Beatty.exists_kappa_sum_shiftedSeq_modEq_self_vonMangoldt_sub_le`): Lemmas `\ref{le5-2}` and
  `\ref{le5-3}` obtained at $q_1 = 1, a_1 = 0$ and $q_2 = 1, a_2 = 0$.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Beatty.exists_kappa_sum_shiftedSeq_modEq_vonMangoldt_sub_le_uniform`: uniform-in-$\gamma$
  shifted Beatty von Mangoldt progression estimate.
- `Beatty.exists_kappa_sum_shiftedSeq_modEq_vonMangoldt_sub_le`: fixed-shift shifted Beatty von
  Mangoldt progression estimate.
- `Beatty.exists_kappa_sum_shiftedSeq_linear_vonMangoldt_sub_le`: linear-form Beatty von Mangoldt
  estimate (`q₁ = 1`).
- `Beatty.exists_kappa_sum_shiftedSeq_modEq_self_vonMangoldt_sub_le`: progression-only Beatty von
  Mangoldt estimate (`q₂ = 1, a₂ = 0`).

## Source correspondence

- `main.tex` (Lemma 5.4, `L1046–1050`):
  `Beatty.exists_kappa_sum_shiftedSeq_linear_vonMangoldt_sub_le`.
- `main.tex` (Lemma 5.5, `L1051–1055`):
  `Beatty.exists_kappa_sum_shiftedSeq_modEq_self_vonMangoldt_sub_le`.
- `main.tex` (Theorem 5.6, `L1061–1069`):
  `Beatty.exists_kappa_sum_shiftedSeq_modEq_vonMangoldt_sub_le_uniform`,
  `Beatty.exists_kappa_sum_shiftedSeq_modEq_vonMangoldt_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12287

namespace Beatty

open scoped ArithmeticFunction

/-! ### 1. Counting, Floor-Bernoulli Identity, and Ceiling-Floor Helpers -/

private lemma floor_sub_floor_eq_periodicBernoulli {β : ℝ} (hβ : 0 < β) (γ : ℝ) (m : ℤ) :
    (⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ) =
      β⁻¹ - (Asymptotics.periodicBernoulli 1 (((m : ℝ) + 1 - γ) / β) -
        Asymptotics.periodicBernoulli 1 (((m : ℝ) - γ) / β)) := by
  have hz (z : ℝ) : (⌊z⌋ : ℝ) = z - 1 / 2 - Asymptotics.periodicBernoulli 1 z := by
    rw [Asymptotics.periodicBernoulli_one_eq, Int.fract]
    ring
  rw [hz (((m : ℝ) + 1 - γ) / β), hz (((m : ℝ) - γ) / β)]
  have hdiff : ((m : ℝ) + 1 - γ) / β - ((m : ℝ) - γ) / β = β⁻¹ := by
    field_simp [hβ.ne']
    ring
  linarith

private lemma card_Icc_shiftedSeq_eq_ceil_sub {β : ℝ} (hβ : 0 < β) (γ N : ℝ) {m : ℕ}
    (hm_ge1 : 1 ≤ m) (hm₀ : γ < (m : ℝ)) (hm₁ : (m : ℤ) < ⌊β * N + γ⌋) :
    (((Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦ ⌊β * (n : ℝ) + γ⌋₊ = m)).card : ℝ) =
      (⌈((m : ℝ) + 1 - γ) / β⌉ : ℝ) - (⌈((m : ℝ) - γ) / β⌉ : ℝ) := by
  set x : ℝ := ((m : ℝ) - γ) / β
  set y : ℝ := ((m : ℝ) + 1 - γ) / β
  have hx_pos : 0 < x := div_pos (sub_pos.mpr hm₀) hβ
  have hxy : x ≤ y := div_le_div_of_nonneg_right (by linarith) hβ.le
  have hy_le_N : y ≤ N := by
    have hm_le : (m : ℝ) + 1 ≤ (⌊β * N + γ⌋ : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr hm₁
    have hfl_le : (⌊β * N + γ⌋ : ℝ) ≤ β * N + γ := Int.floor_le _
    exact (div_le_iff₀ hβ).mpr (by linarith)
  have hceil_le : ⌈x⌉ ≤ ⌈y⌉ := Int.ceil_mono hxy
  have hbij :
      ((Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦ ⌊β * (n : ℝ) + γ⌋₊ = m)).card =
        (Finset.Ico ⌈x⌉ ⌈y⌉).card := by
    refine Finset.card_bij (fun n _ ↦ (n : ℤ)) ?_ ?_ ?_
    · intro n hn
      obtain ⟨_, hfl⟩ := Finset.mem_filter.mp hn
      have hpos_val : 0 < ⌊β * (n : ℝ) + γ⌋₊ := hfl.symm ▸ hm_ge1
      have hfl_nn : 0 ≤ β * (n : ℝ) + γ := zero_le_one.trans (Nat.floor_pos.mp hpos_val)
      have hlo : (m : ℝ) ≤ β * (n : ℝ) + γ := by
        rw [← hfl]
        exact Nat.floor_le hfl_nn
      have hhi : β * (n : ℝ) + γ < (m : ℝ) + 1 := by
        have h := Nat.lt_floor_add_one (β * (n : ℝ) + γ)
        rwa [hfl] at h
      have hnx : x ≤ (n : ℝ) := (div_le_iff₀ hβ).mpr (by linarith)
      have hny : (n : ℝ) < y := (lt_div_iff₀ hβ).mpr (by linarith)
      exact Finset.mem_Ico.mpr ⟨Int.ceil_le.mpr hnx, Int.lt_ceil.mpr hny⟩
    · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
    · intro z hz
      rw [Finset.mem_Ico] at hz
      have hxz : x ≤ (z : ℝ) := Int.ceil_le.mp hz.1
      have hzy : (z : ℝ) < y := Int.lt_ceil.mp hz.2
      have hz_pos : (0 : ℝ) < (z : ℝ) := hx_pos.trans_le hxz
      have hz1 : (1 : ℤ) ≤ z := by
        have : (0 : ℤ) < z := by exact_mod_cast hz_pos
        omega
      set n : ℕ := z.toNat
      have hn_cast : (n : ℤ) = z := Int.toNat_of_nonneg (by omega)
      have hnR : (n : ℝ) = (z : ℝ) := by exact_mod_cast hn_cast
      have hnx : x ≤ (n : ℝ) := hnR ▸ hxz
      have hny : (n : ℝ) < y := hnR ▸ hzy
      have hn_le_N : n ≤ ⌊N⌋₊ := Nat.le_floor (hny.le.trans hy_le_N)
      have hlo : (m : ℝ) ≤ β * (n : ℝ) + γ := by
        have h := (div_le_iff₀ hβ).mp hnx
        linarith
      have hhi : β * (n : ℝ) + γ < (m : ℝ) + 1 := by
        have h := (lt_div_iff₀ hβ).mp hny
        linarith
      have hfl : ⌊β * (n : ℝ) + γ⌋₊ = m :=
        (Nat.floor_eq_iff (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])).mpr
          ⟨hlo, hhi⟩
      exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn_le_N⟩, hfl⟩, hn_cast⟩
  rw [hbij, Int.card_Ico, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hceil_le),
    Int.cast_sub]

private lemma ceil_sub_floor_mem_zero_one (z : ℝ) :
    0 ≤ (⌈z⌉ : ℝ) - (⌊z⌋ : ℝ) ∧ (⌈z⌉ : ℝ) - (⌊z⌋ : ℝ) ≤ 1 := by
  have h1 : (⌊z⌋ : ℝ) ≤ z := Int.floor_le z
  have h2 : z ≤ (⌈z⌉ : ℝ) := Int.le_ceil z
  have h3 : (⌈z⌉ : ℝ) < z + 1 := Int.ceil_lt_add_one z
  have h4 : z < (⌊z⌋ : ℝ) + 1 := Int.lt_floor_add_one z
  have hle : ⌊z⌋ ≤ ⌈z⌉ := by exact_mod_cast h1.trans h2
  have hup : ⌈z⌉ ≤ ⌊z⌋ + 1 := by
    have hlt : ⌈z⌉ < ⌊z⌋ + 2 := by exact_mod_cast (by linarith : (⌈z⌉ : ℝ) < (⌊z⌋ : ℝ) + 2)
    omega
  exact ⟨by exact_mod_cast (by omega : 0 ≤ ⌈z⌉ - ⌊z⌋),
    by exact_mod_cast (by omega : ⌈z⌉ - ⌊z⌋ ≤ 1)⟩

private lemma ceil_eq_floor_add_one_of_not_int {z : ℝ} (hz : ¬ ∃ k : ℤ, (k : ℝ) = z) :
    ⌈z⌉ = ⌊z⌋ + 1 := by
  have h1 : (⌊z⌋ : ℝ) < z := lt_of_le_of_ne (Int.floor_le z) fun h ↦ hz ⟨⌊z⌋, h⟩
  have h2 : ⌊z⌋ < ⌈z⌉ := Int.lt_ceil.mpr h1
  have h3 : (⌈z⌉ : ℝ) < (⌊z⌋ : ℝ) + 2 :=
    (Int.ceil_lt_add_one z).trans (by linarith [Int.lt_floor_add_one z])
  have h4 : ⌈z⌉ < ⌊z⌋ + 2 := by exact_mod_cast h3
  omega

private lemma abs_ceil_sub_ceil_sub_floor_sub_floor_le_one (x y : ℝ) :
    |((⌈y⌉ : ℝ) - (⌈x⌉ : ℝ)) - ((⌊y⌋ : ℝ) - (⌊x⌋ : ℝ))| ≤ 1 := by
  have hy := ceil_sub_floor_mem_zero_one y
  have hx := ceil_sub_floor_mem_zero_one x
  rw [show ((⌈y⌉ : ℝ) - (⌈x⌉ : ℝ)) - ((⌊y⌋ : ℝ) - (⌊x⌋ : ℝ)) =
      ((⌈y⌉ : ℝ) - (⌊y⌋ : ℝ)) - ((⌈x⌉ : ℝ) - (⌊x⌋ : ℝ)) by ring, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma ceil_sub_ceil_eq_floor_sub_floor_of_not_int {x y : ℝ}
    (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) (hy : ¬ ∃ k : ℤ, (k : ℝ) = y) :
    (⌈y⌉ : ℝ) - (⌈x⌉ : ℝ) = (⌊y⌋ : ℝ) - (⌊x⌋ : ℝ) := by
  rw [ceil_eq_floor_add_one_of_not_int hy, ceil_eq_floor_add_one_of_not_int hx]
  push_cast
  ring

private lemma card_filter_exists_int_div_le_one {β : ℝ} (hβ : Irrational β) (c : ℝ) (S : Finset ℕ)
    [DecidablePred (fun m : ℕ ↦ ∃ k : ℤ, (k : ℝ) = ((m : ℝ) - c) / β)] :
    (S.filter (fun m : ℕ ↦ ∃ k : ℤ, (k : ℝ) = ((m : ℝ) - c) / β)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
  obtain ⟨_, k₁, hk₁⟩ := Finset.mem_filter.mp hm₁
  obtain ⟨_, k₂, hk₂⟩ := Finset.mem_filter.mp hm₂
  have hβ_ne : β ≠ 0 := hβ.ne_zero
  have hm₁_eq : (k₁ : ℝ) * β = (m₁ : ℝ) - c := (eq_div_iff hβ_ne).mp hk₁
  have hm₂_eq : (k₂ : ℝ) * β = (m₂ : ℝ) - c := (eq_div_iff hβ_ne).mp hk₂
  have hk_eq : k₁ = k₂ := by
    by_contra hne
    have hdiff : ((k₁ : ℝ) - (k₂ : ℝ)) * β = (m₁ : ℝ) - (m₂ : ℝ) := by linarith
    have hk_ne : (k₁ : ℝ) - (k₂ : ℝ) ≠ 0 := by
      rw [← Int.cast_sub]
      exact_mod_cast sub_ne_zero.mpr hne
    let q : ℚ := ((m₁ : ℤ) - (m₂ : ℤ) : ℤ) / ((k₁ - k₂ : ℤ) : ℚ)
    have hrat : β = (q : ℝ) := by
      dsimp [q]
      push_cast
      rw [eq_div_iff hk_ne, mul_comm]
      exact hdiff
    exact hβ.ne_rat q hrat
  subst hk_eq
  have hm_eq : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
  exact_mod_cast hm_eq

private lemma one_add_log_le_rpow {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    1 + Real.log x ≤ (1 + 1 / δ) * x ^ δ := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hlog : Real.log x ≤ (1 / δ) * x ^ δ := by
    have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)
    rw [Real.log_rpow hx_pos δ] at h1
    have h2 : δ * Real.log x ≤ x ^ δ := by linarith
    rw [one_div_mul_eq_div, le_div_iff₀' hδ]
    exact h2
  have h1_le : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  linarith

private lemma floor_toNat_eq_natFloor (x : ℝ) : ⌊x⌋.toNat = ⌊x⌋₊ := by
  rcases lt_or_ge x 0 with hx | hx
  · have hfl_neg : ⌊x⌋ ≤ 0 := (Int.floor_lt.mpr (by simpa using hx)).le
    rw [Int.toNat_of_nonpos hfl_neg, Nat.floor_of_nonpos hx.le]
  · have hfl_nn : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
    have hcast : (⌊x⌋.toNat : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg hfl_nn
    symm
    rw [Nat.floor_eq_iff hx]
    have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    have h2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    have hR : (⌊x⌋.toNat : ℝ) = (⌊x⌋ : ℝ) := by exact_mod_cast hcast
    exact ⟨hR ▸ h1, hR ▸ h2⟩

private lemma sum_le_mul_of_le {α : Type*} (s : Finset α) (f : α → ℝ) {M B : ℝ}
    (hB : 0 ≤ B) (hcard : (s.card : ℝ) ≤ M) (hf : ∀ a ∈ s, f a ≤ B) :
    ∑ a ∈ s, f a ≤ M * B := by
  calc ∑ a ∈ s, f a ≤ s.card • B := Finset.sum_le_card_nsmul s f B hf
    _ = (s.card : ℝ) * B := nsmul_eq_mul s.card B
    _ ≤ M * B := mul_le_mul_of_nonneg_right hcard hB

/-! ### 2. Uniform Shifted Beatty von Mangoldt Estimate -/

private lemma shiftedSeq_modEq_vonMangoldt_sub_le_uniform_at {β t : ℝ} (hβ : 0 < β)
    (ht : Real.IsIrrationalOfType β t) :
    ∃ C : ℝ, 0 < C ∧
      ∀ γ : ℝ, 0 ≤ γ → γ < β →
        ∀ N : ℝ, 2 ≤ N →
          ∀ (q₁ q₂ : ℕ) (a₁ : ℤ) (a₂ : ℕ),
            1 ≤ q₁ → (q₁ : ℝ) ≤ N ^ (1 / (30 * (t + 1))) →
            1 ≤ q₂ → (q₂ : ℝ) ≤ N ^ (1 / (30 * (t + 1))) →
            a₂ ≤ q₂ →
            |(∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
                  ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)]),
                Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂)) -
              β⁻¹ * (∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
                  (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]),
                Λ (q₂ * m + a₂))| ≤ C * N ^ (1 - 1 / (30 * (t + 1))) := by
  classical
  set κ₁ : ℝ := 1 / (30 * (t + 1))
  have ht1 : 1 ≤ t := ht.one_le
  have hκ_pos : 0 < κ₁ := by dsimp [κ₁]; positivity
  have hκ_le : κ₁ ≤ 1 / 60 := by
    dsimp [κ₁]
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  obtain ⟨C_per, hC_per_pos, hper_bd⟩ :=
    abs_sum_Ico_modEq_vonMangoldt_mul_periodicBernoulli_le hβ ht
  set N₀ : ℝ := max 2 (β ^ 2 + 1)
  have hN₀2 : 2 ≤ N₀ := le_max_left _ _
  have hlog_bd : 0 ≤ Real.log (N₀ * (β * N₀ + β + 2) + 2) := by
    have h1 : 0 ≤ N₀ * (β * N₀ + β + 2) := by positivity
    exact Real.log_nonneg (by linarith)
  set K_B : ℝ := 2 * β + 2
  have hlogK_pos : 0 < Real.log K_B := Real.log_pos (by dsimp [K_B]; linarith)
  set C_small : ℝ :=
    (N₀ + β⁻¹ * (β * N₀ + β + 1)) * Real.log (N₀ * (β * N₀ + β + 2) + 2) + 1
  have hC_small_pos : 0 < C_small := by
    have hpref_nn : 0 ≤ N₀ + β⁻¹ * (β * N₀ + β + 1) := by positivity
    have hmul_nn : 0 ≤ (N₀ + β⁻¹ * (β * N₀ + β + 1)) * Real.log (N₀ * (β * N₀ + β + 2) + 2) :=
      mul_nonneg hpref_nn hlog_bd
    dsimp [C_small]
    linarith
  set C_bd : ℝ :=
    ((2 * ⌊1 / β⌋₊ + 1 : ℕ) : ℝ) + β⁻¹ * ((⌊β⌋₊ + 1 : ℕ) : ℝ) + 2
  set C_bd_full : ℝ := C_bd * (2 * (1 + Real.log K_B)) * (1 + 1 / (1 - κ₁))
  set C : ℝ := max C_small (2 * C_per + C_bd_full)
  refine ⟨C, lt_of_lt_of_le hC_small_pos (le_max_left _ _),
    fun γ hγ0 hγβ N hN q₁ q₂ a₁ a₂ hq₁ hq₁_le hq₂ hq₂_le ha₂ ↦ ?_⟩
  have hN1 : 1 ≤ N := by linarith
  have hN_pos : 0 < N := by linarith
  have h1κ_pos : 0 < 1 - κ₁ := by linarith
  have hN_pow_ge1 : 1 ≤ N ^ (1 - κ₁) := Real.one_le_rpow hN1 h1κ_pos.le
  rcases lt_or_ge N N₀ with hN_small | hN_large
  · have hq₂_le_N₀ : (q₂ : ℝ) ≤ N₀ :=
      hq₂_le.trans (((Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans_eq
        (Real.rpow_one N)).trans hN_small.le)
    have hLHS_le :
        (∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
              ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)]),
            Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂)) ≤
          N₀ * Real.log (N₀ * (β * N₀ + β + 2) + 2) := by
      have hterm : ∀ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
            ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)]),
          Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂) ≤ Real.log (N₀ * (β * N₀ + β + 2) + 2) := by
        intro n hn
        have hn_le : (n : ℝ) ≤ N₀ :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).trans
            ((Nat.floor_le hN_pos.le).trans hN_small.le)
        have hfl_le : (⌊β * (n : ℝ) + γ⌋₊ : ℝ) ≤ β * N₀ + β :=
          (Nat.floor_le (by positivity)).trans (by nlinarith)
        have harg_le : ((q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂ : ℕ) : ℝ) ≤ N₀ * (β * N₀ + β + 2) + 2 := by
          push_cast
          have ha₂_le : (a₂ : ℝ) ≤ N₀ := (Nat.cast_le.mpr ha₂).trans hq₂_le_N₀
          nlinarith
        rcases eq_or_ne (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂) 0 with h0 | hpos
        · rw [h0, ArithmeticFunction.map_zero]
          exact hlog_bd
        · exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos)) harg_le)
      have hcard_le :
          (((Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
              ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)])).card : ℝ) ≤ N₀ := by
        have h1 : ((Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
              ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)])).card ≤ ⌊N⌋₊ :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact (Nat.cast_le.mpr h1).trans ((Nat.floor_le hN_pos.le).trans hN_small.le)
      exact sum_le_mul_of_le _ _ hlog_bd hcard_le hterm
    have hRHS_le :
        β⁻¹ * (∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
              (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]),
            Λ (q₂ * m + a₂)) ≤
          β⁻¹ * (β * N₀ + β + 1) * Real.log (N₀ * (β * N₀ + β + 2) + 2) := by
      have hterm : ∀ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
            (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]),
          Λ (q₂ * m + a₂) ≤ Real.log (N₀ * (β * N₀ + β + 2) + 2) := by
        intro m hm
        have hm_le : (m : ℝ) ≤ β * N₀ + β :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2).trans
            ((Nat.floor_le (by positivity)).trans (by nlinarith))
        have harg_le : ((q₂ * m + a₂ : ℕ) : ℝ) ≤ N₀ * (β * N₀ + β + 2) + 2 := by
          push_cast
          have ha₂_le : (a₂ : ℝ) ≤ N₀ := (Nat.cast_le.mpr ha₂).trans hq₂_le_N₀
          nlinarith
        rcases eq_or_ne (q₂ * m + a₂) 0 with h0 | hpos
        · rw [h0, ArithmeticFunction.map_zero]
          exact hlog_bd
        · exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos)) harg_le)
      have hcard_le :
          (((Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
              (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)])).card : ℝ) ≤ β * N₀ + β + 1 := by
        have h1 : ((Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
              (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)])).card ≤ ⌊β * N + γ⌋₊ :=
          (Finset.card_filter_le _ _).trans (by simp)
        have h2 := (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
        have hβN_le : β * N ≤ β * N₀ := mul_le_mul_of_nonneg_left hN_small.le hβ.le
        linarith
      have hsum_le :
          (∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
              (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]), Λ (q₂ * m + a₂)) ≤
            (β * N₀ + β + 1) * Real.log (N₀ * (β * N₀ + β + 2) + 2) :=
        sum_le_mul_of_le _ _ hlog_bd hcard_le hterm
      calc β⁻¹ * ∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
              (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]), Λ (q₂ * m + a₂)
          ≤ β⁻¹ * ((β * N₀ + β + 1) * Real.log (N₀ * (β * N₀ + β + 2) + 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = β⁻¹ * (β * N₀ + β + 1) * Real.log (N₀ * (β * N₀ + β + 2) + 2) := by ring
    have hLHS_nn :
        0 ≤ ∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
            ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)]), Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂) :=
      Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have hRHS_nn :
        0 ≤ β⁻¹ * ∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
            (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]), Λ (q₂ * m + a₂) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
    have habs_le :
        |∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
              ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)]), Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂) -
            β⁻¹ * ∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
              (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]), Λ (q₂ * m + a₂)| ≤ C_small := by
      rw [abs_le]
      dsimp [C_small]
      exact ⟨by linarith, by linarith⟩
    calc _ ≤ C_small := habs_le
      _ ≤ C_small * N ^ (1 - κ₁) := le_mul_of_one_le_right hC_small_pos.le hN_pow_ge1
      _ ≤ C * N ^ (1 - κ₁) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg hN1
    have hlogB_nn : 0 ≤ 2 * (1 + Real.log K_B) * (1 + Real.log N) :=
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith [hlogK_pos]))
        (by linarith [hlogN_nn])
    set M₀ : ℕ := max 1 (⌊γ⌋₊ + 1)
    set M₁ : ℕ := ⌊β * N + γ⌋₊
    set P_n : ℕ → Prop := fun n ↦ M₀ ≤ ⌊β * (n : ℝ) + γ⌋₊ ∧ ⌊β * (n : ℝ) + γ⌋₊ < M₁
    set F_n : Finset ℕ :=
      (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦ ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)])
    set F_n_main : Finset ℕ := F_n.filter P_n
    set F_n_bd : Finset ℕ := F_n.filter (fun n ↦ ¬ P_n n)
    have hLHS_split :
        (∑ n ∈ F_n, Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂)) =
          (∑ n ∈ F_n_main, Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂)) +
            (∑ n ∈ F_n_bd, Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂)) :=
      (Finset.sum_filter_add_sum_filter_not F_n P_n _).symm
    have hq₂_le_N : (q₂ : ℝ) ≤ N :=
      hq₂_le.trans ((Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans_eq (Real.rpow_one N))
    have hlog_max : ∀ {m : ℕ}, m ≤ M₁ →
        Λ (q₂ * m + a₂) ≤ 2 * (1 + Real.log K_B) * (1 + Real.log N) := by
      intro m hm
      have hM₁_le : (M₁ : ℝ) ≤ β * N + γ := Nat.floor_le (by positivity)
      have harg_le : ((q₂ * m + a₂ : ℕ) : ℝ) ≤ K_B * N ^ 2 := by
        have h1 : q₂ * m + a₂ ≤ q₂ * M₁ + q₂ := by nlinarith
        calc ((q₂ * m + a₂ : ℕ) : ℝ)
            ≤ (q₂ : ℝ) * (M₁ : ℝ) + (q₂ : ℝ) := by exact_mod_cast h1
          _ ≤ N * ((β * N + β) + 1) := by
              have h2 : (M₁ : ℝ) + 1 ≤ (β * N + β) + 1 := by linarith
              calc (q₂ : ℝ) * (M₁ : ℝ) + (q₂ : ℝ)
                  = (q₂ : ℝ) * ((M₁ : ℝ) + 1) := by ring
                _ ≤ N * ((β * N + β) + 1) :=
                    mul_le_mul hq₂_le_N h2 (by positivity) hN_pos.le
          _ ≤ N * (K_B * N) := by
              refine mul_le_mul_of_nonneg_left ?_ hN_pos.le
              have hβN : β ≤ β * N := le_mul_of_one_le_right hβ.le hN1
              have hβN_nn : 0 ≤ β * N := by positivity
              have hKN : K_B * N = 2 * (β * N) + 2 * N := by dsimp [K_B]; ring
              linarith
          _ = K_B * N ^ 2 := by ring
      rcases eq_or_ne (q₂ * m + a₂) 0 with h0 | hpos
      · rw [h0, ArithmeticFunction.map_zero]
        exact hlogB_nn
      · have hpos1 : (1 : ℝ) ≤ (q₂ * m + a₂ : ℕ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hpos)
        refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
        have h1 := Real.log_le_log (zero_lt_one.trans_le hpos1) harg_le
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at h1
        have hprod : 0 ≤ Real.log K_B * Real.log N := mul_nonneg hlogK_pos.le hlogN_nn
        linarith [h1, hlogK_pos, hlogN_nn, hprod]
    have hFn_bd_card : F_n_bd.card ≤ 2 * ⌊1 / β⌋₊ + 1 := by
      let S_lo : Finset ℕ := Finset.Icc 1 ⌊1 / β⌋₊
      let S_hi : Finset ℕ := (Finset.Ioc ⌊N - 1 / β⌋ ⌊N⌋).image Int.toNat
      have hsub : F_n_bd ⊆ S_lo ∪ S_hi := by
        intro n hn
        rw [Finset.mem_filter] at hn
        have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn.1).1
        have hn_le_N : (n : ℝ) ≤ N :=
          (Nat.cast_le.mpr hn_Icc.2).trans (Nat.floor_le hN_pos.le)
        rw [Finset.mem_union]
        by_cases hlow : ⌊β * (n : ℝ) + γ⌋₊ < M₀
        · left
          rw [Finset.mem_Icc]
          refine ⟨hn_Icc.1, Nat.le_floor ?_⟩
          have hlt1 : β * (n : ℝ) < 1 := by
            rcases eq_or_lt_of_le (Nat.zero_le ⌊γ⌋₊) with h0 | hpos
            · have hM₀1 : M₀ = 1 := by dsimp [M₀]; omega
              rw [hM₀1] at hlow
              have hlt : β * (n : ℝ) + γ < 1 := by exact_mod_cast Nat.lt_of_floor_lt hlow
              linarith
            · have hM₀g : M₀ = ⌊γ⌋₊ + 1 := by dsimp [M₀]; omega
              rw [hM₀g] at hlow
              have hlt : β * (n : ℝ) + γ < ((⌊γ⌋₊ + 1 : ℕ) : ℝ) := Nat.lt_of_floor_lt hlow
              have hfl : ((⌊γ⌋₊ : ℕ) : ℝ) ≤ γ := Nat.floor_le hγ0
              push_cast at hlt
              linarith
          exact (lt_div_iff₀' hβ).mpr hlt1 |>.le
        · right
          push Not at hlow
          have hM₁_le : M₁ ≤ ⌊β * (n : ℝ) + γ⌋₊ := by
            have := hn.2; dsimp [P_n] at this; omega
          have hM₁_le_R : (M₁ : ℝ) ≤ β * (n : ℝ) + γ :=
            (Nat.cast_le.mpr hM₁_le).trans (Nat.floor_le (by positivity))
          have hM₁_gt : β * N + γ - 1 < (M₁ : ℝ) := by
            have := Nat.lt_floor_add_one (β * N + γ)
            linarith
          have hn_gt : N - 1 / β < (n : ℝ) := by
            have h1 : β * N - 1 < β * (n : ℝ) := by linarith
            have h2 : β * (N - 1 / β) < β * (n : ℝ) := by
              rw [mul_sub, mul_one_div_cancel hβ.ne']
              exact h1
            exact lt_of_mul_lt_mul_left h2 hβ.le
          rw [Finset.mem_image]
          refine ⟨(n : ℤ), Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr (by exact_mod_cast hn_gt),
            Int.le_floor.mpr (by exact_mod_cast hn_le_N)⟩, Int.toNat_natCast n⟩
      have hS_hi_card : S_hi.card ≤ ⌊1 / β⌋₊ + 1 := by
        refine Finset.card_image_le.trans ?_
        rw [Int.card_Ioc]
        have hdiff_le : ⌊N⌋ - ⌊N - 1 / β⌋ ≤ (⌊1 / β⌋₊ : ℤ) + 1 := by
          have h1 : (⌊N⌋ : ℝ) ≤ N := Int.floor_le N
          have h2 : N - 1 / β - 1 < (⌊N - 1 / β⌋ : ℝ) := by
            linarith [Int.lt_floor_add_one (N - 1 / β)]
          have h3 : 1 / β < (⌊1 / β⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have h4 : (⌊N⌋ : ℝ) - (⌊N - 1 / β⌋ : ℝ) < (⌊1 / β⌋₊ : ℝ) + 2 := by linarith
          have h5 : ⌊N⌋ - ⌊N - 1 / β⌋ < (⌊1 / β⌋₊ : ℤ) + 2 := by exact_mod_cast h4
          omega
        omega
      calc F_n_bd.card ≤ (S_lo ∪ S_hi).card := Finset.card_le_card hsub
        _ ≤ S_lo.card + S_hi.card := Finset.card_union_le _ _
        _ ≤ ⌊1 / β⌋₊ + (⌊1 / β⌋₊ + 1) := add_le_add (by simp [S_lo]) hS_hi_card
        _ = 2 * ⌊1 / β⌋₊ + 1 := by ring
    have hFn_bd_sum :
        (∑ n ∈ F_n_bd, Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂)) ≤
          ((2 * ⌊1 / β⌋₊ + 1 : ℕ) : ℝ) * (2 * (1 + Real.log K_B)) * (1 + Real.log N) := by
      have hterm : ∀ n ∈ F_n_bd,
          Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂) ≤ 2 * (1 + Real.log K_B) * (1 + Real.log N) := by
        intro n hn
        have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
        have hn_le : (n : ℝ) ≤ N := (Nat.cast_le.mpr hn_Icc.2).trans (Nat.floor_le hN_pos.le)
        have hβn : β * (n : ℝ) ≤ β * N := mul_le_mul_of_nonneg_left hn_le hβ.le
        have hfl_le : ⌊β * (n : ℝ) + γ⌋₊ ≤ M₁ := Nat.floor_mono (by linarith)
        exact hlog_max hfl_le
      calc (∑ n ∈ F_n_bd, Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂))
          ≤ ((2 * ⌊1 / β⌋₊ + 1 : ℕ) : ℝ) * (2 * (1 + Real.log K_B) * (1 + Real.log N)) :=
            sum_le_mul_of_le _ _ hlogB_nn (Nat.cast_le.mpr hFn_bd_card) hterm
        _ = ((2 * ⌊1 / β⌋₊ + 1 : ℕ) : ℝ) * (2 * (1 + Real.log K_B)) * (1 + Real.log N) := by ring
    set S_m : Finset ℕ := (Finset.Ico M₀ M₁).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)])
    have hmain_fib :
        (∑ n ∈ F_n_main, Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂)) =
          ∑ m ∈ S_m,
            (((Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦ ⌊β * (n : ℝ) + γ⌋₊ = m)).card : ℝ) *
              Λ (q₂ * m + a₂) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ ↦ ⌊β * (n : ℝ) + γ⌋₊) (t := S_m)]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hcongr_filt : F_n_main.filter (fun n : ℕ ↦ ⌊β * (n : ℝ) + γ⌋₊ = m) =
            (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦ ⌊β * (n : ℝ) + γ⌋₊ = m) := by
          ext n
          simp only [F_n_main, F_n, P_n, Finset.mem_filter, Finset.mem_Icc]
          have hm_mem := Finset.mem_filter.mp hm
          have hm_Ico := Finset.mem_Ico.mp hm_mem.1
          constructor
          · rintro ⟨⟨⟨hn1, _⟩, _⟩, hfl⟩; exact ⟨hn1, hfl⟩
          · rintro ⟨hn1, hfl⟩
            have hflZ : ⌊β * (n : ℝ) + γ⌋ = (m : ℤ) := by
              have hnn : 0 ≤ β * (n : ℝ) + γ := by positivity
              rw [← hfl]
              exact (Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)).symm
            exact ⟨⟨⟨hn1, hflZ ▸ hm_mem.2⟩, hfl ▸ hm_Ico.1, hfl ▸ hm_Ico.2⟩, hfl⟩
        rw [hcongr_filt]
        have hsum_c : (∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦ ⌊β * (n : ℝ) + γ⌋₊ = m),
              Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂)) =
            ∑ _n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦ ⌊β * (n : ℝ) + γ⌋₊ = m),
              Λ (q₂ * m + a₂) :=
          Finset.sum_congr rfl fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2]
        rw [hsum_c, Finset.sum_const, nsmul_eq_mul]
      · intro n hn
        obtain ⟨hn_Fn, hn_P⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn_Icc, hn_mod⟩ := Finset.mem_filter.mp hn_Fn
        have hn_nn : 0 ≤ β * (n : ℝ) + γ := by positivity
        have hflZ : ((⌊β * (n : ℝ) + γ⌋₊ : ℕ) : ℤ) = ⌊β * (n : ℝ) + γ⌋ :=
          Int.toNat_of_nonneg (Int.floor_nonneg.mpr hn_nn)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hn_P, hflZ ▸ hn_mod⟩
    have hmain_ceil :
        (∑ m ∈ S_m,
            (((Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦ ⌊β * (n : ℝ) + γ⌋₊ = m)).card : ℝ) *
              Λ (q₂ * m + a₂)) =
          ∑ m ∈ S_m,
            ((⌈((m : ℝ) + 1 - γ) / β⌉ : ℝ) - (⌈((m : ℝ) - γ) / β⌉ : ℝ)) * Λ (q₂ * m + a₂) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
      have hm_ge1 : 1 ≤ m := le_trans (le_max_left _ _) hm_Ico.1
      have hm₀ : γ < (m : ℝ) := by
        have h1 : ⌊γ⌋₊ + 1 ≤ m := le_trans (le_max_right _ _) hm_Ico.1
        have h2 : γ < ((⌊γ⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one γ
        exact h2.trans_le (Nat.cast_le.mpr h1)
      have hm₁ : (m : ℤ) < ⌊β * N + γ⌋ := by
        have hnn : 0 ≤ β * N + γ := by positivity
        have hflZ : (M₁ : ℤ) = ⌊β * N + γ⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
        rw [← hflZ]
        exact_mod_cast hm_Ico.2
      rw [card_Icc_shiftedSeq_eq_ceil_sub hβ γ N hm_ge1 hm₀ hm₁]
    set S_m_full := (Finset.Icc 1 M₁).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)])
    have hRHS_diff :
        |β⁻¹ * (∑ m ∈ S_m_full, Λ (q₂ * m + a₂)) - β⁻¹ * (∑ m ∈ S_m, Λ (q₂ * m + a₂))| ≤
          β⁻¹ * ((⌊β⌋₊ + 1 : ℕ) : ℝ) * (2 * (1 + Real.log K_B)) * (1 + Real.log N) := by
      have hsub_Sm : S_m ⊆ S_m_full := fun m hm ↦ by
        obtain ⟨hm_Ico, hm_mod⟩ := Finset.mem_filter.mp hm
        rw [Finset.mem_Ico] at hm_Ico
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(le_max_left _ _).trans hm_Ico.1, hm_Ico.2.le⟩, hm_mod⟩
      have hsdiff_card : (S_m_full \ S_m).card ≤ ⌊β⌋₊ + 1 := by
        have hsub_diff : S_m_full \ S_m ⊆ Finset.Ico 1 M₀ ∪ {M₁} := by
          intro m hm
          rw [Finset.mem_sdiff] at hm
          obtain ⟨hm_Icc, hm_mod⟩ := Finset.mem_filter.mp hm.1
          rw [Finset.mem_Icc] at hm_Icc
          rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
          by_cases hlt : m < M₀
          · exact Or.inl ⟨hm_Icc.1, hlt⟩
          · push Not at hlt
            right
            by_contra hne
            exact hm.2 (Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨hlt, lt_of_le_of_ne hm_Icc.2 hne⟩, hm_mod⟩)
        have hM₀_le : M₀ - 1 ≤ ⌊β⌋₊ := by
          dsimp [M₀]
          have hfl : ⌊γ⌋₊ ≤ ⌊β⌋₊ := Nat.floor_mono hγβ.le
          omega
        calc (S_m_full \ S_m).card ≤ (Finset.Ico 1 M₀ ∪ {M₁}).card := Finset.card_le_card hsub_diff
          _ ≤ (Finset.Ico 1 M₀).card + ({M₁} : Finset ℕ).card := Finset.card_union_le _ _
          _ ≤ ⌊β⌋₊ + 1 := by simp [Nat.card_Ico]; omega
      have heq_sub :
          (∑ m ∈ S_m_full, Λ (q₂ * m + a₂)) - ∑ m ∈ S_m, Λ (q₂ * m + a₂) =
            ∑ m ∈ S_m_full \ S_m, Λ (q₂ * m + a₂) :=
        (Finset.sum_sdiff_eq_sub hsub_Sm).symm
      rw [← mul_sub, heq_sub, abs_mul, abs_of_pos (inv_pos.mpr hβ),
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)]
      have hterm : ∀ m ∈ S_m_full \ S_m,
          Λ (q₂ * m + a₂) ≤ 2 * (1 + Real.log K_B) * (1 + Real.log N) := fun m hm ↦
        hlog_max (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).1).2
      have hsum_le :
          (∑ m ∈ S_m_full \ S_m, Λ (q₂ * m + a₂)) ≤
            ((⌊β⌋₊ + 1 : ℕ) : ℝ) * (2 * (1 + Real.log K_B) * (1 + Real.log N)) :=
        sum_le_mul_of_le _ _ hlogB_nn (Nat.cast_le.mpr hsdiff_card) hterm
      calc β⁻¹ * ∑ m ∈ S_m_full \ S_m, Λ (q₂ * m + a₂)
          ≤ β⁻¹ * (((⌊β⌋₊ + 1 : ℕ) : ℝ) * (2 * (1 + Real.log K_B) * (1 + Real.log N))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = β⁻¹ * ((⌊β⌋₊ + 1 : ℕ) : ℝ) * (2 * (1 + Real.log K_B)) * (1 + Real.log N) := by ring
    have hceil_floor_diff :
        |∑ m ∈ S_m,
            (((⌈((m : ℝ) + 1 - γ) / β⌉ : ℝ) - (⌈((m : ℝ) - γ) / β⌉ : ℝ)) -
              ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ))) *
              Λ (q₂ * m + a₂)| ≤
          2 * (2 * (1 + Real.log K_B)) * (1 + Real.log N) := by
      let E₁ : Finset ℕ := S_m.filter (fun m : ℕ ↦ ∃ k : ℤ, (k : ℝ) = ((m : ℝ) - γ) / β)
      let E₂ : Finset ℕ := S_m.filter (fun m : ℕ ↦ ∃ k : ℤ, (k : ℝ) = ((m : ℝ) - (γ - 1)) / β)
      have hzero_off : ∀ m ∈ S_m, m ∉ E₁ ∪ E₂ →
          (((⌈((m : ℝ) + 1 - γ) / β⌉ : ℝ) - (⌈((m : ℝ) - γ) / β⌉ : ℝ)) -
            ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ))) *
            Λ (q₂ * m + a₂) = 0 := by
        intro m hm hnot
        have hnot1 : ¬ ∃ k : ℤ, (k : ℝ) = ((m : ℝ) - γ) / β := fun h ↦
          hnot (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hm, h⟩)))
        have hnot2 : ¬ ∃ k : ℤ, (k : ℝ) = ((m : ℝ) + 1 - γ) / β := fun h ↦ by
          refine hnot (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hm, ?_⟩)))
          simpa only [sub_sub_eq_add_sub, add_sub_right_comm] using h
        rw [ceil_sub_ceil_eq_floor_sub_floor_of_not_int hnot1 hnot2, sub_self, zero_mul]
      have hsum_eq :
          (∑ m ∈ S_m,
            (((⌈((m : ℝ) + 1 - γ) / β⌉ : ℝ) - (⌈((m : ℝ) - γ) / β⌉ : ℝ)) -
              ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ))) *
              Λ (q₂ * m + a₂)) =
            ∑ m ∈ S_m ∩ (E₁ ∪ E₂),
              (((⌈((m : ℝ) + 1 - γ) / β⌉ : ℝ) - (⌈((m : ℝ) - γ) / β⌉ : ℝ)) -
                ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ))) *
                Λ (q₂ * m + a₂) := by
        rw [← Finset.sum_filter_add_sum_filter_not S_m (· ∈ E₁ ∪ E₂)]
        have hrest0 : ∑ m ∈ S_m.filter (· ∉ E₁ ∪ E₂),
            (((⌈((m : ℝ) + 1 - γ) / β⌉ : ℝ) - (⌈((m : ℝ) - γ) / β⌉ : ℝ)) -
              ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ))) *
              Λ (q₂ * m + a₂) = 0 :=
          Finset.sum_eq_zero fun m hm ↦
            hzero_off m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
        rw [hrest0, add_zero, Finset.filter_mem_eq_inter]
      have hcard_E : (S_m ∩ (E₁ ∪ E₂)).card ≤ 2 := by
        have h1 : E₁.card ≤ 1 := card_filter_exists_int_div_le_one ht.irrational γ S_m
        have h2 : E₂.card ≤ 1 := card_filter_exists_int_div_le_one ht.irrational (γ - 1) S_m
        calc (S_m ∩ (E₁ ∪ E₂)).card
            ≤ (E₁ ∪ E₂).card := Finset.card_le_card Finset.inter_subset_right
          _ ≤ E₁.card + E₂.card := Finset.card_union_le _ _
          _ ≤ 2 := by omega
      have hterm : ∀ m ∈ S_m ∩ (E₁ ∪ E₂),
          |(((⌈((m : ℝ) + 1 - γ) / β⌉ : ℝ) - (⌈((m : ℝ) - γ) / β⌉ : ℝ)) -
              ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ))) *
              Λ (q₂ * m + a₂)| ≤ 2 * (1 + Real.log K_B) * (1 + Real.log N) := by
        intro m hm
        have hm_Sm := (Finset.mem_inter.mp hm).1
        have hm_lt : m ≤ M₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm_Sm).1).2.le
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        simpa only [one_mul] using mul_le_mul
          (abs_ceil_sub_ceil_sub_floor_sub_floor_le_one _ _) (hlog_max hm_lt)
          ArithmeticFunction.vonMangoldt_nonneg zero_le_one
      rw [hsum_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ m ∈ S_m ∩ (E₁ ∪ E₂),
              |(((⌈((m : ℝ) + 1 - γ) / β⌉ : ℝ) - (⌈((m : ℝ) - γ) / β⌉ : ℝ)) -
                  ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ))) *
                  Λ (q₂ * m + a₂)|)
          ≤ (2 : ℝ) * (2 * (1 + Real.log K_B) * (1 + Real.log N)) :=
            sum_le_mul_of_le _ _ hlogB_nn (by exact_mod_cast hcard_E) hterm
        _ = 2 * (2 * (1 + Real.log K_B)) * (1 + Real.log N) := by ring
    have hbern_diff :
        |(∑ m ∈ S_m,
            ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ)) * Λ (q₂ * m + a₂)) -
            β⁻¹ * ∑ m ∈ S_m, Λ (q₂ * m + a₂)| ≤
          2 * C_per * N ^ (1 - κ₁) := by
      have hid :
          (∑ m ∈ S_m,
            ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ)) * Λ (q₂ * m + a₂)) -
            β⁻¹ * ∑ m ∈ S_m, Λ (q₂ * m + a₂) =
          -(∑ m ∈ S_m, Λ (q₂ * m + a₂) *
              Asymptotics.periodicBernoulli 1 ((m : ℝ) / β + (1 - γ) / β)) +
            (∑ m ∈ S_m, Λ (q₂ * m + a₂) *
              Asymptotics.periodicBernoulli 1 ((m : ℝ) / β + (-γ) / β)) := by
        have hstep (m : ℕ) :
            ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ)) * Λ (q₂ * m + a₂) -
                β⁻¹ * Λ (q₂ * m + a₂) =
              -(Λ (q₂ * m + a₂) * Asymptotics.periodicBernoulli 1 ((m : ℝ) / β + (1 - γ) / β)) +
                Λ (q₂ * m + a₂) * Asymptotics.periodicBernoulli 1 ((m : ℝ) / β + (-γ) / β) := by
          have hfb := floor_sub_floor_eq_periodicBernoulli hβ γ (m : ℤ)
          rw [Int.cast_natCast] at hfb
          rw [hfb, show ((m : ℝ) + 1 - γ) / β = (m : ℝ) / β + (1 - γ) / β by ring,
            show ((m : ℝ) - γ) / β = (m : ℝ) / β + (-γ) / β by ring]
          ring
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib,
          Finset.sum_congr rfl (fun m _ ↦ hstep m), Finset.sum_add_distrib,
          Finset.sum_neg_distrib]
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      have h1 := hper_bd (a₁ := a₁) (c := (1 - γ) / β) hγ0 hγβ hN_large hq₁ hq₂ hq₁_le hq₂_le ha₂
      have h2 := hper_bd (a₁ := a₁) (c := (-γ) / β) hγ0 hγβ hN_large hq₁ hq₂ hq₁_le hq₂_le ha₂
      linarith
    have hlog_to_pow : 1 + Real.log N ≤ (1 + 1 / (1 - κ₁)) * N ^ (1 - κ₁) :=
      one_add_log_le_rpow hN1 h1κ_pos
    have hLHS_eq :
        (∑ n ∈ F_n, Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂)) =
          (∑ m ∈ S_m,
            ((⌈((m : ℝ) + 1 - γ) / β⌉ : ℝ) - (⌈((m : ℝ) - γ) / β⌉ : ℝ)) * Λ (q₂ * m + a₂)) +
            (∑ n ∈ F_n_bd, Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂)) := by
      rw [hLHS_split, hmain_fib, hmain_ceil]
    have hdecomp :
        (∑ n ∈ F_n, Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂)) -
            β⁻¹ * ∑ m ∈ S_m_full, Λ (q₂ * m + a₂) =
          (∑ m ∈ S_m,
            (((⌈((m : ℝ) + 1 - γ) / β⌉ : ℝ) - (⌈((m : ℝ) - γ) / β⌉ : ℝ)) -
              ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ))) *
              Λ (q₂ * m + a₂)) +
          ((∑ m ∈ S_m,
            ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ)) * Λ (q₂ * m + a₂)) -
            β⁻¹ * ∑ m ∈ S_m, Λ (q₂ * m + a₂)) +
          (∑ n ∈ F_n_bd, Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂)) -
          (β⁻¹ * ∑ m ∈ S_m_full, Λ (q₂ * m + a₂) - β⁻¹ * ∑ m ∈ S_m, Λ (q₂ * m + a₂)) := by
      rw [hLHS_eq]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    have hbd_sum_all :
        |∑ n ∈ F_n, Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂) -
            β⁻¹ * ∑ m ∈ S_m_full, Λ (q₂ * m + a₂)| ≤
          2 * C_per * N ^ (1 - κ₁) + C_bd * (2 * (1 + Real.log K_B)) * (1 + Real.log N) := by
      rw [hdecomp]
      have htri1 := abs_sub_le
        ((∑ m ∈ S_m,
            (((⌈((m : ℝ) + 1 - γ) / β⌉ : ℝ) - (⌈((m : ℝ) - γ) / β⌉ : ℝ)) -
              ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ))) *
              Λ (q₂ * m + a₂)) +
          ((∑ m ∈ S_m,
            ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ)) * Λ (q₂ * m + a₂)) -
            β⁻¹ * ∑ m ∈ S_m, Λ (q₂ * m + a₂)) +
          (∑ n ∈ F_n_bd, Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂)))
        0
        (β⁻¹ * ∑ m ∈ S_m_full, Λ (q₂ * m + a₂) - β⁻¹ * ∑ m ∈ S_m, Λ (q₂ * m + a₂))
      rw [sub_zero, zero_sub, abs_neg] at htri1
      have htri2 := abs_add_le
        ((∑ m ∈ S_m,
            (((⌈((m : ℝ) + 1 - γ) / β⌉ : ℝ) - (⌈((m : ℝ) - γ) / β⌉ : ℝ)) -
              ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ))) *
              Λ (q₂ * m + a₂)) +
          ((∑ m ∈ S_m,
            ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ)) * Λ (q₂ * m + a₂)) -
            β⁻¹ * ∑ m ∈ S_m, Λ (q₂ * m + a₂)))
        (∑ n ∈ F_n_bd, Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂))
      have htri3 := abs_add_le
        (∑ m ∈ S_m,
          (((⌈((m : ℝ) + 1 - γ) / β⌉ : ℝ) - (⌈((m : ℝ) - γ) / β⌉ : ℝ)) -
            ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ))) *
            Λ (q₂ * m + a₂))
        ((∑ m ∈ S_m,
          ((⌊((m : ℝ) + 1 - γ) / β⌋ : ℝ) - (⌊((m : ℝ) - γ) / β⌋ : ℝ)) * Λ (q₂ * m + a₂)) -
          β⁻¹ * ∑ m ∈ S_m, Λ (q₂ * m + a₂))
      have hFn_abs : |∑ n ∈ F_n_bd, Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂)| ≤
          ((2 * ⌊1 / β⌋₊ + 1 : ℕ) : ℝ) * (2 * (1 + Real.log K_B)) * (1 + Real.log N) := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)]
        exact hFn_bd_sum
      dsimp [C_bd]
      linarith
    have hfinal :
        2 * C_per * N ^ (1 - κ₁) + C_bd * (2 * (1 + Real.log K_B)) * (1 + Real.log N) ≤
          (2 * C_per + C_bd_full) * N ^ (1 - κ₁) := by
      have hbd_le : C_bd * (2 * (1 + Real.log K_B)) * (1 + Real.log N) ≤
          C_bd_full * N ^ (1 - κ₁) := by
        dsimp [C_bd_full]
        calc C_bd * (2 * (1 + Real.log K_B)) * (1 + Real.log N)
            ≤ C_bd * (2 * (1 + Real.log K_B)) * ((1 + 1 / (1 - κ₁)) * N ^ (1 - κ₁)) :=
              mul_le_mul_of_nonneg_left hlog_to_pow
                (mul_nonneg (by dsimp [C_bd]; positivity)
                  (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith [hlogK_pos])))
          _ = C_bd * (2 * (1 + Real.log K_B)) * (1 + 1 / (1 - κ₁)) * N ^ (1 - κ₁) := by ring
      linarith
    exact hbd_sum_all.trans (hfinal.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)))

/-- **Uniform shifted Beatty von Mangoldt theorem**: for any positive irrational real number
$\beta > 0$ of finite type $t \ge 1$, there exists a constant $\kappa_1 > 0$ depending only on
$\beta$ and a constant $C > 0$ depending only on $\beta$ such that uniformly for all
$0 \le \gamma < \beta$, all $N \ge 2$, and all integers $1 \le q_1, q_2 \le N^{\kappa_1}$,
$a_1 \in \mathbb{Z}$, and $a_2 \le q_2$,
$$
  \left| \sum_{\substack{1 \le n \le N \\ \lfloor \beta n + \gamma \rfloor \equiv a_1 \pmod{q_1}}}
      \Lambda\bigl(q_2 \lfloor \beta n + \gamma \rfloor + a_2\bigr)
    - \beta^{-1} \sum_{\substack{1 \le m \le \lfloor \beta N + \gamma \rfloor \\
        m \equiv a_1 \pmod{q_1}}} \Lambda(q_2 m + a_2) \right|
  \le C N^{1 - \kappa_1}.
$$ -/
theorem exists_kappa_sum_shiftedSeq_modEq_vonMangoldt_sub_le_uniform {β t : ℝ} (hβ : 0 < β)
    (ht : Real.IsIrrationalOfType β t) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ γ : ℝ, 0 ≤ γ → γ < β →
        ∀ N : ℝ, 2 ≤ N →
          ∀ (q₁ q₂ : ℕ) (a₁ : ℤ) (a₂ : ℕ),
            1 ≤ q₁ → (q₁ : ℝ) ≤ N ^ κ₁ →
            1 ≤ q₂ → (q₂ : ℝ) ≤ N ^ κ₁ →
            a₂ ≤ q₂ →
            |(∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
                  ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)]),
                Λ (q₂ * ⌊β * (n : ℝ) + γ⌋₊ + a₂)) -
              β⁻¹ * (∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
                  (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]),
                Λ (q₂ * m + a₂))| ≤ C * N ^ (1 - κ₁) := by
  obtain ⟨C, hC_pos, h⟩ := shiftedSeq_modEq_vonMangoldt_sub_le_uniform_at hβ ht
  have ht1 : 1 ≤ t := ht.one_le
  exact ⟨1 / (30 * (t + 1)), by positivity, C, hC_pos, h⟩

/-! ### 3. Fixed-Shift Shifted Beatty von Mangoldt Theorems -/

/-- **Shifted Beatty von Mangoldt theorem (fixed shift $\gamma \in \mathbb{R}$)**: for any positive
irrational real number $\beta > 0$ of finite type and any fixed $\gamma \in \mathbb{R}$, there exist
$\kappa_1 > 0$ depending only on $\beta$ and $C > 0$ depending only on $\beta$ and $\gamma$ such
that for all $N \ge 2$ and all integers $1 \le q_1, q_2 \le N^{\kappa_1}$, $a_1 \in \mathbb{Z}$,
and $a_2 \le q_2$,
$$
  \left| \sum_{\substack{1 \le n \le N \\ \lfloor \beta n + \gamma \rfloor \equiv a_1 \pmod{q_1}}}
      \Lambda\bigl((q_2 \lfloor \beta n + \gamma \rfloor + a_2)_+\bigr)
    - \beta^{-1} \sum_{\substack{1 \le m \le \lfloor \beta N + \gamma \rfloor \\
        m \equiv a_1 \pmod{q_1}}} \Lambda(q_2 m + a_2) \right|
  \le C N^{1 - \kappa_1}.
$$ -/
theorem exists_kappa_sum_shiftedSeq_modEq_vonMangoldt_sub_le {β t : ℝ} (hβ : 0 < β)
    (ht : Real.IsIrrationalOfType β t) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ γ : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ N : ℝ, 2 ≤ N →
        ∀ (q₁ q₂ : ℕ) (a₁ : ℤ) (a₂ : ℕ),
          1 ≤ q₁ → (q₁ : ℝ) ≤ N ^ κ₁ →
          1 ≤ q₂ → (q₂ : ℝ) ≤ N ^ κ₁ →
          a₂ ≤ q₂ →
          |(∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
                ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)]),
              Λ (((q₂ : ℤ) * ⌊β * (n : ℝ) + γ⌋ + (a₂ : ℤ)).toNat)) -
            β⁻¹ * (∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
                (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]),
              Λ (q₂ * m + a₂))| ≤ C * N ^ (1 - κ₁) := by
  classical
  set κ₀ : ℝ := 1 / (30 * (t + 1))
  set κ : ℝ := κ₀ / 2
  have ht1 : 1 ≤ t := ht.one_le
  have hκ₀_pos : 0 < κ₀ := by dsimp [κ₀]; positivity
  have hκ₀_le : κ₀ ≤ 1 / 60 := by
    dsimp [κ₀]
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hκ_le : κ ≤ 1 / 120 := by dsimp [κ]; linarith
  have h1κ₀_pos : 0 < 1 - κ₀ := by linarith
  have h1κ_pos : 0 < 1 - κ := by linarith
  obtain ⟨C₀, hC₀_pos, hUnif⟩ := shiftedSeq_modEq_vonMangoldt_sub_le_uniform_at hβ ht
  refine ⟨κ, hκ_pos, fun γ ↦ ?_⟩
  set q₀ : ℤ := shiftQuot β γ 0
  set γ₀ : ℝ := shiftRem β γ 0
  have hγ₀_nn : 0 ≤ γ₀ := shiftRem_nonneg hβ γ 0
  have hγ₀_lt : γ₀ < β := shiftRem_lt hβ γ 0
  have hγ₀_eq : γ₀ = (q₀ : ℝ) * β + γ := by simp [γ₀, q₀, shiftRem_def]
  set N_cut : ℝ := max 4 (2 * |(q₀ : ℝ)| + 2 * |γ| / β + 4)
  have hN_cut4 : 4 ≤ N_cut := le_max_left _ _
  have hlog_cut_nn : 0 ≤ Real.log (N_cut * (β * N_cut + |γ| + 3) + 2) := by
    have h1 : 0 ≤ N_cut * (β * N_cut + |γ| + 3) := by positivity
    exact Real.log_nonneg (by linarith)
  set C_small : ℝ :=
    (N_cut + β⁻¹ * (β * N_cut + |γ| + 1)) * Real.log (N_cut * (β * N_cut + |γ| + 3) + 2) + 1
  have hC_small_pos : 0 < C_small := by
    have h1 : 0 ≤ N_cut + β⁻¹ * (β * N_cut + |γ| + 1) := by positivity
    have h2 : 0 ≤ (N_cut + β⁻¹ * (β * N_cut + |γ| + 1)) *
        Real.log (N_cut * (β * N_cut + |γ| + 3) + 2) := mul_nonneg h1 hlog_cut_nn
    dsimp [C_small]
    linarith
  set K_γ : ℝ := 3 * β + |γ| + 3
  have hlogK_pos : 0 < Real.log K_γ := Real.log_pos (by dsimp [K_γ]; linarith [abs_nonneg γ])
  set C_bd : ℝ := (2 * (q₀.natAbs : ℝ)) * (2 * (1 + Real.log K_γ)) * (1 + 1 / (1 - κ))
  set C : ℝ := max C_small (2 * C₀ + C_bd)
  refine ⟨C, lt_of_lt_of_le hC_small_pos (le_max_left _ _),
    fun N hN q₁ q₂ a₁ a₂ hq₁ hq₁_le hq₂ hq₂_le ha₂ ↦ ?_⟩
  have hN1 : 1 ≤ N := by linarith
  have hN_pos : 0 < N := by linarith
  have hN_pow_ge1 : 1 ≤ N ^ (1 - κ) := Real.one_le_rpow hN1 h1κ_pos.le
  rcases lt_or_ge N N_cut with hN_small | hN_large
  · have hq₂_le_cut : (q₂ : ℝ) ≤ N_cut :=
      hq₂_le.trans (((Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans_eq
        (Real.rpow_one N)).trans hN_small.le)
    have ha₂_le_cut : (a₂ : ℝ) ≤ N_cut := (Nat.cast_le.mpr ha₂).trans hq₂_le_cut
    have hLHS_le :
        (∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
              ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)]),
            Λ (((q₂ : ℤ) * ⌊β * (n : ℝ) + γ⌋ + (a₂ : ℤ)).toNat)) ≤
          N_cut * Real.log (N_cut * (β * N_cut + |γ| + 3) + 2) := by
      have hterm : ∀ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
            ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)]),
          Λ (((q₂ : ℤ) * ⌊β * (n : ℝ) + γ⌋ + (a₂ : ℤ)).toNat) ≤
            Real.log (N_cut * (β * N_cut + |γ| + 3) + 2) := by
        intro n hn
        have hn_le : (n : ℝ) ≤ N_cut :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).trans
            ((Nat.floor_le hN_pos.le).trans hN_small.le)
        set z : ℤ := (q₂ : ℤ) * ⌊β * (n : ℝ) + γ⌋ + (a₂ : ℤ)
        rcases le_or_gt z 0 with hz | hz
        · have hz0 : z.toNat = 0 := Int.toNat_of_nonpos hz
          rw [hz0, ArithmeticFunction.map_zero]
          exact hlog_cut_nn
        · have hz_nat : 1 ≤ z.toNat := by omega
          have hz_cast : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz.le
          have hfl_abs : |(⌊β * (n : ℝ) + γ⌋ : ℝ)| ≤ β * N_cut + |γ| + 1 := by
            have h1 : (⌊β * (n : ℝ) + γ⌋ : ℝ) ≤ β * (n : ℝ) + γ := Int.floor_le _
            have h2 : β * (n : ℝ) + γ - 1 < (⌊β * (n : ℝ) + γ⌋ : ℝ) := by
              linarith [Int.lt_floor_add_one (β * (n : ℝ) + γ)]
            rw [abs_le]
            have hγ_abs : -|γ| ≤ γ ∧ γ ≤ |γ| := abs_le.mp le_rfl
            have hβn : 0 ≤ β * (n : ℝ) ∧ β * (n : ℝ) ≤ β * N_cut :=
              ⟨by positivity, mul_le_mul_of_nonneg_left hn_le hβ.le⟩
            exact ⟨by linarith, by linarith⟩
          have hz_le : (z.toNat : ℝ) ≤ N_cut * (β * N_cut + |γ| + 3) + 2 := by
            rw [hz_cast]
            dsimp [z]
            push_cast
            have hmul_le : (q₂ : ℝ) * (⌊β * (n : ℝ) + γ⌋ : ℝ) ≤
                N_cut * (β * N_cut + |γ| + 1) := by
              calc (q₂ : ℝ) * (⌊β * (n : ℝ) + γ⌋ : ℝ)
                  ≤ (q₂ : ℝ) * |(⌊β * (n : ℝ) + γ⌋ : ℝ)| :=
                    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
                _ ≤ N_cut * (β * N_cut + |γ| + 1) :=
                    mul_le_mul hq₂_le_cut hfl_abs (abs_nonneg _) (by positivity)
            linarith
          exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr hz_nat) hz_le)
      have hcard_le :
          (((Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
              ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)])).card : ℝ) ≤ N_cut := by
        have h1 : ((Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
              ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)])).card ≤ ⌊N⌋₊ :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact (Nat.cast_le.mpr h1).trans ((Nat.floor_le hN_pos.le).trans hN_small.le)
      exact sum_le_mul_of_le _ _ hlog_cut_nn hcard_le hterm
    have hRHS_le :
        β⁻¹ * (∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
              (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]),
            Λ (q₂ * m + a₂)) ≤
          β⁻¹ * (β * N_cut + |γ| + 1) * Real.log (N_cut * (β * N_cut + |γ| + 3) + 2) := by
      have hterm : ∀ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
            (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]),
          Λ (q₂ * m + a₂) ≤ Real.log (N_cut * (β * N_cut + |γ| + 3) + 2) := by
        intro m hm
        have hm_le : (m : ℝ) ≤ β * N_cut + |γ| := by
          have h1 : (m : ℝ) ≤ (⌊β * N + γ⌋₊ : ℝ) :=
            Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
          rcases le_or_gt (β * N + γ) 0 with hneg | hpos_arg
          · have hfl0 : ⌊β * N + γ⌋₊ = 0 := Nat.floor_of_nonpos hneg
            rw [hfl0, Nat.cast_zero] at h1
            have : (0 : ℝ) ≤ β * N_cut + |γ| := by positivity
            linarith
          · have h2 := (Nat.floor_le hpos_arg.le)
            have hβN_le : β * N ≤ β * N_cut := mul_le_mul_of_nonneg_left hN_small.le hβ.le
            have hγ_le : γ ≤ |γ| := le_abs_self γ
            linarith
        have harg_le : ((q₂ * m + a₂ : ℕ) : ℝ) ≤ N_cut * (β * N_cut + |γ| + 3) + 2 := by
          push_cast
          have hmul : (q₂ : ℝ) * (m : ℝ) ≤ N_cut * (β * N_cut + |γ|) :=
            mul_le_mul hq₂_le_cut hm_le (Nat.cast_nonneg m) (by positivity)
          linarith
        rcases eq_or_ne (q₂ * m + a₂) 0 with h0 | hpos
        · rw [h0, ArithmeticFunction.map_zero]
          exact hlog_cut_nn
        · exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos)) harg_le)
      have hcard_le :
          (((Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
              (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)])).card : ℝ) ≤ β * N_cut + |γ| + 1 := by
        have h1 : ((Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
              (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)])).card ≤ ⌊β * N + γ⌋₊ :=
          (Finset.card_filter_le _ _).trans (by simp)
        rcases le_or_gt (β * N + γ) 0 with hneg | hpos_arg
        · have hfl0 : ⌊β * N + γ⌋₊ = 0 := Nat.floor_of_nonpos hneg
          rw [hfl0, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.filter_empty,
            Finset.card_empty, Nat.cast_zero]
          positivity
        · have h2 := (Nat.cast_le.mpr h1).trans (Nat.floor_le hpos_arg.le)
          have hβN_le : β * N ≤ β * N_cut := mul_le_mul_of_nonneg_left hN_small.le hβ.le
          have hγ_le : γ ≤ |γ| := le_abs_self γ
          linarith
      have hsum_le :
          (∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
              (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]), Λ (q₂ * m + a₂)) ≤
            (β * N_cut + |γ| + 1) * Real.log (N_cut * (β * N_cut + |γ| + 3) + 2) :=
        sum_le_mul_of_le _ _ hlog_cut_nn hcard_le hterm
      calc β⁻¹ * ∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
              (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]), Λ (q₂ * m + a₂)
          ≤ β⁻¹ * ((β * N_cut + |γ| + 1) * Real.log (N_cut * (β * N_cut + |γ| + 3) + 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = β⁻¹ * (β * N_cut + |γ| + 1) * Real.log (N_cut * (β * N_cut + |γ| + 3) + 2) := by ring
    have hLHS_nn :
        0 ≤ ∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
            ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)]),
            Λ (((q₂ : ℤ) * ⌊β * (n : ℝ) + γ⌋ + (a₂ : ℤ)).toNat) :=
      Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have hRHS_nn :
        0 ≤ β⁻¹ * ∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
            (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]), Λ (q₂ * m + a₂) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
    have habs_le :
        |∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
              ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)]),
            Λ (((q₂ : ℤ) * ⌊β * (n : ℝ) + γ⌋ + (a₂ : ℤ)).toNat) -
            β⁻¹ * ∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
              (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]), Λ (q₂ * m + a₂)| ≤ C_small := by
      rw [abs_le]
      dsimp [C_small]
      exact ⟨by linarith, by linarith⟩
    calc _ ≤ C_small := habs_le
      _ ≤ C_small * N ^ (1 - κ) := le_mul_of_one_le_right hC_small_pos.le hN_pow_ge1
      _ ≤ C * N ^ (1 - κ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hN4 : 4 ≤ N := hN_cut4.trans hN_large
    have hq₀_abs_bd : 2 * |(q₀ : ℝ)| + 4 ≤ N := by
      have h1 : 2 * |(q₀ : ℝ)| + 4 ≤ N_cut := by
        refine (le_trans ?_ (le_max_right 4 _))
        have : 0 ≤ 2 * |γ| / β := by positivity
        linarith
      exact h1.trans hN_large
    have hγ_bd : 2 * |γ| / β ≤ N := by
      have h1 : 2 * |γ| / β ≤ N_cut := by
        refine (le_trans ?_ (le_max_right 4 _))
        have : 0 ≤ 2 * |(q₀ : ℝ)| := by positivity
        linarith
      exact h1.trans hN_large
    have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg hN1
    have hlogKγ_nn : 0 ≤ 2 * (1 + Real.log K_γ) * (1 + Real.log N) :=
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith [hlogK_pos]))
        (by linarith [hlogN_nn])
    set N' : ℝ := N - (q₀ : ℝ)
    have hq₀_le_abs : (q₀ : ℝ) ≤ |(q₀ : ℝ)| := le_abs_self _
    have hq₀_ge_neg : -|(q₀ : ℝ)| ≤ (q₀ : ℝ) := neg_abs_le _
    have hN'_lo : N / 2 ≤ N' := by dsimp [N']; linarith
    have hN'_ge2 : 2 ≤ N' := by linarith
    have hN'_hi : N' ≤ 2 * N := by dsimp [N']; linarith
    have hN_sq_le : N ≤ (N / 2) ^ 2 := by
      have hsq : 0 ≤ N * (N - 4) := mul_nonneg hN_pos.le (by linarith)
      linarith
    have hN_κ_le_N' : N ^ κ ≤ N' ^ κ₀ := by
      have h1 : N ^ κ ≤ ((N / 2) ^ 2) ^ κ :=
        Real.rpow_le_rpow hN_pos.le hN_sq_le hκ_pos.le
      have h2 : ((N / 2) ^ 2) ^ κ = (N / 2) ^ κ₀ := by
        rw [← Real.rpow_natCast (N / 2) 2, ← Real.rpow_mul (by positivity)]
        congr 1
        dsimp [κ]
        ring
      have h3 : (N / 2) ^ κ₀ ≤ N' ^ κ₀ :=
        Real.rpow_le_rpow (by positivity) hN'_lo hκ₀_pos.le
      exact h1.trans (h2.symm ▸ h3)
    have hq₁' : (q₁ : ℝ) ≤ N' ^ κ₀ := hq₁_le.trans hN_κ_le_N'
    have hq₂' : (q₂ : ℝ) ≤ N' ^ κ₀ := hq₂_le.trans hN_κ_le_N'
    have hUnif_N' := hUnif γ₀ hγ₀_nn hγ₀_lt N' hN'_ge2 q₁ q₂ a₁ a₂ hq₁ hq₁' hq₂ hq₂' ha₂
    have hβN'_eq : β * N' + γ₀ = β * N + γ := by
      dsimp [N']
      rw [hγ₀_eq]
      ring
    rw [hβN'_eq] at hUnif_N'
    have hN'_pow_le : N' ^ (1 - κ₀) ≤ 2 * N ^ (1 - κ) := by
      have h1 : N' ^ (1 - κ₀) ≤ (2 * N) ^ (1 - κ₀) :=
        Real.rpow_le_rpow (by linarith) hN'_hi h1κ₀_pos.le
      have h2 : (2 * N) ^ (1 - κ₀) = (2 : ℝ) ^ (1 - κ₀) * N ^ (1 - κ₀) :=
        Real.mul_rpow (by norm_num) hN_pos.le
      have h2_le : (2 : ℝ) ^ (1 - κ₀) ≤ 2 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two
          (by linarith : 1 - κ₀ ≤ (1 : ℝ))
      have hN_le : N ^ (1 - κ₀) ≤ N ^ (1 - κ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp [κ]; linarith)
      calc N' ^ (1 - κ₀) ≤ (2 : ℝ) ^ (1 - κ₀) * N ^ (1 - κ₀) := h1.trans_eq h2
        _ ≤ 2 * N ^ (1 - κ) := mul_le_mul h2_le hN_le (by positivity) (by norm_num)
    let f : ℕ → ℝ := fun n ↦
      if ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)] then
        Λ (((q₂ : ℤ) * ⌊β * (n : ℝ) + γ⌋ + (a₂ : ℤ)).toNat)
      else 0
    let g : ℕ → ℝ := fun k ↦
      if ⌊β * (k : ℝ) + γ₀⌋ ≡ a₁ [ZMOD (q₁ : ℤ)] then
        Λ (q₂ * ⌊β * (k : ℝ) + γ₀⌋₊ + a₂)
      else 0
    have hLHS_f :
        (∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
              ⌊β * (n : ℝ) + γ⌋ ≡ a₁ [ZMOD (q₁ : ℤ)]),
            Λ (((q₂ : ℤ) * ⌊β * (n : ℝ) + γ⌋ + (a₂ : ℤ)).toNat)) =
          ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, f n := by
      rw [Finset.sum_filter]
    have hLHS_g :
        (∑ k ∈ (Finset.Icc 1 ⌊N'⌋₊).filter (fun k : ℕ ↦
              ⌊β * (k : ℝ) + γ₀⌋ ≡ a₁ [ZMOD (q₁ : ℤ)]),
            Λ (q₂ * ⌊β * (k : ℝ) + γ₀⌋₊ + a₂)) =
          ∑ k ∈ Finset.Icc 1 ⌊N'⌋₊, g k := by
      rw [Finset.sum_filter]
    have hfl_N'_Z : (⌊N'⌋₊ : ℤ) = (⌊N⌋₊ : ℤ) - q₀ := by
      have h1 : (⌊N'⌋₊ : ℤ) = ⌊N'⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))
      have h2 : (⌊N⌋₊ : ℤ) = ⌊N⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hN_pos.le)
      rw [h1, h2]
      dsimp [N']
      exact Int.floor_sub_intCast N q₀
    let A_main := (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦ 1 ≤ (n : ℤ) - q₀)
    let A_bd := (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦ ¬ 1 ≤ (n : ℤ) - q₀)
    let B_main := (Finset.Icc 1 ⌊N'⌋₊).filter (fun k : ℕ ↦ 1 ≤ (k : ℤ) + q₀)
    let B_bd := (Finset.Icc 1 ⌊N'⌋₊).filter (fun k : ℕ ↦ ¬ 1 ≤ (k : ℤ) + q₀)
    have hmain_eq : ∑ n ∈ A_main, f n = ∑ k ∈ B_main, g k := by
      refine Finset.sum_bij (fun n _ ↦ ((n : ℤ) - q₀).toNat) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hn_Icc, hn_pos_shift⟩ := Finset.mem_filter.mp hn
        rw [Finset.mem_Icc] at hn_Icc
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hcast : (((((n : ℤ) - q₀).toNat) : ℕ) : ℤ) = (n : ℤ) - q₀ :=
          Int.toNat_of_nonneg (by omega)
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        have hleZ : (((((n : ℤ) - q₀).toNat) : ℕ) : ℤ) ≤ (⌊N'⌋₊ : ℤ) := by
          rw [hcast, hfl_N'_Z]
          exact_mod_cast (by omega : (n : ℤ) - q₀ ≤ (⌊N⌋₊ : ℤ) - q₀)
        exact_mod_cast hleZ
      · intro n₁ hn₁ n₂ hn₂ heq
        have h1 : 1 ≤ (n₁ : ℤ) - q₀ := (Finset.mem_filter.mp hn₁).2
        have h2 : 1 ≤ (n₂ : ℤ) - q₀ := (Finset.mem_filter.mp hn₂).2
        have heqZ : ((((n₁ : ℤ) - q₀).toNat : ℕ) : ℤ) = ((((n₂ : ℤ) - q₀).toNat : ℕ) : ℤ) := by
          exact_mod_cast heq
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at heqZ
        omega
      · intro k hk
        obtain ⟨hk_Icc, hk_pos_shift⟩ := Finset.mem_filter.mp hk
        rw [Finset.mem_Icc] at hk_Icc
        set n : ℕ := ((k : ℤ) + q₀).toNat
        have hn_cast : (n : ℤ) = (k : ℤ) + q₀ := Int.toNat_of_nonneg (by omega)
        have hn_le_fl : n ≤ ⌊N⌋₊ := by
          have hleZ : (n : ℤ) ≤ (⌊N⌋₊ : ℤ) := by
            have hk_le : (k : ℤ) ≤ (⌊N'⌋₊ : ℤ) := by exact_mod_cast hk_Icc.2
            rw [hfl_N'_Z] at hk_le
            omega
          exact_mod_cast hleZ
        refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn_le_fl⟩, by omega⟩, ?_⟩
        have hsub : (n : ℤ) - q₀ = (k : ℤ) := by omega
        rw [hsub, Int.toNat_natCast]
      · intro n hn
        have hpos_shift : 1 ≤ (n : ℤ) - q₀ := (Finset.mem_filter.mp hn).2
        set k : ℕ := ((n : ℤ) - q₀).toNat
        have hk_cast : (k : ℤ) = (n : ℤ) - q₀ := Int.toNat_of_nonneg (by omega)
        have harg_eq : β * (k : ℝ) + γ₀ = β * (n : ℝ) + γ := by
          have hkR : (k : ℝ) = (n : ℝ) - (q₀ : ℝ) := by exact_mod_cast hk_cast
          rw [hkR, hγ₀_eq]
          ring
        have harg_nn : 0 ≤ β * (k : ℝ) + γ₀ := by positivity
        have hfl_eq : ⌊β * (n : ℝ) + γ⌋ = ⌊β * (k : ℝ) + γ₀⌋ := by rw [harg_eq]
        have hfl_nat_eq : (⌊β * (k : ℝ) + γ₀⌋₊ : ℤ) = ⌊β * (k : ℝ) + γ₀⌋ :=
          Int.toNat_of_nonneg (Int.floor_nonneg.mpr harg_nn)
        dsimp [f, g]
        rw [hfl_eq]
        by_cases hmod : ⌊β * (k : ℝ) + γ₀⌋ ≡ a₁ [ZMOD (q₁ : ℤ)]
        · simp only [hmod, ↓reduceIte]
          congr 2
          rw [← hfl_nat_eq]
          norm_cast
        · simp only [hmod, ↓reduceIte]
    have hA_bd_card : A_bd.card ≤ q₀.natAbs := by
      have hsub : A_bd ⊆ Finset.Icc 1 q₀.natAbs := fun n hn ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        rw [Finset.mem_Icc]
        exact ⟨hn.1.1, by omega⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hB_bd_card : B_bd.card ≤ q₀.natAbs := by
      have hsub : B_bd ⊆ Finset.Icc 1 q₀.natAbs := fun k hk ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        rw [Finset.mem_Icc]
        exact ⟨hk.1.1, by omega⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hq₂_le_N : (q₂ : ℝ) ≤ N :=
      hq₂_le.trans ((Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans_eq (Real.rpow_one N))
    have ha₂_le_N : (a₂ : ℝ) ≤ N := (Nat.cast_le.mpr ha₂).trans hq₂_le_N
    have hA_bd_term : ∀ n ∈ A_bd, f n ≤ 2 * (1 + Real.log K_γ) * (1 + Real.log N) := by
      intro n hn
      dsimp [f]
      split_ifs
      · have hn_le : (n : ℝ) ≤ N :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).trans
            (Nat.floor_le hN_pos.le)
        set z : ℤ := (q₂ : ℤ) * ⌊β * (n : ℝ) + γ⌋ + (a₂ : ℤ)
        rcases le_or_gt z 0 with hz | hz
        · rw [Int.toNat_of_nonpos hz, ArithmeticFunction.map_zero]
          exact hlogKγ_nn
        · have hz_nat : 1 ≤ z.toNat := by omega
          have hz_cast : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz.le
          have hfl_abs : |(⌊β * (n : ℝ) + γ⌋ : ℝ)| ≤ β * N + |γ| + 1 := by
            have h1 : (⌊β * (n : ℝ) + γ⌋ : ℝ) ≤ β * (n : ℝ) + γ := Int.floor_le _
            have h2 : β * (n : ℝ) + γ - 1 < (⌊β * (n : ℝ) + γ⌋ : ℝ) := by
              linarith [Int.lt_floor_add_one (β * (n : ℝ) + γ)]
            have hγ_abs : -|γ| ≤ γ ∧ γ ≤ |γ| := abs_le.mp le_rfl
            have hβn : 0 ≤ β * (n : ℝ) ∧ β * (n : ℝ) ≤ β * N :=
              ⟨by positivity, mul_le_mul_of_nonneg_left hn_le hβ.le⟩
            rw [abs_le]
            exact ⟨by linarith, by linarith⟩
          have hz_le : (z.toNat : ℝ) ≤ K_γ * N ^ 2 := by
            rw [hz_cast]
            dsimp [z]
            push_cast
            have hmul_le : (q₂ : ℝ) * (⌊β * (n : ℝ) + γ⌋ : ℝ) ≤ N * (β * N + |γ| + 1) := by
              calc (q₂ : ℝ) * (⌊β * (n : ℝ) + γ⌋ : ℝ)
                  ≤ (q₂ : ℝ) * |(⌊β * (n : ℝ) + γ⌋ : ℝ)| :=
                    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
                _ ≤ N * (β * N + |γ| + 1) :=
                    mul_le_mul hq₂_le_N hfl_abs (abs_nonneg _) hN_pos.le
            have hK_bd : β * N + |γ| + 2 ≤ K_γ * N := by
              have hγN : |γ| ≤ |γ| * N := le_mul_of_one_le_right (abs_nonneg γ) hN1
              have hβN_nn : 0 ≤ β * N := by positivity
              have hN_add : K_γ * N = 3 * (β * N) + |γ| * N + 3 * N := by dsimp [K_γ]; ring
              linarith
            calc (q₂ : ℝ) * (⌊β * (n : ℝ) + γ⌋ : ℝ) + (a₂ : ℝ)
                ≤ N * (β * N + |γ| + 1) + N := by linarith
              _ = N * (β * N + |γ| + 2) := by ring
              _ ≤ N * (K_γ * N) := mul_le_mul_of_nonneg_left hK_bd hN_pos.le
              _ = K_γ * N ^ 2 := by ring
          refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
          have h1 := Real.log_le_log (Nat.cast_pos.mpr hz_nat) hz_le
          rw [Real.log_mul (by dsimp [K_γ]; positivity) (by positivity),
            Real.log_pow, Nat.cast_ofNat] at h1
          have hprod : 0 ≤ Real.log K_γ * Real.log N := mul_nonneg hlogK_pos.le hlogN_nn
          linarith [h1, hlogK_pos, hlogN_nn, hprod]
      · exact hlogKγ_nn
    have hB_bd_term : ∀ k ∈ B_bd, g k ≤ 2 * (1 + Real.log K_γ) * (1 + Real.log N) := by
      intro k hk
      dsimp [g]
      split_ifs
      · have hk_le : (k : ℝ) ≤ 2 * N :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2).trans
            ((Nat.floor_le (by linarith)).trans hN'_hi)
        have hfl_le : (⌊β * (k : ℝ) + γ₀⌋₊ : ℝ) ≤ 2 * β * N + β := by
          have hβk : β * (k : ℝ) ≤ β * (2 * N) := mul_le_mul_of_nonneg_left hk_le hβ.le
          exact (Nat.floor_le (by positivity)).trans (by linarith [hγ₀_lt])
        have harg_le : ((q₂ * ⌊β * (k : ℝ) + γ₀⌋₊ + a₂ : ℕ) : ℝ) ≤ K_γ * N ^ 2 := by
          push_cast
          have hmul : (q₂ : ℝ) * (⌊β * (k : ℝ) + γ₀⌋₊ : ℝ) ≤ N * (2 * β * N + β) :=
            mul_le_mul hq₂_le_N hfl_le (Nat.cast_nonneg _) hN_pos.le
          have hK_bd : 2 * β * N + β + 1 ≤ K_γ * N := by
            have hβN : β ≤ β * N := le_mul_of_one_le_right hβ.le hN1
            have hγN_nn : 0 ≤ |γ| * N := by positivity
            have hN_add : K_γ * N = 3 * (β * N) + |γ| * N + 3 * N := by dsimp [K_γ]; ring
            linarith
          calc (q₂ : ℝ) * (⌊β * (k : ℝ) + γ₀⌋₊ : ℝ) + (a₂ : ℝ)
              ≤ N * (2 * β * N + β) + N := by linarith
            _ = N * (2 * β * N + β + 1) := by ring
            _ ≤ N * (K_γ * N) := mul_le_mul_of_nonneg_left hK_bd hN_pos.le
            _ = K_γ * N ^ 2 := by ring
        rcases eq_or_ne (q₂ * ⌊β * (k : ℝ) + γ₀⌋₊ + a₂) 0 with h0 | hpos
        · rw [h0, ArithmeticFunction.map_zero]
          exact hlogKγ_nn
        · refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
          have h1 := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos)) harg_le
          rw [Real.log_mul (by dsimp [K_γ]; positivity) (by positivity),
            Real.log_pow, Nat.cast_ofNat] at h1
          have hprod : 0 ≤ Real.log K_γ * Real.log N := mul_nonneg hlogK_pos.le hlogN_nn
          linarith [h1, hlogK_pos, hlogN_nn, hprod]
      · exact hlogKγ_nn
    have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ by
      dsimp [f]; split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
    have hg_nn : ∀ k, 0 ≤ g k := fun k ↦ by
      dsimp [g]; split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
    have hA_split : ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, f n = ∑ n ∈ A_main, f n + ∑ n ∈ A_bd, f n :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hB_split : ∑ k ∈ Finset.Icc 1 ⌊N'⌋₊, g k = ∑ k ∈ B_main, g k + ∑ k ∈ B_bd, g k :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hdiff_fg :
        |∑ n ∈ Finset.Icc 1 ⌊N⌋₊, f n - ∑ k ∈ Finset.Icc 1 ⌊N'⌋₊, g k| ≤
          (2 * (q₀.natAbs : ℝ)) * (2 * (1 + Real.log K_γ)) * (1 + Real.log N) := by
      rw [hA_split, hB_split, hmain_eq]
      have heq_sub :
          (∑ k ∈ B_main, g k + ∑ n ∈ A_bd, f n) - (∑ k ∈ B_main, g k + ∑ k ∈ B_bd, g k) =
            ∑ n ∈ A_bd, f n - ∑ k ∈ B_bd, g k := by ring
      rw [heq_sub]
      have hA_bd_sum : ∑ n ∈ A_bd, f n ≤
          (q₀.natAbs : ℝ) * (2 * (1 + Real.log K_γ) * (1 + Real.log N)) :=
        sum_le_mul_of_le _ _ hlogKγ_nn (Nat.cast_le.mpr hA_bd_card) hA_bd_term
      have hB_bd_sum : ∑ k ∈ B_bd, g k ≤
          (q₀.natAbs : ℝ) * (2 * (1 + Real.log K_γ) * (1 + Real.log N)) :=
        sum_le_mul_of_le _ _ hlogKγ_nn (Nat.cast_le.mpr hB_bd_card) hB_bd_term
      have hA_nn : 0 ≤ ∑ n ∈ A_bd, f n := Finset.sum_nonneg fun _ _ ↦ hf_nn _
      have hB_nn : 0 ≤ ∑ k ∈ B_bd, g k := Finset.sum_nonneg fun _ _ ↦ hg_nn _
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hlog_pow : 1 + Real.log N ≤ (1 + 1 / (1 - κ)) * N ^ (1 - κ) :=
      one_add_log_le_rpow hN1 h1κ_pos
    have hbd_pow :
        (2 * (q₀.natAbs : ℝ)) * (2 * (1 + Real.log K_γ)) * (1 + Real.log N) ≤
          C_bd * N ^ (1 - κ) := by
      dsimp [C_bd]
      calc (2 * (q₀.natAbs : ℝ)) * (2 * (1 + Real.log K_γ)) * (1 + Real.log N)
          ≤ (2 * (q₀.natAbs : ℝ)) * (2 * (1 + Real.log K_γ)) * ((1 + 1 / (1 - κ)) * N ^ (1 - κ)) :=
            mul_le_mul_of_nonneg_left hlog_pow
              (mul_nonneg (by positivity)
                (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith [hlogK_pos])))
        _ = (2 * (q₀.natAbs : ℝ)) * (2 * (1 + Real.log K_γ)) * (1 + 1 / (1 - κ)) * N ^ (1 - κ) := by
            ring
    rw [hLHS_f]
    rw [hLHS_g] at hUnif_N'
    calc |∑ n ∈ Finset.Icc 1 ⌊N⌋₊, f n -
            β⁻¹ * ∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
              (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]), Λ (q₂ * m + a₂)|
        = |(∑ n ∈ Finset.Icc 1 ⌊N⌋₊, f n - ∑ k ∈ Finset.Icc 1 ⌊N'⌋₊, g k) +
            (∑ k ∈ Finset.Icc 1 ⌊N'⌋₊, g k -
              β⁻¹ * ∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
                (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]), Λ (q₂ * m + a₂))| := by ring_nf
      _ ≤ |∑ n ∈ Finset.Icc 1 ⌊N⌋₊, f n - ∑ k ∈ Finset.Icc 1 ⌊N'⌋₊, g k| +
            |∑ k ∈ Finset.Icc 1 ⌊N'⌋₊, g k -
              β⁻¹ * ∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
                (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]), Λ (q₂ * m + a₂)| := abs_add_le _ _
      _ ≤ C_bd * N ^ (1 - κ) + C₀ * (2 * N ^ (1 - κ)) :=
          add_le_add (hdiff_fg.trans hbd_pow)
            (hUnif_N'.trans (mul_le_mul_of_nonneg_left hN'_pow_le hC₀_pos.le))
      _ = (2 * C₀ + C_bd) * N ^ (1 - κ) := by ring
      _ ≤ C * N ^ (1 - κ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Linear-form Beatty von Mangoldt theorem**: for any positive irrational real number $\beta > 0$
of finite type and any fixed $\gamma \in \mathbb{R}$, there exist $\kappa > 0$ depending only on
$\beta$ and $C > 0$ depending only on $\beta$ and $\gamma$ such that for all $N \ge 2$ and all
$1 \le q \le N^\kappa$ and $a \le q$,
$$
  \left| \sum_{1 \le n \le N} \Lambda\bigl((q \lfloor \beta n + \gamma \rfloor + a)_+\bigr)
    - \beta^{-1} \sum_{1 \le m \le \lfloor \beta N + \gamma \rfloor} \Lambda(q m + a) \right|
  \le C N^{1 - \kappa}.
$$ -/
theorem exists_kappa_sum_shiftedSeq_linear_vonMangoldt_sub_le {β t : ℝ} (hβ : 0 < β)
    (ht : Real.IsIrrationalOfType β t) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ γ : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ N : ℝ, 2 ≤ N →
        ∀ (q a : ℕ), 1 ≤ q → (q : ℝ) ≤ N ^ κ → a ≤ q →
          |(∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
              Λ (((q : ℤ) * ⌊β * (n : ℝ) + γ⌋ + (a : ℤ)).toNat)) -
            β⁻¹ * (∑ m ∈ Finset.Icc 1 ⌊β * N + γ⌋₊, Λ (q * m + a))| ≤
            C * N ^ (1 - κ) := by
  obtain ⟨κ, hκ_pos, hγ⟩ := exists_kappa_sum_shiftedSeq_modEq_vonMangoldt_sub_le hβ ht
  refine ⟨κ, hκ_pos, fun γ ↦ ?_⟩
  obtain ⟨C, hC_pos, h⟩ := hγ γ
  refine ⟨C, hC_pos, fun N hN q a hq hq_le ha ↦ ?_⟩
  have h1 : ((1 : ℕ) : ℝ) ≤ N ^ κ := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by linarith) hκ_pos.le
  have hspec := h N hN 1 q 0 a le_rfl h1 hq hq_le ha
  simpa [Int.modEq_one] using hspec

/-- **Progression-only Beatty von Mangoldt theorem**: for any positive irrational real number
$\beta > 0$ of finite type and any fixed $\gamma \in \mathbb{R}$, there exist $\kappa > 0$ depending
only on $\beta$ and $C > 0$ depending only on $\beta$ and $\gamma$ such that for all $N \ge 2$ and
all $1 \le q \le N^\kappa$ and $a \in \mathbb{Z}$,
$$
  \left| \sum_{\substack{1 \le n \le N \\ \lfloor \beta n + \gamma \rfloor \equiv a \pmod{q}}}
      \Lambda\bigl(\lfloor \beta n + \gamma \rfloor_+\bigr)
    - \beta^{-1} \sum_{\substack{1 \le m \le \lfloor \beta N + \gamma \rfloor \\
        m \equiv a \pmod{q}}} \Lambda(m) \right| \le C N^{1 - \kappa}.
$$ -/
theorem exists_kappa_sum_shiftedSeq_modEq_self_vonMangoldt_sub_le {β t : ℝ} (hβ : 0 < β)
    (ht : Real.IsIrrationalOfType β t) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ γ : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ N : ℝ, 2 ≤ N →
        ∀ (q : ℕ) (a : ℤ), 1 ≤ q → (q : ℝ) ≤ N ^ κ →
          |(∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦
                ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (q : ℤ)]),
              Λ (⌊β * (n : ℝ) + γ⌋₊)) -
            β⁻¹ * (∑ m ∈ (Finset.Icc 1 ⌊β * N + γ⌋₊).filter (fun m : ℕ ↦
                (m : ℤ) ≡ a [ZMOD (q : ℤ)]),
              Λ m)| ≤ C * N ^ (1 - κ) := by
  obtain ⟨κ, hκ_pos, hγ⟩ := exists_kappa_sum_shiftedSeq_modEq_vonMangoldt_sub_le hβ ht
  refine ⟨κ, hκ_pos, fun γ ↦ ?_⟩
  obtain ⟨C, hC_pos, h⟩ := hγ γ
  refine ⟨C, hC_pos, fun N hN q a hq hq_le ↦ ?_⟩
  have h1 : ((1 : ℕ) : ℝ) ≤ N ^ κ := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by linarith) hκ_pos.le
  have hspec := h N hN q 1 a 0 hq hq_le le_rfl h1 (Nat.zero_le 1)
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero] at hspec
  have hcongr_lhs :
      (∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦ ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (q : ℤ)]),
          Λ (⌊β * (n : ℝ) + γ⌋.toNat)) =
        ∑ n ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun n : ℕ ↦ ⌊β * (n : ℝ) + γ⌋ ≡ a [ZMOD (q : ℤ)]),
          Λ (⌊β * (n : ℝ) + γ⌋₊) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [floor_toNat_eq_natFloor]
  rwa [hcongr_lhs] at hspec

end Beatty

end Papers.arxiv_2204_12287
