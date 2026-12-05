module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Bhowmick, Oliver Roche-Newton,
   "Counting arcs in $\mathbb F_q^2$", arXiv:2209.03064, https://arxiv.org/abs/2209.03064.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03064.Containers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds on the Number of Planar Arcs and Large $k$-Arcs

This module formalizes Theorems 1.1, 1.2, 4.1, and 4.2 of *Counting arcs in $\mathbb F_q^2$*
(`arXiv:2209.03064`):

1. **Total number of arcs (`card_arcs_le`, `card_arcs_le_two_delta`, `card_arcs_le_one_add`,
   Theorem 1.1 /  and Theorem 4.1)**:
   For every `δ > 0` and all sufficiently large finite fields `F` of order `q`, the family `arcs F`
   of all arcs in `F × F` satisfies `#(arcs F) ≤ 2 ^ (q + 2 * q ^ (4 / 5 + δ))` (and hence
   `#(arcs F) ≤ 2 ^ ((1 + ε) * q)` for every `ε > 0` and sufficiently large `q`).
2. **Number of large $k$-arcs (`card_arcsCard_le_choose_two_gamma`,
   `card_arcsCard_le_choose_one_add`, Theorem 4.2 /  and Theorem 1.2 /
   )**:
   For every `δ > 0`, all sufficiently large finite fields `F` of order `q`, and every `k = q ^ t`
   with `2 / 3 + 2 * δ < t ≤ 1`, letting `γ = q ^ (2 / 5 - 3 * t / 5 + δ)`, we have
   `#(arcsCard F k) ≤ (⌊(1 + 2 * γ) * q⌋₊).choose k` (and hence
   `#(arcsCard F k) ≤ (⌊(1 + ε) * q⌋₊).choose k` for every `ε > 0` and sufficiently large `q`).

## Main declarations

- `Papers.arxiv_2209_03064.card_arcs_le`
- `Papers.arxiv_2209_03064.card_arcs_le_two_delta`
- `Papers.arxiv_2209_03064.card_arcs_le_one_add`
- `Papers.arxiv_2209_03064.card_arcsCard_le_choose_two_gamma`
- `Papers.arxiv_2209_03064.card_arcsCard_le_choose_one_add`
-/

public section

namespace Papers.arxiv_2209_03064

open Finset

section Helpers

private lemma exists_nat_const_le_rpow {C α : ℝ} (hα : 0 < α) :
    ∃ q₀ : ℕ, 2 ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q → C ≤ (q : ℝ) ^ α := by
  let M : ℝ := max 1 C
  refine ⟨⌈M ^ (1 / α)⌉₊ + 2, by omega, fun q hq ↦ ?_⟩
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hceil : M ^ (1 / α) ≤ (q : ℝ) := by
    have hc : (⌈M ^ (1 / α)⌉₊ : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (by omega : ⌈M ^ (1 / α)⌉₊ ≤ q)
    exact (Nat.le_ceil _).trans hc
  have hr := Real.rpow_le_rpow (by positivity) hceil hα.le
  rw [← Real.rpow_mul (by positivity),
    show 1 / α * α = 1 by field_simp [hα.ne'], Real.rpow_one] at hr
  exact (le_max_right 1 C).trans hr

private lemma rpow_two_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (2 : ℝ) ^ x ≤ 1 + 2 * x := by
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2)]
  have h1 : 1 - (1 + 2 * x)⁻¹ ≤ Real.log (1 + 2 * x) :=
    Real.one_sub_inv_le_log_of_pos (by linarith)
  have h2 : x ≤ 1 - (1 + 2 * x)⁻¹ := by
    have hpos : 0 < 1 + 2 * x := by linarith
    refine le_of_mul_le_mul_right ?_ hpos
    rw [sub_mul, inv_mul_cancel₀ hpos.ne']
    nlinarith
  have h3 : x * Real.log 2 ≤ Real.log (1 + 2 * x) :=
    (mul_le_mul_of_nonneg_left hlog2 hx0).trans (by linarith)
  calc (2 : ℝ) ^ x = Real.exp (Real.log 2 * x) := Real.rpow_def_of_pos (by positivity) x
    _ ≤ Real.exp (Real.log (1 + 2 * x)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 + 2 * x := Real.exp_log (by linarith)

private lemma pow_choose_le_choose {A B : ℕ} (hAB : A ≤ B) (hA_pos : 0 < A)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ ((B : ℝ) - (A : ℝ)) / (A : ℝ)) :
    ∀ k : ℕ, k ≤ A → (1 + r) ^ k * (A.choose k : ℝ) ≤ (B.choose k : ℝ)
  | 0, _ => by simp
  | k + 1, hk => by
    have hkA : k ≤ A := Nat.le_of_succ_le hk
    have hIH := pow_choose_le_choose hAB hA_pos hr0 hr k hkA
    have hA_sub_pos : (0 : ℝ) < (A : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (A : ℝ) := by exact_mod_cast hk
      linarith
    have hA_sub_le : (A : ℝ) - (k : ℝ) ≤ (A : ℝ) := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hAB_real : (A : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hAB
    have hstep : 1 + r ≤ ((B : ℝ) - (k : ℝ)) / ((A : ℝ) - (k : ℝ)) := by
      have hdiv : ((B : ℝ) - (A : ℝ)) / (A : ℝ) ≤
          ((B : ℝ) - (A : ℝ)) / ((A : ℝ) - (k : ℝ)) :=
        div_le_div_of_nonneg_left (by linarith) hA_sub_pos hA_sub_le
      have hsplit : ((B : ℝ) - (k : ℝ)) / ((A : ℝ) - (k : ℝ)) =
          1 + ((B : ℝ) - (A : ℝ)) / ((A : ℝ) - (k : ℝ)) := by
        field_simp [hA_sub_pos.ne']
        ring
      linarith
    have hmul_step : (1 + r) * ((A : ℝ) - (k : ℝ)) ≤ (B : ℝ) - (k : ℝ) :=
      (le_div_iff₀ hA_sub_pos).mp hstep
    have hA_rec : (A.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        (A.choose k : ℝ) * ((A : ℝ) - (k : ℝ)) := by
      have hnat := Nat.choose_succ_right_eq A k
      have hcast : ((A.choose (k + 1) * (k + 1) : ℕ) : ℝ) =
          ((A.choose k * (A - k) : ℕ) : ℝ) := congrArg Nat.cast hnat
      push_cast [Nat.cast_sub hkA] at hcast
      exact hcast
    have hB_rec : (B.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        (B.choose k : ℝ) * ((B : ℝ) - (k : ℝ)) := by
      have hnat := Nat.choose_succ_right_eq B k
      have hcast : ((B.choose (k + 1) * (k + 1) : ℕ) : ℝ) =
          ((B.choose k * (B - k) : ℕ) : ℝ) := congrArg Nat.cast hnat
      push_cast [Nat.cast_sub (hkA.trans hAB)] at hcast
      exact hcast
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine le_of_mul_le_mul_right ?_ hk1_pos
    calc (1 + r) ^ (k + 1) * (A.choose (k + 1) : ℝ) * ((k : ℝ) + 1)
        = (1 + r) ^ k * ((1 + r) * ((A.choose (k + 1) : ℝ) * ((k : ℝ) + 1))) := by
            rw [pow_succ]; ring
      _ = ((1 + r) ^ k * (A.choose k : ℝ)) * ((1 + r) * ((A : ℝ) - (k : ℝ))) := by
            rw [hA_rec]; ring
      _ ≤ (B.choose k : ℝ) * ((B : ℝ) - (k : ℝ)) :=
            mul_le_mul hIH hmul_step (by positivity) (by positivity)
      _ = (B.choose (k + 1) : ℝ) * ((k : ℝ) + 1) := hB_rec.symm

end Helpers

section TotalArcCount

/-- **Total number of planar arcs**: for every `δ > 0` and all
sufficiently large finite fields `F` of order `q`, the family `arcs F` of all arcs in `F × F`
satisfies `#(arcs F) ≤ 2 ^ (q + 2 * q ^ (4 / 5 + δ))`. -/
theorem card_arcs_le.{u} {δ : ℝ} (hδ : 0 < δ) :
    ∃ q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      q₀ ≤ Fintype.card F →
      (#(arcs F) : ℝ) ≤
        (2 : ℝ) ^ ((Fintype.card F : ℝ) + 2 * (Fintype.card F : ℝ) ^ ((4 : ℝ) / 5 + δ)) := by
  let δ₁ : ℝ := min (δ / 2) (1 / 12)
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
  have hδ₁_half : δ₁ ≤ δ / 2 := min_le_left _ _
  have hδ₁_twelfth : δ₁ ≤ 1 / 12 := min_le_right _ _
  obtain ⟨c, hc, hcont2⟩ := exists_second_arc_containers.{u}
  obtain ⟨q₁, hq₁⟩ := hcont2 hδ₁_pos
  obtain ⟨q₂, _, hq₂⟩ := exists_nat_const_le_rpow (C := c) (α := 11 / 40) (by positivity)
  refine ⟨max (max q₁ q₂) 8, fun F _ _ _ hq ↦ ?_⟩
  have hq8 : 8 ≤ Fintype.card F := le_trans (le_max_right _ _) hq
  have hq_ge8 : (8 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq8
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by linarith
  let γ : ℝ := (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 5 + 6 * δ₁ / 5)
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hq_pos _
  have hγ_hi : γ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hq_gt1.le (by linarith)
  have hγ_lo : c * (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2 + 3 * δ₁ / 2) ≤ γ := by
    have hq1140 : c ≤ (Fintype.card F : ℝ) ^ ((11 : ℝ) / 40) :=
      hq₂ (Fintype.card F) ((le_max_right _ _).trans ((le_max_left _ _).trans hq))
    calc c * (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2 + 3 * δ₁ / 2)
        ≤ (Fintype.card F : ℝ) ^ ((11 : ℝ) / 40) *
            (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2 + 3 * δ₁ / 2) :=
          mul_le_mul_of_nonneg_right hq1140 (by positivity)
      _ = (Fintype.card F : ℝ) ^ (-(9 : ℝ) / 40 + 3 * δ₁ / 2) := by
          rw [← Real.rpow_add hq_pos,
            show (11 : ℝ) / 40 + (-(1 : ℝ) / 2 + 3 * δ₁ / 2) = -(9 : ℝ) / 40 + 3 * δ₁ / 2 by ring]
      _ ≤ γ := Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by linarith)
  obtain ⟨𝒞, h𝒞_card, h𝒞_size, h𝒞_cov⟩ :=
    hq₁ F ((le_max_left _ _).trans ((le_max_left _ _).trans hq)) hγ_lo hγ_hi
  have harcs_sub : arcs F ⊆ 𝒞.biUnion powerset := by
    intro P hP
    obtain ⟨C, hC𝒞, hPC⟩ := h𝒞_cov P (mem_arcs_iff.mp hP)
    exact mem_biUnion.mpr ⟨C, hC𝒞, mem_powerset.mpr hPC⟩
  have hcard_le_sum :
      (#(arcs F) : ℝ) ≤ ∑ C ∈ 𝒞, (2 : ℝ) ^ (#C : ℝ) := by
    have h1 : (#(arcs F) : ℝ) ≤ (#(𝒞.biUnion powerset) : ℝ) :=
      Nat.cast_le.mpr (card_le_card harcs_sub)
    have h2 : (#(𝒞.biUnion powerset) : ℝ) ≤ ∑ C ∈ 𝒞, (#(C.powerset) : ℝ) := by
      exact_mod_cast card_biUnion_le
    refine h1.trans (h2.trans_eq ?_)
    refine sum_congr rfl fun C _ ↦ ?_
    rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have hγq_eq : γ * (Fintype.card F : ℝ) =
      (Fintype.card F : ℝ) ^ ((4 : ℝ) / 5 + 6 * δ₁ / 5) := by
    dsimp only [γ]
    conv_lhs => enter [2]; rw [← Real.rpow_one (Fintype.card F : ℝ)]
    rw [← Real.rpow_add hq_pos,
      show -(1 : ℝ) / 5 + 6 * δ₁ / 5 + 1 = 4 / 5 + 6 * δ₁ / 5 by ring]
  have heach_le :
      ∀ C ∈ 𝒞, (2 : ℝ) ^ (#C : ℝ) ≤
        (2 : ℝ) ^ ((Fintype.card F : ℝ) + (Fintype.card F : ℝ) ^ ((4 : ℝ) / 5 + 6 * δ₁ / 5)) := by
    intro C hC
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hC_sz := h𝒞_size C hC
    linarith [hγq_eq]
  have h𝒞_exp :
      γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + 2 * δ₁) =
        (Fintype.card F : ℝ) ^ ((4 : ℝ) / 5 + 6 * δ₁ / 5) := by
    dsimp only [γ]
    rw [← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos,
      show (-(1 : ℝ) / 5 + 6 * δ₁ / 5) * (-(2 : ℝ) / 3) + (2 / 3 + 2 * δ₁) =
        4 / 5 + 6 * δ₁ / 5 by ring]
  calc (#(arcs F) : ℝ)
      ≤ ∑ C ∈ 𝒞, (2 : ℝ) ^ (#C : ℝ) := hcard_le_sum
    _ ≤ ∑ _C ∈ 𝒞,
          (2 : ℝ) ^ ((Fintype.card F : ℝ) + (Fintype.card F : ℝ) ^ ((4 : ℝ) / 5 + 6 * δ₁ / 5)) :=
        sum_le_sum heach_le
    _ = (#𝒞 : ℝ) *
          (2 : ℝ) ^ ((Fintype.card F : ℝ) + (Fintype.card F : ℝ) ^ ((4 : ℝ) / 5 + 6 * δ₁ / 5)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ ((Fintype.card F : ℝ) ^ ((4 : ℝ) / 5 + 6 * δ₁ / 5)) *
          (2 : ℝ) ^ ((Fintype.card F : ℝ) + (Fintype.card F : ℝ) ^ ((4 : ℝ) / 5 + 6 * δ₁ / 5)) := by
        rw [h𝒞_exp] at h𝒞_card
        exact mul_le_mul_of_nonneg_right h𝒞_card (by positivity)
    _ = (2 : ℝ) ^ ((Fintype.card F : ℝ) +
          2 * (Fintype.card F : ℝ) ^ ((4 : ℝ) / 5 + 6 * δ₁ / 5)) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        ring
    _ ≤ (2 : ℝ) ^ ((Fintype.card F : ℝ) + 2 * (Fintype.card F : ℝ) ^ ((4 : ℝ) / 5 + δ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hr : (Fintype.card F : ℝ) ^ ((4 : ℝ) / 5 + 6 * δ₁ / 5) ≤
            (Fintype.card F : ℝ) ^ ((4 : ℝ) / 5 + δ) :=
          Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by linarith)
        linarith

/-- **Restated total arc count bound** (Theorem 4.1): for every `δ > 0` and all sufficiently
large finite fields `F` of order `q`, `#(arcs F) ≤ 2 ^ (q + 2 * q ^ (4 / 5 + 2 * δ))`. -/
theorem card_arcs_le_two_delta.{u} {δ : ℝ} (hδ : 0 < δ) :
    ∃ q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      q₀ ≤ Fintype.card F →
      (#(arcs F) : ℝ) ≤
        (2 : ℝ) ^ ((Fintype.card F : ℝ) + 2 * (Fintype.card F : ℝ) ^ ((4 : ℝ) / 5 + 2 * δ)) :=
  card_arcs_le.{u} (by positivity : 0 < 2 * δ)

/-- **Asymptotic `2 ^ ((1 + o(1)) * q)` arc count bound**: for every `ε > 0`
and all sufficiently large finite fields `F` of order `q`, `#(arcs F) ≤ 2 ^ ((1 + ε) * q)`. -/
theorem card_arcs_le_one_add.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      q₀ ≤ Fintype.card F →
      (#(arcs F) : ℝ) ≤ (2 : ℝ) ^ ((1 + ε) * (Fintype.card F : ℝ)) := by
  obtain ⟨q₁, hq₁⟩ := card_arcs_le.{u} (δ := 1 / 10) (by positivity)
  obtain ⟨q₂, _, hq₂⟩ := exists_nat_const_le_rpow (C := 2 / ε) (α := 1 / 10) (by positivity)
  refine ⟨max (max q₁ q₂) 2, fun F _ _ _ hq ↦ ?_⟩
  have hq2 : 2 ≤ Fintype.card F := le_trans (le_max_right _ _) hq
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card F)
  have h1 := hq₁ F ((le_max_left _ _).trans ((le_max_left _ _).trans hq))
  have h2 : 2 / ε ≤ (Fintype.card F : ℝ) ^ ((1 : ℝ) / 10) :=
    hq₂ (Fintype.card F) ((le_max_right _ _).trans ((le_max_left _ _).trans hq))
  have hε_mul : 2 ≤ ε * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 10) :=
    (div_le_iff₀' hε).mp h2
  have hpow9 : 2 * (Fintype.card F : ℝ) ^ ((4 : ℝ) / 5 + 1 / 10) ≤
      ε * (Fintype.card F : ℝ) := by
    calc 2 * (Fintype.card F : ℝ) ^ ((4 : ℝ) / 5 + 1 / 10)
        = 2 * (Fintype.card F : ℝ) ^ ((9 : ℝ) / 10) := by norm_num
      _ ≤ (ε * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 10)) *
            (Fintype.card F : ℝ) ^ ((9 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_right hε_mul (by positivity)
      _ = ε * ((Fintype.card F : ℝ) ^ ((1 : ℝ) / 10) *
            (Fintype.card F : ℝ) ^ ((9 : ℝ) / 10)) := by ring
      _ = ε * (Fintype.card F : ℝ) := by
          rw [← Real.rpow_add hq_pos, show (1 : ℝ) / 10 + 9 / 10 = 1 by norm_num, Real.rpow_one]
  refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  linarith

end TotalArcCount

section LargeKArcCount

/-- **Quantitative upper bound for large $k$-arcs** (Theorem 4.2, ):
for every `δ > 0`, all sufficiently large finite fields `F` of order `q`, and every `k = q ^ t`
with `2 / 3 + 2 * δ < t ≤ 1`, letting `γ = q ^ (2 / 5 - 3 * t / 5 + δ)`, we have
`#(arcsCard F k) ≤ (⌊(1 + 2 * γ) * q⌋₊).choose k`. -/
theorem card_arcsCard_le_choose_two_gamma.{u} {δ : ℝ} (hδ : 0 < δ) :
    ∃ q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      q₀ ≤ Fintype.card F →
      ∀ (k : ℕ) {t : ℝ},
        (2 : ℝ) / 3 + 2 * δ < t →
        t ≤ 1 →
        (k : ℝ) = (Fintype.card F : ℝ) ^ t →
        #(arcsCard F k) ≤
          (⌊(1 + 2 * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 5 - 3 * t / 5 + δ)) *
            (Fintype.card F : ℝ)⌋₊).choose k := by
  let δ₁ : ℝ := δ / 2
  have hδ₁_pos : 0 < δ₁ := by positivity
  obtain ⟨c, hc, hcont2⟩ := exists_second_arc_containers.{u}
  obtain ⟨q₁, hq₁⟩ := hcont2 hδ₁_pos
  obtain ⟨q₂, _, hq₂⟩ := exists_nat_const_le_rpow (C := c) (α := 3 / 10) (by positivity)
  obtain ⟨q₃, _, hq₃⟩ := exists_nat_const_le_rpow (C := 8) (α := 2 * δ / 3) (by positivity)
  obtain ⟨q₄, _, hq₄⟩ := exists_nat_const_le_rpow (C := 2) (α := 4 / 5 + δ) (by positivity)
  refine ⟨max (max (max q₁ q₂) (max q₃ q₄)) 8, fun F _ _ _ hq k {t} ht_lo ht_hi hk ↦ ?_⟩
  have hq8 : 8 ≤ Fintype.card F := le_trans (le_max_right _ _) hq
  have hq_ge8 : (8 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq8
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by linarith
  let γ : ℝ := (Fintype.card F : ℝ) ^ ((2 : ℝ) / 5 - 3 * t / 5 + δ)
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hq_pos _
  have hγ_hi : γ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hq_gt1.le (by linarith)
  have hγ_lo : c * (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2 + 3 * δ₁ / 2) ≤ γ := by
    have hq310 : c ≤ (Fintype.card F : ℝ) ^ ((3 : ℝ) / 10) :=
      hq₂ (Fintype.card F)
        ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hq)))
    calc c * (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2 + 3 * δ₁ / 2)
        ≤ (Fintype.card F : ℝ) ^ ((3 : ℝ) / 10) *
            (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2 + 3 * δ₁ / 2) :=
          mul_le_mul_of_nonneg_right hq310 (by positivity)
      _ = (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 5 + 3 * δ / 4) := by
          rw [← Real.rpow_add hq_pos]
          congr 1
          dsimp only [δ₁]
          ring
      _ ≤ γ := Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by linarith)
  obtain ⟨𝒞, h𝒞_card, h𝒞_size, h𝒞_cov⟩ :=
    hq₁ F ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hq)))
      hγ_lo hγ_hi
  let A : ℕ := ⌊(1 + γ) * (Fintype.card F : ℝ)⌋₊
  let B : ℕ := ⌊(1 + 2 * γ) * (Fintype.card F : ℝ)⌋₊
  have harcs_sub : arcsCard F k ⊆ 𝒞.biUnion (fun C ↦ C.powersetCard k) := by
    intro P hP
    rcases mem_arcsCard_iff.mp hP with ⟨hParc, hPk⟩
    obtain ⟨C, hC𝒞, hPC⟩ := h𝒞_cov P hParc
    exact mem_biUnion.mpr ⟨C, hC𝒞, mem_powersetCard.mpr ⟨hPC, hPk⟩⟩
  have hcard_le_A : (#(arcsCard F k) : ℝ) ≤ (#𝒞 : ℝ) * (A.choose k : ℝ) := by
    have h1 : (#(arcsCard F k) : ℝ) ≤ (#(𝒞.biUnion (fun C ↦ C.powersetCard k)) : ℝ) :=
      Nat.cast_le.mpr (card_le_card harcs_sub)
    have h2 : (#(𝒞.biUnion (fun C ↦ C.powersetCard k)) : ℝ) ≤
        ∑ C ∈ 𝒞, (#(C.powersetCard k) : ℝ) := by
      exact_mod_cast card_biUnion_le
    have h3 : ∑ C ∈ 𝒞, (#(C.powersetCard k) : ℝ) ≤ ∑ _C ∈ 𝒞, (A.choose k : ℝ) := by
      refine sum_le_sum fun C hC ↦ ?_
      rw [card_powersetCard]
      have hCA : #C ≤ A := Nat.le_floor (h𝒞_size C hC)
      exact Nat.cast_le.mpr (Nat.choose_le_choose k hCA)
    refine h1.trans (h2.trans (h3.trans_eq ?_))
    rw [sum_const, nsmul_eq_mul]
  have hkA : k ≤ A := by
    refine Nat.le_floor ?_
    have hk_le_q : (k : ℝ) ≤ (Fintype.card F : ℝ) := by
      rw [hk]
      calc (Fintype.card F : ℝ) ^ t ≤ (Fintype.card F : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hq_gt1.le ht_hi
        _ = (Fintype.card F : ℝ) := Real.rpow_one _
    nlinarith
  have hA_pos : 0 < A := by
    have hk_pos : 0 < (k : ℝ) := by
      rw [hk]
      exact Real.rpow_pos_of_pos hq_pos t
    have hk_nat : 0 < k := Nat.cast_pos.mp hk_pos
    exact lt_of_lt_of_le hk_nat hkA
  have hAB : A ≤ B :=
    Nat.floor_mono (by nlinarith)
  have hγq_ge2 : 2 ≤ γ * (Fintype.card F : ℝ) := by
    have hq4_bound : 2 ≤ (Fintype.card F : ℝ) ^ ((4 : ℝ) / 5 + δ) :=
      hq₄ (Fintype.card F)
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hq)))
    have hγq_eq : γ * (Fintype.card F : ℝ) =
        (Fintype.card F : ℝ) ^ ((7 : ℝ) / 5 - 3 * t / 5 + δ) := by
      dsimp only [γ]
      conv_lhs => enter [2]; rw [← Real.rpow_one (Fintype.card F : ℝ)]
      rw [← Real.rpow_add hq_pos,
        show (2 : ℝ) / 5 - 3 * t / 5 + δ + 1 = 7 / 5 - 3 * t / 5 + δ by ring]
    rw [hγq_eq]
    exact hq4_bound.trans (Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by linarith))
  have hratio : γ / 4 ≤ ((B : ℝ) - (A : ℝ)) / (A : ℝ) := by
    have hB_gt : (1 + 2 * γ) * (Fintype.card F : ℝ) - 1 < (B : ℝ) :=
      Nat.sub_one_lt_floor _
    have hA_le : (A : ℝ) ≤ (1 + γ) * (Fintype.card F : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith) hq_pos.le)
    have hBA : γ * (Fintype.card F : ℝ) / 2 ≤ (B : ℝ) - (A : ℝ) := by
      linarith
    have hA_le_2q : (A : ℝ) ≤ 2 * (Fintype.card F : ℝ) := by
      nlinarith
    calc γ / 4 = (γ * (Fintype.card F : ℝ) / 2) / (2 * (Fintype.card F : ℝ)) := by
          field_simp [hq_pos.ne']
          ring
      _ ≤ ((B : ℝ) - (A : ℝ)) / (A : ℝ) :=
          div_le_div₀ (sub_nonneg.mpr (Nat.cast_le.mpr hAB)) hBA
            (by exact_mod_cast hA_pos) hA_le_2q
  have hchoose_step : (1 + γ / 4) ^ k * (A.choose k : ℝ) ≤ (B.choose k : ℝ) :=
    pow_choose_le_choose hAB hA_pos (by positivity) hratio k hkA
  have hbase_le : (2 : ℝ) ^ (γ / 8) ≤ 1 + γ / 4 := by
    have h1 := rpow_two_le_one_add_two_mul (x := γ / 8) (by positivity) (by linarith)
    linarith
  have hpow_le : (2 : ℝ) ^ ((γ / 8) * (k : ℝ)) ≤ (1 + γ / 4) ^ k := by
    calc (2 : ℝ) ^ ((γ / 8) * (k : ℝ))
        = ((2 : ℝ) ^ (γ / 8)) ^ (k : ℝ) := Real.rpow_mul (by norm_num) (γ / 8) (k : ℝ)
      _ = ((2 : ℝ) ^ (γ / 8)) ^ k := Real.rpow_natCast _ k
      _ ≤ (1 + γ / 4) ^ k := pow_le_pow_left₀ (by positivity) hbase_le k
  have h𝒞_exp :
      γ ^ (-(2 : ℝ) / 3) * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + 2 * δ₁) =
        (Fintype.card F : ℝ) ^ ((2 : ℝ) / 5 + 2 * t / 5 + δ / 3) := by
    dsimp only [γ, δ₁]
    rw [← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
    congr 1
    ring
  have hexp_le :
      (Fintype.card F : ℝ) ^ ((2 : ℝ) / 5 + 2 * t / 5 + δ / 3) ≤ (γ / 8) * (k : ℝ) := by
    have hq8_bound : 8 ≤ (Fintype.card F : ℝ) ^ (2 * δ / 3) :=
      hq₃ (Fintype.card F)
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hq)))
    have hγk_eq : γ * (k : ℝ) = (Fintype.card F : ℝ) ^ ((2 : ℝ) / 5 + 2 * t / 5 + δ) := by
      dsimp only [γ]
      rw [hk, ← Real.rpow_add hq_pos]
      congr 1
      ring
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), hγk_eq]
    calc (Fintype.card F : ℝ) ^ ((2 : ℝ) / 5 + 2 * t / 5 + δ / 3) * 8
        ≤ (Fintype.card F : ℝ) ^ ((2 : ℝ) / 5 + 2 * t / 5 + δ / 3) *
            (Fintype.card F : ℝ) ^ (2 * δ / 3) :=
          mul_le_mul_of_nonneg_left hq8_bound (by positivity)
      _ = (Fintype.card F : ℝ) ^ ((2 : ℝ) / 5 + 2 * t / 5 + δ) := by
          rw [← Real.rpow_add hq_pos]
          congr 1
          ring
  have h𝒞_le_pow : (#𝒞 : ℝ) ≤ (1 + γ / 4) ^ k := by
    rw [h𝒞_exp] at h𝒞_card
    exact h𝒞_card.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans hpow_le)
  have hreal_bound : (#(arcsCard F k) : ℝ) ≤ (B.choose k : ℝ) := by
    calc (#(arcsCard F k) : ℝ)
        ≤ (#𝒞 : ℝ) * (A.choose k : ℝ) := hcard_le_A
      _ ≤ (1 + γ / 4) ^ k * (A.choose k : ℝ) :=
          mul_le_mul_of_nonneg_right h𝒞_le_pow (by positivity)
      _ ≤ (B.choose k : ℝ) := hchoose_step
  exact Nat.cast_le.mp hreal_bound

/-- **Asymptotic upper bound for large $k$-arcs** (Theorem 1.2, ): for every
`δ > 0` and `ε > 0`, and all sufficiently large finite fields `F` of order `q`, every `k = q ^ t`
with `2 / 3 + 2 * δ < t ≤ 1` satisfies `#(arcsCard F k) ≤ (⌊(1 + ε) * q⌋₊).choose k`. -/
theorem card_arcsCard_le_choose_one_add.{u} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      q₀ ≤ Fintype.card F →
      ∀ (k : ℕ) {t : ℝ},
        (2 : ℝ) / 3 + 2 * δ < t →
        t ≤ 1 →
        (k : ℝ) = (Fintype.card F : ℝ) ^ t →
        #(arcsCard F k) ≤ (⌊(1 + ε) * (Fintype.card F : ℝ)⌋₊).choose k := by
  obtain ⟨q₁, hq₁⟩ := card_arcsCard_le_choose_two_gamma.{u} hδ
  obtain ⟨q₂, _, hq₂⟩ := exists_nat_const_le_rpow (C := 2 / ε) (α := δ / 5) (by positivity)
  refine ⟨max (max q₁ q₂) 2, fun F _ _ _ hq k {t} ht_lo ht_hi hk ↦ ?_⟩
  have hq2 : 2 ≤ Fintype.card F := le_trans (le_max_right _ _) hq
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card F)
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hbase := hq₁ F ((le_max_left _ _).trans ((le_max_left _ _).trans hq)) k ht_lo ht_hi hk
  have hq_bound : 2 / ε ≤ (Fintype.card F : ℝ) ^ (δ / 5) :=
    hq₂ (Fintype.card F) ((le_max_right _ _).trans ((le_max_left _ _).trans hq))
  have h2γ_le : 2 * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 5 - 3 * t / 5 + δ) ≤ ε := by
    have hr : (Fintype.card F : ℝ) ^ ((2 : ℝ) / 5 - 3 * t / 5 + δ) ≤
        (Fintype.card F : ℝ) ^ (-(δ / 5)) :=
      Real.rpow_le_rpow_of_exponent_le hq_gt1.le (by linarith)
    rw [Real.rpow_neg hq_pos.le, ← one_div] at hr
    have hmul : 2 * (1 / (Fintype.card F : ℝ) ^ (δ / 5)) ≤ ε := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      have h2 := (div_le_iff₀' hε).mp hq_bound
      linarith
    linarith
  have hfloor_le :
      ⌊(1 + 2 * (Fintype.card F : ℝ) ^ ((2 : ℝ) / 5 - 3 * t / 5 + δ)) *
        (Fintype.card F : ℝ)⌋₊ ≤
      ⌊(1 + ε) * (Fintype.card F : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hq_pos.le)
  exact hbase.trans (Nat.choose_le_choose k hfloor_le)

/-- Non-vacuity / parameter realization for Theorems 1.2 and 4.2: for any finite field `F` of
order `q = Fintype.card F` and any integer `k` with `q ^ (2 / 3 + 2 * δ) < k ≤ q`, there exists a
real exponent `t ∈ (2 / 3 + 2 * δ, 1]` such that `(k : ℝ) = (q : ℝ) ^ t`. -/
theorem exists_rpow_exponent_of_Ioc {F : Type*} [Field F] [Fintype F] {δ : ℝ} {k : ℕ}
    (hk_lo : (Fintype.card F : ℝ) ^ ((2 : ℝ) / 3 + 2 * δ) < (k : ℝ))
    (hk_hi : k ≤ Fintype.card F) :
    ∃ t : ℝ,
      (2 : ℝ) / 3 + 2 * δ < t ∧
      t ≤ 1 ∧
      (k : ℝ) = (Fintype.card F : ℝ) ^ t := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_gt1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq2
  have hlogq_pos : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq_gt1
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans (Real.rpow_pos_of_pos hq_pos _) hk_lo
  refine ⟨Real.log (k : ℝ) / Real.log (Fintype.card F : ℝ), ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hlogq_pos]
    have hl := Real.log_lt_log (Real.rpow_pos_of_pos hq_pos _) hk_lo
    rwa [Real.log_rpow hq_pos] at hl
  · rw [div_le_one hlogq_pos]
    exact Real.log_le_log hk_pos (Nat.cast_le.mpr hk_hi)
  · rw [Real.rpow_def_of_pos hq_pos, mul_div_cancel₀ _ hlogq_pos.ne', Real.exp_log hk_pos]

end LargeKArcCount

end Papers.arxiv_2209_03064
