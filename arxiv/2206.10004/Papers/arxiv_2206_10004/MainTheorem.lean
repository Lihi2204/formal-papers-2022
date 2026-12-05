module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polona Durcik and Mario Stipčić,
   "Quantitative bounds for products of simplices in subsets of the unit cube",
   arXiv:2206.10004 (2022-06-20), https://arxiv.org/abs/2206.10004. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10004.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2206_10004.CountingForms
import Papers.arxiv_2206_10004.ErrorPart
import Papers.arxiv_2206_10004.StructuredPart
import Papers.arxiv_2206_10004.UniformPart

/-!
# Quantitative Bounds for Products of Simplices in Subsets of the Unit Cube

This module combines the structured lower bound (`structured_lemma`), multiscale error-part
estimate (`error_lemma`), uniform smoothing bound (`uniform_lemma`), and sharp counting-form
detection (`simplexCopy_of_countingFormZero_pos`) to establish the main quantitative density theorem
`main_theorem`, together with a non-degenerate joint non-vacuity check
`main_theorem_hypotheses_nonvacuous`.

## Main declarations

- `main_theorem`: quantitative interval-length bound `(exp (δ ^ (-C)))⁻¹` for isometric copies
  of dilates of a product of `n` non-degenerate simplices in subsets of
  `[0, 1]^(k₁+1) × ⋯ × [0, 1]^(kₙ+1)`.
- `main_theorem_hypotheses_nonvacuous`: non-degenerate joint satisfiability witness on a `1`-simplex
  times a `2`-simplex inside a strict half-cube of `[0, 1]^2 × [0, 1]^3`.

## Source correspondence

Formalizes Theorem 1 (`\label{mainthm}`, `main.tex:82-92`) and its deduction in Section 2
(`main.tex:217-235`) of `main.tex` (Polona Durcik and Mario Stipčić,
*Quantitative bounds for products of simplices in subsets of the unit cube*, arXiv:2206.10004v1),
proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace

section MainTheorem

private lemma countingFormZero_lower_bound {n0 a b c1 c2 : ℝ}
    (h1 : a ≤ c1) (h2 : |b - c1| ≤ a / 3) (h3 : |n0 - c2| ≤ a / 3) (heq : c2 = b)
    (ha : 0 < a) : 0 < n0 := by
  have hb : b ≥ c1 - a / 3 := by linarith [abs_sub_le_iff.1 h2]
  have hn0 : n0 ≥ c2 - a / 3 := by linarith [abs_sub_le_iff.1 h3]
  linarith

private lemma zpow_neg_succ_le_one (j : ℕ) : (2 : ℝ) ^ (-(j : ℤ)) ≤ 1 := by
  rw [zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

/-- **Main Theorem (`\label{mainthm}`, `main.tex:82-92`).**
Let `n ≥ 1`, `k i ≥ 1` for each `i : Fin n`, and let `V i` be a linearly independent family of `k i`
vectors in `ℝ^(k i)` spanning a non-degenerate simplex `Δᵢ = {0, vᵢ¹, ..., vᵢ^{kᵢ}}`.
There exists a constant `C > 0` depending only on `n`, `k`, and `V` such that for every
`δ ∈ (0, 1 / 2]` and every measurable subset `A ⊆ unitCubeProd k` of Lebesgue measure at least `δ`,
there exists a non-empty subinterval `(a, b] ⊆ (0, ∞)` of length `b - a ≥ (exp (δ ^ (-C)))⁻¹` such
that for every `λ ∈ (a, b]`, `A` contains a product `Δ₁' × ⋯ × Δₙ'` where each `Δᵢ'` is an
isometric copy of `λ • Δᵢ`. -/
theorem main_theorem {n : ℕ} (hn : 0 < n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    (V : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i)))
    (hv : ∀ i, LinearIndependent ℝ (V i)) :
    ∃ C > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      ∀ {A : Set (TargetSpace k)}, A ⊆ unitCubeProd k → MeasurableSet A →
        δ ≤ volume.real A →
        ∃ a b : ℝ, 0 < a ∧ a < b ∧ (Real.exp (δ ^ (-C)))⁻¹ ≤ b - a ∧
          ∀ lam ∈ Set.Ioc a b,
            ∃ (x : TargetSpace k)
              (y : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1))),
              (∀ (i : Fin n) (l m : Fin (k i)),
                ⟪y i l, y i m⟫_ℝ = ⟪lam • V i l, lam • V i m⟫_ℝ) ∧
              ∀ p : TargetSpace k,
                (∀ i : Fin n, p i = x i ∨ ∃ l : Fin (k i), p i = x i + y i l) → p ∈ A := by
  classical
  obtain ⟨C1', hC1'_pos, h1'⟩ := structured_lemma k V hv
  obtain ⟨C2', hC2'_pos, h2'⟩ := error_lemma hn hk V hv
  obtain ⟨C3', hC3'_pos, h3'⟩ := uniform_lemma hk hv
  let C1 : ℝ := min C1' 1
  let C2 : ℝ := max C2' 1
  let C3 : ℝ := max C3' 1
  have hC1_pos : 0 < C1 := lt_min hC1'_pos zero_lt_one
  have hC1_le1 : C1 ≤ 1 := min_le_right _ _
  have hC2_ge1 : 1 ≤ C2 := le_max_right _ _
  have hC2_pos : 0 < C2 := lt_of_lt_of_le zero_lt_one hC2_ge1
  have hC3_ge1 : 1 ≤ C3 := le_max_right _ _
  have hC3_pos : 0 < C3 := lt_of_lt_of_le zero_lt_one hC3_ge1
  let κ : ℕ := kappaCount k
  let ϱ : ℕ := varrhoSum k
  have hκ_pos : 0 < κ := kappaCount_pos k
  let B : ℝ := 3 * C2 * C1⁻¹ * (9 * C3 ^ 2 * C1⁻¹ ^ 2) ^ (ϱ + 1)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let M : ℝ := (κ : ℝ) * (2 * (ϱ : ℝ) + 3)
  have hM_pos : 0 < M := by
    have : (0 : ℝ) < κ := Nat.cast_pos.2 hκ_pos
    dsimp [M]; positivity
  let E : ℝ := M * ((2 : ℕ) ^ n : ℝ)
  have hE_pos : 0 < E := by dsimp [E]; positivity
  let A0 : ℝ := (B ^ ((2 : ℕ) ^ n) + 1) * Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA0_pos : 0 < A0 := by dsimp [A0]; positivity
  obtain ⟨N, hN_gt⟩ := pow_unbounded_of_one_lt A0 one_lt_two
  let C : ℝ := E + (N : ℝ)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun {δ} hδ0 hδ_half {A} hA hAm hδA ↦ ?_⟩
  have hδ_le1 : δ ≤ 1 := by linarith
  let eps : ℝ := (C1 * δ ^ κ) ^ 2 * (3 * C3) ^ (-2 : ℤ)
  have heps_eq_sq : eps = ((C1 * δ ^ κ) / (3 * C3)) ^ 2 := by
    dsimp [eps]; rw [zpow_neg, zpow_two, div_pow]; ring
  have hnum_pos : 0 < C1 * δ ^ κ := mul_pos hC1_pos (pow_pos hδ0 _)
  have hnum_le1 : C1 * δ ^ κ ≤ 1 :=
    (mul_le_of_le_one_left (pow_nonneg hδ0.le _) hC1_le1).trans (pow_le_one₀ hδ0.le hδ_le1)
  have hden_ge3 : 3 ≤ 3 * C3 := by linarith
  have hratio_pos : 0 < (C1 * δ ^ κ) / (3 * C3) := div_pos hnum_pos (by positivity)
  have hratio_le1 : (C1 * δ ^ κ) / (3 * C3) ≤ 1 :=
    div_le_one_of_le₀ (hnum_le1.trans (by linarith)) (by positivity)
  have heps0 : 0 < eps := by rw [heps_eq_sq]; positivity
  have heps1 : eps ≤ 1 := by rw [heps_eq_sq]; exact pow_le_one₀ hratio_pos.le hratio_le1
  have heps_sqrt : eps ^ (1 / 2 : ℝ) = (C1 * δ ^ κ) / (3 * C3) := by
    rw [heps_eq_sq, ← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le]
    norm_num
  have hc3_eps : C3 * eps ^ (1 / 2 : ℝ) = C1 / 3 * δ ^ κ := by
    rw [heps_sqrt]
    field_simp [hC3_pos.ne']
  let base : ℝ := 3 * C2 * C1⁻¹ * eps ^ (-1 - (ϱ : ℝ)) * δ ^ (-(κ : ℝ))
  have hbase_pos : 0 < base := by dsimp [base]; positivity
  have hbase_eq : base = B * δ ^ (-M) := by
    have heps_inv : eps ^ (-1 - (ϱ : ℝ)) =
        (9 * C3 ^ 2 * C1⁻¹ ^ 2) ^ (ϱ + 1) * δ ^ (-(2 * (κ : ℝ) * ((ϱ : ℝ) + 1))) := by
      have h1 : eps = (C1 ^ 2 * (9 * C3 ^ 2)⁻¹) * δ ^ (2 * κ) := by
        rw [heps_eq_sq, div_pow, pow_mul]
        ring
      have hexp : (-1 - (ϱ : ℝ)) = -((ϱ + 1 : ℕ) : ℝ) := by push_cast; ring
      have hc_pos : 0 < C1 ^ 2 * (9 * C3 ^ 2)⁻¹ := by positivity
      have hd_pos : 0 < δ ^ (2 * κ) := pow_pos hδ0 _
      rw [h1, hexp, Real.mul_rpow hc_pos.le hd_pos.le]
      have hleft : (C1 ^ 2 * (9 * C3 ^ 2)⁻¹) ^ (-((ϱ + 1 : ℕ) : ℝ)) =
          (9 * C3 ^ 2 * C1⁻¹ ^ 2) ^ (ϱ + 1) := by
        rw [Real.rpow_neg hc_pos.le, Real.rpow_natCast, ← inv_pow]
        congr 1
        field_simp [hC1_pos.ne', hC3_pos.ne']
      have hright : (δ ^ (2 * κ)) ^ (-((ϱ + 1 : ℕ) : ℝ)) =
          δ ^ (-(2 * (κ : ℝ) * ((ϱ : ℝ) + 1))) := by
        rw [← Real.rpow_natCast δ (2 * κ), ← Real.rpow_mul hδ0.le]
        congr 1; push_cast; ring
      rw [hleft, hright]
    dsimp [base, B]
    rw [heps_inv]
    have hδ_mul : δ ^ (-(2 * (κ : ℝ) * ((ϱ : ℝ) + 1))) * δ ^ (-(κ : ℝ)) = δ ^ (-M) := by
      rw [← Real.rpow_add hδ0]
      congr 1; dsimp [M]; ring
    calc 3 * C2 * C1⁻¹ * ((9 * C3 ^ 2 * C1⁻¹ ^ 2) ^ (ϱ + 1) *
            δ ^ (-(2 * (κ : ℝ) * ((ϱ : ℝ) + 1)))) * δ ^ (-(κ : ℝ))
        = (3 * C2 * C1⁻¹ * (9 * C3 ^ 2 * C1⁻¹ ^ 2) ^ (ϱ + 1)) *
            (δ ^ (-(2 * (κ : ℝ) * ((ϱ : ℝ) + 1))) * δ ^ (-(κ : ℝ))) := by ring
      _ = (3 * C2 * C1⁻¹ * (9 * C3 ^ 2 * C1⁻¹ ^ 2) ^ (ϱ + 1)) * δ ^ (-M) := by
          rw [hδ_mul]
  let X : ℝ := base ^ (((2 : ℕ) ^ n : ℕ) : ℝ)
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hbase_pos _
  let J : ℕ := Nat.floor X + 1
  have hJ_pos : 0 < J := Nat.succ_pos _
  have hX_lt_J : X < (J : ℝ) := by
    dsimp [J]; push_cast; exact Nat.lt_floor_add_one X
  have hJ_pos_r : (0 : ℝ) < (J : ℝ) := hX_pos.trans hX_lt_J
  have hJ_le_X1 : (J : ℝ) ≤ X + 1 := by
    dsimp [J]; push_cast; linarith [Nat.floor_le hX_pos.le]
  have hX_eq : X = B ^ ((2 : ℕ) ^ n) * δ ^ (-E) := by
    dsimp [X]
    rw [hbase_eq, Real.mul_rpow hB_pos.le (Real.rpow_nonneg hδ0.le _),
      Real.rpow_natCast, ← Real.rpow_mul hδ0.le]
    congr 2; dsimp [E]; push_cast; ring
  have h_one_le_δE : 1 ≤ δ ^ (-E) := by
    rw [Real.rpow_neg hδ0.le, ← Real.inv_rpow hδ0.le]
    exact Real.one_le_rpow (one_le_inv₀ hδ0 |>.2 hδ_le1) hE_pos.le
  have hJ_log_le : (J : ℝ) * Real.log 2 ≤ δ ^ (-C) := by
    have hJ_bd : (J : ℝ) ≤ (B ^ ((2 : ℕ) ^ n) + 1) * δ ^ (-E) := by
      calc (J : ℝ) ≤ X + 1 := hJ_le_X1
        _ = B ^ ((2 : ℕ) ^ n) * δ ^ (-E) + 1 := by rw [hX_eq]
        _ ≤ B ^ ((2 : ℕ) ^ n) * δ ^ (-E) + 1 * δ ^ (-E) := by linarith
        _ = (B ^ ((2 : ℕ) ^ n) + 1) * δ ^ (-E) := by ring
    have h2_le_inv : (2 : ℝ) ≤ δ⁻¹ := by
      rw [le_inv_comm₀ zero_lt_two hδ0, ← one_div]; exact hδ_half
    have hpow_N : A0 ≤ δ ^ (-(N : ℝ)) := by
      rw [Real.rpow_neg hδ0.le, Real.rpow_natCast, ← inv_pow]
      exact hN_gt.le.trans (pow_le_pow_left₀ zero_le_two h2_le_inv N)
    calc (J : ℝ) * Real.log 2
        ≤ ((B ^ ((2 : ℕ) ^ n) + 1) * δ ^ (-E)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hJ_bd hlog2_pos.le
      _ = A0 * δ ^ (-E) := by dsimp [A0]; ring
      _ ≤ δ ^ (-(N : ℝ)) * δ ^ (-E) :=
          mul_le_mul_of_nonneg_right hpow_N (Real.rpow_nonneg hδ0.le _)
      _ = δ ^ (-C) := by
          rw [← Real.rpow_add hδ0]
          congr 1; dsimp [C]; ring
  have hexp_le_zpowJ : (Real.exp (δ ^ (-C)))⁻¹ ≤ (2 : ℝ) ^ (-(J : ℤ)) := by
    rw [← Real.exp_neg, zpow_neg, zpow_natCast, ← Real.rpow_natCast,
      Real.rpow_def_of_pos zero_lt_two, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (neg_le_neg (by simpa [mul_comm] using hJ_log_le))
  let thresh : ℝ := C2 * (J : ℝ) ^ (-((2 : ℝ) ^ (-(n : ℤ)))) * eps ^ (-1 - (ϱ : ℝ))
  have hthresh_le : thresh ≤ C1 / 3 * δ ^ κ := by
    have hpow_neg_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    have hJ_rpow : (J : ℝ) ^ (-((2 : ℝ) ^ (-(n : ℤ)))) ≤ X ^ (-((2 : ℝ) ^ (-(n : ℤ)))) :=
      Real.rpow_le_rpow_of_nonpos hX_pos hX_lt_J.le (neg_nonpos.2 hpow_neg_pos)
    have hX_inv : X ^ (-((2 : ℝ) ^ (-(n : ℤ)))) = base⁻¹ := by
      have hX_def : X = base ^ ((2 : ℝ) ^ (n : ℤ)) := by
        dsimp [X]; rw [zpow_natCast]; congr 1; push_cast; rfl
      rw [hX_def, ← Real.rpow_mul hbase_pos.le]
      have hz : (2 : ℝ) ^ (n : ℤ) * -((2 : ℝ) ^ (-(n : ℤ))) = -1 := by
        rw [mul_neg, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
      rw [hz, Real.rpow_neg_one]
    calc thresh
        = C2 * (J : ℝ) ^ (-((2 : ℝ) ^ (-(n : ℤ)))) * eps ^ (-1 - (ϱ : ℝ)) := rfl
      _ ≤ C2 * base⁻¹ * eps ^ (-1 - (ϱ : ℝ)) := by
          gcongr; exact hJ_rpow.trans_eq hX_inv
      _ = C1 / 3 * δ ^ κ := by
          dsimp [base]
          have h1 : eps ^ (-1 - (ϱ : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos heps0 _).ne'
          have h3 : δ ^ (-(κ : ℝ)) = (δ ^ κ)⁻¹ := by
            rw [Real.rpow_neg hδ0.le, Real.rpow_natCast]
          rw [h3]
          field_simp [hC1_pos.ne', hC2_pos.ne', h1, (pow_pos hδ0 κ).ne']
  have hpig : ∃ j : Fin J, ∀ lam ∈ Set.Ioc ((2 : ℝ) ^ (-(j.1 + 1 : ℤ))) ((2 : ℝ) ^ (-(j.1 : ℤ))),
      |countingFormSmooth V eps lam A - countingFormSmooth V 1 lam A| ≤ thresh := by
    by_contra! hbad
    choose lam hlam_mem hlam_gt using hbad
    have hsum_gt : (J : ℝ) * thresh <
        ∑ j : Fin J, |countingFormSmooth V eps (lam j) A - countingFormSmooth V 1 (lam j) A| := by
      calc (J : ℝ) * thresh
          = ∑ _j : Fin J, thresh := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ < ∑ j : Fin J, |countingFormSmooth V eps (lam j) A - countingFormSmooth V 1 (lam j) A| :=
            Finset.sum_lt_sum (fun j _ ↦ (hlam_gt j).le) ⟨⟨0, hJ_pos⟩, Finset.mem_univ _,
              hlam_gt ⟨0, hJ_pos⟩⟩
    have hsum_le :
        ∑ j : Fin J, |countingFormSmooth V eps (lam j) A - countingFormSmooth V 1 (lam j) A| ≤
          (J : ℝ) * thresh := by
      have hraw := h2' heps0 heps1 hJ_pos lam (fun j ↦ hlam_mem j) hA hAm
      have hJ_split : (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))) =
          (J : ℝ) * (J : ℝ) ^ (-((2 : ℝ) ^ (-(n : ℤ)))) := by
        conv_rhs => lhs; rw [← Real.rpow_one (J : ℝ)]
        rw [← Real.rpow_add hJ_pos_r, sub_eq_add_neg]
      have hC2_le : C2' ≤ C2 := le_max_left _ _
      calc ∑ j : Fin J, |countingFormSmooth V eps (lam j) A - countingFormSmooth V 1 (lam j) A|
          ≤ C2' * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))) * eps ^ (-1 - (varrhoSum k : ℝ)) := hraw
        _ ≤ C2 * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))) * eps ^ (-1 - (ϱ : ℝ)) := by
            gcongr
        _ = (J : ℝ) * thresh := by
            rw [hJ_split]; dsimp [thresh]; ring
    exact lt_irrefl _ (hsum_gt.trans_le hsum_le)
  obtain ⟨j, hj⟩ := hpig
  let a : ℝ := (2 : ℝ) ^ (-(j.1 + 1 : ℤ))
  let b : ℝ := (2 : ℝ) ^ (-(j.1 : ℤ))
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hb_eq : b = 2 * a := by
    dsimp [a, b]
    rw [show -(j.1 : ℤ) = 1 + (-(j.1 + 1 : ℤ)) by omega, zpow_add₀ two_ne_zero, zpow_one]
  have hab : a < b := by rw [hb_eq]; linarith
  have hlen : (Real.exp (δ ^ (-C)))⁻¹ ≤ b - a := by
    have hsub : b - a = a := by rw [hb_eq]; ring
    have ha_ge : (2 : ℝ) ^ (-(J : ℤ)) ≤ a := by
      dsimp [a]
      exact zpow_le_zpow_right₀ one_le_two (by omega)
    exact hexp_le_zpowJ.trans (ha_ge.trans_eq hsub.symm)
  refine ⟨a, b, ha_pos, hab, hlen, fun lam hlam ↦ ?_⟩
  have hlam0 : 0 < lam := ha_pos.trans hlam.1
  have hlam1 : lam ≤ 1 := hlam.2.trans (zpow_neg_succ_le_one j.1)
  have h_str : C1 * δ ^ κ ≤ countingFormSmooth V 1 lam A := by
    have h1 := h1' hlam0 hlam1 hδ0 hδ_half hA hAm hδA
    have hC1_le : C1 ≤ C1' := min_le_left _ _
    exact (mul_le_mul_of_nonneg_right hC1_le (pow_nonneg hδ0.le _)).trans h1
  have h_err : |countingFormSmooth V eps lam A - countingFormSmooth V 1 lam A| ≤ C1 / 3 * δ ^ κ :=
    (hj lam hlam).trans hthresh_le
  have h_uni : |countingFormZero V lam A - countingFormSmooth V eps lam A| ≤ C1 / 3 * δ ^ κ := by
    calc |countingFormZero V lam A - countingFormSmooth V eps lam A|
        ≤ C3' * eps ^ (1 / 2 : ℝ) := h3' hlam0 hlam1 heps0 heps1 hA hAm
      _ ≤ C3 * eps ^ (1 / 2 : ℝ) := by
          gcongr; exact le_max_left _ _
      _ = C1 / 3 * δ ^ κ := hc3_eps
  have hN0_pos : 0 < countingFormZero V lam A :=
    countingFormZero_lower_bound h_str (h_err.trans_eq (by ring)) (h_uni.trans_eq (by ring)) rfl
      (mul_pos hC1_pos (pow_pos hδ0 _))
  exact simplexCopy_of_countingFormZero_pos hv hlam0 hN0_pos

/-- **Non-vacuity of `main_theorem` on a non-degenerate product of a `1`-simplex and a `2`-simplex
inside a strict half-cube of `[0, 1]^2 × [0, 1]^3`.** -/
theorem main_theorem_hypotheses_nonvacuous :
    let k : Fin 2 → ℕ := ![1, 2]
    let V : (i : Fin 2) → Fin (k i) → EuclideanSpace ℝ (Fin (k i)) :=
      fun _ l ↦ EuclideanSpace.single l (1 : ℝ)
    let δ : ℝ := 1 / 4
    let A : Set (TargetSpace k) := {x | x ∈ unitCubeProd k ∧ (1 / 2 : ℝ) ≤ x 0 0}
    (0 < (2 : ℕ)) ∧ (∀ i, 1 ≤ k i) ∧ (∀ i, LinearIndependent ℝ (V i)) ∧
      (0 < δ ∧ δ ≤ 1 / 2) ∧ A ⊆ unitCubeProd k ∧ MeasurableSet A ∧ δ ≤ volume.real A := by
  intro k V δ A
  have hk : ∀ i, 1 ≤ k i := fun i ↦ by fin_cases i <;> decide
  have hv : ∀ i, LinearIndependent ℝ (V i) := fun i ↦ by
    have horth : Orthonormal ℝ (V i) := by
      refine ⟨fun l ↦ ?_, fun l m hlm ↦ ?_⟩
      · dsimp [V]
        have hsq : ‖EuclideanSpace.single l (1 : ℝ)‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
          simp
        nlinarith [norm_nonneg (EuclideanSpace.single l (1 : ℝ))]
      · dsimp [V]; simp [EuclideanSpace.inner_single_left, hlm]
    exact horth.linearIndependent
  let H0 : Set (EuclideanSpace ℝ (Fin (k 0 + 1))) :=
    {y | y ∈ EuclideanSpace.unitCube (k 0 + 1) ∧ (1 / 2 : ℝ) ≤ y 0}
  let rect : Set (Fin (k 0 + 1) → ℝ) :=
    Set.univ.pi fun j ↦ if j = 0 then Set.Icc (1 / 2 : ℝ) 1 else Set.Icc (0 : ℝ) 1
  have hpre : (MeasurableEquiv.toLp 2 (Fin (k 0 + 1) → ℝ)).symm ⁻¹' rect = H0 := by
    ext y
    simp only [H0, rect, mem_preimage, MeasurableEquiv.coe_toLp_symm, mem_univ_pi,
      mem_ofPred_eq, EuclideanSpace.mem_unitCube_iff, mem_Icc]
    constructor
    · intro hy
      refine ⟨fun j ↦ ?_, ?_⟩
      · by_cases hj : j = 0
        · subst hj
          have h0 := hy 0
          simp only [↓reduceIte, mem_Icc] at h0
          exact ⟨by linarith, h0.2⟩
        · have hj0 := hy j; simpa [hj] using hj0
      · have h0 := hy 0; simp only [↓reduceIte, mem_Icc] at h0; exact h0.1
    · rintro ⟨hy, hy0⟩ j
      by_cases hj : j = 0
      · subst hj; simp only [↓reduceIte, mem_Icc]; exact ⟨hy0, (hy 0).2⟩
      · simpa [hj] using hy j
  have hm_rect : MeasurableSet rect :=
    MeasurableSet.univ_pi fun j ↦ by split_ifs <;> exact measurableSet_Icc
  have hH0m : MeasurableSet H0 :=
    hpre ▸ hm_rect.preimage (MeasurableEquiv.toLp 2 (Fin (k 0 + 1) → ℝ)).symm.measurable
  let S : (i : Fin 2) → Set (EuclideanSpace ℝ (Fin (k i + 1))) := fun i ↦ match i with
    | ⟨0, _⟩ => H0
    | ⟨1, _⟩ => EuclideanSpace.unitCube (k 1 + 1)
  have hA_pi : A = Set.univ.pi S := by
    ext x
    simp only [A, mem_ofPred_eq, mem_unitCubeProd_iff, mem_univ_pi]
    constructor
    · rintro ⟨hx, hx0⟩ i
      fin_cases i
      · exact ⟨hx 0, hx0⟩
      · exact hx 1
    · intro h
      refine ⟨fun i ↦ ?_, (h 0).2⟩
      fin_cases i
      · exact (h 0).1
      · exact h 1
  have hAm : MeasurableSet A := by
    rw [hA_pi]
    refine MeasurableSet.univ_pi fun i ↦ ?_
    fin_cases i
    · exact hH0m
    · exact EuclideanSpace.measurableSet_unitCube (k 1 + 1)
  have hH0_vol : volume H0 = ENNReal.ofReal (1 / 2) := by
    rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
        (Fin (k 0 + 1))).measure_preimage hm_rect.nullMeasurableSet]
    change (Measure.pi fun _ : Fin (k 0 + 1) ↦ (volume : Measure ℝ)) rect = _
    rw [Measure.pi_pi]
    have hprod : (∏ j : Fin (k 0 + 1),
        (volume : Measure ℝ) (if j = 0 then Set.Icc (1 / 2 : ℝ) 1 else Set.Icc (0 : ℝ) 1)) =
        ENNReal.ofReal (1 / 2) := by
      change (∏ j : Fin 2,
          (volume : Measure ℝ) (if j = 0 then Set.Icc (1 / 2 : ℝ) 1 else Set.Icc (0 : ℝ) 1)) =
        ENNReal.ofReal (1 / 2)
      have h0 : (if (0 : Fin 2) = 0 then Set.Icc (1 / 2 : ℝ) 1 else Set.Icc (0 : ℝ) 1) =
          Set.Icc (1 / 2 : ℝ) 1 := rfl
      have h1 : (if (1 : Fin 2) = 0 then Set.Icc (1 / 2 : ℝ) 1 else Set.Icc (0 : ℝ) 1) =
          Set.Icc (0 : ℝ) 1 := rfl
      rw [Fin.prod_univ_two, h0, h1, Real.volume_Icc, Real.volume_Icc]
      norm_num
    exact hprod
  have hA_vol : volume A = ENNReal.ofReal (1 / 2) := by
    rw [hA_pi, volume_pi_pi, Fin.prod_univ_two]
    dsimp [S]
    rw [hH0_vol, EuclideanSpace.volume_unitCube, mul_one]
  have hA_real : volume.real A = 1 / 2 := by
    rw [measureReal_def, hA_vol, ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨by norm_num, hk, hv, ⟨by norm_num, by norm_num⟩, fun _ hx ↦ hx.1, hAm, ?_⟩
  rw [hA_real]; norm_num

end MainTheorem

end Papers.arxiv_2206_10004

end
end
