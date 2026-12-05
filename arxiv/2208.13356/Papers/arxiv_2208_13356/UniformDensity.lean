module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Meiburg, "Bounds on Irrationality
   Measures and the Flint-Hills Series", arXiv:2208.13356 (v1),
   https://arxiv.org/abs/2208.13356. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2208_13356.Density

import PaperLib.NumberTheory.DiophantineApproximation.ContinuedFractionLimit
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Log

/-!
# Uniform Growth Constant for Good Rational Approximations

Formalization under standard Lean axioms of the uniform-constant clause ("with a constant that
depends only on `α` and `ε₁`") of Theorem 2.5 from Alex Meiburg,
*Bounds on Irrationality Measures and the Flint–Hills Series* (`arXiv:2208.13356`):
`goodApproxDens_card_Icc_le`, `goodApproxDens_nth_growth_uniform`,
`goodApproxDens_nth_growth_one_indexed_uniform`, and
`goodApproxDens_nth_growth_uniform_goldenRatio`.
-/

public section

namespace Papers.arxiv_2208_13356

open Filter Set
open scoped ENNReal

/-! ### Auxiliary counting and spacing bounds -/

private theorem rat_den_dvd_of_div {p : ℤ} {q : ℕ} (hq : 0 < q) :
    ((p : ℚ) / (q : ℚ)).den ∣ q := by
  set r : ℚ := (p : ℚ) / (q : ℚ)
  have hmulQ : r * (q : ℚ) = (p : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne')
  have hmulZ : r.num * (q : ℤ) = p * (r.den : ℤ) := by
    refine Int.cast_injective (α := ℚ) ?_; push_cast
    calc (r.num : ℚ) * (q : ℚ) = (r * (r.den : ℚ)) * (q : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (r * (q : ℚ)) * (r.den : ℚ) := by ring
      _ = (p : ℚ) * (r.den : ℚ) := by rw [hmulQ]
  have habs_eq : r.num.natAbs * q = r.den * p.natAbs := by
    have h1 := congrArg Int.natAbs hmulZ; simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
    linarith
  exact r.reduced.symm.dvd_of_dvd_mul_left ⟨p.natAbs, habs_eq⟩

private theorem linear_le_rpow_two_mul {η : ℝ} (hη : 0 < η) :
    ∃ C₀ > 0, ∀ j : ℕ, (j + 1 : ℝ) ≤ C₀ * ((2 : ℝ) ^ η) ^ j := by
  set r : ℝ := (2 : ℝ) ^ η; have hr_gt1 : 1 < r := Real.one_lt_rpow (by norm_num) hη
  have ht_pos : 0 < r - 1 := sub_pos.mpr hr_gt1
  refine ⟨1 / (r - 1) + 1, by positivity, fun j ↦ ?_⟩
  have hbern : 1 + (j : ℝ) * (r - 1) ≤ r ^ j := by
    simpa using one_add_mul_le_pow (a := r - 1) (by linarith) j
  have hj_le : (j : ℝ) ≤ (1 / (r - 1)) * r ^ j := by
    have h1 := (le_div_iff₀ ht_pos).mpr (by linarith : (j : ℝ) * (r - 1) ≤ r ^ j)
    linarith [show r ^ j / (r - 1) = (1 / (r - 1)) * r ^ j by ring]
  have hone_le : (1 : ℝ) ≤ r ^ j := one_le_pow₀ hr_gt1.le
  linarith [show (1 / (r - 1) + 1) * r ^ j = (1 / (r - 1)) * r ^ j + r ^ j by ring]

private theorem geom_sum_two_rpow_le {γ : ℝ} (hγ : 0 < γ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.range (Nat.log 2 N + 1), ((2 : ℝ) ^ γ) ^ j ≤
      ((2 : ℝ) ^ γ / ((2 : ℝ) ^ γ - 1)) * (N : ℝ) ^ γ := by
  set ρ : ℝ := (2 : ℝ) ^ γ; set J : ℕ := Nat.log 2 N
  have hρ_sub : 0 < ρ - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hγ)
  have hsum_le : ∑ j ∈ Finset.range (J + 1), ρ ^ j ≤ (ρ / (ρ - 1)) * ρ ^ J := by
    have hpow : ρ ^ (J + 1) - 1 ≤ ρ * ρ ^ J := by rw [pow_succ']; linarith
    have h1 := (le_div_iff₀ hρ_sub).mpr (by linarith [geom_sum_mul ρ (J + 1)] :
      (∑ j ∈ Finset.range (J + 1), ρ ^ j) * (ρ - 1) ≤ ρ * ρ ^ J)
    linarith [show (ρ * ρ ^ J) / (ρ - 1) = (ρ / (ρ - 1)) * ρ ^ J by ring]
  have hρJ_le : ρ ^ J ≤ (N : ℝ) ^ γ := by
    have hrpow : ρ ^ J = ((2 ^ J : ℕ) : ℝ) ^ γ := by
      dsimp only [ρ]; rw [← Real.rpow_natCast ((2 : ℝ) ^ γ) J, ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]; push_cast; rfl
    exact hrpow ▸ Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)) hγ.le
  exact hsum_le.trans (mul_le_mul_of_nonneg_left hρJ_le (div_nonneg (by positivity) hρ_sub.le))

private theorem card_rat_ball_den_lt_le {R : Finset ℚ} {α w : ℝ} {B : ℕ}
    (hB : 0 < B) (hw : 0 < w) (hR : ∀ r ∈ R, r.den < 2 * B ∧ |α - (r : ℝ)| < w) :
    (R.card : ℝ) ≤ 8 * (B : ℝ) ^ 2 * w + 1 := by
  set M : ℝ := 4 * (B : ℝ) ^ 2
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB; have hM_pos : 0 < M := by positivity
  let f : ℚ → ℕ := fun r ↦ ⌊((r : ℝ) - (α - w)) * M⌋₊
  have hmaps : Set.MapsTo f R (Finset.range (⌊8 * (B : ℝ) ^ 2 * w⌋₊ + 1)) := fun r hr ↦ by
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    have h1 : (r : ℝ) - α < w := (abs_sub_lt_iff.mp (hR r hr).2).2
    exact Nat.floor_mono (by dsimp only [M]; nlinarith)
  have hinj : (R : Set ℚ).InjOn f := fun r₁ hr₁ r₂ hr₂ heq ↦ by
    by_contra hne
    set z : ℤ := r₁.num * (r₂.den : ℤ) - r₂.num * (r₁.den : ℤ)
    have hden1 : (r₁.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r₁.pos.ne'
    have hden2 : (r₂.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r₂.pos.ne'
    have hsub : (r₁ : ℝ) - (r₂ : ℝ) = (z : ℝ) / ((r₁.den * r₂.den : ℕ) : ℝ) := by
      rw [Rat.cast_def r₁, Rat.cast_def r₂]; dsimp only [z]; push_cast; field_simp
    have hz_ne : z ≠ 0 := fun hz0 ↦
      hne (Rat.cast_injective (sub_eq_zero.mp (by rw [hsub, hz0, Int.cast_zero, zero_div])))
    have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
    have hprod_pos : (0 : ℝ) < ((r₁.den * r₂.den : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos r₁.pos r₂.pos
    have hprod_le : ((r₁.den * r₂.den : ℕ) : ℝ) ≤ M := by
      have h1 : (r₁.den : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast (hR r₁ hr₁).1.le
      have h2 : (r₂.den : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast (hR r₂ hr₂).1.le
      dsimp only [M]; push_cast; nlinarith
    have hsep : 1 / M ≤ |(r₁ : ℝ) - (r₂ : ℝ)| := by
      rw [hsub, abs_div, abs_of_pos hprod_pos]
      exact (one_div_le_one_div_of_le hprod_pos hprod_le).trans
        (div_le_div_of_nonneg_right hz_abs hprod_pos.le)
    set y₁ : ℝ := ((r₁ : ℝ) - (α - w)) * M; set y₂ : ℝ := ((r₂ : ℝ) - (α - w)) * M
    have hy₁ : 0 < y₁ := mul_pos (by linarith [(abs_sub_lt_iff.mp (hR r₁ hr₁).2).1]) hM_pos
    have hy₂ : 0 < y₂ := mul_pos (by linarith [(abs_sub_lt_iff.mp (hR r₂ hr₂).2).1]) hM_pos
    have hdiff_ge : 1 ≤ |y₁ - y₂| := by
      rw [show y₁ - y₂ = ((r₁ : ℝ) - (r₂ : ℝ)) * M by dsimp only [y₁, y₂]; ring,
        abs_mul, abs_of_pos hM_pos]
      have hmul := mul_le_mul_of_nonneg_right hsep hM_pos.le
      rwa [one_div_mul_cancel hM_pos.ne'] at hmul
    have hfloor_eq : ⌊y₁⌋₊ = ⌊y₂⌋₊ := heq
    have hdiff_lt : |y₁ - y₂| < 1 := abs_sub_lt_iff.mpr
      ⟨by linarith [Nat.lt_floor_add_one y₁, hfloor_eq ▸ Nat.floor_le hy₂.le],
       by linarith [Nat.floor_le hy₁.le, hfloor_eq ▸ Nat.lt_floor_add_one y₂]⟩
    linarith
  have hcard : (R.card : ℝ) ≤ (⌊8 * (B : ℝ) ^ 2 * w⌋₊ : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card_of_injOn f hmaps hinj).trans_eq (Finset.card_range _)
  refine hcard.trans ?_; gcongr; exact Nat.floor_le (by positivity)

private theorem card_filter_dvd_Ico_le {X B d : ℕ} (hB : 0 < B) (hBd : B ≤ d) :
    (((Finset.Ico X (2 * X)).filter (fun q ↦ d ∣ q)).card : ℝ) ≤ 2 * (X : ℝ) / (B : ℝ) := by
  set S : Finset ℕ := (Finset.Ico X (2 * X)).filter (fun q ↦ d ∣ q); set M : ℕ := (2 * X - 1) / B
  have hmaps : Set.MapsTo (fun q ↦ q / d) S (Finset.Icc 1 M) := fun q hq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hq
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, (Nat.div_le_div_left hBd hB).trans (Nat.div_le_div_right (by omega))⟩
    by_contra hlt; dsimp only at hlt
    have hq0 : q = 0 := by
      rw [← Nat.mul_div_cancel' hq.2, Nat.lt_one_iff.mp (Nat.lt_of_not_ge hlt), mul_zero]
    omega
  have hinj : (S : Set ℕ).InjOn (fun q ↦ q / d) := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂; dsimp only at heq
    rw [← Nat.mul_div_cancel' hq₁.2, heq, Nat.mul_div_cancel' hq₂.2]
  have hcard : S.card ≤ M := by
    have h1 := Finset.card_le_card_of_injOn (fun q ↦ q / d) hmaps hinj
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at h1
  have hMB : (M : ℝ) * (B : ℝ) ≤ 2 * (X : ℝ) := by
    exact_mod_cast (Nat.div_mul_le_self (2 * X - 1) B).trans (Nat.sub_le _ _)
  exact (Nat.cast_le.mpr hcard).trans ((le_div_iff₀ (Nat.cast_pos.mpr hB)).mpr hMB)

private theorem dyadic_level_card_le {s μ δ α : ℝ} (hmd : 0 < μ + δ) (j k : ℕ) (R : Finset ℚ)
    (hR : ∀ r ∈ R, 2 ^ k ≤ r.den ∧ r.den < 2 * 2 ^ k ∧
      |α - (r : ℝ)| < ((2 ^ j : ℕ) : ℝ) ^ (-s) ∧
      ((2 ^ j : ℕ) : ℝ) ^ s < ((2 * 2 ^ k : ℕ) : ℝ) ^ (μ + δ)) :
    ((R.biUnion fun r ↦ (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun q ↦ r.den ∣ q)).card :
        ℝ) ≤ 16 * ((2 ^ k : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (1 - s) +
      4 * ((2 ^ j : ℕ) : ℝ) ^ (1 - s / (μ + δ)) := by
  set X : ℕ := 2 ^ j; set B : ℕ := 2 ^ k
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast Nat.pow_pos (by norm_num : 0 < 2)
  have hB_pos : 0 < B := Nat.pow_pos (by norm_num : 0 < 2)
  have hB_posR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  rcases R.eq_empty_or_nonempty with rfl | ⟨r₀, hr₀⟩
  · simp only [Finset.biUnion_empty, Finset.card_empty, Nat.cast_zero]; positivity
  · have hsum_le : ((R.biUnion fun r ↦
        (Finset.Ico X (2 * X)).filter (fun q ↦ r.den ∣ q)).card : ℝ) ≤
        ∑ r ∈ R, (((Finset.Ico X (2 * X)).filter (fun q ↦ r.den ∣ q)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hR_card := card_rat_ball_den_lt_le hB_pos (Real.rpow_pos_of_pos hX_pos _)
      (fun r hr ↦ ⟨(hR r hr).2.1, (hR r hr).2.2.1⟩)
    have hdiv_le : 2 * (X : ℝ) / (B : ℝ) ≤ 4 * (X : ℝ) ^ (1 - s / (μ + δ)) := by
      have hlt : (X : ℝ) ^ s < (2 * (B : ℝ)) ^ (μ + δ) := by
        have h1 := (hR r₀ hr₀).2.2.2; push_cast at h1; exact h1
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hX_pos.le s) hlt (one_div_pos.mpr hmd)
      rw [← Real.rpow_mul hX_pos.le, ← Real.rpow_mul (by positivity), mul_one_div_cancel hmd.ne',
        Real.rpow_one, mul_one_div] at hpow
      have h1 := mul_lt_mul_of_pos_left hpow (by positivity : 0 < 2 * (X : ℝ) / (B : ℝ))
      rw [show (2 * (X : ℝ) / (B : ℝ)) * (2 * (B : ℝ)) = 4 * (X : ℝ) by
          field_simp [hB_posR.ne']; norm_num,
        show 4 * (X : ℝ) = (4 * (X : ℝ) ^ (1 - s / (μ + δ))) * (X : ℝ) ^ (s / (μ + δ)) by
          rw [mul_assoc, ← Real.rpow_add hX_pos, sub_add_cancel, Real.rpow_one]] at h1
      exact (lt_of_mul_lt_mul_right h1 (Real.rpow_pos_of_pos hX_pos _).le).le
    calc ((R.biUnion fun r ↦ (Finset.Ico X (2 * X)).filter (fun q ↦ r.den ∣ q)).card : ℝ)
        ≤ ∑ _r ∈ R, (2 * (X : ℝ) / (B : ℝ)) :=
          hsum_le.trans (Finset.sum_le_sum fun r hr ↦ card_filter_dvd_Ico_le hB_pos (hR r hr).1)
      _ ≤ (8 * (B : ℝ) ^ 2 * (X : ℝ) ^ (-s) + 1) * (2 * (X : ℝ) / (B : ℝ)) := by
          rw [Finset.sum_const,
            nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hR_card (by positivity)
      _ = 16 * (B : ℝ) * ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-s)) + 2 * (X : ℝ) / (B : ℝ) := by
          rw [Real.rpow_one]; field_simp [hB_posR.ne']; ring
      _ ≤ 16 * (B : ℝ) * (X : ℝ) ^ (1 - s) + 4 * (X : ℝ) ^ (1 - s / (μ + δ)) := by
          rw [← Real.rpow_add hX_pos, ← sub_eq_add_neg]; linarith

private theorem dyadic_shell_card_le {α s μ δ β C₀ : ℝ} (hmd : 0 < μ + δ) (h2s : 2 - s ≤ β)
    (hC₀ : ∀ j : ℕ, (j + 1 : ℝ) ≤ C₀ * ((2 : ℝ) ^ (β - (1 - s / (μ + δ)))) ^ j)
    (j : ℕ) (R : ℕ → Finset ℚ)
    (hR : ∀ k r, r ∈ R k → 2 ^ k ≤ r.den ∧ r.den < 2 * 2 ^ k ∧
      |α - (r : ℝ)| < ((2 ^ j : ℕ) : ℝ) ^ (-s) ∧
      ((2 ^ j : ℕ) : ℝ) ^ s < ((2 * 2 ^ k : ℕ) : ℝ) ^ (μ + δ)) :
    (((Finset.range (j + 1)).biUnion fun k ↦ (R k).biUnion fun r ↦
        (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun q ↦ r.den ∣ q)).card : ℝ) ≤
      (32 + 4 * C₀) * ((2 : ℝ) ^ β) ^ j := by
  set X : ℕ := 2 ^ j; set β₁ : ℝ := 1 - s / (μ + δ)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast Nat.pow_pos (by norm_num : 0 < 2)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.one_le_pow j 2 (by norm_num)
  have hsum_le : (((Finset.range (j + 1)).biUnion fun k ↦ (R k).biUnion fun r ↦
      (Finset.Ico X (2 * X)).filter (fun q ↦ r.den ∣ q)).card : ℝ) ≤
      16 * (X : ℝ) ^ (1 - s) * (∑ k ∈ Finset.range (j + 1), ((2 ^ k : ℕ) : ℝ)) +
        (j + 1 : ℝ) * (4 * (X : ℝ) ^ β₁) := by
    have h1 : (((Finset.range (j + 1)).biUnion fun k ↦ (R k).biUnion fun r ↦
        (Finset.Ico X (2 * X)).filter (fun q ↦ r.den ∣ q)).card : ℝ) ≤
        ∑ k ∈ Finset.range (j + 1), (((R k).biUnion fun r ↦
          (Finset.Ico X (2 * X)).filter (fun q ↦ r.den ∣ q)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 := h1.trans (Finset.sum_le_sum fun k _ ↦ dyadic_level_card_le hmd j k (R k) (hR k))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show ∑ k ∈ Finset.range (j + 1), 16 * ((2 ^ k : ℕ) : ℝ) * (X : ℝ) ^ (1 - s) =
        16 * (X : ℝ) ^ (1 - s) * ∑ k ∈ Finset.range (j + 1), ((2 ^ k : ℕ) : ℝ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
      Nat.cast_add, Nat.cast_one] at h2
    exact h2
  have hgeom2 : ∑ k ∈ Finset.range (j + 1), ((2 ^ k : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
    have hmul := geom_sum_mul (2 : ℝ) (j + 1)
    rw [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] at hmul
    rw [show ∑ k ∈ Finset.range (j + 1), ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) - 1 by
      simpa using hmul, pow_succ']; dsimp only [X]; push_cast; linarith
  have hXrpow : ∀ γ : ℝ, (X : ℝ) ^ γ = ((2 : ℝ) ^ γ) ^ j := fun γ ↦ by
    dsimp only [X]; push_cast
    rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_natCast ((2 : ℝ) ^ γ) j,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  have hterm1 : 16 * (X : ℝ) ^ (1 - s) * (2 * (X : ℝ)) ≤ 32 * ((2 : ℝ) ^ β) ^ j := by
    have hpow : (X : ℝ) ^ (1 - s) * (X : ℝ) = (X : ℝ) ^ (2 - s) := by
      nth_rw 2 [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_add hX_pos, show 1 - s + 1 = 2 - s by ring]
    calc 16 * (X : ℝ) ^ (1 - s) * (2 * (X : ℝ)) = 32 * (X : ℝ) ^ (2 - s) := by rw [← hpow]; ring
      _ ≤ 32 * (X : ℝ) ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 h2s) (by norm_num)
      _ = 32 * ((2 : ℝ) ^ β) ^ j := by rw [hXrpow β]
  have hterm2 : (j + 1 : ℝ) * (4 * (X : ℝ) ^ β₁) ≤ 4 * C₀ * ((2 : ℝ) ^ β) ^ j := by
    calc (j + 1 : ℝ) * (4 * (X : ℝ) ^ β₁)
        ≤ (C₀ * ((2 : ℝ) ^ (β - β₁)) ^ j) * (4 * ((2 : ℝ) ^ β₁) ^ j) := by
          rw [hXrpow β₁]; exact mul_le_mul_of_nonneg_right (hC₀ j) (by positivity)
      _ = 4 * C₀ * ((2 : ℝ) ^ (β - β₁) * (2 : ℝ) ^ β₁) ^ j := by rw [mul_pow]; ring
      _ = 4 * C₀ * ((2 : ℝ) ^ β) ^ j := by rw [← Real.rpow_add (by norm_num), sub_add_cancel]
  have hcombined : 16 * (X : ℝ) ^ (1 - s) * (2 * (X : ℝ)) + (j + 1 : ℝ) * (4 * (X : ℝ) ^ β₁) ≤
      (32 + 4 * C₀) * ((2 : ℝ) ^ β) ^ j := by linarith
  exact (hsum_le.trans (by gcongr)).trans hcombined

/-! ### Uniform counting and growth theorems -/

/-- Uniform counting bound for `goodApproxDens α ε₁`: when `irrationalityMeasure α ≠ ⊤` and
`0 < ε₁ < (irrationalityMeasure α).toReal - 1`, there exists `C > 0` depending only on `α` and
`ε₁` such that `|(goodApproxDens α ε₁) ∩ [1, N]| ≤ C * N ^ (ε₁ / (μ(α) - 1))` for all
`N ≥ 1`. -/
theorem goodApproxDens_card_Icc_le {α ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hfin : irrationalityMeasure α ≠ ⊤)
    (hε₁_lt : ε₁ < (irrationalityMeasure α).toReal - 1) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      ((goodApproxDens α ε₁ ∩ Set.Icc 1 N).ncard : ℝ) ≤
        C * (N : ℝ) ^ (ε₁ / ((irrationalityMeasure α).toReal - 1)) := by
  classical
  set μ : ℝ := (irrationalityMeasure α).toReal; set s : ℝ := μ - ε₁; set β : ℝ := ε₁ / (μ - 1)
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hirr : Irrational α := irrational_of_one_lt_irrationalityMeasure (by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr (by linarith))
  have hμ_ge2 : 2 ≤ μ := by
    exact_mod_cast ENNReal.toReal_mono hfin (two_le_irrationalityMeasure hirr)
  have hμ1 : 0 < μ - 1 := by linarith
  have hβ_pos : 0 < β := div_pos hε₁ hμ1
  have h2s_le_β : 2 - s ≤ β := by
    have hdiff : β - (2 - s) = (μ - 2) * (μ - 1 - ε₁) / (μ - 1) := by
      dsimp only [β, s]; field_simp [hμ1.ne']; ring
    linarith [div_nonneg (mul_nonneg (sub_nonneg.mpr hμ_ge2) (sub_pos.mpr hε₁_lt).le) hμ1.le]
  set δ : ℝ := ε₁ / (2 * (μ - 1)); set β₁ : ℝ := 1 - s / (μ + δ)
  have hδ_pos : 0 < δ := div_pos hε₁ (by positivity); have hmd_pos : 0 < μ + δ := by linarith
  have hβ₁_lt : β₁ < β := by
    have h1 : δ * (μ - 1) = ε₁ / 2 := by dsimp only [δ]; field_simp [hμ1.ne']
    have hdiff : β - β₁ = (ε₁ / 2 + ε₁ * δ) / ((μ - 1) * (μ + δ)) := by
      dsimp only [β, β₁, s]; field_simp [hμ1.ne', hmd_pos.ne']; linarith
    linarith [div_pos (by positivity : 0 < ε₁ / 2 + ε₁ * δ) (mul_pos hμ1 hmd_pos)]
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := linear_le_rpow_two_mul (sub_pos.mpr hβ₁_lt)
  have hF_fin : {r : ℚ | |α - (r : ℝ)| < (r.den : ℝ) ^ (-(μ + δ))}.Finite :=
    finite_rat_of_gt_irrationalityMeasure (by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr (by linarith))
  set F : Finset ℚ := hF_fin.toFinset; set N_F : ℕ := F.sup (fun r ↦ ⌈|α - (r : ℝ)|⁻¹ ^ (1 / s)⌉₊)
  set ρ : ℝ := (2 : ℝ) ^ β
  have hρ_sub : 0 < ρ - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hβ_pos)
  refine ⟨(N_F : ℝ) + (32 + 4 * C₀) * (ρ / (ρ - 1)), by positivity, fun N hN ↦ ?_⟩
  have hR_fin : ∀ j k : ℕ, {r : ℚ | 2 ^ k ≤ r.den ∧ r.den < 2 * 2 ^ k ∧
      |α - (r : ℝ)| < ((2 ^ j : ℕ) : ℝ) ^ (-s) ∧
      ((2 ^ j : ℕ) : ℝ) ^ s < ((2 * 2 ^ k : ℕ) : ℝ) ^ (μ + δ)}.Finite := fun j k ↦
    ((Metric.isBounded_ball (x := α) (r := 1)).finite_setOf_rat_den_le (2 * 2 ^ k)).subset
      fun r ⟨_, hden, habs, _⟩ ↦ ⟨hden.le, by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
        have hX1 : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow j 2 (by norm_num)
        exact habs.trans_le (Real.rpow_le_one_of_one_le_of_nonpos hX1 (neg_nonpos.mpr hs_pos.le))⟩
  set J : ℕ := Nat.log 2 N; let R : ℕ → ℕ → Finset ℚ := fun j k ↦ (hR_fin j k).toFinset
  set S₂ : Finset ℕ := (Finset.range (J + 1)).biUnion fun j ↦ (Finset.range (j + 1)).biUnion
    fun k ↦ (R j k).biUnion fun r ↦ (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun q ↦ r.den ∣ q)
  have hsub : goodApproxDens α ε₁ ∩ Set.Icc 1 N ⊆
      ((Finset.Icc 1 N_F : Finset ℕ) : Set ℕ) ∪ (S₂ : Set ℕ) := by
    intro q ⟨hq, hq1, hqN⟩
    by_cases hq_le : q ≤ N_F
    · left; rw [Finset.mem_coe, Finset.mem_Icc]; exact ⟨hq1, hq_le⟩
    · right; push Not at hq_le
      obtain ⟨_, _, p, _, _, habs_lt⟩ := mem_goodApproxDens_iff.mp hq
      set r : ℚ := (p : ℚ) / (q : ℚ)
      have hdvd : r.den ∣ q := rat_den_dvd_of_div hq1
      have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
      have hr_abs_lt : |α - (r : ℝ)| < (q : ℝ) ^ (-s) := by
        rwa [show (r : ℝ) = (p : ℝ) / (q : ℝ) by simp [r]]
      have hr_not_F : r ∉ F := fun hrF ↦ by
        have habs_pos : 0 < |α - (r : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (hirr.ne_rat r))
        have h1 : (q : ℝ) ^ s < |α - (r : ℝ)|⁻¹ := by
          rw [Real.rpow_neg hq_posR.le] at hr_abs_lt
          exact (lt_inv_comm₀ (Real.rpow_pos_of_pos hq_posR s) habs_pos).mpr hr_abs_lt
        have h2 : (q : ℝ) < |α - (r : ℝ)|⁻¹ ^ (1 / s) := by
          have h3 := Real.rpow_lt_rpow (Real.rpow_nonneg hq_posR.le s) h1 (one_div_pos.mpr hs_pos)
          rwa [← Real.rpow_mul hq_posR.le, mul_one_div_cancel hs_pos.ne', Real.rpow_one] at h3
        have hceil_le : ⌈|α - (r : ℝ)|⁻¹ ^ (1 / s)⌉₊ ≤ N_F :=
          Finset.le_sup (f := fun r : ℚ ↦ ⌈|α - (r : ℝ)|⁻¹ ^ (1 / s)⌉₊) hrF
        have hq_le_NF : q ≤ N_F := (Nat.cast_le.mp (h2.le.trans (Nat.le_ceil _))).trans hceil_le
        omega
      have hr_ge : (r.den : ℝ) ^ (-(μ + δ)) ≤ |α - (r : ℝ)| := by
        by_contra hlt; push Not at hlt; exact hr_not_F (hF_fin.mem_toFinset.mpr hlt)
      have hq_lt_rden : (q : ℝ) ^ s < (r.den : ℝ) ^ (μ + δ) := by
        have hlt := hr_ge.trans_lt hr_abs_lt
        rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hq_posR.le] at hlt
        exact (inv_lt_inv₀ (by positivity) (by positivity)).mp hlt
      set j := Nat.log 2 q; set k := Nat.log 2 r.den
      have hj_lo : 2 ^ j ≤ q := Nat.pow_log_le_self 2 (by omega)
      have hk_lo : 2 ^ k ≤ r.den := Nat.pow_log_le_self 2 r.pos.ne'
      have hj_hi : q < 2 * 2 ^ j := by
        simpa [pow_succ'] using Nat.lt_pow_succ_log_self one_lt_two q
      have hk_hi : r.den < 2 * 2 ^ k := by
        simpa [pow_succ'] using Nat.lt_pow_succ_log_self one_lt_two r.den
      have hr_in_R : r ∈ R j k := by
        rw [Finite.mem_toFinset, mem_ofPred_eq]
        refine ⟨hk_lo, hk_hi, hr_abs_lt.trans_le (Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast hj_lo) (neg_nonpos.mpr hs_pos.le)), ?_⟩
        exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hj_lo) hs_pos.le).trans_lt
          (hq_lt_rden.trans (Real.rpow_lt_rpow (Nat.cast_nonneg _)
            (by exact_mod_cast hk_hi) hmd_pos))
      simp only [S₂, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        Finset.mem_Ico]
      exact ⟨j, Nat.lt_succ_of_le (Nat.log_mono_right hqN), k,
        Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_of_dvd hq1 hdvd)),
        r, hr_in_R, ⟨hj_lo, hj_hi⟩, hdvd⟩
  have hncard_le : ((goodApproxDens α ε₁ ∩ Set.Icc 1 N).ncard : ℝ) ≤ N_F + (S₂.card : ℝ) := by
    have h2 := (Set.ncard_le_ncard hsub
      ((Finset.finite_toSet _).union (Finset.finite_toSet _))).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel] at h2
    exact_mod_cast h2
  have hS₂_le : (S₂.card : ℝ) ≤ (32 + 4 * C₀) * (ρ / (ρ - 1)) * (N : ℝ) ^ β := by
    have hshell : (S₂.card : ℝ) ≤ ∑ j ∈ Finset.range (J + 1), (32 + 4 * C₀) * ρ ^ j :=
      (Nat.cast_le.mpr Finset.card_biUnion_le).trans (by
        rw [Nat.cast_sum]
        exact Finset.sum_le_sum fun j _ ↦ dyadic_shell_card_le hmd_pos h2s_le_β hC₀ j (R j)
          fun k r hr ↦ by rw [Finite.mem_toFinset, mem_ofPred_eq] at hr; exact hr)
    rw [← Finset.mul_sum] at hshell
    exact hshell.trans ((mul_le_mul_of_nonneg_left (geom_sum_two_rpow_le hβ_pos hN)
      (by positivity)).trans_eq (by ring))
  have hN_rpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ β := Real.one_le_rpow (by exact_mod_cast hN) hβ_pos.le
  calc ((goodApproxDens α ε₁ ∩ Set.Icc 1 N).ncard : ℝ) ≤ (N_F : ℝ) + (S₂.card : ℝ) := hncard_le
    _ ≤ ((N_F : ℝ) + (32 + 4 * C₀) * (ρ / (ρ - 1))) * (N : ℝ) ^ β := by
        nlinarith [show (0 : ℝ) ≤ (N_F : ℝ) from Nat.cast_nonneg N_F]

/-- One-indexed uniform version of Theorem 2.5: the constant `c > 0` depends
only on `α` and `ε₁` (uniformly across all valid `ε₂`). -/
theorem goodApproxDens_nth_growth_one_indexed_uniform {α ε₁ : ℝ} (hα : 0 < α) (hε₁ : 0 < ε₁)
    (hfin : irrationalityMeasure α ≠ ⊤) :
    ∃ c > 0, ∀ {ε₂ : ℝ}, 0 < ε₂ → ε₂ < 1 →
      1 + ε₁ / (1 - ε₂) < (irrationalityMeasure α).toReal →
      ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (1 / (1 - ε₂)) ≤ (Nat.nth (· ∈ goodApproxDens α ε₁) (n - 1) : ℝ) := by
  set μ : ℝ := (irrationalityMeasure α).toReal
  by_cases hε₁_lt : ε₁ < μ - 1
  · have hQ_inf : (goodApproxDens α ε₁).Infinite := goodApproxDens_infinite hα hε₁ hfin
    obtain ⟨C, hC_pos, hcard⟩ := goodApproxDens_card_Icc_le hε₁ hfin hε₁_lt
    set β : ℝ := ε₁ / (μ - 1); have hβ_pos : 0 < β := div_pos hε₁ (by linarith)
    set c : ℝ := (1 / C) ^ (1 / β)
    refine ⟨c, Real.rpow_pos_of_pos (one_div_pos.mpr hC_pos) _, fun {ε₂} hε₂0 hε₂1 hμ n hn1 ↦ ?_⟩
    set x : ℕ → ℕ := Nat.nth (· ∈ goodApproxDens α ε₁)
    have hx_inj : Function.Injective x := Nat.nth_injective hQ_inf
    set N : ℕ := x (n - 1)
    have hN_pos : 1 ≤ N := (mem_goodApproxDens_iff.mp (Nat.nth_mem_of_infinite hQ_inf _)).2.1
    have hsub : x '' (Finset.range n : Set ℕ) ⊆ goodApproxDens α ε₁ ∩ Set.Icc 1 N := by
      rintro q ⟨k, hk, rfl⟩; rw [Finset.mem_coe, Finset.mem_range] at hk
      exact ⟨Nat.nth_mem_of_infinite hQ_inf k,
        (mem_goodApproxDens_iff.mp (Nat.nth_mem_of_infinite hQ_inf k)).2.1,
        (Nat.nth_le_nth hQ_inf).mpr (by omega)⟩
    have hn_le_card : (n : ℝ) ≤ ((goodApproxDens α ε₁ ∩ Set.Icc 1 N).ncard : ℝ) := by
      have h1 := Set.ncard_le_ncard hsub ((Set.finite_Icc 1 N).inter_of_right _)
      rw [Set.ncard_image_of_injective _ hx_inj, Set.ncard_coe_finset, Finset.card_range] at h1
      exact_mod_cast h1
    have hN_ge : c * (n : ℝ) ^ (1 / β) ≤ (N : ℝ) := by
      have hdiv_le : (n : ℝ) / C ≤ (N : ℝ) ^ β :=
        (div_le_iff₀ hC_pos).mpr ((hn_le_card.trans (hcard N hN_pos)).trans_eq (mul_comm _ _))
      have h1 := Real.rpow_le_rpow (by positivity) hdiv_le (one_div_pos.mpr hβ_pos).le
      rw [← Real.rpow_mul (Nat.cast_nonneg N), mul_one_div_cancel hβ_pos.ne', Real.rpow_one] at h1
      rwa [show ((n : ℝ) / C) ^ (1 / β) = c * (n : ℝ) ^ (1 / β) by
        rw [div_eq_mul_one_div, Real.mul_rpow (Nat.cast_nonneg n) (one_div_pos.mpr hC_pos).le,
          mul_comm]] at h1
    have hβ_lt : β < 1 - ε₂ := (div_lt_iff₀ (by linarith : 0 < μ - 1)).mpr
      (by linarith [(div_lt_iff₀ (sub_pos.mpr hε₂1)).mp (by linarith : ε₁ / (1 - ε₂) < μ - 1)])
    have hrpow_le : (n : ℝ) ^ (1 / (1 - ε₂)) ≤ (n : ℝ) ^ (1 / β) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
        (one_div_le_one_div_of_le hβ_pos hβ_lt.le)
    exact (mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg (by positivity) _)).trans hN_ge
  · refine ⟨1, zero_lt_one, fun {ε₂} _ hε₂1 hμ _ _ ↦ ?_⟩
    exfalso; linarith [le_div_self hε₁.le (sub_pos.mpr hε₂1) (by linarith)]

/-- **Theorem 2.5 (`\label{thm:a}`, uniform constant)**: if `α, ε₁ > 0` and
`irrationalityMeasure α ≠ ⊤`, there exists `c > 0` depending only on `α` and `ε₁` such that for
every `ε₂ ∈ (0, 1)` with `1 + ε₁ / (1 - ε₂) < μ(α)` and every `n ≥ 1`,
`c * n ^ (1 / (1 - ε₂)) ≤ Nat.nth (· ∈ goodApproxDens α ε₁) n`. -/
theorem goodApproxDens_nth_growth_uniform {α ε₁ : ℝ} (hα : 0 < α) (hε₁ : 0 < ε₁)
    (hfin : irrationalityMeasure α ≠ ⊤) :
    ∃ c > 0, ∀ {ε₂ : ℝ}, 0 < ε₂ → ε₂ < 1 →
      1 + ε₁ / (1 - ε₂) < (irrationalityMeasure α).toReal →
      ∀ n : ℕ, 1 ≤ n →
        c * (n : ℝ) ^ (1 / (1 - ε₂)) ≤ (Nat.nth (· ∈ goodApproxDens α ε₁) n : ℝ) := by
  have hQ_inf : (goodApproxDens α ε₁).Infinite := goodApproxDens_infinite hα hε₁ hfin
  obtain ⟨c, hc_pos, hgrowth⟩ := goodApproxDens_nth_growth_one_indexed_uniform hα hε₁ hfin
  exact ⟨c, hc_pos, fun {ε₂} hε₂0 hε₂1 hμ n hn1 ↦ (hgrowth hε₂0 hε₂1 hμ n hn1).trans
    (Nat.cast_le.mpr ((Nat.nth_le_nth hQ_inf).mpr (Nat.sub_le n 1)))⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `goodApproxDens_nth_growth_uniform`
at `α = Real.goldenRatio` and `ε₁ = 1 / 4` (where `μ(Real.goldenRatio) = 2`), instantiating the
same constant `c > 0` simultaneously across valid `ε₂` such as `ε₂ = 1 / 2`. -/
theorem goodApproxDens_nth_growth_uniform_goldenRatio :
    0 < Real.goldenRatio ∧
      irrationalityMeasure Real.goldenRatio ≠ ⊤ ∧
      1 + (1 / 4 : ℝ) / (1 - (1 / 2 : ℝ)) <
        (irrationalityMeasure Real.goldenRatio).toReal ∧
      ∃ c > 0, ∀ {ε₂ : ℝ}, 0 < ε₂ → ε₂ < 1 →
        1 + (1 / 4 : ℝ) / (1 - ε₂) < (irrationalityMeasure Real.goldenRatio).toReal →
        ∀ n : ℕ, 1 ≤ n →
          c * (n : ℝ) ^ (1 / (1 - ε₂)) ≤
            (Nat.nth (· ∈ goodApproxDens Real.goldenRatio (1 / 4)) n : ℝ) := by
  have hμ_eq : irrationalityMeasure Real.goldenRatio = 2 := by
    rw [irrationalityMeasure_def, ← Real.ofContFract_one_one,
      Real.irrationalityExponent_ofContFract_one_one]
  have hfin : irrationalityMeasure Real.goldenRatio ≠ ⊤ := by
    rw [hμ_eq]; exact ENNReal.ofNat_ne_top
  have hhalf : 1 + (1 / 4 : ℝ) / (1 - (1 / 2 : ℝ)) <
      (irrationalityMeasure Real.goldenRatio).toReal := by
    rw [hμ_eq, ENNReal.toReal_ofNat]; norm_num
  exact ⟨Real.goldenRatio_pos, hfin, hhalf,
    goodApproxDens_nth_growth_uniform Real.goldenRatio_pos (by norm_num) hfin⟩

end Papers.arxiv_2208_13356
