module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Karner, Vladimir Kazeev, Philipp
   Christian Petersen, "Limitations of neural network training due to numerical instability of
   backpropagation", arXiv:2210.00805 (v4), https://arxiv.org/abs/2210.00805. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Arithmetic, Cancellation Example, and Finite-Precision ANNs

Formalization of the floating-point arithmetic grid (`\label{eq:defOfM}`, `intro.tex:52–55`),
round-to-nearest operations (`\label{eq:floating-point-ops}`, `intro.tex:61–66`), machine-epsilon
accuracy (`\label{eq:machine-eps-accuracy}`, `intro.tex:74–80`), matrix-product cancellation
example (`\label{eq:example}`, `intro.tex:135–154`), and finite-precision neural network
realization (`\label{eq:NetworkSchemeFinitePrecision}`, `appendix.tex:19–33`) from Section 1.1–1.2
and Appendix A.1 of Karner, Kazeev, and Petersen (`arXiv:2210.00805v4`).

## Main declarations

- Floating-point grid and rounding: `fpGrid`, `IsNearestIn`, `machineEps`, `machineEps_def`,
  `maxFpGrid`, `zero_mem_fpGrid`, `fpGrid_nonempty`, `fpGrid_finite`,
  `exists_isNearestIn_fpGrid`, `maxFpGrid_mem_fpGrid`, `le_maxFpGrid_of_mem_fpGrid`,
  `isNearestIn_fpGrid_abs_sub_le`, `isFloatRound_of_isNearestIn_fpGrid`,
  `isNearestIn_fpGrid_ge_maxFpGrid`, `isNearestIn_fpGrid_add_absorb_of_lt`,
  `isNearestIn_fpGrid_add_absorb`, `exists_flOps_fpGrid`.
- Matrix-product example: `matProdExampleANN`, `inDim_matProdExampleANN`,
  `outDim_matProdExampleANN`, `length_matProdExampleANN`, `matProdExample_realize_single_err`,
  `matProdExample_realize_sub_zero`.
- Finite-precision realization: `flRowSum`, `flMulVec`,
  `AffineLayer.evalFP`, `ANNChain.realizeFP`, `realizeFP`, `evalFP_apply`,
  `ANNChain.realizeFP_single`, `ANNChain.realizeFP_cons`, `realizeFP_mk`.
-/

public section

namespace Papers.arxiv_2210_00805

open NeuralNetwork FloatingPoint


/-! ### 1. Floating-Point Grid and Round-to-Nearest Arithmetic -/

/-- Normalized base-`b`, `p`-digit floating-point number grid with exponent range
`[eMin, eMax]` and explicit `0`. -/
@[expose] def fpGrid (b p : ℕ) (eMin eMax : ℤ) : Set ℝ :=
  {0} ∪ {x : ℝ | ∃ (neg : Bool) (e : ℤ) (c : Fin p → ℕ) (hp : 0 < p),
    eMin ≤ e ∧ e ≤ eMax ∧ 1 ≤ c ⟨0, hp⟩ ∧ (∀ k, c k < b) ∧
    x = (if neg then (-1 : ℝ) else 1) * (b : ℝ) ^ e *
      ∑ k : Fin p, (b : ℝ) ^ (-(k : ℤ)) * (c k : ℝ)}

/-- Predicate asserting that `s ∈ M` is a nearest element of `M` to `y`. -/
@[expose] def IsNearestIn (M : Set ℝ) (y s : ℝ) : Prop := s ∈ M ∧ ∀ m ∈ M, |s - y| ≤ |m - y|

/-- Machine epsilon `ε = (1 / 2) * b^(1 - p)` for radix `b` and precision `p`. -/
noncomputable def machineEps (b p : ℕ) : ℝ := (1 / 2 : ℝ) * (b : ℝ) ^ (1 - (p : ℤ))

lemma machineEps_def (b p : ℕ) : machineEps b p = (1 / 2 : ℝ) * (b : ℝ) ^ (1 - (p : ℤ)) := by
  unfold machineEps; rfl

/-- Largest positive element `((b - b^(1 - p)) * b^eMax)` of `fpGrid b p eMin eMax`. -/
noncomputable def maxFpGrid (b p : ℕ) (eMax : ℤ) : ℝ :=
  ((b : ℝ) - (b : ℝ) ^ (1 - (p : ℤ))) * (b : ℝ) ^ eMax

/-- Zero belongs to every floating-point grid `fpGrid b p eMin eMax`. -/
theorem zero_mem_fpGrid (b p : ℕ) (eMin eMax : ℤ) : (0 : ℝ) ∈ fpGrid b p eMin eMax := Or.inl rfl

/-- Every floating-point grid `fpGrid b p eMin eMax` is nonempty. -/
theorem fpGrid_nonempty (b p : ℕ) (eMin eMax : ℤ) : (fpGrid b p eMin eMax).Nonempty :=
  ⟨0, zero_mem_fpGrid b p eMin eMax⟩

/-- Every floating-point grid `fpGrid b p eMin eMax` is a finite subset of `ℝ`. -/
theorem fpGrid_finite (b p : ℕ) (eMin eMax : ℤ) : (fpGrid b p eMin eMax).Finite := by classical
  let f : Bool × ℤ × (Fin p → Fin b) → ℝ := fun t ↦
    (if t.1 then (-1 : ℝ) else 1) * (b : ℝ) ^ t.2.1 *
      ∑ k : Fin p, (b : ℝ) ^ (-(k : ℤ)) * ((t.2.2 k : ℕ) : ℝ)
  have hfin : ((Set.univ : Set Bool) ×ˢ (↑(Finset.Icc eMin eMax) : Set ℤ) ×ˢ
      (Set.univ : Set (Fin p → Fin b))).Finite :=
    Set.finite_univ.prod ((Finset.finite_toSet _).prod Set.finite_univ)
  refine (Set.finite_singleton (0 : ℝ)).union ((hfin.image f).subset ?_)
  rintro x ⟨neg, e, c, _, he1, he2, _, hc, rfl⟩
  exact ⟨(neg, e, fun k ↦ ⟨c k, hc k⟩), by simp [he1, he2], rfl⟩

/-- Existence of a nearest element in `fpGrid b p eMin eMax` for every `y : ℝ`. -/
theorem exists_isNearestIn_fpGrid (b p : ℕ) (eMin eMax : ℤ) (y : ℝ) :
    ∃ s, IsNearestIn (fpGrid b p eMin eMax) y s := by
  classical
  have hfin := fpGrid_finite b p eMin eMax
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image hfin.toFinset (fun m ↦ |m - y|)
    ⟨0, (Set.Finite.mem_toFinset hfin).mpr (zero_mem_fpGrid b p eMin eMax)⟩
  exact ⟨s, (Set.Finite.mem_toFinset hfin).mp hs,
    fun m hm ↦ hmin m ((Set.Finite.mem_toFinset hfin).mpr hm)⟩

private lemma zpow_b_pos {b : ℕ} (hb : 2 ≤ b) (k : ℤ) : (0 : ℝ) < (b : ℝ) ^ k :=
  zpow_pos (by exact_mod_cast (by omega : 0 < b)) k

private lemma digit_sum_lt_pow : ∀ (p b : ℕ) (c : Fin p → ℕ),
    (∀ k, c k < b) → ∑ k : Fin p, c k * b ^ (p - 1 - k.val) < b ^ p
  | 0, _, _, _ => by simp
  | p + 1, b, c, hc => by
    rw [Fin.sum_univ_succ]; have h0 : c 0 * b ^ p ≤ (b - 1) * b ^ p :=
      Nat.mul_le_mul_right (b ^ p) (Nat.le_pred_of_lt (hc 0))
    have htail : ∑ i : Fin p, c i.succ * b ^ (p + 1 - 1 - i.succ.val) < b ^ p := by
      have hsub : ∀ i : Fin p, p + 1 - 1 - i.succ.val = p - 1 - i.val := fun i ↦ by simp; omega
      simp_rw [hsub]; exact digit_sum_lt_pow p b (fun i ↦ c i.succ) (fun i ↦ hc i.succ)
    have hsplit : (b - 1) * b ^ p + b ^ p = b ^ (p + 1) := by
      cases b with
      | zero => exact absurd (hc ⟨0, Nat.succ_pos p⟩) (Nat.not_lt_zero _)
      | succ b' => simp [pow_succ', add_mul, one_mul]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel] at htail ⊢; omega

private lemma nat_digits_reconstruct : ∀ (p b m : ℕ), 0 < b →
    ∑ k : Fin p, ((m / b ^ (p - 1 - k.val)) % b) * b ^ (p - 1 - k.val) = m % b ^ p
  | 0, _, _, _ => by simp [Nat.mod_one]
  | p + 1, b, m, hb => by
    rw [Fin.sum_univ_castSucc]; have hlast : ((m / b ^ (p + 1 - 1 - (Fin.last p).val)) % b) *
        b ^ (p + 1 - 1 - (Fin.last p).val) = m % b := by simp
    have hinit : ∑ i : Fin p, ((m / b ^ (p + 1 - 1 - i.castSucc.val)) % b) *
        b ^ (p + 1 - 1 - i.castSucc.val) =
        (∑ i : Fin p, (((m / b) / b ^ (p - 1 - i.val)) % b) * b ^ (p - 1 - i.val)) * b := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp : p + 1 - 1 - i.castSucc.val = (p - 1 - i.val) + 1 := by
        simp only [Fin.val_castSucc]; omega
      rw [hexp, pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
        Nat.div_div_eq_div_mul, mul_comm (b ^ (p - 1 - i.val)) b]; ring
    rw [hlast, hinit, nat_digits_reconstruct p b (m / b) hb, pow_succ']
    have hlt : ((m / b) % b ^ p) * b + m % b < b * b ^ p := by
      have h1 := Nat.mod_lt (m / b) (Nat.pow_pos hb : 0 < b ^ p)
      have h2 := Nat.mod_lt m hb; nlinarith
    have heq : m = (b * b ^ p) * ((m / b) / b ^ p) + (((m / b) % b ^ p) * b + m % b) := by
      calc m = m % b + b * (m / b) := (Nat.mod_add_div m b).symm
        _ = m % b + b * ((m / b) % b ^ p + b ^ p * ((m / b) / b ^ p)) := by
              conv_lhs => rw [← Nat.mod_add_div (m / b) (b ^ p)]
        _ = (b * b ^ p) * ((m / b) / b ^ p) + (((m / b) % b ^ p) * b + m % b) := by ring
    conv_rhs => rw [heq]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma digit_sum_real_eq {b p : ℕ} (hb : 2 ≤ b) (e : ℤ) (c : Fin p → ℕ) :
    (b : ℝ) ^ e * ∑ k : Fin p, (b : ℝ) ^ (-(k : ℤ)) * (c k : ℝ) =
      ((∑ k : Fin p, c k * b ^ (p - 1 - k.val) : ℕ) : ℝ) * (b : ℝ) ^ (e - ((p : ℤ) - 1)) := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.cast_mul, Nat.cast_pow, ← zpow_natCast,
    show ((p - 1 - k.val : ℕ) : ℤ) = (p : ℤ) - 1 - (k : ℤ) by omega, ← mul_assoc, ← zpow_add₀ hb0,
    show e + -(k : ℤ) = ((p : ℤ) - 1 - (k : ℤ)) + (e - ((p : ℤ) - 1)) by ring,
    zpow_add₀ hb0]; ring

private lemma mem_fpGrid_iff_significand {b p : ℕ} {eMin eMax : ℤ}
    (hb : 2 ≤ b) (hp : 1 ≤ p) {x : ℝ} :
    x ∈ fpGrid b p eMin eMax ↔ x = 0 ∨ ∃ (neg : Bool) (e : ℤ) (m : ℕ),
      eMin ≤ e ∧ e ≤ eMax ∧ b ^ (p - 1) ≤ m ∧ m < b ^ p ∧
      x = (if neg then (-1 : ℝ) else 1) * (m : ℝ) * (b : ℝ) ^ (e - ((p : ℤ) - 1)) := by
  have hb0 : 0 < b := by omega
  constructor
  · rintro (rfl | ⟨neg, e, c, _, he1, he2, hc0, hc, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨neg, e, ∑ k : Fin p, c k * b ^ (p - 1 - k.val), he1, he2, ?_,
        digit_sum_lt_pow p b c hc, by rw [mul_assoc, digit_sum_real_eq hb e c, mul_assoc]⟩
      have hle := Finset.single_le_sum
        (f := fun k : Fin p ↦ c k * b ^ (p - 1 - k.val)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨0, hp⟩ : Fin p))
      exact le_trans (by simpa using Nat.mul_le_mul_right (b ^ (p - 1)) hc0) hle
  · rintro (rfl | ⟨neg, e, m, he1, he2, hm1, hm2, rfl⟩)
    · exact Or.inl rfl
    · let c : Fin p → ℕ := fun k ↦ (m / b ^ (p - 1 - k.val)) % b
      have hrec : ∑ k : Fin p, c k * b ^ (p - 1 - k.val) = m := by
        rw [nat_digits_reconstruct p b m hb0, Nat.mod_eq_of_lt hm2]
      refine Or.inr ⟨neg, e, c, hp, he1, he2, ?_, fun k ↦ Nat.mod_lt _ hb0,
        by rw [mul_assoc, ← hrec, ← digit_sum_real_eq hb e c, mul_assoc]⟩
      dsimp [c]; have hq_pos : 1 ≤ m / b ^ (p - 1) :=
        (Nat.le_div_iff_mul_le (Nat.pow_pos hb0)).mpr (by simpa using hm1)
      have hq_lt : m / b ^ (p - 1) < b := by
        refine (Nat.div_lt_iff_lt_mul (Nat.pow_pos hb0)).mpr ?_
        rwa [← pow_succ', show p - 1 + 1 = p by omega]
      rwa [Nat.mod_eq_of_lt hq_lt]

private lemma pos_mem_fpGrid_significand {b p : ℕ} {eMin eMax : ℤ}
    (hb : 2 ≤ b) (hp : 1 ≤ p) {x : ℝ} (hx_mem : x ∈ fpGrid b p eMin eMax) (hx_pos : 0 < x) :
    ∃ (e : ℤ) (m : ℕ), eMin ≤ e ∧ e ≤ eMax ∧ b ^ (p - 1) ≤ m ∧ m < b ^ p ∧
      x = (m : ℝ) * (b : ℝ) ^ (e - ((p : ℤ) - 1)) := by
  rcases (mem_fpGrid_iff_significand hb hp).mp hx_mem with
    rfl | ⟨neg, e, m, he1, he2, hm1, hm2, rfl⟩
  · linarith
  · cases neg
    · exact ⟨e, m, he1, he2, hm1, hm2, by simp⟩
    · simp only [↓reduceIte] at hx_pos
      have : 0 ≤ (m : ℝ) * (b : ℝ) ^ (e - ((p : ℤ) - 1)) := by positivity
      linarith

private lemma significand_mem_fpGrid {b p : ℕ} {eMin eMax : ℤ}
    (hb : 2 ≤ b) (hp : 1 ≤ p) (neg : Bool) {e : ℤ} (he1 : eMin ≤ e) (he2 : e ≤ eMax)
    {m : ℕ} (hm1 : b ^ (p - 1) ≤ m) (hm2 : m < b ^ p) :
    (if neg then (-1 : ℝ) else 1) * (m : ℝ) * (b : ℝ) ^ (e - ((p : ℤ) - 1)) ∈
      fpGrid b p eMin eMax :=
  (mem_fpGrid_iff_significand hb hp).mpr (Or.inr ⟨neg, e, m, he1, he2, hm1, hm2, rfl⟩)

private lemma maxFpGrid_significand_eq {b p : ℕ} (hb : 2 ≤ b) (eMax : ℤ) :
    ((b ^ p - 1 : ℕ) : ℝ) * (b : ℝ) ^ (eMax - ((p : ℤ) - 1)) = maxFpGrid b p eMax := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [Nat.cast_sub (Nat.one_le_pow p b (by omega)), Nat.cast_pow, Nat.cast_one,
    maxFpGrid, sub_mul, sub_mul, ← zpow_natCast, ← zpow_add₀ hb0, ← zpow_one_add₀ hb0,
    one_mul, ← zpow_add₀ hb0]
  congr 1 <;> [congr 1; congr 1] <;> ring

/-- The maximum grid value `maxFpGrid b p eMax` belongs to `fpGrid b p eMin eMax`. -/
theorem maxFpGrid_mem_fpGrid {b p : ℕ} {eMin eMax : ℤ}
    (hb : 2 ≤ b) (hp : 1 ≤ p) (he : eMin ≤ eMax) : maxFpGrid b p eMax ∈ fpGrid b p eMin eMax := by
  have hlt : b ^ (p - 1) < b ^ p := Nat.pow_lt_pow_right (by omega) (by omega)
  have hmem := significand_mem_fpGrid (eMin := eMin) hb hp false he le_rfl (by omega)
    (Nat.sub_lt (Nat.pow_pos (by omega)) zero_lt_one)
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hmem
  rwa [maxFpGrid_significand_eq hb eMax] at hmem

private lemma maxFpGrid_nonneg {b p : ℕ} (hb : 2 ≤ b) (eMax : ℤ) : 0 ≤ maxFpGrid b p eMax := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have h1 := zpow_le_zpow_right₀ hb1 (show 1 - (p : ℤ) ≤ 1 by omega); rw [zpow_one] at h1
  exact mul_nonneg (sub_nonneg.mpr h1) (le_of_lt (zpow_b_pos hb eMax))

/-- Every element of `fpGrid b p eMin eMax` is bounded above by `maxFpGrid b p eMax`. -/
theorem le_maxFpGrid_of_mem_fpGrid {b p : ℕ} {eMin eMax : ℤ}
    (hb : 2 ≤ b) {x : ℝ} (hx : x ∈ fpGrid b p eMin eMax) : x ≤ maxFpGrid b p eMax := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rcases hx with hx0 | ⟨_, _, _, hp, _⟩
    · rw [Set.mem_singleton_iff.mp hx0]; exact maxFpGrid_nonneg hb eMax
    · omega
  rcases (mem_fpGrid_iff_significand hb (Nat.one_le_iff_ne_zero.mpr hp0)).mp hx with
    rfl | ⟨neg, e, m, _, he2, _, hm2, rfl⟩
  · exact maxFpGrid_nonneg hb eMax
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hm_le : (m : ℝ) ≤ ((b ^ p - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_pred_of_lt hm2
  have hz_le := zpow_le_zpow_right₀ hb1 (show e - ((p : ℤ) - 1) ≤ eMax - ((p : ℤ) - 1) by omega)
  have hsign : (if neg then (-1 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
  have h1 : (if neg then (-1 : ℝ) else 1) * (m : ℝ) ≤ ((b ^ p - 1 : ℕ) : ℝ) := by
    simpa using mul_le_mul hsign hm_le (Nat.cast_nonneg m) zero_le_one
  have hprod := mul_le_mul h1 hz_le (le_of_lt (zpow_b_pos hb _)) (Nat.cast_nonneg _)
  rwa [maxFpGrid_significand_eq hb eMax] at hprod

private lemma neg_mem_fpGrid {b p : ℕ} {eMin eMax : ℤ} {x : ℝ}
    (hx : x ∈ fpGrid b p eMin eMax) : -x ∈ fpGrid b p eMin eMax := by
  rcases hx with rfl | ⟨neg, e, c, hp, he1, he2, hc0, hc, rfl⟩
  · simp [zero_mem_fpGrid]
  · refine Or.inr ⟨!neg, e, c, hp, he1, he2, hc0, hc, ?_⟩; cases neg <;> simp

private lemma isNearestIn_fpGrid_neg {b p : ℕ} {eMin eMax : ℤ} {y s : ℝ}
    (hs : IsNearestIn (fpGrid b p eMin eMax) y s) :
    IsNearestIn (fpGrid b p eMin eMax) (-y) (-s) := by
  refine ⟨neg_mem_fpGrid hs.1, fun m hm ↦ ?_⟩
  rw [show |-s - -y| = |s - y| by rw [← abs_neg]; congr 1; ring,
    show |m - -y| = |-m - y| by rw [← abs_neg]; congr 1; ring]
  exact hs.2 (-m) (neg_mem_fpGrid hm)

private lemma isNearestIn_fpGrid_abs_sub_le_log {b p : ℕ} {eMin eMax : ℤ} {y s : ℝ}
    (hb : 2 ≤ b) (hp : 1 ≤ p) (hy_low : (b : ℝ) ^ eMin ≤ y) (hy_high : y ≤ maxFpGrid b p eMax)
    (hs : IsNearestIn (fpGrid b p eMin eMax) y s) :
    |s - y| ≤ machineEps b p * (b : ℝ) ^ Int.log b y := by
  have hb_nat : 1 < b := by omega
  have hb1' : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (b : ℝ) ≠ 0 := by linarith
  have hy_pos : 0 < y := lt_of_lt_of_le (zpow_b_pos hb eMin) hy_low; let e : ℤ := Int.log b y
  have he_low : eMin ≤ e := (Int.zpow_le_iff_le_log hb_nat hy_pos).mp hy_low
  have hy_lt_succ : y < (b : ℝ) ^ (e + 1) := Int.lt_zpow_succ_log_self hb_nat y
  have he_le_y : (b : ℝ) ^ e ≤ y := Int.zpow_log_le_self hb_nat hy_pos
  have he_high : e ≤ eMax := by
    by_contra hgt; push Not at hgt
    have h1 := zpow_le_zpow_right₀ hb1' (show eMax + 1 ≤ e by omega)
    have h2 : maxFpGrid b p eMax < (b : ℝ) ^ (eMax + 1) := by
      rw [maxFpGrid, zpow_add₀ hb0, zpow_one]
      have := zpow_b_pos hb (1 - (p : ℤ)); have := zpow_b_pos hb eMax; nlinarith
    linarith
  let z : ℝ := y * (b : ℝ) ^ ((p : ℤ) - 1 - e); have hz_low : (b : ℝ) ^ (p - 1) ≤ z := by
    rw [← zpow_natCast, show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega]
    have hmul := mul_le_mul_of_nonneg_right he_le_y (le_of_lt (zpow_b_pos hb ((p : ℤ) - 1 - e)))
    rwa [← zpow_add₀ hb0, show e + ((p : ℤ) - 1 - e) = (p : ℤ) - 1 by ring] at hmul
  have hz_high : z < (b : ℝ) ^ p := by
    rw [← zpow_natCast]
    have hmul := mul_lt_mul_of_pos_right hy_lt_succ (zpow_b_pos hb ((p : ℤ) - 1 - e))
    rwa [← zpow_add₀ hb0, show e + 1 + ((p : ℤ) - 1 - e) = (p : ℤ) by ring] at hmul
  let k : ℕ := Nat.floor z
  have hz_nonneg : 0 ≤ z := le_trans (pow_nonneg (by positivity) _) hz_low
  have hk_low : b ^ (p - 1) ≤ k := Nat.le_floor (by simpa using hz_low)
  have hk_high : k < b ^ p := (Nat.floor_lt hz_nonneg).mpr (by simpa using hz_high)
  have hk_le_z : (k : ℝ) ≤ z := Nat.floor_le hz_nonneg
  have hz_lt_k1 : z < (k : ℝ) + 1 := Nat.lt_floor_add_one z
  have hy_eq : y = z * (b : ℝ) ^ (e - ((p : ℤ) - 1)) := by
    dsimp [z]; rw [mul_assoc, ← zpow_add₀ hb0,
      show (p : ℤ) - 1 - e + (e - ((p : ℤ) - 1)) = 0 by ring, zpow_zero, mul_one]
  suffices hgrid : ∃ m₀ ∈ fpGrid b p eMin eMax, |m₀ - y| ≤ machineEps b p * (b : ℝ) ^ e by
    obtain ⟨m₀, hm₀, hbound⟩ := hgrid; exact le_trans (hs.2 m₀ hm₀) hbound
  have hhalf_step : ∀ {d : ℝ}, 0 ≤ d → d ≤ 1 / 2 →
      d * (b : ℝ) ^ (e - ((p : ℤ) - 1)) ≤ machineEps b p * (b : ℝ) ^ e := by
    intro d _ hd
    have h1 := mul_le_mul_of_nonneg_right hd (le_of_lt (zpow_b_pos hb (e - ((p : ℤ) - 1))))
    have h2 : (1 / 2 : ℝ) * (b : ℝ) ^ (e - ((p : ℤ) - 1)) = machineEps b p * (b : ℝ) ^ e := by
      rw [machineEps, mul_assoc, ← zpow_add₀ hb0]; congr 2; ring
    linarith
  by_cases hhalf : z - (k : ℝ) ≤ 1 / 2
  · refine ⟨(k : ℝ) * (b : ℝ) ^ (e - ((p : ℤ) - 1)),
      by simpa using significand_mem_fpGrid hb hp false he_low he_high hk_low hk_high, ?_⟩
    conv_lhs => rw [hy_eq]; rw [← sub_mul, abs_mul, abs_of_pos (zpow_b_pos hb _),
      abs_of_nonpos (sub_nonpos.mpr hk_le_z), neg_sub]
    exact hhalf_step (sub_nonneg.mpr hk_le_z) hhalf
  · push Not at hhalf
    have hk1_bound : |((k : ℝ) + 1) * (b : ℝ) ^ (e - ((p : ℤ) - 1)) - y| ≤
        machineEps b p * (b : ℝ) ^ e := by
      conv_lhs => rw [hy_eq]; rw [← sub_mul, abs_mul, abs_of_pos (zpow_b_pos hb _),
        abs_of_nonneg (sub_nonneg.mpr (le_of_lt hz_lt_k1))]
      exact hhalf_step (sub_nonneg.mpr (le_of_lt hz_lt_k1)) (by linarith)
    by_cases hk1_lt : k + 1 < b ^ p
    · refine ⟨((k + 1 : ℕ) : ℝ) * (b : ℝ) ^ (e - ((p : ℤ) - 1)),
        by simpa using significand_mem_fpGrid hb hp false he_low he_high (by omega) hk1_lt,
        by simpa [Nat.cast_add] using hk1_bound⟩
    · have hk1_eq : k + 1 = b ^ p := by omega
      by_cases he_lt : e < eMax
      · have hmem_next : ((b ^ (p - 1) : ℕ) : ℝ) * (b : ℝ) ^ ((e + 1) - ((p : ℤ) - 1)) ∈
            fpGrid b p eMin eMax := by
          have h := significand_mem_fpGrid (eMin := eMin) (eMax := eMax) (e := e + 1) hb hp false
            (by omega) (by omega) le_rfl (Nat.pow_lt_pow_right (by omega) (by omega))
          simpa using h
        refine ⟨((b ^ (p - 1) : ℕ) : ℝ) * (b : ℝ) ^ ((e + 1) - ((p : ℤ) - 1)), hmem_next, ?_⟩
        have heq : ((b ^ (p - 1) : ℕ) : ℝ) * (b : ℝ) ^ ((e + 1) - ((p : ℤ) - 1)) =
            ((k : ℝ) + 1) * (b : ℝ) ^ (e - ((p : ℤ) - 1)) := by
          have hk1r : (k : ℝ) + 1 = (b : ℝ) ^ p := by exact_mod_cast hk1_eq
          rw [hk1r, Nat.cast_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hb0, ← zpow_add₀ hb0,
            show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega]; congr 1; ring
        rwa [heq]
      · exfalso
        have he_eq : e = eMax := by omega
        subst he_eq; have hz_le_max : z ≤ (b : ℝ) ^ p - 1 := by
          have hmul := mul_le_mul_of_nonneg_right hy_high
            (le_of_lt (zpow_b_pos hb ((p : ℤ) - 1 - e)))
          have heq_rhs : maxFpGrid b p e * (b : ℝ) ^ ((p : ℤ) - 1 - e) = (b : ℝ) ^ p - 1 := by
            simp only [maxFpGrid, sub_mul, ← zpow_add₀ hb0, ← zpow_one_add₀ hb0, ← zpow_natCast]
            rw [show 1 + e + ((p : ℤ) - 1 - e) = (p : ℤ) by ring,
              show 1 - (p : ℤ) + e + ((p : ℤ) - 1 - e) = 0 by ring, zpow_zero]
          rwa [heq_rhs] at hmul
        have : (k : ℝ) + 1 = (b : ℝ) ^ p := by exact_mod_cast hk1_eq
        linarith

private lemma isNearestIn_fpGrid_abs_sub_le_pos {b p : ℕ} {eMin eMax : ℤ} {y s : ℝ}
    (hb : 2 ≤ b) (hp : 1 ≤ p) (hy_low : (b : ℝ) ^ eMin ≤ y) (hy_high : y ≤ maxFpGrid b p eMax)
    (hs : IsNearestIn (fpGrid b p eMin eMax) y s) : |s - y| ≤ machineEps b p * y := by
  have hy_pos : 0 < y := lt_of_lt_of_le (zpow_b_pos hb eMin) hy_low
  have hlog := isNearestIn_fpGrid_abs_sub_le_log hb hp hy_low hy_high hs
  have he_le : (b : ℝ) ^ Int.log b y ≤ y := Int.zpow_log_le_self (by omega) hy_pos
  have hmul := mul_le_mul_of_nonneg_left he_le (show 0 ≤
    machineEps b p by unfold machineEps; positivity)
  exact le_trans hlog hmul

/-- Relative accuracy bound `|s - y| ≤ machineEps b p * |y|` for round-to-nearest in
`fpGrid b p eMin eMax` within the normal exponent range. -/
theorem isNearestIn_fpGrid_abs_sub_le {b p : ℕ} {eMin eMax : ℤ} {y s : ℝ}
    (hb : 2 ≤ b) (hp : 1 ≤ p) (_he : eMin ≤ eMax)
    (hy_low : (b : ℝ) ^ eMin ≤ |y|) (hy_high : |y| ≤ maxFpGrid b p eMax)
    (hs : IsNearestIn (fpGrid b p eMin eMax) y s) : |s - y| ≤ machineEps b p * |y| := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy] at hy_low hy_high ⊢
    exact isNearestIn_fpGrid_abs_sub_le_pos hb hp hy_low hy_high hs
  · rw [abs_of_nonpos hy] at hy_low hy_high ⊢
    have h := isNearestIn_fpGrid_abs_sub_le_pos hb hp hy_low hy_high (isNearestIn_fpGrid_neg hs)
    rwa [show |-s - -y| = |s - y| by rw [← abs_neg]; congr 1; ring] at h

/-- Round-to-nearest in `fpGrid b p eMin eMax` implies `FloatingPoint.IsFloatRound`. -/
theorem isFloatRound_of_isNearestIn_fpGrid {b p : ℕ} {eMin eMax : ℤ} {y s : ℝ}
    (hb : 2 ≤ b) (hp : 1 ≤ p) (he : eMin ≤ eMax)
    (hy_low : (b : ℝ) ^ eMin ≤ |y|) (hy_high : |y| ≤ maxFpGrid b p eMax)
    (hs : IsNearestIn (fpGrid b p eMin eMax) y s) :
    FloatingPoint.IsFloatRound (machineEps b p) y s := by
  have hy_ne : y ≠ 0 := by rintro rfl; simp only [abs_zero] at hy_low; linarith [zpow_b_pos hb eMin]
  have habs := isNearestIn_fpGrid_abs_sub_le hb hp he hy_low hy_high hs
  rw [FloatingPoint.isFloatRound_iff]; refine ⟨(s - y) / y, ?_, ?_⟩
  · rw [abs_div]; exact (div_le_iff₀ (abs_pos.mpr hy_ne)).mpr habs
  · rw [mul_add, mul_one, mul_div_cancel₀ _ hy_ne]; ring

/-- Saturation of round-to-nearest at `maxFpGrid b p eMax` when `maxFpGrid b p eMax ≤ y`. -/
theorem isNearestIn_fpGrid_ge_maxFpGrid {b p : ℕ} {eMin eMax : ℤ} {y s : ℝ}
    (hb : 2 ≤ b) (hp : 1 ≤ p) (he : eMin ≤ eMax)
    (hy : maxFpGrid b p eMax ≤ y) (hs : IsNearestIn (fpGrid b p eMin eMax) y s) :
    s = maxFpGrid b p eMax := by
  have hs_le := le_maxFpGrid_of_mem_fpGrid hb hs.1
  have hmin := hs.2 (maxFpGrid b p eMax) (maxFpGrid_mem_fpGrid (eMin := eMin) hb hp he)
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hmin; linarith

/-- Sharp binary addition absorption: if `1 ≤ p`, `0 < x < 2 ^ (e₀ + 1)`,
`y ∈ fpGrid 2 p eMin eMax` with `2 ^ (e₀ + p + 1) ≤ y`, and `s` is nearest to `x + y` in
`fpGrid 2 p eMin eMax`, then `s = y`. -/
theorem isNearestIn_fpGrid_add_absorb_of_lt {p : ℕ} {eMin eMax e₀ : ℤ} {x y s : ℝ}
    (hp : 1 ≤ p) (hx_pos : 0 < x) (hx_lt : x < (2 : ℝ) ^ (e₀ + 1))
    (hy_mem : y ∈ fpGrid 2 p eMin eMax) (hy_ge : (2 : ℝ) ^ (e₀ + (p : ℤ) + 1) ≤ y)
    (hs : IsNearestIn (fpGrid 2 p eMin eMax) (x + y) s) : s = y := by
  have hb : 2 ≤ 2 := le_rfl
  have hy_pos : 0 < y := lt_of_lt_of_le (zpow_b_pos hb _) hy_ge
  obtain ⟨e', my, _, _, hm1y, hmy2, hy_eq⟩ := pos_mem_fpGrid_significand hb hp hy_mem hy_pos
  simp only [Nat.cast_ofNat] at hy_eq
  have hy_lt : y < (2 : ℝ) ^ (e' + 1) := by
    calc y = (my : ℝ) * (2 : ℝ) ^ (e' - ((p : ℤ) - 1)) := hy_eq
      _ < ((2 ^ p : ℕ) : ℝ) * (2 : ℝ) ^ (e' - ((p : ℤ) - 1)) :=
          mul_lt_mul_of_pos_right (by exact_mod_cast hmy2) (zpow_b_pos hb _)
      _ = (2 : ℝ) ^ (e' + 1) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
          congr 1; ring
  have he_lt : e₀ + (p : ℤ) + 1 < e' + 1 := by
    by_contra hle; push Not at hle
    have hpow := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    linarith
  have he_le : e₀ + 1 ≤ e' - (p : ℤ) := by omega
  have hx_lt_half : x < (1 / 2 : ℝ) * (2 : ℝ) ^ (e' - ((p : ℤ) - 1)) := by
    have hpow : (2 : ℝ) ^ (e₀ + 1) ≤ (2 : ℝ) ^ (e' - (p : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he_le
    have hhalf : (2 : ℝ) ^ (e' - (p : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (e' - ((p : ℤ) - 1)) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      congr 1; ring
    linarith
  have hy_sub : |y - (x + y)| = x := by
    rw [show y - (x + y) = -x by ring, abs_neg, abs_of_pos hx_pos]
  have hsy_le : |s - (x + y)| ≤ x := by have hmin := hs.2 y hy_mem; rwa [hy_sub] at hmin
  by_cases hlt : s ≤ y
  · rw [abs_of_nonpos (by linarith)] at hsy_le; linarith
  push Not at hlt; exfalso
  obtain ⟨e'', ms, _, _, _, hms2, hs_eq⟩ :=
    pos_mem_fpGrid_significand hb hp hs.1 (lt_trans hy_pos hlt)
  simp only [Nat.cast_ofNat] at hs_eq
  have he''_ge : e' ≤ e'' := by
    by_contra hlt_e; push Not at hlt_e
    have hs_lt : s < (2 : ℝ) ^ e' := by
      calc s = (ms : ℝ) * (2 : ℝ) ^ (e'' - ((p : ℤ) - 1)) := hs_eq
        _ < ((2 ^ p : ℕ) : ℝ) * (2 : ℝ) ^ (e'' - ((p : ℤ) - 1)) :=
            mul_lt_mul_of_pos_right (by exact_mod_cast hms2) (zpow_b_pos hb _)
        _ = (2 : ℝ) ^ (e'' + 1) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
            congr 1; ring
        _ ≤ (2 : ℝ) ^ e' := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hy_ge' : (2 : ℝ) ^ e' ≤ y := by
      rw [hy_eq]
      calc (2 : ℝ) ^ e' = ((2 ^ (p - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (e' - ((p : ℤ) - 1)) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
            congr 1; omega
        _ ≤ (my : ℝ) * (2 : ℝ) ^ (e' - ((p : ℤ) - 1)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hm1y) (by positivity)
    linarith
  let k : ℕ := (e'' - e').toNat
  have hpow_split : (2 : ℝ) ^ (e'' - ((p : ℤ) - 1)) =
      ((2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ (e' - ((p : ℤ) - 1)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  have hmy_lt_msk : my < ms * 2 ^ k := by
    by_contra hle_nat; push Not at hle_nat
    have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast hle_nat :
      (ms : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ (my : ℝ))
      (show (0 : ℝ) ≤ (2 : ℝ) ^ (e' - ((p : ℤ) - 1)) by positivity)
    rw [mul_assoc, ← hpow_split, ← hs_eq, ← hy_eq] at hmul; linarith
  have hstep : (2 : ℝ) ^ (e' - ((p : ℤ) - 1)) ≤ s - y := by
    have h1 : (1 : ℝ) ≤ ((ms * 2 ^ k - my : ℕ) : ℝ) :=
      by exact_mod_cast (by omega : 1 ≤ ms * 2 ^ k - my)
    rw [Nat.cast_sub (le_of_lt hmy_lt_msk), Nat.cast_mul] at h1
    have hmul := mul_le_mul_of_nonneg_right h1
      (show (0 : ℝ) ≤ (2 : ℝ) ^ (e' - ((p : ℤ) - 1)) by positivity)
    rwa [one_mul, sub_mul, mul_assoc, ← hpow_split, ← hs_eq, ← hy_eq] at hmul
  rw [abs_of_pos (by linarith)] at hsy_le; linarith

/-- Absorption in round-to-nearest binary floating-point addition: if `1 ≤ p`, `0 < x`,
`y ∈ fpGrid 2 p eMin eMax`, and `2 ^ (p + 1) * x ≤ y`, then `x + y` rounds to `y`. -/
theorem isNearestIn_fpGrid_add_absorb {p : ℕ} {eMin eMax : ℤ} {x y s : ℝ}
    (hp : 1 ≤ p) (hx_pos : 0 < x) (hy_mem : y ∈ fpGrid 2 p eMin eMax)
    (hxy : (2 : ℝ) ^ (p + 1) * x ≤ y)
    (hs : IsNearestIn (fpGrid 2 p eMin eMax) (x + y) s) : s = y := by
  let e₀ : ℤ := Int.log 2 x
  have hx_lt : x < (2 : ℝ) ^ (e₀ + 1) := Int.lt_zpow_succ_log_self (by decide) x
  have hx_ge : (2 : ℝ) ^ e₀ ≤ x := Int.zpow_log_le_self (by decide) hx_pos
  have hy_ge : (2 : ℝ) ^ (e₀ + (p : ℤ) + 1) ≤ y := by
    have hmul : (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ e₀ ≤ (2 : ℝ) ^ (p + 1) * x :=
      mul_le_mul_of_nonneg_left hx_ge (by positivity)
    have heq : (2 : ℝ) ^ (e₀ + (p : ℤ) + 1) = (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ e₀ := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
    linarith
  exact isNearestIn_fpGrid_add_absorb_of_lt hp hx_pos hx_lt hy_mem hy_ge hs

/-- Existence of round-to-nearest addition and multiplication functions on
`fpGrid b p eMin eMax`. -/
theorem exists_flOps_fpGrid (b p : ℕ) (eMin eMax : ℤ) : ∃ flAdd flMul : ℝ → ℝ → ℝ,
      (∀ a c, a ∈ fpGrid b p eMin eMax → c ∈ fpGrid b p eMin eMax →
        IsNearestIn (fpGrid b p eMin eMax) (a + c) (flAdd a c)) ∧
      (∀ a c, a ∈ fpGrid b p eMin eMax → c ∈ fpGrid b p eMin eMax →
        IsNearestIn (fpGrid b p eMin eMax) (a * c) (flMul a c)) := by
  let round : ℝ → ℝ := fun y ↦ Classical.choose (exists_isNearestIn_fpGrid b p eMin eMax y)
  have hround : ∀ y, IsNearestIn (fpGrid b p eMin eMax) y (round y) :=
    fun y ↦ Classical.choose_spec (exists_isNearestIn_fpGrid b p eMin eMax y)
  exact ⟨fun a c ↦ round (a + c), fun a c ↦ round (a * c),
    fun a c _ _ ↦ hround (a + c), fun a c _ _ ↦ hround (a * c)⟩

/-! ### 2. Catastrophic Cancellation Matrix-Product Network -/

private def matProdFirstLayer (lam e₀ : ℝ) : AffineLayer 1 2 :=
  ⟨Matrix.of fun i _ ↦ if i = (0 : Fin 2) then (1 + e₀) * lam else lam, 0⟩

private def matProdMidLayer (lam ej : ℝ) : AffineLayer 2 2 :=
  ⟨Matrix.of fun i j ↦ if i = (0 : Fin 2) ∧ j = (0 : Fin 2) then (1 + ej) * lam
    else if i = (1 : Fin 2) ∧ j = (1 : Fin 2) then lam else 0, 0⟩

private noncomputable def matProdLastLayer (lam : ℝ) (L : ℕ) (eL : ℝ) : AffineLayer 2 1 :=
  ⟨Matrix.of fun _ j ↦
    if j = (0 : Fin 2) then (1 + eL) * (1 + lam ^ (-(L : ℤ))) * lam else -lam, 0⟩

private noncomputable def matProdTailChain (lam : ℝ) (L : ℕ) :
    (m : ℕ) → (Fin (m + 1) → ℝ) → ANNChain 2 1
  | 0, eps => ANNChain.single (matProdLastLayer lam L (eps 0))
  | m + 1, eps =>
    ANNChain.cons (matProdMidLayer lam (eps 0)) (matProdTailChain lam L m (Fin.tail eps))

private lemma matProdTailChain_length (lam : ℝ) (L : ℕ) :
    ∀ (m : ℕ) (eps : Fin (m + 1) → ℝ), (matProdTailChain lam L m eps).length = m + 1
  | 0, _ => rfl
  | m + 1, eps => by simp [matProdTailChain, matProdTailChain_length lam L m (Fin.tail eps)]

/-- Depth-`L` ReLU network illustrating catastrophic cancellation in matrix products. For `L <
2`, defaults to a single zero layer. -/
noncomputable def matProdExampleANN (L : ℕ) (lam : ℝ) (eps : Fin L → ℝ) : ANN :=
  match L with
  | 0 | 1 => ANN.single (m := 1) (n := 1) ⟨0, 0⟩
  | m + 2 => ANN.mk 1 1 (ANNChain.cons (matProdFirstLayer lam (eps 0))
      (matProdTailChain lam (m + 2) m (Fin.tail eps)))

/-- Input dimension of `matProdExampleANN` is `1`. -/
@[simp] lemma inDim_matProdExampleANN (L : ℕ) (lam : ℝ) (eps : Fin L → ℝ) :
    (matProdExampleANN L lam eps).inDim = 1 := by rcases L with _ | _ | m <;> rfl

/-- Output dimension of `matProdExampleANN` is `1`. -/
@[simp] lemma outDim_matProdExampleANN (L : ℕ) (lam : ℝ) (eps : Fin L → ℝ) :
    (matProdExampleANN L lam eps).outDim = 1 := by rcases L with _ | _ | m <;> rfl

/-- Depth of `matProdExampleANN L lam eps` equals `L` whenever `2 ≤ L`. -/
lemma length_matProdExampleANN {L : ℕ} (hL : 2 ≤ L) (lam : ℝ) (eps : Fin L → ℝ) :
    (matProdExampleANN L lam eps).length = L := by
  obtain ⟨m, hL_eq⟩ := Nat.exists_eq_add_of_le hL; have hL_eq' : L = m + 2 := by omega
  subst hL_eq'; simp [matProdExampleANN, matProdTailChain_length]

private lemma matProdTailChain_realize {lam : ℝ} (hlam : 0 ≤ lam) (L : ℕ) :
    ∀ (m : ℕ) (eps : Fin (m + 1) → ℝ) (_heps : ∀ i, 0 ≤ eps i) (v : Fin 2 → ℝ),
      0 ≤ v 0 → 0 ≤ v 1 → (matProdTailChain lam L m eps).realize relu v 0 =
        (∏ i : Fin (m + 1), (1 + eps i)) * (1 + lam ^ (-(L : ℤ))) * lam ^ (m + 1) * v 0 -
          lam ^ (m + 1) * v 1
  | 0, eps, _, v, _, _ => by
    rw [Finset.prod_eq_single 0 (fun i _ hi ↦ absurd (Fin.ext (by omega)) hi)
      (fun h ↦ absurd (Finset.mem_univ 0) h)]
    simp only [matProdTailChain, ANNChain.realize_single, AffineLayer.eval_apply, matProdLastLayer,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Pi.zero_apply,
      add_zero, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      zero_add, pow_one]; ring
  | m + 1, eps, heps, v, hv0, hv1 => by
    have h0 : 0 ≤ (1 + eps 0) * lam * v 0 := by have := heps 0; positivity
    have h1 : 0 ≤ lam * v 1 := mul_nonneg hlam hv1
    have hact : multidimAct relu ((matProdMidLayer lam (eps 0)).eval v) =
        fun j : Fin 2 ↦ if j = 0 then (1 + eps 0) * lam * v 0 else lam * v 1 := by
      ext j; rcases j with ⟨_ | _ | _, hj⟩
      · simp [matProdMidLayer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
          relu_eq_self_of_nonneg h0]
      · simp [matProdMidLayer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
          relu_eq_self_of_nonneg h1]
      · omega
    rw [matProdTailChain, ANNChain.realize_cons, hact,
      matProdTailChain_realize hlam L m (Fin.tail eps) (fun i ↦ heps i.succ) _
        (by simpa using h0) (by simpa using h1)]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Fin.tail]
    rw [Fin.prod_univ_succ (n := m + 1), pow_succ' lam (m + 1)]; ring

private lemma matProdExample_realize_general {L : ℕ} (hL : 2 ≤ L) {lam : ℝ} (hlam : 1 < lam)
    (eps : Fin L → ℝ) (heps : ∀ i, 0 ≤ eps i)
    (x : Fin (matProdExampleANN L lam eps).inDim → ℝ) (hx : 0 ≤ x ⟨0, by simp⟩) :
    (matProdExampleANN L lam eps).realize relu x ⟨0, by simp⟩ =
      ((∏ i : Fin L, (1 + eps i)) * (lam ^ L + 1) - lam ^ L) * x ⟨0, by simp⟩ := by
  obtain ⟨m, hL_eq⟩ := Nat.exists_eq_add_of_le hL; have hL_eq' : L = m + 2 := by omega
  subst hL_eq'; have hlam0 : 0 ≤ lam := by linarith
  have hlam_ne : lam ≠ 0 := by linarith
  let x' : Fin 1 → ℝ := x; have hx' : 0 ≤ x' 0 := hx
  have h0 : 0 ≤ (1 + eps 0) * lam * x' 0 := by have := heps 0; positivity
  have h1 : 0 ≤ lam * x' 0 := mul_nonneg hlam0 hx
  have hact : multidimAct relu ((matProdFirstLayer lam (eps 0)).eval x') =
      fun j : Fin 2 ↦ if j = 0 then (1 + eps 0) * lam * x' 0 else lam * x' 0 := by
    ext j; rcases j with ⟨_ | _ | _, hj⟩
    · simp [matProdFirstLayer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
        relu_eq_self_of_nonneg h0]
    · simp [matProdFirstLayer, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
        relu_eq_self_of_nonneg h1]
    · omega
  change (ANNChain.cons (matProdFirstLayer lam (eps 0))
    (matProdTailChain lam (m + 2) m (Fin.tail eps))).realize relu x' 0 = _
  rw [ANNChain.realize_cons, hact,
    matProdTailChain_realize hlam0 (m + 2) m (Fin.tail eps) (fun i ↦ heps i.succ) _
      (by simpa using h0) (by simpa using h1)]
  simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Fin.tail]
  rw [Fin.prod_univ_succ (n := m + 1)]
  have hcancel : (1 + lam ^ (-((m + 2 : ℕ) : ℤ))) * lam ^ (m + 2) = lam ^ (m + 2) + 1 := by
    rw [add_mul, one_mul, ← zpow_natCast, ← zpow_add₀ hlam_ne,
      show -((m + 2 : ℕ) : ℤ) + ((m + 2 : ℕ) : ℤ) = 0 by ring, zpow_zero]
  calc (∏ i : Fin (m + 1), (1 + eps i.succ)) *
        (1 + lam ^ (-((m + 2 : ℕ) : ℤ))) * lam ^ (m + 1) * ((1 + eps 0) * lam * x' 0) -
        lam ^ (m + 1) * (lam * x' 0)
      = (1 + eps 0) * (∏ i : Fin (m + 1), (1 + eps i.succ)) *
          ((1 + lam ^ (-((m + 2 : ℕ) : ℤ))) * lam ^ (m + 2)) * x' 0 - lam ^ (m + 2) * x' 0 := by
          rw [pow_succ' lam (m + 1)]; ring
    _ = ((1 + eps 0) * (∏ i : Fin (m + 1), (1 + eps i.succ)) * (lam ^ (m + 2) + 1) -
          lam ^ (m + 2)) * x' 0 := by rw [hcancel]; ring

/-- Single-layer perturbation formula for `matProdExampleANN`:
when only `eps j` is nonzero, the realization scales the input by `1 + eps j * (1 + lam ^ L)`. -/
theorem matProdExample_realize_single_err {L : ℕ} (hL : 2 ≤ L) {lam : ℝ} (hlam : 1 < lam)
    (eps : Fin L → ℝ) (heps : ∀ i, 0 ≤ eps i) (j : Fin L) (hj : ∀ i, i ≠ j → eps i = 0)
    (x : Fin (matProdExampleANN L lam eps).inDim → ℝ) (hx : 0 ≤ x ⟨0, by simp⟩) :
    (matProdExampleANN L lam eps).realize relu x ⟨0, by simp⟩ =
      (1 + eps j * (1 + lam ^ L)) * x ⟨0, by simp⟩ := by
  rw [matProdExample_realize_general hL hlam eps heps x hx,
    Finset.prod_eq_single j (fun i _ hij ↦ by rw [hj i hij, add_zero])
      (fun h ↦ absurd (Finset.mem_univ j) h)]; ring

/-- Error amplification identity `x^(L)(eps) - x^(L)(0) = eps j * (1 + lam ^ L) * x^(L)(0)`
for a single relative perturbation in `matProdExampleANN`. -/
theorem matProdExample_realize_sub_zero {L : ℕ} (hL : 2 ≤ L) {lam : ℝ} (hlam : 1 < lam)
    (eps : Fin L → ℝ) (heps : ∀ i, 0 ≤ eps i) (j : Fin L) (hj : ∀ i, i ≠ j → eps i = 0)
    (x₀ : ℝ) (hx₀ : 0 ≤ x₀) :
    (matProdExampleANN L lam eps).realize relu (fun _ ↦ x₀) ⟨0, by simp⟩ -
        (matProdExampleANN L lam 0).realize relu (fun _ ↦ x₀) ⟨0, by simp⟩ =
      eps j * (1 + lam ^ L) *
        (matProdExampleANN L lam 0).realize relu (fun _ ↦ x₀) ⟨0, by simp⟩ := by
  rw [matProdExample_realize_single_err hL hlam eps heps j hj (fun _ ↦ x₀) hx₀,
    matProdExample_realize_single_err hL hlam 0 (fun _ ↦ le_rfl) j (fun _ _ ↦ rfl)
      (fun _ ↦ x₀) hx₀]
  simp only [Pi.zero_apply, zero_mul, add_zero, one_mul]; ring

/-! ### 3. Finite-Precision ANN Realization -/

/-- Left-to-right floating-point summation of a row vector `v : Fin n → ℝ`. -/
@[expose] def flRowSum (flAdd : ℝ → ℝ → ℝ) : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | 1, v => v 0
  | _ + 2, v => flAdd (flRowSum flAdd (Fin.init v)) (v (Fin.last _))

/-- Left-to-right floating-point matrix-vector product `A ×_M x`. -/
@[expose] def flMulVec (flAdd flMul : ℝ → ℝ → ℝ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun j ↦ flRowSum flAdd fun i ↦ flMul (A j i) (x i)

/-- Finite-precision affine layer evaluation `fl(W x + b)`. -/
@[expose] def AffineLayer.evalFP (flAdd flMul : ℝ → ℝ → ℝ) {m n : ℕ}
    (L : AffineLayer m n) (x : Fin m → ℝ) : Fin n → ℝ :=
  fun j ↦ flAdd (flMulVec flAdd flMul L.weight x j) (L.bias j)

/-- Finite-precision realization of an `ANNChain`. -/
@[expose] def ANNChain.realizeFP (flAdd flMul : ℝ → ℝ → ℝ) (actFP : ℝ → ℝ) :
    {m n : ℕ} → ANNChain m n → (Fin m → ℝ) → Fin n → ℝ
  | _, _, ANNChain.single L, x => AffineLayer.evalFP flAdd flMul L x
  | _, _, ANNChain.cons head tail, x => ANNChain.realizeFP flAdd flMul actFP tail
      (multidimAct actFP (AffineLayer.evalFP flAdd flMul head x))

/-- Finite-precision realization `R_M(Φ)` of a bundled neural network `Φ`. -/
@[expose] def realizeFP (flAdd flMul : ℝ → ℝ → ℝ) (actFP : ℝ → ℝ)
    (Φ : ANN) (x : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℝ :=
  ANNChain.realizeFP flAdd flMul actFP Φ.chain x

@[simp] lemma evalFP_apply (flAdd flMul : ℝ → ℝ → ℝ) {m n : ℕ}
    (L : AffineLayer m n) (x : Fin m → ℝ) (j : Fin n) :
    AffineLayer.evalFP flAdd flMul L x j =
      flAdd (flRowSum flAdd fun i ↦ flMul (L.weight j i) (x i)) (L.bias j) := by
  unfold AffineLayer.evalFP flMulVec; rfl

/-- Single-element left-to-right row sum equals its unique entry. -/
@[simp] lemma flRowSum_one (flAdd : ℝ → ℝ → ℝ) (v : Fin 1 → ℝ) :
    flRowSum flAdd v = v 0 := rfl

@[simp] lemma ANNChain.realizeFP_single (flAdd flMul : ℝ → ℝ → ℝ) (actFP : ℝ → ℝ)
    {m n : ℕ} (L : AffineLayer m n) (x : Fin m → ℝ) :
    ANNChain.realizeFP flAdd flMul actFP (ANNChain.single L) x =
      AffineLayer.evalFP flAdd flMul L x := by
  unfold ANNChain.realizeFP; rfl

@[simp] lemma ANNChain.realizeFP_cons (flAdd flMul : ℝ → ℝ → ℝ) (actFP : ℝ → ℝ)
    {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) (x : Fin m → ℝ) :
    ANNChain.realizeFP flAdd flMul actFP (ANNChain.cons head tail) x =
      ANNChain.realizeFP flAdd flMul actFP tail
        (multidimAct actFP (AffineLayer.evalFP flAdd flMul head x)) := by
  conv_lhs => unfold ANNChain.realizeFP

@[simp] lemma realizeFP_mk (flAdd flMul : ℝ → ℝ → ℝ) (actFP : ℝ → ℝ)
    (m n : ℕ) (c : ANNChain m n) (x : Fin m → ℝ) :
    realizeFP flAdd flMul actFP (ANN.mk m n c) x = ANNChain.realizeFP flAdd flMul actFP c x := by
  unfold realizeFP; rfl

private lemma isNearestIn_self_eq {M : Set ℝ} {x s : ℝ} (hx : x ∈ M) (hs : IsNearestIn M x s) :
    s = x := by
  have hmin := hs.2 x hx; rw [sub_self, abs_zero] at hmin
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hmin)

private abbrev IsFPAdd (b p : ℕ) (eMin eMax : ℤ) (flAdd : ℝ → ℝ → ℝ) : Prop :=
  ∀ a c, a ∈ fpGrid b p eMin eMax → c ∈ fpGrid b p eMin eMax →
    IsNearestIn (fpGrid b p eMin eMax) (a + c) (flAdd a c)

private abbrev IsFPMul (b p : ℕ) (eMin eMax : ℤ) (flMul : ℝ → ℝ → ℝ) : Prop :=
  ∀ a c, a ∈ fpGrid b p eMin eMax → c ∈ fpGrid b p eMin eMax →
    IsNearestIn (fpGrid b p eMin eMax) (a * c) (flMul a c)

private lemma flAdd_zero_right_of_mem {b p : ℕ} {eMin eMax : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd b p eMin eMax flAdd)
    {x : ℝ} (hx : x ∈ fpGrid b p eMin eMax) : flAdd x 0 = x :=
  isNearestIn_self_eq hx (by simpa using hAdd x 0 hx (zero_mem_fpGrid b p eMin eMax))

private lemma flAdd_zero_left_of_mem {b p : ℕ} {eMin eMax : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd b p eMin eMax flAdd)
    {x : ℝ} (hx : x ∈ fpGrid b p eMin eMax) : flAdd 0 x = x :=
  isNearestIn_self_eq hx (by simpa using hAdd 0 x (zero_mem_fpGrid b p eMin eMax) hx)

private lemma flMul_zero_right_of_mem {b p : ℕ} {eMin eMax : ℤ} {flMul : ℝ → ℝ → ℝ}
    (hMul : IsFPMul b p eMin eMax flMul)
    {a : ℝ} (ha : a ∈ fpGrid b p eMin eMax) : flMul a 0 = 0 :=
  isNearestIn_self_eq (zero_mem_fpGrid b p eMin eMax)
    (by simpa using hMul a 0 ha (zero_mem_fpGrid b p eMin eMax))

private lemma flMul_zero_left_of_mem {b p : ℕ} {eMin eMax : ℤ} {flMul : ℝ → ℝ → ℝ}
    (hMul : IsFPMul b p eMin eMax flMul)
    {x : ℝ} (hx : x ∈ fpGrid b p eMin eMax) : flMul 0 x = 0 :=
  isNearestIn_self_eq (zero_mem_fpGrid b p eMin eMax)
    (by simpa using hMul 0 x (zero_mem_fpGrid b p eMin eMax) hx)

private lemma flMul_one_left_of_mem {b p : ℕ} {eMin eMax : ℤ} {flMul : ℝ → ℝ → ℝ}
    (h1 : (1 : ℝ) ∈ fpGrid b p eMin eMax) (hMul : IsFPMul b p eMin eMax flMul)
    {x : ℝ} (hx : x ∈ fpGrid b p eMin eMax) : flMul 1 x = x :=
  isNearestIn_self_eq hx (by simpa using hMul 1 x h1 hx)

private lemma flRowSum_congr {n : ℕ} (flAdd : ℝ → ℝ → ℝ) {u v : Fin n → ℝ} (h : ∀ i, u i = v i) :
    flRowSum flAdd u = flRowSum flAdd v := by rw [funext h]

private lemma flRowSum_cons_zero {b p : ℕ} {eMin eMax : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd b p eMin eMax flAdd) :
    ∀ (m : ℕ) (v : Fin (m + 1) → ℝ), (∀ i, v i ∈ fpGrid b p eMin eMax) →
      flRowSum flAdd (Fin.cons (0 : ℝ) v) = flRowSum flAdd v
  | 0, v, hv => flAdd_zero_left_of_mem hAdd (hv 0)
  | m + 1, v, hv => by
    have hcongr : flRowSum flAdd (Fin.init (@Fin.cons (m + 2) (fun _ ↦ ℝ) 0 v)) =
        flRowSum flAdd (@Fin.cons (m + 1) (fun _ ↦ ℝ) 0 (Fin.init v)) :=
      flRowSum_congr flAdd fun i ↦ by cases i using Fin.cases with | zero => rfl | succ j => rfl
    conv_lhs => rw [flRowSum]
    rw [hcongr, flRowSum_cons_zero hAdd m (Fin.init v) (fun i ↦ hv i.castSucc)]; rfl

private lemma flRowSum_mem_fpGrid {b p : ℕ} {eMin eMax : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd b p eMin eMax flAdd) :
    ∀ {n : ℕ} (v : Fin n → ℝ), (∀ i, v i ∈ fpGrid b p eMin eMax) →
      flRowSum flAdd v ∈ fpGrid b p eMin eMax
  | 0, _, _ => zero_mem_fpGrid b p eMin eMax
  | 1, _, hv => hv 0
  | n + 2, v, hv => (hAdd _ _ (flRowSum_mem_fpGrid hAdd (Fin.init v) (fun i ↦ hv i.castSucc))
      (hv (Fin.last (n + 1)))).1

private lemma pos_mem_fpGrid_ge_zpow {b p : ℕ} {eMin eMax : ℤ}
    (hb : 2 ≤ b) (hp : 1 ≤ p) {x : ℝ} (hx_mem : x ∈ fpGrid b p eMin eMax) (hx_pos : 0 < x) :
    (b : ℝ) ^ eMin ≤ x := by
  obtain ⟨e, m, he1, _, hm1, _, rfl⟩ := pos_mem_fpGrid_significand hb hp hx_mem hx_pos
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  calc (b : ℝ) ^ eMin ≤ (b : ℝ) ^ e := zpow_le_zpow_right₀ hb1 he1
    _ = (b : ℝ) ^ (p - 1) * (b : ℝ) ^ (e - ((p : ℤ) - 1)) := by
          rw [← zpow_natCast, ← zpow_add₀ (by linarith)]; congr 1; omega
    _ ≤ (m : ℝ) * (b : ℝ) ^ (e - ((p : ℤ) - 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm1) (by positivity)

private lemma flRowSum_ge_or_max {b p : ℕ} {eMin eMax : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hb : 2 ≤ b) (hp : 1 ≤ p) (he : eMin ≤ eMax) (hAdd : IsFPAdd b p eMin eMax flAdd) :
    ∀ (m : ℕ) (v : Fin (m + 1) → ℝ) {P : ℝ}, 0 < P →
      (∀ i, v i ∈ fpGrid b p eMin eMax) → (∀ i, P ≤ v i) → flRowSum flAdd v = maxFpGrid b p eMax ∨
        ((m + 1 : ℕ) : ℝ) * (1 - machineEps b p) ^ m * P ≤ flRowSum flAdd v
  | 0, v, P, _, _, hP_le => Or.inr (by simpa [flRowSum] using hP_le 0)
  | m + 1, v, P, hP_pos, hv_mem, hP_le => by
    have heps_le : machineEps b p ≤ 1 / 2 := by
      rw [machineEps]; have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
      have hz := zpow_le_one_of_nonpos₀ hb1 (show 1 - (p : ℤ) ≤ 0 by omega); linarith
    have h1eps_pos : 0 < 1 - machineEps b p := by linarith
    have h1eps_nonneg : 0 ≤ 1 - machineEps b p := le_of_lt h1eps_pos
    have h1eps_le_one : 1 - machineEps b p ≤ 1 := by
      have : 0 ≤ machineEps b p := by unfold machineEps; positivity
      linarith
    let S : ℝ := flRowSum flAdd (Fin.init v); let a : ℝ := v (Fin.last (m + 1))
    have hS_mem : S ∈ fpGrid b p eMin eMax :=
      flRowSum_mem_fpGrid hAdd (Fin.init v) (fun i ↦ hv_mem i.castSucc)
    have ha_mem : a ∈ fpGrid b p eMin eMax := hv_mem (Fin.last (m + 1))
    have ha_ge : P ≤ a := hP_le (Fin.last (m + 1))
    rcases flRowSum_ge_or_max hb hp he hAdd m (Fin.init v) hP_pos
        (fun i ↦ hv_mem i.castSucc) (fun i ↦ hP_le i.castSucc) with hS_max | hS_ge
    · change S = maxFpGrid b p eMax at hS_max; left; change flAdd S a = maxFpGrid b p eMax
      exact isNearestIn_fpGrid_ge_maxFpGrid hb hp he (by linarith) (hAdd S a hS_mem ha_mem)
    · change ((m + 1 : ℕ) : ℝ) * (1 - machineEps b p) ^ m * P ≤ S at hS_ge
      by_cases h_over : maxFpGrid b p eMax ≤ S + a
      · left; change flAdd S a = maxFpGrid b p eMax
        exact isNearestIn_fpGrid_ge_maxFpGrid hb hp he h_over (hAdd S a hS_mem ha_mem)
      · push Not at h_over; right
        have hS_pos : 0 < S := lt_of_lt_of_le
          (show 0 < ((m + 1 : ℕ) : ℝ) * (1 - machineEps b p) ^ m * P by positivity) hS_ge
        have hSa_low : (b : ℝ) ^ eMin ≤ S + a :=
          le_trans (pos_mem_fpGrid_ge_zpow hb hp hS_mem hS_pos) (by linarith)
        have hSa_nonneg : 0 ≤ S + a := by linarith
        have hnear := isNearestIn_fpGrid_abs_sub_le hb hp he (by rwa [abs_of_nonneg hSa_nonneg])
          (by rw [abs_of_nonneg hSa_nonneg]; exact le_of_lt h_over)
          (hAdd S a hS_mem ha_mem)
        rw [abs_of_nonneg hSa_nonneg] at hnear
        have hfl_ge : (1 - machineEps b p) * (S + a) ≤ flAdd S a := by
          have := (abs_le.mp hnear).1; linarith
        have ha_ge' : (1 - machineEps b p) ^ m * P ≤ a :=
          le_trans (mul_le_of_le_one_left (le_of_lt hP_pos)
            (pow_le_one₀ h1eps_nonneg h1eps_le_one)) ha_ge
        have hsum_ge : ((m + 2 : ℕ) : ℝ) * (1 - machineEps b p) ^ m * P ≤ S + a := by
          have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast]; linarith
        calc ((m + 2 : ℕ) : ℝ) * (1 - machineEps b p) ^ (m + 1) * P
            = (1 - machineEps b p) * (((m + 2 : ℕ) : ℝ) * (1 - machineEps b p) ^ m * P) := by
                rw [pow_succ']; ring
          _ ≤ (1 - machineEps b p) * (S + a) := mul_le_mul_of_nonneg_left hsum_ge h1eps_nonneg
          _ ≤ flAdd S a := hfl_ge

/-! ### 4. Auxiliary Grid, Binary64, and Repeated-Summation Lemmas -/

private abbrev IsFPAdd2_53 (eMin eMax : ℤ) (flAdd : ℝ → ℝ → ℝ) : Prop :=
  IsFPAdd 2 53 eMin eMax flAdd

private abbrev IsFPMul2_53 (eMin eMax : ℤ) (flMul : ℝ → ℝ → ℝ) : Prop :=
  IsFPMul 2 53 eMin eMax flMul

private lemma two_zpow_mem_fpGrid {p : ℕ} (hp : 1 ≤ p) {eMin eMax r : ℤ}
    (hr0 : eMin ≤ r) (hr1 : r ≤ eMax) : (2 : ℝ) ^ r ∈ fpGrid 2 p eMin eMax := by
  have hmem := significand_mem_fpGrid (b := 2) (p := p) (eMin := eMin) (eMax := eMax)
    le_rfl hp false hr0 hr1 le_rfl (Nat.pow_lt_pow_right (by decide) (by omega))
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.cast_pow, Nat.cast_ofNat] at hmem
  rwa [show ((2 : ℝ) ^ (p - 1)) * (2 : ℝ) ^ (r - ((p : ℤ) - 1)) = (2 : ℝ) ^ r by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega] at hmem

private lemma int_log_eq_of_bounds {b : ℕ} (hb : 1 < b) {r : ℝ} (hr : 0 < r) {e : ℤ}
    (h1 : (b : ℝ) ^ e ≤ r) (h2 : r < (b : ℝ) ^ (e + 1)) : Int.log b r = e :=
  le_antisymm (Int.lt_add_one_iff.mp ((Int.lt_zpow_iff_log_lt hb hr).mp h2))
    ((Int.zpow_le_iff_le_log hb hr).mp h1)

private lemma maxFpGrid_two_53_pos (eMax : ℤ) : 0 < maxFpGrid 2 53 eMax := by
  rw [maxFpGrid]; norm_num [zpow_neg]; exact zpow_b_pos le_rfl eMax

private lemma pos_mem_fpGrid_log_significand {eMin eMax : ℤ} {y : ℝ}
    (hy_mem : y ∈ fpGrid 2 53 eMin eMax) (hy_pos : 0 < y) :
    eMin ≤ Int.log 2 y ∧ Int.log 2 y ≤ eMax ∧
      ∃ m : ℕ, 2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ y = (m : ℝ) * (2 : ℝ) ^ (Int.log 2 y - 52) := by
  obtain ⟨e, m, he1, he2, hm1, hm2, hy_eq⟩ :=
    pos_mem_fpGrid_significand le_rfl (by decide) hy_mem hy_pos
  simp only [Nat.cast_ofNat] at hy_eq
  have he_lo : (2 : ℝ) ^ e ≤ y := by
    rw [hy_eq]
    calc (2 : ℝ) ^ e = ((2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (e - 52) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
          congr 1; push_cast; ring
      _ ≤ (m : ℝ) * (2 : ℝ) ^ (e - ((53 : ℤ) - 1)) := by
          norm_num; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm1) (by positivity)
  have he_hi : y < (2 : ℝ) ^ (e + 1) := by
    rw [hy_eq]
    calc (m : ℝ) * (2 : ℝ) ^ (e - ((53 : ℤ) - 1))
        < ((2 ^ 53 : ℕ) : ℝ) * (2 : ℝ) ^ (e - ((53 : ℤ) - 1)) :=
          mul_lt_mul_of_pos_right (by exact_mod_cast hm2) (zpow_b_pos le_rfl _)
      _ = (2 : ℝ) ^ (e + 1) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
          congr 1; ring
  have hlog : Int.log 2 y = e := int_log_eq_of_bounds (by decide) hy_pos he_lo he_hi
  rw [hlog]; exact ⟨he1, he2, m, hm1, hm2, by simpa using hy_eq⟩

private lemma isNearestIn_fpGrid_ge_of_mem_le {M : Set ℝ} {g y s : ℝ}
    (hg : g ∈ M) (hgy : g ≤ y) (hs : IsNearestIn M y s) : g ≤ s := by
  by_contra hlt; push Not at hlt
  have hmin := hs.2 g hg
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hmin; linarith

private lemma flAdd_ge_left {b p : ℕ} {eMin eMax : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd b p eMin eMax flAdd) {u v : ℝ} (hu : u ∈ fpGrid b p eMin eMax)
    (hv : v ∈ fpGrid b p eMin eMax) (hv0 : 0 ≤ v) : u ≤ flAdd u v := by
  by_contra hlt; push Not at hlt
  have hmin := (hAdd u v hu hv).2 u hu
  rw [abs_of_nonpos (by linarith), show u - (u + v) =
    -v by ring, abs_neg, abs_of_nonneg hv0] at hmin
  linarith

private lemma flAdd_ge_right {b p : ℕ} {eMin eMax : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd b p eMin eMax flAdd) {u v : ℝ} (hu : u ∈ fpGrid b p eMin eMax)
    (hv : v ∈ fpGrid b p eMin eMax) (hu0 : 0 ≤ u) : v ≤ flAdd u v := by
  by_contra hlt; push Not at hlt
  have hmin := (hAdd u v hu hv).2 v hv
  rw [abs_of_nonpos (by linarith), show v - (u + v) =
    -u by ring, abs_neg, abs_of_nonneg hu0] at hmin
  linarith

private lemma isNearestIn_fpGrid_twoPow_mul {eMin eMax q : ℤ} (hq : 0 ≤ q) (he : eMin ≤ eMax)
    {y s : ℝ} (hy_mem : y ∈ fpGrid 2 53 eMin eMax) (hy_pos : 0 < y)
    (hs : IsNearestIn (fpGrid 2 53 eMin eMax) ((2 : ℝ) ^ q * y) s) :
    s = maxFpGrid 2 53 eMax ∨ s = (2 : ℝ) ^ q * y := by
  obtain ⟨e, m, he1, he2, hm1, hm2, hy_eq⟩ :=
    pos_mem_fpGrid_significand le_rfl (by decide) hy_mem hy_pos
  simp only [Nat.cast_ofNat] at hy_eq
  by_cases hfit : e + q ≤ eMax
  · right; refine isNearestIn_self_eq ?_ hs
    have hmem := significand_mem_fpGrid (b := 2) (p := 53) (eMin := eMin) (eMax := eMax)
      le_rfl (by decide) false (by omega) hfit hm1 hm2
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.cast_ofNat] at hmem
    rwa [show (m : ℝ) * (2 : ℝ) ^ (e + q - ((53 : ℤ) - 1)) = (2 : ℝ) ^ q * y by
      rw [hy_eq, ← mul_assoc, mul_comm ((2 : ℝ) ^ q) (m : ℝ), mul_assoc, ← zpow_add₀ (by norm_num)]
      congr 2; ring] at hmem
  · left; refine isNearestIn_fpGrid_ge_maxFpGrid le_rfl (by decide) he ?_ hs
    have hmax_lt : maxFpGrid 2 53 eMax < (2 : ℝ) ^ (eMax + 1) := by
      rw [maxFpGrid, zpow_add₀ (by norm_num), zpow_one]
      simp only [Nat.cast_ofNat]
      have : (0 : ℝ) < (2 : ℝ) ^ (1 - (53 : ℤ)) := by positivity
      have : (0 : ℝ) < (2 : ℝ) ^ eMax := by positivity
      nlinarith
    have hge : (2 : ℝ) ^ (eMax + 1) ≤ (2 : ℝ) ^ q * y := by
      calc (2 : ℝ) ^ (eMax + 1) ≤ (2 : ℝ) ^ (e + q) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = (2 : ℝ) ^ q * ((2 ^ 52 : ℕ) * (2 : ℝ) ^ (e - ((53 : ℤ) - 1))) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num),
              ← zpow_add₀ (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ q * y := by
            rw [hy_eq]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hm1) (by positivity)) (by positivity)
    linarith

private lemma flMul_twoPow_eq_or_max {r : ℤ} (hr : 0 ≤ r) {a : ℝ} (ha : a = (2 : ℝ) ^ r)
    {eMin eMax : ℤ} (heMin : eMin ≤ 0) (heMax : 53 + r < eMax) {flMul : ℝ → ℝ → ℝ}
    (hMul : IsFPMul2_53 eMin eMax flMul) {y : ℝ} (hy_mem : y ∈ fpGrid 2 53 eMin eMax)
    (hy_pos : 0 < y) :
    flMul a y = maxFpGrid 2 53 eMax ∨ (flMul a y = a * y ∧ y ≤ a * y) := by
  have ha_mem : a ∈ fpGrid 2 53 eMin eMax :=
    ha ▸ two_zpow_mem_fpGrid (by decide) (by omega) (by omega)
  have ha_ge : 1 ≤ a := ha ▸ one_le_zpow₀ (by norm_num) hr
  rcases isNearestIn_fpGrid_twoPow_mul hr (by omega) hy_mem hy_pos
      (ha ▸ hMul a y ha_mem hy_mem) with hmax | heq
  · exact Or.inl (by simpa [← ha] using hmax)
  · exact Or.inr ⟨by simpa [ha] using heq, by nlinarith⟩

private lemma flMul_twoPow_pos {r : ℤ} (hr : 0 ≤ r) {a : ℝ} (ha : a = (2 : ℝ) ^ r)
    {eMin eMax : ℤ} (heMin : eMin ≤ 0) (heMax : 53 + r < eMax) {flMul : ℝ → ℝ → ℝ}
    (hMul : IsFPMul2_53 eMin eMax flMul) {y : ℝ} (hy_mem : y ∈ fpGrid 2 53 eMin eMax)
    (hy_pos : 0 < y) : 0 < flMul a y ∧ y ≤ flMul a y := by
  have hy_le_max := le_maxFpGrid_of_mem_fpGrid (b := 2) le_rfl hy_mem
  rcases flMul_twoPow_eq_or_max hr ha heMin heMax hMul hy_mem hy_pos with hmax | ⟨heq, hge⟩
  · rw [hmax]; exact ⟨maxFpGrid_two_53_pos eMax, hy_le_max⟩
  · rw [heq]; exact ⟨lt_of_lt_of_le hy_pos hge, hge⟩

private lemma flAdd_double_eq_or_max {eMin eMax : ℤ} (he : eMin ≤ eMax) {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) {c : ℝ} (hc_mem : c ∈ fpGrid 2 53 eMin eMax)
    (hc_pos : 0 < c) : flAdd c c = maxFpGrid 2 53 eMax ∨ flAdd c c = 2 * c := by
  have h := hAdd c c hc_mem hc_mem
  rw [show c + c = (2 : ℝ) ^ (1 : ℤ) * c by rw [zpow_one]; ring] at h
  simpa using isNearestIn_fpGrid_twoPow_mul (by decide) he hc_mem hc_pos h

private lemma flRowSum_max_repeat {eMin eMax : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) (he : eMin ≤ eMax) :
    ∀ (m : ℕ), flRowSum flAdd (fun _ : Fin (m + 1) ↦ maxFpGrid 2 53 eMax) = maxFpGrid 2 53 eMax
  | 0 => rfl
  | m + 1 => by
    have hmax_mem := maxFpGrid_mem_fpGrid (b := 2) (p := 53) (eMin := eMin) (eMax := eMax)
      le_rfl (by decide) he
    have hmax_nonneg := maxFpGrid_nonneg (p := 53) le_rfl eMax
    rw [flRowSum, show Fin.init (fun _ : Fin (m + 2) ↦ maxFpGrid 2 53 eMax) =
        fun _ : Fin (m + 1) ↦ maxFpGrid 2 53 eMax from rfl, flRowSum_max_repeat hAdd he m]
    exact isNearestIn_fpGrid_ge_maxFpGrid le_rfl (by decide) he (by linarith)
      (hAdd _ _ hmax_mem hmax_mem)

private lemma flRowSum_basis_zero {eMin eMax : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) {x₀ : ℝ} (hx₀ : x₀ ∈ fpGrid 2 53 eMin eMax) :
    ∀ (n : ℕ), flRowSum flAdd (fun i : Fin (n + 1) ↦ if i.val = 0 then x₀ else 0) = x₀
  | 0 => rfl
  | n + 1 => by
    rw [flRowSum, show Fin.init (fun i : Fin (n + 2) ↦ if i.val = 0 then x₀ else 0) =
        fun i : Fin (n + 1) ↦ if i.val = 0 then x₀ else 0 from by ext i; simp [Fin.init],
      show (if (Fin.last (n + 1)).val = 0 then x₀ else 0) = 0 from by simp,
      flRowSum_basis_zero hAdd hx₀ n, flAdd_zero_right_of_mem hAdd hx₀]

private lemma flRowSum_zeros {b p : ℕ} {eMin eMax : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd b p eMin eMax flAdd) :
    ∀ (n : ℕ), flRowSum flAdd (0 : Fin n → ℝ) = 0
  | 0 => rfl | 1 => rfl
  | n + 2 => by
    rw [flRowSum, show Fin.init (0 : Fin (n + 2) → ℝ) = 0 from rfl, flRowSum_zeros hAdd (n + 1)]
    exact flAdd_zero_right_of_mem hAdd (zero_mem_fpGrid b p eMin eMax)

private lemma evalFP_zero_vec {eMin eMax : ℤ} {flAdd flMul : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) (hMul : IsFPMul2_53 eMin eMax flMul)
    {m n : ℕ} (L : AffineLayer m n) (hbias : L.bias = 0)
    (hW : ∀ j i, L.weight j i ∈ fpGrid 2 53 eMin eMax) :
    AffineLayer.evalFP flAdd flMul L 0 = 0 := by
  ext j; rw [evalFP_apply, hbias]; simp only [Pi.zero_apply]
  rw [show (fun i : Fin m ↦ flMul (L.weight j i) 0) = 0 from
      funext fun i ↦ flMul_zero_right_of_mem hMul (hW j i),
    flRowSum_zeros hAdd, flAdd_zero_right_of_mem hAdd (zero_mem_fpGrid 2 53 eMin eMax)]

private lemma evalFP_unit0_row {eMin eMax : ℤ} {flAdd flMul : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) (hMul : IsFPMul2_53 eMin eMax flMul)
    (h1 : (1 : ℝ) ∈ fpGrid 2 53 eMin eMax) {n : ℕ} (v : Fin (n + 1) → ℝ)
    (hv : ∀ i, v i ∈ fpGrid 2 53 eMin eMax) :
    flAdd (flRowSum flAdd fun i : Fin (n + 1) ↦
      flMul (if i.val = 0 then (1 : ℝ) else 0) (v i)) 0 = v 0 := by
  have hvec : (fun i : Fin (n + 1) ↦ flMul (if i.val = 0 then (1 : ℝ) else 0) (v i)) =
      fun i ↦ if i.val = 0 then v 0 else 0 := by
    ext i; by_cases hi : i.val = 0
    · obtain rfl : i = 0 := Fin.ext hi; simp [flMul_one_left_of_mem h1 hMul (hv 0)]
    · simp [hi, flMul_zero_left_of_mem hMul (hv i)]
  rw [hvec, flRowSum_basis_zero hAdd (hv 0) n, flAdd_zero_right_of_mem hAdd (hv 0)]

private lemma mem_fpGrid_of_cases {eMin eMax : ℤ} {a w : ℝ}
    (h1 : (1 : ℝ) ∈ fpGrid 2 53 eMin eMax) (ha : a ∈ fpGrid 2 53 eMin eMax)
    (hw : w = 0 ∨ w = 1 ∨ w = -1 ∨ w = a) : w ∈ fpGrid 2 53 eMin eMax := by
  rcases hw with rfl | rfl | rfl | rfl <;>
    simp [zero_mem_fpGrid, h1, neg_mem_fpGrid h1, ha]

private lemma flRowSum_const_ge_first {b p : ℕ} {eMin eMax : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd b p eMin eMax flAdd) {q : ℝ} (hq : q ∈ fpGrid b p eMin eMax) (hq0 : 0 ≤ q) :
    ∀ m : ℕ, q ≤ flRowSum flAdd (fun _ : Fin (m + 1) ↦ q)
  | 0 => le_rfl
  | m + 1 => by
    have hS : flRowSum flAdd (fun _ : Fin (m + 1) ↦ q) ∈ fpGrid b p eMin eMax :=
      flRowSum_mem_fpGrid hAdd _ (fun _ ↦ hq)
    have hprev := flRowSum_const_ge_first hAdd hq hq0 m
    rw [flRowSum]
    exact le_trans hprev (flAdd_ge_left hAdd hS hq hq0)

private noncomputable def flAddRepeat (flAdd : ℝ → ℝ → ℝ) (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => flAdd (flAddRepeat flAdd c k) c

private lemma flAddRepeat_mem_fpGrid {eMin eMax : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) {c : ℝ} (hc : c ∈ fpGrid 2 53 eMin eMax) :
    ∀ k : ℕ, flAddRepeat flAdd c k ∈ fpGrid 2 53 eMin eMax
  | 0 => zero_mem_fpGrid 2 53 eMin eMax
  | k + 1 => (hAdd _ c (flAddRepeat_mem_fpGrid hAdd hc k) hc).1

private lemma flRowSum_const_eq_flAddRepeat {eMin eMax : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) {c : ℝ} (hc : c ∈ fpGrid 2 53 eMin eMax) :
    ∀ k : ℕ, flRowSum flAdd (fun _ : Fin (k + 1) ↦ c) = flAddRepeat flAdd c (k + 1)
  | 0 => by simp [flRowSum, flAddRepeat, flAdd_zero_left_of_mem hAdd hc]
  | k + 1 => by
    rw [flRowSum, show Fin.init (fun _ : Fin (k + 2) ↦ c) = fun _ ↦ c from rfl,
      flRowSum_const_eq_flAddRepeat hAdd hc k]; rfl

private lemma flAddRepeat_mono {eMin eMax : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) {c : ℝ} (hc : c ∈ fpGrid 2 53 eMin eMax) (hc0 : 0 ≤ c)
    {i j : ℕ} (hij : i ≤ j) : flAddRepeat flAdd c i ≤ flAddRepeat flAdd c j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij; clear hij
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact le_trans ih (flAdd_ge_left hAdd (flAddRepeat_mem_fpGrid hAdd hc _) hc hc0)

private lemma flAddRepeat_max {eMin eMax : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) {c : ℝ} (hc : c ∈ fpGrid 2 53 eMin eMax) (hc0 : 0 ≤ c)
    {i j : ℕ} (hij : i ≤ j) (hmax : flAddRepeat flAdd c i = maxFpGrid 2 53 eMax) :
    flAddRepeat flAdd c j = maxFpGrid 2 53 eMax :=
  le_antisymm (le_maxFpGrid_of_mem_fpGrid le_rfl (flAddRepeat_mem_fpGrid hAdd hc j))
    (hmax ▸ flAddRepeat_mono hAdd hc hc0 hij)

private lemma flAddRepeat_stall {flAdd : ℝ → ℝ → ℝ} {c : ℝ} {m : ℕ}
    (hstall : flAddRepeat flAdd c (m + 1) = flAddRepeat flAdd c m) :
    ∀ d : ℕ, flAddRepeat flAdd c (m + d) = flAddRepeat flAdd c m
  | 0 => rfl
  | d + 1 => by
    rw [show m + (d + 1) = (m + d) + 1 by omega]
    change flAdd (flAddRepeat flAdd c (m + d)) c = flAddRepeat flAdd c m
    rw [flAddRepeat_stall hstall d]; exact hstall

private noncomputable def binadeUlp (S : ℝ) : ℝ :=
  if 0 < S then (2 : ℝ) ^ (Int.log 2 S - 52) else 0

private lemma fpGrid_add_lt_zpow_of_lt {eMin eMax E : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) {S c : ℝ}
    (hS : S ∈ fpGrid 2 53 eMin eMax) (hc : c ∈ fpGrid 2 53 eMin eMax)
    (he : eMin ≤ E) (hmax : flAdd S c ≠ maxFpGrid 2 53 eMax) (hlt : flAdd S c < (2 : ℝ) ^ E) :
    S + c < (2 : ℝ) ^ E := by
  by_contra hge; push Not at hge
  have he_range : eMin ≤ eMax := by
    by_contra hlt_range; push Not at hlt_range
    have hzero : ∀ {x : ℝ}, x ∈ fpGrid 2 53 eMin eMax → x = 0 := by
      intro x hx
      rcases hx with rfl | ⟨_, e, _, _, he1, he2, _⟩
      · rfl
      · omega
    have hpos : (0 : ℝ) < (2 : ℝ) ^ E := zpow_b_pos le_rfl E
    rw [hzero hS, hzero hc, add_zero] at hge
    linarith
  by_cases hfit : E ≤ eMax
  · exact absurd (isNearestIn_fpGrid_ge_of_mem_le (two_zpow_mem_fpGrid (by decide) he hfit)
      hge (hAdd S c hS hc)) (not_le_of_gt hlt)
  · have hmax_lt : maxFpGrid 2 53 eMax < (2 : ℝ) ^ (eMax + 1) := by
      rw [maxFpGrid, zpow_add₀ (by norm_num), zpow_one]
      simp only [Nat.cast_ofNat]
      have : (0 : ℝ) < (2 : ℝ) ^ (1 - (53 : ℤ)) := by positivity
      have : (0 : ℝ) < (2 : ℝ) ^ eMax := by positivity
      nlinarith
    have hpow : (2 : ℝ) ^ (eMax + 1) ≤ (2 : ℝ) ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact hmax (isNearestIn_fpGrid_ge_maxFpGrid le_rfl (by decide) he_range (by linarith)
      (hAdd S c hS hc))

private lemma flAddRepeat_ulp_inv_same_binade {eMin eMax eBase : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) {c S : ℝ}
    (hc_mem : c ∈ fpGrid 2 53 eMin eMax) (hS_mem : S ∈ fpGrid 2 53 eMin eMax)
    (hc_ge : (2 : ℝ) ^ eBase ≤ c) (hS_pos : 0 < S) (hk_pos : 0 < flAdd S c)
    (hsum_lt_eS1 : S + c < (2 : ℝ) ^ (Int.log 2 S + 1))
    (heS'_lt : Int.log 2 (flAdd S c) ≤ eBase + 52)
    (he_eq : Int.log 2 S = Int.log 2 (flAdd S c)) {k : ℕ}
    (hinv : (k : ℝ) * (2 : ℝ) ^ eBase ≤ S + 2 * binadeUlp S) :
    ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ eBase ≤ flAdd S c + 2 * binadeUlp (flAdd S c) := by
  set S' := flAdd S c
  obtain ⟨heS1, heS2, mS, hmS1, _, hS_eq⟩ := pos_mem_fpGrid_log_significand hS_mem hS_pos
  set eS := Int.log 2 S; set eS' := Int.log 2 S'
  have hbase_le_eS : eBase ≤ eS := by
    by_contra hlt; push Not at hlt
    have hhi := Int.lt_zpow_succ_log_self (b := 2) (by decide) S'
    simp only [Nat.cast_ofNat] at hhi
    have hpow := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show eS' + 1 ≤ eBase by omega)
    have hc_le : c ≤ S' := flAdd_ge_right hAdd hS_mem hc_mem (le_of_lt hS_pos)
    change S' < (2 : ℝ) ^ (eS' + 1) at hhi
    linarith
  have hstep_lt : S + (2 : ℝ) ^ eBase < (2 : ℝ) ^ (eS + 1) := by linarith
  let d : ℕ := (eBase - (eS - 52)).toNat
  have hd_eq : (2 : ℝ) ^ eBase = (2 ^ d : ℕ) * (2 : ℝ) ^ (eS - 52) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
      ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hsum_eq : S + (2 : ℝ) ^ eBase = ((mS + 2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ (eS - 52) := by
    rw [hS_eq, hd_eq, Nat.cast_add]; ring
  have hm_lt : mS + 2 ^ d < 2 ^ 53 := by
    by_contra hge; push Not at hge
    have h1 : ((2 ^ 53 : ℕ) : ℝ) * (2 : ℝ) ^ (eS - 52) ≤ S + (2 : ℝ) ^ eBase := by
      rw [hsum_eq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hge) (by positivity)
    have h2 : ((2 ^ 53 : ℕ) : ℝ) * (2 : ℝ) ^ (eS - 52) = (2 : ℝ) ^ (eS + 1) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1; push_cast; ring
    linarith
  have hmem_step : S + (2 : ℝ) ^ eBase ∈ fpGrid 2 53 eMin eMax := by
    have hmem := significand_mem_fpGrid (b := 2) (p := 53) (eMin := eMin) (eMax := eMax)
      le_rfl (by decide) false heS1 heS2 (Nat.le_trans hmS1 (Nat.le_add_right _ _)) hm_lt
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.cast_ofNat] at hmem
    rw [show ((53 : ℤ) - 1) = 52 by norm_num] at hmem
    rw [← hsum_eq] at hmem; exact hmem
  have hS'_ge := isNearestIn_fpGrid_ge_of_mem_le hmem_step (by linarith) (hAdd S c hS_mem hc_mem)
  have hbin_eq : binadeUlp S' = binadeUlp S := by
    simp only [binadeUlp, hk_pos, hS_pos, ↓reduceIte]
    change (2 : ℝ) ^ (eS' - 52) = (2 : ℝ) ^ (eS - 52); rw [he_eq]
  rw [hbin_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith

private lemma flAddRepeat_ulp_inv_next_binade {eMin eMax eBase : ℤ} {flAdd : ℝ → ℝ → ℝ}
    (hAdd : IsFPAdd2_53 eMin eMax flAdd) {c S : ℝ}
    (hc_mem : c ∈ fpGrid 2 53 eMin eMax) (hS_mem : S ∈ fpGrid 2 53 eMin eMax)
    (hc_ge : (2 : ℝ) ^ eBase ≤ c) (hS_pos : 0 < S) (hS'_pos : 0 < flAdd S c)
    (hsum_lt_max : S + c < maxFpGrid 2 53 eMax)
    (hsum_lt_eS'1 : S + c < (2 : ℝ) ^ (Int.log 2 (flAdd S c) + 1))
    (he_lt : Int.log 2 S + 1 ≤ Int.log 2 (flAdd S c)) {k : ℕ}
    (hinv : (k : ℝ) * (2 : ℝ) ^ eBase ≤ S + 2 * binadeUlp S) :
    ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ eBase ≤ flAdd S c + 2 * binadeUlp (flAdd S c) := by
  set S' := flAdd S c; set eS := Int.log 2 S; set eS' := Int.log 2 S'
  have hc_pos : 0 < c := lt_of_lt_of_le (zpow_b_pos le_rfl eBase) hc_ge
  have hulp_double : 2 * binadeUlp S ≤ binadeUlp S' := by
    simp only [binadeUlp, hS_pos, hS'_pos, ↓reduceIte]
    rw [show (2 : ℝ) * (2 : ℝ) ^ (eS - 52) = (2 : ℝ) ^ ((eS + 1) - 52) by
      rw [← zpow_one_add₀ (by norm_num)]; congr 1; ring]
    exact zpow_le_zpow_right₀ (by norm_num) (Int.sub_le_sub_right he_lt 52)
  have hS'_ge : S + (2 : ℝ) ^ eBase - binadeUlp S' ≤ S' := by
    by_cases hge : S + c ≤ S'
    · have hbin0 : 0 ≤ binadeUlp S' := by unfold binadeUlp; split_ifs; positivity
      linarith
    · push Not at hge
      have hlog_sum : Int.log 2 (S + c) = eS' :=
        int_log_eq_of_bounds (by decide) (by linarith)
          (le_trans (by simpa using Int.zpow_log_le_self (b := 2) (by decide) hS'_pos)
            (le_of_lt hge))
          hsum_lt_eS'1
      have hlow : (2 : ℝ) ^ eMin ≤ S + c :=
        le_trans (by simpa using pos_mem_fpGrid_ge_zpow (b := 2) le_rfl (by decide) hc_mem hc_pos)
          (by linarith)
      have hnear := isNearestIn_fpGrid_abs_sub_le_log (b := 2) (p := 53) le_rfl (by decide)
        hlow (le_of_lt hsum_lt_max) (hAdd S c hS_mem hc_mem)
      rw [hlog_sum] at hnear; simp only [Nat.cast_ofNat] at hnear
      have hmeps : machineEps 2 53 * (2 : ℝ) ^ eS' = (1 / 2 : ℝ) * binadeUlp S' := by
        simp only [machineEps, binadeUlp, hS'_pos, ↓reduceIte, Nat.cast_ofNat]
        rw [mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
      have hbin0 : 0 ≤ binadeUlp S' := by unfold binadeUlp; split_ifs; positivity
      rw [hmeps] at hnear; have := (abs_le.mp hnear).1; linarith
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith

private lemma flAddRepeat_ulp_inv {eMin eMax eBase : ℤ} (he : eMin ≤ eMax)
    {flAdd : ℝ → ℝ → ℝ} (hAdd : IsFPAdd2_53 eMin eMax flAdd)
    {c : ℝ} (hc_mem : c ∈ fpGrid 2 53 eMin eMax) (hc_ge : (2 : ℝ) ^ eBase ≤ c) :
    ∀ k : ℕ, flAddRepeat flAdd c k = maxFpGrid 2 53 eMax ∨
      (2 : ℝ) ^ (eBase + 53) ≤ flAddRepeat flAdd c k ∨
      (k : ℝ) * (2 : ℝ) ^ eBase ≤ flAddRepeat flAdd c k + 2 * binadeUlp (flAddRepeat flAdd c k)
  | 0 => by
    right; right
    rw [flAddRepeat.eq_1]
    simp [binadeUlp]
  | k + 1 => by
    have hc_pos : 0 < c := lt_of_lt_of_le (zpow_b_pos le_rfl eBase) hc_ge
    set S := flAddRepeat flAdd c k; set S' := flAddRepeat flAdd c (k + 1)
    have hS_mem := flAddRepeat_mem_fpGrid hAdd hc_mem k
    have hS'_mem := flAddRepeat_mem_fpGrid hAdd hc_mem (k + 1)
    have hS_le_S' : S ≤ S' := flAdd_ge_left hAdd hS_mem hc_mem (le_of_lt hc_pos)
    rcases flAddRepeat_ulp_inv he hAdd hc_mem hc_ge k with hmax | hbig | hinv
    · left; exact flAddRepeat_max hAdd hc_mem (le_of_lt hc_pos) (Nat.le_succ k) hmax
    · right; left; exact le_trans hbig hS_le_S'
    · by_cases hS'_max : S' = maxFpGrid 2 53 eMax
      · exact Or.inl hS'_max
      by_cases hS'_big : (2 : ℝ) ^ (eBase + 53) ≤ S'
      · exact Or.inr (Or.inl hS'_big)
      push Not at hS'_big; right; right
      have hS_nonneg : 0 ≤ S := flAddRepeat_mono hAdd hc_mem (le_of_lt hc_pos) (Nat.zero_le k)
      have hc_le_S' : c ≤ S' := flAdd_ge_right hAdd hS_mem hc_mem hS_nonneg
      have hS'_pos : 0 < S' := lt_of_lt_of_le hc_pos hc_le_S'
      rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
      · have hk0 : k = 0 := by
          by_contra hk
          have h1 := flAddRepeat_mono hAdd hc_mem (le_of_lt hc_pos) (Nat.one_le_iff_ne_zero.mpr hk)
          have hS1 : flAddRepeat flAdd c 1 = c := flAdd_zero_left_of_mem hAdd hc_mem
          linarith
        subst hk0; have hS'_eq : S' = c := by
          change flAdd S c = c; rw [← hS0, flAdd_zero_left_of_mem hAdd hc_mem]
        have hbin : 0 ≤ binadeUlp S' := by unfold binadeUlp; split_ifs; positivity
        simp only [Nat.zero_add, Nat.cast_one, one_mul]; linarith
      · have hsum_lt_max : S + c < maxFpGrid 2 53 eMax := by
          by_contra hge; push Not at hge
          exact hS'_max (isNearestIn_fpGrid_ge_maxFpGrid le_rfl (by decide) he hge
            (hAdd S c hS_mem hc_mem))
        obtain ⟨heS'1, _, _, _, _, _⟩ := pos_mem_fpGrid_log_significand hS'_mem hS'_pos
        set eS := Int.log 2 S; set eS' := Int.log 2 S'
        have heS_le_eS' : eS ≤ eS' := Int.log_mono_right hS_pos hS_le_S'
        have heS'_lt : eS' ≤ eBase + 52 := by
          by_contra hgt; push Not at hgt
          have hlo := Int.zpow_log_le_self (b := 2) (by decide) hS'_pos
          simp only [Nat.cast_ofNat] at hlo
          have hpow := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (show eBase + 53 ≤ eS' by omega)
          change (2 : ℝ) ^ eS' ≤ S' at hlo
          linarith
        have hsum_lt_eS'1 : S + c < (2 : ℝ) ^ (eS' + 1) :=
          fpGrid_add_lt_zpow_of_lt hAdd hS_mem hc_mem (by omega) hS'_max
            (by have h := Int.lt_zpow_succ_log_self (b := 2) (by decide) S'
                simp only [Nat.cast_ofNat] at h; exact h)
        by_cases he_eq : eS = eS'
        · exact flAddRepeat_ulp_inv_same_binade hAdd hc_mem hS_mem hc_ge hS_pos hS'_pos
            (by change S + c < (2 : ℝ) ^ (eS + 1); rw [he_eq]; exact hsum_lt_eS'1)
            heS'_lt he_eq hinv
        · exact flAddRepeat_ulp_inv_next_binade hAdd hc_mem hS_mem hc_ge hS_pos hS'_pos
            hsum_lt_max hsum_lt_eS'1 (by change eS + 1 ≤ eS'; omega) hinv

private lemma flAddRepeat_ge_of_ulp_inv {eMin eMax eBase : ℤ} (he : eMin ≤ eMax)
    {flAdd : ℝ → ℝ → ℝ} (hAdd : IsFPAdd2_53 eMin eMax flAdd)
    {c : ℝ} (hc_mem : c ∈ fpGrid 2 53 eMin eMax) (hc_ge : (2 : ℝ) ^ eBase ≤ c)
    {bExp k : ℕ} (hb : bExp ≤ 53)
    (hk : (2 : ℝ) ^ (bExp : ℕ) * (2 : ℝ) ^ eBase +
      2 * (2 : ℝ) ^ (eBase + (bExp : ℤ) - 53) ≤ (k : ℝ) * (2 : ℝ) ^ eBase) :
    flAddRepeat flAdd c k = maxFpGrid 2 53 eMax ∨
      (2 : ℝ) ^ (eBase + (bExp : ℤ)) ≤ flAddRepeat flAdd c k := by
  rcases flAddRepeat_ulp_inv he hAdd hc_mem hc_ge k with hmax | h53 | hinv
  · exact Or.inl hmax
  · right; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) h53
  · by_cases hlt : flAddRepeat flAdd c k < (2 : ℝ) ^ (eBase + (bExp : ℤ))
    · exfalso; set S := flAddRepeat flAdd c k
      have hk_pos : 0 < k := by
        by_contra h0; have hk0 : k = 0 := by omega
        subst hk0; simp only [Nat.cast_zero, zero_mul] at hk
        have : (0 : ℝ) < (2 : ℝ) ^ (bExp : ℕ) * (2 : ℝ) ^ eBase +
            2 * (2 : ℝ) ^ (eBase + (bExp : ℤ) - 53) := by positivity
        linarith
      have hS_pos : 0 < S := by
        by_contra hle; push Not at hle
        have hS0 : S = 0 := le_antisymm hle (flAddRepeat_mono hAdd hc_mem
          (le_of_lt (lt_of_lt_of_le (zpow_b_pos le_rfl eBase) hc_ge)) (Nat.zero_le k))
        have hbin0 : binadeUlp S = 0 := by simp [binadeUlp, hle]
        have : (0 : ℝ) < (k : ℝ) * (2 : ℝ) ^ eBase :=
          mul_pos (by exact_mod_cast hk_pos) (zpow_b_pos le_rfl eBase)
        linarith
      have hlog_lt : Int.log 2 S ≤ eBase + (bExp : ℤ) - 1 := by
        by_contra hge; push Not at hge
        have hlo := Int.zpow_log_le_self (b := 2) (by decide) hS_pos
        simp only [Nat.cast_ofNat] at hlo
        have hpow := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (show eBase + (bExp : ℤ) ≤ Int.log 2 S by omega)
        linarith
      have h2ulp : 2 * binadeUlp S ≤ 2 * (2 : ℝ) ^ (eBase + (bExp : ℤ) - 53) := by
        simp only [binadeUlp, hS_pos, ↓reduceIte]
        have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (show Int.log 2 S - 52 ≤ eBase + (bExp : ℤ) - 53 by omega)
        linarith
      have hpow_eq : (2 : ℝ) ^ (bExp : ℕ) * (2 : ℝ) ^ eBase = (2 : ℝ) ^ (eBase + (bExp : ℤ)) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
      linarith
    · exact Or.inr (not_lt.mp hlt)

private lemma flAddRepeat_ge_of_small_exp {eMin eMax eBase : ℤ} (he : eMin ≤ eMax)
    {flAdd : ℝ → ℝ → ℝ} (hAdd : IsFPAdd2_53 eMin eMax flAdd)
    {c : ℝ} (hc_mem : c ∈ fpGrid 2 53 eMin eMax) (hc_ge : (2 : ℝ) ^ eBase ≤ c)
    {bExp k : ℕ} (hb : bExp ≤ 51) (hk : 2 ^ bExp + 1 ≤ k) :
    flAddRepeat flAdd c k = maxFpGrid 2 53 eMax ∨
      (2 : ℝ) ^ (eBase + (bExp : ℤ)) ≤ flAddRepeat flAdd c k := by
  refine flAddRepeat_ge_of_ulp_inv he hAdd hc_mem hc_ge (by omega) ?_
  have hk_real : ((2 ^ bExp + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (2 : ℝ) ^ (bExp : ℕ) * (2 : ℝ) ^ eBase + (2 : ℝ) ^ eBase ≤
    (k : ℝ) * (2 : ℝ) ^ eBase := by
    have := mul_le_mul_of_nonneg_right hk_real (le_of_lt (zpow_b_pos le_rfl eBase))
    push_cast at this; linarith
  have h2 : 2 * (2 : ℝ) ^ (eBase + (bExp : ℤ) - 53) ≤ (2 : ℝ) ^ eBase := by
    rw [show (2 : ℝ) * (2 : ℝ) ^ (eBase + (bExp : ℤ) - 53) = (2 : ℝ) ^ (eBase + (bExp : ℤ) - 52) by
      rw [← zpow_one_add₀ (by norm_num)]; congr 1; ring]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  linarith

private lemma fpGrid_strict_step_above_53 {eMin eMax e₀ : ℤ} {u v : ℝ}
    (hu_mem : u ∈ fpGrid 2 53 eMin eMax) (hv_mem : v ∈ fpGrid 2 53 eMin eMax)
    (hu_ge : (2 : ℝ) ^ (e₀ + 53) ≤ u) (huv : u < v) : u + (2 : ℝ) ^ (e₀ + 1) ≤ v := by
  have hu_pos : 0 < u := lt_of_lt_of_le (zpow_b_pos le_rfl _) hu_ge
  have hv_pos : 0 < v := lt_trans hu_pos huv
  obtain ⟨_, _, m1, _, _, hu_eq⟩ := pos_mem_fpGrid_log_significand hu_mem hu_pos
  obtain ⟨_, _, m2, _, _, hv_eq⟩ := pos_mem_fpGrid_log_significand hv_mem hv_pos
  set l1 := Int.log 2 u; set l2 := Int.log 2 v
  have hl1_ge : e₀ + 53 ≤ l1 := by
    by_contra hlt; push Not at hlt
    have hhi := Int.lt_zpow_succ_log_self (b := 2) (by decide) u
    simp only [Nat.cast_ofNat] at hhi
    have hpow := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show l1 + 1 ≤ e₀ + 53 by omega)
    change u < (2 : ℝ) ^ (l1 + 1) at hhi
    linarith
  have hl1_le_l2 : l1 ≤ l2 := Int.log_mono_right hu_pos (le_of_lt huv)
  let d : ℕ := (l2 - l1).toNat
  have hpow_split : (2 : ℝ) ^ (l2 - 52) = ((2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ (l1 - 52) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
      ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hm1_lt : m1 < m2 * 2 ^ d := by
    by_contra hge; push Not at hge
    have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast hge :
      (m2 : ℝ) * ((2 ^ d : ℕ) : ℝ) ≤ (m1 : ℝ)) (show (0 : ℝ) ≤ (2 : ℝ) ^ (l1 - 52) by positivity)
    rw [mul_assoc, ← hpow_split, ← hv_eq, ← hu_eq] at hmul; linarith
  have h1 : (2 : ℝ) ^ (l1 - 52) ≤ v - u := by
    have hnat : (1 : ℝ) ≤ ((m2 * 2 ^ d - m1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ m2 * 2 ^ d - m1)
    rw [Nat.cast_sub (le_of_lt hm1_lt), Nat.cast_mul] at hnat
    have hmul := mul_le_mul_of_nonneg_right hnat (show (0 : ℝ) ≤ (2 : ℝ) ^ (l1 - 52) by positivity)
    rwa [one_mul, sub_mul, mul_assoc, ← hpow_split, ← hv_eq, ← hu_eq] at hmul
  have h2 : (2 : ℝ) ^ (e₀ + 1) ≤ (2 : ℝ) ^ (l1 - 52) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  linarith

end Papers.arxiv_2210_00805
