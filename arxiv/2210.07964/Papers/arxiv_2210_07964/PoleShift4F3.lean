module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expression for the exact curved surface area of a frustum of hemiellipsoid,
   through hypergeometric function approach", arXiv:2210.07964 (v1),
   https://arxiv.org/abs/2210.07964. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Papers.arxiv_2210_07964.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Negative-Integer Lower-Parameter Pole Shift for ${}_4F_3$ (Theorem 1.1)

This module proves Theorem 1.1 (`Frustum.tex`, Eq. `A13.50`, L80–105) in both partially
regularized (`poleRegularized4F3`, `theorem_1_1_hasSum`, `theorem_1_1`) and Olver-regularized
(`theorem_1_1_regularized`) forms, together with the identification of `poleRegularized4F3` with
`Γ(E) Γ(G) Complex.regularizedHGFun {A, B, C, D} {E, G, -p} z` when `E` and `G` are non-resonant
(`poleRegularized4F3_eq_gamma_mul_regularizedHGFun`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_07964.theorem_1_1_regularized`: Olver-regularized ${}_4\tilde{F}_3$
  pole-shift factorization for a negative integer lower parameter `-(p : ℂ)` on `‖z‖ < 1`.
* `Papers.arxiv_2210_07964.theorem_1_1_hasSum` and `theorem_1_1`: convergent-series (`HasSum`)
  and `tsum` forms of Theorem 1.1 (`Eq. A13.50`) for `poleRegularized4F3 A B C D E G p z` without
  lower-parameter non-resonance restrictions on `E` and `G`.
* `Papers.arxiv_2210_07964.poleRegularized4F3_eq_gamma_mul_regularizedHGFun`: exact link between
  `poleRegularized4F3` and `Γ(E) Γ(G) Complex.regularizedHGFun` for non-resonant `E, G`.

## Source correspondence

* Section `\label{IP}`, Theorem 1.1 (`\label{A13.50}`, `Frustum.tex:80–105`):
  `theorem_1_1_regularized`, `theorem_1_1_hasSum`, `theorem_1_1`,
  `poleRegularized4F3_eq_gamma_mul_regularizedHGFun`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_07964

open Finset Polynomial
open scoped Nat Topology

private lemma ascPochhammer_eval_add_nat {K : Type*} [CommSemiring K] (m n : ℕ) (a : K) :
    (ascPochhammer K (m + n)).eval a =
      (ascPochhammer K m).eval a * (ascPochhammer K n).eval (a + m) := by
  have h1 : (X + (m : K[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ K) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]
  simp

private lemma complex_gamma_add_nat_eq_mul (w : ℂ) (k : ℕ) (hw : ∀ n < k, w + (n : ℂ) ≠ 0) :
    Complex.Gamma (w + k) = Complex.Gamma w * (ascPochhammer ℂ k).eval w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hwk : w + (k : ℂ) ≠ 0 := hw k (Nat.lt_succ_self k)
    have hadd : w + ((k + 1 : ℕ) : ℂ) = (w + k) + 1 := by push_cast; ring
    rw [hadd, Complex.Gamma_add_one (w + k) hwk, ih (fun n hn ↦ hw n (Nat.lt_succ_of_lt hn)),
      ascPochhammer_succ_eval]
    ring

private lemma hasSum_regularizedHGFun_of_card_eq_add_one {a b : Multiset ℂ}
    (h : a.card = b.card + 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ Complex.regularizedHGFunCoeff a b n * z ^ n)
      (Complex.regularizedHGFun a b z) := by
  have hrad := Complex.radius_regularizedHGFunSeries_ge_one h
  have hmem : z ∈ Metric.eball (0 : ℂ) (Complex.regularizedHGFunSeries a b).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_lt_one.mpr hz)
  simpa [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
    (Complex.regularizedHGFunSeries a b).hasSum hmem

/-- Olver-regularized ${}_4\tilde{F}_3$ pole-shift factorization for a negative integer lower
parameter `-(p : ℂ)` on `‖z‖ < 1` (Theorem 1.1 regularized form, `Frustum.tex:80–105`). -/
theorem theorem_1_1_regularized (A B C D E G : ℂ) (p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.regularizedHGFun {A, B, C, D} {E, G, -(p : ℂ)} z =
      ((ascPochhammer ℂ (p + 1)).eval A * (ascPochhammer ℂ (p + 1)).eval B *
        (ascPochhammer ℂ (p + 1)).eval C * (ascPochhammer ℂ (p + 1)).eval D * z ^ (p + 1)) *
      Complex.regularizedHGFun {A + p + 1, B + p + 1, C + p + 1, D + p + 1}
        {E + p + 1, G + p + 1, 2 + (p : ℂ)} z := by
  let a : Multiset ℂ := {A, B, C, D}
  let b : Multiset ℂ := {E, G, -(p : ℂ)}
  let a' : Multiset ℂ := {A + p + 1, B + p + 1, C + p + 1, D + p + 1}
  let b' : Multiset ℂ := {E + p + 1, G + p + 1, 2 + (p : ℂ)}
  have hcard : a.card = b.card + 1 := by simp [a, b]
  have hcard' : a'.card = b'.card + 1 := by simp [a', b']
  have hs := hasSum_regularizedHGFun_of_card_eq_add_one hcard hz
  have hs' := hasSum_regularizedHGFun_of_card_eq_add_one hcard' hz
  have hsplit := hs.summable.sum_add_tsum_nat_add (p + 1)
  rw [hs.tsum_eq] at hsplit
  have hhead : ∑ r ∈ range (p + 1), Complex.regularizedHGFunCoeff a b r * z ^ r = 0 := by
    refine sum_eq_zero fun r hr ↦ mul_eq_zero_of_left ?_ _
    have hrp : r ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hr)
    refine Complex.regularizedHGFunCoeff_eq_zero_right a b r (p - r) ?_
    have hsub : -(r : ℂ) - ((p - r : ℕ) : ℂ) = -(p : ℂ) := by
      rw [Nat.cast_sub hrp]
      ring
    rw [hsub]
    simp [b]
  have htail : ∀ k : ℕ, Complex.regularizedHGFunCoeff a b (k + (p + 1)) * z ^ (k + (p + 1)) =
      ((ascPochhammer ℂ (p + 1)).eval A * (ascPochhammer ℂ (p + 1)).eval B *
        (ascPochhammer ℂ (p + 1)).eval C * (ascPochhammer ℂ (p + 1)).eval D * z ^ (p + 1)) *
      (Complex.regularizedHGFunCoeff a' b' k * z ^ k) := by
    intro k
    have hpoch : ∀ X : ℂ, (ascPochhammer ℂ (k + (p + 1))).eval X =
        (ascPochhammer ℂ (p + 1)).eval X * (ascPochhammer ℂ k).eval (X + p + 1) := fun X ↦ by
      rw [add_comm k (p + 1), ascPochhammer_eval_add_nat]
      congr 2
      push_cast
      ring
    have hG1 : Complex.Gamma (-(p : ℂ) + ((k + (p + 1) : ℕ) : ℂ)) = (k ! : ℂ) := by
      have harg : -(p : ℂ) + ((k + (p + 1) : ℕ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
      rw [harg, Complex.Gamma_nat_eq_factorial]
    have hG2 : Complex.Gamma ((2 + (p : ℂ)) + (k : ℂ)) = ((k + (p + 1))! : ℂ) := by
      have harg : (2 + (p : ℂ)) + (k : ℂ) = ((k + (p + 1) : ℕ) : ℂ) + 1 := by push_cast; ring
      rw [harg, Complex.Gamma_nat_eq_factorial]
    have ha_prod : (a.map (ascPochhammer ℂ (k + (p + 1))).eval).prod =
        (ascPochhammer ℂ (k + (p + 1))).eval A * (ascPochhammer ℂ (k + (p + 1))).eval B *
          (ascPochhammer ℂ (k + (p + 1))).eval C * (ascPochhammer ℂ (k + (p + 1))).eval D := by
      simp [a, mul_assoc]
    have ha'_prod : (a'.map (ascPochhammer ℂ k).eval).prod =
        (ascPochhammer ℂ k).eval (A + p + 1) * (ascPochhammer ℂ k).eval (B + p + 1) *
          (ascPochhammer ℂ k).eval (C + p + 1) * (ascPochhammer ℂ k).eval (D + p + 1) := by
      simp [a', mul_assoc]
    have hb_prod : (b.map (Complex.Gamma <| · + ((k + (p + 1) : ℕ) : ℂ))).prod =
        Complex.Gamma (E + p + 1 + k) * Complex.Gamma (G + p + 1 + k) * (k ! : ℂ) := by
      simp only [b, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton, hG1]
      have hE : E + ((k + (p + 1) : ℕ) : ℂ) = E + p + 1 + k := by push_cast; ring
      have hG : G + ((k + (p + 1) : ℕ) : ℂ) = G + p + 1 + k := by push_cast; ring
      rw [hE, hG, mul_assoc]
    have hb'_prod : (b'.map (Complex.Gamma <| · + (k : ℂ))).prod =
        Complex.Gamma (E + p + 1 + k) * Complex.Gamma (G + p + 1 + k) *
          ((k + (p + 1))! : ℂ) := by
      simp only [b', Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton, hG2]
      have hE : (E + (p : ℂ) + 1) + (k : ℂ) = E + p + 1 + k := by ring
      have hG : (G + (p : ℂ) + 1) + (k : ℂ) = G + p + 1 + k := by ring
      rw [hE, hG, mul_assoc]
    rw [Complex.regularizedHGFunCoeff, Complex.regularizedHGFunCoeff, ha_prod, ha'_prod,
      hb_prod, hb'_prod, hpoch A, hpoch B, hpoch C, hpoch D, pow_add,
      mul_comm (z ^ k) (z ^ (p + 1))]
    ring
  rw [← hsplit, hhead, zero_add]
  simp_rw [htail, tsum_mul_left, hs'.tsum_eq]
  dsimp only [a', b']

private lemma poleRegularized4F3Term_eq_zero_of_le (A B C D E G : ℂ) {p r : ℕ} (hr : r ≤ p)
    (z : ℂ) :
    poleRegularized4F3Term A B C D E G p z r = 0 := by
  rw [poleRegularized4F3Term_def]
  have harg : -(p : ℂ) + (r : ℂ) = -((p - r : ℕ) : ℂ) := by
    rw [Nat.cast_sub hr]
    ring
  rw [harg, Complex.Gamma_neg_nat_eq_zero]
  simp

private lemma factorial_mul_ascPochhammer_two_add (p k : ℕ) :
    ((p + 1)! : ℂ) * (ascPochhammer ℂ k).eval (2 + (p : ℂ)) = ((k + (p + 1))! : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih,
      show k + 1 + (p + 1) = (k + (p + 1)) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring

private lemma poleRegularized4F3Term_add_succ (A B C D E G : ℂ) (p : ℕ) (z : ℂ) (k : ℕ) :
    poleRegularized4F3Term A B C D E G p z (k + (p + 1)) =
      ((ascPochhammer ℂ (p + 1)).eval A * (ascPochhammer ℂ (p + 1)).eval B *
        (ascPochhammer ℂ (p + 1)).eval C * (ascPochhammer ℂ (p + 1)).eval D * z ^ (p + 1) /
        ((ascPochhammer ℂ (p + 1)).eval E * (ascPochhammer ℂ (p + 1)).eval G *
          ((p + 1)! : ℂ))) *
      Hypergeometric.generalizedCoeff ![A + p + 1, B + p + 1, C + p + 1, D + p + 1]
        ![E + p + 1, G + p + 1, 2 + (p : ℂ)] z k := by
  have hpoch (X : ℂ) : (ascPochhammer ℂ (k + (p + 1))).eval X =
      (ascPochhammer ℂ (p + 1)).eval X * (ascPochhammer ℂ k).eval (X + p + 1) := by
    rw [add_comm k (p + 1), ascPochhammer_eval_add_nat]
    congr 2
    push_cast
    ring
  have hG1 : Complex.Gamma (-(p : ℂ) + ((k + (p + 1) : ℕ) : ℂ)) = (k ! : ℂ) := by
    rw [show -(p : ℂ) + ((k + (p + 1) : ℕ) : ℂ) = (k : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  have hprod4 : (∏ i : Fin 4, (ascPochhammer ℂ k).eval
        (![A + p + 1, B + p + 1, C + p + 1, D + p + 1] i)) =
      (ascPochhammer ℂ k).eval (A + p + 1) * (ascPochhammer ℂ k).eval (B + p + 1) *
        (ascPochhammer ℂ k).eval (C + p + 1) * (ascPochhammer ℂ k).eval (D + p + 1) := by
    rw [Fin.prod_univ_four]; rfl
  have hprod3 : (∏ j : Fin 3, (ascPochhammer ℂ k).eval
        (![E + p + 1, G + p + 1, 2 + (p : ℂ)] j)) =
      (ascPochhammer ℂ k).eval (E + p + 1) * (ascPochhammer ℂ k).eval (G + p + 1) *
        (ascPochhammer ℂ k).eval (2 + (p : ℂ)) := by
    rw [Fin.prod_univ_three]; rfl
  rw [poleRegularized4F3Term_def, Hypergeometric.generalizedCoeff_def, hprod4, hprod3,
    hpoch A, hpoch B, hpoch C, hpoch D, hpoch E, hpoch G, hG1,
    ← factorial_mul_ascPochhammer_two_add p k, pow_add, div_mul_div_comm]
  congr 1 <;> ring

private lemma summable_generalizedCoeff_four_three (a₀ a₁ a₂ a₃ b₀ b₁ : ℂ) (p : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    Summable (Hypergeometric.generalizedCoeff ![a₀, a₁, a₂, a₃] ![b₀, b₁, 2 + (p : ℂ)] z) := by
  by_cases hb₀ : ∃ m : ℕ, b₀ + (m : ℂ) = 0
  · rcases hb₀ with ⟨m, hm⟩
    refine summable_of_ne_finset_zero (s := range (m + 1)) fun k hk ↦ ?_
    have hmk : m < k := Nat.lt_of_not_ge fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle))
    have h0 : (ascPochhammer ℂ k).eval b₀ = 0 := by
      rw [eq_neg_of_add_eq_zero_left hm]
      exact ascPochhammer_eval_neg_natCast_of_lt hmk
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three]
    simp [h0]
  · by_cases hb₁ : ∃ m : ℕ, b₁ + (m : ℂ) = 0
    · rcases hb₁ with ⟨m, hm⟩
      refine summable_of_ne_finset_zero (s := range (m + 1)) fun k hk ↦ ?_
      have hmk : m < k := Nat.lt_of_not_ge fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle))
      have h0 : (ascPochhammer ℂ k).eval b₁ = 0 := by
        rw [eq_neg_of_add_eq_zero_left hm]
        exact ascPochhammer_eval_neg_natCast_of_lt hmk
      rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three]
      simp [h0]
    · push Not at hb₀ hb₁
      have hb₂ : ∀ n : ℕ, (2 + (p : ℂ)) + (n : ℂ) ≠ 0 := fun n ↦ by
        rw [show (2 + (p : ℂ)) + n = ((2 + p + n : ℕ) : ℂ) by push_cast; ring]
        exact Nat.cast_ne_zero.mpr (by omega)
      let a : Fin 4 → ℂ := ![a₀, a₁, a₂, a₃]
      let b : Fin 3 → ℂ := ![b₀, b₁, 2 + (p : ℂ)]
      have hb_all : ∀ j : Fin 3, ∀ n : ℕ, b j + (n : ℂ) ≠ 0 := fun j n ↦ by
        fin_cases j
        · exact hb₀ n
        · exact hb₁ n
        · exact hb₂ n
      have hs := (hasSum_regularizedHGFun_of_card_eq_add_one
        (a := {a₀, a₁, a₂, a₃}) (b := {b₀, b₁, 2 + (p : ℂ)}) (by simp) hz).mul_left
        (∏ j : Fin 3, Complex.Gamma (b j))
      refine hs.summable.congr fun k ↦ ?_
      have hcoeff := Hypergeometric.gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff
        a b z k hb_all
      have ha_ms : Multiset.ofList (List.ofFn a) = {a₀, a₁, a₂, a₃} := rfl
      have hb_ms : Multiset.ofList (List.ofFn b) = {b₀, b₁, 2 + (p : ℂ)} := rfl
      rw [ha_ms, hb_ms] at hcoeff
      rw [← mul_assoc, hcoeff]

/-- Convergent-series (`HasSum`) form of Theorem 1.1 (`Frustum.tex`, Eq. `A13.50`, L80–105):
for all `A, B, C, D, E, G : ℂ`, `p : ℕ`, and `‖z‖ < 1`, the `r`-indexed series
`poleRegularized4F3Term A B C D E G p z` converges to the shifted ${}_4F_3$ expression. -/
theorem theorem_1_1_hasSum (A B C D E G : ℂ) (p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (poleRegularized4F3Term A B C D E G p z)
      (((ascPochhammer ℂ (p + 1)).eval A * (ascPochhammer ℂ (p + 1)).eval B *
        (ascPochhammer ℂ (p + 1)).eval C * (ascPochhammer ℂ (p + 1)).eval D * z ^ (p + 1) /
        ((ascPochhammer ℂ (p + 1)).eval E * (ascPochhammer ℂ (p + 1)).eval G *
          ((p + 1)! : ℂ))) *
      Hypergeometric.generalized ![A + p + 1, B + p + 1, C + p + 1, D + p + 1]
        ![E + p + 1, G + p + 1, 2 + (p : ℂ)] z) := by
  let P : ℂ := (ascPochhammer ℂ (p + 1)).eval A * (ascPochhammer ℂ (p + 1)).eval B *
    (ascPochhammer ℂ (p + 1)).eval C * (ascPochhammer ℂ (p + 1)).eval D * z ^ (p + 1) /
    ((ascPochhammer ℂ (p + 1)).eval E * (ascPochhammer ℂ (p + 1)).eval G * ((p + 1)! : ℂ))
  have hsum_gen : HasSum
      (Hypergeometric.generalizedCoeff ![A + p + 1, B + p + 1, C + p + 1, D + p + 1]
        ![E + p + 1, G + p + 1, 2 + (p : ℂ)] z)
      (Hypergeometric.generalized ![A + p + 1, B + p + 1, C + p + 1, D + p + 1]
        ![E + p + 1, G + p + 1, 2 + (p : ℂ)] z) := by
    rw [Hypergeometric.generalized_def]
    exact (summable_generalizedCoeff_four_three (A + p + 1) (B + p + 1) (C + p + 1) (D + p + 1)
      (E + p + 1) (G + p + 1) p hz).hasSum
  have htail : HasSum (fun k : ℕ ↦ poleRegularized4F3Term A B C D E G p z (k + (p + 1)))
      (P * Hypergeometric.generalized ![A + p + 1, B + p + 1, C + p + 1, D + p + 1]
        ![E + p + 1, G + p + 1, 2 + (p : ℂ)] z) :=
    (hsum_gen.mul_left P).congr_fun fun k ↦
      poleRegularized4F3Term_add_succ A B C D E G p z k
  have hhead : ∑ r ∈ range (p + 1), poleRegularized4F3Term A B C D E G p z r = 0 :=
    sum_eq_zero fun r hr ↦
      poleRegularized4F3Term_eq_zero_of_le A B C D E G (Nat.lt_succ_iff.mp (mem_range.mp hr)) z
  rw [← sub_zero (P * _), ← hhead] at htail
  exact (hasSum_nat_add_iff' (p + 1)).mp htail

/-- **Theorem 1.1** (`Frustum.tex`, Eq. `A13.50`, L80–105): for `p : ℕ` and `‖z‖ < 1`, the
partially regularized series `poleRegularized4F3 A B C D E G p z` equals
`((A)_{p+1} (B)_{p+1} (C)_{p+1} (D)_{p+1} z^(p+1) / ((E)_{p+1} (G)_{p+1} (p+1)!)) *`
`₄F₃(A + p + 1, B + p + 1, C + p + 1, D + p + 1; E + p + 1, G + p + 1, 2 + p; z)`. -/
theorem theorem_1_1 (A B C D E G : ℂ) (p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    poleRegularized4F3 A B C D E G p z =
      ((ascPochhammer ℂ (p + 1)).eval A * (ascPochhammer ℂ (p + 1)).eval B *
        (ascPochhammer ℂ (p + 1)).eval C * (ascPochhammer ℂ (p + 1)).eval D * z ^ (p + 1) /
        ((ascPochhammer ℂ (p + 1)).eval E * (ascPochhammer ℂ (p + 1)).eval G *
          ((p + 1)! : ℂ))) *
      Hypergeometric.generalized ![A + p + 1, B + p + 1, C + p + 1, D + p + 1]
        ![E + p + 1, G + p + 1, 2 + (p : ℂ)] z := by
  rw [poleRegularized4F3_def, (theorem_1_1_hasSum A B C D E G p hz).tsum_eq]

/-- Identification of `poleRegularized4F3 A B C D E G p z` with
`Γ(E) Γ(G) Complex.regularizedHGFun {A, B, C, D} {E, G, -(p : ℂ)} z` on `‖z‖ < 1` whenever the
lower parameters `E` and `G` are non-resonant (`E + k ≠ 0` and `G + k ≠ 0` for all `k : ℕ`). -/
theorem poleRegularized4F3_eq_gamma_mul_regularizedHGFun (A B C D : ℂ) {E G : ℂ}
    (hE : ∀ k : ℕ, E + k ≠ 0) (hG : ∀ k : ℕ, G + k ≠ 0) (p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    poleRegularized4F3 A B C D E G p z =
      Complex.Gamma E * Complex.Gamma G *
        Complex.regularizedHGFun {A, B, C, D} {E, G, -(p : ℂ)} z := by
  have hs := (hasSum_regularizedHGFun_of_card_eq_add_one
    (a := {A, B, C, D}) (b := {E, G, -(p : ℂ)}) (by simp) hz).mul_left
    (Complex.Gamma E * Complex.Gamma G)
  have hGE_ne : Complex.Gamma E ≠ 0 := by
    rw [Ne, Complex.Gamma_eq_zero_iff]
    rintro ⟨k, hk⟩
    exact hE k (by linear_combination hk)
  have hGG_ne : Complex.Gamma G ≠ 0 := by
    rw [Ne, Complex.Gamma_eq_zero_iff]
    rintro ⟨k, hk⟩
    exact hG k (by linear_combination hk)
  have hterm : ∀ r : ℕ,
      (Complex.Gamma E * Complex.Gamma G) *
        (Complex.regularizedHGFunCoeff {A, B, C, D} {E, G, -(p : ℂ)} r * z ^ r) =
      poleRegularized4F3Term A B C D E G p z r := fun r ↦ by
    have hGE : Complex.Gamma (E + r) = Complex.Gamma E * (ascPochhammer ℂ r).eval E :=
      complex_gamma_add_nat_eq_mul E r (fun n _ ↦ hE n)
    have hGG : Complex.Gamma (G + r) = Complex.Gamma G * (ascPochhammer ℂ r).eval G :=
      complex_gamma_add_nat_eq_mul G r (fun n _ ↦ hG n)
    rw [Complex.regularizedHGFunCoeff, poleRegularized4F3Term_def]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, hGE, hGG]
    have hmul : (Complex.Gamma E * Complex.Gamma G) *
          (((ascPochhammer ℂ r).eval A *
            ((ascPochhammer ℂ r).eval B *
              ((ascPochhammer ℂ r).eval C * (ascPochhammer ℂ r).eval D))) /
          ((r ! : ℂ) * (Complex.Gamma E * (ascPochhammer ℂ r).eval E *
            (Complex.Gamma G * (ascPochhammer ℂ r).eval G *
              Complex.Gamma (-(p : ℂ) + (r : ℂ))))) * z ^ r) =
        ((Complex.Gamma E * Complex.Gamma G) *
          ((ascPochhammer ℂ r).eval A * (ascPochhammer ℂ r).eval B *
            (ascPochhammer ℂ r).eval C * (ascPochhammer ℂ r).eval D * z ^ r)) /
        ((Complex.Gamma E * Complex.Gamma G) *
          ((ascPochhammer ℂ r).eval E * (ascPochhammer ℂ r).eval G *
            Complex.Gamma (-(p : ℂ) + (r : ℂ)) * (r ! : ℂ))) := by ring
    rw [hmul, mul_div_mul_left _ _ (mul_ne_zero hGE_ne hGG_ne)]
  rw [poleRegularized4F3_def, ← hs.tsum_eq]
  exact tsum_congr fun r ↦ (hterm r).symm

end Papers.arxiv_2210_07964

end
