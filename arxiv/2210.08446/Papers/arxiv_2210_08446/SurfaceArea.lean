module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expression for the exact curved surface area and volume of a hyperboloid of one
   sheet via Mellin-Barnes type contour integration", arXiv:2210.08446 (v1),
   https://arxiv.org/abs/2210.08446. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.SrivastavaDaoust
public import Papers.arxiv_2210_08446.SurfaceAreaDefs

import Mathlib.Data.Nat.Choose.Central
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Papers.arxiv_2210_08446.SurfaceAreaSeries

/-!
# Closed-Form Curved Surface Area of a Hyperboloid of One Sheet (Theorem 4)

This module formalizes Theorem 4 of Pathan, Qureshi, and Majid for the exact curved surface area
$\hat{S}$ of a finite frustum of a hyperboloid of one sheet
$$\frac{x^2}{a^2} + \frac{y^2}{b^2} - \frac{z^2}{c^2} = 1, \qquad a > b > 0,\ c > 0,$$
bounded between the horizontal planes $z = 0$ and $z = H > 0$, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. `theorem4`: identifies the triple hypergeometric series expansion from
   `Papers.arxiv_2210_08446.SurfaceAreaSeries` (`curvedSurfaceArea_eq_tsum_triple`) with the
   Srivastava–Daoust generalized Lauricella function `Hypergeometric.srivastavaDaoust` on the sharp
   convergence domain $(1 + (1 - b^2 / a^2)) \cdot |a^2 (1 - \lambda^2) / (c^2 \lambda^2)| \le 1$.
2. `theorem4_hypotheses_witness` and `theorem4_boundary_witness`: verify joint non-vacuity of all
   geometric and convergence hypotheses of `theorem4` both in the interior ($(2, 1, 2, 1)$) and on
   the exact convergence boundary ($(3, 12/5, 3, 5)$).
3. `theorem4_literal_counterexample`: Case-1 counterexample showing that the literal conditions
   printed in `Hyperboloidofonesheet.tex:500-512` (which omit the coupled convergence condition)
   are satisfied by $(a, b, c, H) = (2, 1, 1, 1/2)$, for which the triple Srivastava–Daoust series
   diverges and the literal identity fails.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08446

open scoped Nat

private def sdA : Fin 1 → ℝ := ![1 / 2]
private def sdTheta : Fin 1 → Fin 3 → ℝ := ![ ![0, 1, 1] ]
private def sdB : (i : Fin 3) → Fin (![1, 1, 2] i) → ℝ := fun i ↦ match i with
  | ⟨0, _⟩ => ![1 / 2]
  | ⟨1, _⟩ => ![2]
  | ⟨2, _⟩ => ![-1 / 2, -1 / 2]
private def sdPhi : (i : Fin 3) → Fin (![1, 1, 2] i) → ℝ := fun _ _ ↦ 1
private def sdC : Fin 2 → ℝ := ![-1 / 2, 3 / 2]
private def sdPsi : Fin 2 → Fin 3 → ℝ := ![ ![-1, 0, 1], ![0, 1, 1] ]
private def sdD : (i : Fin 3) → Fin (![1, 0, 0] i) → ℝ := fun i ↦ match i with
  | ⟨0, _⟩ => ![1]
  | ⟨1, _⟩ => Fin.elim0
  | ⟨2, _⟩ => Fin.elim0
private def sdDelta : (i : Fin 3) → Fin (![1, 0, 0] i) → ℝ := fun _ _ ↦ 1

private lemma theorem4_coeff_eq_tripleSurfaceTerm (x y q : ℝ) (m n p : ℕ) :
    Hypergeometric.srivastavaDaoustCoeff sdA sdTheta sdB sdPhi sdC sdPsi sdD sdDelta ![m, n, p] *
      (((-x) ^ m / (m ! : ℝ)) * (y ^ n / (n ! : ℝ)) * ((-q) ^ p / (p ! : ℝ))) =
    tripleSurfaceTerm x y q m n p := by
  have hA_prod : (∏ j : Fin 1, Hypergeometric.realPochhammer (sdA j)
      (∑ i : Fin 3, ((![m, n, p] i : ℕ) : ℝ) * sdTheta j i)) =
      (ascPochhammer ℝ (n + p)).eval (1 / 2) := by
    rw [Fin.prod_univ_one]
    have harg : (∑ i : Fin 3, ((![m, n, p] i : ℕ) : ℝ) * sdTheta 0 i) = ((n + p : ℕ) : ℝ) := by
      simp [Fin.sum_univ_three, sdTheta]
    rw [harg]
    exact Hypergeometric.realPochhammer_natCast (fun k hk ↦ by
      have hval : sdA 0 = 1 / 2 := rfl
      rw [hval] at hk
      linarith [Nat.cast_nonneg (α := ℝ) k]) (n + p)
  have hB_prod : (∏ i : Fin 3, ∏ j : Fin (![1, 1, 2] i),
      Hypergeometric.realPochhammer (sdB i j) (((![m, n, p] i : ℕ) : ℝ) * sdPhi i j)) =
      (ascPochhammer ℝ m).eval (1 / 2) * (ascPochhammer ℝ n).eval 2 *
        ((ascPochhammer ℝ p).eval (-1 / 2) * (ascPochhammer ℝ p).eval (-1 / 2)) := by
    have hb0 : Hypergeometric.realPochhammer (1 / 2) (m : ℝ) =
        (ascPochhammer ℝ m).eval (1 / 2) :=
      Hypergeometric.realPochhammer_natCast (fun k hk ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]) m
    have hb1 : Hypergeometric.realPochhammer 2 (n : ℝ) = (ascPochhammer ℝ n).eval 2 :=
      Hypergeometric.realPochhammer_natCast (fun k hk ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]) n
    have hb2 : Hypergeometric.realPochhammer (-1 / 2) (p : ℝ) =
        (ascPochhammer ℝ p).eval (-1 / 2) :=
      Hypergeometric.realPochhammer_natCast (fun k hk ↦ by
        have hcast : ((-1 : ℤ) : ℝ) = ((-2 * (k : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        have hint : (-1 : ℤ) = -2 * (k : ℤ) := Int.cast_injective hcast
        omega) p
    rw [Fin.prod_univ_three]
    have hB0 : (∏ j : Fin (![1, 1, 2] 0),
        Hypergeometric.realPochhammer (sdB 0 j) (((![m, n, p] 0 : ℕ) : ℝ) * sdPhi 0 j)) =
        (ascPochhammer ℝ m).eval (1 / 2) := by
      rw [Finset.prod_eq_single ⟨0, by decide⟩]
      · change Hypergeometric.realPochhammer (1 / 2) ((m : ℝ) * 1) = _
        rw [mul_one, hb0]
      · intro j _ hj
        exfalso; apply hj; ext
        have := j.isLt; simp at this; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB1 : (∏ j : Fin (![1, 1, 2] 1),
        Hypergeometric.realPochhammer (sdB 1 j) (((![m, n, p] 1 : ℕ) : ℝ) * sdPhi 1 j)) =
        (ascPochhammer ℝ n).eval 2 := by
      rw [Finset.prod_eq_single ⟨0, by decide⟩]
      · change Hypergeometric.realPochhammer 2 ((n : ℝ) * 1) = _
        rw [mul_one, hb1]
      · intro j _ hj
        exfalso; apply hj; ext
        have := j.isLt; simp at this; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB2 : (∏ j : Fin (![1, 1, 2] 2),
        Hypergeometric.realPochhammer (sdB 2 j) (((![m, n, p] 2 : ℕ) : ℝ) * sdPhi 2 j)) =
        (ascPochhammer ℝ p).eval (-1 / 2) * (ascPochhammer ℝ p).eval (-1 / 2) := by
      have huniv : (Finset.univ : Finset (Fin (![1, 1, 2] 2))) =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
          true_iff]
        have hj := j.isLt; simp at hj; omega
      rw [huniv, Finset.prod_pair (by decide)]
      change Hypergeometric.realPochhammer (-1 / 2) ((p : ℝ) * 1) *
          Hypergeometric.realPochhammer (-1 / 2) ((p : ℝ) * 1) = _
      rw [mul_one, hb2]
    rw [hB0, hB1, hB2]
  have hC_prod : (∏ j : Fin 2, Hypergeometric.realPochhammer (sdC j)
      (∑ i : Fin 3, ((![m, n, p] i : ℕ) : ℝ) * sdPsi j i)) =
      Hypergeometric.realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ) *
        (ascPochhammer ℝ (n + p)).eval (3 / 2) := by
    rw [Fin.prod_univ_two]
    have hc0 : (∑ i : Fin 3, ((![m, n, p] i : ℕ) : ℝ) * sdPsi 0 i) =
        ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ) := by
      simp [Fin.sum_univ_three, sdPsi]
    have hc1 : (∑ i : Fin 3, ((![m, n, p] i : ℕ) : ℝ) * sdPsi 1 i) = ((n + p : ℕ) : ℝ) := by
      simp [Fin.sum_univ_three, sdPsi]
    have hc1_val : Hypergeometric.realPochhammer (3 / 2) ((n + p : ℕ) : ℝ) =
        (ascPochhammer ℝ (n + p)).eval (3 / 2) :=
      Hypergeometric.realPochhammer_natCast (fun k hk ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]) (n + p)
    simp only [sdC, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hc0, hc1, hc1_val]
  have hD_prod : (∏ i : Fin 3, ∏ j : Fin (![1, 0, 0] i),
      Hypergeometric.realPochhammer (sdD i j) (((![m, n, p] i : ℕ) : ℝ) * sdDelta i j)) =
      (ascPochhammer ℝ m).eval 1 := by
    have hd0 : Hypergeometric.realPochhammer 1 (m : ℝ) = (ascPochhammer ℝ m).eval 1 :=
      Hypergeometric.realPochhammer_natCast (fun k hk ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]) m
    rw [Fin.prod_univ_three]
    have hD0 : (∏ j : Fin (![1, 0, 0] 0),
        Hypergeometric.realPochhammer (sdD 0 j) (((![m, n, p] 0 : ℕ) : ℝ) * sdDelta 0 j)) =
        (ascPochhammer ℝ m).eval 1 := by
      rw [Finset.prod_eq_single ⟨0, by decide⟩]
      · change Hypergeometric.realPochhammer 1 ((m : ℝ) * 1) = _
        rw [mul_one, hd0]
      · intro j _ hj
        exfalso; apply hj; ext
        have := j.isLt; simp at this; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    have hD1 : (∏ j : Fin (![1, 0, 0] 1),
        Hypergeometric.realPochhammer (sdD 1 j) (((![m, n, p] 1 : ℕ) : ℝ) * sdDelta 1 j)) = 1 := by
      have hemp : (Finset.univ : Finset (Fin (![1, 0, 0] 1))) = ∅ := by
        ext j; exact Fin.elim0 j
      rw [hemp, Finset.prod_empty]
    have hD2 : (∏ j : Fin (![1, 0, 0] 2),
        Hypergeometric.realPochhammer (sdD 2 j) (((![m, n, p] 2 : ℕ) : ℝ) * sdDelta 2 j)) = 1 := by
      have hemp : (Finset.univ : Finset (Fin (![1, 0, 0] 2))) = ∅ := by
        ext j; exact Fin.elim0 j
      rw [hemp, Finset.prod_empty]
    rw [hD0, hD1, hD2, mul_one, mul_one]
  simp only [Hypergeometric.srivastavaDaoustCoeff_def, tripleSurfaceTerm_def]
  rw [hA_prod, hB_prod, hC_prod, hD_prod]
  ring

/-- **Theorem 4**: Closed-form expression for the exact curved surface area $\hat{S}$ of a
hyperboloid of one sheet in terms of the three-variable Srivastava–Daoust generalized Lauricella
hypergeometric function on the sharp convergence domain
`(1 + (1 - b^2/a^2)) * |a^2(1-λ^2)/(c^2 λ^2)| ≤ 1`. -/
theorem theorem4 {a b c H : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hH : 0 < H)
    (hconv : (1 + (1 - b ^ 2 / a ^ 2)) *
      |a ^ 2 * (1 - (scaleFactor c H) ^ 2) / (c ^ 2 * (scaleFactor c H) ^ 2)| ≤ 1) :
    curvedSurfaceArea a b c H =
      (2 * b ^ 2 * c * Real.sqrt ((scaleFactor c H) ^ 2 - 1) * Real.pi /
        (scaleFactor c H * a)) *
        Hypergeometric.srivastavaDaoust
          (n := 3) (A := 1) (C := 2) (B := ![1, 1, 2]) (D := ![1, 0, 0])
          ![1 / 2] ![ ![0, 1, 1] ]
          (fun i ↦ match i with
            | ⟨0, _⟩ => ![1 / 2]
            | ⟨1, _⟩ => ![2]
            | ⟨2, _⟩ => ![-1 / 2, -1 / 2])
          (fun _ _ ↦ 1)
          ![-1 / 2, 3 / 2] ![ ![-1, 0, 1], ![0, 1, 1] ]
          (fun i ↦ match i with
            | ⟨0, _⟩ => ![1]
            | ⟨1, _⟩ => Fin.elim0
            | ⟨2, _⟩ => Fin.elim0)
          (fun _ _ ↦ 1)
          ![b ^ 2 / a ^ 2 - 1, 1 - 1 / (scaleFactor c H) ^ 2,
            a ^ 2 * (1 - (scaleFactor c H) ^ 2) / (c ^ 2 * (scaleFactor c H) ^ 2)] := by
  set lam : ℝ := scaleFactor c H
  have hlam : 1 < lam := one_lt_scaleFactor hc.ne' hH.ne'
  rcases hyperboloid_series_params_bounds hb hba hc hlam with
    ⟨ha, hlam_pos, hlam21_pos, hx0, hx1, hy0, hy1, hq0⟩
  let x : ℝ := 1 - b ^ 2 / a ^ 2; let y : ℝ := 1 - 1 / lam ^ 2
  let q : ℝ := a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2)
  have hxq : (1 + x) * q ≤ 1 := by
    have heq : a ^ 2 * (1 - lam ^ 2) / (c ^ 2 * lam ^ 2) = -q := by dsimp only [q]; ring
    rw [heq, abs_neg, abs_of_nonneg hq0] at hconv
    exact hconv
  let z' : Fin 3 → ℝ := ![b ^ 2 / a ^ 2 - 1, 1 - 1 / lam ^ 2,
    a ^ 2 * (1 - lam ^ 2) / (c ^ 2 * lam ^ 2)]
  have hcoeff_eq : ∀ m n p : ℕ,
      Hypergeometric.srivastavaDaoustCoeff sdA sdTheta sdB sdPhi sdC sdPsi sdD sdDelta
          ![m, n, p] *
        (z' 0 ^ m / (m ! : ℝ)) * (z' 1 ^ n / (n ! : ℝ)) * (z' 2 ^ p / (p ! : ℝ)) =
      tripleSurfaceTerm x y q m n p := by
    intro m n p
    have hnx : z' 0 = -x := by dsimp only [z', x]; simp
    have hny : z' 1 = y := by dsimp only [z', y]; simp
    have hnq : z' 2 = -q := by dsimp only [z', q]; simp; ring
    rw [mul_assoc _ (z' 0 ^ m / (m ! : ℝ)), mul_assoc _ (_ * (z' 1 ^ n / (n ! : ℝ))), hnx, hny,
      hnq]
    exact theorem4_coeff_eq_tripleSurfaceTerm x y q m n p
  have hs_sd : Summable (fun m : Fin 3 → ℕ ↦
      Hypergeometric.srivastavaDaoustCoeff sdA sdTheta sdB sdPhi sdC sdPsi sdD sdDelta m *
        ∏ i : Fin 3, z' i ^ m i / ((m i)! : ℝ)) := by
    let e : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
      { toFun := fun t ↦ ![t.1.1, t.1.2, t.2]
        invFun := fun f ↦ ((f 0, f 1), f 2)
        left_inv := fun ⟨⟨m, n⟩, p⟩ ↦ by simp
        right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
    rw [← e.summable_iff]
    refine (summable_tripleSurfaceTerm hx0 hx1 hy0 hy1 hq0 hxq).of_norm.congr fun ⟨⟨m, n⟩, p⟩ ↦ ?_
    have he_app : e ((m, n), p) = ![m, n, p] := rfl
    have h0 : ![m, n, p] 0 = m := rfl
    have h1 : ![m, n, p] 1 = n := rfl
    have h2 : ![m, n, p] 2 = p := rfl
    dsimp only [Function.comp_apply]
    rw [he_app, Fin.prod_univ_three, h0, h1, h2, ← hcoeff_eq m n p]
    ring
  rw [curvedSurfaceArea_eq_tsum_triple hb hba hc hH hconv]
  change _ = (2 * b ^ 2 * c * Real.sqrt (lam ^ 2 - 1) * Real.pi / (lam * a)) *
    Hypergeometric.srivastavaDaoust sdA sdTheta sdB sdPhi sdC sdPsi sdD sdDelta z'
  rw [Hypergeometric.srivastavaDaoust_triple_eq_tsum sdA sdTheta sdB sdPhi sdC sdPsi sdD sdDelta
    z' hs_sd]
  congr 1
  refine tsum_congr fun m ↦ tsum_congr fun n ↦ tsum_congr fun p ↦ ?_
  rw [hcoeff_eq m n p]
  have hnx : -x = b ^ 2 / a ^ 2 - 1 := by dsimp only [x]; ring
  have hnq : -q = a ^ 2 * (1 - lam ^ 2) / (c ^ 2 * lam ^ 2) := by dsimp only [q]; ring
  rw [tripleSurfaceTerm_def, hnx, hnq]

/-- Joint non-vacuity witness showing that all geometric and convergence hypotheses of `theorem4`
hold simultaneously in the interior for $a = 2$, $b = 1$, $c = 2$, and $H = 1$. -/
theorem theorem4_hypotheses_witness :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧
      (1 + (1 - (1 : ℝ) ^ 2 / (2 : ℝ) ^ 2)) *
        |(2 : ℝ) ^ 2 * (1 - (scaleFactor 2 1) ^ 2) /
          ((2 : ℝ) ^ 2 * (scaleFactor 2 1) ^ 2)| ≤ 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [sq_scaleFactor]
  norm_num

/-- Sharp boundary non-vacuity witness showing that all geometric and convergence hypotheses of
`theorem4` hold on the exact boundary $(1 + x) q = 1$ for $a = 3$, $b = 12/5$, $c = 3$, and
$H = 5$. -/
theorem theorem4_boundary_witness :
    (0 : ℝ) < 12 / 5 ∧ (12 / 5 : ℝ) < 3 ∧ (0 : ℝ) < 3 ∧ (0 : ℝ) < 5 ∧
      (1 + (1 - (12 / 5 : ℝ) ^ 2 / (3 : ℝ) ^ 2)) *
        |(3 : ℝ) ^ 2 * (1 - (scaleFactor 3 5) ^ 2) /
          ((3 : ℝ) ^ 2 * (scaleFactor 3 5) ^ 2)| = 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [sq_scaleFactor]
  norm_num

private lemma ascPochhammer_half_div_factorial_eq_centralBinom (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2) / (n ! : ℝ) = (Nat.centralBinom n : ℝ) / 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcb : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ]
    have hmul : (ascPochhammer ℝ n).eval (1 / 2) * (1 / 2 + (n : ℝ)) /
        (((n : ℝ) + 1) * (n ! : ℝ)) =
        ((ascPochhammer ℝ n).eval (1 / 2) / (n ! : ℝ)) *
          ((1 / 2 + (n : ℝ)) / ((n : ℝ) + 1)) := by
      field_simp [hn1, hnf]
    rw [hmul, ih]
    calc (Nat.centralBinom n : ℝ) / 4 ^ n * ((1 / 2 + (n : ℝ)) / ((n : ℝ) + 1))
        = (2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ)) / (4 ^ n * 4 * ((n : ℝ) + 1)) := by
            field_simp [hn1, h4n]; ring
      _ = (((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ)) / (4 ^ n * 4 * ((n : ℝ) + 1)) := by
            rw [← hcb]
      _ = (Nat.centralBinom (n + 1) : ℝ) / (4 ^ n * 4) := by field_simp [hn1]

private lemma abs_ascPochhammer_neg_half_div_factorial_eq_centralBinom {n : ℕ} (hn : 1 ≤ n) :
    |(ascPochhammer ℝ n).eval (-1 / 2)| / (n ! : ℝ) =
      (Nat.centralBinom n : ℝ) / (4 ^ n * (2 * (n : ℝ) - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hX : (Polynomial.X + (1 : Polynomial ℝ)) =
      (Polynomial.X + (1 : Polynomial ℕ)).map (algebraMap ℕ ℝ) := by simp
  have hneg : (ascPochhammer ℝ (k + 1)).eval (-1 / 2) =
      (-1 / 2 : ℝ) * (ascPochhammer ℝ k).eval (1 / 2) := by
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, hX,
      ascPochhammer_eval_comp]
    norm_num
  have hpos : (ascPochhammer ℝ (k + 1)).eval (1 / 2) =
      (ascPochhammer ℝ k).eval (1 / 2) * (1 / 2 + (k : ℝ)) :=
    ascPochhammer_succ_eval k (1 / 2)
  have hk_pos : 0 ≤ (ascPochhammer ℝ k).eval (1 / 2) :=
    (ascPochhammer_pos k (1 / 2) (by norm_num)).le
  have hrel : (2 * ((k + 1 : ℕ) : ℝ) - 1) * |(ascPochhammer ℝ (k + 1)).eval (-1 / 2)| =
      (ascPochhammer ℝ (k + 1)).eval (1 / 2) := by
    rw [hneg, abs_mul, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num, abs_of_nonneg hk_pos, hpos,
      Nat.cast_add, Nat.cast_one]
    ring
  have hden : 2 * ((k + 1 : ℕ) : ℝ) - 1 ≠ 0 := by
    rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hkf : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  rw [eq_div_iff (mul_ne_zero (by positivity) hden)]
  calc |(ascPochhammer ℝ (k + 1)).eval (-1 / 2)| / ((k + 1)! : ℝ) *
        (4 ^ (k + 1) * (2 * ((k + 1 : ℕ) : ℝ) - 1))
      = ((2 * ((k + 1 : ℕ) : ℝ) - 1) * |(ascPochhammer ℝ (k + 1)).eval (-1 / 2)| /
          ((k + 1)! : ℝ)) * 4 ^ (k + 1) := by ring
    _ = ((ascPochhammer ℝ (k + 1)).eval (1 / 2) / ((k + 1)! : ℝ)) * 4 ^ (k + 1) := by
          rw [hrel]
    _ = ((Nat.centralBinom (k + 1) : ℝ) / 4 ^ (k + 1)) * 4 ^ (k + 1) := by
          rw [ascPochhammer_half_div_factorial_eq_centralBinom (k + 1)]
    _ = (Nat.centralBinom (k + 1) : ℝ) := by field_simp

private lemma ascPochhammer_half_div_three_halves_eq (p : ℕ) :
    (ascPochhammer ℝ p).eval (1 / 2) / (ascPochhammer ℝ p).eval (3 / 2) =
      1 / (1 + 2 * (p : ℝ)) := by
  have hX : (Polynomial.X + (1 : Polynomial ℝ)) =
      (Polynomial.X + (1 : Polynomial ℕ)).map (algebraMap ℕ ℝ) := by simp
  have h1 : (ascPochhammer ℝ (p + 1)).eval (1 / 2) =
      (1 / 2 : ℝ) * (ascPochhammer ℝ p).eval (3 / 2) := by
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, hX,
      ascPochhammer_eval_comp]
    norm_num
  have h2 : (ascPochhammer ℝ (p + 1)).eval (1 / 2) =
      (ascPochhammer ℝ p).eval (1 / 2) * (1 / 2 + (p : ℝ)) :=
    ascPochhammer_succ_eval p (1 / 2)
  have hpos : (ascPochhammer ℝ p).eval (3 / 2) ≠ 0 :=
    (ascPochhammer_pos p (3 / 2) (by norm_num)).ne'
  have hden : 1 + 2 * (p : ℝ) ≠ 0 := by positivity
  field_simp [hpos, hden]
  linarith

private lemma abs_tripleSurfaceTerm_diag_eq {x y q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q)
    {k : ℕ} (hk : 1 ≤ k) :
    |tripleSurfaceTerm x y q k 0 (2 * k)| =
      ((2 * (k : ℝ) - 1) / ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) - 1) ^ 2)) *
        ((Nat.centralBinom k : ℝ) * (Nat.centralBinom (2 * k) : ℝ) ^ 2 / 4 ^ (4 * k)) *
        x ^ k * q ^ (2 * k) := by
  have h2k : 1 ≤ 2 * k := by omega
  have hrp : Hypergeometric.realPochhammer (-1 / 2) ((-(k : ℤ) + ((2 * k : ℕ) : ℤ) : ℤ) : ℝ) =
      (ascPochhammer ℝ k).eval (-1 / 2) := by
    have heq : (-(k : ℤ) + ((2 * k : ℕ) : ℤ) : ℤ) = (k : ℤ) := by push_cast; ring
    rw [heq, Int.cast_natCast]
    exact Hypergeometric.realPochhammer_natCast (fun n hn ↦ by
      have hcast : ((-1 : ℤ) : ℝ) = ((-2 * (n : ℤ) : ℤ) : ℝ) := by push_cast; linarith
      have hint : (-1 : ℤ) = -2 * (n : ℤ) := Int.cast_injective hcast
      omega) k
  have h12k := ascPochhammer_half_div_factorial_eq_centralBinom k
  have hnegk := abs_ascPochhammer_neg_half_div_factorial_eq_centralBinom hk
  have hneg2k := abs_ascPochhammer_neg_half_div_factorial_eq_centralBinom h2k
  have hratio := ascPochhammer_half_div_three_halves_eq (2 * k)
  have hcb_fac : ((2 * k)! : ℝ) / ((k ! : ℝ) * (k ! : ℝ)) = (Nat.centralBinom k : ℝ) := by
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
    rw [show 2 * k - k = k by omega, ← Nat.centralBinom_eq_two_mul_choose] at hch
    have hchR : (Nat.centralBinom k : ℝ) * (k ! : ℝ) * (k ! : ℝ) = ((2 * k)! : ℝ) := by
      exact_mod_cast hch
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [div_eq_iff (mul_ne_zero hkf hkf), ← mul_assoc, hchR]
  have hcb_pos : (0 : ℝ) < Nat.centralBinom k := by exact_mod_cast Nat.centralBinom_pos k
  have h_num1 : |(ascPochhammer ℝ k).eval (1 / 2)| =
      (k ! : ℝ) * ((Nat.centralBinom k : ℝ) / 4 ^ k) := by
    rw [abs_of_pos (ascPochhammer_pos k (1 / 2) (by norm_num)), ← h12k]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  have h_negk : |(ascPochhammer ℝ k).eval (-1 / 2)| =
      (k ! : ℝ) * ((Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) - 1))) := by
    rw [← hnegk]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  have h_neg2k : |(ascPochhammer ℝ (2 * k)).eval (-1 / 2)| =
      ((2 * k)! : ℝ) * ((Nat.centralBinom (2 * k) : ℝ) / (4 ^ (2 * k) * (4 * (k : ℝ) - 1))) := by
    have h2 : (2 * ((2 * k : ℕ) : ℝ) - 1) = 4 * (k : ℝ) - 1 := by push_cast; ring
    rw [← h2, ← hneg2k]
    field_simp [Nat.cast_ne_zero.mpr (2 * k).factorial_ne_zero]
  have h_fac2k : ((2 * k)! : ℝ) = (Nat.centralBinom k : ℝ) * ((k ! : ℝ) * (k ! : ℝ)) := by
    rw [← hcb_fac]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  have h_p12 : (ascPochhammer ℝ (0 + 2 * k)).eval (1 / 2) =
      ((ascPochhammer ℝ (0 + 2 * k)).eval (3 / 2)) / (4 * (k : ℝ) + 1) := by
    rw [zero_add]
    have h32 : (ascPochhammer ℝ (2 * k)).eval (3 / 2) ≠ 0 :=
      (ascPochhammer_pos (2 * k) (3 / 2) (by norm_num)).ne'
    rw [div_eq_iff h32] at hratio
    rw [hratio]
    push_cast
    ring
  have h32_pos : 0 < (ascPochhammer ℝ (0 + 2 * k)).eval (3 / 2) :=
    ascPochhammer_pos (0 + 2 * k) (3 / 2) (by norm_num)
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h4k1 : 4 * (k : ℝ) + 1 ≠ 0 := by linarith
  have h4km1 : 4 * (k : ℝ) - 1 ≠ 0 := by linarith
  have h2km1 : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
  have h4_eq : (4 : ℝ) ^ (4 * k) = 4 ^ k * 4 ^ (2 * k) * 4 ^ k := by
    rw [← pow_add, ← pow_add, show k + 2 * k + k = 4 * k by ring]
  have h42k : (4 : ℝ) ^ (2 * k) = 4 ^ k * 4 ^ k := by
    rw [← pow_add, show k + k = 2 * k by ring]
  have h_abs_32 : |(ascPochhammer ℝ (0 + 2 * k)).eval (3 / 2)| =
      (ascPochhammer ℝ (0 + 2 * k)).eval (3 / 2) := abs_of_pos h32_pos
  have h_abs_kf : |(k ! : ℝ)| = (k ! : ℝ) := abs_of_pos (Nat.cast_pos.mpr k.factorial_pos)
  have h_abs_2kf : |((2 * k)! : ℝ)| = ((2 * k)! : ℝ) :=
    abs_of_pos (Nat.cast_pos.mpr (2 * k).factorial_pos)
  have h_abs_4k1 : |4 * (k : ℝ) + 1| = 4 * (k : ℝ) + 1 :=
    abs_of_pos (by linarith : 0 < 4 * (k : ℝ) + 1)
  rw [tripleSurfaceTerm_def, hrp, h_p12, abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    ascPochhammer_zero, Polynomial.eval_one, pow_zero, Nat.factorial_zero,
    Nat.cast_one, abs_one, ascPochhammer_eval_one,
    abs_pow, abs_pow, abs_neg, abs_neg, abs_of_nonneg hx, abs_of_nonneg hq,
    abs_div, h_abs_32, h_abs_kf, h_abs_2kf, h_abs_4k1,
    h_num1, h_negk, h_neg2k, h_fac2k, h4_eq, h42k]
  field_simp [h32_pos.ne', hkf, hcb_pos.ne', h4k1, h4km1, h2km1]

private lemma diag_poly_exp_ge_one {k : ℕ} (hk : 40 ≤ k) :
    1 ≤ ((2 * (k : ℝ) - 1) /
        ((4 * (k : ℝ) + 1) ^ 3 * (4 * (k : ℝ) - 1) ^ 2 * (2 * (k : ℝ) + 1))) *
      (48 / 25 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have hjR : (40 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hnum : 2 * (j : ℝ) - 1 ≤ 2 * ((j + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    have h4p : 4 * ((j + 1 : ℕ) : ℝ) + 1 ≤ (11 / 10 : ℝ) * (4 * (j : ℝ) + 1) := by
      push_cast; nlinarith
    have h4m : 4 * ((j + 1 : ℕ) : ℝ) - 1 ≤ (11 / 10 : ℝ) * (4 * (j : ℝ) - 1) := by
      push_cast; nlinarith
    have h2p : 2 * ((j + 1 : ℕ) : ℝ) + 1 ≤ (11 / 10 : ℝ) * (2 * (j : ℝ) + 1) := by
      push_cast; nlinarith
    have hden_le : (4 * ((j + 1 : ℕ) : ℝ) + 1) ^ 3 * (4 * ((j + 1 : ℕ) : ℝ) - 1) ^ 2 *
          (2 * ((j + 1 : ℕ) : ℝ) + 1) ≤
        (11 / 10 : ℝ) ^ 6 *
          ((4 * (j : ℝ) + 1) ^ 3 * (4 * (j : ℝ) - 1) ^ 2 * (2 * (j : ℝ) + 1)) := by
      have h1 : (4 * ((j + 1 : ℕ) : ℝ) + 1) ^ 3 ≤ ((11 / 10 : ℝ) * (4 * (j : ℝ) + 1)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h4p 3
      have h2 : (4 * ((j + 1 : ℕ) : ℝ) - 1) ^ 2 ≤ ((11 / 10 : ℝ) * (4 * (j : ℝ) - 1)) ^ 2 :=
        pow_le_pow_left₀ (by push_cast; linarith) h4m 2
      have hmul12 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hmul123 := mul_le_mul hmul12 h2p (by push_cast; positivity) (by positivity)
      refine hmul123.trans_eq ?_
      ring
    have h4m_pos : 0 < 4 * ((j : ℝ) + 1) - 1 := by linarith
    have hden_pos1 : 0 < (4 * ((j + 1 : ℕ) : ℝ) + 1) ^ 3 *
        (4 * ((j + 1 : ℕ) : ℝ) - 1) ^ 2 * (2 * ((j + 1 : ℕ) : ℝ) + 1) := by
      push_cast; positivity
    have hstep_fac : (1 : ℝ) ≤ (10 / 11 : ℝ) ^ 6 * (48 / 25 : ℝ) := by norm_num
    have hinv : ((11 / 10 : ℝ) ^ 6 *
          ((4 * (j : ℝ) + 1) ^ 3 * (4 * (j : ℝ) - 1) ^ 2 * (2 * (j : ℝ) + 1)))⁻¹ ≤
        ((4 * ((j + 1 : ℕ) : ℝ) + 1) ^ 3 * (4 * ((j + 1 : ℕ) : ℝ) - 1) ^ 2 *
          (2 * ((j + 1 : ℕ) : ℝ) + 1))⁻¹ :=
      inv_anti₀ hden_pos1 hden_le
    have hquot_le : (2 * (j : ℝ) - 1) *
          ((11 / 10 : ℝ) ^ 6 *
            ((4 * (j : ℝ) + 1) ^ 3 * (4 * (j : ℝ) - 1) ^ 2 * (2 * (j : ℝ) + 1)))⁻¹ ≤
        (2 * ((j + 1 : ℕ) : ℝ) - 1) *
          ((4 * ((j + 1 : ℕ) : ℝ) + 1) ^ 3 * (4 * ((j + 1 : ℕ) : ℝ) - 1) ^ 2 *
            (2 * ((j + 1 : ℕ) : ℝ) + 1))⁻¹ :=
      mul_le_mul hnum hinv (by positivity) (by push_cast; linarith)
    have hmul_pow := mul_le_mul_of_nonneg_right hquot_le
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 48 / 25) (j + 1))
    have hf_step : (10 / 11 : ℝ) ^ 6 * (48 / 25 : ℝ) *
        (((2 * (j : ℝ) - 1) /
            ((4 * (j : ℝ) + 1) ^ 3 * (4 * (j : ℝ) - 1) ^ 2 * (2 * (j : ℝ) + 1))) *
          (48 / 25 : ℝ) ^ j) ≤
        ((2 * ((j + 1 : ℕ) : ℝ) - 1) /
            ((4 * ((j + 1 : ℕ) : ℝ) + 1) ^ 3 * (4 * ((j + 1 : ℕ) : ℝ) - 1) ^ 2 *
              (2 * ((j + 1 : ℕ) : ℝ) + 1))) *
          (48 / 25 : ℝ) ^ (j + 1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      refine le_trans ?_ hmul_pow
      rw [pow_succ]
      have h11 : ((11 / 10 : ℝ) ^ 6)⁻¹ = (10 / 11 : ℝ) ^ 6 := by norm_num
      rw [mul_inv, h11]
      ring_nf
      exact le_rfl
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ ((10 / 11 : ℝ) ^ 6 * (48 / 25 : ℝ)) *
            (((2 * (j : ℝ) - 1) /
                ((4 * (j : ℝ) + 1) ^ 3 * (4 * (j : ℝ) - 1) ^ 2 * (2 * (j : ℝ) + 1))) *
              (48 / 25 : ℝ) ^ j) :=
          mul_le_mul hstep_fac ih (by norm_num) (by positivity)
      _ ≤ _ := hf_step

private lemma tripleSurfaceTerm_diag_ge_one {k : ℕ} (hk : 40 ≤ k) :
    1 ≤ |tripleSurfaceTerm (3 / 4) (1 / 5) (4 / 5) k 0 (2 * k)| := by
  have hk1 : 1 ≤ k := by omega
  rw [abs_tripleSurfaceTerm_diag_eq (by norm_num) (by norm_num) hk1]
  have hcb1 : (4 : ℝ) ^ k ≤ (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
  have hcb2 : (4 : ℝ) ^ (2 * k) ≤ (4 * (k : ℝ) + 1) * (Nat.centralBinom (2 * k) : ℝ) := by
    have h : 4 ^ (2 * k) ≤ (4 * k + 1) * Nat.centralBinom (2 * k) := by
      simpa [mul_assoc, show 2 * (2 * k) = 4 * k by ring] using
        Nat.four_pow_le_two_mul_add_one_mul_centralBinom (2 * k)
    exact_mod_cast h
  have hcb2_sq : (4 : ℝ) ^ (4 * k) ≤
      ((4 * (k : ℝ) + 1) * (Nat.centralBinom (2 * k) : ℝ)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hcb2 2
    rwa [← pow_mul, show 2 * k * 2 = 4 * k by ring] at hsq
  have hcb_prod : (4 : ℝ) ^ (5 * k) ≤
      (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 1) ^ 2 *
        ((Nat.centralBinom k : ℝ) * (Nat.centralBinom (2 * k) : ℝ) ^ 2) := by
    have hmul := mul_le_mul hcb1 hcb2_sq (by positivity) (by positivity)
    rw [← pow_add, show k + 4 * k = 5 * k by ring] at hmul
    refine hmul.trans_eq ?_
    ring
  have hlb_comb : (4 : ℝ) ^ k / ((2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 1) ^ 2) ≤
      (Nat.centralBinom k : ℝ) * (Nat.centralBinom (2 * k) : ℝ) ^ 2 / 4 ^ (4 * k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4eq : (4 : ℝ) ^ k * 4 ^ (4 * k) = (4 : ℝ) ^ (5 * k) := by
      rw [← pow_add, show k + 4 * k = 5 * k by ring]
    rw [h4eq]
    exact hcb_prod.trans_eq (by ring)
  have hpow_eq : (4 : ℝ) ^ k * (3 / 4 : ℝ) ^ k * (4 / 5 : ℝ) ^ (2 * k) = (48 / 25 : ℝ) ^ k := by
    rw [pow_mul, ← mul_pow, ← mul_pow]
    norm_num
  have hk_ge1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hpre_nn : 0 ≤ (2 * (k : ℝ) - 1) / ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) - 1) ^ 2) := by
    have : 0 < 2 * (k : ℝ) - 1 := by linarith
    have : 0 < 4 * (k : ℝ) - 1 := by linarith
    positivity
  have hmul1 := mul_le_mul_of_nonneg_left hlb_comb hpre_nn
  have hmul2 := mul_le_mul_of_nonneg_right hmul1
    (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) k)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) (2 * k)))
  have h4k1 : 4 * (k : ℝ) + 1 ≠ 0 := by linarith
  have h4km1 : 4 * (k : ℝ) - 1 ≠ 0 := by linarith
  have h2k1 : 2 * (k : ℝ) + 1 ≠ 0 := by linarith
  calc (1 : ℝ) ≤ ((2 * (k : ℝ) - 1) /
          ((4 * (k : ℝ) + 1) ^ 3 * (4 * (k : ℝ) - 1) ^ 2 * (2 * (k : ℝ) + 1))) *
        (48 / 25 : ℝ) ^ k := diag_poly_exp_ge_one hk
    _ = (2 * (k : ℝ) - 1) / ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) - 1) ^ 2) *
          ((4 : ℝ) ^ k / ((2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 1) ^ 2)) *
          ((3 / 4 : ℝ) ^ k * (4 / 5 : ℝ) ^ (2 * k)) := by
        rw [← hpow_eq]; field_simp [h4k1, h4km1, h2k1]
    _ ≤ (2 * (k : ℝ) - 1) / ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) - 1) ^ 2) *
          ((Nat.centralBinom k : ℝ) * (Nat.centralBinom (2 * k) : ℝ) ^ 2 / 4 ^ (4 * k)) *
          ((3 / 4 : ℝ) ^ k * (4 / 5 : ℝ) ^ (2 * k)) := hmul2
    _ = (2 * (k : ℝ) - 1) / ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) - 1) ^ 2) *
          ((Nat.centralBinom k : ℝ) * (Nat.centralBinom (2 * k) : ℝ) ^ 2 / 4 ^ (4 * k)) *
          (3 / 4 : ℝ) ^ k * (4 / 5 : ℝ) ^ (2 * k) := by ring

private lemma literal_counterexample_not_summable :
    let lam : ℝ := scaleFactor 1 (1 / 2)
    let z : Fin 3 → ℝ := ![1 ^ 2 / 2 ^ 2 - 1, 1 - 1 / lam ^ 2,
      2 ^ 2 * (1 - lam ^ 2) / (1 ^ 2 * lam ^ 2)]
    ¬ Summable (fun m : Fin 3 → ℕ ↦
      Hypergeometric.srivastavaDaoustCoeff sdA sdTheta sdB sdPhi sdC sdPsi sdD sdDelta m *
        ∏ i : Fin 3, z i ^ m i / ((m i)! : ℝ)) := by
  intro lam z hs
  have hlam2 : lam ^ 2 = 5 / 4 := by
    dsimp only [lam]
    rw [sq_scaleFactor]
    norm_num
  let g : ℕ → (Fin 3 → ℕ) := fun k ↦ ![k, 0, 2 * k]
  have hg_inj : Function.Injective g := by
    intro k1 k2 hk
    have h0 : g k1 0 = g k2 0 := congrArg (fun f : Fin 3 → ℕ ↦ f 0) hk
    simpa [g] using h0
  have hs_diag := hs.comp_injective hg_inj
  have hmem : ∀ᶠ k in Filter.cofinite,
      ‖Hypergeometric.srivastavaDaoustCoeff sdA sdTheta sdB sdPhi sdC sdPsi sdD sdDelta (g k) *
        ∏ i : Fin 3, z i ^ (g k i) / (((g k i)! : ℝ))‖ < 1 := by
    simpa only [Function.comp_apply, dist_zero_right] using
      hs_diag.tendsto_cofinite_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)
  have hfin : ({k : ℕ | ¬ 40 ≤ k}).Finite := by
    simpa only [not_le] using Set.finite_lt_nat 40
  have hge40 : ∀ᶠ k in Filter.cofinite, 40 ≤ k := Filter.eventually_cofinite.mpr hfin
  obtain ⟨k, hk1, hk40⟩ := (hmem.and hge40).exists
  have hterm_eq :
      Hypergeometric.srivastavaDaoustCoeff sdA sdTheta sdB sdPhi sdC sdPsi sdD sdDelta (g k) *
        ∏ i : Fin 3, z i ^ (g k i) / (((g k i)! : ℝ)) =
      tripleSurfaceTerm (3 / 4) (1 / 5) (4 / 5) k 0 (2 * k) := by
    have hz0 : z 0 = -(3 / 4 : ℝ) := by dsimp only [z]; norm_num
    have hz1 : z 1 = (1 / 5 : ℝ) := by dsimp only [z]; rw [hlam2]; norm_num
    have hz2 : z 2 = -(4 / 5 : ℝ) := by dsimp only [z]; rw [hlam2]; norm_num
    dsimp only [g]
    rw [Fin.prod_univ_three]
    have h0 : ![k, 0, 2 * k] 0 = k := rfl
    have h1 : ![k, 0, 2 * k] 1 = 0 := rfl
    have h2 : ![k, 0, 2 * k] 2 = 2 * k := rfl
    rw [h0, h1, h2, hz0, hz1, hz2, ← mul_assoc, ← mul_assoc]
    have heq := theorem4_coeff_eq_tripleSurfaceTerm (3 / 4) (1 / 5) (4 / 5) k 0 (2 * k)
    simpa only [mul_assoc] using heq
  rw [hterm_eq, Real.norm_eq_abs] at hk1
  linarith [tripleSurfaceTerm_diag_ge_one hk40]

/-- **Case-1 counterexample to the literal hypotheses of Theorem 4
(`Hyperboloidofonesheet.tex:500-512`)**: for $(a, b, c, H) = (2, 1, 1, 1/2)$, every hypothesis
printed in Theorem 4 holds, yet the three-variable Srivastava–Daoust series diverges and the literal
identity fails because the coupled convergence condition
$(1 + (1 - b^2/a^2)) \cdot |a^2(1-\lambda^2)/(c^2\lambda^2)| \le 1$ is omitted in the source
statement. -/
theorem theorem4_literal_counterexample :
    let a : ℝ := 2
    let b : ℝ := 1
    let c : ℝ := 1
    let H : ℝ := 1 / 2
    let lam : ℝ := scaleFactor c H
    let z : Fin 3 → ℝ := ![b ^ 2 / a ^ 2 - 1, 1 - 1 / lam ^ 2,
      a ^ 2 * (1 - lam ^ 2) / (c ^ 2 * lam ^ 2)]
    (0 < b ∧ b < a ∧ 0 < c ∧ 0 < H ∧ 1 < lam ∧
      |1 - 1 / lam ^ 2| < 1 ∧ |b ^ 2 / a ^ 2 - 1| < 1 ∧
      |a ^ 2 * (1 - lam ^ 2) / (c ^ 2 * lam ^ 2)| < 1) ∧
    (¬ Summable (fun m : Fin 3 → ℕ ↦
      Hypergeometric.srivastavaDaoustCoeff
          (n := 3) (A := 1) (C := 2) (B := ![1, 1, 2]) (D := ![1, 0, 0])
          ![1 / 2] ![ ![0, 1, 1] ]
          (fun i ↦ match i with
            | ⟨0, _⟩ => ![1 / 2]
            | ⟨1, _⟩ => ![2]
            | ⟨2, _⟩ => ![-1 / 2, -1 / 2])
          (fun _ _ ↦ 1)
          ![-1 / 2, 3 / 2] ![ ![-1, 0, 1], ![0, 1, 1] ]
          (fun i ↦ match i with
            | ⟨0, _⟩ => ![1]
            | ⟨1, _⟩ => Fin.elim0
            | ⟨2, _⟩ => Fin.elim0)
          (fun _ _ ↦ 1) m *
        ∏ i : Fin 3, z i ^ m i / ((m i)! : ℝ))) ∧
    curvedSurfaceArea a b c H ≠
      (2 * b ^ 2 * c * Real.sqrt (lam ^ 2 - 1) * Real.pi / (lam * a)) *
        Hypergeometric.srivastavaDaoust
          (n := 3) (A := 1) (C := 2) (B := ![1, 1, 2]) (D := ![1, 0, 0])
          ![1 / 2] ![ ![0, 1, 1] ]
          (fun i ↦ match i with
            | ⟨0, _⟩ => ![1 / 2]
            | ⟨1, _⟩ => ![2]
            | ⟨2, _⟩ => ![-1 / 2, -1 / 2])
          (fun _ _ ↦ 1)
          ![-1 / 2, 3 / 2] ![ ![-1, 0, 1], ![0, 1, 1] ]
          (fun i ↦ match i with
            | ⟨0, _⟩ => ![1]
            | ⟨1, _⟩ => Fin.elim0
            | ⟨2, _⟩ => Fin.elim0)
          (fun _ _ ↦ 1) z := by
  intro a b c H lam z
  have hlam2 : lam ^ 2 = 5 / 4 := by
    dsimp only [lam, c, H]
    rw [sq_scaleFactor]
    norm_num
  have hhyps : 0 < b ∧ b < a ∧ 0 < c ∧ 0 < H ∧ 1 < lam ∧
      |1 - 1 / lam ^ 2| < 1 ∧ |b ^ 2 / a ^ 2 - 1| < 1 ∧
      |a ^ 2 * (1 - lam ^ 2) / (c ^ 2 * lam ^ 2)| < 1 := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · dsimp only [lam, c, H]; exact one_lt_scaleFactor (by norm_num) (by norm_num)
    · rw [hlam2]; norm_num
    · dsimp only [a, b]; norm_num
    · rw [hlam2]; dsimp only [a, c]; norm_num
  have hnot_sum : ¬ Summable (fun m : Fin 3 → ℕ ↦
      Hypergeometric.srivastavaDaoustCoeff sdA sdTheta sdB sdPhi sdC sdPsi sdD sdDelta m *
        ∏ i : Fin 3, z i ^ m i / ((m i)! : ℝ)) :=
    literal_counterexample_not_summable
  refine ⟨hhyps, hnot_sum, ?_⟩
  have hsd_zero :
      Hypergeometric.srivastavaDaoust sdA sdTheta sdB sdPhi sdC sdPsi sdD sdDelta z = 0 := by
    rw [Hypergeometric.srivastavaDaoust_def]
    exact tsum_eq_zero_of_not_summable hnot_sum
  change curvedSurfaceArea a b c H ≠
    (2 * b ^ 2 * c * Real.sqrt (lam ^ 2 - 1) * Real.pi / (lam * a)) *
      Hypergeometric.srivastavaDaoust sdA sdTheta sdB sdPhi sdC sdPsi sdD sdDelta z
  rw [hsd_zero, mul_zero]
  exact (curvedSurfaceArea_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)).ne'

end Papers.arxiv_2210_08446
