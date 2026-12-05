module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darlison Nyirenda, Molatelo Rapudi, "Some
   consequences of Glaisher's map and a generalization of Sylvester's theorem",
   arXiv:2209.10274 (v1), https://arxiv.org/abs/2209.10274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10274.GeneratingSeries
public import Mathlib.RingTheory.PowerSeries.Inverse

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# 3-Dissection of $b(n, 3, 2)$ and Parity Congruences Modulo $2$

Formal (`R⟦X⟧`), analytic (`‖q‖ < 1`), and modulo-$2$ congruence proofs for Theorem 2.1 and
Equations and (`main.tex`, L149–204)
of Nyirenda and Rapudi (`arXiv:2209.10274v1`). All declarations hold under standard Lean axioms.

## Main declarations

* `powerSeriesMk_bCount_three_two_mul_expand_pentagonal`,
  `powerSeriesMk_bCount_three_two_eq_dissection`: formal 3-dissection (Theorem 2.1 ).
* `dissect_three_zero_bCount_three_two_mul_pentagonal`, `dissect_three_zero_bCount_three_two`,
  `dissect_three_one_bCount_three_two_mul_pentagonal`, `dissect_three_one_bCount_three_two`,
  `dissect_three_two_bCount_three_two_mul_pentagonal`, `dissect_three_two_bCount_three_two`,
  `expand_three_dissect_three_zero_bCount_three_two`,
  `X_sq_mul_expand_three_dissect_three_two_bCount_three_two`: 3-dissection components.
* `tsum_bCount_three_two_eq_qPochhammerInf`, `tsum_bCount_three_two_analytic`: analytic forms.
* `bCount_three_two_modEq_cModNine_four`, `bCount_three_two_modEq_cModNine_one`: parity results.

## Source correspondence & errata

* Section 2 (`main.tex`, L149–204): Theorem 2.1, Equations and, and parity congruences. Source
  discrepancies: None.
-/

public section

namespace Papers.arxiv_2209_10274

open scoped Finset PowerSeries PowerSeries.WithPiTopology
open PowerSeries (X)

/-! ### Arithmetic and `jacobiTerm` Helpers -/

private def triExp (u v : ℕ) : ℤ → ℕ
  | Int.ofNat n => u * (n * (n + 1) / 2) + v * (n * (n - 1) / 2)
  | Int.negSucc n => u * (n * (n + 1) / 2) + v * ((n + 1) * (n + 2) / 2)

private lemma two_mul_div_two_eq (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n; omega

private lemma triExp_twice_eq (u v : ℕ) (k : ℤ) :
    ((2 * triExp u v k : ℕ) : ℤ) = (u : ℤ) * (k * (k + 1)) + (v : ℤ) * (k * (k - 1)) := by
  cases k with
  | ofNat n =>
    have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
      rcases n with _ | t; · simp
      rw [Nat.add_sub_cancel, Nat.mul_comm (t + 1) t]; exact two_mul_div_two_eq t
    have hid : 2 * triExp u v (Int.ofNat n) = u * (n * (n + 1)) + v * (n * (n - 1)) := by
      dsimp [triExp]; rw [mul_add, mul_left_comm 2 u, two_mul_div_two_eq, mul_left_comm 2 v, h2]
    rw [hid]; rcases n with _ | t
    · simp
    · rw [Nat.add_sub_cancel, Int.ofNat_eq_natCast]; push_cast; ring
  | negSucc n =>
    have hid : 2 * triExp u v (Int.negSucc n) = u * (n * (n + 1)) + v * ((n + 1) * (n + 2)) := by
      dsimp [triExp]; rw [mul_add, mul_left_comm 2 u, two_mul_div_two_eq, mul_left_comm 2 v,
        two_mul_div_two_eq]
    rw [hid, Int.negSucc_eq]; push_cast; ring

private lemma jacobiTerm_pow {M : Type*} [CommSemiring M] (x : M) (u v : ℕ) (k : ℤ) :
    QAnalogue.jacobiTerm (x ^ u) (x ^ v) k = x ^ triExp u v k := by
  cases k with
  | ofNat n => rw [QAnalogue.jacobiTerm_ofNat, ← pow_mul, ← pow_mul, ← pow_add]; rfl
  | negSucc n => rw [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_mul, ← pow_add]; rfl

private lemma jacobiTerm_pow_eq {M : Type*} [CommSemiring M] (x : M) {u₁ v₁ u₂ v₂ c : ℕ}
    {k₁ k₂ : ℤ}
    (h : (u₁ : ℤ) * (k₁ * (k₁ + 1)) + v₁ * (k₁ * (k₁ - 1)) =
      2 * c + u₂ * (k₂ * (k₂ + 1)) + v₂ * (k₂ * (k₂ - 1))) :
    QAnalogue.jacobiTerm (x ^ u₁) (x ^ v₁) k₁ =
      x ^ c * QAnalogue.jacobiTerm (x ^ u₂) (x ^ v₂) k₂ := by
  rw [jacobiTerm_pow, jacobiTerm_pow, ← pow_add]; congr 1
  have h1 := triExp_twice_eq u₁ v₁ k₁; have h2 := triExp_twice_eq u₂ v₂ k₂; omega

private lemma expand_three_jacobiTerm_pow {R : Type*} [CommRing R] (a b : ℕ) (m : ℤ) :
    PowerSeries.expand 3 (NeZero.ne 3) (QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ a) (X ^ b) m) =
      QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ (3 * a)) (X ^ (3 * b)) m := by
  rw [jacobiTerm_pow, jacobiTerm_pow, map_pow, PowerSeries.expand_X, ← pow_mul]; congr 1
  refine Nat.eq_of_mul_eq_mul_left two_pos (Int.ofNat.inj ?_)
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, mul_left_comm 2 3, Nat.cast_mul,
    Nat.cast_ofNat, triExp_twice_eq, triExp_twice_eq]
  push_cast; ring

/-! ### Formal Power-Series 3-Dissection (`R⟦X⟧`) -/

private theorem dissect_three_X_pow {R : Type*} [Semiring R] {r s : ℕ} (hr : r < 3) (hs : s < 3) :
    PowerSeries.dissect 3 r ((X : R⟦X⟧) ^ s) = if r = s then 1 else 0 := by
  ext n; rw [PowerSeries.coeff_dissect, PowerSeries.coeff_X_pow]
  by_cases hrs : r = s
  · subst hrs; simp only [↓reduceIte, PowerSeries.coeff_one]; split_ifs <;> first | rfl | omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrs, map_zero, ite_eq_right_iff]; intro h; omega

private theorem dissect_three_X_pow_mul_expand {R : Type*} [CommRing R] {r d : ℕ} (hr : r < 3)
    (hd : d < 3) (g : R⟦X⟧) :
    PowerSeries.dissect 3 r ((X : R⟦X⟧) ^ d * PowerSeries.expand 3 (NeZero.ne 3) g) =
      if r = d then g else 0 := by
  rw [PowerSeries.dissect_mul_expand (NeZero.ne 3) hr, dissect_three_X_pow hr hd]
  split_ifs <;> simp

private lemma dissect_three_jacobiTerm_branch {R : Type*} [CommRing R] {r d u v : ℕ}
    (hr : r < 3) (hd : d < 3) (k e : ℤ)
    (h : (2 : ℤ) * (k * (k + 1)) + k * (k - 1) =
      2 * (d : ℤ) + (3 * u : ℕ) * (e * (e + 1)) + (3 * v : ℕ) * (e * (e - 1))) :
    PowerSeries.dissect 3 r (QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ 2) X k) =
      if r = d then QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ u) (X ^ v) e else 0 := by
  have hmod : QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ 2) X k = (X : R⟦X⟧) ^ d *
      PowerSeries.expand 3 (NeZero.ne 3) (QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ u) (X ^ v) e) := by
    rw [expand_three_jacobiTerm_pow]
    simpa only [pow_one] using jacobiTerm_pow_eq (X : R⟦X⟧) (u₁ := 2) (v₁ := 1) (u₂ := 3 * u)
      (v₂ := 3 * v) (c := d) (k₁ := k) (k₂ := e)
      (by simpa only [Nat.cast_ofNat, Nat.cast_one, one_mul] using h)
  rw [hmod, dissect_three_X_pow_mul_expand hr hd]

private lemma dissect_three_jacobiTerm_two_one {R : Type*} [CommRing R] {r : ℕ} (hr : r < 3)
    (k : ℤ) :
    PowerSeries.dissect 3 r (QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ 2) X k) =
      if r = 0 then if k % 3 = 0 then QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ 5) (X ^ 4) (k / 3)
        else 0
      else if r = 1 then if k % 3 = 2 then
        QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ 7) (X ^ 2) (-(k / 3) - 1) else 0
      else if k % 3 = 1 then QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ 8) X (k / 3) else 0 := by
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 2 ∨ k % 3 = 1) with hk | hk | hk
  · have h := dissect_three_jacobiTerm_branch (R := R) hr (by decide) (d := 0) (u := 5) (v := 4)
      k (k / 3) <| by
      conv_lhs => rw [show k = 3 * (k / 3) by omega]
      push_cast; ring
    rw [h]; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> simp [hk]
  · have h := dissect_three_jacobiTerm_branch (R := R) hr (by decide) (d := 1) (u := 7) (v := 2)
      k (-(k / 3) - 1) <| by
      conv_lhs => rw [show k = -(3 * (-(k / 3) - 1) + 1) by omega]
      push_cast; ring
    rw [h]; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> simp [hk]
  · have h := dissect_three_jacobiTerm_branch (R := R) hr (by decide) (d := 2) (u := 8) (v := 1)
      k (k / 3) <| by
      conv_lhs => rw [show k = 3 * (k / 3) + 1 by omega]
      push_cast; ring
    rw [h]; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> simp [hk]

private theorem tprod_one_add_two_eq {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 2))) =
      (1 + (X : R⟦X⟧) ^ 2) * ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 11)) := by
  have hA := (PowerSeries.hasProd_one_add_mul_pow ((X : R⟦X⟧) ^ 2) (q := (X : R⟦X⟧) ^ 9)
    (by simp)).tprod_eq
  have hB := (PowerSeries.hasProd_one_add_mul_pow ((X : R⟦X⟧) ^ 11) (q := (X : R⟦X⟧) ^ 9)
    (by simp)).tprod_eq
  have heq1 : (fun n : ℕ ↦ 1 + (X : R⟦X⟧) ^ (9 * n + 2)) =
      fun n ↦ 1 + (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 9) ^ n := by
    ext1 n; rw [add_comm (9 * n) 2, pow_add, pow_mul]
  have heq2 : (fun n : ℕ ↦ 1 + (X : R⟦X⟧) ^ (9 * n + 11)) =
      fun n ↦ 1 + (X : R⟦X⟧) ^ 11 * ((X : R⟦X⟧) ^ 9) ^ n := by
    ext1 n; rw [add_comm (9 * n) 11, pow_add, pow_mul]
  rw [heq1, heq2, hA, hB, add_mul, one_mul]; ext n
  simp only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_X_pow_mul']
  rw [Finset.prod_range_succ', pow_zero, mul_one, mul_comm _ (1 + (X : R⟦X⟧) ^ 2)]
  have hterm : (fun i : ℕ ↦ 1 + (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 9) ^ (i + 1)) =
      fun i : ℕ ↦ 1 + (X : R⟦X⟧) ^ 11 * ((X : R⟦X⟧) ^ 9) ^ i := by
    ext1 i; simp only [pow_succ]; ring
  rw [hterm, add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul']
  have hdvd : ∀ k m, m ≤ k → PowerSeries.coeff m
      (∏ i ∈ Finset.range k, (1 + (X : R⟦X⟧) ^ 11 * ((X : R⟦X⟧) ^ 9) ^ i)) =
      PowerSeries.coeff m (∏ i ∈ Finset.range m,
        (1 + (X : R⟦X⟧) ^ 11 * ((X : R⟦X⟧) ^ 9) ^ i)) := fun k m hmk ↦ by
    refine PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (R := R)
      (Finset.range_mono hmk) fun i hi ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
    rw [add_sub_cancel_left, ← pow_mul, ← pow_add]; exact pow_dvd_pow (X : R⟦X⟧) (by omega)
  rw [hdvd (n + 1) n (Nat.le_succ n)]
  split_ifs with hn
  · rw [hdvd n (n - 2) (Nat.sub_le n 2), hdvd (n - 2 + 1) (n - 2) (Nat.le_succ _)]
  · rfl

private theorem powerSeriesMk_bCount_three_two_eq_tprod_mul (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (PowerSeries.mk fun n ↦ (bCount n 3 2 : R)) =
      (∏' n : ℕ, (1 + (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 3) ^ n)) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 3) ^ n)) := by
  let g : ℕ → R⟦X⟧ := fun i ↦ if ¬ 3 ∣ i + 1 then 1 + (X : R⟦X⟧) ^ (i + 1) else 1
  have hg : ∀ d, ∃ B, ∀ i, B ≤ i → (X : R⟦X⟧) ^ (d + 1) ∣ g i - 1 := fun d ↦ ⟨d, fun i hi ↦ by
    dsimp [g]; split_ifs
    · rw [sub_self]; exact dvd_zero _
    · rw [add_sub_cancel_left]; exact pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ hi)⟩
  have hb' : (PowerSeries.mk fun n ↦ (bCount n 3 2 : R)) = ∏' i : ℕ, g i := by
    rw [(hasProd_powerSeriesMk_bCount R 3 (k := 2) (by decide)).tprod_eq.symm]
    exact tprod_congr fun i ↦ by dsimp [g]; split_ifs <;> simp [Finset.sum_range_succ]
  rw [hb', PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 3) hg,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  have hr0 : (∏' n : ℕ, g (3 * n + 0)) = ∏' n : ℕ, (1 + (X : R⟦X⟧) * ((X : R⟦X⟧) ^ 3) ^ n) :=
    tprod_congr fun n ↦ by
      dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : ¬ 3 ∣ 3 * n + 0 + 1) h]
      simp only [pow_add, pow_one, pow_mul, mul_comm _ (X : R⟦X⟧)]
  have hr1 : (∏' n : ℕ, g (3 * n + 1)) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ 3) ^ n) := tprod_congr fun n ↦ by
    dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : ¬ 3 ∣ 3 * n + 1 + 1) h,
      add_assoc, pow_add, pow_mul, mul_comm _ ((X : R⟦X⟧) ^ 2)]
  have hr2 : (∏' n : ℕ, g (3 * n + 2)) = 1 := by
    rw [show (fun n : ℕ ↦ g (3 * n + 2)) = fun _ ↦ (1 : R⟦X⟧) from funext fun n ↦ by
      dsimp [g]; exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨n + 1, by omega⟩ h, tprod_one]
  rw [hr0, hr1, hr2, mul_one]

private theorem dissect_three_bCount_eq (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {r : ℕ} (hr : r < 3) (A B : R⟦X⟧) (hA : PowerSeries.constantCoeff A = 0)
    (hB : PowerSeries.constantCoeff B = 0) (idx : ℤ → ℤ) (hinj : Function.Injective idx)
    (hzero : ∀ k ∉ Set.range idx, PowerSeries.dissect 3 r
      (QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ 2) X k) = 0)
    (hval : ∀ m : ℤ, PowerSeries.dissect 3 r
      (QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ 2) X (idx m)) = QAnalogue.jacobiTerm A B m) :
    PowerSeries.dissect 3 r (PowerSeries.mk fun n ↦ (bCount n 3 2 : R)) *
        PowerSeries.pentagonalSeries R = ∑' m : ℤ, QAnalogue.jacobiTerm A B m := by
  have hjac : (PowerSeries.mk fun n ↦ (bCount n 3 2 : R)) *
        PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R) =
      ∑' k : ℤ, QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ 2) X k := by
    rw [powerSeriesMk_bCount_three_two_eq_tprod_mul, PowerSeries.expand_pentagonalSeries_eq_tprod]
    have hmul : (X : R⟦X⟧) ^ 2 * X = X ^ 3 := by ring
    simp_rw [show ∀ n, (X : R⟦X⟧) ^ (3 * (n + 1)) = ((X : R⟦X⟧) ^ 2 * X) ^ (n + 1) by
        intro n; rw [hmul, ← pow_mul], ← hmul]
    rw [← jacobi_triple_product_powerSeries (by simp) (by simp)]; ring
  rw [← PowerSeries.dissect_mul_expand (NeZero.ne 3) hr, hjac]
  exact (PowerSeries.hasSum_dissect (PowerSeries.summable_jacobiTerm (R := R)
    (a := (X : R⟦X⟧) ^ 2) (b := X) (by simp) (by simp)).hasSum 3 r).unique
    ((hinj.hasSum_iff hzero).mp ((PowerSeries.summable_jacobiTerm hA hB).hasSum.congr_fun hval))

private theorem jacobiTerm_tprod_nine (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = 9) :
    (∑' m : ℤ, QAnalogue.jacobiTerm ((X : R⟦X⟧) ^ a) (X ^ b) m) =
      PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + a))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + b))) := by
  rw [← jacobi_triple_product_powerSeries (by simp [show a ≠ 0 by omega])
    (by simp [show b ≠ 0 by omega]), PowerSeries.expand_pentagonalSeries_eq_tprod]
  have hab' : (X : R⟦X⟧) ^ a * X ^ b = X ^ 9 := by rw [← pow_add, hab]
  simp_rw [hab', ← pow_mul]
  exact congrArg₂ (· * ·) (congrArg _ (tprod_congr fun n ↦ by rw [add_comm (9 * n) a, pow_add]))
    (tprod_congr fun n ↦ by rw [add_comm (9 * n) b, pow_add])

private theorem eq_mul_invOfUnit_pentagonal_of {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (h : f * PowerSeries.pentagonalSeries R = g) :
    f = g * PowerSeries.invOfUnit (PowerSeries.pentagonalSeries R) 1 :=
  (PowerSeries.isUnit_pentagonalSeries (R := R)).mul_right_cancel (by
    rw [h, mul_assoc, PowerSeries.invOfUnit_mul _ 1 (PowerSeries.constantCoeff_pentagonalSeries R),
      mul_one])

private theorem expand_three_eq_mul_invOfUnit_of {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (h : f * PowerSeries.pentagonalSeries R = g) :
    PowerSeries.expand 3 (NeZero.ne 3) f = PowerSeries.expand 3 (NeZero.ne 3) g *
      PowerSeries.invOfUnit
        (PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R)) 1 := by
  refine (PowerSeries.isUnit_expand_pentagonalSeries (R := R) (NeZero.ne 3)).mul_right_cancel ?_
  have hcc : PowerSeries.constantCoeff
      (PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R)) = 1 := by
    rw [PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries]
  rw [← map_mul, h, mul_assoc, PowerSeries.invOfUnit_mul _ 1 hcc, mul_one]

/-- Cleared `0 (mod 3)` dissection component of `∑ b(n, 3, 2) X^n`. -/
theorem dissect_three_zero_bCount_three_two_mul_pentagonal (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    PowerSeries.dissect 3 0 (PowerSeries.mk fun n ↦ (bCount n 3 2 : R)) *
        PowerSeries.pentagonalSeries R =
      PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 5))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 4))) := by
  rw [dissect_three_bCount_eq R (by decide) ((X : R⟦X⟧) ^ 5) (X ^ 4) (by simp) (by simp) (3 * ·)
      (fun _ _ h ↦ by dsimp only at h; omega)
      (fun k hk ↦ by rw [dissect_three_jacobiTerm_two_one (by decide)]; simp only [↓reduceIte,
        ite_eq_right_iff]; intro h0; exact absurd ⟨k / 3, by dsimp only; omega⟩ hk)
      (fun m ↦ by rw [dissect_three_jacobiTerm_two_one (by decide)]; simp [show (3 * m) % 3 = 0 by
        omega, show (3 * m) / 3 = m by omega]),
    jacobiTerm_tprod_nine R (by decide) (by decide) rfl]

/-- `invOfUnit` form of the `0 (mod 3)` dissection component (`main.tex`, L200). -/
theorem dissect_three_zero_bCount_three_two (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    PowerSeries.dissect 3 0 (PowerSeries.mk fun n ↦ (bCount n 3 2 : R)) =
      (PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) *
          (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 5))) *
          (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 4)))) *
        PowerSeries.invOfUnit (PowerSeries.pentagonalSeries R) 1 :=
  eq_mul_invOfUnit_pentagonal_of (dissect_three_zero_bCount_three_two_mul_pentagonal R)

/-- **Equation**: `∑_{n ≥ 0} b(3n, 3, 2) X^{3n}` in `R⟦X⟧`. -/
theorem expand_three_dissect_three_zero_bCount_three_two (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    PowerSeries.expand 3 (NeZero.ne 3)
        (PowerSeries.dissect 3 0 (PowerSeries.mk fun n ↦ (bCount n 3 2 : R))) =
      PowerSeries.expand 3 (NeZero.ne 3)
          (PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) *
            (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 5))) *
            (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 4)))) *
        PowerSeries.invOfUnit
          (PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R)) 1 :=
  expand_three_eq_mul_invOfUnit_of (dissect_three_zero_bCount_three_two_mul_pentagonal R)

/-- Cleared `1 (mod 3)` dissection component of `∑ b(n, 3, 2) X^n`. -/
theorem dissect_three_one_bCount_three_two_mul_pentagonal (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    PowerSeries.dissect 3 1 (PowerSeries.mk fun n ↦ (bCount n 3 2 : R)) *
        PowerSeries.pentagonalSeries R =
      (1 + (X : R⟦X⟧) ^ 2) * PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 7))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 11))) := by
  rw [dissect_three_bCount_eq R (by decide) ((X : R⟦X⟧) ^ 7) (X ^ 2) (by simp) (by simp)
      (fun r ↦ -(3 * r + 1)) (fun _ _ h ↦ by dsimp only at h; omega)
      (fun k hk ↦ by
        rw [dissect_three_jacobiTerm_two_one (by decide)]
        simp only [one_ne_zero, ↓reduceIte, ite_eq_right_iff]
        intro h2; exact absurd ⟨-(k / 3) - 1, by dsimp only; omega⟩ hk)
      (fun r ↦ by
        rw [dissect_three_jacobiTerm_two_one (by decide)]
        have h1 : (-(3 * r + 1)) % 3 = 2 := by omega
        have h2 : -(-(3 * r + 1) / 3) - 1 = r := by omega
        simp only [one_ne_zero, ↓reduceIte, h1, h2]),
    jacobiTerm_tprod_nine R (by decide) (by decide) rfl, tprod_one_add_two_eq]; ring

/-- `invOfUnit` form of the `1 (mod 3)` dissection component. -/
theorem dissect_three_one_bCount_three_two (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    PowerSeries.dissect 3 1 (PowerSeries.mk fun n ↦ (bCount n 3 2 : R)) =
      ((1 + (X : R⟦X⟧) ^ 2) * PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) *
          (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 7))) *
          (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 11)))) *
        PowerSeries.invOfUnit (PowerSeries.pentagonalSeries R) 1 :=
  eq_mul_invOfUnit_pentagonal_of (dissect_three_one_bCount_three_two_mul_pentagonal R)

/-- Cleared `2 (mod 3)` dissection component of `∑ b(n, 3, 2) X^n`. -/
theorem dissect_three_two_bCount_three_two_mul_pentagonal (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    PowerSeries.dissect 3 2 (PowerSeries.mk fun n ↦ (bCount n 3 2 : R)) *
        PowerSeries.pentagonalSeries R =
      PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 1))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 8))) := by
  have hid := dissect_three_bCount_eq R (r := 2) (by decide) ((X : R⟦X⟧) ^ 8) X (by simp) (by simp)
    (3 * · + 1) (fun _ _ h ↦ by dsimp only at h; omega)
    (fun k hk ↦ by
      rw [dissect_three_jacobiTerm_two_one (by decide)]
      simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, ite_eq_right_iff]
      intro h1; exact absurd ⟨k / 3, by dsimp only; omega⟩ hk)
    (fun m ↦ by
      rw [dissect_three_jacobiTerm_two_one (by decide)]
      have h1 : (3 * m + 1) % 3 = 1 := by omega
      have h2 : (3 * m + 1) / 3 = m := by omega
      simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, h1, h2])
  have ht9 := jacobiTerm_tprod_nine R (a := 8) (b := 1) (by decide) (by decide) rfl
  simp only [pow_one] at ht9
  rw [hid, ht9, mul_right_comm _ (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 8)))]

/-- `invOfUnit` form of the `2 (mod 3)` dissection component. -/
theorem dissect_three_two_bCount_three_two (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    PowerSeries.dissect 3 2 (PowerSeries.mk fun n ↦ (bCount n 3 2 : R)) =
      (PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) *
          (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 1))) *
          (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 8)))) *
        PowerSeries.invOfUnit (PowerSeries.pentagonalSeries R) 1 :=
  eq_mul_invOfUnit_pentagonal_of (dissect_three_two_bCount_three_two_mul_pentagonal R)

/-- **Equation**: `∑_{n ≥ 0} b(3n + 2, 3, 2) X^{3n + 2}` in `R⟦X⟧`. -/
theorem X_sq_mul_expand_three_dissect_three_two_bCount_three_two (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (X : R⟦X⟧) ^ 2 * PowerSeries.expand 3 (NeZero.ne 3)
        (PowerSeries.dissect 3 2 (PowerSeries.mk fun n ↦ (bCount n 3 2 : R))) =
      X ^ 2 * (PowerSeries.expand 3 (NeZero.ne 3)
          (PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) *
            (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 1))) *
            (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 8)))) *
        PowerSeries.invOfUnit
          (PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R)) 1) :=
  congrArg ((X : R⟦X⟧) ^ 2 * ·)
    (expand_three_eq_mul_invOfUnit_of (dissect_three_two_bCount_three_two_mul_pentagonal R))

/-- Cleared formal 3-dissection identity in `R⟦X⟧` (`main.tex`, L152–189):
`(∑ b(n, 3, 2) X^n) * (X^3; X^3)_∞ = A_0(X^3) + X A_1(X^3) + X^2 A_2(X^3)`. -/
theorem powerSeriesMk_bCount_three_two_mul_expand_pentagonal (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (PowerSeries.mk fun n ↦ (bCount n 3 2 : R)) *
        PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R) =
      PowerSeries.expand 3 (NeZero.ne 3)
          (PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) *
            (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 5))) *
            (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 4)))) +
        X * PowerSeries.expand 3 (NeZero.ne 3)
          ((1 + (X : R⟦X⟧) ^ 2) * PowerSeries.expand 9 (NeZero.ne 9)
              (PowerSeries.pentagonalSeries R) *
            (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 7))) *
            (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 11)))) +
        X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3)
          (PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) *
            (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 1))) *
            (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 8)))) := by
  set F := (PowerSeries.mk fun n ↦ (bCount n 3 2 : R)) *
    PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R)
  conv_lhs => rw [PowerSeries.eq_sum_expand_dissect (NeZero.ne 3) F]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one,
    F, PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide : 0 < 3),
    PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide : 1 < 3),
    PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide : 2 < 3),
    dissect_three_zero_bCount_three_two_mul_pentagonal,
    dissect_three_one_bCount_three_two_mul_pentagonal,
    dissect_three_two_bCount_three_two_mul_pentagonal]

/-- **Theorem 2.1 (, 3-dissection in `R⟦X⟧`, `main.tex`, L152–156)**:
quotient form via `PowerSeries.invOfUnit`. -/
theorem powerSeriesMk_bCount_three_two_eq_dissection (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (PowerSeries.mk fun n ↦ (bCount n 3 2 : R)) =
      PowerSeries.expand 3 (NeZero.ne 3)
          (PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) *
            (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 5))) *
            (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 4)))) *
          PowerSeries.invOfUnit
            (PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R)) 1 +
        X * (PowerSeries.expand 3 (NeZero.ne 3)
            ((1 + (X : R⟦X⟧) ^ 2) * PowerSeries.expand 9 (NeZero.ne 9)
                (PowerSeries.pentagonalSeries R) *
              (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 7))) *
              (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 11)))) *
          PowerSeries.invOfUnit
            (PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R)) 1) +
        X ^ 2 * (PowerSeries.expand 3 (NeZero.ne 3)
            (PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) *
              (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 1))) *
              (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 8)))) *
          PowerSeries.invOfUnit
            (PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R)) 1) := by
  refine (PowerSeries.isUnit_expand_pentagonalSeries (R := R) (NeZero.ne 3)).mul_right_cancel ?_
  have hcc : PowerSeries.constantCoeff
      (PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries R)) = 1 := by
    rw [PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries]
  rw [powerSeriesMk_bCount_three_two_mul_expand_pentagonal]
  simp only [add_mul, mul_assoc, PowerSeries.invOfUnit_mul _ 1 hcc, mul_one]

/-! ### Analytic 3-Dissection (`‖q‖ < 1`) -/

private def bSetTrunc (M n : ℕ) : Finset n.Partition :=
  (BSet n 3 2).filter fun lam ↦ ∀ m ∈ lam.parts, m ≤ M

private def allowedParts (M : ℕ) : Finset ℕ :=
  ((Finset.range (3 * M)).image (· + 1)).filter (¬ 3 ∣ ·)

private theorem mem_allowedParts {M a : ℕ} : a ∈ allowedParts M ↔ 1 ≤ a ∧ a ≤ 3 * M ∧ ¬ 3 ∣ a := by
  simp only [allowedParts, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨⟨k, _, hka⟩, hnd⟩ ↦ ⟨by omega, by omega, hnd⟩,
    fun ⟨h1, h2, hnd⟩ ↦ ⟨⟨a - 1, by omega, by omega⟩, hnd⟩⟩

private lemma bSet_nodup {n p : ℕ} {lam : n.Partition} (h : lam ∈ BSet n p 2) :
    lam.parts.Nodup :=
  Multiset.nodup_iff_count_le_one.mpr fun m ↦
    if hm : m ∈ lam.parts then Nat.lt_succ_iff.mp ((mem_BSet.mp h).2 m hm)
    else by simp [Multiset.count_eq_zero.mpr hm]

private theorem card_bSetTrunc_eq_card_powerset (M n : ℕ) :
    #(bSetTrunc (3 * M) n) = #{S ∈ (allowedParts M).powerset | S.sum id = n} := by
  refine Finset.card_bij (fun lam _ ↦ lam.parts.toFinset) ?_ ?_ ?_
  · intro lam hlam; simp only [bSetTrunc, Finset.mem_filter, mem_BSet] at hlam
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun a ha ↦ let ha' := Multiset.mem_toFinset.mp ha
      mem_allowedParts.mpr ⟨lam.parts_pos ha', hlam.2 a ha', hlam.1.1 a ha'⟩, ?_⟩
    rw [Finset.sum_eq_multiset_sum, Multiset.map_id, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (bSet_nodup (mem_BSet.mpr hlam.1)), lam.parts_sum]
  · intro l₁ h₁ l₂ h₂ heq; simp only [bSetTrunc, Finset.mem_filter] at h₁ h₂
    have hval := congrArg Finset.val heq
    simp only [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (bSet_nodup h₁.1),
      Multiset.dedup_eq_self.mpr (bSet_nodup h₂.1)] at hval
    exact Nat.Partition.ext hval
  · intro S hS; simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    refine ⟨⟨S.val, fun {a} ha ↦ (mem_allowedParts.mp (hS.1 (Finset.mem_def.mp ha))).1,
      by rw [← Multiset.map_id S.val, ← Finset.sum_eq_multiset_sum]; exact hS.2⟩, ?_,
      Finset.ext fun a ↦ Multiset.mem_toFinset⟩
    simp only [bSetTrunc, Finset.mem_filter, mem_BSet]
    exact ⟨⟨fun m hm ↦ (mem_allowedParts.mp (hS.1 (Finset.mem_def.mp hm))).2.2,
      fun m _ ↦ Nat.lt_succ_of_le (Multiset.nodup_iff_count_le_one.mp S.nodup m)⟩,
      fun m hm ↦ (mem_allowedParts.mp (hS.1 (Finset.mem_def.mp hm))).2.1⟩

private theorem tsum_card_bSetTrunc_eq_qPochhammer_mul {𝕜 : Type*} [NormedField 𝕜] (M : ℕ) (q : 𝕜) :
    (∑' n : ℕ, (#(bSetTrunc (3 * M) n) : 𝕜) * q ^ n) =
      TauCeti.qPochhammer (-q) (q ^ 3) M * TauCeti.qPochhammer (-q ^ 2) (q ^ 3) M := by
  let N : ℕ := (allowedParts M).sum id
  have hvanish : ∀ n ∉ Finset.range (N + 1), (#(bSetTrunc (3 * M) n) : 𝕜) * q ^ n = 0 :=
    fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      have hcard : #{S ∈ (allowedParts M).powerset | S.sum id = n} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro S hS heq
        have hle : S.sum id ≤ N := Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hS); omega
      rw [card_bSetTrunc_eq_card_powerset, hcard, Nat.cast_zero, zero_mul]
  rw [tsum_eq_sum hvanish]
  have hpow : ∀ S : Finset ℕ, (∏ a ∈ S, q ^ a) = q ^ (S.sum id) := fun S ↦ by
    induction S using Finset.cons_induction <;> simp_all [pow_add]
  have hsum_pow : ∑ n ∈ Finset.range (N + 1), (#(bSetTrunc (3 * M) n) : 𝕜) * q ^ n =
      ∑ S ∈ (allowedParts M).powerset, ∏ a ∈ S, q ^ a := by
    simp_rw [card_bSetTrunc_eq_card_powerset, hpow, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_fiberwise_of_maps_to' (s := (allowedParts M).powerset)
      (t := Finset.range (N + 1)) (g := fun S ↦ S.sum id)
      (fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hS)))) (fun n ↦ q ^ n)
  let A1 : Finset ℕ := (Finset.range M).image (3 * · + 1)
  let A2 : Finset ℕ := (Finset.range M).image (3 * · + 2)
  have hunion : allowedParts M = A1 ∪ A2 := by
    ext a
    simp only [mem_allowedParts, A1, A2, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨h1, h2, hnd⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with h | h
      · exact Or.inl ⟨a / 3, by omega, by omega⟩
      · exact Or.inr ⟨a / 3, by omega, by omega⟩
    · rcases h with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> exact ⟨by omega, by omega, by omega⟩
  have hdisj : Disjoint A1 A2 := Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
    simp only [A1, A2, Finset.mem_image] at ha1 ha2
    obtain ⟨_, _, rfl⟩ := ha1; obtain ⟨_, _, h⟩ := ha2; omega
  rw [hsum_pow, ← Finset.prod_one_add, hunion, Finset.prod_union hdisj,
    Finset.prod_image (fun _ _ _ _ h ↦ by omega), Finset.prod_image (fun _ _ _ _ h ↦ by omega)]
  simp only [TauCeti.qPochhammer_def]; congr 1 <;> refine Finset.prod_congr rfl fun k _ ↦ ?_
  · rw [neg_mul, sub_neg_eq_add, ← pow_mul, pow_add, pow_one, mul_comm (q ^ (3 * k)) q]
  · rw [neg_mul, sub_neg_eq_add, ← pow_mul, pow_add, mul_comm (q ^ (3 * k)) (q ^ 2)]

/-- Analytic Euler-product formula for `∑_{n ≥ 0} b(n, 3, 2) q^n` on `‖q‖ < 1`. -/
theorem tsum_bCount_three_two_eq_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (bCount n 3 2 : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) (q ^ 3) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 3) := by
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hbound : Summable (fun n : ℕ ↦
      (Combinatorics.weightedPartitionCount (fun _ ↦ 1) n : ℝ) * ‖q‖ ^ n) :=
    (Combinatorics.summable_norm_weightedPartitionCount_mul_pow (𝕜 := ℝ)
      Combinatorics.hasPolyWeightGrowth_const_one
      (by rwa [Real.norm_of_nonneg (norm_nonneg q)])).congr fun n ↦
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg _) _))
  have hnat_norm : ∀ m : ℕ, ‖(m : 𝕜)‖ ≤ (m : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      exact (norm_add_le (k : 𝕜) 1).trans (add_le_add ih (by simp))
  have hdom : ∀ M n : ℕ, ‖(#(bSetTrunc (3 * M) n) : 𝕜) * q ^ n‖ ≤
      (Combinatorics.weightedPartitionCount (fun _ ↦ 1) n : ℝ) * ‖q‖ ^ n := fun M n ↦ by
    rw [Combinatorics.weightedPartitionCount_const_one, norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right ((hnat_norm _).trans ?_) (pow_nonneg (norm_nonneg _) _)
    exact_mod_cast (Finset.card_le_univ (bSetTrunc (3 * M) n))
  have hpt : ∀ n : ℕ, Filter.Tendsto (fun M : ℕ ↦ (#(bSetTrunc (3 * M) n) : 𝕜) * q ^ n)
      Filter.atTop (nhds ((bCount n 3 2 : 𝕜) * q ^ n)) := fun n ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop n] with M hM
    rw [show bSetTrunc (3 * M) n = BSet n 3 2 from Finset.filter_eq_self.mpr fun lam _ m hm ↦ by
      have hle : m ≤ n := by rw [← lam.parts_sum]; exact Multiset.le_sum_of_mem hm
      omega, bCount_def]
  have hlim := tendsto_tsum_of_dominated_convergence hbound hpt (Filter.Eventually.of_forall hdom)
  simp_rw [tsum_card_bSetTrunc_eq_qPochhammer_mul] at hlim
  exact tendsto_nhds_unique hlim ((TauCeti.tendsto_qPochhammer hq3 (-q)).mul
    (TauCeti.tendsto_qPochhammer hq3 (-q ^ 2)))

private theorem tsum_int_split_three {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [T2Space E] {f : ℤ → E} {s s0 s1 s2 : E}
    (hf : HasSum f s) (h0 : HasSum (fun m : ℤ ↦ f (3 * m)) s0)
    (h1 : HasSum (fun r : ℤ ↦ f (-(3 * r + 1))) s1)
    (h2 : HasSum (fun m : ℤ ↦ f (3 * m + 1)) s2) : s = s0 + s1 + s2 := by
  have hfin := hf.sum_fin_mul_add 3
  have h0' : HasSum (fun q : ℤ ↦ f (q * 3 + 0)) s0 := by simpa [mul_comm, add_zero] using h0
  have h2' : HasSum (fun q : ℤ ↦ f (q * 3 + 1)) s2 := by simpa [mul_comm] using h2
  let e : ℤ ≃ ℤ := ⟨fun q ↦ -q - 1, fun r ↦ -r - 1, fun _ ↦ by ring, fun _ ↦ by ring⟩
  have h1' : HasSum (fun q : ℤ ↦ f (q * 3 + 2)) s1 :=
    (e.hasSum_iff.mpr h1).congr_fun fun q ↦ by dsimp [e]; congr 1; ring
  have hsum : HasSum (fun q : ℤ ↦ ∑ r : Fin 3, f (q * 3 + r)) (s0 + s2 + s1) :=
    ((h0'.add h2').add h1').congr_fun fun q ↦ by simp [Fin.sum_univ_three, add_assoc]
  exact (hfin.unique hsum).trans (by rw [add_assoc, add_comm s2 s1, ← add_assoc])

private lemma hasSum_jacobi_subseq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq27 : ‖q ^ 27‖ < 1) (hq0 : q ≠ 0)
    (hf : Summable fun k : ℤ ↦ (q⁻¹) ^ k * (q ^ 3) ^ (k * (k + 1) / 2))
    (idx : ℤ → ℤ) (hinj : Function.Injective idx) (d c1 c2 : ℕ) (hc : c1 + c2 = 27)
    (hexp : ∀ m : ℤ, -2 * idx m + 3 * (idx m * (idx m + 1)) =
      2 * (d : ℤ) + 2 * (-(c2 : ℤ) * m) + 27 * (m * (m + 1))) :
    HasSum (fun m : ℤ ↦ (q⁻¹) ^ idx m * (q ^ 3) ^ (idx m * (idx m + 1) / 2))
      (q ^ d * (TauCeti.qPochhammerInf (q ^ 27) (q ^ 27) *
        TauCeti.qPochhammerInf (-q ^ c1) (q ^ 27) *
        TauCeti.qPochhammerInf (-q ^ c2) (q ^ 27))) := by
  have hs := (tsum_jacobi_triple_product_analytic hq27 (zpow_ne_zero (-(c2 : ℤ)) hq0)).symm
  have hw1 : -(q ^ (-(c2 : ℤ))) * q ^ 27 = -q ^ c1 := by
    rw [neg_mul, ← zpow_natCast q 27, ← zpow_add₀ hq0, ← zpow_natCast q c1]; congr 2; omega
  have hw2 : -(q ^ (-(c2 : ℤ)))⁻¹ = -q ^ c2 := by rw [← zpow_neg, neg_neg, zpow_natCast]
  rw [hw1, hw2] at hs
  have heq : (fun m : ℤ ↦ (q⁻¹) ^ idx m * (q ^ 3) ^ (idx m * (idx m + 1) / 2)) =
      fun m : ℤ ↦ q ^ d * ((q ^ (-(c2 : ℤ))) ^ m * (q ^ 27) ^ (m * (m + 1) / 2)) := by
    ext1 m
    obtain ⟨a, ha⟩ := (Int.even_mul_succ_self (idx m)).two_dvd
    obtain ⟨b, hb⟩ := (Int.even_mul_succ_self m).two_dvd
    have ha' : idx m * (idx m + 1) / 2 = a := by rw [ha, Int.mul_ediv_cancel_left _ (by decide)]
    have hb' : m * (m + 1) / 2 = b := by rw [hb, Int.mul_ediv_cancel_left _ (by decide)]
    rw [ha', hb', inv_zpow', ← zpow_natCast q d, ← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hq0,
      ← zpow_mul, ← zpow_natCast q 27, ← zpow_mul, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1; have hm_eq := hexp m; rw [ha, hb] at hm_eq; push_cast at hm_eq ⊢; linarith
  have htsum : (∑' m : ℤ, (q⁻¹) ^ idx m * (q ^ 3) ^ (idx m * (idx m + 1) / 2)) =
      q ^ d * (TauCeti.qPochhammerInf (q ^ 27) (q ^ 27) *
        TauCeti.qPochhammerInf (-q ^ c1) (q ^ 27) *
        TauCeti.qPochhammerInf (-q ^ c2) (q ^ 27)) := by
    rw [heq, tsum_mul_left, ← hs]
  rw [← htsum]
  exact (hf.comp_injective hinj).hasSum

/-- **Theorem 2.1 (, analytic 3-dissection, `main.tex`, L152–156)**:
for `[NormedField 𝕜] [CompleteSpace 𝕜]` and `‖q‖ < 1`, exact identity in terms of
`TauCeti.qPochhammerInf`. -/
theorem tsum_bCount_three_two_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (bCount n 3 2 : 𝕜) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ 27) (q ^ 27) * TauCeti.qPochhammerInf (-q ^ 15) (q ^ 27) *
          TauCeti.qPochhammerInf (-q ^ 12) (q ^ 27)) / TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) +
        q * ((1 + q ^ 6) * TauCeti.qPochhammerInf (q ^ 27) (q ^ 27) *
            TauCeti.qPochhammerInf (-q ^ 21) (q ^ 27) *
            TauCeti.qPochhammerInf (-q ^ 33) (q ^ 27)) / TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) +
        q ^ 2 * (TauCeti.qPochhammerInf (q ^ 27) (q ^ 27) *
            TauCeti.qPochhammerInf (-q ^ 3) (q ^ 27) *
            TauCeti.qPochhammerInf (-q ^ 24) (q ^ 27)) /
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) := by
  by_cases hq0 : q = 0
  · subst hq0; rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
    simp [TauCeti.qPochhammerInf_zero_right]
  · have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    have hq27 : ‖q ^ 27‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    have hden_ne : TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3 hq3
    have hmul : (∑' n : ℕ, (bCount n 3 2 : 𝕜) * q ^ n) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) =
        TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 3) *
          TauCeti.qPochhammerInf (-q) (q ^ 3) := by
      rw [tsum_bCount_three_two_eq_qPochhammerInf hq]; ring
    have hj_all := tsum_jacobi_triple_product_analytic hq3 (inv_ne_zero hq0)
    rw [show -q⁻¹ * q ^ 3 = -q ^ 2 by field_simp [hq0], inv_inv] at hj_all
    let f : ℤ → 𝕜 := fun k ↦ (q⁻¹) ^ k * (q ^ 3) ^ (k * (k + 1) / 2)
    have hf_sum : Summable f := by
      refine Summable.of_norm ?_
      have heq : (fun k : ℤ ↦ ‖f k‖) = fun k : ℤ ↦
          ‖(-1 : 𝕜) ^ (-k) * (q ^ 3) ^ ((-k) * (-k - 1) / 2) * q ^ (-k)‖ := by
        ext1 k; simp only [f, norm_mul, norm_zpow, norm_inv, zpow_neg, inv_zpow',
          show (-1 : 𝕜) ^ (-k) = ((-1 : 𝕜) ^ k)⁻¹ from zpow_neg _ _,
          show ‖((-1 : 𝕜) ^ k)⁻¹‖ = 1 by simp, one_mul,
          show (-k) * (-k - 1) = k * (k + 1) by ring]; ring
      rw [heq]
      exact (Equiv.neg ℤ).summable_iff.mpr (QCalculus.summable_norm_jacobi_triple_product hq3 hq0)
    have hsum_0 := (hasSum_jacobi_subseq hq27 hq0 hf_sum (3 * ·)
      (fun _ _ h ↦ by dsimp only at h; omega) 0 15 12 rfl
      fun m ↦ by ring).trans_eq (by rw [pow_zero, one_mul])
    have hsum_1 := (hasSum_jacobi_subseq hq27 hq0 hf_sum (fun r ↦ -(3 * r + 1))
      (fun _ _ h ↦ by dsimp only at h; omega) 1 21 6 rfl
      fun r ↦ by ring).trans_eq (by
        rw [pow_one, TauCeti.qPochhammerInf_eq_mul_shift hq27 (-q ^ 6), sub_neg_eq_add,
          show -q ^ 6 * q ^ 27 = -q ^ 33 by ring])
    have hsum_2 := hasSum_jacobi_subseq hq27 hq0 hf_sum (3 * · + 1)
      (fun _ _ h ↦ by dsimp only at h; omega) 2 24 3 rfl
      fun m ↦ by ring
    rw [← hj_all] at hmul
    rw [eq_div_of_mul_eq hden_ne (hmul.trans (tsum_int_split_three hf_sum.hasSum hsum_0 hsum_1
      hsum_2)), add_div, add_div]; ring

/-! ### Parity Congruences Modulo 2 (`main.tex`, L157–160, L198–203) -/

private lemma char_two_one_sub {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (y : R⟦X⟧) :
    1 - y = 1 + y := by
  rw [sub_eq_add_neg]; congr 1; ext k; rw [map_neg, neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]

private theorem char_two_tprod_cModNine (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (h2 : (2 : R) = 0) (i : ℕ) :
    (∏' k : ℕ,
        if (k + 1 : ZMod 9) = 0 ∨ (k + 1 : ZMod 9) = (i : ZMod 9) ∨
            (k + 1 : ZMod 9) = -(i : ZMod 9)
        then 1 - (X : R⟦X⟧) ^ (k + 1) else 1) =
      ∏ r ∈ Finset.range 9,
        if ((r + 1 : ℕ) : ZMod 9) = 0 ∨ ((r + 1 : ℕ) : ZMod 9) = (i : ZMod 9) ∨
            ((r + 1 : ℕ) : ZMod 9) = -(i : ZMod 9)
        then ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + (r + 1))) else 1 := by
  let g : ℕ → R⟦X⟧ := fun k ↦
    if (k + 1 : ZMod 9) = 0 ∨ (k + 1 : ZMod 9) = (i : ZMod 9) ∨
        (k + 1 : ZMod 9) = -(i : ZMod 9)
    then 1 - (X : R⟦X⟧) ^ (k + 1) else 1
  have hg : ∀ d, ∃ B, ∀ k, B ≤ k → (X : R⟦X⟧) ^ (d + 1) ∣ g k - 1 := fun d ↦ ⟨d, fun k hk ↦ by
    dsimp [g]; split_ifs
    · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))
    · simp⟩
  refine (PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 9) hg).trans
    (Finset.prod_congr rfl fun r _ ↦ ?_)
  have hmod : ∀ n : ℕ, ((9 * n + r : ℕ) : ZMod 9) + 1 = ((r + 1 : ℕ) : ZMod 9) := fun n ↦ by
    push_cast; rw [show (9 : ZMod 9) = 0 by decide, zero_mul, zero_add]
  by_cases hp : ((r + 1 : ℕ) : ZMod 9) = 0 ∨ ((r + 1 : ℕ) : ZMod 9) = (i : ZMod 9) ∨
      ((r + 1 : ℕ) : ZMod 9) = -(i : ZMod 9)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
    exact tprod_congr fun n ↦ by
      dsimp only [g]; rw [hmod n, ite_eq_left_iff.mpr fun h ↦ absurd hp h, char_two_one_sub h2,
        add_assoc]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    rw [show (fun n : ℕ ↦ g (9 * n + r)) = fun _ ↦ (1 : R⟦X⟧) from funext fun n ↦ by
      dsimp only [g]; rw [hmod n, ite_eq_right_iff.mpr fun h ↦ absurd h hp], tprod_one]

private theorem char_two_tprod_one_add_mul_nine_eq {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (h2 : (2 : R) = 0) :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 9))) =
      PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.pentagonalSeries R) := by
  rw [PowerSeries.expand_pentagonalSeries_eq_tprod]
  exact tprod_congr fun n ↦ by rw [← char_two_one_sub h2, show 9 * n + 9 = 9 * (n + 1) by omega]

private theorem prod_range_nine_three_eq {α : Type*} [CommMonoid α] (f : ℕ → α) (p : ℕ → Prop)
    [DecidablePred p] {a b c : ℕ} (ha : a < 9) (hb : b < 9) (hc : c < 9)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hall : ∀ k < 9, p k ↔ k = a ∨ k = b ∨ k = c) :
    (∏ k ∈ Finset.range 9, if p k then f k else 1) = f a * f b * f c := by
  rw [← Finset.prod_filter (p := p)]
  have hflt : (Finset.range 9).filter p = {a, b, c} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hk, hp⟩ ↦ (hall k hk).mp hp, fun h ↦ ?_⟩
    rcases h with rfl | rfl | rfl
    · exact ⟨ha, (hall _ ha).mpr (Or.inl rfl)⟩
    · exact ⟨hb, (hall _ hb).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨hc, (hall _ hc).mpr (Or.inr (Or.inr rfl))⟩
  rw [hflt, Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
    Finset.prod_singleton, mul_assoc]

private theorem cModNine_modEq_of_char_two {r i : ℕ}
    (hprod : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [T2Space R], (2 : R) = 0 →
      (∏ k ∈ Finset.range 9,
        if ((k + 1 : ℕ) : ZMod 9) = 0 ∨ ((k + 1 : ℕ) : ZMod 9) = (i : ZMod 9) ∨
            ((k + 1 : ℕ) : ZMod 9) = -(i : ZMod 9)
        then ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + (k + 1))) else 1) =
      PowerSeries.dissect 3 r (PowerSeries.mk fun n ↦ (bCount n 3 2 : R)) *
        PowerSeries.pentagonalSeries R) (n : ℕ) :
    bCount (3 * n + r) 3 2 ≡ cModNine n i [MOD 2] := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hc := powerSeriesMk_cModNine_mul_tprod (ZMod 2) i
  rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow (ZMod 2),
    char_two_tprod_cModNine (ZMod 2) (by decide) i, hprod (ZMod 2) (by decide)] at hc
  have hcoeff := PowerSeries.ext_iff.mp
    ((PowerSeries.isUnit_pentagonalSeries (R := ZMod 2)).mul_right_cancel hc) n
  simp only [PowerSeries.coeff_dissect, PowerSeries.coeff_mk] at hcoeff
  exact (ZMod.natCast_eq_natCast_iff _ _ 2).mp hcoeff.symm

/-- **Theorem 2.1 (, first congruence, `main.tex`, L158)**:
for all `n ≥ 0`, `b(3n, 3, 2) ≡ c(n, 4) (mod 2)`. -/
theorem bCount_three_two_modEq_cModNine_four (n : ℕ) :
    bCount (3 * n) 3 2 ≡ cModNine n 4 [MOD 2] := by
  simpa only [add_zero] using cModNine_modEq_of_char_two (r := 0) (i := 4)
    (fun R _ _ _ h2 ↦ by
      rw [prod_range_nine_three_eq _ _ (a := 3) (b := 4) (c := 8) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) fun k hk ↦ by interval_cases k <;> decide,
        char_two_tprod_one_add_mul_nine_eq h2,
        dissect_three_zero_bCount_three_two_mul_pentagonal R]
      ring) n

/-- **Theorem 2.1 (, second congruence, `main.tex`, L160)**:
for all `n ≥ 0`, `b(3n + 2, 3, 2) ≡ c(n, 1) (mod 2)`. -/
theorem bCount_three_two_modEq_cModNine_one (n : ℕ) :
    bCount (3 * n + 2) 3 2 ≡ cModNine n 1 [MOD 2] :=
  cModNine_modEq_of_char_two (r := 2) (i := 1)
    (fun R _ _ _ h2 ↦ by
      rw [prod_range_nine_three_eq _ _ (a := 0) (b := 7) (c := 8) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) fun k hk ↦ by interval_cases k <;> decide,
        char_two_tprod_one_add_mul_nine_eq h2,
        dissect_three_two_bCount_three_two_mul_pentagonal R]
      ring) n

/-! ### Non-Vacuity & Small-Case Verification -/

/-- Non-vacuity witness at `n = 0`: `b(0, 3, 2) = c(0, 4) = c(0, 1) = 1`. -/
theorem bCount_three_two_zero_and_cModNine_zero :
    bCount 0 3 2 = 1 ∧ cModNine 0 4 = 1 ∧ cModNine 0 1 = 1 :=
  ⟨bCount_zero_left 3 2, cModNine_zero 4, cModNine_zero 1⟩

/-- Non-vacuity witness for the analytic 3-dissection at the interior point `q = 1 / 2`. -/
theorem tsum_bCount_three_two_analytic_half :
    (∑' n : ℕ, (bCount n 3 2 : ℝ) * (1 / 2 : ℝ) ^ n) =
      (TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 27) ((1 / 2 : ℝ) ^ 27) *
          TauCeti.qPochhammerInf (-(1 / 2 : ℝ) ^ 15) ((1 / 2 : ℝ) ^ 27) *
          TauCeti.qPochhammerInf (-(1 / 2 : ℝ) ^ 12) ((1 / 2 : ℝ) ^ 27)) /
          TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 3) ((1 / 2 : ℝ) ^ 3) +
        (1 / 2 : ℝ) * ((1 + (1 / 2 : ℝ) ^ 6) *
            TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 27) ((1 / 2 : ℝ) ^ 27) *
            TauCeti.qPochhammerInf (-(1 / 2 : ℝ) ^ 21) ((1 / 2 : ℝ) ^ 27) *
            TauCeti.qPochhammerInf (-(1 / 2 : ℝ) ^ 33) ((1 / 2 : ℝ) ^ 27)) /
          TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 3) ((1 / 2 : ℝ) ^ 3) +
        (1 / 2 : ℝ) ^ 2 * (TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 27) ((1 / 2 : ℝ) ^ 27) *
            TauCeti.qPochhammerInf (-(1 / 2 : ℝ) ^ 3) ((1 / 2 : ℝ) ^ 27) *
            TauCeti.qPochhammerInf (-(1 / 2 : ℝ) ^ 24) ((1 / 2 : ℝ) ^ 27)) /
          TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 3) ((1 / 2 : ℝ) ^ 3) :=
  tsum_bCount_three_two_analytic (by norm_num)

end Papers.arxiv_2209_10274
