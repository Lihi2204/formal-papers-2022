module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Sarah J. Selkirk,
   Stephan Wagner, "Enumeration of Generalized Dyck Paths Based on the Height of Down-Steps
   Modulo $k$", arXiv:2204.14023 (v1), https://arxiv.org/abs/2204.14023, DOI:
   https://doi.org/10.37236/11218. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.BoxedConvolution
public import Papers.arxiv_2204_14023.Decomposition
public import Papers.arxiv_2204_14023.Symmetry

import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fintype.BigOperators

/-!
# Raney Enumeration, Total Down-Step Statistics, and Average Residue Counts

This module formalizes the Raney enumeration of generalized $k_t$-Dyck paths, the total and
average numbers of down-steps at height $i$ modulo $k$ across all $k_t$-Dyck paths of length
$(k + 1)n$, and the multivariate Vandermonde summation remark from `arXiv:2204.14023v1` under
standard Lean axioms.

Specializing the functional equations from `Decomposition` at $x_1 = \cdots = x_k = 1$ and
applying division-free Lagrange–Bürmann inversion over $\mathbb{Z}$ yields the Raney numbers
(and Fuss–Catalan / Catalan specializations). Evaluating over `DualNumber ℤ` at
$x_i = 1 + \varepsilon$, $x_j = 1$ ($j \neq i$) extracts
$\left.\frac{\partial}{\partial x_i} F_t(\bar{x})\right|_{x_1 = \cdots = x_k = 1}$ for lower
residues $1 \le i \le k - t - 1$; combining with upper-residue symmetry from `Symmetry` yields
the upper-residue totals for $k - t \le i \le k$ and exact rational averages for all $n \in
\mathbb{N}$.

## Main declarations

- `Papers.arxiv_2204_14023.mul_card_genDyckPath_eq`, `dvd_card_genDyckPath_choose`,
  `card_genDyckPath_eq`, `cast_card_genDyckPath_eq`, `card_genDyckPath_zero_eq_fussCatalan`,
  `card_genDyckPath_one_zero_eq_catalan`: Raney enumeration, Fuss–Catalan / Catalan
  specializations, and Table 1 OEIS checks.
- `Papers.arxiv_2204_14023.totalDownStepsMod`, `sum_totalDownStepsMod`,
  `totalDownStepsMod_zero`, `totalDownStepsMod_one`, `eval_one_pderiv_coeff_genSeries`,
  `totalDownStepsMod_lower_eq`, `mul_totalDownStepsMod_upper_eq`, `dvd_totalDownStepsMod_upper`,
  `totalDownStepsMod_upper_eq`, `cast_totalDownStepsMod_upper_eq`: total down-step counts at
  height `i` modulo `k` for `n = 0, 1` and `2 ≤ n`.
- `Papers.arxiv_2204_14023.tuplesWithSum`, `vandermonde_choose_sum`,
  `sum_mul_mainFormula_lower_eq`: multivariate negative-binomial Vandermonde identity and
  summation remark.
- `Papers.arxiv_2204_14023.avgDownStepsMod`, `avgDownStepsMod_upper_eq`,
  `avgDownStepsMod_lower_eq`: exact rational average residue counts for all `n : ℕ`.

## Source correspondence

- `modk.tex` (lines 135–161, ,
  ): Raney enumeration, Fuss–Catalan / Catalan, and Table 1 checks.
- `modk.tex` (lines 646–691, ,
  , ): `totalDownStepsMod`, `totalDownStepsMod_zero`,
  `totalDownStepsMod_one`, `totalDownStepsMod_lower_eq`, `mul_totalDownStepsMod_upper_eq`,
  `totalDownStepsMod_upper_eq`, `cast_totalDownStepsMod_upper_eq`.
- `modk.tex` (lines 692–695, Vandermonde remark):
  `tuplesWithSum`, `vandermonde_choose_sum`, `sum_mul_mainFormula_lower_eq`.
- `modk.tex` (lines 697–715, ,
  ): `avgDownStepsMod`, `avgDownStepsMod_upper_eq`,
  `avgDownStepsMod_lower_eq`.

## Formalization Notes

None.
-/

public section

open scoped Finset PowerSeries
open PaperLib

namespace Papers.arxiv_2204_14023

/-! ### Private power-series and index-set helpers -/

private lemma card_upperIndices {k t : ℕ} (ht : t < k) :
    #(Finset.univ.filter (fun i : Fin k ↦ k - t ≤ i.val + 1)) = t + 1 := by
  rw [show t + 1 = #(Finset.univ : Finset (Fin (t + 1))) by simp]
  refine Finset.card_bij (fun i hi ↦ ⟨i.val - (k - t - 1), by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    simp only [Fin.mk.injEq] at heq; ext; omega
  · intro m _
    refine ⟨⟨k - t - 1 + m.val, by omega⟩, by simp; omega, by ext; dsimp; omega⟩

private lemma filter_not_upper {k t : ℕ} :
    Finset.univ.filter (fun i : Fin k ↦ ¬k - t ≤ i.val + 1) =
      Finset.univ.filter (fun i : Fin k ↦ i.val + 1 < k - t) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma card_lowerIndices {k t : ℕ} (ht : t < k) :
    #(Finset.univ.filter (fun i : Fin k ↦ i.val + 1 < k - t)) = k - t - 1 := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun i : Fin k ↦ k - t ≤ i.val + 1)
  rw [card_upperIndices ht, filter_not_upper, Finset.card_univ, Fintype.card_fin] at hsum
  omega

private lemma coeff_mk_one_pow {R : Type*} [CommRing R] :
    ∀ (N m : ℕ), PowerSeries.coeff m ((PowerSeries.mk (1 : ℕ → R)) ^ (N + 1)) =
      (((N + m).choose m : ℕ) : R)
  | 0, m => by simp
  | N + 1, m => by
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        PowerSeries.coeff j ((PowerSeries.mk (1 : ℕ → R)) ^ (N + 1)) *
          PowerSeries.coeff (m - j) (PowerSeries.mk (1 : ℕ → R)) =
        (((N + j).choose j : ℕ) : R) := by
      intro j _
      rw [coeff_mk_one_pow N j, PowerSeries.coeff_mk, Pi.one_apply, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]
    clear hterm
    congr 1
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : N + 1 + (m + 1) = (N + 1 + m) + 1 := by omega
      have h2 : N + (m + 1) = N + 1 + m := by omega
      rw [h1, h2, Nat.choose_succ_succ]

private lemma derivative_mk_one {R : Type*} [CommRing R] :
    d⁄dX (PowerSeries.mk (1 : ℕ → R)) = (PowerSeries.mk (1 : ℕ → R)) ^ 2 := by
  ext m
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, Pi.one_apply, one_mul,
    coeff_mk_one_pow 1 m, add_comm 1 m, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]

private lemma derivative_mk_one_pow {R : Type*} [CommRing R] (N : ℕ) :
    d⁄dX ((PowerSeries.mk (1 : ℕ → R)) ^ (N + 1)) =
      (N + 1) • (PowerSeries.mk (1 : ℕ → R)) ^ (N + 2) := by
  rw [PowerSeries.derivative_pow, derivative_mk_one, ← nsmul_eq_mul, smul_mul_assoc, ← pow_add]
  simp only [Nat.add_sub_cancel]

private lemma map_genSeries_eq_subst_lagrangeSeries {S : Type*} [CommRing S] {k t : ℕ}
    (ht : t < k) (ψ : MvPolynomial (Fin k) ℤ →+* S) {φ g : S⟦X⟧}
    (hφ_eq : PowerSeries.map ψ (lagrangeKernel ℤ k) = φ)
    (hg_eq : PowerSeries.map ψ (upperKernel ℤ k t) = g)
    (hφ : IsUnit (PowerSeries.constantCoeff φ)) :
    PowerSeries.map ψ (genSeries ℤ k t) = g.subst (PowerSeries.lagrangeSeries φ hφ) := by
  let T : S⟦X⟧ := PowerSeries.X * PowerSeries.map ψ (genSeries ℤ k (k - 1))
  have hT0 : PowerSeries.constantCoeff T = 0 := by simp [T, PowerSeries.constantCoeff_X]
  have hXgen : PowerSeries.HasSubst (PowerSeries.X * genSeries ℤ k (k - 1)) :=
    .of_constantCoeff_zero' (by simp [PowerSeries.constantCoeff_X])
  have hmap_subst : ∀ f : (MvPolynomial (Fin k) ℤ)⟦X⟧,
      PowerSeries.map ψ (f.subst (PowerSeries.X * genSeries ℤ k (k - 1))) =
        (PowerSeries.map ψ f).subst T := fun f ↦ by
    change MvPowerSeries.map ψ (f.subst (PowerSeries.X * genSeries ℤ k (k - 1))) = _
    rw [PowerSeries.map_subst hXgen]
    have hX : MvPowerSeries.map ψ (PowerSeries.X : (MvPolynomial (Fin k) ℤ)⟦X⟧) =
        (PowerSeries.X : S⟦X⟧) := PowerSeries.map_X ψ
    simp [T, PowerSeries.map, hX]
  have hTeq : T = PowerSeries.X * φ.subst T := by
    have h := congrArg (PowerSeries.map ψ) (X_mul_genSeries_pred_eq ℤ (by omega : 1 ≤ k))
    rw [map_mul, map_mul, PowerSeries.map_X, hmap_subst, hφ_eq] at h
    exact h
  have hTlag : T = PowerSeries.lagrangeSeries φ hφ :=
    (PowerSeries.eq_lagrangeSeries_iff φ hφ).mpr ⟨hT0, hTeq⟩
  have h := congrArg (PowerSeries.map ψ) (genSeries_eq_subst_upperKernel ℤ ht)
  rw [hmap_subst, hg_eq, hTlag] at h
  exact h

/-! ### Raney enumeration and Table 1 specializations -/

/-- Exact multiplicative Raney identity at `1 ≤ n`:
`n * #(GenDyckPath k t n) = (t + 1) * ((k + 1) * n + t).choose (n - 1)` for `t < k`. -/
theorem mul_card_genDyckPath_eq_choose_pred {k t n : ℕ} (ht : t < k) (hn : 1 ≤ n) :
    n * Fintype.card (GenDyckPath k t n) = (t + 1) * ((k + 1) * n + t).choose (n - 1) := by
  let eval1 : MvPolynomial (Fin k) ℤ →+* ℤ := MvPolynomial.eval (fun _ ↦ (1 : ℤ))
  let Z : ℤ⟦X⟧ := PowerSeries.mk (1 : ℕ → ℤ)
  have hgeom : ∀ j : Fin k, (geomFactor ℤ j).map eval1 = Z := fun j ↦ by
    ext m; simp [Z, eval1]
  have hlag : (lagrangeKernel ℤ k).map eval1 = Z ^ k := by
    rw [lagrangeKernel_def, map_prod]; simp [hgeom]
  have hupp : (upperKernel ℤ k t).map eval1 = Z ^ (t + 1) := by
    rw [upperKernel_def, map_prod, Finset.prod_congr rfl (fun j _ ↦ hgeom j), Finset.prod_const,
      card_upperIndices ht]
  have hφ : IsUnit (PowerSeries.constantCoeff (Z ^ k)) := by
    have h0 : PowerSeries.constantCoeff (Z ^ k) = 1 := by simp [Z]
    exact h0 ▸ isUnit_one
  have hFt := map_genSeries_eq_subst_lagrangeSeries ht eval1 hlag hupp hφ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hlb := PowerSeries.nsmul_coeff_succ_subst_lagrangeSeries (Z ^ k) (Z ^ (t + 1)) hφ m
  rw [← hFt, PowerSeries.coeff_map, eval_one_coeff_genSeries, derivative_mk_one_pow,
    smul_mul_assoc, map_nsmul, ← pow_mul, ← pow_add] at hlb
  have hexp : t + 2 + k * (m + 1) = (k * (m + 1) + t + 1) + 1 := by omega
  rw [hexp, coeff_mk_one_pow] at hlb
  have harg : k * (m + 1) + t + 1 + m = (k + 1) * (m + 1) + t := by ring
  rw [harg, nsmul_eq_mul, nsmul_eq_mul] at hlb
  simpa using Int.ofNat.inj (by simpa [Nat.cast_mul, Nat.cast_add] using hlb)

/-- Exact multiplicative Raney enumeration identity for all `n : ℕ` and `t < k`:
`((k + 1) * n + t + 1) * #(GenDyckPath k t n) = (t + 1) * ((k + 1) * n + t + 1).choose n`. -/
theorem mul_card_genDyckPath_eq {k t : ℕ} (ht : t < k) (n : ℕ) :
    ((k + 1) * n + t + 1) * Fintype.card (GenDyckPath k t n) =
      (t + 1) * ((k + 1) * n + t + 1).choose n := by
  cases n with
  | zero => simp
  | succ m =>
    have hpred := mul_card_genDyckPath_eq_choose_pred ht (Nat.succ_pos m)
    change (m + 1) * Fintype.card (GenDyckPath k t (m + 1)) =
      (t + 1) * ((k + 1) * (m + 1) + t).choose m at hpred
    have habs := Nat.add_one_mul_choose_eq ((k + 1) * (m + 1) + t) m
    refine Nat.mul_left_cancel (Nat.succ_pos m) ?_
    calc
      (m + 1) * (((k + 1) * (m + 1) + t + 1) * Fintype.card (GenDyckPath k t (m + 1)))
        = ((k + 1) * (m + 1) + t + 1) * ((m + 1) * Fintype.card (GenDyckPath k t (m + 1))) := by
          ring
      _ = (t + 1) * (((k + 1) * (m + 1) + t + 1) * ((k + 1) * (m + 1) + t).choose m) := by
          rw [hpred]; ring
      _ = (t + 1) * (((k + 1) * (m + 1) + t + 1).choose (m + 1) * (m + 1)) := by rw [habs]
      _ = (m + 1) * ((t + 1) * ((k + 1) * (m + 1) + t + 1).choose (m + 1)) := by ring

/-- Divisibility witness for the Raney enumeration formula:
`(k + 1) * n + t + 1 ∣ (t + 1) * ((k + 1) * n + t + 1).choose n` for all `t < k` and `n : ℕ`. -/
theorem dvd_card_genDyckPath_choose {k t : ℕ} (ht : t < k) (n : ℕ) :
    (k + 1) * n + t + 1 ∣ (t + 1) * ((k + 1) * n + t + 1).choose n :=
  ⟨Fintype.card (GenDyckPath k t n), (mul_card_genDyckPath_eq ht n).symm⟩

/-- Raney enumeration formula for `GenDyckPath k t n` in `ℕ` for all `t < k` and `n : ℕ`. -/
theorem card_genDyckPath_eq {k t : ℕ} (ht : t < k) (n : ℕ) :
    Fintype.card (GenDyckPath k t n) =
      (t + 1) * ((k + 1) * n + t + 1).choose n / ((k + 1) * n + t + 1) := by
  rw [← mul_card_genDyckPath_eq ht n, Nat.mul_div_right _ (Nat.succ_pos _)]

/-- Raney enumeration formula for `GenDyckPath k t n` cast to `ℚ` for all `t < k` and `n : ℕ`. -/
theorem cast_card_genDyckPath_eq {k t : ℕ} (ht : t < k) (n : ℕ) :
    (Fintype.card (GenDyckPath k t n) : ℚ) =
      ((t : ℚ) + 1) / (((k + 1) * n + t + 1 : ℕ) : ℚ) *
        (((k + 1) * n + t + 1).choose n : ℚ) := by
  have hden : ((((k + 1) * n + t + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have hq : ((((k + 1) * n + t + 1 : ℕ) : ℚ)) * (Fintype.card (GenDyckPath k t n) : ℚ) =
      ((t : ℚ) + 1) * (((k + 1) * n + t + 1).choose n : ℚ) := by
    exact_mod_cast mul_card_genDyckPath_eq ht n
  rw [div_mul_eq_mul_div, eq_div_iff hden, mul_comm]; exact hq

/-- For every `t < k` and `n : ℕ`, there is at least one $k_t$-Dyck path of length `(k + 1) * n`. -/
theorem card_genDyckPath_pos {k t : ℕ} (ht : t < k) (n : ℕ) :
    0 < Fintype.card (GenDyckPath k t n) := by
  have h := mul_card_genDyckPath_eq ht n
  have hprod : 0 < ((k + 1) * n + t + 1) * Fintype.card (GenDyckPath k t n) := by
    rw [h]; exact Nat.mul_pos (Nat.succ_pos t) (Nat.choose_pos (by nlinarith))
  exact Nat.pos_of_mul_pos_left hprod

/-- At `n = 1`, there are exactly `t + 1` generalized $k_t$-Dyck paths (`t < k`). -/
@[simp]
theorem card_genDyckPath_one {k t : ℕ} (ht : t < k) :
    Fintype.card (GenDyckPath k t 1) = t + 1 := by
  have h := mul_card_genDyckPath_eq ht 1
  rw [Nat.choose_one_right] at h
  exact Nat.mul_left_cancel (Nat.succ_pos _) (by simpa [mul_comm] using h)

/-- At `t = 0` (`1 ≤ k`), the number of $k_0$-Dyck paths equals the Fuss–Catalan number
`Nat.fussCatalan k n`. -/
theorem card_genDyckPath_zero_eq_fussCatalan {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Fintype.card (GenDyckPath k 0 n) = Nat.fussCatalan k n := by
  have hran := mul_card_genDyckPath_eq (k := k) (t := 0) (by omega) n
  have hfuss := Nat.mul_fussCatalan_eq_choose k n
  have hbinom := Nat.choose_mul_succ_eq ((k + 1) * n) n
  have hsub : (k + 1) * n + 1 - n = k * n + 1 := by rw [Nat.succ_mul]; omega
  rw [hsub] at hbinom
  refine Nat.mul_left_cancel (Nat.succ_pos (k * n))
    (Nat.mul_left_cancel (Nat.succ_pos ((k + 1) * n)) ?_)
  calc
    ((k + 1) * n + 1) * ((k * n + 1) * Fintype.card (GenDyckPath k 0 n))
      = (k * n + 1) * (((k + 1) * n + 0 + 1) * Fintype.card (GenDyckPath k 0 n)) := by ring
    _ = ((k + 1) * n + 1).choose n * (k * n + 1) := by rw [hran]; ring
    _ = ((k + 1) * n + 1) * ((k + 1) * n).choose n := by linarith
    _ = ((k + 1) * n + 1) * ((k * n + 1) * Nat.fussCatalan k n) := by rw [hfuss]

/-- At `k = 1`, `t = 0`, the number of classical Dyck paths equals `catalan n`. -/
theorem card_genDyckPath_one_zero_eq_catalan (n : ℕ) :
    Fintype.card (GenDyckPath 1 0 n) = catalan n := by
  rw [card_genDyckPath_zero_eq_fussCatalan le_rfl n]
  simp

/-- Concrete enumeration values for `k = 1, t = 0` (OEIS A000108). -/
theorem card_genDyckPath_one_zero_values :
    [Fintype.card (GenDyckPath 1 0 0), Fintype.card (GenDyckPath 1 0 1),
      Fintype.card (GenDyckPath 1 0 2), Fintype.card (GenDyckPath 1 0 3),
      Fintype.card (GenDyckPath 1 0 4)] = [1, 1, 2, 5, 14] := by
  simp only [card_genDyckPath_eq (by decide : 0 < 1)]; norm_num [Nat.choose]

/-- Concrete enumeration values for `k = 2, t = 0` (OEIS A001764) and `k = 2, t = 1`
(OEIS A006013). -/
theorem card_genDyckPath_two_values :
    [Fintype.card (GenDyckPath 2 0 0), Fintype.card (GenDyckPath 2 0 1),
      Fintype.card (GenDyckPath 2 0 2), Fintype.card (GenDyckPath 2 0 3),
      Fintype.card (GenDyckPath 2 0 4)] = [1, 1, 3, 12, 55] ∧
    [Fintype.card (GenDyckPath 2 1 0), Fintype.card (GenDyckPath 2 1 1),
      Fintype.card (GenDyckPath 2 1 2), Fintype.card (GenDyckPath 2 1 3),
      Fintype.card (GenDyckPath 2 1 4)] = [1, 2, 7, 30, 143] := by
  simp only [card_genDyckPath_eq (by decide : 0 < 2), card_genDyckPath_eq (by decide : 1 < 2)]
  norm_num [Nat.choose]

/-- Concrete enumeration values for `k = 3` and `t = 0, 1, 2` (OEIS A002293, A069271, A006632). -/
theorem card_genDyckPath_three_values :
    [Fintype.card (GenDyckPath 3 0 0), Fintype.card (GenDyckPath 3 0 1),
      Fintype.card (GenDyckPath 3 0 2), Fintype.card (GenDyckPath 3 0 3),
      Fintype.card (GenDyckPath 3 0 4)] = [1, 1, 4, 22, 140] ∧
    [Fintype.card (GenDyckPath 3 1 0), Fintype.card (GenDyckPath 3 1 1),
      Fintype.card (GenDyckPath 3 1 2), Fintype.card (GenDyckPath 3 1 3),
      Fintype.card (GenDyckPath 3 1 4)] = [1, 2, 9, 52, 340] ∧
    [Fintype.card (GenDyckPath 3 2 0), Fintype.card (GenDyckPath 3 2 1),
      Fintype.card (GenDyckPath 3 2 2), Fintype.card (GenDyckPath 3 2 3),
      Fintype.card (GenDyckPath 3 2 4)] = [1, 3, 15, 91, 612] := by
  simp only [card_genDyckPath_eq (by decide : 0 < 3), card_genDyckPath_eq (by decide : 1 < 3),
    card_genDyckPath_eq (by decide : 2 < 3)]
  norm_num [Nat.choose]

/-! ### Total down-steps at height $i$ modulo $k$: basic properties and boundaries -/

/-- Total number of down-steps `(1, -k)` at endpoint height `i.val + 1` modulo `k`, summed over
all $k_t$-Dyck paths of length `(k + 1) * n`. -/
def totalDownStepsMod (k t n : ℕ) (i : Fin k) : ℕ :=
  ∑ p : GenDyckPath k t n, p.downStepCountMod i

theorem totalDownStepsMod_def (k t n : ℕ) (i : Fin k) :
    totalDownStepsMod k t n i = ∑ p : GenDyckPath k t n, p.downStepCountMod i := by rfl

@[simp, grind =]
theorem totalDownStepsMod_zero (k t : ℕ) (i : Fin k) :
    totalDownStepsMod k t 0 i = 0 := by simp [totalDownStepsMod_def]

/-- Summing `totalDownStepsMod k t n i` over all residue classes `i : Fin k` counts every
down-step of every $k_t$-Dyck path once, yielding `n * Fintype.card (GenDyckPath k t n)`. -/
theorem sum_totalDownStepsMod {k t n : ℕ} (hk : 0 < k) :
    ∑ i : Fin k, totalDownStepsMod k t n i = n * Fintype.card (GenDyckPath k t n) := by
  simp only [totalDownStepsMod_def]
  rw [Finset.sum_comm]
  simp_rw [GenDyckPath.sum_downStepCountMod hk]
  simp [mul_comm]

/-- Any threshold-preserving residue permutation leaves `totalDownStepsMod` invariant. -/
theorem totalDownStepsMod_eq_of_preservesThreshold {k t n : ℕ} (ht : t < k)
    {σ : Equiv.Perm (Fin k)} (hσ : GenDyckPath.PreservesThreshold k t σ) (i : Fin k) :
    totalDownStepsMod k t n (σ i) = totalDownStepsMod k t n i := by
  rw [totalDownStepsMod_def, totalDownStepsMod_def]
  symm
  exact Fintype.sum_equiv (GenDyckPath.permuteResidues ht hσ n) _ _ fun p ↦ by simp

private lemma preservesThreshold_swap {k t : ℕ} (ht : t < k) {i j : Fin k}
    (hij : (k - t ≤ i.val + 1) ↔ (k - t ≤ j.val + 1)) :
    GenDyckPath.PreservesThreshold k t (Equiv.swap i j) := by
  rw [GenDyckPath.preservesThreshold_iff_sub_le (le_of_lt ht)]
  intro r
  by_cases hri : r = i
  · subst hri; simpa using hij
  · by_cases hrj : r = j
    · subst hrj; simpa using hij.symm
    · simp [Equiv.swap_apply_of_ne_of_ne hri hrj]

/-- All upper residue classes `k - t ≤ i.val + 1` have the same total down-step count. -/
theorem totalDownStepsMod_eq_of_upper {k t n : ℕ} (ht : t < k) {i j : Fin k}
    (hi : k - t ≤ i.val + 1) (hj : k - t ≤ j.val + 1) :
    totalDownStepsMod k t n i = totalDownStepsMod k t n j := by
  simpa using (totalDownStepsMod_eq_of_preservesThreshold ht
    (preservesThreshold_swap ht (iff_of_true hi hj)) i).symm

/-- All lower residue classes `i.val + 1 < k - t` have the same total down-step count. -/
theorem totalDownStepsMod_eq_of_lower {k t n : ℕ} (ht : t < k) {i j : Fin k}
    (hi : i.val + 1 < k - t) (hj : j.val + 1 < k - t) :
    totalDownStepsMod k t n i = totalDownStepsMod k t n j := by
  simpa using (totalDownStepsMod_eq_of_preservesThreshold ht
    (preservesThreshold_swap ht (iff_of_false (not_le.mpr hi) (not_le.mpr hj))) i).symm

/-- Exact boundary value at `n = 1` (`t < k`): each upper residue class `k - t ≤ i.val + 1`
occurs once and each lower residue class occurs `0` times. -/
theorem totalDownStepsMod_one {k t : ℕ} (ht : t < k) (i : Fin k) :
    totalDownStepsMod k t 1 i = if k - t ≤ i.val + 1 then 1 else 0 := by
  rw [totalDownStepsMod_def]
  rw [Fintype.sum_equiv (GenDyckPath.equivUpSeq k t 1) _
    (fun u ↦ #{m : Fin 1 | (u.1 m : ℤ) ≡ (i.val + 1 : ℤ) [ZMOD (k : ℤ)]})
    (fun p ↦ by
      simpa using GenDyckPath.downStepCountMod_equivUpSeq_symm
        (GenDyckPath.equivUpSeq k t 1 p) i)]
  have hmod_iff (u : {u : Fin 1 → ℕ // GenDyckPath.IsValidUpSeq k t 1 u}) :
      ((u.1 0 : ℤ) ≡ (i.val + 1 : ℤ) [ZMOD (k : ℤ)]) ↔ u.1 0 = i.val + 1 := by
    have hv := GenDyckPath.isValidUpSeq_iff.mp u.2
    have hle : u.1 0 ≤ k := by simpa using hv.2.1 0
    have hge : k ≤ u.1 0 + t := by simpa using hv.2.2 0
    refine ⟨fun hmod ↦ ?_, fun heq ↦ by rw [heq]; push_cast; rfl⟩
    have hsub : ((u.1 0 - 1 : ℕ) : ℤ) ≡ (i.val : ℤ) [ZMOD (k : ℤ)] := by
      simpa [show ((u.1 0 - 1 : ℕ) : ℤ) = (u.1 0 : ℤ) - 1 by omega] using hmod.sub_right 1
    have hrem : ((u.1 0 - 1 : ℕ) : ℤ) % (k : ℤ) = (i.val : ℤ) % (k : ℤ) := hsub
    rw [Int.emod_eq_of_lt (by positivity) (by omega),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)] at hrem; omega
  simp_rw [Finset.card_filter, Fin.sum_univ_one, hmod_iff]
  split_ifs with hi
  · let u₀ : {u : Fin 1 → ℕ // GenDyckPath.IsValidUpSeq k t 1 u} :=
      ⟨fun _ ↦ i.val + 1, GenDyckPath.isValidUpSeq_iff.mpr
        ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ by omega, fun m ↦ by rw [Fin.eq_zero m]; simp; omega⟩⟩
    rw [Finset.sum_eq_single u₀]
    · simp [u₀]
    · intro u _ hne
      simp [show u.1 0 ≠ i.val + 1 from
        fun h0 ↦ hne (Subtype.ext (funext fun m ↦ by rw [Fin.eq_zero m]; exact h0))]
    · exact fun hnot ↦ absurd (Finset.mem_univ u₀) hnot
  · refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hge : k ≤ u.1 0 + t := by simpa using (GenDyckPath.isValidUpSeq_iff.mp u.2).2.2 0
    simp [show u.1 0 ≠ i.val + 1 by omega]

/-- Partial-derivative generating function identity: differentiating `[z^n] F_t(x_1, ..., x_k)`
with respect to `x_i` and evaluating at `x_1 = ... = x_k = 1` recovers
`totalDownStepsMod k t n i`. -/
theorem eval_one_pderiv_coeff_genSeries (R : Type*) [CommRing R] (k t n : ℕ) (i : Fin k) :
    MvPolynomial.eval (fun _ ↦ (1 : R))
        (MvPolynomial.pderiv i (PowerSeries.coeff n (genSeries R k t))) =
      (totalDownStepsMod k t n i : R) := by
  rw [coeff_genSeries, map_sum, map_sum, totalDownStepsMod_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [pathWeightMonomial_def, MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial]
  simp

/-! ### Dual-number extraction for lower residues and subtraction for upper residues -/

private lemma one_add_eps_pow (m : ℕ) :
    ((1 : DualNumber ℤ) + DualNumber.eps) ^ m = 1 + (m : ℤ) • DualNumber.eps := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc,
      DualNumber.eps_mul_eps, smul_zero, add_zero, add_assoc, Nat.cast_add, Nat.cast_one,
      add_smul, one_smul]

private lemma add_eps_smul_pow (A B : (DualNumber ℤ)⟦X⟧) :
    ∀ m : ℕ, (A + (DualNumber.eps : DualNumber ℤ) • B) ^ (m + 1) =
      A ^ (m + 1) + (m + 1) • ((DualNumber.eps : DualNumber ℤ) • (A ^ m * B))
  | 0 => by simp
  | m + 1 => by
    have hzero : ((m + 1) • ((DualNumber.eps : DualNumber ℤ) • (A ^ m * B))) *
        ((DualNumber.eps : DualNumber ℤ) • B) = 0 := by
      rw [smul_mul_assoc, smul_mul_smul_comm, DualNumber.eps_mul_eps, zero_smul, smul_zero]
    rw [pow_succ, add_eps_smul_pow A B m, add_mul, mul_add, mul_add, hzero, add_zero,
      ← pow_succ, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
    have hcomm : A ^ (m + 1) * B = A ^ m * B * A := by ring
    rw [add_assoc, ← hcomm, ← succ_nsmul' _ (m + 1)]

private noncomputable def dualEval {k : ℕ} (i : Fin k) :
    MvPolynomial (Fin k) ℤ →+* DualNumber ℤ :=
  MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℤ ℤ)
    (fun j ↦ if j = i then (1 : DualNumber ℤ) + DualNumber.eps else 1)

private lemma dualEval_pathWeightMonomial {k t n : ℕ} (i : Fin k) (p : GenDyckPath k t n) :
    dualEval i (pathWeightMonomial ℤ p) = 1 + (p.downStepCountMod i : ℤ) • DualNumber.eps := by
  rw [pathWeightMonomial_def, dualEval, MvPolynomial.eval₂Hom_monomial, map_one, one_mul]
  let d : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm p.downStepCountMod
  change d.prod (fun j m ↦ (if j = i then (1 : DualNumber ℤ) + DualNumber.eps else 1) ^ m) = _
  rw [Finsupp.prod]
  by_cases hi : i ∈ d.support
  · rw [← Finset.mul_prod_erase d.support _ hi, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hrest : ∏ j ∈ d.support.erase i,
        (if j = i then (1 : DualNumber ℤ) + DualNumber.eps else 1) ^ (d j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hj)), one_pow]
    rw [hrest, mul_one, one_add_eps_pow]; simp [d]
  · have hzero : d i = 0 := Finsupp.notMem_support_iff.mp hi
    have hprod : ∏ j ∈ d.support,
        (if j = i then (1 : DualNumber ℤ) + DualNumber.eps else 1) ^ (d j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), one_pow]
    have hcount : p.downStepCountMod i = 0 := by simpa [d] using hzero
    rw [hprod, hcount]; simp

private lemma snd_dualEval_coeff_genSeries {k t n : ℕ} (i : Fin k) :
    (dualEval i (PowerSeries.coeff n (genSeries ℤ k t))).snd =
      (totalDownStepsMod k t n i : ℤ) := by
  rw [coeff_genSeries, map_sum, totalDownStepsMod_def, Nat.cast_sum]
  rw [show (∑ p : GenDyckPath k t n, dualEval i (pathWeightMonomial ℤ p)).snd =
      ∑ p : GenDyckPath k t n, (dualEval i (pathWeightMonomial ℤ p)).snd from
    map_sum (TrivSqZeroExt.sndHom ℤ ℤ) _ _]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [dualEval_pathWeightMonomial, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, zero_add,
    TrivSqZeroExt.snd_smul, DualNumber.snd_eps, smul_eq_mul, mul_one]

/-- Total down-steps at a lower residue height `i.val + 1 < k - t` (`t < k`, `2 ≤ n`):
`totalDownStepsMod k t n i = (t + 1) * ((k + 1) * n + t).choose (n - 2)`. -/
theorem totalDownStepsMod_lower_eq {k t n : ℕ} (ht : t < k) (hn : 2 ≤ n) {i : Fin k}
    (hi : i.val + 1 < k - t) :
    totalDownStepsMod k t n i = (t + 1) * ((k + 1) * n + t).choose (n - 2) := by
  let Z : (DualNumber ℤ)⟦X⟧ := PowerSeries.mk (1 : ℕ → DualNumber ℤ)
  have hgeom_ne : ∀ {j : Fin k}, j ≠ i → (geomFactor ℤ j).map (dualEval i) = Z := fun hji ↦
    PowerSeries.ext fun m ↦ by simp [Z, dualEval, hji]
  have hgeom_eq : (geomFactor ℤ i).map (dualEval i) =
      Z + (DualNumber.eps : DualNumber ℤ) • (PowerSeries.X * Z ^ 2) :=
    PowerSeries.ext fun m ↦ match m with
      | 0 => by simp [Z, dualEval]
      | r + 1 => by
        rw [PowerSeries.coeff_map, coeff_geomFactor, map_pow, dualEval, MvPolynomial.eval₂Hom_X',
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_add_eps_pow, map_add,
          PowerSeries.coeff_mk, Pi.one_apply, map_smul, PowerSeries.coeff_succ_X_mul,
          coeff_mk_one_pow 1 r, add_comm 1 r, Nat.choose_succ_self_right, smul_eq_mul, mul_comm]
        simp [zsmul_eq_mul]
  have hupp : (upperKernel ℤ k t).map (dualEval i) = Z ^ (t + 1) := by
    rw [upperKernel_def, map_prod, Finset.prod_congr rfl (g := fun _ ↦ Z) (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hgeom_ne (by intro h; subst h; omega)),
      Finset.prod_const, card_upperIndices ht]
  let φ : (DualNumber ℤ)⟦X⟧ :=
    Z ^ k + (DualNumber.eps : DualNumber ℤ) • (PowerSeries.X * Z ^ (k + 1))
  have hlag : (lagrangeKernel ℤ k).map (dualEval i) = φ := by
    rw [lagrangeKernel_def, map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      hgeom_eq, Finset.prod_congr rfl (g := fun _ ↦ Z)
        (fun j hj ↦ hgeom_ne (Finset.ne_of_mem_erase hj)),
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, add_mul, smul_mul_assoc, ← pow_succ', mul_assoc PowerSeries.X, ← pow_add,
      show k - 1 + 1 = k by omega, show 2 + (k - 1) = k + 1 by omega]
  have hφ : IsUnit (PowerSeries.constantCoeff φ) :=
    (show PowerSeries.constantCoeff φ = 1 by simp [φ, Z, PowerSeries.constantCoeff_X]) ▸ isUnit_one
  have hFt := map_genSeries_eq_subst_lagrangeSeries ht (dualEval i) hlag hupp hφ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hlb := PowerSeries.nsmul_coeff_succ_subst_lagrangeSeries φ (Z ^ (t + 1)) hφ (m + 1)
  have hφpow : φ ^ (m + 2) = Z ^ (k * (m + 2)) +
      (m + 2) • ((DualNumber.eps : DualNumber ℤ) • (PowerSeries.X * Z ^ (k * (m + 2) + 1))) := by
    have h := add_eps_smul_pow (Z ^ k) (PowerSeries.X * Z ^ (k + 1)) (m + 1)
    rw [← pow_mul, ← pow_mul, mul_left_comm (Z ^ (k * (m + 1))), ← pow_add,
      show k * (m + 1) + (k + 1) = k * (m + 2) + 1 by ring] at h
    exact h
  rw [← hFt, PowerSeries.coeff_map, derivative_mk_one_pow, hφpow, smul_mul_assoc, mul_add,
    mul_smul_comm, mul_smul_comm, map_nsmul, map_add, map_nsmul, map_smul, ← pow_add,
    mul_left_comm (PowerSeries.mk 1 ^ (t + 2)) PowerSeries.X, ← pow_add] at hlb
  have hsnd := congrArg (TrivSqZeroExt.sndHom ℤ ℤ) hlb
  rw [map_nsmul, map_nsmul, map_add, map_nsmul] at hsnd
  have hbase : TrivSqZeroExt.sndHom ℤ ℤ (PowerSeries.coeff (m + 1)
      ((PowerSeries.mk (1 : ℕ → DualNumber ℤ)) ^ (t + 2 + k * (m + 2)))) = 0 := by
    rw [show t + 2 + k * (m + 2) = (t + 1 + k * (m + 2)) + 1 by omega, coeff_mk_one_pow]; simp
  have heps : PowerSeries.coeff (m + 1)
      (PowerSeries.X * (PowerSeries.mk (1 : ℕ → DualNumber ℤ)) ^ (t + 2 + (k * (m + 2) + 1))) =
      ((((k + 1) * (m + 2) + t).choose m : ℕ) : DualNumber ℤ) := by
    rw [PowerSeries.coeff_succ_X_mul,
      show t + 2 + (k * (m + 2) + 1) = (t + 2 + k * (m + 2)) + 1 by omega, coeff_mk_one_pow,
      show t + 2 + k * (m + 2) + m = (k + 1) * (m + 2) + t by ring]
  have hsnd_eps : TrivSqZeroExt.sndHom ℤ ℤ ((DualNumber.eps : DualNumber ℤ) •
      ((((k + 1) * (m + 2) + t).choose m : ℕ) : DualNumber ℤ)) =
      (((k + 1) * (m + 2) + t).choose m : ℤ) := by
    change ((DualNumber.eps : DualNumber ℤ) *
      ((((k + 1) * (m + 2) + t).choose m : ℕ) : DualNumber ℤ)).snd = _
    rw [TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
      TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast]; simp
  rw [hbase, zero_add, heps, hsnd_eps] at hsnd
  change (m + 2) • (dualEval i (PowerSeries.coeff (m + 2) (genSeries ℤ k t))).snd = _ at hsnd
  rw [snd_dualEval_coeff_genSeries, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at hsnd
  simpa using Nat.mul_left_cancel (by omega : 0 < m + 2) (by
    exact_mod_cast (show ((m + 2 : ℕ) : ℤ) * (totalDownStepsMod k t (m + 2) i : ℤ) =
      ((m + 2 : ℕ) : ℤ) * (((t + 1) * ((k + 1) * (m + 2) + t).choose m : ℕ) : ℤ) by
      push_cast at hsnd ⊢; linarith))

/-- Exact multiplicative formula for total down-steps at an upper residue height
`k - t ≤ i.val + 1` (`t < k`, `2 ≤ n`):
`(n - 1) * totalDownStepsMod k t n i = ((t + 1) * n + k + 1) * ((k + 1) * n + t).choose (n - 2)`. -/
theorem mul_totalDownStepsMod_upper_eq {k t n : ℕ} (ht : t < k) (hn : 2 ≤ n) {i : Fin k}
    (hi : k - t ≤ i.val + 1) :
    (n - 1) * totalDownStepsMod k t n i =
      ((t + 1) * n + k + 1) * ((k + 1) * n + t).choose (n - 2) := by
  have hsum := sum_totalDownStepsMod (k := k) (t := t) (n := n) (by omega)
  rw [mul_card_genDyckPath_eq_choose_pred ht (by omega : 1 ≤ n)] at hsum
  have hpart := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun j : Fin k ↦ k - t ≤ j.val + 1) (f := fun j ↦ totalDownStepsMod k t n j)).symm
  rw [filter_not_upper,
    Finset.sum_congr (s₁ := Finset.univ.filter (fun j : Fin k ↦ k - t ≤ j.val + 1)) rfl
      (g := fun _ ↦ totalDownStepsMod k t n i) (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact totalDownStepsMod_eq_of_upper ht hj hi),
    Finset.sum_congr (s₁ := Finset.univ.filter (fun j : Fin k ↦ j.val + 1 < k - t)) rfl
      (g := fun _ ↦ (t + 1) * ((k + 1) * n + t).choose (n - 2)) (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact totalDownStepsMod_lower_eq ht hn hj),
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    card_upperIndices ht, card_lowerIndices ht] at hpart
  have hadd : totalDownStepsMod k t n i + (k - t - 1) * ((k + 1) * n + t).choose (n - 2) =
      ((k + 1) * n + t).choose (n - 1) := Nat.mul_left_cancel (Nat.succ_pos t) (by linarith)
  have hchoose := Nat.choose_succ_right_eq ((k + 1) * n + t) (n - 2)
  rw [show n - 2 + 1 = n - 1 by omega,
    show (k + 1) * n + t - (n - 2) = k * n + t + 2 by rw [Nat.succ_mul]; omega] at hchoose
  have haddZ : ((n - 1 : ℕ) : ℤ) * (totalDownStepsMod k t n i : ℤ) +
      ((n - 1 : ℕ) : ℤ) * ((k - t - 1 : ℕ) : ℤ) * (((k + 1) * n + t).choose (n - 2) : ℤ) =
      (((k * n + t + 2 : ℕ) : ℤ)) * (((k + 1) * n + t).choose (n - 2) : ℤ) := by
    have h1 : ((n - 1 : ℕ) : ℤ) * ((totalDownStepsMod k t n i +
        (k - t - 1) * ((k + 1) * n + t).choose (n - 2) : ℕ) : ℤ) =
        ((((k + 1) * n + t).choose (n - 2) * (k * n + t + 2) : ℕ) : ℤ) := by
      rw [hadd, ← hchoose]; push_cast; ring
    push_cast at h1 ⊢; linarith
  have hcoef : (((k * n + t + 2 : ℕ) : ℤ)) - ((n - 1 : ℕ) : ℤ) * ((k - t - 1 : ℕ) : ℤ) =
      (((t + 1) * n + k + 1 : ℕ) : ℤ) := by
    rw [show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega,
      show ((k - t - 1 : ℕ) : ℤ) = (k : ℤ) - (t : ℤ) - 1 by omega]
    push_cast; ring
  exact_mod_cast (show ((n - 1 : ℕ) : ℤ) * (totalDownStepsMod k t n i : ℤ) =
      (((t + 1) * n + k + 1 : ℕ) : ℤ) * (((k + 1) * n + t).choose (n - 2) : ℤ) by
    linear_combination haddZ + (((k + 1) * n + t).choose (n - 2) : ℤ) * hcoef)

/-- Divisibility witness for the upper-residue total down-step count (`t < k`, `2 ≤ n`). -/
theorem dvd_totalDownStepsMod_upper {k t n : ℕ} (ht : t < k) (hn : 2 ≤ n) :
    n - 1 ∣ ((t + 1) * n + k + 1) * ((k + 1) * n + t).choose (n - 2) :=
  ⟨totalDownStepsMod k t n ⟨k - 1, by omega⟩,
    (mul_totalDownStepsMod_upper_eq ht hn (i := ⟨k - 1, by omega⟩) (by dsimp; omega)).symm⟩

/-- Exact formula in `ℕ` for total down-steps at an upper residue height `k - t ≤ i.val + 1`
(`t < k`, `2 ≤ n`). -/
theorem totalDownStepsMod_upper_eq {k t n : ℕ} (ht : t < k) (hn : 2 ≤ n) {i : Fin k}
    (hi : k - t ≤ i.val + 1) :
    totalDownStepsMod k t n i =
      ((t + 1) * n + k + 1) * ((k + 1) * n + t).choose (n - 2) / (n - 1) := by
  rw [← mul_totalDownStepsMod_upper_eq ht hn hi, Nat.mul_div_right _ (by omega : 0 < n - 1)]

/-- Exact rational formula for total down-steps at an upper residue height `k - t ≤ i.val + 1`
(`t < k`, `2 ≤ n`). -/
theorem cast_totalDownStepsMod_upper_eq {k t n : ℕ} (ht : t < k) (hn : 2 ≤ n) {i : Fin k}
    (hi : k - t ≤ i.val + 1) :
    (totalDownStepsMod k t n i : ℚ) =
      (((t : ℚ) + 1) * (n : ℚ) + (k : ℚ) + 1) / ((n : ℚ) - 1) *
        (((k + 1) * n + t).choose (n - 2) : ℚ) := by
  have hn1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hden : (n : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hq : ((n : ℚ) - 1) * (totalDownStepsMod k t n i : ℚ) =
      (((t : ℚ) + 1) * (n : ℚ) + (k : ℚ) + 1) * (((k + 1) * n + t).choose (n - 2) : ℚ) := by
    rw [← hn1]; exact_mod_cast mul_totalDownStepsMod_upper_eq ht hn hi
  rw [div_mul_eq_mul_div, eq_div_iff hden, mul_comm]; exact hq

/-! ### Multivariate negative-binomial Vandermonde identity and summation remark -/

/-- The finite set of `k`-tuples `a : Fin k → ℕ` whose entries sum to `m`. -/
def tuplesWithSum (k m : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (m + 1)).filter (fun a ↦ ∑ j : Fin k, a j = m)

theorem tuplesWithSum_def (k m : ℕ) :
    tuplesWithSum k m =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.range (m + 1)).filter
        (fun a ↦ ∑ j : Fin k, a j = m) := by rfl

@[simp, grind =]
theorem mem_tuplesWithSum {k m : ℕ} {a : Fin k → ℕ} :
    a ∈ tuplesWithSum k m ↔ ∑ j : Fin k, a j = m := by
  rw [tuplesWithSum_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun hsum ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, hsum⟩⟩
  have hle : a j ≤ ∑ r : Fin k, a r :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

private lemma vandermonde_two (p q m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), (p + r).choose r * (q + (m - r)).choose (m - r) =
      (p + q + 1 + m).choose m := by
  let Z : ℤ⟦X⟧ := PowerSeries.mk (1 : ℕ → ℤ)
  have h := congrArg (PowerSeries.coeff m)
    (show Z ^ (p + 1) * Z ^ (q + 1) = Z ^ ((p + q + 1) + 1) by rw [← pow_add]; congr 1; omega)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_mk_one_pow (p + q + 1) m,
    Finset.sum_congr rfl
      (g := fun r ↦ ((((p + r).choose r * (q + (m - r)).choose (m - r) : ℕ)) : ℤ))
      (fun r _ ↦ by rw [coeff_mk_one_pow p r, coeff_mk_one_pow q (m - r), Nat.cast_mul]),
    ← Nat.cast_sum] at h
  exact Int.ofNat.inj h

private lemma sum_tuplesWithSum_succ {k m : ℕ} (f : (Fin (k + 1) → ℕ) → ℕ) :
    ∑ a ∈ tuplesWithSum (k + 1) m, f a =
      ∑ r ∈ Finset.range (m + 1), ∑ b ∈ tuplesWithSum k (m - r), f (Fin.cons r b) := by
  rw [Finset.sum_sigma' (s := Finset.range (m + 1)) (t := fun r ↦ tuplesWithSum k (m - r))
    (f := fun r b ↦ f (Fin.cons r b))]
  refine Finset.sum_bij (fun a _ ↦ ⟨a 0, fun j : Fin k ↦ a j.succ⟩) ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_tuplesWithSum, Fin.sum_univ_succ] at ha
    rw [Finset.mem_sigma, Finset.mem_range, mem_tuplesWithSum]; dsimp only
    exact ⟨by omega, by omega⟩
  · intro a₁ _ a₂ _ heq
    simp only [Sigma.mk.injEq] at heq
    ext j; exact Fin.cases heq.1 (fun j' ↦ congrFun (eq_of_heq heq.2) j') j
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_range, mem_tuplesWithSum] at hx
    exact ⟨Fin.cons x.1 x.2, by rw [mem_tuplesWithSum, Fin.sum_univ_succ]; simp [hx.2]; omega,
      Sigma.ext (by simp) (heq_of_eq (funext fun j ↦ by simp))⟩
  · intro a _; congr 1; ext j; exact Fin.cases (by simp) (fun j' ↦ by simp) j

/-- Multivariate negative-binomial Vandermonde identity: for `1 ≤ k` and positive parameters
`c : Fin k → ℕ` (`∀ j, 1 ≤ c j`), summing `∏ j, (c j + a j - 1).choose (a j)` over all
`k`-tuples `a` summing to `m` equals `((∑ j, c j) + m - 1).choose m`. -/
theorem vandermonde_choose_sum :
    ∀ {k : ℕ}, 1 ≤ k → ∀ (m : ℕ) (c : Fin k → ℕ), (∀ j, 1 ≤ c j) →
      ∑ a ∈ tuplesWithSum k m, ∏ j : Fin k, (c j + a j - 1).choose (a j) =
        ((∑ j : Fin k, c j) + m - 1).choose m
  | 0, hk, _, _, _ => absurd hk (by omega)
  | 1, _, m, c, _ => by
    have huniq : tuplesWithSum 1 m = {fun _ : Fin 1 ↦ m} := by
      ext a; rw [mem_tuplesWithSum, Fin.sum_univ_one, Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun j ↦ by rw [Fin.eq_zero j]; exact h, fun h ↦ by rw [h]⟩
    rw [huniq, Finset.sum_singleton, Fin.prod_univ_one, Fin.sum_univ_one]
  | k + 2, _, m, c, hc => by
    rw [sum_tuplesWithSum_succ]
    have hpos : 1 ≤ ∑ j : Fin (k + 1), c j.succ := le_trans (hc (Fin.succ 0))
      (Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ c j.succ) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (0 : Fin (k + 1))))
    have hc0 : 1 ≤ c 0 := hc 0
    have hstep : ∀ r ∈ Finset.range (m + 1),
        (∑ b ∈ tuplesWithSum (k + 1) (m - r), ∏ j : Fin (k + 2),
          (c j + (Fin.cons r b : Fin (k + 2) → ℕ) j - 1).choose
            ((Fin.cons r b : Fin (k + 2) → ℕ) j)) =
        (c 0 - 1 + r).choose r *
          (((∑ j : Fin (k + 1), c j.succ) - 1) + (m - r)).choose (m - r) := fun r _ ↦ by
      have hprod : ∀ b : Fin (k + 1) → ℕ,
          (∏ j : Fin (k + 2), (c j + (Fin.cons r b : Fin (k + 2) → ℕ) j - 1).choose
            ((Fin.cons r b : Fin (k + 2) → ℕ) j)) =
          (c 0 - 1 + r).choose r *
            ∏ j : Fin (k + 1), (c j.succ + b j - 1).choose (b j) := fun b ↦ by
        rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        rw [show c 0 + r - 1 = c 0 - 1 + r by omega]
      simp_rw [hprod, ← Finset.mul_sum]
      rw [vandermonde_choose_sum (by omega : 1 ≤ k + 1) (m - r) (fun j ↦ c j.succ)
        (fun j ↦ hc j.succ), show (∑ j : Fin (k + 1), c j.succ) + (m - r) - 1 =
          ((∑ j : Fin (k + 1), c j.succ) - 1) + (m - r) by omega]
    rw [Finset.sum_congr rfl hstep, vandermonde_two]
    have htot : ∑ j : Fin (k + 2), c j = c 0 + ∑ j : Fin (k + 1), c j.succ := Fin.sum_univ_succ c
    rw [show c 0 - 1 + ((∑ j : Fin (k + 1), c j.succ) - 1) + 1 + m =
      (∑ j : Fin (k + 2), c j) + m - 1 by omega]

private lemma choose_shift_succ (n a : ℕ) (ha : 1 ≤ a) :
    a * (n + a).choose a = (n + 1) * (n + a).choose (a - 1) := by
  have h := Nat.choose_succ_right_eq (n + a) (a - 1)
  rw [show a - 1 + 1 = a by omega, show n + a - (a - 1) = n + 1 by omega] at h; linarith

private lemma choose_shift_pred (n a : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    a * (n + a - 1).choose a = n * (n + a - 1).choose (a - 1) := by
  have h := Nat.choose_succ_right_eq (n + a - 1) (a - 1)
  rw [show a - 1 + 1 = a by omega, show n + a - 1 - (a - 1) = n by omega] at h; linarith

private lemma sum_shift_pair {k : ℕ} {i j : Fin k} (hij : i ≠ j) (f g : Fin k → ℕ)
    (hrest : ∀ r, r ≠ i → r ≠ j → f r = g r) :
    ∑ r : Fin k, f r + (g i + g j) = ∑ r : Fin k, g r + (f i + f j) := by
  have hpair : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_sdiff hpair (f := f), ← Finset.sum_sdiff hpair (f := g),
    Finset.sum_pair hij, Finset.sum_pair hij,
    Finset.sum_congr (s₁ := Finset.univ \ {i, j}) rfl (g := g) fun r hr ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hr
      exact hrest r hr.1 hr.2]
  ring

/-- Vandermonde summation remark: multiplying the cleared-denominator refined enumeration formula
by `a i` (for a lower residue `i.val + 1 < k - t`, `2 ≤ n`) and summing over all `k`-tuples
`a ∈ tuplesWithSum k n` evaluates via `vandermonde_choose_sum` to
`n * (n + 1) * (t + 1) * ((k + 1) * n + t).choose (n - 2)`, matching
`n * (n + 1) * totalDownStepsMod k t n i`. -/
theorem sum_mul_mainFormula_lower_eq {k t n : ℕ} (ht : t < k) (hn : 2 ≤ n) {i : Fin k}
    (hi : i.val + 1 < k - t) :
    ∑ a ∈ tuplesWithSum k n,
      a i * (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ k - t ≤ j.val + 1), a j) *
        (∏ r ∈ Finset.univ.filter (fun r : Fin k ↦ k - t ≤ r.val + 1), (n + a r).choose (a r)) *
        (∏ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.val + 1 < k - t),
          (n + a r - 1).choose (a r)) =
      n * (n + 1) * totalDownStepsMod k t n i := by
  rw [totalDownStepsMod_lower_eq ht hn hi]
  set U := Finset.univ.filter (fun r : Fin k ↦ k - t ≤ r.val + 1)
  set L := Finset.univ.filter (fun r : Fin k ↦ r.val + 1 < k - t)
  have hdisj : Disjoint U L := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : U ∪ L = Finset.univ := by
    ext r
    simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hiL : i ∈ L := by simp [L, hi]
  have hiU : i ∉ U := fun h ↦ Finset.disjoint_left.mp hdisj h hiL
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hfixed : ∀ j ∈ U,
      (∑ a ∈ tuplesWithSum k n,
        a i * a j * (∏ r ∈ U, (n + a r).choose (a r)) *
          (∏ r ∈ L, (n + a r - 1).choose (a r))) =
      n * (n + 1) * ((k + 1) * n + t).choose (n - 2) := fun j hjU ↦ by
    have hij : i ≠ j := fun h ↦ hiU (h ▸ hjU)
    let Spos := (tuplesWithSum k n).filter (fun a ↦ 1 ≤ a i ∧ 1 ≤ a j)
    let c : Fin k → ℕ := fun r ↦
      if r = j then n + 2 else if r ∈ U then n + 1 else if r = i then n + 1 else n
    have hfilt : (∑ a ∈ tuplesWithSum k n, a i * a j * (∏ r ∈ U, (n + a r).choose (a r)) *
        (∏ r ∈ L, (n + a r - 1).choose (a r))) =
        ∑ a ∈ Spos, a i * a j * (∏ r ∈ U, (n + a r).choose (a r)) *
          (∏ r ∈ L, (n + a r - 1).choose (a r)) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot ↦ ?_).symm
      simp only [Finset.mem_filter, ha, true_and, not_and_or, not_le] at hnot
      rcases hnot with h0 | h0
      · simp [show a i = 0 by omega]
      · simp [show a j = 0 by omega]
    have hbij : (∑ a ∈ Spos, a i * a j * (∏ r ∈ U, (n + a r).choose (a r)) *
        (∏ r ∈ L, (n + a r - 1).choose (a r))) =
        ∑ b ∈ tuplesWithSum k (n - 2),
          n * (n + 1) * ∏ r : Fin k, (c r + b r - 1).choose (b r) := by
      refine Finset.sum_bij (fun a _ r ↦ if r = i ∨ r = j then a r - 1 else a r) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Spos, Finset.mem_filter, mem_tuplesWithSum] at ha
        rw [mem_tuplesWithSum]
        have hs := sum_shift_pair hij (fun r ↦ if r = i ∨ r = j then a r - 1 else a r) a
          (fun r h1 h2 ↦ by simp [h1, h2])
        simp only [true_or, or_true, ↓reduceIte] at hs; omega
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Spos, Finset.mem_filter] at ha₁ ha₂
        ext r; have hr := congrFun heq r
        split_ifs at hr with h
        · rcases h with rfl | rfl <;> omega
        · exact hr
      · intro b hb
        rw [mem_tuplesWithSum] at hb
        let a : Fin k → ℕ := fun r ↦ if r = i ∨ r = j then b r + 1 else b r
        refine ⟨a, ?_, by ext r; dsimp [a]; split_ifs <;> omega⟩
        simp only [Spos, Finset.mem_filter, mem_tuplesWithSum]
        refine ⟨?_, by simp [a], by simp [a]⟩
        have hs := sum_shift_pair hij a b (fun r h1 h2 ↦ by simp [a, h1, h2])
        rw [show a i = b i + 1 by simp [a], show a j = b j + 1 by simp [a]] at hs; omega
      · intro a ha
        simp only [Spos, Finset.mem_filter] at ha
        obtain ⟨_, hai, haj⟩ := ha
        let b : Fin k → ℕ := fun r ↦ if r = i ∨ r = j then a r - 1 else a r
        have htermU : a j * (n + a j).choose (a j) = (n + 1) * (c j + b j - 1).choose (b j) := by
          rw [choose_shift_succ n (a j) haj]; congr 1
          simp only [c, b, ↓reduceIte, or_true]; congr 1; omega
        have htermL : a i * (n + a i - 1).choose (a i) = n * (c i + b i - 1).choose (b i) := by
          rw [choose_shift_pred n (a i) (by omega) hai]; congr 1
          simp only [c, b, hij, hiU, ↓reduceIte, true_or]; congr 1; omega
        have hrestU : (∏ r ∈ U.erase j, (n + a r).choose (a r)) =
            ∏ r ∈ U.erase j, (c r + b r - 1).choose (b r) :=
          Finset.prod_congr rfl fun r hr ↦ by
            have hrj := Finset.ne_of_mem_erase hr; have hrU := Finset.mem_of_mem_erase hr
            simp [c, b, hrj, hrU, show r ≠ i from fun h ↦ hiU (h ▸ hrU)]
        have hrestL : (∏ r ∈ L.erase i, (n + a r - 1).choose (a r)) =
            ∏ r ∈ L.erase i, (c r + b r - 1).choose (b r) :=
          Finset.prod_congr rfl fun r hr ↦ by
            have hri := Finset.ne_of_mem_erase hr
            have hrU : r ∉ U := fun h ↦ Finset.disjoint_left.mp hdisj h (Finset.mem_of_mem_erase hr)
            simp [c, b, show r ≠ j from fun h ↦ hrU (h ▸ hjU), hrU, hri]
        change a i * a j * (∏ r ∈ U, (n + a r).choose (a r)) *
            (∏ r ∈ L, (n + a r - 1).choose (a r)) =
          n * (n + 1) * ∏ r : Fin k, (c r + b r - 1).choose (b r)
        rw [← Finset.mul_prod_erase U _ hjU, ← Finset.mul_prod_erase L _ hiL, ← hunion,
          Finset.prod_union hdisj, ← Finset.mul_prod_erase U _ hjU,
          ← Finset.mul_prod_erase L _ hiL, ← hrestU, ← hrestL]
        calc
          a i * a j * ((n + a j).choose (a j) * ∏ r ∈ U.erase j, (n + a r).choose (a r)) *
              ((n + a i - 1).choose (a i) * ∏ r ∈ L.erase i, (n + a r - 1).choose (a r))
            = (a i * (n + a i - 1).choose (a i)) * (a j * (n + a j).choose (a j)) *
              ((∏ r ∈ U.erase j, (n + a r).choose (a r)) *
                (∏ r ∈ L.erase i, (n + a r - 1).choose (a r))) := by ring
          _ = _ := by rw [htermL, htermU]; ring
    rw [hfilt, hbij, ← Finset.mul_sum, vandermonde_choose_sum (by omega : 1 ≤ k) (n - 2) c
      (fun r ↦ by dsimp [c]; split_ifs <;> omega)]
    congr 1
    have hsum_c : (∑ r : Fin k, c r) = k * n + t + 3 := by
      rw [← hunion, Finset.sum_union hdisj, ← Finset.add_sum_erase U _ hjU,
        ← Finset.add_sum_erase L _ hiL,
        Finset.sum_congr (s₁ := U.erase j) rfl (g := fun _ ↦ n + 1) (fun r hr ↦ by
          simp [c, Finset.ne_of_mem_erase hr, Finset.mem_of_mem_erase hr]),
        Finset.sum_congr (s₁ := L.erase i) rfl (g := fun _ ↦ n) (fun r hr ↦ by
          have hrU : r ∉ U := fun h ↦ Finset.disjoint_left.mp hdisj h (Finset.mem_of_mem_erase hr)
          simp [c, show r ≠ j from fun h ↦ hrU (h ▸ hjU), hrU, Finset.ne_of_mem_erase hr]),
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        Finset.card_erase_of_mem hjU, Finset.card_erase_of_mem hiL,
        card_upperIndices ht, card_lowerIndices ht, Nat.add_sub_cancel,
        show c j = n + 2 by simp [c], show c i = n + 1 by simp [c, hij, hiU]]
      exact_mod_cast (show ((n + 2 + t * (n + 1) + (n + 1 + (k - t - 1 - 1) * n) : ℕ) : ℤ) =
          ((k * n + t + 3 : ℕ) : ℤ) by
        push_cast; rw [show ((k - t - 1 - 1 : ℕ) : ℤ) = (k : ℤ) - (t : ℤ) - 2 by omega]; ring)
    rw [hsum_c, show k * n + t + 3 + (n - 2) - 1 = (k + 1) * n + t by rw [Nat.succ_mul]; omega]
  rw [Finset.sum_congr rfl hfixed, Finset.sum_const, smul_eq_mul, card_upperIndices ht]; ring

/-! ### Average number of down-steps at height $i$ modulo $k$ -/

/-- Average number of down-steps `(1, -k)` at endpoint height `i.val + 1` modulo `k` among all
$k_t$-Dyck paths of length `(k + 1) * n`. -/
def avgDownStepsMod (k t n : ℕ) (i : Fin k) : ℚ :=
  (totalDownStepsMod k t n i : ℚ) / (Fintype.card (GenDyckPath k t n) : ℚ)

theorem avgDownStepsMod_def (k t n : ℕ) (i : Fin k) :
    avgDownStepsMod k t n i =
      (totalDownStepsMod k t n i : ℚ) / (Fintype.card (GenDyckPath k t n) : ℚ) := by rfl

private lemma card_mul_ratio_eq {k t n : ℕ} (ht : t < k) (hn : 2 ≤ n) :
    (n : ℚ) * ((n : ℚ) - 1) * (Fintype.card (GenDyckPath k t n) : ℚ) =
      ((t : ℚ) + 1) * ((k : ℚ) * (n : ℚ) + (t : ℚ) + 2) *
        (((k + 1) * n + t).choose (n - 2) : ℚ) := by
  have h1 : (n : ℚ) * (Fintype.card (GenDyckPath k t n) : ℚ) =
      ((t : ℚ) + 1) * (((k + 1) * n + t).choose (n - 1) : ℚ) := by
    exact_mod_cast mul_card_genDyckPath_eq_choose_pred ht (by omega : 1 ≤ n)
  have hchoose := Nat.choose_succ_right_eq ((k + 1) * n + t) (n - 2)
  rw [show n - 2 + 1 = n - 1 by omega,
    show (k + 1) * n + t - (n - 2) = k * n + t + 2 by rw [Nat.succ_mul]; omega] at hchoose
  have h2 : (((k + 1) * n + t).choose (n - 1) : ℚ) * ((n : ℚ) - 1) =
      (((k + 1) * n + t).choose (n - 2) : ℚ) * ((k : ℚ) * (n : ℚ) + (t : ℚ) + 2) := by
    rw [← show ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
    exact_mod_cast hchoose
  linear_combination ((n : ℚ) - 1) * h1 + ((t : ℚ) + 1) * h2

/-- Average number of down-steps at an upper residue height `k - t ≤ i.val + 1` for all `n : ℕ`
and `t < k`. -/
theorem avgDownStepsMod_upper_eq {k t : ℕ} (ht : t < k) (n : ℕ) {i : Fin k}
    (hi : k - t ≤ i.val + 1) :
    avgDownStepsMod k t n i =
      ((n : ℚ) * (((t : ℚ) + 1) * (n : ℚ) + (k : ℚ) + 1)) /
        (((k : ℚ) * (n : ℚ) + (t : ℚ) + 2) * ((t : ℚ) + 1)) := by
  rw [avgDownStepsMod_def]
  match n with
  | 0 => simp
  | 1 =>
    rw [totalDownStepsMod_one ht i, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      card_genDyckPath_one ht]
    push_cast; field_simp; ring
  | m + 2 =>
    set n := m + 2
    have hn : 2 ≤ n := by omega
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (ne_of_gt (card_genDyckPath_pos ht n)))
      (by positivity)]
    refine mul_left_cancel₀ (a := (n : ℚ) - 1) (by
      have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      linarith) ?_
    have htot : ((n : ℚ) - 1) * (totalDownStepsMod k t n i : ℚ) =
        (((t : ℚ) + 1) * (n : ℚ) + (k : ℚ) + 1) * (((k + 1) * n + t).choose (n - 2) : ℚ) := by
      rw [← show ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
      exact_mod_cast mul_totalDownStepsMod_upper_eq ht hn hi
    linear_combination (((k : ℚ) * (n : ℚ) + (t : ℚ) + 2) * ((t : ℚ) + 1)) * htot -
      (((t : ℚ) + 1) * (n : ℚ) + (k : ℚ) + 1) * card_mul_ratio_eq ht hn

/-- Average number of down-steps at a lower residue height `i.val + 1 < k - t` for all `n : ℕ`
and `t < k`. -/
theorem avgDownStepsMod_lower_eq {k t : ℕ} (ht : t < k) (n : ℕ) {i : Fin k}
    (hi : i.val + 1 < k - t) :
    avgDownStepsMod k t n i =
      ((n : ℚ) * ((n : ℚ) - 1)) / ((k : ℚ) * (n : ℚ) + (t : ℚ) + 2) := by
  rw [avgDownStepsMod_def]
  match n with
  | 0 => simp
  | 1 =>
    rw [totalDownStepsMod_one ht i, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hi))]; simp
  | m + 2 =>
    set n := m + 2
    have hn : 2 ≤ n := by omega
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (ne_of_gt (card_genDyckPath_pos ht n)))
      (by positivity)]
    have htot : (totalDownStepsMod k t n i : ℚ) =
        ((t : ℚ) + 1) * (((k + 1) * n + t).choose (n - 2) : ℚ) := by
      exact_mod_cast totalDownStepsMod_lower_eq ht hn hi
    linear_combination ((k : ℚ) * (n : ℚ) + (t : ℚ) + 2) * htot - card_mul_ratio_eq ht hn

end Papers.arxiv_2204_14023
