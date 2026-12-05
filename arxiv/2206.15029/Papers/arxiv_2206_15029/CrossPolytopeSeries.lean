module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praise Adeyemo, Balazs Szendroi, "Refined
   Ehrhart series and bigraded rings", arXiv:2206.15029, https://arxiv.org/abs/2206.15029.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2206_15029.RefinedEhrhart

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cross-Polytope $\Xi_d$: Classical and Refined Ehrhart Series

Classical Ehrhart polynomial and series (`Example 1.2`, `Example 1.6`), interior lattice point
characterization, and Chapoton's refined Ehrhart series (`Proposition 2.2`, `\label{eq:crosspol}`)
for the $d$-dimensional cross-polytope $\Xi_d$ from Adeyemo and Szendrői, *Refined Ehrhart series
and bigraded rings* (`arXiv:2206.15029v1`), formalized under standard Lean axioms.

## Main declarations

- Refined Ehrhart series of $\Xi_d$ (`Proposition 2.2`, Eq. (2.2)):
  - `Papers.arxiv_2206_15029.one_sub_mul_prod_mul_refinedEhrhartSeries_crossPolytope`,
    `Papers.arxiv_2206_15029.prod_mul_refinedEhrhartSeries_crossPolytope`,
    `Papers.arxiv_2206_15029.map_refinedEhrhartSeries_crossPolytope_of_pos`,
    `Papers.arxiv_2206_15029.coe_map_refinedEhrhartSeries_crossPolytope`,
    `Papers.arxiv_2206_15029.one_sub_mul_refinedEhrhartSeries_crossPolytope_single_last`,
    `Papers.arxiv_2206_15029.map_refinedEhrhartSeries_crossPolytope_single_last`,
    `Papers.arxiv_2206_15029.refinedEhrhartSeries_crossPolytope_cancel_of_zeros`,
    `Papers.arxiv_2206_15029.map_refinedEhrhartSeries_crossPolytope_cancel_of_zeros`,
    `Papers.arxiv_2206_15029.erratum_crossPolytope_cancel_zero_one_one`,
    `Papers.arxiv_2206_15029.map_erratum_crossPolytope_cancel_zero_one_one`,
    `Papers.arxiv_2206_15029.refinedEhrhartSeries_crossPolytope_dim_one`.
- Classical Ehrhart theory of $\Xi_d$ (`Example 1.2`, `Example 1.6`):
  - `Papers.arxiv_2206_15029.one_sub_X_pow_mul_ehrhartSeries_crossPolytope`,
    `Papers.arxiv_2206_15029.ehrhartSeries_crossPolytope_eq_mul_inv`,
    `Papers.arxiv_2206_15029.ehrhartSeries_crossPolytope_eq_one_sub_sq_mul_inv`,
    `Papers.arxiv_2206_15029.coe_ehrhartSeries_crossPolytope_div`,
    `Papers.arxiv_2206_15029.coe_ehrhartSeries_crossPolytope_div_one_sub_sq`.
  - `Papers.arxiv_2206_15029.ehrCount_crossPolytope`,
    `Papers.arxiv_2206_15029.crossEhrhartPoly`,
    `Papers.arxiv_2206_15029.eval_crossEhrhartPoly`,
    `Papers.arxiv_2206_15029.natDegree_crossEhrhartPoly`,
    `Papers.arxiv_2206_15029.affineDim_crossPolytope`,
    `Papers.arxiv_2206_15029.interior_latticePoints_crossPolytope`,
    `Papers.arxiv_2206_15029.hasEhrhartRationalSeries_crossPolytope`,
    `Papers.arxiv_2206_15029.hStarPoly_crossPolytope`.

## Source correspondence

- `main.tex` (`arXiv:2206.15029v1`):
  - §1.1, Example 1.2 (`\label{ex_cross}`, `\label{eq_cross_E}`, lines 127–135):
    `ehrCount_crossPolytope`, `crossEhrhartPoly`, `eval_crossEhrhartPoly`,
    `one_sub_X_pow_mul_ehrhartSeries_crossPolytope`, `ehrhartSeries_crossPolytope_eq_mul_inv`,
    `coe_ehrhartSeries_crossPolytope_div`, `hasEhrhartRationalSeries_crossPolytope`,
    `hStarPoly_crossPolytope`.
  - §1.2, Example 1.6 (lines 218–236): `interior_latticePoints_crossPolytope`,
    `ehrhartSeries_crossPolytope_eq_one_sub_sq_mul_inv`,
    `coe_ehrhartSeries_crossPolytope_div_one_sub_sq`.
  - §2.3 (lines 291–305, Proposition 2.2 `\label{prop:cross}`, `\label{eq:crosspol}`):
    `one_sub_mul_prod_mul_refinedEhrhartSeries_crossPolytope`,
    `prod_mul_refinedEhrhartSeries_crossPolytope`,
    `map_refinedEhrhartSeries_crossPolytope_of_pos`,
    `coe_map_refinedEhrhartSeries_crossPolytope`,
    `one_sub_mul_refinedEhrhartSeries_crossPolytope_single_last`,
    `map_refinedEhrhartSeries_crossPolytope_single_last`,
    `refinedEhrhartSeries_crossPolytope_cancel_of_zeros`,
    `map_refinedEhrhartSeries_crossPolytope_cancel_of_zeros`,
    `erratum_crossPolytope_cancel_zero_one_one`,
    `map_erratum_crossPolytope_cancel_zero_one_one`,
    `refinedEhrhartSeries_crossPolytope_dim_one`.
-/

@[expose] public section

open scoped Pointwise Polynomial PowerSeries LaurentPolynomial LaurentSeries

namespace Papers.arxiv_2206_15029

/-! ### 1. Refined Ehrhart Series and Classical Ehrhart Theory of $\Xi_d$ -/

section CrossRefinedAndClassical

private noncomputable def crossFactorSeries (m : ℤ) : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun k : ℕ ↦
    if k = 0 then 1 else LaurentPolynomial.T ((k : ℤ) * m) + LaurentPolynomial.T (-((k : ℤ) * m))

private lemma one_sub_mul_one_sub_mul_crossFactorSeries (m : ℤ) :
    (1 - PowerSeries.C (LaurentPolynomial.T m) * PowerSeries.X) *
        (1 - PowerSeries.C (LaurentPolynomial.T (-m)) * PowerSeries.X) *
        crossFactorSeries m =
      1 - PowerSeries.X ^ 2 := by
  have h1 : ((1 : PowerSeries (LaurentPolynomial ℤ)) -
        PowerSeries.C (LaurentPolynomial.T m) * PowerSeries.X) *
      ((1 : PowerSeries (LaurentPolynomial ℤ)) -
        PowerSeries.C (LaurentPolynomial.T (-m)) * PowerSeries.X) =
      (1 : PowerSeries (LaurentPolynomial ℤ)) -
        PowerSeries.C (LaurentPolynomial.T m + LaurentPolynomial.T (-m)) * PowerSeries.X +
        PowerSeries.X ^ 2 := by
    have hT : LaurentPolynomial.T m * LaurentPolynomial.T (-m) = (1 : LaurentPolynomial ℤ) := by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    have hCT : PowerSeries.C (LaurentPolynomial.T m) *
        PowerSeries.C (LaurentPolynomial.T (-m)) = (1 : PowerSeries (LaurentPolynomial ℤ)) := by
      rw [← map_mul, hT, map_one]
    calc
      ((1 : PowerSeries (LaurentPolynomial ℤ)) -
          PowerSeries.C (LaurentPolynomial.T m) * PowerSeries.X) *
        ((1 : PowerSeries (LaurentPolynomial ℤ)) -
          PowerSeries.C (LaurentPolynomial.T (-m)) * PowerSeries.X)
        = 1 - (PowerSeries.C (LaurentPolynomial.T m) +
              PowerSeries.C (LaurentPolynomial.T (-m))) * PowerSeries.X +
            (PowerSeries.C (LaurentPolynomial.T m) *
              PowerSeries.C (LaurentPolynomial.T (-m))) * PowerSeries.X ^ 2 := by ring
      _ = 1 - PowerSeries.C (LaurentPolynomial.T m + LaurentPolynomial.T (-m)) * PowerSeries.X +
            PowerSeries.X ^ 2 := by rw [← map_add, hCT, one_mul]
  rw [h1]
  apply PowerSeries.ext
  intro n
  rw [add_mul, sub_mul, one_mul, map_add, map_sub, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow]
  rcases n with _ | (_ | n)
  · simp [crossFactorSeries, mul_assoc]
  · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    have hcoeff1 : (PowerSeries.X ^ 2 * crossFactorSeries m).coeff 1 = 0 := by
      simpa using PowerSeries.coeff_X_pow_mul' (crossFactorSeries m) 2 1
    rw [hcoeff1]
    simp [crossFactorSeries]
  · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    have hcoeff2 : (PowerSeries.X ^ 2 * crossFactorSeries m).coeff (n + 1 + 1) =
        (crossFactorSeries m).coeff n := by
      have h2 := PowerSeries.coeff_X_pow_mul (crossFactorSeries m) 2 n
      rwa [show n + 1 + 1 = n + 2 by omega]
    rw [hcoeff2]
    simp only [crossFactorSeries, PowerSeries.coeff_mk]
    rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.succ_ne_zero n),
      ite_eq_right (by omega : ¬ n + 1 + 1 = 0)]
    rcases n with _ | n
    · have hTmul : (LaurentPolynomial.T m : LaurentPolynomial ℤ) *
          LaurentPolynomial.T (-m) = 1 := by
        rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
      have hT2p : (LaurentPolynomial.T (2 * m) : LaurentPolynomial ℤ) =
          (LaurentPolynomial.T m : LaurentPolynomial ℤ) ^ 2 := by
        rw [sq, ← LaurentPolynomial.T_add, two_mul]
      have hT2n : (LaurentPolynomial.T (-(2 * m)) : LaurentPolynomial ℤ) =
          (LaurentPolynomial.T (-m) : LaurentPolynomial ℤ) ^ 2 := by
        rw [sq, ← LaurentPolynomial.T_add]; congr 1; ring
      simp only [↓reduceIte]
      rw [show ((0 + 1 + 1 : ℕ) : ℤ) * m = 2 * m by norm_num,
        show ((0 + 1 : ℕ) : ℤ) * m = m by norm_num,
        show (0 : LaurentPolynomial ℤ) - 1 = -1 by ring, hT2p, hT2n]
      linear_combination -2 * hTmul
    · rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (by omega : ¬ n + 1 + 2 = 2)]
      have he1 : ((n + 1 + 2 : ℕ) : ℤ) * m = m + ((n + 2 : ℕ) : ℤ) * m := by
        push_cast; ring
      have he2 : -(((n + 1 + 2 : ℕ) : ℤ) * m) = -m + -(((n + 2 : ℕ) : ℤ) * m) := by
        push_cast; ring
      have he3 : m + -(((n + 2 : ℕ) : ℤ) * m) = -(((n + 1 : ℕ) : ℤ) * m) := by
        push_cast; ring
      have he4 : -m + ((n + 2 : ℕ) : ℤ) * m = ((n + 1 : ℕ) : ℤ) * m := by
        push_cast; ring
      have hmul_T :
          ((LaurentPolynomial.T m : LaurentPolynomial ℤ) + LaurentPolynomial.T (-m)) *
            (LaurentPolynomial.T (((n + 2 : ℕ) : ℤ) * m) +
              LaurentPolynomial.T (-(((n + 2 : ℕ) : ℤ) * m))) =
            (LaurentPolynomial.T (((n + 1 + 2 : ℕ) : ℤ) * m) +
              LaurentPolynomial.T (-(((n + 1 + 2 : ℕ) : ℤ) * m))) +
            (LaurentPolynomial.T (((n + 1 : ℕ) : ℤ) * m) +
              LaurentPolynomial.T (-(((n + 1 : ℕ) : ℤ) * m))) := by
        rw [mul_add, add_mul, add_mul]
        simp only [← LaurentPolynomial.T_add]
        rw [he2, he1, he3, he4]
        ring
      rw [hmul_T]
      ring

private lemma refinedEhrhartSeries_crossPolytope_succ (d : ℕ) (a : Fin (d + 1) → ℤ) :
    refinedEhrhartSeries (crossPolytope (d + 1)) a =
      crossFactorSeries (a 0) * refinedEhrhartSeries (crossPolytope d) (Fin.tail a) := by
  classical
  apply PowerSeries.ext
  intro r
  rw [coeff_refinedEhrhartSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k (crossFactorSeries (a 0)) *
        PowerSeries.coeff l (refinedEhrhartSeries (crossPolytope d) (Fin.tail a)))]
  have hf_succ : (LatticePolytope.latticeSet (crossPolytope (d + 1)) r).Finite :=
    LatticePolytope.finite_latticeSet_of_isBounded (isBounded_crossPolytope (d + 1)) r
  have hf_d : ∀ k : ℕ, (LatticePolytope.latticeSet (crossPolytope d) (r - k)).Finite :=
    fun k ↦ LatticePolytope.finite_latticeSet_of_isBounded (isBounded_crossPolytope d) (r - k)
  rw [sliceLaurentPoly_eq_sum_of_finite hf_succ]
  have hsplit :
      (∑ v ∈ hf_succ.toFinset, (LaurentPolynomial.T (intDot v a) : LaurentPolynomial ℤ)) =
        (∑ w ∈ (hf_d 0).toFinset,
            (LaurentPolynomial.T (intDot w (Fin.tail a)) : LaurentPolynomial ℤ)) +
          ∑ k ∈ Finset.range r,
            ∑ w ∈ (hf_d (k + 1)).toFinset,
              ((LaurentPolynomial.T (((k + 1 : ℕ) : ℤ) * a 0) +
                  LaurentPolynomial.T (-(((k + 1 : ℕ) : ℤ) * a 0))) *
                LaurentPolynomial.T (intDot w (Fin.tail a))) := by
    let hf_0 := hf_succ.toFinset.filter (fun v : Fin (d + 1) → ℤ ↦ v 0 = 0)
    let hf_pos := hf_succ.toFinset.filter (fun v : Fin (d + 1) → ℤ ↦ 0 < v 0)
    let hf_neg := hf_succ.toFinset.filter (fun v : Fin (d + 1) → ℤ ↦ v 0 < 0)
    rw [← Finset.sum_filter_add_sum_filter_not hf_succ.toFinset
        (fun v : Fin (d + 1) → ℤ ↦ v 0 = 0)
        (fun v : Fin (d + 1) → ℤ ↦ (LaurentPolynomial.T (intDot v a) : LaurentPolynomial ℤ))]
    have hnot0 : hf_succ.toFinset.filter (fun v : Fin (d + 1) → ℤ ↦ ¬ v 0 = 0) =
        hf_pos ∪ hf_neg := by
      ext v
      simp only [hf_pos, hf_neg, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun ⟨hm, hne⟩ ↦ (lt_or_gt_of_ne hne).elim (fun hlt ↦ Or.inr ⟨hm, hlt⟩)
        (fun hgt ↦ Or.inl ⟨hm, hgt⟩),
        fun h ↦ h.elim (fun ⟨hm, hgt⟩ ↦ ⟨hm, hgt.ne'⟩) (fun ⟨hm, hlt⟩ ↦ ⟨hm, hlt.ne⟩)⟩
    have hdisj : Disjoint hf_pos hf_neg :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (lt_asymm h1 h2).elim
    rw [hnot0, Finset.sum_union hdisj]
    have h0eq :
        (∑ v ∈ hf_0, (LaurentPolynomial.T (intDot v a) : LaurentPolynomial ℤ)) =
          ∑ w ∈ (hf_d 0).toFinset,
            (LaurentPolynomial.T (intDot w (Fin.tail a)) : LaurentPolynomial ℤ) := by
      refine Finset.sum_bij'
        (fun (v : Fin (d + 1) → ℤ) _ ↦ Fin.tail v)
        (fun (w : Fin d → ℤ) _ ↦ Fin.cons 0 w)
        (fun v hv ↦ by
          simp only [hf_0, Finset.mem_filter, Set.Finite.mem_toFinset,
            mem_latticeSet_crossPolytope_iff_natAbs] at hv ⊢
          have hv_sum := hv.1
          rw [Fin.sum_univ_succ, hv.2, Int.natAbs_zero, zero_add] at hv_sum
          exact hv_sum)
        (fun w hw ↦ by
          simp only [hf_0, Finset.mem_filter, Set.Finite.mem_toFinset,
            mem_latticeSet_crossPolytope_iff_natAbs] at hw ⊢
          refine ⟨?_, rfl⟩
          rw [Fin.sum_univ_succ, Fin.cons_zero, Int.natAbs_zero, zero_add]
          exact hw)
        (fun v hv ↦ by
          simp only [hf_0, Finset.mem_filter] at hv
          funext j
          refine Fin.cases ?_ (fun _ ↦ rfl) j
          exact hv.2.symm)
        (fun _ _ ↦ funext fun _ ↦ rfl)
        (fun v hv ↦ by
          simp only [hf_0, Finset.mem_filter] at hv
          rw [intDot_def, Fin.sum_univ_succ, hv.2, zero_mul, zero_add]
          rfl)
    have hposeq :
        (∑ v ∈ hf_pos, (LaurentPolynomial.T (intDot v a) : LaurentPolynomial ℤ)) =
          ∑ k ∈ Finset.range r,
            ∑ w ∈ (hf_d (k + 1)).toFinset,
              (LaurentPolynomial.T (((k + 1 : ℕ) : ℤ) * a 0 + intDot w (Fin.tail a)) :
                LaurentPolynomial ℤ) := by
      have hS := Finset.sum_sigma (Finset.range r) (fun k ↦ (hf_d (k + 1)).toFinset)
        (fun p ↦ (LaurentPolynomial.T (((p.1 + 1 : ℕ) : ℤ) * a 0 + intDot p.2 (Fin.tail a)) :
          LaurentPolynomial ℤ))
      rw [← hS]
      refine Finset.sum_bij'
        (fun (v : Fin (d + 1) → ℤ) _ ↦
          (⟨(v 0).natAbs - 1, Fin.tail v⟩ : Σ _ : ℕ, Fin d → ℤ))
        (fun (p : Σ _ : ℕ, Fin d → ℤ) _ ↦ Fin.cons ((p.1 + 1 : ℕ) : ℤ) p.2)
        (fun v hv ↦ by
          simp only [hf_pos, Finset.mem_filter, Set.Finite.mem_toFinset,
            mem_latticeSet_crossPolytope_iff_natAbs] at hv
          have hle : (v 0).natAbs ≤ r :=
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)).trans hv.1
          have hpos0 : 1 ≤ (v 0).natAbs := by omega
          have hsum_succ := hv.1
          rw [Fin.sum_univ_succ] at hsum_succ
          rw [Finset.mem_sigma, Finset.mem_range, Set.Finite.mem_toFinset,
            mem_latticeSet_crossPolytope_iff_natAbs]
          refine ⟨by dsimp only; omega, ?_⟩
          change ∑ i : Fin d, (v i.succ).natAbs ≤ r - ((v 0).natAbs - 1 + 1)
          rw [Nat.sub_add_cancel hpos0]
          omega)
        (fun p hp ↦ by
          rw [Finset.mem_sigma, Finset.mem_range, Set.Finite.mem_toFinset,
            mem_latticeSet_crossPolytope_iff_natAbs] at hp
          simp only [hf_pos, Finset.mem_filter, Set.Finite.mem_toFinset,
            mem_latticeSet_crossPolytope_iff_natAbs]
          refine ⟨?_, by simp⟩
          rw [Fin.sum_univ_succ, Fin.cons_zero, Int.natAbs_natCast]
          simp only [Fin.cons_succ]
          omega)
        (fun v hv ↦ by
          simp only [hf_pos, Finset.mem_filter] at hv
          funext j
          refine Fin.cases ?_ (fun _ ↦ rfl) j
          change (((v 0).natAbs - 1 + 1 : ℕ) : ℤ) = v 0
          omega)
        (fun p _ ↦ by
          rcases p with ⟨k, w⟩
          ext : 1
          · change ((k + 1 : ℕ) : ℤ).natAbs - 1 = k
            omega
          · exact heq_of_eq (funext fun _ ↦ rfl))
        (fun v hv ↦ by
          simp only [hf_pos, Finset.mem_filter] at hv
          have hv0 : (((v 0).natAbs - 1 + 1 : ℕ) : ℤ) = v 0 := by omega
          rw [intDot_def, Fin.sum_univ_succ]
          change LaurentPolynomial.T (v 0 * a 0 + ∑ i : Fin d, v i.succ * a i.succ) =
            LaurentPolynomial.T ((((v 0).natAbs - 1 + 1 : ℕ) : ℤ) * a 0 +
              intDot (Fin.tail v) (Fin.tail a))
          rw [hv0]
          rfl)
    have hnegeq :
        (∑ v ∈ hf_neg, (LaurentPolynomial.T (intDot v a) : LaurentPolynomial ℤ)) =
          ∑ k ∈ Finset.range r,
            ∑ w ∈ (hf_d (k + 1)).toFinset,
              (LaurentPolynomial.T (-(((k + 1 : ℕ) : ℤ) * a 0) + intDot w (Fin.tail a)) :
                LaurentPolynomial ℤ) := by
      have hS := Finset.sum_sigma (Finset.range r) (fun k ↦ (hf_d (k + 1)).toFinset)
        (fun p ↦ (LaurentPolynomial.T (-(((p.1 + 1 : ℕ) : ℤ) * a 0) + intDot p.2 (Fin.tail a)) :
          LaurentPolynomial ℤ))
      rw [← hS]
      refine Finset.sum_bij'
        (fun (v : Fin (d + 1) → ℤ) _ ↦
          (⟨(v 0).natAbs - 1, Fin.tail v⟩ : Σ _ : ℕ, Fin d → ℤ))
        (fun (p : Σ _ : ℕ, Fin d → ℤ) _ ↦ Fin.cons (-((p.1 + 1 : ℕ) : ℤ)) p.2)
        (fun v hv ↦ by
          simp only [hf_neg, Finset.mem_filter, Set.Finite.mem_toFinset,
            mem_latticeSet_crossPolytope_iff_natAbs] at hv
          have hle : (v 0).natAbs ≤ r :=
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)).trans hv.1
          have hpos0 : 1 ≤ (v 0).natAbs := by omega
          have hsum_succ := hv.1
          rw [Fin.sum_univ_succ] at hsum_succ
          rw [Finset.mem_sigma, Finset.mem_range, Set.Finite.mem_toFinset,
            mem_latticeSet_crossPolytope_iff_natAbs]
          refine ⟨by dsimp only; omega, ?_⟩
          change ∑ i : Fin d, (v i.succ).natAbs ≤ r - ((v 0).natAbs - 1 + 1)
          rw [Nat.sub_add_cancel hpos0]
          omega)
        (fun p hp ↦ by
          rw [Finset.mem_sigma, Finset.mem_range, Set.Finite.mem_toFinset,
            mem_latticeSet_crossPolytope_iff_natAbs] at hp
          simp only [hf_neg, Finset.mem_filter, Set.Finite.mem_toFinset,
            mem_latticeSet_crossPolytope_iff_natAbs]
          refine ⟨?_, by simp; omega⟩
          rw [Fin.sum_univ_succ, Fin.cons_zero, Int.natAbs_neg, Int.natAbs_natCast]
          simp only [Fin.cons_succ]
          omega)
        (fun v hv ↦ by
          simp only [hf_neg, Finset.mem_filter] at hv
          funext j
          refine Fin.cases ?_ (fun _ ↦ rfl) j
          change -(((v 0).natAbs - 1 + 1 : ℕ) : ℤ) = v 0
          omega)
        (fun p _ ↦ by
          rcases p with ⟨k, w⟩
          ext : 1
          · change (-((k + 1 : ℕ) : ℤ)).natAbs - 1 = k
            omega
          · exact heq_of_eq (funext fun _ ↦ rfl))
        (fun v hv ↦ by
          simp only [hf_neg, Finset.mem_filter] at hv
          have hv0 : -(((v 0).natAbs - 1 + 1 : ℕ) : ℤ) = v 0 := by omega
          rw [intDot_def, Fin.sum_univ_succ]
          change LaurentPolynomial.T (v 0 * a 0 + ∑ i : Fin d, v i.succ * a i.succ) =
            LaurentPolynomial.T (-((((v 0).natAbs - 1 + 1 : ℕ) : ℤ) * a 0) +
              intDot (Fin.tail v) (Fin.tail a))
          rw [← neg_mul, hv0]
          rfl)
    rw [h0eq, hposeq, hnegeq]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [add_mul, LaurentPolynomial.T_add, LaurentPolynomial.T_add]
  rw [hsplit, Finset.sum_range_succ']
  simp only [crossFactorSeries, PowerSeries.coeff_mk, coeff_refinedEhrhartSeries,
    ite_true, Nat.sub_zero, one_mul]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ite_eq_right (Nat.succ_ne_zero k), sliceLaurentPoly_eq_sum_of_finite (hf_d (k + 1)),
      Finset.mul_sum]
  · exact (sliceLaurentPoly_eq_sum_of_finite (hf_d 0) (Fin.tail a)).symm

/-- Denominator-cleared refined Ehrhart series identity for the cross-polytope $\Xi_d$ with
arbitrary integer weight vector $a \in \mathbb{Z}^d$:
$$
  (1 - X)\left(\prod_{j = 1}^d (1 - T(a_j) X)(1 - T(-a_j) X)\right) E^a_{\Xi_d}(X) =
    (1 + X)^d (1 - X)^d
$$
in $(\mathbb{Z}[T; T^{-1}])⟦X⟧$. -/
theorem one_sub_mul_prod_mul_refinedEhrhartSeries_crossPolytope (d : ℕ) (a : Fin d → ℤ) :
    (1 - PowerSeries.X) *
        (∏ j : Fin d,
          (1 - PowerSeries.C (LaurentPolynomial.T (a j)) * PowerSeries.X) *
            (1 - PowerSeries.C (LaurentPolynomial.T (-(a j))) * PowerSeries.X)) *
        refinedEhrhartSeries (crossPolytope d) a =
      (1 + PowerSeries.X) ^ d * (1 - PowerSeries.X) ^ d := by
  have hsq : (1 + PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) ^ d * (1 - PowerSeries.X) ^ d =
      (1 - PowerSeries.X ^ 2) ^ d := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hsq]
  clear hsq
  induction d with
  | zero =>
    have h0 : refinedEhrhartSeries (crossPolytope 0) a = PowerSeries.mk 1 := by
      ext r
      rw [coeff_refinedEhrhartSeries, PowerSeries.coeff_mk, Pi.one_apply]
      have hf : (LatticePolytope.latticeSet (crossPolytope 0) r).Finite :=
        LatticePolytope.finite_latticeSet_of_isBounded (isBounded_crossPolytope 0) r
      rw [sliceLaurentPoly_eq_sum_of_finite hf]
      have hfin : hf.toFinset = {0} := by
        ext z
        simp only [Set.Finite.mem_toFinset, mem_latticeSet_crossPolytope, Finset.univ_eq_empty,
          Finset.sum_empty, Nat.cast_nonneg, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim z 0, fun _ ↦ trivial⟩
      rw [hfin, Finset.sum_singleton, intDot_zero_left, LaurentPolynomial.T_zero]
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero, h0, mul_comm]
    exact PowerSeries.mk_one_mul_one_sub_eq_one (LaurentPolynomial ℤ)
  | succ d ih =>
    rw [Fin.prod_univ_succ, refinedEhrhartSeries_crossPolytope_succ, pow_succ]
    calc
      (1 - PowerSeries.X) *
          (((1 - PowerSeries.C (LaurentPolynomial.T (a 0)) * PowerSeries.X) *
              (1 - PowerSeries.C (LaurentPolynomial.T (-(a 0))) * PowerSeries.X)) *
            ∏ i : Fin d,
              (1 - PowerSeries.C (LaurentPolynomial.T (a i.succ)) * PowerSeries.X) *
                (1 - PowerSeries.C (LaurentPolynomial.T (-(a i.succ))) * PowerSeries.X)) *
          (crossFactorSeries (a 0) * refinedEhrhartSeries (crossPolytope d) (Fin.tail a))
        = ((1 - PowerSeries.X) *
            (∏ i : Fin d,
              (1 - PowerSeries.C (LaurentPolynomial.T (Fin.tail a i)) * PowerSeries.X) *
                (1 - PowerSeries.C (LaurentPolynomial.T (-(Fin.tail a i))) * PowerSeries.X)) *
            refinedEhrhartSeries (crossPolytope d) (Fin.tail a)) *
          ((1 - PowerSeries.C (LaurentPolynomial.T (a 0)) * PowerSeries.X) *
            (1 - PowerSeries.C (LaurentPolynomial.T (-(a 0))) * PowerSeries.X) *
            crossFactorSeries (a 0)) := by
          simp only [Fin.tail]; ring
      _ = (1 - PowerSeries.X ^ 2) ^ d * (1 - PowerSeries.X ^ 2) := by
          rw [ih (Fin.tail a), one_sub_mul_one_sub_mul_crossFactorSeries]

private lemma isLeftRegular_one_sub_X (R : Type*) [CommRing R] :
    IsLeftRegular (1 - PowerSeries.X : PowerSeries R) := by
  intro u v huv
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hcoeff := congrArg (PowerSeries.coeff n) huv
    cases n with
    | zero => simpa using hcoeff
    | succ n =>
      change PowerSeries.coeff (n + 1) ((1 - PowerSeries.X) * u) =
          PowerSeries.coeff (n + 1) ((1 - PowerSeries.X) * v) at hcoeff
      rw [sub_mul, sub_mul, one_mul, one_mul, map_sub, map_sub, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, ih n (Nat.lt_succ_self n)] at hcoeff
      exact sub_left_inj.mp hcoeff

/-- Cancelled denominator-cleared refined Ehrhart series identity for the cross-polytope $\Xi_d$
when $d \ge 1$ (Proposition 2.2 `\label{eq:crosspol}`):
$$
  \left(\prod_{j = 1}^d (1 - T(a_j) X)(1 - T(-a_j) X)\right) E^a_{\Xi_d}(X) =
    (1 + X)^d (1 - X)^{d - 1}.
$$ -/
theorem prod_mul_refinedEhrhartSeries_crossPolytope {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℤ) :
    (∏ j : Fin d,
        (1 - PowerSeries.C (LaurentPolynomial.T (a j)) * PowerSeries.X) *
          (1 - PowerSeries.C (LaurentPolynomial.T (-(a j))) * PowerSeries.X)) *
      refinedEhrhartSeries (crossPolytope d) a =
      (1 + PowerSeries.X) ^ d * (1 - PowerSeries.X) ^ (d - 1) := by
  have hfull := one_sub_mul_prod_mul_refinedEhrhartSeries_crossPolytope d a
  have hd_eq : (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) ^ d =
      (1 - PowerSeries.X) * (1 - PowerSeries.X) ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [hd_eq] at hfull
  have hmul : (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) *
      ((∏ j : Fin d,
          (1 - PowerSeries.C (LaurentPolynomial.T (a j)) * PowerSeries.X) *
            (1 - PowerSeries.C (LaurentPolynomial.T (-(a j))) * PowerSeries.X)) *
        refinedEhrhartSeries (crossPolytope d) a) =
      (1 - PowerSeries.X) * ((1 + PowerSeries.X) ^ d * (1 - PowerSeries.X) ^ (d - 1)) := by
    calc
      (1 - PowerSeries.X) *
          ((∏ j : Fin d,
              (1 - PowerSeries.C (LaurentPolynomial.T (a j)) * PowerSeries.X) *
                (1 - PowerSeries.C (LaurentPolynomial.T (-(a j))) * PowerSeries.X)) *
            refinedEhrhartSeries (crossPolytope d) a)
        = (1 - PowerSeries.X) *
            (∏ j : Fin d,
              (1 - PowerSeries.C (LaurentPolynomial.T (a j)) * PowerSeries.X) *
                (1 - PowerSeries.C (LaurentPolynomial.T (-(a j))) * PowerSeries.X)) *
            refinedEhrhartSeries (crossPolytope d) a := by ring
      _ = (1 + PowerSeries.X) ^ d * ((1 - PowerSeries.X) * (1 - PowerSeries.X) ^ (d - 1)) := hfull
      _ = (1 - PowerSeries.X) * ((1 + PowerSeries.X) ^ d * (1 - PowerSeries.X) ^ (d - 1)) := by
          ring
  exact isLeftRegular_one_sub_X (LaurentPolynomial ℤ) hmul

/-- Rational formula in $\mathrm{Frac}(\mathbb{Z}[T; T^{-1}])⟦X⟧$ for Proposition 2.2
(`\label{eq:crosspol}`) when $d \ge 1$. -/
theorem map_refinedEhrhartSeries_crossPolytope_of_pos {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℤ) :
    (refinedEhrhartSeries (crossPolytope d) a).map
        (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))) =
      ((1 + PowerSeries.X) ^ d * (1 - PowerSeries.X) ^ (d - 1)) *
        (∏ j : Fin d,
          (1 - PowerSeries.C
            (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
              (LaurentPolynomial.T (a j))) * PowerSeries.X) *
            (1 - PowerSeries.C
              (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
                (LaurentPolynomial.T (-(a j)))) * PowerSeries.X))⁻¹ := by
  let K := FractionRing (LaurentPolynomial ℤ)
  let φ := algebraMap (LaurentPolynomial ℤ) K
  have hmul := congrArg (PowerSeries.map φ) (prod_mul_refinedEhrhartSeries_crossPolytope hd a)
  simp only [map_mul, map_prod, map_sub, map_add, map_one, map_pow, PowerSeries.map_X,
    PowerSeries.map_C] at hmul
  let D : PowerSeries K :=
    ∏ j : Fin d,
      (1 - PowerSeries.C (φ (LaurentPolynomial.T (a j))) * PowerSeries.X) *
        (1 - PowerSeries.C (φ (LaurentPolynomial.T (-(a j)))) * PowerSeries.X)
  have hD : PowerSeries.constantCoeff D ≠ 0 := by
    dsimp [D]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by simp
  have hD_inv : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D hD
  calc
    (refinedEhrhartSeries (crossPolytope d) a).map φ
      = (D * D⁻¹) * (refinedEhrhartSeries (crossPolytope d) a).map φ := by rw [hD_inv, one_mul]
    _ = (D * (refinedEhrhartSeries (crossPolytope d) a).map φ) * D⁻¹ := by ring
    _ = ((1 + PowerSeries.X) ^ d * (1 - PowerSeries.X) ^ (d - 1)) * D⁻¹ := by rw [hmul]

/-- Laurent-series division formula for $E^a_{\Xi_d}(X)$ when $d \ge 1$. -/
theorem coe_map_refinedEhrhartSeries_crossPolytope {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℤ) :
    (((refinedEhrhartSeries (crossPolytope d) a).map
        (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))) :
        PowerSeries (FractionRing (LaurentPolynomial ℤ))) :
        LaurentSeries (FractionRing (LaurentPolynomial ℤ))) =
      (((1 + PowerSeries.X : PowerSeries (FractionRing (LaurentPolynomial ℤ))) ^ d *
        (1 - PowerSeries.X) ^ (d - 1) :
          PowerSeries (FractionRing (LaurentPolynomial ℤ))) :
          LaurentSeries (FractionRing (LaurentPolynomial ℤ))) /
        ((∏ j : Fin d,
          (1 - PowerSeries.C
            (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
              (LaurentPolynomial.T (a j))) * PowerSeries.X) *
            (1 - PowerSeries.C
              (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
                (LaurentPolynomial.T (-(a j)))) * PowerSeries.X) :
          PowerSeries (FractionRing (LaurentPolynomial ℤ))) :
          LaurentSeries (FractionRing (LaurentPolynomial ℤ))) := by
  let K := FractionRing (LaurentPolynomial ℤ)
  let φ := algebraMap (LaurentPolynomial ℤ) K
  let D : PowerSeries K :=
    ∏ j : Fin d,
      (1 - PowerSeries.C (φ (LaurentPolynomial.T (a j))) * PowerSeries.X) *
        (1 - PowerSeries.C (φ (LaurentPolynomial.T (-(a j)))) * PowerSeries.X)
  have hmul : D * (refinedEhrhartSeries (crossPolytope d) a).map φ =
      (1 + PowerSeries.X) ^ d * (1 - PowerSeries.X) ^ (d - 1) := by
    simpa [D] using congrArg (PowerSeries.map φ)
      (prod_mul_refinedEhrhartSeries_crossPolytope hd a)
  have hD0 : D ≠ 0 := fun h ↦ by
    have hc1 : PowerSeries.constantCoeff D = 1 := by
      dsimp [D]; rw [map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp
    have hc0 : PowerSeries.constantCoeff D = 0 := h ▸ map_zero _
    exact one_ne_zero (hc1.symm.trans hc0)
  have hDl0 : (D : LaurentSeries K) ≠ 0 := fun h ↦
    hD0 (HahnSeries.ofPowerSeries_injective (h.trans PowerSeries.coe_zero.symm))
  rw [eq_div_iff hDl0, mul_comm, ← PowerSeries.coe_mul, hmul]

/-- Specialization of `prod_mul_refinedEhrhartSeries_crossPolytope` to the weight vector
$(0, \dots, 0, 1)$ for $d \ge 1$, giving the cancelled denominator
$(1 - q X)(1 - q^{-1} X)(1 - X)^{d - 1}$ (`main.tex` line 302). -/
theorem one_sub_mul_refinedEhrhartSeries_crossPolytope_single_last {d : ℕ} (hd : 1 ≤ d) :
    let w : Fin d → ℤ := Pi.single ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ 1
    (1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X) *
        (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X) *
        (1 - PowerSeries.X) ^ (d - 1) *
        refinedEhrhartSeries (crossPolytope d) w =
      (1 + PowerSeries.X) ^ d := by
  intro w
  let j₀ : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  have hprod :
      (∏ j : Fin d,
          (1 - PowerSeries.C (LaurentPolynomial.T (w j)) * PowerSeries.X) *
            (1 - PowerSeries.C (LaurentPolynomial.T (-(w j))) * PowerSeries.X)) =
        (1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X) *
          (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X) *
          ((1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) ^ (d - 1)) ^ 2 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hj0 : w j₀ = 1 := Pi.single_eq_same _ _
    have herase :
        (∏ j ∈ Finset.univ.erase j₀,
          (1 - PowerSeries.C (LaurentPolynomial.T (w j)) * PowerSeries.X) *
            (1 - PowerSeries.C (LaurentPolynomial.T (-(w j))) * PowerSeries.X)) =
          ((1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) ^ (d - 1)) ^ 2 := by
      have hcongr :
          (∏ j ∈ Finset.univ.erase j₀,
            (1 - PowerSeries.C (LaurentPolynomial.T (w j)) * PowerSeries.X) *
              (1 - PowerSeries.C (LaurentPolynomial.T (-(w j))) * PowerSeries.X)) =
            ∏ _j ∈ Finset.univ.erase j₀,
              (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) ^ 2 :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
          have hw0 : w j = 0 := by
            change (Pi.single (M := fun _ : Fin d ↦ ℤ) j₀ 1) j = 0
            rw [Pi.single_eq_of_ne hne]
          simp [hw0, sq]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_fin, ← pow_mul, ← pow_mul, mul_comm 2 (d - 1)]
    rw [hj0, herase]
  have hmain := prod_mul_refinedEhrhartSeries_crossPolytope hd w
  rw [hprod] at hmain
  have heq : (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) ^ (d - 1) *
      ((1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X) *
        (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X) *
        (1 - PowerSeries.X) ^ (d - 1) *
        refinedEhrhartSeries (crossPolytope d) w) =
      (1 - PowerSeries.X) ^ (d - 1) * (1 + PowerSeries.X) ^ d := by
    calc
      (1 - PowerSeries.X) ^ (d - 1) *
          ((1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X) *
            (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X) *
            (1 - PowerSeries.X) ^ (d - 1) *
            refinedEhrhartSeries (crossPolytope d) w)
        = (1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X) *
            (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X) *
            ((1 - PowerSeries.X) ^ (d - 1)) ^ 2 *
            refinedEhrhartSeries (crossPolytope d) w := by ring
      _ = (1 + PowerSeries.X) ^ d * (1 - PowerSeries.X) ^ (d - 1) := hmain
      _ = (1 - PowerSeries.X) ^ (d - 1) * (1 + PowerSeries.X) ^ d := mul_comm _ _
  exact (isLeftRegular_one_sub_X (LaurentPolynomial ℤ)).pow (d - 1) heq

/-- Fraction-field formula for $E^{(0, \dots, 0, 1)}_{\Xi_d}(X)$ when $d \ge 1$ (`main.tex` line
302). -/
theorem map_refinedEhrhartSeries_crossPolytope_single_last {d : ℕ} (hd : 1 ≤ d) :
    let w : Fin d → ℤ := Pi.single ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ 1
    (refinedEhrhartSeries (crossPolytope d) w).map
        (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))) =
      (1 + PowerSeries.X) ^ d *
        ((1 - PowerSeries.C
            (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
              (LaurentPolynomial.T 1)) * PowerSeries.X) *
          (1 - PowerSeries.C
            (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
              (LaurentPolynomial.T (-1))) * PowerSeries.X) *
          (1 - PowerSeries.X) ^ (d - 1))⁻¹ := by
  intro w
  let K := FractionRing (LaurentPolynomial ℤ)
  let φ := algebraMap (LaurentPolynomial ℤ) K
  have hmul := congrArg (PowerSeries.map φ)
    (one_sub_mul_refinedEhrhartSeries_crossPolytope_single_last hd)
  simp only [map_mul, map_sub, map_add, map_one, map_pow, PowerSeries.map_X,
    PowerSeries.map_C] at hmul
  let D : PowerSeries K :=
    (1 - PowerSeries.C (φ (LaurentPolynomial.T 1)) * PowerSeries.X) *
      (1 - PowerSeries.C (φ (LaurentPolynomial.T (-1))) * PowerSeries.X) *
      (1 - PowerSeries.X) ^ (d - 1)
  have hD : PowerSeries.constantCoeff D ≠ 0 := by simp [D]
  have hD_inv : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D hD
  calc
    (refinedEhrhartSeries (crossPolytope d) w).map φ
      = (D * D⁻¹) * (refinedEhrhartSeries (crossPolytope d) w).map φ := by rw [hD_inv, one_mul]
    _ = (D * (refinedEhrhartSeries (crossPolytope d) w).map φ) * D⁻¹ := by ring
    _ = (1 + PowerSeries.X) ^ d * D⁻¹ := by rw [hmul]

/-- Sharp zero-coordinate cancellation for the refined Ehrhart series of $\Xi_d$: when $d \ge 1$
and the zero-coordinate set $Z = \{j \mid a_j = 0\}$ satisfies $d - 1 \le 2 |Z|$, every factor of
$(1 - X)$ in the numerator $(1 + X)^d (1 - X)^{d - 1}$ cancels against the $(1 - X)^{2 |Z|}$
contributed by the zero coordinates, leaving the non-negative numerator $(1 + X)^d$:
$$
  (1 - X)^{2 |Z| - (d - 1)} \cdot
    \left(\prod_{j \in N} (1 - T(a_j) X)(1 - T(-a_j) X)\right) \cdot E^a_{\Xi_d}(X) = (1 + X)^d,
$$
where $N = \{j \mid a_j \ne 0\}$. -/
theorem refinedEhrhartSeries_crossPolytope_cancel_of_zeros {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℤ)
    (hzeros : d - 1 ≤ 2 * (Finset.univ.filter fun j : Fin d ↦ a j = 0).card) :
    let Z := Finset.univ.filter fun j : Fin d ↦ a j = 0
    let N := Finset.univ.filter fun j : Fin d ↦ a j ≠ 0
    (1 - PowerSeries.X) ^ (2 * Z.card - (d - 1)) *
        (∏ j ∈ N,
          (1 - PowerSeries.C (LaurentPolynomial.T (a j)) * PowerSeries.X) *
            (1 - PowerSeries.C (LaurentPolynomial.T (-(a j))) * PowerSeries.X)) *
        refinedEhrhartSeries (crossPolytope d) a =
      (1 + PowerSeries.X) ^ d := by
  intro Z N
  let f : Fin d → PowerSeries (LaurentPolynomial ℤ) := fun j ↦
    (1 - PowerSeries.C (LaurentPolynomial.T (a j)) * PowerSeries.X) *
      (1 - PowerSeries.C (LaurentPolynomial.T (-(a j))) * PowerSeries.X)
  have hsplit : (∏ j : Fin d, f j) = (∏ j ∈ Z, f j) * (∏ j ∈ N, f j) := by
    have hZ : Z = Finset.univ.filter (fun j : Fin d ↦ a j = 0) := rfl
    have hN : N = Finset.univ.filter (fun j : Fin d ↦ ¬ a j = 0) := rfl
    rw [hZ, hN, Finset.prod_filter_mul_prod_filter_not]
  have hZprod : (∏ j ∈ Z, f j) =
      (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) ^ (2 * Z.card) := by
    have hcongr : (∏ j ∈ Z, f j) =
        ∏ _j ∈ Z, (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) ^ 2 :=
      Finset.prod_congr rfl fun j hj ↦ by
        have haj : a j = 0 := (Finset.mem_filter.mp hj).2
        simp [f, haj, sq]
    rw [hcongr, Finset.prod_const, ← pow_mul]
  have hmain := prod_mul_refinedEhrhartSeries_crossPolytope hd a
  change (∏ j : Fin d, f j) * refinedEhrhartSeries (crossPolytope d) a =
      (1 + PowerSeries.X) ^ d * (1 - PowerSeries.X) ^ (d - 1) at hmain
  rw [hsplit, hZprod] at hmain
  have hpow : (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) ^ (2 * Z.card) =
      (1 - PowerSeries.X) ^ (d - 1) * (1 - PowerSeries.X) ^ (2 * Z.card - (d - 1)) := by
    rw [← pow_add, Nat.add_sub_of_le hzeros]
  rw [hpow] at hmain
  have heq : (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) ^ (d - 1) *
      ((1 - PowerSeries.X) ^ (2 * Z.card - (d - 1)) * (∏ j ∈ N, f j) *
        refinedEhrhartSeries (crossPolytope d) a) =
      (1 - PowerSeries.X) ^ (d - 1) * (1 + PowerSeries.X) ^ d := by
    calc
      (1 - PowerSeries.X) ^ (d - 1) *
          ((1 - PowerSeries.X) ^ (2 * Z.card - (d - 1)) * (∏ j ∈ N, f j) *
            refinedEhrhartSeries (crossPolytope d) a)
        = (1 - PowerSeries.X) ^ (d - 1) * (1 - PowerSeries.X) ^ (2 * Z.card - (d - 1)) *
            (∏ j ∈ N, f j) * refinedEhrhartSeries (crossPolytope d) a := by ring
      _ = (1 + PowerSeries.X) ^ d * (1 - PowerSeries.X) ^ (d - 1) := hmain
      _ = (1 - PowerSeries.X) ^ (d - 1) * (1 + PowerSeries.X) ^ d := mul_comm _ _
  exact (isLeftRegular_one_sub_X (LaurentPolynomial ℤ)).pow (d - 1) heq

/-- Fraction-field power-series inverse form of
`refinedEhrhartSeries_crossPolytope_cancel_of_zeros`: when $d \ge 1$ and $d - 1 \le 2 |Z|$, the
refined Ehrhart series of $\Xi_d$ equals $(1 + X)^d$ times the inverse of
$(1 - X)^{2 |Z| - (d - 1)} \prod_{j \in N} (1 - T(a_j) X)(1 - T(-a_j) X)$. -/
theorem map_refinedEhrhartSeries_crossPolytope_cancel_of_zeros {d : ℕ} (hd : 1 ≤ d)
    (a : Fin d → ℤ)
    (hzeros : d - 1 ≤ 2 * (Finset.univ.filter fun j : Fin d ↦ a j = 0).card) :
    let Z := Finset.univ.filter fun j : Fin d ↦ a j = 0
    let N := Finset.univ.filter fun j : Fin d ↦ a j ≠ 0
    let φ := algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
    (refinedEhrhartSeries (crossPolytope d) a).map φ =
      (1 + PowerSeries.X) ^ d *
        ((1 - PowerSeries.X) ^ (2 * Z.card - (d - 1)) *
          ∏ j ∈ N,
            (1 - PowerSeries.C (φ (LaurentPolynomial.T (a j))) * PowerSeries.X) *
              (1 - PowerSeries.C (φ (LaurentPolynomial.T (-(a j)))) * PowerSeries.X))⁻¹ := by
  intro Z N φ
  have hmul := congrArg (PowerSeries.map φ)
    (refinedEhrhartSeries_crossPolytope_cancel_of_zeros hd a hzeros)
  simp only [map_mul, map_prod, map_sub, map_add, map_one, map_pow, PowerSeries.map_X,
    PowerSeries.map_C] at hmul
  let D : PowerSeries (FractionRing (LaurentPolynomial ℤ)) :=
    (1 - PowerSeries.X) ^ (2 * Z.card - (d - 1)) *
      ∏ j ∈ N,
        (1 - PowerSeries.C (φ (LaurentPolynomial.T (a j))) * PowerSeries.X) *
          (1 - PowerSeries.C (φ (LaurentPolynomial.T (-(a j)))) * PowerSeries.X)
  have hD : PowerSeries.constantCoeff D ≠ 0 := by
    dsimp [D]
    rw [map_mul, map_prod]
    refine mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by simp)
  have hD_inv : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D hD
  calc
    (refinedEhrhartSeries (crossPolytope d) a).map φ
      = (D * D⁻¹) * (refinedEhrhartSeries (crossPolytope d) a).map φ := by rw [hD_inv, one_mul]
    _ = (D * (refinedEhrhartSeries (crossPolytope d) a).map φ) * D⁻¹ := by ring
    _ = (1 + PowerSeries.X) ^ d * D⁻¹ := by rw [hmul]

/-- Explicit counterexample at $d = 3$ and $a = (0, 1, 1)$ refuting the uniqueness remark for
cancelling all negative numerator terms in the refined Ehrhart series of $\Xi_d$:
$a$ is nonzero, has two nonzero coordinates (so it is neither $0$ nor any permutation, sign flip,
or rescaling of $(0, 0, 1)$), yet all negative numerator terms cancel completely, leaving
$((1 - T(1) X)^2 (1 - T(-1) X)^2) E^{(0, 1, 1)}_{\Xi_3}(X) = (1 + X)^3$. -/
theorem erratum_crossPolytope_cancel_zero_one_one :
    let a : Fin 3 → ℤ := ![0, 1, 1]
    a ≠ 0 ∧
      (Finset.univ.filter fun j : Fin 3 ↦ a j ≠ 0).card = 2 ∧
      ((1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X) ^ 2 *
          (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X) ^ 2) *
        refinedEhrhartSeries (crossPolytope 3) a =
        (1 + PowerSeries.X) ^ 3 := by
  intro a
  have ha_ne : a ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp [a] at h1
  have hZ_eq : (Finset.univ.filter fun j : Fin 3 ↦ a j = 0) = {0} := by
    ext j; fin_cases j <;> simp [a]
  have hN_eq : (Finset.univ.filter fun j : Fin 3 ↦ a j ≠ 0) = {1, 2} := by
    ext j; fin_cases j <;> simp [a]
  have hN_card : (Finset.univ.filter fun j : Fin 3 ↦ a j ≠ 0).card = 2 := by
    rw [hN_eq]; decide
  have hZ_card : (Finset.univ.filter fun j : Fin 3 ↦ a j = 0).card = 1 := by
    rw [hZ_eq]; simp
  refine ⟨ha_ne, hN_card, ?_⟩
  have hcancel := refinedEhrhartSeries_crossPolytope_cancel_of_zeros (d := 3) (by omega) a
    (by rw [hZ_card])
  dsimp only at hcancel
  rw [hZ_card, hN_eq] at hcancel
  norm_num at hcancel
  have ha1 : a 1 = 1 := rfl
  have ha2 : a 2 = 1 := rfl
  rw [ha1, ha2] at hcancel
  rw [← hcancel]
  ring

/-- Fraction-field power-series inverse form of `erratum_crossPolytope_cancel_zero_one_one`:
in $\mathrm{Frac}(\mathbb{Z}[T; T^{-1}])⟦X⟧$,
$E^{(0, 1, 1)}_{\Xi_3}(X) = (1 + X)^3 ((1 - T(1) X)^2 (1 - T(-1) X)^2)^{-1}$. -/
theorem map_erratum_crossPolytope_cancel_zero_one_one :
    let a : Fin 3 → ℤ := ![0, 1, 1]
    let φ := algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
    (refinedEhrhartSeries (crossPolytope 3) a).map φ =
      (1 + PowerSeries.X) ^ 3 *
        ((1 - PowerSeries.C (φ (LaurentPolynomial.T 1)) * PowerSeries.X) ^ 2 *
          (1 - PowerSeries.C (φ (LaurentPolynomial.T (-1))) * PowerSeries.X) ^ 2)⁻¹ := by
  intro a φ
  have hmul := congrArg (PowerSeries.map φ) erratum_crossPolytope_cancel_zero_one_one.2.2
  simp only [map_mul, map_sub, map_add, map_one, map_pow, PowerSeries.map_X,
    PowerSeries.map_C] at hmul
  let D : PowerSeries (FractionRing (LaurentPolynomial ℤ)) :=
    (1 - PowerSeries.C (φ (LaurentPolynomial.T 1)) * PowerSeries.X) ^ 2 *
      (1 - PowerSeries.C (φ (LaurentPolynomial.T (-1))) * PowerSeries.X) ^ 2
  have hD : PowerSeries.constantCoeff D ≠ 0 := by simp [D]
  have hD_inv : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D hD
  calc
    (refinedEhrhartSeries (crossPolytope 3) a).map φ
      = (D * D⁻¹) * (refinedEhrhartSeries (crossPolytope 3) a).map φ := by rw [hD_inv, one_mul]
    _ = (D * (refinedEhrhartSeries (crossPolytope 3) a).map φ) * D⁻¹ := by ring
    _ = (1 + PowerSeries.X) ^ 3 * D⁻¹ := by rw [hmul]

/-- In dimension $d = 1$, the factor $(1 - X)^{d - 1} = (1 - X)^0 = 1$ already has no negative
terms for every weight vector $a : \mathrm{Fin}\, 1 \to \mathbb{Z}$ (including arbitrary nonzero
weights such as $a = ![2]$):
$$
  (1 - T(a_0) X)(1 - T(-a_0) X) E^a_{\Xi_1}(X) = 1 + X.
$$ -/
theorem refinedEhrhartSeries_crossPolytope_dim_one (a : Fin 1 → ℤ) :
    (1 - PowerSeries.C (LaurentPolynomial.T (a 0)) * PowerSeries.X) *
        (1 - PowerSeries.C (LaurentPolynomial.T (-(a 0))) * PowerSeries.X) *
        refinedEhrhartSeries (crossPolytope 1) a =
      1 + PowerSeries.X := by
  have h := prod_mul_refinedEhrhartSeries_crossPolytope (d := 1) le_rfl a
  simpa [Fin.prod_univ_one] using h

/-! #### Classical Ehrhart series, Ehrhart count, Ehrhart polynomial, and $h^*$-polynomial of
$\Xi_d$ -/

/-- Denominator-cleared classical Ehrhart series identity $(1 - X)^{d + 1} E_{\Xi_d}(X) = (1 + X)^d$
in $\mathbb{R}⟦X⟧$ (`Example 1.2`, `\label{eq_cross_E}`). -/
theorem one_sub_X_pow_mul_ehrhartSeries_crossPolytope (d : ℕ) :
    (1 - PowerSeries.X) ^ (d + 1) * LatticePolytope.ehrhartSeries (crossPolytope d) =
      (1 + PowerSeries.X) ^ d := by
  have h1 := congrArg (PowerSeries.map (Int.castRingHom ℝ))
    (congrArg (PowerSeries.map evalOneLaurent)
      (one_sub_mul_prod_mul_refinedEhrhartSeries_crossPolytope d 0))
  simp only [map_mul, map_sub, map_add, map_one, map_pow, PowerSeries.map_X,
    Pi.zero_apply, neg_zero, LaurentPolynomial.T_zero, one_mul,
    Finset.prod_const, Finset.card_fin] at h1
  rw [map_real_evalOneLaurent_refinedEhrhartSeries (isBounded_crossPolytope d)] at h1
  have hpow : (1 - PowerSeries.X : PowerSeries ℝ) ^ (2 * d + 1) =
      (1 - PowerSeries.X) ^ d * (1 - PowerSeries.X) ^ (d + 1) := by
    rw [← pow_add, show d + (d + 1) = 2 * d + 1 by omega]
  have hmul : (1 - PowerSeries.X : PowerSeries ℝ) ^ d *
      ((1 - PowerSeries.X) ^ (d + 1) * LatticePolytope.ehrhartSeries (crossPolytope d)) =
      (1 - PowerSeries.X) ^ d * (1 + PowerSeries.X) ^ d := by
    calc
      (1 - PowerSeries.X) ^ d *
          ((1 - PowerSeries.X) ^ (d + 1) * LatticePolytope.ehrhartSeries (crossPolytope d))
        = (1 - PowerSeries.X) ^ (2 * d + 1) *
            LatticePolytope.ehrhartSeries (crossPolytope d) := by rw [hpow]; ring
      _ = (1 - PowerSeries.X) *
            ((1 - PowerSeries.X) ^ 2) ^ d *
            LatticePolytope.ehrhartSeries (crossPolytope d) := by
          rw [← pow_mul, ← pow_succ', show 2 * d + 1 = 2 * d + 1 from rfl]
      _ = (1 + PowerSeries.X) ^ d * (1 - PowerSeries.X) ^ d := by
          simpa [map_prod, PowerSeries.map_C, sq, ← mul_assoc] using h1
      _ = (1 - PowerSeries.X) ^ d * (1 + PowerSeries.X) ^ d := mul_comm _ _
  exact (isLeftRegular_one_sub_X ℝ).pow d hmul

/-- Rational power-series identity $E_{\Xi_d}(X) = (1 + X)^d ((1 - X)^{d + 1})^{-1}$ in
$\mathbb{R}⟦X⟧$. -/
theorem ehrhartSeries_crossPolytope_eq_mul_inv (d : ℕ) :
    LatticePolytope.ehrhartSeries (crossPolytope d) =
      (1 + PowerSeries.X) ^ d * ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1))⁻¹ := by
  have hconst : PowerSeries.constantCoeff ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1)) ≠ 0 := by
    simp
  have hinv : ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1)) *
      ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hconst
  calc
    LatticePolytope.ehrhartSeries (crossPolytope d)
      = (((1 - PowerSeries.X) ^ (d + 1))⁻¹ * ((1 - PowerSeries.X) ^ (d + 1))) *
          LatticePolytope.ehrhartSeries (crossPolytope d) := by
          rw [mul_comm _ ((1 - PowerSeries.X) ^ (d + 1)), hinv, one_mul]
    _ = ((1 - PowerSeries.X) ^ (d + 1) * LatticePolytope.ehrhartSeries (crossPolytope d)) *
          ((1 - PowerSeries.X) ^ (d + 1))⁻¹ := by ring
    _ = (1 + PowerSeries.X) ^ d * ((1 - PowerSeries.X) ^ (d + 1))⁻¹ := by
          rw [one_sub_X_pow_mul_ehrhartSeries_crossPolytope]

/-- Complete-intersection form of the Ehrhart series of $\Xi_d$:
$E_{\Xi_d}(X) = (1 - X^2)^d ((1 - X)^{2d + 1})^{-1}$ (`Example 1.6`). -/
theorem ehrhartSeries_crossPolytope_eq_one_sub_sq_mul_inv (d : ℕ) :
    LatticePolytope.ehrhartSeries (crossPolytope d) =
      (1 - PowerSeries.X ^ 2) ^ d * ((1 - PowerSeries.X : PowerSeries ℝ) ^ (2 * d + 1))⁻¹ := by
  have h1 := congrArg (PowerSeries.map (Int.castRingHom ℝ))
    (congrArg (PowerSeries.map evalOneLaurent)
      (one_sub_mul_prod_mul_refinedEhrhartSeries_crossPolytope d 0))
  simp only [map_mul, map_sub, map_add, map_one, map_pow, PowerSeries.map_X,
    Pi.zero_apply, neg_zero, LaurentPolynomial.T_zero, one_mul,
    Finset.prod_const, Finset.card_fin] at h1
  rw [map_real_evalOneLaurent_refinedEhrhartSeries (isBounded_crossPolytope d)] at h1
  have hconst : PowerSeries.constantCoeff
      ((1 - PowerSeries.X : PowerSeries ℝ) ^ (2 * d + 1)) ≠ 0 := by
    simp
  have hinv : ((1 - PowerSeries.X : PowerSeries ℝ) ^ (2 * d + 1)) *
      ((1 - PowerSeries.X : PowerSeries ℝ) ^ (2 * d + 1))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hconst
  have hsq_eq : (1 - PowerSeries.X : PowerSeries ℝ) ^ (2 * d + 1) *
      LatticePolytope.ehrhartSeries (crossPolytope d) =
      (1 - PowerSeries.X ^ 2) ^ d := by
    calc
      (1 - PowerSeries.X) ^ (2 * d + 1) * LatticePolytope.ehrhartSeries (crossPolytope d)
        = (1 - PowerSeries.X) * ((1 - PowerSeries.X) ^ 2) ^ d *
            LatticePolytope.ehrhartSeries (crossPolytope d) := by
          rw [← pow_mul, ← pow_succ']
      _ = (1 + PowerSeries.X) ^ d * (1 - PowerSeries.X) ^ d := by
          simpa [map_prod, PowerSeries.map_C, sq, ← mul_assoc] using h1
      _ = (1 - PowerSeries.X ^ 2) ^ d := by
          rw [← mul_pow]
          congr 1
          ring
  calc
    LatticePolytope.ehrhartSeries (crossPolytope d)
      = (((1 - PowerSeries.X) ^ (2 * d + 1))⁻¹ * ((1 - PowerSeries.X) ^ (2 * d + 1))) *
          LatticePolytope.ehrhartSeries (crossPolytope d) := by
          rw [mul_comm _ ((1 - PowerSeries.X) ^ (2 * d + 1)), hinv, one_mul]
    _ = ((1 - PowerSeries.X) ^ (2 * d + 1) * LatticePolytope.ehrhartSeries (crossPolytope d)) *
          ((1 - PowerSeries.X) ^ (2 * d + 1))⁻¹ := by ring
    _ = (1 - PowerSeries.X ^ 2) ^ d * ((1 - PowerSeries.X) ^ (2 * d + 1))⁻¹ := by rw [hsq_eq]

/-- Laurent-series division formula $E_{\Xi_d}(X) = \frac{(1 + X)^d}{(1 - X)^{d + 1}}$ in
$\mathbb{R}⸨X⸩$ (`Example 1.2`, `\label{eq_cross_E}`). -/
theorem coe_ehrhartSeries_crossPolytope_div (d : ℕ) :
    ((LatticePolytope.ehrhartSeries (crossPolytope d) : PowerSeries ℝ) : LaurentSeries ℝ) =
      (((1 + PowerSeries.X : PowerSeries ℝ) ^ d : PowerSeries ℝ) : LaurentSeries ℝ) /
        (((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) : PowerSeries ℝ) : LaurentSeries ℝ) := by
  have hD0 : (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) ≠ 0 := fun h ↦ by
    have hc := congrArg PowerSeries.constantCoeff h
    simp at hc
  have hDl0 : (((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) : PowerSeries ℝ) :
      LaurentSeries ℝ) ≠ 0 := fun h ↦
    hD0 (HahnSeries.ofPowerSeries_injective (h.trans PowerSeries.coe_zero.symm))
  rw [eq_div_iff hDl0, mul_comm, ← PowerSeries.coe_mul,
    one_sub_X_pow_mul_ehrhartSeries_crossPolytope]

/-- Laurent-series division formula $E_{\Xi_d}(X) = \frac{(1 - X^2)^d}{(1 - X)^{2d + 1}}$ in
$\mathbb{R}⸨X⸩$ (`Example 1.6`). -/
theorem coe_ehrhartSeries_crossPolytope_div_one_sub_sq (d : ℕ) :
    ((LatticePolytope.ehrhartSeries (crossPolytope d) : PowerSeries ℝ) : LaurentSeries ℝ) =
      (((1 - PowerSeries.X ^ 2 : PowerSeries ℝ) ^ d : PowerSeries ℝ) : LaurentSeries ℝ) /
        (((1 - PowerSeries.X : PowerSeries ℝ) ^ (2 * d + 1) : PowerSeries ℝ) :
          LaurentSeries ℝ) := by
  have hD0 : (1 - PowerSeries.X : PowerSeries ℝ) ^ (2 * d + 1) ≠ 0 := fun h ↦ by
    have hc := congrArg PowerSeries.constantCoeff h
    simp at hc
  have hDl0 : (((1 - PowerSeries.X : PowerSeries ℝ) ^ (2 * d + 1) : PowerSeries ℝ) :
      LaurentSeries ℝ) ≠ 0 := fun h ↦
    hD0 (HahnSeries.ofPowerSeries_injective (h.trans PowerSeries.coe_zero.symm))
  rw [eq_div_iff hDl0, mul_comm, ← PowerSeries.coe_mul]
  congr 1
  have h1 := one_sub_X_pow_mul_ehrhartSeries_crossPolytope d
  have hpow : (1 - PowerSeries.X : PowerSeries ℝ) ^ (2 * d + 1) =
      (1 - PowerSeries.X) ^ d * (1 - PowerSeries.X) ^ (d + 1) := by
    rw [← pow_add, show d + (d + 1) = 2 * d + 1 by omega]
  rw [hpow, mul_assoc, h1, mul_comm, ← mul_pow]
  congr 1
  ring

/-- Classical Ehrhart count of the cross-polytope (`Example 1.2`):
$$
  |r \Xi_d \cap \mathbb{Z}^d| = \sum_{k = 0}^d \binom{d}{k} \binom{r - k + d}{d}
$$
for all $d, r \in \mathbb{N}$ (note that `Nat.choose` vanishes for $r < k$, matching the
vanishing of the falling factorial $\binom{r - k + d}{d}$ when $r < k \le d$). -/
@[grind =]
theorem ehrCount_crossPolytope (d r : ℕ) :
    LatticePolytope.ehrCount (crossPolytope d) r =
      ∑ k ∈ Finset.range (d + 1), d.choose k * (r + d - k).choose d := by
  have heq := congrArg (PowerSeries.coeff r) (ehrhartSeries_crossPolytope_eq_mul_inv d)
  rw [LatticePolytope.coeff_ehrhartSeries] at heq
  have hinv_eq : ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1))⁻¹ =
      PowerSeries.mk fun m ↦ ((d + m).choose d : ℝ) := by
    have hconst : PowerSeries.constantCoeff
        ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1)) ≠ 0 := by
      simp
    exact (PowerSeries.inv_eq_iff_mul_eq_one hconst).mpr
      (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℝ d)
  rw [hinv_eq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l ↦ PowerSeries.coeff k ((1 + PowerSeries.X : PowerSeries ℝ) ^ d) *
      PowerSeries.coeff l (PowerSeries.mk fun m ↦ ((d + m).choose d : ℝ)))] at heq
  have hpow_coeff : ∀ k : ℕ, PowerSeries.coeff k ((1 + PowerSeries.X : PowerSeries ℝ) ^ d) =
      (d.choose k : ℝ) := by
    intro k
    rw [add_comm, add_pow]
    simp only [one_pow, map_sum]
    have hcast_sum : (∑ i ∈ Finset.range (d + 1),
        PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℝ) ^ i * 1 *
          ((d.choose i : ℕ) : PowerSeries ℝ))) =
        ∑ i ∈ Finset.range (d + 1), (if i = k then (d.choose i : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_one, mul_comm, PowerSeries.coeff_natCast_mul, PowerSeries.coeff_X_pow]
      by_cases hik : i = k
      · simp [hik]
      · simp [hik, Ne.symm hik]
    rw [hcast_sum, Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · simp only [Finset.mem_range, not_lt] at hk
      rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero]
  have hreal : (LatticePolytope.ehrCount (crossPolytope d) r : ℝ) =
      ((∑ k ∈ Finset.range (d + 1), d.choose k * (r + d - k).choose d : ℕ) : ℝ) := by
    rw [heq]
    simp_rw [hpow_coeff, PowerSeries.coeff_mk]
    push_cast
    by_cases hdr : r ≤ d
    · calc
        (∑ k ∈ Finset.range (r + 1), (d.choose k : ℝ) * ((d + (r - k)).choose d : ℝ))
          = ∑ k ∈ Finset.range (r + 1), (d.choose k : ℝ) * ((r + d - k).choose d : ℝ) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
              rw [show d + (r - k) = r + d - k by omega]
        _ = ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * ((r + d - k).choose d : ℝ) := by
              refine Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ d + 1)) ?_
              intro k hk hnot
              have hkd : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
              have hrk : r < k := by simp only [Finset.mem_range, not_lt] at hnot; omega
              have hlt : r + d - k < d := by omega
              rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    · calc
        (∑ k ∈ Finset.range (r + 1), (d.choose k : ℝ) * ((d + (r - k)).choose d : ℝ))
          = ∑ k ∈ Finset.range (r + 1), (d.choose k : ℝ) * ((r + d - k).choose d : ℝ) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
              rw [show d + (r - k) = r + d - k by omega]
        _ = ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * ((r + d - k).choose d : ℝ) := by
              symm
              refine Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ r + 1)) ?_
              intro k hk hnot
              have hdk : d < k := by simp only [Finset.mem_range, not_lt] at hnot; omega
              rw [Nat.choose_eq_zero_of_lt hdk, Nat.cast_zero, zero_mul]
  exact_mod_cast hreal

/-- The Ehrhart polynomial of the cross-polytope $\Xi_d$ (`Example 1.2`):
$$
  L_{\Xi_d}(X) = \sum_{k = 0}^d \binom{d}{k} \binom{X - k + d}{d} \in \mathbb{Q}[X].
$$ -/
noncomputable def crossEhrhartPoly (d : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (d + 1), (d.choose k : ℚ) • Polynomial.preHilbertPoly ℚ d k

/-- Definitional unfolding of `crossEhrhartPoly`. -/
theorem crossEhrhartPoly_def (d : ℕ) :
    crossEhrhartPoly d =
      ∑ k ∈ Finset.range (d + 1), (d.choose k : ℚ) • Polynomial.preHilbertPoly ℚ d k := rfl

private lemma ascPochhammer_eval_eq_prod_range (m : ℕ) (x : ℚ) :
    (ascPochhammer ℚ m).eval x = ∏ i ∈ Finset.range m, (x + (i : ℚ)) := by
  induction m with
  | zero => simp [ascPochhammer_zero]
  | succ m ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih, Finset.prod_range_succ]
    simp [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]

/-- Evaluating `crossEhrhartPoly d` at any $r \in \mathbb{N}$ gives
`ehrCount (crossPolytope d) r`. -/
@[simp, grind =]
theorem eval_crossEhrhartPoly (d r : ℕ) :
    (crossEhrhartPoly d).eval (r : ℚ) =
      (LatticePolytope.ehrCount (crossPolytope d) r : ℚ) := by
  rw [crossEhrhartPoly_def, Polynomial.eval_finsetSum, ehrCount_crossPolytope]
  push_cast
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [Polynomial.eval_smul, smul_eq_mul]
  congr 1
  by_cases hkr : k ≤ r + d
  · rw [Polynomial.preHilbertPoly_eq_choose_add_sub ℚ d hkr]
  · have hlt : r + d < k := by omega
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    have hsub : ∃ i ∈ Finset.range d, ((r : ℚ) - (k : ℚ) + 1) + (i : ℚ) = 0 := by
      refine ⟨k - r - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have : ((k - r - 1 : ℕ) : ℚ) = (k : ℚ) - (r : ℚ) - 1 := by
        have : 1 ≤ k - r := by omega
        push_cast [this, show r ≤ k by omega]
        ring
      rw [this]
      ring
    rcases hsub with ⟨i, hi, hzi⟩
    have hev : (Polynomial.X - Polynomial.C (k : ℚ) + 1 : Polynomial ℚ).eval (r : ℚ) =
        (r : ℚ) - (k : ℚ) + 1 := by simp
    rw [Polynomial.preHilbertPoly, Polynomial.eval_smul, Polynomial.eval_comp, hev,
      ascPochhammer_eval_eq_prod_range, Finset.prod_eq_zero hi hzi, smul_zero]

/-- `crossEhrhartPoly d` has natural degree $d$ and leading coefficient $\frac{2^d}{d!}$. -/
theorem natDegree_crossEhrhartPoly (d : ℕ) :
    (crossEhrhartPoly d).natDegree = d := by
  have hlead : (crossEhrhartPoly d).coeff d = (2 ^ d : ℚ) / (d.factorial : ℚ) := by
    rw [crossEhrhartPoly_def, Polynomial.finsetSum_coeff]
    have hcoeff : ∀ k : ℕ, (Polynomial.preHilbertPoly ℚ d k).coeff d = (d.factorial : ℚ)⁻¹ :=
      fun k ↦ Polynomial.coeff_preHilbertPoly_self ℚ d k
    simp_rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hcoeff, ← Finset.sum_mul]
    rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
  have hne : (crossEhrhartPoly d).coeff d ≠ 0 := by
    rw [hlead]
    positivity
  have hle : (crossEhrhartPoly d).natDegree ≤ d := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun k _ ↦ ?_
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    rw [Polynomial.natDegree_preHilbertPoly]
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)

/-- The cross-polytope $\Xi_d$ is full-dimensional: $\dim_{\mathrm{aff}}(\Xi_d) = d$. -/
@[simp, grind =]
theorem affineDim_crossPolytope (d : ℕ) :
    LatticePolytope.affineDim (crossPolytope d) = d := by
  have hmem0 : (0 : Fin d → ℝ) ∈ interior (crossPolytope d) := by
    rw [mem_interior_iff_mem_nhds]
    have hpos : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : Fin d → ℝ) hpos) ?_
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hpos] at hx
    rw [mem_crossPolytope]
    calc ∑ j : Fin d, |x j|
        ≤ ∑ _j : Fin d, (1 : ℝ) / ((d : ℝ) + 1) :=
          Finset.sum_le_sum fun j _ ↦ by simpa [Real.norm_eq_abs] using (hx j).le
      _ = (d : ℝ) / ((d : ℝ) + 1) := by simp [div_eq_mul_inv]
      _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  exact (LatticePolytope.affineDim_eq_card_of_nonempty_interior ⟨0, hmem0⟩).trans
    (Fintype.card_fin d)

/-- For $d \ge 1$, the origin $0 \in \mathbb{Z}^d$ is the unique interior integer lattice point of
the cross-polytope $\Xi_d$ (`Example 1.6`). The hypothesis `hd : 1 ≤ d` is retained to match the
paper's $d \ge 1$ polytope dimension convention (though `crossPolytope 0 = {0}` also satisfies the
identity). -/
theorem interior_latticePoints_crossPolytope {d : ℕ} (hd : 1 ≤ d) :
    interior (crossPolytope d) ∩ Set.range LatticePolytope.intCast = {0} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx_int, z, rfl⟩
    by_contra hz0
    have hz_mem : LatticePolytope.intCast z ∈ crossPolytope d := interior_subset hx_int
    rw [mem_crossPolytope] at hz_mem
    have hsum1 : ∑ j : Fin d, |(z j : ℝ)| ≤ 1 := by
      simpa [LatticePolytope.intCast_apply] using hz_mem
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, z j₀ ≠ 0 := by
      by_contra h; push Not at h
      exact hz0 (funext fun j ↦ by simp [LatticePolytope.intCast_apply, h j])
    have hj0_abs : (1 : ℤ) ≤ |z j₀| := Int.one_le_abs hj₀
    have hj0_real : (1 : ℝ) ≤ |(z j₀ : ℝ)| := by exact_mod_cast hj0_abs
    have hsum_ge_one : (1 : ℝ) ≤ ∑ j : Fin d, |(z j : ℝ)| :=
      hj0_real.trans
        (Finset.single_le_sum (f := fun j : Fin d ↦ |(z j : ℝ)|)
          (fun j _ ↦ abs_nonneg _) (Finset.mem_univ j₀))
    have hsum_eq : ∑ j : Fin d, |(z j : ℝ)| = 1 := le_antisymm hsum1 hsum_ge_one
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx_int
    rcases hx_int with ⟨ε, hε, hball⟩
    let sgn : ℝ := if 0 < (z j₀ : ℝ) then 1 else -1
    let y : Fin d → ℝ := LatticePolytope.intCast z + (ε / 2) • Pi.single j₀ sgn
    have hy_ball : y ∈ Metric.ball (LatticePolytope.intCast z) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp only [y]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      have hnorm_single : ‖(Pi.single j₀ sgn : Fin d → ℝ)‖ = 1 := by
        rw [Pi.norm_single, Real.norm_eq_abs]
        dsimp [sgn]; split_ifs <;> norm_num
      rw [hnorm_single, mul_one]
      linarith
    have hy_mem : y ∈ crossPolytope d := hball hy_ball
    rw [mem_crossPolytope] at hy_mem
    have hy_sum : ∑ j : Fin d, |y j| = ∑ j : Fin d, |(z j : ℝ)| + ε / 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ (fun j ↦ |(z j : ℝ)|) (Finset.mem_univ j₀)]
      have herase : (∑ j ∈ Finset.univ.erase j₀, |y j|) =
          ∑ j ∈ Finset.univ.erase j₀, |(z j : ℝ)| :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [y, LatticePolytope.intCast_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
      have hj_val : |y j₀| = |(z j₀ : ℝ)| + ε / 2 := by
        simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          LatticePolytope.intCast_apply]
        dsimp [sgn]
        split_ifs with hpos
        · rw [abs_of_pos hpos, abs_of_pos (by linarith)]
          ring
        · have hneg : (z j₀ : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hpos) (by exact_mod_cast hj₀)
          rw [abs_of_neg hneg, abs_of_neg (by linarith)]
          ring
      linarith
    linarith
  · rintro rfl
    refine ⟨?_, 0, by ext; simp [LatticePolytope.intCast_apply]⟩
    rw [mem_interior_iff_mem_nhds]
    have hpos : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : Fin d → ℝ) hpos) ?_
    intro y hy
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hpos] at hy
    rw [mem_crossPolytope]
    calc ∑ j : Fin d, |y j|
        ≤ ∑ _j : Fin d, (1 : ℝ) / ((d : ℝ) + 1) :=
          Finset.sum_le_sum fun j _ ↦ by simpa [Real.norm_eq_abs] using (hy j).le
      _ = (d : ℝ) / ((d : ℝ) + 1) := by simp [div_eq_mul_inv]
      _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)

/-- The cross-polytope $\Xi_d$ has a rational Ehrhart series in the sense of
`LatticePolytope.HasEhrhartRationalSeries`. -/
theorem hasEhrhartRationalSeries_crossPolytope (d : ℕ) :
    LatticePolytope.HasEhrhartRationalSeries (crossPolytope d) :=
  LatticePolytope.hasEhrhartRationalSeries_of_one_sub_X_pow_mul_ehrhartSeries
    (affineDim_crossPolytope d) (h := (1 + Polynomial.X) ^ d)
    (by
      refine Polynomial.natDegree_pow_le.trans ?_
      rw [add_comm, Polynomial.natDegree_add_one, Polynomial.natDegree_X, mul_one])
    (by
      have hmap : (((1 + Polynomial.X : Polynomial ℤ).map (Int.castRingHom ℝ) ^ d :
          Polynomial ℝ) : PowerSeries ℝ) =
          (1 + PowerSeries.X : PowerSeries ℝ) ^ d := by
        simp [Polynomial.coe_X]
      rw [← Polynomial.map_pow] at hmap
      simpa [hmap] using one_sub_X_pow_mul_ehrhartSeries_crossPolytope d)

/-- The $h^*$-polynomial of the cross-polytope $\Xi_d$ equals $(1 + X)^d \in \mathbb{Z}[X]$
(`Example 1.2`). -/
@[simp, grind =]
theorem hStarPoly_crossPolytope (d : ℕ) :
    LatticePolytope.hStarPoly (crossPolytope d) = (1 + Polynomial.X) ^ d :=
  LatticePolytope.hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries
    (affineDim_crossPolytope d) (h := (1 + Polynomial.X) ^ d)
    (by
      refine Polynomial.natDegree_pow_le.trans ?_
      rw [add_comm, Polynomial.natDegree_add_one, Polynomial.natDegree_X, mul_one])
    (by
      have hmap : (((1 + Polynomial.X : Polynomial ℤ).map (Int.castRingHom ℝ) ^ d :
          Polynomial ℝ) : PowerSeries ℝ) =
          (1 + PowerSeries.X : PowerSeries ℝ) ^ d := by
        simp [Polynomial.coe_X]
      rw [← Polynomial.map_pow] at hmap
      simpa [hmap] using one_sub_X_pow_mul_ehrhartSeries_crossPolytope d)

end CrossRefinedAndClassical

end Papers.arxiv_2206_15029
