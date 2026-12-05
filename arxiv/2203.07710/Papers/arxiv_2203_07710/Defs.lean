module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragan Stankov, "The number of
   nonunimodular roots of a reciprocal polynomial", arXiv:2203.07710,
   https://arxiv.org/abs/2203.07710. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import PaperLib.Analysis.Polynomial.ErdosTuran.Discrepancy
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Core Definitions and Algebraic Preliminaries

This module defines the root-counting quantities $I(P)$, $U(P)$, $E(P)$, and $C(P)$, the
reciprocal polynomial sequence $P_{2n+2l}$ of Stankov (`arXiv:2203.07710`, eq. (1)), the
envelope function $E(t)$ (eq. (6)), the central cosine polynomial $f_2(t)$ (eq. (7)), the
limit ratio $LC(P_{2n+2l})$, the Boyd--Mossinghoff polynomials $P_{A,B}(x,y)$, and the open
conjectures of the paper. It establishes basic root-counting identities, degree/reciprocity
properties of $P_{2n+2l}$, the unit-circle evaluation formula, and a uniform bound on the
Erdős--Turán ratio $L(P_{2n+2l})$.
-/

public section

namespace Papers.arxiv_2203_07710

open Polynomial Complex Real Finset Filter MeasureTheory
open scoped Topology BigOperators

/-! ### Root Counts and Nonunimodular Ratio -/

/-- Number of complex roots of `P` with modulus strictly less than `1`, counted with
multiplicities ($I(P)$). -/
noncomputable def innerRootCount (P : ℂ[X]) : ℕ :=
  @Multiset.countP ℂ (fun z ↦ ‖z‖ < 1) (Classical.decPred _) P.roots

/-- Number of complex roots of `P` with modulus equal to `1`, counted with multiplicities
($U(P)$). -/
noncomputable def unimodularRootCount (P : ℂ[X]) : ℕ :=
  @Multiset.countP ℂ (fun z ↦ ‖z‖ = 1) (Classical.decPred _) P.roots

/-- Number of complex roots of `P` with modulus strictly greater than `1`, counted with
multiplicities ($E(P)$). -/
noncomputable def outerRootCount (P : ℂ[X]) : ℕ :=
  @Multiset.countP ℂ (fun z ↦ 1 < ‖z‖) (Classical.decPred _) P.roots

/-- Ratio of the number of nonunimodular complex roots of `P` to its degree:
$C(P) = (I(P) + E(P)) / \deg(P)$. -/
noncomputable def nonunimodularRatio (P : ℂ[X]) : ℝ :=
  ((innerRootCount P + outerRootCount P : ℕ) : ℝ) / (P.natDegree : ℝ)

/-- Unfolding lemma for `innerRootCount`. -/
theorem innerRootCount_eq (P : ℂ[X]) :
    innerRootCount P = @Multiset.countP ℂ (fun z ↦ ‖z‖ < 1) (Classical.decPred _) P.roots := by
  unfold innerRootCount; rfl

/-- Unfolding lemma for `unimodularRootCount`. -/
theorem unimodularRootCount_eq (P : ℂ[X]) :
    unimodularRootCount P = @Multiset.countP ℂ (fun z ↦ ‖z‖ = 1) (Classical.decPred _) P.roots := by
  unfold unimodularRootCount; rfl

/-- Unfolding lemma for `outerRootCount`. -/
theorem outerRootCount_eq (P : ℂ[X]) :
    outerRootCount P = @Multiset.countP ℂ (fun z ↦ 1 < ‖z‖) (Classical.decPred _) P.roots := by
  unfold outerRootCount; rfl

/-- Unfolding lemma for `nonunimodularRatio`. -/
theorem nonunimodularRatio_eq (P : ℂ[X]) :
    nonunimodularRatio P =
      ((innerRootCount P + outerRootCount P : ℕ) : ℝ) / (P.natDegree : ℝ) := by
  unfold nonunimodularRatio; rfl

/-- For every complex polynomial `P`, $I(P) + U(P) + E(P) = \deg(P)$. -/
theorem innerRootCount_add_unimodularRootCount_add_outerRootCount (P : ℂ[X]) :
    innerRootCount P + unimodularRootCount P + outerRootCount P = P.natDegree := by
  classical
  have hcard : P.roots.card = P.natDegree := (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  rw [← hcard, innerRootCount_eq, unimodularRootCount_eq, outerRootCount_eq]
  have htrich : ∀ s : Multiset ℂ,
      @Multiset.countP ℂ (fun z ↦ ‖z‖ < 1) (Classical.decPred _) s +
      @Multiset.countP ℂ (fun z ↦ ‖z‖ = 1) (Classical.decPred _) s +
      @Multiset.countP ℂ (fun z ↦ 1 < ‖z‖) (Classical.decPred _) s = s.card := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.countP_cons, Multiset.card_cons]
      rcases lt_trichotomy ‖a‖ 1 with hlt | heq | hgt
      · have h1 : ¬ ‖a‖ = 1 := ne_of_lt hlt
        have h2 : ¬ 1 < ‖a‖ := not_lt_of_gt hlt
        simp only [hlt, h1, h2, ↓reduceIte]; omega
      · simp only [heq, lt_irrefl, ↓reduceIte]; omega
      · have h1 : ¬ ‖a‖ < 1 := not_lt_of_gt hgt
        have h2 : ¬ ‖a‖ = 1 := ne_of_gt hgt
        simp only [h1, h2, hgt, ↓reduceIte]; omega
  exact htrich P.roots

/-- For a nonzero self-reciprocal polynomial `P : ℂ[X]`, $I(P) = E(P)$. -/
theorem innerRootCount_eq_outerRootCount_of_isSelfReciprocal {P : ℂ[X]}
    (hrec : P.IsSelfReciprocal) (hP : P ≠ 0) :
    innerRootCount P = outerRootCount P := by
  classical
  have h0 : P.coeff 0 ≠ 0 := hrec.coeff_zero_ne_zero hP
  have hne0 : ∀ z ∈ P.roots, z ≠ 0 := fun z hz h0z ↦ by
    subst h0z
    exact h0 (by simpa [Polynomial.IsRoot, Polynomial.coeff_zero_eq_eval_zero] using
      (Polynomial.mem_roots hP).mp hz)
  have hroots : P.roots = P.roots.map Inv.inv := by
    ext z
    rw [Polynomial.count_roots]
    by_cases hz : z = 0
    · subst hz
      have hrm0 : P.rootMultiplicity 0 = 0 :=
        Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hr ↦
          absurd (by simpa [Polynomial.IsRoot, Polynomial.coeff_zero_eq_eval_zero] using hr) h0
      rw [hrm0, eq_comm, Multiset.count_eq_zero]
      intro hmem
      rcases Multiset.mem_map.mp hmem with ⟨w, hw, hw0⟩
      exact hne0 w hw (inv_eq_zero.mp hw0)
    · have hcnt : Multiset.count z (P.roots.map Inv.inv) = Multiset.count z⁻¹ P.roots := by
        conv_lhs => rw [← inv_inv z]
        exact Multiset.count_map_eq_count' Inv.inv P.roots inv_injective z⁻¹
      rw [hcnt, Polynomial.count_roots]
      have hrev := Polynomial.rootMultiplicity_reverse P (inv_ne_zero hz)
      rw [hrec.reverse_eq, inv_inv] at hrev
      exact hrev
  rw [innerRootCount_eq, outerRootCount_eq]
  conv_lhs => rw [hroots]
  rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
  congr 1
  refine Multiset.filter_congr fun z hz ↦ ?_
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr (hne0 z hz)
  simp only [norm_inv]
  exact inv_lt_one_iff₀.trans ⟨fun h ↦ h.elim (fun hle ↦ by linarith) id, Or.inr⟩

/-- For a polynomial `P : ℂ[X]` of positive degree, $C(P) = 1 - U(P) / \deg(P)$. -/
theorem nonunimodularRatio_eq_one_sub_unimodular {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree) :
    nonunimodularRatio P = 1 - (unimodularRootCount P : ℝ) / (P.natDegree : ℝ) := by
  have hsum := innerRootCount_add_unimodularRootCount_add_outerRootCount P
  have hd : (P.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [nonunimodularRatio_eq]
  have hnat : (innerRootCount P + outerRootCount P : ℕ) + unimodularRootCount P = P.natDegree := by
    omega
  have hcast : ((innerRootCount P + outerRootCount P : ℕ) : ℝ) =
      (P.natDegree : ℝ) - (unimodularRootCount P : ℝ) := by
    have := congr_arg (Nat.cast (R := ℝ)) hnat
    push_cast at this ⊢
    linarith
  rw [hcast, sub_div, div_self hd]

/-- For a self-reciprocal polynomial `P : ℂ[X]` of even positive degree $2m$,
$C(P) = E(P) / m$. -/
theorem nonunimodularRatio_eq_outer_div_half {P : ℂ[X]} {m : ℕ}
    (hrec : P.IsSelfReciprocal) (hdeg : P.natDegree = 2 * m) (hm : 1 ≤ m) :
    nonunimodularRatio P = (outerRootCount P : ℝ) / (m : ℝ) := by
  have hP : P ≠ 0 := by
    intro h0; subst h0; simp at hdeg; omega
  have heq := innerRootCount_eq_outerRootCount_of_isSelfReciprocal hrec hP
  rw [nonunimodularRatio_eq, heq, hdeg]
  push_cast
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-! ### The Reciprocal Polynomial Sequence $P_{2n+2l}$ -/

/-- Left-hand polynomial $B(x) = \sum_{j=0}^l b_j (x^{2n+l+j} + x^{l-j})$ in eq. (2). -/
noncomputable def seqPolyLeft (l : ℕ) (b : ℕ → ℤ) (n : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (l + 1), C (b j) * (X ^ (2 * n + l + j) + X ^ (l - j))

/-- Right-hand polynomial $A(x) = -(a_0 x^{n+l} + \sum_{j=1}^k a_j (x^{n+l+j} + x^{n+l-j}))$
in eq. (2). -/
noncomputable def seqPolyRight (k l : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℤ[X] :=
  -(C (a 0) * X ^ (n + l) +
    ∑ j ∈ Finset.Icc 1 k, C (a j) * (X ^ (n + l + j) + X ^ (n + l - j)))

/-- The reciprocal polynomial sequence $P_{2n+2l}(x)$ from eq. (1):
$$P_{2n+2l}(x) = x^{n+l}\left(\sum_{j=0}^l b_j(x^{n+j} + x^{-(n+j)}) + a_0 +
  \sum_{j=1}^k a_j(x^j + x^{-j})\right).$$ -/
noncomputable def seqPoly (k l : ℕ) (a b : ℕ → ℤ) (n : ℕ) : ℤ[X] :=
  seqPolyLeft l b n - seqPolyRight k l a n

/-- Unfolding lemma for `seqPolyLeft`. -/
theorem seqPolyLeft_eq (l : ℕ) (b : ℕ → ℤ) (n : ℕ) :
    seqPolyLeft l b n =
      ∑ j ∈ Finset.range (l + 1), C (b j) * (X ^ (2 * n + l + j) + X ^ (l - j)) := by
  unfold seqPolyLeft; rfl

/-- Unfolding lemma for `seqPolyRight`. -/
theorem seqPolyRight_eq (k l : ℕ) (a : ℕ → ℤ) (n : ℕ) :
    seqPolyRight k l a n =
      -(C (a 0) * X ^ (n + l) +
        ∑ j ∈ Finset.Icc 1 k, C (a j) * (X ^ (n + l + j) + X ^ (n + l - j))) := by
  unfold seqPolyRight; rfl

/-- Unfolding lemma for `seqPoly`. -/
theorem seqPoly_eq (k l : ℕ) (a b : ℕ → ℤ) (n : ℕ) :
    seqPoly k l a b n = seqPolyLeft l b n - seqPolyRight k l a n := by
  unfold seqPoly; rfl

/-- Expanded sum formula for `seqPoly`. -/
theorem seqPoly_eq_sum (k l : ℕ) (a b : ℕ → ℤ) (n : ℕ) :
    seqPoly k l a b n =
      (∑ j ∈ Finset.range (l + 1), C (b j) * (X ^ (2 * n + l + j) + X ^ (l - j))) +
      C (a 0) * X ^ (n + l) +
      ∑ j ∈ Finset.Icc 1 k, C (a j) * (X ^ (n + l + j) + X ^ (n + l - j)) := by
  rw [seqPoly_eq, seqPolyLeft_eq, seqPolyRight_eq]
  ring

/-- Helper polynomial $Q_b(x) = \sum_{j=0}^l b_j x^j$. -/
noncomputable def peripheralPoly (l : ℕ) (b : ℕ → ℤ) : ℤ[X] :=
  ∑ j ∈ Finset.range (l + 1), C (b j) * X ^ j

/-- Unfolding lemma for `peripheralPoly`. -/
theorem peripheralPoly_eq (l : ℕ) (b : ℕ → ℤ) :
    peripheralPoly l b = ∑ j ∈ Finset.range (l + 1), C (b j) * X ^ j := by
  unfold peripheralPoly; rfl

/-- When $b_j = b_{l-j}$ for all $j \le l$, the left-hand polynomial factors as
$B(x) = (x^{2n+l} + 1) \sum_{j=0}^l b_j x^j$. -/
theorem seqPolyLeft_eq_mul_peripheralPoly {l : ℕ} {b : ℕ → ℤ}
    (hb : ∀ j ≤ l, b j = b (l - j)) (n : ℕ) :
    seqPolyLeft l b n = (X ^ (2 * n + l) + 1) * peripheralPoly l b := by
  rw [seqPolyLeft_eq, peripheralPoly_eq]
  have hsplit : ∑ j ∈ Finset.range (l + 1), C (b j) * (X ^ (2 * n + l + j) + X ^ (l - j)) =
      (∑ j ∈ Finset.range (l + 1), C (b j) * X ^ (2 * n + l + j)) +
      (∑ j ∈ Finset.range (l + 1), C (b j) * X ^ (l - j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  have h1 : ∑ j ∈ Finset.range (l + 1), C (b j) * X ^ (2 * n + l + j) =
      X ^ (2 * n + l) * ∑ j ∈ Finset.range (l + 1), C (b j) * X ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
  have h2 : ∑ j ∈ Finset.range (l + 1), C (b j) * X ^ (l - j) =
      ∑ j ∈ Finset.range (l + 1), C (b j) * X ^ j := by
    calc ∑ j ∈ Finset.range (l + 1), C (b j) * X ^ (l - j)
        = ∑ j ∈ Finset.range (l + 1), C (b (l - j)) * X ^ (l - j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hb j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      _ = ∑ j ∈ Finset.range (l + 1), C (b j) * X ^ j :=
          Finset.sum_range_reflect (fun j ↦ C (b j) * X ^ j) (l + 1)
  rw [h1, h2]; ring

/-- Degree upper bound: $\deg(P_{2n+2l}) \le 2n + 2l$ whenever $k < n$. -/
theorem seqPoly_natDegree_le {k l n : ℕ} {a b : ℕ → ℤ} (hn : k < n) :
    (seqPoly k l a b n).natDegree ≤ 2 * n + 2 * l := by
  rw [seqPoly_eq_sum]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
      have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_X_pow_le _).trans (by omega)
      · exact (Polynomial.natDegree_X_pow_le _).trans (by omega)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le _).trans (by omega))
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_X_pow_le _).trans (by omega)
    · exact (Polynomial.natDegree_X_pow_le _).trans (by omega)

/-- Leading coefficient formula for `seqPoly` at degree $2n + 2l$ when $k < n$. -/
theorem seqPoly_coeff_top {k l n : ℕ} {a b : ℕ → ℤ} (hn : k < n) :
    (seqPoly k l a b n).coeff (2 * n + 2 * l) = b l := by
  rw [seqPoly_eq_sum, ← lcoeff_apply, map_add, map_add, map_sum, map_sum]
  simp only [lcoeff_apply]
  have hmid : (C (a 0) * X ^ (n + l)).coeff (2 * n + 2 * l) = 0 := by
    rw [coeff_C_mul_X_pow, ite_eq_right_iff]; omega
  have hright : ∑ j ∈ Finset.Icc 1 k,
      (C (a j) * (X ^ (n + l + j) + X ^ (n + l - j))).coeff (2 * n + 2 * l) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    rw [mul_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    simp [show ¬ 2 * n + 2 * l = n + l + j by omega,
      show ¬ 2 * n + 2 * l = n + l - j by omega]
  have hleft : ∑ j ∈ Finset.range (l + 1),
      (C (b j) * (X ^ (2 * n + l + j) + X ^ (l - j))).coeff (2 * n + 2 * l) = b l := by
    rw [Finset.sum_eq_single l]
    · rw [mul_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
        ite_eq_left_iff.mpr (fun h ↦ absurd (show 2 * n + 2 * l = 2 * n + l + l by omega) h),
        ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
    · intro j hj hne
      have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
        add_zero]
    · intro hl; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self l)) hl
  rw [hleft, hmid, hright, add_zero, add_zero]

/-- Constant term formula for `seqPoly` when $k < n$. -/
theorem seqPoly_coeff_zero {k l n : ℕ} {a b : ℕ → ℤ} (hn : k < n) :
    (seqPoly k l a b n).coeff 0 = b l := by
  rw [seqPoly_eq_sum, ← lcoeff_apply, map_add, map_add, map_sum, map_sum]
  simp only [lcoeff_apply]
  have hmid : (C (a 0) * X ^ (n + l)).coeff 0 = 0 := by
    rw [coeff_C_mul_X_pow, ite_eq_right_iff]; omega
  have hright : ∑ j ∈ Finset.Icc 1 k,
      (C (a j) * (X ^ (n + l + j) + X ^ (n + l - j))).coeff 0 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hne1 : (0 : ℕ) ≠ n + l + j := by omega
    have hne2 : (0 : ℕ) ≠ n + l - j := by omega
    rw [mul_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    simp only [hne1, hne2, ↓reduceIte, add_zero]
  have hleft : ∑ j ∈ Finset.range (l + 1),
      (C (b j) * (X ^ (2 * n + l + j) + X ^ (l - j))).coeff 0 = b l := by
    rw [Finset.sum_eq_single l]
    · rw [mul_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd (show (0 : ℕ) = l - l by omega) h), zero_add]
    · intro j hj hne
      have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
        add_zero]
    · intro hl; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self l)) hl
  rw [hleft, hmid, hright, add_zero, add_zero]

/-- Exact degree of `seqPoly`: $\deg(P_{2n+2l}) = 2n + 2l$ when $k < n$ and $b_l \ne 0$. -/
theorem seqPoly_natDegree {k l n : ℕ} {a b : ℕ → ℤ} (hn : k < n) (hbl : b l ≠ 0) :
    (seqPoly k l a b n).natDegree = 2 * n + 2 * l :=
  le_antisymm (seqPoly_natDegree_le hn)
    (Polynomial.le_natDegree_of_ne_zero (by rw [seqPoly_coeff_top hn]; exact hbl))

/-- Leading coefficient of `seqPoly` is $b_l$ when $k < n$ and $b_l \ne 0$. -/
theorem seqPoly_leadingCoeff {k l n : ℕ} {a b : ℕ → ℤ} (hn : k < n) (hbl : b l ≠ 0) :
    (seqPoly k l a b n).leadingCoeff = b l := by
  rw [Polynomial.leadingCoeff, seqPoly_natDegree hn hbl, seqPoly_coeff_top hn]

/-- `seqPoly` is monic when $k < n$ and $b_l = 1$. -/
theorem seqPoly_monic {k l n : ℕ} {a b : ℕ → ℤ} (hn : k < n) (hbl : b l = 1) :
    (seqPoly k l a b n).Monic := by
  rw [Polynomial.Monic, seqPoly_leadingCoeff hn (by omega), hbl]

/-- `seqPoly` is self-reciprocal when $k < n$ and $b_l \ne 0$. -/
theorem seqPoly_isSelfReciprocal {k l n : ℕ} {a b : ℕ → ℤ} (hn : k < n) (hbl : b l ≠ 0) :
    (seqPoly k l a b n).IsSelfReciprocal := by
  rw [Polynomial.isSelfReciprocal_iff_coeff, seqPoly_natDegree hn hbl]
  intro m hm
  have hcoeff : ∀ r : ℕ, (seqPoly k l a b n).coeff r =
      (∑ j ∈ Finset.range (l + 1),
        (C (b j) * (X ^ (2 * n + l + j) + X ^ (l - j))).coeff r) +
      (C (a 0) * X ^ (n + l)).coeff r +
      ∑ j ∈ Finset.Icc 1 k, (C (a j) * (X ^ (n + l + j) + X ^ (n + l - j))).coeff r := fun r ↦ by
    rw [seqPoly_eq_sum, ← lcoeff_apply, map_add, map_add, map_sum, map_sum]
    simp only [lcoeff_apply]
  rw [hcoeff m, hcoeff (2 * n + 2 * l - m)]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_add, coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
        coeff_C_mul_X_pow, coeff_C_mul_X_pow]
      have h1 : (m = 2 * n + l + j) ↔ (2 * n + 2 * l - m = l - j) := by omega
      have h2 : (m = l - j) ↔ (2 * n + 2 * l - m = 2 * n + l + j) := by omega
      simp only [h1, h2]; ring
    · rw [coeff_C_mul_X_pow, coeff_C_mul_X_pow]
      have h0 : (m = n + l) ↔ (2 * n + 2 * l - m = n + l) := by omega
      simp only [h0]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    rw [mul_add, coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
      coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    have h1 : (m = n + l + j) ↔ (2 * n + 2 * l - m = n + l - j) := by omega
    have h2 : (m = n + l - j) ↔ (2 * n + 2 * l - m = n + l + j) := by omega
    simp only [h1, h2]; ring

/-- Uniform upper bound on the $\ell^1$ norm of `seqPoly` mapped to $\mathbb{C}[X]$. -/
theorem seqPoly_l1Norm_le (k l : ℕ) (a b : ℕ → ℤ) (n : ℕ) :
    ((seqPoly k l a b n).map (Int.castRingHom ℂ)).l1Norm ≤
      2 * (∑ j ∈ Finset.range (l + 1), |(b j : ℝ)|) + |(a 0 : ℝ)| +
      2 * (∑ j ∈ Finset.Icc 1 k, |(a j : ℝ)|) := by
  have hmap : (seqPoly k l a b n).map (Int.castRingHom ℂ) =
      (∑ j ∈ Finset.range (l + 1),
        C ((b j : ℤ) : ℂ) * (X ^ (2 * n + l + j) + X ^ (l - j))) +
      C ((a 0 : ℤ) : ℂ) * X ^ (n + l) +
      ∑ j ∈ Finset.Icc 1 k,
        C ((a j : ℤ) : ℂ) * (X ^ (n + l + j) + X ^ (n + l - j)) := by
    rw [seqPoly_eq_sum]
    simp [Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X]
  rw [hmap]
  have hCX : ∀ (c : ℤ) (m : ℕ), (C (c : ℂ) * X ^ m).l1Norm = |(c : ℝ)| := fun c m ↦ by
    rw [Polynomial.l1Norm_mul_X_pow, Polynomial.l1Norm_C, Complex.norm_intCast]
  have hpair : ∀ (c : ℤ) (m₁ m₂ : ℕ),
      (C (c : ℂ) * (X ^ m₁ + X ^ m₂)).l1Norm ≤ 2 * |(c : ℝ)| := fun c m₁ m₂ ↦ by
    rw [mul_add]
    calc (C (c : ℂ) * X ^ m₁ + C (c : ℂ) * X ^ m₂).l1Norm
        ≤ (C (c : ℂ) * X ^ m₁).l1Norm + (C (c : ℂ) * X ^ m₂).l1Norm :=
          Polynomial.l1Norm_add_le _ _
      _ = |(c : ℝ)| + |(c : ℝ)| := by rw [hCX, hCX]
      _ = 2 * |(c : ℝ)| := by ring
  have h1 : (∑ j ∈ Finset.range (l + 1),
        C ((b j : ℤ) : ℂ) * (X ^ (2 * n + l + j) + X ^ (l - j))).l1Norm ≤
      2 * ∑ j ∈ Finset.range (l + 1), |(b j : ℝ)| := by
    rw [Finset.mul_sum]
    exact (Polynomial.l1Norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hpair (b j) _ _)
  have h2 : (C ((a 0 : ℤ) : ℂ) * X ^ (n + l)).l1Norm ≤ |(a 0 : ℝ)| := (hCX (a 0) _).le
  have h3 : (∑ j ∈ Finset.Icc 1 k,
        C ((a j : ℤ) : ℂ) * (X ^ (n + l + j) + X ^ (n + l - j))).l1Norm ≤
      2 * ∑ j ∈ Finset.Icc 1 k, |(a j : ℝ)| := by
    rw [Finset.mul_sum]
    exact (Polynomial.l1Norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hpair (a j) _ _)
  exact (Polynomial.l1Norm_add_le _ _).trans
    (add_le_add ((Polynomial.l1Norm_add_le _ _).trans (add_le_add h1 h2)) h3)

/-- Uniform upper bound on the Erdős--Turán ratio $L(P_{2n+2l})$ for all $n > k$ when
$b_l \ne 0$. -/
theorem seqPoly_erdosTuranRatio_le {k l n : ℕ} {a b : ℕ → ℤ} (hn : k < n) (hbl : b l ≠ 0) :
    ((seqPoly k l a b n).map (Int.castRingHom ℂ)).erdosTuranRatio ≤
      (2 * (∑ j ∈ Finset.range (l + 1), |(b j : ℝ)|) + |(a 0 : ℝ)| +
        2 * (∑ j ∈ Finset.Icc 1 k, |(a j : ℝ)|)) / |(b l : ℝ)| := by
  set P := (seqPoly k l a b n).map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hdeg : P.natDegree = 2 * n + 2 * l := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, seqPoly_natDegree hn hbl]
  have hlc : P.leadingCoeff = (b l : ℂ) := by
    rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_map, seqPoly_coeff_top hn]; rfl
  have hc0 : P.coeff 0 = (b l : ℂ) := by
    rw [Polynomial.coeff_map, seqPoly_coeff_zero hn]; rfl
  have hbl_pos : 0 < |(b l : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hbl)
  rw [Polynomial.erdosTuranRatio_def, hc0, hlc, Complex.norm_intCast,
    Real.sqrt_mul_self (abs_nonneg _)]
  exact div_le_div_of_nonneg_right (seqPoly_l1Norm_le k l a b n) hbl_pos.le

/-! ### Envelope Function, Central Cosine Polynomial, and Unit-Circle Formula -/

/-- Envelope function $E(t)$ defined in eq. (6) (`LimitRatio.tex:309-314`). -/
noncomputable def envelope (l : ℕ) (b : ℕ → ℤ) (t : ℝ) : ℝ :=
  if Even l then
    (∑ j ∈ Finset.range (l / 2), 2 * (b j : ℝ) * Real.cos (((l : ℝ) / 2 - j) * t)) +
      (b (l / 2) : ℝ)
  else
    ∑ j ∈ Finset.range ((l + 1) / 2), 2 * (b j : ℝ) * Real.cos (((l : ℝ) / 2 - j) * t)

/-- Central cosine polynomial $f_2(t) = -a_0/2 - \sum_{j=1}^k a_j \cos(jt)$ from eq. (7). -/
noncomputable def centralCos (k : ℕ) (a : ℕ → ℤ) (t : ℝ) : ℝ :=
  -(a 0 : ℝ) / 2 - ∑ j ∈ Finset.Icc 1 k, (a j : ℝ) * Real.cos (j * t)

/-- Unfolding lemma for `envelope`. -/
theorem envelope_eq (l : ℕ) (b : ℕ → ℤ) (t : ℝ) :
    envelope l b t =
      if Even l then
        (∑ j ∈ Finset.range (l / 2), 2 * (b j : ℝ) * Real.cos (((l : ℝ) / 2 - j) * t)) +
          (b (l / 2) : ℝ)
      else
        ∑ j ∈ Finset.range ((l + 1) / 2),
          2 * (b j : ℝ) * Real.cos (((l : ℝ) / 2 - j) * t) := by
  unfold envelope; rfl

/-- Unfolding lemma for `centralCos`. -/
theorem centralCos_eq (k : ℕ) (a : ℕ → ℤ) (t : ℝ) :
    centralCos k a t =
      -(a 0 : ℝ) / 2 - ∑ j ∈ Finset.Icc 1 k, (a j : ℝ) * Real.cos (j * t) := by
  unfold centralCos; rfl

private lemma continuous_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hcont : Continuous (fun t ↦ f a t + ∑ i ∈ s, f i t) :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using hcont

/-- Continuity of `envelope l b`. -/
theorem continuous_envelope (l : ℕ) (b : ℕ → ℤ) : Continuous (envelope l b) := by
  unfold envelope
  split_ifs
  · exact (continuous_sum_real _ _ fun j _ ↦ by fun_prop).add continuous_const
  · exact continuous_sum_real _ _ fun j _ ↦ by fun_prop

/-- Continuity of `centralCos k a`. -/
theorem continuous_centralCos (k : ℕ) (a : ℕ → ℤ) : Continuous (centralCos k a) := by
  unfold centralCos
  exact continuous_const.sub (continuous_sum_real _ _ fun j _ ↦ by fun_prop)

/-- Unified symmetric sum form of the envelope: when $b_j = b_{l-j}$ for all $j \le l$,
$$E(t) = \sum_{j=0}^l b_j \cos((j - l/2)t).$$ -/
theorem envelope_eq_sum_cos {l : ℕ} {b : ℕ → ℤ} (hb : ∀ j ≤ l, b j = b (l - j)) (t : ℝ) :
    envelope l b t =
      ∑ j ∈ Finset.range (l + 1), (b j : ℝ) * Real.cos (((j : ℝ) - (l : ℝ) / 2) * t) := by
  rcases Nat.even_or_odd l with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    rw [envelope_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv]
    have hsplit : ∑ j ∈ Finset.range (m + m + 1),
          (b j : ℝ) * Real.cos (((j : ℝ) - ((m + m : ℕ) : ℝ) / 2) * t) =
        (∑ j ∈ Finset.range m,
          (b j : ℝ) * Real.cos (((j : ℝ) - (m : ℝ)) * t)) +
        (b m : ℝ) +
        (∑ j ∈ Finset.range m,
          (b (m + 1 + j) : ℝ) * Real.cos ((((m + 1 + j : ℕ) : ℝ) - (m : ℝ)) * t)) := by
      have hm_cast : ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
      simp_rw [hm_cast]
      rw [show m + m + 1 = (m + 1) + m by omega, Finset.sum_range_add, Finset.sum_range_succ]
      simp only [sub_self, zero_mul, Real.cos_zero, mul_one]
    rw [hsplit]
    have hrefl : ∑ j ∈ Finset.range m,
          (b (m + 1 + j) : ℝ) * Real.cos ((((m + 1 + j : ℕ) : ℝ) - (m : ℝ)) * t) =
        ∑ j ∈ Finset.range m, (b j : ℝ) * Real.cos (((m : ℝ) - (j : ℝ)) * t) := by
      rw [← Finset.sum_range_reflect (fun j ↦ (b j : ℝ) * Real.cos (((m : ℝ) - (j : ℝ)) * t)) m]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hidx : m + 1 + j = (m + m) - (m - 1 - j) := by omega
      rw [hidx, ← hb (m - 1 - j) (by omega)]
      congr 1; congr 1
      have h1 : (((m + m - (m - 1 - j) : ℕ) : ℝ) - (m : ℝ)) =
          ((m : ℝ) - ((m - 1 - j : ℕ) : ℝ)) := by
        have hle : m - 1 - j ≤ m + m := by omega
        rw [Nat.cast_sub hle, Nat.cast_sub (by omega : j ≤ m - 1),
          Nat.cast_sub (by omega : 1 ≤ m)]
        push_cast; ring
      rw [h1]
    have hcos : ∑ j ∈ Finset.range m, (b j : ℝ) * Real.cos (((j : ℝ) - (m : ℝ)) * t) =
        ∑ j ∈ Finset.range m, (b j : ℝ) * Real.cos (((m : ℝ) - (j : ℝ)) * t) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show ((j : ℝ) - (m : ℝ)) * t = -(((m : ℝ) - (j : ℝ)) * t) by ring, Real.cos_neg]
    have hm_cast : ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
    simp_rw [hm_cast]
    rw [hrefl, hcos]
    have h2 : ∑ j ∈ Finset.range m, 2 * (b j : ℝ) * Real.cos (((m : ℝ) - (j : ℝ)) * t) =
        2 * ∑ j ∈ Finset.range m, (b j : ℝ) * Real.cos (((m : ℝ) - (j : ℝ)) * t) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2]; ring
  · have hodd : ¬ Even (2 * m + 1) := by
      rintro ⟨r, hr⟩; omega
    rw [envelope_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hdiv]
    have hsplit : ∑ j ∈ Finset.range (2 * m + 1 + 1),
          (b j : ℝ) * Real.cos (((j : ℝ) - ((2 * m + 1 : ℕ) : ℝ) / 2) * t) =
        (∑ j ∈ Finset.range (m + 1),
          (b j : ℝ) * Real.cos (((j : ℝ) - ((2 * m + 1 : ℕ) : ℝ) / 2) * t)) +
        ∑ j ∈ Finset.range (m + 1),
          (b (m + 1 + j) : ℝ) *
            Real.cos ((((m + 1 + j : ℕ) : ℝ) - ((2 * m + 1 : ℕ) : ℝ) / 2) * t) := by
      rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
    rw [hsplit]
    have hrefl : ∑ j ∈ Finset.range (m + 1),
          (b (m + 1 + j) : ℝ) *
            Real.cos ((((m + 1 + j : ℕ) : ℝ) - ((2 * m + 1 : ℕ) : ℝ) / 2) * t) =
        ∑ j ∈ Finset.range (m + 1),
          (b j : ℝ) * Real.cos ((((2 * m + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t) := by
      rw [← Finset.sum_range_reflect
        (fun j ↦ (b j : ℝ) * Real.cos ((((2 * m + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t)) (m + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m + 1 := Finset.mem_range.mp hj
      have hidx : m + 1 + j = (2 * m + 1) - (m - j) := by omega
      have hsub : m + 1 - 1 - j = m - j := by omega
      rw [hsub, hidx, ← hb (m - j) (by omega)]
      congr 1; congr 1
      have h1 : (((2 * m + 1 - (m - j) : ℕ) : ℝ) - ((2 * m + 1 : ℕ) : ℝ) / 2) =
          (((2 * m + 1 : ℕ) : ℝ) / 2 - ((m - j : ℕ) : ℝ)) := by
        rw [Nat.cast_sub (by omega : m - j ≤ 2 * m + 1), Nat.cast_sub (by omega : j ≤ m)]
        push_cast; ring
      rw [h1]
    have hcos : ∑ j ∈ Finset.range (m + 1),
          (b j : ℝ) * Real.cos (((j : ℝ) - ((2 * m + 1 : ℕ) : ℝ) / 2) * t) =
        ∑ j ∈ Finset.range (m + 1),
          (b j : ℝ) * Real.cos ((((2 * m + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show ((j : ℝ) - ((2 * m + 1 : ℕ) : ℝ) / 2) * t =
          -((((2 * m + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t) by ring, Real.cos_neg]
    rw [hrefl, hcos]
    have h2 : ∑ j ∈ Finset.range (m + 1),
          2 * (b j : ℝ) * Real.cos ((((2 * m + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t) =
        2 * ∑ j ∈ Finset.range (m + 1),
          (b j : ℝ) * Real.cos ((((2 * m + 1 : ℕ) : ℝ) / 2 - (j : ℝ)) * t) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2]; ring

/-- Unit-circle evaluation of `peripheralPoly`: when $b_j = b_{l-j}$ for all $j \le l$,
$$\sum_{j=0}^l b_j e^{ijt} = e^{i(l/2)t} E(t).$$ -/
theorem eval_exp_peripheralPoly {l : ℕ} {b : ℕ → ℤ}
    (hb : ∀ j ≤ l, b j = b (l - j)) (t : ℝ) :
    ((peripheralPoly l b).map (Int.castRingHom ℂ)).eval (Complex.exp (t * Complex.I)) =
      Complex.exp (((l : ℝ) / 2 * t : ℝ) * Complex.I) * (envelope l b t : ℂ) := by
  rw [peripheralPoly_eq, envelope_eq_sum_cos hb t]
  have heval : ((∑ j ∈ Finset.range (l + 1), C (b j) * X ^ j).map (Int.castRingHom ℂ)).eval
        (Complex.exp (t * Complex.I)) =
      ∑ j ∈ Finset.range (l + 1), (b j : ℂ) * Complex.exp (t * Complex.I) ^ j := by
    rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Polynomial.coe_evalRingHom]
  rw [heval]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
  have hexp_sum : ∑ j ∈ Finset.range (l + 1),
        (b j : ℂ) * Complex.exp (t * Complex.I) ^ j =
      Complex.exp (((l : ℝ) / 2 * t : ℝ) * Complex.I) *
        ∑ j ∈ Finset.range (l + 1),
          (b j : ℂ) * Complex.exp ((((j : ℝ) - (l : ℝ) / 2) * t : ℝ) * Complex.I) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    calc (b j : ℂ) * Complex.exp (↑j * (↑t * I))
        = (b j : ℂ) * (Complex.exp (((l : ℝ) / 2 * t : ℝ) * I) *
            Complex.exp ((((j : ℝ) - (l : ℝ) / 2) * t : ℝ) * I)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
      _ = Complex.exp (((l : ℝ) / 2 * t : ℝ) * I) *
            ((b j : ℂ) * Complex.exp ((((j : ℝ) - (l : ℝ) / 2) * t : ℝ) * I)) := by ring
  rw [hexp_sum]
  have hconj : ∑ j ∈ Finset.range (l + 1),
        (b j : ℂ) * Complex.exp ((((j : ℝ) - (l : ℝ) / 2) * t : ℝ) * I) =
      ∑ j ∈ Finset.range (l + 1),
        (b j : ℂ) * Complex.exp (-((((j : ℝ) - (l : ℝ) / 2) * t : ℝ) * I)) := by
    rw [← Finset.sum_range_reflect
      (fun j ↦ (b j : ℂ) * Complex.exp (-((((j : ℝ) - (l : ℝ) / 2) * t : ℝ) * I))) (l + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : l + 1 - 1 - j = l - j := by omega
    rw [hsub, ← hb j hjl]
    congr 2
    rw [Nat.cast_sub hjl]
    push_cast; ring
  have h2 : 2 * ∑ j ∈ Finset.range (l + 1),
        (b j : ℂ) * Complex.exp ((((j : ℝ) - (l : ℝ) / 2) * t : ℝ) * I) =
      2 * ∑ j ∈ Finset.range (l + 1),
        (b j : ℂ) * (Real.cos (((j : ℝ) - (l : ℝ) / 2) * t) : ℂ) := by
    calc 2 * ∑ j ∈ Finset.range (l + 1),
            (b j : ℂ) * Complex.exp ((((j : ℝ) - (l : ℝ) / 2) * t : ℝ) * I)
        = (∑ j ∈ Finset.range (l + 1),
            (b j : ℂ) * Complex.exp ((((j : ℝ) - (l : ℝ) / 2) * t : ℝ) * I)) +
          (∑ j ∈ Finset.range (l + 1),
            (b j : ℂ) * Complex.exp (-((((j : ℝ) - (l : ℝ) / 2) * t : ℝ) * I))) := by
          rw [← hconj]; ring
      _ = ∑ j ∈ Finset.range (l + 1),
            (b j : ℂ) * (Complex.exp ((((j : ℝ) - (l : ℝ) / 2) * t : ℝ) * I) +
              Complex.exp (-((((j : ℝ) - (l : ℝ) / 2) * t : ℝ) * I))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j ∈ Finset.range (l + 1),
            (b j : ℂ) * (2 * Complex.cos ((((j : ℝ) - (l : ℝ) / 2) * t : ℝ))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Complex.cos, neg_mul]; ring
      _ = 2 * ∑ j ∈ Finset.range (l + 1),
            (b j : ℂ) * (Real.cos (((j : ℝ) - (l : ℝ) / 2) * t) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [Complex.ofReal_cos]; ring
  have h2' := mul_left_cancel₀ (two_ne_zero' ℂ) h2
  rw [h2']
  congr 1; congr 1; push_cast; ring

/-- Fundamental unit-circle evaluation identity for $P_{2n+2l}$ (eqs. (3)--(7)):
when $b_j = b_{l-j}$ for $j \le l$ and $k \le n + l$,
$$P_{2n+2l}(e^{it}) = 2 e^{i(n+l)t} \left(\cos\left(\left(n + \frac{l}{2}\right)t\right) E(t)
  - f_2(t)\right).$$ -/
theorem eval_exp_seqPoly {k l n : ℕ} {a b : ℕ → ℤ}
    (hb : ∀ j ≤ l, b j = b (l - j)) (hkn : k ≤ n + l) (t : ℝ) :
    ((seqPoly k l a b n).map (Int.castRingHom ℂ)).eval (Complex.exp (t * Complex.I)) =
      2 * Complex.exp (((n + l : ℕ) : ℝ) * t * Complex.I) *
        ((Real.cos (((n : ℝ) + (l : ℝ) / 2) * t) * envelope l b t - centralCos k a t : ℝ) : ℂ) := by
  have hB : ((seqPolyLeft l b n).map (Int.castRingHom ℂ)).eval (Complex.exp (t * Complex.I)) =
      2 * Complex.exp (((n + l : ℕ) : ℝ) * t * Complex.I) *
        ((Real.cos (((n : ℝ) + (l : ℝ) / 2) * t) * envelope l b t : ℝ) : ℂ) := by
    rw [seqPolyLeft_eq_mul_peripheralPoly hb n, Polynomial.map_mul, eval_mul,
      eval_exp_peripheralPoly hb t]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      eval_add, eval_pow, eval_X, eval_one]
    have hcos_id : Complex.exp (t * I) ^ (2 * n + l) + 1 =
        Complex.exp ((((n : ℝ) + (l : ℝ) / 2) * t : ℝ) * I) *
          (2 * (Real.cos (((n : ℝ) + (l : ℝ) / 2) * t) : ℂ)) := by
      rw [← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.cos]
      have h1 : Complex.exp ((((n : ℝ) + (l : ℝ) / 2) * t : ℝ) * I) *
          (Complex.exp ((((n : ℝ) + (l : ℝ) / 2) * t : ℝ) * I) +
            Complex.exp (-(((n : ℝ) + (l : ℝ) / 2) * t : ℝ) * I)) =
          Complex.exp (↑(2 * n + l) * (↑t * I)) + 1 := by
        rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
        have hz : ((((n : ℝ) + (l : ℝ) / 2) * t : ℝ) : ℂ) * I +
            -((((n : ℝ) + (l : ℝ) / 2) * t : ℝ) : ℂ) * I = 0 := by ring
        rw [hz, Complex.exp_zero]
        congr 2; push_cast; ring
      linear_combination -h1
    rw [hcos_id, Complex.ofReal_mul (Real.cos _)]
    have hexp_mul : Complex.exp ((((n : ℝ) + (l : ℝ) / 2) * t : ℝ) * I) *
        Complex.exp (((l : ℝ) / 2 * t : ℝ) * I) =
        Complex.exp (((n + l : ℕ) : ℝ) * t * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hL : Complex.exp ((((n : ℝ) + (l : ℝ) / 2) * t : ℝ) * I) *
          (2 * (Real.cos (((n : ℝ) + (l : ℝ) / 2) * t) : ℂ)) *
          (Complex.exp (((l : ℝ) / 2 * t : ℝ) * I) * (envelope l b t : ℂ)) =
        2 * (Complex.exp ((((n : ℝ) + (l : ℝ) / 2) * t : ℝ) * I) *
          Complex.exp (((l : ℝ) / 2 * t : ℝ) * I)) *
          ((Real.cos (((n : ℝ) + (l : ℝ) / 2) * t) : ℂ) * (envelope l b t : ℂ)) := by ring
    rw [hL, hexp_mul]
  have hA : ((seqPolyRight k l a n).map (Int.castRingHom ℂ)).eval (Complex.exp (t * Complex.I)) =
      2 * Complex.exp (((n + l : ℕ) : ℝ) * t * Complex.I) * (centralCos k a t : ℂ) := by
    rw [seqPolyRight_eq, centralCos_eq]
    have hevalA : ((-(C (a 0) * X ^ (n + l) +
          ∑ j ∈ Finset.Icc 1 k, C (a j) * (X ^ (n + l + j) + X ^ (n + l - j)))).map
            (Int.castRingHom ℂ)).eval (Complex.exp (t * Complex.I)) =
        -((a 0 : ℂ) * Complex.exp (t * Complex.I) ^ (n + l) +
          ∑ j ∈ Finset.Icc 1 k,
            (a j : ℂ) * (Complex.exp (t * Complex.I) ^ (n + l + j) +
              Complex.exp (t * Complex.I) ^ (n + l - j))) := by
      rw [Polynomial.map_neg, Polynomial.map_add, Polynomial.map_sum,
        ← Polynomial.coe_evalRingHom, map_neg, map_add, map_sum]
      congr 1; congr 1
      · simp [Polynomial.coe_evalRingHom]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Polynomial.coe_evalRingHom]
    rw [hevalA]
    have hsumA : ∑ j ∈ Finset.Icc 1 k,
          (a j : ℂ) * (Complex.exp (t * I) ^ (n + l + j) + Complex.exp (t * I) ^ (n + l - j)) =
        2 * Complex.exp (((n + l : ℕ) : ℝ) * t * I) *
          ∑ j ∈ Finset.Icc 1 k, (a j : ℂ) * (Real.cos ((j : ℝ) * t) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ n + l := (Finset.mem_Icc.mp hj).2.trans hkn
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.cos]
      have h1 : Complex.exp (↑(n + l + j) * (↑t * I)) =
          Complex.exp (((n + l : ℕ) : ℝ) * t * I) * Complex.exp (((j : ℝ) * t : ℝ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : Complex.exp (↑(n + l - j) * (↑t * I)) =
          Complex.exp (((n + l : ℕ) : ℝ) * t * I) * Complex.exp (-(((j : ℝ) * t : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add, Nat.cast_sub hjk]; congr 1; push_cast; ring
      rw [h1, h2]; ring
    rw [hsumA, ← Complex.exp_nat_mul]
    have h0 : Complex.exp (↑(n + l) * (↑t * I)) = Complex.exp (((n + l : ℕ) : ℝ) * t * I) := by
      congr 1; push_cast; ring
    rw [h0]
    push_cast; ring
  rw [seqPoly_eq, Polynomial.map_sub, eval_sub, hB, hA, Complex.ofReal_sub]
  ring

/-- Unit-circle root characterization for $P_{2n+2l}$: $P_{2n+2l}(e^{it}) = 0$ if and only if
$\cos((n + l/2)t) E(t) = f_2(t)$. -/
theorem eval_exp_seqPoly_eq_zero_iff {k l n : ℕ} {a b : ℕ → ℤ}
    (hb : ∀ j ≤ l, b j = b (l - j)) (hkn : k ≤ n + l) (t : ℝ) :
    ((seqPoly k l a b n).map (Int.castRingHom ℂ)).eval (Complex.exp (t * Complex.I)) = 0 ↔
      Real.cos (((n : ℝ) + (l : ℝ) / 2) * t) * envelope l b t = centralCos k a t := by
  rw [eval_exp_seqPoly hb hkn t]
  have hne : (2 : ℂ) * Complex.exp (((n + l : ℕ) : ℝ) * t * Complex.I) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  rw [mul_eq_zero, or_iff_right hne, Complex.ofReal_eq_zero, sub_eq_zero]

/-! ### Indicator Functions and Limit Ratio -/

/-- Strict indicator function $\mathbf{1}_{\{|f_2(t)| > |E(t)|\}}$, which equals $f_0(t)$ almost
everywhere whenever $|f_2| \not\equiv |E|$ and remains exact in the degenerate case
$|f_2| \equiv |E|$. -/
noncomputable def limitIndicatorStrict (k l : ℕ) (a b : ℕ → ℤ) (t : ℝ) : ℝ :=
  if |envelope l b t| < |centralCos k a t| then 1 else 0

/-- Paper's indicator function $f_0(t) = \mathbf{1}_{\{|f_2(t)| \ge |E(t)|\}}$, from Section 3
(`LimitRatio.tex:548-552`). -/
noncomputable def limitIndicator (k l : ℕ) (a b : ℕ → ℤ) (t : ℝ) : ℝ :=
  if |envelope l b t| ≤ |centralCos k a t| then 1 else 0

/-- Integral value $\frac{1}{2\pi} \int_0^{2\pi} \mathbf{1}_{\{|f_2(t)| > |E(t)|\}} \, dt$. -/
noncomputable def limitRatioIntegral (k l : ℕ) (a b : ℕ → ℤ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), limitIndicatorStrict k l a b t

/-- The limit ratio $LC(P_{2n+2l}) = \lim_{n\to\infty} C(P_{2n+2l})$ (Definition in Section 2,
`LimitRatio.tex:349-351`). -/
noncomputable def limitRatio (k l : ℕ) (a b : ℕ → ℤ) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun n ↦ nonunimodularRatio ((seqPoly k l a b n).map (Int.castRingHom ℂ)))

/-- Unfolding lemma for `limitIndicatorStrict`. -/
theorem limitIndicatorStrict_eq (k l : ℕ) (a b : ℕ → ℤ) (t : ℝ) :
    limitIndicatorStrict k l a b t =
      if |envelope l b t| < |centralCos k a t| then 1 else 0 := by
  unfold limitIndicatorStrict; rfl

/-- Unfolding lemma for `limitIndicator`. -/
theorem limitIndicator_eq (k l : ℕ) (a b : ℕ → ℤ) (t : ℝ) :
    limitIndicator k l a b t =
      if |envelope l b t| ≤ |centralCos k a t| then 1 else 0 := by
  unfold limitIndicator; rfl

/-- Unfolding lemma for `limitRatioIntegral`. -/
theorem limitRatioIntegral_eq (k l : ℕ) (a b : ℕ → ℤ) :
    limitRatioIntegral k l a b =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), limitIndicatorStrict k l a b t := by
  unfold limitRatioIntegral; rfl

/-- Unfolding lemma for `limitRatio`. -/
theorem limitRatio_eq (k l : ℕ) (a b : ℕ → ℤ) :
    limitRatio k l a b =
      Filter.limUnder Filter.atTop
        (fun n ↦ nonunimodularRatio ((seqPoly k l a b n).map (Int.castRingHom ℂ))) := by
  unfold limitRatio; rfl

/-! ### Boyd--Mossinghoff Polynomials, Example 3, and Open Conjectures -/

/-- Cyclotomic-sum polynomial $\varphi_A(x) = (x^A - 1)/(x - 1) = \sum_{j=0}^{A-1} x^j$. -/
noncomputable def phiPoly (A : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range A, X ^ j

/-- Boyd--Mossinghoff bivariate polynomial
$P_{A, B}(x, y) = x^{\max(A-B, 0)} (\varphi_A(x) + \varphi_B(x) y + x^{B-A} \varphi_A(x) y^2)$
(`LimitRatio.tex:465-468`). -/
noncomputable def boydMossinghoffPoly (A B : ℕ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ (A - B) * Polynomial.aeval (MvPolynomial.X 0) (phiPoly A) +
  MvPolynomial.X 0 ^ (A - B) * Polynomial.aeval (MvPolynomial.X 0) (phiPoly B) *
    MvPolynomial.X 1 +
  MvPolynomial.X 0 ^ (B - A) * Polynomial.aeval (MvPolynomial.X 0) (phiPoly A) *
    MvPolynomial.X 1 ^ 2

/-- The Example 3 polynomial family
$H_{2n+2l}(x) = x^{n+l}\left(\sum_{j=0}^l (x^{n+j} + x^{-(n+j)}) + 1\right)$
(`LimitRatio.tex:470-474`). -/
noncomputable def seqPolyH (l n : ℕ) : ℤ[X] :=
  seqPoly 0 l (fun _ ↦ 1) (fun _ ↦ 1) n

/-- Limit ratio $LC(H_{2n+2m-2}) = LC(P_{m,1})$ for $m \ge 1$. -/
noncomputable def limitRatioH (m : ℕ) : ℝ :=
  limitRatio 0 (m - 1) (fun _ ↦ 1) (fun _ ↦ 1)

/-- Unfolding lemma for `phiPoly`. -/
theorem phiPoly_eq (A : ℕ) : phiPoly A = ∑ j ∈ Finset.range A, X ^ j := by
  unfold phiPoly; rfl

/-- $(x - 1) \varphi_A(x) = x^A - 1$. -/
theorem X_sub_one_mul_phiPoly (A : ℕ) : (X - 1 : ℤ[X]) * phiPoly A = X ^ A - 1 := by
  rw [phiPoly_eq, mul_comm, geom_sum_mul]

/-- Unfolding lemma for `boydMossinghoffPoly`. -/
theorem boydMossinghoffPoly_eq (A B : ℕ) :
    boydMossinghoffPoly A B =
      MvPolynomial.X 0 ^ (A - B) * Polynomial.aeval (MvPolynomial.X 0) (phiPoly A) +
      MvPolynomial.X 0 ^ (A - B) * Polynomial.aeval (MvPolynomial.X 0) (phiPoly B) *
        MvPolynomial.X 1 +
      MvPolynomial.X 0 ^ (B - A) * Polynomial.aeval (MvPolynomial.X 0) (phiPoly A) *
        MvPolynomial.X 1 ^ 2 := by
  unfold boydMossinghoffPoly; rfl

/-- Unfolding lemma for `seqPolyH`. -/
theorem seqPolyH_eq (l n : ℕ) : seqPolyH l n = seqPoly 0 l (fun _ ↦ 1) (fun _ ↦ 1) n := by
  unfold seqPolyH; rfl

/-- Unfolding lemma for `limitRatioH`. -/
theorem limitRatioH_eq (m : ℕ) :
    limitRatioH m = limitRatio 0 (m - 1) (fun _ ↦ 1) (fun _ ↦ 1) := by
  unfold limitRatioH; rfl

/-- Identity from Example 3 (`LimitRatio.tex:476`):
$P_{l+1, 1}(x, x^{n+l}) = x^l H_{2n+2l}(x)$. -/
theorem boydMossinghoffPoly_eval_eq_seqPolyH (l n : ℕ) :
    MvPolynomial.aeval (![(X : ℤ[X]), X ^ (n + l)])
      (boydMossinghoffPoly (l + 1) 1) = X ^ l * seqPolyH l n := by
  rw [boydMossinghoffPoly_eq, seqPolyH_eq, seqPoly_eq_sum]
  simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Nat.add_sub_cancel,
    show (1 : ℕ) - (l + 1) = 0 by omega, pow_zero,
    Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero, C_1, one_mul]
  have hphi : ∀ A : ℕ,
      (MvPolynomial.aeval ![(X : ℤ[X]), X ^ (n + l)])
        ((Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ)) (phiPoly A)) =
      phiPoly A := by
    intro A
    rw [phiPoly_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_pow, Polynomial.aeval_X, MvPolynomial.aeval_X, Matrix.cons_val_zero]
  rw [hphi (l + 1), hphi 1, phiPoly_eq, phiPoly_eq, Finset.range_one, Finset.sum_singleton,
    pow_zero, mul_one]
  have hrev : ∑ j ∈ Finset.range (l + 1), (X : ℤ[X]) ^ (l - j) =
      ∑ j ∈ Finset.range (l + 1), (X : ℤ[X]) ^ j :=
    Finset.sum_range_reflect (fun j ↦ (X : ℤ[X]) ^ j) (l + 1)
  have hsplit : ∑ j ∈ Finset.range (l + 1), ((X : ℤ[X]) ^ (2 * n + l + j) + X ^ (l - j)) =
      X ^ (2 * n + l) * (∑ j ∈ Finset.range (l + 1), X ^ j) +
      ∑ j ∈ Finset.range (l + 1), X ^ j := by
    rw [Finset.sum_add_distrib, hrev, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]
  rw [hsplit]
  have hpow2 : ((X : ℤ[X]) ^ (n + l)) ^ 2 = X ^ l * X ^ (2 * n + l) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hpow2]; ring

/-- Conjecture 2.1 (`LimitRatio.tex:521-526`, eq. (14)): the sequence $LC(P_{m,1})_{m>1}$ has a
limit as $m \to \infty$. -/
def ConjectureExistsLimitP : Prop :=
  ∃ L : ℝ, Filter.Tendsto limitRatioH Filter.atTop (𝓝 L)

/-- Unfolding lemma for `ConjectureExistsLimitP`. -/
theorem conjectureExistsLimitP_iff :
    ConjectureExistsLimitP ↔ ∃ L : ℝ, Filter.Tendsto limitRatioH Filter.atTop (𝓝 L) := by
  unfold ConjectureExistsLimitP; rfl

/-- Conjecture 3.1 (`LimitRatio.tex:610-612`, Lehmer-type gap conjecture): for every $N \ge 1$,
there exists $c(N) > 0$ such that any sequence $P_{2n+2l}$ with symmetric peripheral coefficients
$b_l \ne 0$ and all coefficients bounded by $N$ in modulus having $LC(P_{2n+2l}) < c(N)$ satisfies
$LC(P_{2n+2l}) = 0$. -/
def ConjectureLehmerGap : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    ∃ c : ℝ, 0 < c ∧
      ∀ (k l : ℕ) (a b : ℕ → ℤ),
        b l ≠ 0 →
        (∀ j ≤ l, b j = b (l - j)) →
        (∀ j ≤ l, |b j| ≤ N) →
        (∀ j ≤ k, |a j| ≤ N) →
        limitRatio k l a b < c →
        limitRatio k l a b = 0

/-- Unfolding lemma for `ConjectureLehmerGap`. -/
theorem conjectureLehmerGap_iff :
    ConjectureLehmerGap ↔
      ∀ N : ℕ, 1 ≤ N →
        ∃ c : ℝ, 0 < c ∧
          ∀ (k l : ℕ) (a b : ℕ → ℤ),
            b l ≠ 0 →
            (∀ j ≤ l, b j = b (l - j)) →
            (∀ j ≤ l, |b j| ≤ N) →
            (∀ j ≤ k, |a j| ≤ N) →
            limitRatio k l a b < c →
            limitRatio k l a b = 0 := by
  unfold ConjectureLehmerGap; rfl

end Papers.arxiv_2203_07710

end
