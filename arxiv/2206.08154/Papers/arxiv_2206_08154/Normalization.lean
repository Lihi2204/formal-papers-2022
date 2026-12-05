module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: K. Mahesh Krishna, "C*-algebraic Smale Mean Value
Conjecture and Dubinin-Sugawa Dual Mean Value Conjecture", arXiv:2206.08154
(2022-06-16; Vestnik KRAUNC 54(2), 2026, pp. 38-47, DOI:
10.26117/2079-6641-2026-54-2-38-47), https://arxiv.org/abs/2206.08154.
Original paper copyright (c) 2022 K. Mahesh Krishna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.Normed.Algebra.DualNumber
public import Papers.arxiv_2206_08154.ClassicalSpecialization

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Normalization Equivalences and Classical C⋆-Algebraic Bridges

This module establishes the equivalence between the unnormalized and normalized formulations of
Smale's Mean Value Conjecture and the Dubinin–Sugawa Dual Mean Value Conjecture (`SMALE.tex`,
lines 148 and 211), pointwise and existential characterizations, degree-2 normalized identities,
full bidirectional specialization bridges between classical complex polynomials and commutative
C⋆-algebras over $\mathcal{A} = \mathbb{C}$, and an intended-domain witness over the complex dual
numbers `DualNumber ℂ`.

## Main declarations

* `Papers.arxiv_2206_08154.SmaleMeanValueConjecturePointwise`,
  `Papers.arxiv_2206_08154.smaleMeanValueConjectureWeak_iff_exists`,
  `Papers.arxiv_2206_08154.smaleMeanValueConjectureSharp_iff_exists`,
  `Papers.arxiv_2206_08154.smaleMeanValueConjecture_iff_weak`,
  `Papers.arxiv_2206_08154.smaleMeanValueConjecturePointwise_iff_weak`,
  `Papers.arxiv_2206_08154.dubininSugawaDualConjecture_iff_exists`: existential and pointwise
  equivalences for the classical Smale and Dubinin–Sugawa conjectures.
* `Papers.arxiv_2206_08154.smaleNormalizedSupConst_eq_smaleSupConst`,
  `Papers.arxiv_2206_08154.smaleNormalizedSupConst_eq_one_iff_smaleWeak`,
  `Papers.arxiv_2206_08154.smaleNormalizedMeanValueConjecture_iff_smaleSharp`,
  `Papers.arxiv_2206_08154.dubininSugawaNormalizedDualConjecture_iff_dubininSugawaDual`,
  `Papers.arxiv_2206_08154.smaleNormalizedMeanValue_degTwo`,
  `Papers.arxiv_2206_08154.dubininSugawaNormalizedDual_degTwo`: affine normalization
  equivalences ($M_0 = M$, $S_0 \le (n - 1)/n \iff \text{sharp Smale}$, $DS_0 \ge 1/n \iff
  \text{Dubinin–Sugawa}$) and exact degree-2 normalized values $S_0(P) = DS_0(P) = 1/2$.
* `Papers.arxiv_2206_08154.cstarSmaleWeak_complex_iff`,
  `Papers.arxiv_2206_08154.cstarSmaleSharp_complex_iff`,
  `Papers.arxiv_2206_08154.cstarSmale_complex_iff`,
  `Papers.arxiv_2206_08154.cstarDubininSugawa_complex_iff`: full classical-to-C⋆-algebraic
  equivalences over $\mathcal{A} = \mathbb{C}$.
* `Papers.arxiv_2206_08154.banach_dualNumbers_normalized_degTwo_witness`: non-C⋆-algebraic
  commutative complex Banach algebra witness over `DualNumber ℂ`.

## Source correspondence

Corresponds to `SMALE.tex` (Section 1, lines 128–158 and 197–217,
and Section 2–3 specialization over $\mathcal{A} = \mathbb{C}$, lines 230–239 and 328–333).

## Formalization notes

None.
-/

public section

open Filter Polynomial
open scoped Topology

namespace Papers.arxiv_2206_08154

section ClassicalEquivalences

private lemma exists_crit_attaining_sInf_or_sSup {P : ℂ[X]} (hP : 2 ≤ P.natDegree) (z : ℂ) :
    (∃ w : ℂ, P.derivative.eval w = 0 ∧
      ‖P.eval z - P.eval w‖ / ‖z - w‖ =
        sInf ((fun v : ℂ ↦ ‖P.eval z - P.eval v‖ / ‖z - v‖) ''
          {v : ℂ | P.derivative.eval v = 0})) ∧
    (∃ w : ℂ, P.derivative.eval w = 0 ∧
      ‖P.eval z - P.eval w‖ / ‖z - w‖ =
        sSup ((fun v : ℂ ↦ ‖P.eval z - P.eval v‖ / ‖z - v‖) ''
          {v : ℂ | P.derivative.eval v = 0})) := by
  have hP'_deg : 1 ≤ P.derivative.natDegree := by rw [natDegree_derivative]; omega
  have hP'_ne : P.derivative ≠ 0 := fun h ↦ by simp [h] at hP'_deg
  have hsplits : P.derivative.Splits := IsAlgClosed.splits P.derivative
  obtain ⟨w0, hw0⟩ := Multiset.exists_mem_of_ne_zero (hsplits.roots_ne_zero (by omega))
  let S : Finset ℂ := P.derivative.roots.toFinset
  have hS_ne : S.Nonempty := ⟨w0, Multiset.mem_toFinset.mpr hw0⟩
  let f : ℂ → ℝ := fun v ↦ ‖P.eval z - P.eval v‖ / ‖z - v‖
  obtain ⟨w1, hw1S, hw1_min⟩ := Finset.exists_min_image S f hS_ne
  obtain ⟨w2, hw2S, hw2_max⟩ := Finset.exists_max_image S f hS_ne
  have hw1 : P.derivative.eval w1 = 0 := (mem_roots hP'_ne).mp (Multiset.mem_toFinset.mp hw1S)
  have hw2 : P.derivative.eval w2 = 0 := (mem_roots hP'_ne).mp (Multiset.mem_toFinset.mp hw2S)
  refine ⟨⟨w1, hw1, le_antisymm ?_ ?_⟩, ⟨w2, hw2, le_antisymm ?_ ?_⟩⟩
  · refine le_csInf ⟨f w0, w0, (mem_roots hP'_ne).mp hw0, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hw1_min v (Multiset.mem_toFinset.mpr ((mem_roots hP'_ne).mpr hv))
  · exact csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; positivity⟩ ⟨w1, hw1, rfl⟩
  · have hbdd : BddAbove (f '' {v : ℂ | P.derivative.eval v = 0}) := by
      refine (S.image f).bddAbove.mono ?_
      rintro _ ⟨v, hv, rfl⟩
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨v, Multiset.mem_toFinset.mpr ((mem_roots hP'_ne).mpr hv), rfl⟩
    exact le_csSup hbdd ⟨w2, hw2, rfl⟩
  · refine csSup_le ⟨f w0, w0, (mem_roots hP'_ne).mp hw0, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hw2_max v (Multiset.mem_toFinset.mpr ((mem_roots hP'_ne).mpr hv))

private lemma crit_quot_bddBelow (P : ℂ[X]) (z : ℂ) :
    BddBelow ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
      {w : ℂ | P.derivative.eval w = 0}) :=
  ⟨0, by rintro _ ⟨w, _, rfl⟩; positivity⟩

private lemma crit_quot_bddAbove {P : ℂ[X]} (hP : 2 ≤ P.natDegree) (z : ℂ) :
    BddAbove ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
      {w : ℂ | P.derivative.eval w = 0}) := by
  have hP'_deg : 1 ≤ P.derivative.natDegree := by rw [natDegree_derivative]; omega
  have hP'_ne : P.derivative ≠ 0 := fun h ↦ by simp [h] at hP'_deg
  let f : ℂ → ℝ := fun w ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖
  refine (P.derivative.roots.toFinset.image f).bddAbove.mono ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨w, Multiset.mem_toFinset.mpr ((mem_roots hP'_ne).mpr hw), rfl⟩

/-- Pointwise-disjunction formulation of Smale's Mean Value Conjecture
for complex polynomials of degree $n \ge 2$. -/
def SmaleMeanValueConjecturePointwise : Prop :=
  ∀ (P : ℂ[X]), 2 ≤ P.natDegree → ∀ z : ℂ, P.derivative.eval z ≠ 0 →
    sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
      {w : ℂ | P.derivative.eval w = 0}) ≤ ‖P.derivative.eval z‖ ∨
    sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
      {w : ℂ | P.derivative.eval w = 0}) ≤
      ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) * ‖P.derivative.eval z‖

/-- Existential equivalence for the weak ($K = 1$) Smale Mean Value Conjecture. -/
theorem smaleMeanValueConjectureWeak_iff_exists :
    Polynomial.SmaleMeanValueConjectureWeak ↔
      ∀ (P : ℂ[X]), 2 ≤ P.natDegree → ∀ z : ℂ, P.derivative.eval z ≠ 0 →
        ∃ w : ℂ, P.derivative.eval w = 0 ∧
          ‖P.eval z - P.eval w‖ / ‖z - w‖ ≤ ‖P.derivative.eval z‖ := by
  rw [Polynomial.smaleMeanValueConjectureWeak_iff]
  constructor
  · intro h P hP z hz
    obtain ⟨w, hw, hmin⟩ := (exists_crit_attaining_sInf_or_sSup hP z).1
    exact ⟨w, hw, hmin.le.trans (h P hP z hz)⟩
  · intro h P hP z hz
    obtain ⟨w, hw, hle⟩ := h P hP z hz
    exact (csInf_le (crit_quot_bddBelow P z) ⟨w, hw, rfl⟩).trans hle

/-- Existential equivalence for the sharp ($K = (n - 1)/n$) Smale Mean Value Conjecture. -/
theorem smaleMeanValueConjectureSharp_iff_exists :
    Polynomial.SmaleMeanValueConjectureSharp ↔
      ∀ (P : ℂ[X]), 2 ≤ P.natDegree → ∀ z : ℂ, P.derivative.eval z ≠ 0 →
        ∃ w : ℂ, P.derivative.eval w = 0 ∧
          ‖P.eval z - P.eval w‖ / ‖z - w‖ ≤
            ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) * ‖P.derivative.eval z‖ := by
  rw [Polynomial.smaleMeanValueConjectureSharp_iff]
  constructor
  · intro h P hP z hz
    obtain ⟨w, hw, hmin⟩ := (exists_crit_attaining_sInf_or_sSup hP z).1
    exact ⟨w, hw, hmin.le.trans (h P hP z hz)⟩
  · intro h P hP z hz
    obtain ⟨w, hw, hle⟩ := h P hP z hz
    exact (csInf_le (crit_quot_bddBelow P z) ⟨w, hw, rfl⟩).trans hle

/-- The disjunctive Smale Mean Value Conjecture (`Polynomial.SmaleMeanValueConjecture`) is
equivalent to its weak ($K = 1$) form. -/
theorem smaleMeanValueConjecture_iff_weak :
    Polynomial.SmaleMeanValueConjecture ↔ Polynomial.SmaleMeanValueConjectureWeak := by
  rw [Polynomial.smaleMeanValueConjecture_iff]
  exact ⟨fun h ↦ h.elim id Polynomial.smaleMeanValueSharp_implies_weak, Or.inl⟩

/-- The pointwise-disjunction `SmaleMeanValueConjecturePointwise` is equivalent to
`Polynomial.SmaleMeanValueConjectureWeak`. -/
theorem smaleMeanValueConjecturePointwise_iff_weak :
    SmaleMeanValueConjecturePointwise ↔ Polynomial.SmaleMeanValueConjectureWeak := by
  rw [SmaleMeanValueConjecturePointwise, Polynomial.smaleMeanValueConjectureWeak_iff]
  constructor
  · intro h P hP z hz
    refine (h P hP z hz).elim id fun hle ↦ hle.trans ?_
    have hn_pos : (0 : ℝ) < (P.natDegree : ℝ) := by exact_mod_cast (by omega : 0 < P.natDegree)
    have hcoeff : ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      linarith
    exact mul_le_of_le_one_left (norm_nonneg _) hcoeff
  · intro h P hP z hz
    exact Or.inl (h P hP z hz)

/-- Existential equivalence for the Dubinin–Sugawa Dual Mean Value Conjecture. -/
theorem dubininSugawaDualConjecture_iff_exists :
    Polynomial.DubininSugawaDualConjecture ↔
      ∀ (P : ℂ[X]), 2 ≤ P.natDegree → ∀ z : ℂ, P.derivative.eval z ≠ 0 →
        ∃ w : ℂ, P.derivative.eval w = 0 ∧
          ‖P.derivative.eval z‖ / (P.natDegree : ℝ) ≤
            ‖P.eval z - P.eval w‖ / ‖z - w‖ := by
  rw [Polynomial.dubininSugawaDualConjecture_iff]
  constructor
  · intro h P hP z hz
    obtain ⟨w, hw, hmax⟩ := (exists_crit_attaining_sInf_or_sSup hP z).2
    exact ⟨w, hw, (h P hP z hz).trans hmax.ge⟩
  · intro h P hP z hz
    obtain ⟨w, hw, hle⟩ := h P hP z hz
    exact hle.trans (le_csSup (crit_quot_bddAbove hP z) ⟨w, hw, rfl⟩)

end ClassicalEquivalences

section AffineNormalization

private noncomputable def affineNormPoly (P : ℂ[X]) (z : ℂ) : ℂ[X] :=
  C ((P.derivative.eval z)⁻¹) * (P.comp (C z + X) - C (P.eval z))

private lemma mul_csInf_image_pos {α : Type*} {s : Set α} {f : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hne : s.Nonempty) (hbdd : BddBelow (f '' s)) :
    sInf ((fun x ↦ c * f x) '' s) = c * sInf (f '' s) := by
  obtain ⟨x0, hx0⟩ := hne
  have himg_ne : ((fun x ↦ c * f x) '' s).Nonempty := ⟨c * f x0, x0, hx0, rfl⟩
  have hle : c * sInf (f '' s) ≤ sInf ((fun x ↦ c * f x) '' s) := by
    refine le_csInf himg_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨x, hx, rfl⟩) hc.le
  have hge : sInf ((fun x ↦ c * f x) '' s) ≤ c * sInf (f '' s) := by
    have hbdd' : BddBelow ((fun x ↦ c * f x) '' s) := by
      obtain ⟨b, hb⟩ := hbdd
      refine ⟨c * b, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (hb ⟨x, hx, rfl⟩) hc.le
    have hinv : c⁻¹ * sInf ((fun x ↦ c * f x) '' s) ≤ sInf (f '' s) := by
      refine le_csInf ⟨f x0, x0, hx0, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      calc c⁻¹ * sInf ((fun x ↦ c * f x) '' s)
          ≤ c⁻¹ * (c * f x) :=
            mul_le_mul_of_nonneg_left (csInf_le hbdd' ⟨x, hx, rfl⟩) (by positivity)
        _ = f x := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    calc sInf ((fun x ↦ c * f x) '' s)
        = c * (c⁻¹ * sInf ((fun x ↦ c * f x) '' s)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      _ ≤ c * sInf (f '' s) := mul_le_mul_of_nonneg_left hinv hc.le
  exact le_antisymm hge hle

private lemma mul_csSup_image_pos {α : Type*} {s : Set α} {f : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hne : s.Nonempty) (hbdd : BddAbove (f '' s)) :
    sSup ((fun x ↦ c * f x) '' s) = c * sSup (f '' s) := by
  obtain ⟨x0, hx0⟩ := hne
  have himg_ne : ((fun x ↦ c * f x) '' s).Nonempty := ⟨c * f x0, x0, hx0, rfl⟩
  have hle : sSup ((fun x ↦ c * f x) '' s) ≤ c * sSup (f '' s) := by
    refine csSup_le himg_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, hx, rfl⟩) hc.le
  have hge : c * sSup (f '' s) ≤ sSup ((fun x ↦ c * f x) '' s) := by
    have hbdd' : BddAbove ((fun x ↦ c * f x) '' s) := by
      obtain ⟨b, hb⟩ := hbdd
      refine ⟨c * b, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (hb ⟨x, hx, rfl⟩) hc.le
    have hinv : sSup (f '' s) ≤ c⁻¹ * sSup ((fun x ↦ c * f x) '' s) := by
      refine csSup_le ⟨f x0, x0, hx0, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      calc f x = c⁻¹ * (c * f x) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
        _ ≤ c⁻¹ * sSup ((fun x ↦ c * f x) '' s) :=
            mul_le_mul_of_nonneg_left (le_csSup hbdd' ⟨x, hx, rfl⟩) (by positivity)
    calc c * sSup (f '' s)
        ≤ c * (c⁻¹ * sSup ((fun x ↦ c * f x) '' s)) :=
          mul_le_mul_of_nonneg_left hinv hc.le
      _ = sSup ((fun x ↦ c * f x) '' s) := by
          rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  exact le_antisymm hle hge

private lemma affineNormPoly_props {P : ℂ[X]} (hP : 2 ≤ P.natDegree) {z : ℂ}
    (hz : P.derivative.eval z ≠ 0) :
    let Q := affineNormPoly P z
    Q.natDegree = P.natDegree ∧
      Q.eval 0 = 0 ∧
      Q.derivative.eval 0 = 1 ∧
      (∀ u : ℂ, Q.eval u = (P.derivative.eval z)⁻¹ * (P.eval (z + u) - P.eval z)) ∧
      (∀ u : ℂ, Q.derivative.eval u = 0 ↔ P.derivative.eval (z + u) = 0) ∧
      Polynomial.smaleNormalizedVal Q = Polynomial.smaleRatio P z ∧
      Polynomial.dubininSugawaNormalizedVal Q = Polynomial.dubininSugawaRatio P z := by
  intro Q
  have hn_pos : 0 < P.natDegree := lt_of_lt_of_le (by omega) hP
  have hc_ne : (P.derivative.eval z)⁻¹ ≠ 0 := inv_ne_zero hz
  have hshift_deg : (C z + X).natDegree = 1 := by
    rw [add_comm]
    exact natDegree_X_add_C z
  have hcomp_deg : (P.comp (C z + X)).natDegree = P.natDegree := by
    rw [natDegree_comp, hshift_deg, mul_one]
  have hsub_deg : (P.comp (C z + X) - C (P.eval z)).natDegree = P.natDegree := by
    have hlt : (C (P.eval z)).natDegree < (P.comp (C z + X)).natDegree := by
      rw [natDegree_C, hcomp_deg]
      exact hn_pos
    exact (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hcomp_deg
  have hQ_deg : Q.natDegree = P.natDegree := by
    dsimp [Q, affineNormPoly]
    rw [natDegree_C_mul hc_ne, hsub_deg]
  have hQ_eval : ∀ u : ℂ, Q.eval u = (P.derivative.eval z)⁻¹ * (P.eval (z + u) - P.eval z) := by
    intro u
    simp [Q, affineNormPoly, eval_comp]
  have hQ0 : Q.eval 0 = 0 := by
    simp [hQ_eval]
  have hQ_deriv : Q.derivative = C ((P.derivative.eval z)⁻¹) * P.derivative.comp (C z + X) := by
    dsimp [Q, affineNormPoly]
    rw [derivative_C_mul, derivative_sub, derivative_C, sub_zero, derivative_comp, derivative_add,
      derivative_C, derivative_X, zero_add, one_mul]
  have hQ'_eval : ∀ u : ℂ, Q.derivative.eval u =
      (P.derivative.eval z)⁻¹ * P.derivative.eval (z + u) := by
    intro u
    simp [hQ_deriv, eval_comp]
  have hQ1 : Q.derivative.eval 0 = 1 := by
    rw [hQ'_eval, add_zero]
    exact inv_mul_cancel₀ hz
  have hQ'_iff : ∀ u : ℂ, Q.derivative.eval u = 0 ↔ P.derivative.eval (z + u) = 0 := by
    intro u
    rw [hQ'_eval, mul_eq_zero]
    exact or_iff_right hc_ne
  have himg_eq :
      ((fun u : ℂ ↦ ‖Q.eval u / u‖) '' {u : ℂ | Q.derivative.eval u = 0}) =
        ((fun w : ℂ ↦ (‖P.derivative.eval z‖)⁻¹ * (‖P.eval z - P.eval w‖ / ‖z - w‖)) ''
          {w : ℂ | P.derivative.eval w = 0}) := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨z + u, (hQ'_iff u).mp hu, ?_⟩
      rw [hQ_eval, norm_div, norm_mul, norm_inv, show z - (z + u) = -u by ring, norm_neg,
        norm_sub_rev (P.eval z) (P.eval (z + u)), mul_div_assoc]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w - z, (hQ'_iff (w - z)).mpr (by simpa using hw), ?_⟩
      rw [hQ_eval, add_sub_cancel, norm_div, norm_mul, norm_inv,
        norm_sub_rev (P.eval z) (P.eval w), norm_sub_rev z w, mul_div_assoc]
  have hP'_deg : 1 ≤ P.derivative.natDegree := by
    rw [natDegree_derivative]
    omega
  have hP'_ne : P.derivative ≠ 0 := fun h ↦ by simp [h] at hP'_deg
  have hsplits : P.derivative.Splits := IsAlgClosed.splits P.derivative
  obtain ⟨w0, hw0⟩ := Multiset.exists_mem_of_ne_zero (hsplits.roots_ne_zero (by omega))
  have hcrit_ne : ({w : ℂ | P.derivative.eval w = 0} : Set ℂ).Nonempty :=
    ⟨w0, (mem_roots hP'_ne).mp hw0⟩
  have hinv_pos : 0 < (‖P.derivative.eval z‖)⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hsmale_eq : Polynomial.smaleNormalizedVal Q = Polynomial.smaleRatio P z := by
    rw [Polynomial.smaleNormalizedVal_def, Polynomial.smaleRatio_def, himg_eq,
      mul_csInf_image_pos hinv_pos hcrit_ne (crit_quot_bddBelow P z)]
  have hds_eq : Polynomial.dubininSugawaNormalizedVal Q = Polynomial.dubininSugawaRatio P z := by
    rw [Polynomial.dubininSugawaNormalizedVal_def, Polynomial.dubininSugawaRatio_def, himg_eq,
      mul_csSup_image_pos hinv_pos hcrit_ne (crit_quot_bddAbove hP z)]
  exact ⟨hQ_deg, hQ0, hQ1, hQ_eval, hQ'_iff, hsmale_eq, hds_eq⟩

private lemma exists_deriv_eval_ne_zero' {P : ℂ[X]} (hP : 2 ≤ P.natDegree) :
    ∃ z : ℂ, P.derivative.eval z ≠ 0 := by
  have hP'_deg : 1 ≤ P.derivative.natDegree := by
    rw [natDegree_derivative]
    omega
  have hP'_ne : P.derivative ≠ 0 := fun h0 ↦ by simp [h0] at hP'_deg
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset P.derivative.roots.toFinset
  exact ⟨z, fun h0 ↦ hz (Multiset.mem_toFinset.mpr ((mem_roots hP'_ne).mpr h0))⟩

private lemma smaleRatio_le_four {P : ℂ[X]} (hP : 2 ≤ P.natDegree) {z : ℂ}
    (hz : P.derivative.eval z ≠ 0) :
    Polynomial.smaleRatio P z ≤ 4 := by
  rw [Polynomial.smaleRatio_def]
  have h1 := smaleMeanValueTheorem_min hP hz
  have hpos : 0 < ‖P.derivative.eval z‖ := norm_pos_iff.mpr hz
  calc (‖P.derivative.eval z‖)⁻¹ *
        sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
          {w : ℂ | P.derivative.eval w = 0})
      ≤ (‖P.derivative.eval z‖)⁻¹ * (4 * ‖P.derivative.eval z‖) := by gcongr
    _ = 4 := by rw [mul_comm (4 : ℝ), ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

private lemma smaleRatio_bddAbove {P : ℂ[X]} (hP : 2 ≤ P.natDegree) :
    BddAbove (Polynomial.smaleRatio P '' {z : ℂ | P.derivative.eval z ≠ 0}) := by
  refine ⟨4, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact smaleRatio_le_four hP hz

private lemma smaleConst_le_four {P : ℂ[X]} (hP : 2 ≤ P.natDegree) :
    Polynomial.smaleConst P ≤ 4 := by
  rw [Polynomial.smaleConst_def]
  obtain ⟨z0, hz0⟩ := exists_deriv_eval_ne_zero' hP
  refine csSup_le ⟨_, z0, hz0, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact smaleRatio_le_four hP hz

private lemma smaleConst_bddAbove :
    BddAbove (Polynomial.smaleConst '' {P : ℂ[X] | 2 ≤ P.natDegree}) := by
  refine ⟨4, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact smaleConst_le_four hP

private lemma smaleNormalizedVal_eq_smaleRatio_zero {P : ℂ[X]} (h0 : P.eval 0 = 0)
    (h1 : P.derivative.eval 0 = 1) :
    Polynomial.smaleNormalizedVal P = Polynomial.smaleRatio P 0 := by
  rw [Polynomial.smaleNormalizedVal_def, Polynomial.smaleRatio_def, h1, norm_one, inv_one, one_mul]
  have heq : (fun w : ℂ ↦ ‖P.eval w / w‖) =
      (fun w : ℂ ↦ ‖P.eval 0 - P.eval w‖ / ‖0 - w‖) := by
    ext w
    rw [h0, zero_sub, zero_sub, norm_neg, norm_neg, norm_div]
  rw [heq]

private lemma dubininSugawaNormalizedVal_eq_ratio_zero {P : ℂ[X]} (h0 : P.eval 0 = 0)
    (h1 : P.derivative.eval 0 = 1) :
    Polynomial.dubininSugawaNormalizedVal P = Polynomial.dubininSugawaRatio P 0 := by
  rw [Polynomial.dubininSugawaNormalizedVal_def, Polynomial.dubininSugawaRatio_def, h1, norm_one,
    inv_one, one_mul]
  have heq : (fun w : ℂ ↦ ‖P.eval w / w‖) =
      (fun w : ℂ ↦ ‖P.eval 0 - P.eval w‖ / ‖0 - w‖) := by
    ext w
    rw [h0, zero_sub, zero_sub, norm_neg, norm_neg, norm_div]
  rw [heq]

private lemma smaleNormalizedVal_le_four {P : ℂ[X]} (hP : 2 ≤ P.natDegree)
    (h0 : P.eval 0 = 0) (h1 : P.derivative.eval 0 = 1) :
    Polynomial.smaleNormalizedVal P ≤ 4 := by
  rw [smaleNormalizedVal_eq_smaleRatio_zero h0 h1]
  exact smaleRatio_le_four hP (by rw [h1]; exact one_ne_zero)

private lemma smaleNormalizedVal_bddAbove :
    BddAbove (Polynomial.smaleNormalizedVal ''
      {P : ℂ[X] | 2 ≤ P.natDegree ∧ P.eval 0 = 0 ∧ P.derivative.eval 0 = 1}) := by
  refine ⟨4, ?_⟩
  rintro _ ⟨P, ⟨hP, h0, h1⟩, rfl⟩
  exact smaleNormalizedVal_le_four hP h0 h1

/-- **Normalization equivalence of universal Smale constants (`SMALE.tex`, line 156)**:
$M_0 = M$, i.e., the supremum of $S_0(P)$ over normalized polynomials ($P(0) = 0$, $P'(0) = 1$)
equals the supremum $M$ of $S(P)$ over all polynomials of degree $\ge 2$. -/
theorem smaleNormalizedSupConst_eq_smaleSupConst :
    smaleNormalizedSupConst = smaleSupConst := by
  rw [smaleNormalizedSupConst_def, smaleSupConst_def]
  obtain ⟨hdeg2, h02, h12, _⟩ := smaleNormalizedVal_extremal_poly 2 le_rfl
  have hne_norm : (Polynomial.smaleNormalizedVal ''
      {P : ℂ[X] | 2 ≤ P.natDegree ∧ P.eval 0 = 0 ∧ P.derivative.eval 0 = 1}).Nonempty :=
    ⟨_, _, ⟨le_of_eq hdeg2.symm, h02, h12⟩, rfl⟩
  have hne_unnorm : (Polynomial.smaleConst '' {P : ℂ[X] | 2 ≤ P.natDegree}).Nonempty :=
    ⟨_, (X ^ 2 : ℂ[X]), by rw [Set.mem_ofPred_eq, natDegree_X_pow], rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne_norm ?_
    rintro _ ⟨P, ⟨hP, h0, h1⟩, rfl⟩
    have hz0 : P.derivative.eval 0 ≠ 0 := by rw [h1]; exact one_ne_zero
    have hle1 : Polynomial.smaleNormalizedVal P ≤ Polynomial.smaleConst P := by
      rw [smaleNormalizedVal_eq_smaleRatio_zero h0 h1, Polynomial.smaleConst_def]
      exact le_csSup (smaleRatio_bddAbove hP) ⟨0, hz0, rfl⟩
    exact hle1.trans (le_csSup smaleConst_bddAbove ⟨P, hP, rfl⟩)
  · refine csSup_le hne_unnorm ?_
    rintro _ ⟨P, hP, rfl⟩
    rw [Polynomial.smaleConst_def]
    obtain ⟨z0, hz0⟩ := exists_deriv_eval_ne_zero' hP
    refine csSup_le ⟨_, z0, hz0, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hQ_deg, hQ0, hQ1, _, _, hsmale_eq, _⟩ := affineNormPoly_props hP hz
    rw [← hsmale_eq]
    exact le_csSup smaleNormalizedVal_bddAbove ⟨affineNormPoly P z, ⟨hQ_deg ▸ hP, hQ0, hQ1⟩, rfl⟩

/-- The normalized supremum constant satisfies $M_0 = 1$ if and only if the weak Smale Mean
Value Conjecture holds (`SMALE.tex`, lines 148–157). -/
theorem smaleNormalizedSupConst_eq_one_iff_smaleWeak :
    smaleNormalizedSupConst = 1 ↔ Polynomial.SmaleMeanValueConjectureWeak := by
  rw [smaleNormalizedSupConst_eq_smaleSupConst, smaleSupConst_eq_one_iff_smaleWeak]

/-- **Normalization equivalence for sharp Smale (`SMALE.tex`, line 148)**:
`Polynomial.SmaleNormalizedMeanValueConjecture` ($S_0(Q) \le (\deg Q - 1)/\deg Q$ for all
normalized $Q$) is equivalent to `Polynomial.SmaleMeanValueConjectureSharp`. -/
theorem smaleNormalizedMeanValueConjecture_iff_smaleSharp :
    Polynomial.SmaleNormalizedMeanValueConjecture ↔ Polynomial.SmaleMeanValueConjectureSharp := by
  rw [Polynomial.smaleNormalizedMeanValueConjecture_iff,
    Polynomial.smaleMeanValueConjectureSharp_iff]
  constructor
  · intro hNorm P hP z hz
    obtain ⟨hQ_deg, hQ0, hQ1, _, _, hsmale_eq, _⟩ := affineNormPoly_props hP hz
    have hQ_bound := hNorm (affineNormPoly P z) (hQ_deg ▸ hP) hQ0 hQ1
    rw [hQ_deg, hsmale_eq, Polynomial.smaleRatio_def] at hQ_bound
    have hpos : 0 < ‖P.derivative.eval z‖ := norm_pos_iff.mpr hz
    calc sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
            {w : ℂ | P.derivative.eval w = 0})
        = ‖P.derivative.eval z‖ *
            ((‖P.derivative.eval z‖)⁻¹ *
              sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
                {w : ℂ | P.derivative.eval w = 0})) := by
          rw [mul_inv_cancel_left₀ hpos.ne']
      _ ≤ ‖P.derivative.eval z‖ * (((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ)) := by gcongr
      _ = ((P.natDegree : ℝ) - 1) / (P.natDegree : ℝ) * ‖P.derivative.eval z‖ := mul_comm _ _
  · intro hSharp P hP h0 h1
    rw [smaleNormalizedVal_eq_smaleRatio_zero h0 h1, Polynomial.smaleRatio_def, h1, norm_one,
      inv_one, one_mul]
    have h := hSharp P hP 0 (by rw [h1]; exact one_ne_zero)
    simpa [h1] using h

/-- **Normalization equivalence for Dubinin–Sugawa (`SMALE.tex`, line 211)**:
`Polynomial.DubininSugawaNormalizedDualConjecture` ($(\deg Q)^{-1} \le DS_0(Q)$ for all
normalized $Q$) is equivalent to `Polynomial.DubininSugawaDualConjecture`. -/
theorem dubininSugawaNormalizedDualConjecture_iff_dubininSugawaDual :
    Polynomial.DubininSugawaNormalizedDualConjecture ↔ Polynomial.DubininSugawaDualConjecture := by
  rw [Polynomial.dubininSugawaNormalizedDualConjecture_iff,
    Polynomial.dubininSugawaDualConjecture_iff]
  constructor
  · intro hNorm P hP z hz
    obtain ⟨hQ_deg, hQ0, hQ1, _, _, _, hds_eq⟩ := affineNormPoly_props hP hz
    have hQ_bound := hNorm (affineNormPoly P z) (hQ_deg ▸ hP) hQ0 hQ1
    rw [hQ_deg, hds_eq, Polynomial.dubininSugawaRatio_def] at hQ_bound
    have hpos : 0 < ‖P.derivative.eval z‖ := norm_pos_iff.mpr hz
    calc ‖P.derivative.eval z‖ / (P.natDegree : ℝ)
        = ‖P.derivative.eval z‖ * ((P.natDegree : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ ≤ ‖P.derivative.eval z‖ *
            ((‖P.derivative.eval z‖)⁻¹ *
              sSup ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
                {w : ℂ | P.derivative.eval w = 0})) := by gcongr
      _ = sSup ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
            {w : ℂ | P.derivative.eval w = 0}) := by
          rw [mul_inv_cancel_left₀ hpos.ne']
  · intro hDS P hP h0 h1
    rw [dubininSugawaNormalizedVal_eq_ratio_zero h0 h1, Polynomial.dubininSugawaRatio_def, h1,
      norm_one, inv_one, one_mul]
    have h := hDS P hP 0 (by rw [h1]; exact one_ne_zero)
    simpa [h1, div_eq_mul_inv] using h

private lemma degTwo_normalized_crit_image {P : ℂ[X]} (hP : P.natDegree = 2)
    (h0 : P.eval 0 = 0) (h1 : P.derivative.eval 0 = 1) :
    ((fun w : ℂ ↦ ‖P.eval w / w‖) '' {w : ℂ | P.derivative.eval w = 0}) = {1 / 2} := by
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hP
  let a₂ : ℂ := P.coeff 2
  have ha2_ne : a₂ ≠ 0 := by
    dsimp [a₂]
    rw [← hP, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hP0
  have hsum : P = C (P.coeff 0) + C (P.coeff 1) * X + C a₂ * X ^ 2 := by
    have h1' := P.as_sum_range_C_mul_X_pow
    rw [hP] at h1'
    rw [h1', Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [a₂, add_assoc]
  have hc0 : P.coeff 0 = 0 := by
    have hev : P.eval 0 = P.coeff 0 := by
      conv_lhs => rw [hsum]
      simp
    rw [← hev, h0]
  have hderiv : P.derivative = C (P.coeff 1) + C (2 * a₂) * X := by
    conv_lhs => rw [hsum]
    simp only [derivative_add, derivative_C, derivative_mul, derivative_X, derivative_pow,
      Nat.cast_ofNat, C_mul]
    ring
  have hc1 : P.coeff 1 = 1 := by
    have hev : P.derivative.eval 0 = P.coeff 1 := by
      rw [hderiv]
      simp
    rw [← hev, h1]
  have hP_eq : P = X + C a₂ * X ^ 2 := by
    rw [hsum, hc0, hc1, C_0, C_1, zero_add, one_mul]
  have hP'_eq : P.derivative = 1 + C (2 * a₂) * X := by
    rw [hderiv, hc1, C_1]
  let w₀ : ℂ := -(2 * a₂)⁻¹
  have h2a2_ne : (2 : ℂ) * a₂ ≠ 0 := mul_ne_zero two_ne_zero ha2_ne
  have hw₀_ne : w₀ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h2a2_ne)
  have hcrit_iff : ∀ w : ℂ, P.derivative.eval w = 0 ↔ w = w₀ := by
    intro w
    rw [hP'_eq]
    simp only [eval_add, eval_one, eval_mul, eval_C, eval_X]
    constructor
    · intro hw
      have hw1 : (2 * a₂) * w = -1 := by linear_combination hw
      calc w = (2 * a₂)⁻¹ * ((2 * a₂) * w) := by rw [← mul_assoc, inv_mul_cancel₀ h2a2_ne, one_mul]
        _ = w₀ := by rw [hw1]; dsimp [w₀]; ring
    · rintro rfl
      dsimp [w₀]
      rw [mul_neg, mul_inv_cancel₀ h2a2_ne, add_neg_cancel]
  have hval : ‖P.eval w₀ / w₀‖ = 1 / 2 := by
    have hPw : P.eval w₀ = (1 / 2 : ℂ) * w₀ := by
      rw [hP_eq]
      simp only [eval_add, eval_X, eval_mul, eval_C, eval_pow]
      have ha2w : a₂ * w₀ = -1 / 2 := by
        dsimp [w₀]
        field_simp [ha2_ne]
      calc w₀ + a₂ * w₀ ^ 2 = w₀ * (1 + a₂ * w₀) := by ring
        _ = (1 / 2 : ℂ) * w₀ := by rw [ha2w]; ring
    rw [hPw, mul_div_cancel_right₀ _ hw₀_ne]
    norm_num
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [(hcrit_iff w).mp hw, hval]
  · rintro rfl
    exact ⟨w₀, (hcrit_iff w₀).mpr rfl, hval⟩

/-- **Degree-2 normalized Smale value (`SMALE.tex`, line 152)**: every normalized quadratic
complex polynomial satisfies $S_0(P) = 1/2$. -/
theorem smaleNormalizedMeanValue_degTwo {P : ℂ[X]} (hP : P.natDegree = 2)
    (h0 : P.eval 0 = 0) (h1 : P.derivative.eval 0 = 1) :
    Polynomial.smaleNormalizedVal P = 1 / 2 := by
  rw [Polynomial.smaleNormalizedVal_def, degTwo_normalized_crit_image hP h0 h1, csInf_singleton]

/-- **Degree-2 normalized Dubinin–Sugawa value (`SMALE.tex`, line 215)**: every normalized
quadratic complex polynomial satisfies $DS_0(P) = 1/2$. -/
theorem dubininSugawaNormalizedDual_degTwo {P : ℂ[X]} (hP : P.natDegree = 2)
    (h0 : P.eval 0 = 0) (h1 : P.derivative.eval 0 = 1) :
    Polynomial.dubininSugawaNormalizedVal P = 1 / 2 := by
  rw [Polynomial.dubininSugawaNormalizedVal_def, degTwo_normalized_crit_image hP h0 h1,
    csSup_singleton]

end AffineNormalization

section CStarComplexEquivalences

private lemma list_ofFn_cast_eq_map {α β : Type*} (l : List α) {n : ℕ} (hn : l.length = n)
    (f : α → β) :
    List.ofFn (fun i : Fin n ↦ f (l[i.1]'(Nat.lt_of_lt_of_eq i.2 hn.symm))) = l.map f := by
  subst hn
  exact List.ofFn_getElem_eq_map l f

private lemma exists_factoredAsPoly_of_complex {P : ℂ[X]} (hP : 2 ≤ P.natDegree) :
    ∃ a : Fin P.natDegree → ℂ,
      P = C P.leadingCoeff * factoredAsPoly a ∧
        P.leadingCoeff ≠ 0 := by
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hP
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.toList.length = P.natDegree := by
    rw [Multiset.length_toList, hsplits.natDegree_eq_card_roots]
  let a : Fin P.natDegree → ℂ :=
    fun i ↦ P.roots.toList[i.1]'(Nat.lt_of_lt_of_eq i.2 hcard.symm)
  refine ⟨a, ?_, leadingCoeff_ne_zero.mpr hP0⟩
  have hprod : factoredAsPoly a = (P.roots.map (X - C ·)).prod := by
    rw [factoredAsPoly_def, ← List.prod_ofFn]
    change (List.ofFn (fun i : Fin P.natDegree ↦
      (fun r : ℂ ↦ X - C r)
        (P.roots.toList[i.1]'(Nat.lt_of_lt_of_eq i.2 hcard.symm)))).prod =
      (P.roots.map (X - C ·)).prod
    rw [list_ofFn_cast_eq_map P.roots.toList hcard (fun r : ℂ ↦ X - C r), ← Multiset.prod_coe,
      ← Multiset.map_coe, Multiset.coe_toList]
  rw [hprod]
  exact hsplits.eq_prod_roots

private lemma factored_eval_and_deriv_scaling {n : ℕ} (c : ℂ) (a : Fin n → ℂ) (P : ℂ[X])
    (hP_eq : P = C c * factoredAsPoly a) :
    (∀ u : ℂ, P.eval u = c * factoredPoly a u) ∧
      (∀ u : ℂ, P.derivative.eval u = c * factoredPolyDeriv a u) := by
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [hP_eq, eval_mul, eval_C, eval_factoredAsPoly]
  · rw [hP_eq, derivative_C_mul, eval_mul, eval_C, eval_derivative_factoredAsPoly]

private lemma complex_poly_factor_setup {P : ℂ[X]} (hP : 2 ≤ P.natDegree) {z : ℂ}
    (hz : P.derivative.eval z ≠ 0) :
    ∃ a : Fin P.natDegree → ℂ,
      (∀ u : ℂ, P.eval u = P.leadingCoeff * factoredPoly a u) ∧
      (∀ u : ℂ, P.derivative.eval u = P.leadingCoeff * factoredPolyDeriv a u) ∧
      factoredPolyDeriv a z ≠ 0 := by
  obtain ⟨a, hP_eq, _⟩ := exists_factoredAsPoly_of_complex hP
  obtain ⟨heval, hderiv⟩ := factored_eval_and_deriv_scaling P.leadingCoeff a P hP_eq
  refine ⟨a, heval, hderiv, fun h0 ↦ ?_⟩
  rw [hderiv z, h0, mul_zero] at hz
  exact hz rfl

/-- **Full classical ↔ C⋆-algebraic weak Smale equivalence over $\mathcal{A} = \mathbb{C}$**:
`(∀ n : ℕ, CStarSmaleConjectureWeak ℂ n)` is equivalent to
`Polynomial.SmaleMeanValueConjectureWeak`. -/
theorem cstarSmaleWeak_complex_iff :
    (∀ n : ℕ, CStarSmaleConjectureWeak ℂ n) ↔ Polynomial.SmaleMeanValueConjectureWeak := by
  refine ⟨fun hCStar ↦ smaleMeanValueConjectureWeak_iff_exists.mpr ?_,
    fun h n ↦ smaleMeanValueWeak_implies_cstarSmaleWeak_complex n h⟩
  intro P hP z hz
  obtain ⟨a, heval, hderiv, hz_a⟩ := complex_poly_factor_setup hP hz
  obtain ⟨w, hw_a, hle_a⟩ := (cstarSmaleConjectureWeak_def ℂ P.natDegree).mp
    (hCStar P.natDegree) hP a z hz_a
  refine ⟨w, by rw [hderiv w, hw_a, mul_zero], ?_⟩
  rw [heval z, heval w, hderiv z, ← mul_sub, norm_mul, norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hle_a (norm_nonneg _)

/-- **Full classical ↔ C⋆-algebraic sharp Smale equivalence over $\mathcal{A} = \mathbb{C}$**:
`(∀ n : ℕ, CStarSmaleConjectureSharp ℂ n)` is equivalent to
`Polynomial.SmaleMeanValueConjectureSharp`. -/
theorem cstarSmaleSharp_complex_iff :
    (∀ n : ℕ, CStarSmaleConjectureSharp ℂ n) ↔ Polynomial.SmaleMeanValueConjectureSharp := by
  refine ⟨fun hCStar ↦ smaleMeanValueConjectureSharp_iff_exists.mpr ?_,
    fun h n ↦ smaleMeanValueSharp_implies_cstarSmaleSharp_complex n h⟩
  intro P hP z hz
  obtain ⟨a, heval, hderiv, hz_a⟩ := complex_poly_factor_setup hP hz
  obtain ⟨w, hw_a, hle_a⟩ := (cstarSmaleConjectureSharp_def ℂ P.natDegree).mp
    (hCStar P.natDegree) hP a z hz_a
  refine ⟨w, by rw [hderiv w, hw_a, mul_zero], ?_⟩
  rw [heval z, heval w, hderiv z, ← mul_sub, norm_mul, norm_mul, mul_div_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hle_a (norm_nonneg _)

/-- **Full classical ↔ C⋆-algebraic disjunctive Smale equivalence over $\mathcal{A} = \mathbb{C}$**:
`(∀ n : ℕ, CStarSmaleConjecture ℂ n)` is equivalent to `Polynomial.SmaleMeanValueConjecture`. -/
theorem cstarSmale_complex_iff :
    (∀ n : ℕ, CStarSmaleConjecture ℂ n) ↔ Polynomial.SmaleMeanValueConjecture := by
  have h1 : (∀ n : ℕ, CStarSmaleConjecture ℂ n) ↔ (∀ n : ℕ, CStarSmaleConjectureWeak ℂ n) :=
    forall_congr' fun _ ↦ cstarSmaleConjecture_iff_weak
  exact h1.trans (cstarSmaleWeak_complex_iff.trans smaleMeanValueConjecture_iff_weak.symm)

/-- **Full classical ↔ C⋆-algebraic Dubinin–Sugawa equivalence over $\mathcal{A} = \mathbb{C}$**:
`(∀ n : ℕ, CStarDubininSugawaConjecture ℂ n)` is equivalent to
`Polynomial.DubininSugawaDualConjecture`. -/
theorem cstarDubininSugawa_complex_iff :
    (∀ n : ℕ, CStarDubininSugawaConjecture ℂ n) ↔ Polynomial.DubininSugawaDualConjecture := by
  refine ⟨fun hCStar ↦ dubininSugawaDualConjecture_iff_exists.mpr ?_,
    fun h n ↦ dubininSugawaDual_implies_cstarDS_complex n h⟩
  intro P hP z hz
  obtain ⟨a, heval, hderiv, hz_a⟩ := complex_poly_factor_setup hP hz
  obtain ⟨w, hw_a, hle_a⟩ := (cstarDubininSugawaConjecture_def ℂ P.natDegree).mp
    (hCStar P.natDegree) hP a z hz_a
  refine ⟨w, by rw [hderiv w, hw_a, mul_zero], ?_⟩
  rw [heval z, heval w, hderiv z, ← mul_sub, norm_mul, norm_mul, mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hle_a (norm_nonneg _)

end CStarComplexEquivalences

section BanachWitness

private lemma dualNumber_two_fst' : (2 : DualNumber ℂ).fst = 2 := by
  simpa using TrivSqZeroExt.fst_natCast (R := ℂ) (M := ℂ) 2

private lemma dualNumber_two_snd' : (2 : DualNumber ℂ).snd = 0 := by
  simpa using TrivSqZeroExt.snd_natCast (R := ℂ) (M := ℂ) 2

/-- Intended-domain witness over the non-C⋆-algebraic unital commutative complex Banach algebra
`DualNumber ℂ` (`\|1\| = 1`, `ε ^ 2 = 0`): for `a = ![0, -1]`, the polynomial
$P(z) = z(z + 1)$ satisfies $P(0) = 0$, $P'(0) = 1$, unique critical point $w = -1/2$ with
$\|P(w)\| / \|w\| = 1/2$, and non-critical dual-number point $z = \varepsilon$ with
$P'(\varepsilon) = 1 + 2\varepsilon \ne 0$. -/
theorem banach_dualNumbers_normalized_degTwo_witness :
    let a : Fin 2 → DualNumber ℂ := ![0, -1]
    let w : DualNumber ℂ := ((-1 / 2 : ℂ)) • (1 : DualNumber ℂ)
    let z : DualNumber ℂ := DualNumber.eps
    a 0 ≠ a 1 ∧ factoredPoly a 0 = 0 ∧ factoredPolyDeriv a 0 = 1 ∧
      factoredPolyDeriv a w = 0 ∧ ‖factoredPoly a w‖ / ‖w‖ = 1 / 2 ∧
      factoredPolyDeriv a z ≠ 0 := by
  intro a w z
  have ha_ne : a 0 ≠ a 1 := by
    intro h0
    have hfst := congrArg TrivSqZeroExt.fst h0
    simp [a] at hfst
  have hp0 : factoredPoly a 0 = 0 := by
    dsimp [a]
    rw [factoredPoly_two]
    simp
  have hp'0 : factoredPolyDeriv a 0 = 1 := by
    dsimp [a]
    rw [factoredPolyDeriv_two]
    simp
  have hwfst : w.fst = -1 / 2 := by
    simp [w]
  have hwsnd : w.snd = 0 := by
    simp [w]
  have hpw' : factoredPolyDeriv a w = 0 := by
    dsimp [a]
    rw [factoredPolyDeriv_two]
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, dualNumber_two_fst', hwfst,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_zero, TrivSqZeroExt.fst_neg,
        TrivSqZeroExt.fst_one]
      ring
    · simp only [TrivSqZeroExt.snd_sub, DualNumber.snd_mul, dualNumber_two_fst',
        dualNumber_two_snd', hwfst, hwsnd, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_zero,
        TrivSqZeroExt.snd_neg, TrivSqZeroExt.snd_one]
      ring
  have hpw : factoredPoly a w = ((-1 / 4 : ℂ)) • (1 : DualNumber ℂ) := by
    dsimp [a]
    rw [factoredPoly_two]
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_zero, hwfst,
        TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_smul, smul_eq_mul]
      ring
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_zero, hwfst, hwsnd,
        TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_zero, TrivSqZeroExt.fst_neg,
        TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_neg, TrivSqZeroExt.snd_one,
        TrivSqZeroExt.snd_smul, smul_eq_mul]
      ring
  have hnorm_w : ‖w‖ = 1 / 2 := by
    rw [TrivSqZeroExt.norm_def, hwfst, hwsnd, norm_zero, add_zero]
    norm_num
  have hnorm_pw : ‖factoredPoly a w‖ = 1 / 4 := by
    rw [hpw, TrivSqZeroExt.norm_def, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul,
      TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, smul_eq_mul, mul_one, smul_zero,
      norm_zero, add_zero]
    norm_num
  have hratio : ‖factoredPoly a w‖ / ‖w‖ = 1 / 2 := by
    rw [hnorm_pw, hnorm_w]
    norm_num
  have hz' : factoredPolyDeriv a z ≠ 0 := by
    dsimp [a, z]
    rw [factoredPolyDeriv_two]
    intro h0
    have hfst := congrArg TrivSqZeroExt.fst h0
    simp at hfst
  exact ⟨ha_ne, hp0, hp'0, hpw', hratio, hz'⟩

end BanachWitness

end Papers.arxiv_2206_08154
