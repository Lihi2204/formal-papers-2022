module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibragim A. Tlyustangelov, "On symmetries of
   3-dimensional algebraic continued fractions", arXiv:2212.04758 (arXiv:2212.04758v1),
   https://arxiv.org/abs/2212.04758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04758.Defs
public import Papers.arxiv_2212_04758.ModelClasses
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2212_04758.AlgebraicEigenbasis
import Papers.arxiv_2212_04758.LatticeSymmetryForms
import Papers.arxiv_2212_04758.SymmetryMatricesPrime

/-!
# Explicit Errata Counterexamples and Repairs for `arXiv:2212.04758v1`

This module formalizes explicit intended-domain counterexamples and sharp repairs for two source
errata in I. A. Tlyustangelov, *On symmetries of 3-dimensional algebraic continued fractions*
(`arXiv:2212.04758v1`), verified under standard Lean axioms. (The third erratum, Lemma 7 item `(10)`
at `main.tex:494`, is refuted unconditionally by `not_printedBasisCase22_ten` in
`LatticeSymmetryForms.lean`.)

## Main declarations

* `Papers.arxiv_2212_04758.exists_properCyclicSymmetry_primeG_one_and_not_printedBasisCase4`
* `Papers.arxiv_2212_04758.case5_printed_X5_linear_inconsistency`
* `Papers.arxiv_2212_04758.case5_corrected_X5_vec4`

## Source correspondence

* `main.tex` (`arXiv:2212.04758v1`):
  Section 4 Lemma 8 (, `main.tex:2244-2286`) and Section 6 Case `(5)`
  (`main.tex:3901-3905, 3993-3997`).

## Formalization Notes

* Literal Lemma 8 (`main.tex:2249-2261`) omits `(2)`;
  `exists_properCyclicSymmetry_primeG_one_and_not_printedBasisCase4` constructs a cyclic quartic
  algebraic continued fraction (via `X^4 - X^3 - 6X^2 + X + 1`) admitting `G'_2` (`primeG 1`) as a
  proper cyclic symmetry while refuting `PrintedBasisCase4`.
* Case `(5)` (`main.tex:3902, 3994`) prints `\vec e_1 + \vec e_2` instead of
  `\vec e_1 + \vec e_2 + \vec e_4`; `case5_printed_X5_linear_inconsistency` proves the printed
  linearity contradiction and `case5_corrected_X5_vec4` proves the sharp corrected formula.
-/

public section

namespace Papers.arxiv_2212_04758

open KleinPolyhedron IntermediateField NumberField NumberField.InfinitePlace Polynomial
open scoped IntermediateField NumberField Polynomial

/-! ### Shared quartic field helpers -/

private lemma monic_and_natDegree_four_of_cubic_tail {R : Type*} [CommRing R] [Nontrivial R]
    {r : R[X]} (hr : r.degree ≤ ((3 : ℕ) : WithBot ℕ)) :
    (Polynomial.X ^ 4 + r).Monic ∧ (Polynomial.X ^ 4 + r).natDegree = 4 := by
  have hlt : r.degree < (Polynomial.X ^ 4 : R[X]).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt hr (WithBot.coe_lt_coe.mpr (by decide))
  refine ⟨(Polynomial.monic_X_pow 4).add_of_left hlt, ?_⟩
  have hdeg : (Polynomial.X ^ 4 + r).degree = ((4 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_add_eq_left_of_degree_lt hlt).trans (Polynomial.degree_X_pow 4)
  have hne : (Polynomial.X ^ 4 + r : R[X]) ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.degree_zero] at hdeg
    exact WithBot.bot_ne_coe hdeg
  rw [Polynomial.degree_eq_natDegree hne] at hdeg
  exact WithBot.coe_inj.mp hdeg

private lemma linearIndependent_quartic_powers {x : ℝ}
    (hdeg : (minpoly ℚ x).natDegree = 4) :
    LinearIndependent ℚ (![1, x, x ^ 2, x ^ 3] : Fin 4 → ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let P : ℚ[X] := Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X +
    Polynomial.C (c 2) * Polynomial.X ^ 2 + Polynomial.C (c 3) * Polynomial.X ^ 3
  have haev : Polynomial.aeval x P = 0 := by
    have hev : Polynomial.aeval x P =
        ∑ k : Fin 4, c k • (![1, x, x ^ 2, x ^ 3] : Fin 4 → ℝ) k := by
      simp only [P, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Rat.smul_def, map_add, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, eq_ratCast]
      ring
    exact hev.trans hc
  have hcoeff : ∀ k : Fin 4, P.coeff k.1 = c k := fun k ↦ by
    fin_cases k <;> simp [P, Polynomial.coeff_X_pow]
  by_contra hne
  push Not at hne
  rcases hne with ⟨k₀, hk₀⟩
  have hP0 : P ≠ 0 := fun h0 ↦ hk₀ (by simpa [h0] using (hcoeff k₀).symm)
  have hP_deg : P.natDegree ≤ 3 := by
    have h0 : (Polynomial.C (c 0)).natDegree ≤ 3 := (Polynomial.natDegree_C _).trans_le (by decide)
    have h1 : (Polynomial.C (c 1) * Polynomial.X).natDegree ≤ 3 :=
      ((Polynomial.natDegree_C_mul_le (c 1) Polynomial.X).trans_eq Polynomial.natDegree_X).trans
        (by decide)
    have h2 : (Polynomial.C (c 2) * Polynomial.X ^ 2).natDegree ≤ 3 :=
      (Polynomial.natDegree_C_mul_X_pow_le _ 2).trans (by decide)
    have h3 : (Polynomial.C (c 3) * Polynomial.X ^ 3).natDegree ≤ 3 :=
      Polynomial.natDegree_C_mul_X_pow_le _ 3
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le h0 h1)) h2)) h3)
  have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ x haev) hP0
  omega

private lemma span_rat_eq_of_four_linIndep {K : IntermediateField ℚ ℝ}
    (hfin : Module.finrank ℚ K = 4) {v : Fin 4 → ℝ} (hv : ∀ i : Fin 4, v i ∈ K)
    (hli : LinearIndependent ℚ v) :
    Submodule.span ℚ (Set.range v) = K.toSubmodule := by
  let bK : Fin 4 → K := fun i ↦ ⟨v i, hv i⟩
  have hbK_li : LinearIndependent ℚ bK := Fintype.linearIndependent_iff.mpr fun c hc ↦
    Fintype.linearIndependent_iff.mp hli c (by simpa [bK] using congrArg (K.val : K → ℝ) hc)
  have hbK_span : Submodule.span ℚ (Set.range bK) = ⊤ :=
    hbK_li.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hfin])
  have hmap := congrArg (Submodule.map K.val.toLinearMap) hbK_span
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_map,
    show (K.val.toLinearMap '' Set.range bK) = Set.range v by ext; simp [bK]] at hmap
  exact hmap.trans (by ext; simp)

private noncomputable def ringHomRealEquivRealComplex (K : Type*) [Field K] :
    (K →+* ℝ) ≃ { φ : K →+* ℂ // ComplexEmbedding.IsReal φ } where
  toFun σ := ⟨Complex.ofRealHom.comp σ, by
    rw [ComplexEmbedding.isReal_iff]; ext x; simp [ComplexEmbedding.conjugate_coe_eq]⟩
  invFun φ := φ.2.embedding
  left_inv σ := by
    ext x; exact Complex.ofReal_injective (by simp [ComplexEmbedding.IsReal.coe_embedding_apply])
  right_inv φ :=
    Subtype.ext <| RingHom.ext fun x ↦ ComplexEmbedding.IsReal.coe_embedding_apply φ.2 x

private theorem card_ringHom_real_eq_nrRealPlaces_local (K : Type*) [Field K] [NumberField K] :
    Fintype.card (K →+* ℝ) = nrRealPlaces K := by
  classical
  let instFin : Fintype (K →+* ℝ) := Fintype.ofEquiv _ (ringHomRealEquivRealComplex K).symm
  convert (Fintype.card_congr (ringHomRealEquivRealComplex K)).trans (card_real_embeddings K)

private lemma isTotallyReal_of_four_real_hom {K : IntermediateField ℚ ℝ}
    (hfin : Module.finrank ℚ K = 4)
    {f : Fin 4 → (K →ₐ[ℚ] ℝ)} (hf : Function.Injective f) :
    NumberField K ∧ NumberField.IsTotallyReal K := by
  have hFD : FiniteDimensional ℚ K := Module.finite_of_finrank_eq_succ hfin
  have hNF : NumberField K := NumberField.of_module_finite ℚ K
  refine ⟨hNF, ?_⟩
  rw [← nrComplexPlaces_eq_zero_iff]
  have hle : 4 ≤ Fintype.card (K →+* ℝ) := by
    have hinj : Function.Injective (fun k : Fin 4 ↦ (f k).toRingHom) := fun i j h ↦
      hf (AlgHom.ext fun x ↦ RingHom.congr_fun h x)
    simpa using Fintype.card_le_of_injective _ hinj
  have hreal : 4 ≤ nrRealPlaces K := by rwa [← card_ringHom_real_eq_nrRealPlaces_local K]
  have hsum := card_add_two_mul_card_eq_rank K
  omega

/-! ### Explicit cyclic quartic witness refuting literal printed Lemma 8 on `G'_2` -/

private noncomputable def c4PolyZ : ℤ[X] :=
  Polynomial.X ^ 4 - Polynomial.X ^ 3 - Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.X + 1

private lemma c4PolyZ_monic_deg :
    c4PolyZ.Monic ∧ c4PolyZ.natDegree = 4 := by
  have h_assoc : c4PolyZ = Polynomial.X ^ 4 + (-Polynomial.X ^ 3 -
      Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.X + 1) := by
    simp only [c4PolyZ]; ring
  rw [h_assoc]
  refine monic_and_natDegree_four_of_cubic_tail ?_
  have h3 : (-Polynomial.X ^ 3 : ℤ[X]).degree ≤ ((3 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_neg, Polynomial.degree_X_pow]
  have h2 : (Polynomial.C (6 : ℤ) * Polynomial.X ^ 2).degree ≤ ((3 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_C_mul_X_pow_le 2 (6 : ℤ)).trans (WithBot.coe_le_coe.mpr (by decide))
  have h1 : (Polynomial.X : ℤ[X]).degree ≤ ((3 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_X]; exact WithBot.coe_le_coe.mpr (by decide)
  have h0 : (1 : ℤ[X]).degree ≤ ((3 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_one_le.trans (WithBot.coe_le_coe.mpr (by decide))
  exact (Polynomial.degree_add_le _ _).trans (max_le
    ((Polynomial.degree_add_le _ _).trans (max_le
      ((Polynomial.degree_sub_le _ _).trans (max_le h3 h2)) h1)) h0)

private lemma zmod3_no_root :
    ∀ r : ZMod 3, r ^ 4 - r ^ 3 - 6 * r ^ 2 + r + 1 ≠ 0 := by decide

private lemma zmod3_no_quad_factor :
    ∀ a b c d : ZMod 3, ¬ (a + c = -1 ∧ a * c + b + d = -6 ∧ a * d + b * c = 1 ∧ b * d = 1) := by
  decide

private lemma zmod3_unit_sq_eq_one : ∀ u : ZMod 3, u ≠ 0 → u * u = 1 := by decide

private lemma zmod3_linear_root : ∀ a b : ZMod 3, a ≠ 0 → ∃ r : ZMod 3, a * r + b = 0 := by decide

private lemma int_unit_cast_zmod3_ne_zero {z : ℤ} (hz : IsUnit z) :
    (Int.castRingHom (ZMod 3) z) ≠ 0 := by
  rcases Int.isUnit_iff.mp hz with rfl | rfl <;> decide

private lemma natDegree_map_zmod3_of_isUnit_leadingCoeff {g : ℤ[X]}
    (hg : IsUnit g.leadingCoeff) :
    (g.map (Int.castRingHom (ZMod 3))).natDegree = g.natDegree := by
  refine le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff]
  exact int_unit_cast_zmod3_ne_zero hg

private lemma irreducible_c4PolyQ :
    Irreducible (c4PolyZ.map (Int.castRingHom ℚ)) := by
  rw [show (Int.castRingHom ℚ : ℤ →+* ℚ) = algebraMap ℤ ℚ from rfl,
    ← c4PolyZ_monic_deg.1.irreducible_iff_irreducible_map_fraction_map]
  have hnot_unit : ¬ IsUnit c4PolyZ := fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [c4PolyZ_monic_deg.2] at h0
    omega
  refine ⟨hnot_unit, fun g h hab ↦ ?_⟩
  have hlc : g.leadingCoeff * h.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hab]
    exact c4PolyZ_monic_deg.1.leadingCoeff
  have hgu : IsUnit g.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨h.leadingCoeff, hlc⟩
  have hhu : IsUnit h.leadingCoeff :=
    isUnit_iff_exists_inv.mpr ⟨g.leadingCoeff, (mul_comm _ _).trans hlc⟩
  by_cases hg0 : g.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg0]
    have hu' : IsUnit (g.coeff 0) := by simpa [Polynomial.leadingCoeff, hg0] using hgu
    exact RingHom.isUnit_map Polynomial.C hu'
  by_cases hh0 : h.natDegree = 0
  · right
    rw [Polynomial.eq_C_of_natDegree_eq_zero hh0]
    have hu' : IsUnit (h.coeff 0) := by simpa [Polynomial.leadingCoeff, hh0] using hhu
    exact RingHom.isUnit_map Polynomial.C hu'
  exfalso
  have hg_nz : g ≠ 0 := fun h0 ↦ by simp [h0] at hgu
  have hh_nz : h ≠ 0 := fun h0 ↦ by simp [h0] at hhu
  have hsum_deg : g.natDegree + h.natDegree = 4 := by
    rw [← Polynomial.natDegree_mul hg_nz hh_nz, ← hab, c4PolyZ_monic_deg.2]
  let φ := Int.castRingHom (ZMod 3)
  let g3 := g.map φ
  let h3 := h.map φ
  let f3 := c4PolyZ.map φ
  have hf3_mul : f3 = g3 * h3 := by simp [f3, g3, h3, hab, Polynomial.map_mul]
  have hf3_eval : ∀ r : ZMod 3, f3.eval r ≠ 0 := fun r ↦ by
    have hev : f3.eval r = r ^ 4 - r ^ 3 - 6 * r ^ 2 + r + 1 := by
      simp [f3, c4PolyZ, φ]
    rw [hev]; exact zmod3_no_root r
  have hg3_deg : g3.natDegree = g.natDegree := natDegree_map_zmod3_of_isUnit_leadingCoeff hgu
  have hh3_deg : h3.natDegree = h.natDegree := natDegree_map_zmod3_of_isUnit_leadingCoeff hhu
  have hdeg1_contra : ∀ p q : (ZMod 3)[X], f3 = p * q → p.natDegree = 1 → False :=
    fun p q hpq hp1 ↦ by
      have hlc_nz : p.leadingCoeff ≠ 0 := fun h0 ↦ by
        rw [Polynomial.leadingCoeff_eq_zero] at h0; simp [h0] at hp1
      have hp_eq : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
        have has := Polynomial.as_sum_range_C_mul_X_pow p
        rw [hp1, Finset.sum_range_succ, Finset.sum_range_one] at has
        rw [has]; simp [add_comm]
      have hc1_nz : p.coeff 1 ≠ 0 := by rwa [Polynomial.leadingCoeff, hp1] at hlc_nz
      rcases zmod3_linear_root (p.coeff 1) (p.coeff 0) hc1_nz with ⟨r, hr⟩
      have hev : f3.eval r = 0 := by
        rw [hpq, Polynomial.eval_mul, hp_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          hr, zero_mul]
      exact hf3_eval r hev
  have hg_pos : 1 ≤ g.natDegree := Nat.pos_of_ne_zero hg0
  have hh_pos : 1 ≤ h.natDegree := Nat.pos_of_ne_zero hh0
  have hcases : (g.natDegree = 1) ∨ (h.natDegree = 1) ∨ (g.natDegree = 2 ∧ h.natDegree = 2) := by
    omega
  rcases hcases with h1 | h1 | ⟨hg2, hh2⟩
  · exact hdeg1_contra g3 h3 hf3_mul (hg3_deg.trans h1)
  · exact hdeg1_contra h3 g3 (hf3_mul.trans (mul_comm g3 h3)) (hh3_deg.trans h1)
  · have hg3_2 : g3.natDegree = 2 := hg3_deg.trans hg2
    have hh3_2 : h3.natDegree = 2 := hh3_deg.trans hh2
    have hlc_g3 : g3.leadingCoeff ≠ 0 := fun h0 ↦ by
      rw [Polynomial.leadingCoeff_eq_zero] at h0; simp [h0] at hg3_2
    have hlc_h3 : h3.leadingCoeff ≠ 0 := fun h0 ↦ by
      rw [Polynomial.leadingCoeff_eq_zero] at h0; simp [h0] at hh3_2
    let u := g3.leadingCoeff
    let v := h3.leadingCoeff
    have huv : u * v = 1 := by
      have hmul_nz : g3.leadingCoeff * h3.leadingCoeff ≠ 0 :=
        (by decide : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → x * y ≠ 0) _ _ hlc_g3 hlc_h3
      have hlc3 : (g3 * h3).leadingCoeff = 1 := by
        rw [← hf3_mul]
        have hf3_mon : f3.Monic := c4PolyZ_monic_deg.1.map φ
        exact hf3_mon.leadingCoeff
      exact (Polynomial.leadingCoeff_mul' hmul_nz).symm.trans hlc3
    let P1 := Polynomial.C u * g3
    let P2 := Polynomial.C v * h3
    have hP12 : P1 * P2 = f3 := by
      calc P1 * P2 = Polynomial.C (u * v) * (g3 * h3) := by
            simp only [P1, P2, Polynomial.C_mul]; ring
        _ = f3 := by rw [huv, Polynomial.C_1, one_mul, ← hf3_mul]
    have hP1_eq : P1 = Polynomial.X ^ 2 + Polynomial.C (P1.coeff 1) * Polynomial.X +
        Polynomial.C (P1.coeff 0) := by
      have hdeg1 : P1.natDegree ≤ 2 := (Polynomial.natDegree_C_mul_le _ _).trans hg3_2.le
      have has := Polynomial.as_sum_range_C_mul_X_pow' P1 (by omega : P1.natDegree < 3)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at has
      have hcoeff2 : P1.coeff 2 = 1 := by
        change (Polynomial.C u * g3).coeff 2 = 1
        rw [Polynomial.coeff_C_mul, show g3.coeff 2 = u by rw [← hg3_2]; rfl,
          zmod3_unit_sq_eq_one u hlc_g3]
      rw [has, hcoeff2]
      simp [add_comm, add_left_comm]
    have hP2_eq : P2 = Polynomial.X ^ 2 + Polynomial.C (P2.coeff 1) * Polynomial.X +
        Polynomial.C (P2.coeff 0) := by
      have hdeg2 : P2.natDegree ≤ 2 := (Polynomial.natDegree_C_mul_le _ _).trans hh3_2.le
      have has := Polynomial.as_sum_range_C_mul_X_pow' P2 (by omega : P2.natDegree < 3)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at has
      have hcoeff2 : P2.coeff 2 = 1 := by
        change (Polynomial.C v * h3).coeff 2 = 1
        rw [Polynomial.coeff_C_mul, show h3.coeff 2 = v by rw [← hh3_2]; rfl,
          zmod3_unit_sq_eq_one v hlc_h3]
      rw [has, hcoeff2]
      simp [add_comm, add_left_comm]
    let a := P1.coeff 1; let b := P1.coeff 0
    let c := P2.coeff 1; let d := P2.coeff 0
    have hf3_eq : f3 = Polynomial.X ^ 4 + Polynomial.C (a + c) * Polynomial.X ^ 3 +
        Polynomial.C (a * c + b + d) * Polynomial.X ^ 2 +
        Polynomial.C (a * d + b * c) * Polynomial.X + Polynomial.C (b * d) := by
      rw [← hP12]; conv_lhs => rw [hP1_eq, hP2_eq]
      simp only [Polynomial.C_add, Polynomial.C_mul]
      ring
    have h6 : Polynomial.map φ (Polynomial.C (6 : ℤ)) = 0 := by
      rw [Polynomial.map_C, show φ (6 : ℤ) = 0 by decide, Polynomial.C_0]
    have hf3_orig : f3 = Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X + 1 := by
      simp only [f3, c4PolyZ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, h6, zero_mul, sub_zero]
    have h0 := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 0) (hf3_eq.symm.trans hf3_orig)
    have h1 := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 1) (hf3_eq.symm.trans hf3_orig)
    have h2 := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 2) (hf3_eq.symm.trans hf3_orig)
    have h3c := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 3) (hf3_eq.symm.trans hf3_orig)
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_one] at h0 h1 h2 h3c
    norm_num at h0 h1 h2 h3c
    exact zmod3_no_quad_factor a b c d ⟨h3c, h2.trans (by decide), h1, h0⟩

private lemma algEquiv_conj_pow {A B : Type*} [Field A] [Field B] [Algebra ℚ A] [Algebra ℚ B]
    (e : A ≃ₐ[ℚ] B) (σ : A ≃ₐ[ℚ] A) (n : ℕ) :
    (e.symm.trans (σ.trans e)) ^ n = e.symm.trans ((σ ^ n).trans e) := by
  induction n with
  | zero => exact AlgEquiv.ext fun x ↦ by simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    exact AlgEquiv.ext fun x ↦ by
      simp only [AlgEquiv.mul_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]

private lemma exists_c4_roots :
    ∃ α β γ δ : ℝ,
      1 < α ∧ 0 < β ∧ β < 1 ∧ -1 < γ ∧ γ < 0 ∧ δ < -1 ∧
      α + β + γ + δ = 1 ∧
      β = (α - 1) / (α + 1) ∧ γ = (β - 1) / (β + 1) ∧
      δ = (γ - 1) / (γ + 1) ∧ α = (δ - 1) / (δ + 1) ∧
      Polynomial.aeval α (c4PolyZ.map (Int.castRingHom ℚ)) = 0 ∧
      Polynomial.aeval β (c4PolyZ.map (Int.castRingHom ℚ)) = 0 ∧
      Polynomial.aeval γ (c4PolyZ.map (Int.castRingHom ℚ)) = 0 ∧
      Polynomial.aeval δ (c4PolyZ.map (Int.castRingHom ℚ)) = 0 := by
  let pQ : ℚ[X] := c4PolyZ.map (Int.castRingHom ℚ)
  let Q : ℝ[X] := pQ.map (algebraMap ℚ ℝ)
  have hQ_eq : ∀ x : ℝ, Q.eval x = x ^ 4 - x ^ 3 - 6 * x ^ 2 + x + 1 := fun x ↦ by
    simp [Q, pQ, c4PolyZ]
  have hQ1 : Q.eval 1 = -4 := by rw [hQ_eq]; norm_num
  have hQ4 : Q.eval 4 = 101 := by rw [hQ_eq]; norm_num
  have hmem0 : (0 : ℝ) ∈ Set.Icc (Q.eval 1) (Q.eval 4) := by rw [hQ1, hQ4]; norm_num
  rcases intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 4) Q.continuous.continuousOn hmem0 with
    ⟨α, hα_Icc, hQα⟩
  dsimp only at hQα
  have hα_ge1 : 1 ≤ α := hα_Icc.1
  have hα_ne1 : α ≠ 1 := fun h1 ↦ by rw [h1, hQ1] at hQα; norm_num at hQα
  have hα_gt1 : 1 < α := lt_of_le_of_ne hα_ge1 hα_ne1.symm
  let β : ℝ := (α - 1) / (α + 1)
  let γ : ℝ := -1 / α
  let δ : ℝ := -(α + 1) / (α - 1)
  have hmob_id : ∀ t : ℝ, t + 1 ≠ 0 →
      Q.eval ((t - 1) / (t + 1)) = (-4 * Q.eval t) / (t + 1) ^ 4 := fun t ht ↦ by
    rw [hQ_eq, hQ_eq]; field_simp; ring
  have hQα' : α ^ 4 - α ^ 3 - 6 * α ^ 2 + α + 1 = 0 := by rwa [← hQ_eq]
  have hQβ : Q.eval β = 0 := by
    change Q.eval ((α - 1) / (α + 1)) = 0
    rw [hmob_id α (by linarith), hQα, mul_zero, zero_div]
  have hβ_pos : 0 < β := div_pos (by linarith) (by linarith)
  have hβ_lt1 : β < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hγ_mob : γ = (β - 1) / (β + 1) := by dsimp only [β, γ]; field_simp; ring
  have hQγ : Q.eval γ = 0 := by
    rw [hγ_mob, hmob_id β (by linarith), hQβ, mul_zero, zero_div]
  have hγ_neg : γ < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
  have hγ_gt_m1 : -1 < γ := by rw [lt_div_iff₀ (show (0 : ℝ) < α by linarith)]; linarith
  have hα0 : α ≠ 0 := by linarith
  have hαm1 : α - 1 ≠ 0 := by linarith
  have hδ_mob : δ = (γ - 1) / (γ + 1) := by
    dsimp only [γ, δ]
    have hm : (-1 / α + 1) = (α - 1) / α := by field_simp [hα0]; ring
    have hn : (-1 / α - 1) = -(α + 1) / α := by field_simp [hα0]; ring
    rw [hn, hm, div_div_div_cancel_right₀ hα0]
  have hQδ : Q.eval δ = 0 := by
    rw [hδ_mob, hmob_id γ (by linarith), hQγ, mul_zero, zero_div]
  have hδ_lt_m1 : δ < -1 := by
    rw [div_lt_iff₀ (show (0 : ℝ) < α - 1 by linarith)]; linarith
  have hα_mob : α = (δ - 1) / (δ + 1) := by
    dsimp only [δ]
    have hm : (-(α + 1) / (α - 1) + 1) = -2 / (α - 1) := by field_simp [hαm1]; ring
    have hn : (-(α + 1) / (α - 1) - 1) = (-2 * α) / (α - 1) := by field_simp [hαm1]; ring
    rw [hn, hm, div_div_div_cancel_right₀ hαm1]; ring
  have hsum_one : α + β + γ + δ = 1 := by
    have hmul : (α ^ 3 - α) * (α + β + γ + δ - 1) = 0 := by
      calc (α ^ 3 - α) * (α + β + γ + δ - 1)
          = α ^ 4 - α ^ 3 - 6 * α ^ 2 + α + 1 := by dsimp only [β, γ, δ]; field_simp; ring
        _ = 0 := hQα'
    have hne0 : α ^ 3 - α ≠ 0 := by nlinarith
    linarith [(mul_eq_zero.mp hmul).resolve_left hne0]
  have haev : ∀ x : ℝ, Q.eval x = 0 → Polynomial.aeval x pQ = 0 := fun x hx ↦ by
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
  exact ⟨α, β, γ, δ, hα_gt1, hβ_pos, hβ_lt1, hγ_gt_m1, hγ_neg, hδ_lt_m1, hsum_one,
    rfl, hγ_mob, hδ_mob, hα_mob, haev α hQα, haev β hQβ, haev γ hQγ, haev δ hQδ⟩

private lemma c4_kalpha_data {α β γ δ : ℝ}
    (hα_gt1 : 1 < α) (hβ_pos : 0 < β) (hβ_lt1 : β < 1)
    (hγ_gt_m1 : -1 < γ) (hγ_neg : γ < 0) (hδ_lt_m1 : δ < -1)
    (hβ_mob : β = (α - 1) / (α + 1)) (hγ_mob : γ = (β - 1) / (β + 1))
    (hδ_mob : δ = (γ - 1) / (γ + 1)) (hα_mob : α = (δ - 1) / (δ + 1))
    (haevα : Polynomial.aeval α (c4PolyZ.map (Int.castRingHom ℚ)) = 0)
    (haevβ : Polynomial.aeval β (c4PolyZ.map (Int.castRingHom ℚ)) = 0)
    (haevγ : Polynomial.aeval γ (c4PolyZ.map (Int.castRingHom ℚ)) = 0)
    (haevδ : Polynomial.aeval δ (c4PolyZ.map (Int.castRingHom ℚ)) = 0) :
    let Kα : IntermediateField ℚ ℝ := ℚ⟮α⟯
    ∃ (_ : NumberField Kα), NumberField.IsTotallyReal Kα ∧ IsGalois ℚ Kα ∧
      Module.finrank ℚ Kα = 4 ∧
      (minpoly ℚ α).natDegree = 4 ∧
      β ∈ Kα ∧ γ ∈ Kα ∧ ∃ σAut : Kα ≃ₐ[ℚ] Kα,
        orderOf σAut = 4 ∧
        (∀ τ : Kα ≃ₐ[ℚ] Kα, τ ∈ Subgroup.zpowers σAut) ∧
        ∀ k : Fin 4, ((σAut ^ k.1) ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ : ℝ) =
          (![α, β, γ, δ] : Fin 4 → ℝ) k := by
  let pQ : ℚ[X] := c4PolyZ.map (Int.castRingHom ℚ)
  have hirr : Irreducible pQ := irreducible_c4PolyQ
  have hpQ_monic : pQ.Monic := c4PolyZ_monic_deg.1.map (Int.castRingHom ℚ)
  have hpQ_deg : pQ.natDegree = 4 := (c4PolyZ_monic_deg.1.natDegree_map _).trans c4PolyZ_monic_deg.2
  have hint_α : IsIntegral ℚ α := ⟨pQ, hpQ_monic, haevα⟩
  have hmin_α : minpoly ℚ α = pQ :=
    (minpoly.eq_of_irreducible_of_monic hirr haevα hpQ_monic).symm
  have hdeg_α : (minpoly ℚ α).natDegree = 4 := hmin_α ▸ hpQ_deg
  let Kα : IntermediateField ℚ ℝ := ℚ⟮α⟯
  have hKα_fin : Module.finrank ℚ Kα = 4 := (IntermediateField.adjoin.finrank hint_α).trans hdeg_α
  have hFD_Kα : FiniteDimensional ℚ Kα := Module.finite_of_finrank_eq_succ hKα_fin
  let αK : Kα := ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
  have hβ_mem : β ∈ Kα := by
    rw [hβ_mob]; exact Kα.div_mem (Kα.sub_mem αK.2 Kα.one_mem) (Kα.add_mem αK.2 Kα.one_mem)
  have hγ_mem : γ ∈ Kα := by
    rw [hγ_mob]
    exact Kα.div_mem (Kα.sub_mem hβ_mem Kα.one_mem) (Kα.add_mem hβ_mem Kα.one_mem)
  have hδ_mem : δ ∈ Kα := by
    rw [hδ_mob]
    exact Kα.div_mem (Kα.sub_mem hγ_mem Kα.one_mem) (Kα.add_mem hγ_mem Kα.one_mem)
  let βK : Kα := ⟨β, hβ_mem⟩
  let γK : Kα := ⟨γ, hγ_mem⟩
  let δK : Kα := ⟨δ, hδ_mem⟩
  let roots4 : Fin 4 → ℝ := ![α, β, γ, δ]
  have hroots4_mem : ∀ k : Fin 4, roots4 k ∈ (minpoly ℚ α).aroots ℝ := fun k ↦ by
    rw [Polynomial.mem_aroots, hmin_α]
    refine ⟨hpQ_monic.ne_zero, ?_⟩
    fin_cases k <;> assumption
  let eqvKα := IntermediateField.algHomAdjoinIntegralEquiv ℚ (K := ℝ) hint_α
  let hom4 : Fin 4 → (Kα →ₐ[ℚ] ℝ) := fun k ↦ eqvKα.symm ⟨roots4 k, hroots4_mem k⟩
  have hhom4_α : ∀ k : Fin 4, hom4 k αK = roots4 k := fun k ↦ by
    change eqvKα.symm ⟨roots4 k, hroots4_mem k⟩ (IntermediateField.AdjoinSimple.gen ℚ α) = _
    exact IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint_α _
  have hhom4_inj : Function.Injective hom4 := fun j k hjk ↦ by
    have heq : roots4 j = roots4 k := by rw [← hhom4_α j, ← hhom4_α k, hjk]
    fin_cases j <;> fin_cases k <;> simp [roots4] at heq ⊢ <;> linarith
  rcases isTotallyReal_of_four_real_hom hKα_fin hhom4_inj with ⟨hNF_Kα, hTR_Kα⟩
  have hαK_int : IsIntegral ℚ αK := Algebra.IsIntegral.isIntegral αK
  have hmin_eq : minpoly ℚ α = minpoly ℚ αK := minpoly.algHom_eq Kα.val Kα.val.injective αK
  have hβK_root : Polynomial.aeval βK (minpoly ℚ αK) = 0 := by
    apply Kα.val.injective
    change Kα.val (Polynomial.aeval βK (minpoly ℚ αK)) = Kα.val 0
    rw [map_zero, ← Polynomial.aeval_algHom_apply Kα.val βK, ← hmin_eq, hmin_α]
    exact haevβ
  have hδK_root : Polynomial.aeval δK (minpoly ℚ αK) = 0 := by
    apply Kα.val.injective
    change Kα.val (Polynomial.aeval δK (minpoly ℚ αK)) = Kα.val 0
    rw [map_zero, ← Polynomial.aeval_algHom_apply Kα.val δK, ← hmin_eq, hmin_α]
    exact haevδ
  have h_gen_top : (IntermediateField.adjoin ℚ ({αK} : Set Kα)) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    have hx' : x ∈ IntermediateField.map Kα.val (IntermediateField.adjoin ℚ ({αK} : Set Kα)) := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; exact hx
    rcases hx' with ⟨y, hy, hyx⟩
    exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
  let topEquiv : Kα ≃ₐ[ℚ] IntermediateField.adjoin ℚ ({αK} : Set Kα) :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq h_gen_top).symm
  let eqvAut := IntermediateField.algHomAdjoinIntegralEquiv ℚ (K := Kα) hαK_int
  let σ₀ : Kα →ₐ[ℚ] Kα :=
    (eqvAut.symm ⟨βK, (Polynomial.mem_aroots).mpr ⟨minpoly.ne_zero hαK_int, hβK_root⟩⟩).comp
      topEquiv.toAlgHom
  let σ₁ : Kα →ₐ[ℚ] Kα :=
    (eqvAut.symm ⟨δK, (Polynomial.mem_aroots).mpr ⟨minpoly.ne_zero hαK_int, hδK_root⟩⟩).comp
      topEquiv.toAlgHom
  have hσ₀_α : σ₀ αK = βK := by
    change eqvAut.symm _ (IntermediateField.AdjoinSimple.gen ℚ αK) = βK
    exact IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hαK_int _
  have hσ₁_α : σ₁ αK = δK := by
    change eqvAut.symm _ (IntermediateField.AdjoinSimple.gen ℚ αK) = δK
    exact IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hαK_int _
  have hβK_eq : βK = (αK - 1) / (αK + 1) := Subtype.ext hβ_mob
  have hγK_eq : γK = (βK - 1) / (βK + 1) := Subtype.ext hγ_mob
  have hδK_eq : δK = (γK - 1) / (γK + 1) := Subtype.ext hδ_mob
  have hαK_eq : αK = (δK - 1) / (δK + 1) := Subtype.ext hα_mob
  have hσ₀_β : σ₀ βK = γK := by
    rw [hβK_eq, map_div₀, map_sub, map_add, map_one, hσ₀_α, ← hγK_eq]
  have hσ₀_γ : σ₀ γK = δK := by
    rw [hγK_eq, map_div₀, map_sub, map_add, map_one, hσ₀_β, ← hδK_eq]
  have hσ₀_δ : σ₀ δK = αK := by
    rw [hδK_eq, map_div₀, map_sub, map_add, map_one, hσ₀_γ, ← hαK_eq]
  have hadj : Algebra.adjoin ℚ ({αK} : Set Kα) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic αK), h_gen_top]; rfl
  have hσ₁_comp₀ : σ₁.comp σ₀ = AlgHom.id ℚ Kα := by
    have heq : αK ∈ AlgHom.equalizer (σ₁.comp σ₀) (AlgHom.id ℚ Kα) := by
      change σ₁ (σ₀ αK) = αK
      rw [hσ₀_α, hβK_eq, map_div₀, map_sub, map_add, map_one, hσ₁_α]
      exact Subtype.ext hα_mob.symm
    have hle := Algebra.adjoin_le (Set.singleton_subset_iff.mpr heq)
    rw [hadj] at hle; exact AlgHom.ext fun z ↦ hle Algebra.mem_top
  have hσ₀_comp₁ : σ₀.comp σ₁ = AlgHom.id ℚ Kα := by
    have heq : αK ∈ AlgHom.equalizer (σ₀.comp σ₁) (AlgHom.id ℚ Kα) := by
      change σ₀ (σ₁ αK) = αK; rw [hσ₁_α, hσ₀_δ]
    have hle := Algebra.adjoin_le (Set.singleton_subset_iff.mpr heq)
    rw [hadj] at hle; exact AlgHom.ext fun z ↦ hle Algebra.mem_top
  let σAut : Kα ≃ₐ[ℚ] Kα := AlgEquiv.ofAlgHom σ₀ σ₁ hσ₀_comp₁ hσ₁_comp₀
  have hσAut_apply : ∀ x : Kα, σAut x = σ₀ x := fun _ ↦ rfl
  have hσ1_α : σAut αK = βK := hσ₀_α
  have hσ2_α : σAut (σAut αK) = γK := hσ1_α ▸ hσ₀_β
  have hσ3_α : σAut (σAut (σAut αK)) = δK := hσ2_α ▸ hσ₀_γ
  have hσ4_α : (σAut ^ 4) αK = αK := by
    rw [show (σAut ^ 4) αK = σAut (σAut (σAut (σAut αK))) by simp [pow_succ, AlgEquiv.mul_apply],
      hσAut_apply, hσAut_apply, hσAut_apply, hσAut_apply, hσ₀_α, hσ₀_β, hσ₀_γ, hσ₀_δ]
  have hσ_pow4 : σAut ^ 4 = 1 := by
    have heq : αK ∈ AlgHom.equalizer (σAut ^ 4 : Kα ≃ₐ[ℚ] Kα).toAlgHom (AlgHom.id ℚ Kα) :=
      hσ4_α
    have hle := Algebra.adjoin_le (Set.singleton_subset_iff.mpr heq)
    rw [hadj] at hle; exact AlgEquiv.ext fun z ↦ hle Algebra.mem_top
  have hσ_ord : orderOf σAut = 4 := by
    have hdvd : orderOf σAut ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hσ_pow4
    have hne1 : σAut ^ 1 ≠ 1 := fun h1 ↦ by
      have := congrArg (fun e : Kα ≃ₐ[ℚ] Kα ↦ (e αK : ℝ)) h1
      rw [pow_one, hσ1_α] at this; change β = α at this; linarith
    have hne2 : σAut ^ 2 ≠ 1 := fun h2 ↦ by
      have := congrArg (fun e : Kα ≃ₐ[ℚ] Kα ↦ (e αK : ℝ)) h2
      rw [sq, AlgEquiv.mul_apply, hσ2_α] at this; change γ = α at this; linarith
    have hpos : 0 < orderOf σAut := orderOf_pos σAut
    have hle4 : orderOf σAut ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases hord : orderOf σAut
    · exfalso; exact hne1 (by rw [pow_one]; exact orderOf_eq_one_iff.mp hord)
    · exfalso; exact hne2 (hord ▸ pow_orderOf_eq_one σAut)
    · exfalso; revert hdvd; decide
    · rfl
  have hSF : Polynomial.IsSplittingField ℚ Kα (minpoly ℚ αK) := by
    refine ⟨?_, ?_⟩
    · have hfac : (minpoly ℚ αK).map (algebraMap ℚ Kα) =
          (Polynomial.X - Polynomial.C αK) * (Polynomial.X - Polynomial.C βK) *
          (Polynomial.X - Polynomial.C γK) * (Polynomial.X - Polynomial.C δK) := by
        apply Polynomial.map_injective Kα.val.toRingHom Kα.val.injective
        have hcomp : Kα.val.toRingHom.comp (algebraMap ℚ Kα) = algebraMap ℚ ℝ :=
          RingHom.ext fun q ↦ Kα.val.commutes q
        rw [Polynomial.map_map, hcomp, ← hmin_eq, hmin_α]
        let Q : ℝ[X] := pQ.map (algebraMap ℚ ℝ)
        have hQα : Q.eval α = 0 := by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact haevα
        have hQβ : Q.eval β = 0 := by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact haevβ
        have hQγ : Q.eval γ = 0 := by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact haevγ
        have hQδ : Q.eval δ = 0 := by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact haevδ
        have hQ_fac : Q = (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) *
            (Polynomial.X - Polynomial.C γ) * (Polynomial.X - Polynomial.C δ) := by
          rcases Polynomial.dvd_iff_isRoot.mpr hQα with ⟨R₁, hR₁⟩
          have hR₁_root : R₁.IsRoot β := by
            have hev := hQβ
            rw [hR₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C] at hev
            exact (mul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr (by linarith))
          rcases Polynomial.dvd_iff_isRoot.mpr hR₁_root with ⟨R₂, hR₂⟩
          have hR₂_root : R₂.IsRoot γ := by
            have hev := hQγ
            rw [hR₁, hR₂, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
              Polynomial.eval_C] at hev
            exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left
              (sub_ne_zero.mpr (by linarith)))).resolve_left (sub_ne_zero.mpr (by linarith))
          rcases Polynomial.dvd_iff_isRoot.mpr hR₂_root with ⟨R₃, hR₃⟩
          have hR₃_root : R₃.IsRoot δ := by
            have hev := hQδ
            rw [hR₁, hR₂, hR₃, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
              Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C] at hev
            exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left
              (sub_ne_zero.mpr (by linarith)))).resolve_left
              (sub_ne_zero.mpr (by linarith)))).resolve_left (sub_ne_zero.mpr (by linarith))
          rcases Polynomial.dvd_iff_isRoot.mpr hR₃_root with ⟨S, hS⟩
          let F : ℝ[X] := (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) *
            (Polynomial.X - Polynomial.C γ) * (Polynomial.X - Polynomial.C δ)
          have hF_dvd : F ∣ Q := ⟨S, by dsimp only [F]; rw [hR₁, hR₂, hR₃, hS]; ring⟩
          have hF_mon : F.Monic := (((Polynomial.monic_X_sub_C α).mul
            (Polynomial.monic_X_sub_C β)).mul (Polynomial.monic_X_sub_C γ)).mul
            (Polynomial.monic_X_sub_C δ)
          have hF_deg : F.natDegree = 4 := by
            dsimp only [F]
            rw [(((Polynomial.monic_X_sub_C α).mul (Polynomial.monic_X_sub_C β)).mul
              (Polynomial.monic_X_sub_C γ)).natDegree_mul (Polynomial.monic_X_sub_C δ),
              ((Polynomial.monic_X_sub_C α).mul (Polynomial.monic_X_sub_C β)).natDegree_mul
              (Polynomial.monic_X_sub_C γ), (Polynomial.monic_X_sub_C α).natDegree_mul
              (Polynomial.monic_X_sub_C β), Polynomial.natDegree_X_sub_C,
              Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C,
              Polynomial.natDegree_X_sub_C]
          have hQ_mon : Q.Monic := hpQ_monic.map (algebraMap ℚ ℝ)
          have hQ_deg : Q.natDegree = 4 := (hpQ_monic.natDegree_map _).trans hpQ_deg
          exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hF_mon hQ_mon hF_dvd
            (by rw [hQ_deg, hF_deg])
        simpa [Q, map_mul, map_sub, Polynomial.map_X, Polynomial.map_C] using hQ_fac
      rw [hfac]
      exact (((Polynomial.Splits.X_sub_C αK).mul (Polynomial.Splits.X_sub_C βK)).mul
        (Polynomial.Splits.X_sub_C γK)).mul (Polynomial.Splits.X_sub_C δK)
    · have hmem_r : αK ∈ (minpoly ℚ αK).rootSet Kα := by
        rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hαK_int)]
        exact minpoly.aeval ℚ αK
      rw [eq_top_iff, ← hadj]
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hmem_r)
  have hgal_Kα : IsGalois ℚ Kα :=
    IsGalois.of_separable_splitting_field (minpoly.irreducible hαK_int).separable
  have hgen_Kα : ∀ τ : Kα ≃ₐ[ℚ] Kα, τ ∈ Subgroup.zpowers σAut := by
    have hcard_gp : Nat.card (Kα ≃ₐ[ℚ] Kα) = 4 := by
      rw [IsGalois.card_aut_eq_finrank, hKα_fin]
    have hcard_zp : Nat.card (Subgroup.zpowers σAut) = 4 := by
      rw [Nat.card_zpowers, hσ_ord]
    have htop : (Subgroup.zpowers σAut) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (hcard_zp.trans hcard_gp.symm)
    intro τ; rw [htop]; trivial
  have hσPow_val : ∀ k : Fin 4, ((σAut ^ k.1) αK : ℝ) = roots4 k := fun k ↦ by
    fin_cases k
    · rfl
    · dsimp; rw [pow_one, hσ1_α]; rfl
    · dsimp; rw [sq, AlgEquiv.mul_apply, hσ2_α]; rfl
    · dsimp
      rw [pow_succ, pow_succ, pow_one, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hσ3_α]
      rfl
  exact ⟨hNF_Kα, hTR_Kα, hgal_Kα, hKα_fin, hdeg_α, hβ_mem, hγ_mem, σAut, hσ_ord, hgen_Kα,
    hσPow_val⟩

private lemma exists_c4_primeG_one_cf :
    ∃ l : Fin 4 → Submodule ℝ (Fin 4 → ℝ),
      IsAlgebraicCF l ∧ continuedFraction l ∈ primeCFClass ⟨1, by decide⟩ := by
  rcases exists_c4_roots with
    ⟨α, β, γ, δ, hα_gt1, hβ_pos, hβ_lt1, hγ_gt_m1, hγ_neg, hδ_lt_m1, hsum_one,
      hβ_mob, hγ_mob, hδ_mob, hα_mob, haevα, haevβ, haevγ, haevδ⟩
  rcases c4_kalpha_data hα_gt1 hβ_pos hβ_lt1 hγ_gt_m1 hγ_neg hδ_lt_m1
      hβ_mob hγ_mob hδ_mob hα_mob haevα haevβ haevγ haevδ with
    ⟨hNF_Kα, hTR_Kα, hgal_Kα, hKα_fin, hdeg_α, hβ_mem, hγ_mem, σAut, hσ_ord, hgen_Kα, hσPow_val⟩
  let Kα : IntermediateField ℚ ℝ := ℚ⟮α⟯
  let αK : Kα := ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
  let βK : Kα := ⟨β, hβ_mem⟩
  let γK : Kα := ⟨γ, hγ_mem⟩
  let roots4 : Fin 4 → ℝ := ![α, β, γ, δ]
  have hα0 : α ≠ 0 := by linarith
  have hα_pow_li := linearIndependent_quartic_powers hdeg_α
  have hli_αβγ : LinearIndependent ℚ ![1, α, β, γ] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hmul0 : (α * (α + 1)) * (∑ i : Fin 4, c i • (![1, α, β, γ] : Fin 4 → ℝ) i) = 0 := by
      rw [hc, mul_zero]
    have h_expand : ∑ j : Fin 4, (![-c 3, c 0 - c 2 - c 3, c 0 + c 1 + c 2, c 1] : Fin 4 → ℚ) j •
        (![1, α, α ^ 2, α ^ 3] : Fin 4 → ℝ) j = 0 := by
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Rat.smul_def, Rat.cast_neg, Rat.cast_sub, Rat.cast_add] at hmul0 ⊢
      have hαp1 : α + 1 ≠ 0 := by linarith
      have hβ' : α * (α + 1) * β = α ^ 2 - α := by rw [hβ_mob]; field_simp [hαp1]
      have hγ' : α * (α + 1) * γ = -(α + 1) := by
        rw [hγ_mob, hβ_mob]; field_simp [hα0, hαp1]; ring
      rw [← hmul0]
      linear_combination -(c 2 : ℝ) * hβ' - (c 3 : ℝ) * hγ'
    have hd := Fintype.linearIndependent_iff.mp hα_pow_li _ h_expand
    have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2; have hd3 := hd 3
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at hd0 hd1 hd2 hd3
    fin_cases k <;> dsimp <;> linarith
  have hcons_eq : Fin.cons (1 : ℝ) ![α, β, γ] = ![1, α, β, γ] := by ext i; fin_cases i <;> rfl
  have hspan_Kα : Submodule.span ℚ (Set.range (Fin.cons (1 : ℝ) ![α, β, γ])) = Kα.toSubmodule := by
    rw [hcons_eq]
    refine span_rat_eq_of_four_linIndep hKα_fin (fun i ↦ ?_) hli_αβγ
    fin_cases i
    · exact Kα.one_mem
    · exact αK.2
    · exact hβ_mem
    · exact hγ_mem
  let φ : Fin 4 → (Kα →+* ℝ) := fun k ↦ Kα.val.toRingHom.comp (σAut ^ k.1).toAlgHom.toRingHom
  have hφ_bij : Function.Bijective φ := by
    have hinj : Function.Injective φ := fun j k hjk ↦ by
      have heq : roots4 j = roots4 k := by
        dsimp only [roots4]
        rw [← hσPow_val j, ← hσPow_val k]
        exact RingHom.congr_fun hjk αK
      fin_cases j <;> fin_cases k <;> simp [roots4] at heq ⊢ <;> linarith
    have hcard : Fintype.card (Kα →+* ℝ) = Fintype.card (Fin 4) := by
      rw [card_ringHom_real_eq_nrRealPlaces_local Kα, ← IsTotallyReal.finrank, hKα_fin,
        Fintype.card_fin]
    exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard.symm⟩
  let l : Fin 4 → Submodule ℝ (Fin 4 → ℝ) := fun k ↦ ℝ ∙ Fin.cons 1 (fun j ↦ φ k
    ⟨(![α, β, γ] : Fin 3 → ℝ) j, by
      change (Fin.cons (1 : ℝ) ![α, β, γ] : Fin 4 → ℝ) j.succ ∈ Kα.toSubmodule
      rw [← hspan_Kα]; exact Submodule.subset_span ⟨j.succ, rfl⟩⟩)
  have hl_alg : IsAlgebraicCF l :=
    isAlgebraicCF_of_totallyReal_qBasis Kα (hcons_eq ▸ hli_αβγ) hspan_Kα hφ_bij
  have hK_eq : IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ) = Kα := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
      (IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)))
    rintro x (rfl | rfl | rfl)
    exacts [αK.2, hβ_mem, hγ_mem]
  let K := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
  let eK : Kα ≃ₐ[ℚ] K := IntermediateField.equivOfEq hK_eq.symm
  have hK_fin : Module.finrank ℚ K = 4 :=
    (LinearEquiv.finrank_eq eK.symm.toLinearEquiv).trans hKα_fin
  have hFD_K : FiniteDimensional ℚ K := Module.finite_of_finrank_eq_succ hK_fin
  let σK : K ≃ₐ[ℚ] K := eK.symm.trans (σAut.trans eK)
  have hgal_K : IsGalois ℚ K := IsGalois.of_algEquiv eK
  have hconj_pow : ∀ n : ℕ, σK ^ n = eK.symm.trans ((σAut ^ n).trans eK) := fun n ↦
    algEquiv_conj_pow eK σAut n
  have hconj_apply : ∀ (n : ℕ) (x : Kα), (σK ^ n) (eK x) = eK ((σAut ^ n) x) := fun n x ↦ by
    rw [hconj_pow n]
    simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  have hord_K : orderOf σK = 4 := by
    have hpow4 : σK ^ 4 = 1 := by
      rw [hconj_pow 4, show σAut ^ 4 = 1 from hσ_ord ▸ pow_orderOf_eq_one σAut]
      exact AlgEquiv.ext fun x ↦ by
        simp only [AlgEquiv.trans_apply, AlgEquiv.one_apply, AlgEquiv.apply_symm_apply]
    have hdvd : orderOf σK ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hpow4
    have hne1 : σK ^ 1 ≠ 1 := fun h1 ↦ by
      have h' := AlgEquiv.congr_fun h1 (eK αK)
      rw [hconj_apply 1 αK, AlgEquiv.one_apply] at h'
      have hval := congrArg Subtype.val (eK.injective h')
      rw [hσPow_val ⟨1, by decide⟩] at hval; change β = α at hval; linarith
    have hne2 : σK ^ 2 ≠ 1 := fun h2 ↦ by
      have h' := AlgEquiv.congr_fun h2 (eK αK)
      rw [hconj_apply 2 αK, AlgEquiv.one_apply] at h'
      have hval := congrArg Subtype.val (eK.injective h')
      rw [hσPow_val ⟨2, by decide⟩] at hval; change γ = α at hval; linarith
    have hpos : 0 < orderOf σK := orderOf_pos σK
    have hle4 : orderOf σK ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases hord : orderOf σK
    · exfalso; exact hne1 (by rw [pow_one]; exact orderOf_eq_one_iff.mp hord)
    · exfalso; exact hne2 (hord ▸ pow_orderOf_eq_one σK)
    · exfalso; revert hdvd; decide
    · rfl
  have hgen_K : ∀ τ : K ≃ₐ[ℚ] K, τ ∈ Subgroup.zpowers σK := by
    intro τ
    rcases Subgroup.mem_zpowers_iff.mp (hgen_Kα (eK.trans (τ.trans eK.symm))) with ⟨m, hm⟩
    have hmod := zpow_mod_orderOf σAut m
    rw [hσ_ord] at hmod
    norm_cast at hmod
    let k : ℕ := (m % 4).toNat
    have hpowk : eK.trans (τ.trans eK.symm) = σAut ^ k := by
      rw [← hm, ← hmod, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by decide))]
    refine Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast, hconj_pow k, ← hpowk]
    exact AlgEquiv.ext fun x ↦ by simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  let α' : K := ⟨α, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let β' : K := ⟨β, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let γ' : K := ⟨γ, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have heKα : eK αK = α' := Subtype.ext rfl
  have heKβ : eK βK = β' := Subtype.ext rfl
  have heKγ : eK γK = γ' := Subtype.ext rfl
  have hσK_pow_eq : ∀ (k : Fin 4) (x : Kα), (((σK ^ k.1) (eK x) : K) : ℝ) = φ k x := fun k x ↦ by
    rw [hconj_apply k.1 x]; rfl
  have hl_lines : ∀ k : Fin 4, l k = ℝ ∙ ![1, (((σK ^ k.1) α' : K) : ℝ),
      (((σK ^ k.1) β' : K) : ℝ), (((σK ^ k.1) γ' : K) : ℝ)] := fun k ↦ by
    refine congrArg (ℝ ∙ ·) ?_
    ext r; fin_cases r
    · rfl
    · dsimp; exact (hσK_pow_eq k αK).symm.trans (by rw [heKα])
    · dsimp; exact (hσK_pow_eq k βK).symm.trans (by rw [heKβ])
    · dsimp; exact (hσK_pow_eq k γK).symm.trans (by rw [heKγ])
  have htr_α' : Algebra.trace ℚ K α' = primeTraceVal ⟨1, by decide⟩ := by
    classical
    apply Rat.cast_injective (α := ℝ)
    let ePow : Fin 4 ≃ (K ≃ₐ[ℚ] K) :=
      Equiv.ofBijective (fun k : Fin 4 ↦ σK ^ k.1) ⟨fun j k hjk ↦ by
        have hαeq := AlgEquiv.congr_fun hjk α'
        rw [← heKα, hconj_apply j.1 αK, hconj_apply k.1 αK] at hαeq
        have heq : roots4 j = roots4 k := by
          dsimp only [roots4]
          rw [← hσPow_val j, ← hσPow_val k]
          exact congrArg Subtype.val (eK.injective hαeq)
        fin_cases j <;> fin_cases k <;> simp [roots4] at heq ⊢ <;> linarith,
      fun τ ↦ by
        rcases Subgroup.mem_zpowers_iff.mp (hgen_K τ) with ⟨m, rfl⟩
        have hmod := zpow_mod_orderOf σK m
        rw [hord_K] at hmod
        norm_cast at hmod
        refine ⟨⟨(m % 4).toNat, by omega⟩, ?_⟩
        dsimp only
        rw [← hmod, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by decide))]⟩
    have htr := congrArg (K.val : _ → ℝ) (trace_eq_sum_automorphisms (K := ℚ) (L := K) α')
    rw [← Equiv.sum_comp ePow (fun τ ↦ τ α')] at htr
    have hePow : ∀ k : Fin 4, ePow k = σK ^ k.1 := fun _ ↦ rfl
    simp only [Fin.sum_univ_four, hePow, map_add] at htr
    rw [K.val.commutes, eq_ratCast] at htr
    have hk_val : ∀ k : Fin 4, K.val ((σK ^ k.1) α') = roots4 k := fun k ↦ by
      change (((σK ^ k.1) α' : K) : ℝ) = roots4 k
      rw [← heKα, hconj_apply k.1 αK]; exact hσPow_val k
    rw [htr, hk_val 0, hk_val 1, hk_val 2, hk_val 3]
    simp only [Fin.isValue, roots4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hsum_one]
    simp [primeTraceVal_def]
  have h1 : (σK (eK αK) : ℝ) = β := by
    rw [show σK (eK αK) = (σK ^ (1 : ℕ)) (eK αK) from
      DFunLike.congr_fun (pow_one σK).symm (eK αK), hconj_apply 1 αK]
    exact hσPow_val ⟨1, by decide⟩
  have h2 : (σK (σK (eK αK)) : ℝ) = γ := by
    rw [show σK (σK (eK αK)) = (σK ^ 2) (eK αK) from (sq σK ▸ rfl), hconj_apply 2 αK]
    exact hσPow_val ⟨2, by decide⟩
  refine ⟨l, hl_alg, mem_primeCFClass_iff.mpr
    ⟨l, α, β, γ, hl_alg, rfl, hgal_K, σK, hord_K, hgen_K, hl_lines, ?_, ?_, htr_α'⟩⟩
  · exact h1.symm
  · rw [tildeGamma_def]; exact h2.symm

/-- Explicit intended-domain cyclic quartic witness refuting literal printed Lemma 8 on `G'_2`:
there exists a genuine 3-dimensional algebraic continued fraction `CF(l) ∈ 𝔄₃` (generated from a
real root of `X^4 - X^3 - 6X^2 + X + 1`) having `G'_2` (`primeG 1`) as a proper cyclic symmetry,
whereas no lattice 4-tuple cyclically permuted by `G'_2` satisfies `PrintedBasisCase4 i z`. -/
theorem exists_properCyclicSymmetry_primeG_one_and_not_printedBasisCase4 :
    ∃ (l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)),
      IsAlgebraicCF l ∧
      IsProperCyclicSymmetry l (primeG ⟨1, by decide⟩) ∧
      ¬ ∃ z : Fin 4 → (Fin 4 → ℝ), (∀ k, z k ∈ integerLattice (Fin 4)) ∧
        glZLinearEquiv (primeG ⟨1, by decide⟩) (z 0) = z 1 ∧
        glZLinearEquiv (primeG ⟨1, by decide⟩) (z 1) = z 2 ∧
        glZLinearEquiv (primeG ⟨1, by decide⟩) (z 2) = z 3 ∧
        glZLinearEquiv (primeG ⟨1, by decide⟩) (z 3) = z 0 ∧
        ∃ i : Fin 7, PrintedBasisCase4 i z := by
  rcases exists_c4_primeG_one_cf with ⟨l, hl_alg, hmem_prime⟩
  exact ⟨l, hl_alg,
    (mem_primeCFClass_iff_properCyclicSymmetry_primeG hl_alg ⟨1, by decide⟩).mp hmem_prime,
    not_exists_printedBasisCase4_primeG_one⟩

/-! ### Section 6 Case `(5)` linearity contradiction and sharp repair -/

/-- In the proof of Theorems 3 and 4, Case `(5)` (`main.tex:3902, 3994`) prints
`X_5((z_2 + z_4)/2) = e_1 + e_2`, which by linearity is inconsistent with `X_5(z_2) = e_1 + e_4`
and `X_5(z_4) = e_1 + 2e_2 + e_4` (`main.tex:3903, 3995`). -/
theorem case5_printed_X5_linear_inconsistency
    (X : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (z₂ z₄ : Fin 4 → ℝ)
    (h2 : X z₂ = Pi.single 0 1 + Pi.single 3 1)
    (h4 : X ((1 / 2 : ℝ) • (z₂ + z₄)) = Pi.single 0 1 + Pi.single 1 1) :
    X z₄ ≠ Pi.single 0 1 + (2 : ℝ) • Pi.single 1 1 + Pi.single 3 1 := by
  intro hbad
  have hz4 : z₄ = (2 : ℝ) • ((1 / 2 : ℝ) • (z₂ + z₄)) - z₂ := by ext k; simp
  have hlin : X z₄ = (2 : ℝ) • X ((1 / 2 : ℝ) • (z₂ + z₄)) - X z₂ := by
    calc X z₄ = X ((2 : ℝ) • ((1 / 2 : ℝ) • (z₂ + z₄)) - z₂) := congrArg X hz4
      _ = (2 : ℝ) • X ((1 / 2 : ℝ) • (z₂ + z₄)) - X z₂ := by rw [map_sub, map_smul]
  rw [h4, h2] at hlin
  have hc3 := congrFun (hlin.symm.trans hbad) 3
  simp at hc3
  linarith

/-- Sharp repair for Case `(5)` (`main.tex:3902, 3994`): setting
`X_5((z_2 + z_4)/2) = e_1 + e_2 + e_4` together with `X_5(z_2) = e_1 + e_4` yields
`X_5(z_4) = e_1 + 2e_2 + e_4`. -/
theorem case5_corrected_X5_vec4
    (X : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (z₂ z₄ : Fin 4 → ℝ)
    (h2 : X z₂ = Pi.single 0 1 + Pi.single 3 1)
    (h4 : X ((1 / 2 : ℝ) • (z₂ + z₄)) = Pi.single 0 1 + Pi.single 1 1 + Pi.single 3 1) :
    X z₄ = Pi.single 0 1 + (2 : ℝ) • Pi.single 1 1 + Pi.single 3 1 := by
  have hz4 : z₄ = (2 : ℝ) • ((1 / 2 : ℝ) • (z₂ + z₄)) - z₂ := by ext k; simp
  calc X z₄ = X ((2 : ℝ) • ((1 / 2 : ℝ) • (z₂ + z₄)) - z₂) := congrArg X hz4
    _ = (2 : ℝ) • X ((1 / 2 : ℝ) • (z₂ + z₄)) - X z₂ := by rw [map_sub, map_smul]
    _ = (2 : ℝ) • (Pi.single 0 1 + Pi.single 1 1 + Pi.single 3 1) -
        (Pi.single 0 1 + Pi.single 3 1) := by rw [h4, h2]
    _ = Pi.single 0 1 + (2 : ℝ) • Pi.single 1 1 + Pi.single 3 1 := by
      ext k; fin_cases k <;> simp <;> ring

end Papers.arxiv_2212_04758
