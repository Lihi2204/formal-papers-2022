module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuen-Wai Ng, Xiao Yao, "Rationality of
   meromorphic functions between real algebraic sets in the plane", arXiv:2204.06753,
   https://arxiv.org/abs/2204.06753, DOI: https://doi.org/10.1090/proc/16109. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AlgebraicSchwarzFunction.DavisPollak
public import PaperLib.Analysis.Complex.PolynomialRootBounds
public import PaperLib.Analysis.Complex.UnimodularLevelCurves.BlaschkeQuotient
public import PaperLib.Analysis.Complex.UnimodularLevelCurves.PakovichShparlinski
public import Papers.arxiv_2204_06753.Defs

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Set.Card
import TauCeti.Analysis.Meromorphic.Conj

/-!
# Rationality and Blaschke Quotient Theorem on the Unit Circle (`arXiv:2204.06753`)

Formalization of Section 2's elementary proof of Theorem 1.1 together
with Lemma 2.1 and Lemma 2.2 (`\cite{PS-2020}`) from Tuen-Wai Ng and
Xiao Yao, *Rationality of meromorphic functions between real algebraic sets in the plane*
(`arXiv:2204.06753`, Proc. Amer. Math. Soc., DOI `10.1090/proc/16109`).

## Main declarations

* `Papers.arxiv_2204_06753.lemma_key_polynomial_root_bound`: Cauchy--Fujiwara /
  Rahman--Schmeisser root bound for complex polynomials of positive degree.
* `Papers.arxiv_2204_06753.lemma_pakovich_shparlinski`: Pakovich--Shparlinski dichotomy for
  intersections of unimodular level curves of two complex rational functions.
* `Papers.arxiv_2204_06753.thm_circle_case_rational`: any non-constant meromorphic function on
  `ℂ` mapping a non-degenerate continuum on `S¹` into an irreducible planar real algebraic curve
  must be a rational function (proved via the elementary Davis--Pollak reflection and polynomial
  root-bound argument).
* `Papers.arxiv_2204_06753.thm_circle_case_blaschke`: if the target curve is also `S¹`, the
  function is a quotient of two finite Blaschke products.
* `Papers.arxiv_2204_06753.thm_circle_case`: combined statement of both parts.
* `Papers.arxiv_2204_06753.thm_circle_case_witness`: non-vacuity witness instantiating
  `thm_circle_case` on `f(z) = blaschkeFactor (1/2) z / blaschkeFactor (1/3) z` and a non-trivial
  circular arc `A ⊆ S¹`.

## Source correspondence

Corresponds to the compiled statements and Section 2 proofs in
`arxiv_version.tex` (`arXiv:2204.06753`):

* Lemma 2.1 (`\label{lemma-key}`, lines 196--198): `lemma_key_polynomial_root_bound`.
* Lemma 2.2 (`\cite{PS-2020}`, lines 210--214): `lemma_pakovich_shparlinski`.
* Theorem 1.1 (`\label{thm-circle-case}`, lines 105--107; elementary proof lines 185--205 and
  Blaschke quotient proof lines 207--217): `thm_circle_case_rational`, `thm_circle_case_blaschke`,
  `thm_circle_case`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_06753

open Complex Filter Metric MvPolynomial Polynomial Set Topology
open scoped ComplexConjugate

/-! ### Auxiliary lemmas: polynomial root bound and Pakovich--Shparlinski dichotomy -/

/-- **Cauchy--Fujiwara / Rahman--Schmeisser root bound**: every root `z : ℂ` of a complex
polynomial `p : ℂ[X]` of positive degree `n = p.natDegree` lies in the closed disk of radius
`Polynomial.cauchyPowerBound p = max_{0 ≤ i < n} (n * ‖p.coeff i / p.leadingCoeff‖) ^ (1/(n-i))`. -/
theorem lemma_key_polynomial_root_bound {p : ℂ[X]} (hn : 0 < p.natDegree) {z : ℂ}
    (hz : p.eval z = 0) : ‖z‖ ≤ Polynomial.cauchyPowerBound p :=
  Polynomial.norm_le_cauchyPowerBound_of_isRoot hn hz

/-- **Pakovich--Shparlinski unimodular level-curve dichotomy**: for any two complex rational
functions `p₁, p₂ : RatFunc ℂ` of degrees `n₁, n₂`, either the intersection
`{z : ℂ | ‖p₁(z)‖ = 1 ∧ ‖p₂(z)‖ = 1}` has cardinality at most `(n₁ + n₂) ^ 2`, or `p₁ = b₁ ∘ q`
and `p₂ = b₂ ∘ q` for finite Blaschke quotients `b₁, b₂` and a common rational function `q`. -/
theorem lemma_pakovich_shparlinski (p₁ p₂ : RatFunc ℂ) :
    ({z : ℂ | ‖ValueDistribution.evalRatFunc p₁ z‖ = 1 ∧
      ‖ValueDistribution.evalRatFunc p₂ z‖ = 1}.encard ≤
      ((RatFunc.ratDegree p₁ + RatFunc.ratDegree p₂) ^ 2 : ℕ)) ∨
    ∃ (b₁ b₂ q : RatFunc ℂ),
      Complex.IsBlaschkeQuotientRatFunc b₁ ∧ Complex.IsBlaschkeQuotientRatFunc b₂ ∧
      p₁ = RatFunc.ratComp b₁ q ∧ p₂ = RatFunc.ratComp b₂ q :=
  Complex.pakovichShparlinski_unimodular_inter p₁ p₂

/-! ### Elementary proof of the rationality part on the unit circle -/

section ElementaryRationality

private lemma coeff_toPolyInFirst_coeff (Q : MvPolynomial (Fin 2) ℂ) (a b : ℕ) :
    ((Complex.toPolyInFirst Q).coeff a).coeff b =
      Q.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) := by
  induction Q using MvPolynomial.induction_on generalizing a b with
  | C c =>
    rw [Complex.toPolyInFirst_C, Polynomial.coeff_C, MvPolynomial.coeff_C]
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        have hz : (0 : Fin 2 →₀ ℕ) = Finsupp.equivFunOnFinite.symm ![0, 0] := by
          ext i; fin_cases i <;> rfl
        simp [hz]
      · have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.equivFunOnFinite.symm ![0, b] := by
          intro h; have := DFunLike.congr_fun h 1; simp at this; exact hb this.symm
        simp [hne, Polynomial.coeff_C, hb]
    · have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.equivFunOnFinite.symm ![a, b] := by
        intro h; have := DFunLike.congr_fun h 0; simp at this; exact ha this.symm
      simp [ha, hne]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]
    exact (DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) _).symm
  | mul_X p i hp =>
    fin_cases i
    · change ((Complex.toPolyInFirst (p * MvPolynomial.X 0)).coeff a).coeff b = _
      rw [map_mul, Complex.toPolyInFirst_X_zero]
      cases a with
      | zero =>
        rw [Polynomial.coeff_mul_X_zero, Polynomial.coeff_zero, MvPolynomial.coeff_mul_X']
        simp
      | succ a' =>
        rw [Polynomial.coeff_mul_X, hp, MvPolynomial.coeff_mul_X']
        have hsub : Finsupp.equivFunOnFinite.symm ![a' + 1, b] - Finsupp.single (0 : Fin 2) 1 =
            Finsupp.equivFunOnFinite.symm ![a', b] := by
          ext j; fin_cases j <;> simp
        simp [hsub]
    · change ((Complex.toPolyInFirst (p * MvPolynomial.X 1)).coeff a).coeff b = _
      rw [map_mul, Complex.toPolyInFirst_X_one, Polynomial.coeff_mul_C]
      cases b with
      | zero =>
        rw [Polynomial.coeff_mul_X_zero, MvPolynomial.coeff_mul_X']
        simp
      | succ b' =>
        rw [Polynomial.coeff_mul_X, hp, MvPolynomial.coeff_mul_X']
        have hsub : Finsupp.equivFunOnFinite.symm ![a, b' + 1] - Finsupp.single (1 : Fin 2) 1 =
            Finsupp.equivFunOnFinite.symm ![a, b'] := by
          ext j; fin_cases j <;> simp
        simp [hsub]

private lemma coeff_toPolyInSecond_coeff (Q : MvPolynomial (Fin 2) ℂ) (a b : ℕ) :
    ((Complex.toPolyInSecond Q).coeff b).coeff a =
      Q.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) := by
  induction Q using MvPolynomial.induction_on generalizing a b with
  | C c =>
    rw [Complex.toPolyInSecond_C, Polynomial.coeff_C, MvPolynomial.coeff_C]
    by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha
        have hz : (0 : Fin 2 →₀ ℕ) = Finsupp.equivFunOnFinite.symm ![0, 0] := by
          ext i; fin_cases i <;> rfl
        simp [hz]
      · have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.equivFunOnFinite.symm ![a, 0] := by
          intro h; have := DFunLike.congr_fun h 0; simp at this; exact ha this.symm
        simp [hne, Polynomial.coeff_C, ha]
    · have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.equivFunOnFinite.symm ![a, b] := by
        intro h; have := DFunLike.congr_fun h 1; simp at this; exact hb this.symm
      simp [hb, hne]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]
    exact (DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) _).symm
  | mul_X p i hp =>
    fin_cases i
    · change ((Complex.toPolyInSecond (p * MvPolynomial.X 0)).coeff b).coeff a = _
      rw [map_mul, Complex.toPolyInSecond_X_zero, Polynomial.coeff_mul_C]
      cases a with
      | zero =>
        rw [Polynomial.coeff_mul_X_zero, MvPolynomial.coeff_mul_X']
        simp
      | succ a' =>
        rw [Polynomial.coeff_mul_X, hp, MvPolynomial.coeff_mul_X']
        have hsub : Finsupp.equivFunOnFinite.symm ![a' + 1, b] - Finsupp.single (0 : Fin 2) 1 =
            Finsupp.equivFunOnFinite.symm ![a', b] := by
          ext j; fin_cases j <;> simp
        simp [hsub]
    · change ((Complex.toPolyInSecond (p * MvPolynomial.X 1)).coeff b).coeff a = _
      rw [map_mul, Complex.toPolyInSecond_X_one]
      cases b with
      | zero =>
        rw [Polynomial.coeff_mul_X_zero, Polynomial.coeff_zero, MvPolynomial.coeff_mul_X']
        simp
      | succ b' =>
        rw [Polynomial.coeff_mul_X, hp, MvPolynomial.coeff_mul_X']
        have hsub : Finsupp.equivFunOnFinite.symm ![a, b' + 1] - Finsupp.single (1 : Fin 2) 1 =
            Finsupp.equivFunOnFinite.symm ![a, b'] := by
          ext j; fin_cases j <;> simp
        simp [hsub]

private lemma finsupp_fin2_eq (s : Fin 2 →₀ ℕ) :
    Finsupp.equivFunOnFinite.symm ![s 0, s 1] = s := by
  ext i; fin_cases i <;> rfl

private lemma support_le_natDegree_toPolyInFirst {Q : MvPolynomial (Fin 2) ℂ}
    {s : Fin 2 →₀ ℕ} (hs : s ∈ Q.support) : s 0 ≤ (Complex.toPolyInFirst Q).natDegree := by
  by_contra hlt
  push Not at hlt
  have hQ0 : Q.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have hzero : ((Complex.toPolyInFirst Q).coeff (s 0)).coeff (s 1) = 0 := by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_zero]
  rw [coeff_toPolyInFirst_coeff, finsupp_fin2_eq] at hzero
  exact hQ0 hzero

private lemma support_le_natDegree_toPolyInSecond {Q : MvPolynomial (Fin 2) ℂ}
    {s : Fin 2 →₀ ℕ} (hs : s ∈ Q.support) : s 1 ≤ (Complex.toPolyInSecond Q).natDegree := by
  by_contra hlt
  push Not at hlt
  have hQ0 : Q.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have hzero : ((Complex.toPolyInSecond Q).coeff (s 1)).coeff (s 0) = 0 := by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_zero]
  rw [coeff_toPolyInSecond_coeff, finsupp_fin2_eq] at hzero
  exact hQ0 hzero

/-- Irreducibility of `Complex.unitCirclePoly = x ^ 2 + y ^ 2 - 1` over `ℝ`. -/
private lemma irreducible_unitCirclePoly : Irreducible Complex.unitCirclePoly := by
  have hdeg_uc :
      (Complex.toPolyInSecond (Complex.complexifyRealPoly Complex.unitCirclePoly)).natDegree =
        1 := by
    rw [Complex.complexifyRealPoly_unitCirclePoly, map_sub, map_mul, map_one,
      Complex.toPolyInSecond_X_zero, Complex.toPolyInSecond_X_one]
    have h1 : (1 : Polynomial (Polynomial ℂ)) = Polynomial.C 1 := by simp
    rw [h1, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul Polynomial.X_ne_zero, Polynomial.natDegree_X]
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul Polynomial.X_ne_zero,
        Polynomial.natDegree_X]
      norm_num
  have hunit_of_deg0 : ∀ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 →
      (Complex.toPolyInSecond (Complex.complexifyRealPoly p)).natDegree = 0 → IsUnit p := by
    intro p hp0 hdeg0
    have hmem : p ∈ Set.range MvPolynomial.C := by
      by_contra hnot
      have hpos := Complex.natDegree_toPolyInSecond_complexifyRealPoly_pos hnot
      omega
    obtain ⟨c, rfl⟩ := hmem
    have hc0 : c ≠ 0 := fun h0 ↦ hp0 (by simp [h0])
    exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨c, _, hceq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    have h0 := congrArg (fun p ↦ (Complex.toPolyInSecond (Complex.complexifyRealPoly p)).natDegree)
      hceq
    rw [hdeg_uc, Complex.complexifyRealPoly_C, Complex.toPolyInSecond_C,
      Polynomial.natDegree_C] at h0
    exact one_ne_zero h0
  · have hab0 : a ≠ 0 ∧ b ≠ 0 := by
      constructor <;> intro h0 <;> rw [h0] at hab
      · have h1 := congrArg (MvPolynomial.eval ![0, 0]) hab
        rw [Complex.unitCirclePoly_def] at h1; norm_num at h1
      · have h1 := congrArg (MvPolynomial.eval ![0, 0]) hab
        rw [Complex.unitCirclePoly_def] at h1; norm_num at h1
    have ha2 : Complex.toPolyInSecond (Complex.complexifyRealPoly a) ≠ 0 := fun h ↦
      Complex.complexifyRealPoly_ne_zero hab0.1
        (Complex.toPolyInSecond.injective (by simpa using h))
    have hb2 : Complex.toPolyInSecond (Complex.complexifyRealPoly b) ≠ 0 := fun h ↦
      Complex.complexifyRealPoly_ne_zero hab0.2
        (Complex.toPolyInSecond.injective (by simpa using h))
    have hsum : (Complex.toPolyInSecond (Complex.complexifyRealPoly a)).natDegree +
        (Complex.toPolyInSecond (Complex.complexifyRealPoly b)).natDegree = 1 := by
      rw [← Polynomial.natDegree_mul ha2 hb2, ← map_mul, ← Complex.complexifyRealPoly_mul, ← hab,
        hdeg_uc]
    rcases Nat.eq_zero_or_pos (Complex.toPolyInSecond (Complex.complexifyRealPoly a)).natDegree
      with ha0 | ha_pos
    · exact Or.inl (hunit_of_deg0 a hab0.1 ha0)
    · exact Or.inr (hunit_of_deg0 b hab0.2 (by omega))

/-- Reciprocal polynomial `Q̃(u, v) = u ^ d₁ * v ^ d₂ * Q(u⁻¹, v⁻¹)` of a bivariate complex
polynomial `Q`, clearing negative powers of both variables. -/
private noncomputable def recipBivPoly (Q : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  let d₁ : ℕ := (Complex.toPolyInFirst Q).natDegree
  let d₂ : ℕ := (Complex.toPolyInSecond Q).natDegree
  ∑ s ∈ Q.support,
    MvPolynomial.C (Q.coeff s) * MvPolynomial.X 0 ^ (d₁ - s 0) * MvPolynomial.X 1 ^ (d₂ - s 1)

private lemma eval_recipBivPoly {Q : MvPolynomial (Fin 2) ℂ} {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    MvPolynomial.eval ![u, v] (recipBivPoly Q) =
      u ^ (Complex.toPolyInFirst Q).natDegree * v ^ (Complex.toPolyInSecond Q).natDegree *
        MvPolynomial.eval ![u⁻¹, v⁻¹] Q := by
  set d₁ : ℕ := (Complex.toPolyInFirst Q).natDegree
  set d₂ : ℕ := (Complex.toPolyInSecond Q).natDegree
  rw [recipBivPoly, map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs0 : s 0 ≤ d₁ := support_le_natDegree_toPolyInFirst hs
  have hs1 : s 1 ≤ d₂ := support_le_natDegree_toPolyInSecond hs
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.prod_univ_two]
  have hpow0 : u ^ (d₁ - s 0) = u ^ d₁ * (u⁻¹) ^ (s 0) := by
    rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hu), ← pow_add, Nat.sub_add_cancel hs0]
  have hpow1 : v ^ (d₂ - s 1) = v ^ d₂ * (v⁻¹) ^ (s 1) := by
    rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hv), ← pow_add, Nat.sub_add_cancel hs1]
  rw [hpow0, hpow1]
  ring

private lemma natDegree_toPolyInSecond_recipBivPoly_pos {Q : MvPolynomial (Fin 2) ℂ}
    (hQ : Irreducible Q) (hdeg : 0 < (Complex.toPolyInSecond Q).natDegree)
    (hX1 : ¬ Associated (MvPolynomial.X (1 : Fin 2)) Q) :
    0 < (Complex.toPolyInSecond (recipBivPoly Q)).natDegree := by
  have hQ_not_dvd : ¬ (MvPolynomial.X (1 : Fin 2) ∣ Q) := by
    intro hdvd
    have hX1_not_unit : ¬ IsUnit (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) := by
      intro hu
      obtain ⟨c, hcu, hceq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
      have h0 := congrArg (MvPolynomial.eval ![0, 0]) hceq
      simp at h0
      exact hcu.ne_zero h0.symm
    rcases hQ.dvd_iff.mp hdvd with hu | hass
    · exact hX1_not_unit hu
    · exact hX1 hass.symm
  have hex : ∃ s ∈ Q.support, s 1 = 0 := by
    by_contra hnone
    push Not at hnone
    apply hQ_not_dvd
    refine ⟨∑ s ∈ Q.support, MvPolynomial.monomial (s - Finsupp.single 1 1) (Q.coeff s), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1_pos : 0 < s 1 := Nat.pos_of_ne_zero (hnone s hs)
    have hadd : Finsupp.single (1 : Fin 2) 1 + (s - Finsupp.single 1 1) = s := by
      ext j; fin_cases j <;> simp; omega
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hadd]
  obtain ⟨s₀, hs₀_mem, hs₀_1⟩ := hex
  set d₁ : ℕ := (Complex.toPolyInFirst Q).natDegree
  set d₂ : ℕ := (Complex.toPolyInSecond Q).natDegree
  let target : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![d₁ - s₀ 0, d₂]
  have hcoeff_ne :
      ((Complex.toPolyInSecond (recipBivPoly Q)).coeff d₂).coeff (d₁ - s₀ 0) ≠ 0 := by
    rw [coeff_toPolyInSecond_coeff, recipBivPoly, MvPolynomial.coeff_sum]
    have hterm : ∀ s ∈ Q.support,
        (MvPolynomial.C (Q.coeff s) * MvPolynomial.X (0 : Fin 2) ^ (d₁ - s 0) *
          MvPolynomial.X (1 : Fin 2) ^ (d₂ - s 1)).coeff target =
          if s = s₀ then Q.coeff s₀ else 0 := by
      intro s hs
      have hmon : MvPolynomial.C (Q.coeff s) * MvPolynomial.X (0 : Fin 2) ^ (d₁ - s 0) *
          MvPolynomial.X (1 : Fin 2) ^ (d₂ - s 1) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![d₁ - s 0, d₂ - s 1])
            (Q.coeff s) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, mul_assoc,
          MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]
        refine congrArg (fun m ↦ MvPolynomial.monomial m (Q.coeff s)) ?_
        ext j; fin_cases j <;> simp
      rw [hmon, MvPolynomial.coeff_monomial]
      have hs0_le : s 0 ≤ d₁ := support_le_natDegree_toPolyInFirst hs
      have hs1_le : s 1 ≤ d₂ := support_le_natDegree_toPolyInSecond hs
      have hs₀0_le : s₀ 0 ≤ d₁ := support_le_natDegree_toPolyInFirst hs₀_mem
      split_ifs with h1 h2 h2
      · rw [h2]
      · exfalso; apply h2
        have h0' : d₁ - s 0 = d₁ - s₀ 0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h1
        have h1'' : d₂ - s 1 = d₂ := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h1
        ext j; fin_cases j
        · exact show s 0 = s₀ 0 by omega
        · exact show s 1 = s₀ 1 by omega
      · exfalso; apply h1; subst h2; simp [target, hs₀_1]
      · rfl
    change (∑ s ∈ Q.support, (MvPolynomial.C (Q.coeff s) * MvPolynomial.X (0 : Fin 2) ^ (d₁ - s 0) *
        MvPolynomial.X (1 : Fin 2) ^ (d₂ - s 1)).coeff target) ≠ 0
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Q.support s₀, ite_eq_left hs₀_mem]
    exact MvPolynomial.mem_support_iff.mp hs₀_mem
  have hd₂_le : d₂ ≤ (Complex.toPolyInSecond (recipBivPoly Q)).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero fun h0 ↦ hcoeff_ne ?_
    rw [h0, Polynomial.coeff_zero]
  exact lt_of_lt_of_le hdeg hd₂_le

private lemma analyticAt_eval_biv {Q : MvPolynomial (Fin 2) ℂ} {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun w ↦ MvPolynomial.eval ![f w, g w] Q) z := by
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using analyticAt_const (v := c)
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    fin_cases i
    · have hfun : (fun w ↦ MvPolynomial.eval ![f w, g w] (p * MvPolynomial.X 0)) =
          fun w ↦ MvPolynomial.eval ![f w, g w] p * f w := by ext w; simp
      change AnalyticAt ℂ (fun w ↦ MvPolynomial.eval ![f w, g w] (p * MvPolynomial.X 0)) z
      rw [hfun]; exact hp.fun_mul hf
    · have hfun : (fun w ↦ MvPolynomial.eval ![f w, g w] (p * MvPolynomial.X 1)) =
          fun w ↦ MvPolynomial.eval ![f w, g w] p * g w := by ext w; simp
      change AnalyticAt ℂ (fun w ↦ MvPolynomial.eval ![f w, g w] (p * MvPolynomial.X 1)) z
      rw [hfun]; exact hp.fun_mul hg

private lemma countable_compl_analyticAt_conj_inv {f : ℂ → ℂ} (hf : Meromorphic f) :
    {z : ℂ | z ≠ 0 ∧ AnalyticAt ℂ (fun w ↦ conj (f (1 / conj w))) z}ᶜ.Countable := by
  have hsub : {z : ℂ | z ≠ 0 ∧ AnalyticAt ℂ (fun w ↦ conj (f (1 / conj w))) z}ᶜ ⊆
      ({0} : Set ℂ) ∪ (fun w : ℂ ↦ (conj w)⁻¹) '' {w : ℂ | AnalyticAt ℂ f w}ᶜ := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and] at hz
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      refine ⟨(conj z)⁻¹, ?_, by simp⟩
      intro han
      apply hz hz0
      have hconj : AnalyticAt ℂ (conj ∘ f ∘ conj) z⁻¹ := by
        simpa [inv_inv] using han.conj_conj
      have hcomp : AnalyticAt ℂ ((conj ∘ f ∘ conj) ∘ fun u : ℂ ↦ u⁻¹) z :=
        hconj.comp (analyticAt_id.inv hz0)
      exact hcomp.congr (Eventually.of_forall fun u ↦ by simp [Function.comp_def, one_div])
  exact ((Set.countable_singleton 0).union (hf.countable_compl_analyticAt.image _)).mono hsub

private lemma isOpen_analyticAt_conj_inv (f : ℂ → ℂ) :
    IsOpen {z : ℂ | z ≠ 0 ∧ AnalyticAt ℂ (fun w ↦ conj (f (1 / conj w))) z} :=
  isOpen_ne.inter (isOpen_analyticAt ℂ _)

/-- Given a non-constant meromorphic function `f` with no pole at `0` (`0 ≤ meromorphicOrderAt f 0`)
and an algebraic relation `Q(f(z), conj (f (1 / conj z))) = 0` with `0 < deg_v Q` at all analytic
points `z ≠ 0`, `f` is a complex rational function. -/
private lemma isRationalFunction_of_biv_relation_nonneg_order {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (hord0 : 0 ≤ meromorphicOrderAt f 0)
    {Q : MvPolynomial (Fin 2) ℂ} (hQ_deg : 0 < (Complex.toPolyInSecond Q).natDegree)
    (hrel : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ f z →
      AnalyticAt ℂ (fun w ↦ conj (f (1 / conj w))) z →
      MvPolynomial.eval ![f z, conj (f (1 / conj z))] Q = 0) :
    ValueDistribution.IsRationalFunction f := by
  obtain ⟨hf_mer, hf_nc⟩ := (isNonConstantMeromorphic_iff f).mp hf
  set F : ℂ → ℂ := toMeromorphicNFOn f univ
  have hF_nf : MeromorphicNFOn F univ := meromorphicNFOn_toMeromorphicNFOn f univ
  have hF_mer : Meromorphic F := fun z ↦ (hF_nf (mem_univ z)).meromorphicAt
  have hF_ord0 : 0 ≤ meromorphicOrderAt F 0 := by
    rw [meromorphicOrderAt_congr (hf_mer.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
      (mem_univ 0))]
    exact hord0
  have hF_an0 : AnalyticAt ℂ F 0 :=
    (hF_nf (mem_univ 0)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hF_ord0
  set P₀ : Polynomial (Polynomial ℂ) := Complex.toPolyInSecond Q
  set q : ℂ[X] := P₀.leadingCoeff
  have hq_ne : q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by
    simp [P₀, h0] at hQ_deg
  have hqF_an0 : AnalyticAt ℂ (fun z ↦ q.eval (F z)) 0 :=
    (q.differentiable.analyticAt (F 0)).comp hF_an0
  have hqF_not_ev0 : ¬ (∀ᶠ z in 𝓝 (0 : ℂ), q.eval (F z) = 0) := by
    intro hev0
    obtain ⟨w₁, w₂, hw₁, hw₂, hne⟩ := hf_nc
    have hrank : 1 < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
    have hΩ_conn : IsConnected {z : ℂ | AnalyticAt ℂ F z} := by
      simpa only [compl_compl] using
        hF_mer.countable_compl_analyticAt.isConnected_compl_of_one_lt_rank hrank
    have hqF_anΩ : AnalyticOnNhd ℂ (fun z ↦ q.eval (F z)) {z : ℂ | AnalyticAt ℂ F z} :=
      fun z hz ↦ (q.differentiable.analyticAt (F z)).comp hz
    have hqF_zeroΩ : ∀ z : ℂ, AnalyticAt ℂ F z → q.eval (F z) = 0 :=
      hqF_anΩ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_conn.isPreconnected hF_an0 hev0
    have hF_eq_f_an : ∀ z : ℂ, AnalyticAt ℂ f z → F z = f z := fun z hz ↦ by
      change toMeromorphicNFOn f univ z = f z
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf_mer.meromorphicOn (mem_univ z),
        toMeromorphicNFAt_eq_self.mpr hz.meromorphicNFAt]
    have hF_an_of_f : ∀ z : ℂ, AnalyticAt ℂ f z → AnalyticAt ℂ F z := fun z hz ↦ by
      have hord : 0 ≤ meromorphicOrderAt F z := by
        rw [meromorphicOrderAt_congr (hf_mer.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
          (mem_univ z))]
        exact hz.meromorphicOrderAt_nonneg
      exact (hF_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hord
    have hF_im_fin : (F '' {z : ℂ | AnalyticAt ℂ F z}).Finite := by
      refine (q.roots.toFinset.finite_toSet).subset ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
      exact hqF_zeroΩ z hz
    have hF_cont : ContinuousOn F {z : ℂ | AnalyticAt ℂ F z} :=
      fun z hz ↦ hz.continuousAt.continuousWithinAt
    have hF_im_conn : IsPreconnected (F '' {z : ℂ | AnalyticAt ℂ F z}) :=
      hΩ_conn.isPreconnected.image F hF_cont
    have hFw₁ : F w₁ ∈ F '' {z : ℂ | AnalyticAt ℂ F z} := ⟨w₁, hF_an_of_f w₁ hw₁, rfl⟩
    have hFw₂ : F w₂ ∈ F '' {z : ℂ | AnalyticAt ℂ F z} := ⟨w₂, hF_an_of_f w₂ hw₂, rfl⟩
    have hFeq : F w₁ = F w₂ := by
      by_contra hneF
      have hopen1 : IsOpen ({F w₁}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
      have hopen2 : IsOpen (((F '' {z : ℂ | AnalyticAt ℂ F z}) \ {F w₁})ᶜ : Set ℂ) :=
        (hF_im_fin.subset Set.sdiff_subset).isClosed.isOpen_compl
      have hsub : F '' {z : ℂ | AnalyticAt ℂ F z} ⊆
          ({F w₁}ᶜ : Set ℂ) ∪ ((F '' {z : ℂ | AnalyticAt ℂ F z}) \ {F w₁})ᶜ := by
        intro y hy
        by_cases hy1 : y = F w₁
        · exact Or.inr fun h ↦ h.2 hy1
        · exact Or.inl hy1
      obtain ⟨y, hy_im, hy1, hy2⟩ := hF_im_conn _ _ hopen1 hopen2 hsub
        ⟨F w₂, hFw₂, Ne.symm hneF⟩ ⟨F w₁, hFw₁, fun h ↦ h.2 rfl⟩
      exact hy2 ⟨hy_im, hy1⟩
    rw [hF_eq_f_an w₁ hw₁, hF_eq_f_an w₂ hw₂] at hFeq
    exact hne hFeq
  have hqF_ord_ne_top : meromorphicOrderAt (fun z ↦ q.eval (F z)) 0 ≠ ⊤ := by
    intro htop
    have h0 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), q.eval (F z) = 0 := meromorphicOrderAt_eq_top_iff.mp htop
    apply hqF_not_ev0
    have hval0 : q.eval (F 0) = 0 :=
      tendsto_nhds_unique hqF_an0.continuousAt.continuousWithinAt
        (tendsto_const_nhds.congr' (h0.mono fun _ h ↦ h.symm))
    rw [_root_.eventually_nhds_iff]
    obtain ⟨U, hU_open, h0U, hU_sub⟩ := mem_nhdsWithin.mp h0
    refine ⟨U, fun z hz ↦ ?_, hU_open, h0U⟩
    by_cases hz0 : z = 0
    · exact hz0 ▸ hval0
    · exact hU_sub ⟨hz, hz0⟩
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hqF_ord_ne_top
  have hk_nn : 0 ≤ k := WithTop.coe_le_coe.mp (hk ▸ hqF_an0.meromorphicOrderAt_nonneg)
  lift k to ℕ using hk_nn with m
  obtain ⟨f₀, hf₀_an, hf₀_ne0, hf₀_eq⟩ :=
    (meromorphicOrderAt_eq_int_iff hqF_an0.meromorphicAt).mp hk.symm
  have hball_ex : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r₀, ‖F z‖ ≤ ‖F 0‖ + 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r₀, ‖f₀ 0‖ / 2 ≤ ‖f₀ z‖) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r₀ \ {0}, f z = F z ∧ AnalyticAt ℂ f z ∧
        q.eval (F z) = z ^ m * f₀ z) := by
    have hF_bd : ∀ᶠ z in 𝓝 (0 : ℂ), ‖F z‖ ≤ ‖F 0‖ + 1 := by
      filter_upwards [hF_an0.continuousAt.eventually (Metric.ball_mem_nhds (F 0) one_pos)] with z hz
      rw [dist_eq_norm] at hz
      linarith [norm_sub_norm_le (F z) (F 0)]
    have hf₀_bd : ∀ᶠ z in 𝓝 (0 : ℂ), ‖f₀ 0‖ / 2 ≤ ‖f₀ z‖ := by
      have hpos : 0 < ‖f₀ 0‖ / 2 := half_pos (norm_pos_iff.mpr hf₀_ne0)
      filter_upwards [hf₀_an.continuousAt.eventually (Metric.ball_mem_nhds (f₀ 0) hpos)] with z hz
      rw [dist_eq_norm] at hz
      have htri := norm_sub_norm_le (f₀ 0) (f₀ z)
      rw [norm_sub_rev] at htri
      linarith
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp (hF_bd.and hf₀_bd)
    have hpunc : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        f z = F z ∧ AnalyticAt ℂ f z ∧ q.eval (F z) = z ^ m * f₀ z := by
      filter_upwards [(hf_mer.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ 0)),
        (hf_mer 0).eventually_analyticAt, hf₀_eq] with z hFz han hqeq
      refine ⟨hFz.symm, han, ?_⟩
      simpa [sub_zero, zpow_natCast, smul_eq_mul] using hqeq
    obtain ⟨r₂, hr₂, hball₂⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball _).mem_iff.mp hpunc
    refine ⟨min (min r₁ r₂) 1, lt_min (lt_min hr₁ hr₂) zero_lt_one, min_le_right _ _,
      fun z hz ↦ (hball₁ z
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz)).1,
      fun z hz ↦ (hball₁ z
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz)).2,
      fun z ⟨hzb, hz0⟩ ↦ hball₂ ⟨Metric.ball_subset_ball
        ((min_le_left _ _).trans (min_le_right _ _)) hzb, hz0⟩⟩
  obtain ⟨r₀, hr₀_pos, hr₀_le1, hF_le, hf₀_ge, hpunc⟩ := hball_ex
  set S : Set ℂ := {z ∈ Metric.ball (0 : ℂ) r₀ \ {0} |
    AnalyticAt ℂ (fun w ↦ conj (f (1 / conj w))) z}
  have hc₀_pos : 0 < ‖f₀ 0‖ / 2 := half_pos (norm_pos_iff.mpr hf₀_ne0)
  obtain ⟨C, _, hC⟩ := Polynomial.exists_norm_le_div_pow_of_eval_map_evalRingHom_eq_zero P₀ hQ_deg
    (f := f) (g := fun w ↦ conj (f (1 / conj w))) (S := S) (M := ‖F 0‖ + 1) (c := ‖f₀ 0‖ / 2)
    (m := m) hc₀_pos
    (fun z hz ↦ by
      have hlt : ‖z‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz.1.1
      exact hlt.le.trans hr₀_le1)
    (fun z hz ↦ by
      rw [(hpunc z hz.1).1]; exact hF_le z hz.1.1)
    (fun z hz ↦ by
      have h1 := hpunc z hz.1
      rw [h1.1]
      change ‖f₀ 0‖ / 2 * ‖z‖ ^ m ≤ ‖q.eval (F z)‖
      rw [h1.2.2, norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (hf₀_ge z hz.1.1) (pow_nonneg (norm_nonneg z) m))
    (fun z hz ↦ by
      rw [Complex.eval_map_toPolyInSecond]
      exact hrel z hz.1.2 (hpunc z hz.1).2.1 hz.2)
  exact Complex.isRationalFunction_of_meromorphic_of_conj_inv_norm_le_div_pow hf_mer hr₀_pos
    fun z hz han ↦ hC z ⟨hz, han⟩ hz.2

private lemma isNonConstantMeromorphic_inv {f : ℂ → ℂ} (hf : IsNonConstantMeromorphic f) :
    IsNonConstantMeromorphic (fun z ↦ (f z)⁻¹) := by
  obtain ⟨hf_mer, _⟩ := (isNonConstantMeromorphic_iff f).mp hf
  have hmer : Meromorphic (fun z ↦ (f z)⁻¹) := fun z ↦ (hf_mer z).inv
  rw [isNonConstantMeromorphic_iff_not_eventuallyEq_const hmer]
  rintro ⟨c, hc⟩
  by_cases hc0 : c = 0
  · subst hc0
    have hcod_f0 : f =ᶠ[codiscrete ℂ] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hc] with z hz
      exact inv_eq_zero.mp hz
    exact ((isNonConstantMeromorphic_iff_not_eventuallyEq_const hf_mer).mp hf) ⟨0, hcod_f0⟩
  · have hcod_fc : f =ᶠ[codiscrete ℂ] fun _ ↦ c⁻¹ := by
      filter_upwards [hc] with z hz
      have h := congrArg Inv.inv hz
      simpa using h
    exact ((isNonConstantMeromorphic_iff_not_eventuallyEq_const hf_mer).mp hf) ⟨c⁻¹, hcod_fc⟩

private lemma isRationalFunction_of_inv {f : ℂ → ℂ}
    (hinv : ValueDistribution.IsRationalFunction (fun z ↦ (f z)⁻¹)) :
    ValueDistribution.IsRationalFunction f := by
  obtain ⟨r, hr⟩ := (ValueDistribution.isRationalFunction_def _).mp hinv
  rw [ValueDistribution.isRationalFunction_def]
  refine ⟨r⁻¹, ?_⟩
  filter_upwards [hr, ValueDistribution.evalRatFunc_inv_eventuallyEq r] with z h1 h2
  rw [h2, ← h1, inv_inv]

private lemma countable_zeros_of_isNonConstantMeromorphic {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) :
    {z : ℂ | AnalyticAt ℂ f z ∧ f z = 0}.Countable := by
  obtain ⟨hf_mer, w₁, w₂, hw₁, hw₂, hne⟩ := (isNonConstantMeromorphic_iff f).mp hf
  set Ω : Set ℂ := {z : ℂ | AnalyticAt ℂ f z}
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
  have hΩ_conn : IsConnected Ω := by
    simpa only [compl_compl] using
      hf_mer.countable_compl_analyticAt.isConnected_compl_of_one_lt_rank hrank
  have hf_an : AnalyticOnNhd ℂ f Ω := fun _ hz ↦ hz
  have hf_not_zero : ∃ w₀ ∈ Ω, f w₀ ≠ 0 := by
    by_cases h1 : f w₁ = 0
    · exact ⟨w₂, hw₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨w₁, hw₁, h1⟩
  obtain ⟨w₀, hw₀, hw₀_ne⟩ := hf_not_zero
  have hdisc : IsDiscrete {z ∈ Ω | f z = 0} := by
    rw [isDiscrete_iff_nhdsNE]
    intro z hz
    rcases hz.1.eventually_eq_zero_or_eventually_ne_zero with hev0 | hevne
    · exfalso
      exact hw₀_ne (hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_conn.isPreconnected
        hz.1 hev0 hw₀)
    · rw [Filter.inf_principal_eq_bot]
      exact hevne.mono fun w hw hmem ↦ hw hmem.2
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc

/-- Reduction of the pole-at-zero case (`meromorphicOrderAt f 0 < 0`) to the non-pole case by
passing to `f⁻¹` and the bivariate reciprocal polynomial `recipBivPoly Q₀`. -/
private lemma isRationalFunction_of_biv_relation_neg_order {f : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (hord0 : meromorphicOrderAt f 0 < 0)
    {Q₀ : MvPolynomial (Fin 2) ℂ} (hQ₀_irr : Irreducible Q₀)
    (hQ₀_deg : 0 < (Complex.toPolyInSecond Q₀).natDegree)
    {z₀ : ℂ} (hz₀_norm : ‖z₀‖ = 1) (hz₀_an : AnalyticAt ℂ f z₀)
    (hz₀_gan : AnalyticAt ℂ (fun w ↦ conj (f (1 / conj w))) z₀)
    (hQ₀_all : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ f z →
      AnalyticAt ℂ (fun w ↦ conj (f (1 / conj w))) z →
      MvPolynomial.eval ![f z, conj (f (1 / conj z))] Q₀ = 0) :
    ValueDistribution.IsRationalFunction f := by
  obtain ⟨hf_mer, hf_nc⟩ := (isNonConstantMeromorphic_iff f).mp hf
  set g : ℂ → ℂ := fun z ↦ conj (f (1 / conj z))
  set Ω : Set ℂ := {z : ℂ | AnalyticAt ℂ f z} ∩ {z : ℂ | z ≠ 0 ∧ AnalyticAt ℂ g z}
  have hΩ_open : IsOpen Ω := (isOpen_analyticAt ℂ f).inter (isOpen_analyticAt_conj_inv f)
  have hΩ_compl_count : Ωᶜ.Countable := by
    rw [Set.compl_inter]
    exact hf_mer.countable_compl_analyticAt.union (countable_compl_analyticAt_conj_inv hf_mer)
  have hz₀_ne0 : z₀ ≠ 0 := norm_ne_zero_iff.mp (hz₀_norm ▸ one_ne_zero)
  have hz₀_in_Ω : z₀ ∈ Ω := ⟨hz₀_an, hz₀_ne0, hz₀_gan⟩
  have hinv_ord0 : 0 ≤ meromorphicOrderAt (fun z ↦ (f z)⁻¹) 0 := by
    change 0 ≤ meromorphicOrderAt f⁻¹ 0
    rw [meromorphicOrderAt_inv]
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hord0.ne_top
    have hk_neg : k < 0 := WithTop.coe_lt_coe.mp (hk ▸ hord0)
    rw [← hk]
    change (0 : WithTop ℤ) ≤ ((-k : ℤ) : WithTop ℤ)
    exact WithTop.coe_le_coe.mpr (by omega)
  have hX1_not_assoc : ¬ Associated (MvPolynomial.X (1 : Fin 2)) Q₀ := by
    intro hass
    obtain ⟨u, hu⟩ := hass
    obtain ⟨c, hcu, hceq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
    have hg_zero : ∀ z ∈ Ω, g z = 0 := fun z hz ↦ by
      have h0 := hQ₀_all z hz.2.1 hz.1 hz.2.2
      rw [← hu, MvPolynomial.eval_mul, hceq, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Matrix.cons_val_one, mul_eq_zero] at h0
      exact h0.resolve_right hcu.ne_zero
    have hinv_z₀ : (1 / conj z₀ : ℂ) = z₀ := by
      rw [one_div, inv_eq_of_mul_eq_one_right]
      rw [Complex.conj_mul', hz₀_norm]; norm_num
    have hf_ev0 : ∀ᶠ w in 𝓝 z₀, f w = 0 := by
      have hcont : ContinuousAt (fun w : ℂ ↦ 1 / conj w) z₀ :=
        continuousAt_const.div Complex.continuous_conj.continuousAt (by simp [hz₀_ne0])
      have hmem : Ω ∈ 𝓝 (1 / conj z₀) := hinv_z₀.symm ▸ hΩ_open.mem_nhds hz₀_in_Ω
      filter_upwards [hcont.eventually hmem] with w hw
      have hgw := hg_zero (1 / conj w) hw
      have hww : (1 / conj (1 / conj w) : ℂ) = w := by simp
      simp only [g, hww, map_eq_zero] at hgw
      exact hgw
    have hrank : 1 < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
    have hAn_conn : IsConnected {z : ℂ | AnalyticAt ℂ f z} := by
      simpa only [compl_compl] using
        hf_mer.countable_compl_analyticAt.isConnected_compl_of_one_lt_rank hrank
    have hf_an_on : AnalyticOnNhd ℂ f {z : ℂ | AnalyticAt ℂ f z} := fun _ hz ↦ hz
    have hf_all0 : ∀ z : ℂ, AnalyticAt ℂ f z → f z = 0 :=
      hf_an_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero hAn_conn.isPreconnected hz₀_an hf_ev0
    obtain ⟨w₁, w₂, hw₁, hw₂, hne⟩ := hf_nc
    exact hne ((hf_all0 w₁ hw₁).trans (hf_all0 w₂ hw₂).symm)
  have hrecip_deg : 0 < (Complex.toPolyInSecond (recipBivPoly Q₀)).natDegree :=
    natDegree_toPolyInSecond_recipBivPoly_pos hQ₀_irr hQ₀_deg hX1_not_assoc
  have hf_inv_nc : IsNonConstantMeromorphic (fun z ↦ (f z)⁻¹) := isNonConstantMeromorphic_inv hf
  obtain ⟨hf_inv_mer, _⟩ := (isNonConstantMeromorphic_iff _).mp hf_inv_nc
  have hinv_rel : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ (fun w ↦ (f w)⁻¹) z →
      AnalyticAt ℂ (fun w ↦ conj ((f (1 / conj w))⁻¹)) z →
      MvPolynomial.eval ![(f z)⁻¹, conj ((f (1 / conj z))⁻¹)] (recipBivPoly Q₀) = 0 := by
    set Ω' : Set ℂ := {z : ℂ | AnalyticAt ℂ (fun w ↦ (f w)⁻¹) z} ∩
      {z : ℂ | z ≠ 0 ∧ AnalyticAt ℂ (fun w ↦ conj ((f (1 / conj w))⁻¹)) z}
    have hΩ'_compl_count : Ω'ᶜ.Countable := by
      rw [Set.compl_inter]
      exact hf_inv_mer.countable_compl_analyticAt.union
        (countable_compl_analyticAt_conj_inv hf_inv_mer)
    have hΩ'_conn : IsConnected Ω' := by
      have hrank : 1 < Module.rank ℝ ℂ := by
        rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
      simpa only [compl_compl] using hΩ'_compl_count.isConnected_compl_of_one_lt_rank hrank
    set Z : Set ℂ := {z : ℂ | AnalyticAt ℂ f z ∧ f z = 0}
    have hZ_count : Z.Countable := countable_zeros_of_isNonConstantMeromorphic hf
    set Bad : Set ℂ := Ωᶜ ∪ Ω'ᶜ ∪ Z ∪ (fun w : ℂ ↦ 1 / conj w) '' Z
    have hBad_count : Bad.Countable :=
      ((hΩ_compl_count.union hΩ'_compl_count).union hZ_count).union (hZ_count.image _)
    have hgood_ne : Badᶜ.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
      have huniv : (Set.univ : Set ℂ).Countable := hempty ▸ hBad_count
      have hreal : (Set.univ : Set ℝ).Countable := by
        simpa using huniv.preimage Complex.ofReal_injective
      exact Cardinal.not_countable_real hreal
    obtain ⟨w₀, hw₀⟩ := hgood_ne
    simp only [Bad, Set.mem_compl_iff, Set.mem_union, not_or, not_not] at hw₀
    obtain ⟨⟨⟨hw₀Ω, hw₀Ω'⟩, hw₀Z⟩, hw₀Z'⟩ := hw₀
    have hfw₀_ne : f w₀ ≠ 0 := fun h0 ↦ hw₀Z ⟨hw₀Ω.1, h0⟩
    have hgw₀_ne : g w₀ ≠ 0 := by
      intro h0
      have hf_ref0 : f (1 / conj w₀) = 0 := (map_eq_zero (starRingEnd ℂ)).mp h0
      have han_ref : AnalyticAt ℂ f (1 / conj w₀) := by
        have h1 : AnalyticAt ℂ (fun u ↦ conj (g (1 / conj u))) (1 / conj w₀) := by
          have hconj : AnalyticAt ℂ (conj ∘ g ∘ conj) (conj w₀) := hw₀Ω.2.2.conj_conj
          have hinv : AnalyticAt ℂ (fun u : ℂ ↦ u⁻¹) (1 / conj w₀) :=
            analyticAt_id.inv (by simp [hw₀Ω.2.1])
          have hinv_val : (1 / conj w₀ : ℂ)⁻¹ = conj w₀ := by simp
          have hcomp : AnalyticAt ℂ ((conj ∘ g ∘ conj) ∘ fun u : ℂ ↦ u⁻¹) (1 / conj w₀) :=
            (hinv_val ▸ hconj).comp hinv
          exact hcomp.congr (Eventually.of_forall fun u ↦ by simp [Function.comp_def, one_div])
        exact h1.congr (Eventually.of_forall fun u ↦ by simp [g])
      exact hw₀Z' ⟨1 / conj w₀, ⟨han_ref, hf_ref0⟩, by simp⟩
    have hev0 : ∀ᶠ u in 𝓝 w₀,
        MvPolynomial.eval ![(f u)⁻¹, conj ((f (1 / conj u))⁻¹)] (recipBivPoly Q₀) = 0 := by
      have hne_f : ∀ᶠ u in 𝓝 w₀, f u ≠ 0 := hw₀Ω.1.continuousAt.eventually_ne hfw₀_ne
      have hne_g : ∀ᶠ u in 𝓝 w₀, g u ≠ 0 := hw₀Ω.2.2.continuousAt.eventually_ne hgw₀_ne
      filter_upwards [hΩ_open.mem_nhds hw₀Ω, hne_f, hne_g] with u huΩ hfu hgu
      have hconj_inv : conj ((f (1 / conj u))⁻¹) = (g u)⁻¹ := by simp [g]
      rw [hconj_inv, eval_recipBivPoly (inv_ne_zero hfu) (inv_ne_zero hgu), inv_inv, inv_inv,
        hQ₀_all u huΩ.2.1 huΩ.1 huΩ.2.2, mul_zero]
    have han_Ω' : AnalyticOnNhd ℂ
        (fun u ↦ MvPolynomial.eval ![(f u)⁻¹, conj ((f (1 / conj u))⁻¹)] (recipBivPoly Q₀)) Ω' :=
      fun u hu ↦ analyticAt_eval_biv hu.1 hu.2.2
    exact fun z hz0 hfz hgz ↦
      han_Ω'.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ'_conn.isPreconnected hw₀Ω' hev0
        ⟨hfz, hz0, hgz⟩
  exact isRationalFunction_of_inv
    (isRationalFunction_of_biv_relation_nonneg_order hf_inv_nc hinv_ord0 hrecip_deg hinv_rel)

end ElementaryRationality

/-- **Unit-circle rationality theorem (Part 1)**: if a non-constant meromorphic function `f` on `ℂ`
maps a non-degenerate continuum `A ⊆ S¹` into the zero locus of an irreducible real bivariate
polynomial `P(x, y)`, then `f` is a rational function. -/
theorem thm_circle_case_rational {f : ℂ → ℂ} (hf : IsNonConstantMeromorphic f)
    {A : Set ℂ} (hA : Complex.IsNonDegenerateContinuum A)
    (hA_circle : A ⊆ Complex.realPolyZeroLocus Complex.unitCirclePoly)
    {P : MvPolynomial (Fin 2) ℝ} (hP : Irreducible P)
    (hfA : ∀ z ∈ A, AnalyticAt ℂ f z → f z ∈ Complex.realPolyZeroLocus P) :
    ValueDistribution.IsRationalFunction f := by
  obtain ⟨hf_mer, hf_nc⟩ := (isNonConstantMeromorphic_iff f).mp hf
  have hcirc_ne : Complex.unitCirclePoly ≠ 0 := irreducible_unitCirclePoly.ne_zero
  obtain ⟨P₀, Q₀, z₀, r, S, hP₀_irr, hP₀_dvd, hQ₀_irr, _, hz₀A, _, hr_pos, hf_an_ball, _, hS_an, _,
    _, hS_conj, hQ₀_deg, hQ₀_rel⟩ :=
    Complex.davisPollak_local_relation hf_mer hf_nc hcirc_ne hP.ne_zero hA hA_circle hfA
  have hz₀_norm : ‖z₀‖ = 1 :=
    Complex.mem_realPolyZeroLocus_unitCirclePoly.mp (hA_circle hz₀A)
  set r₁ : ℝ := min r (1 / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr_pos (by norm_num)
  have hsub_ball : Metric.ball z₀ r₁ ⊆ Metric.ball z₀ r := Metric.ball_subset_ball (min_le_left _ _)
  have hne0_ball : ∀ z ∈ Metric.ball z₀ r₁, z ≠ 0 := fun z hz h0 ↦ by
    subst h0
    rw [Metric.mem_ball, dist_zero_left, hz₀_norm] at hz
    have : r₁ ≤ 1 / 2 := min_le_right _ _
    linarith
  have hinv_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ z⁻¹) (Metric.ball z₀ r₁) :=
    fun z hz ↦ analyticAt_id.inv (hne0_ball z hz)
  have hP₀_assoc : Associated P₀ Complex.unitCirclePoly :=
    ((irreducible_unitCirclePoly.dvd_iff.mp hP₀_dvd).resolve_left hP₀_irr.not_isUnit).symm
  have hS_eq_inv : Set.EqOn S (fun z : ℂ ↦ z⁻¹) (Metric.ball z₀ r₁) := by
    have hP₀_locus : Complex.realPolyZeroLocus P₀ =
        Complex.realPolyZeroLocus Complex.unitCirclePoly := by
      obtain ⟨u, hu⟩ := hP₀_assoc
      obtain ⟨c, hcu, hceq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
      ext z
      simp only [Complex.mem_realPolyZeroLocus]
      rw [← hu, MvPolynomial.eval_mul, hceq, MvPolynomial.eval_C, mul_eq_zero,
        or_iff_left hcu.ne_zero]
    have hacc : AccPt z₀ (Filter.principal (Metric.ball z₀ r₁ ∩ A)) := by
      rw [accPt_principal_iff_clusterPt, clusterPt_principal_iff]
      intro U hU
      have hU' : U ∩ Metric.ball z₀ r₁ ∈ 𝓝 z₀ := inter_mem hU (Metric.ball_mem_nhds z₀ hr₁_pos)
      have haccA := hA.accPt hz₀A
      rw [accPt_principal_iff_clusterPt, clusterPt_principal_iff] at haccA
      obtain ⟨w, ⟨hwU, hwball⟩, hwA, hwne⟩ := haccA _ hU'
      exact ⟨w, hwU, ⟨hwball, hwA⟩, hwne⟩
    exact Complex.eqOn_of_eq_conj_of_accPt (convex_ball z₀ r₁).isPreconnected
      (Metric.mem_ball_self hr₁_pos) hacc (hS_an.mono hsub_ball) hinv_an
      (fun z ⟨hzb, hzA⟩ ↦ hS_conj z ⟨hsub_ball hzb, hP₀_locus ▸ hA_circle hzA⟩)
      (fun z ⟨hzb, hzA⟩ ↦ (Complex.eval_unitCirclePoly_schwarz (hne0_ball z hzb)).2.1
        (hA_circle hzA))
  set g : ℂ → ℂ := fun z ↦ conj (f (1 / conj z))
  have hQ₀_ball : ∀ z ∈ Metric.ball z₀ r₁, MvPolynomial.eval ![f z, g z] Q₀ = 0 := by
    intro z hz
    have h1 := (hQ₀_rel z (hsub_ball hz)).2
    have hSz : S z = z⁻¹ := hS_eq_inv hz
    rw [hSz, map_inv₀, ← one_div] at h1
    exact h1
  set Ω : Set ℂ := {z : ℂ | AnalyticAt ℂ f z} ∩ {z : ℂ | z ≠ 0 ∧ AnalyticAt ℂ g z}
  have hΩ_compl_count : Ωᶜ.Countable := by
    rw [Set.compl_inter]
    exact hf_mer.countable_compl_analyticAt.union (countable_compl_analyticAt_conj_inv hf_mer)
  have hΩ_conn : IsConnected Ω := by
    have hrank : 1 < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
    simpa only [compl_compl] using hΩ_compl_count.isConnected_compl_of_one_lt_rank hrank
  have hz₀_gan : AnalyticAt ℂ g z₀ := by
    have han_comp := (hQ₀_rel z₀ (Metric.mem_ball_self hr_pos)).1
    refine han_comp.congr ?_
    filter_upwards [Metric.ball_mem_nhds z₀ hr₁_pos] with u hu
    change conj (f (conj (S u))) = conj (f (1 / conj u))
    rw [hS_eq_inv hu, map_inv₀, one_div]
  have hz₀_in_Ω : z₀ ∈ Ω :=
    ⟨hf_an_ball z₀ (Metric.mem_ball_self hr_pos), hne0_ball z₀ (Metric.mem_ball_self hr₁_pos),
      hz₀_gan⟩
  have hQ₀_an_Ω : AnalyticOnNhd ℂ (fun z ↦ MvPolynomial.eval ![f z, g z] Q₀) Ω :=
    fun z hz ↦ analyticAt_eval_biv hz.1 hz.2.2
  have hQ₀_ev0 : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval ![f z, g z] Q₀ = 0 := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr₁_pos] with z hz
    exact hQ₀_ball z hz
  have hQ₀_all : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ f z → AnalyticAt ℂ g z →
      MvPolynomial.eval ![f z, g z] Q₀ = 0 := fun z hz0 hfz hgz ↦
    hQ₀_an_Ω.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_conn.isPreconnected hz₀_in_Ω
      hQ₀_ev0 ⟨hfz, hz0, hgz⟩
  by_cases hord0 : 0 ≤ meromorphicOrderAt f 0
  · exact isRationalFunction_of_biv_relation_nonneg_order hf hord0 hQ₀_deg hQ₀_all
  · push Not at hord0
    exact isRationalFunction_of_biv_relation_neg_order hf hord0 hQ₀_irr hQ₀_deg hz₀_norm
      (hf_an_ball z₀ (Metric.mem_ball_self hr_pos)) hz₀_gan hQ₀_all

/-! ### Blaschke quotient part and combined theorem -/

/-- **Unit-circle Blaschke quotient theorem (Part 2)**: if a non-constant meromorphic function `f`
on `ℂ` maps a non-degenerate continuum `A ⊆ S¹` into `S¹`, then `f` is a quotient of two finite
Blaschke products. -/
theorem thm_circle_case_blaschke {f : ℂ → ℂ} (hf : IsNonConstantMeromorphic f)
    {A : Set ℂ} (hA : Complex.IsNonDegenerateContinuum A)
    (hA_circle : A ⊆ Complex.realPolyZeroLocus Complex.unitCirclePoly)
    (hfA : ∀ z ∈ A, AnalyticAt ℂ f z →
      f z ∈ Complex.realPolyZeroLocus Complex.unitCirclePoly) :
    Complex.IsQuotientOfFiniteBlaschkeProducts f := by
  have hrat : ValueDistribution.IsRationalFunction f :=
    thm_circle_case_rational hf hA hA_circle irreducible_unitCirclePoly hfA
  obtain ⟨r, hr_cod⟩ := (ValueDistribution.isRationalFunction_def f).mp hrat
  obtain ⟨hf_mer, _⟩ := (isNonConstantMeromorphic_iff f).mp hf
  have hinf_inter :
      {z : ℂ | ‖ValueDistribution.evalRatFunc RatFunc.X z‖ = 1 ∧
        ‖ValueDistribution.evalRatFunc r z‖ = 1}.Infinite := by
    have hdisagree_count : {z : ℂ | f z ≠ ValueDistribution.evalRatFunc r z}.Countable := by
      have hdisc : IsDiscrete {z : ℂ | f z ≠ ValueDistribution.evalRatFunc r z} := by
        rw [isDiscrete_iff_nhdsNE]
        intro z _
        rw [Filter.inf_principal_eq_bot]
        filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp hr_cod z] with w hw hne
        exact hne hw
      exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc
    have hbad_count : ({z : ℂ | AnalyticAt ℂ f z}ᶜ ∪
        {z : ℂ | f z ≠ ValueDistribution.evalRatFunc r z}).Countable :=
      hf_mer.countable_compl_analyticAt.union hdisagree_count
    have hgood_uncount : ¬ (A \ ({z : ℂ | AnalyticAt ℂ f z}ᶜ ∪
        {z : ℂ | f z ≠ ValueDistribution.evalRatFunc r z})).Countable := fun hc ↦
      hA.uncountable ((hc.union hbad_count).mono fun z hz ↦ by
        by_cases hb : z ∈ {z : ℂ | AnalyticAt ℂ f z}ᶜ ∪
            {z : ℂ | f z ≠ ValueDistribution.evalRatFunc r z}
        · exact Or.inr hb
        · exact Or.inl ⟨hz, hb⟩)
    have hgood_inf : (A \ ({z : ℂ | AnalyticAt ℂ f z}ᶜ ∪
        {z : ℂ | f z ≠ ValueDistribution.evalRatFunc r z})).Infinite :=
      fun hfin ↦ hgood_uncount hfin.countable
    refine hgood_inf.mono fun z hz ↦ ?_
    have hzA : z ∈ A := hz.1
    have hnot : z ∉ {z : ℂ | AnalyticAt ℂ f z}ᶜ ∧
        z ∉ {z : ℂ | f z ≠ ValueDistribution.evalRatFunc r z} := not_or.mp hz.2
    have han : AnalyticAt ℂ f z := not_not.mp hnot.1
    have hfeq : f z = ValueDistribution.evalRatFunc r z := not_not.mp hnot.2
    refine ⟨?_, ?_⟩
    · rw [ValueDistribution.evalRatFunc_X]
      exact Complex.mem_realPolyZeroLocus_unitCirclePoly.mp (hA_circle hzA)
    · rw [← hfeq]
      exact Complex.mem_realPolyZeroLocus_unitCirclePoly.mp (hfA z hzA han)
  rcases lemma_pakovich_shparlinski RatFunc.X r with hfin_card | ⟨b₁, b₂, q, hb₁, hb₂, hX_eq, hr_eq⟩
  · exfalso
    have htop : {z : ℂ | ‖ValueDistribution.evalRatFunc RatFunc.X z‖ = 1 ∧
        ‖ValueDistribution.evalRatFunc r z‖ = 1}.encard = ⊤ := hinf_inter.encard_eq
    rw [htop] at hfin_card
    exact absurd hfin_card (not_le_of_gt (WithTop.coe_lt_top _))
  · have hq_deg1 : RatFunc.ratDegree q = 1 :=
      (RatFunc.ratDegree_eq_one_of_ratComp_eq_X hX_eq.symm).2
    have hq_unit_inf : {z : ℂ | ‖z‖ = 1 ∧ ‖ValueDistribution.evalRatFunc q z‖ = 1}.Infinite := by
      have hq_adjoin : IntermediateField.adjoin ℂ ({q} : Set (RatFunc ℂ)) = ⊤ :=
        IntermediateField.finrank_eq_one_iff_eq_top.mp
          (by rw [← RatFunc.ratDegree_eq_finrank (by omega), hq_deg1])
      obtain ⟨a, b, c, d, hdet, hq_mob⟩ := RatFunc.exists_mobiusOf_eq_of_adjoin_eq_top hq_adjoin
      set q_inv : RatFunc ℂ := RatFunc.mobiusOf d (-b) (-c) a
      have hq_inv_right : RatFunc.ratComp q q_inv = RatFunc.X := by
        rw [← hq_mob]; exact RatFunc.ratComp_mobiusOf_inv_right hdet
      have hb₁_eq_qinv : b₁ = q_inv := by
        have hq_inv_deg : RatFunc.ratDegree q_inv ≠ 0 := by
          have hdet' : d * a - (-b) * (-c) ≠ 0 := by
            have : d * a - (-b) * (-c) = a * d - b * c := by ring
            rwa [this]
          rw [RatFunc.ratDegree_mobiusOf hdet']; exact one_ne_zero
        calc b₁ = RatFunc.ratComp b₁ RatFunc.X := (RatFunc.ratComp_X_right b₁).symm
          _ = RatFunc.ratComp b₁ (RatFunc.ratComp q q_inv) := by rw [hq_inv_right]
          _ = RatFunc.ratComp (RatFunc.ratComp b₁ q) q_inv :=
              (RatFunc.ratComp_assoc b₁ q hq_inv_deg).symm
          _ = RatFunc.ratComp RatFunc.X q_inv := by rw [← hX_eq]
          _ = q_inv := RatFunc.ratComp_X q_inv
      set badInv : Set ℂ := {w : ℂ | ValueDistribution.evalRatFunc RatFunc.X w ≠
          ValueDistribution.evalRatFunc q (ValueDistribution.evalRatFunc b₁ w)}
      have hbad_inv : badInv.Finite := by
        have h1 : ValueDistribution.evalRatFunc (RatFunc.ratComp q b₁) =ᶠ[Filter.cofinite]
            fun w ↦ ValueDistribution.evalRatFunc q (ValueDistribution.evalRatFunc b₁ w) :=
          Complex.evalRatFunc_ratComp_eventuallyEq_cofinite q b₁
        have hq_b₁ : RatFunc.ratComp q b₁ = RatFunc.X := by rw [hb₁_eq_qinv, hq_inv_right]
        rw [hq_b₁] at h1
        exact h1
      have hS1_inf : (Metric.sphere (0 : ℂ) 1).Infinite := by
        refine Set.infinite_of_injective_forall_mem
          (f := fun n : ℕ ↦ ((n : ℂ) - Complex.I) / ((n : ℂ) + Complex.I)) ?_ ?_
        · intro m n h
          have hm : (m : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
            have := congrArg Complex.im h0; simp at this
          have hn : (n : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
            have := congrArg Complex.im h0; simp at this
          rw [div_eq_div_iff hm hn] at h
          have hdiff : (2 * Complex.I) * ((m : ℂ) - (n : ℂ)) = 0 := by linear_combination h
          exact Nat.cast_injective (sub_eq_zero.mp
            ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)))
        · intro n
          have hn : (n : ℂ) - Complex.I ≠ 0 := fun h0 ↦ by
            have := congrArg Complex.im h0; simp at this
          have hconj : conj ((n : ℂ) - Complex.I) = (n : ℂ) + Complex.I := by
            simp [sub_eq_add_neg]
          rw [mem_sphere_zero_iff_norm, norm_div, ← hconj, Complex.norm_conj,
            div_self (norm_ne_zero_iff.mpr hn)]
      have hgood_w : (Metric.sphere (0 : ℂ) 1 \ badInv).Infinite := hS1_inf.sdiff hbad_inv
      have hinj_b₁ : Set.InjOn (ValueDistribution.evalRatFunc b₁)
          (Metric.sphere (0 : ℂ) 1 \ badInv) := by
        intro w₁ hw₁ w₂ hw₂ heq
        have h1 : w₁ = ValueDistribution.evalRatFunc q (ValueDistribution.evalRatFunc b₁ w₁) := by
          have := not_not.mp hw₁.2; simpa [ValueDistribution.evalRatFunc_X] using this
        have h2 : w₂ = ValueDistribution.evalRatFunc q (ValueDistribution.evalRatFunc b₁ w₂) := by
          have := not_not.mp hw₂.2; simpa [ValueDistribution.evalRatFunc_X] using this
        rw [h1, h2, heq]
      refine (hgood_w.image hinj_b₁).mono ?_
      rintro z ⟨w, ⟨hw1, hwnot⟩, rfl⟩
      have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw1
      have hqw : ValueDistribution.evalRatFunc q (ValueDistribution.evalRatFunc b₁ w) = w := by
        have := not_not.mp hwnot; simpa [ValueDistribution.evalRatFunc_X] using this.symm
      exact ⟨(Complex.norm_evalRatFunc_eq_one_of_isBlaschkeQuotientRatFunc hb₁ hw_norm).2,
        by rw [hqw, hw_norm]⟩
    have hr_bl : Complex.IsBlaschkeQuotientRatFunc r := by
      rw [hr_eq]
      exact Complex.isBlaschkeQuotientRatFunc_comp_of_unitCircle_mobius hb₂ hq_unit_inf
    obtain ⟨u, Z, W, hZ, hW, hr_eq_bl⟩ := (Complex.isBlaschkeQuotientRatFunc_iff).mp hr_bl
    exact (Complex.isQuotientOfFiniteBlaschkeProducts_iff).mpr
      ⟨u, Z, W, hZ, hW, hr_cod.trans hr_eq_bl⟩

/-- **Unit-circle rationality and Blaschke quotient theorem**: combining both parts of the
unit-circle case, any non-constant meromorphic function mapping a non-degenerate continuum on `S¹`
into an irreducible planar real algebraic curve is rational, and when the target curve is `S¹` it
is a quotient of two finite Blaschke products. -/
theorem thm_circle_case {f : ℂ → ℂ} (hf : IsNonConstantMeromorphic f)
    {A : Set ℂ} (hA : Complex.IsNonDegenerateContinuum A)
    (hA_circle : A ⊆ Complex.realPolyZeroLocus Complex.unitCirclePoly)
    {P : MvPolynomial (Fin 2) ℝ} (hP : Irreducible P)
    (hfA : ∀ z ∈ A, AnalyticAt ℂ f z → f z ∈ Complex.realPolyZeroLocus P) :
    ValueDistribution.IsRationalFunction f ∧
      (Complex.realPolyZeroLocus P = Complex.realPolyZeroLocus Complex.unitCirclePoly →
        Complex.IsQuotientOfFiniteBlaschkeProducts f) :=
  ⟨thm_circle_case_rational hf hA hA_circle hP hfA, fun hEq ↦
    thm_circle_case_blaschke hf hA hA_circle (hEq ▸ hfA)⟩

/-! ### Non-vacuity witness on a nontrivial Blaschke quotient and unit-circle arc -/

/-- Intended-domain non-vacuity witness for `thm_circle_case`: the nontrivial quotient of degree-one
Blaschke factors `f(z) = blaschkeFactor (1/2) z / blaschkeFactor (1/3) z` and the closed quarter
arc `A = (fun t : ℝ ↦ exp (t * I)) '' [0, π / 2] ⊆ S¹` satisfy all hypotheses of `thm_circle_case`
with target curve `P = Complex.unitCirclePoly`. -/
theorem thm_circle_case_witness :
    let f : ℂ → ℂ := fun z ↦ Complex.blaschkeFactor (1 / 2 : ℂ) z /
      Complex.blaschkeFactor (1 / 3 : ℂ) z
    let A : Set ℂ :=
      (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) '' Set.Icc (0 : ℝ) (Real.pi / 2)
    IsNonConstantMeromorphic f ∧
      Complex.IsNonDegenerateContinuum A ∧
      A ⊆ Complex.realPolyZeroLocus Complex.unitCirclePoly ∧
      Irreducible Complex.unitCirclePoly ∧
      (∀ z ∈ A, AnalyticAt ℂ f z → f z ∈ Complex.realPolyZeroLocus Complex.unitCirclePoly) ∧
      ValueDistribution.IsRationalFunction f ∧
      Complex.IsQuotientOfFiniteBlaschkeProducts f := by
  intro f A
  have h12 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h13 : ‖(1 / 3 : ℂ)‖ < 1 := by norm_num
  have hconj2 : conj (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  have hconj3 : conj (1 / 3 : ℂ) = 1 / 3 := by
    rw [map_div₀, map_one, map_ofNat]
  have hf_mer : Meromorphic f := fun z ↦ by
    have h1 : MeromorphicAt (Complex.blaschkeFactor (1 / 2 : ℂ)) z := by
      have hfun : Complex.blaschkeFactor (1 / 2 : ℂ) =
          fun w ↦ (w - 1 / 2) / (1 - conj (1 / 2 : ℂ) * w) := funext (Complex.blaschkeFactor_def _)
      rw [hfun]
      exact (analyticAt_id.sub analyticAt_const).meromorphicAt.div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).meromorphicAt
    have h2 : MeromorphicAt (Complex.blaschkeFactor (1 / 3 : ℂ)) z := by
      have hfun : Complex.blaschkeFactor (1 / 3 : ℂ) =
          fun w ↦ (w - 1 / 3) / (1 - conj (1 / 3 : ℂ) * w) := funext (Complex.blaschkeFactor_def _)
      rw [hfun]
      exact (analyticAt_id.sub analyticAt_const).meromorphicAt.div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).meromorphicAt
    exact h1.div h2
  have hf_nc : IsNonConstantMeromorphic f := by
    rw [isNonConstantMeromorphic_iff]
    refine ⟨hf_mer, 0, 1 / 2, ?_, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (Complex.blaschkeFactor (1 / 2 : ℂ)) 0 :=
        Complex.analyticOnNhd_blaschkeFactor (1 / 2 : ℂ) 0 (by simp)
      have h2 : AnalyticAt ℂ (Complex.blaschkeFactor (1 / 3 : ℂ)) 0 :=
        Complex.analyticOnNhd_blaschkeFactor (1 / 3 : ℂ) 0 (by simp)
      exact h1.div h2 (by simp [Complex.blaschkeFactor_apply_zero])
    · have h1 : AnalyticAt ℂ (Complex.blaschkeFactor (1 / 2 : ℂ)) (1 / 2) :=
        Complex.analyticOnNhd_blaschkeFactor (1 / 2 : ℂ) (1 / 2) (by
          change conj (1 / 2 : ℂ) * (1 / 2 : ℂ) ≠ 1
          rw [hconj2]; norm_num)
      have h2 : AnalyticAt ℂ (Complex.blaschkeFactor (1 / 3 : ℂ)) (1 / 2) :=
        Complex.analyticOnNhd_blaschkeFactor (1 / 3 : ℂ) (1 / 2) (by
          change conj (1 / 3 : ℂ) * (1 / 2 : ℂ) ≠ 1
          rw [hconj3]; norm_num)
      exact h1.div h2 (by
        rw [Complex.blaschkeFactor_def, hconj3]
        norm_num)
    · simp only [f, Complex.blaschkeFactor_apply_zero, Complex.blaschkeFactor_self, zero_div]
      norm_num
  have hA_cont : Complex.IsNonDegenerateContinuum A := by
    rw [Complex.isNonDegenerateContinuum_def]
    have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
    have hcont : Continuous (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) := by fun_prop
    refine ⟨isCompact_Icc.image hcont,
      (isConnected_Icc hpi).image _ hcont.continuousOn,
      ⟨1, ⟨0, ⟨le_rfl, hpi⟩, by simp⟩,
        Complex.I, ⟨Real.pi / 2, ⟨hpi, le_rfl⟩, by
          push_cast; exact Complex.exp_pi_div_two_mul_I⟩, ?_⟩⟩
    intro h1
    have him := congrArg Complex.im h1
    simp at him
  have hA_circle : A ⊆ Complex.realPolyZeroLocus Complex.unitCirclePoly := by
    rintro _ ⟨t, _, rfl⟩
    rw [Complex.mem_realPolyZeroLocus_unitCirclePoly]
    exact Complex.norm_exp_ofReal_mul_I t
  have hfA : ∀ z ∈ A, AnalyticAt ℂ f z →
      f z ∈ Complex.realPolyZeroLocus Complex.unitCirclePoly := by
    intro z hz _
    have hz1 : z ∈ Metric.sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.mpr (Complex.mem_realPolyZeroLocus_unitCirclePoly.mp (hA_circle hz))
    rw [Complex.mem_realPolyZeroLocus_unitCirclePoly]
    change ‖Complex.blaschkeFactor (1 / 2 : ℂ) z / Complex.blaschkeFactor (1 / 3 : ℂ) z‖ = 1
    rw [norm_div, Complex.norm_blaschkeFactor_eq_one h12 hz1,
      Complex.norm_blaschkeFactor_eq_one h13 hz1, div_one]
  have hres := thm_circle_case hf_nc hA_cont hA_circle irreducible_unitCirclePoly hfA
  exact ⟨hf_nc, hA_cont, hA_circle, irreducible_unitCirclePoly, hfA, hres.1, hres.2 rfl⟩

end Papers.arxiv_2204_06753
