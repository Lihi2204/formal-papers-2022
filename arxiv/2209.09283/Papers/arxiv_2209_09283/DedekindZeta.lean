module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malik Amir, Yang-Hui He, Kyu-Hwan Lee,
   Thomas Oliver, Eldar Sultanow, "Machine Learning Class Numbers of Real Quadratic Fields",
   arXiv:2209.09283v1 (v1), https://arxiv.org/abs/2209.09283, DOI:
   https://doi.org/10.1142/S2810939223500016. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticOrder.RealClassNumber
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.QuadraticSubfield
public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.Quadratic
public import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
public import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Quadratic.Radicand

/-!
# Dedekind zeta functions, analytic class number formula, and Dirichlet coefficients

This module formalizes the Dedekind zeta function background, the analytic class number formula of
Section 1 (`\eqref{eq.ACNF}`), Section 2.1 (`\label{s:DZF}`), the prime-determination property of
Section 4.1 (line 723), and the composite-index coefficient formulas of Section 3.2 (`\label{s:ci}`)
of Amir, He, Lee, Oliver, and Sultanow, *Machine learning class numbers of real quadratic fields*
(`arXiv:2209.09283v1`).

## Main declarations

* `Papers.«arxiv-2209.09283».quadDisc`: discriminant `D` of `ℚ(√d)` (`\eqref{eq.QuadDisc}`).
* `Papers.«arxiv-2209.09283».QuadField`: canonical quadratic field model `ℚ(√d)`.
* `Papers.«arxiv-2209.09283».classNumberQuad`, `Papers.«arxiv-2209.09283».regulatorQuad`:
  class number `h_d` and regulator `R_d` of `ℚ(√d)`.
* `Papers.«arxiv-2209.09283».classNumberQuad_eq_one_iff_uniqueFactorizationMonoid`:
  `h_d = 1` iff `𝓞(K_d)` is a unique factorization domain (Section 1, line 173).
* `Papers.«arxiv-2209.09283».dedekindZeta_residue_quadField_eq`,
  `Papers.«arxiv-2209.09283».tendsto_sub_one_mul_dedekindZeta_quadField`,
  `Papers.«arxiv-2209.09283».LFunction_quadField_one_eq`:
  the analytic class number formula `\lim_{s → 1⁺} (s - 1) ζ_d(s) = 2 R_d h_d / √D = L(1, χ_D)`
  (`\eqref{eq.ACNF}`).
* `Papers.«arxiv-2209.09283».dedekindZeta_eulerProduct` (`\eqref{eq.DedZet}`),
  `Papers.«arxiv-2209.09283».dedekindZeta_quadField_eq_riemannZeta_mul_LFunction`
  (`\eqref{eq.zetafactorization}`).
* `Papers.«arxiv-2209.09283».zetaCoeffQuad`,
  `Papers.«arxiv-2209.09283».dedekindZetaCoeff_quadField_eq`:
  the `n`-th Dirichlet coefficient `a_n = ∑_{m ∣ n} χ_D(m)` of `ζ_d(s)` (`\eqref{eq.an}`).
* `Papers.«arxiv-2209.09283».zetaCoeffQuad_prime`,
  `Papers.«arxiv-2209.09283».zetaCoeffQuad_prime_eq_one_iff_dvd`,
  `Papers.«arxiv-2209.09283».zetaCoeffQuad_prime_eq_one_iff_mem_ramifiedPrimes`,
  `Papers.«arxiv-2209.09283».zetaCoeffQuad_prime_eq_two_iff_splits`,
  `Papers.«arxiv-2209.09283».zetaCoeffQuad_prime_eq_zero_iff_inert`:
  prime-index formulas (`\eqref{eq.ap}`, `\eqref{eq-div}`, Section 3.1 line 408).
* `Papers.«arxiv-2209.09283».zetaCoeffQuad_eq_of_forall_prime_dvd_eq`:
  prime-index coefficients determine all composite-index coefficients (Section 4.1, line 723).
* `Papers.«arxiv-2209.09283».zetaCoeffQuad_prime_sq` and
  `Papers.«arxiv-2209.09283».zetaCoeffQuad_prime_mul_prime`:
  composite-index formulas at `p²` and `p q` (`\eqref{eq.a9}`, `\eqref{eq.a6}`).

## Source correspondence

* `MLCN.tex`, Section 1 (line 173, `\eqref{eq.ACNF}`), Section 2.1
  (`\label{s:DZF}`, `\eqref{eq.DedZet}`, `\eqref{eq.QuadDisc}`, `\eqref{eq.zetafactorization}`,
  `\eqref{eq.an}`, `\eqref{eq.ap}`, `\eqref{eq-div}`), Section 3.1 (line 408), Section 3.2
  (`\label{s:ci}`, `\eqref{eq.a9}`, `\eqref{eq.a6}`), and Section 4.1 (line 723).

## Formalization notes

* In Section 3.2 right after `\eqref{eq.a9}` (line 492), the prose states that `a_{p^2} = 3` (resp.
  `1`) iff `p` is ramified (resp. unramified). Since `a_{p^2} = 1 + χ_D(p) + χ_D(p)²`, `a_{p^2} = 3`
  characterizes split primes (`χ_D(p) = 1`), whereas `a_{p^2} = 1` holds for both ramified
  (`χ_D(p) = 0`) and inert (`χ_D(p) = -1`) primes (`zetaCoeffQuad_prime_sq_eq_three_iff`,
  `zetaCoeffQuad_prime_sq_eq_one_iff`).
* In Section 3.2 (`\eqref{anrangerefined}`, line 483), `a_n` is bounded above by `Ω(n) + 1` rather
  than the divisor count `τ(n)`; the sharp general bound `0 ≤ a_n ≤ τ(n)` and the prime-power
  specialization `a_{p^k} ≤ Ω(p^k) + 1` are proved in `zetaCoeffQuad_le_card_divisors` and
  `zetaCoeffQuad_prime_pow_le`.
-/

public section

open Filter Ideal IsDedekindDomain Module NumberField Polynomial
open TauCeti.Multiquadratic
open scoped NumberField Real Topology

namespace Papers.arxiv_2209_09283

/-! ### Quadratic fields, discriminants, class numbers, and regulators (`\eqref{eq.QuadDisc}`) -/

/-- The discriminant `D` of the quadratic field `ℚ(√d)` for a square-free integer `d`:
`D = d` if `d ≡ 1 (mod 4)` and `D = 4d` if `d ≡ 2, 3 (mod 4)` (`\eqref{eq.QuadDisc}`). -/
@[expose] def quadDisc (d : ℤ) : ℤ :=
  fundamentalDiscriminant d

/-- Unfolding equation for `quadDisc` (`\eqref{eq.QuadDisc}`). -/
theorem quadDisc_def (d : ℤ) : quadDisc d = if d % 4 = 1 then d else 4 * d :=
  fundamentalDiscriminant_def d

/-- When `d ≡ 1 (mod 4)`, `quadDisc d = d`. -/
@[simp] theorem quadDisc_of_mod_four_eq_one {d : ℤ} (hd : d % 4 = 1) : quadDisc d = d :=
  fundamentalDiscriminant_of_mod_four_eq_one hd

/-- When `d ≢ 1 (mod 4)`, `quadDisc d = 4 * d`. -/
@[simp] theorem quadDisc_of_mod_four_ne_one {d : ℤ} (hd : d % 4 ≠ 1) : quadDisc d = 4 * d :=
  fundamentalDiscriminant_of_mod_four_ne_one hd

/-- For square-free `d`, `quadDisc d` is a fundamental discriminant. -/
theorem isFundamentalDiscr_quadDisc {d : ℤ} (hsf : Squarefree d) :
    Int.IsFundamentalDiscr (quadDisc d) :=
  isFundamentalDiscr_fundamentalDiscriminant hsf

/-- For `d > 0`, `quadDisc d > 0`. -/
theorem quadDisc_pos_of_pos {d : ℤ} (hd : 0 < d) : 0 < quadDisc d := by
  rw [quadDisc_def]
  split_ifs <;> omega

private lemma not_isSquare_of_squarefree_of_ne_one {d : ℤ} (hsf : Squarefree d) (hd1 : d ≠ 1) :
    ¬ IsSquare d :=
  Rat.isSquare_intCast_iff.not.mp (not_isSquare_intCast_of_squarefree_of_ne_one hsf hd1)

/-- Canonical model `K_d = ℚ(√d)` of a quadratic field. -/
abbrev QuadField (d : ℤ) : Type :=
  QuadraticAlgebra ℚ (d : ℚ) 0

/-- The field discriminant of `QuadField d` equals `quadDisc d`. -/
theorem discr_quadField {d : ℤ} (hsf : Squarefree d) [Fact (¬ IsSquare d)] :
    NumberField.discr (QuadField d) = quadDisc d :=
  discr_eq_fundamentalDiscriminant QuadraticAlgebra.minpoly_integralSqrt_omega
    QuadraticAlgebra.adjoin_integralSqrt_omega hsf

/-- `QuadField d` has degree `2` over `ℚ`. -/
theorem finrank_quadField (d : ℤ) :
    finrank ℚ (QuadField d) = 2 :=
  QuadraticAlgebra.finrank_eq_two _ _

/-- The class number `h_d` of `K_d = ℚ(√d)` for nonsquare `d` (totalized to `0` if `d` is a
square). -/
noncomputable def classNumberQuad (d : ℤ) : ℕ := by
  classical
  exact if h : ¬ IsSquare d then
    have : Fact (¬ IsSquare d) := ⟨h⟩
    NumberField.classNumber (QuadField d)
  else 0

/-- For nonsquare `d`, `classNumberQuad d` is `NumberField.classNumber (QuadField d)`. -/
theorem classNumberQuad_eq {d : ℤ} [h : Fact (¬ IsSquare d)] :
    classNumberQuad d = NumberField.classNumber (QuadField d) := by
  classical
  simp [classNumberQuad, h.out]

/-- When `d` is a square in `ℤ`, `classNumberQuad d = 0`. -/
theorem classNumberQuad_of_isSquare {d : ℤ} (h : IsSquare d) : classNumberQuad d = 0 := by
  classical
  simp [classNumberQuad, h]

/-- For square-free `d ≠ 1`, the class number `h_d` is positive. -/
theorem classNumberQuad_pos {d : ℤ} (hsf : Squarefree d) (hd1 : d ≠ 1) :
    0 < classNumberQuad d := by
  have : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_of_ne_one hsf hd1⟩
  rw [classNumberQuad_eq]
  exact NumberField.classNumber_pos (QuadField d)

/-- **Class number one and principal ideal domains (Section 1, line 173).** For nonsquare `d`,
`h_d = 1` iff the ring of integers `𝓞 (QuadField d)` is a principal ideal ring. -/
theorem classNumberQuad_eq_one_iff_isPrincipalIdealRing {d : ℤ} [Fact (¬ IsSquare d)] :
    classNumberQuad d = 1 ↔ IsPrincipalIdealRing (𝓞 (QuadField d)) := by
  rw [classNumberQuad_eq, NumberField.classNumber_eq_one_iff]

/-- **Class number one and unique factorization (Section 1, line 173).** For nonsquare `d`,
`h_d = 1` iff the ring of integers `𝓞 (QuadField d)` is a unique factorization domain. -/
theorem classNumberQuad_eq_one_iff_uniqueFactorizationMonoid {d : ℤ} [Fact (¬ IsSquare d)] :
    classNumberQuad d = 1 ↔ UniqueFactorizationMonoid (𝓞 (QuadField d)) := by
  rw [classNumberQuad_eq, NumberField.classNumber_eq_one_iff_uniqueFactorizationMonoid]

/-- Any quadratic field `K` generated by an algebraic integer `θ` with `minpoly ℤ θ = X² - d` has
class number equal to `classNumberQuad d`. -/
theorem classNumberQuad_eq_of_minpoly {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    classNumberQuad d = NumberField.classNumber K := by
  have hnsq : ¬ IsSquare d :=
    Rat.isSquare_intCast_iff.not.mp (NumberField.not_isSquare_radicand hmin)
  have : Fact (¬ IsSquare d) := ⟨hnsq⟩
  rw [classNumberQuad_eq]
  obtain ⟨e⟩ := NumberField.nonempty_algEquiv_quadraticAlgebra
    (NumberField.finrank_rat_eq_two hmin hgen) hmin
  exact (RingEquiv.classNumber_eq e.toRingEquiv).symm

/-- `classNumberQuad d` equals the class number of the embedded quadratic base
`candidateGenusFieldBase hd`. -/
theorem classNumberQuad_eq_candidateGenusFieldBase {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) :
    classNumberQuad d = NumberField.classNumber (candidateGenusFieldBase hd) := by
  have hnsq : ¬ IsSquare ((d : ℤ) : ℚ) :=
    not_isSquare_intCast_of_squarefree_of_ne_one hd hd1
  have : NumberField (candidateGenusFieldBase hd) :=
    NumberField.of_intermediateField (candidateGenusFieldBase hd)
  exact classNumberQuad_eq_of_minpoly (minpoly_candidateGenusFieldBaseGen hd hnsq)
    (adjoin_candidateGenusFieldBaseGen_eq_top hd)

/-! ### Regulator and analytic class number formula (`\eqref{eq.ACNF}`) -/

private lemma LFunction_fundamentalDiscriminantChar_congr {D₁ D₂ : ℤ} (h : D₁ = D₂)
    (h₁ : Int.IsFundamentalDiscr D₁) (h₂ : Int.IsFundamentalDiscr D₂)
    [NeZero D₁.natAbs] [NeZero D₂.natAbs] (s : ℂ) :
    DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar D₁ h₁).ringHomComp (Int.castRingHom ℂ)) s =
      DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar D₂ h₂).ringHomComp (Int.castRingHom ℂ)) s := by
  subst h
  rfl

/-- The regulator `R_d` of `K_d = ℚ(√d)` for nonsquare `d` (totalized to `0` if `d` is a
square). -/
noncomputable def regulatorQuad (d : ℤ) : ℝ := by
  classical
  exact if h : ¬ IsSquare d then
    have : Fact (¬ IsSquare d) := ⟨h⟩
    NumberField.Units.regulator (QuadField d)
  else 0

/-- For nonsquare `d`, `regulatorQuad d` is `NumberField.Units.regulator (QuadField d)`. -/
theorem regulatorQuad_eq {d : ℤ} [h : Fact (¬ IsSquare d)] :
    regulatorQuad d = NumberField.Units.regulator (QuadField d) := by
  classical
  simp [regulatorQuad, h.out]

/-- For square-free `d ≠ 1`, the regulator `R_d` is strictly positive. -/
theorem regulatorQuad_pos {d : ℤ} (hsf : Squarefree d) (hd1 : d ≠ 1) :
    0 < regulatorQuad d := by
  have : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_of_ne_one hsf hd1⟩
  rw [regulatorQuad_eq]
  exact NumberField.Units.regulator_pos (QuadField d)

/-- **Residue of `ζ_d(s)` at `s = 1` (`\eqref{eq.ACNF}`).** For a real quadratic field (`d > 1`
square-free), the residue of `ζ_d(s)` at `s = 1` equals `2 R_d h_d / √D`. -/
theorem dedekindZeta_residue_quadField_eq {d : ℤ} (hsf : Squarefree d) (hd : 1 < d)
    [Fact (¬ IsSquare d)] :
    NumberField.dedekindZeta_residue (QuadField d) =
      2 * regulatorQuad d * (classNumberQuad d : ℝ) / Real.sqrt (quadDisc d : ℝ) := by
  have hD : NumberField.discr (QuadField d) = quadDisc d := discr_quadField hsf
  have hposD : 0 < NumberField.discr (QuadField d) := by
    rw [hD]
    exact quadDisc_pos_of_pos (by omega)
  have hres := TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one
    (finrank_quadField d)
  have hcnf := TauCeti.NumberField.real_quadratic_classNumber_formula
    (finrank_quadField d) hposD
  rw [← hres] at hcnf
  have hsqrt : 0 < Real.sqrt (quadDisc d : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast quadDisc_pos_of_pos (by omega))
  have hreal : 2 * (NumberField.classNumber (QuadField d) : ℝ) *
      NumberField.Units.regulator (QuadField d) =
      Real.sqrt (quadDisc d : ℝ) * NumberField.dedekindZeta_residue (QuadField d) := by
    rw [hD] at hcnf
    exact_mod_cast hcnf
  rw [regulatorQuad_eq, classNumberQuad_eq, eq_div_iff hsqrt.ne']
  linarith

/-- **Analytic class number formula for real quadratic fields (`\eqref{eq.ACNF}`).** For square-free
`d > 1`, `\lim_{s → 1⁺} (s - 1) ζ_d(s) = 2 R_d h_d / √D`. -/
theorem tendsto_sub_one_mul_dedekindZeta_quadField {d : ℤ} (hsf : Squarefree d) (hd : 1 < d)
    [Fact (¬ IsSquare d)] :
    Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * NumberField.dedekindZeta (QuadField d) s) (𝓝[>] 1)
      (𝓝 ((2 * regulatorQuad d * (classNumberQuad d : ℝ) / Real.sqrt (quadDisc d : ℝ) : ℝ) :
        ℂ)) := by
  rw [← dedekindZeta_residue_quadField_eq hsf hd]
  exact NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT (QuadField d)

/-- **`L(1, χ_D)` form of the analytic class number formula (`\eqref{eq.ACNF}`).** For square-free
`d > 1`, `L(1, χ_D) = 2 R_d h_d / √D`. -/
theorem LFunction_quadField_one_eq {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    have : NeZero (quadDisc d).natAbs :=
      ⟨Int.natAbs_ne_zero.mpr (isFundamentalDiscr_quadDisc hsf).ne_zero⟩
    DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar (quadDisc d) (isFundamentalDiscr_quadDisc hsf)).ringHomComp
          (Int.castRingHom ℂ)) 1 =
      ((2 * regulatorQuad d * (classNumberQuad d : ℝ) / Real.sqrt (quadDisc d : ℝ) : ℝ) : ℂ) := by
  have : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_of_ne_one hsf (by omega)⟩
  have : NeZero (quadDisc d).natAbs :=
    ⟨Int.natAbs_ne_zero.mpr (isFundamentalDiscr_quadDisc hsf).ne_zero⟩
  rw [← dedekindZeta_residue_quadField_eq hsf hd,
    TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one (finrank_quadField d)]
  exact LFunction_fundamentalDiscriminantChar_congr (discr_quadField hsf).symm _ _ 1

/-! ### Dedekind zeta Euler product, factorization, and coefficients -/

/-- **Euler product of the Dedekind zeta function (`\eqref{eq.DedZet}`).** For any number field `K`
and `Re s > 1`, `ζ_K(s) = ∏_{𝔭} (1 - N(𝔭)^{-s})⁻¹` over nonzero prime ideals `𝔭` of `𝓞 K`. -/
theorem dedekindZeta_eulerProduct (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P : HeightOneSpectrum (𝓞 K) ↦ (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹)
      (NumberField.dedekindZeta K s) :=
  TauCeti.dedekindZeta_eulerProduct_hasProd hs

/-- The `n`-th Dirichlet coefficient `a_n = ∑_{m ∣ n} χ_D(m)` of the Dedekind zeta function
`ζ_d(s)` (`\eqref{eq.an}`). -/
@[expose] def zetaCoeffQuad (d : ℤ) (n : ℕ) : ℤ :=
  ∑ m ∈ n.divisors, TauCeti.kroneckerSym (quadDisc d) m

/-- Unfolding equation for `zetaCoeffQuad` (`\eqref{eq.an}`). -/
theorem zetaCoeffQuad_def (d : ℤ) (n : ℕ) :
    zetaCoeffQuad d n = ∑ m ∈ n.divisors, TauCeti.kroneckerSym (quadDisc d) m :=
  rfl

/-- **Factorization of the Dedekind zeta function (`\eqref{eq.zetafactorization}`).** For
square-free `d ≠ 1` and `Re s > 1`, `ζ_d(s) = ζ(s) L(s, χ_D)`. -/
theorem dedekindZeta_quadField_eq_riemannZeta_mul_LFunction {d : ℤ} (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] {s : ℂ} (hs : 1 < s.re) :
    have : NeZero (quadDisc d).natAbs :=
      ⟨Int.natAbs_ne_zero.mpr (isFundamentalDiscr_quadDisc hsf).ne_zero⟩
    NumberField.dedekindZeta (QuadField d) s =
      riemannZeta s * DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar (quadDisc d) (isFundamentalDiscr_quadDisc hsf)).ringHomComp
          (Int.castRingHom ℂ)) s := by
  have : NeZero (quadDisc d).natAbs :=
    ⟨Int.natAbs_ne_zero.mpr (isFundamentalDiscr_quadDisc hsf).ne_zero⟩
  rw [TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction
    (finrank_quadField d) hs]
  congr 1
  exact LFunction_fundamentalDiscriminantChar_congr (discr_quadField hsf) _ _ s

/-- **Agreement with `TauCeti.dedekindZetaCoeff` (`\eqref{eq.an}`).** For square-free `d ≠ 1` and
`n ≥ 1`, `zetaCoeffQuad d n` equals the number of integral ideals of `𝓞 (QuadField d)` of norm
`n`. -/
theorem dedekindZetaCoeff_quadField_eq {d : ℤ} (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] {n : ℕ} (hn : n ≠ 0) :
    (TauCeti.dedekindZetaCoeff (QuadField d) n : ℤ) = zetaCoeffQuad d n := by
  rw [TauCeti.NumberField.dedekindZetaCoeff_eq_sum_divisors (finrank_quadField d) hn,
    zetaCoeffQuad_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Int.cast_natCast m, fundamentalDiscriminantChar_intCast, discr_quadField hsf]

/-- For square-free `d ≠ 1` and `n ≥ 1`, `zetaCoeffQuad d n ≥ 0`. -/
theorem zetaCoeffQuad_nonneg {d : ℤ} (hsf : Squarefree d) (hd1 : d ≠ 1) {n : ℕ} (hn : n ≠ 0) :
    0 ≤ zetaCoeffQuad d n := by
  have : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_of_ne_one hsf hd1⟩
  rw [← dedekindZetaCoeff_quadField_eq hsf hn]
  exact Nat.cast_nonneg _

/-- For every `d` and `n`, `zetaCoeffQuad d n` is at most the number of divisors `τ(n)` of `n`. -/
theorem zetaCoeffQuad_le_card_divisors (d : ℤ) (n : ℕ) :
    zetaCoeffQuad d n ≤ (n.divisors.card : ℤ) := by
  rw [zetaCoeffQuad_def]
  calc ∑ m ∈ n.divisors, TauCeti.kroneckerSym (quadDisc d) m
      ≤ ∑ _m ∈ n.divisors, (1 : ℤ) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rcases TauCeti.kroneckerSym_trichotomy (quadDisc d) m with h | h | h <;> omega
    _ = (n.divisors.card : ℤ) := by simp

/-- At `n = 1`, `a_1 = 1`. -/
@[simp] theorem zetaCoeffQuad_one (d : ℤ) : zetaCoeffQuad d 1 = 1 := by
  simp [zetaCoeffQuad_def]

/-- `zetaCoeffQuad d` is multiplicative on coprime arguments: if `m.Coprime n`, then
`a_{m n} = a_m a_n`. -/
theorem zetaCoeffQuad_mul_of_coprime (d : ℤ) {m n : ℕ} (hcop : m.Coprime n) :
    zetaCoeffQuad d (m * n) = zetaCoeffQuad d m * zetaCoeffQuad d n := by
  have hD : quadDisc d ≠ -1 := by
    rw [quadDisc_def]
    split_ifs <;> omega
  rw [zetaCoeffQuad_def, zetaCoeffQuad_def, zetaCoeffQuad_def,
    Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun x ↦ x.1 * x.2) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_product, Nat.mem_divisors] at hx ⊢
    exact ⟨mul_dvd_mul hx.1.1 hx.2.1, mul_ne_zero hx.1.2 hx.2.2⟩
  · intro x hx y hy hxy
    dsimp only at hxy
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hx hy
    have h1 : x.1 = y.1 := Nat.dvd_antisymm
      (((hcop.coprime_dvd_left hx.1.1).coprime_dvd_right hy.2.1).dvd_of_dvd_mul_right
        ⟨x.2, hxy.symm⟩)
      (((hcop.coprime_dvd_left hy.1.1).coprime_dvd_right hx.2.1).dvd_of_dvd_mul_right
        ⟨y.2, hxy⟩)
    refine Prod.ext h1 ?_
    rw [← h1] at hxy
    exact mul_left_cancel₀ (ne_zero_of_dvd_ne_zero hx.1.2 hx.1.1) hxy
  · intro z hz
    obtain ⟨hz_dvd, hz_ne⟩ := Nat.mem_divisors.mp hz
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hz_dvd
    exact ⟨(a, b), Finset.mk_mem_product
      (Nat.mem_divisors.mpr ⟨ha, fun h0 ↦ by simp [h0] at hz_ne⟩)
      (Nat.mem_divisors.mpr ⟨hb, fun h0 ↦ by simp [h0] at hz_ne⟩), rfl⟩
  · intro x _
    rw [Nat.cast_mul, TauCeti.kroneckerSym_mul_right_of_ne_neg_one hD]

/-! ### Prime-index formulas and ramification/splitting laws (`\eqref{eq.ap}`, `\eqref{eq-div}`) -/

/-- **Prime-index coefficient formula (`\eqref{eq.ap}`).** For any prime `p`,
`a_p = 1 + χ_D(p)`. -/
theorem zetaCoeffQuad_prime (d : ℤ) {p : ℕ} (hp : p.Prime) :
    zetaCoeffQuad d p = 1 + TauCeti.kroneckerSym (quadDisc d) p := by
  rw [zetaCoeffQuad_def, hp.divisors, Finset.sum_pair hp.one_lt.ne,
    Nat.cast_one, TauCeti.kroneckerSym_one_right]

/-- For any prime `p`, `a_p ∈ {0, 1, 2}` (Section 2.1, line 267). -/
theorem zetaCoeffQuad_prime_mem (d : ℤ) {p : ℕ} (hp : p.Prime) :
    zetaCoeffQuad d p ∈ ({0, 1, 2} : Finset ℤ) := by
  rw [zetaCoeffQuad_prime d hp]
  rcases TauCeti.kroneckerSym_trichotomy (quadDisc d) p with h | h | h <;> simp [h]

/-- **`a_p = 1 ↔ p ∣ D` (`\eqref{eq-div}`).** A prime `p` has `a_p = 1` iff `p` divides `D`. -/
theorem zetaCoeffQuad_prime_eq_one_iff_dvd (d : ℤ) {p : ℕ} (hp : p.Prime) :
    zetaCoeffQuad d p = 1 ↔ (p : ℤ) ∣ quadDisc d := by
  rw [zetaCoeffQuad_prime d hp, add_eq_left, TauCeti.kroneckerSym_eq_zero_iff,
    Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Nat.gcd_comm]
  change ¬ p.Coprime (quadDisc d).natAbs ↔ (p : ℤ) ∣ quadDisc d
  rw [hp.coprime_iff_not_dvd, not_not, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]

/-- **`a_p = 1 ↔ p` is ramified in `K_d` (`\eqref{eq-div}`).** -/
theorem zetaCoeffQuad_prime_eq_one_iff_mem_ramifiedPrimes {d : ℤ} (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] {p : ℕ} (hp : p.Prime) :
    zetaCoeffQuad d p = 1 ↔ p ∈ NumberField.ramifiedPrimes (QuadField d) := by
  rw [zetaCoeffQuad_prime_eq_one_iff_dvd d hp,
    mem_ramifiedPrimes_iff_dvd_fundamentalDiscriminant QuadraticAlgebra.minpoly_integralSqrt_omega
      QuadraticAlgebra.adjoin_integralSqrt_omega hsf hp]
  rfl

/-- **`a_p = 2 ↔ p` splits in `K_d` (Section 3.1, line 408).** -/
theorem zetaCoeffQuad_prime_eq_two_iff_splits {d : ℤ} (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] {p : ℕ} (hp : p.Prime) :
    zetaCoeffQuad d p = 2 ↔
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (QuadField d))).ncard = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [zetaCoeffQuad_prime d hp,
    show (1 + TauCeti.kroneckerSym (quadDisc d) p = 2) ↔
      TauCeti.kroneckerSym (quadDisc d) p = 1 by omega]
  have h1 := fundamentalDiscriminantChar_discr_eq_one_iff (finrank_quadField d) p
  rw [← Int.cast_natCast p, fundamentalDiscriminantChar_intCast, discr_quadField hsf] at h1
  exact h1

/-- **`a_p = 0 ↔ p` is inert in `K_d` (Section 3.1, line 408).** -/
theorem zetaCoeffQuad_prime_eq_zero_iff_inert {d : ℤ} (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] {p : ℕ} (hp : p.Prime) :
    zetaCoeffQuad d p = 0 ↔
      p ∉ NumberField.ramifiedPrimes (QuadField d) ∧
        (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (QuadField d))).ncard = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [zetaCoeffQuad_prime d hp,
    show (1 + TauCeti.kroneckerSym (quadDisc d) p = 0) ↔
      TauCeti.kroneckerSym (quadDisc d) p = -1 by omega]
  have h1 := fundamentalDiscriminantChar_discr_eq_neg_one_iff (finrank_quadField d) p
  rw [← Int.cast_natCast p, fundamentalDiscriminantChar_intCast, discr_quadField hsf] at h1
  exact h1

/-! ### Prime-power formula and determination of all coefficients from primes (Section 4.1) -/

/-- Prime-power coefficient formula: for prime `p` and `k ∈ ℕ`,
`a_{p^k} = ∑_{i = 0}^k χ_D(p)^i`. -/
theorem zetaCoeffQuad_prime_pow (d : ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    zetaCoeffQuad d (p ^ k) =
      ∑ i ∈ Finset.range (k + 1), TauCeti.kroneckerSym (quadDisc d) p ^ i := by
  rw [zetaCoeffQuad_def, Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [TauCeti.kroneckerSym_pow_right]

/-- **Recovery of composite coefficients from prime coefficients (Section 4.1, line 723).**
If `a_p(d₁) = a_p(d₂)` for every prime `p ∣ n` (`n ≠ 0`), then `a_n(d₁) = a_n(d₂)`. -/
theorem zetaCoeffQuad_eq_of_forall_prime_dvd_eq {d₁ d₂ : ℤ} {n : ℕ} (hn : n ≠ 0)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → zetaCoeffQuad d₁ p = zetaCoeffQuad d₂ p) :
    zetaCoeffQuad d₁ n = zetaCoeffQuad d₂ n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hn
  | one => simp
  | prime_pow p k hp _ =>
    have hχ : TauCeti.kroneckerSym (quadDisc d₁) p = TauCeti.kroneckerSym (quadDisc d₂) p := by
      have hp_eq := hprime p hp (dvd_pow_self p (by omega))
      rw [zetaCoeffQuad_prime d₁ hp, zetaCoeffQuad_prime d₂ hp] at hp_eq
      omega
    rw [zetaCoeffQuad_prime_pow d₁ hp k, zetaCoeffQuad_prime_pow d₂ hp k, hχ]
  | coprime a b ha hb hcop iha ihb =>
    rw [zetaCoeffQuad_mul_of_coprime d₁ hcop, zetaCoeffQuad_mul_of_coprime d₂ hcop,
      iha (by omega) fun p hp hpa ↦ hprime p hp (dvd_mul_of_dvd_left hpa b),
      ihb (by omega) fun p hp hpb ↦ hprime p hp (dvd_mul_of_dvd_right hpb a)]

/-! ### Composite-index formulas at `p²` and `p q` (`\eqref{eq.a9}`, `\eqref{eq.a6}`) -/

/-- **Prime-square coefficient formula (`\eqref{eq.a9}`).** For any prime `p`,
`a_{p^2} = 1 + χ_D(p) + χ_D(p)²`. -/
theorem zetaCoeffQuad_prime_sq (d : ℤ) {p : ℕ} (hp : p.Prime) :
    zetaCoeffQuad d (p ^ 2) =
      1 + TauCeti.kroneckerSym (quadDisc d) p + TauCeti.kroneckerSym (quadDisc d) p ^ 2 := by
  rw [zetaCoeffQuad_prime_pow d hp 2, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]

/-- For any prime `p`, `a_{p^2} ∈ {1, 3}` (`\eqref{eq.a9}`). -/
theorem zetaCoeffQuad_prime_sq_mem (d : ℤ) {p : ℕ} (hp : p.Prime) :
    zetaCoeffQuad d (p ^ 2) ∈ ({1, 3} : Finset ℤ) := by
  rw [zetaCoeffQuad_prime_sq d hp]
  rcases TauCeti.kroneckerSym_trichotomy (quadDisc d) p with h | h | h <;> simp [h]

/-- **`a_{p^2} = 3 ↔ χ_D(p) = 1` (i.e., `p` splits in `K_d`).** -/
theorem zetaCoeffQuad_prime_sq_eq_three_iff (d : ℤ) {p : ℕ} (hp : p.Prime) :
    zetaCoeffQuad d (p ^ 2) = 3 ↔ TauCeti.kroneckerSym (quadDisc d) p = 1 := by
  rw [zetaCoeffQuad_prime_sq d hp]
  rcases TauCeti.kroneckerSym_trichotomy (quadDisc d) p with h | h | h <;> simp [h]

/-- **`a_{p^2} = 1 ↔ χ_D(p) = 0 ∨ χ_D(p) = -1` (i.e., `p` is ramified or inert in `K_d`).** -/
theorem zetaCoeffQuad_prime_sq_eq_one_iff (d : ℤ) {p : ℕ} (hp : p.Prime) :
    zetaCoeffQuad d (p ^ 2) = 1 ↔
      TauCeti.kroneckerSym (quadDisc d) p = 0 ∨ TauCeti.kroneckerSym (quadDisc d) p = -1 := by
  rw [zetaCoeffQuad_prime_sq d hp]
  rcases TauCeti.kroneckerSym_trichotomy (quadDisc d) p with h | h | h <;> simp [h]

/-- **Distinct prime-product coefficient formula (`\eqref{eq.a6}`).** For distinct primes `p ≠ q`,
`a_{pq} = 1 + χ_D(p) + χ_D(q) + χ_D(p) χ_D(q)`. -/
theorem zetaCoeffQuad_prime_mul_prime (d : ℤ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    zetaCoeffQuad d (p * q) =
      1 + TauCeti.kroneckerSym (quadDisc d) p + TauCeti.kroneckerSym (quadDisc d) q +
        TauCeti.kroneckerSym (quadDisc d) p * TauCeti.kroneckerSym (quadDisc d) q := by
  have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr fun h ↦
    hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm
  rw [zetaCoeffQuad_mul_of_coprime d hcop, zetaCoeffQuad_prime d hp, zetaCoeffQuad_prime d hq]
  ring

/-- For distinct primes `p ≠ q`, `a_{pq} ∈ {0, 1, 2, 4}` (`\eqref{eq.a6}`). -/
theorem zetaCoeffQuad_prime_mul_prime_mem (d : ℤ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    zetaCoeffQuad d (p * q) ∈ ({0, 1, 2, 4} : Finset ℤ) := by
  rw [zetaCoeffQuad_prime_mul_prime d hp hq hpq]
  rcases TauCeti.kroneckerSym_trichotomy (quadDisc d) p with h1 | h1 | h1 <;>
    rcases TauCeti.kroneckerSym_trichotomy (quadDisc d) q with h2 | h2 | h2 <;>
    simp [h1, h2]

/-- **`a_{pq} = 0 ↔ p` or `q` is inert (`χ_D(p) = -1` or `χ_D(q) = -1`).** -/
theorem zetaCoeffQuad_prime_mul_prime_eq_zero_iff (d : ℤ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    zetaCoeffQuad d (p * q) = 0 ↔
      TauCeti.kroneckerSym (quadDisc d) p = -1 ∨ TauCeti.kroneckerSym (quadDisc d) q = -1 := by
  rw [zetaCoeffQuad_prime_mul_prime d hp hq hpq]
  rcases TauCeti.kroneckerSym_trichotomy (quadDisc d) p with h1 | h1 | h1 <;>
    rcases TauCeti.kroneckerSym_trichotomy (quadDisc d) q with h2 | h2 | h2 <;>
    simp [h1, h2]

/-- **`a_{pq} = 1 ↔ p` and `q` are both ramified (`χ_D(p) = 0` and `χ_D(q) = 0`).** -/
theorem zetaCoeffQuad_prime_mul_prime_eq_one_iff (d : ℤ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    zetaCoeffQuad d (p * q) = 1 ↔
      TauCeti.kroneckerSym (quadDisc d) p = 0 ∧ TauCeti.kroneckerSym (quadDisc d) q = 0 := by
  rw [zetaCoeffQuad_prime_mul_prime d hp hq hpq]
  rcases TauCeti.kroneckerSym_trichotomy (quadDisc d) p with h1 | h1 | h1 <;>
    rcases TauCeti.kroneckerSym_trichotomy (quadDisc d) q with h2 | h2 | h2 <;>
    simp [h1, h2]

/-- **`a_{pq} = 2 ↔` one of `p, q` is ramified and the other splits.** -/
theorem zetaCoeffQuad_prime_mul_prime_eq_two_iff (d : ℤ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    zetaCoeffQuad d (p * q) = 2 ↔
      (TauCeti.kroneckerSym (quadDisc d) p = 0 ∧ TauCeti.kroneckerSym (quadDisc d) q = 1) ∨
        (TauCeti.kroneckerSym (quadDisc d) p = 1 ∧ TauCeti.kroneckerSym (quadDisc d) q = 0) := by
  rw [zetaCoeffQuad_prime_mul_prime d hp hq hpq]
  rcases TauCeti.kroneckerSym_trichotomy (quadDisc d) p with h1 | h1 | h1 <;>
    rcases TauCeti.kroneckerSym_trichotomy (quadDisc d) q with h2 | h2 | h2 <;>
    simp [h1, h2]

/-- **`a_{pq} = 4 ↔ p` and `q` both split (`χ_D(p) = 1` and `χ_D(q) = 1`).** -/
theorem zetaCoeffQuad_prime_mul_prime_eq_four_iff (d : ℤ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    zetaCoeffQuad d (p * q) = 4 ↔
      TauCeti.kroneckerSym (quadDisc d) p = 1 ∧ TauCeti.kroneckerSym (quadDisc d) q = 1 := by
  rw [zetaCoeffQuad_prime_mul_prime d hp hq hpq]
  rcases TauCeti.kroneckerSym_trichotomy (quadDisc d) p with h1 | h1 | h1 <;>
    rcases TauCeti.kroneckerSym_trichotomy (quadDisc d) q with h2 | h2 | h2 <;>
    simp [h1, h2]

/-- At a prime power `p ^ k`, `a_{p^k} ≤ k + 1 = Ω(p^k) + 1`. -/
theorem zetaCoeffQuad_prime_pow_le (d : ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    zetaCoeffQuad d (p ^ k) ≤ (ArithmeticFunction.cardFactors (p ^ k) : ℤ) + 1 := by
  have h1 := zetaCoeffQuad_le_card_divisors d (p ^ k)
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range] at h1
  rw [ArithmeticFunction.cardFactors_apply_prime_pow hp]
  exact_mod_cast h1

end Papers.arxiv_2209_09283
