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

public import Papers.arxiv_2209_09283.DedekindZeta
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic

/-!
# Dirichlet-series expansions and meromorphic continuation of Dedekind zeta functions

This module completes the ideal-indexed Dirichlet-series expansion, the `a_n`-indexed
Dirichlet-series expansion, and the complex meromorphic continuation statements of Section 1
(`\eqref{eq.ACNF}`) and Section 2.1 (`\eqref{eq.DedZet}`, `\eqref{eq.zetafactorization}`, line 254)
of Amir, He, Lee, Oliver, and Sultanow, *Machine learning class numbers of real quadratic fields*
(`arXiv:2209.09283v1`), under standard Lean axioms.

## Main declarations

* `summable_dedekindZeta_ideals`, `hasSum_dedekindZeta_ideals`, `dedekindZeta_eq_tsum_ideals`:
  the ideal-indexed Dirichlet series `ζ_K(s) = ∑_{I ≠ 0} N(I)^{-s}` on `Re s > 1`
  (`\eqref{eq.DedZet}`).
* `dedekindZeta_quadField_eq_LSeries`, `lSeriesSummable_zetaCoeffQuad`,
  `lSeriesHasSum_zetaCoeffQuad`, `hasSum_zetaCoeffQuad_div_cpow`,
  `dedekindZeta_quadField_eq_tsum_zetaCoeffQuad`:
  the Dirichlet-series expansion `ζ_d(s) = ∑_{n = 1}^∞ a_n n^{-s}` on `Re s > 1`
  (Section 2.1, line 254).
* `dedekindZetaC_quadField_eq_riemannZeta_mul_LFunction`,
  `dedekindZetaC_quadField_eventuallyEq_riemannZeta_mul_LFunction`,
  `dedekindZetaC_quadField_eq_dedekindZeta`:
  meromorphically continued factorization `ζ_d(s) = ζ(s) L(s, χ_D)` on `ℂ \ {1}` and agreement
  with `NumberField.dedekindZeta` on `Re s > 1` (`\eqref{eq.zetafactorization}`).
* `tendsto_sub_one_mul_dedekindZetaC_quadField_residue`,
  `tendsto_sub_one_mul_dedekindZetaC_quadField`:
  complex punctured-neighborhood analytic class number formula
  `\lim_{s → 1} (s - 1) ζ_d(s) = 2 R_d h_d / √D` in `𝓝[≠] (1 : ℂ)` (`\eqref{eq.ACNF}`).

## Source correspondence

* `MLCN.tex`, Section 1 (`\eqref{eq.ACNF}`, lines 193–196) and
  Section 2.1 (`\eqref{eq.DedZet}`, `\eqref{eq.zetafactorization}`, lines 235–255).
-/

public section

open Filter Ideal NumberField TauCeti.Multiquadratic
open scoped nonZeroDivisors NumberField Real Topology

namespace Papers.arxiv_2209_09283

/-! ### Ideal-indexed Dirichlet-series expansion (`\eqref{eq.DedZet}`) -/

private lemma idealTerm_one_eq_absNorm_cpow_neg (K : Type*) [Field K] [NumberField K] (s : ℂ)
    (I : (Ideal (𝓞 K))⁰) :
    TauCeti.idealTerm K (1 : TauCeti.IdealArithmeticFunction K) s I =
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
  rw [TauCeti.idealTerm_def, Complex.cpow_neg]
  simp

/-- For any number field `K` and `s : ℂ` with `1 < s.re`, the ideal-norm series
`I ↦ N(I)^{-s}` over nonzero integral ideals of `𝓞 K` is summable. -/
theorem summable_dedekindZeta_ideals (K : Type*) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) :
    Summable (fun I : (Ideal (𝓞 K))⁰ ↦ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) :=
  ((TauCeti.summable_idealTerm_one_iff (K := K)).mpr hs).congr fun I ↦
    idealTerm_one_eq_absNorm_cpow_neg K s I

/-- For any number field `K` and `s : ℂ` with `1 < s.re`, the ideal-norm series
`∑_{I ≠ 0} N(I)^{-s}` converges to `NumberField.dedekindZeta K s`. -/
theorem hasSum_dedekindZeta_ideals (K : Type*) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) :
    HasSum (fun I : (Ideal (𝓞 K))⁰ ↦ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))
      (NumberField.dedekindZeta K s) := by
  have hsum : Summable (TauCeti.idealTerm K (1 : TauCeti.IdealArithmeticFunction K) s) :=
    (TauCeti.summable_idealTerm_one_iff (K := K)).mpr hs
  rw [TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K s, TauCeti.LSeries_normCoeff K hsum]
  exact hsum.hasSum.congr_fun fun I ↦ (idealTerm_one_eq_absNorm_cpow_neg K s I).symm

/-- For any number field `K` and `s : ℂ` with `1 < s.re`,
`ζ_K(s) = ∑_{I ≠ 0} N(I)^{-s}` over nonzero integral ideals of `𝓞 K`. -/
theorem dedekindZeta_eq_tsum_ideals (K : Type*) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) :
    NumberField.dedekindZeta K s =
      ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s) :=
  (hasSum_dedekindZeta_ideals K hs).tsum_eq.symm

/-! ### Coefficient Dirichlet-series expansion (`ζ_d(s) = ∑_{n = 1}^∞ a_n n^{-s}`) -/

/-- For square-free nonsquare `d` and `s : ℂ`, the Dedekind zeta function of `QuadField d` equals
the `L`-series of its Dirichlet coefficients `zetaCoeffQuad d` (convergent for `1 < s.re`). -/
theorem dedekindZeta_quadField_eq_LSeries {d : ℤ} (hsf : Squarefree d) [Fact (¬ IsSquare d)]
    (s : ℂ) :
    NumberField.dedekindZeta (QuadField d) s = LSeries (fun n ↦ (zetaCoeffQuad d n : ℂ)) s := by
  rw [TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff]
  exact LSeries_congr (fun {n} hn ↦ by exact_mod_cast dedekindZetaCoeff_quadField_eq hsf hn) s

/-- For square-free nonsquare `d` and `s : ℂ` with `1 < s.re`, the `L`-series attached to
`zetaCoeffQuad d` is summable at `s`. -/
theorem lSeriesSummable_zetaCoeffQuad {d : ℤ} (hsf : Squarefree d) [Fact (¬ IsSquare d)]
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (zetaCoeffQuad d n : ℂ)) s := by
  refine (LSeriesSummable_congr s fun {n} hn ↦ ?_).mp
    ((TauCeti.LSeriesSummable_dedekindZetaCoeff_iff (QuadField d)).mpr hs)
  exact_mod_cast dedekindZetaCoeff_quadField_eq hsf hn

/-- For square-free nonsquare `d` and `s : ℂ` with `1 < s.re`, `LSeriesHasSum` holds for
`zetaCoeffQuad d` with sum `NumberField.dedekindZeta (QuadField d) s`. -/
theorem lSeriesHasSum_zetaCoeffQuad {d : ℤ} (hsf : Squarefree d) [Fact (¬ IsSquare d)]
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ (zetaCoeffQuad d n : ℂ)) s
      (NumberField.dedekindZeta (QuadField d) s) := by
  rw [dedekindZeta_quadField_eq_LSeries hsf s]
  exact (lSeriesSummable_zetaCoeffQuad hsf hs).LSeriesHasSum

/-- For square-free nonsquare `d` and `s : ℂ` with `1 < s.re`, the Dirichlet series
`∑_{n = 1}^∞ a_n n^{-s}` converges to `NumberField.dedekindZeta (QuadField d) s`. -/
theorem hasSum_zetaCoeffQuad_div_cpow {d : ℤ} (hsf : Squarefree d) [Fact (¬ IsSquare d)]
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else (zetaCoeffQuad d n : ℂ) * (n : ℂ) ^ (-s))
      (NumberField.dedekindZeta (QuadField d) s) := by
  refine (lSeriesHasSum_zetaCoeffQuad hsf hs).congr_fun fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp [LSeries.term, hn, Complex.cpow_neg, div_eq_mul_inv]

/-- For square-free nonsquare `d` and `s : ℂ` with `1 < s.re`,
`ζ_d(s) = ∑'_{n : ℕ} (if n = 0 then 0 else a_n n^{-s})`. -/
theorem dedekindZeta_quadField_eq_tsum_zetaCoeffQuad {d : ℤ} (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta (QuadField d) s =
      ∑' n : ℕ, if n = 0 then 0 else (zetaCoeffQuad d n : ℂ) * (n : ℂ) ^ (-s) :=
  (hasSum_zetaCoeffQuad_div_cpow hsf hs).tsum_eq.symm

/-! ### Meromorphic continuation on `ℂ \ {1}` and complex residue limit (`\eqref{eq.ACNF}`) -/

private lemma LFunction_fundamentalDiscriminantChar_congr' {D₁ D₂ : ℤ} (h : D₁ = D₂)
    (h₁ : Int.IsFundamentalDiscr D₁) (h₂ : Int.IsFundamentalDiscr D₂)
    [NeZero D₁.natAbs] [NeZero D₂.natAbs] (s : ℂ) :
    DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar D₁ h₁).ringHomComp (Int.castRingHom ℂ)) s =
      DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar D₂ h₂).ringHomComp (Int.castRingHom ℂ)) s := by
  subst h
  rfl

/-- For square-free nonsquare `d` and every `s ≠ 1` in `ℂ`, the meromorphically continued Dedekind
zeta function of `QuadField d` factors as `ζ(s) L(s, χ_D)`. -/
theorem dedekindZetaC_quadField_eq_riemannZeta_mul_LFunction {d : ℤ} (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] {s : ℂ} (hs : s ≠ 1) :
    have : NeZero (quadDisc d).natAbs :=
      ⟨Int.natAbs_ne_zero.mpr (isFundamentalDiscr_quadDisc hsf).ne_zero⟩
    TauCeti.LFunctions.dedekindZetaC (QuadField d) s =
      riemannZeta s * DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar (quadDisc d) (isFundamentalDiscr_quadDisc hsf)).ringHomComp
          (Int.castRingHom ℂ)) s := by
  have : NeZero (quadDisc d).natAbs :=
    ⟨Int.natAbs_ne_zero.mpr (isFundamentalDiscr_quadDisc hsf).ne_zero⟩
  rw [TauCeti.LFunctions.dedekindZetaC_eq_riemannZeta_mul_LFunction (finrank_quadField d) hs]
  congr 1
  exact LFunction_fundamentalDiscriminantChar_congr' (discr_quadField hsf) _ _ s

/-- At every `s : ℂ` (including the pole `s = 1`), the meromorphically continued Dedekind zeta
function of `QuadField d` agrees on `𝓝[≠] s` with `z ↦ ζ(z) L(z, χ_D)`. -/
theorem dedekindZetaC_quadField_eventuallyEq_riemannZeta_mul_LFunction {d : ℤ}
    (hsf : Squarefree d) [Fact (¬ IsSquare d)] (s : ℂ) :
    have : NeZero (quadDisc d).natAbs :=
      ⟨Int.natAbs_ne_zero.mpr (isFundamentalDiscr_quadDisc hsf).ne_zero⟩
    TauCeti.LFunctions.dedekindZetaC (QuadField d) =ᶠ[𝓝[≠] s]
      fun z ↦ riemannZeta z * DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar (quadDisc d) (isFundamentalDiscr_quadDisc hsf)).ringHomComp
          (Int.castRingHom ℂ)) z := by
  have : NeZero (quadDisc d).natAbs :=
    ⟨Int.natAbs_ne_zero.mpr (isFundamentalDiscr_quadDisc hsf).ne_zero⟩
  filter_upwards [TauCeti.LFunctions.dedekindZetaC_eventuallyEq_riemannZeta_mul_LFunction
    (finrank_quadField d) s] with z hz
  rw [hz]
  congr 1
  exact LFunction_fundamentalDiscriminantChar_congr' (discr_quadField hsf) _ _ z

/-- On the half-plane `1 < s.re`, the meromorphically continued Dedekind zeta function of
`QuadField d` agrees with `NumberField.dedekindZeta (QuadField d)`. -/
theorem dedekindZetaC_quadField_eq_dedekindZeta {d : ℤ} (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] {s : ℂ} (hs : 1 < s.re) :
    TauCeti.LFunctions.dedekindZetaC (QuadField d) s =
      NumberField.dedekindZeta (QuadField d) s := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  rw [dedekindZetaC_quadField_eq_riemannZeta_mul_LFunction hsf hs1,
    dedekindZeta_quadField_eq_riemannZeta_mul_LFunction hsf hs]

/-- For nonsquare `d`, `(s - 1) ζ_d(s)` tends to `NumberField.dedekindZeta_residue (QuadField d)`
as `s → 1` in the complex punctured neighborhood `𝓝[≠] (1 : ℂ)`. -/
theorem tendsto_sub_one_mul_dedekindZetaC_quadField_residue {d : ℤ} [Fact (¬ IsSquare d)] :
    Tendsto (fun s : ℂ ↦ (s - 1) * TauCeti.LFunctions.dedekindZetaC (QuadField d) s)
      (𝓝[≠] 1) (𝓝 (NumberField.dedekindZeta_residue (QuadField d) : ℂ)) := by
  have hK := finrank_quadField d
  set χ : DirichletCharacter ℂ (NumberField.discr (QuadField d)).natAbs :=
    (fundamentalDiscriminantChar (NumberField.discr (QuadField d))
      (isFundamentalDiscr_discr hK)).ringHomComp (Int.castRingHom ℂ)
  have hL : Tendsto (fun s : ℂ ↦ DirichletCharacter.LFunction χ s) (𝓝[≠] 1)
      (𝓝 (DirichletCharacter.LFunction χ 1)) :=
    ((DirichletCharacter.differentiable_LFunction
      (ringHomComp_fundamentalDiscriminantChar_discr_ne_one hK)).continuous.tendsto 1).mono_left
      nhdsWithin_le_nhds
  rw [TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one hK]
  refine (one_mul (DirichletCharacter.LFunction χ 1) ▸ riemannZeta_residue_one.mul hL).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
  rw [TauCeti.LFunctions.dedekindZetaC_eq_riemannZeta_mul_LFunction hK hs, mul_assoc]

/-- Complex punctured-neighborhood analytic class number formula for real quadratic fields: for
square-free `d > 1`, `(s - 1) ζ_d(s)` tends to `2 R_d h_d / √D` as `s → 1` in `𝓝[≠] (1 : ℂ)`. -/
theorem tendsto_sub_one_mul_dedekindZetaC_quadField {d : ℤ} (hsf : Squarefree d) (hd : 1 < d)
    [Fact (¬ IsSquare d)] :
    Tendsto (fun s : ℂ ↦ (s - 1) * TauCeti.LFunctions.dedekindZetaC (QuadField d) s)
      (𝓝[≠] 1)
      (𝓝 ((2 * regulatorQuad d * (classNumberQuad d : ℝ) / Real.sqrt (quadDisc d : ℝ) : ℝ) :
        ℂ)) := by
  rw [← dedekindZeta_residue_quadField_eq hsf hd]
  exact tendsto_sub_one_mul_dedekindZetaC_quadField_residue

end Papers.arxiv_2209_09283
