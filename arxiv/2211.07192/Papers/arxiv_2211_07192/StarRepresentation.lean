module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hasibul Hassan Chowdhury, Talal Ahmed
   Chowdhury, "On a charged spinless point particle minimally coupled to a constant magnetic
   field in a noncommutative plane", arXiv:2211.07192 (v1), https://arxiv.org/abs/2211.07192, DOI:
   https://doi.org/10.1016/j.aop.2023.169308. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07192.BoppRepresentation
public import TauCeti.Analysis.Fourier.L2Multiplier

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Bayen–Flato Unitary Equivalence and Non-Vacuity Witness

This module formalizes the Bayen–Flato Fourier-multiplier operator `T = exp(i(r - r') ϑ ∂_x ∂_y)`
on planar Schwartz space `𝓢(Plane2D, ℂ)` and `L²(Plane2D, ℂ)`, proving the intertwining laws
`(3.9)–(3.10)` and `(3.30)–(3.31)` of Chowdhury and Chowdhury (`arXiv:2211.07192`, Section 3)
together with the intended-domain non-vacuity witness:

- `bayenFlatoSymbol`, its unit modulus, temperate growth, and `L^∞` membership;
- `bayenFlatoSchwartzEquiv : 𝓢(Plane2D, ℂ) ≃L[ℂ] 𝓢(Plane2D, ℂ)` via
  `SchwartzMap.fourierMultiplierCLM ℂ` and the unitary equivalence
  `bayenFlatoL2Equiv : Lp ℂ 2 (volume : Measure Plane2D) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane2D)`
  via `MeasureTheory.Lp.fourierMultiplierCLM ℂ`, compatible via `bayenFlatoL2Equiv_toLp`;
- commutation with `partialXOp`, `partialYOp`, `momXOp`, and `momYOp`, affine intertwining on
  `posXOp` and `posYOp`, invariance of `ncPosXOp` and `ncPosYOp`, the general polynomial
  Bopp-star intertwining theorem `(3.30)` (`bayenFlatoSchwartzEquiv_starActionPoly`), and
  covariant intertwining of the kinetic momenta and Landau Hamiltonian `(3.30)–(3.31)`;
- the intended-domain non-vacuity witness `exists_nondegenerate_starRep_witness`.

## Main declarations

* `Papers.arxiv_2211_07192.bayenFlatoSymbol`,
  `Papers.arxiv_2211_07192.hasTemperateGrowth_bayenFlatoSymbol`,
  `Papers.arxiv_2211_07192.memLp_bayenFlatoSymbol`: Fourier symbol
  `ξ ↦ exp(-i (4 π² (r - r') ϑ) ξ₀ ξ₁)` of `exp(i(r - r') ϑ ∂_x ∂_y)`.
* `Papers.arxiv_2211_07192.bayenFlatoSchwartzEquiv`,
  `Papers.arxiv_2211_07192.bayenFlatoL2Equiv`,
  `Papers.arxiv_2211_07192.bayenFlatoL2Equiv_toLp`,
  `Papers.arxiv_2211_07192.fourier_bayenFlatoSchwartzEquiv`: Schwartz-space and unitary `L²`
  Bayen–Flato equivalences `(3.9)–(3.10)`.
* `Papers.arxiv_2211_07192.bayenFlatoSchwartzEquiv_posXOp`,
  `Papers.arxiv_2211_07192.bayenFlatoSchwartzEquiv_posYOp`,
  `Papers.arxiv_2211_07192.bayenFlatoSchwartzEquiv_ncPosXOp`,
  `Papers.arxiv_2211_07192.bayenFlatoSchwartzEquiv_ncPosYOp`: affine and noncommutative position
  intertwining laws.
* `Papers.arxiv_2211_07192.bayenFlatoSchwartzEquiv_starActionPoly`,
  `Papers.arxiv_2211_07192.bayenFlatoSchwartzEquiv_kinMomXOp`,
  `Papers.arxiv_2211_07192.bayenFlatoSchwartzEquiv_kinMomYOp`,
  `Papers.arxiv_2211_07192.bayenFlatoSchwartzEquiv_landau_covariant`: full Bopp-star and
  Hamiltonian covariant intertwining `(3.30)–(3.31)` with `polyStarTransition`.
* `Papers.arxiv_2211_07192.exists_nondegenerate_starRep_witness`: non-vacuity witness on
  `SchwartzMap.hermitePiSchwartz 2 0`.

## Source correspondence

From `main.tex`:
* `(3.8)–(3.10)`.
* `(3.30)–(3.31)`.

## Formalization Notes

* In `(3.10)`, the intermediate line prints a `+`
  sign in `i(r'-1)ϑ \overleftarrow{∂_x} \overrightarrow{∂_y}`, which is corrected to `-i(r'-1)ϑ`
  on the next line.
-/

@[expose] public section

namespace Papers.arxiv_2211_07192

open Complex MeasureTheory MvPolynomial SchwartzMap
open scoped FourierTransform InnerProductSpace LineDeriv Real SchwartzMap

section BayenFlatoUnitary

/-- Fourier symbol of the Bayen–Flato intertwining operator `exp(i(r - r') ϑ ∂_x ∂_y)` on
`Plane2D`: `ξ ↦ exp(-i (4 π² (r - r') ϑ) ξ₀ ξ₁)`. -/
noncomputable def bayenFlatoSymbol (r r' ϑ : ℝ) (ξ : Plane2D) : ℂ :=
  Complex.exp (-Complex.I * ((4 * Real.pi ^ 2 * (r - r') * ϑ : ℝ) : ℂ) *
    (ξ 0 : ℂ) * (ξ 1 : ℂ))

theorem bayenFlatoSymbol_def (r r' ϑ : ℝ) (ξ : Plane2D) :
    bayenFlatoSymbol r r' ϑ ξ =
      Complex.exp (-Complex.I * ((4 * Real.pi ^ 2 * (r - r') * ϑ : ℝ) : ℂ) *
        (ξ 0 : ℂ) * (ξ 1 : ℂ)) := rfl

private lemma bayenFlatoSymbol_eq_exp_real (r r' ϑ : ℝ) (ξ : Plane2D) :
    bayenFlatoSymbol r r' ϑ ξ =
      Complex.exp (((-(4 * Real.pi ^ 2 * (r - r') * ϑ) * ξ 0 * ξ 1 : ℝ) : ℂ) * Complex.I) := by
  rw [bayenFlatoSymbol_def]; congr 1; push_cast; ring

@[simp]
theorem norm_bayenFlatoSymbol (r r' ϑ : ℝ) (ξ : Plane2D) : ‖bayenFlatoSymbol r r' ϑ ξ‖ = 1 := by
  rw [bayenFlatoSymbol_eq_exp_real]; exact Complex.norm_exp_ofReal_mul_I _

theorem hasTemperateGrowth_bayenFlatoSymbol (r r' ϑ : ℝ) :
    (bayenFlatoSymbol r r' ϑ).HasTemperateGrowth := by
  have h0 : Function.HasTemperateGrowth (fun ξ : Plane2D ↦ ξ 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasTemperateGrowth
  have h1 : Function.HasTemperateGrowth (fun ξ : Plane2D ↦ ξ 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasTemperateGrowth
  have hreal : Function.HasTemperateGrowth
      (fun ξ : Plane2D ↦ -(4 * Real.pi ^ 2 * (r - r') * ϑ) * ξ 0 * ξ 1) := by
    simpa only [Pi.mul_def] using
      ((Function.HasTemperateGrowth.const (-(4 * Real.pi ^ 2 * (r - r') * ϑ))).mul h0).mul h1
  simpa only [Function.comp_def, ← bayenFlatoSymbol_eq_exp_real] using
    Complex.hasTemperateGrowth_exp_mul_I.comp hreal

theorem memLp_bayenFlatoSymbol (r r' ϑ : ℝ) :
    MemLp (bayenFlatoSymbol r r' ϑ) ⊤ (volume : Measure Plane2D) :=
  memLp_top_of_bound (hasTemperateGrowth_bayenFlatoSymbol r r' ϑ).1.continuous.aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun ξ ↦ (norm_bayenFlatoSymbol r r' ϑ ξ).le)

@[simp]
theorem bayenFlatoSymbol_mul (r r' r'' ϑ : ℝ) :
    bayenFlatoSymbol r' r'' ϑ * bayenFlatoSymbol r r' ϑ = bayenFlatoSymbol r r'' ϑ := by
  ext ξ; simp only [Pi.mul_apply, bayenFlatoSymbol_def, ← Complex.exp_add]; congr 1; push_cast; ring

@[simp]
theorem bayenFlatoSymbol_self (r ϑ : ℝ) : bayenFlatoSymbol r r ϑ = fun _ ↦ 1 := by
  ext ξ; simp [bayenFlatoSymbol_def]

/-- Bayen–Flato Fourier-multiplier equivalence `T = exp(i(r - r') ϑ ∂_x ∂_y)` on planar
Schwartz space `𝓢(Plane2D, ℂ)` (`(3.9)–(3.10)`). -/
noncomputable def bayenFlatoSchwartzEquiv (r r' ϑ : ℝ) :
    𝓢(Plane2D, ℂ) ≃L[ℂ] 𝓢(Plane2D, ℂ) where
  toFun := SchwartzMap.fourierMultiplierCLM ℂ (bayenFlatoSymbol r r' ϑ)
  invFun := SchwartzMap.fourierMultiplierCLM ℂ (bayenFlatoSymbol r' r ϑ)
  map_add' := (SchwartzMap.fourierMultiplierCLM ℂ (bayenFlatoSymbol r r' ϑ)).map_add
  map_smul' := (SchwartzMap.fourierMultiplierCLM ℂ (bayenFlatoSymbol r r' ϑ)).map_smul
  left_inv ψ := by
    rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_bayenFlatoSymbol r' r ϑ) (hasTemperateGrowth_bayenFlatoSymbol r r' ϑ),
      bayenFlatoSymbol_mul, bayenFlatoSymbol_self, SchwartzMap.fourierMultiplierCLM_const,
      smul_apply, one_smul]; rfl
  right_inv ψ := by
    rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_bayenFlatoSymbol r r' ϑ) (hasTemperateGrowth_bayenFlatoSymbol r' r ϑ),
      bayenFlatoSymbol_mul, bayenFlatoSymbol_self, SchwartzMap.fourierMultiplierCLM_const,
      smul_apply, one_smul]; rfl
  continuous_toFun :=
    (SchwartzMap.fourierMultiplierCLM ℂ (bayenFlatoSymbol r r' ϑ)).continuous
  continuous_invFun :=
    (SchwartzMap.fourierMultiplierCLM ℂ (bayenFlatoSymbol r' r ϑ)).continuous

theorem bayenFlatoSchwartzEquiv_toCLM (r r' ϑ : ℝ) :
    (bayenFlatoSchwartzEquiv r r' ϑ : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) =
      SchwartzMap.fourierMultiplierCLM ℂ (bayenFlatoSymbol r r' ϑ) := rfl

@[simp]
theorem bayenFlatoSchwartzEquiv_apply (r r' ϑ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv r r' ϑ ψ =
      SchwartzMap.fourierMultiplierCLM ℂ (bayenFlatoSymbol r r' ϑ) ψ := rfl

@[simp]
theorem bayenFlatoSchwartzEquiv_symm_apply (r r' ϑ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    (bayenFlatoSchwartzEquiv r r' ϑ).symm ψ = bayenFlatoSchwartzEquiv r' r ϑ ψ := rfl

/-- Fourier-side action `𝓕 (T ψ) ξ = bayenFlatoSymbol r r' ϑ ξ * 𝓕 ψ ξ`. -/
theorem fourier_bayenFlatoSchwartzEquiv (r r' ϑ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (ξ : Plane2D) :
    𝓕 (bayenFlatoSchwartzEquiv r r' ϑ ψ) ξ = bayenFlatoSymbol r r' ϑ ξ * 𝓕 ψ ξ := by
  rw [bayenFlatoSchwartzEquiv_apply, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bayenFlatoSymbol r r' ϑ), smul_eq_mul]

/-- Unitary `L²` extension `bayenFlatoL2Equiv` of the Bayen–Flato operator on
`Lp ℂ 2 (volume : Measure Plane2D)` (`(3.9)`). -/
noncomputable def bayenFlatoL2Equiv (r r' ϑ : ℝ) :
    Lp ℂ 2 (volume : Measure Plane2D) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane2D) :=
  let m := (memLp_bayenFlatoSymbol r r' ϑ).toLp (bayenFlatoSymbol r r' ϑ)
  let m' := (memLp_bayenFlatoSymbol r' r ϑ).toLp (bayenFlatoSymbol r' r ϑ)
  let T := MeasureTheory.Lp.fourierMultiplierCLM (E := Plane2D) ℂ m
  let T' := MeasureTheory.Lp.fourierMultiplierCLM (E := Plane2D) ℂ m'
  have hm_norm : ‖m‖ ≤ 1 := by
    rw [Lp.norm_toLp, eLpNorm_exponent_top]
    · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound
        (Filter.Eventually.of_forall fun ξ ↦ (norm_bayenFlatoSymbol r r' ϑ ξ).le))
    · exact (memLp_bayenFlatoSymbol r r' ϑ).aestronglyMeasurable
  have hm'_norm : ‖m'‖ ≤ 1 := by
    rw [Lp.norm_toLp, eLpNorm_exponent_top]
    · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound
        (Filter.Eventually.of_forall fun ξ ↦ (norm_bayenFlatoSymbol r' r ϑ ξ).le))
    · exact (memLp_bayenFlatoSymbol r' r ϑ).aestronglyMeasurable
  have hcomp1 : T'.comp T = ContinuousLinearMap.id ℂ _ := by
    rw [MeasureTheory.Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM,
      MeasureTheory.Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1), one_smul]
    filter_upwards [Lp.coeFn_lpSMul (r := ⊤) m' m, (memLp_bayenFlatoSymbol r' r ϑ).coeFn_toLp,
      (memLp_bayenFlatoSymbol r r' ϑ).coeFn_toLp] with ξ h1 h2 h3
    rw [h1, Pi.smul_apply', h2, h3, smul_eq_mul, ← Pi.mul_apply, bayenFlatoSymbol_mul,
      bayenFlatoSymbol_self]
  have hcomp2 : T.comp T' = ContinuousLinearMap.id ℂ _ := by
    rw [MeasureTheory.Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM,
      MeasureTheory.Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1), one_smul]
    filter_upwards [Lp.coeFn_lpSMul (r := ⊤) m m', (memLp_bayenFlatoSymbol r r' ϑ).coeFn_toLp,
      (memLp_bayenFlatoSymbol r' r ϑ).coeFn_toLp] with ξ h1 h2 h3
    rw [h1, Pi.smul_apply', h2, h3, smul_eq_mul, ← Pi.mul_apply, bayenFlatoSymbol_mul,
      bayenFlatoSymbol_self]
  { toFun := T
    invFun := T'
    left_inv := fun f ↦ congrArg (fun L : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume ↦ L f) hcomp1
    right_inv := fun f ↦ congrArg (fun L : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume ↦ L f) hcomp2
    map_add' := T.map_add
    map_smul' := T.map_smul
    norm_map' := fun f ↦ le_antisymm
      ((MeasureTheory.Lp.norm_fourierMultiplierCLM_apply_le m f).trans
        (mul_le_of_le_one_left (norm_nonneg f) hm_norm))
      (by
        have hback : f = T' (T f) :=
          (congrArg (fun L : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume ↦ L f) hcomp1).symm
        conv_lhs => rw [hback]
        exact (MeasureTheory.Lp.norm_fourierMultiplierCLM_apply_le m' (T f)).trans
          (mul_le_of_le_one_left (norm_nonneg (T f)) hm'_norm)) }

theorem bayenFlatoL2Equiv_def (r r' ϑ : ℝ) (f : Lp ℂ 2 (volume : Measure Plane2D)) :
    bayenFlatoL2Equiv r r' ϑ f =
      MeasureTheory.Lp.fourierMultiplierCLM ℂ
        ((memLp_bayenFlatoSymbol r r' ϑ).toLp (bayenFlatoSymbol r r' ϑ)) f := rfl

/-- Compatibility of `bayenFlatoL2Equiv` and `bayenFlatoSchwartzEquiv` on `𝓢(Plane2D, ℂ) ↪ L²`. -/
@[simp]
theorem bayenFlatoL2Equiv_toLp (r r' ϑ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoL2Equiv r r' ϑ (ψ.toLp 2) = (bayenFlatoSchwartzEquiv r r' ϑ ψ).toLp 2 := by
  rw [bayenFlatoL2Equiv_def, bayenFlatoSchwartzEquiv_apply]
  exact SchwartzMap.toLp_fourierMultiplierCLM_eq
    (hasTemperateGrowth_bayenFlatoSymbol r r' ϑ) (memLp_bayenFlatoSymbol r r' ϑ) ψ

/-- Unitary inner-product preservation `⟪T f, T g⟫ = ⟪f, g⟫` on `L²(Plane2D, ℂ)`. -/
theorem inner_bayenFlatoL2Equiv (r r' ϑ : ℝ) (f g : Lp ℂ 2 (volume : Measure Plane2D)) :
    ⟪bayenFlatoL2Equiv r r' ϑ f, bayenFlatoL2Equiv r r' ϑ g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (bayenFlatoL2Equiv r r' ϑ).inner_map_map f g

/-- Commutation of `bayenFlatoSchwartzEquiv` with `partialXOp`. -/
theorem bayenFlatoSchwartzEquiv_partialXOp (r r' ϑ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv r r' ϑ (partialXOp ψ) =
      partialXOp (bayenFlatoSchwartzEquiv r r' ϑ ψ) := by
  have htg : (inner ℝ · eX).HasTemperateGrowth := ((innerSL ℝ).flip eX).hasTemperateGrowth
  rw [partialXOp_apply_eq, partialXOp_apply_eq, bayenFlatoSchwartzEquiv_apply,
    bayenFlatoSchwartzEquiv_apply, SchwartzMap.lineDeriv_eq_fourierMultiplierCLM eX ψ,
    SchwartzMap.lineDeriv_eq_fourierMultiplierCLM eX _,
    ← SchwartzMap.fourierMultiplierCLM_ofReal ℂ htg,
    ← SchwartzMap.fourierMultiplierCLM_ofReal ℂ htg, map_smul,
    SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_bayenFlatoSymbol r r' ϑ) (by fun_prop),
    SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (by fun_prop) (hasTemperateGrowth_bayenFlatoSymbol r r' ϑ),
    mul_comm (bayenFlatoSymbol r r' ϑ)]

/-- Commutation of `bayenFlatoSchwartzEquiv` with `partialYOp`. -/
theorem bayenFlatoSchwartzEquiv_partialYOp (r r' ϑ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv r r' ϑ (partialYOp ψ) =
      partialYOp (bayenFlatoSchwartzEquiv r r' ϑ ψ) := by
  have htg : (inner ℝ · eY).HasTemperateGrowth := ((innerSL ℝ).flip eY).hasTemperateGrowth
  rw [partialYOp_apply_eq, partialYOp_apply_eq, bayenFlatoSchwartzEquiv_apply,
    bayenFlatoSchwartzEquiv_apply, SchwartzMap.lineDeriv_eq_fourierMultiplierCLM eY ψ,
    SchwartzMap.lineDeriv_eq_fourierMultiplierCLM eY _,
    ← SchwartzMap.fourierMultiplierCLM_ofReal ℂ htg,
    ← SchwartzMap.fourierMultiplierCLM_ofReal ℂ htg, map_smul,
    SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_bayenFlatoSymbol r r' ϑ) (by fun_prop),
    SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (by fun_prop) (hasTemperateGrowth_bayenFlatoSymbol r r' ϑ),
    mul_comm (bayenFlatoSymbol r r' ϑ)]

/-- Commutation of `bayenFlatoSchwartzEquiv` with `momXOp ħ`. -/
theorem bayenFlatoSchwartzEquiv_momXOp (r r' ϑ ħ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv r r' ϑ (momXOp ħ ψ) =
      momXOp ħ (bayenFlatoSchwartzEquiv r r' ϑ ψ) := by
  rw [momXOp_def, smul_apply, smul_apply, map_smul, bayenFlatoSchwartzEquiv_partialXOp]

/-- Commutation of `bayenFlatoSchwartzEquiv` with `momYOp ħ`. -/
theorem bayenFlatoSchwartzEquiv_momYOp (r r' ϑ ħ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv r r' ϑ (momYOp ħ ψ) =
      momYOp ħ (bayenFlatoSchwartzEquiv r r' ϑ ψ) := by
  rw [momYOp_def, smul_apply, smul_apply, map_smul, bayenFlatoSchwartzEquiv_partialYOp]

private lemma inner_eX_eq (ξ : Plane2D) : inner ℝ ξ eX = ξ 0 := by
  rw [eX_def, EuclideanSpace.inner_single_right]; simp

private lemma inner_eY_eq (ξ : Plane2D) : inner ℝ ξ eY = ξ 1 := by
  rw [eY_def, EuclideanSpace.inner_single_right]; simp

private lemma hasTemperateGrowth_coord_complex (i : Fin 2) :
    Function.HasTemperateGrowth (fun p : Plane2D ↦ (p i : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp (EuclideanSpace.proj i).hasTemperateGrowth

private lemma fderiv_bayenFlatoSymbol (r r' ϑ : ℝ) (ξ : Plane2D) :
    fderiv ℝ (bayenFlatoSymbol r r' ϑ) ξ eX =
      (-Complex.I * ((4 * Real.pi ^ 2 * (r - r') * ϑ : ℝ) : ℂ) * (ξ 1 : ℂ)) *
        bayenFlatoSymbol r r' ϑ ξ ∧
    fderiv ℝ (bayenFlatoSymbol r r' ϑ) ξ eY =
      (-Complex.I * ((4 * Real.pi ^ 2 * (r - r') * ϑ : ℝ) : ℂ) * (ξ 0 : ℂ)) *
        bayenFlatoSymbol r r' ϑ ξ := by
  let L0 : Plane2D →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 0)
  let L1 : Plane2D →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 1)
  let c : ℂ := -Complex.I * ((4 * Real.pi ^ 2 * (r - r') * ϑ : ℝ) : ℂ)
  have hcexp : HasFDerivAt (bayenFlatoSymbol r r' ϑ)
      ((bayenFlatoSymbol r r' ϑ ξ) • (c • (L0 ξ • L1 + L1 ξ • L0))) ξ := by
    have hfun : bayenFlatoSymbol r r' ϑ = fun x ↦ Complex.exp (c * (L0 x * L1 x)) := by
      ext x; simp [bayenFlatoSymbol_def, c, L0, L1, mul_assoc]
    rw [hfun]
    exact ((L0.hasFDerivAt.mul L1.hasFDerivAt).const_mul c).cexp
  rw [hcexp.fderiv]
  constructor <;> · simp [L0, L1, c]; ring

private lemma fourier_schwartz_injective {f g : 𝓢(Plane2D, ℂ)} (h : 𝓕 f = 𝓕 g) : f = g := by
  have hf := FourierTransform.fourierInv_fourier_eq (F := 𝓢(Plane2D, ℂ)) f
  have hg := FourierTransform.fourierInv_fourier_eq (F := 𝓢(Plane2D, ℂ)) g
  rw [← hf, ← hg, h]

private lemma bayenFlato_pos_coord (r r' ϑ : ℝ) (ψ : 𝓢(Plane2D, ℂ))
    (i j : Fin 2) (posOp parOp : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) (v w : Plane2D)
    (hv : ∀ ξ', inner ℝ ξ' v = ξ' i) (hw : ∀ ξ', inner ℝ ξ' w = ξ' j)
    (hpos : ∀ u p, posOp u p = (p i : ℂ) * u p)
    (hpar : ∀ u, parOp u = ∂_{w} u)
    (hfd : ∀ ξ, fderiv ℝ (bayenFlatoSymbol r r' ϑ) ξ v =
      (-Complex.I * ((4 * Real.pi ^ 2 * (r - r') * ϑ : ℝ) : ℂ) * (ξ j : ℂ)) *
        bayenFlatoSymbol r r' ϑ ξ) :
    bayenFlatoSchwartzEquiv r r' ϑ (posOp ψ) =
      posOp (bayenFlatoSchwartzEquiv r r' ϑ ψ) +
        (Complex.I * (((r - r') * ϑ : ℝ) : ℂ)) • parOp (bayenFlatoSchwartzEquiv r r' ϑ ψ) := by
  let T := bayenFlatoSchwartzEquiv r r' ϑ
  let m := bayenFlatoSymbol r r' ϑ
  have hm := hasTemperateGrowth_bayenFlatoSymbol r r' ϑ
  have hci : -(2 * Real.pi * Complex.I) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  refine fourier_schwartz_injective (by
    ext ξ
    refine mul_left_cancel₀ hci ?_
    have hpos_smul (u : 𝓢(Plane2D, ℂ)) : smulLeftCLM ℂ (inner ℝ · v) u = posOp u := by
      ext p
      rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), Complex.real_smul, hv, hpos]
    have hpar_eq : 𝓕 (parOp (T ψ)) ξ = (2 * Real.pi * Complex.I * (ξ j : ℂ)) * 𝓕 (T ψ) ξ := by
      rw [hpar, SchwartzMap.fourier_lineDerivOp_eq, smul_apply, smul_eq_mul,
        SchwartzMap.smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left w), hw,
        Complex.real_smul]
      ring
    have hfd_tg : (fun x : Plane2D ↦ fderiv ℝ m x v).HasTemperateGrowth := by
      have heq : (fun x : Plane2D ↦ fderiv ℝ m x v) =
          fun x ↦ (-Complex.I * ((4 * Real.pi ^ 2 * (r - r') * ϑ : ℝ) : ℂ) * (x j : ℂ)) * m x :=
        funext hfd
      rw [heq]
      exact ((Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_coord_complex j)).mul hm
    have hleib := congrArg (fun f : 𝓢(Plane2D, ℂ) ↦ f ξ)
      (SchwartzMap.lineDerivOp_smulLeftCLM hm (𝓕 ψ) v)
    have hdl := congrArg (fun f : 𝓢(Plane2D, ℂ) ↦ f ξ) (SchwartzMap.lineDerivOp_fourier_eq ψ v)
    have hdr := congrArg (fun f : 𝓢(Plane2D, ℂ) ↦ f ξ)
      (SchwartzMap.lineDerivOp_fourier_eq (T ψ) v)
    rw [hpos_smul] at hdl hdr
    have hsmul_f : (-(2 * Real.pi * Complex.I)) * 𝓕 (posOp ψ) ξ = ∂_{v} (𝓕 ψ) ξ := by
      simpa [smul_apply, smul_eq_mul] using hdl.symm
    have hsmul_T : smulLeftCLM ℂ m (𝓕 ψ) = 𝓕 (T ψ) := by
      ext ζ; rw [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul,
        fourier_bayenFlatoSchwartzEquiv]
    have hleib_eq : m ξ * ∂_{v} (𝓕 ψ) ξ =
        ∂_{v} (𝓕 (T ψ)) ξ - fderiv ℝ m ξ v * 𝓕 ψ ξ := by
      rw [← hsmul_T, hleib, add_apply, SchwartzMap.smulLeftCLM_apply_apply hm,
        SchwartzMap.smulLeftCLM_apply_apply hfd_tg, smul_eq_mul, smul_eq_mul]
      ring
    rw [fourier_bayenFlatoSchwartzEquiv, ← mul_assoc, mul_comm _ (m ξ), mul_assoc, hsmul_f,
      hleib_eq, hdr, hfd ξ, FourierTransform.fourier_smul, FourierTransform.fourier_add,
      FourierTransform.fourier_smul]
    simp only [smul_apply, add_apply, smul_eq_mul]
    dsimp only [T]
    rw [hpar_eq, fourier_bayenFlatoSchwartzEquiv]
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]; ring
    push_cast; ring_nf; rw [hI3]; ring)

/-- Affine intertwining of `posXOp`: `T (posXOp ψ) = (posXOp + i(r - r')ϑ ∂_y) (T ψ)`. -/
theorem bayenFlatoSchwartzEquiv_posXOp (r r' ϑ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv r r' ϑ (posXOp ψ) =
      (posXOp + (Complex.I * (((r - r') * ϑ : ℝ) : ℂ)) • partialYOp)
        (bayenFlatoSchwartzEquiv r r' ϑ ψ) := by
  simpa only [add_apply, smul_apply] using bayenFlato_pos_coord r r' ϑ ψ 0 1 posXOp partialYOp
    eX eY inner_eX_eq inner_eY_eq posXOp_apply partialYOp_apply_eq
    (fun ξ ↦ (fderiv_bayenFlatoSymbol r r' ϑ ξ).1)

/-- Affine intertwining of `posYOp`: `T (posYOp ψ) = (posYOp + i(r - r')ϑ ∂_x) (T ψ)`. -/
theorem bayenFlatoSchwartzEquiv_posYOp (r r' ϑ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv r r' ϑ (posYOp ψ) =
      (posYOp + (Complex.I * (((r - r') * ϑ : ℝ) : ℂ)) • partialXOp)
        (bayenFlatoSchwartzEquiv r r' ϑ ψ) := by
  simpa only [add_apply, smul_apply] using bayenFlato_pos_coord r r' ϑ ψ 1 0 posYOp partialXOp
    eY eX inner_eY_eq inner_eX_eq posYOp_apply partialXOp_apply_eq
    (fun ξ ↦ (fderiv_bayenFlatoSymbol r r' ϑ ξ).2)

/-- Intertwining of `starActionPoly r ϑ (X 0)` and `starActionPoly r' ϑ (X 0)`. -/
theorem bayenFlatoSchwartzEquiv_starActionPoly_X_zero (r r' ϑ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv r r' ϑ (starActionPoly r ϑ (X 0) ψ) =
      starActionPoly r' ϑ (X 0) (bayenFlatoSchwartzEquiv r r' ϑ ψ) := by
  rw [starActionPoly_X_zero, starActionPoly_X_zero, add_apply, add_apply, map_add,
    smul_apply, smul_apply, map_smul, smul_apply, smul_apply, map_smul,
    bayenFlatoSchwartzEquiv_posXOp, bayenFlatoSchwartzEquiv_partialYOp, add_apply, smul_apply]
  simp only [smul_smul]; rw [add_assoc, ← add_smul]
  congr 2; rw [ncStarWeightLeft_def, ncStarWeightLeft_def]; push_cast; ring

/-- Intertwining of `starActionPoly r ϑ (X 1)` and `starActionPoly r' ϑ (X 1)`. -/
theorem bayenFlatoSchwartzEquiv_starActionPoly_X_one (r r' ϑ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv r r' ϑ (starActionPoly r ϑ (X 1) ψ) =
      starActionPoly r' ϑ (X 1) (bayenFlatoSchwartzEquiv r r' ϑ ψ) := by
  rw [starActionPoly_X_one, starActionPoly_X_one, add_apply, add_apply, map_add,
    smul_apply, smul_apply, map_smul, smul_apply, smul_apply, map_smul,
    bayenFlatoSchwartzEquiv_posYOp, bayenFlatoSchwartzEquiv_partialXOp, add_apply, smul_apply]
  simp only [smul_smul]; rw [add_assoc, ← add_smul]
  congr 2; rw [ncStarWeightRight_def, ncStarWeightRight_def]; push_cast; ring

/-- Intertwining `(3.30)` for `X̂^r`: `T (X̂^r ψ) = X̂^{r'} (T ψ)` whenever `ħ ≠ 0`. -/
theorem bayenFlatoSchwartzEquiv_ncPosXOp (r r' ϑ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv r r' ϑ (ncPosXOp r ħ ϑ ψ) =
      ncPosXOp r' ħ ϑ (bayenFlatoSchwartzEquiv r r' ϑ ψ) := by
  rw [← starActionPoly_X_zero_eq_ncPosXOp r hħ, ← starActionPoly_X_zero_eq_ncPosXOp r' hħ,
    bayenFlatoSchwartzEquiv_starActionPoly_X_zero]

/-- Intertwining `(3.30)` for `Ŷ^r`: `T (Ŷ^r ψ) = Ŷ^{r'} (T ψ)` whenever `ħ ≠ 0`. -/
theorem bayenFlatoSchwartzEquiv_ncPosYOp (r r' ϑ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv r r' ϑ (ncPosYOp r ħ ϑ ψ) =
      ncPosYOp r' ħ ϑ (bayenFlatoSchwartzEquiv r r' ϑ ψ) := by
  rw [← starActionPoly_X_one_eq_ncPosYOp r hħ, ← starActionPoly_X_one_eq_ncPosYOp r' hħ,
    bayenFlatoSchwartzEquiv_starActionPoly_X_one]

/-- Intertwining `(3.30)` between the Bayen–Flato Schwartz equivalence and the polynomial Bopp-star
representation: `T (F *_{r,ϑ} ψ) = (polyStarTransition r r' ϑ F) *_{r',ϑ} (T ψ)`. -/
theorem bayenFlatoSchwartzEquiv_starActionPoly (r r' ϑ : ℝ)
    (F : MvPolynomial (Fin 2) ℂ) (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv r r' ϑ (starActionPoly r ϑ F ψ) =
      starActionPoly r' ϑ (polyStarTransition r r' ϑ F) (bayenFlatoSchwartzEquiv r r' ϑ ψ) := by
  have hstep : ∀ A B : MvPolynomial (Fin 2) ℂ,
      (∀ u, bayenFlatoSchwartzEquiv r r' ϑ (starActionPoly r ϑ A u) =
        starActionPoly r' ϑ (polyStarTransition r r' ϑ A) (bayenFlatoSchwartzEquiv r r' ϑ u)) →
      (∀ u, bayenFlatoSchwartzEquiv r r' ϑ (starActionPoly r ϑ B u) =
        starActionPoly r' ϑ (polyStarTransition r r' ϑ B) (bayenFlatoSchwartzEquiv r r' ϑ u)) →
      ∀ u, bayenFlatoSchwartzEquiv r r' ϑ (starActionPoly r ϑ (polyStarMul r ϑ A B) u) =
        starActionPoly r' ϑ (polyStarTransition r r' ϑ (polyStarMul r ϑ A B))
          (bayenFlatoSchwartzEquiv r r' ϑ u) := fun A B hA hB u ↦ by
    rw [starActionPoly_polyStarMul, ContinuousLinearMap.comp_apply, hA, hB,
      ← ContinuousLinearMap.comp_apply, ← starActionPoly_polyStarMul,
      polyStarTransition_polyStarMul]
  refine polyStar_induction r ϑ
    (fun A ↦ ∀ u, bayenFlatoSchwartzEquiv r r' ϑ (starActionPoly r ϑ A u) =
      starActionPoly r' ϑ (polyStarTransition r r' ϑ A) (bayenFlatoSchwartzEquiv r r' ϑ u))
    (fun u ↦ by simp) (fun u ↦ by simp)
    (fun A B hA hB u ↦ by simp only [starActionPoly_add, map_add, add_apply, hA, hB])
    (fun c A hA u ↦ by simp only [starActionPoly_smul, map_smul, smul_apply, hA])
    (hstep (X 0) · (fun u ↦ by
      simpa using bayenFlatoSchwartzEquiv_starActionPoly_X_zero r r' ϑ u))
    (hstep (X 1) · (fun u ↦ by
      simpa using bayenFlatoSchwartzEquiv_starActionPoly_X_one r r' ϑ u))
    F ψ

/-- Covariant intertwining `(3.30)` for `kinMomXOp`:
`T ((p̂_x - e A^{nc}_x *^r) ψ) = (p̂_x - e T(A^{nc}_x) *^{r'}) (T ψ)` whenever `ħ ≠ 0`. -/
theorem bayenFlatoSchwartzEquiv_kinMomXOp (r r' e : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0) (ϑ B : ℝ)
    (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv r r' ϑ (kinMomXOp r e ħ ϑ B ψ) =
      (momXOp ħ - (e : ℂ) •
        starActionPoly r' ϑ (polyStarTransition r r' ϑ (ncGaugePolyX r e ħ ϑ B)))
        (bayenFlatoSchwartzEquiv r r' ϑ ψ) := by
  rw [← kinMomXOp_eq_starActionPoly r e hħ ϑ B, sub_apply,
    smul_apply, map_sub, map_smul, bayenFlatoSchwartzEquiv_momXOp,
    bayenFlatoSchwartzEquiv_starActionPoly]
  rfl

/-- Covariant intertwining `(3.30)` for `kinMomYOp`:
`T ((p̂_y - e A^{nc}_y *^r) ψ) = (p̂_y - e T(A^{nc}_y) *^{r'}) (T ψ)` whenever `ħ ≠ 0`. -/
theorem bayenFlatoSchwartzEquiv_kinMomYOp (r r' e : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0) (ϑ B : ℝ)
    (ψ : 𝓢(Plane2D, ℂ)) :
    bayenFlatoSchwartzEquiv r r' ϑ (kinMomYOp r e ħ ϑ B ψ) =
      (momYOp ħ - (e : ℂ) •
        starActionPoly r' ϑ (polyStarTransition r r' ϑ (ncGaugePolyY r e ħ ϑ B)))
        (bayenFlatoSchwartzEquiv r r' ϑ ψ) := by
  rw [← kinMomYOp_eq_starActionPoly r e hħ ϑ B, sub_apply,
    smul_apply, map_sub, map_smul, bayenFlatoSchwartzEquiv_momYOp,
    bayenFlatoSchwartzEquiv_starActionPoly]
  rfl

/-- Covariant intertwining `(3.30)–(3.31)` of the noncommutative Landau Hamiltonian `Ĥ^r` under
the Bayen–Flato equivalence `T = exp(i(r - r') ϑ ∂_x ∂_y)` whenever `ħ ≠ 0`. -/
theorem bayenFlatoSchwartzEquiv_landau_covariant (r r' mass e : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    (ϑ B : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    let kinX' := momXOp ħ - (e : ℂ) •
      starActionPoly r' ϑ (polyStarTransition r r' ϑ (ncGaugePolyX r e ħ ϑ B))
    let kinY' := momYOp ħ - (e : ℂ) •
      starActionPoly r' ϑ (polyStarTransition r r' ϑ (ncGaugePolyY r e ħ ϑ B))
    bayenFlatoSchwartzEquiv r r' ϑ (landauSchwartzOp r mass e ħ ϑ B ψ) =
      (((1 / (2 * mass) : ℝ) : ℂ) • (kinX'.comp kinX' + kinY'.comp kinY'))
        (bayenFlatoSchwartzEquiv r r' ϑ ψ) := by
  rw [landauSchwartzOp_def, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_smul, map_add,
    bayenFlatoSchwartzEquiv_kinMomXOp r r' e hħ ϑ B (kinMomXOp r e ħ ϑ B ψ),
    bayenFlatoSchwartzEquiv_kinMomXOp r r' e hħ ϑ B ψ,
    bayenFlatoSchwartzEquiv_kinMomYOp r r' e hħ ϑ B (kinMomYOp r e ħ ϑ B ψ),
    bayenFlatoSchwartzEquiv_kinMomYOp r r' e hħ ϑ B ψ]
  rfl

end BayenFlatoUnitary

section NonVacuity

/-- Intended-domain non-vacuity witness combining the two-parameter `(r, s)` representation,
polynomial Bopp-star representation, `(3.2)` momentum no-go theorem, and Bayen–Flato unitary
equivalence on `SchwartzMap.hermitePiSchwartz 2 0` at `(r, r', s, e, ħ, ϑ, B) =
(1 / 2, 1, 1 / 3, 1, 1, 1, 3)`. -/
theorem exists_nondegenerate_starRep_witness :
    ∃ r r' s e ħ ϑ B : ℝ,
      r = 1 / 2 ∧ r' = 1 ∧ s = 1 / 3 ∧ e = 1 ∧ ħ = 1 ∧ ϑ = 1 ∧ B = 3 ∧
        0 < ħ ∧ 0 < ncDisc r e ħ ϑ B ∧
        ⁅twoParamKinMomXOp r s ħ ϑ B, twoParamKinMomYOp r s ħ ϑ B⁆
          (SchwartzMap.hermitePiSchwartz 2 0) ≠ 0 ∧
        twoParamPosXOp s ħ ϑ ≠ twoParamPosXOp r ħ ϑ ∧
        twoParamKinMomXOp r s ħ ϑ B ≠ twoParamKinMomXOp r' s ħ ϑ B ∧
        polyStarMul r ϑ (X 0) (X 1) ≠ polyStarMul r ϑ (X 1) (X 0) ∧
        starActionPoly r ϑ (X 0) = ncPosXOp r ħ ϑ ∧
        starActionPoly r ϑ (X 1) = ncPosYOp r ħ ϑ ∧
        (∀ F : MvPolynomial (Fin 2) ℂ, starActionPoly r ϑ F ≠ momXOp ħ) ∧
        polyStarTransition r r' ϑ (X 0 * X 1) ≠ X 0 * X 1 ∧
        bayenFlatoSchwartzEquiv r r' ϑ
            (starActionPoly r ϑ (X 0 * X 1) (SchwartzMap.hermitePiSchwartz 2 0)) =
          starActionPoly r' ϑ (polyStarTransition r r' ϑ (X 0 * X 1))
            (bayenFlatoSchwartzEquiv r r' ϑ (SchwartzMap.hermitePiSchwartz 2 0)) ∧
        ‖bayenFlatoL2Equiv r r' ϑ ((SchwartzMap.hermitePiSchwartz 2 0).toLp 2)‖ =
          ‖(SchwartzMap.hermitePiSchwartz 2 0).toLp 2‖ ∧
        0 < ‖(SchwartzMap.hermitePiSchwartz 2 0).toLp 2‖ := by
  have hdisc : 0 < ncDisc (1 / 2) 1 1 1 3 := by rw [ncDisc_half]; norm_num
  have hψ0 : SchwartzMap.hermitePiSchwartz 2 0 ≠ 0 := SchwartzMap.hermitePiSchwartz_zero_ne_zero 2
  have hcomm_ne : ⁅twoParamKinMomXOp (1 / 2) (1 / 3) 1 1 3,
      twoParamKinMomYOp (1 / 2) (1 / 3) 1 1 3⁆ (SchwartzMap.hermitePiSchwartz 2 0) ≠ 0 := by
    rw [twoParamKinMomXOp_comm_twoParamKinMomYOp one_ne_zero]
    simp only [smul_apply, one_apply_eq_self, ne_eq, smul_eq_zero]
    push Not
    exact ⟨mul_ne_zero Complex.I_ne_zero (by norm_num), hψ0⟩
  have hpoly_ne : polyStarMul (1 / 2) 1 (X 0) (X 1) ≠ polyStarMul (1 / 2) 1 (X 1) (X 0) := by
    intro heq
    have hsub : polyStarMul (1 / 2) 1 (X 0) (X 1) - polyStarMul (1 / 2) 1 (X 1) (X 0) = 0 :=
      sub_eq_zero.mpr heq
    rw [polyStarComm_X_zero_X_one] at hsub
    have h0 := congrArg (MvPolynomial.aeval (fun _ : Fin 2 ↦ (0 : ℂ))) hsub
    simp [Complex.I_ne_zero] at h0
  have htrans_ne : polyStarTransition (1 / 2) 1 1 (X 0 * X 1) ≠ X 0 * X 1 := by
    intro heq
    have hev := congrArg (MvPolynomial.aeval (fun _ : Fin 2 ↦ (0 : ℂ))) heq
    rw [polyStarTransition_eq_sum_range (1 / 2) 1 1 (N := 3)
      ((totalDegree_mul _ _).trans_lt (by simp [totalDegree_X])),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hev
    have h1 : (pderiv (R := ℂ) (1 : Fin 2)) (X 0 * X 1) = X 0 := by
      rw [pderiv_mul, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_mul, zero_add,
        pderiv_X_self, mul_one]
    have hxy1 : (pderiv (R := ℂ) (0 : Fin 2)) ((pderiv (R := ℂ) (1 : Fin 2)) (X 0 * X 1)) = 1 := by
      rw [h1, pderiv_X_self]
    have hxy2 : (pderiv (R := ℂ) (0 : Fin 2))^[2] ((pderiv (R := ℂ) (1 : Fin 2))^[2]
        (X 0 * X 1)) = 0 := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1,
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), map_zero]
    simp_rw [Function.iterate_zero_apply, Function.iterate_one] at hev
    rw [hxy1, hxy2] at hev
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, pow_one,
      Nat.factorial_one, smul_zero, add_zero, map_add, map_mul, aeval_X, mul_zero,
      map_smul, map_one, smul_eq_mul, mul_one, zero_add] at hev
    have hnz : Complex.I * (((1 / 2 : ℝ) - 1 : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero ?_
      norm_num
    exact hnz hev
  have hnorm_pos : 0 < ‖(SchwartzMap.hermitePiSchwartz 2 0).toLp 2‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ hψ0 ?_
    have hz : (0 : 𝓢(Plane2D, ℂ)).toLp 2 (volume : Measure Plane2D) = 0 :=
      (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).map_zero
    exact SchwartzMap.injective_toLp 2 volume (h0.trans hz.symm)
  have hpos_ne := twoParamPosXOp_ne_of_ne (s := 1 / 3) (s' := 1 / 2) one_ne_zero one_ne_zero
    (by norm_num)
  have hkm_ne := twoParamKinMomXOp_ne_of_ne (r := 1 / 2) (r' := 1) (s := 1 / 3) (s' := 1 / 3)
    (ħ := 1) (ϑ := 1) (B := 3) one_ne_zero (by norm_num) (by norm_num)
  have hst0 := starActionPoly_X_zero_eq_ncPosXOp (1 / 2) (ϑ := 1) one_ne_zero
  have hst1 := starActionPoly_X_one_eq_ncPosYOp (1 / 2) (ϑ := 1) one_ne_zero
  have hno : ∀ F : MvPolynomial (Fin 2) ℂ, starActionPoly (1 / 2) 1 F ≠ momXOp 1 :=
    fun F ↦ no_poly_starAction_momXOp (1 / 2) 1 one_ne_zero F
  have hinter := bayenFlatoSchwartzEquiv_starActionPoly (1 / 2) 1 1 (X 0 * X 1)
    (SchwartzMap.hermitePiSchwartz 2 0)
  have hL2 := (bayenFlatoL2Equiv (1 / 2) 1 1).norm_map
    ((SchwartzMap.hermitePiSchwartz 2 0).toLp 2)
  exact ⟨1 / 2, 1, 1 / 3, 1, 1, 1, 3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, one_pos, hdisc,
    hcomm_ne, hpos_ne, hkm_ne, hpoly_ne, hst0, hst1, hno, htrans_ne, hinter, hL2, hnorm_pos⟩

end NonVacuity

end Papers.arxiv_2211_07192
