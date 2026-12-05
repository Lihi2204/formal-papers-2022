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

public import PaperLib.Analysis.Distribution.SchwartzSpace.TensorProduct
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import Papers.arxiv_2211_07192.SchwartzOperators
public import TauCeti.Analysis.InnerProductSpace.L2.Product
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.HilbertBasis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Basis
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Parseval

/-!
# Unitary Transformations and Model Oscillator for the Noncommutative Landau Problem

This module constructs the isometric `L²` bridges, the 2D Hermite eigenbasis `planeHermiteBasis`,
the self-adjoint model oscillator `oscXOperator = (-∂_x² + x²) ⊗ I` on `L²(Plane2D, ℂ)`, and the
explicit Schwartz/L² unitary equivalences (gauge phase, determinant-scaled linear changes of
variables, and partial Fourier transform in `y`) used to reduce the noncommutative Landau
Hamiltonian in `Papers.arxiv_2211_07192.LandauSpectrum`.

## Main declarations

* `Papers.arxiv_2211_07192.denseRange_toLpCLM_plane`,
  `Papers.arxiv_2211_07192.mapHilbertBasis_apply`: density of `𝓢(Plane2D, ℂ)` in
  `Lp ℂ 2 (volume : Measure Plane2D)` and Hilbert-basis transport.
* `Papers.arxiv_2211_07192.planePiL2Equiv`, `Papers.arxiv_2211_07192.planeHermiteBasis`:
  isometric identification of `L²(ℝ², ℂ)` with `L²(Plane2D, ℂ)` and the 2D Hermite Hilbert basis.
* `Papers.arxiv_2211_07192.oscXSchwartzOp`, `Papers.arxiv_2211_07192.oscXOperator`,
  `Papers.arxiv_2211_07192.isSelfAdjoint_oscXOperator`,
  `Papers.arxiv_2211_07192.mem_oscXOperator_domain_of_schwartz`,
  `Papers.arxiv_2211_07192.oscXOperator_apply_schwartz`: model harmonic oscillator
  `(-∂_x² + x²) ⊗ I` on `𝓢(Plane2D, ℂ)` and `Lp ℂ 2 (volume : Measure Plane2D)`.
* `Papers.arxiv_2211_07192.gaugePhaseSchwartz`, `Papers.arxiv_2211_07192.gaugePhaseL2`,
  `Papers.arxiv_2211_07192.gaugePhaseL2_toLp`: unitary gauge phase
  `ψ(x, y) ↦ exp(i α x y) ψ(x, y)` and its intertwining with `posXOp`, `posYOp`, `partialXOp`,
  `partialYOp`, `momXOp`, `momYOp`.
* `Papers.arxiv_2211_07192.linearRescaleSchwartz`,
  `Papers.arxiv_2211_07192.linearRescaleL2`, `Papers.arxiv_2211_07192.linearRescaleL2_toLp`,
  `Papers.arxiv_2211_07192.upperTriPlaneEquiv`, `Papers.arxiv_2211_07192.dilationEquiv`,
  `Papers.arxiv_2211_07192.shearEquiv`, `Papers.arxiv_2211_07192.xScaleEquiv`:
  determinant-scaled linear changes of variables and their intertwining laws.
* `Papers.arxiv_2211_07192.planeProdL2Equiv`,
  `Papers.arxiv_2211_07192.planeTwoPiHermiteBasis`,
  `Papers.arxiv_2211_07192.lpDiagUnitaryEquiv`,
  `Papers.arxiv_2211_07192.partialFourierYL2`,
  `Papers.arxiv_2211_07192.partialFourierYSchwartz`,
  `Papers.arxiv_2211_07192.partialFourierYL2_toLp`,
  `Papers.arxiv_2211_07192.partialFourierYL2_symm_toLp`: partial Fourier transform in `y` on
  `𝓢(Plane2D, ℂ)` and `L²(Plane2D, ℂ)` together with its operator intertwining laws.

## Source correspondence

Supports the unitary reduction steps `(3.22)–(3.23)` and `(3.32)–(3.35)` of
`main.tex` by isolating the model oscillator, gauge phase,
linear rescalings, and partial Fourier transform.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_07192

open Complex MeasureTheory SchwartzMap
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace LineDeriv SchwartzMap

section Helpers

/-- Density of `𝓢(Plane2D, ℂ)` in `Lp ℂ 2 (volume : Measure Plane2D)` for complex scalars. -/
theorem denseRange_toLpCLM_plane :
    DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)) := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := Plane2D) (F := ℂ) (μ := volume)
    (p := 2) ENNReal.ofNat_ne_top
  intro f; convert hd f using 2; ext x; simp only [Set.mem_range, SchwartzMap.toLpCLM_apply]

/-- Transport of a Hilbert basis vector along a linear isometry equivalence. -/
theorem mapHilbertBasis_apply {ι H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (b : HilbertBasis ι ℂ H) (U : H ≃ₗᵢ[ℂ] H') (i : ι) :
    (HilbertBasis.ofRepr (U.symm.trans b.repr)) i = U (b i) := by
  classical
  change (U.symm.trans b.repr).symm (lp.single 2 i 1) = U (b i)
  apply (U.symm.trans b.repr).injective; simp [HilbertBasis.repr_self]

private lemma clm_eq_of_hilbertBasis {ι H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (b : HilbertBasis ι ℂ H₁) (Φ₁ Φ₂ : H₁ →L[ℂ] H₂) (h : ∀ i, Φ₁ (b i) = Φ₂ (b i))
    (x : H₁) : Φ₁ x = Φ₂ x := by
  have h1 := Φ₁.hasSum (b.hasSum_repr x)
  have h2 := Φ₂.hasSum (b.hasSum_repr x)
  have heq : (fun i ↦ Φ₁ (b.repr x i • b i)) = fun i ↦ Φ₂ (b.repr x i • b i) :=
    funext fun i ↦ by rw [map_smul, map_smul, h i]
  exact (heq ▸ h1).unique h2

end Helpers

section ModelOscillator

/-- Isometric identification between `L²(Measure.pi (Fin 2 → ℝ), ℂ)` and `L²(Plane2D, ℂ)`. -/
noncomputable def planePiL2Equiv :
    Lp ℂ 2 (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure Plane2D) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (PiLp.volume_preserving_ofLp (Fin 2)) (PiLp.volume_preserving_toLp (Fin 2))
    (Filter.Eventually.of_forall fun _ ↦ rfl)

theorem planePiL2Equiv_def :
    planePiL2Equiv =
      Lp.compMeasurePreservingₗᵢEquiv ℂ
        (PiLp.volume_preserving_ofLp (Fin 2)) (PiLp.volume_preserving_toLp (Fin 2))
        (Filter.Eventually.of_forall fun _ ↦ rfl) := rfl

theorem planePiL2Equiv_coeFn_ae
    (f : Lp ℂ 2 (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))) :
    (planePiL2Equiv f : Plane2D → ℂ) =ᵐ[volume] fun p ↦ f (WithLp.ofLp p) := by
  rw [planePiL2Equiv_def]
  exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (PiLp.volume_preserving_ofLp (Fin 2)) (PiLp.volume_preserving_toLp (Fin 2))
    (Filter.Eventually.of_forall fun _ ↦ rfl) f

/-- The two-dimensional Hermite Hilbert basis of `Lp ℂ 2 (volume : Measure Plane2D)`. -/
noncomputable def planeHermiteBasis :
    HilbertBasis (Fin 2 → ℕ) ℂ (Lp ℂ 2 (volume : Measure Plane2D)) :=
  HilbertBasis.ofRepr (planePiL2Equiv.symm.trans (TauCeti.hermiteFunctionPiBasis ℂ (Fin 2)).repr)

@[simp]
theorem planeHermiteBasis_apply (α : Fin 2 → ℕ) :
    planeHermiteBasis α = (SchwartzMap.hermitePiSchwartz 2 α).toLp 2 := by
  rw [planeHermiteBasis, mapHilbertBasis_apply]
  apply Lp.ext
  have hcoord := (PiLp.volume_preserving_ofLp (Fin 2)).quasiMeasurePreserving.ae_eq_comp
    (TauCeti.coeFn_hermiteFunctionPiBasis ℂ (Fin 2) α)
  filter_upwards [planePiL2Equiv_coeFn_ae (TauCeti.hermiteFunctionPiBasis ℂ (Fin 2) α),
    hcoord, (SchwartzMap.hermitePiSchwartz 2 α).coeFn_toLp 2 volume] with p h1 h2 h3
  rw [h1]; simp only [Function.comp_apply, RCLike.algebraMap_eq_ofReal] at h2
  rw [h2, h3, SchwartzMap.hermitePiSchwartz_apply]; rfl

theorem planeHermiteBasis_repr_apply
    (f : Lp ℂ 2 (volume : Measure Plane2D)) (α : Fin 2 → ℕ) :
    planeHermiteBasis.repr f α = ⟪(SchwartzMap.hermitePiSchwartz 2 α).toLp 2, f⟫_ℂ := by
  rw [HilbertBasis.repr_apply_apply, planeHermiteBasis_apply]

/-- Model one-dimensional harmonic oscillator `(-∂_x² + x²) ⊗ I` on `𝓢(Plane2D, ℂ)`. -/
noncomputable def oscXSchwartzOp : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  -(partialXOp.comp partialXOp) + posXOp.comp posXOp

theorem oscXSchwartzOp_def :
    oscXSchwartzOp = -(partialXOp.comp partialXOp) + posXOp.comp posXOp := rfl

@[simp]
theorem oscXSchwartzOp_apply (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    oscXSchwartzOp ψ p = -∂_{eX} (∂_{eX} ψ) p + (p 0 : ℂ) ^ 2 * ψ p := by
  rw [oscXSchwartzOp_def, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, add_apply, neg_apply, partialXOp_apply_eq,
    partialXOp_apply_eq, posXOp_apply, posXOp_apply]
  ring

private lemma partialXOp_of_prod_coord {u v : ℝ → ℝ} {u' : ℝ} (p : Plane2D)
    (hu : HasDerivAt u u' (p 0)) (ψ : 𝓢(Plane2D, ℂ))
    (hψ : ∀ q : Plane2D, ψ q = (u (q 0) : ℂ) * (v (q 1) : ℂ)) :
    ∂_{eX} ψ p = ((u' * v (p 1) : ℝ) : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply]
  have h1 : HasDerivAt (fun t : ℝ ↦ (u (p 0 + t) : ℂ)) (u' : ℂ) 0 := by
    have hu0 : HasDerivAt u u' (p 0 + 0) := by simpa only [add_zero] using hu
    simpa using (hu0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (p 0))).ofReal_comp
  have hline : HasLineDerivAt ℝ (⇑ψ) ((u' : ℂ) * (v (p 1) : ℂ)) p eX := by
    rw [HasLineDerivAt]
    have heq : (fun t : ℝ ↦ ψ (p + t • eX)) =
        fun t : ℝ ↦ (u (p 0 + t) : ℂ) * (v (p 1) : ℂ) := funext fun t ↦ by
      rw [hψ]; simp [eX_apply_zero, eX_apply_one]
    rw [heq]; exact h1.mul_const (v (p 1) : ℂ)
  rw [hline.lineDeriv]; push_cast; rfl

/-- Every 2D Hermite Schwartz function `hermitePiSchwartz 2 α` is an eigenfunction of
`oscXSchwartzOp` with eigenvalue `2 * (α 0) + 1`. -/
@[simp]
theorem oscXSchwartzOp_hermitePiSchwartz (α : Fin 2 → ℕ) :
    oscXSchwartzOp (SchwartzMap.hermitePiSchwartz 2 α) =
      ((2 * (α 0 : ℝ) + 1 : ℝ) : ℂ) • SchwartzMap.hermitePiSchwartz 2 α := by
  ext p
  have h1 (q : Plane2D) : ∂_{eX} (SchwartzMap.hermitePiSchwartz 2 α) q =
      ((deriv (TauCeti.hermiteFunction (α 0)) (q 0) *
        TauCeti.hermiteFunction (α 1) (q 1) : ℝ) : ℂ) :=
    partialXOp_of_prod_coord q
      (TauCeti.hasDerivAt_hermiteFunction (α 0) (q 0)).differentiableAt.hasDerivAt
      (SchwartzMap.hermitePiSchwartz 2 α) (fun r ↦ by
        simp [SchwartzMap.hermitePiSchwartz_apply, Fin.prod_univ_two])
  have h2 : ∂_{eX} (∂_{eX} (SchwartzMap.hermitePiSchwartz 2 α)) p =
      ((deriv (deriv (TauCeti.hermiteFunction (α 0))) (p 0) *
        TauCeti.hermiteFunction (α 1) (p 1) : ℝ) : ℂ) :=
    partialXOp_of_prod_coord p
      (TauCeti.hasDerivAt_deriv_hermiteFunction (α 0) (p 0)).differentiableAt.hasDerivAt
      (∂_{eX} (SchwartzMap.hermitePiSchwartz 2 α)) (fun r ↦ by rw [h1 r]; push_cast; rfl)
  rw [oscXSchwartzOp_apply, h2, smul_apply, smul_eq_mul,
    SchwartzMap.hermitePiSchwartz_apply, Fin.prod_univ_two]
  have hosc := congrArg (fun r : ℝ ↦ (r : ℂ)) (TauCeti.hermiteFunction_oscillator (α 0) (p 0))
  push_cast at hosc ⊢
  linear_combination (TauCeti.hermiteFunction (α 1) (p 1) : ℂ) * hosc

private lemma neg_partialXOp_sq_eq_momXOp_sq :
    -(partialXOp.comp partialXOp) = (momXOp 1).comp (momXOp 1) := by
  rw [momXOp_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
  simp only [Complex.ofReal_one, mul_one, neg_mul, mul_neg, neg_neg, Complex.I_mul_I, neg_smul,
    one_smul]

/-- Formal `L²` symmetry of `oscXSchwartzOp` on `𝓢(Plane2D, ℂ)`. -/
theorem oscXSchwartzOp_inner_symm (f g : 𝓢(Plane2D, ℂ)) :
    ⟪(oscXSchwartzOp f).toLp 2, g.toLp 2⟫_ℂ = ⟪f.toLp 2, (oscXSchwartzOp g).toLp 2⟫_ℂ := by
  have hadd (u : 𝓢(Plane2D, ℂ)) :
      (oscXSchwartzOp u).toLp 2 (volume : Measure Plane2D) =
        ((momXOp 1) ((momXOp 1) u)).toLp 2 (volume : Measure Plane2D) +
          (posXOp (posXOp u)).toLp 2 (volume : Measure Plane2D) := by
    change (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)) (oscXSchwartzOp u) = _
    rw [oscXSchwartzOp_def, neg_partialXOp_sq_eq_momXOp_sq]; rfl
  rw [hadd f, hadd g, inner_add_left, inner_add_right,
    momXOp_inner_symm 1 (momXOp 1 f) g, momXOp_inner_symm 1 f (momXOp 1 g),
    posXOp_inner_symm (posXOp f) g, posXOp_inner_symm f (posXOp g)]

/-- Self-adjoint model harmonic oscillator `(-∂_x² + x²) ⊗ I` on
`Lp ℂ 2 (volume : Measure Plane2D)`, diagonalized in `planeHermiteBasis` with eigenvalues
`2 * (α 0) + 1`. -/
noncomputable def oscXOperator :
    Lp ℂ 2 (volume : Measure Plane2D) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure Plane2D) :=
  LinearPMap.unitaryConj planeHermiteBasis.repr.symm
    (MeasureTheory.lpDiagonalOp fun α : Fin 2 → ℕ ↦ ((2 * (α 0 : ℝ) + 1 : ℝ) : ℂ))

theorem oscXOperator_def :
    oscXOperator =
      LinearPMap.unitaryConj planeHermiteBasis.repr.symm
        (MeasureTheory.lpDiagonalOp fun α : Fin 2 → ℕ ↦ ((2 * (α 0 : ℝ) + 1 : ℝ) : ℂ)) := rfl

/-- `oscXOperator` is self-adjoint on `Lp ℂ 2 (volume : Measure Plane2D)`. -/
theorem isSelfAdjoint_oscXOperator : IsSelfAdjoint oscXOperator :=
  (MeasureTheory.isSelfAdjoint_hilbertBasis_diagonalOp_iff planeHermiteBasis _).mpr
    fun _ ↦ Complex.ofReal_im _

private lemma oscX_schwartz_coord (ψ : 𝓢(Plane2D, ℂ)) (α : Fin 2 → ℕ) :
    ((2 * (α 0 : ℝ) + 1 : ℝ) : ℂ) *
        planeHermiteBasis.repr (ψ.toLp 2 (volume : Measure Plane2D)) α =
      planeHermiteBasis.repr ((oscXSchwartzOp ψ).toLp 2 (volume : Measure Plane2D)) α := by
  rw [planeHermiteBasis_repr_apply, planeHermiteBasis_repr_apply, ← oscXSchwartzOp_inner_symm,
    oscXSchwartzOp_hermitePiSchwartz,
    show (((2 * (α 0 : ℝ) + 1 : ℝ) : ℂ) • SchwartzMap.hermitePiSchwartz 2 α).toLp 2
        (volume : Measure Plane2D) =
      ((2 * (α 0 : ℝ) + 1 : ℝ) : ℂ) •
        (SchwartzMap.hermitePiSchwartz 2 α).toLp 2 (volume : Measure Plane2D) from rfl,
    inner_smul_left, Complex.conj_ofReal]

/-- Every planar Schwartz function `ψ` lies in `oscXOperator.domain`. -/
theorem mem_oscXOperator_domain_of_schwartz (ψ : 𝓢(Plane2D, ℂ)) :
    ψ.toLp 2 (volume : Measure Plane2D) ∈ oscXOperator.domain := by
  rw [oscXOperator_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  have hsum := ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
    (lp.memℓp (planeHermiteBasis.repr ((oscXSchwartzOp ψ).toLp 2 (volume : Measure Plane2D)))))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
  refine hsum.congr fun α ↦ ?_
  rw [← oscX_schwartz_coord ψ α, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `oscXOperator` acts on every Schwartz function `ψ` as `oscXSchwartzOp ψ`. -/
theorem oscXOperator_apply_schwartz (ψ : 𝓢(Plane2D, ℂ)) :
    oscXOperator ⟨ψ.toLp 2 (volume : Measure Plane2D), mem_oscXOperator_domain_of_schwartz ψ⟩ =
      (oscXSchwartzOp ψ).toLp 2 (volume : Measure Plane2D) := by
  apply planeHermiteBasis.repr.injective; ext α
  change (planeHermiteBasis.repr
      ((LinearPMap.unitaryConj planeHermiteBasis.repr.symm
        (MeasureTheory.lpDiagonalOp fun β : Fin 2 → ℕ ↦ ((2 * (β 0 : ℝ) + 1 : ℝ) : ℂ)))
        ⟨ψ.toLp 2 (volume : Measure Plane2D), _⟩)) α = _
  rw [LinearPMap.unitaryConj_apply, LinearIsometryEquiv.apply_symm_apply]
  change (MeasureTheory.lpDiagonalOp (fun β : Fin 2 → ℕ ↦ ((2 * (β 0 : ℝ) + 1 : ℝ) : ℂ))
      ⟨planeHermiteBasis.repr (ψ.toLp 2 (volume : Measure Plane2D)),
        _⟩ : lp (fun _ : Fin 2 → ℕ ↦ ℂ) 2) α = _
  rw [MeasureTheory.lpDiagonalOp_apply, oscX_schwartz_coord ψ α]

end ModelOscillator

section GaugePhaseAndLinearRescale

/-- The coordinate product phase `p ↦ exp(i α p₀ p₁)` has temperate growth on `Plane2D`. -/
theorem hasTemperateGrowth_gaugePhase (α : ℝ) :
    Function.HasTemperateGrowth
      (fun p : Plane2D ↦ Complex.exp (Complex.I * (α : ℂ) * (p 0 : ℂ) * (p 1 : ℂ))) := by
  have h0 : Function.HasTemperateGrowth (fun p : Plane2D ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Plane2D →L[ℝ] ℝ).hasTemperateGrowth
  have h1 : Function.HasTemperateGrowth (fun p : Plane2D ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Plane2D →L[ℝ] ℝ).hasTemperateGrowth
  have hpoly : Function.HasTemperateGrowth (fun p : Plane2D ↦ α * p 0 * p 1) := by
    convert ((Function.HasTemperateGrowth.const α).mul h0).mul h1 using 1
  convert Complex.hasTemperateGrowth_exp_mul_I.comp hpoly using 1
  ext p; simp only [Function.comp_apply]; congr 1; push_cast; ring

/-- Unitary gauge phase multiplication `ψ(x, y) ↦ exp(i α x y) ψ(x, y)` on `𝓢(Plane2D, ℂ)`. -/
noncomputable def gaugePhaseSchwartz (α : ℝ) : 𝓢(Plane2D, ℂ) ≃L[ℂ] 𝓢(Plane2D, ℂ) where
  toLinearMap :=
    (SchwartzMap.smulLeftCLM ℂ
      (fun p : Plane2D ↦ Complex.exp (Complex.I * (α : ℂ) * (p 0 : ℂ) * (p 1 : ℂ)))).toLinearMap
  invFun :=
    SchwartzMap.smulLeftCLM ℂ
      (fun p : Plane2D ↦ Complex.exp (Complex.I * ((-α : ℝ) : ℂ) * (p 0 : ℂ) * (p 1 : ℂ)))
  left_inv ψ := by
    ext p
    change SchwartzMap.smulLeftCLM ℂ _ (SchwartzMap.smulLeftCLM ℂ _ ψ) p = ψ p
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_gaugePhase (-α)),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_gaugePhase α), smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    have h0 : Complex.I * ((-α : ℝ) : ℂ) * (p 0 : ℂ) * (p 1 : ℂ) +
        Complex.I * (α : ℂ) * (p 0 : ℂ) * (p 1 : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  right_inv ψ := by
    ext p
    change SchwartzMap.smulLeftCLM ℂ _ (SchwartzMap.smulLeftCLM ℂ _ ψ) p = ψ p
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_gaugePhase α),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_gaugePhase (-α)), smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    have h0 : Complex.I * (α : ℂ) * (p 0 : ℂ) * (p 1 : ℂ) +
        Complex.I * ((-α : ℝ) : ℂ) * (p 0 : ℂ) * (p 1 : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  continuous_toFun :=
    (SchwartzMap.smulLeftCLM ℂ
      (fun p : Plane2D ↦ Complex.exp (Complex.I * (α : ℂ) * (p 0 : ℂ) * (p 1 : ℂ)))).continuous
  continuous_invFun :=
    (SchwartzMap.smulLeftCLM ℂ
      (fun p : Plane2D ↦
        Complex.exp (Complex.I * ((-α : ℝ) : ℂ) * (p 0 : ℂ) * (p 1 : ℂ)))).continuous

@[simp]
theorem gaugePhaseSchwartz_apply (α : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    gaugePhaseSchwartz α ψ p =
      Complex.exp (Complex.I * (α : ℂ) * (p 0 : ℂ) * (p 1 : ℂ)) * ψ p := by
  change SchwartzMap.smulLeftCLM ℂ _ ψ p = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_gaugePhase α), smul_eq_mul]

/-- Gauge phase multiplication preserves the `L²` norm of Schwartz functions. -/
theorem norm_gaugePhaseSchwartz_toLp (α : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    ‖(gaugePhaseSchwartz α ψ).toLp 2 (volume : Measure Plane2D)‖ =
      ‖ψ.toLp 2 (volume : Measure Plane2D)‖ := by
  rw [SchwartzMap.norm_toLp' two_ne_zero ENNReal.ofNat_ne_top,
    SchwartzMap.norm_toLp' two_ne_zero ENNReal.ofNat_ne_top]
  congr 1; refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only; rw [gaugePhaseSchwartz_apply, norm_mul,
    show Complex.I * (α : ℂ) * (p 0 : ℂ) * (p 1 : ℂ) =
      ((α * p 0 * p 1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Unitary gauge phase multiplication on `Lp ℂ 2 (volume : Measure Plane2D)`. -/
noncomputable def gaugePhaseL2 (α : ℝ) :
    Lp ℂ 2 (volume : Measure Plane2D) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane2D) :=
  (gaugePhaseSchwartz α).toLinearEquiv.extendOfIsometry
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
    denseRange_toLpCLM_plane denseRange_toLpCLM_plane
    (fun ψ ↦ show ‖(gaugePhaseSchwartz α ψ).toLp 2 volume‖ = ‖ψ.toLp 2 volume‖ from
      norm_gaugePhaseSchwartz_toLp α ψ)

@[simp]
theorem gaugePhaseL2_toLp (α : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    gaugePhaseL2 α (ψ.toLp 2) = (gaugePhaseSchwartz α ψ).toLp 2 :=
  (gaugePhaseSchwartz α).toLinearEquiv.extendOfIsometry_eq
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
    denseRange_toLpCLM_plane denseRange_toLpCLM_plane _ ψ

theorem gaugePhaseSchwartz_posXOp (α : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    gaugePhaseSchwartz α (posXOp ψ) = posXOp (gaugePhaseSchwartz α ψ) := by
  ext p; simp only [gaugePhaseSchwartz_apply, posXOp_apply]; ring

theorem gaugePhaseSchwartz_posYOp (α : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    gaugePhaseSchwartz α (posYOp ψ) = posYOp (gaugePhaseSchwartz α ψ) := by
  ext p; simp only [gaugePhaseSchwartz_apply, posYOp_apply]; ring

private lemma gaugePhase_lineDeriv_aux (α : ℝ) (ψ : 𝓢(Plane2D, ℂ)) (p v : Plane2D)
    (c : ℂ) (hc : ∀ t : ℝ,
      Complex.I * (α : ℂ) * (((p + t • v) 0 : ℂ)) * (((p + t • v) 1 : ℂ)) =
        Complex.I * (α : ℂ) * (p 0 : ℂ) * (p 1 : ℂ) + c * (t : ℂ)) :
    ∂_{v} (gaugePhaseSchwartz α ψ) p =
      c * gaugePhaseSchwartz α ψ p +
        Complex.exp (Complex.I * (α : ℂ) * (p 0 : ℂ) * (p 1 : ℂ)) * ∂_{v} ψ p := by
  rw [SchwartzMap.lineDerivOp_apply, SchwartzMap.lineDerivOp_apply]
  have h1 : HasDerivAt
      (fun t : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (p 0 : ℂ) * (p 1 : ℂ) + c * (t : ℂ)))
      (c * Complex.exp (Complex.I * (α : ℂ) * (p 0 : ℂ) * (p 1 : ℂ))) 0 := by
    have harg : HasDerivAt
        (fun t : ℝ ↦ Complex.I * (α : ℂ) * (p 0 : ℂ) * (p 1 : ℂ) + c * (t : ℂ)) c 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul c).const_add
        (Complex.I * (α : ℂ) * (p 0 : ℂ) * (p 1 : ℂ))
    simpa [mul_comm] using harg.cexp
  have h2 : HasLineDerivAt ℝ (⇑ψ) (lineDeriv ℝ (⇑ψ) p v) p v :=
    ((SchwartzMap.hasFDerivAt ψ p).hasLineDerivAt v).lineDifferentiableAt.hasLineDerivAt
  have hprod : HasLineDerivAt ℝ (⇑(gaugePhaseSchwartz α ψ))
      (c * gaugePhaseSchwartz α ψ p +
        Complex.exp (Complex.I * (α : ℂ) * (p 0 : ℂ) * (p 1 : ℂ)) * lineDeriv ℝ (⇑ψ) p v) p v := by
    rw [HasLineDerivAt]
    have heq : (fun t : ℝ ↦ gaugePhaseSchwartz α ψ (p + t • v)) =
        fun t : ℝ ↦
          Complex.exp (Complex.I * (α : ℂ) * (p 0 : ℂ) * (p 1 : ℂ) + c * (t : ℂ)) *
            ψ (p + t • v) := funext fun t ↦ by rw [gaugePhaseSchwartz_apply, hc t]
    rw [heq]
    have hm := h1.mul h2
    refine hm.congr_deriv ?_
    simp [gaugePhaseSchwartz_apply]; ring
  exact hprod.lineDeriv

theorem gaugePhaseSchwartz_partialXOp (α : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    gaugePhaseSchwartz α (partialXOp ψ) =
      (partialXOp - (Complex.I * (α : ℂ)) • posYOp) (gaugePhaseSchwartz α ψ) := by
  ext p
  simp only [sub_apply, smul_apply, smul_eq_mul, partialXOp_apply, posYOp_apply,
    gaugePhaseSchwartz_apply]
  rw [gaugePhase_lineDeriv_aux α ψ p eX (Complex.I * (α : ℂ) * (p 1 : ℂ))
    fun t ↦ by simp [eX_apply_zero, eX_apply_one]; ring, gaugePhaseSchwartz_apply]
  ring

theorem gaugePhaseSchwartz_partialYOp (α : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    gaugePhaseSchwartz α (partialYOp ψ) =
      (partialYOp - (Complex.I * (α : ℂ)) • posXOp) (gaugePhaseSchwartz α ψ) := by
  ext p
  simp only [sub_apply, smul_apply, smul_eq_mul, partialYOp_apply, posXOp_apply,
    gaugePhaseSchwartz_apply]
  rw [gaugePhase_lineDeriv_aux α ψ p eY (Complex.I * (α : ℂ) * (p 0 : ℂ))
    fun t ↦ by simp [eY_apply_zero, eY_apply_one]; ring, gaugePhaseSchwartz_apply]
  ring

theorem gaugePhaseSchwartz_momXOp (α ħ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    gaugePhaseSchwartz α (momXOp ħ ψ) =
      (momXOp ħ - ((ħ * α : ℝ) : ℂ) • posYOp) (gaugePhaseSchwartz α ψ) := by
  rw [momXOp_def, smul_apply, map_smul, gaugePhaseSchwartz_partialXOp]
  simp only [sub_apply, smul_apply, smul_sub, smul_smul]
  congr 2; push_cast; ring_nf; rw [Complex.I_sq]; ring

theorem gaugePhaseSchwartz_momYOp (α ħ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    gaugePhaseSchwartz α (momYOp ħ ψ) =
      (momYOp ħ - ((ħ * α : ℝ) : ℂ) • posXOp) (gaugePhaseSchwartz α ψ) := by
  rw [momYOp_def, smul_apply, map_smul, gaugePhaseSchwartz_partialYOp]
  simp only [sub_apply, smul_apply, smul_sub, smul_smul]
  congr 2; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Determinant identity `√|det A⁻¹| * √|det A| = 1` for linear automorphisms of `Plane2D`. -/
theorem sqrt_abs_det_symm_mul (A : Plane2D ≃L[ℝ] Plane2D) :
    Real.sqrt |LinearMap.det (A.symm : Plane2D →ₗ[ℝ] Plane2D)| *
      Real.sqrt |LinearMap.det (A : Plane2D →ₗ[ℝ] Plane2D)| = 1 := by
  rw [← Real.sqrt_mul (abs_nonneg _), ← abs_mul,
    show (A.symm : Plane2D →ₗ[ℝ] Plane2D) = A.toLinearEquiv.symm.toLinearMap from rfl,
    show (A : Plane2D →ₗ[ℝ] Plane2D) = A.toLinearEquiv.toLinearMap from rfl,
    ← LinearMap.det_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
    LinearEquiv.refl_toLinearMap, LinearMap.det_id, abs_one, Real.sqrt_one]

/-- Determinant-scaled linear change of variables `ψ ↦ √|det A| • (ψ ∘ A)` on `𝓢(Plane2D, ℂ)`. -/
noncomputable def linearRescaleSchwartz (A : Plane2D ≃L[ℝ] Plane2D) :
    𝓢(Plane2D, ℂ) ≃L[ℂ] 𝓢(Plane2D, ℂ) where
  toLinearMap :=
    (((Real.sqrt |LinearMap.det (A : Plane2D →ₗ[ℝ] Plane2D)| : ℝ) : ℂ) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A).toLinearMap
  invFun :=
    ⇑(((Real.sqrt |LinearMap.det (A.symm : Plane2D →ₗ[ℝ] Plane2D)| : ℝ) : ℂ) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm)
  left_inv ψ := by
    ext p
    change (((Real.sqrt |LinearMap.det (A.symm : Plane2D →ₗ[ℝ] Plane2D)| : ℝ) : ℂ) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm)
      ((((Real.sqrt |LinearMap.det (A : Plane2D →ₗ[ℝ] Plane2D)| : ℝ) : ℂ) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A) ψ) p = ψ p
    simp only [smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, sqrt_abs_det_symm_mul A, Complex.ofReal_one, one_mul]
  right_inv ψ := by
    ext p
    change (((Real.sqrt |LinearMap.det (A : Plane2D →ₗ[ℝ] Plane2D)| : ℝ) : ℂ) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A)
      ((((Real.sqrt |LinearMap.det (A.symm : Plane2D →ₗ[ℝ] Plane2D)| : ℝ) : ℂ) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm) ψ) p = ψ p
    simp only [smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_comm (Real.sqrt _), sqrt_abs_det_symm_mul A,
      Complex.ofReal_one, one_mul]
  continuous_toFun :=
    (((Real.sqrt |LinearMap.det (A : Plane2D →ₗ[ℝ] Plane2D)| : ℝ) : ℂ) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A).continuous
  continuous_invFun :=
    (((Real.sqrt |LinearMap.det (A.symm : Plane2D →ₗ[ℝ] Plane2D)| : ℝ) : ℂ) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm).continuous

@[simp]
theorem linearRescaleSchwartz_apply (A : Plane2D ≃L[ℝ] Plane2D) (ψ : 𝓢(Plane2D, ℂ))
    (p : Plane2D) :
    linearRescaleSchwartz A ψ p =
      (Real.sqrt |LinearMap.det (A : Plane2D →ₗ[ℝ] Plane2D)| : ℂ) * ψ (A p) := by
  change (((Real.sqrt |LinearMap.det (A : Plane2D →ₗ[ℝ] Plane2D)| : ℝ) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A) ψ p = _
  simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]

/-- Determinant-scaled linear change of variables preserves the `L²` norm of Schwartz functions. -/
theorem norm_linearRescaleSchwartz_toLp (A : Plane2D ≃L[ℝ] Plane2D) (ψ : 𝓢(Plane2D, ℂ)) :
    ‖(linearRescaleSchwartz A ψ).toLp 2 (volume : Measure Plane2D)‖ =
      ‖ψ.toLp 2 (volume : Measure Plane2D)‖ := by
  have hdet0 : LinearMap.det (A : Plane2D →ₗ[ℝ] Plane2D) ≠ 0 :=
    (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  have hd_pos : 0 < |LinearMap.det (A : Plane2D →ₗ[ℝ] Plane2D)| := abs_pos.mpr hdet0
  have hmap : Measure.map A (volume : Measure Plane2D) =
      ENNReal.ofReal |(LinearMap.det (A : Plane2D →ₗ[ℝ] Plane2D))⁻¹| •
        (volume : Measure Plane2D) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Plane2D) hdet0
  have hcov := integral_map_equiv (μ := (volume : Measure Plane2D)) A.toHomeomorph.toMeasurableEquiv
    (fun q : Plane2D ↦ ‖ψ q‖ ^ 2)
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at hcov
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, smul_eq_mul]
    at hcov
  rw [SchwartzMap.norm_toLp' two_ne_zero ENNReal.ofNat_ne_top,
    SchwartzMap.norm_toLp' two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  have hsq : (∫ p : Plane2D, ‖linearRescaleSchwartz A ψ p‖ ^ 2) =
      |LinearMap.det (A : Plane2D →ₗ[ℝ] Plane2D)| * ∫ p : Plane2D, ‖ψ (A p)‖ ^ 2 := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only; rw [linearRescaleSchwartz_apply, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hd_pos.le]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    hsq.trans (by rw [← hcov, ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul])

/-- Unitary determinant-scaled linear change of variables on `Lp ℂ 2 (volume : Measure Plane2D)`. -/
noncomputable def linearRescaleL2 (A : Plane2D ≃L[ℝ] Plane2D) :
    Lp ℂ 2 (volume : Measure Plane2D) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane2D) :=
  (linearRescaleSchwartz A).toLinearEquiv.extendOfIsometry
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
    denseRange_toLpCLM_plane denseRange_toLpCLM_plane
    (fun ψ ↦ show ‖(linearRescaleSchwartz A ψ).toLp 2 volume‖ = ‖ψ.toLp 2 volume‖ from
      norm_linearRescaleSchwartz_toLp A ψ)

@[simp]
theorem linearRescaleL2_toLp (A : Plane2D ≃L[ℝ] Plane2D) (ψ : 𝓢(Plane2D, ℂ)) :
    linearRescaleL2 A (ψ.toLp 2) = (linearRescaleSchwartz A ψ).toLp 2 :=
  (linearRescaleSchwartz A).toLinearEquiv.extendOfIsometry_eq
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).toLinearMap
    denseRange_toLpCLM_plane denseRange_toLpCLM_plane _ ψ

@[simp]
theorem linearRescaleL2_symm_toLp (A : Plane2D ≃L[ℝ] Plane2D) (ψ : 𝓢(Plane2D, ℂ)) :
    (linearRescaleL2 A).symm (ψ.toLp 2) = ((linearRescaleSchwartz A).symm ψ).toLp 2 := by
  apply (linearRescaleL2 A).injective
  rw [LinearIsometryEquiv.apply_symm_apply, linearRescaleL2_toLp,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Invertible upper-triangular linear transformation `(x, y) ↦ (a x + b y, c y)` on `Plane2D`. -/
noncomputable def upperTriPlaneEquiv (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    Plane2D ≃L[ℝ] Plane2D :=
  ({ toFun := fun p ↦ WithLp.toLp 2 ![a * p 0 + b * p 1, c * p 1]
     invFun := fun q ↦ WithLp.toLp 2 ![a⁻¹ * q 0 - (b / (a * c)) * q 1, c⁻¹ * q 1]
     left_inv := fun p ↦ by
       ext i; fin_cases i
       · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
           Matrix.cons_val_fin_one]; field_simp [ha, hc]; ring
       · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
         field_simp [hc]
     right_inv := fun q ↦ by
       ext i; fin_cases i
       · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
           Matrix.cons_val_fin_one]; field_simp [ha, hc]; ring
       · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
         field_simp [hc]
     map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun t p ↦ by ext i; fin_cases i <;> simp <;> ring } :
    Plane2D ≃ₗ[ℝ] Plane2D).toContinuousLinearEquiv

@[simp]
theorem upperTriPlaneEquiv_apply_zero (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) (p : Plane2D) :
    upperTriPlaneEquiv a b c ha hc p 0 = a * p 0 + b * p 1 := rfl

@[simp]
theorem upperTriPlaneEquiv_apply_one (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) (p : Plane2D) :
    upperTriPlaneEquiv a b c ha hc p 1 = c * p 1 := rfl

private lemma linearRescaleSchwartz_lineDerivOp_of_map_eq
    (A : Plane2D ≃L[ℝ] Plane2D) (v : Plane2D) {a : ℝ} (ha : a ≠ 0) (hAv : A v = a • v)
    (ψ : 𝓢(Plane2D, ℂ)) :
    linearRescaleSchwartz A (∂_{v} ψ) = ((a⁻¹ : ℝ) : ℂ) • ∂_{v} (linearRescaleSchwartz A ψ) := by
  have hres (φ : 𝓢(Plane2D, ℂ)) : linearRescaleSchwartz A φ =
      ((Real.sqrt |LinearMap.det (A : Plane2D →ₗ[ℝ] Plane2D)| : ℝ) : ℂ) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A φ := by
    ext p; simp [linearRescaleSchwartz_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  rw [hres ψ, LineDeriv.lineDerivOp_smul, SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,
    hAv, LineDeriv.lineDerivOp_left_smul, ← Complex.coe_smul, map_smul,
    smul_comm ((Real.sqrt |LinearMap.det (A : Plane2D →ₗ[ℝ] Plane2D)| : ℝ) : ℂ) (a : ℂ),
    ← hres (∂_{v} ψ), smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ha, Complex.ofReal_one,
    one_smul]

/-- Uniform spatial dilation `(x, y) ↦ (μ x, μ y)` as a continuous linear equivalence on `Plane2D`.
-/
noncomputable def dilationEquiv {μ : ℝ} (hμ : μ ≠ 0) : Plane2D ≃L[ℝ] Plane2D :=
  upperTriPlaneEquiv μ 0 μ hμ hμ

theorem dilationEquiv_partialXOp {μ : ℝ} (hμ : μ ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) :
    linearRescaleSchwartz (dilationEquiv hμ) (partialXOp ψ) =
      ((μ⁻¹ : ℝ) : ℂ) • partialXOp (linearRescaleSchwartz (dilationEquiv hμ) ψ) :=
  linearRescaleSchwartz_lineDerivOp_of_map_eq (dilationEquiv hμ) eX hμ
    (by ext i; fin_cases i <;> simp [dilationEquiv]) ψ

theorem dilationEquiv_partialYOp {μ : ℝ} (hμ : μ ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) :
    linearRescaleSchwartz (dilationEquiv hμ) (partialYOp ψ) =
      ((μ⁻¹ : ℝ) : ℂ) • partialYOp (linearRescaleSchwartz (dilationEquiv hμ) ψ) :=
  linearRescaleSchwartz_lineDerivOp_of_map_eq (dilationEquiv hμ) eY hμ
    (by ext i; fin_cases i <;> simp [dilationEquiv]) ψ

theorem dilationEquiv_posXOp {μ : ℝ} (hμ : μ ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) :
    linearRescaleSchwartz (dilationEquiv hμ) (posXOp ψ) =
      (μ : ℂ) • posXOp (linearRescaleSchwartz (dilationEquiv hμ) ψ) := by
  ext p; simp only [linearRescaleSchwartz_apply, dilationEquiv, upperTriPlaneEquiv_apply_zero,
    posXOp_apply, smul_apply, smul_eq_mul]; push_cast; ring

theorem dilationEquiv_posYOp {μ : ℝ} (hμ : μ ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) :
    linearRescaleSchwartz (dilationEquiv hμ) (posYOp ψ) =
      (μ : ℂ) • posYOp (linearRescaleSchwartz (dilationEquiv hμ) ψ) := by
  ext p; simp only [linearRescaleSchwartz_apply, dilationEquiv, upperTriPlaneEquiv_apply_one,
    posYOp_apply, smul_apply, smul_eq_mul]; push_cast; ring

/-- Area-preserving shear `(x, k) ↦ (x + s k, k)` on `Plane2D`. -/
noncomputable def shearEquiv (s : ℝ) : Plane2D ≃L[ℝ] Plane2D :=
  upperTriPlaneEquiv 1 s 1 one_ne_zero one_ne_zero

theorem shearEquiv_partialXOp (s : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    linearRescaleSchwartz (shearEquiv s) (partialXOp ψ) =
      partialXOp (linearRescaleSchwartz (shearEquiv s) ψ) := by
  have h := linearRescaleSchwartz_lineDerivOp_of_map_eq (shearEquiv s) eX one_ne_zero
    (by ext i; fin_cases i <;> simp [shearEquiv]) ψ
  rw [partialXOp_apply_eq, partialXOp_apply_eq]; simpa using h

theorem shearEquiv_posXOp (s : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    linearRescaleSchwartz (shearEquiv s) (posXOp ψ) =
      (posXOp + (s : ℂ) • posYOp) (linearRescaleSchwartz (shearEquiv s) ψ) := by
  ext p; simp only [linearRescaleSchwartz_apply, shearEquiv, upperTriPlaneEquiv_apply_zero,
    add_apply, smul_apply, posXOp_apply, posYOp_apply, smul_eq_mul]; push_cast; ring

theorem shearEquiv_posYOp (s : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    linearRescaleSchwartz (shearEquiv s) (posYOp ψ) =
      posYOp (linearRescaleSchwartz (shearEquiv s) ψ) := by
  ext p; simp only [linearRescaleSchwartz_apply, shearEquiv, upperTriPlaneEquiv_apply_one,
    posYOp_apply]; push_cast; ring

/-- Anisotropic `x`-rescaling `(x, k) ↦ (κ x, k)` on `Plane2D`. -/
noncomputable def xScaleEquiv {κ : ℝ} (hκ : κ ≠ 0) : Plane2D ≃L[ℝ] Plane2D :=
  upperTriPlaneEquiv κ 0 1 hκ one_ne_zero

theorem xScaleEquiv_partialXOp {κ : ℝ} (hκ : κ ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) :
    linearRescaleSchwartz (xScaleEquiv hκ) (partialXOp ψ) =
      ((κ⁻¹ : ℝ) : ℂ) • partialXOp (linearRescaleSchwartz (xScaleEquiv hκ) ψ) :=
  linearRescaleSchwartz_lineDerivOp_of_map_eq (xScaleEquiv hκ) eX hκ
    (by ext i; fin_cases i <;> simp [xScaleEquiv]) ψ

theorem xScaleEquiv_posXOp {κ : ℝ} (hκ : κ ≠ 0) (ψ : 𝓢(Plane2D, ℂ)) :
    linearRescaleSchwartz (xScaleEquiv hκ) (posXOp ψ) =
      (κ : ℂ) • posXOp (linearRescaleSchwartz (xScaleEquiv hκ) ψ) := by
  ext p; simp only [linearRescaleSchwartz_apply, xScaleEquiv, upperTriPlaneEquiv_apply_zero,
    posXOp_apply, smul_apply, smul_eq_mul]; push_cast; ring

end GaugePhaseAndLinearRescale

section PartialFourierY

private noncomputable def euclidOneEquivReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  ({ toFun := fun x ↦ x 0
     invFun := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
     left_inv := fun x ↦ by ext i; simp [Fin.eq_zero i]
     right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
     norm_map' := fun x ↦ by
       simp only [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
       exact (Real.sqrt_sq_eq_abs _).symm } :
    EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ)

private noncomputable def schwartzFin1EquivReal :
    𝓢(EuclideanSpace ℝ (Fin 1), ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) where
  toLinearMap :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      euclidOneEquivReal.symm.toContinuousLinearEquiv).toLinearMap
  invFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euclidOneEquivReal.toContinuousLinearEquiv
  left_inv f := by ext x; simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  right_inv g := by ext t; simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  continuous_toFun :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      euclidOneEquivReal.symm.toContinuousLinearEquiv).continuous
  continuous_invFun :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      euclidOneEquivReal.toContinuousLinearEquiv).continuous

private lemma schwartzFin1EquivReal_fourier (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    schwartzFin1EquivReal (𝓕 g) = 𝓕 (schwartzFin1EquivReal g) := by
  ext t
  have hcomp : ⇑(schwartzFin1EquivReal g) = ⇑g ∘ euclidOneEquivReal.symm := rfl
  rw [schwartzFin1EquivReal]
  change 𝓕 g (euclidOneEquivReal.symm t) = 𝓕 (⇑(schwartzFin1EquivReal g)) t
  rw [hcomp, Real.fourier_comp_linearIsometry]; simp [SchwartzMap.fourier_coe]

/-- Unitary identification of `L²(ℝ × ℝ, ℂ)` with `L²(Plane2D, ℂ)`. -/
noncomputable def planeProdL2Equiv :
    Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure Plane2D) :=
  (Lp.compMeasurePreservingₗᵢEquiv ℂ
    (MeasureTheory.measurePreserving_finTwoArrow (volume : Measure ℝ))
    (MeasureTheory.measurePreserving_finTwoArrow (volume : Measure ℝ)).symm
    (Filter.Eventually.of_forall fun _ ↦ rfl)).trans planePiL2Equiv

private lemma planeProdL2Equiv_coeFn_ae
    (f : Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    (planeProdL2Equiv f : Plane2D → ℂ) =ᵐ[volume] fun p ↦ f (p 0, p 1) := by
  have h1 := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (MeasureTheory.measurePreserving_finTwoArrow (volume : Measure ℝ))
    (MeasureTheory.measurePreserving_finTwoArrow (volume : Measure ℝ)).symm
    (Filter.Eventually.of_forall fun _ ↦ rfl) f
  have h2 := (PiLp.volume_preserving_ofLp (Fin 2)).quasiMeasurePreserving.ae_eq_comp h1
  filter_upwards [planePiL2Equiv_coeFn_ae _, h2] with p hp1 hp2
  change (planePiL2Equiv ((Lp.compMeasurePreservingₗᵢEquiv ℂ _ _ _) f) : Plane2D → ℂ) p = _
  rw [hp1]; exact hp2

/-- Product Hilbert basis of `L²(Plane2D, ℂ)` given by `ψ_m(x) Φ_n(y)` where `Φ_n` is the
`2π`-rescaled Hermite eigenbasis of the 1D Fourier transform. -/
noncomputable def planeTwoPiHermiteBasis :
    HilbertBasis (ℕ × ℕ) ℂ (Lp ℂ 2 (volume : Measure Plane2D)) :=
  HilbertBasis.ofRepr
    (planeProdL2Equiv.symm.trans
      (HilbertBasis.prod (TauCeti.hermiteHilbertBasis ℂ) (TauCeti.twoPiHermiteHilbertBasis ℂ)).repr)

/-- Diagonal unitary multiplier on `ℓ²(ι, ℂ)` with unimodular weights `w : ι → ℂ`. -/
noncomputable def lpDiagUnitaryEquiv {ι : Type*} (w : ι → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    lp (fun _ : ι ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2 where
  toFun x := ⟨fun i ↦ w i * x i, by
    change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x)).congr
      fun i ↦ by rw [norm_mul, hw i, one_mul]⟩
  invFun y := ⟨fun i ↦ star (w i) * y i, by
    change Memℓp _ 2; rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp y)).congr
      fun i ↦ by rw [norm_mul, norm_star, hw i, one_mul]⟩
  left_inv x := lp.ext (funext fun i ↦ by
    have hmul : star (w i) * w i = 1 := by
      rw [mul_comm, RCLike.star_def, RCLike.mul_conj, hw i]; simp
    change star (w i) * (w i * x i) = x i; rw [← mul_assoc, hmul, one_mul])
  right_inv y := lp.ext (funext fun i ↦ by
    have hmul : w i * star (w i) = 1 := by
      rw [RCLike.star_def, RCLike.mul_conj, hw i]; simp
    change w i * (star (w i) * y i) = y i; rw [← mul_assoc, hmul, one_mul])
  map_add' _ _ := lp.ext (funext fun _ ↦ mul_add _ _ _)
  map_smul' c x := lp.ext (funext fun i ↦ by change w i * (c * x i) = c * (w i * x i); ring)
  norm_map' x := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    refine Real.rpow_left_injOn hpos.ne' (norm_nonneg _) (norm_nonneg _) ?_
    dsimp only
    rw [lp.norm_rpow_eq_tsum (p := 2) hpos, lp.norm_rpow_eq_tsum (p := 2) hpos]
    refine tsum_congr fun i ↦ ?_
    change ‖w i * x i‖ ^ (2 : ℝ≥0∞).toReal = ‖x i‖ ^ (2 : ℝ≥0∞).toReal
    rw [norm_mul, hw i, one_mul]

private lemma lpDiagUnitaryEquiv_single {ι : Type*} [DecidableEq ι] (w : ι → ℂ)
    (hw : ∀ i, ‖w i‖ = 1) (i : ι) (c : ℂ) :
    lpDiagUnitaryEquiv w hw (lp.single 2 i c) = w i • lp.single 2 i c := by
  ext j
  change w j * lp.single (E := fun _ : ι ↦ ℂ) 2 i c j =
    (w i • lp.single (E := fun _ : ι ↦ ℂ) 2 i c) j
  rw [lp.single_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne j i with rfl | hne
  · simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne hne]

/-- Partial Fourier transform in the `y`-coordinate on `Lp ℂ 2 (volume : Measure Plane2D)`,
defined by conjugating the diagonal unitary `(m, n) ↦ (-i)^n` on `planeTwoPiHermiteBasis`. -/
noncomputable def partialFourierYL2 :
    Lp ℂ 2 (volume : Measure Plane2D) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane2D) :=
  (planeTwoPiHermiteBasis.repr.trans
    (lpDiagUnitaryEquiv (fun mn : ℕ × ℕ ↦ (-Complex.I) ^ mn.2) fun mn ↦ by simp)).trans
    planeTwoPiHermiteBasis.repr.symm

@[simp]
theorem partialFourierYL2_basis (m n : ℕ) :
    partialFourierYL2 (planeTwoPiHermiteBasis (m, n)) =
      (-Complex.I) ^ n • planeTwoPiHermiteBasis (m, n) := by
  classical
  simp only [partialFourierYL2, LinearIsometryEquiv.trans_apply, HilbertBasis.repr_self,
    lpDiagUnitaryEquiv_single, map_smul, HilbertBasis.repr_symm_single]

/-- Partial Fourier transform in the `y`-coordinate on `𝓢(Plane2D, ℂ)`, built via the completed
projective tensor product isomorphism `completedProjectiveTensorCLE 1 1`. -/
noncomputable def partialFourierYSchwartz : 𝓢(Plane2D, ℂ) ≃L[ℂ] 𝓢(Plane2D, ℂ) :=
  let F := LocallyConvex.CompletedProjectiveTensor.map
    (ContinuousLinearMap.id ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
    (FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
  let FInv := LocallyConvex.CompletedProjectiveTensor.map
    (ContinuousLinearMap.id ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
    (FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
  { toLinearMap :=
      ((SchwartzMap.completedProjectiveTensorCLE 1 1).toContinuousLinearMap.comp
        (F.comp
          (SchwartzMap.completedProjectiveTensorCLE 1 1).symm.toContinuousLinearMap)).toLinearMap
    invFun :=
      (SchwartzMap.completedProjectiveTensorCLE 1 1).toContinuousLinearMap.comp
        (FInv.comp (SchwartzMap.completedProjectiveTensorCLE 1 1).symm.toContinuousLinearMap)
    left_inv := fun ψ ↦ by
      have hcomp : FInv.comp F = ContinuousLinearMap.id ℂ _ :=
        LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext fun f g ↦ by simp [F, FInv]
      change ((SchwartzMap.completedProjectiveTensorCLE 1 1).toContinuousLinearMap.comp
        (FInv.comp (SchwartzMap.completedProjectiveTensorCLE 1 1).symm.toContinuousLinearMap))
          (((SchwartzMap.completedProjectiveTensorCLE 1 1).toContinuousLinearMap.comp
            (F.comp (SchwartzMap.completedProjectiveTensorCLE 1 1).symm.toContinuousLinearMap))
            ψ) = ψ
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
      have hpt := DFunLike.congr_fun hcomp ((SchwartzMap.completedProjectiveTensorCLE 1 1).symm ψ)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hpt
      rw [hpt, ContinuousLinearEquiv.apply_symm_apply]
    right_inv := fun ψ ↦ by
      have hcomp : F.comp FInv = ContinuousLinearMap.id ℂ _ :=
        LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext fun f g ↦ by simp [F, FInv]
      change ((SchwartzMap.completedProjectiveTensorCLE 1 1).toContinuousLinearMap.comp
        (F.comp (SchwartzMap.completedProjectiveTensorCLE 1 1).symm.toContinuousLinearMap))
          (((SchwartzMap.completedProjectiveTensorCLE 1 1).toContinuousLinearMap.comp
            (FInv.comp (SchwartzMap.completedProjectiveTensorCLE 1 1).symm.toContinuousLinearMap))
            ψ) = ψ
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
      have hpt := DFunLike.congr_fun hcomp ((SchwartzMap.completedProjectiveTensorCLE 1 1).symm ψ)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hpt
      rw [hpt, ContinuousLinearEquiv.apply_symm_apply]
    continuous_toFun := ((SchwartzMap.completedProjectiveTensorCLE 1 1).toContinuousLinearMap.comp
      (F.comp (SchwartzMap.completedProjectiveTensorCLE 1 1).symm.toContinuousLinearMap)).continuous
    continuous_invFun := ContinuousLinearMap.continuous _ }

@[simp]
theorem partialFourierYSchwartz_tensorMul (f g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    partialFourierYSchwartz (SchwartzMap.tensorMul f g) = SchwartzMap.tensorMul f (𝓕 g) := by
  change (SchwartzMap.completedProjectiveTensorCLE 1 1)
    (LocallyConvex.CompletedProjectiveTensor.map
      (ContinuousLinearMap.id ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
      (FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
      ((SchwartzMap.completedProjectiveTensorCLE 1 1).symm (SchwartzMap.tensorMul f g))) = _
  rw [← SchwartzMap.completedProjectiveTensorCLE_tmul 1 1 f g,
    ContinuousLinearEquiv.symm_apply_apply]
  simp only [LocallyConvex.CompletedProjectiveTensor.map_tmul, ContinuousLinearMap.id_apply,
    FourierTransform.fourierCLM_apply, SchwartzMap.completedProjectiveTensorCLE_tmul]

private lemma tensorMul_plane2D_apply (f g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (p : Plane2D) :
    SchwartzMap.tensorMul f g p =
      f (WithLp.toLp 2 fun _ : Fin 1 ↦ p 0) * g (WithLp.toLp 2 fun _ : Fin 1 ↦ p 1) := by
  rw [SchwartzMap.tensorMul_apply]; congr 2 <;> ext i <;> simp [Fin.eq_zero i]

private lemma tensorMul_toLp_eq_planeProdL2Equiv
    (f g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    (SchwartzMap.tensorMul f g).toLp 2 (volume : Measure Plane2D) =
      planeProdL2Equiv (Lp.prodMul
        ((schwartzFin1EquivReal f).toLp 2 (volume : Measure ℝ))
        ((schwartzFin1EquivReal g).toLp 2 (volume : Measure ℝ))) := by
  apply Lp.ext
  have h1 := ((MeasureTheory.measurePreserving_finTwoArrow (volume : Measure ℝ)).comp
    (PiLp.volume_preserving_ofLp (Fin 2))).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_prodMul
      ((schwartzFin1EquivReal f).toLp 2 (volume : Measure ℝ))
      ((schwartzFin1EquivReal g).toLp 2 (volume : Measure ℝ)))
  have hf1 : ∀ᵐ p : Plane2D ∂volume,
      ((schwartzFin1EquivReal f).toLp 2 (volume : Measure ℝ)) (p 0) =
        f (WithLp.toLp 2 fun _ ↦ p 0) :=
    ((Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 ↦ (volume : Measure ℝ)) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 2)).quasiMeasurePreserving).ae_eq_comp
      ((schwartzFin1EquivReal f).coeFn_toLp 2 volume)
  have hg1 : ∀ᵐ p : Plane2D ∂volume,
      ((schwartzFin1EquivReal g).toLp 2 (volume : Measure ℝ)) (p 1) =
        g (WithLp.toLp 2 fun _ ↦ p 1) :=
    ((Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 ↦ (volume : Measure ℝ)) 1).comp
      (PiLp.volume_preserving_ofLp (Fin 2)).quasiMeasurePreserving).ae_eq_comp
      ((schwartzFin1EquivReal g).coeFn_toLp 2 volume)
  filter_upwards [(SchwartzMap.tensorMul f g).coeFn_toLp 2 volume,
    planeProdL2Equiv_coeFn_ae _, h1, hf1, hg1] with p hL hR hprod hfp hgp
  rw [hL, hR]
  have hp' : (Lp.prodMul ((schwartzFin1EquivReal f).toLp 2 volume)
        ((schwartzFin1EquivReal g).toLp 2 volume)) (p 0, p 1) =
      ((schwartzFin1EquivReal f).toLp 2 volume) (p 0) *
        ((schwartzFin1EquivReal g).toLp 2 volume) (p 1) := hprod
  rw [hp', hfp, hgp, tensorMul_plane2D_apply]

private lemma partialFourierYL2_planeProdL2Equiv_prodMul
    (F G : Lp ℂ 2 (volume : Measure ℝ)) :
    partialFourierYL2 (planeProdL2Equiv (Lp.prodMul F G)) =
      planeProdL2Equiv (Lp.prodMul F (𝓕 G)) := by
  have hbasis : ∀ m n : ℕ,
      partialFourierYL2
          (planeProdL2Equiv (Lp.prodMul (TauCeti.hermiteHilbertBasis ℂ m)
            (TauCeti.twoPiHermiteHilbertBasis ℂ n))) =
        planeProdL2Equiv (Lp.prodMul (TauCeti.hermiteHilbertBasis ℂ m)
          (𝓕 (TauCeti.twoPiHermiteHilbertBasis ℂ n))) := fun m n ↦ by
    have hmn : planeProdL2Equiv (Lp.prodMul (TauCeti.hermiteHilbertBasis ℂ m)
        (TauCeti.twoPiHermiteHilbertBasis ℂ n)) = planeTwoPiHermiteBasis (m, n) := by
      rw [planeTwoPiHermiteBasis, mapHilbertBasis_apply, HilbertBasis.prod_apply]
    rw [hmn, partialFourierYL2_basis, TauCeti.coe_twoPiHermiteHilbertBasis,
      TauCeti.fourier_twoPiHermiteFunctionLp, Lp.prodMul_smul_right, map_smul, ← hmn,
      TauCeti.coe_twoPiHermiteHilbertBasis]
  have hG : ∀ m : ℕ,
      partialFourierYL2
          (planeProdL2Equiv (Lp.prodMul (TauCeti.hermiteHilbertBasis ℂ m) G)) =
        planeProdL2Equiv (Lp.prodMul (TauCeti.hermiteHilbertBasis ℂ m) (𝓕 G)) := fun m ↦ by
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, Lp.prodMulL_apply,
      FourierTransform.fourierCLM_apply]
      using clm_eq_of_hilbertBasis (TauCeti.twoPiHermiteHilbertBasis ℂ)
        (partialFourierYL2.toLinearIsometry.toContinuousLinearMap.comp
          (planeProdL2Equiv.toLinearIsometry.toContinuousLinearMap.comp
            (Lp.prodMulL (TauCeti.hermiteHilbertBasis ℂ m))))
        (planeProdL2Equiv.toLinearIsometry.toContinuousLinearMap.comp
          ((Lp.prodMulL (TauCeti.hermiteHilbertBasis ℂ m)).comp
            (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℝ)))))
        (fun n ↦ by
          simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometryEquiv.coe_toLinearIsometry, Lp.prodMulL_apply,
            FourierTransform.fourierCLM_apply]
          exact hbasis m n) G
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, ContinuousLinearMap.flip_apply, Lp.prodMulL_apply]
    using clm_eq_of_hilbertBasis (TauCeti.hermiteHilbertBasis ℂ)
      (partialFourierYL2.toLinearIsometry.toContinuousLinearMap.comp
        (planeProdL2Equiv.toLinearIsometry.toContinuousLinearMap.comp (Lp.prodMulL.flip G)))
      (planeProdL2Equiv.toLinearIsometry.toContinuousLinearMap.comp (Lp.prodMulL.flip (𝓕 G)))
      (fun m ↦ by
        simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, ContinuousLinearMap.flip_apply,
          Lp.prodMulL_apply]
        exact hG m) F

/-- Compatibility of `partialFourierYL2` and `partialFourierYSchwartz` on `𝓢(Plane2D, ℂ)`. -/
@[simp]
theorem partialFourierYL2_toLp (ψ : 𝓢(Plane2D, ℂ)) :
    partialFourierYL2 (ψ.toLp 2) = (partialFourierYSchwartz ψ).toLp 2 := by
  let L₁ :
      LocallyConvex.CompletedProjectiveTensor ℂ
          𝓢(EuclideanSpace ℝ (Fin 1), ℂ) 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →L[ℂ]
        Lp ℂ 2 (volume : Measure Plane2D) :=
    partialFourierYL2.toLinearIsometry.toContinuousLinearMap.comp
      ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).comp
        (SchwartzMap.completedProjectiveTensorCLE 1 1).toContinuousLinearMap)
  let L₂ :
      LocallyConvex.CompletedProjectiveTensor ℂ
          𝓢(EuclideanSpace ℝ (Fin 1), ℂ) 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →L[ℂ]
        Lp ℂ 2 (volume : Measure Plane2D) :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Plane2D)).comp
      (partialFourierYSchwartz.toContinuousLinearMap.comp
        (SchwartzMap.completedProjectiveTensorCLE 1 1).toContinuousLinearMap)
  have hL : L₁ = L₂ := by
    refine LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext fun f g ↦ ?_
    change partialFourierYL2 (((SchwartzMap.completedProjectiveTensorCLE 1 1)
        (LocallyConvex.CompletedProjectiveTensor.tmul ℂ _ _ f g)).toLp 2) =
      (partialFourierYSchwartz ((SchwartzMap.completedProjectiveTensorCLE 1 1)
        (LocallyConvex.CompletedProjectiveTensor.tmul ℂ _ _ f g))).toLp 2
    rw [SchwartzMap.completedProjectiveTensorCLE_tmul 1 1 f g,
      partialFourierYSchwartz_tensorMul, tensorMul_toLp_eq_planeProdL2Equiv,
      partialFourierYL2_planeProdL2Equiv_prodMul, SchwartzMap.toLp_fourier_eq,
      ← schwartzFin1EquivReal_fourier, ← tensorMul_toLp_eq_planeProdL2Equiv]
  have hpt := DFunLike.congr_fun hL ((SchwartzMap.completedProjectiveTensorCLE 1 1).symm ψ)
  change partialFourierYL2 (((SchwartzMap.completedProjectiveTensorCLE 1 1)
      ((SchwartzMap.completedProjectiveTensorCLE 1 1).symm ψ)).toLp 2) =
    (partialFourierYSchwartz ((SchwartzMap.completedProjectiveTensorCLE 1 1)
      ((SchwartzMap.completedProjectiveTensorCLE 1 1).symm ψ))).toLp 2 at hpt
  rwa [ContinuousLinearEquiv.apply_symm_apply] at hpt

@[simp]
theorem partialFourierYL2_symm_toLp (ψ : 𝓢(Plane2D, ℂ)) :
    partialFourierYL2.symm (ψ.toLp 2) = (partialFourierYSchwartz.symm ψ).toLp 2 := by
  apply partialFourierYL2.injective
  rw [LinearIsometryEquiv.apply_symm_apply, partialFourierYL2_toLp,
    ContinuousLinearEquiv.apply_symm_apply]

private noncomputable def posOneSchwartz :
    𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ))

private noncomputable def derivOneSchwartz :
    𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
  LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma posOneSchwartz_apply (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
    (x : EuclideanSpace ℝ (Fin 1)) : posOneSchwartz f x = (x 0 : ℂ) * f x := by
  have h0 : Function.HasTemperateGrowth (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 : ℂ)) := by
    convert Complex.ofRealCLM.hasTemperateGrowth.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasTemperateGrowth
    simp
  rw [posOneSchwartz, SchwartzMap.smulLeftCLM_apply_apply h0, smul_eq_mul]

private lemma posXOp_tensorMul (f g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    posXOp (SchwartzMap.tensorMul f g) = SchwartzMap.tensorMul (posOneSchwartz f) g := by
  ext p; rw [posXOp_apply, tensorMul_plane2D_apply, tensorMul_plane2D_apply, posOneSchwartz_apply]
  simp [mul_assoc]

private lemma posYOp_tensorMul (f g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    posYOp (SchwartzMap.tensorMul f g) = SchwartzMap.tensorMul f (posOneSchwartz g) := by
  ext p; rw [posYOp_apply, tensorMul_plane2D_apply, tensorMul_plane2D_apply, posOneSchwartz_apply]
  simp; ring

private lemma partialXOp_tensorMul (f g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    partialXOp (SchwartzMap.tensorMul f g) = SchwartzMap.tensorMul (derivOneSchwartz f) g := by
  ext p; rw [partialXOp_apply, SchwartzMap.lineDerivOp_apply, tensorMul_plane2D_apply]
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ p 0
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hf : HasDerivAt (fun t : ℝ ↦ f (x₀ + t • e₁)) (derivOneSchwartz f x₀) 0 := by
    have hd : HasLineDerivAt ℝ (⇑f) (lineDeriv ℝ (⇑f) x₀ e₁) x₀ e₁ :=
      ((SchwartzMap.hasFDerivAt f x₀).hasLineDerivAt e₁).lineDifferentiableAt.hasLineDerivAt
    rwa [← SchwartzMap.lineDerivOp_apply] at hd
  have hline : HasLineDerivAt ℝ (⇑(SchwartzMap.tensorMul f g))
      (derivOneSchwartz f x₀ * g (WithLp.toLp 2 fun _ : Fin 1 ↦ p 1)) p eX := by
    rw [HasLineDerivAt]
    have heq : (fun t : ℝ ↦ SchwartzMap.tensorMul f g (p + t • eX)) =
        fun t : ℝ ↦ f (x₀ + t • e₁) * g (WithLp.toLp 2 fun _ : Fin 1 ↦ p 1) := funext fun t ↦ by
      rw [tensorMul_plane2D_apply]
      congr 2 <;> ext i <;> simp [x₀, e₁, Fin.eq_zero i, eX_apply_zero, eX_apply_one]
    rw [heq]; exact hf.mul_const _
  exact hline.lineDeriv

private lemma partialYOp_tensorMul (f g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    partialYOp (SchwartzMap.tensorMul f g) = SchwartzMap.tensorMul f (derivOneSchwartz g) := by
  ext p; rw [partialYOp_apply, SchwartzMap.lineDerivOp_apply, tensorMul_plane2D_apply]
  let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ p 1
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hg : HasDerivAt (fun t : ℝ ↦ g (y₀ + t • e₁)) (derivOneSchwartz g y₀) 0 := by
    have hd : HasLineDerivAt ℝ (⇑g) (lineDeriv ℝ (⇑g) y₀ e₁) y₀ e₁ :=
      ((SchwartzMap.hasFDerivAt g y₀).hasLineDerivAt e₁).lineDifferentiableAt.hasLineDerivAt
    rwa [← SchwartzMap.lineDerivOp_apply] at hd
  have hline : HasLineDerivAt ℝ (⇑(SchwartzMap.tensorMul f g))
      (f (WithLp.toLp 2 fun _ : Fin 1 ↦ p 0) * derivOneSchwartz g y₀) p eY := by
    rw [HasLineDerivAt]
    have heq : (fun t : ℝ ↦ SchwartzMap.tensorMul f g (p + t • eY)) =
        fun t : ℝ ↦ f (WithLp.toLp 2 fun _ : Fin 1 ↦ p 0) * g (y₀ + t • e₁) := funext fun t ↦ by
      rw [tensorMul_plane2D_apply]
      congr 2 <;> ext i <;> simp [y₀, e₁, Fin.eq_zero i, eY_apply_zero, eY_apply_one]
    rw [heq]; exact hg.const_mul _
  exact hline.lineDeriv

private lemma smulLeftCLM_inner_e10 (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    SchwartzMap.smulLeftCLM ℂ (inner ℝ · (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) g =
      posOneSchwartz g := by
  ext x
  have hinner : inner ℝ x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = x 0 := by
    simp [PiLp.inner_apply]
  rw [SchwartzMap.smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left _), hinner,
    Complex.real_smul, posOneSchwartz_apply]

private lemma partialFourierYSchwartz_comp_eq (A B : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ))
    (h : ∀ f g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ),
      partialFourierYSchwartz (A (SchwartzMap.tensorMul f g)) =
        B (partialFourierYSchwartz (SchwartzMap.tensorMul f g))) :
    ∀ ψ : 𝓢(Plane2D, ℂ), partialFourierYSchwartz (A ψ) = B (partialFourierYSchwartz ψ) := by
  let L₁ := partialFourierYSchwartz.toContinuousLinearMap.comp
    (A.comp (SchwartzMap.completedProjectiveTensorCLE 1 1).toContinuousLinearMap)
  let L₂ := B.comp (partialFourierYSchwartz.toContinuousLinearMap.comp
    (SchwartzMap.completedProjectiveTensorCLE 1 1).toContinuousLinearMap)
  have hL : L₁ = L₂ := by
    refine LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext fun f g ↦ ?_
    change partialFourierYSchwartz (A ((SchwartzMap.completedProjectiveTensorCLE 1 1) _)) =
      B (partialFourierYSchwartz ((SchwartzMap.completedProjectiveTensorCLE 1 1) _))
    rw [SchwartzMap.completedProjectiveTensorCLE_tmul]; exact h f g
  intro ψ
  have hpt := DFunLike.congr_fun hL ((SchwartzMap.completedProjectiveTensorCLE 1 1).symm ψ)
  change partialFourierYSchwartz (A ((SchwartzMap.completedProjectiveTensorCLE 1 1)
      ((SchwartzMap.completedProjectiveTensorCLE 1 1).symm ψ))) =
    B (partialFourierYSchwartz ((SchwartzMap.completedProjectiveTensorCLE 1 1)
      ((SchwartzMap.completedProjectiveTensorCLE 1 1).symm ψ))) at hpt
  rwa [ContinuousLinearEquiv.apply_symm_apply] at hpt

theorem partialFourierYSchwartz_posXOp (ψ : 𝓢(Plane2D, ℂ)) :
    partialFourierYSchwartz (posXOp ψ) = posXOp (partialFourierYSchwartz ψ) :=
  partialFourierYSchwartz_comp_eq posXOp posXOp (fun f g ↦ by
    rw [posXOp_tensorMul, partialFourierYSchwartz_tensorMul, partialFourierYSchwartz_tensorMul,
      posXOp_tensorMul]) ψ

theorem partialFourierYSchwartz_partialXOp (ψ : 𝓢(Plane2D, ℂ)) :
    partialFourierYSchwartz (partialXOp ψ) = partialXOp (partialFourierYSchwartz ψ) :=
  partialFourierYSchwartz_comp_eq partialXOp partialXOp (fun f g ↦ by
    rw [partialXOp_tensorMul, partialFourierYSchwartz_tensorMul, partialFourierYSchwartz_tensorMul,
      partialXOp_tensorMul]) ψ

theorem partialFourierYSchwartz_momXOp (ħ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    partialFourierYSchwartz (momXOp ħ ψ) = momXOp ħ (partialFourierYSchwartz ψ) := by
  rw [momXOp_def, smul_apply, smul_apply, map_smul, partialFourierYSchwartz_partialXOp]

theorem partialFourierYSchwartz_posYOp (ψ : 𝓢(Plane2D, ℂ)) :
    partialFourierYSchwartz (posYOp ψ) =
      (Complex.I / (2 * Real.pi : ℂ)) • partialYOp (partialFourierYSchwartz ψ) := by
  refine partialFourierYSchwartz_comp_eq posYOp ((Complex.I / (2 * Real.pi : ℂ)) • partialYOp)
    (fun f g ↦ ?_) ψ
  rw [posYOp_tensorMul, partialFourierYSchwartz_tensorMul, partialFourierYSchwartz_tensorMul,
    smul_apply, partialYOp_tensorMul]
  have hdg := SchwartzMap.lineDerivOp_fourier_eq g (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  rw [smulLeftCLM_inner_e10, FourierTransform.fourier_smul] at hdg
  have hfg : ∂_{(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))} (𝓕 g) =
      derivOneSchwartz (𝓕 g) := rfl
  rw [hfg] at hdg
  have hpos : 𝓕 (posOneSchwartz g) = (Complex.I / (2 * Real.pi : ℂ)) • derivOneSchwartz (𝓕 g) := by
    have hmul := congrArg ((Complex.I / (2 * Real.pi : ℂ)) • ·) hdg.symm
    rw [smul_smul, show (Complex.I / (2 * (Real.pi : ℂ))) * -(2 * (Real.pi : ℂ) * Complex.I) = 1 by
      field_simp [Real.pi_ne_zero]; rw [Complex.I_sq]; ring, one_smul] at hmul
    exact hmul
  rw [hpos]; ext p; simp only [SchwartzMap.tensorMul_apply, smul_apply, smul_eq_mul]; ring

theorem partialFourierYSchwartz_partialYOp (ψ : 𝓢(Plane2D, ℂ)) :
    partialFourierYSchwartz (partialYOp ψ) =
      (2 * Real.pi * Complex.I : ℂ) • posYOp (partialFourierYSchwartz ψ) := by
  refine partialFourierYSchwartz_comp_eq partialYOp ((2 * Real.pi * Complex.I : ℂ) • posYOp)
    (fun f g ↦ ?_) ψ
  rw [partialYOp_tensorMul, partialFourierYSchwartz_tensorMul, partialFourierYSchwartz_tensorMul,
    smul_apply, posYOp_tensorMul]
  have hfg : derivOneSchwartz g = ∂_{(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))} g := rfl
  have hfour := SchwartzMap.fourier_lineDerivOp_eq g (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  rw [smulLeftCLM_inner_e10] at hfour
  rw [hfg, hfour]; ext p; simp only [SchwartzMap.tensorMul_apply, smul_apply, smul_eq_mul]; ring

theorem partialFourierYSchwartz_momYOp (ħ : ℝ) (ψ : 𝓢(Plane2D, ℂ)) :
    partialFourierYSchwartz (momYOp ħ ψ) =
      ((2 * Real.pi * ħ : ℝ) : ℂ) • posYOp (partialFourierYSchwartz ψ) := by
  rw [momYOp_def, smul_apply, map_smul, partialFourierYSchwartz_partialYOp, smul_smul]
  congr 1; push_cast; linear_combination -2 * (Real.pi : ℂ) * (ħ : ℂ) * Complex.I_sq

end PartialFourierY

end Papers.arxiv_2211_07192
