module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. P. Singh, Oinam Nilbir Singh, "k^{th}
   order Slant Hankel Operators on the Polydisk", arXiv:2202.09366,
   https://arxiv.org/abs/2202.09366, DOI: https://doi.org/10.1063/5.0137024. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
public import TauCeti.MeasureTheory.Function.Lp.Precomposition
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.LpSeminorm.Multiplier

/-!
# Torus Foundations for Slant Hankel Operators

This module establishes the Fourier basis, `L∞` trigonometric monomials, multiplier norm bounds,
Koopman precomposition operators, Euclidean division equivalences on `ℤⁿ`, and compactness /
shift-periodicity vanishing lemmas on the `n`-dimensional unit additive torus `UnitAddTorus (Fin n)`
equipped with normalized Haar volume.

## Main declarations

* `torusFourierBasis` and `torusFourierBasis_apply`: the orthonormal Fourier basis of `L²(𝕋ⁿ)` for
  the canonical product Haar volume.
* `torusMonomialLInf` and its algebraic and inner-product identities: trigonometric monomials in
  `L∞(𝕋ⁿ)` and their action by multiplication on `L²(𝕋ⁿ)`.
* `eLpNorm_top_le_of_forall_mem_span_mFourier`: multiplier criterion bounding the `L∞` norm via
  `L²` estimates on trigonometric polynomials.
* `zsmulTorus` and `measurePreserving_zsmulTorus`: coordinatewise integer scaling on `𝕋ⁿ` preserves
  normalized Haar volume for nonzero multipliers.
* `koopmanTorusL2` and `koopmanTorusLInf`: Koopman composition operators on `L²(𝕋ⁿ)` and `L∞(𝕋ⁿ)`,
  their isometric and algebraic properties, and their intertwining with multiplication operators.
* `intDivModEquiv` and `piIntDivModEquiv`: Euclidean division-with-remainder equivalences on `ℤ`
  and `Fin n → ℤ`.
* `eq_zero_of_isCompactOperator_multiplicationOperator`, `eq_zero_of_fourierInner_shift_periodic`,
  and `mem_range_algebraMap_of_koopman_eq`: vanishing of compact multipliers, vanishing of `L²`
  functions with shift-periodic Fourier coefficients, and constancy of `L∞` symbols invariant under
  `z ↦ (-k) • z`.

## Source correspondence

Formalizes the harmonic-analytic and operator-theoretic torus preliminaries underlying the
introduction and preliminaries of M. P. Singh and O. N. Singh,
*k^{th} order Slant Hankel Operators on the Polydisk*, arXiv:2202.09366.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace ComplexInnerProductSpace ComplexConjugate
open MeasureTheory UnitAddTorus

namespace Papers.arxiv_2202_09366

/-! ### Fourier Basis and Trigonometric Monomials -/

/-- The standard Fourier orthonormal basis `{e_m : m ∈ ℤⁿ}` of `L²(𝕋ⁿ)`. -/
noncomputable def torusFourierBasis (n : ℕ) :
    HilbertBasis (Fin n → ℤ) ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :=
  HilbertBasis.mk
    (v := fun m ↦ ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin n))) ℂ
      (UnitAddTorus.mFourier m))
    (by
      rw [orthonormal_iff_ite]
      intro m₁ m₂
      rw [ContinuousMap.inner_toLp]
      have hint :
          (∫ x, UnitAddTorus.mFourier m₂ x * starRingEnd ℂ (UnitAddTorus.mFourier m₁ x)
            ∂(volume : Measure (UnitAddTorus (Fin n)))) =
          (∫ x, UnitAddTorus.mFourier m₂ x * starRingEnd ℂ (UnitAddTorus.mFourier m₁ x)
            ∂(Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle)) := by
        rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
      rw [hint, ← ContinuousMap.inner_toLp (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle)
        (UnitAddTorus.mFourier m₁) (UnitAddTorus.mFourier m₂)]
      exact orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier m₁ m₂)
    (by
      have h := (ContinuousMap.toLp_denseRange ℂ
        (volume : Measure (UnitAddTorus (Fin n))) ℂ (p := 2)
        (by simp)).topologicalClosure_map_submodule
        (UnitAddTorus.span_mFourier_closure_eq_top (d := Fin n))
      refine le_of_eq_of_le h.symm ?_
      simp only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
        Function.comp_def, le_rfl])

/-- Evaluation of `torusFourierBasis` at frequency `m : Fin n → ℤ`. -/
theorem torusFourierBasis_apply (n : ℕ) (m : Fin n → ℤ) :
    torusFourierBasis n m =
      ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin n))) ℂ
        (UnitAddTorus.mFourier m) :=
  congr_fun (HilbertBasis.coe_mk _ _) m

/-- The trigonometric monomial `e_m(z) = z^m` viewed in `L∞(𝕋ⁿ)`. -/
noncomputable def torusMonomialLInf (n : ℕ) (m : Fin n → ℤ) :
    Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))) :=
  ContinuousMap.toLp (E := ℂ) ∞ (volume : Measure (UnitAddTorus (Fin n))) ℂ
    (UnitAddTorus.mFourier m)

section Monomials

variable {n : ℕ}

/-- The zero-frequency trigonometric monomial in `L∞(𝕋ⁿ)` is `1`. -/
@[simp]
theorem torusMonomialLInf_zero : torusMonomialLInf n 0 = 1 := by
  ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ)
      (volume : Measure (UnitAddTorus (Fin n))) (UnitAddTorus.mFourier 0),
    MeasureTheory.Lp.coeFn_one (E := ℂ) (μ := (volume : Measure (UnitAddTorus (Fin n))))]
    with z hz h1
  dsimp only [torusMonomialLInf]
  rw [hz, h1, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, Pi.one_apply]

/-- Multiplication of trigonometric monomials in `L∞(𝕋ⁿ)` adds frequencies. -/
@[simp]
theorem torusMonomialLInf_add (m₁ m₂ : Fin n → ℤ) :
    torusMonomialLInf n (m₁ + m₂) = torusMonomialLInf n m₁ * torusMonomialLInf n m₂ := by
  ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ)
      (volume : Measure (UnitAddTorus (Fin n))) (UnitAddTorus.mFourier (m₁ + m₂)),
    MeasureTheory.Lp.coeFn_mul (torusMonomialLInf n m₁) (torusMonomialLInf n m₂),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ)
      (volume : Measure (UnitAddTorus (Fin n))) (UnitAddTorus.mFourier m₁),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ)
      (volume : Measure (UnitAddTorus (Fin n))) (UnitAddTorus.mFourier m₂)]
    with z h12 hmul h1 h2
  dsimp only [torusMonomialLInf] at h12 hmul h1 h2 ⊢
  rw [h12, hmul, Pi.mul_apply, h1, h2, UnitAddTorus.mFourier_add]

/-- Conjugation of a trigonometric monomial in `L∞(𝕋ⁿ)` negates its frequency. -/
@[simp]
theorem torusMonomialLInf_star (m : Fin n → ℤ) :
    star (torusMonomialLInf n m) = torusMonomialLInf n (-m) := by
  ext
  filter_upwards [MeasureTheory.Lp.coeFn_star (torusMonomialLInf n m),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ)
      (volume : Measure (UnitAddTorus (Fin n))) (UnitAddTorus.mFourier m),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ)
      (volume : Measure (UnitAddTorus (Fin n))) (UnitAddTorus.mFourier (-m))]
    with z hstar hm hneg
  dsimp only [torusMonomialLInf] at hstar hm hneg ⊢
  rw [hstar, Pi.star_apply, hm, hneg, UnitAddTorus.mFourier_neg]
  rfl

/-- Multiplication by `torusMonomialLInf n m` shifts the Fourier basis vector `r` to `m + r`. -/
@[simp]
theorem torusMonomialLInf_smul_torusFourierBasis (m r : Fin n → ℤ) :
    MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n m) (torusFourierBasis n r) =
      torusFourierBasis n (m + r) := by
  ext
  filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (torusMonomialLInf n m)
      (torusFourierBasis n r),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ)
      (volume : Measure (UnitAddTorus (Fin n))) (UnitAddTorus.mFourier m),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (volume : Measure (UnitAddTorus (Fin n))) (UnitAddTorus.mFourier r),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (volume : Measure (UnitAddTorus (Fin n))) (UnitAddTorus.mFourier (m + r))]
    with z hmul hm hr hmr
  simp only [torusMonomialLInf, torusFourierBasis_apply] at hmul ⊢
  rw [hmul, smul_eq_mul, hm, hr, hmr, UnitAddTorus.mFourier_add]

/-- Matrix entries of multiplication by `φ ∈ L∞(𝕋ⁿ)` depend only on the frequency difference
`m - r`. -/
theorem inner_torusFourierBasis_mul
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) (m r : Fin n → ℤ) :
    ⟪torusFourierBasis n m,
        MeasureTheory.Lp.multiplicationOperator φ (torusFourierBasis n r)⟫_ℂ =
      ⟪torusFourierBasis n (m - r),
        MeasureTheory.Lp.multiplicationOperator φ (torusFourierBasis n 0)⟫_ℂ := by
  have hr : torusFourierBasis n r =
      MeasureTheory.Lp.multiplicationOperator (torusMonomialLInf n r) (torusFourierBasis n 0) := by
    rw [torusMonomialLInf_smul_torusFourierBasis, add_zero]
  conv_lhs => rw [hr]
  have hcomm := ContinuousLinearMap.ext_iff.mp
    ((MeasureTheory.Lp.commute_multiplicationOperator (E := ℂ) φ (torusMonomialLInf n r)).eq)
    (torusFourierBasis n 0)
  simp only [mul_apply_eq_comp] at hcomm
  rw [hcomm, ← ContinuousLinearMap.adjoint_inner_left,
    MeasureTheory.Lp.adjoint_multiplicationOperator, torusMonomialLInf_star,
    torusMonomialLInf_smul_torusFourierBasis, neg_add_eq_sub]

end Monomials

/-- An `L∞(𝕋ⁿ)` symbol `φ` whose multiplication operator sends `1 = torusFourierBasis n 0` to `0`
is itself `0`. -/
theorem eq_zero_of_forall_inner_mul_basis {n : ℕ}
    {φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))}
    (h : ∀ m : Fin n → ℤ,
      ⟪torusFourierBasis n m,
        MeasureTheory.Lp.multiplicationOperator φ (torusFourierBasis n 0)⟫_ℂ = 0) :
    φ = 0 := by
  have hmul : MeasureTheory.Lp.multiplicationOperator φ (torusFourierBasis n 0) = 0 := by
    apply (torusFourierBasis n).repr.injective
    ext m
    rw [(torusFourierBasis n).repr_apply_apply, h m, map_zero]
    rfl
  ext
  filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae φ (torusFourierBasis n 0),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure (UnitAddTorus (Fin n)))
      (UnitAddTorus.mFourier 0),
    Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus (Fin n))),
    Lp.coeFn_zero ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))] with z hmz he0 hz2 hzinf
  rw [hmul, hz2, Pi.zero_apply, eq_comm, smul_eq_mul, torusFourierBasis_apply, he0,
    UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, mul_one] at hmz
  rw [hzinf, Pi.zero_apply, hmz]

/-- **Multiplier criterion on `𝕋ⁿ`.** If multiplication by a measurable function `a : 𝕋ⁿ → ℂ` is
bounded by `C` in `L²` norm on trigonometric polynomials, then `‖a‖_∞ ≤ C`. -/
theorem eLpNorm_top_le_of_forall_mem_span_mFourier {n : ℕ} {a : UnitAddTorus (Fin n) → ℂ}
    (ha : AEStronglyMeasurable a volume) {C : ℝ≥0∞}
    (h : ∀ q ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin n))),
      eLpNorm (a * ⇑q) 2 volume ≤ C * eLpNorm (⇑q) 2 volume) :
    eLpNorm a ∞ volume ≤ C := by
  let toL2 : C(UnitAddTorus (Fin n), ℂ) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
    ContinuousMap.toLp (E := ℂ) 2 volume ℂ
  let D : Submodule ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :=
    Submodule.map toL2.toLinearMap (Submodule.span ℂ (Set.range UnitAddTorus.mFourier))
  have hD_top : D.topologicalClosure = ⊤ :=
    (ContinuousMap.toLp_denseRange ℂ volume ℂ (p := 2) (by simp)).topologicalClosure_map_submodule
      UnitAddTorus.span_mFourier_closure_eq_top
  refine eLpNorm_top_le_of_dense_of_eLpNorm_mul_le (p := 2) (by simp) ha
    (Submodule.dense_iff_topologicalClosure_eq_top.2 hD_top) ?_
  rintro f ⟨q, hq, rfl⟩
  have hcoe : (toL2 q : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume] q :=
    ContinuousMap.coeFn_toLp volume q
  have hmul : a * ⇑(toL2 q) =ᵐ[volume] a * ⇑q := by
    filter_upwards [hcoe] with z hz
    simp [hz]
  change eLpNorm (a * ⇑(toL2 q)) 2 volume ≤ C * eLpNorm (⇑(toL2 q)) 2 volume
  rw [eLpNorm_congr_ae hmul, eLpNorm_congr_ae hcoe]
  exact h q hq

/-! ### Coordinatewise Scaling and Koopman Operators -/

/-- Coordinatewise integer scaling `z ↦ (m • z₁, ..., m • zₙ)` on `UnitAddTorus (Fin n)`. -/
def zsmulTorus (m : ℤ) (n : ℕ) : UnitAddTorus (Fin n) → UnitAddTorus (Fin n) :=
  fun z i ↦ m • z i

/-- For any nonzero integer `m`, coordinatewise scaling `zsmulTorus m n` preserves normalized Haar
volume on `UnitAddTorus (Fin n)`. -/
theorem measurePreserving_zsmulTorus {m : ℤ} (hm : m ≠ 0) (n : ℕ) :
    MeasurePreserving (zsmulTorus m n) volume volume := by
  let f : UnitAddCircle →+ UnitAddCircle :=
    { toFun := fun z ↦ m • z
      map_zero' := zsmul_zero m
      map_add' := fun x y ↦ zsmul_add x y m }
  have hcont : Continuous f := continuous_zsmul m
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨((r / (m : ℝ) : ℝ) : UnitAddCircle), ?_⟩
    change m • ((r / (m : ℝ) : ℝ) : UnitAddCircle) = (r : UnitAddCircle)
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul,
      mul_div_cancel₀ r (Int.cast_ne_zero.mpr hm)]
  have hcircle : MeasurePreserving f AddCircle.haarAddCircle AddCircle.haarAddCircle :=
    AddMonoidHom.measurePreserving hcont hsurj rfl
  have hpi : MeasurePreserving (zsmulTorus m n)
      (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle)
      (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) :=
    measurePreserving_pi _ _ fun _ ↦ hcircle
  simpa only [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle] using hpi

/-- Koopman precomposition operator `f ↦ f ∘ zsmulTorus m n` on `L²(𝕋ⁿ)`. -/
noncomputable def koopmanTorusL2 (m : ℤ) (hm : m ≠ 0) (n : ℕ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
  MeasureTheory.Lp.compOfMapLeSmul ℂ (C := (1 : ℝ≥0∞))
    (measurePreserving_zsmulTorus hm n).measurable
    (by simp) (by rw [(measurePreserving_zsmulTorus hm n).map_eq, one_smul])

/-- Koopman precomposition operator `φ ↦ φ ∘ zsmulTorus m n` on `L∞(𝕋ⁿ)`. -/
noncomputable def koopmanTorusLInf (m : ℤ) (hm : m ≠ 0) (n : ℕ) :
    Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))) →L[ℂ]
      Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))) :=
  MeasureTheory.Lp.compOfMapLeSmul ℂ (C := (1 : ℝ≥0∞))
    (measurePreserving_zsmulTorus hm n).measurable
    (by simp) (by rw [(measurePreserving_zsmulTorus hm n).map_eq, one_smul])

section Koopman

variable {m : ℤ} {hm : m ≠ 0} {n : ℕ}

/-- Almost-everywhere representative of `koopmanTorusL2 m hm n f`. -/
theorem coeFn_koopmanTorusL2 (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    koopmanTorusL2 m hm n f =ᵐ[volume] f ∘ zsmulTorus m n :=
  MeasureTheory.Lp.coeFn_compOfMapLeSmul (C := (1 : ℝ≥0∞))
    (measurePreserving_zsmulTorus hm n).measurable
    (by simp) (by rw [(measurePreserving_zsmulTorus hm n).map_eq, one_smul]) f

/-- Almost-everywhere representative of `koopmanTorusLInf m hm n φ`. -/
theorem coeFn_koopmanTorusLInf (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    koopmanTorusLInf m hm n φ =ᵐ[volume] φ ∘ zsmulTorus m n :=
  MeasureTheory.Lp.coeFn_compOfMapLeSmul (C := (1 : ℝ≥0∞))
    (measurePreserving_zsmulTorus hm n).measurable
    (by simp) (by rw [(measurePreserving_zsmulTorus hm n).map_eq, one_smul]) φ

private theorem norm_koopmanTorusL2_apply
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) :
    ‖koopmanTorusL2 m hm n f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (coeFn_koopmanTorusL2 (m := m) (hm := hm) (n := n) f),
    eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f)
      (measurePreserving_zsmulTorus hm n)]

/-- `koopmanTorusL2 m hm n` is an isometry on `L²(𝕋ⁿ)`. -/
theorem isometry_koopmanTorusL2 : Isometry (koopmanTorusL2 m hm n) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_koopmanTorusL2_apply (m := m) (hm := hm) (n := n))

/-- The operator norm of `koopmanTorusL2 m hm n` is `1`. -/
theorem norm_koopmanTorusL2 : ‖koopmanTorusL2 m hm n‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul, norm_koopmanTorusL2_apply]
  · have h0 : ‖torusFourierBasis n 0‖ = 1 := (torusFourierBasis n).orthonormal.norm_eq_one 0
    calc (1 : ℝ) = ‖torusFourierBasis n 0‖ := h0.symm
      _ = ‖koopmanTorusL2 m hm n (torusFourierBasis n 0)‖ :=
        (norm_koopmanTorusL2_apply (m := m) (hm := hm) (n := n) _).symm
      _ ≤ ‖koopmanTorusL2 m hm n‖ * ‖torusFourierBasis n 0‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖koopmanTorusL2 m hm n‖ := by rw [h0, mul_one]

/-- `koopmanTorusL2 m hm n` is a left inverse to its adjoint, so its adjoint is a co-isometry. -/
theorem koopmanTorusL2_adjoint_comp_self :
    (koopmanTorusL2 m hm n).adjoint ∘L koopmanTorusL2 m hm n = 1 := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.comp_apply, one_apply_eq_self,
    ContinuousLinearMap.adjoint_inner_right]
  let V : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
    ⟨(koopmanTorusL2 m hm n).toLinearMap, norm_koopmanTorusL2_apply (m := m) (hm := hm) (n := n)⟩
  exact V.inner_map_map g f

/-- Action of `koopmanTorusL2 m hm n` on the Fourier basis vector `torusFourierBasis n r`. -/
@[simp]
theorem koopmanTorusL2_basis (r : Fin n → ℤ) :
    koopmanTorusL2 m hm n (torusFourierBasis n r) = torusFourierBasis n (m • r) := by
  ext
  have hcomp := (measurePreserving_zsmulTorus hm n).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure (UnitAddTorus (Fin n)))
      (UnitAddTorus.mFourier r))
  filter_upwards [coeFn_koopmanTorusL2 (m := m) (hm := hm) (n := n) (torusFourierBasis n r),
    hcomp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure (UnitAddTorus (Fin n)))
      (UnitAddTorus.mFourier (m • r))] with z hk hcr hmr
  simp only [torusFourierBasis_apply] at hk ⊢
  rw [hk, hcr, hmr]
  simp only [Function.comp_apply, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
    fourier_apply, zsmulTorus, Pi.smul_apply, smul_eq_mul]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← mul_smul, mul_comm (r i) m, mul_smul]

/-- `koopmanTorusLInf m hm n` preserves `1`. -/
@[simp]
theorem koopmanTorusLInf_one : koopmanTorusLInf m hm n 1 = 1 := by
  ext
  have hcomp := (measurePreserving_zsmulTorus hm n).quasiMeasurePreserving.ae_eq_comp
    (MeasureTheory.Lp.coeFn_one (E := ℂ) (μ := (volume : Measure (UnitAddTorus (Fin n)))))
  filter_upwards [coeFn_koopmanTorusLInf (m := m) (hm := hm) (n := n) (1 : Lp ℂ ∞ volume),
    hcomp, MeasureTheory.Lp.coeFn_one (E := ℂ) (μ := (volume : Measure (UnitAddTorus (Fin n))))]
    with z hk hc h1
  rw [hk, hc, Function.comp_apply, Pi.one_apply, h1, Pi.one_apply]

/-- `koopmanTorusLInf m hm n` is multiplicative. -/
@[simp]
theorem koopmanTorusLInf_mul
    (φ ψ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    koopmanTorusLInf m hm n (φ * ψ) =
      koopmanTorusLInf m hm n φ * koopmanTorusLInf m hm n ψ := by
  ext
  have hcomp := (measurePreserving_zsmulTorus hm n).quasiMeasurePreserving.ae_eq_comp
    (MeasureTheory.Lp.coeFn_mul φ ψ)
  filter_upwards [coeFn_koopmanTorusLInf (m := m) (hm := hm) (n := n) (φ * ψ), hcomp,
    MeasureTheory.Lp.coeFn_mul (koopmanTorusLInf m hm n φ) (koopmanTorusLInf m hm n ψ),
    coeFn_koopmanTorusLInf (m := m) (hm := hm) (n := n) φ,
    coeFn_koopmanTorusLInf (m := m) (hm := hm) (n := n) ψ] with z hk hc hmul hφ hψ
  rw [hk, hc, Function.comp_apply, Pi.mul_apply, hmul, Pi.mul_apply, hφ, hψ]
  rfl

/-- `koopmanTorusLInf m hm n` commutes with `star`. -/
@[simp]
theorem koopmanTorusLInf_star (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    koopmanTorusLInf m hm n (star φ) = star (koopmanTorusLInf m hm n φ) := by
  ext
  have hcomp := (measurePreserving_zsmulTorus hm n).quasiMeasurePreserving.ae_eq_comp
    (MeasureTheory.Lp.coeFn_star φ)
  filter_upwards [coeFn_koopmanTorusLInf (m := m) (hm := hm) (n := n) (star φ), hcomp,
    MeasureTheory.Lp.coeFn_star (koopmanTorusLInf m hm n φ),
    coeFn_koopmanTorusLInf (m := m) (hm := hm) (n := n) φ] with z hk hc hstar hφ
  rw [hk, hc, Function.comp_apply, Pi.star_apply, hstar, Pi.star_apply, hφ]
  rfl

/-- `koopmanTorusLInf m hm n` fixes scalar multiples of `1`. -/
@[simp]
theorem koopmanTorusLInf_algebraMap (c : ℂ) :
    koopmanTorusLInf m hm n (algebraMap ℂ _ c) = algebraMap ℂ _ c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, koopmanTorusLInf_one]

/-- Action of `koopmanTorusLInf m hm n` on the `L∞` monomial `torusMonomialLInf n r`. -/
@[simp]
theorem koopmanTorusLInf_monomial (r : Fin n → ℤ) :
    koopmanTorusLInf m hm n (torusMonomialLInf n r) = torusMonomialLInf n (m • r) := by
  ext
  have hcomp := (measurePreserving_zsmulTorus hm n).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (volume : Measure (UnitAddTorus (Fin n)))
      (UnitAddTorus.mFourier r))
  filter_upwards [coeFn_koopmanTorusLInf (m := m) (hm := hm) (n := n) (torusMonomialLInf n r),
    hcomp, ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (volume : Measure (UnitAddTorus (Fin n)))
      (UnitAddTorus.mFourier (m • r))] with z hk hcr hmr
  dsimp only [torusMonomialLInf] at hk ⊢
  rw [hk, hcr, hmr]
  simp only [Function.comp_apply, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
    fourier_apply, zsmulTorus, Pi.smul_apply, smul_eq_mul]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← mul_smul, mul_comm (r i) m, mul_smul]

/-- Intertwining of `koopmanTorusL2` with multiplication operators. -/
theorem koopmanTorusL2_comp_multiplicationOperator
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    koopmanTorusL2 m hm n ∘L MeasureTheory.Lp.multiplicationOperator φ =
      MeasureTheory.Lp.multiplicationOperator (koopmanTorusLInf m hm n φ) ∘L
        koopmanTorusL2 m hm n := by
  ext f
  have hcomp := (measurePreserving_zsmulTorus hm n).quasiMeasurePreserving.ae_eq_comp
    (MeasureTheory.Lp.multiplicationOperator_ae φ f)
  filter_upwards [coeFn_koopmanTorusL2 (m := m) (hm := hm) (n := n)
      (MeasureTheory.Lp.multiplicationOperator φ f),
    hcomp, MeasureTheory.Lp.multiplicationOperator_ae (koopmanTorusLInf m hm n φ)
      (koopmanTorusL2 m hm n f),
    coeFn_koopmanTorusLInf (m := m) (hm := hm) (n := n) φ,
    coeFn_koopmanTorusL2 (m := m) (hm := hm) (n := n) f] with z hk hc hmul hφ hf
  simp only [ContinuousLinearMap.comp_apply] at hk ⊢
  rw [hk, hc, Function.comp_apply, hmul, hφ, hf]
  rfl

/-- Intertwining of multiplication operators with `(koopmanTorusL2 m hm n).adjoint`. -/
theorem multiplicationOperator_comp_adjoint_koopmanTorusL2
    (φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))) :
    MeasureTheory.Lp.multiplicationOperator φ ∘L (koopmanTorusL2 m hm n).adjoint =
      (koopmanTorusL2 m hm n).adjoint ∘L
        MeasureTheory.Lp.multiplicationOperator (koopmanTorusLInf m hm n φ) := by
  have hadj := congr_arg ContinuousLinearMap.adjoint
    (koopmanTorusL2_comp_multiplicationOperator (m := m) (hm := hm) (n := n) (star φ))
  simpa [ContinuousLinearMap.adjoint_comp] using hadj

end Koopman

/-! ### Euclidean Division Equivalences on `ℤ` and `ℤⁿ` -/

/-- Euclidean division-with-remainder equivalence `ℤ ≃ ℤ × Fin k` for `0 < k`. -/
def intDivModEquiv (k : ℕ) (hk : 0 < k) : ℤ ≃ ℤ × Fin k where
  toFun z :=
    (z / (k : ℤ), ⟨(z % (k : ℤ)).toNat, by
      have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
      have h0 : 0 ≤ z % (k : ℤ) := Int.emod_nonneg z hk_pos.ne'
      have hlt : z % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos z hk_pos
      omega⟩)
  invFun qr := (k : ℤ) * qr.1 + (qr.2 : ℤ)
  left_inv z := by
    have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
    have h0 : 0 ≤ z % (k : ℤ) := Int.emod_nonneg z hk_pos.ne'
    dsimp only
    rw [Int.toNat_of_nonneg h0, Int.mul_ediv_add_emod]
  right_inv qr := by
    rcases qr with ⟨q, r⟩
    have hk_ne : (k : ℤ) ≠ 0 := by omega
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := by omega
    have hrk : (r : ℤ) < (k : ℤ) := by omega
    ext
    · dsimp only
      rw [Int.mul_add_ediv_left q (r : ℤ) hk_ne, Int.ediv_eq_zero_of_lt hr0 hrk, add_zero]
    · dsimp only
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr0 hrk, Int.toNat_natCast]

/-- Coordinatewise Euclidean division-with-remainder equivalence
`(Fin n → ℤ) ≃ (Fin n → ℤ) × (Fin n → Fin k)` for `0 < k`. -/
def piIntDivModEquiv (k : ℕ) (hk : 0 < k) (n : ℕ) :
    (Fin n → ℤ) ≃ (Fin n → ℤ) × (Fin n → Fin k) :=
  (Equiv.piCongrRight fun _ ↦ intDivModEquiv k hk).trans
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ ℤ) (fun _ ↦ Fin k))

/-- Inverse formula for `piIntDivModEquiv`. -/
@[simp]
theorem piIntDivModEquiv_symm_apply (k : ℕ) (hk : 0 < k) (n : ℕ)
    (q : Fin n → ℤ) (r : Fin n → Fin k) (j : Fin n) :
    (piIntDivModEquiv k hk n).symm (q, r) j = (k : ℤ) * q j + (r j : ℤ) :=
  rfl

/-! ### Compactness, Shift Periodicity, and Koopman Invariance -/

/-- For `1 ≤ n`, the only compact multiplication operator on `L²(𝕋ⁿ)` is `0`. -/
theorem eq_zero_of_isCompactOperator_multiplicationOperator {n : ℕ} (hn : 1 ≤ n)
    {φ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))}
    (hφ : IsCompactOperator (MeasureTheory.Lp.multiplicationOperator (E := ℂ) φ)) :
    φ = 0 := by
  classical
  by_contra hφ_ne
  have hnot : ¬ ∀ m : Fin n → ℤ,
      ⟪torusFourierBasis n m,
        MeasureTheory.Lp.multiplicationOperator φ (torusFourierBasis n 0)⟫_ℂ = 0 :=
    fun h ↦ hφ_ne (eq_zero_of_forall_inner_mul_basis h)
  push Not at hnot
  obtain ⟨m₀, hm₀⟩ := hnot
  set T := MeasureTheory.Lp.multiplicationOperator (E := ℂ) φ
  set c : ℝ := ‖⟪torusFourierBasis n m₀, T (torusFourierBasis n 0)⟫_ℂ‖
  have hc_pos : 0 < c := norm_pos_iff.mpr hm₀
  let i₀ : Fin n := ⟨0, hn⟩
  let ε₀ : Fin n → ℤ := Pi.single i₀ 1
  have hinj : Function.Injective (fun d : ℤ ↦ m₀ + d • ε₀) := by
    intro d₁ d₂ hd
    have hi := congr_fun hd i₀
    simpa [ε₀] using hi
  have hw_ortho : Orthonormal ℂ (fun d : ℤ ↦ torusFourierBasis n (m₀ + d • ε₀)) :=
    (torusFourierBasis n).orthonormal.comp _ hinj
  have hsum : Summable (fun d : ℤ ↦
      ‖⟪torusFourierBasis n (m₀ + d • ε₀), T (torusFourierBasis n 0)⟫_ℂ‖ ^ 2) :=
    hw_ortho.inner_products_summable (T (torusFourierBasis n 0))
  have htend : Filter.Tendsto (fun d : ℤ ↦
      ‖⟪torusFourierBasis n (m₀ + d • ε₀), T (torusFourierBasis n 0)⟫_ℂ‖ ^ 2)
      Filter.cofinite (nhds 0) :=
    hsum.tendsto_cofinite_zero
  have hev : ∀ᶠ d : ℤ in Filter.cofinite,
      ‖⟪torusFourierBasis n (m₀ + d • ε₀), T (torusFourierBasis n 0)⟫_ℂ‖ ^ 2 < (c / 2) ^ 2 :=
    htend.eventually (gt_mem_nhds (by positivity))
  rw [Filter.eventually_cofinite] at hev
  let F : Finset ℤ := hev.toFinset
  let N : ℕ := F.sup Int.natAbs + 1
  let u : ℕ → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
    fun j ↦ torusFourierBasis n (((j : ℤ) * (N : ℤ)) • ε₀)
  have hu_mem : ∀ j : ℕ, T (u j) ∈ closure (T '' Metric.closedBall 0 1) := by
    intro j
    refine subset_closure ⟨u j, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, (torusFourierBasis n).orthonormal.norm_eq_one]
  have htb : TotallyBounded (Set.range (fun j : ℕ ↦ T (u j))) := by
    refine (hφ.isCompact_closure_image_closedBall 1).totallyBounded.subset ?_
    rintro _ ⟨j, rfl⟩
    exact hu_mem j
  obtain ⟨t, ht_fin, ht⟩ := Metric.totallyBounded_iff.1 htb (c / 4) (by positivity)
  have hmap : ∀ j : ℕ, ∃ z ∈ t, T (u j) ∈ Metric.ball z (c / 4) := by
    intro j
    have hj : T (u j) ∈ ⋃ z ∈ t, Metric.ball z (c / 4) := ht ⟨j, rfl⟩
    simpa only [Set.mem_iUnion, exists_prop] using hj
  choose f hf_mem hf_ball using hmap
  have hfin : Finite t := ht_fin.to_subtype
  obtain ⟨a, b, hab, hfab⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun j ↦ (⟨f j, hf_mem j⟩ : t))
  have hfab' : f a = f b := congr_arg Subtype.val hfab
  have hdist_lt : dist (T (u a)) (T (u b)) < c / 2 := by
    calc dist (T (u a)) (T (u b))
        ≤ dist (T (u a)) (f a) + dist (T (u b)) (f a) := dist_triangle_right _ _ _
      _ = dist (T (u a)) (f a) + dist (T (u b)) (f b) := by rw [hfab']
      _ < c / 4 + c / 4 := add_lt_add (hf_ball a) (hf_ball b)
      _ = c / 2 := by ring
  let e := torusFourierBasis n (m₀ + ((a : ℤ) * (N : ℤ)) • ε₀)
  have he_norm : ‖e‖ = 1 := (torusFourierBasis n).orthonormal.norm_eq_one _
  have hea : ⟪e, T (u a)⟫_ℂ = ⟪torusFourierBasis n m₀, T (torusFourierBasis n 0)⟫_ℂ := by
    simp only [e, u, T]
    rw [inner_torusFourierBasis_mul]
    simp
  have heb : ⟪e, T (u b)⟫_ℂ =
      ⟪torusFourierBasis n (m₀ + (((a : ℤ) - (b : ℤ)) * (N : ℤ)) • ε₀),
        T (torusFourierBasis n 0)⟫_ℂ := by
    simp only [e, u, T]
    rw [inner_torusFourierBasis_mul]
    congr 2
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hnot_mem : ((a : ℤ) - (b : ℤ)) * (N : ℤ) ∉ F := by
    intro hmem
    have hle : (((a : ℤ) - (b : ℤ)) * (N : ℤ)).natAbs ≤ F.sup Int.natAbs :=
      Finset.le_sup (f := Int.natAbs) hmem
    have hab_ne : (a : ℤ) - (b : ℤ) ≠ 0 := sub_ne_zero.mpr (Int.ofNat_injective.ne hab)
    have hpos_abs : 1 ≤ ((a : ℤ) - (b : ℤ)).natAbs := Int.natAbs_pos.mpr hab_ne
    have hN_le : N ≤ (((a : ℤ) - (b : ℤ)) * (N : ℤ)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left N hpos_abs
    omega
  have heb_le : ‖⟪e, T (u b)⟫_ℂ‖ ≤ c / 2 := by
    rw [heb]
    have hsq : ‖⟪torusFourierBasis n (m₀ + (((a : ℤ) - (b : ℤ)) * (N : ℤ)) • ε₀),
        T (torusFourierBasis n 0)⟫_ℂ‖ ^ 2 < (c / 2) ^ 2 := by
      by_contra hge
      exact hnot_mem (hev.mem_toFinset.mpr hge)
    nlinarith [norm_nonneg ⟪torusFourierBasis n (m₀ + (((a : ℤ) - (b : ℤ)) * (N : ℤ)) • ε₀),
      T (torusFourierBasis n 0)⟫_ℂ]
  have hdist_ge : c / 2 ≤ dist (T (u a)) (T (u b)) := by
    rw [dist_eq_norm]
    have h1 : ‖⟪e, T (u a) - T (u b)⟫_ℂ‖ ≤ ‖T (u a) - T (u b)‖ := by
      simpa [he_norm] using norm_inner_le_norm e (T (u a) - T (u b))
    have h2 : c - ‖⟪e, T (u b)⟫_ℂ‖ ≤ ‖⟪e, T (u a) - T (u b)⟫_ℂ‖ := by
      rw [inner_sub_right]
      have hc_eq : c = ‖⟪e, T (u a)⟫_ℂ‖ := by simp [c, hea]
      rw [hc_eq]
      exact norm_sub_norm_le _ _
    linarith
  linarith

/-- An element of `L²(𝕋ⁿ)` whose Fourier coefficients are periodic under a nonzero shift `v ≠ 0`
must be `0`. -/
theorem eq_zero_of_fourierInner_shift_periodic {n : ℕ} (hn : 1 ≤ n)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))) {v : Fin n → ℤ} (hv : v ≠ 0)
    (hper : ∀ r : Fin n → ℤ,
      ⟪torusFourierBasis n (r + v), f⟫_ℂ = ⟪torusFourierBasis n r, f⟫_ℂ) :
    f = 0 := by
  apply (torusFourierBasis n).repr.injective
  ext r
  rw [(torusFourierBasis n).repr_apply_apply, map_zero]
  change ⟪torusFourierBasis n r, f⟫_ℂ = 0
  obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
    by_cases h0 : v ⟨0, hn⟩ = 0
    · exact Function.ne_iff.mp hv
    · exact ⟨⟨0, hn⟩, h0⟩
  have hinj : Function.Injective (fun j : ℕ ↦ r + (j : ℤ) • v) := by
    intro j₁ j₂ hj
    have hji := congr_fun hj i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at hji
    exact Int.ofNat.inj (mul_right_cancel₀ hi hji)
  have hortho : Orthonormal ℂ (fun j : ℕ ↦ torusFourierBasis n (r + (j : ℤ) • v)) :=
    (torusFourierBasis n).orthonormal.comp _ hinj
  have hsum : Summable (fun j : ℕ ↦ ‖⟪torusFourierBasis n (r + (j : ℤ) • v), f⟫_ℂ‖ ^ 2) :=
    hortho.inner_products_summable f
  have hconst : ∀ j : ℕ, ⟪torusFourierBasis n (r + (j : ℤ) • v), f⟫_ℂ =
      ⟪torusFourierBasis n r, f⟫_ℂ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hadd : r + ((j + 1 : ℕ) : ℤ) • v = (r + (j : ℤ) • v) + v := by
        ext m
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
      rw [hadd, hper, ih]
  simp_rw [hconst, summable_const_iff, sq_eq_zero_iff, norm_eq_zero] at hsum
  exact hsum

/-- Any `ψ ∈ L∞(𝕋ⁿ)` invariant under `koopmanTorusLInf (-k : ℤ) _ n` for `2 ≤ k` is almost
everywhere constant. -/
theorem mem_range_algebraMap_of_koopman_eq {k n : ℕ} (hk : 2 ≤ k)
    {ψ : Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n)))}
    (hψ : koopmanTorusLInf (-k : ℤ) (by omega) n ψ = ψ) :
    ψ ∈ Set.range (algebraMap ℂ (Lp ℂ ∞ (volume : Measure (UnitAddTorus (Fin n))))) := by
  have hk0 : (-k : ℤ) ≠ 0 := by omega
  have hmem2 : MemLp (⇑ψ) 2 (volume : Measure (UnitAddTorus (Fin n))) :=
    (Lp.memLp ψ).mono_exponent (by simp)
  let ψ₂ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) := hmem2.toLp (⇑ψ)
  have hψ₂_ae : (ψ₂ : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume] ψ := hmem2.coeFn_toLp
  have hkoop2 : koopmanTorusL2 (-k : ℤ) hk0 n ψ₂ = ψ₂ := by
    ext
    have hcomp := (measurePreserving_zsmulTorus hk0 n).quasiMeasurePreserving.ae_eq_comp hψ₂_ae
    filter_upwards [coeFn_koopmanTorusL2 (m := (-k : ℤ)) (hm := hk0) (n := n) ψ₂, hcomp,
      coeFn_koopmanTorusLInf (m := (-k : ℤ)) (hm := hk0) (n := n) ψ, hψ₂_ae]
      with z hk2 hc hkinf h2
    have hψz : (koopmanTorusLInf (-k : ℤ) (by omega) n ψ) z = ψ z := by rw [hψ]
    rw [hk2, hc, ← hkinf, hψz, h2]
  let V : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
    ⟨(koopmanTorusL2 (-k : ℤ) hk0 n).toLinearMap,
      norm_koopmanTorusL2_apply (m := (-k : ℤ)) (hm := hk0) (n := n)⟩
  let c : ℂ := ⟪torusFourierBasis n 0, ψ₂⟫_ℂ
  have hcoeff_zero : ∀ m : Fin n → ℤ, m ≠ 0 → ⟪torusFourierBasis n m, ψ₂⟫_ℂ = 0 := by
    intro m hm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    let σ : (Fin n → ℤ) → (Fin n → ℤ) := fun r ↦ (-k : ℤ) • r
    have hσ_iter : ∀ j : ℕ, (σ^[j]) m i = (-k : ℤ) ^ j * m i := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        simp only [σ, Pi.smul_apply, smul_eq_mul, ih]
        ring
    have hinj : Function.Injective (fun j : ℕ ↦ (σ^[j]) m) := by
      intro j₁ j₂ hj
      have habs : ((σ^[j₁]) m i).natAbs = ((σ^[j₂]) m i).natAbs :=
        congr_arg Int.natAbs (congr_fun hj i)
      rw [hσ_iter j₁, hσ_iter j₂, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
        Int.natAbs_neg, Int.natAbs_natCast] at habs
      have hmi_pos : 0 < (m i).natAbs := Int.natAbs_pos.mpr hi
      have hpow : k ^ j₁ = k ^ j₂ := mul_right_cancel₀ hmi_pos.ne' habs
      exact Nat.pow_right_injective hk hpow
    have hortho : Orthonormal ℂ (fun j : ℕ ↦ torusFourierBasis n ((σ^[j]) m)) :=
      (torusFourierBasis n).orthonormal.comp _ hinj
    have hsum : Summable (fun j : ℕ ↦ ‖⟪torusFourierBasis n ((σ^[j]) m), ψ₂⟫_ℂ‖ ^ 2) :=
      hortho.inner_products_summable ψ₂
    have hconst : ∀ j : ℕ,
        ⟪torusFourierBasis n ((σ^[j]) m), ψ₂⟫_ℂ = ⟪torusFourierBasis n m, ψ₂⟫_ℂ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        calc ⟪torusFourierBasis n (σ ((σ^[j]) m)), ψ₂⟫_ℂ
            = ⟪V (torusFourierBasis n ((σ^[j]) m)), V ψ₂⟫_ℂ := by
              change ⟪torusFourierBasis n ((-k : ℤ) • (σ^[j]) m), ψ₂⟫_ℂ =
                ⟪koopmanTorusL2 (-k : ℤ) hk0 n (torusFourierBasis n ((σ^[j]) m)),
                  koopmanTorusL2 (-k : ℤ) hk0 n ψ₂⟫_ℂ
              rw [koopmanTorusL2_basis, hkoop2]
          _ = ⟪torusFourierBasis n ((σ^[j]) m), ψ₂⟫_ℂ := V.inner_map_map _ _
          _ = ⟪torusFourierBasis n m, ψ₂⟫_ℂ := ih
    simp_rw [hconst, summable_const_iff, sq_eq_zero_iff, norm_eq_zero] at hsum
    exact hsum
  have hψ₂_eq : ψ₂ = c • torusFourierBasis n 0 := by
    apply (torusFourierBasis n).repr.injective
    ext m
    rw [(torusFourierBasis n).repr_apply_apply, (torusFourierBasis n).repr_apply_apply,
      inner_smul_right]
    by_cases hm : m = 0
    · subst hm
      rw [inner_self_eq_norm_sq_to_K, (torusFourierBasis n).orthonormal.norm_eq_one 0]
      simp [c]
    · rw [hcoeff_zero m hm, (torusFourierBasis n).orthonormal.inner_eq_zero hm, mul_zero]
  refine ⟨c, ?_⟩
  ext
  filter_upwards [hψ₂_ae, Lp.coeFn_smul c (torusFourierBasis n 0),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure (UnitAddTorus (Fin n)))
      (UnitAddTorus.mFourier 0),
    MeasureTheory.Lp.coeFn_algebraMap (R := ℂ) (μ := (volume : Measure (UnitAddTorus (Fin n)))) c]
    with z h2 hsmul he0 halg
  rw [halg, Algebra.algebraMap_self_apply, ← h2, hψ₂_eq, hsmul, Pi.smul_apply,
    torusFourierBasis_apply, he0, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply,
    smul_eq_mul, mul_one]

end Papers.arxiv_2202_09366
