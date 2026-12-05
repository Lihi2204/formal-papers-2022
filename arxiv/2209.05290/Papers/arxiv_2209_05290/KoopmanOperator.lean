module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Aloisio, S. L. Carvalho, C. R. de
   Oliveira, E. Souza, "On spectral measures and convergence rates in von Neumann's Ergodic
   Theorem", arXiv:2209.05290, https://arxiv.org/abs/2209.05290, DOI:
   https://doi.org/10.1007/s00605-023-01928-w. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.UnitaryCircle
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic

/-!
# Koopman Unitary Operators and Zero-Mean Spectral Absolute Continuity

For a measure-preserving measurable automorphism `T : X ≃ᵐ X` on `(X, m)`, this module constructs
the Koopman isometric equivalence `koopmanEquiv` and bounded unitary operator `koopmanUnitary` on
`Lp ℂ 2 m`, establishes constant eigenfunctions at spectral value `1`, defines the closed zero-mean
subspace `zeroMeanSubspace`, formalizes purely absolutely continuous Koopman spectrum on zero-mean
observables via `HasPurelyACKoopmanOnZeroMean`, and proves under standard Lean axioms that on a
probability space this implies local absolute continuity of all spectral measures on
`({1} : Set Circle)ᶜ`.

## Main declarations

- Koopman unitary operator and constant functions: `koopmanEquiv`, `koopmanEquiv_def`,
  `coeFn_koopmanEquiv`, `coeFn_koopmanEquiv_symm`, `koopmanUnitary`, `koopmanUnitary_def`,
  `koopmanUnitary_apply`, `coeFn_koopmanUnitary`, `coeFn_pow_koopmanUnitary`,
  `koopmanUnitary_mem_unitary`, `constLp`, `constLp_def`, `coeFn_constLp`, `integral_constLp`,
  `koopmanUnitary_constLp`, `one_mem_spectrum_koopmanUnitary`.
- Zero-mean subspace and spectral absolute continuity off `{1}`: `inner_constLp_one_left`,
  `zeroMeanSubspace`, `zeroMeanSubspace_def`, `mem_zeroMeanSubspace_iff`,
  `inner_constLp_one_eq_zero_iff`, `isClosed_zeroMeanSubspace`,
  `sub_constLp_integral_mem_zeroMeanSubspace`, `koopmanUnitary_mem_zeroMeanSubspace`,
  `HasPurelyACKoopmanOnZeroMean`, `hasPurelyACKoopmanOnZeroMean_def`,
  `hasPurelyACKoopmanOnZeroMean_iff`,
  `restrict_compl_one_diag_koopmanUnitary_ac_of_hasPurelyACKoopmanOnZeroMean`.

## Source correspondence

Corresponds to Section 2 (`\label{secKoopmanoperators}`, lines 274–282) of
`sn-article.tex` (`arXiv:2209.05290`):
- `U_T : L^2_m(X) → L^2_m(X)` and constant eigenfunctions at `1`: `koopmanEquiv`, `koopmanUnitary`,
  `constLp`, `koopmanUnitary_constLp`, `one_mem_spectrum_koopmanUnitary`.
- Zero-mean subspace `{f ∈ L^2_m(X) | ∫_X f dm = 0}` and purely absolutely continuous spectrum on
  `∂𝔻 \ {1}`: `zeroMeanSubspace`, `HasPurelyACKoopmanOnZeroMean`,
  `restrict_compl_one_diag_koopmanUnitary_ac_of_hasPurelyACKoopmanOnZeroMean`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_05290

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

/-! ### Koopman unitary operator, constant functions, and zero-mean subspace -/

section KoopmanGeneral

variable {X : Type*} [MeasurableSpace X] {m : Measure X}

/-- Linear isometric equivalence on `Lp ℂ 2 m` induced by precomposition with a measure-preserving
measurable equivalence `T : X ≃ᵐ X`. -/
def koopmanEquiv (T : X ≃ᵐ X) (hT : MeasurePreserving T m m) : Lp ℂ 2 m ≃ₗᵢ[ℂ] Lp ℂ 2 m :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ hT (hT.symm T) (EventuallyEq.of_eq T.self_comp_symm)

/-- Definitional equality for `koopmanEquiv`. -/
theorem koopmanEquiv_def (T : X ≃ᵐ X) (hT : MeasurePreserving T m m) :
    koopmanEquiv T hT = Lp.compMeasurePreservingₗᵢEquiv ℂ hT (hT.symm T)
      (EventuallyEq.of_eq T.self_comp_symm) := (rfl)

/-- Almost-everywhere evaluation of `koopmanEquiv` as precomposition by `T`. -/
theorem coeFn_koopmanEquiv (T : X ≃ᵐ X) (hT : MeasurePreserving T m m) (f : Lp ℂ 2 m) :
    ⇑(koopmanEquiv T hT f) =ᵐ[m] ⇑f ∘ T :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hT (hT.symm T) (EventuallyEq.of_eq T.self_comp_symm) f

/-- Almost-everywhere evaluation of `(koopmanEquiv T hT).symm` as precomposition by `T.symm`. -/
theorem coeFn_koopmanEquiv_symm (T : X ≃ᵐ X) (hT : MeasurePreserving T m m) (f : Lp ℂ 2 m) :
    ⇑((koopmanEquiv T hT).symm f) =ᵐ[m] ⇑f ∘ T.symm :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ hT (hT.symm T)
    (EventuallyEq.of_eq T.self_comp_symm) f

/-- Bounded Koopman unitary operator `U_T f = f ∘ T` on `Lp ℂ 2 m` associated with a
measure-preserving measurable equivalence `T : X ≃ᵐ X`. -/
def koopmanUnitary (T : X ≃ᵐ X) (hT : MeasurePreserving T m m) : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m :=
  (koopmanEquiv T hT).toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional equality for `koopmanUnitary`. -/
theorem koopmanUnitary_def (T : X ≃ᵐ X) (hT : MeasurePreserving T m m) :
    koopmanUnitary T hT = (koopmanEquiv T hT).toContinuousLinearEquiv.toContinuousLinearMap := (rfl)

@[simp, grind =] theorem koopmanUnitary_apply (T : X ≃ᵐ X) (hT : MeasurePreserving T m m)
    (f : Lp ℂ 2 m) : koopmanUnitary T hT f = koopmanEquiv T hT f := (rfl)

/-- Almost-everywhere evaluation of `koopmanUnitary` as precomposition by `T`. -/
theorem coeFn_koopmanUnitary (T : X ≃ᵐ X) (hT : MeasurePreserving T m m) (f : Lp ℂ 2 m) :
    ⇑(koopmanUnitary T hT f) =ᵐ[m] ⇑f ∘ T := coeFn_koopmanEquiv T hT f

/-- Almost-everywhere evaluation of powers `(koopmanUnitary T hT ^ j) f` as precomposition by the
`j`-fold iterate `T^[j]`. -/
theorem coeFn_pow_koopmanUnitary (T : X ≃ᵐ X) (hT : MeasurePreserving T m m) (j : ℕ)
    (f : Lp ℂ 2 m) : ⇑((koopmanUnitary T hT ^ j) f) =ᵐ[m] ⇑f ∘ (T : X → X)^[j] := by
  induction j with
  | zero => exact EventuallyEq.rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ]
    exact (coeFn_koopmanUnitary T hT ((koopmanUnitary T hT ^ k) f)).trans
      (hT.quasiMeasurePreserving.ae_eq_comp ih)

/-- The Koopman operator `koopmanUnitary T hT` belongs to `unitary (Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m)`. -/
theorem koopmanUnitary_mem_unitary (T : X ≃ᵐ X) (hT : MeasurePreserving T m m) :
    koopmanUnitary T hT ∈ unitary (Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m) :=
  (Unitary.linearIsometryEquiv.symm (koopmanEquiv T hT)).property

end KoopmanGeneral

section FiniteMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The constant function with value `c : ℂ` as an element of `Lp ℂ 2 m` on a finite measure
space. -/
def constLp (m : Measure X) [IsFiniteMeasure m] (c : ℂ) : Lp ℂ 2 m :=
  MemLp.toLp (fun _ : X ↦ c) (memLp_const c)

/-- Definitional equality for `constLp`. -/
theorem constLp_def (m : Measure X) [IsFiniteMeasure m] (c : ℂ) :
    constLp m c = MemLp.toLp (fun _ : X ↦ c) (memLp_const c) := (rfl)

/-- Almost-everywhere evaluation of `constLp m c` as the constant function `c`. -/
theorem coeFn_constLp (m : Measure X) [IsFiniteMeasure m] (c : ℂ) :
    ⇑(constLp m c) =ᵐ[m] fun _ : X ↦ c := MemLp.coeFn_toLp (memLp_const c)

/-- On a finite measure space, taking the inner product against `constLp m 1` computes the Bochner
integral over `(X, m)`. -/
theorem inner_constLp_one_left {m : Measure X} [IsFiniteMeasure m] (f : Lp ℂ 2 m) :
    ⟪constLp m 1, f⟫_ℂ = ∫ x : X, (f : X → ℂ) x ∂m := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_constLp m 1] with x hx; simp [hx]

/-- The closed subspace `L²_{m,0}(X) = {f ∈ L²_m(X) | ∫_X f dm = 0}` of zero-mean `L²`
observables. -/
def zeroMeanSubspace (m : Measure X) [IsFiniteMeasure m] : Submodule ℂ (Lp ℂ 2 m) where
  carrier := {f : Lp ℂ 2 m | ∫ x : X, (f : X → ℂ) x ∂m = 0}
  zero_mem' := by rw [mem_ofPred_eq, ← inner_constLp_one_left, inner_zero_right]
  add_mem' {f g} hf hg := by
    rw [mem_ofPred_eq, ← inner_constLp_one_left] at hf hg ⊢; rw [inner_add_right, hf, hg, add_zero]
  smul_mem' c {f} hf := by
    rw [mem_ofPred_eq, ← inner_constLp_one_left] at hf ⊢; rw [inner_smul_right, hf, mul_zero]

/-- Carrier characterization of `zeroMeanSubspace`. -/
theorem zeroMeanSubspace_def (m : Measure X) [IsFiniteMeasure m] :
    (zeroMeanSubspace m : Set (Lp ℂ 2 m)) =
      {f : Lp ℂ 2 m | ∫ x : X, (f : X → ℂ) x ∂m = 0} := (rfl)

@[simp, grind =] theorem mem_zeroMeanSubspace_iff {m : Measure X} [IsFiniteMeasure m]
    {f : Lp ℂ 2 m} : f ∈ zeroMeanSubspace m ↔ ∫ x : X, (f : X → ℂ) x ∂m = 0 := Iff.rfl

/-- Orthogonality to `constLp m 1` characterizes membership in `zeroMeanSubspace`. -/
theorem inner_constLp_one_eq_zero_iff {m : Measure X} [IsFiniteMeasure m] {f : Lp ℂ 2 m} :
    ⟪constLp m 1, f⟫_ℂ = 0 ↔ f ∈ zeroMeanSubspace m := by
  rw [inner_constLp_one_left, mem_zeroMeanSubspace_iff]

/-- The zero-mean subspace `zeroMeanSubspace m` is closed in `Lp ℂ 2 m`. -/
theorem isClosed_zeroMeanSubspace (m : Measure X) [IsFiniteMeasure m] :
    IsClosed (zeroMeanSubspace m : Set (Lp ℂ 2 m)) := by
  have hset : (zeroMeanSubspace m : Set (Lp ℂ 2 m)) =
      {f : Lp ℂ 2 m | ⟪constLp m 1, f⟫_ℂ = 0} := by ext f; exact inner_constLp_one_eq_zero_iff.symm
  rw [hset]; exact isClosed_eq (continuous_const.inner continuous_id) continuous_const

variable {m : Measure X} [IsFiniteMeasure m]

/-- Every constant `L²` function is fixed by `koopmanUnitary T hT`. -/
theorem koopmanUnitary_constLp (T : X ≃ᵐ X) (hT : MeasurePreserving T m m) (c : ℂ) :
    koopmanUnitary T hT (constLp m c) = constLp m c :=
  Lp.ext <| (coeFn_koopmanUnitary T hT (constLp m c)).trans
    ((hT.quasiMeasurePreserving.ae_eq_comp (coeFn_constLp m c)).trans (coeFn_constLp m c).symm)

/-- `zeroMeanSubspace m` is invariant under `koopmanUnitary T hT`. -/
theorem koopmanUnitary_mem_zeroMeanSubspace (T : X ≃ᵐ X) (hT : MeasurePreserving T m m)
    {f : Lp ℂ 2 m} (hf : f ∈ zeroMeanSubspace m) :
    koopmanUnitary T hT f ∈ zeroMeanSubspace m := by
  rw [← inner_constLp_one_eq_zero_iff] at hf ⊢
  have hpres := (koopmanUnitary T hT).inner_map_map_of_mem_unitary
    (koopmanUnitary_mem_unitary T hT) (constLp m 1) f
  rw [koopmanUnitary_constLp] at hpres; exact hpres.trans hf

/-- Purely absolutely continuous Koopman spectrum on zero-mean `L²` observables: for every
`f ∈ zeroMeanSubspace m`, the circle spectral measure of `koopmanUnitary T hT` at `f` is
absolutely continuous with respect to `Circle.haarCircle`. -/
def HasPurelyACKoopmanOnZeroMean (T : X ≃ᵐ X) (hT : MeasurePreserving T m m) : Prop :=
  ∀ f ∈ zeroMeanSubspace m,
    ((koopmanUnitary T hT).circleSpectralPVM (koopmanUnitary_mem_unitary T hT)).diag f ≪
      Circle.haarCircle

/-- Definitional equality for `HasPurelyACKoopmanOnZeroMean`. -/
theorem hasPurelyACKoopmanOnZeroMean_def (T : X ≃ᵐ X) (hT : MeasurePreserving T m m) :
    HasPurelyACKoopmanOnZeroMean T hT =
      (∀ f ∈ zeroMeanSubspace m,
        ((koopmanUnitary T hT).circleSpectralPVM (koopmanUnitary_mem_unitary T hT)).diag f ≪
          Circle.haarCircle) := (rfl)

@[simp, grind =] theorem hasPurelyACKoopmanOnZeroMean_iff (T : X ≃ᵐ X)
    (hT : MeasurePreserving T m m) :
    HasPurelyACKoopmanOnZeroMean T hT ↔
      ∀ f ∈ zeroMeanSubspace m,
        ((koopmanUnitary T hT).circleSpectralPVM (koopmanUnitary_mem_unitary T hT)).diag f ≪
          Circle.haarCircle := Iff.rfl

end FiniteMeasure

section ProbabilityMeasure

variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]

/-- On a probability space, the integral of `constLp m c` equals `c`. -/
@[simp] theorem integral_constLp (c : ℂ) : ∫ x : X, (constLp m c : X → ℂ) x ∂m = c := by
  rw [integral_congr_ae (coeFn_constLp m c), integral_const]; simp

private lemma constLp_one_ne_zero : constLp m 1 ≠ 0 := by
  intro h0
  have h1 : ⟪constLp m 1, constLp m 1⟫_ℂ = 1 := by rw [inner_constLp_one_left, integral_constLp]
  rw [h0, inner_zero_right] at h1; exact one_ne_zero h1.symm

/-- On any probability space, `1 : ℂ` lies in the spectrum of `koopmanUnitary T hT` because nonzero
constant functions are fixed by `koopmanUnitary T hT`. -/
theorem one_mem_spectrum_koopmanUnitary (T : X ≃ᵐ X) (hT : MeasurePreserving T m m) :
    (1 : ℂ) ∈ spectrum ℂ (koopmanUnitary T hT) := by
  rw [spectrum.mem_iff]; rintro ⟨u, hu⟩
  have hu_const : (u : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m) (constLp m 1) = 0 := by
    rw [hu, Algebra.algebraMap_eq_smul_one, one_smul, sub_apply, one_apply_eq_self,
      koopmanUnitary_constLp, sub_self]
  have hself : constLp m 1 = 0 := by
    calc
      constLp m 1 = (↑(u⁻¹ * u) : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m) (constLp m 1) := by simp
      _ = (↑u⁻¹ : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m) ((u : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m) (constLp m 1)) := rfl
      _ = 0 := by rw [hu_const, map_zero]
  exact constLp_one_ne_zero hself

/-- Subtracting the constant `L²` function equal to the mean of `g` produces an element of
`zeroMeanSubspace m`. -/
theorem sub_constLp_integral_mem_zeroMeanSubspace (g : Lp ℂ 2 m) :
    g - constLp m (∫ x : X, (g : X → ℂ) x ∂m) ∈ zeroMeanSubspace m := by
  rw [← inner_constLp_one_eq_zero_iff, inner_sub_right, inner_constLp_one_left,
    inner_constLp_one_left, integral_constLp, sub_self]

/-- On a probability space, if `HasPurelyACKoopmanOnZeroMean T hT` holds, then for every
`g : Lp ℂ 2 m` (not merely zero-mean observables), the restriction of the spectral measure of
`koopmanUnitary T hT` at `g` to `({1} : Set Circle)ᶜ` is absolutely continuous with respect to
`Circle.haarCircle`. -/
theorem restrict_compl_one_diag_koopmanUnitary_ac_of_hasPurelyACKoopmanOnZeroMean
    (T : X ≃ᵐ X) (hT : MeasurePreserving T m m) (hac : HasPurelyACKoopmanOnZeroMean T hT)
    (g : Lp ℂ 2 m) :
    (((koopmanUnitary T hT).circleSpectralPVM
      (koopmanUnitary_mem_unitary T hT)).diag g).restrict ({1} : Set Circle)ᶜ ≪
      Circle.haarCircle := by
  let U := koopmanUnitary T hT
  let hU := koopmanUnitary_mem_unitary T hT
  let P := U.circleSpectralPVM hU
  let c : ℂ := ∫ x : X, (g : X → ℂ) x ∂m
  let f : Lp ℂ 2 m := g - constLp m c
  have hf : f ∈ zeroMeanSubspace m := sub_constLp_integral_mem_zeroMeanSubspace g
  have hker : constLp m c ∈
      (U - ((1 : Circle) : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 m)).ker := by
    rw [LinearMap.mem_ker]
    change (U - ((1 : Circle) : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 m)) (constLp m c) = 0
    rw [Circle.coe_one, one_smul, sub_apply, ContinuousLinearMap.id_apply,
      koopmanUnitary_constLp, sub_self]
  rw [U.ker_sub_smul_eq_range_circleSpectralPVM_singleton hU 1,
    P.mem_range_proj_iff (measurableSet_singleton 1)] at hker
  let Q := P.proj ({1} : Set Circle)ᶜ (measurableSet_singleton 1).compl
  have hQ_const : Q (constLp m c) = 0 := by
    dsimp only [Q]
    rw [P.proj_compl {1} (measurableSet_singleton 1), sub_apply,
      ContinuousLinearMap.id_apply, hker, sub_self]
  have hQg : Q g = Q f := by
    conv_lhs => rw [(sub_add_cancel g (constLp m c)).symm]
    rw [map_add, hQ_const, add_zero]
  have hrest : (P.diag g).restrict ({1} : Set Circle)ᶜ =
      (P.diag f).restrict ({1} : Set Circle)ᶜ := by
    rw [← P.diag_proj (measurableSet_singleton 1).compl g,
      ← P.diag_proj (measurableSet_singleton 1).compl f, hQg]
  rw [hrest]; exact (Measure.restrict_le_self.absolutelyContinuous).trans (hac f hf)

end ProbabilityMeasure

end Papers.arxiv_2209_05290
