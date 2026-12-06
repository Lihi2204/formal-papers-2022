module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Bärlin, "Blow-up of solutions to
   relaxed compressible Navier-Stokes equations in divergence form", arXiv:2202.05634,
   https://arxiv.org/abs/2202.05634. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SymmetricHyperbolic
public import PaperLib.Analysis.Sobolev.RealLineH2
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# One-Dimensional Sobolev and Bessel-Potential Bridge

Bridges `H¹(ℝ) = TauCeti.W1p volume ⊤ 2` and `H²(ℝ) = TauCeti.Wkp volume ⊤ 2 2` with
`BesselPotentialSpace (CoordinateSpace 1) ℂ k 2` (`k = 1, 2`) and spacetime `C¹_b` regularity
for `arXiv:2202.05634v1`.

## Main declarations

* `MemH2`, `MemH1`, `MemC0H2`, `MemC1H1` and `_iff` characterizations.
* `MemH2.contDiff_one`, `deriv_toZeroAtInfty_h2`, `MemH1.continuous`, `MemH2.memH1`,
  `MemH1.memLp_two`, `MemH2.memLp_two`, `MemH2.integrable_sq`,
  `MemH2.integrable_of_hasCompactSupport`, `memH2_of_contDiff_two_hasCompactSupport`,
  `contDiff_one_of_memH2_sub_const`, `memH2_sub_const_of_contDiff_two_hasCompactSupport`,
  `memH2_iff_memH2_sub_const_of_hasCompactSupport`.
* `coordOneEquiv`, `wkp2ToBesselL`, `wkp1ToBesselL`, `bessel2ToWkpL`, `bessel1ToWkpL`,
  `inclusion_wkp2ToBesselL`, `h2ToH1L_bessel2ToWkpL`, `sobolevVectorRep_wkp2ToBesselL`,
  `toZeroAtInfty_bessel2ToWkpL`, `toZeroAtInfty_bessel1ToWkpL`, `bessel2ToWkpL_wkp2ToBesselL`,
  `bessel1ToWkpL_wkp1ToBesselL`.
* `contDiffOn_and_bounded_of_memC0H2_memC1H1`, `memC0H2_and_memC1H1_of_besselCurve`.

## Source correspondence

* `main.tex` (Lemma 2.1, lines 157–174): connects `H²(ℝ)` /
  `C⁰([0, T), H²) ∩ C¹([0, T), H¹)` solutions with `BesselPotentialSpace` curves and
  `C¹_b([0, t] × ℝ)` regularity.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_05634

open Filter MeasureTheory Set TemperedDistribution TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal InnerProductSpace LineDeriv NNReal
  SchwartzMap Topology ZeroAtInfty

private abbrev Coord1 := TauCeti.CoordinateSpace 1
private abbrev W2R := TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 2
private abbrev W1R := TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2
private abbrev W2C := TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure Coord1) ⊤ 2 2
private abbrev W1C := TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure Coord1) ⊤ 2
private lemma hfinR2 : Module.finrank ℝ ℝ < 2 * 2 := by simp
private lemma hfinR1 : Module.finrank ℝ ℝ < 2 * 1 := by simp
private lemma hfinC2 : Module.finrank ℝ Coord1 < 2 * (2 : ℝ) := by
  rw [finrank_euclideanSpace_fin]; norm_num
private lemma hfinC1 : Module.finrank ℝ Coord1 < 2 * (1 : ℝ) := by
  rw [finrank_euclideanSpace_fin]; norm_num
private abbrev toZB2 : H^{2}(Coord1, ℂ) →L[ℂ] C₀(Coord1, ℂ) :=
  BesselPotentialSpace.toZeroAtInftyCLM hfinC2
private abbrev toZB1 : H^{1}(Coord1, ℂ) →L[ℂ] C₀(Coord1, ℂ) :=
  BesselPotentialSpace.toZeroAtInftyCLM hfinC1
private lemma restrict_top_real : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) =
    volume := by rw [Opens.coe_top, Measure.restrict_univ]
private lemma restrict_top_coordOne :
    (volume : Measure Coord1).restrict ((⊤ : Opens Coord1) : Set Coord1) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-! ### Pointwise Sobolev membership predicates -/

/-- Pointwise membership in `H²(ℝ)` via the canonical continuous representative. -/
@[expose, nolint defsWithUnderscore] def MemH2 (f : ℝ → ℝ) : Prop :=
  ∃ w : TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 2,
    ∀ x : ℝ, TauCeti.Wkp.toZeroAtInfty (by simp : Module.finrank ℝ ℝ < 2 * 2) w x = f x

/-- Definitional characterization of `MemH2`. -/
@[simp, grind =] theorem memH2_iff (f : ℝ → ℝ) : MemH2 f ↔
    ∃ w : TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 2,
      ∀ x : ℝ, TauCeti.Wkp.toZeroAtInfty (by simp : Module.finrank ℝ ℝ < 2 * 2) w x = f x :=
  Iff.rfl

/-- Pointwise membership in `H¹(ℝ)` via the canonical continuous representative. -/
@[expose, nolint defsWithUnderscore] def MemH1 (f : ℝ → ℝ) : Prop :=
  ∃ w : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2,
    ∀ x : ℝ, TauCeti.Wkp.toZeroAtInfty (by simp : Module.finrank ℝ ℝ < 2 * 1) w x = f x

/-- Definitional characterization of `MemH1`. -/
@[simp, grind =] theorem memH1_iff (f : ℝ → ℝ) : MemH1 f ↔
    ∃ w : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2,
      ∀ x : ℝ, TauCeti.Wkp.toZeroAtInfty (by simp : Module.finrank ℝ ℝ < 2 * 1) w x = f x :=
  Iff.rfl

/-- Pointwise membership in `C⁰([0, T), H²(ℝ))`. -/
@[expose, nolint defsWithUnderscore] def MemC0H2 (T : WithTop ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ w : ℝ → TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 2,
    ContinuousOn w (TauCeti.quasilinearTimeDom T) ∧ ∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ x : ℝ,
      TauCeti.Wkp.toZeroAtInfty (by simp : Module.finrank ℝ ℝ < 2 * 2) (w t) x = f t x

/-- Definitional characterization of `MemC0H2`. -/
@[simp, grind =] theorem memC0H2_iff (T : WithTop ℝ) (f : ℝ → ℝ → ℝ) : MemC0H2 T f ↔
    ∃ w : ℝ → TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 2,
      ContinuousOn w (TauCeti.quasilinearTimeDom T) ∧ ∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ x : ℝ,
        TauCeti.Wkp.toZeroAtInfty (by simp : Module.finrank ℝ ℝ < 2 * 2) (w t) x = f t x :=
  Iff.rfl

/-- Pointwise membership in `C¹([0, T), H¹(ℝ))`. -/
@[expose, nolint defsWithUnderscore] def MemC1H1 (T : WithTop ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ (w dt : ℝ → TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2),
    ContinuousOn w (TauCeti.quasilinearTimeDom T) ∧ ContinuousOn dt (TauCeti.quasilinearTimeDom T) ∧
      (∀ t ∈ TauCeti.quasilinearTimeDom T,
        HasDerivWithinAt w (dt t) (TauCeti.quasilinearTimeDom T) t) ∧
      ∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ x : ℝ,
        TauCeti.Wkp.toZeroAtInfty (by simp : Module.finrank ℝ ℝ < 2 * 1) (w t) x = f t x

/-- Definitional characterization of `MemC1H1`. -/
@[simp, grind =] theorem memC1H1_iff (T : WithTop ℝ) (f : ℝ → ℝ → ℝ) : MemC1H1 T f ↔
    ∃ (w dt : ℝ → TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2),
      ContinuousOn w (TauCeti.quasilinearTimeDom T) ∧ ContinuousOn dt (TauCeti.quasilinearTimeDom T)
        ∧ (∀ t ∈ TauCeti.quasilinearTimeDom T,
          HasDerivWithinAt w (dt t) (TauCeti.quasilinearTimeDom T) t) ∧
        ∀ t ∈ TauCeti.quasilinearTimeDom T, ∀ x : ℝ,
          TauCeti.Wkp.toZeroAtInfty (by simp : Module.finrank ℝ ℝ < 2 * 1) (w t) x = f t x :=
  Iff.rfl

/-! ### Basic properties of `MemH2` and `MemH1` -/

private lemma toZeroAtInfty_h2ToH1L_eq (w : W2R) :
    TauCeti.Wkp.toZeroAtInfty hfinR1 (TauCeti.h2ToH1L w) = TauCeti.Wkp.toZeroAtInfty hfinR2 w := by
  have h1 := TauCeti.Wkp.value_ae_eq_toZeroAtInfty hfinR1 (TauCeti.Wkp.lowerOrder 1 w)
  have h2 := TauCeti.Wkp.value_ae_eq_toZeroAtInfty hfinR2 w
  rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_lowerOrder_one] at h1
  have heq := (Continuous.ae_eq_iff_eq (volume : Measure ℝ)
    (TauCeti.Wkp.toZeroAtInfty hfinR1 (TauCeti.Wkp.lowerOrder 1 w)).continuous
    (TauCeti.Wkp.toZeroAtInfty hfinR2 w).continuous).mp (h1.symm.trans h2)
  rw [← TauCeti.h2ToH1L_eq_lowerOrder w] at heq
  exact ZeroAtInftyContinuousMap.ext (congrFun heq)

private lemma hasDerivAt_toZeroAtInfty_h2 (w : W2R) (x : ℝ) :
    HasDerivAt (fun y ↦ TauCeti.Wkp.toZeroAtInfty hfinR2 w y)
      (TauCeti.Wkp.toZeroAtInfty hfinR1 (TauCeti.h2DerivToH1L w) x) x := by
  let g := TauCeti.Wkp.toZeroAtInfty hfinR2 w
  let g' := TauCeti.Wkp.toZeroAtInfty hfinR1
    (TauCeti.h2DerivToH1L w : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1)
  have hg : (TauCeti.h2ValueL w : ℝ → ℝ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] g :=
    ae_restrict_of_ae <| by
      filter_upwards [TauCeti.Wkp.value_ae_eq_toZeroAtInfty hfinR2 w] with y hy
      rw [TauCeti.coeFn_h2ValueL, hy]
  have hg' : (TauCeti.h2DerivL w : ℝ → ℝ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] g' :=
    ae_restrict_of_ae <| by
      filter_upwards [TauCeti.Wkp.value_ae_eq_toZeroAtInfty hfinR1
        (TauCeti.h2DerivToH1L w : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1)] with y hy
      rw [← TauCeti.h1ValueL_h2DerivToH1L w, TauCeti.coeFn_h1ValueL,
        ← TauCeti.Wkp.value_one (TauCeti.h2DerivToH1L w : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1),
        hy]
  have hw := TauCeti.hasWeakLineDerivOn_h1ValueL (TauCeti.h2ToH1L w)
  rw [← TauCeti.h2ValueL_apply, ← TauCeti.h2DerivL_apply] at hw
  have hfderiv : TauCeti.HasWeakFDerivOn volume ⊤ g (fun y ↦ innerSL ℝ (g' y)) :=
    TauCeti.hasWeakFDerivOn_iff.mpr fun t ↦ (show t • (1 : ℝ) = t by simp) ▸
      (((hw.congr_ae hg).congr_ae_deriv hg').smul_direction t).congr_ae_deriv
        (Eventually.of_forall fun y ↦ by simp)
  simpa using (hfderiv.hasFDerivAt_of_continuousOn g.continuous.continuousOn
    ((innerSL ℝ).continuous.comp g'.continuous).continuousOn (x := x) trivial).hasDerivAt

/-- Every function in `H²(ℝ)` is continuously differentiable (`C¹(ℝ)`). -/
theorem MemH2.contDiff_one {f : ℝ → ℝ} (hf : MemH2 f) : ContDiff ℝ 1 f := by
  obtain ⟨w, hw⟩ := hf
  rw [show f = TauCeti.Wkp.toZeroAtInfty hfinR2 w from funext fun x ↦ (hw x).symm,
    contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_toZeroAtInfty_h2 w x).differentiableAt, ?_⟩
  rw [show deriv (fun y ↦ TauCeti.Wkp.toZeroAtInfty hfinR2 w y) =
      TauCeti.Wkp.toZeroAtInfty hfinR1 (TauCeti.h2DerivToH1L w) from
    funext fun x ↦ (hasDerivAt_toZeroAtInfty_h2 w x).deriv]
  exact (TauCeti.Wkp.toZeroAtInfty hfinR1
    (TauCeti.h2DerivToH1L w : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1)).continuous

/-- The classical derivative of a `MemH2` representative equals that of `h2DerivToH1L w`. -/
theorem deriv_toZeroAtInfty_h2
    (w : TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 2) (x : ℝ) :
    deriv (fun y ↦ TauCeti.Wkp.toZeroAtInfty (by simp : Module.finrank ℝ ℝ < 2 * 2) w y) x =
      TauCeti.Wkp.toZeroAtInfty (by simp : Module.finrank ℝ ℝ < 2 * 1)
        (TauCeti.h2DerivToH1L w) x := (hasDerivAt_toZeroAtInfty_h2 w x).deriv

/-- Every function in `H¹(ℝ)` is continuous. -/
theorem MemH1.continuous {f : ℝ → ℝ} (hf : MemH1 f) : Continuous f := by
  obtain ⟨w, hw⟩ := hf
  rw [show f = TauCeti.Wkp.toZeroAtInfty hfinR1 w from funext fun x ↦ (hw x).symm]
  exact (TauCeti.Wkp.toZeroAtInfty hfinR1 (w : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1)).continuous

/-- Every function in `H²(ℝ)` belongs to `H¹(ℝ)`. -/
theorem MemH2.memH1 {f : ℝ → ℝ} (hf : MemH2 f) : MemH1 f := by
  obtain ⟨w, hw⟩ := hf
  exact ⟨TauCeti.h2ToH1L w, fun x ↦
    (congrFun (congrArg DFunLike.coe (toZeroAtInfty_h2ToH1L_eq w)) x).trans (hw x)⟩

/-- Every function in `H¹(ℝ)` lies in `L²(ℝ)`. -/
theorem MemH1.memLp_two {f : ℝ → ℝ} (hf : MemH1 f) : MemLp f 2 (volume : Measure ℝ) := by
  obtain ⟨w, hw⟩ := hf
  have hae : f =ᵐ[volume] (TauCeti.h1ValueL w : ℝ → ℝ) := by
    filter_upwards [TauCeti.Wkp.value_ae_eq_toZeroAtInfty hfinR1
      (w : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1)] with x hx
    exact ((hw x).symm.trans hx.symm).trans (by
      rw [TauCeti.Wkp.value_one (w : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1),
        TauCeti.coeFn_h1ValueL])
  exact (Lp.memLp (TauCeti.h1ValueL w)).ae_eq hae.symm

/-- Every function in `H²(ℝ)` lies in `L²(ℝ)`. -/
theorem MemH2.memLp_two {f : ℝ → ℝ} (hf : MemH2 f) : MemLp f 2 (volume : Measure ℝ) :=
  hf.memH1.memLp_two

/-- Every function in `H²(ℝ)` is square-integrable on `ℝ`. -/
theorem MemH2.integrable_sq {f : ℝ → ℝ} (hf : MemH2 f) :
    MeasureTheory.Integrable (fun x ↦ (f x) ^ 2) :=
  (memLp_two_iff_integrable_sq hf.memLp_two.aestronglyMeasurable).mp hf.memLp_two

/-- Every compactly supported function in `H²(ℝ)` is integrable on `ℝ`. -/
theorem MemH2.integrable_of_hasCompactSupport {f : ℝ → ℝ} (hf : MemH2 f)
    (hsupp : HasCompactSupport f) : MeasureTheory.Integrable f :=
  hf.contDiff_one.continuous.integrable_of_hasCompactSupport hsupp

/-- Every compactly supported `C²(ℝ)` function belongs to `H²(ℝ)`. -/
theorem memH2_of_contDiff_two_hasCompactSupport {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) : MemH2 f := by
  have hf0 := hf.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hsupp
  have hf1 := (hf.continuous_deriv (by norm_num)).memLp_of_hasCompactSupport
    (p := 2) (μ := volume) hsupp.deriv
  have hf2 := ((contDiff_succ_iff_deriv.mp hf).2.2.continuous_deriv
    le_rfl).memLp_of_hasCompactSupport (p := 2) (μ := volume) hsupp.deriv.deriv
  let w := TauCeti.h2OfContDiff hf hf0 hf1 hf2
  refine ⟨w, fun x ↦ ?_⟩
  have hae : (TauCeti.Wkp.toZeroAtInfty hfinR2 w : ℝ → ℝ) =ᵐ[volume] f := by
    filter_upwards [TauCeti.Wkp.value_ae_eq_toZeroAtInfty hfinR2 w,
      TauCeti.h2ValueL_h2OfContDiff_ae hf hf0 hf1 hf2] with y hy1 hy2
    rw [← hy1, ← TauCeti.coeFn_h2ValueL w y, hy2]
  exact congrFun ((Continuous.ae_eq_iff_eq (volume : Measure ℝ)
    (TauCeti.Wkp.toZeroAtInfty hfinR2 w).continuous hf.continuous).mp hae) x

/-- If `fun x ↦ ρ₀ x - c` belongs to `H²(ℝ)`, then `ρ₀` is `C¹(ℝ)`. -/
theorem contDiff_one_of_memH2_sub_const {ρ₀ : ℝ → ℝ} {c : ℝ} (h : MemH2 (fun x ↦ ρ₀ x - c)) :
    ContDiff ℝ 1 ρ₀ := by
  rw [show ρ₀ = fun x ↦ (ρ₀ x - c) + c from funext fun x ↦ by ring]
  exact h.contDiff_one.add contDiff_const

/-- If `ρ₀ : ℝ → ℝ` is `C²` and `fun x ↦ ρ₀ x - c` has compact support, then
`fun x ↦ ρ₀ x - c` belongs to `H²(ℝ)`. -/
theorem memH2_sub_const_of_contDiff_two_hasCompactSupport {ρ₀ : ℝ → ℝ} {c : ℝ}
    (hρ : ContDiff ℝ 2 ρ₀) (hsupp : HasCompactSupport (fun x ↦ ρ₀ x - c)) :
    MemH2 (fun x ↦ ρ₀ x - c) :=
  memH2_of_contDiff_two_hasCompactSupport (hρ.sub contDiff_const) hsupp

/-- Relationship between `MemH2 (fun x ↦ ρ₀ x - c)` and `ContDiff` regularity of `ρ₀` when
`fun x ↦ ρ₀ x - c` has compact support. -/
theorem memH2_iff_memH2_sub_const_of_hasCompactSupport {ρ₀ : ℝ → ℝ} (c : ℝ)
    (hsupp : HasCompactSupport (fun x ↦ ρ₀ x - c)) :
    (MemH2 (fun x ↦ ρ₀ x - c) → ContDiff ℝ 1 ρ₀) ∧
      (ContDiff ℝ 2 ρ₀ → MemH2 (fun x ↦ ρ₀ x - c)) :=
  ⟨contDiff_one_of_memH2_sub_const,
    fun hρ ↦ memH2_sub_const_of_contDiff_two_hasCompactSupport hρ hsupp⟩

/-! ### Isometric coordinate identification and `Wkp` ↔ `BesselPotentialSpace` CLMs -/

/-- Canonical real linear isometry equivalence `ℝ ≃ₗᵢ[ℝ] CoordinateSpace 1`. -/
@[expose, nolint defsWithUnderscore] def coordOneEquiv : ℝ ≃ₗᵢ[ℝ] TauCeti.CoordinateSpace 1 where
  toFun := EuclideanSpace.single 0
  invFun v := v 0
  left_inv x := by simp
  right_inv v := by ext i; fin_cases i; simp
  map_add' x y := by ext i; fin_cases i; simp
  map_smul' c x := by ext i; fin_cases i; simp
  norm_map' x := by rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

/-- Evaluation of `coordOneEquiv`. -/
@[simp, grind =] theorem coordOneEquiv_apply (x : ℝ) :
    coordOneEquiv x = EuclideanSpace.single 0 x := rfl

/-- Evaluation of `coordOneEquiv.symm`. -/
@[simp, grind =] theorem coordOneEquiv_symm_apply (v : TauCeti.CoordinateSpace 1) :
    coordOneEquiv.symm v = v 0 := rfl

private abbrev castLpCoord {μ ν : Measure Coord1} (h : μ = ν) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) h).toLinearIsometry.toContinuousLinearMap
private lemma castLpCoord_coeFn {μ ν : Measure Coord1} (h : μ = ν) (f : Lp ℝ 2 μ) (y : Coord1) :
    (castLpCoord h f : Coord1 → ℝ) y = (f : Coord1 → ℝ) y := TauCeti.coeFn_castLpₗᵢ h f y

private lemma memSobolev_re_of_memSobolev {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] :
    ∀ (k : ℕ) (u : Lp ℂ 2 (volume : Measure E)), MemSobolev (k : ℝ) 2 (u : 𝓢'(E, ℂ)) →
      MemSobolev (k : ℝ) 2
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (Complex.reCLM.compLp u)))
  | 0, _, _ => by rw [Nat.cast_zero]; exact (memSobolev_zero_iff (p := 2)).mpr ⟨_, rfl⟩
  | k + 1, u, hu => by
    rw [Nat.cast_succ, memSobolev_natCast_add_one_iff ENNReal.one_lt_two ENNReal.ofNat_ne_top]
      at hu ⊢
    refine ⟨(memSobolev_zero_iff (p := 2)).mpr ⟨_, rfl⟩, fun v ↦ ?_⟩
    have hv : MemSobolev (k : ℝ) 2 (∂_{v} (u : 𝓢'(E, ℂ))) := hu.2 v
    obtain ⟨u', hu'⟩ := memSobolev_zero_iff.mp
      (hv.mono_of_one_lt ENNReal.one_lt_two ENNReal.ofNat_ne_top (Nat.cast_nonneg k))
    have hline := (TauCeti.hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_eq u u' v).mpr
      hu'
    have hline_re := ((hline.clm_comp Complex.reCLM).congr_ae
      (ae_restrict_of_ae (Complex.reCLM.coeFn_compLp' u).symm)).congr_ae_deriv
      (ae_restrict_of_ae (Complex.reCLM.coeFn_compLp' u').symm)
    rw [(TauCeti.hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq
      (Complex.reCLM.compLp u) (Complex.reCLM.compLp u') v).mp hline_re]
    exact memSobolev_re_of_memSobolev k u' (hu' ▸ hv)

private def compCoordSymmL : W1R →L[ℝ] W1C := TauCeti.W1p.compAffineIsometryEquivL
  (U := ⊤) (V := ⊤) coordOneEquiv.symm.toAffineIsometryEquiv (by simp)
private def compCoordL : W1C →L[ℝ] W1R := TauCeti.W1p.compAffineIsometryEquivL
  (U := ⊤) (V := ⊤) coordOneEquiv.toAffineIsometryEquiv (by simp)
private def wkp1ToCoordLpL : W1R →L[ℝ] Lp ℝ 2 (volume : Measure Coord1) :=
  (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) coordOneEquiv.symm
    coordOneEquiv.symm.measurePreserving).toContinuousLinearMap.comp TauCeti.h1ValueL

private lemma wkp1ToCoordLpL_ae (w₁ : W1R) :
    (wkp1ToCoordLpL w₁ : Coord1 → ℝ) =ᵐ[volume]
      fun y ↦ TauCeti.Wkp.toZeroAtInfty hfinR1 w₁ (coordOneEquiv.symm y) := by
  have hval : (TauCeti.h1ValueL w₁ : ℝ → ℝ) =ᵐ[volume] TauCeti.Wkp.toZeroAtInfty hfinR1
      (w₁ : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1) := by
    filter_upwards [TauCeti.Wkp.value_ae_eq_toZeroAtInfty hfinR1
      (w₁ : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1)] with x hx
    rw [TauCeti.coeFn_h1ValueL, ← TauCeti.Wkp.value_one
      (w₁ : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1), hx]
  filter_upwards [Lp.coeFn_compMeasurePreserving (TauCeti.h1ValueL w₁)
    coordOneEquiv.symm.measurePreserving,
    coordOneEquiv.symm.measurePreserving.quasiMeasurePreserving.ae hval] with y hy1 hy2 using
      hy1.trans hy2

private lemma wkp1ToCoordLpL_eq_compCoordSymm (w₁ : W1R) :
    wkp1ToCoordLpL w₁ =
      castLpCoord restrict_top_coordOne (TauCeti.W1p.value (compCoordSymmL w₁)) := by
  apply Lp.ext
  have h2 := (TauCeti.W1p.value_compAffineIsometryEquivL_ae (U := ⊤) (V := ⊤)
    coordOneEquiv.symm.toAffineIsometryEquiv (by simp) w₁).filter_mono
    (ae_mono restrict_top_coordOne.ge)
  filter_upwards [Lp.coeFn_compMeasurePreserving (TauCeti.h1ValueL w₁)
    coordOneEquiv.symm.measurePreserving, h2] with y hy1 hy2
  simp only [LinearIsometryEquiv.coe_toAffineIsometryEquiv] at hy2
  dsimp only [wkp1ToCoordLpL, compCoordSymmL]
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    Lp.compMeasurePreservingₗᵢ_apply, hy1, Function.comp_apply, TauCeti.coeFn_h1ValueL,
    castLpCoord_coeFn, ← hy2]

private lemma memSobolev_wkp1ToCoord (w₁ : W1R) :
    MemSobolev (1 : ℝ) 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (wkp1ToCoordLpL w₁))) := by
  rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num]
  refine (Lp.memSobolev_natCast_iff_exists_wkp_value_eq ENNReal.one_lt_two
    ENNReal.ofNat_ne_top 1 (wkp1ToCoordLpL w₁)).mpr ⟨compCoordSymmL w₁, ?_⟩
  have hc := congrFun (congrArg (fun f : Lp ℝ 2 volume ↦ (f : Coord1 → ℝ))
    (wkp1ToCoordLpL_eq_compCoordSymm w₁))
  exact Eventually.of_forall fun y ↦ by
    rw [TauCeti.Wkp.value_one (compCoordSymmL w₁ : TauCeti.Wkp (volume : Measure Coord1) ⊤ 2 1),
      hc y, castLpCoord_coeFn]

private lemma memSobolev_wkp2ToCoord (w : W2R) :
    MemSobolev (2 : ℝ) 2 (Lp.toTemperedDistribution
      (Complex.ofRealCLM.compLp (wkp1ToCoordLpL (TauCeti.h2ToH1L w)))) := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
  refine (Lp.memSobolev_natCast_iff_exists_wkp_value_eq ENNReal.one_lt_two
    ENNReal.ofNat_ne_top 2 (wkp1ToCoordLpL (TauCeti.h2ToH1L w))).mpr ?_
  let u₁ : W1C := compCoordSymmL (TauCeti.h2ToH1L w)
  let v₁ : W1C := compCoordSymmL (TauCeti.h2DerivToH1L w)
  have hgrad : ∀ᵐ y ∂(volume : Measure Coord1),
      TauCeti.W1p.gradient u₁ y = (TauCeti.W1p.value v₁ y) • coordOneEquiv 1 := by
    have hg1 := (TauCeti.W1p.gradient_compAffineIsometryEquivL_ae (U := ⊤) (V := ⊤)
      coordOneEquiv.symm.toAffineIsometryEquiv (by simp) (TauCeti.h2ToH1L w)).filter_mono
      (ae_mono restrict_top_coordOne.ge)
    have hv1 := (TauCeti.W1p.value_compAffineIsometryEquivL_ae (U := ⊤) (V := ⊤)
      coordOneEquiv.symm.toAffineIsometryEquiv (by simp) (TauCeti.h2DerivToH1L w)).filter_mono
      (ae_mono restrict_top_coordOne.ge)
    have hdv : (TauCeti.W1p.gradient (TauCeti.h2ToH1L w) : ℝ → ℝ) =ᵐ[volume]
        TauCeti.W1p.value (TauCeti.h2DerivToH1L w) := Eventually.of_forall fun x ↦ by
      have hx := congrFun (congrArg (fun f : Lp ℝ 2 volume ↦ (f : ℝ → ℝ))
        (TauCeti.h1ValueL_h2DerivToH1L w)) x
      rw [TauCeti.h2DerivL_apply, TauCeti.coeFn_h1DerivL, TauCeti.coeFn_h1ValueL] at hx
      exact hx.symm
    filter_upwards [hg1, hv1, coordOneEquiv.symm.measurePreserving.quasiMeasurePreserving.ae hdv]
      with y hy1 hy2 hy3
    simp only [LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv,
      LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.coe_toAffineIsometryEquiv] at hy1 hy2
    dsimp only [u₁, compCoordSymmL]; rw [hy1, hy3, ← hy2]
    change coordOneEquiv (TauCeti.W1p.value v₁ y) = (TauCeti.W1p.value v₁ y) • coordOneEquiv 1
    rw [← map_smul, smul_eq_mul, mul_one]
  obtain ⟨w₂, hw₂⟩ : ∃ w₂ : W2C, TauCeti.Wkp.value 2 w₂ = TauCeti.W1p.value u₁ := by
    refine (TauCeti.Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn 1
      (TauCeti.W1p.value u₁)).mpr fun m ↦ ?_
    let w' : W1C := (m 0) • v₁
    refine ⟨w', ((TauCeti.W1p.hasWeakFDerivOn u₁).hasWeakLineDerivOn m).congr_ae_deriv ?_⟩
    have hval : TauCeti.Wkp.value 1 (w' : TauCeti.Wkp (volume : Measure Coord1) ⊤ 2 1) =
        TauCeti.W1p.value w' := TauCeti.Wkp.value_one _
    filter_upwards [ae_restrict_of_ae hgrad, TauCeti.W1p.value_smul_ae (m 0) v₁] with y hy hsm
    have hvy := congrFun (congrArg (fun f : Lp ℝ 2 _ ↦ (f : Coord1 → ℝ)) hval) y
    rw [hy, innerSL_apply_apply, real_inner_smul_left, coordOneEquiv_apply]
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, hvy]
    change TauCeti.W1p.value v₁ y * m 0 = TauCeti.W1p.value ((m 0) • v₁) y
    rw [hsm, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨w₂, Eventually.of_forall fun y ↦ ?_⟩
  have hc := congrFun (congrArg (fun f : Lp ℝ 2 volume ↦ (f : Coord1 → ℝ))
    (wkp1ToCoordLpL_eq_compCoordSymm (TauCeti.h2ToH1L w))) y
  rw [hw₂, hc, castLpCoord_coeFn]

private lemma toTemperedDistribution_lp_injective {f g : Lp ℂ 2 (volume : Measure Coord1)}
    (h : (f : 𝓢'(Coord1, ℂ)) = (g : 𝓢'(Coord1, ℂ))) : f = g := by
  have htoD : ∀ z : Lp ℂ 2 (volume : Measure Coord1),
      ((BesselPotentialSpace.toLpₗᵢ Coord1 ℂ 0 2).symm z).toDistr =
        (z : 𝓢'(Coord1, ℂ)) := fun z ↦ by
    have hb := ((BesselPotentialSpace.toLpₗᵢ Coord1 ℂ 0 2).symm z).bessel_toDistr_eq_toLp
    rwa [besselPotential_zero, ContinuousLinearMap.id_apply, ← BesselPotentialSpace.toLpₗᵢ_apply,
      LinearIsometryEquiv.apply_symm_apply] at hb
  exact (BesselPotentialSpace.toLpₗᵢ Coord1 ℂ 0 2).symm.injective
    (BesselPotentialSpace.ext (by rw [htoD, htoD, h]))

private def besselToL2RealL {r : ℝ} (hr : 0 ≤ r) :
    H^{r}(Coord1, ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure Coord1) :=
  (((BesselPotentialSpace.toLpₗᵢ Coord1 ℂ 0 2).toLinearIsometry.toContinuousLinearMap).comp
    (BesselPotentialSpace.inclusion hr)).restrictScalars ℝ
private lemma besselToL2RealL_apply {r : ℝ} (hr : 0 ≤ r) (u : H^{r}(Coord1, ℂ)) :
    besselToL2RealL hr u = (BesselPotentialSpace.inclusion hr u).toLp := by
  simp only [besselToL2RealL, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, BesselPotentialSpace.toLpₗᵢ_apply]
private lemma besselToL2RealL_injective {r : ℝ} (hr : 0 ≤ r) :
    Function.Injective (besselToL2RealL hr) := fun _ _ h ↦
  BesselPotentialSpace.eq_of_inclusion_toLp_ae_eq hr
    (Lp.ext_iff.mp (by simpa only [besselToL2RealL_apply] using h))
private lemma besselToL2RealL_toDistr {r : ℝ} (hr : 0 ≤ r) (u : H^{r}(Coord1, ℂ)) :
    (besselToL2RealL hr u : 𝓢'(Coord1, ℂ)) = u.toDistr := by
  rw [besselToL2RealL_apply, ← (BesselPotentialSpace.inclusion hr u).bessel_toDistr_eq_toLp,
    besselPotential_zero, ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistr_inclusion]
private lemma besselToL2RealL_inclusion_eq {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (z : H^{s}(Coord1, ℂ)) :
    besselToL2RealL hr (BesselPotentialSpace.inclusion hrs z) =
      besselToL2RealL (hr.trans hrs) z := toTemperedDistribution_lp_injective <| by
  rw [besselToL2RealL_toDistr, besselToL2RealL_toDistr, BesselPotentialSpace.toDistr_inclusion]

private def wkp1ToCoordComplexL : W1R →L[ℝ] Lp ℂ 2 (volume : Measure Coord1) :=
  (Complex.ofRealCLM.compLpL 2 (volume : Measure Coord1)).comp wkp1ToCoordLpL
private lemma wkp1ToCoordComplexL_eq_compLp (w₁ : W1R) :
    wkp1ToCoordComplexL w₁ = Complex.ofRealCLM.compLp (wkp1ToCoordLpL w₁) := Lp.ext <|
  (Complex.ofRealCLM.coeFn_compLpL _).trans (Complex.ofRealCLM.coeFn_compLp' _).symm

private def besselToRealLpL {r : ℝ} (hr : 0 ≤ r) :
    H^{r}(Coord1, ℂ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) coordOneEquiv
    coordOneEquiv.measurePreserving).toContinuousLinearMap.comp
    ((Complex.reCLM.compLpL 2 (volume : Measure Coord1)).comp (besselToL2RealL hr))
private lemma besselToRealLpL_ae {r : ℝ} (hr : 0 ≤ r) (z : H^{r}(Coord1, ℂ)) :
    (besselToRealLpL hr z : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ ((besselToL2RealL hr z : Coord1 → ℂ) (coordOneEquiv x)).re := by
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (Complex.reCLM.compLpL 2 (volume : Measure Coord1) (besselToL2RealL hr z))
      coordOneEquiv.measurePreserving,
    coordOneEquiv.measurePreserving.quasiMeasurePreserving.ae
      (Complex.reCLM.coeFn_compLpL (besselToL2RealL hr z))] with x hx1 hx2 using hx1.trans hx2

private def clmOfInjectiveContinuous {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → F) (ι : F →L[ℝ] G) (hι : Function.Injective ι) (L : E →L[ℝ] G)
    (hcompat : ∀ x, ι (f x) = L x) : E →L[ℝ] F :=
  let g : E →ₗ[ℝ] F :=
    { toFun := f
      map_add' x y := hι (by rw [map_add, hcompat, hcompat, hcompat, map_add])
      map_smul' c x := hι (by rw [map_smul, hcompat, hcompat, RingHom.id_apply, map_smul]) }
  ContinuousLinearMap.ofSeqClosedGraph (g := g) fun u x y hu hy ↦ hι <| by
    have h1 : Tendsto (fun n ↦ L (u n)) atTop (𝓝 (L x)) := (L.continuous.tendsto x).comp hu
    have h2 : Tendsto (fun n ↦ L (u n)) atTop (𝓝 (ι y)) :=
      ((ι.continuous.tendsto y).comp hy).congr fun n ↦ hcompat (u n)
    change ι y = ι (f x)
    rw [hcompat]; exact tendsto_nhds_unique h2 h1

/-- Canonical bounded `ℝ`-linear map
`H¹(ℝ) →L[ℝ] BesselPotentialSpace (CoordinateSpace 1) ℂ 1 2`. -/
@[nolint defsWithUnderscore] def wkp1ToBesselL :
    TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 →L[ℝ]
      BesselPotentialSpace (TauCeti.CoordinateSpace 1) ℂ 1 2 :=
  clmOfInjectiveContinuous (fun w₁ ↦ (memSobolev_wkp1ToCoord w₁).toBesselPotentialSpace)
    (besselToL2RealL zero_le_one) (besselToL2RealL_injective zero_le_one) wkp1ToCoordComplexL
    fun w₁ ↦ toTemperedDistribution_lp_injective <| by
      rw [besselToL2RealL_toDistr, wkp1ToCoordComplexL_eq_compLp,
        MemSobolev.toBesselPotentialSpace_toDistr]

/-- Canonical bounded `ℝ`-linear map
`H²(ℝ) →L[ℝ] BesselPotentialSpace (CoordinateSpace 1) ℂ 2 2`. -/
@[nolint defsWithUnderscore] def wkp2ToBesselL :
    TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 2 →L[ℝ]
      BesselPotentialSpace (TauCeti.CoordinateSpace 1) ℂ 2 2 :=
  clmOfInjectiveContinuous (fun w ↦ (memSobolev_wkp2ToCoord w).toBesselPotentialSpace)
    (besselToL2RealL (by norm_num)) (besselToL2RealL_injective (by norm_num))
    (wkp1ToCoordComplexL.comp TauCeti.h2ToH1L)
    fun w ↦ toTemperedDistribution_lp_injective <| by
      rw [besselToL2RealL_toDistr, ContinuousLinearMap.comp_apply, wkp1ToCoordComplexL_eq_compLp,
        MemSobolev.toBesselPotentialSpace_toDistr]

private lemma exists_wkp1_of_bessel1 (z₁ : H^{1}(Coord1, ℂ)) :
    ∃ wC : W1C, (TauCeti.W1p.value wC : Coord1 → ℝ) =ᵐ[volume]
      Complex.reCLM.compLp (besselToL2RealL zero_le_one z₁) := by
  have hm : MemSobolev ((1 : ℕ) : ℝ) 2 (Lp.toTemperedDistribution
      (Complex.ofRealCLM.compLp (Complex.reCLM.compLp (besselToL2RealL zero_le_one z₁)))) := by
    simpa only [Nat.cast_one] using memSobolev_re_of_memSobolev 1 (besselToL2RealL zero_le_one z₁)
      (by simpa only [Nat.cast_one, besselToL2RealL_toDistr] using z₁.memSobolev_toDistr)
  obtain ⟨wC, hwC⟩ := (Lp.memSobolev_natCast_iff_exists_wkp_value_eq ENNReal.one_lt_two
    ENNReal.ofNat_ne_top 1 _).mp hm
  exact ⟨wC, by rw [← TauCeti.Wkp.value_one wC]; exact hwC⟩

private lemma h1ValueL_compCoord_of_bessel1 (z₁ : H^{1}(Coord1, ℂ)) :
    TauCeti.h1ValueL (compCoordL (exists_wkp1_of_bessel1 z₁).choose) =
      besselToRealLpL zero_le_one z₁ := by
  apply Lp.ext
  have h1 := (TauCeti.W1p.value_compAffineIsometryEquivL_ae (U := ⊤) (V := ⊤)
    coordOneEquiv.toAffineIsometryEquiv (by simp) (exists_wkp1_of_bessel1 z₁).choose).filter_mono
    (ae_mono restrict_top_real.ge)
  filter_upwards [h1, coordOneEquiv.measurePreserving.quasiMeasurePreserving.ae
      (exists_wkp1_of_bessel1 z₁).choose_spec,
    coordOneEquiv.measurePreserving.quasiMeasurePreserving.ae
      (Complex.reCLM.coeFn_compLp (besselToL2RealL zero_le_one z₁)),
    besselToRealLpL_ae zero_le_one z₁] with x hx1 hx2 hx3 hx4
  dsimp only [compCoordL]; rw [TauCeti.coeFn_h1ValueL, hx1]
  change TauCeti.W1p.value (exists_wkp1_of_bessel1 z₁).choose (coordOneEquiv x) = _
  rw [hx2, hx3, Complex.reCLM_apply, ← hx4]

/-- Canonical bounded `ℝ`-linear map
`BesselPotentialSpace (CoordinateSpace 1) ℂ 1 2 →L[ℝ] H¹(ℝ)`. -/
@[nolint defsWithUnderscore] def bessel1ToWkpL :
    BesselPotentialSpace (TauCeti.CoordinateSpace 1) ℂ 1 2 →L[ℝ]
      TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 :=
  clmOfInjectiveContinuous (fun z₁ ↦ compCoordL (exists_wkp1_of_bessel1 z₁).choose)
    TauCeti.h1ValueL TauCeti.h1ValueL_injective (besselToRealLpL zero_le_one)
    h1ValueL_compCoord_of_bessel1

private lemma bessel2_deriv_compat (z : H^{2}(Coord1, ℂ)) :
    TauCeti.h1ValueL (bessel1ToWkpL (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2 - 1)
      (BesselPotentialSpace.besselLineDerivCLM 2 (coordOneEquiv 1) z))) =
    TauCeti.h1DerivL (bessel1ToWkpL (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2)
      z)) := by
  let u := bessel1ToWkpL (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) z)
  let dz := BesselPotentialSpace.besselLineDerivCLM 2 (coordOneEquiv 1) z
  let v := bessel1ToWkpL (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) dz)
  let zL2 := besselToL2RealL (by norm_num) z
  let dzL2 := besselToL2RealL (by norm_num : (0 : ℝ) ≤ 2 - 1) dz
  have hlineC : TauCeti.HasWeakLineDerivOn volume ⊤ zL2 dzL2 (coordOneEquiv 1) :=
    (TauCeti.hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_eq zL2 dzL2
      (coordOneEquiv 1)).mpr <| by
        rw [besselToL2RealL_toDistr, besselToL2RealL_toDistr,
          BesselPotentialSpace.toDistr_besselLineDerivCLM]
  have hlineR := ((hlineC.clm_comp Complex.reCLM).congr_ae
    (ae_restrict_of_ae (Complex.reCLM.coeFn_compLp' zL2).symm)).congr_ae_deriv
    (ae_restrict_of_ae (Complex.reCLM.coeFn_compLp' dzL2).symm)
  have huC_eq : (TauCeti.W1p.value (compCoordSymmL u) : Coord1 → ℝ) =ᵐ[volume]
      Complex.reCLM.compLp zL2 := by
    have h1 := (TauCeti.W1p.value_compAffineIsometryEquivL_ae (U := ⊤) (V := ⊤)
      coordOneEquiv.symm.toAffineIsometryEquiv (by simp) u).filter_mono
      (ae_mono restrict_top_coordOne.ge)
    have hu0 := h1ValueL_compCoord_of_bessel1 (BesselPotentialSpace.inclusion (by norm_num) z)
    have h2 := coordOneEquiv.symm.measurePreserving.quasiMeasurePreserving.ae (besselToRealLpL_ae
      zero_le_one (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) z))
    filter_upwards [h1, h2, Complex.reCLM.coeFn_compLp zL2] with y hy1 hy2 hy3
    dsimp only [compCoordSymmL]; rw [hy1]
    change TauCeti.W1p.value u (coordOneEquiv.symm y) = _
    rw [← TauCeti.coeFn_h1ValueL u, show TauCeti.h1ValueL u = _ from hu0, hy2,
      coordOneEquiv.apply_symm_apply, besselToL2RealL_inclusion_eq, hy3, Complex.reCLM_apply]
  have hae_grad : (fun y ↦ innerSL ℝ (TauCeti.W1p.gradient (compCoordSymmL u) y)
      (coordOneEquiv 1)) =ᵐ[volume] Complex.reCLM.compLp dzL2 :=
    ((((TauCeti.W1p.hasWeakFDerivOn (compCoordSymmL u)).hasWeakLineDerivOn
      (coordOneEquiv 1)).congr_ae (ae_restrict_of_ae huC_eq)).ae_eq hlineR).filter_mono
      (ae_mono restrict_top_coordOne.ge)
  apply Lp.ext
  have hg_u := (TauCeti.W1p.gradient_compAffineIsometryEquivL_ae (U := ⊤) (V := ⊤)
    coordOneEquiv.symm.toAffineIsometryEquiv (by simp) u).filter_mono
    (ae_mono restrict_top_coordOne.ge)
  have hv0 := h1ValueL_compCoord_of_bessel1 (BesselPotentialSpace.inclusion (by norm_num) dz)
  filter_upwards [coordOneEquiv.measurePreserving.quasiMeasurePreserving.ae hae_grad,
    coordOneEquiv.measurePreserving.quasiMeasurePreserving.ae hg_u, besselToRealLpL_ae zero_le_one
      (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) dz),
    coordOneEquiv.measurePreserving.quasiMeasurePreserving.ae (Complex.reCLM.coeFn_compLp dzL2)]
    with x hx1 hx2 hx3 hx4
  change (TauCeti.h1ValueL v : ℝ → ℝ) x = (TauCeti.h1DerivL u : ℝ → ℝ) x
  rw [show TauCeti.h1ValueL v = _ from hv0, hx3, besselToL2RealL_inclusion_eq,
    ← Complex.reCLM_apply, ← hx4, ← hx1]
  dsimp only [compCoordSymmL]; rw [hx2]
  simp only [LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
  change innerSL ℝ (coordOneEquiv (TauCeti.W1p.gradient u
    (coordOneEquiv.symm (coordOneEquiv x)))) (coordOneEquiv 1) = _
  rw [coordOneEquiv.symm_apply_apply, innerSL_apply_apply, coordOneEquiv.inner_map_map,
    TauCeti.coeFn_h1DerivL]; simp

/-- Canonical bounded `ℝ`-linear map
`BesselPotentialSpace (CoordinateSpace 1) ℂ 2 2 →L[ℝ] H²(ℝ)`. -/
@[nolint defsWithUnderscore] def bessel2ToWkpL :
    BesselPotentialSpace (TauCeti.CoordinateSpace 1) ℂ 2 2 →L[ℝ]
      TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 2 :=
  clmOfInjectiveContinuous
    (fun z ↦ TauCeti.h2MkOfH1Deriv
      (bessel1ToWkpL (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) z))
      (bessel1ToWkpL (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2 - 1)
        (BesselPotentialSpace.besselLineDerivCLM 2 (coordOneEquiv 1) z)))
      (bessel2_deriv_compat z))
    TauCeti.h2ValueL TauCeti.h2ValueL_injective
    ((besselToRealLpL zero_le_one).comp
      ((BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2)).restrictScalars ℝ))
    fun z ↦ by
      rw [TauCeti.h2ValueL_h2MkOfH1Deriv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars']
      exact h1ValueL_compCoord_of_bessel1 _

/-- `wkp2ToBesselL` commutes with the Sobolev inclusions `H² ↪ H¹`. -/
theorem inclusion_wkp2ToBesselL
    (w : TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 2) :
    BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) (wkp2ToBesselL w) =
      wkp1ToBesselL (TauCeti.h2ToH1L w) := by
  apply besselToL2RealL_injective zero_le_one; rw [besselToL2RealL_inclusion_eq]
  apply toTemperedDistribution_lp_injective; rw [besselToL2RealL_toDistr, besselToL2RealL_toDistr]
  change ((memSobolev_wkp2ToCoord w).toBesselPotentialSpace).toDistr =
    ((memSobolev_wkp1ToCoord (TauCeti.h2ToH1L w)).toBesselPotentialSpace).toDistr
  rw [MemSobolev.toBesselPotentialSpace_toDistr, MemSobolev.toBesselPotentialSpace_toDistr]

/-- `bessel2ToWkpL` commutes with the Sobolev inclusions `H² ↪ H¹`. -/
theorem h2ToH1L_bessel2ToWkpL (z : BesselPotentialSpace (TauCeti.CoordinateSpace 1) ℂ 2 2) :
    TauCeti.h2ToH1L (bessel2ToWkpL z) =
      bessel1ToWkpL (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) z) :=
  TauCeti.h2ToH1L_h2MkOfH1Deriv _ _ _

private lemma toZB2_eq_toZB1 (z : H^{2}(Coord1, ℂ)) (y : Coord1) :
    toZB2 z y = toZB1 (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) z) y := by
  have h2 := BesselPotentialSpace.ae_eq_toZeroAtInftyCLM hfinC1
    (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) z)
  rw [BesselPotentialSpace.inclusion_inclusion] at h2
  exact congrFun ((Continuous.ae_eq_iff_eq (volume : Measure Coord1) (toZB2 z).continuous
    (toZB1 (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) z)).continuous).mp
    ((BesselPotentialSpace.ae_eq_toZeroAtInftyCLM hfinC2 z).symm.trans h2)) y

private lemma toZeroAtInftyCLM_wkp1ToBesselL (w₁ : W1R) (x : ℝ) :
    toZB1 (wkp1ToBesselL w₁) (coordOneEquiv x) = (TauCeti.Wkp.toZeroAtInfty hfinR1 w₁ x : ℂ) := by
  have hw : besselToL2RealL zero_le_one (wkp1ToBesselL w₁) = wkp1ToCoordComplexL w₁ :=
    toTemperedDistribution_lp_injective <| by
      rw [besselToL2RealL_toDistr, wkp1ToCoordComplexL_eq_compLp]
      exact MemSobolev.toBesselPotentialSpace_toDistr _
  have hae : (toZB1 (wkp1ToBesselL w₁) : Coord1 → ℂ) =ᵐ[volume]
      fun y ↦ (TauCeti.Wkp.toZeroAtInfty hfinR1 w₁ (coordOneEquiv.symm y) : ℂ) := by
    have h1 := BesselPotentialSpace.ae_eq_toZeroAtInftyCLM hfinC1 (wkp1ToBesselL w₁)
    rw [← besselToL2RealL_apply, hw, wkp1ToCoordComplexL_eq_compLp] at h1
    filter_upwards [h1, Complex.ofRealCLM.coeFn_compLp (wkp1ToCoordLpL w₁), wkp1ToCoordLpL_ae w₁]
      with y hy1 hy2 hy3
    rw [← hy1, hy2, Complex.ofRealCLM_apply, hy3]
  have hc : Continuous (fun y : Coord1 ↦ (TauCeti.Wkp.toZeroAtInfty hfinR1
      (w₁ : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1) (coordOneEquiv.symm y) : ℂ)) :=
    Complex.continuous_ofReal.comp ((TauCeti.Wkp.toZeroAtInfty hfinR1
      (w₁ : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1)).continuous.comp coordOneEquiv.symm.continuous)
  simpa using congrFun ((Continuous.ae_eq_iff_eq (volume : Measure Coord1)
    (toZB1 (wkp1ToBesselL w₁)).continuous hc).mp hae) (coordOneEquiv x)

/-- Evaluation of `TauCeti.sobolevVectorRep` on `wkp2ToBesselL w` recovers the real continuous
representative of `w`. -/
theorem sobolevVectorRep_wkp2ToBesselL
    (w : TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 2) (x : ℝ) :
    TauCeti.sobolevVectorRep (by norm_num) (fun _ : Fin 1 ↦ wkp2ToBesselL w)
        (coordOneEquiv x) 0 =
      (TauCeti.Wkp.toZeroAtInfty (by simp : Module.finrank ℝ ℝ < 2 * 2) w x : ℂ) := by
  rw [TauCeti.sobolevVectorRep_apply, toZB2_eq_toZB1, inclusion_wkp2ToBesselL,
    toZeroAtInftyCLM_wkp1ToBesselL]
  exact congrArg (Complex.ofReal : ℝ → ℂ)
    (congrFun (congrArg DFunLike.coe (toZeroAtInfty_h2ToH1L_eq w)) x)

/-- Pointwise evaluation of `bessel1ToWkpL z₁`. -/
theorem toZeroAtInfty_bessel1ToWkpL
    (z₁ : BesselPotentialSpace (TauCeti.CoordinateSpace 1) ℂ 1 2) (x : ℝ) :
    TauCeti.Wkp.toZeroAtInfty (by simp : Module.finrank ℝ ℝ < 2 * 1) (bessel1ToWkpL z₁) x =
      (BesselPotentialSpace.toZeroAtInftyCLM (by simp) z₁ (coordOneEquiv x)).re := by
  have hae : (TauCeti.Wkp.toZeroAtInfty hfinR1
      (bessel1ToWkpL z₁ : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1) : ℝ → ℝ) =ᵐ[volume]
      fun y ↦ (toZB1 z₁ (coordOneEquiv y)).re := by
    have h1 := TauCeti.Wkp.value_ae_eq_toZeroAtInfty hfinR1
      (bessel1ToWkpL z₁ : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1)
    have h3 := coordOneEquiv.measurePreserving.quasiMeasurePreserving.ae
      (BesselPotentialSpace.ae_eq_toZeroAtInftyCLM hfinC1 z₁)
    filter_upwards [h1, besselToRealLpL_ae zero_le_one z₁, h3] with y hy1 hy2 hy3
    rw [← hy1, TauCeti.Wkp.value_one (bessel1ToWkpL z₁ : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1),
      ← TauCeti.coeFn_h1ValueL, show TauCeti.h1ValueL (bessel1ToWkpL z₁) = _ from
        h1ValueL_compCoord_of_bessel1 z₁, hy2, besselToL2RealL_apply, hy3]
  have hc : Continuous (fun y : ℝ ↦ (toZB1 z₁ (coordOneEquiv y)).re) :=
    Complex.continuous_re.comp ((toZB1 z₁).continuous.comp coordOneEquiv.continuous)
  exact congrFun ((Continuous.ae_eq_iff_eq (volume : Measure ℝ) (TauCeti.Wkp.toZeroAtInfty hfinR1
    (bessel1ToWkpL z₁ : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 1)).continuous hc).mp hae) x

/-- Pointwise evaluation of `bessel2ToWkpL z`. -/
theorem toZeroAtInfty_bessel2ToWkpL
    (z : BesselPotentialSpace (TauCeti.CoordinateSpace 1) ℂ 2 2) (x : ℝ) :
    TauCeti.Wkp.toZeroAtInfty (by simp : Module.finrank ℝ ℝ < 2 * 2) (bessel2ToWkpL z) x =
      (BesselPotentialSpace.toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; norm_num) z
        (coordOneEquiv x)).re := by
  have h1 := congrFun (congrArg DFunLike.coe (toZeroAtInfty_h2ToH1L_eq (bessel2ToWkpL z))) x
  have h2 := toZeroAtInfty_bessel1ToWkpL
    (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) z) x
  rw [h2ToH1L_bessel2ToWkpL] at h1
  exact h1.symm.trans (h2.trans (congrArg Complex.re (toZB2_eq_toZB1 z (coordOneEquiv x))).symm)

/-- Left inverse identity `bessel1ToWkpL (wkp1ToBesselL w₁) = w₁`. -/
theorem bessel1ToWkpL_wkp1ToBesselL
    (w₁ : TauCeti.W1p (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2) :
    bessel1ToWkpL (wkp1ToBesselL w₁) = w₁ :=
  TauCeti.Wkp.toZeroAtInfty_injective hfinR1 <| ZeroAtInftyContinuousMap.ext fun x ↦
    (toZeroAtInfty_bessel1ToWkpL (wkp1ToBesselL w₁) x).trans
      (by rw [toZeroAtInftyCLM_wkp1ToBesselL, Complex.ofReal_re])

/-- Left inverse identity `bessel2ToWkpL (wkp2ToBesselL w) = w`. -/
theorem bessel2ToWkpL_wkp2ToBesselL
    (w : TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 2) :
    bessel2ToWkpL (wkp2ToBesselL w) = w := TauCeti.h2ToH1L_injective <| by
  rw [h2ToH1L_bessel2ToWkpL, inclusion_wkp2ToBesselL, bessel1ToWkpL_wkp1ToBesselL]

/-! ### Spacetime `C¹_b` regularity bridge -/

private lemma uniqueDiffOn_quasilinearTimeDom {T : WithTop ℝ} :
    UniqueDiffOn ℝ (TauCeti.quasilinearTimeDom T) := by
  cases T with
  | top =>
    rw [show TauCeti.quasilinearTimeDom ⊤ = Set.Ici (0 : ℝ) by
      ext t; simp [TauCeti.mem_quasilinearTimeDom_iff]]; exact uniqueDiffOn_Ici 0
  | coe T₀ =>
    rw [show TauCeti.quasilinearTimeDom (T₀ : WithTop ℝ) = Set.Ico (0 : ℝ) T₀ by
      ext t; simp [TauCeti.mem_quasilinearTimeDom_iff]]; exact uniqueDiffOn_Ico 0 T₀

private def toZ1CLM : W1R →L[ℝ] C₀(ℝ, ℝ) := TauCeti.Wkp.toZeroAtInfty hfinR1

private def evalH1CLM (x : ℝ) : W1R →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun u := toZ1CLM u x
      map_add' u v := by rw [map_add]; rfl
      map_smul' c u := by rw [map_smul]; rfl }
    ‖toZ1CLM‖ fun u ↦ by
      have h1 := BoundedContinuousFunction.norm_coe_le_norm (toZ1CLM u).toBCF x
      rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h1; exact h1.trans (toZ1CLM.le_opNorm u)

private lemma continuousOn_evalH1 (γ : ℝ → W1R) {s : Set ℝ} (hγ : ContinuousOn γ s) :
    ContinuousOn (fun p : ℝ × ℝ ↦ evalH1CLM p.2 (γ p.1)) (s ×ˢ univ) :=
  (continuous_eval (F := BoundedContinuousFunction ℝ ℝ)).comp_continuousOn
    (((ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp toZ1CLM.continuous).comp_continuousOn
      (hγ.comp continuousOn_fst fun p (hp : p ∈ s ×ˢ Set.univ) ↦ hp.1)).prodMk continuousOn_snd)

/-- A curve `f ∈ C⁰([0, T), H²(ℝ)) ∩ C¹([0, T), H¹(ℝ))` is jointly `C¹` on
`[0, T) × ℝ` and belongs to `C¹_b([0, t₀] × ℝ)` for every `t₀ ∈ [0, T)`. -/
theorem contDiffOn_and_bounded_of_memC0H2_memC1H1 {T : WithTop ℝ} {f : ℝ → ℝ → ℝ}
    (hc0 : MemC0H2 T f) (hc1 : MemC1H1 T f) :
    ContDiffOn ℝ 1 (Function.uncurry f) (TauCeti.quasilinearTimeDom T ×ˢ Set.univ) ∧
      ∀ t₀ ∈ TauCeti.quasilinearTimeDom T, ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 t₀, ∀ x : ℝ,
        |f t x| ≤ M ∧
          |derivWithin (fun s ↦ f s x) (TauCeti.quasilinearTimeDom T) t| ≤ M ∧
          |deriv (fun y ↦ f t y) x| ≤ M := by
  obtain ⟨w₂, hw₂_cont, hw₂_eq⟩ := hc0
  obtain ⟨w₁, dt₁, hw₁_cont, hdt₁_cont, hw₁_deriv, hw₁_eq⟩ := hc1
  set D : Set ℝ := TauCeti.quasilinearTimeDom T
  have hud : UniqueDiffOn ℝ D := uniqueDiffOn_quasilinearTimeDom
  have hdt_eq : ∀ t ∈ D, ∀ x, HasDerivWithinAt (fun s ↦ f s x) (evalH1CLM x (dt₁ t)) D t :=
    fun t ht x ↦ ((evalH1CLM x).hasFDerivAt.comp_hasDerivWithinAt t (hw₁_deriv t ht)).congr
      (fun s hs ↦ (hw₁_eq s hs x).symm) (hw₁_eq t ht x).symm
  have hdx_eq : ∀ t ∈ D, ∀ x,
      HasDerivAt (fun y ↦ f t y) (evalH1CLM x (TauCeti.h2DerivToH1L (w₂ t))) x :=
    fun t ht x ↦ (hasDerivAt_toZeroAtInfty_h2 (w₂ t) x).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (hw₂_eq t ht y).symm)
  constructor
  · have hudP : UniqueDiffOn ℝ (D ×ˢ Set.univ) :=
      hud.prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (Set.univ : Set ℝ))
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from by norm_num,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hudP]
    refine ⟨by simp, ?_⟩
    let F' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p ↦
      evalH1CLM p.2 (dt₁ p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        evalH1CLM p.2 (TauCeti.h2DerivToH1L (w₂ p.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hcdx_on : ContinuousOn
        (fun p : ℝ × ℝ ↦ evalH1CLM p.2 (TauCeti.h2DerivToH1L (w₂ p.1))) (D ×ˢ Set.univ) :=
      continuousOn_evalH1 (fun t ↦ TauCeti.h2DerivToH1L (w₂ t))
        (TauCeti.h2DerivToH1L.continuous.comp_continuousOn hw₂_cont)
    refine ⟨F', contDiffOn_zero.mpr (((continuousOn_evalH1 dt₁ hdt₁_cont).smul
      continuousOn_const).add (hcdx_on.smul continuousOn_const)), ?_⟩
    rintro ⟨t, x⟩ ⟨ht, _⟩
    rw [hasFDerivWithinAt_iff_isLittleO]; refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have hc2 : 0 < c / 2 := half_pos hc
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousWithinAt_iff.mp (hcdx_on (t, x) ⟨ht, trivial⟩)
      (c / 2) hc2
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp
      (Asymptotics.isLittleO_iff.mp ((hasDerivWithinAt_iff_isLittleO).mp (hdt_eq t ht x)) hc2)
    refine Metric.mem_nhdsWithin_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    rintro ⟨t', x'⟩ ⟨hdist, ht', _⟩
    have h1 : ‖f t' x - f t x - (t' - t) • evalH1CLM x (dt₁ t)‖ ≤ c / 2 * ‖t' - t‖ := hball₂
      ⟨(by rw [Prod.dist_eq]; exact le_max_left _ _ : dist t' t ≤ dist (t', x') (t, x)).trans_lt
        (hdist.trans_le (min_le_right _ _)), ht'⟩
    have hmvt : ‖(f t' x' - x' * evalH1CLM x (TauCeti.h2DerivToH1L (w₂ t))) -
        (f t' x - x * evalH1CLM x (TauCeti.h2DerivToH1L (w₂ t)))‖ ≤ c / 2 * ‖x' - x‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun y ↦ f t' y - y * evalH1CLM x (TauCeti.h2DerivToH1L (w₂ t)))
        (fun y _ ↦ ((hdx_eq t' ht' y).sub ((hasDerivAt_id y).mul_const _)).hasDerivWithinAt)
        (fun y hy ↦ by
          rw [one_mul, Real.norm_eq_abs, ← Real.dist_eq]
          have hyx : dist y x ≤ dist x' x := by
            rw [Real.dist_eq, Real.dist_eq, abs_le]
            rcases mem_uIcc.mp hy with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;>
              linarith [le_abs_self (x' - x), neg_le_abs (x' - x)]
          have ht_le : dist t' t ≤ dist (t', x') (t, x) := by
            rw [Prod.dist_eq]; exact le_max_left _ _
          have hx_le : dist x' x ≤ dist (t', x') (t, x) := by
            rw [Prod.dist_eq]; exact le_max_right _ _
          have hyt : dist (t', y) (t, x) < δ₁ :=
            (Prod.dist_eq (x := (t', y)) (y := (t, x))).trans_lt (max_lt
              (ht_le.trans_lt (hdist.trans_le (min_le_left _ _)))
              (hyx.trans_lt (hx_le.trans_lt (hdist.trans_le (min_le_left _ _)))))
          exact (hball₁ (x := (t', y)) ⟨ht', trivial⟩ hyt).le)
        (convex_uIcc x x') left_mem_uIcc right_mem_uIcc
    have hsplit : Function.uncurry f (t', x') - Function.uncurry f (t, x) -
        F' (t, x) ((t', x') - (t, x)) =
        ((f t' x' - x' * evalH1CLM x (TauCeti.h2DerivToH1L (w₂ t))) -
          (f t' x - x * evalH1CLM x (TauCeti.h2DerivToH1L (w₂ t)))) +
        (f t' x - f t x - (t' - t) • evalH1CLM x (dt₁ t)) := by
      simp only [Function.uncurry_apply_pair, F', add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub,
        smul_eq_mul]; ring
    change ‖Function.uncurry f (t', x') - Function.uncurry f (t, x) -
      F' (t, x) ((t', x') - (t, x))‖ ≤ c * ‖(t', x') - (t, x)‖
    rw [hsplit]
    calc ‖_ + _‖ ≤ ‖(f t' x' - x' * evalH1CLM x (TauCeti.h2DerivToH1L (w₂ t))) -
          (f t' x - x * evalH1CLM x (TauCeti.h2DerivToH1L (w₂ t)))‖ +
          ‖f t' x - f t x - (t' - t) • evalH1CLM x (dt₁ t)‖ := norm_add_le _ _
      _ ≤ c / 2 * ‖x' - x‖ + c / 2 * ‖t' - t‖ := add_le_add hmvt h1
      _ ≤ c / 2 * ‖(t', x') - (t, x)‖ + c / 2 * ‖(t', x') - (t, x)‖ := add_le_add
          (mul_le_mul_of_nonneg_left (norm_snd_le ((t', x') - (t, x))) hc2.le)
          (mul_le_mul_of_nonneg_left (norm_fst_le ((t', x') - (t, x))) hc2.le)
      _ = c * ‖(t', x') - (t, x)‖ := by ring
  · intro t₀ ht₀
    have hsub : Set.Icc 0 t₀ ⊆ D := fun t ht ↦ TauCeti.mem_quasilinearTimeDom_iff.mpr
      ⟨ht.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2)
        (TauCeti.mem_quasilinearTimeDom_iff.mp ht₀).2⟩
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw₁_cont.mono hsub)
    obtain ⟨Bdt, hBdt⟩ := isCompact_Icc.exists_bound_of_continuousOn (hdt₁_cont.mono hsub)
    obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw₂_cont.mono hsub)
    have hC₀ : 0 ≤ ‖toZ1CLM‖ := norm_nonneg _
    let B : ℝ := max (max B₁ Bdt) (max B₂ 0)
    refine ⟨‖toZ1CLM‖ * B, mul_nonneg hC₀ (le_trans (le_max_right _ _) (le_max_right _ _)),
      fun t ht x ↦ ?_⟩
    have htD : t ∈ D := hsub ht
    have hev : ∀ u : W1R, |evalH1CLM x u| ≤ ‖toZ1CLM‖ * ‖u‖ := fun u ↦
      ((evalH1CLM x).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hC₀ _) (norm_nonneg u))
    refine ⟨?_, ?_, ?_⟩
    · rw [← hw₁_eq t htD x]; exact (hev (w₁ t)).trans (mul_le_mul_of_nonneg_left
        ((hB₁ t ht).trans ((le_max_left _ _).trans (le_max_left _ _))) hC₀)
    · rw [(hdt_eq t htD x).derivWithin (hud t htD)]; exact (hev (dt₁ t)).trans
        (mul_le_mul_of_nonneg_left ((hBdt t ht).trans ((le_max_right _ _).trans
          (le_max_left _ _))) hC₀)
    · rw [(hdx_eq t htD x).deriv]; exact (hev (TauCeti.h2DerivToH1L (w₂ t))).trans
        (mul_le_mul_of_nonneg_left ((TauCeti.norm_h2DerivToH1L_le (w₂ t)).trans
          ((hB₂ t ht).trans ((le_max_left _ _).trans (le_max_right _ _)))) hC₀)

/-- A curve `(U, dtU)` in `C⁰([0, T), H²(ℝ¹)) ∩ C¹([0, T), H¹(ℝ¹))` gives real spatial slices
lying in `C⁰([0, T), H²(ℝ)) ∩ C¹([0, T), H¹(ℝ))`. -/
theorem memC0H2_and_memC1H1_of_besselCurve {T : WithTop ℝ}
    (U : ℝ → BesselPotentialSpace (TauCeti.CoordinateSpace 1) ℂ 2 2)
    (dtU : ℝ → BesselPotentialSpace (TauCeti.CoordinateSpace 1) ℂ 1 2)
    (hU : ContinuousOn U (TauCeti.quasilinearTimeDom T))
    (hdtU : ContinuousOn dtU (TauCeti.quasilinearTimeDom T))
    (hderiv : ∀ t ∈ TauCeti.quasilinearTimeDom T,
      HasDerivWithinAt (fun τ ↦ BesselPotentialSpace.inclusion (by norm_num) (U τ))
        (dtU t) (TauCeti.quasilinearTimeDom T) t) :
    let f : ℝ → ℝ → ℝ := fun t x ↦
      (BesselPotentialSpace.toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; norm_num)
        (U t) (coordOneEquiv x)).re
    MemC0H2 T f ∧ MemC1H1 T f := by
  intro f
  refine ⟨⟨fun t ↦ bessel2ToWkpL (U t), bessel2ToWkpL.continuous.comp_continuousOn hU,
      fun t _ x ↦ toZeroAtInfty_bessel2ToWkpL (U t) x⟩,
    ⟨fun t ↦ bessel1ToWkpL (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) (U t)),
      fun t ↦ bessel1ToWkpL (dtU t), ?_, bessel1ToWkpL.continuous.comp_continuousOn hdtU,
      fun t ht ↦ bessel1ToWkpL.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht), ?_⟩⟩
  · exact (bessel1ToWkpL.continuous.comp
      (BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2)).continuous).comp_continuousOn hU
  · intro t _ x
    have h1 := congrFun (congrArg DFunLike.coe
      (toZeroAtInfty_h2ToH1L_eq (bessel2ToWkpL (U t)))) x
    rw [h2ToH1L_bessel2ToWkpL] at h1; exact h1.trans (toZeroAtInfty_bessel2ToWkpL (U t) x)

end Papers.arxiv_2202_05634
