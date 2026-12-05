module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thavamani Govindaraj, Jukka-Pekka Humaloja,
   Lassi Paunonen, "Robust Controllers for a Flexible Satellite Model", arXiv:2204.03292,
   https://arxiv.org/abs/2204.03292, DOI: https://doi.org/10.3934/mcrf.2023007. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2204_03292.Defs
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Solar Panel Beam Energy Spaces and One-Dimensional `H²` Domain Calculus

Weighted port-Hamiltonian energy Hilbert spaces `(X_l, X_r, X_b)` and one-dimensional `H²` trace,
Green-identity, smooth-lifting, density, and Cauchy calculus on `(-1, 0)` and `(0, 1)` for the
flexible satellite model of Govindaraj, Humaloja, and Paunonen (`arXiv:2204.03292`) under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2204_03292.BeamStateSpace`, `Papers.arxiv_2204_03292.RightBeamSpace`,
  `Papers.arxiv_2204_03292.LeftBeamSpace`, `Papers.arxiv_2204_03292.BeamSpace`,
  `Papers.arxiv_2204_03292.beamReflectionEquiv` — weighted beam energy Hilbert spaces and spatial
  reflection isometry `ξ ↦ -ξ`.
* `Papers.arxiv_2204_03292.RightH2`, `Papers.arxiv_2204_03292.LeftH2`,
  `Papers.arxiv_2204_03292.h2ReflectionEquiv` — interval Sobolev spaces `H²(0, 1)` and
  `H²(-1, 0)` with spatial reflection equivalence.
* `Papers.arxiv_2204_03292.valAt0`, `Papers.arxiv_2204_03292.derivAt0`,
  `Papers.arxiv_2204_03292.valAt1`, `Papers.arxiv_2204_03292.derivAt1`,
  `Papers.arxiv_2204_03292.secondDerivLp`, `Papers.arxiv_2204_03292.rightH2_green_secondDeriv`,
  `Papers.arxiv_2204_03292.leftH2_green_secondDeriv` — continuous boundary trace functionals and
  two-fold Green identities on `H²(0, 1)` and `H²(-1, 0)`.
* `Papers.arxiv_2204_03292.rightH2OfContDiffOn`,
  `Papers.arxiv_2204_03292.dense_rightH2_zero_traces`,
  `Papers.arxiv_2204_03292.rightH2OfSecondDerivAt0`,
  `Papers.arxiv_2204_03292.rightH2OfSecondDerivAt1` — `C²([0, 1])` lifting, dense zero-trace
  test subspace, and Cauchy initial/terminal value constructors on `H²(0, 1)`.

## Source correspondence

* `GovHum22-updated.tex`:
  - Section 2.1 — `LeftBeamSpace`, `RightBeamSpace`, `BeamSpace`, `RightH2`, `LeftH2`,
    boundary traces, and Green identities underlying the Euler–Bernoulli port-Hamiltonian operators.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti WithLp intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2204_03292

/-! ### 1. Weighted Beam Energy Hilbert Spaces and Spatial Reflection -/

/-- Square-integrable real-valued functions `L²(0, 1)` on `(0, 1)`. -/
abbrev RightIntervalLp : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Square-integrable real-valued functions `L²(-1, 0)` on `(-1, 0)`. -/
abbrev LeftIntervalLp : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 0))

/-- Weighted energy Hilbert space on a single solar panel beam with momentum density `mom = ρ a ẇ`,
bending curvature `curv = w''`, and `⟪x, y⟫_ℝ = (ρ a)⁻¹ ⟪x.mom, y.mom⟫ + E I ⟪x.curv, y.curv⟫`. -/
@[ext]
structure BeamStateSpace (p : SatelliteConstants) (E : Type) where
  /-- Linear momentum density `ρ a ẇ`. -/
  mom : E
  /-- Bending curvature `w''`. -/
  curv : E

namespace BeamStateSpace

variable {p : SatelliteConstants} {E : Type}

instance [Zero E] : Zero (BeamStateSpace p E) := ⟨⟨0, 0⟩⟩
instance [Add E] : Add (BeamStateSpace p E) := ⟨fun x y ↦ ⟨x.mom + y.mom, x.curv + y.curv⟩⟩
instance [Neg E] : Neg (BeamStateSpace p E) := ⟨fun x ↦ ⟨-x.mom, -x.curv⟩⟩
instance [Sub E] : Sub (BeamStateSpace p E) := ⟨fun x y ↦ ⟨x.mom - y.mom, x.curv - y.curv⟩⟩
instance [SMul ℝ E] : SMul ℝ (BeamStateSpace p E) := ⟨fun c x ↦ ⟨c • x.mom, c • x.curv⟩⟩

@[simp] theorem zero_mom [Zero E] : (0 : BeamStateSpace p E).mom = 0 := by rfl
@[simp] theorem zero_curv [Zero E] : (0 : BeamStateSpace p E).curv = 0 := by rfl
@[simp] theorem add_mom [Add E] (x y : BeamStateSpace p E) : (x + y).mom = x.mom + y.mom := by rfl
@[simp] theorem add_curv [Add E] (x y : BeamStateSpace p E) :
    (x + y).curv = x.curv + y.curv := by rfl
@[simp] theorem neg_mom [Neg E] (x : BeamStateSpace p E) : (-x).mom = -x.mom := by rfl
@[simp] theorem neg_curv [Neg E] (x : BeamStateSpace p E) : (-x).curv = -x.curv := by rfl
@[simp] theorem sub_mom [Sub E] (x y : BeamStateSpace p E) : (x - y).mom = x.mom - y.mom := by rfl
@[simp] theorem sub_curv [Sub E] (x y : BeamStateSpace p E) :
    (x - y).curv = x.curv - y.curv := by rfl
@[simp] theorem smul_mom [SMul ℝ E] (c : ℝ) (x : BeamStateSpace p E) :
    (c • x).mom = c • x.mom := by rfl
@[simp] theorem smul_curv [SMul ℝ E] (c : ℝ) (x : BeamStateSpace p E) :
    (c • x).curv = c • x.curv := by rfl

instance [AddCommGroup E] : AddCommGroup (BeamStateSpace p E) where
  add_assoc _ _ _ := by apply BeamStateSpace.ext <;> simp [add_assoc]
  zero_add _ := by apply BeamStateSpace.ext <;> simp
  add_zero _ := by apply BeamStateSpace.ext <;> simp
  neg_add_cancel _ := by apply BeamStateSpace.ext <;> simp
  add_comm _ _ := by apply BeamStateSpace.ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by apply BeamStateSpace.ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance [AddCommGroup E] [Module ℝ E] : Module ℝ (BeamStateSpace p E) where
  one_smul _ := by apply BeamStateSpace.ext <;> simp
  mul_smul _ _ _ := by apply BeamStateSpace.ext <;> simp [mul_smul]
  smul_zero _ := by apply BeamStateSpace.ext <;> simp
  smul_add _ _ _ := by apply BeamStateSpace.ext <;> simp [smul_add]
  add_smul _ _ _ := by apply BeamStateSpace.ext <;> simp [add_smul]
  zero_smul _ := by apply BeamStateSpace.ext <;> simp

/-- Linear equivalence scaling `(mom, curv)` by `((√(ρ a))⁻¹, √(E I))` into `WithLp 2 (E × E)`. -/
def weightLinearEquiv [AddCommGroup E] [Module ℝ E] (p : SatelliteConstants) :
    BeamStateSpace p E ≃ₗ[ℝ] WithLp 2 (E × E) where
  toFun x := toLp 2 ((Real.sqrt p.ρa)⁻¹ • x.mom, Real.sqrt p.EI • x.curv)
  invFun z := ⟨Real.sqrt p.ρa • z.ofLp.1, (Real.sqrt p.EI)⁻¹ • z.ofLp.2⟩
  map_add' _ _ := by apply ofLp_injective 2; apply Prod.ext <;> simp [smul_add]
  map_smul' c _ := by apply ofLp_injective 2; apply Prod.ext <;> simp [smul_comm c]
  left_inv _ := by
    apply BeamStateSpace.ext <;> dsimp only <;> rw [smul_smul]
    · rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr p.ρa_pos).ne', one_smul]
    · rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr p.EI_pos).ne', one_smul]
  right_inv _ := by
    apply ofLp_injective 2; apply Prod.ext <;> dsimp only <;> rw [smul_smul]
    · rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr p.ρa_pos).ne', one_smul]
    · rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr p.EI_pos).ne', one_smul]

instance [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedAddCommGroup (BeamStateSpace p E) :=
  NormedAddCommGroup.induced (BeamStateSpace p E) (WithLp 2 (E × E))
    (weightLinearEquiv p).toAddMonoidHom (weightLinearEquiv p).injective

/-- Energy norm-squared formula `‖x‖² = (ρ a)⁻¹ ‖x.mom‖² + E I ‖x.curv‖²`. -/
theorem norm_sq_eq [NormedAddCommGroup E] [NormedSpace ℝ E] (x : BeamStateSpace p E) :
    ‖x‖ ^ 2 = (p.ρa)⁻¹ * ‖x.mom‖ ^ 2 + p.EI * ‖x.curv‖ ^ 2 := by
  change ‖weightLinearEquiv p x‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2,
    show (weightLinearEquiv p x).fst = (Real.sqrt p.ρa)⁻¹ • x.mom from rfl,
    show (weightLinearEquiv p x).snd = Real.sqrt p.EI • x.curv from rfl,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    inv_pow, Real.sq_sqrt p.ρa_pos.le, Real.sq_sqrt p.EI_pos.le]

instance [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    InnerProductSpace ℝ (BeamStateSpace p E) where
  norm_smul_le c x := by
    change ‖weightLinearEquiv p (c • x)‖ ≤ ‖c‖ * ‖weightLinearEquiv p x‖
    rw [(weightLinearEquiv p).map_smul, norm_smul]
  inner x y := (p.ρa)⁻¹ * ⟪x.mom, y.mom⟫_ℝ + p.EI * ⟪x.curv, y.curv⟫_ℝ
  norm_sq_eq_re_inner x := by rw [norm_sq_eq]; simp
  conj_inner_symm _ _ := by simp [real_inner_comm]
  add_left _ _ _ := by simp only [add_mom, add_curv, inner_add_left]; ring
  smul_left _ _ _ := by
    simp only [smul_mom, smul_curv, inner_smul_left, starRingEnd_apply, star_trivial]; ring

@[simp] theorem inner_eq [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : BeamStateSpace p E) :
    ⟪x, y⟫_ℝ = (p.ρa)⁻¹ * ⟪x.mom, y.mom⟫_ℝ + p.EI * ⟪x.curv, y.curv⟫_ℝ := by rfl

/-- Canonical linear isometry equivalence `BeamStateSpace p E ≃ₗᵢ[ℝ] WithLp 2 (E × E)`. -/
def weightIsometryEquiv [NormedAddCommGroup E] [NormedSpace ℝ E] (p : SatelliteConstants) :
    BeamStateSpace p E ≃ₗᵢ[ℝ] WithLp 2 (E × E) :=
  { weightLinearEquiv p with norm_map' := fun _ ↦ rfl }

instance [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    CompleteSpace (BeamStateSpace p E) :=
  (weightIsometryEquiv p).toIsometryEquiv.completeSpace

end BeamStateSpace

/-- Weighted energy Hilbert space `X_r` of the right beam on `(0, 1)`. -/
abbrev RightBeamSpace (p : SatelliteConstants) : Type := BeamStateSpace p RightIntervalLp

/-- Weighted energy Hilbert space `X_l` of the left beam on `(-1, 0)`. -/
abbrev LeftBeamSpace (p : SatelliteConstants) : Type := BeamStateSpace p LeftIntervalLp

/-- Combined two-beam energy Hilbert state space `X_b = X_l × X_r`. -/
abbrev BeamSpace (p : SatelliteConstants) : Type :=
  WithLp 2 (LeftBeamSpace p × RightBeamSpace p)

theorem beamSpace_norm_sq {p : SatelliteConstants} (x : BeamSpace p) :
    ‖x‖ ^ 2 = ‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 x

theorem beamSpace_inner {p : SatelliteConstants} (x y : BeamSpace p) :
    ⟪x, y⟫_ℝ = ⟪x.ofLp.1, y.ofLp.1⟫_ℝ + ⟪x.ofLp.2, y.ofLp.2⟫_ℝ := WithLp.prod_inner_apply x y

private lemma preimage_neg_Ioo (a b : ℝ) : (fun ξ : ℝ ↦ -ξ) ⁻¹' Ioo a b = Ioo (-b) (-a) := by
  ext ξ; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith

private lemma measurePreserving_neg_Ioo (a b : ℝ) :
    MeasurePreserving (fun ξ : ℝ ↦ -ξ)
      (volume.restrict (Ioo (-b) (-a))) (volume.restrict (Ioo a b)) := by
  refine ⟨measurable_neg, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
    Measure.restrict_apply hs, ← preimage_neg_Ioo a b, ← preimage_inter,
    show (fun ξ : ℝ ↦ -ξ) ⁻¹' (s ∩ Ioo a b) = ((-1 : ℝ) * ·) ⁻¹' (s ∩ Ioo a b) by ext; simp,
    Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
  simp

private lemma measurePreserving_neg_lr : MeasurePreserving (fun ξ : ℝ ↦ -ξ)
    (volume.restrict (Ioo (-1 : ℝ) 0)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  simpa using measurePreserving_neg_Ioo (0 : ℝ) 1

private lemma measurePreserving_neg_rl : MeasurePreserving (fun ξ : ℝ ↦ -ξ)
    (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ioo (-1 : ℝ) 0)) := by
  simpa using measurePreserving_neg_Ioo (-1 : ℝ) 0

/-- Spatial reflection linear isometry `L²(0, 1) ≃ₗᵢ[ℝ] L²(-1, 0)` induced by `ξ ↦ -ξ`. -/
def intervalReflectionEquiv : RightIntervalLp ≃ₗᵢ[ℝ] LeftIntervalLp :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℝ measurePreserving_neg_lr measurePreserving_neg_rl
    (Filter.Eventually.of_forall fun ξ ↦ neg_neg ξ)

theorem coeFn_intervalReflectionEquiv (f : RightIntervalLp) :
    (intervalReflectionEquiv f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0)] fun ξ ↦ f (-ξ) :=
  MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ f

theorem coeFn_intervalReflectionEquiv_symm (g : LeftIntervalLp) :
    (intervalReflectionEquiv.symm g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun ξ ↦ g (-ξ) :=
  MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℝ _ _ _ g

/-- Spatial reflection linear isometry equivalence `RightBeamSpace p ≃ₗᵢ[ℝ] LeftBeamSpace p`. -/
def beamReflectionEquiv (p : SatelliteConstants) : RightBeamSpace p ≃ₗᵢ[ℝ] LeftBeamSpace p where
  toFun x := ⟨intervalReflectionEquiv x.mom, intervalReflectionEquiv x.curv⟩
  invFun y := ⟨intervalReflectionEquiv.symm y.mom, intervalReflectionEquiv.symm y.curv⟩
  map_add' _ _ := by apply BeamStateSpace.ext <;> simp [map_add]
  map_smul' _ _ := by apply BeamStateSpace.ext <;> simp [map_smul]
  left_inv _ := by apply BeamStateSpace.ext <;> simp
  right_inv _ := by apply BeamStateSpace.ext <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), BeamStateSpace.norm_sq_eq,
      BeamStateSpace.norm_sq_eq]; simp

@[simp] theorem beamReflectionEquiv_mom (p : SatelliteConstants) (x : RightBeamSpace p) :
    (beamReflectionEquiv p x).mom = intervalReflectionEquiv x.mom := by rfl
@[simp] theorem beamReflectionEquiv_curv (p : SatelliteConstants) (x : RightBeamSpace p) :
    (beamReflectionEquiv p x).curv = intervalReflectionEquiv x.curv := by rfl
@[simp] theorem beamReflectionEquiv_symm_mom (p : SatelliteConstants) (y : LeftBeamSpace p) :
    ((beamReflectionEquiv p).symm y).mom = intervalReflectionEquiv.symm y.mom := by rfl
@[simp] theorem beamReflectionEquiv_symm_curv (p : SatelliteConstants) (y : LeftBeamSpace p) :
    ((beamReflectionEquiv p).symm y).curv = intervalReflectionEquiv.symm y.curv := by rfl

/-! ### 2. One-Dimensional `H²` Domain Calculus on `(0, 1)` and `(-1, 0)` -/

/-- Second-order Hilbert Sobolev space `H²(0, 1) = W^{2,2}(0, 1)`. -/
abbrev RightH2 : Type := TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2

/-- Second-order Hilbert Sobolev space `H²(-1, 0) = W^{2,2}(-1, 0)`. -/
abbrev LeftH2 : Type := TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo (-1 : ℝ) 0, isOpen_Ioo⟩ 2 2

theorem rightH2_value_injective :
    Function.Injective
      (TauCeti.Wkp.value (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2) 2) :=
  fun _ _ h ↦ Wkp.ext 2 h

theorem leftH2_value_injective :
    Function.Injective
      (TauCeti.Wkp.value (mu := volume) (Omega := ⟨Ioo (-1 : ℝ) 0, isOpen_Ioo⟩) (p := 2) 2) :=
  fun _ _ h ↦ Wkp.ext 2 h

private lemma wkp_value_zero {Ω : Opens ℝ} : Wkp.value 2 (0 : Wkp volume Ω 2 2) = 0 := by
  rw [← Wkp.valueL_apply, map_zero]
private lemma wkp_value_add {Ω : Opens ℝ} (u v : Wkp volume Ω 2 2) :
    Wkp.value 2 (u + v) = Wkp.value 2 u + Wkp.value 2 v := by
  rw [← Wkp.valueL_apply, map_add, Wkp.valueL_apply, Wkp.valueL_apply]
private lemma wkp_value_smul {Ω : Opens ℝ} (c : ℝ) (u : Wkp volume Ω 2 2) :
    Wkp.value 2 (c • u) = c • Wkp.value 2 u := by
  rw [← Wkp.valueL_apply, map_smul, Wkp.valueL_apply]

private lemma neg_one_lt_zero : (-1 : ℝ) < 0 := by norm_num
private lemma neg_one_le_zero : (-1 : ℝ) ≤ 0 := by norm_num

private def evalH2 {a b : ℝ} (hab : a < b) (t : Icc a b) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ t).comp ((W1p.intervalRepresentativeL hab).comp (Wkp.firstOrderL 1))
private def evalDerivH2 {a b : ℝ} (hab : a < b) (t : Icc a b) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ t).comp (Wkp.derivIntervalRepresentativeL hab)

private lemma evalH2_eq {a b : ℝ} (hab : a < b) (t : Icc a b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    evalH2 hab t u = W1p.intervalRepresentativeL hab (Wkp.firstOrder 1 u) t := by
  simp only [evalH2, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply]
  rw [Wkp.firstOrderL_apply 1 u]

private lemma evalDerivH2_eq {a b : ℝ} (hab : a < b) (t : Icc a b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    evalDerivH2 hab t u = W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 u) t := by
  simp only [evalDerivH2, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply]
  rw [Wkp.derivIntervalRepresentativeL_def hab u]

/-- Continuous linear boundary trace `u ↦ u(0)` on `RightH2`. -/
def valAt0 : RightH2 →L[ℝ] ℝ := evalH2 zero_lt_one ⟨0, left_mem_Icc.2 zero_le_one⟩
/-- Continuous linear boundary derivative trace `u ↦ u'(0)` on `RightH2`. -/
def derivAt0 : RightH2 →L[ℝ] ℝ := evalDerivH2 zero_lt_one ⟨0, left_mem_Icc.2 zero_le_one⟩
/-- Continuous linear boundary trace `u ↦ u(1)` on `RightH2`. -/
def valAt1 : RightH2 →L[ℝ] ℝ := evalH2 zero_lt_one ⟨1, right_mem_Icc.2 zero_le_one⟩
/-- Continuous linear boundary derivative trace `u ↦ u'(1)` on `RightH2`. -/
def derivAt1 : RightH2 →L[ℝ] ℝ := evalDerivH2 zero_lt_one ⟨1, right_mem_Icc.2 zero_le_one⟩
/-- Continuous linear weak first derivative `u ↦ u'` from `RightH2` into `L²(0, 1)`. -/
def firstDerivLp : RightH2 →L[ℝ] RightIntervalLp := W1p.valueL.comp (Wkp.derivW1pL 0 1 2)
/-- Continuous linear weak second derivative `u ↦ u''` from `RightH2` into `L²(0, 1)`. -/
def secondDerivLp : RightH2 →L[ℝ] RightIntervalLp := W1p.gradientL.comp (Wkp.derivW1pL 0 1 2)
theorem firstDerivLp_apply (u : RightH2) :
    firstDerivLp u = W1p.value (Wkp.derivW1pL 0 1 2 u) := W1p.valueL_apply _
theorem secondDerivLp_apply (u : RightH2) :
    secondDerivLp u = W1p.gradient (Wkp.derivW1pL 0 1 2 u) := W1p.gradientL_apply _

/-- Continuous linear boundary trace `u ↦ u(-1)` on `LeftH2`. -/
def leftValAtNeg1 : LeftH2 →L[ℝ] ℝ := evalH2 neg_one_lt_zero ⟨-1, left_mem_Icc.2 neg_one_le_zero⟩
/-- Continuous linear boundary derivative trace `u ↦ u'(-1)` on `LeftH2`. -/
def leftDerivAtNeg1 : LeftH2 →L[ℝ] ℝ :=
  evalDerivH2 neg_one_lt_zero ⟨-1, left_mem_Icc.2 neg_one_le_zero⟩
/-- Continuous linear boundary trace `u ↦ u(0)` on `LeftH2`. -/
def leftValAt0 : LeftH2 →L[ℝ] ℝ := evalH2 neg_one_lt_zero ⟨0, right_mem_Icc.2 neg_one_le_zero⟩
/-- Continuous linear boundary derivative trace `u ↦ u'(0)` on `LeftH2`. -/
def leftDerivAt0 : LeftH2 →L[ℝ] ℝ :=
  evalDerivH2 neg_one_lt_zero ⟨0, right_mem_Icc.2 neg_one_le_zero⟩
/-- Continuous linear weak second derivative `u ↦ u''` from `LeftH2` into `L²(-1, 0)`. -/
def leftSecondDerivLp : LeftH2 →L[ℝ] LeftIntervalLp := W1p.gradientL.comp (Wkp.derivW1pL (-1) 0 2)
theorem leftSecondDerivLp_apply (u : LeftH2) :
    leftSecondDerivLp u = W1p.gradient (Wkp.derivW1pL (-1) 0 2 u) := W1p.gradientL_apply _

/-- Fundamental theorem of calculus for `u ∈ H²(0, 1)`. -/
theorem valAt1_sub_valAt0 (u : RightH2) :
    valAt1 u - valAt0 u = ∫ t in (0 : ℝ)..1,
      Wkp.derivIntervalRepresentativeL zero_lt_one u (projIcc 0 1 zero_le_one t) := by
  rw [valAt1, valAt0, evalH2_eq, evalH2_eq,
    ← W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one (Wkp.firstOrder 1 u)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨1, right_mem_Icc.2 zero_le_one⟩]
  refine intervalIntegral.integral_congr_ae ?_
  have hae := (ae_restrict_iff' measurableSet_Ioo).1
    (Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL zero_lt_one u)
  filter_upwards [hae, volume.ae_ne (1 : ℝ)] with t ht hne htI
  rw [uIoc_of_le zero_le_one] at htI
  simpa only [Wkp.firstOrder_one] using ht ⟨htI.1, lt_of_le_of_ne htI.2 hne⟩

/-- Fundamental theorem of calculus for `u' ∈ H¹(0, 1)`. -/
theorem derivAt1_sub_derivAt0 (u : RightH2) :
    derivAt1 u - derivAt0 u = ∫ t in (0 : ℝ)..1, secondDerivLp u t := by
  rw [derivAt1, derivAt0, evalDerivH2_eq, evalDerivH2_eq, secondDerivLp_apply,
    ← W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one (Wkp.derivW1pL 0 1 2 u)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨1, right_mem_Icc.2 zero_le_one⟩]

private lemma inner_L2_eq_intervalIntegral_rep {a b : ℝ} (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ⟪f, W1p.value v⟫_ℝ =
      ∫ t in a..b, W1p.intervalRepresentativeL hab v (projIcc a b hab.le t) * f t := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hab.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab v] with t ht
  simp only [RCLike.inner_apply, conj_trivial, ht]

/-- Integration by parts for `u, v ∈ H²(0, 1)`:
`⟪u'', v⟫_{L²(0,1)} = u'(1) v(1) - u'(0) v(0) - ⟪u', v'⟫_{L²(0,1)}`. -/
theorem rightH2_ibp_secondDeriv (u v : RightH2) :
    ⟪secondDerivLp u, Wkp.value 2 v⟫_ℝ = derivAt1 u * valAt1 v - derivAt0 u * valAt0 v -
      ⟪W1p.value (Wkp.derivW1pL 0 1 2 u), W1p.value (Wkp.derivW1pL 0 1 2 v)⟫_ℝ := by
  set u' := Wkp.derivW1pL 0 1 2 u; set v₀ := Wkp.firstOrder 1 v
  rw [← Wkp.value_firstOrder 1 v, secondDerivLp_apply,
    inner_L2_eq_intervalIntegral_rep zero_lt_one (W1p.gradient u') v₀,
    W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one v₀ u']
  have h1 : (W1p.intervalTraceL zero_lt_one v₀).2 * (W1p.intervalTraceL zero_lt_one u').2 -
      (W1p.intervalTraceL zero_lt_one v₀).1 * (W1p.intervalTraceL zero_lt_one u').1 =
      derivAt1 u * valAt1 v - derivAt0 u * valAt0 v := by
    rw [W1p.intervalTraceL_apply, W1p.intervalTraceL_apply, valAt1, valAt0, derivAt1, derivAt0,
      evalH2_eq, evalH2_eq, evalDerivH2_eq, evalDerivH2_eq]; ring
  have h2 : ∫ t in (0 : ℝ)..1, (W1p.gradient v₀ : ℝ → ℝ) t *
      W1p.intervalRepresentativeL zero_lt_one u' (projIcc 0 1 zero_le_one t) =
      ⟪W1p.value u', W1p.value (Wkp.derivW1pL 0 1 2 v)⟫_ℝ := by
    rw [real_inner_comm, inner_L2_eq_intervalIntegral_rep zero_lt_one _ u']
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ ?_)
    rw [Wkp.value_derivW1pL v, ← Wkp.firstOrder_one v, mul_comm]
  rw [h1, h2]

/-- Two-fold Green identity for `u, v ∈ H²(0, 1)`. -/
theorem rightH2_green_secondDeriv (u v : RightH2) :
    ⟪secondDerivLp u, Wkp.value 2 v⟫_ℝ - ⟪Wkp.value 2 u, secondDerivLp v⟫_ℝ =
      derivAt1 u * valAt1 v - derivAt0 u * valAt0 v -
        valAt1 u * derivAt1 v + valAt0 u * derivAt0 v := by
  have h1 := rightH2_ibp_secondDeriv u v; have h2 := rightH2_ibp_secondDeriv v u
  rw [real_inner_comm (Wkp.value 2 u) (secondDerivLp v),
    real_inner_comm (W1p.value (Wkp.derivW1pL 0 1 2 v)) (W1p.value (Wkp.derivW1pL 0 1 2 u))] at *
  linarith

private def mkH2OfW1pPair {a b : ℝ} (v₁ v₂ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hv : W1p.value v₂ = W1p.gradient v₁) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 :=
  let smulOne : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  Wkp.mk 0 (v₁ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 1)
    (smulOne.compLpL 2 (volume.restrict (Ioo a b)) (W1p.gradient v₂)) <| by
    rw [Wkp.iteratedGradient_zero (v₁ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 1), ← hv]
    refine (W1p.hasWeakFDerivOn v₂).congr_ae_deriv ?_
    filter_upwards [smulOne.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2)
      (W1p.gradient v₂)] with x hx
    apply ContinuousLinearMap.ext; intro s; rw [hx]; simp [smulOne]

private lemma firstOrder_mkH2OfW1pPair {a b : ℝ} (v₁ v₂ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hv : W1p.value v₂ = W1p.gradient v₁) :
    Wkp.firstOrder 1 (mkH2OfW1pPair v₁ v₂ hv) = v₁ :=
  (Wkp.firstOrder_one _).trans (Wkp.lowerOrder_mk 0 _ _ _)

private lemma derivW1pL_mkH2OfW1pPair {a b : ℝ} (v₁ v₂ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hv : W1p.value v₂ = W1p.gradient v₁) :
    Wkp.derivW1pL a b 2 (mkH2OfW1pPair v₁ v₂ hv) = v₂ := by
  apply W1p.ext_value
  rw [Wkp.value_derivW1pL, ← Wkp.firstOrder_one, firstOrder_mkH2OfW1pPair, hv]

private def negAffineIsometry : ℝ ≃ᵃⁱ[ℝ] ℝ :=
  (LinearIsometryEquiv.neg ℝ (E := ℝ)).toAffineIsometryEquiv
private lemma neg_pre_lr : (⟨Ioo (-1 : ℝ) 0, isOpen_Ioo⟩ : Opens ℝ).1 =
    negAffineIsometry ⁻¹' (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ).1 := by
  change Ioo (-1 : ℝ) 0 = (fun ξ : ℝ ↦ -ξ) ⁻¹' Ioo (0 : ℝ) 1; rw [preimage_neg_Ioo]; simp
private lemma neg_pre_rl : (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ).1 =
    negAffineIsometry ⁻¹' (⟨Ioo (-1 : ℝ) 0, isOpen_Ioo⟩ : Opens ℝ).1 := by
  change Ioo (0 : ℝ) 1 = (fun ξ : ℝ ↦ -ξ) ⁻¹' Ioo (-1 : ℝ) 0; rw [preimage_neg_Ioo]; simp

private lemma reflectH2_val_eq {a b c d : ℝ}
    (pre : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ).1 =
      negAffineIsometry ⁻¹' (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ).1)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    W1p.value (-(W1p.compAffineIsometryEquivL (p := 2) (U := ⟨Ioo c d, isOpen_Ioo⟩)
      (V := ⟨Ioo a b, isOpen_Ioo⟩) negAffineIsometry pre (Wkp.derivW1pL a b 2 u))) =
    W1p.gradient (W1p.compAffineIsometryEquivL (p := 2) (U := ⟨Ioo c d, isOpen_Ioo⟩)
      (V := ⟨Ioo a b, isOpen_Ioo⟩) negAffineIsometry pre (Wkp.firstOrder 1 u)) := by
  apply Lp.ext; rw [← W1p.valueL_apply, map_neg, W1p.valueL_apply]
  filter_upwards [Lp.coeFn_neg (W1p.value (W1p.compAffineIsometryEquivL
      (U := ⟨Ioo c d, isOpen_Ioo⟩) (V := ⟨Ioo a b, isOpen_Ioo⟩) negAffineIsometry pre
      (Wkp.derivW1pL a b 2 u))),
    W1p.value_compAffineIsometryEquivL_ae (U := ⟨Ioo c d, isOpen_Ioo⟩) (V := ⟨Ioo a b, isOpen_Ioo⟩)
      negAffineIsometry pre (Wkp.derivW1pL a b 2 u),
    W1p.gradient_compAffineIsometryEquivL_ae (U := ⟨Ioo c d, isOpen_Ioo⟩)
      (V := ⟨Ioo a b, isOpen_Ioo⟩) negAffineIsometry pre (Wkp.firstOrder 1 u)] with x hx h1 h2
  rw [hx, Pi.neg_apply, h1, h2, Wkp.value_derivW1pL, Wkp.firstOrder_one]; rfl

private def reflectH2Fun {a b c d : ℝ}
    (pre : (⟨Ioo c d, isOpen_Ioo⟩ : Opens ℝ).1 =
      negAffineIsometry ⁻¹' (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ).1)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) : Wkp volume ⟨Ioo c d, isOpen_Ioo⟩ 2 2 :=
  mkH2OfW1pPair
    (W1p.compAffineIsometryEquivL (U := ⟨Ioo c d, isOpen_Ioo⟩) (V := ⟨Ioo a b, isOpen_Ioo⟩)
      negAffineIsometry pre (Wkp.firstOrder 1 u))
    (-(W1p.compAffineIsometryEquivL (U := ⟨Ioo c d, isOpen_Ioo⟩) (V := ⟨Ioo a b, isOpen_Ioo⟩)
      negAffineIsometry pre (Wkp.derivW1pL a b 2 u)))
    (reflectH2_val_eq pre u)

private lemma value_reflectH2Fun_lr (u : RightH2) :
    Wkp.value 2 (reflectH2Fun neg_pre_lr u) = intervalReflectionEquiv (Wkp.value 2 u) := by
  apply Lp.ext; rw [← Wkp.value_firstOrder 1, reflectH2Fun, firstOrder_mkH2OfW1pPair]
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae (U := ⟨Ioo (-1 : ℝ) 0, isOpen_Ioo⟩)
      (V := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) negAffineIsometry neg_pre_lr (Wkp.firstOrder 1 u),
    coeFn_intervalReflectionEquiv (Wkp.value 2 u)] with x hx1 hx2
  rw [hx1, hx2, Wkp.value_firstOrder 1]; rfl

private lemma value_reflectH2Fun_rl (v : LeftH2) :
    Wkp.value 2 (reflectH2Fun neg_pre_rl v) = intervalReflectionEquiv.symm (Wkp.value 2 v) := by
  apply Lp.ext; rw [← Wkp.value_firstOrder 1, reflectH2Fun, firstOrder_mkH2OfW1pPair]
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae (U := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
      (V := ⟨Ioo (-1 : ℝ) 0, isOpen_Ioo⟩) negAffineIsometry neg_pre_rl (Wkp.firstOrder 1 v),
    coeFn_intervalReflectionEquiv_symm (Wkp.value 2 v)] with x hx1 hx2
  rw [hx1, hx2, Wkp.value_firstOrder 1]; rfl

/-- Spatial reflection linear equivalence `RightH2 ≃ₗ[ℝ] LeftH2` induced by `ξ ↦ -ξ`. -/
def h2ReflectionEquiv : RightH2 ≃ₗ[ℝ] LeftH2 where
  toFun := reflectH2Fun neg_pre_lr
  invFun := reflectH2Fun neg_pre_rl
  map_add' u v := Wkp.ext 2 <| by
    rw [value_reflectH2Fun_lr, wkp_value_add, map_add, ← value_reflectH2Fun_lr,
      ← value_reflectH2Fun_lr, ← wkp_value_add]
  map_smul' r u := Wkp.ext 2 <| by
    rw [RingHom.id_apply, value_reflectH2Fun_lr, wkp_value_smul, map_smul,
      ← value_reflectH2Fun_lr, ← wkp_value_smul]
  left_inv u := Wkp.ext 2 <| by
    rw [value_reflectH2Fun_rl, value_reflectH2Fun_lr, intervalReflectionEquiv.symm_apply_apply]
  right_inv v := Wkp.ext 2 <| by
    rw [value_reflectH2Fun_lr, value_reflectH2Fun_rl, intervalReflectionEquiv.apply_symm_apply]

theorem value_h2ReflectionEquiv (u : RightH2) :
    Wkp.value 2 (h2ReflectionEquiv u) = intervalReflectionEquiv (Wkp.value 2 u) :=
  value_reflectH2Fun_lr u
theorem value_h2ReflectionEquiv_symm (v : LeftH2) :
    Wkp.value 2 (h2ReflectionEquiv.symm v) = intervalReflectionEquiv.symm (Wkp.value 2 v) :=
  value_reflectH2Fun_rl v

private lemma firstOrder_h2ReflectionEquiv (u : RightH2) :
    Wkp.firstOrder 1 (h2ReflectionEquiv u) = W1p.compAffineIsometryEquivL
      (U := ⟨Ioo (-1 : ℝ) 0, isOpen_Ioo⟩) (V := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
      negAffineIsometry neg_pre_lr (Wkp.firstOrder 1 u) :=
  firstOrder_mkH2OfW1pPair _ _ (reflectH2_val_eq neg_pre_lr u)

private lemma derivW1pL_h2ReflectionEquiv (u : RightH2) :
    Wkp.derivW1pL (-1) 0 2 (h2ReflectionEquiv u) = -(W1p.compAffineIsometryEquivL
      (U := ⟨Ioo (-1 : ℝ) 0, isOpen_Ioo⟩) (V := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
      negAffineIsometry neg_pre_lr (Wkp.derivW1pL 0 1 2 u)) :=
  derivW1pL_mkH2OfW1pPair _ _ (reflectH2_val_eq neg_pre_lr u)

theorem leftSecondDerivLp_h2ReflectionEquiv (u : RightH2) :
    leftSecondDerivLp (h2ReflectionEquiv u) = intervalReflectionEquiv (secondDerivLp u) := by
  apply Lp.ext
  rw [leftSecondDerivLp_apply, derivW1pL_h2ReflectionEquiv, ← W1p.gradientL_apply, map_neg,
    W1p.gradientL_apply]
  filter_upwards [Lp.coeFn_neg (W1p.gradient (W1p.compAffineIsometryEquivL
      (U := ⟨Ioo (-1 : ℝ) 0, isOpen_Ioo⟩) (V := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
      negAffineIsometry neg_pre_lr (Wkp.derivW1pL 0 1 2 u))),
    W1p.gradient_compAffineIsometryEquivL_ae (U := ⟨Ioo (-1 : ℝ) 0, isOpen_Ioo⟩)
      (V := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) negAffineIsometry neg_pre_lr (Wkp.derivW1pL 0 1 2 u),
    coeFn_intervalReflectionEquiv (secondDerivLp u)] with x hx1 hx2 hx3
  rw [hx1, Pi.neg_apply, hx2, hx3, secondDerivLp_apply]; exact neg_neg _

private lemma intervalRepresentativeL_compNeg (w : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    W1p.intervalRepresentativeL neg_one_lt_zero
      (W1p.compAffineIsometryEquivL (U := ⟨Ioo (-1 : ℝ) 0, isOpen_Ioo⟩)
        (V := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) negAffineIsometry neg_pre_lr w) =
      ⟨fun t : Icc (-1 : ℝ) 0 ↦ W1p.intervalRepresentativeL zero_lt_one w
          ⟨-t.1, ⟨neg_nonneg.2 t.2.2, neg_le.2 t.2.1⟩⟩,
        (W1p.intervalRepresentativeL zero_lt_one w).continuous.comp
          (continuous_subtype_val.neg.subtype_mk _)⟩ := by
  rw [W1p.intervalRepresentativeL_eq_iff]
  have hae := MeasureTheory.QuasiMeasurePreserving.ae_eq_comp
    measurePreserving_neg_lr.quasiMeasurePreserving
    (W1p.value_ae_eq_intervalRepresentativeL zero_lt_one w)
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae (U := ⟨Ioo (-1 : ℝ) 0, isOpen_Ioo⟩)
      (V := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) negAffineIsometry neg_pre_lr w,
    hae, ae_restrict_mem measurableSet_Ioo] with ξ h1 h2 hξ
  rw [h1, show negAffineIsometry ξ = -ξ from rfl]
  have hξ' : -ξ ∈ Icc (0 : ℝ) 1 := ⟨neg_nonneg.2 hξ.2.le, neg_le.2 hξ.1.le⟩
  simpa only [Function.comp_apply, ContinuousMap.coe_mk, projIcc_of_mem zero_le_one hξ',
    projIcc_of_mem neg_one_le_zero (Ioo_subset_Icc_self hξ), Subtype.mk.injEq] using h2

theorem leftValAt0_h2ReflectionEquiv (u : RightH2) :
    leftValAt0 (h2ReflectionEquiv u) = valAt0 u := by
  rw [leftValAt0, valAt0, evalH2_eq, evalH2_eq, firstOrder_h2ReflectionEquiv,
    intervalRepresentativeL_compNeg]; simp only [ContinuousMap.coe_mk, neg_zero]
theorem leftValAtNeg1_h2ReflectionEquiv (u : RightH2) :
    leftValAtNeg1 (h2ReflectionEquiv u) = valAt1 u := by
  rw [leftValAtNeg1, valAt1, evalH2_eq, evalH2_eq, firstOrder_h2ReflectionEquiv,
    intervalRepresentativeL_compNeg]; simp only [ContinuousMap.coe_mk, neg_neg]
theorem leftDerivAt0_h2ReflectionEquiv (u : RightH2) :
    leftDerivAt0 (h2ReflectionEquiv u) = -derivAt0 u := by
  rw [leftDerivAt0, derivAt0, evalDerivH2_eq, evalDerivH2_eq, derivW1pL_h2ReflectionEquiv, map_neg,
    ContinuousMap.neg_apply, intervalRepresentativeL_compNeg]
  simp only [ContinuousMap.coe_mk, neg_zero]
theorem leftDerivAtNeg1_h2ReflectionEquiv (u : RightH2) :
    leftDerivAtNeg1 (h2ReflectionEquiv u) = -derivAt1 u := by
  rw [leftDerivAtNeg1, derivAt1, evalDerivH2_eq, evalDerivH2_eq, derivW1pL_h2ReflectionEquiv,
    map_neg, ContinuousMap.neg_apply, intervalRepresentativeL_compNeg]
  simp only [ContinuousMap.coe_mk, neg_neg]

/-- Two-fold Green identity for `u, v ∈ H²(-1, 0)`. -/
theorem leftH2_green_secondDeriv (u v : LeftH2) :
    ⟪leftSecondDerivLp u, Wkp.value 2 v⟫_ℝ - ⟪Wkp.value 2 u, leftSecondDerivLp v⟫_ℝ =
      leftDerivAt0 u * leftValAt0 v - leftDerivAtNeg1 u * leftValAtNeg1 v -
        leftValAt0 u * leftDerivAt0 v + leftValAtNeg1 u * leftDerivAtNeg1 v := by
  obtain ⟨u', rfl⟩ := h2ReflectionEquiv.surjective u
  obtain ⟨v', rfl⟩ := h2ReflectionEquiv.surjective v
  rw [leftSecondDerivLp_h2ReflectionEquiv, leftSecondDerivLp_h2ReflectionEquiv,
    value_h2ReflectionEquiv, value_h2ReflectionEquiv, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map, leftDerivAt0_h2ReflectionEquiv,
    leftDerivAt0_h2ReflectionEquiv, leftValAt0_h2ReflectionEquiv, leftValAt0_h2ReflectionEquiv,
    leftDerivAtNeg1_h2ReflectionEquiv, leftDerivAtNeg1_h2ReflectionEquiv,
    leftValAtNeg1_h2ReflectionEquiv, leftValAtNeg1_h2ReflectionEquiv]
  linarith [rightH2_green_secondDeriv u' v']

private lemma exists_rightH2_of_contDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1)) :
    ∃ w : RightH2, Wkp.value 2 w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f ∧
      (W1p.gradient (Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv f ∧
      (fun x ↦ Wkp.iteratedGradient 1 w x 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        iteratedDeriv 2 f := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  refine Wkp.exists_two_of_contDiffOn (hf.mono Ioo_subset_Icc_self)
    (hf.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2)
    (((hf.continuousOn_derivWithin hu (by norm_num)).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2).ae_eq <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2))
    (((hf.continuousOn_iteratedDerivWithin le_rfl hu).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2).ae_eq <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact iteratedDerivWithin_eq_iteratedDeriv hu
        ((hf x (Ioo_subset_Icc_self hx)).contDiffAt (Icc_mem_nhds hx.1 hx.2))
        (Ioo_subset_Icc_self hx))

/-- Smooth `C²([0, 1])` constructor into `RightH2`. -/
def rightH2OfContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1)) : RightH2 :=
  (exists_rightH2_of_contDiffOn hf).choose

theorem value_rightH2OfContDiffOn_ae {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1)) :
    (Wkp.value 2 (rightH2OfContDiffOn hf) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f :=
  (exists_rightH2_of_contDiffOn hf).choose_spec.1

theorem firstDerivLp_rightH2OfContDiffOn_ae {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1)) :
    (firstDerivLp (rightH2OfContDiffOn hf) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      deriv f := by
  rw [firstDerivLp_apply, Wkp.value_derivW1pL]
  exact (exists_rightH2_of_contDiffOn hf).choose_spec.2.1

theorem secondDerivLp_rightH2OfContDiffOn_ae {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1)) :
    (secondDerivLp (rightH2OfContDiffOn hf) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      iteratedDeriv 2 f := by
  rw [secondDerivLp_apply]
  exact (Wkp.gradient_derivW1pL_ae (rightH2OfContDiffOn hf)).trans
    (exists_rightH2_of_contDiffOn hf).choose_spec.2.2

private lemma intervalRep_rightH2OfContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1)) :
    W1p.intervalRepresentativeL zero_lt_one (Wkp.firstOrder 1 (rightH2OfContDiffOn hf)) =
      ⟨(Icc (0 : ℝ) 1).domRestrict f,
        continuousOn_iff_continuous_domRestrict.mp hf.continuousOn⟩ := by
  rw [W1p.intervalRepresentativeL_eq_iff, Wkp.value_firstOrder 1]
  filter_upwards [value_rightH2OfContDiffOn_ae hf, ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [ht]; exact congrArg f (congrArg Subtype.val
    (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htI))).symm

private lemma derivIntervalRep_rightH2OfContDiffOn {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1)) :
    W1p.intervalRepresentativeL zero_lt_one (Wkp.derivW1pL 0 1 2 (rightH2OfContDiffOn hf)) =
      ⟨(Icc (0 : ℝ) 1).domRestrict (derivWithin f (Icc (0 : ℝ) 1)),
        continuousOn_iff_continuous_domRestrict.mp
          (hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num))⟩ := by
  rw [W1p.intervalRepresentativeL_eq_iff, ← firstDerivLp_apply]
  filter_upwards [firstDerivLp_rightH2OfContDiffOn_ae hf, ae_restrict_mem measurableSet_Ioo]
    with t ht htI
  rw [ht, ← derivWithin_of_mem_nhds (Icc_mem_nhds htI.1 htI.2)]
  exact congrArg (derivWithin f (Icc 0 1))
    (congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htI))).symm

theorem valAt0_rightH2OfContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1)) :
    valAt0 (rightH2OfContDiffOn hf) = f 0 := by
  rw [valAt0, evalH2_eq, intervalRep_rightH2OfContDiffOn]; rfl
theorem valAt1_rightH2OfContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1)) :
    valAt1 (rightH2OfContDiffOn hf) = f 1 := by
  rw [valAt1, evalH2_eq, intervalRep_rightH2OfContDiffOn]; rfl
theorem derivAt0_rightH2OfContDiffOn {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    derivAt0 (rightH2OfContDiffOn hf.contDiffOn) = deriv f 0 := by
  rw [derivAt0, evalDerivH2_eq, derivIntervalRep_rightH2OfContDiffOn]
  exact (hf.differentiable (by norm_num)).differentiableAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))
theorem derivAt1_rightH2OfContDiffOn {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    derivAt1 (rightH2OfContDiffOn hf.contDiffOn) = deriv f 1 := by
  rw [derivAt1, evalDerivH2_eq, derivIntervalRep_rightH2OfContDiffOn]
  exact (hf.differentiable (by norm_num)).differentiableAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.2 zero_le_one))

/-- Density in `L²(0, 1)` of `H²(0, 1)` functions with vanishing value and slope at `0` and `1`. -/
theorem dense_rightH2_zero_traces :
    Dense ((Wkp.value 2 : RightH2 → RightIntervalLp) ''
      {u : RightH2 | valAt0 u = 0 ∧ derivAt0 u = 0 ∧ valAt1 u = 0 ∧ derivAt1 u = 0}) := by
  let Ω : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
  have hrange : DenseRange (fun φ : 𝓓(Ω, ℝ) ↦
      (⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :
        W1p0 volume Ω 2)) := fun u ↦ by
    rw [closure_subtype]
    have hu : (u : W1p volume Ω 2) ∈ (w1p0Submodule volume Ω 2 : Set (W1p volume Ω 2)) := u.2
    rw [coe_w1p0Submodule] at hu
    simpa [← Set.range_comp, Function.comp_def] using hu
  have htest : DenseRange (fun φ : 𝓓(Ω, ℝ) ↦
      (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
        ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :
        RightIntervalLp)) :=
    (W1p0.denseRange_valueL_two (Omega := Ω)).comp hrange W1p0.valueL.continuous
  refine htest.mono ?_
  rintro _ ⟨φ, rfl⟩
  have hφ : ContDiff ℝ 2 (φ : ℝ → ℝ) := φ.contDiff.of_le (by norm_num)
  have h0_eq : (φ : ℝ → ℝ) =ᶠ[𝓝 0] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦
    (show (0 : ℝ) ∉ Ioo (0 : ℝ) 1 by simp) (φ.tsupport_subset h)
  have h1_eq : (φ : ℝ → ℝ) =ᶠ[𝓝 1] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦
    (show (1 : ℝ) ∉ Ioo (0 : ℝ) 1 by simp) (φ.tsupport_subset h)
  refine ⟨rightH2OfContDiffOn hφ.contDiffOn,
    ⟨(valAt0_rightH2OfContDiffOn hφ.contDiffOn).trans h0_eq.eq_of_nhds,
     (derivAt0_rightH2OfContDiffOn hφ).trans (by rw [h0_eq.deriv_eq, deriv_zero, Pi.zero_apply]),
     (valAt1_rightH2OfContDiffOn hφ.contDiffOn).trans h1_eq.eq_of_nhds,
     (derivAt1_rightH2OfContDiffOn hφ).trans (by rw [h1_eq.deriv_eq, deriv_zero, Pi.zero_apply])⟩,
    ?_⟩
  apply Lp.ext; dsimp only; rw [W1p0.valueL_apply]
  exact (value_rightH2OfContDiffOn_ae hφ.contDiffOn).trans (W1p.value_ofTestFunctionₗ_ae φ).symm

private lemma eq_zero_of_gradient_zero {w : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hg : W1p.gradient w = 0) {t₀ : Icc (0 : ℝ) 1}
    (ht₀ : W1p.intervalRepresentativeL zero_lt_one w t₀ = 0) : w = 0 := by
  apply W1p.intervalRepresentativeL_injective zero_lt_one; ext t
  have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one w t₀ t
  have hz : ∫ r in t₀.val..t.val, (W1p.gradient w : ℝ → ℝ) r = 0 := by
    rw [hg]
    have hae := (ae_restrict_iff' measurableSet_Ioo).1
      (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    have h0ae : ∀ᵐ r ∂volume, r ∈ Ι t₀.val t.val → ((0 : RightIntervalLp) : ℝ → ℝ) r = 0 := by
      filter_upwards [hae, volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ)] with r hr h0 h1 hrI
      have hu : r ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc t₀.2 t.2 (uIoc_subset_uIcc hrI)
      exact hr ⟨lt_of_le_of_ne hu.1 h0.symm, lt_of_le_of_ne hu.2 h1⟩
    rw [intervalIntegral.integral_congr_ae h0ae, intervalIntegral.integral_zero]
  rw [map_zero, ContinuousMap.zero_apply]; linarith

private lemma eq_zero_of_secondDerivLp_at (t₀ : Icc (0 : ℝ) 1) {u : RightH2}
    (h2 : secondDerivLp u = 0) (hv : evalH2 zero_lt_one t₀ u = 0)
    (hdv : evalDerivH2 zero_lt_one t₀ u = 0) : u = 0 := by
  have hd : Wkp.derivW1pL 0 1 2 u = 0 :=
    eq_zero_of_gradient_zero (by rwa [← secondDerivLp_apply]) (by rwa [← evalDerivH2_eq])
  have hg : W1p.gradient (Wkp.firstOrder 1 u) = 0 := by
    rw [Wkp.firstOrder_one, ← Wkp.value_derivW1pL, hd, ← W1p.valueL_apply, map_zero]
  have hf : Wkp.firstOrder 1 u = 0 := eq_zero_of_gradient_zero hg (by rwa [← evalH2_eq])
  exact Wkp.ext_lowerOrder 1 (by rw [← Wkp.firstOrder_one u, hf, ← Wkp.firstOrder_one 0,
    ← Wkp.firstOrderL_apply, map_zero])

/-- Uniqueness of the homogeneous Cauchy problem `u'' = 0, u(0) = u'(0) = 0` on `RightH2`. -/
theorem eq_zero_of_secondDerivLp_at0 {u : RightH2} (h2 : secondDerivLp u = 0)
    (h0 : valAt0 u = 0) (hd0 : derivAt0 u = 0) : u = 0 :=
  eq_zero_of_secondDerivLp_at ⟨0, left_mem_Icc.2 zero_le_one⟩ h2 h0 hd0

/-- Uniqueness of the homogeneous Cauchy problem `u'' = 0, u(1) = u'(1) = 0` on `RightH2`. -/
theorem eq_zero_of_secondDerivLp_at1 {u : RightH2} (h2 : secondDerivLp u = 0)
    (h1 : valAt1 u = 0) (hd1 : derivAt1 u = 0) : u = 0 :=
  eq_zero_of_secondDerivLp_at ⟨1, right_mem_Icc.2 zero_le_one⟩ h2 h1 hd1

private theorem rightIntegralMemLp (h : RightIntervalLp) :
    MemLp (fun t ↦ ∫ s in (0 : ℝ)..t, h s) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    ((Lp.memLp h).integrable one_le_two) (left_mem_Icc.2 zero_le_one))
    |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private def rightIntegralW1pFun (h : RightIntervalLp) :
    W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  W1p.mk ((rightIntegralMemLp h).toLp fun t ↦ ∫ s in (0 : ℝ)..t, h s) h <| by
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hv := (hasWeakLineDerivOn_intervalIntegral_left
      ((Lp.memLp h).integrable one_le_two)).smul_direction v
    simp only [smul_eq_mul, mul_one] at hv
    refine (hv.congr_ae (rightIntegralMemLp h).coeFn_toLp.symm).congr_ae_deriv
      (Filter.Eventually.of_forall fun x ↦ by simp [Pi.smul_apply, smul_eq_mul])

private lemma gradient_rightIntegralW1pFun (h : RightIntervalLp) :
    W1p.gradient (rightIntegralW1pFun h) = h := W1p.gradient_mk _ _ _

private lemma norm_value_rightIntegralW1pFun_le (h : RightIntervalLp) :
    ‖W1p.value (rightIntegralW1pFun h)‖ ≤ ‖h‖ := by
  rw [rightIntegralW1pFun, W1p.value_mk, Lp.norm_toLp, Lp.norm_def]
  have he := TauCeti.intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm (p := 2) one_le_two
    ((Lp.memLp h).integrable one_le_two) (left_mem_Icc.2 zero_le_one)
  rw [sub_zero, ENNReal.ofReal_one, one_mul] at he
  exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top h).ne he

private lemma trace_zero_rightIntegralW1pFun (h : RightIntervalLp) :
    W1p.intervalRepresentativeL zero_lt_one (rightIntegralW1pFun h)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by
  have hrep : W1p.intervalRepresentativeL zero_lt_one (rightIntegralW1pFun h) =
      ⟨(Icc (0 : ℝ) 1).domRestrict (fun t ↦ ∫ s in (0 : ℝ)..t, h s),
        continuousOn_iff_continuous_domRestrict.mp
          (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
            ((Lp.memLp h).integrable one_le_two) (left_mem_Icc.2 zero_le_one))⟩ := by
    rw [W1p.intervalRepresentativeL_eq_iff, rightIntegralW1pFun, W1p.value_mk]
    filter_upwards [(rightIntegralMemLp h).coeFn_toLp, ae_restrict_mem measurableSet_Ioo]
      with t ht htI
    rw [ht]; exact congrArg (fun x ↦ ∫ s in (0 : ℝ)..x, h s)
      (congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htI))).symm
  rw [hrep]; exact intervalIntegral.integral_same

private def rightDoubleIntegralFun (h : RightIntervalLp) : RightH2 :=
  mkH2OfW1pPair (rightIntegralW1pFun (W1p.value (rightIntegralW1pFun h)))
    (rightIntegralW1pFun h) (gradient_rightIntegralW1pFun _).symm

private lemma secondDerivLp_rightDoubleIntegralFun (h : RightIntervalLp) :
    secondDerivLp (rightDoubleIntegralFun h) = h := by
  rw [secondDerivLp_apply, rightDoubleIntegralFun, derivW1pL_mkH2OfW1pPair,
    gradient_rightIntegralW1pFun]
private lemma valAt0_rightDoubleIntegralFun (h : RightIntervalLp) :
    valAt0 (rightDoubleIntegralFun h) = 0 := by
  rw [valAt0, evalH2_eq, rightDoubleIntegralFun, firstOrder_mkH2OfW1pPair]
  exact trace_zero_rightIntegralW1pFun _
private lemma derivAt0_rightDoubleIntegralFun (h : RightIntervalLp) :
    derivAt0 (rightDoubleIntegralFun h) = 0 := by
  rw [derivAt0, evalDerivH2_eq, rightDoubleIntegralFun, derivW1pL_mkH2OfW1pPair]
  exact trace_zero_rightIntegralW1pFun h
private lemma norm_value_rightDoubleIntegralFun_le (h : RightIntervalLp) :
    ‖Wkp.value 2 (rightDoubleIntegralFun h)‖ ≤ ‖h‖ := by
  rw [← Wkp.value_firstOrder 1, rightDoubleIntegralFun, firstOrder_mkH2OfW1pPair]
  exact (norm_value_rightIntegralW1pFun_le _).trans (norm_value_rightIntegralW1pFun_le h)

private lemma contDiff_aff (c₀ c₁ : ℝ) : ContDiff ℝ 2 (fun t : ℝ ↦ c₀ + c₁ * t) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)
private def affRightH2 (c₀ c₁ : ℝ) : RightH2 :=
  rightH2OfContDiffOn (contDiff_aff c₀ c₁).contDiffOn
private lemma deriv_aff (c₀ c₁ : ℝ) : deriv (fun t : ℝ ↦ c₀ + c₁ * t) = fun _ ↦ c₁ := by
  funext t
  have hd : HasDerivAt (fun s : ℝ ↦ c₀ + c₁ * s) (c₁ * 1) t :=
    ((hasDerivAt_id t).const_mul c₁).const_add c₀
  simp [hd.deriv]
private lemma valAt0_affRightH2 (c₀ c₁ : ℝ) : valAt0 (affRightH2 c₀ c₁) = c₀ := by
  rw [affRightH2, valAt0_rightH2OfContDiffOn]; ring
private lemma valAt1_affRightH2 (c₀ c₁ : ℝ) : valAt1 (affRightH2 c₀ c₁) = c₀ + c₁ := by
  rw [affRightH2, valAt1_rightH2OfContDiffOn]; ring
private lemma derivAt0_affRightH2 (c₀ c₁ : ℝ) : derivAt0 (affRightH2 c₀ c₁) = c₁ := by
  rw [affRightH2, derivAt0_rightH2OfContDiffOn (contDiff_aff c₀ c₁), deriv_aff]
private lemma derivAt1_affRightH2 (c₀ c₁ : ℝ) : derivAt1 (affRightH2 c₀ c₁) = c₁ := by
  rw [affRightH2, derivAt1_rightH2OfContDiffOn (contDiff_aff c₀ c₁), deriv_aff]
private lemma secondDerivLp_affRightH2 (c₀ c₁ : ℝ) : secondDerivLp (affRightH2 c₀ c₁) = 0 := by
  rw [affRightH2]; apply Lp.ext
  filter_upwards [secondDerivLp_rightH2OfContDiffOn_ae (contDiff_aff c₀ c₁).contDiffOn,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with x hx hz
  rw [hx, hz, iteratedDeriv_succ, iteratedDeriv_one, deriv_aff]; simp

private lemma norm_value_affRightH2_le (c₀ c₁ : ℝ) :
    ‖(Wkp.value 2 (affRightH2 c₀ c₁) : RightIntervalLp)‖ ≤ |c₀| + |c₁| := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hμ : measureUnivNNReal (volume.restrict (Ioo (0 : ℝ) 1)) = 1 := by
    simp [measureUnivNNReal, Real.volume_Ioo]
  have hb := Lp.norm_le_of_ae_bound (f := (Wkp.value 2 (affRightH2 c₀ c₁) : RightIntervalLp))
    (C := |c₀| + |c₁|) (by positivity) <| by
      filter_upwards [value_rightH2OfContDiffOn_ae (contDiff_aff c₀ c₁).contDiffOn,
        ae_restrict_mem measurableSet_Ioo] with t ht htI
      change ‖(Wkp.value 2 (rightH2OfContDiffOn (contDiff_aff c₀ c₁).contDiffOn) :
        RightIntervalLp) t‖ ≤ _
      rw [ht, Real.norm_eq_abs]
      have h1 : |c₁ * t| ≤ |c₁| := by
        rw [abs_mul, abs_of_pos htI.1]; nlinarith [abs_nonneg c₁, htI.2]
      linarith [abs_add_le c₀ (c₁ * t)]
  simpa [hμ] using hb

/-- Cauchy constructor on `RightH2` anchored at `0`: solves `u'' = h`, `u(0) = c₀`, `u'(0) = c₁`. -/
def rightH2OfSecondDerivAt0 (c₀ c₁ : ℝ) (h : RightIntervalLp) : RightH2 :=
  affRightH2 c₀ c₁ + rightDoubleIntegralFun h
theorem secondDerivLp_rightH2OfSecondDerivAt0 (c₀ c₁ : ℝ) (h : RightIntervalLp) :
    secondDerivLp (rightH2OfSecondDerivAt0 c₀ c₁ h) = h := by
  rw [rightH2OfSecondDerivAt0, map_add, secondDerivLp_affRightH2,
    secondDerivLp_rightDoubleIntegralFun, zero_add]
theorem valAt0_rightH2OfSecondDerivAt0 (c₀ c₁ : ℝ) (h : RightIntervalLp) :
    valAt0 (rightH2OfSecondDerivAt0 c₀ c₁ h) = c₀ := by
  rw [rightH2OfSecondDerivAt0, map_add, valAt0_affRightH2, valAt0_rightDoubleIntegralFun, add_zero]
theorem derivAt0_rightH2OfSecondDerivAt0 (c₀ c₁ : ℝ) (h : RightIntervalLp) :
    derivAt0 (rightH2OfSecondDerivAt0 c₀ c₁ h) = c₁ := by
  rw [rightH2OfSecondDerivAt0, map_add, derivAt0_affRightH2, derivAt0_rightDoubleIntegralFun,
    add_zero]

/-- Cauchy constructor on `RightH2` anchored at `1`: solves `u'' = h`, `u(1) = c₀`, `u'(1) = c₁`. -/
def rightH2OfSecondDerivAt1 (c₀ c₁ : ℝ) (h : RightIntervalLp) : RightH2 :=
  let u₀ := rightDoubleIntegralFun h
  affRightH2 ((c₀ - valAt1 u₀) - (c₁ - derivAt1 u₀)) (c₁ - derivAt1 u₀) + u₀
theorem secondDerivLp_rightH2OfSecondDerivAt1 (c₀ c₁ : ℝ) (h : RightIntervalLp) :
    secondDerivLp (rightH2OfSecondDerivAt1 c₀ c₁ h) = h := by
  rw [rightH2OfSecondDerivAt1, map_add, secondDerivLp_affRightH2,
    secondDerivLp_rightDoubleIntegralFun, zero_add]
theorem valAt1_rightH2OfSecondDerivAt1 (c₀ c₁ : ℝ) (h : RightIntervalLp) :
    valAt1 (rightH2OfSecondDerivAt1 c₀ c₁ h) = c₀ := by
  rw [rightH2OfSecondDerivAt1, map_add, valAt1_affRightH2]; ring
theorem derivAt1_rightH2OfSecondDerivAt1 (c₀ c₁ : ℝ) (h : RightIntervalLp) :
    derivAt1 (rightH2OfSecondDerivAt1 c₀ c₁ h) = c₁ := by
  rw [rightH2OfSecondDerivAt1, map_add, derivAt1_affRightH2]; ring

/-- Norm bound `‖u‖_{L²(0,1)} ≤ |c₀| + |c₁| + ‖h‖` for `rightH2OfSecondDerivAt0`. -/
theorem norm_value_rightH2OfSecondDerivAt0_le (c₀ c₁ : ℝ) (h : RightIntervalLp) :
    ‖(Wkp.value 2 (rightH2OfSecondDerivAt0 c₀ c₁ h) : RightIntervalLp)‖ ≤ |c₀| + |c₁| + ‖h‖ := by
  rw [rightH2OfSecondDerivAt0, wkp_value_add]
  have h1 := norm_add_le (Wkp.value 2 (affRightH2 c₀ c₁) : RightIntervalLp)
    (Wkp.value 2 (rightDoubleIntegralFun h))
  linarith [norm_value_affRightH2_le c₀ c₁, norm_value_rightDoubleIntegralFun_le h]

private lemma abs_intervalIntegral_le_norm (g : RightIntervalLp) :
    |∫ t in (0 : ℝ)..1, g t| ≤ ‖g‖ := by
  have heq : ∫ t in (0 : ℝ)..1, g t = ⟪(Wkp.value 2 (affRightH2 1 0) : RightIntervalLp), g⟫_ℝ := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [value_rightH2OfContDiffOn_ae (contDiff_aff 1 0).contDiffOn] with t ht
    rw [RCLike.inner_apply, conj_trivial, show (Wkp.value 2 (affRightH2 1 0) : RightIntervalLp) t =
      (Wkp.value 2 (rightH2OfContDiffOn (contDiff_aff 1 0).contDiffOn) : RightIntervalLp) t
      from rfl, ht]; ring
  rw [heq]
  have h1 : ‖(Wkp.value 2 (affRightH2 1 0) : RightIntervalLp)‖ ≤ 1 := by
    simpa using norm_value_affRightH2_le 1 0
  exact (abs_real_inner_le_norm _ g).trans
    ((mul_le_mul_of_nonneg_right h1 (norm_nonneg g)).trans_eq (one_mul _))

/-- Norm bound `‖u‖_{L²(0,1)} ≤ 4 (|c₀| + |c₁| + ‖h‖)` for `rightH2OfSecondDerivAt1`. -/
theorem norm_value_rightH2OfSecondDerivAt1_le (c₀ c₁ : ℝ) (h : RightIntervalLp) :
    ‖(Wkp.value 2 (rightH2OfSecondDerivAt1 c₀ c₁ h) : RightIntervalLp)‖ ≤
      4 * (|c₀| + |c₁| + ‖h‖) := by
  let u₀ := rightDoubleIntegralFun h
  have hd : |derivAt1 u₀| ≤ ‖h‖ := by
    have hftc := derivAt1_sub_derivAt0 u₀
    rw [derivAt0_rightDoubleIntegralFun, sub_zero, secondDerivLp_rightDoubleIntegralFun] at hftc
    rw [hftc]; exact abs_intervalIntegral_le_norm h
  have hv : |valAt1 u₀| ≤ ‖h‖ := by
    have hftc := valAt1_sub_valAt0 u₀; rw [valAt0_rightDoubleIntegralFun, sub_zero] at hftc
    have hcongr : ∫ t in (0 : ℝ)..1, Wkp.derivIntervalRepresentativeL zero_lt_one u₀
        (projIcc 0 1 zero_le_one t) =
        ∫ t in (0 : ℝ)..1, (W1p.value (rightIntegralW1pFun h) : ℝ → ℝ) t := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      have hd' : Wkp.derivW1pL 0 1 2 u₀ = rightIntegralW1pFun h := derivW1pL_mkH2OfW1pPair _ _ _
      filter_upwards [W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (rightIntegralW1pFun h)]
        with t ht
      rw [Wkp.derivIntervalRepresentativeL_def, hd', ht]
    rw [hftc, hcongr]
    exact (abs_intervalIntegral_le_norm _).trans (norm_value_rightIntegralW1pFun_le h)
  have hb := norm_value_rightH2OfSecondDerivAt0_le
    ((c₀ - valAt1 u₀) - (c₁ - derivAt1 u₀)) (c₁ - derivAt1 u₀) h
  change ‖(Wkp.value 2 (rightH2OfSecondDerivAt0 ((c₀ - valAt1 u₀) - (c₁ - derivAt1 u₀))
    (c₁ - derivAt1 u₀) h) : RightIntervalLp)‖ ≤ _
  linarith [abs_sub (c₀ - valAt1 u₀) (c₁ - derivAt1 u₀), abs_sub c₀ (valAt1 u₀),
    abs_sub c₁ (derivAt1 u₀), abs_nonneg c₀, abs_nonneg c₁]

end Papers.arxiv_2204_03292
end
