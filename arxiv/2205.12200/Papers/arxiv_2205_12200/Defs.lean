module

public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-!
# Sobolev Function Spaces, Boundary Traces, and the Linear Kawahara Operator

Core function-space and unbounded-operator infrastructure for the Kawahara equation on `I = (0, 1)`
with boundary damping `u_{xx}(1, t) = α u_{xx}(0, t)` (`|α| < 1`), following Roberto de A.
Capistrano-Filho and Isadora Maria de Jesus, *Massera's theorems for a higher order dispersive
system* (`arXiv:2205.12200v1`, *Acta Applicandae Mathematicae* 185, 5 (2023)).

## Main declarations

* `unitIntervalOpen`, `L2Space`, `HkSpace`, `H1Space`: canonical `L²(0, 1)` and `H^k(0, 1)`
  Sobolev spaces built on `MeasureTheory.Lp`, `TauCeti.W1p`, and `TauCeti.Wkp`.
* `derivStepL`, `iteratedDerivLpL`, `iteratedH1L`, `iteratedRepL`, `traceZeroL`, `traceOneL`,
  `ofContDiffHk`: bounded weak differentiation maps `H^{k+1}(I) →L[ℝ] H^k(I)`, `L²`-valued `j`-th
  weak derivatives, continuous representatives `H^k(I) →L[ℝ] C([0, 1], ℝ)` (`j < k`), endpoint
  trace functionals, and smooth-function embedding `C^k(ℝ) → H^k(I)`.
* `hkAlphaClosedSubmodule`, `hkAlphaSubmodule`, `HkAlphaSpace`, `kawaharaDomain`, `kawaharaOp`,
  `kawaharaAdjointSubmodule`, `kawaharaAdjointDomain`, `kawaharaAdjointOp`: boundary-adapted
  Sobolev spaces `H^k_α(I)` and unbounded linear Kawahara operator `A u = -u_{xxx} + u_{xxxxx}`
  with its formal Hilbert adjoint `A^* v = v_{xxx} - v_{xxxxx}`.
* `kawaharaLiftDet`: nonvanishing boundary determinant `(1 - α)(e - 3)² / (2 e) > 0` (`|α| < 1`)
  shared by the 5th-order Green's kernel resolvent in `LinearSemigroup.lean` and the stationary
  Kawahara boundary lift in `NonlinearBounded.lean`.

## Source correspondence

* Section 1.4 (`main.tex` L188–194): `L2Space`, `HkSpace`,
  `norm_hkSpace_sq_eq_sum`, `hkAlphaClosedSubmodule`, `hkAlphaSubmodule`, `HkAlphaSpace`.
* Section 2.1 (`main.tex` L242–244): `kawaharaDomain`, `kawaharaOp`, `kawaharaAdjointDomain`,
  `kawaharaAdjointOp`.

## Formalization Notes

None in this module (see `NonlinearBounded.lean` and `README.md#formalization-notes` for the Section
2.3 boundary-lift
profile).
-/

public noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace ContDiff Distributions

namespace Papers.arxiv_2205_12200

/-! ### 1. Spatial domain `I = (0, 1)`, `L²(I)`, and higher-order Sobolev spaces `H^k(I)` -/

/-- The open unit interval `I = (0, 1)` as a reducible `Opens ℝ` alias. -/
abbrev unitIntervalOpen : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Proof that `0 < 1` in `ℝ`, used for interval trace operators on `[0, 1]`. -/
theorem zero_lt_one_real : (0 : ℝ) < 1 := zero_lt_one

/-- Left endpoint `0 ∈ [0, 1]`. -/
def leftEnd : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩

/-- Right endpoint `1 ∈ [0, 1]`. -/
def rightEnd : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩

@[simp] theorem coe_leftEnd : (leftEnd : ℝ) = 0 := by rfl
@[simp] theorem coe_rightEnd : (rightEnd : ℝ) = 1 := by rfl

/-- Canonical real Lebesgue space `L²(I) = L²(0, 1)` equipped with its standard inner product. -/
abbrev L2Space : Type := Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ))

/-- Canonical first-order Sobolev space `H¹(I) = W^{1, 2}(0, 1)`. -/
abbrev H1Space : Type := TauCeti.W1p volume unitIntervalOpen 2

/-- Canonical real Sobolev space `H^k(I) = W^{k, 2}(0, 1)` with Hilbert norm
`‖u‖² = ∑_{j=0}^k ‖u^{(j)}‖_{L²(I)}²`. -/
abbrev HkSpace (k : ℕ) : Type := TauCeti.Wkp volume unitIntervalOpen 2 k

/-- Canonical `L²` value projection `H^k(I) →L[ℝ] L²(I)`. -/
def valueHkL (k : ℕ) : HkSpace k →L[ℝ] L2Space :=
  TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2) k

@[simp]
theorem valueHkL_apply (k : ℕ) (u : HkSpace k) :
    valueHkL k u = TauCeti.Wkp.value k u :=
  TauCeti.Wkp.valueL_apply k u

theorem valueHkL_injective (k : ℕ) : Function.Injective (valueHkL k) := by
  intro u v h
  rw [valueHkL_apply, valueHkL_apply] at h
  exact TauCeti.Wkp.ext k h

theorem norm_valueHkL_apply_le (k : ℕ) (u : HkSpace k) : ‖valueHkL k u‖ ≤ ‖u‖ := by
  rw [valueHkL_apply]
  exact TauCeti.Wkp.norm_value_le k u

/-- Lower-order projection `H^{k+1}(I) →L[ℝ] H^k(I)`. -/
def lowerOrderHkL (k : ℕ) : HkSpace (k + 1) →L[ℝ] HkSpace k :=
  TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := unitIntervalOpen) (p := 2) k

theorem lowerOrderHkL_apply (k : ℕ) (u : HkSpace (k + 1)) :
    lowerOrderHkL k u = TauCeti.Wkp.lowerOrder k u :=
  TauCeti.Wkp.lowerOrderL_apply k u

/-- Identification `HkSpace 1 →L[ℝ] H1Space` (the identity map, bridging `sobolevStage`
transparency). -/
def hkOneToH1L : HkSpace 1 →L[ℝ] H1Space := ContinuousLinearMap.id ℝ H1Space

theorem norm_hkOneToH1L_apply (u : HkSpace 1) : ‖hkOneToH1L u‖ = ‖u‖ := by rfl

theorem value_hkOneToH1L (u : HkSpace 1) :
    TauCeti.W1p.value (hkOneToH1L u) = TauCeti.Wkp.value 1 u :=
  (TauCeti.Wkp.value_one (hkOneToH1L u)).symm

/-- Identification `H1Space →L[ℝ] HkSpace 1` (inverse identity map). -/
def h1ToHkOneL : H1Space →L[ℝ] HkSpace 1 := ContinuousLinearMap.id ℝ H1Space

/-- Projection `H^m(I) →L[ℝ] H¹(I)` for `1 ≤ m`. -/
def toH1L : (m : ℕ) → 0 < m → HkSpace m →L[ℝ] H1Space
  | 0, hm => absurd hm (lt_irrefl 0)
  | 1, _ => hkOneToH1L
  | m + 2, _ => (toH1L (m + 1) (Nat.succ_pos m)).comp (lowerOrderHkL (m + 1))

theorem toH1L_one (u : HkSpace 1) : toH1L 1 zero_lt_one u = hkOneToH1L u := by rfl

theorem toH1L_succ_succ (m : ℕ) (u : HkSpace (m + 2)) :
    toH1L (m + 2) (Nat.succ_pos (m + 1)) u =
      toH1L (m + 1) (Nat.succ_pos m) (TauCeti.Wkp.lowerOrder (m + 1) u) := by
  change toH1L (m + 1) (Nat.succ_pos m) (lowerOrderHkL (m + 1) u) = _
  rw [lowerOrderHkL_apply]

theorem norm_toH1L_apply_le : ∀ (m : ℕ) (hm : 0 < m) (u : HkSpace m), ‖toH1L m hm u‖ ≤ ‖u‖
  | 0, hm, _ => absurd hm (lt_irrefl 0)
  | 1, _, u => by rw [toH1L_one, norm_hkOneToH1L_apply]
  | m + 2, _, u => by
      rw [toH1L_succ_succ]
      exact (norm_toH1L_apply_le (m + 1) (Nat.succ_pos m) _).trans
        (TauCeti.Wkp.norm_lowerOrder_le (m + 1) u)

theorem value_toH1L : ∀ (m : ℕ) (hm : 0 < m) (u : HkSpace m),
    TauCeti.W1p.value (toH1L m hm u) = TauCeti.Wkp.value m u
  | 0, hm, _ => absurd hm (lt_irrefl 0)
  | 1, _, u => by rw [toH1L_one, value_hkOneToH1L]
  | m + 2, _, u => by
      rw [toH1L_succ_succ, value_toH1L (m + 1), ← TauCeti.Wkp.value_succ (m + 1) u]

/-! ### 2. Weak differentiation step `H^{k+1}(I) →L[ℝ] H^k(I)` and endpoint traces -/

private def evalOneLIE (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (ℝ →L[ℝ] F) ≃ₗᵢ[ℝ] F where
  toLinearEquiv :=
    { toFun := fun L ↦ L 1
      invFun := fun v ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight v
      left_inv := fun L ↦ ContinuousLinearMap.ext fun x ↦ by
        change x • L 1 = L x
        exact (L.map_smul x (1 : ℝ)).symm.trans (by simp)
      right_inv := fun v ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' := fun L ↦ by
    change ‖L 1‖ = ‖L‖
    apply le_antisymm
    · simpa using L.le_opNorm (1 : ℝ)
    · refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg (L 1)) fun x ↦ ?_
      have hx : L x = x • L 1 := by simpa using L.map_smul x (1 : ℝ)
      rw [hx, norm_smul, Real.norm_eq_abs, mul_comm]

private def postcompLIE {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (e : F ≃ₗᵢ[ℝ] G) :
    (ℝ →L[ℝ] F) ≃ₗᵢ[ℝ] (ℝ →L[ℝ] G) :=
  (evalOneLIE F).trans (e.trans (evalOneLIE G).symm)

private lemma postcompLIE_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (e : F ≃ₗᵢ[ℝ] G) (L : ℝ →L[ℝ] F) :
    postcompLIE e L = e.toLinearIsometry.toContinuousLinearMap.comp L :=
  ContinuousLinearMap.ext fun x ↦ by
    change x • e (L 1) = e (L x)
    have hx : L x = x • L 1 := by simpa using L.map_smul x (1 : ℝ)
    rw [hx, map_smul]

/-- Inner evaluation linear isometry equivalence `IteratedGradient ℝ (j + 1) ≃ₗᵢ[ℝ]
IteratedGradient ℝ j` commuting with Fréchet differentiation. -/
def peelInnerLIE : (j : ℕ) → TauCeti.IteratedGradient ℝ (j + 1) ≃ₗᵢ[ℝ] TauCeti.IteratedGradient ℝ j
  | 0 => evalOneLIE ℝ
  | j + 1 => postcompLIE (peelInnerLIE j)

theorem peelInnerLIE_zero (L : TauCeti.IteratedGradient ℝ 1) : peelInnerLIE 0 L = L 1 := by rfl

theorem peelInnerLIE_succ (j : ℕ) (L : TauCeti.IteratedGradient ℝ (j + 2)) :
    peelInnerLIE (j + 1) L = (peelInnerLIE j).toLinearIsometry.toContinuousLinearMap.comp L :=
  postcompLIE_apply (peelInnerLIE j) L

private lemma norm_compLpL_lie {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : F ≃ₗᵢ[ℝ] G)
    (g : Lp F 2 (volume.restrict (unitIntervalOpen : Set ℝ))) :
    ‖e.toLinearIsometry.toContinuousLinearMap.compLpL 2
      (volume.restrict (unitIntervalOpen : Set ℝ)) g‖ = ‖g‖ := by
  let μ := volume.restrict (unitIntervalOpen : Set ℝ)
  let T := e.toLinearIsometry.toContinuousLinearMap.compLpL 2 μ
  let S := e.symm.toLinearIsometry.toContinuousLinearMap.compLpL 2 μ
  have hT : ‖T‖ ≤ 1 :=
    (ContinuousLinearMap.norm_compLpL_le (p := 2) (μ := μ)
      (L := e.toLinearIsometry.toContinuousLinearMap)).trans
      e.toLinearIsometry.norm_toContinuousLinearMap_le
  have hS : ‖S‖ ≤ 1 :=
    (ContinuousLinearMap.norm_compLpL_le (p := 2) (μ := μ)
      (L := e.symm.toLinearIsometry.toContinuousLinearMap)).trans
      e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have hST : S (T g) = g := by
    apply Lp.ext_iff.mpr
    filter_upwards [e.symm.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL (T g),
      e.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL g] with x hx1 hx2
    rw [hx1, hx2]
    exact e.symm_apply_apply (g x)
  apply le_antisymm
  · exact (T.le_opNorm g).trans (mul_le_of_le_one_left (norm_nonneg g) hT)
  · calc ‖g‖ = ‖S (T g)‖ := by rw [hST]
      _ ≤ ‖T g‖ := (S.le_opNorm (T g)).trans (mul_le_of_le_one_left (norm_nonneg (T g)) hS)

/-- Bundled recursive construction of `derivStepL k : H^{k+1}(I) →L[ℝ] H^k(I)`. -/
private inductive DerivStepData : ℕ → Type where
  | zero (L : HkSpace 1 →L[ℝ] HkSpace 0)
      (hnorm : ∀ u : HkSpace 1, ‖L u‖ ≤ ‖u‖)
      (happly : ∀ u : HkSpace 1, L u = TauCeti.W1p.gradient (hkOneToH1L u)) : DerivStepData 0
  | succ {k : ℕ} (prev : DerivStepData k) (L : HkSpace (k + 2) →L[ℝ] HkSpace (k + 1))
      (hnorm : ∀ u : HkSpace (k + 2), ‖L u‖ ≤ ‖u‖)
      (hgrad : ∀ u : HkSpace (k + 2),
        TauCeti.Wkp.iteratedGradient k (L u) =
          (peelInnerLIE k).toLinearIsometry.toContinuousLinearMap.compLpL 2
            (volume.restrict (unitIntervalOpen : Set ℝ))
            (TauCeti.Wkp.iteratedGradient (k + 1) u)) : DerivStepData (k + 1)

private def DerivStepData.map : ∀ {k : ℕ}, DerivStepData k → (HkSpace (k + 1) →L[ℝ] HkSpace k)
  | 0, .zero L _ _ => L
  | _ + 1, .succ _ L _ _ => L

private def buildDerivStepData : (k : ℕ) → DerivStepData k
  | 0 =>
      .zero (TauCeti.W1p.gradientL.comp hkOneToH1L)
        (fun u ↦ by
          rw [ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply,
            ← norm_hkOneToH1L_apply u]
          exact TauCeti.W1p.norm_gradient_le (hkOneToH1L u))
        (fun u ↦ TauCeti.W1p.gradientL_apply (hkOneToH1L u))
  | 1 =>
      let prev := buildDerivStepData 0
      let topMap : Lp (TauCeti.IteratedGradient ℝ 1) 2
          (volume.restrict (unitIntervalOpen : Set ℝ)) →L[ℝ] L2Space :=
        (peelInnerLIE 0).toLinearIsometry.toContinuousLinearMap.compLpL 2
          (volume.restrict (unitIntervalOpen : Set ℝ))
      let mkFun : HkSpace 2 → H1Space := fun u ↦
        let g : L2Space := TauCeti.W1p.gradient (hkOneToH1L (TauCeti.Wkp.lowerOrder 1 u))
        let h : L2Space := topMap (TauCeti.Wkp.iteratedGradient 1 u)
        TauCeti.W1p.mk g h (by
          have hH := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u
          have hg_eq : TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) = g :=
            TauCeti.Wkp.iteratedGradient_zero (hkOneToH1L (TauCeti.Wkp.lowerOrder 1 u))
          rw [hg_eq] at hH
          refine hH.congr_ae_deriv ?_
          filter_upwards [(peelInnerLIE 0).toLinearIsometry.toContinuousLinearMap.coeFn_compLpL
            (μ := volume.restrict (unitIntervalOpen : Set ℝ)) (p := 2)
            (TauCeti.Wkp.iteratedGradient 1 u)] with x hx
          refine ContinuousLinearMap.ext fun v ↦ ?_
          rw [hx, LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometryEquiv.coe_toLinearIsometry, peelInnerLIE_zero,
            innerSL_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply,
            conj_trivial, RCLike.re_to_real]
          have hv : TauCeti.Wkp.iteratedGradient 1 u x v =
              v * TauCeti.Wkp.iteratedGradient 1 u x 1 := by
            simpa only [smul_eq_mul, mul_one] using
              map_smul (TauCeti.Wkp.iteratedGradient 1 u x) v 1
          rw [hv])
      have hnorm : ∀ u : HkSpace 2, ‖mkFun u‖ ≤ ‖u‖ := fun u ↦ by
        refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg u) ?_
        rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
          TauCeti.W1p.value_mk, TauCeti.W1p.gradient_mk,
          TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u,
          ← norm_hkOneToH1L_apply (TauCeti.Wkp.lowerOrder 1 u),
          TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
            (hkOneToH1L (TauCeti.Wkp.lowerOrder 1 u)),
          norm_compLpL_lie (peelInnerLIE 0)]
        nlinarith [sq_nonneg ‖TauCeti.W1p.value (hkOneToH1L (TauCeti.Wkp.lowerOrder 1 u))‖]
      let L1 : HkSpace 2 →L[ℝ] HkSpace 1 :=
        h1ToHkOneL.comp <| LinearMap.mkContinuous
          { toFun := mkFun
            map_add' := fun u v ↦ by
              apply TauCeti.W1p.ext_value
              rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply (mkFun u + mkFun v),
                map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
                TauCeti.W1p.valueL_apply]
              dsimp only [mkFun]
              rw [TauCeti.W1p.value_mk, TauCeti.W1p.value_mk, TauCeti.W1p.value_mk,
                ← TauCeti.Wkp.lowerOrderL_apply, map_add, map_add, TauCeti.W1p.gradient_add,
                TauCeti.Wkp.lowerOrderL_apply 1 u, TauCeti.Wkp.lowerOrderL_apply 1 v]
            map_smul' := fun c u ↦ by
              apply TauCeti.W1p.ext_value
              rw [RingHom.id_apply, ← TauCeti.W1p.valueL_apply,
                ← TauCeti.W1p.valueL_apply (c • mkFun u), map_smul,
                TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
              dsimp only [mkFun]
              rw [TauCeti.W1p.value_mk, TauCeti.W1p.value_mk,
                ← TauCeti.Wkp.lowerOrderL_apply, map_smul, map_smul,
                ← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply, map_smul,
                TauCeti.Wkp.lowerOrderL_apply 1 u] }
          1 (fun u ↦ by simpa using hnorm u)
      .succ prev L1 hnorm (fun u ↦ by
        exact (TauCeti.Wkp.iteratedGradient_zero (mu := volume) (Omega := unitIntervalOpen)
          (p := 2) (mkFun u)).trans (TauCeti.W1p.gradient_mk _ _ _))
  | k + 2 =>
      match hprev : buildDerivStepData (k + 1) with
      | .succ _ prevL hprev_norm hprev_grad =>
        let topMap : Lp (TauCeti.IteratedGradient ℝ (k + 2)) 2
            (volume.restrict (unitIntervalOpen : Set ℝ)) →L[ℝ]
            Lp (TauCeti.IteratedGradient ℝ (k + 1)) 2
            (volume.restrict (unitIntervalOpen : Set ℝ)) :=
          (peelInnerLIE (k + 1)).toLinearIsometry.toContinuousLinearMap.compLpL 2
            (volume.restrict (unitIntervalOpen : Set ℝ))
        let mkFun : HkSpace (k + 3) → HkSpace (k + 2) := fun u ↦
          TauCeti.Wkp.mk k (prevL (TauCeti.Wkp.lowerOrder (k + 2) u))
            (topMap (TauCeti.Wkp.iteratedGradient (k + 2) u)) (by
              have hbase := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) u
              rw [hprev_grad (TauCeti.Wkp.lowerOrder (k + 2) u)]
              have hcomp := hbase.clm_comp (peelInnerLIE k).toLinearIsometry.toContinuousLinearMap
              refine (hcomp.congr_ae ?_).congr_ae_deriv ?_
              · exact ((peelInnerLIE k).toLinearIsometry.toContinuousLinearMap.coeFn_compLpL
                  (TauCeti.Wkp.iteratedGradient (k + 1) (TauCeti.Wkp.lowerOrder (k + 2) u))).symm
              · filter_upwards [
                  (peelInnerLIE (k + 1)).toLinearIsometry.toContinuousLinearMap.coeFn_compLpL
                  (TauCeti.Wkp.iteratedGradient (k + 2) u)] with x hx
                rw [hx, LinearIsometry.coe_toContinuousLinearMap,
                  LinearIsometryEquiv.coe_toLinearIsometry, peelInnerLIE_succ])
        have hnorm : ∀ u : HkSpace (k + 3), ‖mkFun u‖ ≤ ‖u‖ := fun u ↦ by
          refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg u) ?_
          rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 1)
              (mkFun u),
            TauCeti.Wkp.lowerOrder_mk, TauCeti.Wkp.iteratedGradient_mk,
            TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 2) u,
            norm_compLpL_lie (peelInnerLIE (k + 1))]
          have h1 : ‖prevL (TauCeti.Wkp.lowerOrder (k + 2) u)‖ ^ 2 ≤
              ‖TauCeti.Wkp.lowerOrder (k + 2) u‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hprev_norm _) 2
          linarith
        have hmk : ∀ u : HkSpace (k + 3),
            TauCeti.Wkp.lowerOrder (k + 1) (mkFun u) =
              prevL (TauCeti.Wkp.lowerOrder (k + 2) u) :=
          fun _ ↦ TauCeti.Wkp.lowerOrder_mk _ _ _ _
        let L : HkSpace (k + 3) →L[ℝ] HkSpace (k + 2) :=
          LinearMap.mkContinuous
            { toFun := mkFun
              map_add' := fun u v ↦ by
                apply TauCeti.Wkp.ext_lowerOrder (k + 1)
                rw [← TauCeti.Wkp.lowerOrderL_apply (k + 1) (mkFun u + mkFun v), map_add,
                  TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
                  hmk (u + v), hmk u, hmk v,
                  ← TauCeti.Wkp.lowerOrderL_apply (k + 2) (u + v), map_add, map_add,
                  TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply]
              map_smul' := fun c u ↦ by
                apply TauCeti.Wkp.ext_lowerOrder (k + 1)
                rw [RingHom.id_apply,
                  ← TauCeti.Wkp.lowerOrderL_apply (k + 1) (c • mkFun u), map_smul,
                  TauCeti.Wkp.lowerOrderL_apply, hmk (c • u), hmk u,
                  ← TauCeti.Wkp.lowerOrderL_apply (k + 2) (c • u), map_smul, map_smul,
                  TauCeti.Wkp.lowerOrderL_apply] }
            1 (fun u ↦ by simpa using hnorm u)
        .succ (buildDerivStepData (k + 1)) L hnorm
          (fun _ ↦ TauCeti.Wkp.iteratedGradient_mk _ _ _ _)

/-- Continuous linear weak first-derivative operator `∂_x : H^{k+1}(I) →L[ℝ] H^k(I)`. -/
def derivStepL (k : ℕ) : HkSpace (k + 1) →L[ℝ] HkSpace k := (buildDerivStepData k).map

theorem norm_derivStepL_apply_le (k : ℕ) (u : HkSpace (k + 1)) :
    ‖derivStepL k u‖ ≤ ‖u‖ := by
  unfold derivStepL
  cases buildDerivStepData k with
  | zero _ hn _ => exact hn u
  | succ _ _ hn _ => exact hn u

theorem norm_derivStepL_le (k : ℕ) : ‖derivStepL k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa using norm_derivStepL_apply_le k u

theorem derivStepL_zero_apply (u : HkSpace 1) :
    derivStepL 0 u = TauCeti.W1p.gradient (hkOneToH1L u) := by
  unfold derivStepL
  cases buildDerivStepData 0 with
  | zero _ _ ha => exact ha u

/-- `derivStepL` commutes with `TauCeti.Wkp.lowerOrder` at every Sobolev order. -/
theorem lowerOrder_derivStepL (k : ℕ) (u : HkSpace (k + 2)) :
    TauCeti.Wkp.lowerOrder k (derivStepL (k + 1) u) =
      derivStepL k (TauCeti.Wkp.lowerOrder (k + 1) u) := by
  unfold derivStepL
  rcases k with _ | k
  · dsimp only [buildDerivStepData, DerivStepData.map]
    exact (TauCeti.Wkp.lowerOrder_zero (mu := volume) (Omega := unitIntervalOpen) (p := 2) _).trans
      ((TauCeti.W1p.value_mk _ _ _).trans
        (TauCeti.W1p.gradientL_apply (hkOneToH1L (TauCeti.Wkp.lowerOrder 1 u))).symm)
  · dsimp only [buildDerivStepData]
    rcases h : buildDerivStepData (k + 1) with _ | ⟨_, prevL, hn, hg⟩
    dsimp only [DerivStepData.map]
    exact TauCeti.Wkp.lowerOrder_mk _ _ _ _

theorem value_derivStepL : ∀ (k : ℕ) (u : HkSpace (k + 1)),
    TauCeti.Wkp.value k (derivStepL k u) =
      TauCeti.W1p.gradient (toH1L (k + 1) (Nat.succ_pos k) u)
  | 0, u => by rw [derivStepL_zero_apply, toH1L_one, TauCeti.Wkp.value_zero]
  | k + 1, u => by
      rw [TauCeti.Wkp.value_succ k (derivStepL (k + 1) u), lowerOrder_derivStepL k u,
        value_derivStepL k, toH1L_succ_succ]

theorem norm_iteratedGradient_derivStepL_succ (k : ℕ) (u : HkSpace (k + 2)) :
    ‖TauCeti.Wkp.iteratedGradient k (derivStepL (k + 1) u)‖ =
      ‖TauCeti.Wkp.iteratedGradient (k + 1) u‖ := by
  unfold derivStepL
  rcases h : buildDerivStepData (k + 1) with _ | ⟨_, L, _, hgrad⟩
  change ‖TauCeti.Wkp.iteratedGradient k (L u)‖ = _
  rw [hgrad u, norm_compLpL_lie (peelInnerLIE k)]

/-- Exact norm decomposition `‖u‖² = ‖u‖_{L²}² + ‖∂_x u‖_{H^k}²` on `H^{k+1}(I)`. -/
theorem norm_sq_eq_norm_value_sq_add_norm_derivStepL_sq : ∀ (k : ℕ) (u : HkSpace (k + 1)),
    ‖u‖ ^ 2 = ‖valueHkL (k + 1) u‖ ^ 2 + ‖derivStepL k u‖ ^ 2
  | 0, u => by
      rw [← norm_hkOneToH1L_apply u, valueHkL_apply, ← value_hkOneToH1L u, derivStepL_zero_apply,
        TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (hkOneToH1L u)]
  | k + 1, u => by
      have ih := norm_sq_eq_norm_value_sq_add_norm_derivStepL_sq k
        (TauCeti.Wkp.lowerOrder (k + 1) u)
      rw [valueHkL_apply, TauCeti.Wkp.value_succ, ← valueHkL_apply,
        TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 1) u, ih,
        TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k
          (derivStepL (k + 1) u),
        lowerOrder_derivStepL, norm_iteratedGradient_derivStepL_succ, add_assoc]

/-- At order `2`, `hkOneToH1L ∘ derivStepL 1` coincides with `TauCeti.Wkp.derivW1pL 0 1 2`. -/
theorem derivStepL_one_eq_derivW1pL :
    hkOneToH1L.comp (derivStepL 1) = TauCeti.Wkp.derivW1pL 0 1 2 := by
  apply ContinuousLinearMap.ext fun u ↦ TauCeti.W1p.ext_value ?_
  have h1 : TauCeti.W1p.value (hkOneToH1L (derivStepL 1 u)) =
      TauCeti.W1p.gradient (hkOneToH1L (TauCeti.Wkp.lowerOrder 1 u)) := by
    rw [value_hkOneToH1L, value_derivStepL 1 u, toH1L_succ_succ, toH1L_one]
  change TauCeti.W1p.value (hkOneToH1L (derivStepL 1 u)) = _
  rw [h1, TauCeti.Wkp.value_derivW1pL]
  rfl

/-- `L²(I)`-valued `j`-th weak derivative `u ↦ u^{(j)}` on `H^k(I)` (`j ≤ k`). -/
def iteratedDerivLpL : (j k : ℕ) → j ≤ k → HkSpace k →L[ℝ] L2Space
  | 0, k, _ => valueHkL k
  | j + 1, 0, h => absurd h (Nat.not_succ_le_zero j)
  | j + 1, k + 1, h => (iteratedDerivLpL j k (Nat.le_of_succ_le_succ h)).comp (derivStepL k)

@[simp]
theorem iteratedDerivLpL_zero (k : ℕ) (u : HkSpace k) :
    iteratedDerivLpL 0 k (Nat.zero_le k) u = valueHkL k u := by rfl

theorem iteratedDerivLpL_succ_succ (j k : ℕ) (h : j + 1 ≤ k + 1) (u : HkSpace (k + 1)) :
    iteratedDerivLpL (j + 1) (k + 1) h u =
      iteratedDerivLpL j k (Nat.le_of_succ_le_succ h) (derivStepL k u) := by rfl

theorem norm_iteratedDerivLpL_apply_le : ∀ (j k : ℕ) (h : j ≤ k) (u : HkSpace k),
    ‖iteratedDerivLpL j k h u‖ ≤ ‖u‖
  | 0, k, _, u => by
      rw [iteratedDerivLpL_zero]
      exact norm_valueHkL_apply_le k u
  | j + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero j)
  | j + 1, k + 1, h, u => by
      rw [iteratedDerivLpL_succ_succ]
      exact (norm_iteratedDerivLpL_apply_le j k _ _).trans (norm_derivStepL_apply_le k u)

/-- Exact Hilbert-norm identity `‖u‖_{H^k(I)}² = ∑_{j=0}^k ‖u^{(j)}‖_{L²(I)}²`. -/
theorem norm_hkSpace_sq_eq_sum : ∀ (k : ℕ) (u : HkSpace k),
    ‖u‖ ^ 2 = ∑ j : Fin (k + 1), ‖iteratedDerivLpL j.1 k (Nat.lt_succ_iff.mp j.2) u‖ ^ 2
  | 0, u => by
      rw [Fin.sum_univ_one
        (fun j : Fin 1 ↦ ‖iteratedDerivLpL j.1 0 (Nat.lt_succ_iff.mp j.2) u‖ ^ 2)]
      dsimp only [Fin.val_zero]
      rw [iteratedDerivLpL_zero, valueHkL_apply, TauCeti.Wkp.value_zero]
  | k + 1, u => by
      rw [norm_sq_eq_norm_value_sq_add_norm_derivStepL_sq k u,
        norm_hkSpace_sq_eq_sum k (derivStepL k u),
        Fin.sum_univ_succ
          (f := fun j : Fin (k + 2) ↦
            ‖iteratedDerivLpL j.1 (k + 1) (Nat.lt_succ_iff.mp j.2) u‖ ^ 2)]
      dsimp only [Fin.val_zero, Fin.val_succ]
      rw [iteratedDerivLpL_zero]
      congr 1

/-- `H¹(I)`-valued `j`-th weak derivative `u ↦ u^{(j)} ∈ H¹(I)` for `j < k`. -/
def iteratedH1L : (j k : ℕ) → j < k → HkSpace k →L[ℝ] H1Space
  | 0, k, h => toH1L k h
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | j + 1, k + 1, h => (iteratedH1L j k (Nat.lt_of_succ_lt_succ h)).comp (derivStepL k)

@[simp]
theorem iteratedH1L_zero (k : ℕ) (h : 0 < k) (u : HkSpace k) :
    iteratedH1L 0 k h u = toH1L k h u := by rfl

theorem iteratedH1L_succ_succ (j k : ℕ) (h : j + 1 < k + 1) (u : HkSpace (k + 1)) :
    iteratedH1L (j + 1) (k + 1) h u =
      iteratedH1L j k (Nat.lt_of_succ_lt_succ h) (derivStepL k u) := by rfl

theorem norm_iteratedH1L_apply_le : ∀ (j k : ℕ) (h : j < k) (u : HkSpace k),
    ‖iteratedH1L j k h u‖ ≤ ‖u‖
  | 0, k, h, u => norm_toH1L_apply_le k h u
  | _ + 1, 0, h, _ => absurd h (Nat.not_lt_zero _)
  | j + 1, k + 1, h, u => by
      rw [iteratedH1L_succ_succ]
      exact (norm_iteratedH1L_apply_le j k _ _).trans (norm_derivStepL_apply_le k u)

theorem value_iteratedH1L : ∀ (j k : ℕ) (h : j < k) (u : HkSpace k),
    TauCeti.W1p.value (iteratedH1L j k h u) = iteratedDerivLpL j k h.le u
  | 0, k, h, u => by rw [iteratedH1L_zero, iteratedDerivLpL_zero, valueHkL_apply, value_toH1L]
  | _ + 1, 0, h, _ => absurd h (Nat.not_lt_zero _)
  | j + 1, k + 1, h, u => by
      rw [iteratedH1L_succ_succ, iteratedDerivLpL_succ_succ]
      exact value_iteratedH1L j k (Nat.lt_of_succ_lt_succ h) (derivStepL k u)

theorem gradient_iteratedH1L : ∀ (j k : ℕ) (h : j < k) (u : HkSpace k),
    TauCeti.W1p.gradient (iteratedH1L j k h u) = iteratedDerivLpL (j + 1) k h u
  | 0, 0, h, _ => absurd h (lt_irrefl 0)
  | 0, k + 1, _, u => by
      rw [iteratedH1L_zero, iteratedDerivLpL_succ_succ, iteratedDerivLpL_zero, valueHkL_apply,
        value_derivStepL k u]
  | _ + 1, 0, h, _ => absurd h (Nat.not_lt_zero _)
  | j + 1, k + 1, h, u => by
      rw [iteratedH1L_succ_succ, iteratedDerivLpL_succ_succ]
      exact gradient_iteratedH1L j k (Nat.lt_of_succ_lt_succ h) (derivStepL k u)

/-- Continuous representative `u^{(j)} ∈ C([0, 1], ℝ)` of the `j`-th derivative for `j < k`. -/
def iteratedRepL (j k : ℕ) (h : j < k) : HkSpace k →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one_real).comp (iteratedH1L j k h)

theorem iteratedRepL_def (j k : ℕ) (h : j < k) (u : HkSpace k) :
    iteratedRepL j k h u =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one_real (iteratedH1L j k h u) := by rfl

theorem iteratedDerivLpL_ae_eq_iteratedRepL (j k : ℕ) (h : j < k) (u : HkSpace k) :
    (iteratedDerivLpL j k h.le u : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
      fun t ↦ iteratedRepL j k h u (Set.projIcc 0 1 zero_le_one t) := by
  rw [← value_iteratedH1L j k h u, iteratedRepL_def]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one_real (iteratedH1L j k h u)

/-- Sobolev `L^\infty([0, 1])` bound `|u^{(j)}(x)| ≤ √2 ‖u‖_{H^k(I)}` for `j < k`. -/
theorem abs_iteratedRepL_le (j k : ℕ) (h : j < k) (u : HkSpace k) (x : Set.Icc (0 : ℝ) 1) :
    |iteratedRepL j k h u x| ≤ Real.sqrt 2 * ‖u‖ := by
  have hsob := TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst
    zero_lt_one_real (iteratedH1L j k h u) x
  have hconst : TauCeti.sobolevIntervalConst (1 - 0 : ℝ) = Real.sqrt 2 := by
    rw [TauCeti.sobolevIntervalConst_def]; norm_num
  rw [hconst] at hsob
  exact hsob.trans (mul_le_mul_of_nonneg_left (norm_iteratedH1L_apply_le j k h u)
    (Real.sqrt_nonneg 2))

/-- Endpoint trace functional `u ↦ u^{(j)}(0)` on `H^k(I)` (`j < k`). -/
def traceZeroL (j k : ℕ) (h : j < k) : HkSpace k →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ leftEnd).comp (iteratedRepL j k h)

/-- Endpoint trace functional `u ↦ u^{(j)}(1)` on `H^k(I)` (`j < k`). -/
def traceOneL (j k : ℕ) (h : j < k) : HkSpace k →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ rightEnd).comp (iteratedRepL j k h)

theorem traceZeroL_apply (j k : ℕ) (h : j < k) (u : HkSpace k) :
    traceZeroL j k h u = iteratedRepL j k h u leftEnd := by rfl

theorem traceOneL_apply (j k : ℕ) (h : j < k) (u : HkSpace k) :
    traceOneL j k h u = iteratedRepL j k h u rightEnd := by rfl

theorem abs_traceZeroL_le (j k : ℕ) (h : j < k) (u : HkSpace k) :
    |traceZeroL j k h u| ≤ Real.sqrt 2 * ‖u‖ :=
  abs_iteratedRepL_le j k h u leftEnd

theorem abs_traceOneL_le (j k : ℕ) (h : j < k) (u : HkSpace k) :
    |traceOneL j k h u| ≤ Real.sqrt 2 * ‖u‖ :=
  abs_iteratedRepL_le j k h u rightEnd

theorem traceZeroL_succ_succ (j k : ℕ) (h : j + 1 < k + 1) (u : HkSpace (k + 1)) :
    traceZeroL (j + 1) (k + 1) h u =
      traceZeroL j k (Nat.lt_of_succ_lt_succ h) (derivStepL k u) := by rfl

theorem traceOneL_succ_succ (j k : ℕ) (h : j + 1 < k + 1) (u : HkSpace (k + 1)) :
    traceOneL (j + 1) (k + 1) h u =
      traceOneL j k (Nat.lt_of_succ_lt_succ h) (derivStepL k u) := by rfl

/-- Fundamental theorem of calculus for `u^{(j)}` on `[a, b] ⊆ [0, 1]` (`j < k`). -/
theorem integral_iteratedDerivLpL_eq_iteratedRepL_sub (j k : ℕ) (h : j < k)
    (u : HkSpace k) (a b : Set.Icc (0 : ℝ) 1) :
    ∫ s in (a : ℝ)..(b : ℝ), (iteratedDerivLpL (j + 1) k h u : ℝ → ℝ) s =
      iteratedRepL j k h u b - iteratedRepL j k h u a := by
  rw [← gradient_iteratedH1L j k h u, iteratedRepL_def]
  exact TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one_real
    (iteratedH1L j k h u) a b

/-! ### 3. Embedding smooth functions `C^k(ℝ) → H^k(I)` -/

private theorem exists_hk_of_contDiff (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ k f) :
    ∃ u : HkSpace k, (valueHkL k u : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)] f := by
  obtain ⟨u, hu⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := unitIntervalOpen) (p := 2) k isOpen_univ hf.contDiffOn
    isCompact_Icc Ioo_subset_Icc_self (subset_univ _)
  exact ⟨u, by rwa [valueHkL_apply]⟩

/-- Canonical embedding of a `C^k` function `f : ℝ → ℝ` into `H^k(I)`. -/
def ofContDiffHk (k : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ k f) : HkSpace k :=
  (exists_hk_of_contDiff k hf).choose

theorem valueHkL_ofContDiffHk_ae (k : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ k f) :
    (valueHkL k (ofContDiffHk k f hf) : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)] f :=
  (exists_hk_of_contDiff k hf).choose_spec

theorem derivStepL_ofContDiffHk (k : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ (k + 1 : ℕ) f) :
    derivStepL k (ofContDiffHk (k + 1) f hf) =
      ofContDiffHk k (deriv f)
        ((by exact_mod_cast hf : ContDiff ℝ ((k : ℕ∞ω) + 1) f).deriv') := by
  have hf1 : ContDiff ℝ ((k : ℕ∞ω) + 1) f := by exact_mod_cast hf
  apply valueHkL_injective k
  apply Lp.ext_iff.mpr
  rw [valueHkL_apply, value_derivStepL k (ofContDiffHk (k + 1) f hf)]
  let w : HkSpace 1 := toH1L (k + 1) (Nat.succ_pos k) (ofContDiffHk (k + 1) f hf)
  have hval : (TauCeti.Wkp.value 1 w : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)] f := by
    rw [TauCeti.Wkp.value_one w, value_toH1L, ← valueHkL_apply]
    exact valueHkL_ofContDiffHk_ae (k + 1) f hf
  have hgrad := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 w
    (hf.of_le (by exact_mod_cast Nat.succ_pos k)).contDiffOn hval
  rw [TauCeti.Wkp.iteratedGradient_zero w] at hgrad
  have h2 := valueHkL_ofContDiffHk_ae k (deriv f) hf1.deriv'
  filter_upwards [hgrad, h2] with x hx1 hx2
  change TauCeti.W1p.gradient w x = (valueHkL k (ofContDiffHk k (deriv f) hf1.deriv') : ℝ → ℝ) x
  rw [hx1, hx2, TauCeti.iteratedGradientChain_zero]
  have hdf : fderiv ℝ f x = (ContinuousLinearMap.id ℝ ℝ).smulRight (deriv f x) :=
    ((hf.differentiable (by simp) x).hasDerivAt.hasFDerivAt).fderiv
  apply (InnerProductSpace.toDual ℝ ℝ).injective
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [gradient, LinearIsometryEquiv.apply_symm_apply, hdf]
  simp

theorem iteratedDerivLpL_ofContDiffHk_ae : ∀ (j k : ℕ) (h : j ≤ k) (f : ℝ → ℝ)
    (hf : ContDiff ℝ k f),
    (iteratedDerivLpL j k h (ofContDiffHk k f hf) : ℝ → ℝ) =ᵐ[
        volume.restrict (unitIntervalOpen : Set ℝ)]
      iteratedDeriv j f
  | 0, k, _, f, hf => by
      simpa only [iteratedDerivLpL_zero, iteratedDeriv_zero] using valueHkL_ofContDiffHk_ae k f hf
  | j + 1, 0, h, _, _ => absurd h (Nat.not_succ_le_zero j)
  | j + 1, k + 1, h, f, hf => by
      rw [iteratedDerivLpL_succ_succ, derivStepL_ofContDiffHk]
      filter_upwards [iteratedDerivLpL_ofContDiffHk_ae j k (Nat.le_of_succ_le_succ h)
        (deriv f) ((by exact_mod_cast hf : ContDiff ℝ ((k : ℕ∞ω) + 1) f).deriv')] with x hx
      rw [hx, iteratedDeriv_succ']

/-- For `f ∈ C^k(ℝ)` and `j < k`, the continuous representative `iteratedRepL j k h` agrees with
the classical `j`-th derivative `iteratedDeriv j f` everywhere on `[0, 1]`. -/
theorem iteratedRepL_ofContDiffHk_apply (j k : ℕ) (h : j < k) (f : ℝ → ℝ)
    (hf : ContDiff ℝ k f) (x : Set.Icc (0 : ℝ) 1) :
    iteratedRepL j k h (ofContDiffHk k f hf) x = iteratedDeriv j f x := by
  have hrep_cont : Continuous (iteratedRepL j k h (ofContDiffHk k f hf)) :=
    (iteratedRepL j k h (ofContDiffHk k f hf)).continuous
  have hae := (iteratedDerivLpL_ae_eq_iteratedRepL j k h (ofContDiffHk k f hf)).symm.trans
    (iteratedDerivLpL_ofContDiffHk_ae j k h.le f hf)
  have hEqIoo : EqOn (fun t ↦ iteratedRepL j k h (ofContDiffHk k f hf)
      (Set.projIcc 0 1 zero_le_one t)) (iteratedDeriv j f) (Set.Ioo (0 : ℝ) 1) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo
      (hrep_cont.comp continuous_projIcc).continuousOn
      (hf.continuous_iteratedDeriv j (by exact_mod_cast h.le)).continuousOn
  have hclos := hEqIoo.closure (hrep_cont.comp continuous_projIcc)
    (hf.continuous_iteratedDeriv j (by exact_mod_cast h.le))
  rw [closure_Ioo (zero_ne_one' ℝ)] at hclos
  simpa only [Set.projIcc_of_mem zero_le_one x.2] using hclos x.2

theorem traceZeroL_ofContDiffHk (j k : ℕ) (h : j < k) (f : ℝ → ℝ) (hf : ContDiff ℝ k f) :
    traceZeroL j k h (ofContDiffHk k f hf) = iteratedDeriv j f 0 :=
  iteratedRepL_ofContDiffHk_apply j k h f hf leftEnd

theorem traceOneL_ofContDiffHk (j k : ℕ) (h : j < k) (f : ℝ → ℝ) (hf : ContDiff ℝ k f) :
    traceOneL j k h (ofContDiffHk k f hf) = iteratedDeriv j f 1 :=
  iteratedRepL_ofContDiffHk_apply j k h f hf rightEnd

/-! ### 4. Boundary-adapted Sobolev spaces `H^k_α(I)` and linear Kawahara operator `A` -/

/-- Closed submodule `H^k_α(I) ⊆ H^k(I)` defined by `u^{(5i)}(0) = u^{(5i)}(1) = 0`,
`u^{(5i+1)}(0) = u^{(5i+1)}(1) = 0`, and `u^{(5i+2)}(1) = α u^{(5i+2)}(0)` for all derivative
orders `< k`. -/
def hkAlphaClosedSubmodule (α : ℝ) (k : ℕ) : ClosedSubmodule ℝ (HkSpace k) where
  toSubmodule :=
    { carrier := { u : HkSpace k |
        (∀ (i : ℕ) (h0 : 5 * i < k),
          traceZeroL (5 * i) k h0 u = 0 ∧ traceOneL (5 * i) k h0 u = 0) ∧
        (∀ (i : ℕ) (h1 : 5 * i + 1 < k),
          traceZeroL (5 * i + 1) k h1 u = 0 ∧ traceOneL (5 * i + 1) k h1 u = 0) ∧
        (∀ (i : ℕ) (h2 : 5 * i + 2 < k),
          traceOneL (5 * i + 2) k h2 u = α * traceZeroL (5 * i + 2) k h2 u) }
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦
        ⟨fun i h0 ↦ by simp [map_add, (hu.1 i h0).1, (hu.1 i h0).2, (hv.1 i h0).1, (hv.1 i h0).2],
         fun i h1 ↦ by simp [map_add, (hu.2.1 i h1).1, (hu.2.1 i h1).2, (hv.2.1 i h1).1,
           (hv.2.1 i h1).2],
         fun i h2 ↦ by simp [map_add, hu.2.2 i h2, hv.2.2 i h2, mul_add]⟩
      smul_mem' := fun c {u} hu ↦
        ⟨fun i h0 ↦ by simp [map_smul, (hu.1 i h0).1, (hu.1 i h0).2],
         fun i h1 ↦ by simp [map_smul, (hu.2.1 i h1).1, (hu.2.1 i h1).2],
         fun i h2 ↦ by simp [map_smul, hu.2.2 i h2]; ring⟩ }
  isClosed' := by
    let S₀ : Set (HkSpace k) :=
      ⋂ (i : ℕ) (h0 : 5 * i < k),
        {u | traceZeroL (5 * i) k h0 u = 0} ∩ {u | traceOneL (5 * i) k h0 u = 0}
    let S₁ : Set (HkSpace k) :=
      ⋂ (i : ℕ) (h1 : 5 * i + 1 < k),
        {u | traceZeroL (5 * i + 1) k h1 u = 0} ∩ {u | traceOneL (5 * i + 1) k h1 u = 0}
    let S₂ : Set (HkSpace k) :=
      ⋂ (i : ℕ) (h2 : 5 * i + 2 < k),
        {u | traceOneL (5 * i + 2) k h2 u = α * traceZeroL (5 * i + 2) k h2 u}
    have hEq : { u : HkSpace k |
        (∀ (i : ℕ) (h0 : 5 * i < k),
          traceZeroL (5 * i) k h0 u = 0 ∧ traceOneL (5 * i) k h0 u = 0) ∧
        (∀ (i : ℕ) (h1 : 5 * i + 1 < k),
          traceZeroL (5 * i + 1) k h1 u = 0 ∧ traceOneL (5 * i + 1) k h1 u = 0) ∧
        (∀ (i : ℕ) (h2 : 5 * i + 2 < k),
          traceOneL (5 * i + 2) k h2 u = α * traceZeroL (5 * i + 2) k h2 u) } =
        S₀ ∩ (S₁ ∩ S₂) := by
      ext u; simp [S₀, S₁, S₂]
    change IsClosed _
    rw [hEq]
    refine (isClosed_iInter fun i ↦ isClosed_iInter fun h0 ↦ ?_).inter
      ((isClosed_iInter fun i ↦ isClosed_iInter fun h1 ↦ ?_).inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun h2 ↦ ?_))
    · exact (isClosed_eq (traceZeroL _ k h0).continuous continuous_const).inter
        (isClosed_eq (traceOneL _ k h0).continuous continuous_const)
    · exact (isClosed_eq (traceZeroL _ k h1).continuous continuous_const).inter
        (isClosed_eq (traceOneL _ k h1).continuous continuous_const)
    · exact isClosed_eq (traceOneL _ k h2).continuous
        (continuous_const.mul (traceZeroL _ k h2).continuous)

/-- Submodule `H^k_α(I) ⊆ H^k(I)` inheriting the `H^k(I)` norm. -/
def hkAlphaSubmodule (α : ℝ) (k : ℕ) : Submodule ℝ (HkSpace k) :=
  (hkAlphaClosedSubmodule α k).toSubmodule

/-- Banach/Hilbert space `H^k_α(I)` equipped with the induced `H^k(I)` norm. -/
abbrev HkAlphaSpace (α : ℝ) (k : ℕ) : Type := hkAlphaSubmodule α k

theorem mem_hkAlphaSubmodule_iff {α : ℝ} {k : ℕ} {u : HkSpace k} :
    u ∈ hkAlphaSubmodule α k ↔
      (∀ (i : ℕ) (h0 : 5 * i < k), traceZeroL (5 * i) k h0 u = 0 ∧ traceOneL (5 * i) k h0 u = 0) ∧
      (∀ (i : ℕ) (h1 : 5 * i + 1 < k),
        traceZeroL (5 * i + 1) k h1 u = 0 ∧ traceOneL (5 * i + 1) k h1 u = 0) ∧
      (∀ (i : ℕ) (h2 : 5 * i + 2 < k),
        traceOneL (5 * i + 2) k h2 u = α * traceZeroL (5 * i + 2) k h2 u) := by rfl

theorem mem_hkAlphaSubmodule_zero (α : ℝ) (u : HkSpace 0) : u ∈ hkAlphaSubmodule α 0 := by
  rw [mem_hkAlphaSubmodule_iff]
  exact ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _),
    fun _ h ↦ absurd h (Nat.not_lt_zero _),
    fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

@[simp]
theorem hkAlphaSubmodule_zero (α : ℝ) : hkAlphaSubmodule α 0 = ⊤ :=
  Submodule.eq_top_iff'.mpr (mem_hkAlphaSubmodule_zero α)

theorem mem_hkAlphaSubmodule_one_iff {α : ℝ} {u : HkSpace 1} :
    u ∈ hkAlphaSubmodule α 1 ↔
      traceZeroL 0 1 zero_lt_one u = 0 ∧ traceOneL 0 1 zero_lt_one u = 0 := by
  rw [mem_hkAlphaSubmodule_iff]
  refine ⟨fun h ↦ h.1 0 zero_lt_one,
    fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ by omega, fun i hi ↦ by omega⟩⟩
  have hi0 : i = 0 := by omega
  subst hi0; exact h

theorem mem_hkAlphaSubmodule_two_iff {α : ℝ} {u : HkSpace 2} :
    u ∈ hkAlphaSubmodule α 2 ↔
      traceZeroL 0 2 (by decide) u = 0 ∧ traceOneL 0 2 (by decide) u = 0 ∧
      traceZeroL 1 2 (by decide) u = 0 ∧ traceOneL 1 2 (by decide) u = 0 := by
  rw [mem_hkAlphaSubmodule_iff]
  refine ⟨fun h ↦ ⟨(h.1 0 (by decide)).1, (h.1 0 (by decide)).2,
      (h.2.1 0 (by decide)).1, (h.2.1 0 (by decide)).2⟩,
    fun ⟨h00, h01, h10, h11⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ by omega⟩⟩
  · have hi0 : i = 0 := by omega
    subst hi0; exact ⟨h00, h01⟩
  · have hi0 : i = 0 := by omega
    subst hi0; exact ⟨h10, h11⟩

theorem mem_hkAlphaSubmodule_of_three_le_of_le_five {α : ℝ} {k : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5)
    {u : HkSpace k} :
    u ∈ hkAlphaSubmodule α k ↔
      traceZeroL 0 k (by omega) u = 0 ∧ traceOneL 0 k (by omega) u = 0 ∧
      traceZeroL 1 k (by omega) u = 0 ∧ traceOneL 1 k (by omega) u = 0 ∧
      traceOneL 2 k (by omega) u = α * traceZeroL 2 k (by omega) u := by
  rw [mem_hkAlphaSubmodule_iff]
  refine ⟨fun h ↦ ⟨(h.1 0 (by omega)).1, (h.1 0 (by omega)).2,
      (h.2.1 0 (by omega)).1, (h.2.1 0 (by omega)).2, h.2.2 0 (by omega)⟩,
    fun ⟨h00, h01, h10, h11, h2⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · have hi0 : i = 0 := by omega
    subst hi0; exact ⟨h00, h01⟩
  · have hi0 : i = 0 := by omega
    subst hi0; exact ⟨h10, h11⟩
  · have hi0 : i = 0 := by omega
    subst hi0; exact h2

/-- Embedded test functions `𝓓(I, ℝ)` coincide with `ofContDiffHk k phi`. -/
theorem ofTestFunction_eq_ofContDiffHk (k : ℕ) (phi : 𝓓(unitIntervalOpen, ℝ)) :
    TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k phi =
      ofContDiffHk k (phi : ℝ → ℝ) (phi.contDiff.of_le (by simp)) := by
  apply valueHkL_injective k
  apply Lp.ext_iff.mpr
  rw [valueHkL_apply, TauCeti.Wkp.value_ofTestFunctionₗ]
  have h1 := TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := unitIntervalOpen) 2 phi
  have h2 := valueHkL_ofContDiffHk_ae k (phi : ℝ → ℝ) (phi.contDiff.of_le (by simp))
  exact Filter.EventuallyEq.trans h1 h2.symm

/-- Zero-boundary Sobolev space `W^{k,2}_0(I)` is contained in `H^k_α(I)` for every `α` and `k`. -/
theorem wkp0Submodule_le_hkAlphaSubmodule (α : ℝ) (k : ℕ) :
    (TauCeti.wkp0Submodule volume unitIntervalOpen 2 k).toSubmodule ≤ hkAlphaSubmodule α k := by
  intro u hu
  refine TauCeti.wkp0Submodule_subset_of_isClosed k (hkAlphaClosedSubmodule α k).isClosed
    (fun phi ↦ ?_) hu
  rw [ofTestFunction_eq_ofContDiffHk]
  have hzero : ∀ j < k, iteratedDeriv j (phi : ℝ → ℝ) 0 = 0 ∧
      iteratedDeriv j (phi : ℝ → ℝ) 1 = 0 := by
    intro j _
    have hsub := phi.tsupport_subset
    have h0not : (0 : ℝ) ∉ tsupport (phi : ℝ → ℝ) := fun h0 ↦ (hsub h0).1.ne rfl
    have h1not : (1 : ℝ) ∉ tsupport (phi : ℝ → ℝ) := fun h1 ↦ (hsub h1).2.ne rfl
    have hts : tsupport (iteratedDeriv j (phi : ℝ → ℝ)) ⊆ tsupport (phi : ℝ → ℝ) := by
      clear * -
      induction j with
      | zero => simp
      | succ j ih =>
          rw [iteratedDeriv_succ]
          exact Set.Subset.trans tsupport_deriv_subset ih
    exact ⟨image_eq_zero_of_notMem_tsupport fun h ↦ h0not (hts h),
      image_eq_zero_of_notMem_tsupport fun h ↦ h1not (hts h)⟩
  change ofContDiffHk k (phi : ℝ → ℝ) _ ∈ hkAlphaSubmodule α k
  rw [mem_hkAlphaSubmodule_iff]
  refine ⟨fun i h0 ↦ ?_, fun i h1 ↦ ?_, fun i h2 ↦ ?_⟩
  · rw [traceZeroL_ofContDiffHk, traceOneL_ofContDiffHk]
    exact hzero (5 * i) h0
  · rw [traceZeroL_ofContDiffHk, traceOneL_ofContDiffHk]
    exact hzero (5 * i + 1) h1
  · rw [traceZeroL_ofContDiffHk, traceOneL_ofContDiffHk, (hzero _ h2).1, (hzero _ h2).2, mul_zero]

/-- Continuous linear expression `-u_{xxx} + u_{xxxxx}` on `H^5(I)`. -/
def kawaharaDiffL : HkSpace 5 →L[ℝ] L2Space :=
  -iteratedDerivLpL 3 5 (by decide) + iteratedDerivLpL 5 5 le_rfl

theorem kawaharaDiffL_apply (u : HkSpace 5) :
    kawaharaDiffL u = -iteratedDerivLpL 3 5 (by decide) u + iteratedDerivLpL 5 5 le_rfl u := by
  rfl

/-- Formal adjoint differential expression `v_{xxx} - v_{xxxxx}` on `H^5(I)`. -/
def kawaharaAdjointDiffL : HkSpace 5 →L[ℝ] L2Space :=
  iteratedDerivLpL 3 5 (by decide) - iteratedDerivLpL 5 5 le_rfl

theorem kawaharaAdjointDiffL_apply (v : HkSpace 5) :
    kawaharaAdjointDiffL v =
      iteratedDerivLpL 3 5 (by decide) v - iteratedDerivLpL 5 5 le_rfl v := by rfl

/-- Domain `D(A) ⊆ L²(I)` of the linear Kawahara operator. -/
def kawaharaDomain (α : ℝ) : Submodule ℝ L2Space :=
  (hkAlphaSubmodule α 5).map (valueHkL 5).toLinearMap

theorem mem_kawaharaDomain_iff {α : ℝ} {f : L2Space} :
    f ∈ kawaharaDomain α ↔ ∃ u : HkSpace 5, u ∈ hkAlphaSubmodule α 5 ∧ valueHkL 5 u = f :=
  Submodule.mem_map

private def liftDomainElem {α : ℝ} (f : kawaharaDomain α) : HkSpace 5 :=
  (mem_kawaharaDomain_iff.mp f.2).choose

private theorem value_liftDomainElem {α : ℝ} (f : kawaharaDomain α) :
    valueHkL 5 (liftDomainElem f) = (f : L2Space) :=
  (mem_kawaharaDomain_iff.mp f.2).choose_spec.2

/-- Unbounded linear Kawahara operator `A : D(A) ⊆ L²(I) → L²(I)` defined by
`A u = -u_{xxx} + u_{xxxxx}` on `D(A) = H^5_α(I)`. -/
def kawaharaOp (α : ℝ) : L2Space →ₗ.[ℝ] L2Space where
  domain := kawaharaDomain α
  toFun :=
    { toFun := fun f ↦ kawaharaDiffL (liftDomainElem f)
      map_add' := fun f g ↦ by
        have heq : liftDomainElem (f + g) = liftDomainElem f + liftDomainElem g := by
          apply valueHkL_injective 5
          rw [value_liftDomainElem, map_add, value_liftDomainElem, value_liftDomainElem]
          rfl
        rw [heq, map_add]
      map_smul' := fun c f ↦ by
        have heq : liftDomainElem (c • f) = c • liftDomainElem f := by
          apply valueHkL_injective 5
          rw [value_liftDomainElem, map_smul, value_liftDomainElem]
          rfl
        rw [heq, map_smul]; rfl }

@[simp]
theorem kawaharaOp_domain (α : ℝ) : (kawaharaOp α).domain = kawaharaDomain α := by rfl

theorem valueHkL_mem_kawaharaOp_domain {α : ℝ} {u : HkSpace 5} (hu : u ∈ hkAlphaSubmodule α 5) :
    valueHkL 5 u ∈ (kawaharaOp α).domain := by
  rw [kawaharaOp_domain, mem_kawaharaDomain_iff]
  exact ⟨u, hu, rfl⟩

theorem kawaharaOp_apply_of_mem {α : ℝ} (u : HkSpace 5)
    (hdom : valueHkL 5 u ∈ (kawaharaOp α).domain) :
    kawaharaOp α ⟨valueHkL 5 u, hdom⟩ = kawaharaDiffL u := by
  let f : kawaharaDomain α := ⟨valueHkL 5 u, by rwa [← kawaharaOp_domain]⟩
  change kawaharaDiffL (liftDomainElem f) = kawaharaDiffL u
  congr 1
  exact valueHkL_injective 5 (value_liftDomainElem f)

/-- Submodule `H^5_{*, α}(I) ⊆ H^5(I)` for the adjoint domain `D(A^*)`:
`v(0) = v(1) = v_x(0) = v_x(1) = 0` and `v_{xx}(0) = α v_{xx}(1)`. -/
def kawaharaAdjointSubmodule (α : ℝ) : Submodule ℝ (HkSpace 5) where
  carrier := { v : HkSpace 5 |
    traceZeroL 0 5 (by decide) v = 0 ∧ traceOneL 0 5 (by decide) v = 0 ∧
    traceZeroL 1 5 (by decide) v = 0 ∧ traceOneL 1 5 (by decide) v = 0 ∧
    traceZeroL 2 5 (by decide) v = α * traceOneL 2 5 (by decide) v }
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv ↦ by
    rcases hu with ⟨u0, u1, u2, u3, u4⟩
    rcases hv with ⟨v0, v1, v2, v3, v4⟩
    exact ⟨by simp [map_add, u0, v0], by simp [map_add, u1, v1],
      by simp [map_add, u2, v2], by simp [map_add, u3, v3],
      by simp [map_add, u4, v4, mul_add]⟩
  smul_mem' := fun c {v} hv ↦ by
    rcases hv with ⟨v0, v1, v2, v3, v4⟩
    exact ⟨by simp [map_smul, v0], by simp [map_smul, v1],
      by simp [map_smul, v2], by simp [map_smul, v3],
      by simp [map_smul, v4]; ring⟩

theorem mem_kawaharaAdjointSubmodule_iff {α : ℝ} {v : HkSpace 5} :
    v ∈ kawaharaAdjointSubmodule α ↔
      traceZeroL 0 5 (by decide) v = 0 ∧ traceOneL 0 5 (by decide) v = 0 ∧
      traceZeroL 1 5 (by decide) v = 0 ∧ traceOneL 1 5 (by decide) v = 0 ∧
      traceZeroL 2 5 (by decide) v = α * traceOneL 2 5 (by decide) v := by rfl

/-- Adjoint domain `D(A^*) ⊆ L²(I)` of the linear Kawahara operator. -/
def kawaharaAdjointDomain (α : ℝ) : Submodule ℝ L2Space :=
  (kawaharaAdjointSubmodule α).map (valueHkL 5).toLinearMap

theorem mem_kawaharaAdjointDomain_iff {α : ℝ} {g : L2Space} :
    g ∈ kawaharaAdjointDomain α ↔
      ∃ v : HkSpace 5, v ∈ kawaharaAdjointSubmodule α ∧ valueHkL 5 v = g :=
  Submodule.mem_map

private def liftAdjointDomainElem {α : ℝ} (g : kawaharaAdjointDomain α) : HkSpace 5 :=
  (mem_kawaharaAdjointDomain_iff.mp g.2).choose

private theorem value_liftAdjointDomainElem {α : ℝ} (g : kawaharaAdjointDomain α) :
    valueHkL 5 (liftAdjointDomainElem g) = (g : L2Space) :=
  (mem_kawaharaAdjointDomain_iff.mp g.2).choose_spec.2

/-- Formal Hilbert adjoint `A^* : D(A^*) ⊆ L²(I) → L²(I)` defined by `A^* v = v_{xxx} - v_{xxxxx}`.
-/
def kawaharaAdjointOp (α : ℝ) : L2Space →ₗ.[ℝ] L2Space where
  domain := kawaharaAdjointDomain α
  toFun :=
    { toFun := fun g ↦ kawaharaAdjointDiffL (liftAdjointDomainElem g)
      map_add' := fun f g ↦ by
        have heq : liftAdjointDomainElem (f + g) =
            liftAdjointDomainElem f + liftAdjointDomainElem g := by
          apply valueHkL_injective 5
          rw [value_liftAdjointDomainElem, map_add, value_liftAdjointDomainElem,
            value_liftAdjointDomainElem]
          rfl
        rw [heq, map_add]
      map_smul' := fun c g ↦ by
        have heq : liftAdjointDomainElem (c • g) = c • liftAdjointDomainElem g := by
          apply valueHkL_injective 5
          rw [value_liftAdjointDomainElem, map_smul, value_liftAdjointDomainElem]
          rfl
        rw [heq, map_smul]; rfl }

@[simp]
theorem kawaharaAdjointOp_domain (α : ℝ) :
    (kawaharaAdjointOp α).domain = kawaharaAdjointDomain α := by rfl

theorem valueHkL_mem_kawaharaAdjointOp_domain {α : ℝ} {v : HkSpace 5}
    (hv : v ∈ kawaharaAdjointSubmodule α) :
    valueHkL 5 v ∈ (kawaharaAdjointOp α).domain := by
  rw [kawaharaAdjointOp_domain, mem_kawaharaAdjointDomain_iff]
  exact ⟨v, hv, rfl⟩

theorem kawaharaAdjointOp_apply_of_mem {α : ℝ} (v : HkSpace 5)
    (hdom : valueHkL 5 v ∈ (kawaharaAdjointOp α).domain) :
    kawaharaAdjointOp α ⟨valueHkL 5 v, hdom⟩ = kawaharaAdjointDiffL v := by
  let g : kawaharaAdjointDomain α := ⟨valueHkL 5 v, by rwa [← kawaharaAdjointOp_domain]⟩
  change kawaharaAdjointDiffL (liftAdjointDomainElem g) = kawaharaAdjointDiffL v
  congr 1
  exact valueHkL_injective 5 (value_liftAdjointDomainElem g)

/-- Boundary determinant `Δ(α) = (1 - α)(e - 3)² / (2 e)` governing both the 5th-order Green's
kernel resolvent correction and the stationary Kawahara boundary lift `A_α(x)`. -/
def kawaharaLiftDet (α : ℝ) : ℝ :=
  (2 * Real.cosh 1 - 2 - Real.sinh 1) * (Real.sinh 1 - (1 - α) * (Real.cosh 1 - 1)) -
    (2 * Real.sinh 1 - 1 - Real.cosh 1) * ((Real.cosh 1 - α) - (1 - α) * Real.sinh 1)

theorem kawaharaLiftDet_eq (α : ℝ) :
    kawaharaLiftDet α = (1 - α) * (Real.exp 1 - 3) ^ 2 / (2 * Real.exp 1) := by
  have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hinv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  rw [kawaharaLiftDet, Real.cosh_eq, Real.sinh_eq, hinv]
  field_simp [he]
  ring

theorem kawaharaLiftDet_pos {α : ℝ} (hα : |α| < 1) : 0 < kawaharaLiftDet α := by
  rw [kawaharaLiftDet_eq]
  have h1 : 0 < 1 - α := by linarith [(abs_lt.mp hα).2]
  have he3 : Real.exp 1 - 3 < 0 := by linarith [Real.exp_one_lt_d9]
  have hsq : 0 < (Real.exp 1 - 3) ^ 2 := sq_pos_of_neg he3
  have hexp : 0 < 2 * Real.exp 1 := by positivity
  positivity

theorem kawaharaLiftDet_ne_zero {α : ℝ} (hα : |α| < 1) : kawaharaLiftDet α ≠ 0 :=
  (kawaharaLiftDet_pos hα).ne'

end Papers.arxiv_2205_12200
