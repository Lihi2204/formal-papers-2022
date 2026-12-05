module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Tarek Ahmed Ali,
   "Sampled-Data Observer Design for Linear Kuramoto-Sivashinsky Systems with Non-Local Output",
   arXiv:2212.01752, https://arxiv.org/abs/2212.01752. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.Sobolev.IntervalWirtinger
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Spatial Sobolev Spaces, Weak Derivatives, Boundary Traces, and State Domain `X`

This module formalizes in Lean with standard axioms the spatial function spaces, bounded
one-dimensional weak derivative operators, continuous endpoint representatives and traces, the
fourth-order Kuramoto–Sivashinsky state domain $X \subset H^4((0, 1))$, integration-by-parts
identities, and Dirichlet Wirtinger inequalities for `arXiv:2212.01752v1`.

## Main declarations

* `Papers.«arxiv-2212.01752».unitOpen`, `Papers.«arxiv-2212.01752».L2Unit`,
  `Papers.«arxiv-2212.01752».HkUnit`, `Papers.«arxiv-2212.01752».H4Unit`: canonical spatial open
  interval `(0, 1)` and Lebesgue/Sobolev spaces $L^2((0, 1))$ and $H^k((0, 1))$.
* `Papers.«arxiv-2212.01752».intervalDerivL`, `Papers.«arxiv-2212.01752».valL2`,
  `Papers.«arxiv-2212.01752».deriv1W1p`, `Papers.«arxiv-2212.01752».deriv1L2`,
  `Papers.«arxiv-2212.01752».deriv2W1p`, `Papers.«arxiv-2212.01752».deriv2L2`,
  `Papers.«arxiv-2212.01752».deriv3W1p`, `Papers.«arxiv-2212.01752».deriv3L2`,
  `Papers.«arxiv-2212.01752».deriv4L2`, `Papers.«arxiv-2212.01752».rep0L`,
  `Papers.«arxiv-2212.01752».rep1L`, `Papers.«arxiv-2212.01752».rep2L`,
  `Papers.«arxiv-2212.01752».rep3L`, `Papers.«arxiv-2212.01752».trace1L`,
  `Papers.«arxiv-2212.01752».trace3L`: bounded weak derivative, continuous representative, and
  endpoint trace operators on $H^4((0, 1))$.
* `Papers.«arxiv-2212.01752».ksDomainSubmodule`, `Papers.«arxiv-2212.01752».ksDomainL2`,
  `Papers.«arxiv-2212.01752».ksDomainEquiv`, `Papers.«arxiv-2212.01752».isClosed_ksDomainSubmodule`,
  `Papers.«arxiv-2212.01752».inner_deriv2L2_valL2`,
  `Papers.«arxiv-2212.01752».inner_deriv4L2_valL2`,
  `Papers.«arxiv-2212.01752».norm_deriv1L2_le_inv_pi_mul_norm_deriv2L2`,
  `Papers.«arxiv-2212.01752».norm_deriv3L2_le_inv_pi_mul_norm_deriv4L2`: state domain $X$,
  integration-by-parts identities, and Dirichlet Wirtinger inequalities.

## Source correspondence

In `arxiv_version.tex` (`arXiv:2212.01752v1`):
* Section 3, equation (18) (lines 306–310) and Remark (c) on Theorem 1 (lines 407–409):
  `ksDomainSubmodule`, `ksDomainL2`, `ksDomainEquiv`,
  `norm_deriv1L2_le_inv_pi_mul_norm_deriv2L2`, `norm_deriv1L2_le_pi_sq_mul_norm_deriv2L2`,
  `norm_deriv3L2_le_inv_pi_mul_norm_deriv4L2`, `norm_deriv3L2_le_pi_sq_mul_norm_deriv4L2`.
* Section 5, Proof of Proposition 1 (lines 515–525): `inner_deriv2L2_valL2`, `inner_deriv4L2_valL2`,
  `inner_deriv4L2_valL2_self`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01752

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Real Topology

/-- The canonical spatial open unit interval `(0, 1) ⊆ ℝ`. -/
abbrev unitOpen : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Definitional unfolding of `unitOpen`. -/
theorem unitOpen_def : unitOpen = ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ := by rfl

/-- Underlying set of `unitOpen`. -/
theorem coe_unitOpen : (unitOpen : Set ℝ) = Ioo (0 : ℝ) 1 := by rfl

private instance instIsFiniteMeasureUnitOpen :
    IsFiniteMeasure (volume.restrict (unitOpen : Set ℝ)) :=
  ⟨by simp⟩

/-- The real Hilbert space `L²((0, 1))` of square-integrable functions on `unitOpen`. -/
abbrev L2Unit : Type := Lp ℝ 2 (volume.restrict (unitOpen : Set ℝ))

/-- The `k`-th order real Hilbert–Sobolev space `Hᵏ((0, 1)) = W^{k, 2}((0, 1))`. -/
abbrev HkUnit (k : ℕ) : Type := TauCeti.Wkp volume unitOpen 2 k

/-- The fourth-order real Sobolev space `H⁴((0, 1)) = W^{4, 2}((0, 1))`. -/
abbrev H4Unit : Type := HkUnit 4

private lemma norm_compLp_lie {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ}
    (e : E ≃ₗᵢ[ℝ] F) (f : Lp E 2 μ) :
    ‖e.toLinearIsometry.toContinuousLinearMap.compLp f‖ = ‖f‖ := by
  have hsq : ‖e.toLinearIsometry.toContinuousLinearMap.compLp f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae
      ((e.toLinearIsometry.toContinuousLinearMap.coeFn_compLp f).mono fun x hx ↦ by simp [hx])
  nlinarith [norm_nonneg (e.toLinearIsometry.toContinuousLinearMap.compLp f), norm_nonneg f]

private def iterGradStepLIE (j : ℕ) :
    TauCeti.IteratedGradient ℝ (j + 1) ≃ₗᵢ[ℝ] TauCeti.IteratedGradient ℝ j where
  toFun A := A 1
  invFun v := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by ext; simp
  right_inv v := by change ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 1 = v; simp
  norm_map' A := by
    change ‖A 1‖ = ‖A‖
    refine le_antisymm (by simpa using A.le_opNorm 1)
      (ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _) fun x ↦ ?_)
    rw [show A x = x • A 1 by simpa using A.map_smul x (1 : ℝ), norm_smul, mul_comm]

private def iterGradInnerStepLIE :
    (j : ℕ) → TauCeti.IteratedGradient ℝ (j + 1) ≃ₗᵢ[ℝ] TauCeti.IteratedGradient ℝ j
  | 0 => iterGradStepLIE 0
  | j + 1 =>
    { toFun := fun A ↦ (iterGradInnerStepLIE j).toLinearIsometry.toContinuousLinearMap.comp A
      invFun := fun B ↦ (iterGradInnerStepLIE j).symm.toLinearIsometry.toContinuousLinearMap.comp B
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp
      norm_map' := fun A ↦ le_antisymm
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
          simpa using A.le_opNorm x)
        (ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _) fun x ↦ by
          simpa using ((iterGradInnerStepLIE j).toLinearIsometry.toContinuousLinearMap.comp
            A).le_opNorm x) }

private def intervalDerivSpec :
    (k : ℕ) → (u : HkUnit (k + 1)) →
      { d : HkUnit k //
        TauCeti.Wkp.value k d = TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder k u) ∧
        (match k, d, u with
        | 0, _, _ => True
        | m + 1, d, u =>
            TauCeti.Wkp.iteratedGradient m d =
              (iterGradInnerStepLIE m).toLinearIsometry.toContinuousLinearMap.compLp
                (TauCeti.Wkp.iteratedGradient (m + 1) u)) }
  | 0, u => ⟨TauCeti.Wkp.iteratedGradient 0 u, ⟨by
      rw [TauCeti.Wkp.value_zero, TauCeti.Wkp.firstOrder_zero, TauCeti.Wkp.iteratedGradient_zero],
      trivial⟩⟩
  | 1, u =>
    let L := (iterGradInnerStepLIE 0).toLinearIsometry.toContinuousLinearMap
    let D := L.compLp (TauCeti.Wkp.iteratedGradient 1 u)
    have hD : TauCeti.HasWeakFDerivOn volume unitOpen
        (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u))
        (fun x ↦ innerSL ℝ (D x)) :=
      (TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u).congr_ae_deriv
        ((L.coeFn_compLp (TauCeti.Wkp.iteratedGradient 1 u)).mono fun x hx ↦ by
          ext; have hLx : D x = (TauCeti.Wkp.iteratedGradient 1 u x) 1 := hx; simp [hLx])
    let d : HkUnit 1 :=
      TauCeti.W1p.mk (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)) D hD
    ⟨d, ⟨by rw [TauCeti.Wkp.value_one, TauCeti.W1p.value_mk, TauCeti.Wkp.firstOrder_one,
      TauCeti.Wkp.iteratedGradient_zero],
      by change TauCeti.Wkp.iteratedGradient 0 d = D
         rw [TauCeti.Wkp.iteratedGradient_zero, TauCeti.W1p.gradient_mk]⟩⟩
  | k + 2, u =>
    let prev := intervalDerivSpec (k + 1) (TauCeti.Wkp.lowerOrder (k + 2) u)
    let Lk := (iterGradInnerStepLIE k).toLinearIsometry.toContinuousLinearMap
    let L := (iterGradInnerStepLIE (k + 1)).toLinearIsometry.toContinuousLinearMap
    let D := L.compLp (TauCeti.Wkp.iteratedGradient (k + 2) u)
    have hD : TauCeti.HasWeakFDerivOn volume unitOpen
        (TauCeti.Wkp.iteratedGradient k prev.1) D := by
      have hprev : TauCeti.Wkp.iteratedGradient k prev.1 =
          Lk.compLp (TauCeti.Wkp.iteratedGradient (k + 1) (TauCeti.Wkp.lowerOrder (k + 2) u)) :=
        prev.2.2
      rw [hprev]
      refine (((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) u).clm_comp Lk).congr_ae
        (EventuallyEq.symm
          (Lk.coeFn_compLp (TauCeti.Wkp.iteratedGradient (k + 1)
            (TauCeti.Wkp.lowerOrder (k + 2) u))))
        ).congr_ae_deriv ((L.coeFn_compLp _).mono fun x hx ↦ by rw [hx]; rfl)
    ⟨TauCeti.Wkp.mk k prev.1 D hD, ⟨by
      rw [TauCeti.Wkp.value_mk, prev.2.1, ← TauCeti.Wkp.firstOrder_succ],
      TauCeti.Wkp.iteratedGradient_mk k prev.1 D hD⟩⟩

private def intervalDerivAux (k : ℕ) (u : HkUnit (k + 1)) : HkUnit k := (intervalDerivSpec k u).1

private lemma value_intervalDerivAux (k : ℕ) (u : HkUnit (k + 1)) :
    TauCeti.Wkp.value k (intervalDerivAux k u) =
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder k u) := (intervalDerivSpec k u).2.1

private lemma iteratedGradient_intervalDerivAux (k : ℕ) (u : HkUnit (k + 2)) :
    TauCeti.Wkp.iteratedGradient k (intervalDerivAux (k + 1) u) =
      (iterGradInnerStepLIE k).toLinearIsometry.toContinuousLinearMap.compLp
        (TauCeti.Wkp.iteratedGradient (k + 1) u) := (intervalDerivSpec (k + 1) u).2.2

private lemma hasWeakLineDerivOn_intervalDerivAux (k : ℕ) (u : HkUnit (k + 1)) :
    TauCeti.HasWeakLineDerivOn volume unitOpen (TauCeti.Wkp.value (k + 1) u)
      (TauCeti.Wkp.value k (intervalDerivAux k u)) (1 : ℝ) := by
  rw [value_intervalDerivAux, ← TauCeti.Wkp.value_firstOrder k u]
  simpa using (TauCeti.W1p.hasWeakFDerivOn (TauCeti.Wkp.firstOrder k u)).hasWeakLineDerivOn (1 : ℝ)

private lemma lowerOrder_intervalDerivAux (k : ℕ) (u : HkUnit (k + 2)) :
    TauCeti.Wkp.lowerOrder k (intervalDerivAux (k + 1) u) =
      intervalDerivAux k (TauCeti.Wkp.lowerOrder (k + 1) u) :=
  TauCeti.Wkp.ext k (by
    rw [← TauCeti.Wkp.value_succ, value_intervalDerivAux, value_intervalDerivAux,
      TauCeti.Wkp.firstOrder_succ])

private lemma norm_intervalDerivAux_le :
    ∀ (k : ℕ) (u : HkUnit (k + 1)), ‖intervalDerivAux k u‖ ≤ ‖u‖
  | 0, u => by
      simpa [intervalDerivAux, intervalDerivSpec] using TauCeti.Wkp.norm_iteratedGradient_le 0 u
  | k + 1, u => by
      have hsq : ‖intervalDerivAux (k + 1) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k
            (intervalDerivAux (k + 1) u),
          lowerOrder_intervalDerivAux, iteratedGradient_intervalDerivAux,
          norm_compLp_lie (iterGradInnerStepLIE k),
          TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 1) u]
        nlinarith [norm_intervalDerivAux_le k (TauCeti.Wkp.lowerOrder (k + 1) u),
          norm_nonneg (intervalDerivAux k (TauCeti.Wkp.lowerOrder (k + 1) u)),
          norm_nonneg (TauCeti.Wkp.lowerOrder (k + 1) u)]
      nlinarith [norm_nonneg (intervalDerivAux (k + 1) u), norm_nonneg u]

private def intervalDerivLinear (k : ℕ) : HkUnit (k + 1) →ₗ[ℝ] HkUnit k where
  toFun := intervalDerivAux k
  map_add' u v := by
    apply TauCeti.Wkp.ext k
    have h1 := hasWeakLineDerivOn_intervalDerivAux k (u + v)
    have h2 := (hasWeakLineDerivOn_intervalDerivAux k u).add
      (hasWeakLineDerivOn_intervalDerivAux k v)
    rw [TauCeti.Wkp.value_add] at h1 ⊢
    exact Lp.ext (((h1.congr_ae (Lp.coeFn_add (TauCeti.Wkp.value (k + 1) u)
      (TauCeti.Wkp.value (k + 1) v))).ae_eq h2).trans
      (Lp.coeFn_add (TauCeti.Wkp.value k (intervalDerivAux k u))
        (TauCeti.Wkp.value k (intervalDerivAux k v))).symm)
  map_smul' c u := by
    apply TauCeti.Wkp.ext k
    have h1 := hasWeakLineDerivOn_intervalDerivAux k (c • u)
    have h2 := (hasWeakLineDerivOn_intervalDerivAux k u).const_smul c
    rw [TauCeti.Wkp.value_smul] at h1
    rw [RingHom.id_apply, TauCeti.Wkp.value_smul]
    exact Lp.ext (((h1.congr_ae (Lp.coeFn_smul c (TauCeti.Wkp.value (k + 1) u))).ae_eq h2).trans
      (Lp.coeFn_smul c (TauCeti.Wkp.value k (intervalDerivAux k u))).symm)

/-- The one-dimensional weak spatial derivative `∂_x : H^{k + 1}((0, 1)) →L[ℝ] H^k((0, 1))`. -/
def intervalDerivL (k : ℕ) : HkUnit (k + 1) →L[ℝ] HkUnit k :=
  (intervalDerivLinear k).mkContinuous 1 fun u ↦ by
    simpa [intervalDerivLinear] using norm_intervalDerivAux_le k u

/-- Weak-derivative characterization of `intervalDerivL` on `(0, 1)`. -/
theorem hasWeakLineDerivOn_intervalDerivL (k : ℕ) (u : HkUnit (k + 1)) :
    TauCeti.HasWeakLineDerivOn volume unitOpen (TauCeti.Wkp.value (k + 1) u)
      (TauCeti.Wkp.value k (intervalDerivL k u)) (1 : ℝ) :=
  hasWeakLineDerivOn_intervalDerivAux k u

/-- The operator norm of `intervalDerivL k` is at most `1`. -/
theorem opNorm_intervalDerivL_le (k : ℕ) : ‖intervalDerivL k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `intervalDerivL k` is a contraction in the canonical Sobolev graph norm. -/
theorem norm_intervalDerivL_le (k : ℕ) (u : HkUnit (k + 1)) : ‖intervalDerivL k u‖ ≤ ‖u‖ :=
  norm_intervalDerivAux_le k u

/-- Taking `TauCeti.Wkp.value` after `intervalDerivL` extracts the first-order weak gradient. -/
theorem value_intervalDerivL (k : ℕ) (u : HkUnit (k + 1)) :
    TauCeti.Wkp.value k (intervalDerivL k u) =
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder k u) := value_intervalDerivAux k u

/-- `intervalDerivL` commutes with forgetting the highest weak derivative. -/
theorem lowerOrder_intervalDerivL (k : ℕ) (u : HkUnit (k + 2)) :
    TauCeti.Wkp.lowerOrder k (intervalDerivL (k + 1) u) =
      intervalDerivL k (TauCeti.Wkp.lowerOrder (k + 1) u) := lowerOrder_intervalDerivAux k u

/-- Uniqueness of `intervalDerivL k u` from the scalar weak-derivative relation on `(0, 1)`. -/
theorem intervalDerivL_eq_of_hasWeakLineDerivOn (k : ℕ) (u : HkUnit (k + 1)) (d : HkUnit k)
    (hd : TauCeti.HasWeakLineDerivOn volume unitOpen
      (TauCeti.Wkp.value (k + 1) u) (TauCeti.Wkp.value k d) 1) :
    intervalDerivL k u = d :=
  TauCeti.Wkp.ext k (Lp.ext ((hasWeakLineDerivOn_intervalDerivL k u).ae_eq hd))

private def intervalIterDeriv : (j k : ℕ) → j ≤ k → HkUnit k →L[ℝ] L2Unit
  | 0, k, _ => TauCeti.Wkp.valueL k
  | j + 1, k + 1, hjk =>
      (intervalIterDeriv j k (Nat.le_of_succ_le_succ hjk)).comp (intervalDerivL k)

private lemma intervalIterDeriv_zero (k : ℕ) (h0 : 0 ≤ k) :
    intervalIterDeriv 0 k h0 = TauCeti.Wkp.valueL k := by simp [intervalIterDeriv]

private lemma intervalIterDeriv_succ_apply (j k : ℕ) (hjk : j + 1 ≤ k + 1) (u : HkUnit (k + 1)) :
    intervalIterDeriv (j + 1) (k + 1) hjk u =
      intervalIterDeriv j k (Nat.le_of_succ_le_succ hjk) (intervalDerivL k u) := by
  simp [intervalIterDeriv]

private lemma intervalIterDeriv_lowerOrder :
    ∀ (j k : ℕ) (hjk : j ≤ k) (u : HkUnit (k + 1)),
      intervalIterDeriv j k hjk (TauCeti.Wkp.lowerOrder k u) =
        intervalIterDeriv j (k + 1) (Nat.le_succ_of_le hjk) u
  | 0, k, _, u => by
      simp only [intervalIterDeriv_zero, TauCeti.Wkp.valueL_apply]
      rw [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_succ k u]
  | j + 1, k + 1, hjk, u => by
      rw [intervalIterDeriv_succ_apply, intervalIterDeriv_succ_apply, ← lowerOrder_intervalDerivL]
      exact intervalIterDeriv_lowerOrder j k (Nat.le_of_succ_le_succ hjk)
        (intervalDerivL (k + 1) u)

private lemma norm_intervalIterDeriv_self_eq :
    ∀ (k : ℕ) (u : HkUnit (k + 1)),
      ‖intervalIterDeriv (k + 1) (k + 1) le_rfl u‖ = ‖TauCeti.Wkp.iteratedGradient k u‖
  | 0, u => by
      rw [intervalIterDeriv_succ_apply, intervalIterDeriv_zero, TauCeti.Wkp.valueL_apply,
        value_intervalDerivL, TauCeti.Wkp.firstOrder_zero, TauCeti.Wkp.iteratedGradient_zero]
  | k + 1, u => by
      rw [intervalIterDeriv_succ_apply,
        norm_intervalIterDeriv_self_eq k (intervalDerivL (k + 1) u),
        show TauCeti.Wkp.iteratedGradient k (intervalDerivL (k + 1) u) =
          (iterGradInnerStepLIE k).toLinearIsometry.toContinuousLinearMap.compLp
            (TauCeti.Wkp.iteratedGradient (k + 1) u) from iteratedGradient_intervalDerivAux k u,
        norm_compLp_lie (iterGradInnerStepLIE k)]

private lemma norm_sq_hkUnit_eq_sum :
    ∀ (k : ℕ) (u : HkUnit k),
      ‖u‖ ^ 2 = ∑ j : Fin (k + 1), ‖intervalIterDeriv j.1 k (Nat.lt_succ_iff.mp j.2) u‖ ^ 2
  | 0, u => by
      rw [Fin.sum_univ_one]
      change ‖u‖ ^ 2 = ‖intervalIterDeriv 0 0 le_rfl u‖ ^ 2
      rw [intervalIterDeriv_zero, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_zero]
  | k + 1, u => by
      rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u,
        norm_sq_hkUnit_eq_sum k (TauCeti.Wkp.lowerOrder k u),
        ← norm_intervalIterDeriv_self_eq k u]
      symm
      rw [Fin.sum_univ_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖intervalIterDeriv j.1 (k + 1) (Nat.le_succ_of_le (Nat.lt_succ_iff.mp j.2)) u‖ ^ 2 = _
      rw [intervalIterDeriv_lowerOrder]

/-- Canonical `L²((0, 1))` value projection on `H⁴((0, 1))`. -/
def valL2 : H4Unit →L[ℝ] L2Unit := TauCeti.Wkp.valueL 4

/-- Definitional unfolding of `valL2`. -/
theorem valL2_def : valL2 = TauCeti.Wkp.valueL 4 := by rfl

/-- Evaluation of `valL2` via `TauCeti.Wkp.value`. -/
theorem valL2_apply (u : H4Unit) : valL2 u = TauCeti.Wkp.value 4 u := by
  rw [valL2_def, TauCeti.Wkp.valueL_apply]

/-- Two elements of `H⁴((0, 1))` with the same `L²((0, 1))` value coincide. -/
theorem valL2_injective : Function.Injective valL2 := fun _ _ h ↦ by
  rw [valL2_apply, valL2_apply] at h; exact TauCeti.Wkp.ext 4 h

/-- First spatial weak derivative as a continuous linear map `H⁴((0, 1)) →L[ℝ] H¹((0, 1))`. -/
def deriv1W1p : H4Unit →L[ℝ] TauCeti.W1p volume unitOpen 2 :=
  (TauCeti.Wkp.firstOrderL 2).comp (intervalDerivL 3)

/-- Definitional unfolding of `deriv1W1p`. -/
theorem deriv1W1p_def : deriv1W1p = (TauCeti.Wkp.firstOrderL 2).comp (intervalDerivL 3) := by rfl

/-- First spatial weak derivative as a continuous linear map `H⁴((0, 1)) →L[ℝ] L²((0, 1))`. -/
def deriv1L2 : H4Unit →L[ℝ] L2Unit := (TauCeti.Wkp.valueL 3).comp (intervalDerivL 3)

/-- Definitional unfolding of `deriv1L2`. -/
theorem deriv1L2_def : deriv1L2 = (TauCeti.Wkp.valueL 3).comp (intervalDerivL 3) := by rfl

/-- Second spatial weak derivative as a continuous linear map `H⁴((0, 1)) →L[ℝ] H¹((0, 1))`. -/
def deriv2W1p : H4Unit →L[ℝ] TauCeti.W1p volume unitOpen 2 :=
  (TauCeti.Wkp.firstOrderL 1).comp ((intervalDerivL 2).comp (intervalDerivL 3))

/-- Definitional unfolding of `deriv2W1p`. -/
theorem deriv2W1p_def :
    deriv2W1p = (TauCeti.Wkp.firstOrderL 1).comp ((intervalDerivL 2).comp (intervalDerivL 3)) := by
  rfl

/-- Second spatial weak derivative as a continuous linear map `H⁴((0, 1)) →L[ℝ] L²((0, 1))`. -/
def deriv2L2 : H4Unit →L[ℝ] L2Unit :=
  (TauCeti.Wkp.valueL 2).comp ((intervalDerivL 2).comp (intervalDerivL 3))

/-- Definitional unfolding of `deriv2L2`. -/
theorem deriv2L2_def :
    deriv2L2 = (TauCeti.Wkp.valueL 2).comp ((intervalDerivL 2).comp (intervalDerivL 3)) := by rfl

/-- Third spatial weak derivative as a continuous linear map `H⁴((0, 1)) →L[ℝ] H¹((0, 1))`. -/
def deriv3W1p : H4Unit →L[ℝ] TauCeti.W1p volume unitOpen 2 :=
  (TauCeti.Wkp.firstOrderL 0).comp
    ((intervalDerivL 1).comp ((intervalDerivL 2).comp (intervalDerivL 3)))

/-- Definitional unfolding of `deriv3W1p`. -/
theorem deriv3W1p_def :
    deriv3W1p = (TauCeti.Wkp.firstOrderL 0).comp
      ((intervalDerivL 1).comp ((intervalDerivL 2).comp (intervalDerivL 3))) := by rfl

/-- Third spatial weak derivative as a continuous linear map `H⁴((0, 1)) →L[ℝ] L²((0, 1))`. -/
def deriv3L2 : H4Unit →L[ℝ] L2Unit :=
  (TauCeti.Wkp.valueL 1).comp
    ((intervalDerivL 1).comp ((intervalDerivL 2).comp (intervalDerivL 3)))

/-- Definitional unfolding of `deriv3L2`. -/
theorem deriv3L2_def :
    deriv3L2 = (TauCeti.Wkp.valueL 1).comp
      ((intervalDerivL 1).comp ((intervalDerivL 2).comp (intervalDerivL 3))) := by rfl

/-- Fourth spatial weak derivative as a continuous linear map `H⁴((0, 1)) →L[ℝ] L²((0, 1))`. -/
def deriv4L2 : H4Unit →L[ℝ] L2Unit :=
  (TauCeti.Wkp.valueL 0).comp
    ((intervalDerivL 0).comp
      ((intervalDerivL 1).comp ((intervalDerivL 2).comp (intervalDerivL 3))))

/-- Definitional unfolding of `deriv4L2`. -/
theorem deriv4L2_def :
    deriv4L2 = (TauCeti.Wkp.valueL 0).comp
      ((intervalDerivL 0).comp
        ((intervalDerivL 1).comp ((intervalDerivL 2).comp (intervalDerivL 3)))) := by rfl

/-- Exact squared graph-norm decomposition on `H⁴((0, 1))`. -/
theorem norm_sq_h4Unit_eq (u : H4Unit) :
    ‖u‖ ^ 2 = ‖valL2 u‖ ^ 2 + ‖deriv1L2 u‖ ^ 2 + ‖deriv2L2 u‖ ^ 2 +
      ‖deriv3L2 u‖ ^ 2 + ‖deriv4L2 u‖ ^ 2 := by
  simpa [Fin.sum_univ_five, intervalIterDeriv, valL2_def, deriv1L2_def, deriv2L2_def,
    deriv3L2_def, deriv4L2_def] using norm_sq_hkUnit_eq_sum 4 u

/-- `W1p.value` of the first-order part of `u ∈ H⁴((0, 1))` equals `valL2 u`. -/
theorem value_firstOrder3_eq_valL2 (u : H4Unit) :
    TauCeti.W1p.value (TauCeti.Wkp.firstOrderL 3 u) = valL2 u := by
  rw [TauCeti.Wkp.firstOrderL_apply, valL2_apply, TauCeti.Wkp.value_firstOrder]

/-- `W1p.gradient` of the first-order part of `u ∈ H⁴((0, 1))` equals `deriv1L2 u`. -/
theorem gradient_firstOrder3_eq_deriv1L2 (u : H4Unit) :
    TauCeti.W1p.gradient (TauCeti.Wkp.firstOrderL 3 u) = deriv1L2 u := by
  rw [TauCeti.Wkp.firstOrderL_apply, deriv1L2_def, ContinuousLinearMap.comp_apply,
    TauCeti.Wkp.valueL_apply, value_intervalDerivL]

/-- `W1p.value` of `deriv1W1p u` equals `deriv1L2 u`. -/
@[grind =]
theorem value_deriv1W1p (u : H4Unit) : TauCeti.W1p.value (deriv1W1p u) = deriv1L2 u := by
  rw [deriv1W1p_def, deriv1L2_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_firstOrder]

/-- `W1p.gradient` of `deriv1W1p u` equals `deriv2L2 u`. -/
@[grind =]
theorem gradient_deriv1W1p (u : H4Unit) : TauCeti.W1p.gradient (deriv1W1p u) = deriv2L2 u := by
  rw [deriv1W1p_def, deriv2L2_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.valueL_apply,
    value_intervalDerivL]

/-- `W1p.value` of `deriv2W1p u` equals `deriv2L2 u`. -/
@[grind =]
theorem value_deriv2W1p (u : H4Unit) : TauCeti.W1p.value (deriv2W1p u) = deriv2L2 u := by
  rw [deriv2W1p_def, deriv2L2_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    TauCeti.Wkp.firstOrderL_apply]
  have h := TauCeti.Wkp.value_firstOrder 1 ((intervalDerivL 2) ((intervalDerivL 3) u))
  rw [← TauCeti.Wkp.valueL_apply] at h
  exact h

/-- `W1p.gradient` of `deriv2W1p u` equals `deriv3L2 u`. -/
@[grind =]
theorem gradient_deriv2W1p (u : H4Unit) : TauCeti.W1p.gradient (deriv2W1p u) = deriv3L2 u := by
  rw [deriv2W1p_def, deriv3L2_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.valueL_apply]
  exact (value_intervalDerivL 1 ((intervalDerivL 2) ((intervalDerivL 3) u))).symm

/-- `W1p.value` of `deriv3W1p u` equals `deriv3L2 u`. -/
@[grind =]
theorem value_deriv3W1p (u : H4Unit) : TauCeti.W1p.value (deriv3W1p u) = deriv3L2 u := by
  rw [deriv3W1p_def, deriv3L2_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    TauCeti.Wkp.firstOrderL_apply]
  have h := TauCeti.Wkp.value_firstOrder 0
    ((intervalDerivL 1) ((intervalDerivL 2) ((intervalDerivL 3) u)))
  rw [← TauCeti.Wkp.valueL_apply] at h
  exact h

/-- `W1p.gradient` of `deriv3W1p u` equals `deriv4L2 u`. -/
@[grind =]
theorem gradient_deriv3W1p (u : H4Unit) : TauCeti.W1p.gradient (deriv3W1p u) = deriv4L2 u := by
  rw [deriv3W1p_def, deriv4L2_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, TauCeti.Wkp.firstOrderL_apply,
    TauCeti.Wkp.valueL_apply]
  exact (value_intervalDerivL 0
    ((intervalDerivL 1) ((intervalDerivL 2) ((intervalDerivL 3) u)))).symm

/-- Continuous representative on `[0, 1]` of `u ∈ H⁴((0, 1))`. -/
def rep0L : H4Unit →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL zero_lt_one).comp (TauCeti.Wkp.firstOrderL 3)

/-- Evaluation of `rep0L` as `TauCeti.W1p.intervalRepresentativeL zero_lt_one` of the first-order
part. -/
theorem rep0L_apply (u : H4Unit) :
    rep0L u = TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrderL 3 u) := by
  rfl

/-- Continuous representative on `[0, 1]` of the first spatial derivative `u_x` of `u ∈ H⁴((0, 1))`.
-/
def rep1L : H4Unit →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL zero_lt_one).comp deriv1W1p

/-- Definitional unfolding of `rep1L`. -/
theorem rep1L_def :
    rep1L = (TauCeti.W1p.intervalRepresentativeL zero_lt_one).comp deriv1W1p := by rfl

/-- Evaluation of `rep1L u` as `TauCeti.W1p.intervalRepresentativeL zero_lt_one (deriv1W1p u)`. -/
theorem rep1L_apply (u : H4Unit) :
    rep1L u = TauCeti.W1p.intervalRepresentativeL zero_lt_one (deriv1W1p u) := by
  change ((TauCeti.W1p.intervalRepresentativeL zero_lt_one).comp deriv1W1p) u = _
  rfl

/-- Continuous representative on `[0, 1]` of the second spatial derivative `u_{xx}` of
`u ∈ H⁴((0, 1))`. -/
def rep2L : H4Unit →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL zero_lt_one).comp deriv2W1p

/-- Definitional unfolding of `rep2L`. -/
theorem rep2L_def :
    rep2L = (TauCeti.W1p.intervalRepresentativeL zero_lt_one).comp deriv2W1p := by rfl

/-- Continuous representative on `[0, 1]` of the third spatial derivative `u_{xxx}` of
`u ∈ H⁴((0, 1))`. -/
def rep3L : H4Unit →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL zero_lt_one).comp deriv3W1p

/-- Definitional unfolding of `rep3L`. -/
theorem rep3L_def :
    rep3L = (TauCeti.W1p.intervalRepresentativeL zero_lt_one).comp deriv3W1p := by rfl

/-- Evaluation of `rep3L u` as `TauCeti.W1p.intervalRepresentativeL zero_lt_one (deriv3W1p u)`. -/
theorem rep3L_apply (u : H4Unit) :
    rep3L u = TauCeti.W1p.intervalRepresentativeL zero_lt_one (deriv3W1p u) := by
  change ((TauCeti.W1p.intervalRepresentativeL zero_lt_one).comp deriv3W1p) u = _
  rfl

/-- Endpoint trace `(u_x(0), u_x(1))` of the first spatial derivative on `H⁴((0, 1))`. -/
def trace1L : H4Unit →L[ℝ] ℝ × ℝ := (TauCeti.W1p.intervalTraceL zero_lt_one).comp deriv1W1p

/-- Definitional unfolding of `trace1L`. -/
theorem trace1L_def : trace1L = (TauCeti.W1p.intervalTraceL zero_lt_one).comp deriv1W1p := by rfl

/-- Endpoint evaluation of `trace1L` via `rep1L`. -/
theorem trace1L_apply (u : H4Unit) :
    trace1L u =
      (rep1L u ⟨0, left_mem_Icc.2 zero_le_one⟩, rep1L u ⟨1, right_mem_Icc.2 zero_le_one⟩) :=
  TauCeti.W1p.intervalTraceL_apply zero_lt_one (deriv1W1p u)

/-- Endpoint trace `(u_{xxx}(0), u_{xxx}(1))` of the third spatial derivative on `H⁴((0, 1))`. -/
def trace3L : H4Unit →L[ℝ] ℝ × ℝ := (TauCeti.W1p.intervalTraceL zero_lt_one).comp deriv3W1p

/-- Definitional unfolding of `trace3L`. -/
theorem trace3L_def : trace3L = (TauCeti.W1p.intervalTraceL zero_lt_one).comp deriv3W1p := by rfl

/-- Endpoint evaluation of `trace3L` via `rep3L`. -/
theorem trace3L_apply (u : H4Unit) :
    trace3L u =
      (rep3L u ⟨0, left_mem_Icc.2 zero_le_one⟩, rep3L u ⟨1, right_mem_Icc.2 zero_le_one⟩) :=
  TauCeti.W1p.intervalTraceL_apply zero_lt_one (deriv3W1p u)

/-- The fourth-order Kuramoto–Sivashinsky state domain submodule
`X = {u ∈ H⁴((0, 1)) : u'(0) = u'(1) = u'''(0) = u'''(1) = 0}`. -/
def ksDomainSubmodule : Submodule ℝ H4Unit :=
  LinearMap.ker trace1L.toLinearMap ⊓ LinearMap.ker trace3L.toLinearMap

/-- Definitional unfolding of `ksDomainSubmodule`. -/
theorem ksDomainSubmodule_def :
    ksDomainSubmodule = LinearMap.ker trace1L.toLinearMap ⊓ LinearMap.ker trace3L.toLinearMap := by
  rfl

/-- Membership characterization for `ksDomainSubmodule`. -/
@[grind =]
theorem mem_ksDomainSubmodule_iff {u : H4Unit} :
    u ∈ ksDomainSubmodule ↔ trace1L u = 0 ∧ trace3L u = 0 := Submodule.mem_inf

/-- The state domain `ksDomainSubmodule` is a closed subspace of `H⁴((0, 1))`. -/
theorem isClosed_ksDomainSubmodule : IsClosed (ksDomainSubmodule : Set H4Unit) :=
  (trace1L.isClosed_ker).inter (trace3L.isClosed_ker)

/-- The image of `ksDomainSubmodule` in `L²((0, 1))` under `valL2`. -/
def ksDomainL2 : Submodule ℝ L2Unit := ksDomainSubmodule.map valL2.toLinearMap

/-- Definitional unfolding of `ksDomainL2`. -/
theorem ksDomainL2_def : ksDomainL2 = ksDomainSubmodule.map valL2.toLinearMap := by rfl

/-- Membership characterization for `ksDomainL2`. -/
@[simp, grind =]
theorem mem_ksDomainL2_iff {w : L2Unit} :
    w ∈ ksDomainL2 ↔ ∃ u ∈ ksDomainSubmodule, valL2 u = w := Submodule.mem_map

/-- Canonical linear equivalence between `ksDomainSubmodule` in `H⁴((0, 1))` and its `L²((0, 1))`
image `ksDomainL2`. -/
def ksDomainEquiv : ksDomainSubmodule ≃ₗ[ℝ] ksDomainL2 :=
  (LinearEquiv.ofInjective (valL2.toLinearMap.domRestrict ksDomainSubmodule)
    fun _ _ h ↦ Subtype.ext (valL2_injective h)).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict ksDomainSubmodule valL2.toLinearMap))

/-- Forward action of `ksDomainEquiv` agrees with `valL2`. -/
@[grind =]
theorem coe_ksDomainEquiv_apply (u : ksDomainSubmodule) :
    (ksDomainEquiv u : L2Unit) = valL2 u.1 := by rfl

/-- Applying `valL2` after `ksDomainEquiv.symm` recovers the underlying `L²((0, 1))` vector. -/
@[grind =]
theorem valL2_ksDomainEquiv_symm (w : ksDomainL2) :
    valL2 (ksDomainEquiv.symm w).1 = w.1 := by
  rw [← coe_ksDomainEquiv_apply, ksDomainEquiv.apply_symm_apply]

/-- `L²((0, 1))` inner product expressed as an interval integral on `(0, 1)`. -/
theorem inner_l2Unit_eq_intervalIntegral (f g : L2Unit) :
    ⟪f, g⟫_ℝ = ∫ x in (0 : ℝ)..1, f x * g x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_comm])

private lemma norm_sq_l2Unit_eq_intervalIntegral (f : L2Unit) :
    ‖f‖ ^ 2 = ∫ x in (0 : ℝ)..1, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_l2Unit_eq_intervalIntegral]
  exact intervalIntegral.integral_congr fun x _ ↦ (sq (f x)).symm

private lemma inner_gradient_value_eq_neg_of_trace_zero
    {w₁ w₂ : TauCeti.W1p volume unitOpen 2}
    (htrace : TauCeti.W1p.intervalTraceL zero_lt_one w₁ = 0 ∨
      TauCeti.W1p.intervalTraceL zero_lt_one w₂ = 0) :
    ⟪TauCeti.W1p.gradient w₁, TauCeti.W1p.value w₂⟫_ℝ =
      -⟪TauCeti.W1p.value w₁, TauCeti.W1p.gradient w₂⟫_ℝ := by
  rw [inner_l2Unit_eq_intervalIntegral, inner_l2Unit_eq_intervalIntegral]
  have hL : ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient w₁ x * TauCeti.W1p.value w₂ x =
      ∫ x in (0 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL zero_lt_one w₂ (projIcc 0 1 zero_le_one x) *
          TauCeti.W1p.gradient w₁ x := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae
      ((TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one w₂).mono fun x hx ↦
        (congrArg (TauCeti.W1p.gradient w₁ x * ·) hx).trans (mul_comm _ _))
  have hR : ∫ x in (0 : ℝ)..1, TauCeti.W1p.value w₁ x * TauCeti.W1p.gradient w₂ x =
      ∫ x in (0 : ℝ)..1,
        TauCeti.W1p.gradient w₂ x *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one w₁ (projIcc 0 1 zero_le_one x) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae
      ((TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one w₁).mono fun x hx ↦
        (congrArg (· * TauCeti.W1p.gradient w₂ x) hx).trans (mul_comm _ _))
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one w₂ w₁
  have hL' : ∫ x in (0 : ℝ)..1,
      TauCeti.W1p.intervalRepresentativeL zero_lt_one w₂ (projIcc 0 1 zero_le_one x) *
        TauCeti.W1p.gradient w₁ x =
      (TauCeti.W1p.intervalTraceL zero_lt_one w₂).2 *
          (TauCeti.W1p.intervalTraceL zero_lt_one w₁).2 -
        (TauCeti.W1p.intervalTraceL zero_lt_one w₂).1 *
          (TauCeti.W1p.intervalTraceL zero_lt_one w₁).1 -
        ∫ x in (0 : ℝ)..1,
          TauCeti.W1p.gradient w₂ x *
            TauCeti.W1p.intervalRepresentativeL zero_lt_one w₁ (projIcc 0 1 zero_le_one x) :=
    hibp
  rw [hL, hR, hL']
  rcases htrace with h1 | h2
  · rw [h1, Prod.fst_zero, Prod.snd_zero, mul_zero, mul_zero, sub_zero, zero_sub]
  · rw [h2, Prod.fst_zero, Prod.snd_zero, zero_mul, zero_mul, sub_zero, zero_sub]

/-- First integration-by-parts identity for `u ∈ ksDomainSubmodule` against any `v ∈ H⁴((0, 1))`:
`⟪u'', v⟫ = -⟪u', v'⟫`. -/
theorem inner_deriv2L2_valL2 {u : H4Unit} (hu : u ∈ ksDomainSubmodule) (v : H4Unit) :
    ⟪deriv2L2 u, valL2 v⟫_ℝ = -⟪deriv1L2 u, deriv1L2 v⟫_ℝ := by
  have h := inner_gradient_value_eq_neg_of_trace_zero (w₁ := deriv1W1p u)
    (w₂ := TauCeti.Wkp.firstOrderL 3 v) (Or.inl (mem_ksDomainSubmodule_iff.mp hu).1)
  rwa [gradient_deriv1W1p, value_firstOrder3_eq_valL2, value_deriv1W1p,
    gradient_firstOrder3_eq_deriv1L2] at h

/-- Symmetry of the second-derivative `L²` pairing on `ksDomainSubmodule`:
`⟪u'', v⟫ = ⟪u, v''⟫`. -/
theorem inner_deriv2L2_symm {u v : H4Unit} (hu : u ∈ ksDomainSubmodule)
    (hv : v ∈ ksDomainSubmodule) :
    ⟪deriv2L2 u, valL2 v⟫_ℝ = ⟪valL2 u, deriv2L2 v⟫_ℝ := by
  calc ⟪deriv2L2 u, valL2 v⟫_ℝ
      = -⟪deriv1L2 u, deriv1L2 v⟫_ℝ := inner_deriv2L2_valL2 hu v
    _ = -⟪deriv1L2 v, deriv1L2 u⟫_ℝ := by rw [real_inner_comm]
    _ = ⟪deriv2L2 v, valL2 u⟫_ℝ := (inner_deriv2L2_valL2 hv u).symm
    _ = ⟪valL2 u, deriv2L2 v⟫_ℝ := real_inner_comm _ _

/-- Integration-by-parts identity for the fourth derivative on `ksDomainSubmodule`:
`⟪u'''', v⟫ = ⟪u'', v''⟫`. -/
theorem inner_deriv4L2_valL2 {u v : H4Unit} (hu : u ∈ ksDomainSubmodule)
    (hv : v ∈ ksDomainSubmodule) :
    ⟪deriv4L2 u, valL2 v⟫_ℝ = ⟪deriv2L2 u, deriv2L2 v⟫_ℝ := by
  have h1 := inner_gradient_value_eq_neg_of_trace_zero (w₁ := deriv3W1p u)
    (w₂ := TauCeti.Wkp.firstOrderL 3 v) (Or.inl (mem_ksDomainSubmodule_iff.mp hu).2)
  have h2 := inner_gradient_value_eq_neg_of_trace_zero (w₁ := deriv2W1p u)
    (w₂ := deriv1W1p v) (Or.inr (mem_ksDomainSubmodule_iff.mp hv).1)
  rw [gradient_deriv3W1p, value_firstOrder3_eq_valL2, value_deriv3W1p,
    gradient_firstOrder3_eq_deriv1L2] at h1
  rw [gradient_deriv2W1p, value_deriv1W1p, value_deriv2W1p, gradient_deriv1W1p] at h2
  linarith

/-- Symmetry of the fourth-derivative `L²` pairing on `ksDomainSubmodule`:
`⟪u'''', v⟫ = ⟪u, v''''⟫`. -/
theorem inner_deriv4L2_symm {u v : H4Unit} (hu : u ∈ ksDomainSubmodule)
    (hv : v ∈ ksDomainSubmodule) :
    ⟪deriv4L2 u, valL2 v⟫_ℝ = ⟪valL2 u, deriv4L2 v⟫_ℝ := by
  calc ⟪deriv4L2 u, valL2 v⟫_ℝ
      = ⟪deriv2L2 u, deriv2L2 v⟫_ℝ := inner_deriv4L2_valL2 hu hv
    _ = ⟪deriv2L2 v, deriv2L2 u⟫_ℝ := real_inner_comm _ _
    _ = ⟪deriv4L2 v, valL2 u⟫_ℝ := (inner_deriv4L2_valL2 hv hu).symm
    _ = ⟪valL2 u, deriv4L2 v⟫_ℝ := real_inner_comm _ _

/-- Diagonal fourth-derivative energy identity `⟪u'''', u⟫ = ‖u''‖²` for `u ∈ ksDomainSubmodule`.
-/
theorem inner_deriv4L2_valL2_self {u : H4Unit} (hu : u ∈ ksDomainSubmodule) :
    ⟪deriv4L2 u, valL2 u⟫_ℝ = ‖deriv2L2 u‖ ^ 2 := by
  rw [inner_deriv4L2_valL2 hu hu, real_inner_self_eq_norm_sq]

private lemma norm_value_le_inv_pi_mul_norm_gradient {w : TauCeti.W1p volume unitOpen 2}
    (hw : TauCeti.W1p.intervalTraceL zero_lt_one w = 0) :
    ‖TauCeti.W1p.value w‖ ≤ (1 / Real.pi) * ‖TauCeti.W1p.gradient w‖ := by
  have hwirt := TauCeti.W1p.integral_value_sq_le_wirtinger zero_lt_one w hw
  have h1 : ∫ x in (0 : ℝ)..1, TauCeti.W1p.value w x ^ 2 = ‖TauCeti.W1p.value w‖ ^ 2 :=
    (norm_sq_l2Unit_eq_intervalIntegral (TauCeti.W1p.value w)).symm
  have h2 : ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient w x ^ 2 = ‖TauCeti.W1p.gradient w‖ ^ 2 :=
    (norm_sq_l2Unit_eq_intervalIntegral (TauCeti.W1p.gradient w)).symm
  change (∫ x in (0 : ℝ)..1, TauCeti.W1p.value w x ^ 2) ≤
    ((1 - 0) / Real.pi) ^ 2 * ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient w x ^ 2 at hwirt
  rw [h1, h2, sub_zero, ← mul_pow] at hwirt
  have hnn : 0 ≤ (1 / Real.pi) * ‖TauCeti.W1p.gradient w‖ :=
    mul_nonneg (div_nonneg zero_le_one Real.pi_pos.le) (norm_nonneg _)
  nlinarith [norm_nonneg (TauCeti.W1p.value w)]

private lemma inv_pi_le_pi_sq : 1 / Real.pi ≤ Real.pi ^ 2 := by
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  exact (div_le_one_of_le₀ hpi1 Real.pi_pos.le).trans (by nlinarith)

/-- Sharp Dirichlet Wirtinger bound `‖u'‖ ≤ (1 / π) ‖u''‖` for `u ∈ ksDomainSubmodule`. -/
theorem norm_deriv1L2_le_inv_pi_mul_norm_deriv2L2 {u : H4Unit} (hu : u ∈ ksDomainSubmodule) :
    ‖deriv1L2 u‖ ≤ (1 / Real.pi) * ‖deriv2L2 u‖ := by
  have h := norm_value_le_inv_pi_mul_norm_gradient (mem_ksDomainSubmodule_iff.mp hu).1
  rwa [← value_deriv1W1p u, ← gradient_deriv1W1p u]

/-- Conservative Wirtinger bound `‖u'‖ ≤ π² ‖u''‖` for `u ∈ ksDomainSubmodule`. -/
theorem norm_deriv1L2_le_pi_sq_mul_norm_deriv2L2 {u : H4Unit} (hu : u ∈ ksDomainSubmodule) :
    ‖deriv1L2 u‖ ≤ Real.pi ^ 2 * ‖deriv2L2 u‖ :=
  (norm_deriv1L2_le_inv_pi_mul_norm_deriv2L2 hu).trans
    (mul_le_mul_of_nonneg_right inv_pi_le_pi_sq (norm_nonneg _))

/-- Sharp Dirichlet Wirtinger bound `‖u'''‖ ≤ (1 / π) ‖u''''‖` for `u ∈ ksDomainSubmodule`. -/
theorem norm_deriv3L2_le_inv_pi_mul_norm_deriv4L2 {u : H4Unit} (hu : u ∈ ksDomainSubmodule) :
    ‖deriv3L2 u‖ ≤ (1 / Real.pi) * ‖deriv4L2 u‖ := by
  have h := norm_value_le_inv_pi_mul_norm_gradient (mem_ksDomainSubmodule_iff.mp hu).2
  rwa [← value_deriv3W1p u, ← gradient_deriv3W1p u]

/-- Conservative Wirtinger bound `‖u'''‖ ≤ π² ‖u''''‖` for `u ∈ ksDomainSubmodule`. -/
theorem norm_deriv3L2_le_pi_sq_mul_norm_deriv4L2 {u : H4Unit} (hu : u ∈ ksDomainSubmodule) :
    ‖deriv3L2 u‖ ≤ Real.pi ^ 2 * ‖deriv4L2 u‖ :=
  (norm_deriv3L2_le_inv_pi_mul_norm_deriv4L2 hu).trans
    (mul_le_mul_of_nonneg_right inv_pi_le_pi_sq (norm_nonneg _))

end Papers.arxiv_2212_01752

end
