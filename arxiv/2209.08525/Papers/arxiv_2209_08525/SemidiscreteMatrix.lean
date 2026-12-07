module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Tóth, Zsombor Molnár, Róbert Kovács,
   "Two-field mixed hp-finite elements for time-dependent problems in the refined theories of
   thermodynamics", arXiv:2209.08525 (v2), https://arxiv.org/abs/2209.08525. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2209_08525.HierarchicalBasis
public import Papers.arxiv_2209_08525.VariationalFormulation

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Semidiscrete Mixed `hp`-FEM Spatial Matrices for MCV and Guyer-Krumhansl Heat Conduction

Formalizes under standard Lean axioms the conforming `H^1(0, \ell)` and broken `L^2(0, \ell)`
Sobolev lifts of the global `hp`-FEM spaces, Table 1, consistent
spatial matrices, definiteness properties, and
inf-sup coupling full-column-rank theorems from Section 2.2 of Balázs Tóth, Zsombor Molnár, and
Róbert Kovács, *Two-field mixed hp-finite elements for time-dependent problems in the refined
theories of thermodynamics* (`arXiv:2209.08525v2`).

## Main declarations

* Sobolev lifts & de Rham compatibility: `hpConformingToSobolevH1`, `hpHomogLeftToSobolevH1`,
  `hpBrokenToLebesgueL2`, `gradient_hpHomogLeftToSobolevH1_eq`,
  `existsUnique_gradient_hpHomogLeftToSobolevH1`.
* Bases & matrices: `phiBasis`, `psiMCVBasis`, `psiGKBasis`, `specificHeatMatrix`,
  `negSpecificHeatMatrix`, `mcvRelaxationMatrix`, `mcvConductivityMatrix`, `mcvCouplingMatrix`,
  `gkRelaxationMatrix`, `gkConductivityMatrix`, `gkCouplingMatrix`.
* Definiteness & rank: `posDef_specificHeatMatrix`, `negDef_negSpecificHeatMatrix`,
  `posDef_mcvRelaxationMatrix`, `posDef_mcvConductivityMatrix`, `posDef_gkRelaxationMatrix`,
  `posDef_gkConductivityMatrix`, `mcvCouplingMatrix_mulVec_eq_zero_iff`,
  `gkCouplingMatrix_mulVec_eq_zero_iff`.

## Source correspondence

* Section 2.2 (Table 1): `tempPolyDegree_vec_eq`, `fluxPolyDegree_mcv_vec_eq`,
  `fluxPolyDegree_gk_vec_eq`, `phiBasis`, `psiMCVBasis`, `psiGKBasis`.
* Section 2.2 (consistent matrices): `specificHeatMatrix` .. `gkCouplingMatrix`,
  `posDef_specificHeatMatrix` .. `gkCouplingMatrix_mulVec_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08525

open Finset MeasureTheory Set
open scoped InnerProductSpace Matrix

/-! ### Section 1: Sobolev `H^1(0, \ell)` and `L^2(0, \ell)` Lifts of Global `hp`-FEM Spaces -/

section Lifts

variable {n : ℕ} {nodes : Fin (n + 1) → ℝ} {ℓ : ℝ}

/-- Primitive identity for `hpConformingEval` using the `L^2` lift of `hpConformingDeriv`. -/
theorem hpConformingEval_eq_primitive_toLp (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) (c : HpConformingDOF n d → ℝ) :
    ∀ x ∈ Set.Icc 0 ℓ, hpConformingEval hmesh d c x = hpConformingEval hmesh d c 0 +
      ∫ s in (0 : ℝ)..x,
        (memLp_hpConformingDeriv hmesh d c).toLp (hpConformingDeriv hmesh d c) s := by
  intro x hx
  have hcongr : ∫ s in (0 : ℝ)..x, (memLp_hpConformingDeriv hmesh d c).toLp
      (hpConformingDeriv hmesh d c) s = ∫ s in (0 : ℝ)..x, hpConformingDeriv hmesh d c s := by
    rcases hx.1.eq_or_lt with rfl | hx0; · simp
    rw [intervalIntegral.integral_of_le hx0.le, intervalIntegral.integral_of_le hx0.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hx.2)
        (memLp_hpConformingDeriv hmesh d c).coeFn_toLp))
  rw [hcongr]; exact hpConformingEval_eq_primitive hmesh d c x hx

/-- Linear lift of the global `C^0` conforming `hp`-FEM space into `SobolevH1 \ell`. -/
@[expose]
def hpConformingToSobolevH1 (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) : (HpConformingDOF n d → ℝ) →ₗ[ℝ] SobolevH1 ℓ where
  toFun c := mkSobolevH1OfPrimitive (hmesh.lt_of_pos hn) (hpConformingEval hmesh d c)
    ((memLp_hpConformingDeriv hmesh d c).toLp (hpConformingDeriv hmesh d c))
    (hpConformingEval_eq_primitive_toLp hmesh d c)
  map_add' c₁ c₂ := TauCeti.W1p.intervalRepresentativeL_injective (hmesh.lt_of_pos hn) (by
    ext x; simp only [map_add, ContinuousMap.add_apply,
      intervalRepresentativeL_mkSobolevH1OfPrimitive, Pi.add_apply])
  map_smul' r c := TauCeti.W1p.intervalRepresentativeL_injective (hmesh.lt_of_pos hn) (by
    ext x; simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply,
      intervalRepresentativeL_mkSobolevH1OfPrimitive, Pi.smul_apply])

theorem hpConformingToSobolevH1_def (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpConformingDOF n d → ℝ) : hpConformingToSobolevH1 hn hmesh d c =
      mkSobolevH1OfPrimitive (hmesh.lt_of_pos hn) (hpConformingEval hmesh d c)
        ((memLp_hpConformingDeriv hmesh d c).toLp (hpConformingDeriv hmesh d c))
        (hpConformingEval_eq_primitive_toLp hmesh d c) := rfl
theorem intervalRepresentativeL_hpConformingToSobolevH1 (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpConformingDOF n d → ℝ) (x : Set.Icc 0 ℓ) :
    TauCeti.W1p.intervalRepresentativeL (hmesh.lt_of_pos hn)
      (hpConformingToSobolevH1 hn hmesh d c) x = hpConformingEval hmesh d c x.val :=
  intervalRepresentativeL_mkSobolevH1OfPrimitive _ _ _ _ x
theorem value_hpConformingToSobolevH1_ae (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpConformingDOF n d → ℝ) : TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh d c) =ᵐ[
      volume.restrict (omegaOpen ℓ : Set ℝ)] hpConformingEval hmesh d c :=
  value_mkSobolevH1OfPrimitive_ae _ _ _ _
theorem gradient_hpConformingToSobolevH1_ae (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpConformingDOF n d → ℝ) : TauCeti.W1p.gradient (hpConformingToSobolevH1 hn hmesh d c) =ᵐ[
      volume.restrict (omegaOpen ℓ : Set ℝ)] hpConformingDeriv hmesh d c := by
  rw [hpConformingToSobolevH1_def, gradient_mkSobolevH1OfPrimitive]
  exact (memLp_hpConformingDeriv hmesh d c).coeFn_toLp
theorem leftTraceL_hpConformingToSobolevH1 (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpConformingDOF n d → ℝ) : leftTraceL (hmesh.lt_of_pos hn)
      (hpConformingToSobolevH1 hn hmesh d c) = hpConformingEval hmesh d c 0 :=
  leftTraceL_mkSobolevH1OfPrimitive _ _ _ _
theorem rightTraceL_hpConformingToSobolevH1 (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpConformingDOF n d → ℝ) : rightTraceL (hmesh.lt_of_pos hn)
      (hpConformingToSobolevH1 hn hmesh d c) = hpConformingEval hmesh d c ℓ :=
  rightTraceL_mkSobolevH1OfPrimitive _ _ _ _

private lemma integral_sq_eq_zero_of_toLp_eq_zero {ℓ : ℝ} {f : ℝ → ℝ} {g : LebesgueL2 ℓ}
    (hg0 : g = 0) (hgf : (g : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 ℓ)] f) :
    ∫ x in Set.Ioo 0 ℓ, (f x) ^ 2 = 0 := by
  have hsq : (fun x ↦ (f x) ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 ℓ)] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hgf, show (g : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 ℓ)] 0 from by
      rw [hg0]; exact Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo 0 ℓ))] with x h1 h2
    simp [h1.symm.trans h2]
  rw [integral_congr_ae hsq, MeasureTheory.integral_zero]

/-- Injectivity of `hpConformingToSobolevH1` whenever every element degree satisfies `1 ≤ d i`. -/
theorem hpConformingToSobolevH1_injective (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (hd : ∀ i : Fin n, 1 ≤ d i) : Function.Injective (hpConformingToSobolevH1 hn hmesh d) := by
  rw [injective_iff_map_eq_zero]; intro c hc
  exact (integral_sq_hpConformingEval_eq_zero_iff hn hmesh d hd c).mp
    (integral_sq_eq_zero_of_toLp_eq_zero (by rw [hc, ← TauCeti.W1p.valueL_apply, map_zero])
      (value_hpConformingToSobolevH1_ae hn hmesh d c))

/-- Linear lift of the left-homogeneous (`u(0) = 0`) conforming `hp`-FEM space into `SobolevH1`. -/
@[expose]
def hpHomogLeftToSobolevH1 (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) : (HpHomogLeftDOF n d → ℝ) →ₗ[ℝ] SobolevH1 ℓ :=
  (hpConformingToSobolevH1 hn hmesh d).comp extendHomogLeftCoeff
theorem hpHomogLeftToSobolevH1_def (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpHomogLeftDOF n d → ℝ) : hpHomogLeftToSobolevH1 hn hmesh d c =
      hpConformingToSobolevH1 hn hmesh d (extendHomogLeftCoeff c) := rfl
theorem value_hpHomogLeftToSobolevH1_ae (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpHomogLeftDOF n d → ℝ) : TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh d c) =ᵐ[
      volume.restrict (omegaOpen ℓ : Set ℝ)] hpConformingEval hmesh d (extendHomogLeftCoeff c) :=
  value_hpConformingToSobolevH1_ae hn hmesh d (extendHomogLeftCoeff c)
theorem gradient_hpHomogLeftToSobolevH1_ae (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpHomogLeftDOF n d → ℝ) : TauCeti.W1p.gradient (hpHomogLeftToSobolevH1 hn hmesh d c) =ᵐ[
      volume.restrict (omegaOpen ℓ : Set ℝ)] hpConformingDeriv hmesh d (extendHomogLeftCoeff c) :=
  gradient_hpConformingToSobolevH1_ae hn hmesh d (extendHomogLeftCoeff c)
theorem leftTraceL_hpHomogLeftToSobolevH1 (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpHomogLeftDOF n d → ℝ) :
    leftTraceL (hmesh.lt_of_pos hn) (hpHomogLeftToSobolevH1 hn hmesh d c) = 0 :=
  (leftTraceL_hpConformingToSobolevH1 hn hmesh d (extendHomogLeftCoeff c)).trans
    (hpConformingEval_extendHomogLeftCoeff_zero hn hmesh d c)
theorem rightTraceL_hpHomogLeftToSobolevH1 (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpHomogLeftDOF n d → ℝ) : rightTraceL (hmesh.lt_of_pos hn)
      (hpHomogLeftToSobolevH1 hn hmesh d c) = hpConformingEval hmesh d (extendHomogLeftCoeff c) ℓ :=
  rightTraceL_hpConformingToSobolevH1 hn hmesh d (extendHomogLeftCoeff c)
theorem hpHomogLeftToSobolevH1_mem (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpHomogLeftDOF n d → ℝ) :
    hpHomogLeftToSobolevH1 hn hmesh d c ∈ homogLeftDirichletSubmodule (hmesh.lt_of_pos hn) :=
  (mem_homogLeftDirichletSubmodule_iff (hmesh.lt_of_pos hn) _).mpr
    (leftTraceL_hpHomogLeftToSobolevH1 hn hmesh d c)
private lemma extendHomogLeftCoeff_injective {d : Fin n → ℕ} :
    Function.Injective (extendHomogLeftCoeff (n := n) (d := d)) := by
  rw [injective_iff_map_eq_zero]; intro c hc; ext x; rcases x with j | b
  · simpa [extendHomogLeftCoeff_inl_succ] using congrFun hc (Sum.inl j.succ)
  · simpa [extendHomogLeftCoeff_inr] using congrFun hc (Sum.inr b)
/-- Injectivity of `hpHomogLeftToSobolevH1` whenever every element degree satisfies `1 ≤ d i`. -/
theorem hpHomogLeftToSobolevH1_injective (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (hd : ∀ i : Fin n, 1 ≤ d i) : Function.Injective (hpHomogLeftToSobolevH1 hn hmesh d) :=
  (hpConformingToSobolevH1_injective hn hmesh d hd).comp extendHomogLeftCoeff_injective

/-- Linear lift of the broken `L^2` `hp`-FEM space into `LebesgueL2 \ell`. -/
@[expose] def hpBrokenToLebesgueL2 (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : Fin n → ℕ) : (HpBrokenDOF n p → ℝ) →ₗ[ℝ] LebesgueL2 ℓ where
  toFun c := (memLp_hpBrokenEval hmesh p c).toLp (hpBrokenEval hmesh p c)
  map_add' c₁ c₂ := by
    apply Lp.ext; filter_upwards [(memLp_hpBrokenEval hmesh p (c₁ + c₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_hpBrokenEval hmesh p c₁).toLp _)
        ((memLp_hpBrokenEval hmesh p c₂).toLp _),
      (memLp_hpBrokenEval hmesh p c₁).coeFn_toLp,
      (memLp_hpBrokenEval hmesh p c₂).coeFn_toLp] with x h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2, map_add, Pi.add_apply]
  map_smul' r c := by
    apply Lp.ext; filter_upwards [(memLp_hpBrokenEval hmesh p (r • c)).coeFn_toLp,
      Lp.coeFn_smul r ((memLp_hpBrokenEval hmesh p c).toLp _),
      (memLp_hpBrokenEval hmesh p c).coeFn_toLp] with x hrc hsmul hc
    simp only [RingHom.id_apply, Pi.smul_apply] at hsmul ⊢
    rw [hrc, hsmul, hc, map_smul, Pi.smul_apply]
theorem hpBrokenToLebesgueL2_ae (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : Fin n → ℕ) (c : HpBrokenDOF n p → ℝ) :
    (hpBrokenToLebesgueL2 hmesh p c : ℝ → ℝ) =ᵐ[volume.restrict (omegaOpen ℓ : Set ℝ)]
      hpBrokenEval hmesh p c := (memLp_hpBrokenEval hmesh p c).coeFn_toLp
/-- Injectivity of `hpBrokenToLebesgueL2` for arbitrary element degree vectors `p`. -/
theorem hpBrokenToLebesgueL2_injective (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : Fin n → ℕ) : Function.Injective (hpBrokenToLebesgueL2 hmesh p) := by
  rw [injective_iff_map_eq_zero]; intro c hc
  exact (integral_sq_hpBrokenEval_eq_zero_iff hmesh p c).mp
    (integral_sq_eq_zero_of_toLp_eq_zero hc (hpBrokenToLebesgueL2_ae hmesh p c))

/-- Discrete de Rham compatibility: weak gradient of `hpHomogLeftToSobolevH1` equals the `L^2`
lift of `hpHomogDerivMap`. -/
theorem gradient_hpHomogLeftToSobolevH1_eq (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpHomogLeftDOF n d → ℝ) : TauCeti.W1p.gradient (hpHomogLeftToSobolevH1 hn hmesh d c) =
      hpBrokenToLebesgueL2 hmesh (fun i ↦ d i - 1) (hpHomogDerivMap nodes d c) := by
  apply Lp.ext
  filter_upwards [gradient_hpHomogLeftToSobolevH1_ae hn hmesh d c,
    hpBrokenToLebesgueL2_ae hmesh (fun i ↦ d i - 1) (hpHomogDerivMap nodes d c),
    ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (Set.Countable.ae_notMem
      (Set.countable_range nodes) volume)] with x hg hb hx hx_not
  obtain ⟨i, hi, -⟩ :=
    hmesh.isIntervalSubdivision.existsUnique_mem_Ioc (Set.Ioo_subset_Ioc_self hx)
  rw [hg, hb]; exact (hpBrokenEval_hpHomogDerivMap_on_Ioo hmesh d c i
    ⟨hi.1, lt_of_le_of_ne hi.2 fun hEq ↦ hx_not ⟨i.succ, hEq.symm⟩⟩).symm
/-- Weak gradient of any left-homogeneous `hp`-FEM function lies in the broken `L^2` range. -/
theorem gradient_hpHomogLeftToSobolevH1_mem_range (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpHomogLeftDOF n d → ℝ) : TauCeti.W1p.gradient (hpHomogLeftToSobolevH1 hn hmesh d c) ∈
      LinearMap.range (hpBrokenToLebesgueL2 hmesh (fun i ↦ d i - 1)) :=
  ⟨hpHomogDerivMap nodes d c, (gradient_hpHomogLeftToSobolevH1_eq hn hmesh d c).symm⟩
/-- Unique discrete de Rham lift: every broken flux in `Q_h` is the gradient of a unique `V_h^0`.
-/
theorem existsUnique_gradient_hpHomogLeftToSobolevH1 (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (q : HpBrokenDOF n (fun i ↦ d i - 1) → ℝ) :
    ∃! c : HpHomogLeftDOF n d → ℝ, TauCeti.W1p.gradient (hpHomogLeftToSobolevH1 hn hmesh d c) =
      hpBrokenToLebesgueL2 hmesh (fun i ↦ d i - 1) q := by
  let e := hpHomogDerivEquiv hmesh d; refine ⟨e.symm q, ?_, fun c' hc' ↦ ?_⟩
  · dsimp only; rw [gradient_hpHomogLeftToSobolevH1_eq]
    rw [show hpHomogDerivMap nodes d (e.symm q) = e (e.symm q) from rfl, e.apply_symm_apply]
  · dsimp only at hc'; rw [gradient_hpHomogLeftToSobolevH1_eq] at hc'
    rw [← hpBrokenToLebesgueL2_injective hmesh (fun i ↦ d i - 1) hc']
    exact (e.symm_apply_apply c').symm

end Lifts

/-! ### Section 2: Global `hp`-FEM Bases and Consistent Spatial Matrices -/

section SpatialMatrices

variable {n : ℕ} {nodes : Fin (n + 1) → ℝ} {ℓ : ℝ}

/-- Table 1 temperature degree vector equals `p + 1`. -/
theorem tempPolyDegree_vec_eq (m : ℕ) (model : HeatModel) (p : ℕ) :
    (fun _ : Fin m ↦ tempPolyDegree model p) = fun _ ↦ p + 1 := by
  funext _; cases model with | mcv => exact tempPolyDegree_mcv p | gk => exact tempPolyDegree_gk p
/-- Table 1 MCV flux degree vector equals `p`. -/
theorem fluxPolyDegree_mcv_vec_eq (m p : ℕ) :
    (fun _ : Fin m ↦ fluxPolyDegree .mcv p) = fun _ ↦ p := by funext _; exact fluxPolyDegree_mcv p
/-- Table 1 GK flux degree vector equals `p + 1`. -/
theorem fluxPolyDegree_gk_vec_eq (m p : ℕ) :
    (fun _ : Fin m ↦ fluxPolyDegree .gk p) = fun _ ↦ p + 1 := by
  funext _; exact fluxPolyDegree_gk p

/-- Global conforming `H^1` temperature/test basis `\phi_i` (`u(0) = 0`, degree `p + 1`). -/
@[expose] def phiBasis (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (i : HpHomogLeftDOF n (fun _ ↦ p + 1)) : SobolevH1 ℓ :=
  hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) (Pi.single i 1)
theorem phiBasis_def (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (i : HpHomogLeftDOF n (fun _ ↦ p + 1)) :
    phiBasis hn hmesh p i = hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) (Pi.single i 1) := rfl

/-- Global broken `L^2` MCV heat-flux/test basis `\psi_k` (degree `p`). -/
@[expose] def psiMCVBasis (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (k : HpBrokenDOF n (fun _ ↦ p)) : LebesgueL2 ℓ :=
  hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) (Pi.single k 1)
theorem psiMCVBasis_def (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (k : HpBrokenDOF n (fun _ ↦ p)) :
    psiMCVBasis hmesh p k = hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) (Pi.single k 1) := rfl

/-- Global conforming `H^1` GK heat-flux/test basis `\psi_k` (degree `p + 1`). -/
@[expose] def psiGKBasis (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (k : HpConformingDOF n (fun _ ↦ p + 1)) : SobolevH1 ℓ :=
  hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) (Pi.single k 1)
theorem psiGKBasis_def (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (k : HpConformingDOF n (fun _ ↦ p + 1)) :
    psiGKBasis hn hmesh p k =
      hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) (Pi.single k 1) := rfl

private lemma linearMap_fun_eq_sum_single {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (L : (ι → ℝ) →ₗ[ℝ] V) (c : ι → ℝ) :
    L c = ∑ i : ι, c i • L (Pi.single i 1) := by
  conv_lhs => rw [show c = ∑ i : ι, c i • Pi.single i (1 : ℝ) from
    by ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul L (c i) (Pi.single i 1)

/-- Basis expansion of `hpHomogLeftToSobolevH1` in terms of `phiBasis`. -/
theorem hpHomogLeftToSobolevH1_eq_sum_basis (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (c : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) :
    hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) c = ∑ i, c i • phiBasis hn hmesh p i :=
  linearMap_fun_eq_sum_single _ c
/-- Basis expansion of `hpBrokenToLebesgueL2` in terms of `psiMCVBasis`. -/
theorem hpBrokenToLebesgueL2_eq_sum_basis (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : ℕ) (c : HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) c = ∑ k, c k • psiMCVBasis hmesh p k :=
  linearMap_fun_eq_sum_single _ c
/-- Basis expansion of `hpConformingToSobolevH1` in terms of `psiGKBasis`. -/
theorem hpConformingToSobolevH1_eq_sum_basis (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (c : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) c = ∑ k, c k • psiGKBasis hn hmesh p k :=
  linearMap_fun_eq_sum_single _ c

private lemma omegaL2Inner_sum_left {ι : Type*} (s : Finset ι) (f : ι → LebesgueL2 ℓ)
    (g : LebesgueL2 ℓ) : omegaL2Inner (∑ i ∈ s, f i) g = ∑ i ∈ s, omegaL2Inner (f i) g := by
  simp only [omegaL2Inner_eq_inner, sum_inner]
private lemma omegaL2Inner_sum_right {ι : Type*} (s : Finset ι) (f : LebesgueL2 ℓ)
    (g : ι → LebesgueL2 ℓ) : omegaL2Inner f (∑ i ∈ s, g i) = ∑ i ∈ s, omegaL2Inner f (g i) := by
  simp only [omegaL2Inner_eq_inner, inner_sum]

/-- Positive specific-heat mass matrix `\mathcal{C}^+_{ij} = \rho c_V \int_\Omega \phi_i \phi_j`.
-/
@[expose] def specificHeatMatrix (ρ cV : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Matrix (HpHomogLeftDOF n (fun _ ↦ p + 1)) (HpHomogLeftDOF n (fun _ ↦ p + 1)) ℝ :=
  fun i j ↦ ρ * cV * omegaL2Inner (TauCeti.W1p.value (phiBasis hn hmesh p i))
    (TauCeti.W1p.value (phiBasis hn hmesh p j))
@[simp] theorem specificHeatMatrix_apply (ρ cV : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (i j : HpHomogLeftDOF n (fun _ ↦ p + 1)) : specificHeatMatrix ρ cV hn hmesh p i j = ρ * cV *
      omegaL2Inner (TauCeti.W1p.value (phiBasis hn hmesh p i))
        (TauCeti.W1p.value (phiBasis hn hmesh p j)) := rfl

/-- Consistent negative-definite specific-heat matrix `\mathcal{C} = -\lambda \mathcal{C}^+`. -/
@[expose] def negSpecificHeatMatrix (ρ cV lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Matrix (HpHomogLeftDOF n (fun _ ↦ p + 1)) (HpHomogLeftDOF n (fun _ ↦ p + 1)) ℝ :=
  (-lam) • specificHeatMatrix ρ cV hn hmesh p
theorem negSpecificHeatMatrix_def (ρ cV lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    negSpecificHeatMatrix ρ cV lam hn hmesh p = (-lam) • specificHeatMatrix ρ cV hn hmesh p := rfl
@[simp] theorem negSpecificHeatMatrix_apply (ρ cV lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (i j : HpHomogLeftDOF n (fun _ ↦ p + 1)) : negSpecificHeatMatrix ρ cV lam hn hmesh p i j =
      -(lam * (ρ * cV)) * omegaL2Inner (TauCeti.W1p.value (phiBasis hn hmesh p i))
        (TauCeti.W1p.value (phiBasis hn hmesh p j)) := by
  simp only [negSpecificHeatMatrix_def, Matrix.smul_apply, smul_eq_mul, specificHeatMatrix_apply]
  ring

/-- Consistent MCV relaxation matrix `\mathcal{T}_{\mathrm{MCV},kl} = \tau \int \psi_k \psi_l`.
-/
@[expose]
def mcvRelaxationMatrix (τ : ℝ) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Matrix (HpBrokenDOF n (fun _ ↦ p)) (HpBrokenDOF n (fun _ ↦ p)) ℝ :=
  fun k l ↦ τ * omegaL2Inner (psiMCVBasis hmesh p k) (psiMCVBasis hmesh p l)
@[simp] theorem mcvRelaxationMatrix_apply (τ : ℝ)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (k l : HpBrokenDOF n (fun _ ↦ p)) : mcvRelaxationMatrix τ hmesh p k l =
      τ * omegaL2Inner (psiMCVBasis hmesh p k) (psiMCVBasis hmesh p l) := rfl

/-- Consistent MCV conductivity matrix `\mathcal{K}_{\mathrm{MCV},kl} = \int \psi_k \psi_l`. -/
@[expose] def mcvConductivityMatrix (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Matrix (HpBrokenDOF n (fun _ ↦ p)) (HpBrokenDOF n (fun _ ↦ p)) ℝ :=
  fun k l ↦ omegaL2Inner (psiMCVBasis hmesh p k) (psiMCVBasis hmesh p l)
@[simp] theorem mcvConductivityMatrix_apply
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (k l : HpBrokenDOF n (fun _ ↦ p)) : mcvConductivityMatrix hmesh p k l =
      omegaL2Inner (psiMCVBasis hmesh p k) (psiMCVBasis hmesh p l) := rfl

/-- Consistent MCV coupling matrix `\mathcal{Q}_{\mathrm{MCV},kj} = \lambda \int \phi'_j \psi_k`.
-/
@[expose] def mcvCouplingMatrix (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Matrix (HpBrokenDOF n (fun _ ↦ p)) (HpHomogLeftDOF n (fun _ ↦ p + 1)) ℝ :=
  fun k j ↦ lam *
    omegaL2Inner (TauCeti.W1p.gradient (phiBasis hn hmesh p j)) (psiMCVBasis hmesh p k)
@[simp] theorem mcvCouplingMatrix_apply (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (k : HpBrokenDOF n (fun _ ↦ p)) (j : HpHomogLeftDOF n (fun _ ↦ p + 1)) :
    mcvCouplingMatrix lam hn hmesh p k j = lam *
      omegaL2Inner (TauCeti.W1p.gradient (phiBasis hn hmesh p j)) (psiMCVBasis hmesh p k) := rfl

/-- Consistent GK relaxation matrix `\mathcal{T}_{\mathrm{GK},kl} = \tau \int \psi_k \psi_l`. -/
@[expose] def gkRelaxationMatrix (τ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Matrix (HpConformingDOF n (fun _ ↦ p + 1)) (HpConformingDOF n (fun _ ↦ p + 1)) ℝ :=
  fun k l ↦ τ * omegaL2Inner (TauCeti.W1p.value (psiGKBasis hn hmesh p k))
    (TauCeti.W1p.value (psiGKBasis hn hmesh p l))
@[simp] theorem gkRelaxationMatrix_apply (τ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (k l : HpConformingDOF n (fun _ ↦ p + 1)) : gkRelaxationMatrix τ hn hmesh p k l =
      τ * omegaL2Inner (TauCeti.W1p.value (psiGKBasis hn hmesh p k))
        (TauCeti.W1p.value (psiGKBasis hn hmesh p l)) := rfl

/-- Consistent GK conductivity matrix `\mathcal{K}_{\mathrm{GK}}`. -/
@[expose] def gkConductivityMatrix (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Matrix (HpConformingDOF n (fun _ ↦ p + 1)) (HpConformingDOF n (fun _ ↦ p + 1)) ℝ :=
  fun k l ↦ omegaL2Inner (TauCeti.W1p.value (psiGKBasis hn hmesh p k))
      (TauCeti.W1p.value (psiGKBasis hn hmesh p l)) +
    κ ^ 2 * omegaL2Inner (TauCeti.W1p.gradient (psiGKBasis hn hmesh p k))
      (TauCeti.W1p.gradient (psiGKBasis hn hmesh p l))
@[simp] theorem gkConductivityMatrix_apply (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (k l : HpConformingDOF n (fun _ ↦ p + 1)) : gkConductivityMatrix κ hn hmesh p k l =
      omegaL2Inner (TauCeti.W1p.value (psiGKBasis hn hmesh p k))
          (TauCeti.W1p.value (psiGKBasis hn hmesh p l)) +
        κ ^ 2 * omegaL2Inner (TauCeti.W1p.gradient (psiGKBasis hn hmesh p k))
          (TauCeti.W1p.gradient (psiGKBasis hn hmesh p l)) := rfl

/-- Consistent GK coupling matrix `\mathcal{Q}_{\mathrm{GK},kj} = \lambda \int \phi'_j \psi_k`. -/
@[expose] def gkCouplingMatrix (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Matrix (HpConformingDOF n (fun _ ↦ p + 1)) (HpHomogLeftDOF n (fun _ ↦ p + 1)) ℝ :=
  fun k j ↦ lam * omegaL2Inner (TauCeti.W1p.gradient (phiBasis hn hmesh p j))
    (TauCeti.W1p.value (psiGKBasis hn hmesh p k))
@[simp] theorem gkCouplingMatrix_apply (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (k : HpConformingDOF n (fun _ ↦ p + 1)) (j : HpHomogLeftDOF n (fun _ ↦ p + 1)) :
    gkCouplingMatrix lam hn hmesh p k j = lam *
      omegaL2Inner (TauCeti.W1p.gradient (phiBasis hn hmesh p j))
        (TauCeti.W1p.value (psiGKBasis hn hmesh p k)) := rfl

/-! ### Section 3: Matrix Action, Bilinear Form, Definiteness, and Rank Properties -/

private lemma value_hpHomogLeft_sum (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) :
    TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) w) =
      ∑ j, w j • TauCeti.W1p.value (phiBasis hn hmesh p j) := by
  rw [hpHomogLeftToSobolevH1_eq_sum_basis hn hmesh p w]
  simp only [← TauCeti.W1p.valueL_apply, map_sum, map_smul]
private lemma gradient_hpHomogLeft_sum (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) :
    TauCeti.W1p.gradient (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) w) =
      ∑ j, w j • TauCeti.W1p.gradient (phiBasis hn hmesh p j) := by
  rw [hpHomogLeftToSobolevH1_eq_sum_basis hn hmesh p w]
  simp only [← TauCeti.W1p.gradientL_apply, map_sum, map_smul]
private lemma value_psiGK_sum (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w) =
      ∑ k, w k • TauCeti.W1p.value (psiGKBasis hn hmesh p k) := by
  rw [hpConformingToSobolevH1_eq_sum_basis hn hmesh p w]
  simp only [← TauCeti.W1p.valueL_apply, map_sum, map_smul]
private lemma gradient_psiGK_sum (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    TauCeti.W1p.gradient (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w) =
      ∑ k, w k • TauCeti.W1p.gradient (psiGKBasis hn hmesh p k) := by
  rw [hpConformingToSobolevH1_eq_sum_basis hn hmesh p w]
  simp only [← TauCeti.W1p.gradientL_apply, map_sum, map_smul]

private lemma mat_mulVec_inner {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) (c : ℝ)
    (b₁ : ι → LebesgueL2 ℓ) (b₂ : κ → LebesgueL2 ℓ)
    (hM : ∀ i j, M i j = c * omegaL2Inner (b₁ i) (b₂ j)) (w : κ → ℝ) (i : ι) :
    (M *ᵥ w) i = c * omegaL2Inner (b₁ i) (∑ j, w j • b₂ j) := by
  rw [Matrix.mulVec, dotProduct, omegaL2Inner_sum_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hM i j, omegaL2Inner_smul_right]; ring
private lemma mat_transpose_mulVec_inner {ι κ : Type*} [Fintype ι] (M : Matrix ι κ ℝ) (c : ℝ)
    (b₁ : κ → LebesgueL2 ℓ) (b₂ : ι → LebesgueL2 ℓ)
    (hM : ∀ i j, M i j = c * omegaL2Inner (b₁ j) (b₂ i)) (v : ι → ℝ) (j : κ) :
    (Mᵀ *ᵥ v) j = c * omegaL2Inner (b₁ j) (∑ i, v i • b₂ i) := by
  rw [Matrix.mulVec, dotProduct, omegaL2Inner_sum_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.transpose_apply, hM i j, omegaL2Inner_smul_right]; ring
private lemma dotProduct_mat_mulVec_inner {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (c : ℝ) (b₁ : ι → LebesgueL2 ℓ) (b₂ : κ → LebesgueL2 ℓ)
    (hM : ∀ i w, (M *ᵥ w) i = c * omegaL2Inner (b₁ i) (∑ j, w j • b₂ j))
    (u : ι → ℝ) (w : κ → ℝ) :
    u ⬝ᵥ (M *ᵥ w) = c * omegaL2Inner (∑ i, u i • b₁ i) (∑ j, w j • b₂ j) := by
  simp only [dotProduct, hM, omegaL2Inner_sum_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [omegaL2Inner_smul_left]; ring
private lemma posDef_of_symm_pos {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hs : M.IsSymm) (hp : ∀ w : ι → ℝ, w ≠ 0 → 0 < w ⬝ᵥ (M *ᵥ w)) : M.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hs) fun w hw ↦ by
    rw [star_trivial]; exact hp w hw

/-- Matrix-vector action of `specificHeatMatrix`. -/
theorem specificHeatMatrix_mulVec (ρ cV : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) (i : HpHomogLeftDOF n (fun _ ↦ p + 1)) :
    (specificHeatMatrix ρ cV hn hmesh p *ᵥ w) i = ρ * cV * omegaL2Inner
      (TauCeti.W1p.value (phiBasis hn hmesh p i))
      (TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) := by
  rw [value_hpHomogLeft_sum]; exact mat_mulVec_inner _ (ρ * cV) _ _ (fun _ _ ↦ rfl) w i
/-- Bilinear `L^2` pairing for `specificHeatMatrix`. -/
theorem dotProduct_specificHeatMatrix_mulVec (ρ cV : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (u w : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) :
    u ⬝ᵥ (specificHeatMatrix ρ cV hn hmesh p *ᵥ w) = ρ * cV * omegaL2Inner
      (TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) u))
      (TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) := by
  rw [value_hpHomogLeft_sum, value_hpHomogLeft_sum]; exact dotProduct_mat_mulVec_inner _ (ρ * cV)
    _ _ (fun i v ↦ by rw [specificHeatMatrix_mulVec, value_hpHomogLeft_sum]) u w
/-- Matrix-vector action of `negSpecificHeatMatrix`. -/
theorem negSpecificHeatMatrix_mulVec (ρ cV lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) (i : HpHomogLeftDOF n (fun _ ↦ p + 1)) :
    (negSpecificHeatMatrix ρ cV lam hn hmesh p *ᵥ w) i = -(lam * (ρ * cV)) * omegaL2Inner
      (TauCeti.W1p.value (phiBasis hn hmesh p i))
      (TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) := by
  rw [negSpecificHeatMatrix_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    specificHeatMatrix_mulVec]; ring
/-- Bilinear `L^2` pairing for `negSpecificHeatMatrix`. -/
theorem dotProduct_negSpecificHeatMatrix_mulVec (ρ cV lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (u w : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) :
    u ⬝ᵥ (negSpecificHeatMatrix ρ cV lam hn hmesh p *ᵥ w) = -(lam * (ρ * cV)) * omegaL2Inner
      (TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) u))
      (TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) := by
  rw [negSpecificHeatMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_specificHeatMatrix_mulVec]; ring

/-- Matrix-vector action of `mcvRelaxationMatrix`. -/
theorem mcvRelaxationMatrix_mulVec (τ : ℝ) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : ℕ) (w : HpBrokenDOF n (fun _ ↦ p) → ℝ) (k : HpBrokenDOF n (fun _ ↦ p)) :
    (mcvRelaxationMatrix τ hmesh p *ᵥ w) k =
      τ * omegaL2Inner (psiMCVBasis hmesh p k) (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) w) := by
  rw [hpBrokenToLebesgueL2_eq_sum_basis]; exact mat_mulVec_inner _ τ _ _ (fun _ _ ↦ rfl) w k
/-- Bilinear `L^2` pairing for `mcvRelaxationMatrix`. -/
theorem dotProduct_mcvRelaxationMatrix_mulVec (τ : ℝ)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (u w : HpBrokenDOF n (fun _ ↦ p) → ℝ) : u ⬝ᵥ (mcvRelaxationMatrix τ hmesh p *ᵥ w) =
      τ * omegaL2Inner (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) u)
        (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) w) := by
  rw [hpBrokenToLebesgueL2_eq_sum_basis, hpBrokenToLebesgueL2_eq_sum_basis]
  exact dotProduct_mat_mulVec_inner _ τ _ _
    (fun k v ↦ by rw [mcvRelaxationMatrix_mulVec, hpBrokenToLebesgueL2_eq_sum_basis]) u w
/-- Matrix-vector action of `mcvConductivityMatrix`. -/
theorem mcvConductivityMatrix_mulVec (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : ℕ) (w : HpBrokenDOF n (fun _ ↦ p) → ℝ) (k : HpBrokenDOF n (fun _ ↦ p)) :
    (mcvConductivityMatrix hmesh p *ᵥ w) k =
      omegaL2Inner (psiMCVBasis hmesh p k) (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) w) := by
  rw [hpBrokenToLebesgueL2_eq_sum_basis]
  simpa only [one_mul] using mat_mulVec_inner _ 1 _ _ (fun _ _ ↦ by simp) w k
/-- Bilinear `L^2` pairing for `mcvConductivityMatrix`. -/
theorem dotProduct_mcvConductivityMatrix_mulVec
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (u w : HpBrokenDOF n (fun _ ↦ p) → ℝ) : u ⬝ᵥ (mcvConductivityMatrix hmesh p *ᵥ w) =
      omegaL2Inner (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) u)
        (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) w) := by
  rw [hpBrokenToLebesgueL2_eq_sum_basis, hpBrokenToLebesgueL2_eq_sum_basis]
  simpa only [one_mul] using dotProduct_mat_mulVec_inner _ 1 _ _
    (fun k v ↦ by rw [mcvConductivityMatrix_mulVec, hpBrokenToLebesgueL2_eq_sum_basis, one_mul]) u w
/-- Matrix-vector action of `mcvCouplingMatrix`. -/
theorem mcvCouplingMatrix_mulVec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) (k : HpBrokenDOF n (fun _ ↦ p)) :
    (mcvCouplingMatrix lam hn hmesh p *ᵥ w) k = lam * omegaL2Inner
      (TauCeti.W1p.gradient (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) w))
      (psiMCVBasis hmesh p k) := by
  rw [gradient_hpHomogLeft_sum, omegaL2Inner_symm]; exact mat_mulVec_inner
    (mcvCouplingMatrix lam hn hmesh p) lam _ _
    (fun _ _ ↦ by rw [mcvCouplingMatrix_apply, omegaL2Inner_symm]) w k
/-- Transpose matrix-vector action of `mcvCouplingMatrix`. -/
theorem mcvCouplingMatrix_transpose_mulVec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (v : HpBrokenDOF n (fun _ ↦ p) → ℝ) (j : HpHomogLeftDOF n (fun _ ↦ p + 1)) :
    ((mcvCouplingMatrix lam hn hmesh p)ᵀ *ᵥ v) j = lam * omegaL2Inner
      (TauCeti.W1p.gradient (phiBasis hn hmesh p j))
      (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) v) := by
  rw [hpBrokenToLebesgueL2_eq_sum_basis]; exact mat_transpose_mulVec_inner _ lam _ _
    (fun _ _ ↦ rfl) v j
/-- Bilinear pairing for `mcvCouplingMatrix`. -/
theorem dotProduct_mcvCouplingMatrix_mulVec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (v : HpBrokenDOF n (fun _ ↦ p) → ℝ) (w : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) :
    v ⬝ᵥ (mcvCouplingMatrix lam hn hmesh p *ᵥ w) = lam * omegaL2Inner
      (TauCeti.W1p.gradient (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) w))
      (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) v) := by
  rw [gradient_hpHomogLeft_sum, hpBrokenToLebesgueL2_eq_sum_basis, omegaL2Inner_symm]
  exact dotProduct_mat_mulVec_inner _ lam _ _
    (fun k u ↦ by rw [mcvCouplingMatrix_mulVec, gradient_hpHomogLeft_sum, omegaL2Inner_symm]) v w

/-- Matrix-vector action of `gkRelaxationMatrix`. -/
theorem gkRelaxationMatrix_mulVec (τ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) (k : HpConformingDOF n (fun _ ↦ p + 1)) :
    (gkRelaxationMatrix τ hn hmesh p *ᵥ w) k = τ * omegaL2Inner
      (TauCeti.W1p.value (psiGKBasis hn hmesh p k))
      (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) := by
  rw [value_psiGK_sum]; exact mat_mulVec_inner _ τ _ _ (fun _ _ ↦ rfl) w k
/-- Bilinear `L^2` pairing for `gkRelaxationMatrix`. -/
theorem dotProduct_gkRelaxationMatrix_mulVec (τ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (u w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    u ⬝ᵥ (gkRelaxationMatrix τ hn hmesh p *ᵥ w) = τ * omegaL2Inner
      (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) u))
      (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) := by
  rw [value_psiGK_sum, value_psiGK_sum]; exact dotProduct_mat_mulVec_inner _ τ _ _
    (fun k v ↦ by rw [gkRelaxationMatrix_mulVec, value_psiGK_sum]) u w
/-- Matrix-vector action of `gkConductivityMatrix`. -/
theorem gkConductivityMatrix_mulVec (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) (k : HpConformingDOF n (fun _ ↦ p + 1)) :
    (gkConductivityMatrix κ hn hmesh p *ᵥ w) k =
      omegaL2Inner (TauCeti.W1p.value (psiGKBasis hn hmesh p k))
          (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) +
        κ ^ 2 * omegaL2Inner (TauCeti.W1p.gradient (psiGKBasis hn hmesh p k))
          (TauCeti.W1p.gradient (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) := by
  rw [Matrix.mulVec, dotProduct, value_psiGK_sum, gradient_psiGK_sum,
    omegaL2Inner_sum_right, omegaL2Inner_sum_right, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by
    simp only [gkConductivityMatrix_apply, omegaL2Inner_smul_right]; ring
/-- Bilinear `H^1` pairing for `gkConductivityMatrix`. -/
theorem dotProduct_gkConductivityMatrix_mulVec (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (u w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    u ⬝ᵥ (gkConductivityMatrix κ hn hmesh p *ᵥ w) =
      omegaL2Inner (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) u))
          (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) +
        κ ^ 2 * omegaL2Inner
          (TauCeti.W1p.gradient (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) u))
          (TauCeti.W1p.gradient (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) := by
  simp only [dotProduct, gkConductivityMatrix_mulVec, value_psiGK_sum, gradient_psiGK_sum,
    omegaL2Inner_sum_left, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [omegaL2Inner_smul_left]; ring
/-- Matrix-vector action of `gkCouplingMatrix`. -/
theorem gkCouplingMatrix_mulVec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) (k : HpConformingDOF n (fun _ ↦ p + 1)) :
    (gkCouplingMatrix lam hn hmesh p *ᵥ w) k = lam * omegaL2Inner
      (TauCeti.W1p.gradient (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) w))
      (TauCeti.W1p.value (psiGKBasis hn hmesh p k)) := by
  rw [gradient_hpHomogLeft_sum, omegaL2Inner_symm]; exact mat_mulVec_inner
    (gkCouplingMatrix lam hn hmesh p) lam _ _
    (fun _ _ ↦ by rw [gkCouplingMatrix_apply, omegaL2Inner_symm]) w k
/-- Transpose matrix-vector action of `gkCouplingMatrix`. -/
theorem gkCouplingMatrix_transpose_mulVec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (v : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) (j : HpHomogLeftDOF n (fun _ ↦ p + 1)) :
    ((gkCouplingMatrix lam hn hmesh p)ᵀ *ᵥ v) j = lam * omegaL2Inner
      (TauCeti.W1p.gradient (phiBasis hn hmesh p j))
      (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) v)) := by
  rw [value_psiGK_sum]; exact mat_transpose_mulVec_inner _ lam _ _ (fun _ _ ↦ rfl) v j
/-- Bilinear pairing for `gkCouplingMatrix`. -/
theorem dotProduct_gkCouplingMatrix_mulVec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (v : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) (w : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) :
    v ⬝ᵥ (gkCouplingMatrix lam hn hmesh p *ᵥ w) = lam * omegaL2Inner
      (TauCeti.W1p.gradient (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) w))
      (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) v)) := by
  rw [gradient_hpHomogLeft_sum, value_psiGK_sum, omegaL2Inner_symm]
  exact dotProduct_mat_mulVec_inner _ lam _ _
    (fun k u ↦ by rw [gkCouplingMatrix_mulVec, gradient_hpHomogLeft_sum, omegaL2Inner_symm]) v w

private lemma omegaL2Inner_value_hpConformingToSobolevH1_pos (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (hd : ∀ i : Fin n, 1 ≤ d i) {w : HpConformingDOF n d → ℝ} (hw : w ≠ 0) :
    0 < omegaL2Inner (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh d w))
      (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh d w)) :=
  lt_of_le_of_ne (omegaL2Inner_self_nonneg _) fun h0 ↦ hw
    ((integral_sq_hpConformingEval_eq_zero_iff hn hmesh d hd w).mp
      (integral_sq_eq_zero_of_toLp_eq_zero ((omegaL2Inner_self_eq_zero_iff _).mp h0.symm)
        (value_hpConformingToSobolevH1_ae hn hmesh d w)))
private lemma omegaL2Inner_value_hpHomogLeftToSobolevH1_pos (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (hd : ∀ i : Fin n, 1 ≤ d i) {w : HpHomogLeftDOF n d → ℝ} (hw : w ≠ 0) :
    0 < omegaL2Inner (TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh d w))
      (TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh d w)) := by
  rw [hpHomogLeftToSobolevH1_def]
  exact omegaL2Inner_value_hpConformingToSobolevH1_pos hn hmesh d hd
    fun h ↦ hw (extendHomogLeftCoeff_injective (h.trans (map_zero _).symm))
private lemma omegaL2Inner_hpBrokenToLebesgueL2_pos
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : Fin n → ℕ)
    {w : HpBrokenDOF n p → ℝ} (hw : w ≠ 0) :
    0 < omegaL2Inner (hpBrokenToLebesgueL2 hmesh p w) (hpBrokenToLebesgueL2 hmesh p w) :=
  lt_of_le_of_ne (omegaL2Inner_self_nonneg _) fun h0 ↦ hw (hpBrokenToLebesgueL2_injective hmesh p
    (((omegaL2Inner_self_eq_zero_iff _).mp h0.symm).trans (map_zero _).symm))

/-- Symmetry of `specificHeatMatrix`. -/
theorem isSymm_specificHeatMatrix (ρ cV : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (specificHeatMatrix ρ cV hn hmesh p).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [specificHeatMatrix_apply, omegaL2Inner_symm]
/-- Positive definiteness of `specificHeatMatrix` for `0 < ρ, cV`. -/
theorem posDef_specificHeatMatrix {ρ cV : ℝ} (hρ : 0 < ρ) (hcV : 0 < cV) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (specificHeatMatrix ρ cV hn hmesh p).PosDef :=
  posDef_of_symm_pos (isSymm_specificHeatMatrix ρ cV hn hmesh p) fun w hw ↦ by
    rw [dotProduct_specificHeatMatrix_mulVec]; exact mul_pos (mul_pos hρ hcV)
      (omegaL2Inner_value_hpHomogLeftToSobolevH1_pos hn hmesh _ (fun _ ↦ by omega) hw)
/-- Symmetry of `negSpecificHeatMatrix`. -/
theorem isSymm_negSpecificHeatMatrix (ρ cV lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (negSpecificHeatMatrix ρ cV lam hn hmesh p).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [negSpecificHeatMatrix_apply, omegaL2Inner_symm]
/-- Negative definiteness of `negSpecificHeatMatrix` for `0 < ρ, cV, λ`. -/
theorem negDef_negSpecificHeatMatrix {ρ cV lam : ℝ} (hρ : 0 < ρ) (hcV : 0 < cV) (hlam : 0 < lam)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {w : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ} (hw : w ≠ 0) :
    star w ⬝ᵥ (negSpecificHeatMatrix ρ cV lam hn hmesh p *ᵥ w) < 0 := by
  rw [star_trivial, dotProduct_negSpecificHeatMatrix_mulVec]
  linarith [mul_pos (mul_pos hlam (mul_pos hρ hcV))
    (omegaL2Inner_value_hpHomogLeftToSobolevH1_pos hn hmesh _ (fun _ ↦ by omega) hw)]
/-- Symmetry of `mcvRelaxationMatrix`. -/
theorem isSymm_mcvRelaxationMatrix (τ : ℝ) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : ℕ) : (mcvRelaxationMatrix τ hmesh p).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [mcvRelaxationMatrix_apply, omegaL2Inner_symm]
/-- Positive definiteness of `mcvRelaxationMatrix` for `0 < τ`. -/
theorem posDef_mcvRelaxationMatrix {τ : ℝ} (hτ : 0 < τ)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (mcvRelaxationMatrix τ hmesh p).PosDef :=
  posDef_of_symm_pos (isSymm_mcvRelaxationMatrix τ hmesh p) fun w hw ↦ by
    rw [dotProduct_mcvRelaxationMatrix_mulVec]
    exact mul_pos hτ (omegaL2Inner_hpBrokenToLebesgueL2_pos hmesh (fun _ ↦ p) hw)
/-- Symmetry of `mcvConductivityMatrix`. -/
theorem isSymm_mcvConductivityMatrix (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : ℕ) : (mcvConductivityMatrix hmesh p).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [mcvConductivityMatrix_apply, omegaL2Inner_symm]
/-- Positive definiteness of `mcvConductivityMatrix`. -/
theorem posDef_mcvConductivityMatrix (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : ℕ) : (mcvConductivityMatrix hmesh p).PosDef :=
  posDef_of_symm_pos (isSymm_mcvConductivityMatrix hmesh p) fun w hw ↦ by
    rw [dotProduct_mcvConductivityMatrix_mulVec]
    exact omegaL2Inner_hpBrokenToLebesgueL2_pos hmesh (fun _ ↦ p) hw
/-- Symmetry of `gkRelaxationMatrix`. -/
theorem isSymm_gkRelaxationMatrix (τ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (gkRelaxationMatrix τ hn hmesh p).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [gkRelaxationMatrix_apply, omegaL2Inner_symm]
/-- Positive definiteness of `gkRelaxationMatrix` for `0 < τ`. -/
theorem posDef_gkRelaxationMatrix {τ : ℝ} (hτ : 0 < τ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (gkRelaxationMatrix τ hn hmesh p).PosDef :=
  posDef_of_symm_pos (isSymm_gkRelaxationMatrix τ hn hmesh p) fun w hw ↦ by
    rw [dotProduct_gkRelaxationMatrix_mulVec]; exact mul_pos hτ
      (omegaL2Inner_value_hpConformingToSobolevH1_pos hn hmesh _ (fun _ ↦ by omega) hw)
/-- Symmetry of `gkConductivityMatrix`. -/
theorem isSymm_gkConductivityMatrix (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (gkConductivityMatrix κ hn hmesh p).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [gkConductivityMatrix_apply, omegaL2Inner_symm]
/-- Positive definiteness of `gkConductivityMatrix` for arbitrary `κ : ℝ`. -/
theorem posDef_gkConductivityMatrix (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (gkConductivityMatrix κ hn hmesh p).PosDef :=
  posDef_of_symm_pos (isSymm_gkConductivityMatrix κ hn hmesh p) fun w hw ↦ by
    rw [dotProduct_gkConductivityMatrix_mulVec]
    have h1 := omegaL2Inner_value_hpConformingToSobolevH1_pos hn hmesh _ (fun _ ↦ by omega) hw
    have h2 : 0 ≤ κ ^ 2 * omegaL2Inner
        (TauCeti.W1p.gradient (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w))
        (TauCeti.W1p.gradient (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) :=
      mul_nonneg (sq_nonneg κ) (omegaL2Inner_self_nonneg _)
    linarith

/-- Full column rank of `mcvCouplingMatrix` whenever `\lambda \ne 0`. -/
theorem mcvCouplingMatrix_mulVec_eq_zero_iff {lam : ℝ} (hlam : lam ≠ 0) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) :
    mcvCouplingMatrix lam hn hmesh p *ᵥ t_vec = 0 ↔ t_vec = 0 := by
  refine ⟨fun hQ ↦ ?_, fun h0 ↦ by rw [h0, Matrix.mulVec_zero]⟩
  let c : HpBrokenDOF n (fun _ ↦ p) → ℝ := hpHomogDerivMap nodes (fun _ ↦ p + 1) t_vec
  have hdot : c ⬝ᵥ (mcvCouplingMatrix lam hn hmesh p *ᵥ t_vec) = 0 := by rw [hQ, dotProduct_zero]
  rw [dotProduct_mcvCouplingMatrix_mulVec, gradient_hpHomogLeftToSobolevH1_eq] at hdot
  have hc0 : c = 0 := hpBrokenToLebesgueL2_injective hmesh (fun _ ↦ p)
    (((omegaL2Inner_self_eq_zero_iff _).mp ((mul_eq_zero.mp hdot).resolve_left hlam)).trans
      (map_zero _).symm)
  exact hpHomogDerivMap_injective hmesh (fun _ ↦ p + 1) (hc0.trans (map_zero _).symm)
/-- Injectivity of `(mcvCouplingMatrix lam hn hmesh p).mulVec` whenever `\lambda \ne 0`. -/
theorem mcvCouplingMatrix_mulVec_injective {lam : ℝ} (hlam : lam ≠ 0) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Function.Injective ((mcvCouplingMatrix lam hn hmesh p).mulVec) := by
  change Function.Injective (mcvCouplingMatrix lam hn hmesh p).mulVecLin
  rw [injective_iff_map_eq_zero]
  exact fun t_vec ht ↦ (mcvCouplingMatrix_mulVec_eq_zero_iff hlam hn hmesh p t_vec).mp ht

private lemma integral_legendrePoly_mul (r s : ℕ) :
    ∫ η in (-1 : ℝ)..1, (legendrePoly r).eval η * (legendrePoly s).eval η =
      if r = s then 2 / (2 * (r : ℝ) + 1) else 0 := by
  split_ifs with hrs
  · subst hrs; have h0 := Polynomial.jacobiNormSq_zero_zero r
    rw [Polynomial.jacobiNormSq_def] at h0
    rwa [show (fun η : ℝ ↦ Polynomial.jacobiWeight 0 0 η *
        (Polynomial.jacobiPoly ℝ 0 0 r).eval η ^ 2) =
        fun η : ℝ ↦ (legendrePoly r).eval η * (legendrePoly r).eval η from
      funext fun η ↦ by rw [Polynomial.jacobiWeight_def, legendrePoly_def]; simp [sq]] at h0
  · rw [show (fun η : ℝ ↦ (legendrePoly r).eval η * (legendrePoly s).eval η) =
        fun η : ℝ ↦ (1 - η) ^ (0 : ℝ) * (1 + η) ^ (0 : ℝ) *
          (Polynomial.jacobiPoly ℝ 0 0 r).eval η * (Polynomial.jacobiPoly ℝ 0 0 s).eval η
        from funext fun η ↦ by simp only [legendrePoly_def, Real.rpow_zero, one_mul, mul_one]]
    exact Polynomial.integral_jacobiPoly_mul_eq_zero (by norm_num) (by norm_num) hrs

private lemma hpBroken_mul_hpConforming_cell_integral (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (c : HpBrokenDOF n (fun _ ↦ p) → ℝ) (w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ)
    (gCell : Fin n → ℝ → ℝ)
    (hg : ∀ j : Fin n, ∀ x ∈ Set.Ioo (nodes j.castSucc) (nodes j.succ),
      hpConformingEval hmesh (fun _ ↦ p + 1) w x =
        gCell j ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ j)).symm x)) :
    omegaL2Inner (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) c)
        (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) =
      ∑ j : Fin n, ((nodes j.succ - nodes j.castSucc) / 2) * ∫ η in (-1 : ℝ)..1,
        (∑ r : Fin (p + 1), c ⟨j, r⟩ * (legendrePoly r.val).eval η) * gCell j η := by
  have hint_oo : IntegrableOn (fun x ↦ hpBrokenEval hmesh (fun _ ↦ p) c x *
      hpConformingEval hmesh (fun _ ↦ p + 1) w x) (Set.Ioo 0 ℓ) :=
    (memLp_hpBrokenEval hmesh (fun _ ↦ p) c).integrable_mul
      ((continuous_hpConformingEval hmesh (fun _ ↦ p + 1) w).continuousOn
        |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
          Set.Ioo_subset_Icc_self 2)
  have hint_ioc := hint_oo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hinner_eq : omegaL2Inner (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) c)
      (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) =
      ∫ x in Set.Ioo 0 ℓ, hpBrokenEval hmesh (fun _ ↦ p) c x *
        hpConformingEval hmesh (fun _ ↦ p + 1) w x := by
    rw [omegaL2Inner_def]; refine integral_congr_ae ?_
    filter_upwards [hpBrokenToLebesgueL2_ae hmesh (fun _ ↦ p) c,
      value_hpConformingToSobolevH1_ae hn hmesh (fun _ ↦ p + 1) w] with x hc hw; rw [hc, hw]
  rw [hinner_eq, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← hmesh.isIntervalSubdivision.iUnion_Ioc_castSucc_succ,
    integral_iUnion_fintype (fun _ ↦ measurableSet_Ioc)
      (fun _ _ hij ↦ Order.pairwiseDisjoint_Ioc_castSucc_succ
        hmesh.isIntervalSubdivision.monotone trivial trivial hij)
      fun j ↦ hint_ioc.mono_set (Set.Ioc_subset_Ioc
        (hmesh.isIntervalSubdivision.mem_Icc j.castSucc).1
        (hmesh.isIntervalSubdivision.mem_Icc j.succ).2)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    show ∫ x in Set.Ioo (nodes j.castSucc) (nodes j.succ),
      hpBrokenEval hmesh (fun _ ↦ p) c x * hpConformingEval hmesh (fun _ ↦ p + 1) w x =
      ∫ x in Set.Ioo (nodes j.castSucc) (nodes j.succ),
        (∑ r : Fin (p + 1), c ⟨j, r⟩ * (legendrePoly r.val).eval
          ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ j)).symm x)) *
          gCell j ((elementAffineEquiv (hmesh.apply_castSucc_lt_succ j)).symm x) from
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [hpBrokenEval_on_Ioo hmesh (fun _ ↦ p) c j hx, hg j x hx],
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (hmesh.apply_castSucc_lt_succ j).le,
    integral_elementMap (hmesh.apply_castSucc_lt_succ j)]
  congr 1; exact intervalIntegral.integral_congr fun η _ ↦ by
    simp only [symm_elementAffineEquiv_elementMap]

private lemma legendre_moment_peel {p : ℕ} (f : ℕ → ℝ)
    (hbub : ∀ m : ℕ, m < p → f (m + 2) = f m) (htop : f (p + 1) = 0) (heq : f 0 = f 1) :
    ∀ s : ℕ, s ≤ p + 1 → f s = 0 := by
  have hconst : ∀ s : ℕ, s ≤ p + 1 → f s = f 0 := fun s ↦ by
    induction s using Nat.strong_induction_on with
    | ind s ihs =>
      intro hs; rcases s with _ | _ | m
      · rfl
      · exact heq.symm
      · exact (hbub m (by omega)).trans (ihs m (by omega) (by omega))
  exact fun s hs ↦ (hconst s hs).trans ((hconst (p + 1) le_rfl).symm.trans htop)

private lemma hpBroken_legendre_moment {n p : ℕ} (c : HpBrokenDOF n (fun _ ↦ p) → ℝ)
    (i : Fin n) (s : ℕ) :
    ∫ η in (-1 : ℝ)..1,
        (∑ r : Fin (p + 1), c ⟨i, r⟩ * (legendrePoly r.val).eval η) * (legendrePoly s).eval η =
      if hs : s < p + 1 then c ⟨i, ⟨s, hs⟩⟩ * (2 / (2 * (s : ℝ) + 1)) else 0 := by
  rw [show (fun η : ℝ ↦ (∑ r : Fin (p + 1), c ⟨i, r⟩ * (legendrePoly r.val).eval η) *
      (legendrePoly s).eval η) = fun η ↦ ∑ r : Fin (p + 1),
      c ⟨i, r⟩ * ((legendrePoly r.val).eval η * (legendrePoly s).eval η) from funext fun η ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring,
    intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_legendrePoly_mul]
    by_cases hs : s < p + 1
    · rw [Finset.sum_eq_single ⟨s, hs⟩]
      · simp only [hs, ↓reduceDIte, ↓reduceIte]
      · intro r _ hne; have hval : r.val ≠ s := fun heq ↦ hne (Fin.ext heq); simp [hval]
      · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
    · simp only [hs, ↓reduceDIte]
      exact Finset.sum_eq_zero fun r _ ↦ by
        have hr : r.val ≠ s := fun heq ↦ hs (heq ▸ r.isLt); simp [hr]
  · exact fun r _ ↦ (continuous_const.mul ((legendrePoly r.val).continuous.mul
      (legendrePoly s).continuous)).intervalIntegrable _ _

/-- Full column rank of `gkCouplingMatrix` whenever `\lambda \ne 0`. -/
theorem gkCouplingMatrix_mulVec_eq_zero_iff {lam : ℝ} (hlam : lam ≠ 0) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_vec : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ) :
    gkCouplingMatrix lam hn hmesh p *ᵥ t_vec = 0 ↔ t_vec = 0 := by
  refine ⟨fun hQ ↦ ?_, fun h0 ↦ by rw [h0, Matrix.mulVec_zero]⟩
  let c : HpBrokenDOF n (fun _ ↦ p) → ℝ := hpHomogDerivMap nodes (fun _ ↦ p + 1) t_vec
  have hgrad := gradient_hpHomogLeftToSobolevH1_eq hn hmesh (fun _ ↦ p + 1) t_vec
  have horth : ∀ k : HpConformingDOF n (fun _ ↦ p + 1),
      omegaL2Inner (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) c)
        (TauCeti.W1p.value (psiGKBasis hn hmesh p k)) = 0 := fun k ↦ by
    have hk := congrFun hQ k; rw [gkCouplingMatrix_mulVec, hgrad, Pi.zero_apply] at hk
    exact (mul_eq_zero.mp hk).resolve_left hlam
  let P : Fin n → ℝ → ℝ := fun i η ↦ ∑ r : Fin (p + 1), c ⟨i, r⟩ * (legendrePoly r.val).eval η
  let a : Fin n → ℕ → ℝ := fun i s ↦
    if hs : s < p + 1 then c ⟨i, ⟨s, hs⟩⟩ * (2 / (2 * (s : ℝ) + 1)) else 0
  have hint_P (i : Fin n) (s : ℕ) :
      IntervalIntegrable (fun η ↦ P i η * (legendrePoly s).eval η) volume (-1) 1 :=
    ((continuous_finsetSum _ fun r _ ↦ continuous_const.mul
      (legendrePoly r.val).continuous).mul (legendrePoly s).continuous).intervalIntegrable _ _
  have hbub : ∀ i : Fin n, ∀ m : ℕ, m < p → a i (m + 2) = a i m := fun i m hm ↦ by
    let m' : Fin ((p + 1) - 1) := ⟨m, hm⟩
    let k : HpConformingDOF n (fun _ ↦ p + 1) := Sum.inr ⟨i, m'⟩
    let ek : HpConformingDOF n (fun _ ↦ p + 1) → ℝ := Pi.single k 1
    have hcell := hpBroken_mul_hpConforming_cell_integral hn hmesh p c ek
      (fun j η ↦ if j = i then (hierShapePoly (m + 2)).eval η else 0) fun j x hx ↦ by
        rw [hpConformingEval_on_cell hmesh (fun _ ↦ p + 1) ek j (Set.Ioo_subset_Icc_self hx)]
        dsimp only; let η := (elementAffineEquiv (hmesh.apply_castSucc_lt_succ j)).symm x
        change ek (Sum.inl j.castSucc) * externalShape₁ η + ek (Sum.inl j.succ) * externalShape₂ η +
          ∑ r : Fin ((p + 1) - 1), ek (Sum.inr ⟨j, r⟩) * (hierShapePoly (r.val + 2)).eval η = _
        rw [show ek (Sum.inl j.castSucc) * externalShape₁ η +
          ek (Sum.inl j.succ) * externalShape₂ η = 0 by simp [ek, k], zero_add]
        split_ifs with hji
        · subst hji; rw [Finset.sum_eq_single m']
          · simp [ek, k, m', η]
          · intro r _ hr; have hne : (⟨j, r⟩ : Σ i : Fin n, Fin ((p + 1) - 1)) ≠ ⟨j, m'⟩ :=
              fun h ↦ hr (eq_of_heq (Sigma.ext_iff.mp h).2); simp [ek, k, hne]
          · exact fun hmem ↦ (hmem (Finset.mem_univ m')).elim
        · exact Finset.sum_eq_zero fun r _ ↦ by
            have hne : (⟨j, r⟩ : Σ i : Fin n, Fin ((p + 1) - 1)) ≠ ⟨i, m'⟩ :=
              fun h ↦ hji (congrArg Sigma.fst h); simp [ek, k, hne]
    have h0 := horth k; rw [psiGKBasis_def, hcell, Finset.sum_eq_single i] at h0
    · simp only [↓reduceIte] at h0
      have hint0 := (mul_eq_zero.mp h0).resolve_left
        (div_pos (sub_pos.mpr (hmesh.apply_castSucc_lt_succ i)) two_pos).ne'
      rw [show (fun η : ℝ ↦ P i η * (hierShapePoly (m + 2)).eval η) = fun η ↦
          (1 / Real.sqrt (2 * (2 * ((m : ℝ) + 3) - 3))) *
            (P i η * (legendrePoly (m + 2)).eval η - P i η * (legendrePoly m).eval η) from
        funext fun η ↦ by rw [hierShapePoly_add_two, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub]; ring, intervalIntegral.integral_const_mul] at hint0
      have hdiff0 := (mul_eq_zero.mp hint0).resolve_left
        (one_div_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne')
      rw [intervalIntegral.integral_sub (hint_P i (m + 2)) (hint_P i m),
        hpBroken_legendre_moment, hpBroken_legendre_moment] at hdiff0; linarith
    · exact fun j _ hji ↦ by simp [hji]
    · exact fun hmem ↦ (hmem (Finset.mem_univ i)).elim
  have hcell_zero : ∀ k : ℕ, (hk : k < n) → ∀ r : Fin (p + 1), c ⟨⟨k, hk⟩, r⟩ = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; let i : Fin n := ⟨k, hk⟩
      let v : HpConformingDOF n (fun _ ↦ p + 1) := Sum.inl i.castSucc
      let ev : HpConformingDOF n (fun _ ↦ p + 1) → ℝ := Pi.single v 1
      have hcell := hpBroken_mul_hpConforming_cell_integral hn hmesh p c ev
        (fun j η ↦ if i.castSucc = j.castSucc then externalShape₁ η
          else if i.castSucc = j.succ then externalShape₂ η else 0) fun j x hx ↦ by
          rw [hpConformingEval_on_cell hmesh (fun _ ↦ p + 1) ev j (Set.Ioo_subset_Icc_self hx)]
          dsimp only; let η := (elementAffineEquiv (hmesh.apply_castSucc_lt_succ j)).symm x
          change ev (Sum.inl j.castSucc) * externalShape₁ η +
            ev (Sum.inl j.succ) * externalShape₂ η +
            ∑ r : Fin ((p + 1) - 1), ev (Sum.inr ⟨j, r⟩) * (hierShapePoly (r.val + 2)).eval η = _
          rw [Finset.sum_eq_zero fun r _ ↦ by simp [ev, v], add_zero,
            show ev (Sum.inl j.castSucc) = if i.castSucc = j.castSucc then 1 else 0 by
              simp [ev, v, Pi.single_apply, eq_comm],
            show ev (Sum.inl j.succ) = if i.castSucc = j.succ then 1 else 0 by
              simp [ev, v, Pi.single_apply, eq_comm]]
          by_cases h1eq : i.castSucc = j.castSucc
          · simp [h1eq, Fin.castSucc_lt_succ.ne, η]
          · by_cases h2eq : i.castSucc = j.succ
            · simp [h2eq, Fin.castSucc_lt_succ.ne.symm, η]
            · simp [h1eq, h2eq]
      have h0 := horth v; rw [psiGKBasis_def, hcell, Finset.sum_eq_single i] at h0
      · simp only [↓reduceIte] at h0
        have hint0 := (mul_eq_zero.mp h0).resolve_left
          (div_pos (sub_pos.mpr (hmesh.apply_castSucc_lt_succ i)) two_pos).ne'
        rw [show (fun η : ℝ ↦ P i η * externalShape₁ η) = fun η ↦ (1 / 2 : ℝ) *
            (P i η * (legendrePoly 0).eval η - P i η * (legendrePoly 1).eval η) from funext fun η ↦
          by rw [externalShape₁_def, legendrePoly_def, legendrePoly_def,
            Polynomial.jacobiPoly_zero, Polynomial.jacobiPoly_one]; simp; ring,
          intervalIntegral.integral_const_mul] at hint0
        have hhalf0 := (mul_eq_zero.mp hint0).resolve_left (by norm_num)
        rw [intervalIntegral.integral_sub (hint_P i 0) (hint_P i 1),
          hpBroken_legendre_moment, hpBroken_legendre_moment] at hhalf0
        have ha0 := legendre_moment_peel (a i) (hbub i) (by simp [a]) (sub_eq_zero.mp hhalf0)
        intro r; have har := ha0 r.val (by omega)
        simp only [a, r.isLt, ↓reduceDIte] at har
        exact (mul_eq_zero.mp har).resolve_right (by positivity)
      · intro j _ hji
        by_cases hjlt : j.val < k
        · have hj0 : ∀ r : Fin (p + 1), c ⟨j, r⟩ = 0 := ih j.val hjlt j.isLt
          rw [show (fun η : ℝ ↦ (∑ r : Fin (p + 1), c ⟨j, r⟩ * (legendrePoly r.val).eval η) *
              (if i.castSucc = j.castSucc then externalShape₁ η
                else if i.castSucc = j.succ then externalShape₂ η else 0)) = fun _ ↦ 0 from
            funext fun η ↦ by simp [hj0], intervalIntegral.integral_zero, mul_zero]
        · have hne1 : i.castSucc ≠ j.castSucc :=
            fun h ↦ hji (Fin.ext (by have := congrArg Fin.val h; simpa using this.symm))
          have hne2 : i.castSucc ≠ j.succ := fun h ↦ by
            have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ, i] at hv
            omega
          simp [hne1, hne2]
      · exact fun hmem ↦ (hmem (Finset.mem_univ i)).elim
  have hc0 : c = 0 := by ext ⟨i, r⟩; exact hcell_zero i.val i.isLt r
  exact hpHomogDerivMap_injective hmesh (fun _ ↦ p + 1) (hc0.trans (map_zero _).symm)

/-- Injectivity of `(gkCouplingMatrix lam hn hmesh p).mulVec` whenever `\lambda \ne 0`. -/
theorem gkCouplingMatrix_mulVec_injective {lam : ℝ} (hlam : lam ≠ 0) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Function.Injective ((gkCouplingMatrix lam hn hmesh p).mulVec) := by
  change Function.Injective (gkCouplingMatrix lam hn hmesh p).mulVecLin
  rw [injective_iff_map_eq_zero]
  exact fun t_vec ht ↦ (gkCouplingMatrix_mulVec_eq_zero_iff hlam hn hmesh p t_vec).mp ht

end SpatialMatrices

end Papers.arxiv_2209_08525
end
