module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Lämmel, Vladimir Shikhman,
   "Global aspects of the continuous reformulation for cardinality-constrained optimization
   problems", arXiv:2212.13422, https://arxiv.org/abs/2212.13422. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13422.Regularized
public import PaperLib.Optimization.CardinalityConstrained.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Comparison with the Original Continuous Reformulation

Formalization of Section 4 of Lämmel and Shikhman ("Global aspects of the continuous
reformulation for cardinality-constrained optimization problems", arXiv:2212.13422), comparing
the regularized continuous reformulation $\mathcal{R}(c, \varepsilon)$ with the unregularized
original continuous reformulation $(1) = \mathcal{R}(0, 0)$ via a direct bridge to
`PaperLib.Optimization.CardinalityConstrained.Basic`, all proved in Lean with standard axioms.

## Main declarations

- **Canonical cardinality-relaxation bridge**: `pairEquivProd`, `CCOP.baseConstraintSet`,
  `CCOP.feasibleSet_eq_cardFeasibleSet`,
  `CCOP.isRegFeasible_zero_iff_mem_cardRelaxFeasibleSet`,
  `CCOP.regFeasibleSet_zero_eq_preimage_cardRelaxFeasibleSet`,
  `CCOP.isMinOn_origRelax_iff_isMinOn_cardRelaxFeasibleSet`,
  `CCOP.isLocalMinOn_origRelax_iff_isLocalMinOn_cardRelaxFeasibleSet`.
- **Minimizer correspondence for $(1) = \mathcal{R}(0, 0)$ (Proposition 1)**:
  `CCOP.exists_origRelax_isMinOn_of_ccop_isMinOn`,
  `CCOP.exists_origRelax_isLocalMinOn_of_ccop_isLocalMinOn`,
  `CCOP.unique_origRelax_y_of_l0Norm_eq_s`,
  `CCOP.unique_origRelax_isMinOn_of_l0Norm_eq_s`,
  `CCOP.unique_origRelax_isLocalMinOn_of_l0Norm_eq_s`,
  `CCOP.ccop_isMinOn_of_origRelax_isMinOn`,
  `CCOP.ccop_isLocalMinOn_of_origRelax_isLocalMinOn_of_l0Norm_eq_s`.
- **Stationarity equivalence for $(1)$ (Proposition 2)**:
  `CCOP.isTStationary_origRelax_iff_isMStationary`.
- **Intrinsic degeneracy of $(1)$ (Proposition 3)**:
  `CCOP.not_isNondegenerateTStat_origRelax`.
- **Continuum of degenerate T-stationary points (Example 2)**:
  `example2CCOP`, `example2CCOP_def`, `example2_mStationary_points`,
  `example2_origRelax_continuum_tStat`.

## Source correspondence

- Section 4 (Proposition 1 / `cor:min-old`, Burdakov et al. 2016):
  `CCOP.exists_origRelax_isMinOn_of_ccop_isMinOn`,
  `CCOP.exists_origRelax_isLocalMinOn_of_ccop_isLocalMinOn`,
  `CCOP.unique_origRelax_y_of_l0Norm_eq_s`,
  `CCOP.unique_origRelax_isMinOn_of_l0Norm_eq_s`,
  `CCOP.unique_origRelax_isLocalMinOn_of_l0Norm_eq_s`,
  `CCOP.ccop_isMinOn_of_origRelax_isMinOn`,
  `CCOP.ccop_isLocalMinOn_of_origRelax_isLocalMinOn_of_l0Norm_eq_s`.
- Section 4 (Proposition 2, Lämmel–Shikhman MPOC):
  `CCOP.isTStationary_origRelax_iff_isMStationary`.
- Section 4 (Proposition 3 / `prop:deg`, Lämmel–Shikhman MPOC):
  `CCOP.not_isNondegenerateTStat_origRelax`.
- Section 4 (Example 2, continuum of T-stationary points):
  `example2CCOP`, `example2_mStationary_points`, `example2_origRelax_continuum_tStat`.

## Formalization Notes

None.
-/

public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2212_13422

/-! ### 1. Canonical Bridge and Minimizers of `(1)` (Proposition 1) -/

/-- Continuous linear equivalence identifying `PairSpace n` with
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def pairEquivProd (n : ℕ) :
    PairSpace n ≃L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) where
  toFun := fun z ↦ (fstVec z, sndVec z)
  invFun := fun p ↦ pairVec p.1 p.2
  left_inv := pairVec_fstVec_sndVec
  right_inv := fun ⟨x, y⟩ ↦ by simp
  map_add' := fun z₁ z₂ ↦ Prod.ext ((fstVecL n).map_add z₁ z₂) ((sndVecL n).map_add z₁ z₂)
  map_smul' := fun r z ↦ Prod.ext ((fstVecL n).map_smul r z) ((sndVecL n).map_smul r z)
  continuous_toFun := (fstVecL n).continuous.prodMk (sndVecL n).continuous
  continuous_invFun := by
    have h : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        pairVec p.1 p.2) = fun p ↦ inlPairL n p.1 + inrPairL n p.2 := by
      ext p k; rcases k with i | i <;> simp
    rw [h]
    exact ((inlPairL n).continuous.comp continuous_fst).add
      ((inrPairL n).continuous.comp continuous_snd)

@[simp] theorem pairEquivProd_apply {n : ℕ} (z : PairSpace n) :
    pairEquivProd n z = (fstVec z, sndVec z) := rfl

@[simp] theorem pairEquivProd_symm_apply {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (pairEquivProd n).symm p = pairVec p.1 p.2 := rfl

namespace CCOP

section OriginalMinimizers
variable {n : ℕ} {P Q : Type*}

/-- The equality- and inequality-constrained base set
$\Omega = \{x \in \mathbb{R}^n \mid \forall p,\, h_p(x) = 0 \land \forall q,\, g_q(x) \ge 0\}$
before imposing the cardinality constraint $\|x\|_0 \le s$. -/
@[expose] def baseConstraintSet (C : CCOP n P Q) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ p, C.h p x = 0) ∧ (∀ q, 0 ≤ C.g q x)}

theorem baseConstraintSet_def (C : CCOP n P Q) :
    C.baseConstraintSet = {x | (∀ p, C.h p x = 0) ∧ (∀ q, 0 ≤ C.g q x)} := rfl

@[simp, grind =] theorem mem_baseConstraintSet_iff (C : CCOP n P Q)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ C.baseConstraintSet ↔ (∀ p, C.h p x = 0) ∧ (∀ q, 0 ≤ C.g q x) := Iff.rfl

/-- `C.feasibleSet` coincides with `Optimization.cardFeasibleSet C.baseConstraintSet C.s`. -/
theorem feasibleSet_eq_cardFeasibleSet (C : CCOP n P Q) :
    C.feasibleSet = Optimization.cardFeasibleSet C.baseConstraintSet C.s := by
  ext x
  simp [mem_feasibleSet_iff, isFeasible_iff, and_assoc]

/-- Feasibility of `(x, y)` for `(1) = R(0, 0)` coincides with membership in
`Optimization.cardRelaxFeasibleSet C.baseConstraintSet C.s`. -/
theorem isRegFeasible_zero_iff_mem_cardRelaxFeasibleSet (C : CCOP n P Q)
    (x y : EuclideanSpace ℝ (Fin n)) :
    C.IsRegFeasible 0 x y ↔
      (x, y) ∈ Optimization.cardRelaxFeasibleSet C.baseConstraintSet C.s := by
  rw [isRegFeasible_iff, Optimization.mem_cardRelaxFeasibleSet_iff,
    Optimization.mem_cardRelaxBaseSet_iff, mem_baseConstraintSet_iff,
    Optimization.mem_cardRelaxAuxSet_iff, Optimization.hadamardProd_eq_zero_iff,
    Fintype.card_fin]
  simp only [add_zero]
  tauto

/-- `C.regFeasibleSet 0` is the preimage of `Optimization.cardRelaxFeasibleSet` under
`pairEquivProd n`. -/
theorem regFeasibleSet_zero_eq_preimage_cardRelaxFeasibleSet (C : CCOP n P Q) :
    C.regFeasibleSet 0 =
      pairEquivProd n ⁻¹' Optimization.cardRelaxFeasibleSet C.baseConstraintSet C.s := by
  ext z
  rw [mem_regFeasibleSet_iff, Set.mem_preimage, pairEquivProd_apply,
    isRegFeasible_zero_iff_mem_cardRelaxFeasibleSet]

/-- Global minimality for `(1) = R(0, 0)` on `PairSpace n` is equivalent to global minimality
on `Optimization.cardRelaxFeasibleSet C.baseConstraintSet C.s`. -/
theorem isMinOn_origRelax_iff_isMinOn_cardRelaxFeasibleSet (C : CCOP n P Q)
    (x y : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (C.regObj 0) (C.regFeasibleSet 0) (pairVec x y) ↔
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ C.f p.1)
        (Optimization.cardRelaxFeasibleSet C.baseConstraintSet C.s) (x, y) := by
  constructor
  · intro hmin p hp
    have hmem : pairVec p.1 p.2 ∈ C.regFeasibleSet 0 := by
      rw [C.regFeasibleSet_zero_eq_preimage_cardRelaxFeasibleSet]
      simpa using hp
    simpa [regObj_apply] using hmin hmem
  · intro hmin z hz
    rw [C.regFeasibleSet_zero_eq_preimage_cardRelaxFeasibleSet] at hz
    simpa [regObj_apply] using hmin hz

/-- Local minimality for `(1) = R(0, 0)` on `PairSpace n` is equivalent to local minimality
on `Optimization.cardRelaxFeasibleSet C.baseConstraintSet C.s`. -/
theorem isLocalMinOn_origRelax_iff_isLocalMinOn_cardRelaxFeasibleSet (C : CCOP n P Q)
    (x y : EuclideanSpace ℝ (Fin n)) :
    IsLocalMinOn (C.regObj 0) (C.regFeasibleSet 0) (pairVec x y) ↔
      IsLocalMinOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ C.f p.1)
        (Optimization.cardRelaxFeasibleSet C.baseConstraintSet C.s) (x, y) := by
  let e := pairEquivProd n
  constructor
  · intro hmin
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    have hmin' : ∀ᶠ z in 𝓝 (e.symm (x, y)),
        z ∈ C.regFeasibleSet 0 → C.regObj 0 (e.symm (x, y)) ≤ C.regObj 0 z := by
      simpa only [e, pairEquivProd_symm_apply] using hmin
    filter_upwards [e.symm.continuous.continuousAt.tendsto.eventually hmin'] with p hp hpf
    have hmem : e.symm p ∈ C.regFeasibleSet 0 := by
      rw [C.regFeasibleSet_zero_eq_preimage_cardRelaxFeasibleSet, Set.mem_preimage]
      simpa only [e, ContinuousLinearEquiv.apply_symm_apply] using hpf
    simpa only [e, pairEquivProd_symm_apply, regObj_apply, fstVec_pairVec,
      inner_zero_left, add_zero] using hp hmem
  · intro hmin
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    have hmin' : ∀ᶠ p in 𝓝 (e (pairVec x y)),
        p ∈ Optimization.cardRelaxFeasibleSet C.baseConstraintSet C.s →
          C.f (e (pairVec x y)).1 ≤ C.f p.1 := by
      simpa only [e, pairEquivProd_apply, fstVec_pairVec, sndVec_pairVec] using hmin
    filter_upwards [e.continuous.continuousAt.tendsto.eventually hmin'] with z hz hzf
    have hmem : e z ∈ Optimization.cardRelaxFeasibleSet C.baseConstraintSet C.s := by
      rwa [C.regFeasibleSet_zero_eq_preimage_cardRelaxFeasibleSet, Set.mem_preimage] at hzf
    simpa only [e, pairEquivProd_apply, fstVec_pairVec, regObj_apply,
      inner_zero_left, add_zero] using hz hmem

/-- **Proposition 1(a) (global minimizers)**: if `xBar` is a feasible global minimizer of CCOP,
there exists `yBar` such that `(xBar, yBar)` is a feasible global minimizer of
`(1) = R(0, 0)`. -/
theorem exists_origRelax_isMinOn_of_ccop_isMinOn {C : CCOP n P Q}
    {xBar : EuclideanSpace ℝ (Fin n)} (hx : C.IsFeasible xBar)
    (hmin : IsMinOn C.f C.feasibleSet xBar) :
    ∃ yBar : EuclideanSpace ℝ (Fin n),
      C.IsRegFeasible 0 xBar yBar ∧
        IsMinOn (C.regObj 0) (C.regFeasibleSet 0) (pairVec xBar yBar) := by
  rw [← C.mem_feasibleSet_iff, C.feasibleSet_eq_cardFeasibleSet] at hx
  rw [C.feasibleSet_eq_cardFeasibleSet] at hmin
  obtain ⟨yBar, hyBar, hyMin⟩ :=
    (Optimization.isMinOn_cardFeasibleSet_iff_exists_isMinOn_cardRelaxFeasibleSet
      C.baseConstraintSet C.s C.f xBar).1 ⟨hx, hmin⟩
  exact ⟨yBar, (C.isRegFeasible_zero_iff_mem_cardRelaxFeasibleSet xBar yBar).2 hyBar,
    (C.isMinOn_origRelax_iff_isMinOn_cardRelaxFeasibleSet xBar yBar).2 hyMin⟩

/-- **Proposition 1(a) (local minimizers)**: if `xBar` is a feasible local minimizer of CCOP,
there exists `yBar` such that `(xBar, yBar)` is a feasible local minimizer of `(1) = R(0, 0)`. -/
theorem exists_origRelax_isLocalMinOn_of_ccop_isLocalMinOn {C : CCOP n P Q}
    {xBar : EuclideanSpace ℝ (Fin n)} (hx : C.IsFeasible xBar)
    (hmin : IsLocalMinOn C.f C.feasibleSet xBar) :
    ∃ yBar : EuclideanSpace ℝ (Fin n),
      C.IsRegFeasible 0 xBar yBar ∧
        IsLocalMinOn (C.regObj 0) (C.regFeasibleSet 0) (pairVec xBar yBar) := by
  let yBar := Optimization.cardIndicatorAux xBar
  have hx' : xBar ∈ Optimization.cardFeasibleSet C.baseConstraintSet C.s := by
    rwa [← C.feasibleSet_eq_cardFeasibleSet, C.mem_feasibleSet_iff]
  have hyBar : C.IsRegFeasible 0 xBar yBar :=
    (C.isRegFeasible_zero_iff_mem_cardRelaxFeasibleSet xBar yBar).2
      (Optimization.mem_cardBinaryFeasibleSet_cardIndicatorAux hx').1
  refine ⟨yBar, hyBar, ?_⟩
  rw [C.isLocalMinOn_origRelax_iff_isLocalMinOn_cardRelaxFeasibleSet,
    IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  rw [C.feasibleSet_eq_cardFeasibleSet, IsLocalMinOn, IsMinFilter,
    eventually_nhdsWithin_iff] at hmin
  filter_upwards [(continuous_fst.continuousAt (x := (xBar, yBar))).tendsto.eventually
      hmin] with p hp hpf
  exact hp (Optimization.l0Norm_le_of_mem_cardRelaxFeasibleSet hpf)

/-- **Proposition 1(a) (uniqueness of `yBar` when `‖xBar‖₀ = s`)**: if `C.IsFeasible xBar` and
`xBar.l0Norm = C.s`, then there exists a unique `yBar` with `C.IsRegFeasible 0 xBar yBar`. -/
theorem unique_origRelax_y_of_l0Norm_eq_s {C : CCOP n P Q}
    {xBar : EuclideanSpace ℝ (Fin n)} (hx : C.IsFeasible xBar) (hl0 : xBar.l0Norm = C.s) :
    ∃! yBar : EuclideanSpace ℝ (Fin n), C.IsRegFeasible 0 xBar yBar := by
  have hx' : xBar ∈ Optimization.cardFeasibleSet C.baseConstraintSet C.s := by
    rwa [← C.feasibleSet_eq_cardFeasibleSet, C.mem_feasibleSet_iff]
  refine ⟨Optimization.cardIndicatorAux xBar,
    (C.isRegFeasible_zero_iff_mem_cardRelaxFeasibleSet xBar _).2
      (Optimization.mem_cardBinaryFeasibleSet_cardIndicatorAux hx').1, fun y hy ↦ ?_⟩
  exact Optimization.eq_cardIndicatorAux_of_l0Norm_eq
    ((C.isRegFeasible_zero_iff_mem_cardRelaxFeasibleSet xBar y).1 hy) hl0

/-- **Proposition 1(a) (unique global-minimizer partner when `‖xBar‖₀ = s`)**: if `xBar` is a
feasible global minimizer of CCOP with `xBar.l0Norm = C.s`, there is a unique `yBar` making
`(xBar, yBar)` a feasible global minimizer of `(1) = R(0, 0)`. -/
theorem unique_origRelax_isMinOn_of_l0Norm_eq_s {C : CCOP n P Q}
    {xBar : EuclideanSpace ℝ (Fin n)} (hx : C.IsFeasible xBar) (hl0 : xBar.l0Norm = C.s)
    (hmin : IsMinOn C.f C.feasibleSet xBar) :
    ∃! yBar : EuclideanSpace ℝ (Fin n),
      C.IsRegFeasible 0 xBar yBar ∧
        IsMinOn (C.regObj 0) (C.regFeasibleSet 0) (pairVec xBar yBar) := by
  obtain ⟨yBar, hyf, hymin⟩ := C.exists_origRelax_isMinOn_of_ccop_isMinOn hx hmin
  obtain ⟨_, _, huniq⟩ := C.unique_origRelax_y_of_l0Norm_eq_s hx hl0
  exact ⟨yBar, ⟨hyf, hymin⟩, fun y' hy' ↦ (huniq y' hy'.1).trans (huniq yBar hyf).symm⟩

/-- **Proposition 1(a) (unique local-minimizer partner when `‖xBar‖₀ = s`)**: if `xBar` is a
feasible local minimizer of CCOP with `xBar.l0Norm = C.s`, there is a unique `yBar` making
`(xBar, yBar)` a feasible local minimizer of `(1) = R(0, 0)`. -/
theorem unique_origRelax_isLocalMinOn_of_l0Norm_eq_s {C : CCOP n P Q}
    {xBar : EuclideanSpace ℝ (Fin n)} (hx : C.IsFeasible xBar) (hl0 : xBar.l0Norm = C.s)
    (hmin : IsLocalMinOn C.f C.feasibleSet xBar) :
    ∃! yBar : EuclideanSpace ℝ (Fin n),
      C.IsRegFeasible 0 xBar yBar ∧
        IsLocalMinOn (C.regObj 0) (C.regFeasibleSet 0) (pairVec xBar yBar) := by
  obtain ⟨yBar, hyf, hymin⟩ := C.exists_origRelax_isLocalMinOn_of_ccop_isLocalMinOn hx hmin
  obtain ⟨_, _, huniq⟩ := C.unique_origRelax_y_of_l0Norm_eq_s hx hl0
  exact ⟨yBar, ⟨hyf, hymin⟩, fun y' hy' ↦ (huniq y' hy'.1).trans (huniq yBar hyf).symm⟩

/-- **Proposition 1(b) (global minimizers)**: if `(xBar, yBar)` is a feasible global minimizer
of `(1) = R(0, 0)`, then `xBar` is a feasible global minimizer of CCOP (holding even without
assuming `xBar.l0Norm = C.s`). -/
theorem ccop_isMinOn_of_origRelax_isMinOn {C : CCOP n P Q}
    {xBar yBar : EuclideanSpace ℝ (Fin n)} (hf : C.IsRegFeasible 0 xBar yBar)
    (hmin : IsMinOn (C.regObj 0) (C.regFeasibleSet 0) (pairVec xBar yBar)) :
    C.IsFeasible xBar ∧ IsMinOn C.f C.feasibleSet xBar := by
  rw [← C.mem_feasibleSet_iff, C.feasibleSet_eq_cardFeasibleSet]
  exact (Optimization.isMinOn_cardFeasibleSet_iff_exists_isMinOn_cardRelaxFeasibleSet
    C.baseConstraintSet C.s C.f xBar).2
    ⟨yBar, (C.isRegFeasible_zero_iff_mem_cardRelaxFeasibleSet xBar yBar).1 hf,
      (C.isMinOn_origRelax_iff_isMinOn_cardRelaxFeasibleSet xBar yBar).1 hmin⟩

/-- **Proposition 1(b) (local minimizers)**: if `(xBar, yBar)` is a feasible local minimizer of
`(1) = R(0, 0)` with `xBar.l0Norm = C.s`, then `xBar` is a feasible local minimizer of CCOP. -/
theorem ccop_isLocalMinOn_of_origRelax_isLocalMinOn_of_l0Norm_eq_s {C : CCOP n P Q}
    {xBar yBar : EuclideanSpace ℝ (Fin n)} (hf : C.IsRegFeasible 0 xBar yBar)
    (hl0 : xBar.l0Norm = C.s)
    (hmin : IsLocalMinOn (C.regObj 0) (C.regFeasibleSet 0) (pairVec xBar yBar)) :
    C.IsFeasible xBar ∧ IsLocalMinOn C.f C.feasibleSet xBar := by
  have hmem := (C.isRegFeasible_zero_iff_mem_cardRelaxFeasibleSet xBar yBar).1 hf
  have hx := Optimization.l0Norm_le_of_mem_cardRelaxFeasibleSet hmem
  rw [← C.feasibleSet_eq_cardFeasibleSet, C.mem_feasibleSet_iff] at hx
  rw [C.feasibleSet_eq_cardFeasibleSet]
  exact ⟨hx, Optimization.isLocalMinOn_cardFeasibleSet_of_isLocalMinOn_cardRelaxFeasibleSet hmem
    ((C.isLocalMinOn_origRelax_iff_isLocalMinOn_cardRelaxFeasibleSet xBar yBar).1 hmin) hl0⟩

end OriginalMinimizers

/-! ### 2. Stationarity Equivalence and Intrinsic Degeneracy (Propositions 2 & 3) -/

section OriginalStationarityAndDegeneracy
variable {n : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]

/-- **Proposition 2 (stationarity equivalence for `(1)`)**: when `C.s < n`, a feasible point
`(xBar, yBar)` of `(1) = R(0, 0)` is T-stationary if and only if `xBar` is M-stationary for
`C`. -/
theorem isTStationary_origRelax_iff_isMStationary {C : CCOP n P Q}
    {xBar yBar : EuclideanSpace ℝ (Fin n)} (hs : C.s < n)
    (hf : C.IsRegFeasible 0 xBar yBar) :
    C.IsTStationary 0 0 xBar yBar ↔ C.IsMStationary xBar := by
  classical
  constructor
  · rintro ⟨rm, hm⟩
    exact ⟨rm.toCCOPMultipliers xBar yBar,
      hm.isMStationaryAt_toCCOP hs le_rfl (one_div_nonneg.2 (sub_nonneg.2 (Nat.cast_le.2 hs.le)))⟩
  · rintro ⟨m, hm⟩
    let rm : RegMultipliers n P Q :=
      { lam := m.lam
        mu1 := m.mu
        mu2 := 0
        mu3 := 0
        sigma1 := fun i ↦ if i ∈ a01 xBar yBar then m.gamma i else 0
        sigma2 := 0
        rho1 := fun i ↦ if i ∈ a00 xBar yBar then m.gamma i else 0
        rho2 := 0 }
    refine ⟨rm, hf, fun q hq ↦ hm.mu_eq_zero_of_not_mem hq, fun _ _ ↦ rfl,
      fun i hi ↦ ite_eq_right_iff.2 fun h ↦ absurd h hi, fun _ _ ↦ rfl,
      fun i hi ↦ ite_eq_right_iff.2 fun h ↦ absurd h hi, fun _ _ ↦ rfl, ?_,
      ⟨fun q hq ↦ hm.mu_nonneg_of_mem hq, fun _ _ ↦ le_rfl, le_rfl, zero_mul _⟩,
      fun _ _ ↦ Or.inr le_rfl⟩
    have hinl : ∀ i : Fin n, pairInlVec i = pairVec (eVec i) 0 := fun i ↦ by
      ext k; rcases k with j | j <;> simp [eVec_def]
    have hsum01 : (∑ i ∈ a01 xBar yBar, rm.sigma1 i • pairInlVec i) =
        pairVec (∑ i ∈ a01 xBar yBar, m.gamma i • eVec i) 0 := by
      ext k
      rcases k with j | j
      · simp only [rm, hinl, pairVec_inl, WithLp.ofLp_sum, Finset.sum_apply,
          PiLp.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]
      · simp only [rm, hinl, pairVec_inr, WithLp.ofLp_sum, Finset.sum_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_zero, Finset.sum_const_zero]
    have hsum00 : (∑ i ∈ a00 xBar yBar, (rm.rho1 i • pairInlVec i + rm.rho2 i • pairInrVec i)) =
        pairVec (∑ i ∈ a00 xBar yBar, m.gamma i • eVec i) 0 := by
      ext k
      rcases k with j | j
      · simp only [rm, hinl, pairVec_inl, WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]
      · simp only [rm, hinl, pairVec_inr, WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_zero, Pi.zero_apply, zero_mul,
          add_zero, Finset.sum_const_zero]
    have hsum_van : (∑ i ∈ a01 xBar yBar, m.gamma i • eVec i) +
        (∑ i ∈ a00 xBar yBar, m.gamma i • eVec i) =
        ∑ i ∈ vanishingSet xBar, m.gamma i • eVec i := by
      rw [← Finset.sum_union (disjoint_a01_a00 xBar yBar),
        a01_union_a00_eq_vanishingSet hf.y_nonneg]
    rw [hsum01, hsum00]
    ext k
    have hgrad_j : ∀ j : Fin n,
        ∇ C.f xBar j = (∑ p : P, m.lam p * ∇ (C.h p) xBar j) +
          (∑ q ∈ C.activeIneq xBar, m.mu q * ∇ (C.g q) xBar j) +
          (∑ i ∈ vanishingSet xBar, m.gamma i * eVec i j) := fun j ↦ by
      have h := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hm.grad_eq
      simpa [WithLp.ofLp_sum, Finset.sum_apply] using h
    have hvan_j : ∀ j : Fin n,
        (∑ i ∈ a01 xBar yBar, m.gamma i * eVec i j) +
          (∑ i ∈ a00 xBar yBar, m.gamma i * eVec i j) =
          ∑ i ∈ vanishingSet xBar, m.gamma i * eVec i j := fun j ↦ by
      have h := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hsum_van
      simpa [WithLp.ofLp_sum, Finset.sum_apply] using h
    rcases k with j | j
    · simp only [rm, pairVec_inl, PiLp.add_apply, PiLp.sub_apply, WithLp.ofLp_sum,
        Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
        pairInrVec_inl, mul_zero, Finset.sum_const_zero, sub_zero, add_zero]
      rw [hgrad_j j, ← hvan_j j]
      ring
    · simp [rm, WithLp.ofLp_sum, Finset.sum_apply]

private lemma regHessianBilin_zero_pairVec_right (C : CCOP n P Q)
    (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n))
    (rm : RegMultipliers n P Q) (hy : ∀ i, 0 ≤ yBar i)
    (w : PairSpace n) (η : EuclideanSpace ℝ (Fin n)) :
    C.regHessianBilin c eps xBar yBar rm w (pairVec 0 η) = 0 := by
  classical
  let L : PairSpace n → ℝ := C.regLagrangian c eps xBar yBar rm
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := C.lagrangian xBar (rm.toCCOPMultipliers xBar yBar)
  let A : PairSpace n → ℝ := fun z ↦
    ⟪c, sndVec z⟫_ℝ + (∑ i ∈ upperSet eps yBar, rm.mu2 i * (sndVec z i - (1 + eps))) -
      rm.mu3 * ((∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ))) -
      (∑ i ∈ a10 xBar yBar, rm.sigma2 i * sndVec z i) -
      (∑ i ∈ a00 xBar yBar, rm.rho2 i * sndVec z i)
  have hL_eq : L = fun z ↦ φ (fstVec z) + A z :=
    funext fun z ↦ C.regLagrangian_eq_ccop_add_affine c eps xBar yBar rm hy z
  let ℓ : StrongDual ℝ (PairSpace n) :=
    InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 c) +
      (∑ i ∈ upperSet eps yBar,
        rm.mu2 i • InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) -
      rm.mu3 • InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 (onesVec n)) -
      (∑ i ∈ a10 xBar yBar,
        rm.sigma2 i • InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) -
      (∑ i ∈ a00 xBar yBar,
        rm.rho2 i • InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i))
  have hA : ∀ z, HasFDerivAt A ℓ z := fun z ↦
    (((hasFDerivAt_const_inner_sndVec c z).fun_add
      (HasFDerivAt.fun_sum fun i _ ↦
        hasFDerivAt_const_mul_sndVec_sub (rm.mu2 i) (1 + eps) i z)).fun_sub
      (hasFDerivAt_const_mul_sum_sndVec_sub rm.mu3 ((n : ℝ) - (C.s : ℝ)) z)).fun_sub
      (HasFDerivAt.fun_sum fun i _ ↦
        hasFDerivAt_const_mul_sndVec_apply (rm.sigma2 i) i z) |>.fun_sub
      (HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_const_mul_sndVec_apply (rm.rho2 i) i z)
  let z₀ : PairSpace n := pairVec xBar yBar
  let v : PairSpace n := pairVec 0 η
  rw [regHessianBilin_apply]
  change fderiv ℝ (fderiv ℝ L) z₀ w v = 0
  by_cases hd : DifferentiableAt ℝ (fderiv ℝ L) z₀
  · have hclm : fderiv ℝ (fun z ↦ fderiv ℝ L z v) z₀ w = fderiv ℝ (fderiv ℝ L) z₀ w v := by
      have h1 := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z₀)).fderiv
      simpa using congr_arg (fun f : StrongDual ℝ (PairSpace n) ↦ f w) h1
    rw [← hclm]
    let g : PairSpace n → ℝ := fun z ↦ fderiv ℝ L z v
    have hg_val : ∀ z : PairSpace n,
        g z = if DifferentiableAt ℝ (fun u ↦ φ (fstVec u)) z then ℓ v else 0 := by
      intro z
      dsimp only [g]
      by_cases hz : DifferentiableAt ℝ (fun u ↦ φ (fstVec u)) z
      · rw [ite_eq_left_iff.2 fun h ↦ absurd hz h, hL_eq,
          (hz.hasFDerivAt.fun_add (hA z)).fderiv]
        have heq : (fun u ↦ φ (fstVec u)) = φ ∘ fstVec := rfl
        rw [heq, fderiv_comp_fstVec]
        simp [v]
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h hz]
        have hnotL : ¬ DifferentiableAt ℝ L z := by
          intro hLz
          have hsub : DifferentiableAt ℝ (fun u ↦ L u - A u) z :=
            hLz.sub (hA z).differentiableAt
          have heq : (fun u ↦ L u - A u) = fun u ↦ φ (fstVec u) := by
            ext u; simp [hL_eq]
          rw [heq] at hsub
          exact hz hsub
        rw [fderiv_zero_of_not_differentiableAt hnotL]
        simp
    have hfg : fderiv ℝ g z₀ = 0 := by
      by_cases h1 : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ (fun u ↦ φ (fstVec u)) z
      · have hev : g =ᶠ[𝓝 z₀] fun _ ↦ ℓ v :=
          h1.mono fun z hz ↦ by rw [hg_val, ite_eq_left_iff.2 fun h ↦ absurd hz h]
        rw [hev.fderiv_eq, fderiv_const_apply]
      · by_cases h2 : ∀ᶠ z in 𝓝 z₀, ¬ DifferentiableAt ℝ (fun u ↦ φ (fstVec u)) z
        · have hev : g =ᶠ[𝓝 z₀] fun _ ↦ (0 : ℝ) :=
            h2.mono fun z hz ↦ by rw [hg_val, ite_eq_right_iff.2 fun h ↦ absurd h hz]
          rw [hev.fderiv_eq, fderiv_const_apply]
        · by_cases hℓ : ℓ v = 0
          · have heq : g = fun _ ↦ (0 : ℝ) := funext fun z ↦ by
              rw [hg_val, hℓ]; split_ifs <;> rfl
            rw [heq, fderiv_const_apply]
          · apply fderiv_zero_of_not_differentiableAt
            intro hdg
            have hcont := hdg.continuousAt
            by_cases hz0 : DifferentiableAt ℝ (fun u ↦ φ (fstVec u)) z₀
            · have hgz0 : g z₀ = ℓ v := by rw [hg_val, ite_eq_left_iff.2 fun h ↦ absurd hz0 h]
              have hne0 : ∀ᶠ z in 𝓝 z₀, g z ≠ 0 :=
                hcont.eventually (isOpen_ne.mem_nhds (hgz0 ▸ hℓ))
              refine h1 (hne0.mono fun z hgz ↦ ?_)
              by_contra hnz
              exact hgz (by rw [hg_val, ite_eq_right_iff.2 fun h ↦ absurd h hnz])
            · have hgz0 : g z₀ = 0 := by rw [hg_val, ite_eq_right_iff.2 fun h ↦ absurd h hz0]
              have hneℓ : ∀ᶠ z in 𝓝 z₀, g z ≠ ℓ v :=
                hcont.eventually (isOpen_ne.mem_nhds (hgz0 ▸ Ne.symm hℓ))
              refine h2 (hneℓ.mono fun z hgz hdz ↦ ?_)
              exact hgz (by rw [hg_val, ite_eq_left_iff.2 fun h ↦ absurd hdz h])
    rw [hfg, zero_apply]
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

/-- **Proposition 3 (`prop:deg`, intrinsic degeneracy of `(1)`)**: when `C.s < n`, no point
`(xBar, yBar)` is nondegenerate T-stationary for `(1) = R(0, 0)`. -/
theorem not_isNondegenerateTStat_origRelax (C : CCOP n P Q) (hs : C.s < n)
    {xBar yBar : EuclideanSpace ℝ (Fin n)} (hsm : C.IsSmoothAt xBar) :
    ¬ C.IsNondegenerateTStat 0 0 xBar yBar := by
  rintro ⟨rm, hndt⟩
  have hm : C.IsTStationaryAt 0 0 xBar yBar rm := hndt.isTStationaryAt
  have hf : C.IsRegFeasible 0 xBar yBar := hm.isRegFeasible
  have hlicq : C.HasMPOCLICQ 0 xBar yBar := hndt.hasMPOCLICQ
  have hE_sub : upperSet 0 yBar ⊆ a01 xBar yBar := hf.upperSet_subset_a01 (by norm_num)
  have hmu3 : rm.mu3 = 0 := by
    by_cases hdiff : (a01 xBar yBar \ upperSet 0 yBar).Nonempty
    · obtain ⟨k, hk⟩ := hdiff
      rw [Finset.mem_sdiff] at hk
      have hck := hm.snd_coord_eq k
      have hnot10 : k ∉ a10 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a10 xBar yBar) hk.1
      have hnot00 : k ∉ a00 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a00 xBar yBar) hk.1
      simp only [PiLp.zero_apply, hk.2, hnot10, hnot00, ↓reduceIte, neg_zero, zero_add,
        add_zero] at hck
      exact hck.symm
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hdiff
      have heq_sets : a01 xBar yBar = upperSet 0 yBar := Finset.Subset.antisymm hdiff hE_sub
      by_cases hsum_ne : ∑ i : Fin n, yBar i ≠ (n : ℝ) - (C.s : ℝ)
      · exact hm.mu3_eq_zero_of_sum_ne hsum_ne
      · push Not at hsum_ne
        exfalso
        obtain ⟨_, _, _, hm3, _, _, _, _⟩ :=
          (C.hasMPOCLICQ_iff_forall_sum_eq_zero 0 xBar yBar).1 hlicq
            (fun _ ↦ 0) (fun _ ↦ 0) (fun i ↦ if i ∈ upperSet 0 yBar then (1 : ℝ) else 0) 1
            (fun _ ↦ 0) (fun i ↦ if i ∈ a10 xBar yBar then (-1 : ℝ) else 0)
            (fun _ ↦ 0) (fun i ↦ if i ∈ a00 xBar yBar then (-1 : ℝ) else 0)
            (fun _ _ ↦ rfl) (fun i hi ↦ ite_eq_right_iff.2 fun h ↦ absurd h hi)
            (fun hne ↦ absurd hsum_ne hne)
            (fun _ _ ↦ rfl) (fun i hi ↦ ite_eq_right_iff.2 fun h ↦ absurd h hi)
            (fun _ _ ↦ rfl) (fun i hi ↦ ite_eq_right_iff.2 fun h ↦ absurd h hi) (by
              have hpart : (∑ i ∈ upperSet 0 yBar, pairInrVec i) +
                    (∑ i ∈ a10 xBar yBar, pairInrVec i) +
                    (∑ i ∈ a00 xBar yBar, pairInrVec i) = ∑ i : Fin n, pairInrVec i := by
                have hd1 : Disjoint (upperSet 0 yBar) (a10 xBar yBar) := by
                  rw [← heq_sets]; exact disjoint_a01_a10 xBar yBar
                have hd2 : Disjoint (upperSet 0 yBar ∪ a10 xBar yBar) (a00 xBar yBar) := by
                  rw [← heq_sets]
                  exact Finset.disjoint_union_left.2
                    ⟨disjoint_a01_a00 xBar yBar, disjoint_a10_a00 xBar yBar⟩
                have huniv : upperSet 0 yBar ∪ a10 xBar yBar ∪ a00 xBar yBar = Finset.univ := by
                  ext i
                  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
                  rcases hf.mem_a00_or_a01_or_a10 i with h00 | h01 | h10
                  · exact Or.inr h00
                  · exact Or.inl (Or.inl (heq_sets ▸ h01))
                  · exact Or.inl (Or.inr h10)
                rw [← Finset.sum_union hd1, ← Finset.sum_union hd2, huniv]
              simp only [zero_smul, Finset.sum_const_zero, add_zero, zero_sub, one_smul]
              have h1 : (∑ i ∈ upperSet 0 yBar,
                  (if i ∈ upperSet 0 yBar then (1 : ℝ) else 0) • pairInrVec i) =
                  ∑ i ∈ upperSet 0 yBar, pairInrVec i :=
                Finset.sum_congr rfl fun i hi ↦ by simp [hi]
              have h2 : (∑ i ∈ a10 xBar yBar,
                  (if i ∈ a10 xBar yBar then (-1 : ℝ) else 0) • pairInrVec i) =
                  -(∑ i ∈ a10 xBar yBar, pairInrVec i) := by
                rw [← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
              have h3 : (∑ i ∈ a00 xBar yBar,
                  (0 + (if i ∈ a00 xBar yBar then (-1 : ℝ) else 0) • pairInrVec i)) =
                  -(∑ i ∈ a00 xBar yBar, pairInrVec i) := by
                rw [← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun i hi ↦ by
                  simp only [zero_add, hi, ↓reduceIte, neg_smul, one_smul]
              rw [h1, h2, h3, ← sum_pairInrVec_eq, ← hpart]
              abel)
        exact one_ne_zero hm3
  have hE_empty : upperSet 0 yBar = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    have hk01 : k ∈ a01 xBar yBar := hE_sub hk
    have hck := hm.snd_coord_eq k
    have hnot10 : k ∉ a10 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a10 xBar yBar) hk01
    have hnot00 : k ∉ a00 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a00 xBar yBar) hk01
    simp only [PiLp.zero_apply, hk, hnot10, hnot00, ↓reduceIte, hmu3, add_zero] at hck
    linarith [hndt.mu2_pos hk]
  have hsum_ne : ∑ i : Fin n, yBar i ≠ (n : ℝ) - (C.s : ℝ) := fun hsum_eq ↦ by
    have hpos := hndt.mu3_pos hsum_eq
    linarith
  have ha01_ne : (a01 xBar yBar).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum0 : ∑ i : Fin n, yBar i = 0 := by
      rw [hf.sum_snd_eq_sum_a01, hemp, Finset.sum_empty]
    have hns : (0 : ℝ) < (n : ℝ) - (C.s : ℝ) := by
      have : (C.s : ℝ) < (n : ℝ) := Nat.cast_lt.2 hs
      linarith
    linarith [hf.sum_ge]
  obtain ⟨k, hk⟩ := ha01_ne
  have hv_mem : pairInrVec k ∈ C.regTangentSpace 0 xBar yBar := by
    rw [C.mem_regTangentSpace_iff]
    refine ⟨fun _ ↦ by simp, fun _ _ ↦ by simp,
      fun i hi ↦ ?_,
      fun hs_eq ↦ absurd hs_eq hsum_ne,
      fun _ _ ↦ by simp, fun i hi ↦ ?_⟩
    · have him : i ∈ upperSet 0 yBar := (mem_upperSet_iff).2 hi
      rw [hE_empty] at him; exact absurd him (Finset.notMem_empty i)
    · have hne_ik : i ≠ k := by
        rintro rfl
        rcases Finset.mem_union.1 hi with h00 | h10
        · exact Finset.disjoint_left.1 (disjoint_a01_a00 xBar yBar) hk h00
        · exact Finset.disjoint_left.1 (disjoint_a01_a10 xBar yBar) hk h10
      simp [hne_ik]
  let u : C.regTangentSpace 0 xBar yBar := ⟨pairInrVec k, hv_mem⟩
  have hu_zero : u = 0 :=
    ((C.isSymm_regHessianRestricted 0 0 rm hf.y_nonneg hsm).isRefl
      |>.nondegenerate_iff_separatingLeft.1 hndt.hessian_nondegenerate) u fun w ↦ by
      rw [(C.isSymm_regHessianRestricted 0 0 rm hf.y_nonneg hsm).eq u w,
        regHessianRestricted_apply]
      dsimp only [u]
      rw [← pairVec_zero_coordVec k]
      exact C.regHessianBilin_zero_pairVec_right 0 0 xBar yBar rm hf.y_nonneg w.1 (coordVec k)
  have hk_zero := congr_arg (fun z : C.regTangentSpace 0 xBar yBar ↦ z.1 (Sum.inr k)) hu_zero
  simp [u] at hk_zero

end OriginalStationarityAndDegeneracy

end CCOP

/-! ### 3. Example 2: Continuum of Degenerate T-Stationary Points -/

section Example2

/-- Example 2 CCOP: $\min_{x \in \mathbb{R}^2} (x_1 - 1)^2 + (x_2 - 1)^2$ subject to
$\|x\|_0 \le 1$. -/
@[expose] def example2CCOP : CCOP 2 Empty Empty where
  f := fun x ↦ (x 0 - 1) ^ 2 + (x 1 - 1) ^ 2
  h := isEmptyElim
  g := isEmptyElim
  s := 1

theorem example2CCOP_def :
    example2CCOP =
      ⟨fun x ↦ (x 0 - 1) ^ 2 + (x 1 - 1) ^ 2, isEmptyElim, isEmptyElim, 1⟩ := rfl

private lemma ex2_hasFDerivAt_sq_sub (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y i - 1) ^ 2)
      ((2 * (x i - 1)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i - 1)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const 1
  rw [show (2 * (x i - 1)) • EuclideanSpace.proj (𝕜 := ℝ) i =
      (2 • (x i - 1) ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) i by ext v; simp]
  exact h1.pow 2

private lemma ex2_hasFDerivAt_lin_proj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (2 * (y i - 1)) • EuclideanSpace.proj (𝕜 := ℝ) i)
      (((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i)) x :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const 1).const_mul 2).smul_const
    (EuclideanSpace.proj (𝕜 := ℝ) i)

private lemma ex2_isSmooth : example2CCOP.IsSmooth :=
  ⟨((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub contDiff_const).pow 2).add
    ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sub contDiff_const).pow 2),
    isEmptyElim, isEmptyElim⟩

private lemma ex2_grad_f (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ example2CCOP.f x = (2 * (x 0 - 1)) • eVec 0 + (2 * (x 1 - 1)) • eVec 1 := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  have hf : example2CCOP.f =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - 1) ^ 2) + (fun y ↦ (y 1 - 1) ^ 2) := rfl
  rw [toDual_gradient, hf, ((ex2_hasFDerivAt_sq_sub 0 x).add (ex2_hasFDerivAt_sq_sub 1 x)).fderiv]
  ext v; simp

private lemma ex2_l0Norm_le_one_cases {x : EuclideanSpace ℝ (Fin 2)} (hx : x.l0Norm ≤ 1) :
    x 0 = 0 ∨ x 1 = 0 := by
  by_contra h; push Not at h
  have hsub : (Finset.univ : Finset (Fin 2)) ⊆ Finset.univ.filter (fun i : Fin 2 ↦ x i ≠ 0) :=
    fun i _ ↦ by fin_cases i <;> simp [h.1, h.2]
  have hle : (2 : ℕ) ≤ x.l0Norm := by
    classical rw [EuclideanSpace.l0Norm_def]; simpa using Finset.card_le_card hsub
  omega

private lemma ex2_isNondegenerateMStat_axis (i₀ : Fin 2) :
    example2CCOP.IsNondegenerateMStat (eVec i₀) := by
  let j₀ : Fin 2 := if i₀ = 0 then 1 else 0
  have hij : j₀ ≠ i₀ := by fin_cases i₀ <;> simp [j₀]
  let xBar : EuclideanSpace ℝ (Fin 2) := eVec i₀
  let m : CCOPMultipliers 2 Empty Empty :=
    ⟨isEmptyElim, isEmptyElim, fun i ↦ if i = j₀ then (-2 : ℝ) else 0⟩
  have hvan : vanishingSet xBar = {j₀} := by
    ext i; fin_cases i <;> fin_cases i₀ <;> simp [xBar, j₀]
  have hl0 : xBar.l0Norm = 1 := by
    have h := card_vanishingSet_add_l0Norm xBar
    rw [hvan, Finset.card_singleton] at h; omega
  have hlicq : example2CCOP.HasCCLICQ xBar := by
    rw [example2CCOP.hasCCLICQ_iff_forall_sum_eq_zero xBar]
    intro _ _ gamma _ hgamma hsum
    rw [Finset.eq_empty_of_isEmpty (example2CCOP.activeIneq xBar), Finset.sum_empty,
      Fintype.sum_empty, hvan, Finset.sum_singleton, zero_add, zero_add] at hsum
    have hgj : gamma j₀ = 0 := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v j₀) hsum
    refine ⟨funext isEmptyElim, funext isEmptyElim, funext fun i ↦ ?_⟩
    by_cases hi : i = j₀
    · subst hi; exact hgj
    · exact hgamma i (by simp [hvan, hi])
  have hm_stat : example2CCOP.IsMStationaryAt xBar m := by
    refine ⟨⟨isEmptyElim, isEmptyElim, by simp [example2CCOP, hl0]⟩, isEmptyElim,
      fun i hi ↦ ?_, ?_, isEmptyElim⟩
    · have hij' : i = i₀ := by fin_cases i <;> fin_cases i₀ <;> simp_all [xBar]
      subst hij'; simp [m, hij.symm]
    · rw [ex2_grad_f xBar, hvan, Finset.eq_empty_of_isEmpty (example2CCOP.activeIneq xBar)]
      fin_cases i₀ <;> simp [xBar, j₀, m]
  have hT_sub : ∀ ξ ∈ example2CCOP.tangentSpace xBar, ξ j₀ = 0 := fun ξ hξ ↦
    (example2CCOP.mem_tangentSpace_iff.1 hξ).2.2 j₀ (by simp [xBar, hij])
  have hhess : ∀ u v : example2CCOP.tangentSpace xBar,
      example2CCOP.hessianRestricted xBar m u v = 2 * u.1 i₀ * v.1 i₀ := fun u v ↦ by
    rw [example2CCOP.hessianRestricted_eq_sub m (ex2_isSmooth.isSmoothAt xBar),
      Finset.eq_empty_of_isEmpty (example2CCOP.activeIneq xBar), Finset.sum_empty,
      Fintype.sum_empty, sub_zero]
    have h2 : HasFDerivAt (fderiv ℝ example2CCOP.f)
        (((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) +
          ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1))
        xBar := by
      rw [show fderiv ℝ example2CCOP.f = fun y ↦
          (2 * (y 0 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
            (2 * (y 1 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1 from
        funext fun y ↦ ((ex2_hasFDerivAt_sq_sub 0 y).add (ex2_hasFDerivAt_sq_sub 1 y)).fderiv]
      exact (ex2_hasFDerivAt_lin_proj 0 xBar).add (ex2_hasFDerivAt_lin_proj 1 xBar)
    rw [h2.fderiv]; simp only [sub_zero, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, PiLp.proj_apply]
    have hu := hT_sub u.1 u.2; have hv := hT_sub v.1 v.2
    fin_cases i₀ <;> simp_all [j₀]
  refine ⟨m, hm_stat, hlicq, isEmptyElim,
    fun _ i hi ↦ by
      have him : i ∈ vanishingSet xBar := (mem_vanishingSet_iff).2 hi
      rw [hvan, Finset.mem_singleton] at him; simp [m, him],
    (example2CCOP.isSymm_hessianRestricted m (ex2_isSmooth.isSmoothAt xBar)).isRefl
      |>.nondegenerate_iff_separatingLeft.2 fun u hu ↦ ?_⟩
  have hei : eVec i₀ ∈ example2CCOP.tangentSpace xBar := by
    rw [example2CCOP.mem_tangentSpace_iff]
    refine ⟨isEmptyElim, isEmptyElim, fun i hi ↦ ?_⟩
    have hne : i ≠ i₀ := fun h ↦ by simp [xBar, h] at hi
    simp [hne]
  have huv := hu ⟨eVec i₀, hei⟩; rw [hhess] at huv
  have hui : u.1 i₀ = 0 := by
    rw [show (eVec i₀) i₀ = 1 by simp, mul_one] at huv; linarith
  ext i
  by_cases hi : i = i₀
  · subst hi; exact hui
  · have hji' : i = j₀ := by fin_cases i <;> fin_cases i₀ <;> simp_all [j₀]
    subst hji'; exact hT_sub u.1 u.2

private lemma ex2_isNondegenerateMStat_zero :
    example2CCOP.IsNondegenerateMStat (0 : EuclideanSpace ℝ (Fin 2)) := by
  let m : CCOPMultipliers 2 Empty Empty := ⟨isEmptyElim, isEmptyElim, ![-2, -2]⟩
  have hvan : vanishingSet (0 : EuclideanSpace ℝ (Fin 2)) = Finset.univ := by ext i; simp
  have hlicq : example2CCOP.HasCCLICQ 0 := by
    rw [example2CCOP.hasCCLICQ_iff_forall_sum_eq_zero 0]
    intro _ _ gamma _ _ hsum
    rw [Finset.eq_empty_of_isEmpty (example2CCOP.activeIneq 0), Finset.sum_empty,
      Fintype.sum_empty, hvan, zero_add, zero_add] at hsum
    exact ⟨funext isEmptyElim, funext isEmptyElim, funext fun i ↦ by
      have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hsum
      fin_cases i <;> simpa [Finset.sum_apply] using hi⟩
  have hm_stat : example2CCOP.IsMStationaryAt 0 m := by
    refine ⟨⟨isEmptyElim, isEmptyElim, by simp [example2CCOP]⟩, isEmptyElim,
      fun _ hi ↦ absurd rfl hi, ?_, isEmptyElim⟩
    rw [ex2_grad_f 0, hvan, Finset.eq_empty_of_isEmpty (example2CCOP.activeIneq 0)]
    ext i; fin_cases i <;> simp [m]
  have hT_bot : example2CCOP.tangentSpace 0 = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro ξ hξ; ext i
    exact (example2CCOP.mem_tangentSpace_iff.1 hξ).2.2 i rfl
  exact ⟨m, hm_stat, hlicq, isEmptyElim, fun _ i _ ↦ by fin_cases i <;> norm_num [m],
    (example2CCOP.isSymm_hessianRestricted m (ex2_isSmooth.isSmoothAt 0)).isRefl
      |>.nondegenerate_iff_separatingLeft.2 fun u _ ↦
        Subtype.ext (by simpa [hT_bot] using u.2)⟩

private lemma ex2_eVec0_eq : eVec (0 : Fin 2) = WithLp.toLp 2 ![1, 0] := by
  ext i; fin_cases i <;> simp

private lemma ex2_eVec1_eq : eVec (1 : Fin 2) = WithLp.toLp 2 ![0, 1] := by
  ext i; fin_cases i <;> simp

/-- **Example 2 (M-stationary points of the CCOP)**: `(1, 0)`, `(0, 1)`, and `(0, 0)` are the
M-stationary points of `example2CCOP`, and all three are nondegenerate. -/
theorem example2_mStationary_points :
    example2CCOP.IsNondegenerateMStat (WithLp.toLp 2 ![1, 0]) ∧
      example2CCOP.IsNondegenerateMStat (WithLp.toLp 2 ![0, 1]) ∧
      example2CCOP.IsNondegenerateMStat 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        example2CCOP.IsMStationary x ↔
          x = WithLp.toLp 2 ![1, 0] ∨ x = WithLp.toLp 2 ![0, 1] ∨ x = 0 := by
  have h10 : example2CCOP.IsNondegenerateMStat (WithLp.toLp 2 ![1, 0]) :=
    ex2_eVec0_eq ▸ ex2_isNondegenerateMStat_axis 0
  have h01 : example2CCOP.IsNondegenerateMStat (WithLp.toLp 2 ![0, 1]) :=
    ex2_eVec1_eq ▸ ex2_isNondegenerateMStat_axis 1
  have h00 : example2CCOP.IsNondegenerateMStat 0 := ex2_isNondegenerateMStat_zero
  refine ⟨h10, h01, h00, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨m, hm⟩
    have hgrad := hm.grad_eq
    rw [ex2_grad_f x, Finset.eq_empty_of_isEmpty (example2CCOP.activeIneq x), Finset.sum_empty,
      Fintype.sum_empty, zero_add] at hgrad
    have hc0 : 2 * (x 0 - 1) = if x 0 = 0 then m.gamma 0 else 0 := by
      have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hgrad
      simpa [Finset.sum_apply, mem_vanishingSet_iff] using h
    have hc1 : 2 * (x 1 - 1) = if x 1 = 0 then m.gamma 1 else 0 := by
      have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hgrad
      simpa [Finset.sum_apply, mem_vanishingSet_iff] using h
    rcases ex2_l0Norm_le_one_cases hm.isFeasible.l0Norm_le with hx0 | hx1
    · by_cases hx1' : x 1 = 0
      · right; right; ext i; fin_cases i <;> simp [hx0, hx1']
      · right; left; rw [ite_eq_right_iff.2 fun h ↦ absurd h hx1'] at hc1
        have hx1eq : x 1 = 1 := by linarith
        ext i; fin_cases i <;> simp [hx0, hx1eq]
    · by_cases hx0' : x 0 = 0
      · right; right; ext i; fin_cases i <;> simp [hx0', hx1]
      · left; rw [ite_eq_right_iff.2 fun h ↦ absurd h hx0'] at hc0
        have hx0eq : x 0 = 1 := by linarith
        ext i; fin_cases i <;> simp [hx0eq, hx1]
  · rintro (rfl | rfl | rfl)
    · exact h10.isMStationary
    · exact h01.isMStationary
    · exact h00.isMStationary

private lemma ex2_isRegFeasible_zero_iff (y : EuclideanSpace ℝ (Fin 2)) :
    example2CCOP.IsRegFeasible 0 0 y ↔
      0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1 ∧ 1 ≤ y 0 + y 1 := by
  rw [CCOP.isRegFeasible_iff]
  simp only [example2CCOP, Fin.sum_univ_two, Nat.cast_ofNat, Nat.cast_one,
    PiLp.zero_apply, zero_mul, add_zero, forall_const]
  refine ⟨fun ⟨_, _, hsum, hb⟩ ↦ ⟨(hb.2 0).1, (hb.2 0).2, (hb.2 1).1, (hb.2 1).2, by linarith⟩,
    fun ⟨h0, h01, h1, h11, hsum⟩ ↦
      ⟨isEmptyElim, isEmptyElim, by linarith, ⟨trivial, fun i ↦ ?_⟩⟩⟩
  fin_cases i <;> [exact ⟨h0, h01⟩; exact ⟨h1, h11⟩]

/-- **Example 2 (continuum of degenerate T-stationary points of `(1)`)**: `(1, 0, 0, 1)`,
`(0, 1, 1, 0)`, and every `((0, 0), y)` with `y 0, y 1 ∈ [0, 1]` and `y 0 + y 1 ≥ 1` are
T-stationary points of `example2CCOP` under `(c = 0, eps = 0)`, these exhaust all
T-stationary points, all of them are degenerate, and none of the continuum points `((0, 0), y)` is
isolated. -/
theorem example2_origRelax_continuum_tStat :
    (example2CCOP.IsTStationary 0 0 (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1]) ∧
      ¬ example2CCOP.IsNondegenerateTStat 0 0 (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1])) ∧
    (example2CCOP.IsTStationary 0 0 (WithLp.toLp 2 ![0, 1]) (WithLp.toLp 2 ![1, 0]) ∧
      ¬ example2CCOP.IsNondegenerateTStat 0 0 (WithLp.toLp 2 ![0, 1]) (WithLp.toLp 2 ![1, 0])) ∧
    (∀ y : EuclideanSpace ℝ (Fin 2),
      0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 → 1 ≤ y 0 + y 1 →
      example2CCOP.IsTStationary 0 0 0 y ∧
        ¬ example2CCOP.IsNondegenerateTStat 0 0 0 y ∧
        ∀ r : ℝ, 0 < r → ∃ y' : EuclideanSpace ℝ (Fin 2),
          y' ≠ y ∧ ‖pairVec 0 y' - pairVec 0 y‖ < r ∧
          example2CCOP.IsTStationary 0 0 0 y') ∧
    (∀ x y : EuclideanSpace ℝ (Fin 2),
      example2CCOP.IsTStationary 0 0 x y ↔
        (x = WithLp.toLp 2 ![1, 0] ∧ y = WithLp.toLp 2 ![0, 1]) ∨
        (x = WithLp.toLp 2 ![0, 1] ∧ y = WithLp.toLp 2 ![1, 0]) ∨
        (x = 0 ∧ 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1 ∧ 1 ≤ y 0 + y 1)) := by
  have hs : example2CCOP.s < 2 := by decide
  obtain ⟨hm10, hm01, hm00, hm_iff⟩ := example2_mStationary_points
  have hf10 : example2CCOP.IsRegFeasible 0 (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1]) := by
    refine ⟨isEmptyElim, isEmptyElim, ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      [skip; fin_cases i; fin_cases i] <;> norm_num [example2CCOP, Fin.sum_univ_two]
  have hf01 : example2CCOP.IsRegFeasible 0 (WithLp.toLp 2 ![0, 1]) (WithLp.toLp 2 ![1, 0]) := by
    refine ⟨isEmptyElim, isEmptyElim, ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      [skip; fin_cases i; fin_cases i] <;> norm_num [example2CCOP, Fin.sum_univ_two]
  have ht10 : example2CCOP.IsTStationary 0 0 (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1]) :=
    (example2CCOP.isTStationary_origRelax_iff_isMStationary hs hf10).2 hm10.isMStationary
  have ht01 : example2CCOP.IsTStationary 0 0 (WithLp.toLp 2 ![0, 1]) (WithLp.toLp 2 ![1, 0]) :=
    (example2CCOP.isTStationary_origRelax_iff_isMStationary hs hf01).2 hm01.isMStationary
  have hcont : ∀ y : EuclideanSpace ℝ (Fin 2),
      0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 → 1 ≤ y 0 + y 1 →
      example2CCOP.IsTStationary 0 0 0 y := fun y h0 h01' h1 h11 hsum ↦
    (example2CCOP.isTStationary_origRelax_iff_isMStationary hs
      ((ex2_isRegFeasible_zero_iff y).2 ⟨h0, h01', h1, h11, hsum⟩)).2 hm00.isMStationary
  refine ⟨⟨ht10, example2CCOP.not_isNondegenerateTStat_origRelax hs (ex2_isSmooth.isSmoothAt _)⟩,
    ⟨ht01, example2CCOP.not_isNondegenerateTStat_origRelax hs (ex2_isSmooth.isSmoothAt _)⟩,
    fun y h0 h01' h1 h11 hsum ↦ ⟨hcont y h0 h01' h1 h11 hsum,
      example2CCOP.not_isNondegenerateTStat_origRelax hs (ex2_isSmooth.isSmoothAt _),
      fun r hr ↦ ?_⟩,
    fun x y ↦ ⟨fun ht ↦ ?_, ?_⟩⟩
  · classical
    let y₁ : EuclideanSpace ℝ (Fin 2) :=
      if y = WithLp.toLp 2 ![1, 1] then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![1, 1]
    have hy₁_ne : y₁ ≠ y := by
      dsimp only [y₁]; split_ifs with heq
      · intro h; rw [heq] at h
        have h1' := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; norm_num at h1'
      · exact Ne.symm heq
    have hy₁_bounds : 0 ≤ y₁ 0 ∧ y₁ 0 ≤ 1 ∧ 0 ≤ y₁ 1 ∧ y₁ 1 ≤ 1 ∧ 1 ≤ y₁ 0 + y₁ 1 := by
      dsimp only [y₁]; split_ifs <;> norm_num
    let t : ℝ := min (1 / 2) (r / (2 * (‖y₁ - y‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
    have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let y' : EuclideanSpace ℝ (Fin 2) := (1 - t) • y + t • y₁
    have hy'_sub : y' - y = t • (y₁ - y) := by
      dsimp only [y']; rw [sub_smul, one_smul, smul_sub]; abel
    have hy'_ne : y' ≠ y := by
      intro h; rw [← sub_eq_zero, hy'_sub, smul_eq_zero] at h
      rcases h with ht0 | hdiff0
      · linarith
      · exact hy₁_ne (sub_eq_zero.1 hdiff0)
    have hnorm_lt : ‖pairVec 0 y' - pairVec 0 y‖ < r := by
      rw [pairVec_sub, sub_self, norm_zero_pairVec, hy'_sub, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have ht_le : t ≤ r / (2 * (‖y₁ - y‖ + 1)) := min_le_right _ _
      have hden_pos : 0 < 2 * (‖y₁ - y‖ + 1) := by positivity
      calc
        t * ‖y₁ - y‖ ≤ (r / (2 * (‖y₁ - y‖ + 1))) * ‖y₁ - y‖ :=
          mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
        _ < (r / (2 * (‖y₁ - y‖ + 1))) * (2 * (‖y₁ - y‖ + 1)) := by
          refine mul_lt_mul_of_pos_left ?_ (div_pos hr hden_pos)
          linarith [norm_nonneg (y₁ - y)]
        _ = r := div_mul_cancel₀ r hden_pos.ne'
    have hy'0 : y' 0 = (1 - t) * y 0 + t * y₁ 0 := by simp [y']
    have hy'1 : y' 1 = (1 - t) * y 1 + t * y₁ 1 := by simp [y']
    refine ⟨y', hy'_ne, hnorm_lt, hcont y' (by nlinarith [hy₁_bounds.1])
      (by nlinarith [hy₁_bounds.2.1]) (by nlinarith [hy₁_bounds.2.2.1])
      (by nlinarith [hy₁_bounds.2.2.2.1]) (by nlinarith [hy₁_bounds.2.2.2.2])⟩
  · obtain ⟨rm, hrm⟩ := ht
    have hf := hrm.isRegFeasible
    have hmx := (example2CCOP.isTStationary_origRelax_iff_isMStationary hs hf).1 ⟨rm, hrm⟩
    rcases (hm_iff x).1 hmx with rfl | rfl | rfl
    · left
      have hl0_10 : EuclideanSpace.l0Norm (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) =
          example2CCOP.s := by
        rw [← ex2_eVec0_eq]
        have hvan : vanishingSet (eVec (0 : Fin 2)) = {1} := by ext i; fin_cases i <;> simp
        have h := card_vanishingSet_add_l0Norm (eVec (0 : Fin 2))
        rw [hvan, Finset.card_singleton] at h; simp only [example2CCOP]; omega
      obtain ⟨_, hm10'⟩ := hm10
      obtain ⟨_, _, huniq⟩ :=
        example2CCOP.unique_origRelax_y_of_l0Norm_eq_s hm10'.isMStationaryAt.isFeasible hl0_10
      exact ⟨rfl, (huniq y hf).trans (huniq _ hf10).symm⟩
    · right; left
      have hl0_01 : EuclideanSpace.l0Norm (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) =
          example2CCOP.s := by
        rw [← ex2_eVec1_eq]
        have hvan : vanishingSet (eVec (1 : Fin 2)) = {0} := by ext i; fin_cases i <;> simp
        have h := card_vanishingSet_add_l0Norm (eVec (1 : Fin 2))
        rw [hvan, Finset.card_singleton] at h; simp only [example2CCOP]; omega
      obtain ⟨_, hm01'⟩ := hm01
      obtain ⟨_, _, huniq⟩ :=
        example2CCOP.unique_origRelax_y_of_l0Norm_eq_s hm01'.isMStationaryAt.isFeasible hl0_01
      exact ⟨rfl, (huniq y hf).trans (huniq _ hf01).symm⟩
    · right; right
      exact ⟨rfl, (ex2_isRegFeasible_zero_iff y).1 hf⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h0, h01', h1, h11, hsum⟩)
    · exact ht10
    · exact ht01
    · exact hcont y h0 h01' h1 h11 hsum

end Example2

end Papers.arxiv_2212_13422
