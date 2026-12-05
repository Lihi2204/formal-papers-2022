module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: A. Dutta and A. K. Das,
"Solution of oligopoly market equilibrium problem using modified newton method",
arXiv:2209.07966 (2022-09-16), https://arxiv.org/abs/2209.07966.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Optimization.Complementarity.PositivelyBounded
public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Cournot Oligopoly Equilibrium and Murphy–Sherali–Soyster NCP Equivalence

Formalization of the Cournot oligopolistic market equilibrium problem and its Murphy–Sherali–Soyster
(1982) equivalence with a nonlinear complementarity problem (NCP), following Section 1 of A. Dutta
and A. K. Das, *Solution of oligopoly market equilibrium problem using modified newton method*
(`main.tex`, `arXiv:2209.07966`):

1. **Cournot oligopoly game and NCP map**: firm profits `oligopolyProfit`, Nash equilibrium on
   nonnegative outputs `IsOligopolyEquilibrium`, and the first-order
   marginal-cost-minus-marginal-revenue map `oligopolyNCPMap`.
2. **Concavity of unilateral firm revenue**: for any antitone inverse demand `P` with concave
   industry revenue `t ↦ t * P t`, each firm's unilateral revenue `q ↦ q * P (q + b)` is concave on
   `[0, ∞)` both when `P` is differentiable on `[0, ∞)` and `0 ≤ b`
   (`concaveOn_mul_demand_add_const`) and when `P` is differentiable only on `(0, ∞)` with strictly
   positive rival supply `0 < b` (`concaveOn_mul_demand_add_const_pos`).
3. **Murphy–Sherali–Soyster Nash–NCP equivalence, diagonal monotonicity, and nonsingularity**:
   characterization of 1D concave maximization on `[0, ∞)`
   (`isMaxOn_Ici_iff_deriv_nonpos_mul_eq_zero`), equivalence between `IsOligopolyEquilibrium` and
   `Complementarity.IsNCPSolution` (and explicit KKT complementarity conditions) on `[0, ∞)` and
   `(0, ∞)`, positivity of aggregate rival output for positive profiles (`rival_sum_pos_of_pos`),
   diagonal monotonicity of `oligopolyNCPMap` in each firm's output, nonsingularity of the Jacobian
   of `oligopolyNCPMap` (`isUnit_jacobianMatrix_oligopolyNCPMap`), and a concrete two-firm duopoly
   witness.

## Main declarations

- `oligopolyProfit`, `oligopolyProfit_def`, `oligopolyProfit_apply`, `oligopolyProfit_update_eq`:
  firm profit functional and unilateral-update evaluation.
- `IsOligopolyEquilibrium`, `isOligopolyEquilibrium_def`, `isOligopolyEquilibrium_iff`,
  `isOligopolyEquilibrium_iff_forall_isMaxOn`: Cournot–Nash equilibrium on `[0, ∞)`.
- `oligopolyNCPMap`, `oligopolyNCPMap_def`, `oligopolyNCPMap_apply`,
  `oligopolyNCPMap_update_apply`: Murphy–Sherali–Soyster nonlinear complementarity operator.
- `concaveOn_mul_demand_add_const`, `concaveOn_mul_demand_add_const_pos`: concavity of
  `q ↦ q * P (q + b)` on `[0, ∞)` on closed and open demand domains.
- `isMaxOn_Ici_iff_deriv_nonpos_mul_eq_zero`: first-order KKT optimality for concave functions on
  `[0, ∞)`.
- `rival_sum_pos_of_pos`: strict positivity of rival aggregate supply for positive output profiles
  when at least two firms are present.
- `isOligopolyEquilibrium_iff_isNCPSolution`, `isOligopolyEquilibrium_iff_kkt_system`,
  `isOligopolyEquilibrium_iff_isNCPSolution_pos`: Murphy–Sherali–Soyster equivalence theorems.
- `monotoneOn_oligopolyNCPMap_update`, `monotoneOn_oligopolyNCPMap_update_pos`: diagonal
  monotonicity of the oligopoly NCP map.
- `isUnit_jacobianMatrix_oligopolyNCPMap`: nonsingularity of `Complementarity.jacobianMatrix`
  for `oligopolyNCPMap` under nondecreasing marginal costs and strictly concave industry revenue.
- `exists_oligopolyEquilibrium_fin_two`: concrete two-firm duopoly witness.

## Source correspondence

Anchored to `main.tex`, Section 1 (lines 140–156):

- `\label{obj}` (lines 142–146): `oligopolyProfit`, `oligopolyProfit_def`, `oligopolyProfit_apply`,
  `oligopolyProfit_update_eq`, `IsOligopolyEquilibrium`, `isOligopolyEquilibrium_def`,
  `isOligopolyEquilibrium_iff`, `isOligopolyEquilibrium_iff_forall_isMaxOn`.
- `\label{22}` and lines 147–155: `oligopolyNCPMap`, `oligopolyNCPMap_def`,
  `oligopolyNCPMap_apply`, `oligopolyNCPMap_update_apply`, `concaveOn_mul_demand_add_const`,
  `concaveOn_mul_demand_add_const_pos`, `isMaxOn_Ici_iff_deriv_nonpos_mul_eq_zero`,
  `rival_sum_pos_of_pos`, `isOligopolyEquilibrium_iff_isNCPSolution`,
  `isOligopolyEquilibrium_iff_kkt_system`, `isOligopolyEquilibrium_iff_isNCPSolution_pos`.
- Line 156 (diagonal monotonicity and nonsingularity of the NCP Jacobian):
  `monotoneOn_oligopolyNCPMap_update`, `monotoneOn_oligopolyNCPMap_update_pos`,
  `isUnit_jacobianMatrix_oligopolyNCPMap`.
- Non-vacuity witness: `exists_oligopolyEquilibrium_fin_two`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_07966

open GameTheory

section OligopolyDefinitions

private lemma sum_update_eq_add_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ι → ℝ) (i : ι) (q : ℝ) :
    ∑ j, Function.update Q i q j = q + ∑ j ∈ Finset.univ.erase i, Q j := by
  rw [← Finset.add_sum_erase Finset.univ (Function.update Q i q) (Finset.mem_univ i),
    Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Profit of firm `i` in a Cournot oligopoly with inverse demand `P` and firm cost functions `c`
at output profile `Q`, defined as `Q i * P (∑ j, Q j) - c i (Q i)`. -/
noncomputable def oligopolyProfit {ι : Type*} [Fintype ι] (P : ℝ → ℝ) (c : ι → ℝ → ℝ) (i : ι)
    (Q : ι → ℝ) : ℝ :=
  Q i * P (∑ j, Q j) - c i (Q i)

/-- Definitional equality for `oligopolyProfit`. -/
theorem oligopolyProfit_def {ι : Type*} [Fintype ι] (P : ℝ → ℝ) (c : ι → ℝ → ℝ) :
    oligopolyProfit P c = fun i Q ↦ Q i * P (∑ j, Q j) - c i (Q i) :=
  rfl

/-- Pointwise evaluation of `oligopolyProfit`. -/
@[simp, grind =]
theorem oligopolyProfit_apply {ι : Type*} [Fintype ι] (P : ℝ → ℝ) (c : ι → ℝ → ℝ) (i : ι)
    (Q : ι → ℝ) :
    oligopolyProfit P c i Q = Q i * P (∑ j, Q j) - c i (Q i) :=
  rfl

/-- Unilateral-update evaluation of `oligopolyProfit`, separating firm `i`'s output `q`
from the aggregate rival supply `∑ j ∈ Finset.univ.erase i, Q j`. -/
theorem oligopolyProfit_update_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ℝ → ℝ) (c : ι → ℝ → ℝ) (i : ι) (Q : ι → ℝ) (q : ℝ) :
    oligopolyProfit P c i (Function.update Q i q) =
      q * P (q + ∑ j ∈ Finset.univ.erase i, Q j) - c i q := by
  rw [oligopolyProfit_apply, Function.update_self, sum_update_eq_add_erase]

/-- A profile `QStar : ι → ℝ` is a Cournot oligopoly Nash equilibrium for inverse demand `P` and
cost functions `c` if it is a constrained pure Nash equilibrium on `[0, ∞)` for `oligopolyProfit`.
-/
def IsOligopolyEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ℝ → ℝ) (c : ι → ℝ → ℝ)
    (QStar : ι → ℝ) : Prop :=
  IsNashEquilibriumOn (fun _ ↦ Set.Ici (0 : ℝ)) (oligopolyProfit P c) QStar

/-- Definitional equality for `IsOligopolyEquilibrium`. -/
theorem isOligopolyEquilibrium_def {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ℝ → ℝ)
    (c : ι → ℝ → ℝ) (QStar : ι → ℝ) :
    IsOligopolyEquilibrium P c QStar =
      IsNashEquilibriumOn (fun _ ↦ Set.Ici (0 : ℝ)) (oligopolyProfit P c) QStar :=
  rfl

/-- Logical characterization of `IsOligopolyEquilibrium` via nonnegative outputs and
unilateral profit maximization against rival outputs. -/
@[simp, grind =]
theorem isOligopolyEquilibrium_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ℝ → ℝ}
    {c : ι → ℝ → ℝ} {QStar : ι → ℝ} :
    IsOligopolyEquilibrium P c QStar ↔
      (∀ i, 0 ≤ QStar i) ∧
        ∀ i, ∀ q : ℝ, 0 ≤ q →
          q * P (q + ∑ j ∈ Finset.univ.erase i, QStar j) - c i q ≤
            QStar i * P (∑ j, QStar j) - c i (QStar i) := by
  rw [isOligopolyEquilibrium_def, isNashEquilibriumOn_iff]
  simp only [Set.mem_Ici]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall₂_congr fun q _ ↦ ?_
  rw [oligopolyProfit_update_eq, oligopolyProfit_apply]

/-- Characterization of `IsOligopolyEquilibrium` in terms of `IsMaxOn` on `[0, ∞)` for
each firm's unilateral profit function. -/
theorem isOligopolyEquilibrium_iff_forall_isMaxOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ℝ → ℝ} {c : ι → ℝ → ℝ} {QStar : ι → ℝ} :
    IsOligopolyEquilibrium P c QStar ↔
      (∀ i, 0 ≤ QStar i) ∧
        ∀ i, IsMaxOn (fun q ↦ q * P (q + ∑ j ∈ Finset.univ.erase i, QStar j) - c i q)
          (Set.Ici (0 : ℝ)) (QStar i) := by
  rw [isOligopolyEquilibrium_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hsum : QStar i + ∑ j ∈ Finset.univ.erase i, QStar j = ∑ j, QStar j :=
    Finset.add_sum_erase Finset.univ QStar (Finset.mem_univ i)
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_Ici, hsum]

/-- The Murphy–Sherali–Soyster nonlinear complementarity map for Cournot oligopoly with inverse
demand `P`, demand derivative `P'`, and marginal costs `c'`:
`oligopolyNCPMap P P' c' Q i = c' i (Q i) - P (∑ j, Q j) - Q i * P' (∑ j, Q j)`. -/
noncomputable def oligopolyNCPMap {ι : Type*} [Fintype ι] (P P' : ℝ → ℝ) (c' : ι → ℝ → ℝ)
    (Q : ι → ℝ) (i : ι) : ℝ :=
  c' i (Q i) - P (∑ j, Q j) - Q i * P' (∑ j, Q j)

/-- Definitional equality for `oligopolyNCPMap`. -/
theorem oligopolyNCPMap_def {ι : Type*} [Fintype ι] (P P' : ℝ → ℝ) (c' : ι → ℝ → ℝ) :
    oligopolyNCPMap P P' c' =
      fun Q i ↦ c' i (Q i) - P (∑ j, Q j) - Q i * P' (∑ j, Q j) :=
  rfl

/-- Pointwise coordinate evaluation of `oligopolyNCPMap`. -/
@[simp, grind =]
theorem oligopolyNCPMap_apply {ι : Type*} [Fintype ι] (P P' : ℝ → ℝ) (c' : ι → ℝ → ℝ)
    (Q : ι → ℝ) (i : ι) :
    oligopolyNCPMap P P' c' Q i = c' i (Q i) - P (∑ j, Q j) - Q i * P' (∑ j, Q j) :=
  rfl

/-- Unilateral-update evaluation of `oligopolyNCPMap` at coordinate `i`. -/
theorem oligopolyNCPMap_update_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (P P' : ℝ → ℝ)
    (c' : ι → ℝ → ℝ) (Q : ι → ℝ) (i : ι) (q : ℝ) :
    oligopolyNCPMap P P' c' (Function.update Q i q) i =
      c' i q - P (q + ∑ j ∈ Finset.univ.erase i, Q j) -
        q * P' (q + ∑ j ∈ Finset.univ.erase i, Q j) := by
  rw [oligopolyNCPMap_apply, Function.update_self, sum_update_eq_add_erase]

end OligopolyDefinitions

section UnilateralRevenueConcavity

private lemma antitoneOn_hasDerivWithinAt_nonpos {S : Set ℝ} {P : ℝ → ℝ} {t p' : ℝ}
    (ht : t ∈ S) (hIoi : Set.Ioi t ⊆ S) (hP_anti : AntitoneOn P S)
    (hP_deriv : HasDerivWithinAt P p' S t) :
    p' ≤ 0 := by
  have htend :=
    (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp (hP_deriv.mono hIoi)
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hts : t < s := hs
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hP_anti ht (hIoi hs) hts.le))
    (sub_nonneg.mpr hts.le)

private lemma hasDerivWithinAt_mul_demand_add_const {S : Set ℝ} {P P' : ℝ → ℝ} {b q : ℝ}
    (hmaps : Set.MapsTo (· + b) (Set.Ici (0 : ℝ)) S)
    (hP_deriv : HasDerivWithinAt P (P' (q + b)) S (q + b)) :
    HasDerivWithinAt (fun x ↦ x * P (x + b)) (P (q + b) + q * P' (q + b))
      (Set.Ici (0 : ℝ)) q := by
  have hadd : HasDerivWithinAt (fun x : ℝ ↦ x + b) 1 (Set.Ici (0 : ℝ)) q :=
    ((hasDerivAt_id' q).add_const b).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun x ↦ P (x + b)) (P' (q + b)) (Set.Ici (0 : ℝ)) q := by
    simpa only [Function.comp_def, mul_one] using hP_deriv.comp q hadd hmaps
  simpa only [one_mul] using (hasDerivAt_id' q).hasDerivWithinAt.fun_mul hcomp

private lemma antitoneOn_marginal_revenue {S : Set ℝ} {P P' : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hmaps : Set.MapsTo (· + b) (Set.Ici (0 : ℝ)) S)
    (hIoi : ∀ t ∈ S, Set.Ioi t ⊆ S) (hP_anti : AntitoneOn P S)
    (hR_conc : ConcaveOn ℝ S (fun t ↦ t * P t))
    (hP_deriv : ∀ t ∈ S, HasDerivWithinAt P (P' t) S t) :
    AntitoneOn (fun q ↦ P (q + b) + q * P' (q + b)) (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · rfl
  have hxS : x + b ∈ S := hmaps hx
  have hyS : y + b ∈ S := hmaps hy
  have hxyb : x + b < y + b := by linarith
  rcases le_or_gt (P' (y + b)) (P' (x + b)) with hle | hlt
  · have hP_le : P (y + b) ≤ P (x + b) := hP_anti hxS hyS hxyb.le
    have hP'_nonpos : P' (y + b) ≤ 0 :=
      antitoneOn_hasDerivWithinAt_nonpos hyS (hIoi _ hyS) hP_anti (hP_deriv _ hyS)
    have h1 : y * P' (y + b) ≤ x * P' (y + b) := mul_le_mul_of_nonpos_right hxy.le hP'_nonpos
    have h2 : x * P' (y + b) ≤ x * P' (x + b) := mul_le_mul_of_nonneg_left hle hx
    linarith
  · have hR_deriv : ∀ t ∈ S, HasDerivWithinAt (fun z ↦ z * P z) (P t + t * P' t) S t := by
      intro t ht
      simpa only [one_mul] using (hasDerivAt_id' t).hasDerivWithinAt.fun_mul (hP_deriv t ht)
    have hslope1 : slope (fun z ↦ z * P z) (x + b) (y + b) ≤ P (x + b) + (x + b) * P' (x + b) :=
      hR_conc.slope_le_of_hasDerivWithinAt hxS hyS hxyb (hR_deriv _ hxS)
    have hslope2 : P (y + b) + (y + b) * P' (y + b) ≤ slope (fun z ↦ z * P z) (x + b) (y + b) :=
      hR_conc.le_slope_of_hasDerivWithinAt hxS hyS hxyb (hR_deriv _ hyS)
    have hR_le : P (y + b) + (y + b) * P' (y + b) ≤ P (x + b) + (x + b) * P' (x + b) :=
      hslope2.trans hslope1
    have hb_mul : 0 ≤ b * (P' (y + b) - P' (x + b)) := mul_nonneg hb (sub_nonneg.mpr hlt.le)
    linarith

private lemma concaveOn_mul_demand_add_const_aux {S : Set ℝ} {P P' : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hmaps : Set.MapsTo (· + b) (Set.Ici (0 : ℝ)) S)
    (hIoi : ∀ t ∈ S, Set.Ioi t ⊆ S) (hP_anti : AntitoneOn P S)
    (hR_conc : ConcaveOn ℝ S (fun t ↦ t * P t))
    (hP_deriv : ∀ t ∈ S, HasDerivWithinAt P (P' t) S t) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun q ↦ q * P (q + b)) := by
  have hg_deriv : ∀ q ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun x ↦ x * P (x + b)) (P (q + b) + q * P' (q + b))
        (Set.Ici (0 : ℝ)) q :=
    fun q hq ↦ hasDerivWithinAt_mul_demand_add_const hmaps (hP_deriv _ (hmaps hq))
  have hg_cont : ContinuousOn (fun q ↦ q * P (q + b)) (Set.Ici (0 : ℝ)) :=
    fun q hq ↦ (hg_deriv q hq).continuousWithinAt
  have hg_diff : DifferentiableOn ℝ (fun q ↦ q * P (q + b)) (interior (Set.Ici (0 : ℝ))) := by
    rw [interior_Ici]
    exact fun q hq ↦ ((hg_deriv q hq.le).mono Set.Ioi_subset_Ici_self).differentiableWithinAt
  have hderiv_eq : (Set.Ioi (0 : ℝ)).EqOn (deriv (fun q ↦ q * P (q + b)))
      (fun q ↦ P (q + b) + q * P' (q + b)) :=
    deriv_eqOn isOpen_Ioi fun q hq ↦ (hg_deriv q hq.le).mono Set.Ioi_subset_Ici_self
  have h_anti : AntitoneOn (deriv (fun q ↦ q * P (q + b))) (interior (Set.Ici (0 : ℝ))) := by
    rw [interior_Ici]
    have hm := antitoneOn_marginal_revenue hb hmaps hIoi hP_anti hR_conc hP_deriv
    intro x hx y hy hxy
    rw [hderiv_eq hx, hderiv_eq hy]
    exact hm hx.le hy.le hxy
  exact h_anti.concaveOn_of_deriv (convex_Ici (0 : ℝ)) hg_cont hg_diff

/-- Concavity of a firm's unilateral revenue `q ↦ q * P (q + b)` on `[0, ∞)` when inverse demand
`P` is antitone and differentiable on `[0, ∞)`, industry revenue `t ↦ t * P t` is concave on
`[0, ∞)`, and aggregate rival supply satisfies `0 ≤ b`. -/
theorem concaveOn_mul_demand_add_const {P P' : ℝ → ℝ} {b : ℝ}
    (hP_anti : AntitoneOn P (Set.Ici (0 : ℝ)))
    (hR_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ t * P t))
    (hP_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt P (P' t) (Set.Ici (0 : ℝ)) t)
    (hb : 0 ≤ b) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun q ↦ q * P (q + b)) :=
  concaveOn_mul_demand_add_const_aux hb (fun _ hq ↦ add_nonneg hq hb)
    (fun _ ht ↦ Set.Ioi_subset_Ici ht) hP_anti hR_conc hP_deriv

/-- Concavity of a firm's unilateral revenue `q ↦ q * P (q + b)` on `[0, ∞)` when inverse demand
`P` is antitone and differentiable on the open half-line `(0, ∞)`, industry revenue `t ↦ t * P t`
is concave on `(0, ∞)`, and aggregate rival supply is strictly positive (`0 < b`). -/
theorem concaveOn_mul_demand_add_const_pos {P P' : ℝ → ℝ} {b : ℝ}
    (hP_anti : AntitoneOn P (Set.Ioi (0 : ℝ)))
    (hR_conc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ t * P t))
    (hP_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt P (P' t) t)
    (hb : 0 < b) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun q ↦ q * P (q + b)) :=
  concaveOn_mul_demand_add_const_aux hb.le (fun _ hq ↦ add_pos_of_nonneg_of_pos hq hb)
    (fun _ ht ↦ Set.Ioi_subset_Ioi ht.le) hP_anti hR_conc
    (fun t ht ↦ (hP_deriv t ht).hasDerivWithinAt)

end UnilateralRevenueConcavity

section ConcaveMaxOnIci

/-- First-order KKT optimality on `[0, ∞)` for a concave function `g : ℝ → ℝ` differentiable
within `[0, ∞)` at `qStar ≥ 0`: `qStar` maximizes `g` on `[0, ∞)` if and only if `g' ≤ 0` and
`g' * qStar = 0`. -/
theorem isMaxOn_Ici_iff_deriv_nonpos_mul_eq_zero {g : ℝ → ℝ} {g' qStar : ℝ}
    (hg : ConcaveOn ℝ (Set.Ici (0 : ℝ)) g) (hq : qStar ∈ Set.Ici (0 : ℝ))
    (hg' : HasDerivWithinAt g g' (Set.Ici (0 : ℝ)) qStar) :
    IsMaxOn g (Set.Ici (0 : ℝ)) qStar ↔ g' ≤ 0 ∧ g' * qStar = 0 := by
  constructor
  · intro hmax
    have hnonpos : g' ≤ 0 := by
      have htend :=
        (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
          (hg'.mono (Set.Ioi_subset_Ici hq))
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with q hq_gt
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hmax (Set.Ioi_subset_Ici hq hq_gt)))
        (sub_nonneg.mpr hq_gt.le)
    refine ⟨hnonpos, ?_⟩
    rcases eq_or_lt_of_le hq with rfl | hpos
    · simp only [mul_zero]
    · have hloc : IsLocalMax g qStar := hmax.isLocalMax (Ici_mem_nhds hpos)
      have hg_at : HasDerivAt g g' qStar := hg'.hasDerivAt (Ici_mem_nhds hpos)
      rw [hloc.hasDerivAt_eq_zero hg_at, zero_mul]
  · rintro ⟨hnonpos, hmul⟩ q hq_mem
    rcases lt_trichotomy q qStar with hlt | rfl | hgt
    · have hqStar_pos : 0 < qStar := lt_of_le_of_lt hq_mem hlt
      have hg'_zero : g' = 0 := (mul_eq_zero.mp hmul).resolve_right hqStar_pos.ne'
      have hslope : g' ≤ slope g q qStar :=
        hg.le_slope_of_hasDerivWithinAt hq_mem hq hlt hg'
      rw [hg'_zero, slope_def_field, le_div_iff₀ (sub_pos.mpr hlt), zero_mul, sub_nonneg] at hslope
      exact hslope
    · exact le_rfl
    · have hslope : slope g qStar q ≤ g' :=
        hg.slope_le_of_hasDerivWithinAt hq hq_mem hgt hg'
      have hslope_nonpos : slope g qStar q ≤ 0 := hslope.trans hnonpos
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt), zero_mul, sub_nonpos] at hslope_nonpos
      exact hslope_nonpos

end ConcaveMaxOnIci

section MurphySheraliSoyster

private lemma isOligopolyEquilibrium_iff_isNCPSolution_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set ℝ} {P P' : ℝ → ℝ} {c c' : ι → ℝ → ℝ} {QStar : ι → ℝ}
    (hc_conv : ∀ i, ConvexOn ℝ (Set.Ici (0 : ℝ)) (c i))
    (hc_deriv : ∀ i q, 0 ≤ q → HasDerivWithinAt (c i) (c' i q) (Set.Ici (0 : ℝ)) q)
    (hmaps : ∀ i, (∀ j, 0 ≤ QStar j) →
      Set.MapsTo (· + ∑ j ∈ Finset.univ.erase i, QStar j) (Set.Ici (0 : ℝ)) S)
    (hIoi : ∀ t ∈ S, Set.Ioi t ⊆ S)
    (hP_anti : AntitoneOn P S)
    (hR_conc : ConcaveOn ℝ S (fun t ↦ t * P t))
    (hP_deriv : ∀ t ∈ S, HasDerivWithinAt P (P' t) S t) :
    IsOligopolyEquilibrium P c QStar ↔
      Complementarity.IsNCPSolution (oligopolyNCPMap P P' c') QStar := by
  rw [isOligopolyEquilibrium_iff_forall_isMaxOn, Complementarity.isNCPSolution_iff]
  refine ⟨fun ⟨hQ, hmax⟩ ↦ ⟨hQ, ?_⟩, fun ⟨hQ, hncp⟩ ↦ ⟨hQ, ?_⟩⟩
  · have hKKT : ∀ i,
        P (∑ j, QStar j) + QStar i * P' (∑ j, QStar j) - c' i (QStar i) ≤ 0 ∧
        (P (∑ j, QStar j) + QStar i * P' (∑ j, QStar j) - c' i (QStar i)) * QStar i = 0 := by
      intro i
      have hb : 0 ≤ ∑ j ∈ Finset.univ.erase i, QStar j :=
        Finset.sum_nonneg fun j _ ↦ hQ j
      have hconc_rev : ConcaveOn ℝ (Set.Ici (0 : ℝ))
          (fun q ↦ q * P (q + ∑ j ∈ Finset.univ.erase i, QStar j)) :=
        concaveOn_mul_demand_add_const_aux hb (hmaps i hQ) hIoi hP_anti hR_conc hP_deriv
      have hconc_obj : ConcaveOn ℝ (Set.Ici (0 : ℝ))
          (fun q ↦ q * P (q + ∑ j ∈ Finset.univ.erase i, QStar j) - c i q) :=
        hconc_rev.sub (hc_conv i)
      have hsum : QStar i + ∑ j ∈ Finset.univ.erase i, QStar j = ∑ j, QStar j :=
        Finset.add_sum_erase Finset.univ QStar (Finset.mem_univ i)
      have hrev_deriv : HasDerivWithinAt
          (fun q ↦ q * P (q + ∑ j ∈ Finset.univ.erase i, QStar j))
          (P (∑ j, QStar j) + QStar i * P' (∑ j, QStar j)) (Set.Ici (0 : ℝ)) (QStar i) := by
        have hd := hasDerivWithinAt_mul_demand_add_const (hmaps i hQ)
          (hP_deriv _ (hmaps i hQ (hQ i)))
        rwa [hsum] at hd
      have hobj_deriv : HasDerivWithinAt
          (fun q ↦ q * P (q + ∑ j ∈ Finset.univ.erase i, QStar j) - c i q)
          (P (∑ j, QStar j) + QStar i * P' (∑ j, QStar j) - c' i (QStar i))
          (Set.Ici (0 : ℝ)) (QStar i) :=
        hrev_deriv.sub (hc_deriv i (QStar i) (hQ i))
      exact (isMaxOn_Ici_iff_deriv_nonpos_mul_eq_zero hconc_obj (hQ i) hobj_deriv).mp (hmax i)
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [oligopolyNCPMap_apply]
      linarith [(hKKT i).1]
    · rw [oligopolyNCPMap_apply]
      have hi := (hKKT i).2
      linear_combination -hi
  · intro i
    have hb : 0 ≤ ∑ j ∈ Finset.univ.erase i, QStar j :=
      Finset.sum_nonneg fun j _ ↦ hQ j
    have hconc_rev : ConcaveOn ℝ (Set.Ici (0 : ℝ))
        (fun q ↦ q * P (q + ∑ j ∈ Finset.univ.erase i, QStar j)) :=
      concaveOn_mul_demand_add_const_aux hb (hmaps i hQ) hIoi hP_anti hR_conc hP_deriv
    have hconc_obj : ConcaveOn ℝ (Set.Ici (0 : ℝ))
        (fun q ↦ q * P (q + ∑ j ∈ Finset.univ.erase i, QStar j) - c i q) :=
      hconc_rev.sub (hc_conv i)
    have hsum : QStar i + ∑ j ∈ Finset.univ.erase i, QStar j = ∑ j, QStar j :=
      Finset.add_sum_erase Finset.univ QStar (Finset.mem_univ i)
    have hrev_deriv : HasDerivWithinAt
        (fun q ↦ q * P (q + ∑ j ∈ Finset.univ.erase i, QStar j))
        (P (∑ j, QStar j) + QStar i * P' (∑ j, QStar j)) (Set.Ici (0 : ℝ)) (QStar i) := by
      have hd := hasDerivWithinAt_mul_demand_add_const (hmaps i hQ)
        (hP_deriv _ (hmaps i hQ (hQ i)))
      rwa [hsum] at hd
    have hobj_deriv : HasDerivWithinAt
        (fun q ↦ q * P (q + ∑ j ∈ Finset.univ.erase i, QStar j) - c i q)
        (P (∑ j, QStar j) + QStar i * P' (∑ j, QStar j) - c' i (QStar i))
        (Set.Ici (0 : ℝ)) (QStar i) :=
      hrev_deriv.sub (hc_deriv i (QStar i) (hQ i))
    refine (isMaxOn_Ici_iff_deriv_nonpos_mul_eq_zero hconc_obj (hQ i) hobj_deriv).mpr ⟨?_, ?_⟩
    · have h1 := hncp.1 i
      rw [oligopolyNCPMap_apply] at h1
      linarith
    · have h2 := hncp.2 i
      rw [oligopolyNCPMap_apply] at h2
      linear_combination -h2

/-- **Murphy–Sherali–Soyster (1982) Nash–NCP equivalence** on `[0, ∞)`: when every cost function
`c i` is convex and differentiable on `[0, ∞)`, inverse demand `P` is antitone (e.g., strictly
decreasing via `StrictAntiOn.antitoneOn`) and differentiable on `[0, ∞)`, and industry revenue
`t ↦ t * P t` is concave on `[0, ∞)`, a profile `QStar` is a Cournot oligopoly equilibrium if and
only if it solves `NCP(oligopolyNCPMap P P' c')`. -/
theorem isOligopolyEquilibrium_iff_isNCPSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P P' : ℝ → ℝ} {c c' : ι → ℝ → ℝ} {QStar : ι → ℝ}
    (hc_conv : ∀ i, ConvexOn ℝ (Set.Ici (0 : ℝ)) (c i))
    (hc_deriv : ∀ i q, 0 ≤ q → HasDerivWithinAt (c i) (c' i q) (Set.Ici (0 : ℝ)) q)
    (hP_anti : AntitoneOn P (Set.Ici (0 : ℝ)))
    (hR_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ t * P t))
    (hP_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici (0 : ℝ)) t) :
    IsOligopolyEquilibrium P c QStar ↔
      Complementarity.IsNCPSolution (oligopolyNCPMap P P' c') QStar :=
  isOligopolyEquilibrium_iff_isNCPSolution_aux hc_conv hc_deriv
    (fun _ hQ _ hq ↦ add_nonneg hq (Finset.sum_nonneg fun j _ ↦ hQ j))
    (fun _ ht ↦ Set.Ioi_subset_Ici ht) hP_anti hR_conc hP_deriv

/-- Explicit KKT complementarity system characterization of `IsOligopolyEquilibrium`
under the Murphy–Sherali–Soyster hypotheses on `[0, ∞)`. -/
theorem isOligopolyEquilibrium_iff_kkt_system {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P P' : ℝ → ℝ} {c c' : ι → ℝ → ℝ} {QStar : ι → ℝ}
    (hc_conv : ∀ i, ConvexOn ℝ (Set.Ici (0 : ℝ)) (c i))
    (hc_deriv : ∀ i q, 0 ≤ q → HasDerivWithinAt (c i) (c' i q) (Set.Ici (0 : ℝ)) q)
    (hP_anti : AntitoneOn P (Set.Ici (0 : ℝ)))
    (hR_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ t * P t))
    (hP_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici (0 : ℝ)) t) :
    IsOligopolyEquilibrium P c QStar ↔
      (∀ i, (P (∑ j, QStar j) + QStar i * P' (∑ j, QStar j) - c' i (QStar i)) *
        QStar i = 0) ∧
      (∀ i, 0 ≤ c' i (QStar i) - P (∑ j, QStar j) - QStar i * P' (∑ j, QStar j)) ∧
      (∀ i, 0 ≤ QStar i) := by
  rw [isOligopolyEquilibrium_iff_isNCPSolution hc_conv hc_deriv hP_anti hR_conc hP_deriv,
    Complementarity.isNCPSolution_iff]
  simp only [oligopolyNCPMap_apply]
  refine ⟨fun ⟨hQ, hf, hmul⟩ ↦ ⟨fun i ↦ ?_, hf, hQ⟩, fun ⟨hmul, hf, hQ⟩ ↦ ⟨hQ, hf, fun i ↦ ?_⟩⟩
  · linear_combination -(hmul i)
  · linear_combination -(hmul i)

/-- **Murphy–Sherali–Soyster (1982) Nash–NCP equivalence** on `(0, ∞)` with strictly positive
rival supplies: when `P` is antitone and differentiable on `(0, ∞)`, `t ↦ t * P t` is concave on
`(0, ∞)`, and `0 < ∑ j ∈ Finset.univ.erase i, QStar j` for every firm `i`, `QStar` is a Cournot
oligopoly equilibrium if and only if it solves `NCP(oligopolyNCPMap P P' c')`. -/
theorem isOligopolyEquilibrium_iff_isNCPSolution_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P P' : ℝ → ℝ} {c c' : ι → ℝ → ℝ} {QStar : ι → ℝ}
    (hc_conv : ∀ i, ConvexOn ℝ (Set.Ici (0 : ℝ)) (c i))
    (hc_deriv : ∀ i q, 0 ≤ q → HasDerivWithinAt (c i) (c' i q) (Set.Ici (0 : ℝ)) q)
    (hP_anti : AntitoneOn P (Set.Ioi (0 : ℝ)))
    (hR_conc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ t * P t))
    (hP_deriv : ∀ t > (0 : ℝ), HasDerivAt P (P' t) t)
    (hQ_pos : ∀ i, 0 < ∑ j ∈ Finset.univ.erase i, QStar j) :
    IsOligopolyEquilibrium P c QStar ↔
      Complementarity.IsNCPSolution (oligopolyNCPMap P P' c') QStar :=
  isOligopolyEquilibrium_iff_isNCPSolution_aux hc_conv hc_deriv
    (fun i _ _ hq ↦ add_pos_of_nonneg_of_pos hq (hQ_pos i))
    (fun _ ht ↦ Set.Ioi_subset_Ioi ht.le) hP_anti hR_conc
    (fun t ht ↦ (hP_deriv t ht).hasDerivWithinAt)

/-- In an oligopoly with at least two firms (`1 < Fintype.card ι`), strictly positive outputs
`0 < Q j` imply strictly positive aggregate rival supply `0 < ∑ j ∈ Finset.univ.erase i, Q j` for
every firm `i`. -/
theorem rival_sum_pos_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 1 < Fintype.card ι) {Q : ι → ℝ} (hQ : ∀ j, 0 < Q j) (i : ι) :
    0 < ∑ j ∈ Finset.univ.erase i, Q j := by
  refine Finset.sum_pos (fun j _ ↦ hQ j) ?_
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hcard_erase := congr_arg Finset.card hemp
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Finset.card_empty]
    at hcard_erase
  omega

private lemma monotoneOn_oligopolyNCPMap_update_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set ℝ} {P P' : ℝ → ℝ} {c : ι → ℝ → ℝ} {c' : ι → ℝ → ℝ} {Q : ι → ℝ} {i : ι}
    (hc_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (c i))
    (hc_deriv : ∀ q, 0 ≤ q → HasDerivWithinAt (c i) (c' i q) (Set.Ici (0 : ℝ)) q)
    (hQ_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, Q j)
    (hmaps : Set.MapsTo (· + ∑ j ∈ Finset.univ.erase i, Q j) (Set.Ici (0 : ℝ)) S)
    (hIoi : ∀ t ∈ S, Set.Ioi t ⊆ S)
    (hP_anti : AntitoneOn P S)
    (hR_conc : ConcaveOn ℝ S (fun t ↦ t * P t))
    (hP_deriv : ∀ t ∈ S, HasDerivWithinAt P (P' t) S t) :
    MonotoneOn (fun q ↦ oligopolyNCPMap P P' c' (Function.update Q i q) i)
      (Set.Ici (0 : ℝ)) := by
  have hc'_mono : MonotoneOn (c' i) (Set.Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · rfl
    exact (hc_conv.le_slope_of_hasDerivWithinAt hx hy hxy (hc_deriv x hx)).trans
      (hc_conv.slope_le_of_hasDerivWithinAt hx hy hxy (hc_deriv y hy))
  have hrev_anti :
      AntitoneOn (fun q ↦ P (q + ∑ j ∈ Finset.univ.erase i, Q j) +
        q * P' (q + ∑ j ∈ Finset.univ.erase i, Q j)) (Set.Ici (0 : ℝ)) :=
    antitoneOn_marginal_revenue hQ_nn hmaps hIoi hP_anti hR_conc hP_deriv
  intro x hx y hy hxy
  simp only [oligopolyNCPMap_update_apply]
  have h1 : c' i x ≤ c' i y := hc'_mono hx hy hxy
  have h2 : P (y + ∑ j ∈ Finset.univ.erase i, Q j) +
      y * P' (y + ∑ j ∈ Finset.univ.erase i, Q j) ≤
      P (x + ∑ j ∈ Finset.univ.erase i, Q j) +
      x * P' (x + ∑ j ∈ Finset.univ.erase i, Q j) := hrev_anti hx hy hxy
  linarith

/-- Diagonal monotonicity of `oligopolyNCPMap` on `[0, ∞)`: holding rival supplies `Q j`
(`j ≠ i`) fixed with `0 ≤ ∑ j ∈ Finset.univ.erase i, Q j`, the `i`-th coordinate map
`q ↦ oligopolyNCPMap P P' c' (Function.update Q i q) i` is monotone increasing on `[0, ∞)`. -/
theorem monotoneOn_oligopolyNCPMap_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P P' : ℝ → ℝ} {c : ι → ℝ → ℝ} {c' : ι → ℝ → ℝ} {Q : ι → ℝ} {i : ι}
    (hc_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (c i))
    (hc_deriv : ∀ q, 0 ≤ q → HasDerivWithinAt (c i) (c' i q) (Set.Ici (0 : ℝ)) q)
    (hP_anti : AntitoneOn P (Set.Ici (0 : ℝ)))
    (hR_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ t * P t))
    (hP_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici (0 : ℝ)) t)
    (hQ_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, Q j) :
    MonotoneOn (fun q ↦ oligopolyNCPMap P P' c' (Function.update Q i q) i)
      (Set.Ici (0 : ℝ)) :=
  monotoneOn_oligopolyNCPMap_update_aux hc_conv hc_deriv hQ_nn
    (fun _ hq ↦ add_nonneg hq hQ_nn) (fun _ ht ↦ Set.Ioi_subset_Ici ht) hP_anti hR_conc hP_deriv

/-- Diagonal monotonicity of `oligopolyNCPMap` on `[0, ∞)` when inverse demand `P` is only
assumed antitone, revenue-concave, and differentiable on `(0, ∞)` and aggregate rival supply
is strictly positive (`0 < ∑ j ∈ Finset.univ.erase i, Q j`). -/
theorem monotoneOn_oligopolyNCPMap_update_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P P' : ℝ → ℝ} {c : ι → ℝ → ℝ} {c' : ι → ℝ → ℝ} {Q : ι → ℝ} {i : ι}
    (hc_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (c i))
    (hc_deriv : ∀ q, 0 ≤ q → HasDerivWithinAt (c i) (c' i q) (Set.Ici (0 : ℝ)) q)
    (hP_anti : AntitoneOn P (Set.Ioi (0 : ℝ)))
    (hR_conc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ t * P t))
    (hP_deriv : ∀ t > (0 : ℝ), HasDerivAt P (P' t) t)
    (hQ_pos : 0 < ∑ j ∈ Finset.univ.erase i, Q j) :
    MonotoneOn (fun q ↦ oligopolyNCPMap P P' c' (Function.update Q i q) i)
      (Set.Ici (0 : ℝ)) :=
  monotoneOn_oligopolyNCPMap_update_aux hc_conv hc_deriv hQ_pos.le
    (fun _ hq ↦ add_pos_of_nonneg_of_pos hq hQ_pos) (fun _ ht ↦ Set.Ioi_subset_Ioi ht.le)
    hP_anti hR_conc (fun t ht ↦ (hP_deriv t ht).hasDerivWithinAt)

private lemma hasFDerivAt_oligopolyNCPMap {ι : Type*} [Fintype ι]
    {P P' P'' : ℝ → ℝ} {c' c'' : ι → ℝ → ℝ} {Q : ι → ℝ}
    (hc'_deriv : ∀ i, HasDerivAt (c' i) (c'' i (Q i)) (Q i))
    (hP'_deriv : HasDerivAt P (P' (∑ j, Q j)) (∑ j, Q j))
    (hP''_deriv : HasDerivAt P' (P'' (∑ j, Q j)) (∑ j, Q j)) :
    ∃ L : (ι → ℝ) →L[ℝ] (ι → ℝ),
      HasFDerivAt (oligopolyNCPMap P P' c') L Q ∧
      ∀ v i, L v i =
        (c'' i (Q i) - P' (∑ j, Q j)) * v i +
          (-P' (∑ j, Q j) - Q i * P'' (∑ j, Q j)) * (∑ j, v j) := by
  let proj : ι → (ι → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
  let sumCLM : (ι → ℝ) →L[ℝ] ℝ := ∑ j : ι, proj j
  have hsum : HasFDerivAt (fun x : ι → ℝ ↦ ∑ j, x j) sumCLM Q := by
    have hsum' := HasFDerivAt.sum (u := Finset.univ) (x := Q) fun j _ ↦ (proj j).hasFDerivAt
    convert hsum' using 1
    ext x
    simp only [proj, Finset.sum_apply, ContinuousLinearMap.proj_apply]
  have hP_comp : HasFDerivAt (fun x : ι → ℝ ↦ P (∑ j, x j))
      ((ContinuousLinearMap.toSpanSingleton ℝ (P' (∑ j, Q j))).comp sumCLM) Q :=
    hP'_deriv.hasFDerivAt.comp Q hsum
  have hP'_comp : HasFDerivAt (fun x : ι → ℝ ↦ P' (∑ j, x j))
      ((ContinuousLinearMap.toSpanSingleton ℝ (P'' (∑ j, Q j))).comp sumCLM) Q :=
    hP''_deriv.hasFDerivAt.comp Q hsum
  let Lcoord : ι → (ι → ℝ) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.toSpanSingleton ℝ (c'' i (Q i))).comp (proj i) -
      (ContinuousLinearMap.toSpanSingleton ℝ (P' (∑ j, Q j))).comp sumCLM -
      (Q i • ((ContinuousLinearMap.toSpanSingleton ℝ (P'' (∑ j, Q j))).comp sumCLM) +
        P' (∑ j, Q j) • proj i)
  refine ⟨ContinuousLinearMap.pi Lcoord, hasFDerivAt_pi.mpr fun i ↦ ?_, fun v i ↦ ?_⟩
  · have hc_i : HasFDerivAt (fun x : ι → ℝ ↦ c' i (x i))
        ((ContinuousLinearMap.toSpanSingleton ℝ (c'' i (Q i))).comp (proj i)) Q :=
      (hc'_deriv i).hasFDerivAt.comp Q (proj i).hasFDerivAt
    have hmul_i : HasFDerivAt (fun x : ι → ℝ ↦ x i * P' (∑ j, x j))
        (Q i • ((ContinuousLinearMap.toSpanSingleton ℝ (P'' (∑ j, Q j))).comp sumCLM) +
          P' (∑ j, Q j) • proj i) Q :=
      (proj i).hasFDerivAt.mul hP'_comp
    exact (hc_i.sub hP_comp).sub hmul_i
  · simp only [Lcoord, sumCLM, proj, ContinuousLinearMap.pi_apply,
      sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
      ContinuousLinearMap.proj_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_eq_mul]
    ring

/-- Nonsingularity of the Jacobian matrix of `oligopolyNCPMap` at any nonnegative output profile
`Q` where marginal costs are nondecreasing (`0 ≤ c'' i (Q i)`), inverse demand is strictly
decreasing (`P' (∑ j, Q j) < 0`), and industry revenue is strictly concave
(`2 * P' (∑ j, Q j) + (∑ j, Q j) * P'' (∑ j, Q j) < 0`). -/
theorem isUnit_jacobianMatrix_oligopolyNCPMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P P' P'' : ℝ → ℝ} {c' c'' : ι → ℝ → ℝ} {Q : ι → ℝ}
    (hQ : ∀ i, 0 ≤ Q i)
    (hc'_deriv : ∀ i, HasDerivAt (c' i) (c'' i (Q i)) (Q i))
    (hc''_nonneg : ∀ i, 0 ≤ c'' i (Q i))
    (hP'_deriv : HasDerivAt P (P' (∑ j, Q j)) (∑ j, Q j))
    (hP''_deriv : HasDerivAt P' (P'' (∑ j, Q j)) (∑ j, Q j))
    (hP'_neg : P' (∑ j, Q j) < 0)
    (hR_strict_conc : 2 * P' (∑ j, Q j) + (∑ j, Q j) * P'' (∑ j, Q j) < 0) :
    IsUnit (Complementarity.jacobianMatrix (oligopolyNCPMap P P' c') Q) := by
  open scoped Matrix in
  obtain ⟨L, hL, hL_eval⟩ := hasFDerivAt_oligopolyNCPMap hc'_deriv hP'_deriv hP''_deriv
  let M : Matrix ι ι ℝ := Complementarity.jacobianMatrix (oligopolyNCPMap P P' c') Q
  let p₁ : ℝ := P' (∑ j, Q j)
  let p₂ : ℝ := P'' (∑ j, Q j)
  let d : ι → ℝ := fun i ↦ c'' i (Q i) - p₁
  let u : ι → ℝ := fun i ↦ -p₁ - Q i * p₂
  have hp₁_neg_pos : 0 < -p₁ := neg_pos.mpr hP'_neg
  have hd_ge : ∀ i, -p₁ ≤ d i := fun i ↦ by
    dsimp only [d]
    linarith [hc''_nonneg i]
  have hd_pos : ∀ i, 0 < d i := fun i ↦ lt_of_lt_of_le hp₁_neg_pos (hd_ge i)
  have hmulVec : ∀ v i, (M *ᵥ v) i = d i * v i + u i * (∑ j, v j) := by
    intro v i
    have h1 : (M *ᵥ v) i = L v i := by
      rw [Complementarity.jacobianMatrix_mulVec, hL.fderiv]
    rw [h1, hL_eval v i]
  have hinj : ∀ v : ι → ℝ, M *ᵥ v = 0 → v = 0 := by
    intro v hv
    set V : ℝ := ∑ j, v j
    have heq_coord : ∀ i, d i * v i + u i * V = 0 := fun i ↦ by
      have hi := congr_fun hv i
      rwa [hmulVec, Pi.zero_apply] at hi
    by_cases hV : V = 0
    · ext i
      have hi := heq_coord i
      rw [hV, mul_zero, add_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left (hd_pos i).ne'
    · have hv_coord : ∀ i, v i = -(u i / d i) * V := by
        intro i
        have hi := heq_coord i
        have hdi_ne : d i ≠ 0 := (hd_pos i).ne'
        calc
          v i = (d i * v i) / d i := by field_simp [hdi_ne]
          _ = (-u i * V) / d i := by
              congr 1
              linarith
          _ = -(u i / d i) * V := by ring
      have hV_eq : V = -(∑ i, u i / d i) * V := by
        calc
          V = ∑ i, v i := rfl
          _ = ∑ i, (-(u i / d i) * V) := Finset.sum_congr rfl fun i _ ↦ hv_coord i
          _ = -(∑ i, u i / d i) * V := by
              rw [← Finset.sum_mul, Finset.sum_neg_distrib]
      have hsum_zero : 1 + ∑ i, u i / d i = 0 := by
        have hmul_V : (1 + ∑ i, u i / d i) * V = 0 := by linarith
        exact (mul_eq_zero.mp hmul_V).resolve_right hV
      let s : Finset ι := Finset.univ.filter (fun i ↦ u i < 0)
      have hsplit : ∑ i, u i / d i =
          (∑ i ∈ s, u i / d i) + (∑ i ∈ Finset.univ.filter (fun i ↦ ¬u i < 0), u i / d i) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ u i < 0)
          (fun i ↦ u i / d i)).symm
      have hcomp_nonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ ¬u i < 0), u i / d i := by
        refine Finset.sum_nonneg fun i hi ↦ ?_
        have hui : 0 ≤ u i := not_lt.mp (Finset.mem_filter.mp hi).2
        exact div_nonneg hui (hd_pos i).le
      have hs_lb : ∑ i ∈ s, u i / (-p₁) ≤ ∑ i ∈ s, u i / d i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hui : u i < 0 := (Finset.mem_filter.mp hi).2
        exact (div_le_div_iff₀ hp₁_neg_pos (hd_pos i)).mpr
          (mul_le_mul_of_nonpos_left (hd_ge i) hui.le)
      have hs_eval : ∑ i ∈ s, u i / (-p₁) = (s.card : ℝ) - (∑ i ∈ s, Q i) * p₂ / (-p₁) := by
        have hp₁_ne : -p₁ ≠ 0 := hp₁_neg_pos.ne'
        have hterm : ∀ i, u i / (-p₁) = 1 - Q i * p₂ / (-p₁) := fun i ↦ by
          simp only [u, sub_div, div_self hp₁_ne]
        calc
          ∑ i ∈ s, u i / (-p₁) = ∑ i ∈ s, (1 - Q i * p₂ / (-p₁)) :=
            Finset.sum_congr rfl fun i _ ↦ hterm i
          _ = (∑ _ ∈ s, (1 : ℝ)) - ∑ i ∈ s, Q i * p₂ / (-p₁) :=
            Finset.sum_sub_distrib (fun _ ↦ (1 : ℝ)) (fun i ↦ Q i * p₂ / (-p₁))
          _ = (s.card : ℝ) - (∑ i ∈ s, Q i) * p₂ / (-p₁) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div, ← Finset.sum_mul]
      have hstrict_pos : 0 < 1 + ∑ i, u i / d i := by
        rcases s.eq_empty_or_nonempty with hemp | hne
        · have hs0 : ∑ i ∈ s, u i / d i = 0 := by simp [hemp]
          linarith
        · have hcard_ge : (1 : ℝ) ≤ (s.card : ℝ) := by
            exact_mod_cast Finset.one_le_card.mpr hne
          rcases le_or_gt p₂ 0 with hp₂ | hp₂
          · have hQ_sum_nn : 0 ≤ ∑ i ∈ s, Q i := Finset.sum_nonneg fun i _ ↦ hQ i
            have hdiv_nonpos : (∑ i ∈ s, Q i) * p₂ / (-p₁) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hQ_sum_nn hp₂)
                hp₁_neg_pos.le
            linarith
          · have hQ_sub : ∑ i ∈ s, Q i ≤ ∑ j, Q j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ ↦ hQ i)
            have hmul_sub : (∑ i ∈ s, Q i) * p₂ ≤ (∑ j, Q j) * p₂ :=
              mul_le_mul_of_nonneg_right hQ_sub hp₂.le
            have hR_lt : (∑ j, Q j) * p₂ < 2 * (-p₁) := by
              dsimp only [p₁, p₂] at hR_strict_conc ⊢
              linarith
            have hdiv_lt : (∑ i ∈ s, Q i) * p₂ / (-p₁) < 2 :=
              (div_lt_iff₀ hp₁_neg_pos).mpr (lt_of_le_of_lt hmul_sub hR_lt)
            linarith
      linarith
  refine (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr fun hdet ↦ ?_)
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne (hinj v hv_zero)

end MurphySheraliSoyster

section OligopolyWitness

/-- Concrete two-firm Cournot duopoly non-vacuity witness with linear inverse demand
`P(Q) = 10 - Q` and quadratic firm costs `c_i(q) = q^2`: every standing hypothesis of the
Murphy–Sherali–Soyster theorem holds, `QStar = (2, 2)` is both an NCP solution and a positive
Cournot oligopoly equilibrium, and the Jacobian matrix of `oligopolyNCPMap P P' c'` at `QStar` is
nonsingular (`IsUnit`) via `isUnit_jacobianMatrix_oligopolyNCPMap` with `P'' := fun _ ↦ 0` and
`c'' := fun _ _ ↦ 2`. -/
theorem exists_oligopolyEquilibrium_fin_two :
    ∃ (P P' : ℝ → ℝ) (c c' : Fin 2 → ℝ → ℝ) (QStar : Fin 2 → ℝ),
      (∀ i, ConvexOn ℝ (Set.Ici (0 : ℝ)) (c i)) ∧
      (∀ i q, 0 ≤ q → HasDerivWithinAt (c i) (c' i q) (Set.Ici (0 : ℝ)) q) ∧
      StrictAntiOn P (Set.Ici (0 : ℝ)) ∧
      ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ t * P t) ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici (0 : ℝ)) t) ∧
      (∀ i, 0 < QStar i) ∧
      IsOligopolyEquilibrium P c QStar ∧
      Complementarity.IsNCPSolution (oligopolyNCPMap P P' c') QStar ∧
      IsUnit (Complementarity.jacobianMatrix (oligopolyNCPMap P P' c') QStar) := by
  let P : ℝ → ℝ := fun t ↦ 10 - t
  let P' : ℝ → ℝ := fun _ ↦ -1
  let P'' : ℝ → ℝ := fun _ ↦ 0
  let c : Fin 2 → ℝ → ℝ := fun _ q ↦ q ^ 2
  let c' : Fin 2 → ℝ → ℝ := fun _ q ↦ 2 * q
  let c'' : Fin 2 → ℝ → ℝ := fun _ _ ↦ 2
  let QStar : Fin 2 → ℝ := fun _ ↦ 2
  have hc_conv : ∀ i, ConvexOn ℝ (Set.Ici (0 : ℝ)) (c i) := by
    refine fun _ ↦ ⟨convex_Ici (0 : ℝ), fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [c, smul_eq_mul]
    have hdiff : (a * x + b * y) ^ 2 - (a * x ^ 2 + b * y ^ 2) = -(a * b * (x - y) ^ 2) := by
      linear_combination (a * x ^ 2 + b * y ^ 2) * hab
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hc_deriv : ∀ i q, 0 ≤ q → HasDerivWithinAt (c i) (c' i q) (Set.Ici (0 : ℝ)) q := by
    intro _ q _
    have hsq : HasDerivWithinAt (fun x : ℝ ↦ x * x) (1 * q + q * 1) (Set.Ici (0 : ℝ)) q :=
      (hasDerivAt_id' q).hasDerivWithinAt.fun_mul (hasDerivAt_id' q).hasDerivWithinAt
    refine (hsq.congr (fun x _ ↦ by simp only [c, sq]) (by simp only [c, sq])).congr_deriv ?_
    dsimp only [c']
    ring
  have hP_strict : StrictAntiOn P (Set.Ici (0 : ℝ)) :=
    fun _ _ _ _ hab ↦ sub_lt_sub_left hab 10
  have hR_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ t * P t) := by
    refine ⟨convex_Ici (0 : ℝ), fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [P, smul_eq_mul]
    have hdiff : (a * x + b * y) * (10 - (a * x + b * y)) -
        (a * (x * (10 - x)) + b * (y * (10 - y))) = a * b * (x - y) ^ 2 := by
      linear_combination -(a * x ^ 2 + b * y ^ 2) * hab
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hP_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici (0 : ℝ)) t := by
    intro t _
    simpa only [P, P', zero_sub] using ((hasDerivAt_id' t).const_sub 10).hasDerivWithinAt
  have hQ_pos : ∀ i : Fin 2, 0 < QStar i := fun _ ↦ by norm_num [QStar]
  have hsum : ∑ j : Fin 2, QStar j = 4 := by
    norm_num [Fin.sum_univ_two, QStar]
  have hncp : Complementarity.IsNCPSolution (oligopolyNCPMap P P' c') QStar := by
    rw [Complementarity.isNCPSolution_iff]
    refine ⟨fun i ↦ (hQ_pos i).le, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      · simp only [oligopolyNCPMap_apply, P, P', c', QStar, hsum]
        norm_num
  have heq : IsOligopolyEquilibrium P c QStar :=
    (isOligopolyEquilibrium_iff_isNCPSolution hc_conv hc_deriv hP_strict.antitoneOn hR_conc
      hP_deriv).mpr hncp
  have hunit : IsUnit (Complementarity.jacobianMatrix (oligopolyNCPMap P P' c') QStar) :=
    isUnit_jacobianMatrix_oligopolyNCPMap (P'' := P'') (c'' := c'')
      (fun i ↦ (hQ_pos i).le)
      (fun i ↦ by simpa only [c', c'', mul_one] using (hasDerivAt_id' (QStar i)).const_mul 2)
      (fun _ ↦ by norm_num [c''])
      (by simpa only [P, P', zero_sub] using (hasDerivAt_id' (∑ j, QStar j)).const_sub 10)
      (hasDerivAt_const (∑ j, QStar j) (-1))
      (by norm_num [P'])
      (by norm_num [P', P''])
  exact ⟨P, P', c, c', QStar, hc_conv, hc_deriv, hP_strict, hR_conc, hP_deriv, hQ_pos, heq,
    hncp, hunit⟩

end OligopolyWitness

end Papers.arxiv_2209_07966

end
