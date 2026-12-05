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

public import Papers.arxiv_2209_07966.ComplementaritySystem
public import Papers.arxiv_2209_07966.ModifiedNewtonMethod
public import Papers.arxiv_2209_07966.OligopolyEquilibrium
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Five-Firm Cournot Oligopoly Model and End-to-End Convergence (`arXiv:2209.07966`, Section 4)

Formalization of the five-firm Cournot oligopolistic market equilibrium problem and end-to-end
modified Newton convergence in Section 4 (`\label{oliex}`, Table 1, lines 277–326)
of A. Dutta and A. K. Das (`arXiv:2209.07966`), proved under standard Lean axioms:

1. **Power cost and isoelastic demand functions**: `powerCost`, `powerMarginalCost`,
   `isoelasticDemand`, and `isoelasticDemandDeriv`, together with proofs of cost convexity and
   differentiability on `[0, ∞)` (`convexOn_powerCost`, `hasDerivWithinAt_powerCost`) and strict
   antitonicity, differentiability, and industry revenue concavity on `(0, ∞)` and `[0, ∞)`
   (`strictAntiOn_isoelasticDemand`, `hasDerivAt_isoelasticDemand`,
   `concaveOn_mul_isoelasticDemand`, `concaveOn_mul_isoelasticDemand_Ici`).
2. **Table 1 five-firm instantiation and equivalences**: exact parameters `exampleFirmN`,
   `exampleFirmL`, `exampleFirmBeta`, `exampleInitialPoint`, `exampleTolerance`, the demand curve
   inversion equivalence `exampleDemand_inv_iff`, and the combined equivalences
   `exampleOligopolyEquilibrium_iff_isNCPSolution` and
   `exampleOligopolyEquilibrium_iff_cubicNCPSysMap_eq_zero` under positive aggregate output
   `0 < ∑ j, QStar j`.
3. **End-to-end oligopoly modified Newton convergence and Section 4 equilibrium**: general local
   quartic convergence and finite-step tolerance termination for Cournot oligopolies
   (`oligopoly_modifiedNewtonSeq_quartic_convergence`), existence of a strictly positive five-firm
   equilibrium (`exists_exampleOligopolyEquilibrium`), instantiation to the Section 4 model at
   tolerance `e = 10^(-7)` (`exampleModel_modifiedNewton_quartic_convergence`), and verification
   that the four-decimal reported vector `exampleReportedPoint` does not yet satisfy the `10^(-7)`
   stopping criterion (`exampleReportedPoint_not_within_tolerance`).

## Main declarations

- `powerCost`, `powerMarginalCost`, `hasDerivWithinAt_powerCost`, `convexOn_powerCost`.
- `isoelasticDemand`, `isoelasticDemandDeriv`, `hasDerivAt_isoelasticDemand`,
  `strictAntiOn_isoelasticDemand`, `concaveOn_mul_isoelasticDemand`,
  `concaveOn_mul_isoelasticDemand_Ici`.
- `exampleFirmN`, `exampleFirmL`, `exampleFirmBeta`, `exampleInitialPoint`, `exampleTolerance`,
  `exampleDemand`, `exampleDemandDeriv`, `exampleDemand_inv_iff`, `exampleCost`,
  `exampleMarginalCost`.
- `exampleOligopolyEquilibrium_iff_isNCPSolution`,
  `exampleOligopolyEquilibrium_iff_cubicNCPSysMap_eq_zero`.
- `oligopoly_modifiedNewtonSeq_quartic_convergence`, `exists_exampleOligopolyEquilibrium`,
  `exampleModel_modifiedNewton_quartic_convergence`.
- `exampleReportedPoint`, `exampleReportedPoint_not_within_tolerance`.

## Source correspondence

- `main.tex`, Section 4 (`\label{oliex}`, lines 277–326):
  - `\label{olix}` (line 280): `powerCost`, `powerMarginalCost`.
  - Demand curve (line 284): `isoelasticDemand`, `isoelasticDemandDeriv`, `exampleDemand`,
    `exampleDemand_inv_iff`.
  - Table 1 (lines 288–304) and initial point / tolerance (lines 314–320):
    `exampleFirmN`, `exampleFirmL`, `exampleFirmBeta`, `exampleInitialPoint`, `exampleTolerance`.
  - Lines 308–312: `exampleOligopolyEquilibrium_iff_isNCPSolution`,
    `exampleOligopolyEquilibrium_iff_cubicNCPSysMap_eq_zero`.
  - Lines 314–326: `oligopoly_modifiedNewtonSeq_quartic_convergence`,
    `exists_exampleOligopolyEquilibrium`, `exampleModel_modifiedNewton_quartic_convergence`,
    `exampleReportedPoint`, `exampleReportedPoint_not_within_tolerance`.

## Formalization notes

See `Papers/arxiv_2209_07966/README.md` (`## Formalization Notes`) for documentation that the
four-decimal reported vector `(15.4293, 12.4986, 9.6635, 7.1651, 5.1326)^T` at line 321 has
Euclidean residual norm strictly exceeding the stated stopping tolerance `e = 10^(-7)`
(`exampleReportedPoint_not_within_tolerance`).
-/

@[expose] public section

namespace Papers.arxiv_2209_07966

open Complementarity GameTheory Optimization Filter Set
open scoped Topology Matrix

section CostAndDemandModels

/-- Total cost function `c_i(q) = n_i q + (β_i / (β_i + 1)) L_i^(1 / β_i) q^((β_i + 1) / β_i)`
from `\label{olix}` (`arXiv:2209.07966`, line 280). -/
noncomputable def powerCost (n L β q : ℝ) : ℝ :=
  n * q + (β / (β + 1)) * (L ^ (1 / β)) * (q ^ ((β + 1) / β))

/-- Marginal cost function `c_i'(q) = n_i + L_i^(1 / β_i) q^(1 / β_i)` associated to
`powerCost`. -/
noncomputable def powerMarginalCost (n L β q : ℝ) : ℝ :=
  n + (L ^ (1 / β)) * (q ^ (1 / β))

/-- Within `[0, ∞)`, `powerCost n L β` has derivative `powerMarginalCost n L β q` whenever
`0 < β`. -/
theorem hasDerivWithinAt_powerCost {n L β q : ℝ} (hβ : 0 < β) :
    HasDerivWithinAt (powerCost n L β) (powerMarginalCost n L β q) (Set.Ici (0 : ℝ)) q := by
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hβ1_pos : 0 < β + 1 := by linarith
  have hβ1_ne : β + 1 ≠ 0 := hβ1_pos.ne'
  have hexp_ge : 1 ≤ (β + 1) / β := by
    rw [le_div_iff₀ hβ]
    linarith
  have hexp_sub : (β + 1) / β - 1 = 1 / β := by
    field_simp [hβ_ne]
    ring
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ ((β + 1) / β))
      (((β + 1) / β) * q ^ (1 / β)) q := by
    simpa only [hexp_sub] using Real.hasDerivAt_rpow_const (p := (β + 1) / β) (x := q)
      (Or.inr hexp_ge)
  have hlin : HasDerivAt (fun x : ℝ ↦ n * x) n q := by
    simpa using (hasDerivAt_id' q).const_mul n
  have hterm : HasDerivAt (fun x : ℝ ↦ (β / (β + 1)) * (L ^ (1 / β)) * (x ^ ((β + 1) / β)))
      ((L ^ (1 / β)) * (q ^ (1 / β))) q := by
    have hmul := hrpow.const_mul ((β / (β + 1)) * (L ^ (1 / β)))
    refine hmul.congr_deriv ?_
    field_simp [hβ_ne, hβ1_ne]
  exact (hlin.add hterm).hasDerivWithinAt

/-- For `0 ≤ L` and `0 < β`, `powerCost n L β` is convex on `[0, ∞)`. -/
theorem convexOn_powerCost {n L β : ℝ} (hL : 0 ≤ L) (hβ : 0 < β) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (powerCost n L β) := by
  have hderiv : ∀ q ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (powerCost n L β) (powerMarginalCost n L β q) (Set.Ici (0 : ℝ)) q :=
    fun _ _ ↦ hasDerivWithinAt_powerCost hβ
  have hcont : ContinuousOn (powerCost n L β) (Set.Ici (0 : ℝ)) :=
    fun q hq ↦ (hderiv q hq).continuousWithinAt
  have hdiff : DifferentiableOn ℝ (powerCost n L β) (interior (Set.Ici (0 : ℝ))) := by
    rw [interior_Ici]
    exact fun q hq ↦ ((hderiv q hq.le).mono Set.Ioi_subset_Ici_self).differentiableWithinAt
  have hderiv_eq : (Set.Ioi (0 : ℝ)).EqOn (deriv (powerCost n L β)) (powerMarginalCost n L β) :=
    deriv_eqOn isOpen_Ioi fun q hq ↦ (hderiv q hq.le).mono Set.Ioi_subset_Ici_self
  have hmono : MonotoneOn (deriv (powerCost n L β)) (interior (Set.Ici (0 : ℝ))) := by
    rw [interior_Ici]
    intro x hx y hy hxy
    rw [hderiv_eq hx, hderiv_eq hy]
    simp only [powerMarginalCost]
    have hL_nn : 0 ≤ L ^ (1 / β) := Real.rpow_nonneg hL _
    have hexp_nn : 0 ≤ 1 / β := div_nonneg zero_le_one hβ.le
    have hx_nn : 0 ≤ x := hx.le
    gcongr
  exact hmono.convexOn_of_deriv (convex_Ici (0 : ℝ)) hcont hdiff

/-- Isoelastic inverse demand function `P(t) = A * t ^ (-α)`. -/
noncomputable def isoelasticDemand (A α t : ℝ) : ℝ :=
  A * (t ^ (-α))

/-- Derivative `P'(t) = -α * A * t ^ (-α - 1)` of `isoelasticDemand` on `(0, ∞)`. -/
noncomputable def isoelasticDemandDeriv (A α t : ℝ) : ℝ :=
  -α * A * (t ^ (-α - 1))

/-- On `(0, ∞)`, `isoelasticDemand A α` has derivative `isoelasticDemandDeriv A α t`. -/
theorem hasDerivAt_isoelasticDemand {A α t : ℝ} (ht : 0 < t) :
    HasDerivAt (isoelasticDemand A α) (isoelasticDemandDeriv A α t) t := by
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (-α)) (-α * t ^ (-α - 1)) t :=
    Real.hasDerivAt_rpow_const (p := -α) (x := t) (Or.inl ht.ne')
  refine (hrpow.const_mul A).congr_deriv ?_
  simp only [isoelasticDemandDeriv]
  ring

/-- For `0 < A` and `0 < α`, `isoelasticDemand A α` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_isoelasticDemand {A α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    StrictAntiOn (isoelasticDemand A α) (Set.Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  simp only [isoelasticDemand]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_neg hx hxy (neg_lt_zero.mpr hα)) hA

/-- For `0 < A` and `0 < α < 1`, industry revenue `t ↦ t * isoelasticDemand A α t` is concave on
`[0, ∞)`. -/
theorem concaveOn_mul_isoelasticDemand_Ici {A α : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ t * isoelasticDemand A α t) := by
  have hrev_eq : (Set.Ici (0 : ℝ)).EqOn (fun t ↦ t * isoelasticDemand A α t)
      (fun t ↦ A * (t ^ (1 - α))) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [Real.zero_rpow (sub_ne_zero.mpr hα1.ne')]
    · simp only [isoelasticDemand]
      calc t * (A * t ^ (-α)) = A * (t ^ (1 : ℝ) * t ^ (-α)) := by rw [Real.rpow_one]; ring
        _ = A * t ^ (1 + -α) := by rw [← Real.rpow_add ht_pos]
        _ = A * t ^ (1 - α) := by ring_nf
  suffices h : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ A * (t ^ (1 - α))) from
    h.congr hrev_eq.symm
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ A * (x ^ (1 - α))) (A * (1 - α) * (t ^ (-α))) t := by
    intro t ht
    have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (1 - α)) ((1 - α) * t ^ (1 - α - 1)) t :=
      Real.hasDerivAt_rpow_const (p := 1 - α) (x := t) (Or.inl ht.ne')
    refine (hrpow.const_mul A).congr_deriv ?_
    ring_nf
  have hcont : ContinuousOn (fun t ↦ A * (t ^ (1 - α))) (Set.Ici (0 : ℝ)) :=
    (continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hα1.le))).continuousOn
  have hdiff : DifferentiableOn ℝ (fun t ↦ A * (t ^ (1 - α))) (interior (Set.Ici (0 : ℝ))) := by
    rw [interior_Ici]
    exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
  have hderiv_eq : (Set.Ioi (0 : ℝ)).EqOn (deriv (fun t ↦ A * (t ^ (1 - α))))
      (fun t ↦ A * (1 - α) * (t ^ (-α))) :=
    deriv_eqOn isOpen_Ioi fun t ht ↦ (hderiv t ht).hasDerivWithinAt
  have hanti : AntitoneOn (deriv (fun t ↦ A * (t ^ (1 - α)))) (interior (Set.Ici (0 : ℝ))) := by
    rw [interior_Ici]
    intro x hx y hy hxy
    rw [hderiv_eq hx, hderiv_eq hy]
    rcases hxy.eq_or_lt with rfl | hlt
    · rfl
    · have hcoeff : 0 ≤ A * (1 - α) := by nlinarith
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_lt_rpow_of_neg hx hlt (neg_lt_zero.mpr hα0)).le hcoeff
  exact hanti.concaveOn_of_deriv (convex_Ici (0 : ℝ)) hcont hdiff

/-- For `0 < A` and `0 < α < 1`, industry revenue `t ↦ t * isoelasticDemand A α t` is concave on
`(0, ∞)`. -/
theorem concaveOn_mul_isoelasticDemand {A α : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ t * isoelasticDemand A α t) :=
  (concaveOn_mul_isoelasticDemand_Ici hA hα0 hα1).subset Set.Ioi_subset_Ici_self
    (convex_Ioi (0 : ℝ))

end CostAndDemandModels

section FiveFirmExample

/-- Linear cost coefficients `n_i` for the five firms in Table 1 (`arXiv:2209.07966`, line 296). -/
def exampleFirmN : Fin 5 → ℝ := ![10, 8, 6, 4, 2]

/-- Capacity coefficients `L_i = 5` for the five firms in Table 1 (`arXiv:2209.07966`, line 296). -/
def exampleFirmL : Fin 5 → ℝ := fun _ ↦ 5

/-- Elasticity exponents `β_i` (`1.2, 1.1, 1, 0.8, 0.6`) for the five firms in Table 1
(`arXiv:2209.07966`, line 296). -/
noncomputable def exampleFirmBeta : Fin 5 → ℝ := ![6 / 5, 11 / 10, 1, 4 / 5, 3 / 5]

/-- Initial iterate `z₀ = (40, 50, 60, 55, 45)^T` (`arXiv:2209.07966`, line 314). -/
def exampleInitialPoint : Fin 5 → ℝ := ![40, 50, 60, 55, 45]

/-- Stopping tolerance `e = 10^(-7)` (`arXiv:2209.07966`, line 320). -/
noncomputable def exampleTolerance : ℝ := (10 : ℝ) ^ (-7 : ℤ)

/-- Demand scale `5000 ^ (1 / 1.1) = 5000 ^ (10 / 11)` (`arXiv:2209.07966`, line 284). -/
noncomputable def exampleDemandScale : ℝ := (5000 : ℝ) ^ ((10 : ℝ) / 11)

/-- Demand exponent `1 / 1.1 = 10 / 11` (`arXiv:2209.07966`, line 284). -/
noncomputable def exampleDemandExponent : ℝ := (10 : ℝ) / 11

/-- Inverse demand function `P(Q) = 5000^(1 / 1.1) Q^(-1 / 1.1)` of Section 4. -/
noncomputable def exampleDemand : ℝ → ℝ :=
  isoelasticDemand exampleDemandScale exampleDemandExponent

/-- Derivative `P'(Q)` of `exampleDemand` on `(0, ∞)`. -/
noncomputable def exampleDemandDeriv : ℝ → ℝ :=
  isoelasticDemandDeriv exampleDemandScale exampleDemandExponent

/-- Equivalence between the inverse demand curve `P = 5000^(1 / 1.1) Q^(-1 / 1.1)` and the direct
demand curve `Q = 5000 P^(-1.1)` on `(0, ∞)` (`arXiv:2209.07966`, line 284). -/
theorem exampleDemand_inv_iff {Q P : ℝ} (hQ : 0 < Q) (hP : 0 < P) :
    P = exampleDemand Q ↔ Q = 5000 * P ^ (-(11 / 10 : ℝ)) := by
  simp only [exampleDemand, isoelasticDemand, exampleDemandScale, exampleDemandExponent]
  constructor
  · rintro rfl
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hQ.le _),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hQ.le]
    norm_num
    ring
  · rintro rfl
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hP.le _),
      ← Real.rpow_mul hP.le, ← mul_assoc, ← Real.rpow_add (by norm_num)]
    norm_num

/-- Five-firm cost profile `c_i` from Table 1 (`arXiv:2209.07966`, line 280). -/
noncomputable def exampleCost (i : Fin 5) (q : ℝ) : ℝ :=
  powerCost (exampleFirmN i) (exampleFirmL i) (exampleFirmBeta i) q

/-- Five-firm marginal cost profile `c_i'` from Table 1. -/
noncomputable def exampleMarginalCost (i : Fin 5) (q : ℝ) : ℝ :=
  powerMarginalCost (exampleFirmN i) (exampleFirmL i) (exampleFirmBeta i) q

private lemma exampleFirmL_nonneg (i : Fin 5) : 0 ≤ exampleFirmL i := by
  simp [exampleFirmL]

private lemma exampleFirmBeta_pos (i : Fin 5) : 0 < exampleFirmBeta i := by
  fin_cases i <;> norm_num [exampleFirmBeta]

private lemma exampleDemandScale_pos : 0 < exampleDemandScale :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- The Section 4 five-firm oligopoly satisfies the Murphy–Sherali–Soyster equivalence for every
nonnegative output profile `QStar` with strictly positive aggregate output `0 < ∑ j, QStar j`:
`QStar` is a Cournot–Nash equilibrium if and only if it solves
`NCP(oligopolyNCPMap exampleDemand exampleDemandDeriv exampleMarginalCost)`. -/
theorem exampleOligopolyEquilibrium_iff_isNCPSolution {QStar : Fin 5 → ℝ}
    (hQ_pos : 0 < ∑ j, QStar j) :
    IsOligopolyEquilibrium exampleDemand exampleCost QStar ↔
      IsNCPSolution
        (oligopolyNCPMap exampleDemand exampleDemandDeriv exampleMarginalCost) QStar := by
  rw [isOligopolyEquilibrium_iff_forall_isMaxOn, Complementarity.isNCPSolution_iff]
  refine ⟨fun ⟨hQ, hmax⟩ ↦ ⟨hQ, ?_⟩, fun ⟨hQ, hncp⟩ ↦ ⟨hQ, ?_⟩⟩
  · have hKKT : ∀ i,
        exampleDemand (∑ j, QStar j) + QStar i * exampleDemandDeriv (∑ j, QStar j) -
          exampleMarginalCost i (QStar i) ≤ 0 ∧
        (exampleDemand (∑ j, QStar j) + QStar i * exampleDemandDeriv (∑ j, QStar j) -
          exampleMarginalCost i (QStar i)) * QStar i = 0 := by
      intro i
      set b : ℝ := ∑ j ∈ Finset.univ.erase i, QStar j
      have hb_nn : 0 ≤ b := Finset.sum_nonneg fun j _ ↦ hQ j
      have hsum : QStar i + b = ∑ j, QStar j :=
        Finset.add_sum_erase Finset.univ QStar (Finset.mem_univ i)
      have hconc_rev : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun q ↦ q * exampleDemand (q + b)) := by
        rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
        · change ConcaveOn ℝ (Set.Ici (0 : ℝ))
            (fun q ↦ q * isoelasticDemand exampleDemandScale exampleDemandExponent (q + b))
          simpa only [← hb0, add_zero] using concaveOn_mul_isoelasticDemand_Ici
            exampleDemandScale_pos (by norm_num [exampleDemandExponent])
            (by norm_num [exampleDemandExponent])
        · exact concaveOn_mul_demand_add_const_pos
            (strictAntiOn_isoelasticDemand exampleDemandScale_pos
              (by norm_num [exampleDemandExponent])).antitoneOn
            (concaveOn_mul_isoelasticDemand exampleDemandScale_pos
              (by norm_num [exampleDemandExponent]) (by norm_num [exampleDemandExponent]))
            (fun _ ht ↦ hasDerivAt_isoelasticDemand ht) hb_pos
      have hconc_obj : ConcaveOn ℝ (Set.Ici (0 : ℝ))
          (fun q ↦ q * exampleDemand (q + b) - exampleCost i q) :=
        hconc_rev.sub (convexOn_powerCost (exampleFirmL_nonneg i) (exampleFirmBeta_pos i))
      have hQb_pos : 0 < QStar i + b := hsum.symm ▸ hQ_pos
      have hcomp : HasDerivAt (fun x : ℝ ↦ exampleDemand (x + b))
          (exampleDemandDeriv (QStar i + b)) (QStar i) := by
        change HasDerivAt
          (fun x : ℝ ↦ isoelasticDemand exampleDemandScale exampleDemandExponent (x + b))
          (isoelasticDemandDeriv exampleDemandScale exampleDemandExponent (QStar i + b)) (QStar i)
        simpa only [Function.comp_def, mul_one] using
          (hasDerivAt_isoelasticDemand hQb_pos).comp (QStar i)
            ((hasDerivAt_id' (QStar i)).add_const b)
      have hrev_deriv : HasDerivWithinAt (fun q ↦ q * exampleDemand (q + b))
          (exampleDemand (∑ j, QStar j) + QStar i * exampleDemandDeriv (∑ j, QStar j))
          (Set.Ici (0 : ℝ)) (QStar i) := by
        have hd : HasDerivWithinAt (fun q ↦ q * exampleDemand (q + b))
            (1 * exampleDemand (QStar i + b) + QStar i * exampleDemandDeriv (QStar i + b))
            (Set.Ici (0 : ℝ)) (QStar i) :=
          ((hasDerivAt_id' (QStar i)).fun_mul hcomp).hasDerivWithinAt
        simpa only [one_mul, hsum] using hd
      have hobj_deriv : HasDerivWithinAt
          (fun q ↦ q * exampleDemand (q + b) - exampleCost i q)
          (exampleDemand (∑ j, QStar j) + QStar i * exampleDemandDeriv (∑ j, QStar j) -
            exampleMarginalCost i (QStar i))
          (Set.Ici (0 : ℝ)) (QStar i) :=
        hrev_deriv.sub (hasDerivWithinAt_powerCost (exampleFirmBeta_pos i))
      exact (isMaxOn_Ici_iff_deriv_nonpos_mul_eq_zero hconc_obj (hQ i) hobj_deriv).mp (hmax i)
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [oligopolyNCPMap_apply]
      linarith [(hKKT i).1]
    · rw [oligopolyNCPMap_apply]
      have hi := (hKKT i).2
      linear_combination -hi
  · intro i
    set b : ℝ := ∑ j ∈ Finset.univ.erase i, QStar j
    have hb_nn : 0 ≤ b := Finset.sum_nonneg fun j _ ↦ hQ j
    have hsum : QStar i + b = ∑ j, QStar j :=
      Finset.add_sum_erase Finset.univ QStar (Finset.mem_univ i)
    have hconc_rev : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun q ↦ q * exampleDemand (q + b)) := by
      rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
      · change ConcaveOn ℝ (Set.Ici (0 : ℝ))
          (fun q ↦ q * isoelasticDemand exampleDemandScale exampleDemandExponent (q + b))
        simpa only [← hb0, add_zero] using concaveOn_mul_isoelasticDemand_Ici
          exampleDemandScale_pos (by norm_num [exampleDemandExponent])
          (by norm_num [exampleDemandExponent])
      · exact concaveOn_mul_demand_add_const_pos
          (strictAntiOn_isoelasticDemand exampleDemandScale_pos
            (by norm_num [exampleDemandExponent])).antitoneOn
          (concaveOn_mul_isoelasticDemand exampleDemandScale_pos
            (by norm_num [exampleDemandExponent]) (by norm_num [exampleDemandExponent]))
          (fun _ ht ↦ hasDerivAt_isoelasticDemand ht) hb_pos
    have hconc_obj : ConcaveOn ℝ (Set.Ici (0 : ℝ))
        (fun q ↦ q * exampleDemand (q + b) - exampleCost i q) :=
      hconc_rev.sub (convexOn_powerCost (exampleFirmL_nonneg i) (exampleFirmBeta_pos i))
    have hQb_pos : 0 < QStar i + b := hsum.symm ▸ hQ_pos
    have hcomp : HasDerivAt (fun x : ℝ ↦ exampleDemand (x + b))
        (exampleDemandDeriv (QStar i + b)) (QStar i) := by
      change HasDerivAt
        (fun x : ℝ ↦ isoelasticDemand exampleDemandScale exampleDemandExponent (x + b))
        (isoelasticDemandDeriv exampleDemandScale exampleDemandExponent (QStar i + b)) (QStar i)
      simpa only [Function.comp_def, mul_one] using
        (hasDerivAt_isoelasticDemand hQb_pos).comp (QStar i)
          ((hasDerivAt_id' (QStar i)).add_const b)
    have hrev_deriv : HasDerivWithinAt (fun q ↦ q * exampleDemand (q + b))
        (exampleDemand (∑ j, QStar j) + QStar i * exampleDemandDeriv (∑ j, QStar j))
        (Set.Ici (0 : ℝ)) (QStar i) := by
      have hd : HasDerivWithinAt (fun q ↦ q * exampleDemand (q + b))
          (1 * exampleDemand (QStar i + b) + QStar i * exampleDemandDeriv (QStar i + b))
          (Set.Ici (0 : ℝ)) (QStar i) :=
        ((hasDerivAt_id' (QStar i)).fun_mul hcomp).hasDerivWithinAt
      simpa only [one_mul, hsum] using hd
    have hobj_deriv : HasDerivWithinAt
        (fun q ↦ q * exampleDemand (q + b) - exampleCost i q)
        (exampleDemand (∑ j, QStar j) + QStar i * exampleDemandDeriv (∑ j, QStar j) -
          exampleMarginalCost i (QStar i))
        (Set.Ici (0 : ℝ)) (QStar i) :=
      hrev_deriv.sub (hasDerivWithinAt_powerCost (exampleFirmBeta_pos i))
    refine (isMaxOn_Ici_iff_deriv_nonpos_mul_eq_zero hconc_obj (hQ i) hobj_deriv).mpr ⟨?_, ?_⟩
    · have h1 := hncp.1 i
      rw [oligopolyNCPMap_apply] at h1
      linarith
    · have h2 := hncp.2 i
      rw [oligopolyNCPMap_apply] at h2
      linear_combination -h2

/-- End-to-end equivalence for the Section 4 five-firm model: under strictly positive aggregate
output `0 < ∑ j, QStar j`, `QStar` is a Cournot–Nash equilibrium if and only if it is a root of the
cubic nonlinear system `cubicNCPSysMap (oligopolyNCPMap exampleDemand exampleDemandDeriv
exampleMarginalCost)`. -/
theorem exampleOligopolyEquilibrium_iff_cubicNCPSysMap_eq_zero {QStar : Fin 5 → ℝ}
    (hQ_pos : 0 < ∑ j, QStar j) :
    IsOligopolyEquilibrium exampleDemand exampleCost QStar ↔
      cubicNCPSysMap
        (oligopolyNCPMap exampleDemand exampleDemandDeriv exampleMarginalCost) QStar = 0 :=
  (exampleOligopolyEquilibrium_iff_isNCPSolution hQ_pos).trans
    isNCPSolution_iff_cubicNCPSysMap_eq_zero

end FiveFirmExample

section EndToEndConvergence

/-- **End-to-end local quartic convergence and tolerance termination for Cournot oligopolies**:
at any strictly positive NCP equilibrium `QStar` where marginal costs are `C³` with `0 ≤ c_i''`,
inverse demand is `C³` and strictly decreasing (`P' < 0`), and industry revenue is strictly concave
(`2 P' + Q P'' < 0`), the cubic NCP system `ψ = cubicNCPSysMap (oligopolyNCPMap P P' c')` has a
nonsingular `C³` root at `QStar`, and the four-stage modified Newton method with canonical sign
rules converges quartically and achieves `modifiedNewtonNorm ψ (z (k + 1)) < e` in finitely many
steps for every tolerance `e > 0`. -/
theorem oligopoly_modifiedNewtonSeq_quartic_convergence {n : ℕ}
    {P P' P'' : ℝ → ℝ} {c' c'' : Fin n → ℝ → ℝ} {QStar : Fin n → ℝ}
    (hQ : ∀ i, 0 < QStar i)
    (hc'_cont : ∀ i, ContDiffAt ℝ 3 (c' i) (QStar i))
    (hc'_deriv : ∀ i, HasDerivAt (c' i) (c'' i (QStar i)) (QStar i))
    (hc''_nonneg : ∀ i, 0 ≤ c'' i (QStar i))
    (hP_cont : ContDiffAt ℝ 3 P (∑ j, QStar j))
    (hP'_cont : ContDiffAt ℝ 3 P' (∑ j, QStar j))
    (hP'_deriv : HasDerivAt P (P' (∑ j, QStar j)) (∑ j, QStar j))
    (hP''_deriv : HasDerivAt P' (P'' (∑ j, QStar j)) (∑ j, QStar j))
    (hP'_neg : P' (∑ j, QStar j) < 0)
    (hR_strict_conc : 2 * P' (∑ j, QStar j) + (∑ j, QStar j) * P'' (∑ j, QStar j) < 0)
    (hncp : Complementarity.IsNCPSolution (oligopolyNCPMap P P' c') QStar) :
    let ψ := cubicNCPSysMap (oligopolyNCPMap P P' c')
    ψ QStar = 0 ∧
    ContDiffAt ℝ 3 ψ QStar ∧
    IsUnit (Complementarity.jacobianMatrix ψ QStar) ∧
    ∃ δ > 0, ∃ C ≥ 0, ∀ z₀ ∈ Metric.ball QStar δ,
      ∃ t lam mu eta : ℕ → Fin n → ℝ,
        (∀ k, ‖t k‖ ≤ 1 ∧ ‖lam k‖ ≤ 1 ∧ ‖mu k‖ ≤ 1 ∧ ‖eta k‖ ≤ 1) ∧
        (let z := modifiedNewtonSeq ψ t lam mu eta z₀
        (∀ k, ‖z (k + 1) - QStar‖ ≤ C * ‖z k - QStar‖ ^ 4) ∧
        Filter.Tendsto z Filter.atTop (𝓝 QStar) ∧
        Optimization.ConvergesQSuperlinearlyTo z QStar ∧
        (∀ k, (∀ i, ψ (z k) i ≠ 0) →
          ModifiedNewtonSignRules ψ (t k) (lam k) (mu k) (eta k) (z k)) ∧
        (∀ e : ℝ, 0 < e → ∃ K : ℕ, ∀ k ≥ K, modifiedNewtonNorm ψ (z (k + 1)) < e)) := by
  intro ψ
  let f := oligopolyNCPMap P P' c'
  have hψ0 : ψ QStar = 0 := isNCPSolution_iff_cubicNCPSysMap_eq_zero.mp hncp
  have hf_cont : ContDiffAt ℝ 3 f QStar := by
    refine contDiffAt_pi' fun i ↦ ?_
    have hwi : ContDiffAt ℝ 3 (fun w : Fin n → ℝ ↦ w i) QStar :=
      contDiffAt_apply ℝ (fun _ : Fin n ↦ ℝ) i QStar
    have hsum : ContDiffAt ℝ 3 (fun w : Fin n → ℝ ↦ ∑ j, w j) QStar :=
      ContDiffAt.sum fun j _ ↦ contDiffAt_apply ℝ (fun _ : Fin n ↦ ℝ) j QStar
    exact ((hc'_cont i).comp QStar hwi).sub (hP_cont.comp QStar hsum) |>.sub
      (hwi.mul (hP'_cont.comp QStar hsum))
  have hψ_cont3 : ContDiffAt ℝ 3 ψ QStar := contDiffAt_cubicNCPSysMap hf_cont le_rfl
  have hψ_cont2 : ContDiffAt ℝ 2 ψ QStar := hψ_cont3.of_le (by norm_num)
  have hf_diff : DifferentiableAt ℝ f QStar := hf_cont.differentiableAt (by norm_num)
  have hJf : IsUnit (Complementarity.jacobianMatrix f QStar) :=
    isUnit_jacobianMatrix_oligopolyNCPMap (fun i ↦ (hQ i).le) hc'_deriv hc''_nonneg
      hP'_deriv hP''_deriv hP'_neg hR_strict_conc
  have hJψ : IsUnit (Complementarity.jacobianMatrix ψ QStar) :=
    isUnit_jacobianMatrix_cubicNCPSysMap_of_pos_sol hf_diff hncp hQ hJf
  obtain ⟨δ, hδ_pos, C, hC_nn, hconv⟩ :=
    modifiedNewtonSeq_quartic_convergence_canonicalSign hψ0 hψ_cont2 hJψ
  refine ⟨hψ0, hψ_cont3, hJψ, δ, hδ_pos, C, hC_nn, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨t, lam, mu, eta, hnorms, _, hquart, hlim, hsup, _, hsign⟩ := hconv z₀ hz₀
  refine ⟨t, lam, mu, eta, hnorms, hquart, hlim, hsup, hsign, fun e he ↦ ?_⟩
  have hnorm_lim := tendsto_modifiedNewtonNorm_zero hψ_cont2.continuousAt hψ0 hlim
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hnorm_lim e he)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hdist := hK (k + 1) (Nat.le_succ_of_le hk)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (modifiedNewtonNorm_nonneg _ _)] at hdist

private noncomputable def exampleMarginalSecondDeriv (i : Fin 5) (q : ℝ) : ℝ :=
  (exampleFirmL i ^ (1 / exampleFirmBeta i)) *
    ((1 / exampleFirmBeta i) * q ^ (1 / exampleFirmBeta i - 1))

private lemma exampleMarginalCost_regularity {i : Fin 5} {q : ℝ} (hq : 0 < q) :
    ContDiffAt ℝ 3 (exampleMarginalCost i) q ∧
    HasDerivAt (exampleMarginalCost i) (exampleMarginalSecondDeriv i q) q ∧
    0 ≤ exampleMarginalSecondDeriv i q := by
  have hrpow_cont : ContDiffAt ℝ 3 (fun x : ℝ ↦ x ^ (1 / exampleFirmBeta i)) q :=
    Real.contDiffAt_rpow_const_of_ne hq.ne'
  have hcont : ContDiffAt ℝ 3 (exampleMarginalCost i) q :=
    contDiffAt_const.add (contDiffAt_const.mul hrpow_cont)
  have hrpow_deriv : HasDerivAt (fun x : ℝ ↦ x ^ (1 / exampleFirmBeta i))
      ((1 / exampleFirmBeta i) * q ^ (1 / exampleFirmBeta i - 1)) q :=
    Real.hasDerivAt_rpow_const (Or.inl hq.ne')
  have hderiv : HasDerivAt (exampleMarginalCost i) (exampleMarginalSecondDeriv i q) q := by
    change HasDerivAt
      (fun x : ℝ ↦ exampleFirmN i + exampleFirmL i ^ (1 / exampleFirmBeta i) *
        x ^ (1 / exampleFirmBeta i))
      ((exampleFirmL i ^ (1 / exampleFirmBeta i)) *
        ((1 / exampleFirmBeta i) * q ^ (1 / exampleFirmBeta i - 1))) q
    exact (hrpow_deriv.const_mul (exampleFirmL i ^ (1 / exampleFirmBeta i))).const_add
      (exampleFirmN i)
  have hnonneg : 0 ≤ exampleMarginalSecondDeriv i q := by
    simp only [exampleMarginalSecondDeriv]
    exact mul_nonneg (Real.rpow_nonneg (exampleFirmL_nonneg i) _)
      (mul_nonneg (div_nonneg zero_le_one (exampleFirmBeta_pos i).le) (Real.rpow_nonneg hq.le _))
  exact ⟨hcont, hderiv, hnonneg⟩

private noncomputable def exampleDemandSecondDeriv (Q : ℝ) : ℝ :=
  -exampleDemandExponent * exampleDemandScale *
    ((-exampleDemandExponent - 1) * Q ^ (-exampleDemandExponent - 2))

private lemma exampleDemand_regularity {Q : ℝ} (hQ : 0 < Q) :
    ContDiffAt ℝ 3 exampleDemand Q ∧
    ContDiffAt ℝ 3 exampleDemandDeriv Q ∧
    HasDerivAt exampleDemand (exampleDemandDeriv Q) Q ∧
    HasDerivAt exampleDemandDeriv (exampleDemandSecondDeriv Q) Q ∧
    exampleDemandDeriv Q < 0 ∧
    2 * exampleDemandDeriv Q + Q * exampleDemandSecondDeriv Q < 0 := by
  have hcontP : ContDiffAt ℝ 3 exampleDemand Q :=
    contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hQ.ne')
  have hcontP' : ContDiffAt ℝ 3 exampleDemandDeriv Q :=
    contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hQ.ne')
  have hderivP' : HasDerivAt exampleDemandDeriv (exampleDemandSecondDeriv Q) Q := by
    have hr := Real.hasDerivAt_rpow_const (p := -exampleDemandExponent - 1) (x := Q)
      (Or.inl hQ.ne')
    have hsub : -exampleDemandExponent - 1 - 1 = -exampleDemandExponent - 2 := by ring
    rw [hsub] at hr
    exact hr.const_mul (-exampleDemandExponent * exampleDemandScale)
  have hcoeff_neg : -exampleDemandExponent * exampleDemandScale < 0 :=
    mul_neg_of_neg_of_pos (by norm_num [exampleDemandExponent]) exampleDemandScale_pos
  have hP'_neg : exampleDemandDeriv Q < 0 :=
    mul_neg_of_neg_of_pos hcoeff_neg (Real.rpow_pos_of_pos hQ _)
  have hQrpow : Q * Q ^ (-exampleDemandExponent - 2) = Q ^ (-exampleDemandExponent - 1) := by
    calc Q * Q ^ (-exampleDemandExponent - 2)
        = Q ^ (1 : ℝ) * Q ^ (-exampleDemandExponent - 2) := by rw [Real.rpow_one]
      _ = Q ^ (1 + (-exampleDemandExponent - 2)) := (Real.rpow_add hQ _ _).symm
      _ = Q ^ (-exampleDemandExponent - 1) := by ring_nf
  have hconc_eq : 2 * exampleDemandDeriv Q + Q * exampleDemandSecondDeriv Q =
      exampleDemandDeriv Q * (1 - exampleDemandExponent) := by
    dsimp only [exampleDemandDeriv, exampleDemandSecondDeriv, isoelasticDemandDeriv]
    calc 2 * (-exampleDemandExponent * exampleDemandScale * Q ^ (-exampleDemandExponent - 1)) +
          Q * (-exampleDemandExponent * exampleDemandScale *
            ((-exampleDemandExponent - 1) * Q ^ (-exampleDemandExponent - 2)))
        = (-exampleDemandExponent * exampleDemandScale) *
            (2 * Q ^ (-exampleDemandExponent - 1) +
              (-exampleDemandExponent - 1) * (Q * Q ^ (-exampleDemandExponent - 2))) := by ring
      _ = (-exampleDemandExponent * exampleDemandScale) *
            (2 * Q ^ (-exampleDemandExponent - 1) +
              (-exampleDemandExponent - 1) * Q ^ (-exampleDemandExponent - 1)) := by rw [hQrpow]
      _ = (-exampleDemandExponent * exampleDemandScale * Q ^ (-exampleDemandExponent - 1)) *
            (1 - exampleDemandExponent) := by ring
  have hR_conc : 2 * exampleDemandDeriv Q + Q * exampleDemandSecondDeriv Q < 0 := by
    rw [hconc_eq]
    exact mul_neg_of_neg_of_pos hP'_neg (by norm_num [exampleDemandExponent])
  exact ⟨hcontP, hcontP', hasDerivAt_isoelasticDemand hQ, hderivP', hP'_neg, hR_conc⟩

private noncomputable def exampleBestRespResidual (i : Fin 5) (Q q : ℝ) : ℝ :=
  exampleMarginalCost i q - exampleDemand Q - q * exampleDemandDeriv Q

private lemma exampleFirmN_bounds (i : Fin 5) : 2 ≤ exampleFirmN i ∧ exampleFirmN i ≤ 10 := by
  fin_cases i <;> norm_num [exampleFirmN]

private lemma exampleFirmBeta_inv_bounds (i : Fin 5) :
    (5 / 6 : ℝ) ≤ 1 / exampleFirmBeta i ∧ 1 / exampleFirmBeta i ≤ (5 / 3 : ℝ) := by
  fin_cases i <;> norm_num [exampleFirmBeta]

private lemma strictMonoOn_exampleBestRespResidual {i : Fin 5} {Q : ℝ} (hQ : 0 < Q) :
    StrictMonoOn (exampleBestRespResidual i Q) (Set.Ici (0 : ℝ)) := by
  intro q₁ hq₁ q₂ _ hlt
  have hP'_neg : exampleDemandDeriv Q < 0 := (exampleDemand_regularity hQ).2.2.2.2.1
  have hexp_pos : 0 < 1 / exampleFirmBeta i := div_pos zero_lt_one (exampleFirmBeta_pos i)
  have hL_pos : 0 < exampleFirmL i ^ (1 / exampleFirmBeta i) :=
    Real.rpow_pos_of_pos (by simp [exampleFirmL]) _
  have hrpow_lt : (exampleFirmL i ^ (1 / exampleFirmBeta i)) * q₁ ^ (1 / exampleFirmBeta i) <
      (exampleFirmL i ^ (1 / exampleFirmBeta i)) * q₂ ^ (1 / exampleFirmBeta i) :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hq₁ hlt hexp_pos) hL_pos
  have hlin_lt : (-exampleDemandDeriv Q) * q₁ < (-exampleDemandDeriv Q) * q₂ :=
    mul_lt_mul_of_pos_left hlt (neg_pos.mpr hP'_neg)
  simp only [exampleBestRespResidual, exampleMarginalCost, powerMarginalCost]
  linarith

private lemma continuous_exampleBestRespResidual_q (i : Fin 5) (Q : ℝ) :
    Continuous (exampleBestRespResidual i Q) := by
  have hexp_nn : 0 ≤ 1 / exampleFirmBeta i := div_nonneg zero_le_one (exampleFirmBeta_pos i).le
  have hrpow : Continuous (fun q : ℝ ↦ q ^ (1 / exampleFirmBeta i)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hexp_nn
  unfold exampleBestRespResidual exampleMarginalCost powerMarginalCost
  fun_prop

private lemma continuousOn_exampleBestRespResidual_Q (i : Fin 5) (q : ℝ) :
    ContinuousOn (fun Q : ℝ ↦ exampleBestRespResidual i Q q) (Set.Ioi (0 : ℝ)) := by
  have hP : ContinuousOn exampleDemand (Set.Ioi (0 : ℝ)) :=
    fun Q hQ ↦ (exampleDemand_regularity hQ).1.continuousAt.continuousWithinAt
  have hP' : ContinuousOn exampleDemandDeriv (Set.Ioi (0 : ℝ)) :=
    fun Q hQ ↦ (exampleDemand_regularity hQ).2.1.continuousAt.continuousWithinAt
  unfold exampleBestRespResidual
  fun_prop

private lemma exampleBestRespResidual_zero_neg {i : Fin 5} {Q : ℝ}
    (hQ1 : 1 ≤ Q) (hQ100 : Q ≤ 100) :
    exampleBestRespResidual i Q 0 < 0 := by
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hexp_ne : 1 / exampleFirmBeta i ≠ 0 := (div_pos zero_lt_one (exampleFirmBeta_pos i)).ne'
  have hg0 : exampleBestRespResidual i Q 0 = exampleFirmN i - exampleDemand Q := by
    dsimp only [exampleBestRespResidual, exampleMarginalCost, powerMarginalCost]
    rw [Real.zero_rpow hexp_ne, mul_zero, add_zero, zero_mul, sub_zero]
  have hrpow_ge : (100 : ℝ) ^ (-(10 / 11 : ℝ)) ≤ Q ^ (-(10 / 11 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hQ_pos hQ100 (by norm_num)
  have h50_eq : (5000 : ℝ) ^ ((10 : ℝ) / 11) * (100 : ℝ) ^ (-(10 / 11 : ℝ)) =
      (50 : ℝ) ^ ((10 : ℝ) / 11) := by
    calc (5000 : ℝ) ^ ((10 : ℝ) / 11) * (100 : ℝ) ^ (-(10 / 11 : ℝ))
        = (5000 : ℝ) ^ ((10 : ℝ) / 11) * ((100 : ℝ)⁻¹) ^ ((10 : ℝ) / 11) := by
            rw [Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num)]
      _ = (5000 * (100 : ℝ)⁻¹) ^ ((10 : ℝ) / 11) :=
            (Real.mul_rpow (by norm_num) (by norm_num)).symm
      _ = (50 : ℝ) ^ ((10 : ℝ) / 11) := by norm_num
  have h10_lt_50 : (10 : ℝ) < (50 : ℝ) ^ ((10 : ℝ) / 11) := by
    rw [← Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 10)
      (Real.rpow_nonneg (by norm_num) _) (by norm_num : (0 : ℝ) < 11),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hdem_gt : 10 < exampleDemand Q := by
    simp only [exampleDemand, isoelasticDemand, exampleDemandScale, exampleDemandExponent]
    calc (10 : ℝ) < (50 : ℝ) ^ ((10 : ℝ) / 11) := h10_lt_50
      _ = (5000 : ℝ) ^ ((10 : ℝ) / 11) * (100 : ℝ) ^ (-(10 / 11 : ℝ)) := h50_eq.symm
      _ ≤ (5000 : ℝ) ^ ((10 : ℝ) / 11) * Q ^ (-(10 / 11 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_ge (Real.rpow_nonneg (by norm_num) _)
  linarith [(exampleFirmN_bounds i).2]

private lemma exampleBestRespResidual_twoHundred_pos {i : Fin 5} {Q : ℝ}
    (hQ1 : 1 ≤ Q) (hQ100 : Q ≤ 100) :
    0 < exampleBestRespResidual i Q 200 := by
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hmc_pos : 0 < exampleMarginalCost i 200 := by
    simp only [exampleMarginalCost, powerMarginalCost]
    have h1 : (0 : ℝ) < 2 := by norm_num
    have h2 : 0 ≤ exampleFirmL i ^ (1 / exampleFirmBeta i) * (200 : ℝ) ^ (1 / exampleFirmBeta i) :=
      mul_nonneg (Real.rpow_nonneg (exampleFirmL_nonneg i) _) (Real.rpow_nonneg (by norm_num) _)
    linarith [(exampleFirmN_bounds i).1]
  have hQrpow : Q ^ (-(10 / 11 : ℝ)) = Q * Q ^ (-(21 / 11 : ℝ)) := by
    calc Q ^ (-(10 / 11 : ℝ)) = Q ^ ((1 : ℝ) + -(21 / 11 : ℝ)) := by norm_num
      _ = Q ^ (1 : ℝ) * Q ^ (-(21 / 11 : ℝ)) := Real.rpow_add hQ_pos _ _
      _ = Q * Q ^ (-(21 / 11 : ℝ)) := by rw [Real.rpow_one]
  have hrev_eq : -exampleDemand Q - 200 * exampleDemandDeriv Q =
      exampleDemandScale * Q ^ (-(21 / 11 : ℝ)) * (2000 / 11 - Q) := by
    simp only [exampleDemand, exampleDemandDeriv, isoelasticDemand, isoelasticDemandDeriv,
      exampleDemandExponent]
    have hexp : -(10 / 11 : ℝ) - 1 = -(21 / 11 : ℝ) := by norm_num
    rw [hexp, hQrpow]
    ring
  have hrev_pos : 0 < -exampleDemand Q - 200 * exampleDemandDeriv Q := by
    rw [hrev_eq]
    exact mul_pos (mul_pos exampleDemandScale_pos (Real.rpow_pos_of_pos hQ_pos _)) (by linarith)
  unfold exampleBestRespResidual
  linarith

private lemma exists_exampleBestResp {i : Fin 5} {Q : ℝ} (hQ1 : 1 ≤ Q) (hQ100 : Q ≤ 100) :
    ∃ q ∈ Set.Ioo (0 : ℝ) 200, exampleBestRespResidual i Q q = 0 := by
  have hg0 : exampleBestRespResidual i Q 0 < 0 := exampleBestRespResidual_zero_neg hQ1 hQ100
  have hg200 : 0 < exampleBestRespResidual i Q 200 :=
    exampleBestRespResidual_twoHundred_pos hQ1 hQ100
  obtain ⟨q, hq_mem, hq_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 200)
    (continuous_exampleBestRespResidual_q i Q).continuousOn ⟨hg0.le, hg200.le⟩
  refine ⟨q, ⟨lt_of_le_of_ne hq_mem.1 ?_, lt_of_le_of_ne hq_mem.2 ?_⟩, hq_eq⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

private noncomputable def exampleBestResp (i : Fin 5) (Q : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ q ∈ Set.Ioo (0 : ℝ) 200, exampleBestRespResidual i Q q = 0 then
      Classical.choose h
    else 0

private lemma exampleBestResp_spec {i : Fin 5} {Q : ℝ} (hQ1 : 1 ≤ Q) (hQ100 : Q ≤ 100) :
    exampleBestResp i Q ∈ Set.Ioo (0 : ℝ) 200 ∧
      exampleBestRespResidual i Q (exampleBestResp i Q) = 0 := by
  classical
  have hex := exists_exampleBestResp (i := i) hQ1 hQ100
  have hdef : exampleBestResp i Q = Classical.choose hex := dite_eq_left hex
  simpa only [hdef] using Classical.choose_spec hex

private lemma lt_exampleBestResp_iff {i : Fin 5} {Q q : ℝ}
    (hQ1 : 1 ≤ Q) (hQ100 : Q ≤ 100) (hq : 0 ≤ q) :
    q < exampleBestResp i Q ↔ exampleBestRespResidual i Q q < 0 := by
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  obtain ⟨hqStar_mem, hqStar_eq⟩ := exampleBestResp_spec (i := i) hQ1 hQ100
  rw [← hqStar_eq]
  exact ((strictMonoOn_exampleBestRespResidual (i := i) hQ_pos).lt_iff_lt
    hq hqStar_mem.1.le).symm

private lemma exampleBestResp_lt_iff {i : Fin 5} {Q q : ℝ}
    (hQ1 : 1 ≤ Q) (hQ100 : Q ≤ 100) (hq : 0 ≤ q) :
    exampleBestResp i Q < q ↔ 0 < exampleBestRespResidual i Q q := by
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  obtain ⟨hqStar_mem, hqStar_eq⟩ := exampleBestResp_spec (i := i) hQ1 hQ100
  rw [← hqStar_eq]
  exact ((strictMonoOn_exampleBestRespResidual (i := i) hQ_pos).lt_iff_lt
    hqStar_mem.1.le hq).symm

private lemma continuousOn_exampleBestResp (i : Fin 5) :
    ContinuousOn (exampleBestResp i) (Set.Icc (1 : ℝ) 100) := by
  rw [Metric.continuousOn_iff]
  intro Q₀ hQ₀ ε hε
  obtain ⟨hq₀_mem, _⟩ := exampleBestResp_spec (i := i) hQ₀.1 hQ₀.2
  let q₁ : ℝ := max 0 (exampleBestResp i Q₀ - ε / 2)
  let q₂ : ℝ := min 200 (exampleBestResp i Q₀ + ε / 2)
  have hq₁_nn : 0 ≤ q₁ := le_max_left _ _
  have hq₁_lt : q₁ < exampleBestResp i Q₀ := max_lt hq₀_mem.1 (by linarith)
  have hq₂_lt : exampleBestResp i Q₀ < q₂ := lt_min hq₀_mem.2 (by linarith)
  have hq₂_nn : 0 ≤ q₂ := hq₀_mem.1.le.trans hq₂_lt.le
  have hg₁_neg : exampleBestRespResidual i Q₀ q₁ < 0 :=
    (lt_exampleBestResp_iff hQ₀.1 hQ₀.2 hq₁_nn).mp hq₁_lt
  have hg₂_pos : 0 < exampleBestRespResidual i Q₀ q₂ :=
    (exampleBestResp_lt_iff hQ₀.1 hQ₀.2 hq₂_nn).mp hq₂_lt
  have hQ₀_Ioi : Q₀ ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le zero_lt_one hQ₀.1
  have hc₁ : ContinuousAt (fun Q : ℝ ↦ exampleBestRespResidual i Q q₁) Q₀ :=
    (continuousOn_exampleBestRespResidual_Q i q₁).continuousAt (Ioi_mem_nhds hQ₀_Ioi)
  have hc₂ : ContinuousAt (fun Q : ℝ ↦ exampleBestRespResidual i Q q₂) Q₀ :=
    (continuousOn_exampleBestRespResidual_Q i q₂).continuousAt (Ioi_mem_nhds hQ₀_Ioi)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    (hc₁.tendsto.eventually (Iio_mem_nhds hg₁_neg))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
    (hc₂.tendsto.eventually (Ioi_mem_nhds hg₂_pos))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun Q hQ hdist ↦ ?_⟩
  have hQ_g₁ : exampleBestRespResidual i Q q₁ < 0 :=
    hball₁ (lt_of_lt_of_le hdist (min_le_left _ _))
  have hQ_g₂ : 0 < exampleBestRespResidual i Q q₂ :=
    hball₂ (lt_of_lt_of_le hdist (min_le_right _ _))
  have hlo : exampleBestResp i Q₀ - ε / 2 < exampleBestResp i Q :=
    (le_max_right _ _).trans_lt ((lt_exampleBestResp_iff hQ.1 hQ.2 hq₁_nn).mpr hQ_g₁)
  have hhi : exampleBestResp i Q < exampleBestResp i Q₀ + ε / 2 :=
    ((exampleBestResp_lt_iff hQ.1 hQ.2 hq₂_nn).mpr hQ_g₂).trans_le (min_le_right _ _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma one_lt_sum_exampleBestResp_one : (1 : ℝ) < ∑ i : Fin 5, exampleBestResp i 1 := by
  have hcoord : ∀ i : Fin 5, (1 / 5 : ℝ) < exampleBestResp i 1 := by
    intro i
    refine (lt_exampleBestResp_iff le_rfl (by norm_num) (by norm_num)).mpr ?_
    have hmc : exampleMarginalCost i (1 / 5) ≤ 11 := by
      simp only [exampleMarginalCost, powerMarginalCost, exampleFirmL]
      have hprod : (5 : ℝ) ^ (1 / exampleFirmBeta i) * (1 / 5 : ℝ) ^ (1 / exampleFirmBeta i) =
        1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      linarith [(exampleFirmN_bounds i).2]
    have hdem1 : exampleDemand 1 = exampleDemandScale := by
      simp [exampleDemand, isoelasticDemand]
    have hderiv1 : exampleDemandDeriv 1 = -(10 / 11 : ℝ) * exampleDemandScale := by
      simp [exampleDemandDeriv, isoelasticDemandDeriv, exampleDemandExponent]
    have h14_lt : (14 : ℝ) < exampleDemandScale := by
      simp only [exampleDemandScale]
      rw [← Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 14)
        (Real.rpow_nonneg (by norm_num) _) (by norm_num : (0 : ℝ) < 11),
        ← Real.rpow_mul (by norm_num)]
      norm_num
    unfold exampleBestRespResidual
    linarith
  have hsum : (∑ _ : Fin 5, (1 / 5 : ℝ)) < ∑ i : Fin 5, exampleBestResp i 1 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hcoord i
  simpa using hsum

private lemma sum_exampleBestResp_hundred_lt : ∑ i : Fin 5, exampleBestResp i 100 < 100 := by
  have hcoord : ∀ i : Fin 5, exampleBestResp i 100 < 20 := by
    intro i
    refine (exampleBestResp_lt_iff (by norm_num) le_rfl (by norm_num)).mpr ?_
    have h464 : (464 / 10 : ℝ) < (100 : ℝ) ^ ((5 : ℝ) / 6) := by
      rw [← Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 464 / 10)
        (Real.rpow_nonneg (by norm_num) _) (by norm_num : (0 : ℝ) < 6),
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hmc : 2 + (464 / 10 : ℝ) < exampleMarginalCost i 20 := by
      simp only [exampleMarginalCost, powerMarginalCost, exampleFirmL]
      have hprod : (5 : ℝ) ^ (1 / exampleFirmBeta i) * (20 : ℝ) ^ (1 / exampleFirmBeta i) =
          (100 : ℝ) ^ (1 / exampleFirmBeta i) := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      have hexp_le : (100 : ℝ) ^ ((5 : ℝ) / 6) ≤ (100 : ℝ) ^ (1 / exampleFirmBeta i) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (exampleFirmBeta_inv_bounds i).1
      linarith [(exampleFirmN_bounds i).1]
    have h100_split : (100 : ℝ) ^ (-(21 / 11 : ℝ)) =
        (100 : ℝ) ^ (-(10 / 11 : ℝ)) * (100 : ℝ)⁻¹ := by
      calc (100 : ℝ) ^ (-(21 / 11 : ℝ)) = (100 : ℝ) ^ (-(10 / 11 : ℝ) + (-1 : ℝ)) := by norm_num
        _ = (100 : ℝ) ^ (-(10 / 11 : ℝ)) * (100 : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_add (by norm_num) _ _
        _ = (100 : ℝ) ^ (-(10 / 11 : ℝ)) * (100 : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
    have h50_eq : exampleDemandScale * (100 : ℝ) ^ (-(10 / 11 : ℝ)) =
        (50 : ℝ) ^ ((10 : ℝ) / 11) := by
      simp only [exampleDemandScale]
      calc (5000 : ℝ) ^ ((10 : ℝ) / 11) * (100 : ℝ) ^ (-(10 / 11 : ℝ))
          = (5000 : ℝ) ^ ((10 : ℝ) / 11) * ((100 : ℝ)⁻¹) ^ ((10 : ℝ) / 11) := by
              rw [Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num)]
        _ = (5000 * (100 : ℝ)⁻¹) ^ ((10 : ℝ) / 11) :=
              (Real.mul_rpow (by norm_num) (by norm_num)).symm
        _ = (50 : ℝ) ^ ((10 : ℝ) / 11) := by norm_num
    have h50_lt_48 : (50 : ℝ) ^ ((10 : ℝ) / 11) < 48 := by
      rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg (by norm_num) _)
        (by norm_num : (0 : ℝ) ≤ 48) (by norm_num : (0 : ℝ) < 11),
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hrev_eq : -exampleDemand 100 - 20 * exampleDemandDeriv 100 =
        -(9 / 11 : ℝ) * (50 : ℝ) ^ ((10 : ℝ) / 11) := by
      simp only [exampleDemand, exampleDemandDeriv, isoelasticDemand, isoelasticDemandDeriv,
        exampleDemandExponent]
      have hexp : -(10 / 11 : ℝ) - 1 = -(21 / 11 : ℝ) := by norm_num
      rw [hexp, h100_split]
      calc -(exampleDemandScale * (100 : ℝ) ^ (-(10 / 11 : ℝ))) -
            20 * (-(10 / 11 : ℝ) * exampleDemandScale *
              ((100 : ℝ) ^ (-(10 / 11 : ℝ)) * (100 : ℝ)⁻¹))
          = -(9 / 11 : ℝ) * (exampleDemandScale * (100 : ℝ) ^ (-(10 / 11 : ℝ))) := by ring
        _ = -(9 / 11 : ℝ) * (50 : ℝ) ^ ((10 : ℝ) / 11) := by rw [h50_eq]
    unfold exampleBestRespResidual
    linarith
  have hsum : (∑ i : Fin 5, exampleBestResp i 100) < ∑ _ : Fin 5, (20 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hcoord i
  norm_num at hsum
  exact hsum

/-- **Existence of a strictly positive Cournot equilibrium** for the five-firm market in Section 4
(`arXiv:2209.07966`, Table 1): there exists `QStar : Fin 5 → ℝ` with `QStar i > 0` for all `i`
that is simultaneously a Cournot–Nash equilibrium, an NCP solution, and a nonsingular root of the
cubic nonlinear system `cubicNCPSysMap`. -/
theorem exists_exampleOligopolyEquilibrium :
    ∃ QStar : Fin 5 → ℝ, (∀ i, 0 < QStar i) ∧
      IsOligopolyEquilibrium exampleDemand exampleCost QStar ∧
      Complementarity.IsNCPSolution
        (oligopolyNCPMap exampleDemand exampleDemandDeriv exampleMarginalCost) QStar ∧
      cubicNCPSysMap
        (oligopolyNCPMap exampleDemand exampleDemandDeriv exampleMarginalCost) QStar = 0 ∧
      IsUnit (Complementarity.jacobianMatrix
        (cubicNCPSysMap
          (oligopolyNCPMap exampleDemand exampleDemandDeriv exampleMarginalCost)) QStar) := by
  let H : ℝ → ℝ := fun Q ↦ (∑ i : Fin 5, exampleBestResp i Q) - Q
  have hH_cont : ContinuousOn H (Set.Icc (1 : ℝ) 100) := by
    have hsum_eq : H = fun Q ↦
        (exampleBestResp 0 Q + exampleBestResp 1 Q + exampleBestResp 2 Q +
          exampleBestResp 3 Q + exampleBestResp 4 Q) - Q := by
      ext Q
      simp [H, Fin.sum_univ_five, add_assoc]
    rw [hsum_eq]
    exact (((((continuousOn_exampleBestResp 0).add (continuousOn_exampleBestResp 1)).add
      (continuousOn_exampleBestResp 2)).add (continuousOn_exampleBestResp 3)).add
        (continuousOn_exampleBestResp 4)).sub continuousOn_id
  have hH_1 : 0 < H 1 := by
    dsimp only [H]
    linarith [one_lt_sum_exampleBestResp_one]
  have hH_100 : H 100 < 0 := by
    dsimp only [H]
    linarith [sum_exampleBestResp_hundred_lt]
  obtain ⟨QTot, hQTot_mem, hQTot_eq⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 100)
    hH_cont ⟨hH_100.le, hH_1.le⟩
  have hQTot_sum : ∑ i : Fin 5, exampleBestResp i QTot = QTot := sub_eq_zero.mp hQTot_eq
  let QStar : Fin 5 → ℝ := fun i ↦ exampleBestResp i QTot
  have hQ_pos : ∀ i, 0 < QStar i := fun i ↦
    (exampleBestResp_spec (i := i) hQTot_mem.1 hQTot_mem.2).1.1
  have hQ_sum : ∑ j, QStar j = QTot := hQTot_sum
  have hQ_sum_pos : 0 < ∑ j, QStar j := by
    rw [hQ_sum]
    linarith [hQTot_mem.1]
  have hf_zero : ∀ i,
      oligopolyNCPMap exampleDemand exampleDemandDeriv exampleMarginalCost QStar i = 0 := by
    intro i
    rw [oligopolyNCPMap_apply, hQ_sum]
    exact (exampleBestResp_spec (i := i) hQTot_mem.1 hQTot_mem.2).2
  have hncp : Complementarity.IsNCPSolution
      (oligopolyNCPMap exampleDemand exampleDemandDeriv exampleMarginalCost) QStar := by
    rw [Complementarity.isNCPSolution_iff]
    refine ⟨fun i ↦ (hQ_pos i).le, fun i ↦ ?_, fun i ↦ ?_⟩
    · exact le_of_eq (hf_zero i).symm
    · rw [hf_zero i, mul_zero]
  have heq : IsOligopolyEquilibrium exampleDemand exampleCost QStar :=
    (exampleOligopolyEquilibrium_iff_isNCPSolution hQ_sum_pos).mpr hncp
  have hψ0 : cubicNCPSysMap
      (oligopolyNCPMap exampleDemand exampleDemandDeriv exampleMarginalCost) QStar = 0 :=
    isNCPSolution_iff_cubicNCPSysMap_eq_zero.mp hncp
  have hf_diff : DifferentiableAt ℝ
      (oligopolyNCPMap exampleDemand exampleDemandDeriv exampleMarginalCost) QStar := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    have hwi : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ w i) QStar :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).differentiableAt
    have hsum_diff : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ ∑ j, w j) QStar := by
      have hsum' := HasFDerivAt.sum (u := Finset.univ) (x := QStar) fun j _ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) j).hasFDerivAt
      convert hsum'.differentiableAt using 1
      ext w
      simp [Finset.sum_apply]
    have hci : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ exampleMarginalCost i (w i)) QStar :=
      ((exampleMarginalCost_regularity (hQ_pos i)).1.differentiableAt
        (by norm_num : (3 : WithTop ℕ∞) ≠ 0)).comp QStar hwi
    have hPi : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ exampleDemand (∑ j, w j)) QStar :=
      ((exampleDemand_regularity hQ_sum_pos).1.differentiableAt
        (by norm_num : (3 : WithTop ℕ∞) ≠ 0)).comp QStar hsum_diff
    have hP'i : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ exampleDemandDeriv (∑ j, w j)) QStar :=
      ((exampleDemand_regularity hQ_sum_pos).2.1.differentiableAt
        (by norm_num : (3 : WithTop ℕ∞) ≠ 0)).comp QStar hsum_diff
    exact (hci.sub hPi).sub (hwi.mul hP'i)
  have hJf : IsUnit (Complementarity.jacobianMatrix
      (oligopolyNCPMap exampleDemand exampleDemandDeriv exampleMarginalCost) QStar) :=
    isUnit_jacobianMatrix_oligopolyNCPMap (fun i ↦ (hQ_pos i).le)
      (fun i ↦ (exampleMarginalCost_regularity (hQ_pos i)).2.1)
      (fun i ↦ (exampleMarginalCost_regularity (hQ_pos i)).2.2)
      (exampleDemand_regularity hQ_sum_pos).2.2.1
      (exampleDemand_regularity hQ_sum_pos).2.2.2.1
      (exampleDemand_regularity hQ_sum_pos).2.2.2.2.1
      (exampleDemand_regularity hQ_sum_pos).2.2.2.2.2
  have hJψ : IsUnit (Complementarity.jacobianMatrix (cubicNCPSysMap
      (oligopolyNCPMap exampleDemand exampleDemandDeriv exampleMarginalCost)) QStar) :=
    isUnit_jacobianMatrix_cubicNCPSysMap_of_pos_sol hf_diff hncp hQ_pos hJf
  exact ⟨QStar, hQ_pos, heq, hncp, hψ0, hJψ⟩

/-- **End-to-end quartic convergence and finite-step `10^(-7)` tolerance termination** for the
five-firm Cournot oligopoly example of Section 4 (`arXiv:2209.07966`, lines 314–326). -/
theorem exampleModel_modifiedNewton_quartic_convergence :
    let f := oligopolyNCPMap exampleDemand exampleDemandDeriv exampleMarginalCost
    let ψ := cubicNCPSysMap f
    ∃ QStar : Fin 5 → ℝ, (∀ i, 0 < QStar i) ∧
      IsOligopolyEquilibrium exampleDemand exampleCost QStar ∧
      Complementarity.IsNCPSolution f QStar ∧
      ψ QStar = 0 ∧
      ContDiffAt ℝ 3 ψ QStar ∧
      IsUnit (Complementarity.jacobianMatrix ψ QStar) ∧
      ∃ δ > 0, ∃ C ≥ 0, ∀ z₀ ∈ Metric.ball QStar δ,
        ∃ t lam mu eta : ℕ → Fin 5 → ℝ,
          (∀ k, ‖t k‖ ≤ 1 ∧ ‖lam k‖ ≤ 1 ∧ ‖mu k‖ ≤ 1 ∧ ‖eta k‖ ≤ 1) ∧
          (let z := modifiedNewtonSeq ψ t lam mu eta z₀
          (∀ k, ‖z (k + 1) - QStar‖ ≤ C * ‖z k - QStar‖ ^ 4) ∧
          Filter.Tendsto z Filter.atTop (𝓝 QStar) ∧
          Optimization.ConvergesQSuperlinearlyTo z QStar ∧
          (∀ k, (∀ i, ψ (z k) i ≠ 0) →
            ModifiedNewtonSignRules ψ (t k) (lam k) (mu k) (eta k) (z k)) ∧
          ∃ K : ℕ, ∀ k ≥ K, modifiedNewtonNorm ψ (z (k + 1)) < exampleTolerance) := by
  intro f ψ
  obtain ⟨QStar, hQ_pos, heq, hncp, _, _⟩ := exists_exampleOligopolyEquilibrium
  have hQ_sum_pos : 0 < ∑ j, QStar j := Finset.sum_pos (fun i _ ↦ hQ_pos i) Finset.univ_nonempty
  obtain ⟨hψ0, hψ_cont3, hJψ, δ, hδ_pos, C, hC_nn, hconv⟩ :=
    oligopoly_modifiedNewtonSeq_quartic_convergence hQ_pos
      (fun i ↦ (exampleMarginalCost_regularity (hQ_pos i)).1)
      (fun i ↦ (exampleMarginalCost_regularity (hQ_pos i)).2.1)
      (fun i ↦ (exampleMarginalCost_regularity (hQ_pos i)).2.2)
      (exampleDemand_regularity hQ_sum_pos).1
      (exampleDemand_regularity hQ_sum_pos).2.1
      (exampleDemand_regularity hQ_sum_pos).2.2.1
      (exampleDemand_regularity hQ_sum_pos).2.2.2.1
      (exampleDemand_regularity hQ_sum_pos).2.2.2.2.1
      (exampleDemand_regularity hQ_sum_pos).2.2.2.2.2
      hncp
  refine ⟨QStar, hQ_pos, heq, hncp, hψ0, hψ_cont3, hJψ, δ, hδ_pos, C, hC_nn, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨t, lam, mu, eta, hnorms, hquart, hlim, hsup, hsign, hterm⟩ := hconv z₀ hz₀
  exact ⟨t, lam, mu, eta, hnorms, hquart, hlim, hsup, hsign,
    hterm exampleTolerance (by norm_num [exampleTolerance])⟩

/-- Four-decimal numerical iterate `z = (15.4293, 12.4986, 9.6635, 7.1651, 5.1326)^T` reported
after 17 iterations in Section 4 (`arXiv:2209.07966`, lines 320–326). -/
noncomputable def exampleReportedPoint : Fin 5 → ℝ :=
  ![154293 / 10000, 124986 / 10000, 96635 / 10000, 71651 / 10000, 51326 / 10000]

/-- The four-decimal reported vector `exampleReportedPoint` does not yet satisfy the stated
stopping tolerance `e = 10^(-7)` (`modifiedNewtonNorm ψ exampleReportedPoint > 1 > 10^(-7)`). -/
theorem exampleReportedPoint_not_within_tolerance :
    exampleTolerance <
      modifiedNewtonNorm
        (cubicNCPSysMap
          (oligopolyNCPMap exampleDemand exampleDemandDeriv exampleMarginalCost))
        exampleReportedPoint := by
  let f := oligopolyNCPMap exampleDemand exampleDemandDeriv exampleMarginalCost
  let ψ := cubicNCPSysMap f
  let z := exampleReportedPoint
  have hsum : ∑ j : Fin 5, z j = 498891 / 10000 := by
    norm_num [Fin.sum_univ_five, z, exampleReportedPoint]
  have hsum_pos : 0 < ∑ j : Fin 5, z j := by linarith
  have hsum_gt_49 : (49 : ℝ) < ∑ j : Fin 5, z j := by linarith
  have hz4_eq : z 4 = 51326 / 10000 := by norm_num [z, exampleReportedPoint]
  have hdem_lt : exampleDemand (∑ j, z j) < 101 := by
    have hrpow_le : (∑ j : Fin 5, z j) ^ (-(10 / 11 : ℝ)) ≤ (49 : ℝ) ^ (-(10 / 11 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hsum_gt_49.le (by norm_num)
    have h49_eq : (5000 : ℝ) ^ ((10 : ℝ) / 11) * (49 : ℝ) ^ (-(10 / 11 : ℝ)) =
        ((5000 : ℝ) / 49) ^ ((10 : ℝ) / 11) := by
      rw [Real.rpow_neg (by norm_num),
        ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 49) ((10 : ℝ) / 11),
        ← Real.mul_rpow (by norm_num) (by norm_num), ← div_eq_mul_inv]
    have hbase_lt : ((5000 : ℝ) / 49) ^ ((10 : ℝ) / 11) < (103 : ℝ) ^ ((10 : ℝ) / 11) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    have h103_lt : (103 : ℝ) ^ ((10 : ℝ) / 11) < 101 := by
      rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg (by norm_num) _)
        (by norm_num : (0 : ℝ) ≤ 101) (by norm_num : (0 : ℝ) < 11),
        ← Real.rpow_mul (by norm_num)]
      norm_num
    simp only [exampleDemand, isoelasticDemand, exampleDemandScale, exampleDemandExponent]
    calc (5000 : ℝ) ^ ((10 : ℝ) / 11) * (∑ j : Fin 5, z j) ^ (-(10 / 11 : ℝ))
        ≤ (5000 : ℝ) ^ ((10 : ℝ) / 11) * (49 : ℝ) ^ (-(10 / 11 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg (by norm_num) _)
      _ = ((5000 : ℝ) / 49) ^ ((10 : ℝ) / 11) := h49_eq
      _ < (103 : ℝ) ^ ((10 : ℝ) / 11) := hbase_lt
      _ < 101 := h103_lt
  have hderiv_bound : z 4 * (-exampleDemandDeriv (∑ j, z j)) < 11 := by
    have hQrpow : (∑ j : Fin 5, z j) ^ (-(21 / 11 : ℝ)) =
        (∑ j : Fin 5, z j) ^ (-(10 / 11 : ℝ)) * (∑ j : Fin 5, z j)⁻¹ := by
      calc (∑ j : Fin 5, z j) ^ (-(21 / 11 : ℝ))
          = (∑ j : Fin 5, z j) ^ (-(10 / 11 : ℝ) + (-1 : ℝ)) := by norm_num
        _ = (∑ j : Fin 5, z j) ^ (-(10 / 11 : ℝ)) * (∑ j : Fin 5, z j) ^ (-1 : ℝ) :=
              Real.rpow_add hsum_pos _ _
        _ = (∑ j : Fin 5, z j) ^ (-(10 / 11 : ℝ)) * (∑ j : Fin 5, z j)⁻¹ := by
              rw [Real.rpow_neg_one]
    have hderiv_eq : -exampleDemandDeriv (∑ j, z j) =
        (10 / 11 : ℝ) * exampleDemand (∑ j, z j) * (∑ j : Fin 5, z j)⁻¹ := by
      simp only [exampleDemand, exampleDemandDeriv, isoelasticDemand, isoelasticDemandDeriv,
        exampleDemandExponent]
      have hexp : -(10 / 11 : ℝ) - 1 = -(21 / 11 : ℝ) := by norm_num
      rw [hexp, hQrpow]
      ring
    have hdem_pos : 0 < exampleDemand (∑ j, z j) :=
      mul_pos exampleDemandScale_pos (Real.rpow_pos_of_pos hsum_pos _)
    have hinv_lt : (∑ j : Fin 5, z j)⁻¹ < (49 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hsum_gt_49
    have hnd_lt : -exampleDemandDeriv (∑ j, z j) < 1010 / 539 := by
      rw [hderiv_eq]
      nlinarith
    have hnd_nn : 0 ≤ -exampleDemandDeriv (∑ j, z j) := by
      rw [hderiv_eq]
      positivity
    rw [hz4_eq]
    nlinarith
  have hmc4_gt : 202 < exampleMarginalCost 4 (z 4) := by
    have hbeta4 : 1 / exampleFirmBeta 4 = (5 / 3 : ℝ) := by norm_num [exampleFirmBeta]
    have hN4 : exampleFirmN 4 = 2 := by norm_num [exampleFirmN]
    have hL4 : exampleFirmL 4 = 5 := by simp [exampleFirmL]
    have h25_lt : (25 : ℝ) ^ ((5 : ℝ) / 3) < (5 * z 4) ^ ((5 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by norm_num) (by linarith [hz4_eq]) (by norm_num)
    have h8_lt : (8 : ℝ) < (25 : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 8)
        (Real.rpow_nonneg (by norm_num) _) (by norm_num : (0 : ℝ) < 3),
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have h25_split : (25 : ℝ) ^ ((5 : ℝ) / 3) = 25 * (25 : ℝ) ^ ((2 : ℝ) / 3) := by
      calc (25 : ℝ) ^ ((5 : ℝ) / 3) = (25 : ℝ) ^ ((1 : ℝ) + (2 : ℝ) / 3) := by norm_num
        _ = (25 : ℝ) ^ (1 : ℝ) * (25 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_add (by norm_num) _ _
        _ = 25 * (25 : ℝ) ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]
    simp only [exampleMarginalCost, powerMarginalCost, hN4, hL4, hbeta4]
    rw [← Real.mul_rpow (by norm_num) (by linarith [hz4_eq])]
    linarith
  have hf4_gt : 90 < f z 4 := by
    have hderiv_nonneg : 0 ≤ z 4 * (-exampleDemandDeriv (∑ j, z j)) :=
      mul_nonneg (by linarith [hz4_eq])
        (neg_nonneg.mpr (exampleDemand_regularity hsum_pos).2.2.2.2.1.le)
    dsimp only [f]
    rw [oligopolyNCPMap_apply,
      show exampleMarginalCost 4 (z 4) - exampleDemand (∑ j, z j) -
        z 4 * exampleDemandDeriv (∑ j, z j) =
        exampleMarginalCost 4 (z 4) - exampleDemand (∑ j, z j) +
          z 4 * (-exampleDemandDeriv (∑ j, z j)) by ring]
    linarith
  have hz4_gt : (5 : ℝ) < z 4 := by linarith
  have hψ4_lt : ψ z 4 < -1 := by
    dsimp only [ψ]
    rw [cubicNCPSysMap_apply, signedSq_of_nonneg (by linarith : 0 ≤ f z 4),
      signedSq_of_nonneg (by linarith : 0 ≤ z 4)]
    have hdiff_lt : ((f z 4 - z 4) ^ 2) ^ 3 < ((f z 4) ^ 2) ^ 3 := by
      have hsq_lt : (f z 4 - z 4) ^ 2 < (f z 4) ^ 2 := by nlinarith
      exact Odd.strictMono_pow (by decide : Odd 3) hsq_lt
    have hz4_sq : 25 < (z 4) ^ 2 := by nlinarith
    have hz4_pow : (1 : ℝ) < ((z 4) ^ 2) ^ 3 := by nlinarith [sq_nonneg ((z 4) ^ 2)]
    linarith
  have hsum_sq_gt : 1 < ∑ i : Fin 5, (ψ z i) ^ 2 := by
    have h4_sq : 1 < (ψ z 4) ^ 2 := by nlinarith
    exact h4_sq.trans_le (Finset.single_le_sum (fun i _ ↦ sq_nonneg (ψ z i)) (Finset.mem_univ 4))
  have hnorm_gt : 1 < modifiedNewtonNorm ψ z := by
    rw [modifiedNewtonNorm_def, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hsum_sq_gt
  have htol_lt : exampleTolerance < 1 := by norm_num [exampleTolerance]
  exact htol_lt.trans hnorm_gt

end EndToEndConvergence

end Papers.arxiv_2209_07966

end
