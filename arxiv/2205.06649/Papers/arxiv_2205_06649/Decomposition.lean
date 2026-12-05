module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa D'Amore, Emil Constantinescu, Luisa
   Carracciuolo, "A scalable space-time domain decomposition approach for solving large-scale
   nonlinear regularized inverse ill-posed problems in 4D variational data assimilation",
   arXiv:2205.06649 (v1), https://arxiv.org/abs/2205.06649, DOI:
   https://doi.org/10.1007/s10915-022-01826-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2205_06649.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Space-Time Domain and Functional Decomposition for 4D-Var

Standard Lean axioms Lean 4 formalization of Sections 2–3 (`lines 155–682`) of Luisa D'Amore,
Emil Constantinescu, and Luisa Carracciuolo, *A scalable space-time domain decomposition approach
for solving large-scale nonlinear regularized inverse ill-posed problems in 4D variational data
assimilation* (`DD4DVARrevisedversion2021.tex`).

## Main declarations

* `Papers.«arxiv-2205.06649».ContinuousDomainDecomp.sum_contEO_eq_sum_indicator`,
  `contRO_sum_contEO_eq_of_mem`, `contRO_sum_contEO_eq_of_compatible`,
  `contRO_sum_contEO_eq_of_unique`, `contPrintedRO_three_way_overlap_counterexample`,
  `printedDiscSpaceRO_three_way_overlap_counterexample`, `contRO_sum_contEO_overlap_counterexample`.
* `Papers.«arxiv-2205.06649».timeIdxCast`, `rawLocalCost`, `weightedLocalCost`,
  `localRegularizedCost`, `unsquaredLocalCost`,
  `sum_rawLocalCost_eq_costFunctional_of_partition`,
  `sum_weightedLocalCost_eq_costFunctional_of_diagonal`, `localRegularizedCost_nonneg`,
  `localRegularizedCost_eq_of_consistent`, `unsquaredLocalCost_counterexample`,
  `sum_rawLocalCost_overlap_counterexample`, `sum_rawLocalCost_coupled_cov_counterexample`,
  `overlapPenalty_spaceOnly_eq`, `overlapPenalty_timeOnly_eq`.
* `Papers.«arxiv-2205.06649».localCostOnSubdomain`, `localCostOnSubdomain_def`,
  `extLocalVec`, `costFunctional_le_extLocalVec`, `exists_min_extLocalVec`, `tildeUDA`,
  `costFunctional_le_tildeUDA`, `costFunctional_eq_assembled_of_separable`,
  `theorem215_strict_ineq_convex_counterexample`, `theorem215_order_reflection_counterexample`,
  `exists_decomposition_nondegenerate_witness`.

## Source correspondence

* Section 3.1 (`\label{defrestrfun}`–`\label{Eq_ROprop}`, `lines 294–355`):
  `ContinuousDomainDecomp.sum_contEO_eq_sum_indicator`, `contRO_sum_contEO_eq_of_mem`,
  `contRO_sum_contEO_eq_of_compatible`, `contPrintedRO_three_way_overlap_counterexample`,
  `contRO_sum_contEO_overlap_counterexample`.
* Section 3.2 (`\label{ROdisc}`–`\label{restJ}`, `lines 380–505`):
  `rawLocalCost`, `weightedLocalCost`, `sum_rawLocalCost_eq_costFunctional_of_partition`,
  `sum_weightedLocalCost_eq_costFunctional_of_diagonal`,
  `printedDiscSpaceRO_three_way_overlap_counterexample`, `unsquaredLocalCost_counterexample`,
  `sum_rawLocalCost_overlap_counterexample`, `sum_rawLocalCost_coupled_cov_counterexample`.
* Section 3.3 (`\label{overl}`–`\label{eq:cost:parallel1}`, `lines 511–586`):
  `localRegularizedCost`, `localRegularizedCost_nonneg`,
  `localRegularizedCost_eq_of_consistent`, `overlapPenalty_spaceOnly_eq`,
  `overlapPenalty_timeOnly_eq`, `localCostOnSubdomain`, `localCostOnSubdomain_def`.
* Section 3.4 (`\label{theorem215}`, `\label{zero0fun}`–`\label{thesis}`, `lines 593–680`):
  `extLocalVec`, `costFunctional_le_extLocalVec`, `exists_min_extLocalVec`, `tildeUDA`,
  `costFunctional_le_tildeUDA`, `costFunctional_eq_assembled_of_separable`,
  `theorem215_strict_ineq_convex_counterexample`, `theorem215_order_reflection_counterexample`.

## Formalization Notes

* Erratum 1 (`lines 298–305, 543–548`): `{1, 1/2, 1/4}` fails `\eqref{rest}` on `≥ 3`-way
  overlaps (`contPrintedRO_three_way_overlap_counterexample`,
  `printedDiscSpaceRO_three_way_overlap_counterexample`).
* Erratum 2 (`lines 347–355`): `RO_{ji}[∑ EO[u_{kh}]] = u_{ji}` needs overlap compatibility
  (`contRO_sum_contEO_overlap_counterexample`, `contRO_sum_contEO_eq_of_compatible`).
* Erratum 3 (`lines 451–583`): unsquared `\eqref{funrestr}` is non-smooth and linear (`Erratum 3a`,
  `unsquaredLocalCost_counterexample`); unweighted `∑ J_{ji}` fails `\eqref{restJ}` under overlaps
  or off-diagonal `B⁻¹` (`Erratum 3b`, `sum_rawLocalCost_overlap_counterexample`,
  `sum_rawLocalCost_coupled_cov_counterexample`).
* Erratum 4 (`lines 618–677`): `\tilde{u}_{ji}` need not be stationary or equalize `J` on
  strictly convex problems, and `RO_{ji}` is not order-reflecting (`theorem215_strict_*`,
  `theorem215_order_reflection_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2205_06649

open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Continuous Domain Decomposition Algebra & Errata 1–2 -/

section ContinuousProperties

namespace ContinuousDomainDecomp

variable {F : Type*} (dd : ContinuousDomainDecomp F)

/-- Pointwise evaluation of `∑ j', ∑ i', contEO j' i' (g j' i') z` as the indicator sum over
all `(j', i') : Fin dd.Q × Fin dd.P`. -/
theorem sum_contEO_eq_sum_indicator (g : Fin dd.Q → Fin dd.P → ℝ × F → ℝ) (z : ℝ × F) :
    ∑ j' : Fin dd.Q, ∑ i' : Fin dd.P, dd.contEO j' i' (g j' i') z =
      ∑ p : Fin dd.Q × Fin dd.P, (dd.subdomain p.1 p.2).indicator (g p.1 p.2) z := by
  simp_rw [dd.contEO_def, ← Fintype.sum_prod_type']

/-- Weighted evaluation of `contRO j i` applied to a sum of zero-extensions at
`z ∈ dd.subdomain j i`: it averages all overlapping local values by `contWeight z`. -/
theorem contRO_sum_contEO_eq_of_mem (g : Fin dd.Q → Fin dd.P → ℝ × F → ℝ)
    {j : Fin dd.Q} {i : Fin dd.P} {z : ℝ × F} (hz : z ∈ dd.subdomain j i) :
    dd.contRO j i (fun w ↦ ∑ j' : Fin dd.Q, ∑ i' : Fin dd.P, dd.contEO j' i' (g j' i') w) z =
      dd.contWeight z *
        ∑ p : Fin dd.Q × Fin dd.P, (dd.subdomain p.1 p.2).indicator (g p.1 p.2) z := by
  rw [dd.contRO_apply_mem j i _ hz, dd.sum_contEO_eq_sum_indicator]

/-- Repaired `\eqref{Eq_ROprop}`: if `g` takes consistent values on all subdomains containing
`z ∈ dd.subdomain j i`, then `contRO j i (∑ j' i', contEO j' i' (g j' i')) z = g j i z`. -/
theorem contRO_sum_contEO_eq_of_compatible (g : Fin dd.Q → Fin dd.P → ℝ × F → ℝ)
    {j : Fin dd.Q} {i : Fin dd.P} {z : ℝ × F} (hz : z ∈ dd.subdomain j i)
    (hcompat : ∀ j' : Fin dd.Q, ∀ i' : Fin dd.P, z ∈ dd.subdomain j' i' → g j' i' z = g j i z) :
    dd.contRO j i (fun w ↦ ∑ j' : Fin dd.Q, ∑ i' : Fin dd.P, dd.contEO j' i' (g j' i') w) z =
      g j i z := by
  classical
  rw [dd.contRO_sum_contEO_eq_of_mem g hz]
  have hconst : (∑ p : Fin dd.Q × Fin dd.P, (dd.subdomain p.1 p.2).indicator (g p.1 p.2) z) =
      (dd.contMultiplicity z : ℝ) * g j i z := by
    have heq : ∀ p : Fin dd.Q × Fin dd.P,
        (dd.subdomain p.1 p.2).indicator (g p.1 p.2) z =
          (if z ∈ dd.subdomain p.1 p.2 then (1 : ℝ) else 0) * g j i z := by
      intro p; by_cases hp : z ∈ dd.subdomain p.1 p.2
      · rw [Set.indicator_of_mem hp, ite_eq_left hp, one_mul, hcompat p.1 p.2 hp]
      · rw [Set.indicator_of_notMem hp, ite_eq_right hp, zero_mul]
    simp_rw [heq, ← Finset.sum_mul]
    have hmult : (∑ p : Fin dd.Q × Fin dd.P, if z ∈ dd.subdomain p.1 p.2 then (1 : ℝ) else 0) =
        (dd.contMultiplicity z : ℝ) := by
      rw [dd.contMultiplicity_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Finset.card_filter]
      push_cast; rfl
    rw [hmult]
  have hpos : 0 < dd.contMultiplicity z := (dd.contMultiplicity_pos_iff z).mpr ⟨j, i, hz⟩
  rw [hconst, ← mul_assoc, mul_comm (dd.contWeight z),
    dd.contMultiplicity_mul_contWeight_of_pos hpos, one_mul]

/-- Unique-subdomain special case of `\eqref{Eq_ROprop}` without overlap compatibility needed. -/
theorem contRO_sum_contEO_eq_of_unique (g : Fin dd.Q → Fin dd.P → ℝ × F → ℝ)
    {j : Fin dd.Q} {i : Fin dd.P} {z : ℝ × F} (hz : z ∈ dd.subdomain j i)
    (huniq : ∀ j' i', z ∈ dd.subdomain j' i' → (j', i') = (j, i)) :
    dd.contRO j i (fun w ↦ ∑ j' : Fin dd.Q, ∑ i' : Fin dd.P, dd.contEO j' i' (g j' i') w) z =
      g j i z := by
  refine dd.contRO_sum_contEO_eq_of_compatible g hz fun j' i' hj'i' ↦ ?_
  cases Prod.ext_iff.mp (huniq j' i' hj'i') with
  | intro hj hi => subst hj; subst hi; rfl

end ContinuousDomainDecomp

/-- Erratum 1 disproof (continuous): on a 3-way spatial overlap, `contPrintedRO` fails the
partition-of-unity identity `\eqref{rest}`, yielding `3 / 2 ≠ 1`, whereas `contRO` gives `1`. -/
theorem contPrintedRO_three_way_overlap_counterexample :
    ∃ (dd : ContinuousDomainDecomp ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ),
      dd.IsCovering ∧ z ∈ dd.domDelta ×ˢ dd.domOmega ∧
      (∑ j : Fin dd.Q, ∑ i : Fin dd.P, dd.contEO j i (dd.contPrintedRO j i f) z) ≠ f z ∧
      (∑ j : Fin dd.Q, ∑ i : Fin dd.P, dd.contEO j i (dd.contRO j i f) z) = f z := by
  let dd : ContinuousDomainDecomp ℝ :=
    { Q := 1, P := 3, domDelta := Set.Icc 0 1, domOmega := Set.Icc 0 1
      timeSub := fun _ ↦ Set.Icc 0 1, spaceSub := fun _ ↦ Set.Icc 0 1 }
  have hcov : dd.IsCovering := by
    rw [dd.isCovering_iff]; exact ⟨by ext t; simp [dd], by ext x; simp [dd]⟩
  let f : ℝ × ℝ → ℝ := fun _ ↦ 1
  let z : ℝ × ℝ := (1 / 2, 1 / 2)
  have hzDom : z ∈ dd.domDelta ×ˢ dd.domOmega := by simp [dd, z]; norm_num
  have hzSub : ∀ i : Fin dd.P, z ∈ dd.subdomain 0 i := fun i ↦ by
    rw [dd.mem_subdomain_iff]; simp [dd, z]; norm_num
  have hnoT : ¬ ∃ j' ≠ (0 : Fin dd.Q), z.1 ∈ dd.timeSub j' := by
    rintro ⟨j', hj', _⟩; exact hj' (Fin.eq_zero j')
  have hhasS : ∀ i : Fin dd.P, ∃ i' ≠ i, z.2 ∈ dd.spaceSub i' := fun i ↦
    ⟨if i = 0 then 1 else 0, by fin_cases i <;> decide, by simp [dd, z]; norm_num⟩
  have hsum :
      (∑ j : Fin dd.Q, ∑ i : Fin dd.P, dd.contEO j i (dd.contPrintedRO j i f) z) = 3 / 2 := by
    have hterm : ∀ i : Fin dd.P, dd.contEO 0 i (dd.contPrintedRO 0 i f) z = 1 / 2 := fun i ↦ by
      rw [dd.contEO_apply_mem 0 i _ (hzSub i),
        dd.contPrintedRO_apply_mem_spaceOnly 0 i f (hzSub i) hnoT (hhasS i)]; simp [f]
    simp [dd, hterm]; norm_num
  refine ⟨dd, f, z, hcov, hzDom, ?_, dd.sum_contEO_contRO_eq_of_isCovering hcov f hzDom⟩
  rw [hsum]; simp [f]; norm_num

/-- Erratum 1 disproof (discrete): on a 3-way spatial overlap, `printedDiscSpaceRO` fails
discrete reconstruction `∑ EO_i (RO_i u) = u`, yielding `3 / 2 ≠ 1`, while `discSpaceRO` is `1`. -/
theorem printedDiscSpaceRO_three_way_overlap_counterexample :
    ∃ (dd : DiscreteSpaceTimeDecomp) (u : EuclideanSpace ℝ (Fin dd.K)) (k : Fin dd.K),
      dd.IsCovering ∧
      (∑ i : Fin dd.P, dd.discSpaceExtend i (dd.printedDiscSpaceRO i u)) k ≠ u k ∧
      (∑ i : Fin dd.P, dd.discSpaceExtend i (dd.discSpaceRO i u)) = u := by
  let dd : DiscreteSpaceTimeDecomp :=
    { Q := 1, P := 3, M := 1, K := 1
      timeIdx := fun _ ↦ Finset.univ, spaceIdx := fun _ ↦ Finset.univ }
  have hcov : dd.IsCovering := by
    rw [dd.isCovering_iff]
    exact ⟨fun _ ↦ ⟨0, Finset.mem_univ _⟩, fun _ ↦ ⟨0, Finset.mem_univ _⟩⟩
  let u : EuclideanSpace ℝ (Fin dd.K) := WithLp.toLp 2 ![1]
  have happly :
      (∑ i : Fin dd.P, dd.discSpaceExtend i (dd.printedDiscSpaceRO i u)) 0 = 3 / 2 := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    have hterm : ∀ i : Fin dd.P, (dd.discSpaceExtend i (dd.printedDiscSpaceRO i u)) 0 = 1 / 2 := by
      intro i; have h0 : (0 : Fin dd.K) ∈ dd.spaceIdx i := Finset.mem_univ 0
      rw [dd.discSpaceExtend_apply_mem i _ h0, dd.printedDiscSpaceRO_apply]
      have hhas : ∃ i' ≠ i, ((dd.spaceIdx i).orderEmbOfFin rfl
          (((dd.spaceIdx i).orderIsoOfFin rfl).symm ⟨0, h0⟩)) ∈ dd.spaceIdx i' :=
        ⟨if i = 0 then 1 else 0, by fin_cases i <;> decide, Finset.mem_univ _⟩
      rw [ite_eq_left hhas, show ((dd.spaceIdx i).orderEmbOfFin rfl
          (((dd.spaceIdx i).orderIsoOfFin rfl).symm ⟨0, h0⟩)) = 0 from Fin.eq_zero _]
      change (1 / 2 : ℝ) * u.ofLp 0 = 1 / 2; simp [u]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp [dd]; norm_num
  refine ⟨dd, u, 0, hcov, ?_, dd.sum_discSpaceExtend_discSpaceRO_eq_of_isCovering hcov u⟩
  rw [happly]; simp [u]; norm_num

/-- Erratum 2 disproof: `\eqref{Eq_ROprop}` fails on overlapping subdomains when local functions
disagree on the overlap, as `contRO` computes the overlap average `(1 + 3) / 2 = 2 ≠ 1`. -/
theorem contRO_sum_contEO_overlap_counterexample :
    ∃ (dd : ContinuousDomainDecomp ℝ) (g : Fin dd.Q → Fin dd.P → ℝ × ℝ → ℝ)
      (j : Fin dd.Q) (i : Fin dd.P) (z : ℝ × ℝ),
      dd.IsCovering ∧ z ∈ dd.subdomain j i ∧
      dd.contRO j i (fun w ↦ ∑ j' : Fin dd.Q, ∑ i' : Fin dd.P, dd.contEO j' i' (g j' i') w) z ≠
        g j i z := by
  let dd : ContinuousDomainDecomp ℝ :=
    { Q := 2, P := 1, domDelta := Set.Icc 0 3, domOmega := Set.Icc 0 1
      timeSub := fun j ↦ if j = 0 then Set.Icc 0 2 else Set.Icc 1 3
      spaceSub := fun _ ↦ Set.Icc 0 1 }
  have hcov : dd.IsCovering := by
    rw [dd.isCovering_iff]; refine ⟨?_, by ext x; simp [dd]⟩
    ext t; simp only [Set.mem_iUnion, Set.mem_Icc, dd]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨ht0, ht3⟩ ↦ ?_⟩
    · split_ifs at hj <;> exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    · by_cases h2 : t ≤ 2
      · exact ⟨0, by simp [ht0, h2]⟩
      · exact ⟨1, by simp only [one_ne_zero, ↓reduceIte, Set.mem_Icc]; exact ⟨by linarith, ht3⟩⟩
  let g : Fin dd.Q → Fin dd.P → ℝ × ℝ → ℝ := fun j _ _ ↦ if j = 0 then 1 else 3
  let z : ℝ × ℝ := (3 / 2, 1 / 2)
  have hz0 : z ∈ dd.subdomain 0 0 := by rw [dd.mem_subdomain_iff]; simp [dd, z]; norm_num
  have hz1 : z ∈ dd.subdomain 1 0 := by rw [dd.mem_subdomain_iff]; simp [dd, z]; norm_num
  have hmult : dd.contMultiplicity z = 2 := by
    classical
    rw [dd.contMultiplicity_def, Nat.card_eq_fintype_card, Fintype.card_subtype, show
      Finset.univ.filter (fun p : Fin dd.Q × Fin dd.P ↦ z ∈ dd.subdomain p.1 p.2) =
        {(0, 0), (1, 0)} by ext ⟨j, i⟩; fin_cases j <;> fin_cases i <;> simp [dd, z] <;> norm_num]
    decide
  have hro : dd.contRO 0 0 (fun w ↦
      ∑ j' : Fin dd.Q, ∑ i' : Fin dd.P, dd.contEO j' i' (g j' i') w) z = 2 := by
    rw [dd.contRO_sum_contEO_eq_of_mem g hz0, dd.contWeight_def,
      ite_eq_left (by omega : 0 < dd.contMultiplicity z), hmult, Fintype.sum_prod_type]
    have hp : ∀ f : Fin dd.P → ℝ, (∑ i : Fin dd.P, f i) = f 0 := Fin.sum_univ_one
    have hq : ∀ f : Fin dd.Q → ℝ, (∑ j : Fin dd.Q, f j) = f 0 + f 1 := Fin.sum_univ_two
    simp_rw [hp, hq, Set.indicator_of_mem hz0, Set.indicator_of_mem hz1]; norm_num [g]
  refine ⟨dd, g, 0, 0, z, hcov, hz0, ?_⟩; rw [hro]; norm_num [g]

/-- Non-degenerate continuous 4D-Var witness establishing joint satisfiability of
`ContinuousDomainDecomp.IsCovering`, `ContinuousDomainDecomp.HasAdjacentOverlap`,
`ContinuousForecastModel.IsFlowConsistent`, and `restrictForecastModel_semigroup_eq`. -/
theorem exists_continuous_decomp_flow_witness :
    ∃ (dd : ContinuousDomainDecomp ℝ) (m : ContinuousForecastModel ℝ)
      (u₀ : ℝ → ℝ) (j : Fin dd.Q) (i : Fin dd.P) (t₀ t_j : ℝ) (z : ℝ × ℝ),
      1 < dd.Q ∧ 1 < dd.P ∧
      dd.IsCovering ∧ dd.HasAdjacentOverlap (fun j h ↦ j ≠ h) (fun i k ↦ i ≠ k) ∧
      m.IsFlowConsistent ∧ z ∈ dd.subdomain j i ∧
      dd.restrictForecastModel m j i t_j (m.eval t₀ t_j u₀) z = m.eval t₀ z.1 u₀ z.2 := by
  let dd : ContinuousDomainDecomp ℝ :=
    { Q := 2, P := 2, domDelta := Set.Icc 0 3, domOmega := Set.Icc 0 3
      timeSub := fun j ↦ if j = 0 then Set.Icc 0 2 else Set.Icc 1 3
      spaceSub := fun i ↦ if i = 0 then Set.Icc 0 2 else Set.Icc 1 3 }
  let m : ContinuousForecastModel ℝ :=
    { domDelta := Set.Icc 0 3, domOmega := Set.Icc 0 3
      eval := fun t₀ t u₀ x ↦ u₀ x + (t - t₀)
      eval_initial := fun _ _ _ _ _ ↦ by ring }
  have hIccCover : (⋃ j : Fin 2, if j = 0 then Set.Icc (0 : ℝ) 2 else Set.Icc 1 3) =
      Set.Icc 0 3 := by
    ext t; simp only [Set.mem_iUnion, Set.mem_Icc]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨ht0, ht3⟩ ↦ ?_⟩
    · split_ifs at hj <;> exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    · by_cases h2 : t ≤ 2
      · exact ⟨0, by simp [ht0, h2]⟩
      · exact ⟨1, by simp only [one_ne_zero, ↓reduceIte, Set.mem_Icc]; exact ⟨by linarith, ht3⟩⟩
  have hcov : dd.IsCovering := ⟨hIccCover, hIccCover⟩
  have hadj : dd.HasAdjacentOverlap (fun j h ↦ j ≠ h) (fun i k ↦ i ≠ k) := by
    refine ⟨fun j h _ ↦ ⟨3 / 2, ?_, ?_⟩, fun i k _ ↦ ⟨3 / 2, ?_, ?_⟩⟩ <;>
      · dsimp only [dd]; split_ifs <;> norm_num
  have hflow : m.IsFlowConsistent := fun _ _ _ _ _ _ _ _ _ ↦ by dsimp [m]; ring
  have hz : ((3 / 2 : ℝ), (3 / 2 : ℝ)) ∈ dd.subdomain (1 : Fin 2) (1 : Fin 2) := by
    rw [dd.mem_subdomain_iff]; dsimp [dd]; norm_num
  refine ⟨dd, m, id, (1 : Fin 2), (1 : Fin 2), 0, 1, (3 / 2, 3 / 2),
    by decide, by decide, hcov, hadj, hflow, hz, ?_⟩
  exact dd.restrictForecastModel_semigroup_eq hflow (1 : Fin 2) (1 : Fin 2)
    (show (0 : ℝ) ∈ m.domDelta by norm_num [m]) (show (1 : ℝ) ∈ m.domDelta by norm_num [m])
    (show (3 / 2 : ℝ) ∈ m.domDelta by norm_num [m]) id
    (show (3 / 2 : ℝ) ∈ m.domOmega by norm_num [m]) hz

end ContinuousProperties

/-! ### Discrete Local 4D-Var Functionals, Additive Decomposition & Erratum 3 -/

section LocalFunctionalsAndDecomposition

/-- Casts temporal index subset `dd.timeIdx j ⊆ Fin dd.M` to `Finset (Fin M)` along `hM`. -/
def timeIdxCast (dd : DiscreteSpaceTimeDecomp) {M : ℕ} (hM : dd.M = M) (j : Fin dd.Q) :
    Finset (Fin M) := (dd.timeIdx j).map (Fin.castOrderIso hM).toEquiv.toEmbedding

/-- Definitional equation for `timeIdxCast`. -/
theorem timeIdxCast_def (dd : DiscreteSpaceTimeDecomp) {M : ℕ} (hM : dd.M = M) (j : Fin dd.Q) :
    timeIdxCast dd hM j = (dd.timeIdx j).map (Fin.castOrderIso hM).toEquiv.toEmbedding := rfl

@[simp, grind =]
theorem mem_timeIdxCast_iff (dd : DiscreteSpaceTimeDecomp) {M : ℕ} (hM : dd.M = M)
    (j : Fin dd.Q) (k : Fin M) :
    k ∈ timeIdxCast dd hM j ↔ Fin.cast hM.symm k ∈ dd.timeIdx j := by
  rw [timeIdxCast_def, Finset.mem_map]
  exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ hr, fun hk ↦ ⟨Fin.cast hM.symm k, hk, by ext; simp⟩⟩

/-- Unweighted squared local 4D-Var functional (`\eqref{funrestr}` / `\eqref{eq:cost:parallel}`
with squares restored) on subdomain `(j, i)`. -/
noncomputable def rawLocalCost (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hM : dd.M = prob.M)
    (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
    (j : Fin dd.Q) (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin prob.K)) : ℝ :=
  weightedLocalNormSq (spaceIdxCast dd hK i) prob.B u prob.u0b +
    prob.lam * ∑ k ∈ timeIdxCast dd hM j,
      weightedLocalNormSq (obsIdx i) (prob.R k) (prob.H k (prob.rollout u k)) (prob.v k)

/-- Definitional equation for `rawLocalCost`. -/
theorem rawLocalCost_def (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hM : dd.M = prob.M)
    (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
    (j : Fin dd.Q) (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin prob.K)) :
    rawLocalCost prob dd hK hM obsIdx j i u =
      weightedLocalNormSq (spaceIdxCast dd hK i) prob.B u prob.u0b +
        prob.lam * ∑ k ∈ timeIdxCast dd hM j,
          weightedLocalNormSq (obsIdx i) (prob.R k) (prob.H k (prob.rollout u k)) (prob.v k) := rfl

/-- Multiplicity-weighted local 4D-Var functional enabling exact partition-of-unity additivity on
overlapping space-time subdomains. -/
noncomputable def weightedLocalCost (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hM : dd.M = prob.M)
    (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
    (j : Fin dd.Q) (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin prob.K)) : ℝ :=
  (dd.Q : ℝ)⁻¹ * (∑ s ∈ spaceIdxCast dd hK i,
      dd.discSpaceWeight (Fin.cast hK.symm s) * (prob.B⁻¹ s s * (u s - prob.u0b s) ^ 2)) +
    prob.lam * dd.weightedTimeSum j fun k ↦
      weightedLocalNormSq (obsIdx i) (prob.R (Fin.cast hM k))
        (prob.H (Fin.cast hM k) (prob.rollout u (Fin.cast hM k))) (prob.v (Fin.cast hM k))

/-- Definitional equation for `weightedLocalCost`. -/
theorem weightedLocalCost_def (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hM : dd.M = prob.M)
    (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
    (j : Fin dd.Q) (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin prob.K)) :
    weightedLocalCost prob dd hK hM obsIdx j i u =
      (dd.Q : ℝ)⁻¹ * (∑ s ∈ spaceIdxCast dd hK i,
          dd.discSpaceWeight (Fin.cast hK.symm s) * (prob.B⁻¹ s s * (u s - prob.u0b s) ^ 2)) +
        prob.lam * dd.weightedTimeSum j fun k ↦
          weightedLocalNormSq (obsIdx i) (prob.R (Fin.cast hM k))
            (prob.H (Fin.cast hM k) (prob.rollout u (Fin.cast hM k)))
            (prob.v (Fin.cast hM k)) := rfl

/-- Regularized local 4D-Var functional (`\eqref{solloc1}`, `\eqref{eq:cost:parallel1}`) adding the
squared overlap consistency penalty `μ_{ji} * overlapPenalty`. -/
noncomputable def localRegularizedCost (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hM : dd.M = prob.M)
    (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
    (mu : Fin dd.Q → Fin dd.P → ℝ) (j : Fin dd.Q) (i : Fin dd.P)
    (u : EuclideanSpace ℝ (Fin prob.K))
    (uNbr : Fin dd.Q → Fin dd.P → EuclideanSpace ℝ (Fin prob.K)) : ℝ :=
  weightedLocalCost prob dd hK hM obsIdx j i u + mu j i * overlapPenalty prob dd hK j i u uNbr

/-- Definitional equation for `localRegularizedCost`. -/
theorem localRegularizedCost_def (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hM : dd.M = prob.M)
    (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
    (mu : Fin dd.Q → Fin dd.P → ℝ) (j : Fin dd.Q) (i : Fin dd.P)
    (u : EuclideanSpace ℝ (Fin prob.K))
    (uNbr : Fin dd.Q → Fin dd.P → EuclideanSpace ℝ (Fin prob.K)) :
    localRegularizedCost prob dd hK hM obsIdx mu j i u uNbr =
      weightedLocalCost prob dd hK hM obsIdx j i u +
        mu j i * overlapPenalty prob dd hK j i u uNbr := rfl

/-- Nonnegativity of `localRegularizedCost` when `0 ≤ prob.lam`, `0 ≤ prob.B⁻¹ s s`, and
`0 ≤ mu j i`. -/
theorem localRegularizedCost_nonneg (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hM : dd.M = prob.M) (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
    (hlam : 0 ≤ prob.lam) (hBdiag : ∀ s, 0 ≤ prob.B⁻¹ s s) (mu : Fin dd.Q → Fin dd.P → ℝ)
    (j : Fin dd.Q) (i : Fin dd.P) (hmu : 0 ≤ mu j i) (u : EuclideanSpace ℝ (Fin prob.K))
    (uNbr : Fin dd.Q → Fin dd.P → EuclideanSpace ℝ (Fin prob.K)) :
    0 ≤ localRegularizedCost prob dd hK hM obsIdx mu j i u uNbr := by
  rw [localRegularizedCost_def, weightedLocalCost_def]
  have hbg : 0 ≤ (dd.Q : ℝ)⁻¹ * (∑ s ∈ spaceIdxCast dd hK i,
      dd.discSpaceWeight (Fin.cast hK.symm s) * (prob.B⁻¹ s s * (u s - prob.u0b s) ^ 2)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦
      mul_nonneg (dd.discSpaceWeight_nonneg _) (mul_nonneg (hBdiag s) (sq_nonneg _)))
  have hobs : 0 ≤ prob.lam * dd.weightedTimeSum j fun k ↦
      weightedLocalNormSq (obsIdx i) (prob.R (Fin.cast hM k))
        (prob.H (Fin.cast hM k) (prob.rollout u (Fin.cast hM k))) (prob.v (Fin.cast hM k)) :=
    mul_nonneg hlam (dd.weightedTimeSum_nonneg j fun _ _ ↦ weightedLocalNormSq_nonneg _ _ _ _)
  exact add_nonneg (add_nonneg hbg hobs) (mul_nonneg hmu (overlapPenalty_nonneg _ _ _ _ _ _ _))

/-- Consistency on overlaps eliminates the penalty term in `localRegularizedCost`. -/
theorem localRegularizedCost_eq_of_consistent (prob : VarAssimilationProb)
    (dd : DiscreteSpaceTimeDecomp) (hK : dd.K = prob.K) (hM : dd.M = prob.M)
    (obsIdx : Fin dd.P → Finset (Fin prob.nobs)) (mu : Fin dd.Q → Fin dd.P → ℝ)
    (j : Fin dd.Q) (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin prob.K)) :
    localRegularizedCost prob dd hK hM obsIdx mu j i u (fun _ _ ↦ u) =
      weightedLocalCost prob dd hK hM obsIdx j i u := by
  rw [localRegularizedCost_def, overlapPenalty_self, mul_zero, add_zero]

/-- Case 1 of `\eqref{overl}` (`\eqref{ospatial}`): for spatial-only domain decomposition
(`dd.Q = 1`, `dd.timeIdx ⟨0, _⟩ ≠ ∅`), `overlapPenalty` reduces to the sum over neighboring
spatial subdomains `i' ≠ i` sharing indices with `dd.spaceIdx i`. -/
theorem overlapPenalty_spaceOnly_eq (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hQ : dd.Q = 1) (ht : dd.timeIdx ⟨0, by omega⟩ ≠ ∅)
    (i : Fin dd.P) (u : EuclideanSpace ℝ (Fin prob.K))
    (uNbr : Fin dd.Q → Fin dd.P → EuclideanSpace ℝ (Fin prob.K)) :
    overlapPenalty prob dd hK ⟨0, by omega⟩ i u uNbr =
      ∑ i' : Fin dd.P,
        if i' ≠ i ∧ (dd.spaceIdx i ∩ dd.spaceIdx i') ≠ ∅ then
          weightedLocalNormSq (spaceIdxCast dd hK i ∩ spaceIdxCast dd hK i')
            prob.B u (uNbr ⟨0, by omega⟩ i')
        else 0 := by
  classical
  let j0 : Fin dd.Q := ⟨0, by omega⟩
  have huniv : Finset.univ = ({j0} : Finset (Fin dd.Q)) := by
    ext j'; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff, j0]; omega
  rw [overlapPenalty_def, huniv, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  have htInter : (dd.timeIdx j0 ∩ dd.timeIdx j0) ≠ ∅ := by simpa [j0] using ht
  have hiff : ((j0, i') ≠ (j0, i) ∧ (dd.timeIdx j0 ∩ dd.timeIdx j0) ≠ ∅ ∧
      (dd.spaceIdx i ∩ dd.spaceIdx i') ≠ ∅) ↔
      (i' ≠ i ∧ (dd.spaceIdx i ∩ dd.spaceIdx i') ≠ ∅) := by
    simp only [ne_eq, Prod.mk.injEq, true_and, htInter, not_false_eq_true]
  by_cases hcond : i' ≠ i ∧ (dd.spaceIdx i ∩ dd.spaceIdx i') ≠ ∅
  · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
  · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond]

/-- Case 2 of `\eqref{overl}` (`\eqref{otime}`): for temporal-only domain decomposition
(`dd.P = 1`, `dd.spaceIdx ⟨0, _⟩ ≠ ∅`), `overlapPenalty` reduces to the sum over neighboring
temporal subdomains `j' ≠ j` sharing time steps with `dd.timeIdx j`. -/
theorem overlapPenalty_timeOnly_eq (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hP : dd.P = 1) (hs : dd.spaceIdx ⟨0, by omega⟩ ≠ ∅)
    (j : Fin dd.Q) (u : EuclideanSpace ℝ (Fin prob.K))
    (uNbr : Fin dd.Q → Fin dd.P → EuclideanSpace ℝ (Fin prob.K)) :
    overlapPenalty prob dd hK j ⟨0, by omega⟩ u uNbr =
      ∑ j' : Fin dd.Q,
        if j' ≠ j ∧ (dd.timeIdx j ∩ dd.timeIdx j') ≠ ∅ then
          weightedLocalNormSq (spaceIdxCast dd hK ⟨0, by omega⟩)
            prob.B u (uNbr j' ⟨0, by omega⟩)
        else 0 := by
  classical
  let i0 : Fin dd.P := ⟨0, by omega⟩
  have huniv : Finset.univ = ({i0} : Finset (Fin dd.P)) := by
    ext i'; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff, i0]; omega
  rw [overlapPenalty_def]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [huniv, Finset.sum_singleton]
  have hsInter : (dd.spaceIdx i0 ∩ dd.spaceIdx i0) ≠ ∅ := by simpa [i0] using hs
  have hiff : ((j', i0) ≠ (j, i0) ∧ (dd.timeIdx j ∩ dd.timeIdx j') ≠ ∅ ∧
      (dd.spaceIdx i0 ∩ dd.spaceIdx i0) ≠ ∅) ↔
      (j' ≠ j ∧ (dd.timeIdx j ∩ dd.timeIdx j') ≠ ∅) := by
    simp only [ne_eq, Prod.mk.injEq, and_true, hsInter, not_false_eq_true]
  by_cases hcond : j' ≠ j ∧ (dd.timeIdx j ∩ dd.timeIdx j') ≠ ∅
  · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, Finset.inter_self]
  · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond]

/-- Local 4D-Var functional `RO_{ji}[J](u_{ji})` (`\eqref{funrestr}`, `\eqref{solloc}`) defined
directly on local subdomain vectors `uLoc : EuclideanSpace ℝ (Fin (dd.spaceIdx i).card)` via
zero-extension `dd.discSpaceExtend i uLoc`. -/
noncomputable def localCostOnSubdomain (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hM : dd.M = prob.M)
    (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
    (j : Fin dd.Q) (i : Fin dd.P)
    (uLoc : EuclideanSpace ℝ (Fin (dd.spaceIdx i).card)) : ℝ :=
  rawLocalCost prob dd hK hM obsIdx j i (castSpaceVec hK (dd.discSpaceExtend i uLoc))

/-- Definitional equation for `localCostOnSubdomain`. -/
theorem localCostOnSubdomain_def (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hM : dd.M = prob.M)
    (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
    (j : Fin dd.Q) (i : Fin dd.P)
    (uLoc : EuclideanSpace ℝ (Fin (dd.spaceIdx i).card)) :
    localCostOnSubdomain prob dd hK hM obsIdx j i uLoc =
      rawLocalCost prob dd hK hM obsIdx j i (castSpaceVec hK (dd.discSpaceExtend i uLoc)) := rfl

/-- Printed unsquared version of `\eqref{funrestr}` on spatial subset `s`. -/
noncomputable def unsquaredLocalCost (prob : VarAssimilationProb) (s : Finset (Fin prob.K))
    (u : EuclideanSpace ℝ (Fin prob.K)) : ℝ :=
  Matrix.weightedNorm (restrictCovMat s prob.B⁻¹) (vecRestrict s (u - prob.u0b)) +
    prob.lam * ∑ k : Fin prob.M,
      Matrix.weightedNorm (prob.R k)⁻¹ (prob.H k (prob.rollout u k) - prob.v k) ^ 2

/-- Definitional equation for `unsquaredLocalCost`. -/
theorem unsquaredLocalCost_def (prob : VarAssimilationProb) (s : Finset (Fin prob.K))
    (u : EuclideanSpace ℝ (Fin prob.K)) : unsquaredLocalCost prob s u =
    Matrix.weightedNorm (restrictCovMat s prob.B⁻¹) (vecRestrict s (u - prob.u0b)) +
      prob.lam * ∑ k : Fin prob.M,
        Matrix.weightedNorm (prob.R k)⁻¹ (prob.H k (prob.rollout u k) - prob.v k) ^ 2 := rfl

private lemma vecExtend_vecRestrict_apply_mem {N : ℕ} (s : Finset (Fin N))
    (w : EuclideanSpace ℝ (Fin N)) {r : Fin N} (hr : r ∈ s) :
    vecExtend s (vecRestrict s w) r = w r := by
  rw [vecExtend_apply_mem _ _ hr, vecRestrict_apply]
  have hc : s.orderEmbOfFin rfl (((s.orderIsoOfFin rfl).symm ⟨r, hr⟩)) = r := by
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  rw [hc]

private lemma weightedNorm_restrictCovMat_univ {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    Matrix.weightedNorm (restrictCovMat Finset.univ C) (vecRestrict Finset.univ x) =
      Matrix.weightedNorm C x := by
  rw [weightedNorm_restrictCovMat_eq]
  congr 1; ext k; exact vecExtend_vecRestrict_apply_mem Finset.univ x (Finset.mem_univ k)

private lemma weightedLocalNormSq_eq_double_sum {N : ℕ} (s : Finset (Fin N))
    {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef) (x y : EuclideanSpace ℝ (Fin N)) :
    weightedLocalNormSq s C x y =
      ∑ r ∈ s, ∑ c ∈ s, (x - y) r * (C⁻¹ r c * (x - y) c) := by
  classical
  rw [weightedLocalNormSq_def, weightedNorm_restrictCovMat_eq,
    Matrix.weightedNorm_sq_of_posSemidef hC.inv.posSemidef, PiLp.inner_apply]
  have hmul : ∀ r : Fin N,
      ⟪vecExtend s (vecRestrict s (x - y)) r,
        C⁻¹.toEuclideanLin (vecExtend s (vecRestrict s (x - y))) r⟫_ℝ =
      if r ∈ s then (x - y) r * ∑ c ∈ s, C⁻¹ r c * (x - y) c else 0 := by
    intro r; by_cases hr : r ∈ s
    · rw [ite_eq_left hr, vecExtend_vecRestrict_apply_mem s (x - y) hr]
      have hlin : (C⁻¹.toEuclideanLin (vecExtend s (vecRestrict s (x - y)))) r =
          ∑ c ∈ s, C⁻¹ r c * (x - y) c := by
        change (C⁻¹ *ᵥ (vecExtend s (vecRestrict s (x - y))).ofLp) r = _
        simp only [Matrix.mulVec, dotProduct]
        have hsub : (∑ c : Fin N, C⁻¹ r c * vecExtend s (vecRestrict s (x - y)) c) =
            ∑ c ∈ s, C⁻¹ r c * vecExtend s (vecRestrict s (x - y)) c := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
          rw [vecExtend_apply_notMem _ _ hc, mul_zero]
        rw [hsub]
        exact Finset.sum_congr rfl fun c hc ↦ by rw [vecExtend_vecRestrict_apply_mem s (x - y) hc]
      rw [hlin]; simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    · rw [ite_eq_right hr, vecExtend_apply_notMem _ _ hr, inner_zero_left]
  simp_rw [hmul, ← Finset.sum_filter, show Finset.univ.filter (fun r ↦ r ∈ s) = s by ext; simp]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _

private lemma sum_weightedLocalNormSq_eq_of_partition {N P : ℕ}
    (part : Fin P → Finset (Fin N))
    (hpartDisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (part i₁) (part i₂))
    {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef)
    (hSep : ∀ r s : Fin N, C⁻¹ r s ≠ 0 → ∃ i : Fin P, r ∈ part i ∧ s ∈ part i)
    (x y : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin P, weightedLocalNormSq (part i) C x y = Matrix.weightedNorm C⁻¹ (x - y) ^ 2 := by
  classical
  simp_rw [weightedLocalNormSq_eq_double_sum _ hC]
  have hrhs : Matrix.weightedNorm C⁻¹ (x - y) ^ 2 =
      ∑ r : Fin N, ∑ c : Fin N, (x - y) r * (C⁻¹ r c * (x - y) c) := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hC.inv.posSemidef, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hlin : (C⁻¹.toEuclideanLin (x - y)) r = ∑ c : Fin N, C⁻¹ r c * (x - y) c := rfl
    rw [hlin]; simp only [RCLike.inner_apply, conj_trivial, mul_comm, Finset.mul_sum]
  rw [hrhs]
  have hbox : ∀ i : Fin P, (∑ r ∈ part i, ∑ c ∈ part i, (x - y) r * (C⁻¹ r c * (x - y) c)) =
      ∑ r : Fin N, ∑ c : Fin N,
        if r ∈ part i ∧ c ∈ part i then (x - y) r * (C⁻¹ r c * (x - y) c) else 0 := fun i ↦ by
    have hr' : (∑ r ∈ part i, ∑ c ∈ part i, (x - y) r * (C⁻¹ r c * (x - y) c)) =
        ∑ r : Fin N, if r ∈ part i then
          ∑ c : Fin N, if c ∈ part i then (x - y) r * (C⁻¹ r c * (x - y) c) else 0 else 0 := by
      rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ part i) = part i by ext; simp]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ part i) = part i by ext; simp]
    rw [hr']; refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : r ∈ part i
    · rw [ite_eq_left hr]
      exact Finset.sum_congr rfl fun c _ ↦ by by_cases hc : c ∈ part i <;> simp [hr, hc]
    · rw [ite_eq_right hr]; symm; exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦ hr h.1
  simp_rw [hbox]; rw [Finset.sum_comm]
  rw [show (∑ r : Fin N, ∑ i : Fin P, ∑ c : Fin N,
      if r ∈ part i ∧ c ∈ part i then (x - y) r * (C⁻¹ r c * (x - y) c) else 0) =
      ∑ r : Fin N, ∑ c : Fin N, ∑ i : Fin P,
        if r ∈ part i ∧ c ∈ part i then (x - y) r * (C⁻¹ r c * (x - y) c) else 0 from
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hzero : C⁻¹ r c = 0
  · simp [hzero]
  · obtain ⟨i₀, hr₀, hc₀⟩ := hSep r c hzero
    refine (Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ i₀) h)).trans (ite_eq_left ⟨hr₀, hc₀⟩)
    exact ite_eq_right fun ⟨hr, _⟩ ↦ Finset.disjoint_left.mp (hpartDisj i i₀ hi) hr hr₀

/-- Repaired exact additive decomposition `\eqref{restJ}` for a disjoint partition of space and
observations with a single global time block (`Q = 1`) and subdomain-separable covariances. -/
theorem sum_rawLocalCost_eq_costFunctional_of_partition (prob : VarAssimilationProb)
    (dd : DiscreteSpaceTimeDecomp) (hK : dd.K = prob.K) (hM : dd.M = prob.M)
    (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
    (hQ : dd.Q = 1) (ht : dd.timeIdx ⟨0, by omega⟩ = Finset.univ)
    (hSDisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (dd.spaceIdx i₁) (dd.spaceIdx i₂))
    (hODisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (obsIdx i₁) (obsIdx i₂)) (hB : prob.B.PosDef)
    (hBSep : ∀ r s : Fin prob.K, prob.B⁻¹ r s ≠ 0 →
      ∃ i : Fin dd.P, r ∈ spaceIdxCast dd hK i ∧ s ∈ spaceIdxCast dd hK i)
    (hR : ∀ k, (prob.R k).PosDef)
    (hRSep : ∀ k : Fin prob.M, ∀ r s : Fin prob.nobs, (prob.R k)⁻¹ r s ≠ 0 →
      ∃ i : Fin dd.P, r ∈ obsIdx i ∧ s ∈ obsIdx i) (u : EuclideanSpace ℝ (Fin prob.K)) :
    ∑ j : Fin dd.Q, ∑ i : Fin dd.P, rawLocalCost prob dd hK hM obsIdx j i u =
      prob.costFunctional u := by
  have hj0 : ∑ j : Fin dd.Q, ∑ i : Fin dd.P, rawLocalCost prob dd hK hM obsIdx j i u =
      ∑ i : Fin dd.P, rawLocalCost prob dd hK hM obsIdx ⟨0, by omega⟩ i u := by
    have huniv : Finset.univ = ({⟨0, by omega⟩} : Finset (Fin dd.Q)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]; omega
    rw [huniv, Finset.sum_singleton]
  rw [hj0]; simp_rw [rawLocalCost_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hSDisjCast : ∀ i₁ i₂, i₁ ≠ i₂ →
      Disjoint (spaceIdxCast dd hK i₁) (spaceIdxCast dd hK i₂) := fun i₁ i₂ hi ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ Finset.disjoint_left.mp (hSDisj i₁ i₂ hi)
      ((mem_spaceIdxCast_iff dd hK i₁ x).mp hx₁) ((mem_spaceIdxCast_iff dd hK i₂ x).mp hx₂)
  have hbg := sum_weightedLocalNormSq_eq_of_partition (spaceIdxCast dd hK) hSDisjCast hB hBSep u
    prob.u0b
  have htime : timeIdxCast dd hM ⟨0, by omega⟩ = Finset.univ := by
    ext k; rw [mem_timeIdxCast_iff, ht]; simp
  simp_rw [htime]
  have hobsSum :
      (∑ i : Fin dd.P, ∑ k : Fin prob.M,
        weightedLocalNormSq (obsIdx i) (prob.R k) (prob.H k (prob.rollout u k)) (prob.v k)) =
      ∑ k : Fin prob.M,
        Matrix.weightedNorm (prob.R k)⁻¹ (prob.H k (prob.rollout u k) - prob.v k) ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦
      sum_weightedLocalNormSq_eq_of_partition obsIdx hODisj (hR k) (hRSep k)
        (prob.H k (prob.rollout u k)) (prob.v k)
  rw [hbg, hobsSum, prob.costFunctional_def]

/-- Repaired exact additive decomposition `\eqref{restJ}` for arbitrary overlapping space-time
subdomains under diagonal `prob.B⁻¹`, spatial cover, and partitioned observations. -/
theorem sum_weightedLocalCost_eq_costFunctional_of_diagonal (prob : VarAssimilationProb)
    (dd : DiscreteSpaceTimeDecomp) (hK : dd.K = prob.K) (hM : dd.M = prob.M)
    (obsIdx : Fin dd.P → Finset (Fin prob.nobs)) (hQpos : 0 < dd.Q) (hcov : dd.IsCovering)
    (hODisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (obsIdx i₁) (obsIdx i₂))
    (hB : prob.B.PosDef) (hBdiag : ∀ r s : Fin prob.K, r ≠ s → prob.B⁻¹ r s = 0)
    (hR : ∀ k, (prob.R k).PosDef)
    (hRSep : ∀ k : Fin prob.M, ∀ r s : Fin prob.nobs, (prob.R k)⁻¹ r s ≠ 0 →
      ∃ i : Fin dd.P, r ∈ obsIdx i ∧ s ∈ obsIdx i) (u : EuclideanSpace ℝ (Fin prob.K)) :
    ∑ j : Fin dd.Q, ∑ i : Fin dd.P, weightedLocalCost prob dd hK hM obsIdx j i u =
      prob.costFunctional u := by
  simp_rw [weightedLocalCost_def, Finset.sum_add_distrib]
  have hbgQ : (∑ _j : Fin dd.Q, ∑ i : Fin dd.P, (dd.Q : ℝ)⁻¹ * ∑ s ∈ spaceIdxCast dd hK i,
      dd.discSpaceWeight (Fin.cast hK.symm s) * (prob.B⁻¹ s s * (u s - prob.u0b s) ^ 2)) =
      ∑ i : Fin dd.P, ∑ s ∈ spaceIdxCast dd hK i,
        dd.discSpaceWeight (Fin.cast hK.symm s) * (prob.B⁻¹ s s * (u s - prob.u0b s) ^ 2) := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hQpos.ne'), one_mul]
  have hbg : (∑ i : Fin dd.P, ∑ s ∈ spaceIdxCast dd hK i,
      dd.discSpaceWeight (Fin.cast hK.symm s) * (prob.B⁻¹ s s * (u s - prob.u0b s) ^ 2)) =
      Matrix.weightedNorm prob.B⁻¹ (u - prob.u0b) ^ 2 := by
    let term : Fin prob.K → ℝ := fun s ↦
      dd.discSpaceWeight (Fin.cast hK.symm s) * (prob.B⁻¹ s s * (u s - prob.u0b s) ^ 2)
    have hfilt : ∀ i : Fin dd.P, (∑ s ∈ spaceIdxCast dd hK i, term s) =
        ∑ s : Fin prob.K, if Fin.cast hK.symm s ∈ dd.spaceIdx i then term s else 0 := fun i ↦ by
      rw [← Finset.sum_filter]; congr 1; ext s; simp
    simp_rw [show ∀ i, (∑ s ∈ spaceIdxCast dd hK i, dd.discSpaceWeight (Fin.cast hK.symm s) *
      (prob.B⁻¹ s s * (u s - prob.u0b s) ^ 2)) = ∑ s ∈ spaceIdxCast dd hK i, term s from
      fun _ ↦ rfl, hfilt]; rw [Finset.sum_comm]
    have hsumDiag : (∑ s : Fin prob.K, ∑ i : Fin dd.P,
        if Fin.cast hK.symm s ∈ dd.spaceIdx i then term s else 0) =
        ∑ s : Fin prob.K, prob.B⁻¹ s s * (u s - prob.u0b s) ^ 2 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hfac : (∑ i : Fin dd.P, if Fin.cast hK.symm s ∈ dd.spaceIdx i then term s else 0) =
          (∑ i : Fin dd.P, if Fin.cast hK.symm s ∈ dd.spaceIdx i then (1 : ℝ) else 0) * term s := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      have hmult : (∑ i : Fin dd.P, if Fin.cast hK.symm s ∈ dd.spaceIdx i then (1 : ℝ) else 0) =
          (dd.discSpaceMult (Fin.cast hK.symm s) : ℝ) := by
        rw [dd.discSpaceMult_def, Finset.card_filter]; push_cast; rfl
      rw [hfac, hmult]; dsimp only [term]
      rw [← mul_assoc, dd.discSpaceMult_mul_discSpaceWeight_of_pos
        ((dd.discSpaceMult_pos_iff _).mpr (hcov.2 _)), one_mul]
    rw [hsumDiag, Matrix.weightedNorm_sq_of_posSemidef hB.inv.posSemidef, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hlin : (prob.B⁻¹.toEuclideanLin (u - prob.u0b)) r = prob.B⁻¹ r r * (u r - prob.u0b r) := by
      change (prob.B⁻¹ *ᵥ (u - prob.u0b).ofLp) r = _; simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_single r (fun c _ hc ↦ by rw [hBdiag r c hc.symm, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ r) h)
    rw [hlin]; simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]; ring
  have hobs : (∑ j : Fin dd.Q, ∑ i : Fin dd.P, prob.lam * dd.weightedTimeSum j fun k ↦
      weightedLocalNormSq (obsIdx i) (prob.R (Fin.cast hM k))
        (prob.H (Fin.cast hM k) (prob.rollout u (Fin.cast hM k))) (prob.v (Fin.cast hM k))) =
      prob.lam * ∑ k : Fin prob.M,
        Matrix.weightedNorm (prob.R k)⁻¹ (prob.H k (prob.rollout u k) - prob.v k) ^ 2 := by
    simp_rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    have hts : ∀ i : Fin dd.P, (∑ j : Fin dd.Q, dd.weightedTimeSum j fun k ↦
        weightedLocalNormSq (obsIdx i) (prob.R (Fin.cast hM k))
          (prob.H (Fin.cast hM k) (prob.rollout u (Fin.cast hM k))) (prob.v (Fin.cast hM k))) =
        ∑ k : Fin prob.M,
          weightedLocalNormSq (obsIdx i) (prob.R k) (prob.H k (prob.rollout u k)) (prob.v k) := by
      intro i; rw [dd.sum_weightedTimeSum_eq hcov.1]
      exact Fintype.sum_equiv (Fin.castOrderIso hM).toEquiv _ _ fun _ ↦ rfl
    simp_rw [hts]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ sum_weightedLocalNormSq_eq_of_partition obsIdx hODisj
      (hR k) (hRSep k) (prob.H k (prob.rollout u k)) (prob.v k)
  rw [hbgQ, hbg, hobs, prob.costFunctional_def]

/-- Erratum 3a disproof: the unsquared local cost `\eqref{funrestr}` grows linearly (`1 → 2`) vs
quadratically (`1 → 4`) under doubling `u - u^b`, and fails differentiability at `u^b`. -/
theorem unsquaredLocalCost_counterexample :
    ∃ (prob : VarAssimilationProb) (s : Finset (Fin prob.K))
      (e : EuclideanSpace ℝ (Fin prob.K)),
      prob.B.PosDef ∧
      unsquaredLocalCost prob s (prob.u0b + e) = 1 ∧
      unsquaredLocalCost prob s (prob.u0b + (2 : ℝ) • e) = 2 ∧
      weightedLocalNormSq s prob.B (prob.u0b + (2 : ℝ) • e) prob.u0b = 4 ∧
      ¬ DifferentiableAt ℝ (unsquaredLocalCost prob s) prob.u0b := by
  let prob : VarAssimilationProb :=
    { M := 1, K := 1, nobs := 1, t0 := 0, dt := 1, lam := 0
      u0b := 0, B := 1, R := fun _ ↦ 1, H := fun _ x ↦ x, rollout := fun u _ ↦ u
      v := fun _ ↦ 0 }
  let s : Finset (Fin prob.K) := Finset.univ
  let e : EuclideanSpace ℝ (Fin prob.K) := WithLp.toLp 2 ![1]
  have hne : ‖e‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e), ← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [e]
  have heval : ∀ τ : ℝ, unsquaredLocalCost prob s (prob.u0b + τ • e) = |τ| := fun τ ↦ by
    rw [unsquaredLocalCost_def]
    simp only [prob, s, zero_add, sub_zero, inv_one, weightedNorm_restrictCovMat_univ,
      Matrix.weightedNorm_one, norm_smul, Real.norm_eq_abs, zero_mul, add_zero, hne, mul_one]
  have hsq2 : weightedLocalNormSq s prob.B (prob.u0b + (2 : ℝ) • e) prob.u0b = 4 := by
    rw [weightedLocalNormSq_def]
    simp only [prob, s, zero_add, sub_zero, inv_one, weightedNorm_restrictCovMat_univ,
      Matrix.weightedNorm_one, norm_smul, Real.norm_eq_abs, hne]
    norm_num
  have hndiff : ¬ DifferentiableAt ℝ (unsquaredLocalCost prob s) prob.u0b := by
    intro hdiff
    have hdiff0 : DifferentiableAt ℝ (unsquaredLocalCost prob s) (prob.u0b + (0 : ℝ) • e) := by
      simpa using hdiff
    have hline : DifferentiableAt ℝ
        (fun τ : ℝ ↦ unsquaredLocalCost prob s (prob.u0b + τ • e)) 0 :=
      DifferentiableAt.comp (g := unsquaredLocalCost prob s)
        (f := fun τ : ℝ ↦ prob.u0b + τ • e) 0 hdiff0
        ((differentiableAt_id.smul_const e).const_add prob.u0b)
    rw [show (fun τ : ℝ ↦ unsquaredLocalCost prob s (prob.u0b + τ • e)) = fun τ : ℝ ↦ |τ| from
      funext heval] at hline
    exact not_differentiableAt_abs_zero hline
  exact ⟨prob, s, e, Matrix.PosDef.one, by simpa using heval 1,
    by simpa using (heval 2).trans (by norm_num), hsq2, hndiff⟩

/-- Erratum 3b disproof (overlaps): unweighted local functional summation `\eqref{restJ}` fails on
overlapping subdomains (`2 > 1`), whereas `weightedLocalCost` sums exactly to `costFunctional`. -/
theorem sum_rawLocalCost_overlap_counterexample :
    ∃ (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
      (hK : dd.K = prob.K) (hM : dd.M = prob.M)
      (obsIdx : Fin dd.P → Finset (Fin prob.nobs)) (u : EuclideanSpace ℝ (Fin prob.K)),
      0 < dd.Q ∧ 0 < dd.P ∧ 0 < prob.M ∧ 0 < prob.K ∧ dd.IsCovering ∧
      (∃ i₁ i₂ : Fin dd.P, i₁ ≠ i₂ ∧ (dd.spaceIdx i₁ ∩ dd.spaceIdx i₂).Nonempty) ∧
      prob.B.PosDef ∧ (∀ k, (prob.R k).PosDef) ∧ 0 ≤ prob.lam ∧
      (∑ j : Fin dd.Q, ∑ i : Fin dd.P, rawLocalCost prob dd hK hM obsIdx j i u) ≠
        prob.costFunctional u := by
  let prob : VarAssimilationProb :=
    { M := 1, K := 1, nobs := 1, t0 := 0, dt := 1, lam := 0, u0b := 0, B := 1, R := fun _ ↦ 1
      H := fun _ x ↦ x, rollout := fun u _ ↦ u, v := fun _ ↦ 0 }
  let dd : DiscreteSpaceTimeDecomp :=
    { Q := 1, P := 2, M := 1, K := 1
      timeIdx := fun _ ↦ Finset.univ, spaceIdx := fun _ ↦ Finset.univ }
  let obsIdx : Fin dd.P → Finset (Fin prob.nobs) := fun i ↦ if i = 0 then Finset.univ else ∅
  let u : EuclideanSpace ℝ (Fin prob.K) := WithLp.toLp 2 ![1]
  have hcov : dd.IsCovering := by
    rw [dd.isCovering_iff]; exact ⟨fun _ ↦ ⟨0, Finset.mem_univ _⟩, fun _ ↦ ⟨0, Finset.mem_univ _⟩⟩
  have hnorm1 : ‖u‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [u]
  have hsEq : ∀ i : Fin dd.P, spaceIdxCast dd rfl i = Finset.univ := fun i ↦ by
    ext k; rw [mem_spaceIdxCast_iff]; simp [dd]
  have hlhs : ∑ j : Fin dd.Q, ∑ i : Fin dd.P, rawLocalCost prob dd rfl rfl obsIdx j i u = 2 := by
    have hterm : ∀ i : Fin dd.P, rawLocalCost prob dd rfl rfl obsIdx 0 i u = 1 := fun i ↦ by
      rw [rawLocalCost_def, weightedLocalNormSq_def, hsEq i]
      simp only [prob, zero_mul, add_zero, sub_zero, inv_one, weightedNorm_restrictCovMat_univ,
        Matrix.weightedNorm_one, hnorm1]
    rw [show Finset.univ = ({0} : Finset (Fin dd.Q)) by ext j; fin_cases j; simp,
      Finset.sum_singleton, show Finset.univ = ({0, 1} : Finset (Fin dd.P)) by
        ext i; fin_cases i <;> simp,
      Finset.sum_pair (by decide : (0 : Fin dd.P) ≠ 1), hterm 0, hterm 1]; norm_num
  have hrhs : prob.costFunctional u = 1 := by
    rw [prob.costFunctional_def]
    simp only [prob, zero_mul, add_zero, sub_zero, inv_one, Matrix.weightedNorm_one, hnorm1]
  exact ⟨prob, dd, rfl, rfl, obsIdx, u, by decide, by decide, by decide, by decide, hcov,
    ⟨0, 1, by decide, ⟨0, by simp [dd]⟩⟩, Matrix.PosDef.one, fun _ ↦ Matrix.PosDef.one,
    by norm_num [prob], by rw [hlhs, hrhs]; norm_num⟩

/-- Erratum 3b disproof (coupled covariance): even for a disjoint spatial partition with `Q = 1`,
an off-diagonal coupling entry in `B⁻¹` violates `\eqref{restJ}` (`2 ≠ 3`). -/
theorem sum_rawLocalCost_coupled_cov_counterexample :
    ∃ (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
      (hK : dd.K = prob.K) (hM : dd.M = prob.M)
      (obsIdx : Fin dd.P → Finset (Fin prob.nobs)) (u : EuclideanSpace ℝ (Fin prob.K)),
      0 < dd.Q ∧ 0 < dd.P ∧ 0 < prob.M ∧ 0 < prob.K ∧ dd.IsCovering ∧
      (∃ hQ : dd.Q = 1, dd.timeIdx ⟨0, by omega⟩ = Finset.univ) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (dd.spaceIdx i₁) (dd.spaceIdx i₂)) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (obsIdx i₁) (obsIdx i₂)) ∧
      prob.B.PosDef ∧ (∀ k, (prob.R k).PosDef) ∧ 0 ≤ prob.lam ∧
      (∑ j : Fin dd.Q, ∑ i : Fin dd.P, rawLocalCost prob dd hK hM obsIdx j i u) ≠
        prob.costFunctional u := by
  let Binv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r s ↦ if r = s then 1 else 1 / 2
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r s ↦ if r = s then 4 / 3 else -2 / 3
  have hBinvPos : Binv.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext r s; fin_cases r <;> fin_cases s <;> simp [Binv], fun x hx ↦ ?_⟩
    have hx2 : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h0; exact h1])
    have hdot : star x ⬝ᵥ Binv *ᵥ x = x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Binv]; ring
    rw [hdot]; nlinarith [sq_nonneg (x 0 + x 1)]
  have hBBinv : B * Binv = 1 := by
    ext r s; fin_cases r <;> fin_cases s <;> norm_num [B, Binv, Matrix.mul_apply, Fin.sum_univ_two]
  have hBinvB : Binv * B = 1 := by
    ext r s; fin_cases r <;> fin_cases s <;> norm_num [B, Binv, Matrix.mul_apply, Fin.sum_univ_two]
  have hB_inv : B⁻¹ = Binv := Matrix.inv_eq_right_inv hBBinv
  have hBPos : B.PosDef := (Matrix.inv_eq_right_inv hBinvB) ▸ hBinvPos.inv
  let prob : VarAssimilationProb :=
    { M := 1, K := 2, nobs := 1, t0 := 0, dt := 1, lam := 0, u0b := 0, B := B, R := fun _ ↦ 1
      H := fun _ _ ↦ 0, rollout := fun u _ ↦ u, v := fun _ ↦ 0 }
  let dd : DiscreteSpaceTimeDecomp :=
    { Q := 1, P := 2, M := 1, K := 2, timeIdx := fun _ ↦ Finset.univ
      spaceIdx := fun i ↦ if i = 0 then {0} else {1} }
  let obsIdx : Fin dd.P → Finset (Fin prob.nobs) := fun i ↦ if i = 0 then Finset.univ else ∅
  let u : EuclideanSpace ℝ (Fin prob.K) := WithLp.toLp 2 ![1, 1]
  have hcov : dd.IsCovering := by
    rw [dd.isCovering_iff]; refine ⟨fun _ ↦ ⟨0, Finset.mem_univ _⟩, fun s ↦ ?_⟩
    fin_cases s <;> [exact ⟨0, by simp [dd]⟩; exact ⟨1, by simp [dd]⟩]
  have hdisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (dd.spaceIdx i₁) (dd.spaceIdx i₂) := by
    intro i₁ i₂ hi; fin_cases i₁ <;> fin_cases i₂ <;> simp_all [dd]
  have hODisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (obsIdx i₁) (obsIdx i₂) := by
    intro i₁ i₂ hi; fin_cases i₁ <;> fin_cases i₂ <;> simp_all [obsIdx]
  have hlhs : (∑ j : Fin dd.Q, ∑ i : Fin dd.P, rawLocalCost prob dd rfl rfl obsIdx j i u) = 2 := by
    have hloc : ∀ i : Fin dd.P, rawLocalCost prob dd rfl rfl obsIdx 0 i u = 1 := fun i ↦ by
      rw [rawLocalCost_def, weightedLocalNormSq_eq_double_sum _ hBPos,
        show spaceIdxCast dd rfl i = if i = 0 then {0} else {1} by
          ext s; rw [mem_spaceIdxCast_iff]; fin_cases i <;> simp [dd]]
      fin_cases i <;> simp [prob, u, hB_inv, Binv]
    simp only [dd, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two]
    rw [hloc 0, hloc 1]; norm_num
  have hrhs : prob.costFunctional u = 3 := by
    rw [prob.costFunctional_def, Matrix.weightedNorm_sq_of_posSemidef hBPos.inv.posSemidef,
      PiLp.inner_apply]; simp only [prob, zero_mul, add_zero, sub_zero, hB_inv, Fin.sum_univ_two]
    have hm : ∀ r : Fin 2, (Binv.toEuclideanLin u) r = 3 / 2 := fun r ↦ by
      change (Binv *ᵥ u.ofLp) r = 3 / 2
      fin_cases r <;> [skip; skip] <;>
        (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Binv, u]; norm_num)
    rw [hm 0, hm 1]; simp [u]
  exact ⟨prob, dd, rfl, rfl, obsIdx, u, by decide, by decide, by decide, by decide, hcov,
    ⟨rfl, rfl⟩, hdisj, hODisj, hBPos, fun _ ↦ Matrix.PosDef.one, by norm_num [prob],
    by rw [hlhs, hrhs]; norm_num⟩

end LocalFunctionalsAndDecomposition

/-! ### Local vs Global Minimization (`\label{theorem215}`) & Erratum 4 -/

section LocalMinimization

/-- Zero-extension (`\eqref{zero0fun}`) of local subdomain solution vectors `vLoc j i` to `ℝ^K`. -/
def extLocalVec (dd : DiscreteSpaceTimeDecomp) {K : ℕ} (hK : dd.K = K)
    (vLoc : ∀ _j : Fin dd.Q, ∀ i : Fin dd.P, EuclideanSpace ℝ (Fin (dd.spaceIdx i).card))
    (j : Fin dd.Q) (i : Fin dd.P) : EuclideanSpace ℝ (Fin K) :=
  castSpaceVec hK (dd.discSpaceExtend i (vLoc j i))

/-- Definitional equation for `extLocalVec`. -/
theorem extLocalVec_def (dd : DiscreteSpaceTimeDecomp) {K : ℕ} (hK : dd.K = K)
    (vLoc : ∀ _j : Fin dd.Q, ∀ i : Fin dd.P, EuclideanSpace ℝ (Fin (dd.spaceIdx i).card))
    (j : Fin dd.Q) (i : Fin dd.P) :
    extLocalVec dd hK vLoc j i = castSpaceVec hK (dd.discSpaceExtend i (vLoc j i)) := rfl

/-- Generalized `\label{theorem215}` / `\eqref{thesis}`: for ANY global minimizer `uDA` of
`prob.costFunctional` (without requiring convexity), `J(u^{DA}) ≤ J(\tilde{u}_{ji})` for every
extended local candidate `(j, i)`, and hence `J(u^{DA}) ≤ J(\tilde{u}^{DA})`. -/
theorem costFunctional_le_extLocalVec (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K)
    (vLoc : ∀ _j : Fin dd.Q, ∀ i : Fin dd.P, EuclideanSpace ℝ (Fin (dd.spaceIdx i).card))
    {uDA : EuclideanSpace ℝ (Fin prob.K)} (huDA : IsGlobalMinimizer prob.costFunctional uDA)
    (j : Fin dd.Q) (i : Fin dd.P) :
    prob.costFunctional uDA ≤ prob.costFunctional (extLocalVec dd hK vLoc j i) :=
  huDA (extLocalVec dd hK vLoc j i)

/-- Existence of a minimizing subdomain index pair `\tilde{u}^{DA}` in `\eqref{zero0}` whenever
`0 < dd.Q` and `0 < dd.P`. -/
theorem exists_min_extLocalVec (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hQ : 0 < dd.Q) (hP : 0 < dd.P)
    (vLoc : ∀ _j : Fin dd.Q, ∀ i : Fin dd.P, EuclideanSpace ℝ (Fin (dd.spaceIdx i).card)) :
    ∃ pMin : Fin dd.Q × Fin dd.P,
      IsGlobalMinimizer (fun p : Fin dd.Q × Fin dd.P ↦
        prob.costFunctional (extLocalVec dd hK vLoc p.1 p.2)) pMin := by
  obtain ⟨pMin, _, hp⟩ := Finset.exists_min_image Finset.univ
    (fun p : Fin dd.Q × Fin dd.P ↦ prob.costFunctional (extLocalVec dd hK vLoc p.1 p.2))
    ⟨(⟨0, hQ⟩, ⟨0, hP⟩), Finset.mem_univ _⟩
  exact ⟨pMin, fun p ↦ hp p (Finset.mem_univ p)⟩

/-- Minimum of the extended local candidates `\tilde{u}^{DA}` (`\eqref{zero0}`): selects a pair
`pMin : Fin dd.Q × Fin dd.P` minimizing `J(\tilde{u}_{ji})`. -/
noncomputable def tildeUDA (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hQ : 0 < dd.Q) (hP : 0 < dd.P)
    (vLoc : ∀ _j : Fin dd.Q, ∀ i : Fin dd.P, EuclideanSpace ℝ (Fin (dd.spaceIdx i).card)) :
    EuclideanSpace ℝ (Fin prob.K) :=
  let pMin := Classical.choose (exists_min_extLocalVec prob dd hK hQ hP vLoc)
  extLocalVec dd hK vLoc pMin.1 pMin.2

/-- Definitional equation for `tildeUDA`. -/
theorem tildeUDA_def (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hQ : 0 < dd.Q) (hP : 0 < dd.P)
    (vLoc : ∀ _j : Fin dd.Q, ∀ i : Fin dd.P, EuclideanSpace ℝ (Fin (dd.spaceIdx i).card)) :
    tildeUDA prob dd hK hQ hP vLoc = extLocalVec dd hK vLoc
      (Classical.choose (exists_min_extLocalVec prob dd hK hQ hP vLoc)).1
      (Classical.choose (exists_min_extLocalVec prob dd hK hQ hP vLoc)).2 := rfl

/-- Theorem `\label{theorem215}` / `\eqref{thesis}`: for any global minimizer `uDA` of
`prob.costFunctional`, `J(u^{DA}) ≤ J(\tilde{u}^{DA})`, and `\tilde{u}^{DA}` minimizes `J` over
all extended local candidates `\tilde{u}_{ji}`. -/
theorem costFunctional_le_tildeUDA (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
    (hK : dd.K = prob.K) (hQ : 0 < dd.Q) (hP : 0 < dd.P)
    (vLoc : ∀ _j : Fin dd.Q, ∀ i : Fin dd.P, EuclideanSpace ℝ (Fin (dd.spaceIdx i).card))
    {uDA : EuclideanSpace ℝ (Fin prob.K)} (huDA : IsGlobalMinimizer prob.costFunctional uDA) :
    prob.costFunctional uDA ≤ prob.costFunctional (tildeUDA prob dd hK hQ hP vLoc) :=
  huDA (tildeUDA prob dd hK hQ hP vLoc)

/-- Repaired gluing equality complementing `\label{theorem215}`: if `J` decomposes additively as
`∑ j i, Jloc j i` and an assembled global state `uAssem` minimizes every local term `Jloc j i`,
then `prob.costFunctional uDA = prob.costFunctional uAssem`. -/
theorem costFunctional_eq_assembled_of_separable (prob : VarAssimilationProb)
    (dd : DiscreteSpaceTimeDecomp)
    (Jloc : Fin dd.Q → Fin dd.P → EuclideanSpace ℝ (Fin prob.K) → ℝ)
    (hDecomp : ∀ u, ∑ j : Fin dd.Q, ∑ i : Fin dd.P, Jloc j i u = prob.costFunctional u)
    {uDA uAssem : EuclideanSpace ℝ (Fin prob.K)}
    (huDA : IsGlobalMinimizer prob.costFunctional uDA)
    (huAssem : ∀ j i, IsGlobalMinimizer (Jloc j i) uAssem) :
    prob.costFunctional uDA = prob.costFunctional uAssem := by
  refine le_antisymm (huDA uAssem) ?_; rw [← hDecomp uAssem, ← hDecomp uDA]
  exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ huAssem j i uDA

/-- Erratum 4 disproof (gradient & strict-inequality claims in `\label{theorem215}`, `lines
634, 649–653`): even for a strictly convex quadratic diagonal 4D-Var functional on `K = 2` with
disjoint partition `P = 2`, every zero-extended local minimizer has nonzero gradient in `ℝ^K` and
strictly larger global cost `J(\tilde{u}^{DA}) = 2 > 0 = J(u^{DA})`. -/
theorem theorem215_strict_ineq_convex_counterexample :
    ∃ (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
      (hK : dd.K = prob.K) (hM : dd.M = prob.M) (hQ : 0 < dd.Q) (hP : 0 < dd.P)
      (obsIdx : Fin dd.P → Finset (Fin prob.nobs)) (uDA : EuclideanSpace ℝ (Fin prob.K))
      (vLoc : ∀ _j : Fin dd.Q, ∀ i : Fin dd.P, EuclideanSpace ℝ (Fin (dd.spaceIdx i).card)),
      0 < prob.M ∧ 0 < prob.K ∧ dd.IsCovering ∧
      prob.B.PosDef ∧ (∀ k, (prob.R k).PosDef) ∧ 0 ≤ prob.lam ∧
      StrictConvexOn ℝ Set.univ prob.costFunctional ∧ IsGlobalMinimizer prob.costFunctional uDA ∧
      (∀ j i, IsGlobalMinimizer (fun u ↦ rawLocalCost prob dd hK hM obsIdx j i u)
        (castSpaceVec hK (dd.discSpaceExtend i (vLoc j i)))) ∧
      (∀ j i, fderiv ℝ prob.costFunctional (extLocalVec dd hK vLoc j i) ≠ 0) ∧
      (∀ j i, prob.costFunctional uDA < prob.costFunctional (extLocalVec dd hK vLoc j i)) ∧
      prob.costFunctional uDA < prob.costFunctional (tildeUDA prob dd hK hQ hP vLoc) := by
  let prob : VarAssimilationProb :=
    { M := 1, K := 2, nobs := 2, t0 := 0, dt := 1, lam := 1
      u0b := WithLp.toLp 2 ![1, 1], B := 1, R := fun _ ↦ 1, H := fun _ x ↦ x
      rollout := fun u _ ↦ u, v := fun _ ↦ WithLp.toLp 2 ![1, 1] }
  let dd : DiscreteSpaceTimeDecomp :=
    { Q := 1, P := 2, M := 1, K := 2
      timeIdx := fun _ ↦ Finset.univ, spaceIdx := fun i ↦ if i = 0 then {0} else {1} }
  let obsIdx : Fin dd.P → Finset (Fin prob.nobs) := fun i ↦ if i = 0 then {0} else {1}
  let uDA : EuclideanSpace ℝ (Fin prob.K) := WithLp.toLp 2 ![1, 1]
  have hcov : dd.IsCovering := by
    rw [dd.isCovering_iff]; refine ⟨fun _ ↦ ⟨0, Finset.mem_univ _⟩, fun s ↦ ?_⟩
    fin_cases s <;> [exact ⟨0, by simp [dd]⟩; exact ⟨1, by simp [dd]⟩]
  have hcostEq : ∀ u : EuclideanSpace ℝ (Fin prob.K),
      prob.costFunctional u = 2 * ‖u - uDA‖ ^ 2 := fun u ↦ by
    rw [prob.costFunctional_def]
    simp only [prob, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, inv_one,
      Matrix.weightedNorm_one, one_mul]
    change ‖u - uDA‖ ^ 2 + ‖u - uDA‖ ^ 2 = 2 * ‖u - uDA‖ ^ 2; ring
  have hSConv : StrictConvexOn ℝ Set.univ prob.costFunctional := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    rw [hcostEq, hcostEq, hcostEq]
    have hcomb : (a • x + b • y) - uDA = a • (x - uDA) + b • (y - uDA) := by
      calc (a • x + b • y) - uDA = a • x + b • y - (a + b) • uDA := by rw [hab, one_smul]
        _ = a • (x - uDA) + b • (y - uDA) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hnsqPos : 0 < ‖(x - uDA) - (y - uDA)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by
      rw [sub_sub_sub_cancel_right]; exact sub_ne_zero.mpr hxy))
    have hid : ∀ u v : EuclideanSpace ℝ (Fin prob.K),
        a * (2 * ‖u‖ ^ 2) + b * (2 * ‖v‖ ^ 2) - 2 * ‖a • u + b • v‖ ^ 2 =
          2 * (a * b) * ‖u - v‖ ^ 2 := fun u v ↦ by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hb.le, inner_smul_left, inner_smul_right, conj_trivial]
      have ha2 : a ^ 2 = a - a * b := by nlinarith
      have hb2 : b ^ 2 = b - a * b := by nlinarith
      nlinarith
    rw [hcomb]; simp only [smul_eq_mul]
    linarith [hid (x - uDA) (y - uDA),
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (mul_pos ha hb)) hnsqPos]
  have huDA : IsGlobalMinimizer prob.costFunctional uDA := fun u ↦ by
    rw [hcostEq uDA, hcostEq u, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
  let vLoc : ∀ _j : Fin dd.Q, ∀ i : Fin dd.P, EuclideanSpace ℝ (Fin (dd.spaceIdx i).card) :=
    fun _ i ↦ dd.discSpaceRestrict i uDA
  have hfin2 : ∀ i : Fin dd.P, i = 0 ∨ i = 1 := fun i ↦ by
    rcases i with ⟨n, hn⟩; interval_cases n <;> [left; right] <;> rfl
  have hcast : ∀ i : Fin dd.P, castSpaceVec rfl (dd.discSpaceExtend i (vLoc 0 i)) =
      if i = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1] := by
    intro i; rw [castSpaceVec_rfl]; ext s
    by_cases hs : s ∈ dd.spaceIdx i
    · simp only [vLoc]; rw [dd.discSpaceExtend_apply_mem i _ hs, dd.discSpaceRestrict_apply,
        show (dd.spaceIdx i).orderEmbOfFin rfl (((dd.spaceIdx i).orderIsoOfFin rfl).symm
          ⟨s, hs⟩) = s by rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]]
      dsimp only [dd] at hs ⊢; fin_cases i <;> fin_cases s <;> simp_all [uDA]
    · rw [dd.discSpaceExtend_apply_notMem i _ hs]
      dsimp only [dd] at hs ⊢; fin_cases i <;> fin_cases s <;> simp_all
  have hlocMin : ∀ j i, IsGlobalMinimizer (fun u ↦ rawLocalCost prob dd rfl rfl obsIdx j i u)
      (castSpaceVec rfl (dd.discSpaceExtend i (vLoc j i))) := by
    intro j i u; cases Fin.eq_zero j; dsimp only
    have hnonneg : 0 ≤ rawLocalCost prob dd rfl rfl obsIdx 0 i u := by
      rw [rawLocalCost_def]; exact add_nonneg (weightedLocalNormSq_nonneg _ _ _ _) (mul_nonneg
        (by norm_num [prob]) (Finset.sum_nonneg fun _ _ ↦ weightedLocalNormSq_nonneg _ _ _ _))
    refine le_trans ?_ hnonneg; rw [rawLocalCost_def, hcast i]
    have ht0 : timeIdxCast dd rfl 0 = {0} := by ext k; rw [mem_timeIdxCast_iff]; simp [dd]
    rcases hfin2 i with rfl | rfl
    · have hbg0 : weightedLocalNormSq (spaceIdxCast dd rfl 0) prob.B
          (WithLp.toLp 2 ![1, 0]) prob.u0b = 0 := by
        rw [weightedLocalNormSq_eq_double_sum _ Matrix.PosDef.one,
          show spaceIdxCast dd rfl 0 = {0} by ext s; rw [mem_spaceIdxCast_iff]; simp [dd]]
        simp [prob]
      have hobs0 : ∑ k ∈ timeIdxCast dd rfl 0, weightedLocalNormSq (obsIdx 0) (prob.R k)
          (prob.H k (prob.rollout (WithLp.toLp 2 ![1, 0]) k)) (prob.v k) = 0 := by
        rw [ht0, Finset.sum_singleton, weightedLocalNormSq_eq_double_sum _ Matrix.PosDef.one]
        simp [obsIdx, prob]
      simp only [ite_true]; rw [hbg0, hobs0]; norm_num
    · have hbg0 : weightedLocalNormSq (spaceIdxCast dd rfl 1) prob.B
          (WithLp.toLp 2 ![0, 1]) prob.u0b = 0 := by
        rw [weightedLocalNormSq_eq_double_sum _ Matrix.PosDef.one,
          show spaceIdxCast dd rfl 1 = {1} by ext s; rw [mem_spaceIdxCast_iff]; simp [dd]]
        simp [prob]
      have hobs0 : ∑ k ∈ timeIdxCast dd rfl 0, weightedLocalNormSq (obsIdx 1) (prob.R k)
          (prob.H k (prob.rollout (WithLp.toLp 2 ![0, 1]) k)) (prob.v k) = 0 := by
        rw [ht0, Finset.sum_singleton, weightedLocalNormSq_eq_double_sum _ Matrix.PosDef.one]
        simp [obsIdx, prob]
      simp only [one_ne_zero, ↓reduceIte]; rw [hbg0, hobs0]; norm_num
  have hgradNe : ∀ j i, fderiv ℝ prob.costFunctional (extLocalVec dd rfl vLoc j i) ≠ 0 := by
    intro j i; cases Fin.eq_zero j
    have hf0 := (((hasFDerivAt_id (extLocalVec dd rfl vLoc 0 i) :
        HasFDerivAt id (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin prob.K))) _).sub_const
        uDA).norm_sq).const_mul (2 : ℝ)
    rw [show prob.costFunctional = fun w ↦ (2 : ℝ) * ‖id w - uDA‖ ^ 2 from funext hcostEq,
      hf0.fderiv, extLocalVec_def, hcast i]
    intro hzero; rcases hfin2 i with rfl | rfl
    · have hv0 : ⟪(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin prob.K)),
          WithLp.toLp 2 ![0, 1]⟫_ℝ - ⟪uDA, WithLp.toLp 2 ![0, 1]⟫_ℝ = 0 := by
        simpa using DFunLike.congr_fun hzero (WithLp.toLp 2 ![0, 1])
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hv0
      simp [uDA] at hv0
    · have hv0 : ⟪(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin prob.K)),
          WithLp.toLp 2 ![1, 0]⟫_ℝ - ⟪uDA, WithLp.toLp 2 ![1, 0]⟫_ℝ = 0 := by
        simpa using DFunLike.congr_fun hzero (WithLp.toLp 2 ![1, 0])
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hv0
      simp [uDA] at hv0
  have hstrict :
      ∀ j i, prob.costFunctional uDA < prob.costFunctional (extLocalVec dd rfl vLoc j i) := by
    intro j i; cases Fin.eq_zero j
    rw [hcostEq uDA, hcostEq _, sub_self, norm_zero, sq, mul_zero, mul_zero, extLocalVec_def,
      hcast i]
    have hnorm : 0 < ‖(if i = 0 then (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin prob.K))
        else WithLp.toLp 2 ![0, 1]) - uDA‖ := by
      rw [norm_pos_iff]; intro h0
      have hs := congrArg (fun z : EuclideanSpace ℝ (Fin prob.K) ↦ z (if i = 0 then 1 else 0)) h0
      fin_cases i <;> simp [uDA] at hs
    positivity
  have htilde : prob.costFunctional uDA <
      prob.costFunctional (tildeUDA prob dd rfl (by decide) (by decide) vLoc) := by
    rw [tildeUDA_def]; exact hstrict _ _
  exact ⟨prob, dd, rfl, rfl, by decide, by decide, obsIdx, uDA, vLoc, by decide, by decide, hcov,
    Matrix.PosDef.one, fun _ ↦ Matrix.PosDef.one, by norm_num [prob],
    hSConv, huDA, hlocMin, hgradNe, hstrict, htilde⟩

/-- Erratum 4 disproof (`line 660`): global inequality `J(u) < J(w)` does not imply local inequality
`J_{ji}(u) < J_{ji}(w)` when subdomains split the objective across multiple regions. -/
theorem theorem215_order_reflection_counterexample :
    ∃ (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
      (hK : dd.K = prob.K) (hM : dd.M = prob.M)
      (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
      (u w : EuclideanSpace ℝ (Fin prob.K)) (j : Fin dd.Q) (i : Fin dd.P),
      0 < dd.Q ∧ 0 < dd.P ∧ 0 < prob.M ∧ 0 < prob.K ∧ dd.IsCovering ∧
      prob.B.PosDef ∧ (∀ k, (prob.R k).PosDef) ∧ 0 ≤ prob.lam ∧
      prob.costFunctional u < prob.costFunctional w ∧
      rawLocalCost prob dd hK hM obsIdx j i w < rawLocalCost prob dd hK hM obsIdx j i u := by
  let prob : VarAssimilationProb :=
    { M := 1, K := 2, nobs := 1, t0 := 0, dt := 1, lam := 0
      u0b := 0, B := 1, R := fun _ ↦ 1, H := fun _ _ ↦ 0, rollout := fun u _ ↦ u
      v := fun _ ↦ 0 }
  let dd : DiscreteSpaceTimeDecomp :=
    { Q := 1, P := 2, M := 1, K := 2
      timeIdx := fun _ ↦ Finset.univ, spaceIdx := fun i ↦ if i = 0 then {0} else {1} }
  let obsIdx : Fin dd.P → Finset (Fin prob.nobs) := fun i ↦ if i = 0 then Finset.univ else ∅
  let u : EuclideanSpace ℝ (Fin prob.K) := WithLp.toLp 2 ![2, 0]
  let w : EuclideanSpace ℝ (Fin prob.K) := WithLp.toLp 2 ![0, 3]
  have hcov : dd.IsCovering := by
    rw [dd.isCovering_iff]; refine ⟨fun _ ↦ ⟨0, Finset.mem_univ _⟩, fun s ↦ ?_⟩
    fin_cases s <;> [exact ⟨0, by simp [dd]⟩; exact ⟨1, by simp [dd]⟩]
  have hJu : prob.costFunctional u = 4 := by
    rw [prob.costFunctional_def]; simp only [prob, zero_mul, add_zero, sub_zero, inv_one,
      Matrix.weightedNorm_one]; rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_two]; simp [u]; norm_num
  have hJw : prob.costFunctional w = 9 := by
    rw [prob.costFunctional_def]; simp only [prob, zero_mul, add_zero, sub_zero, inv_one,
      Matrix.weightedNorm_one]; rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_two]; simp [w]; norm_num
  have hlocW : rawLocalCost prob dd rfl rfl obsIdx 0 0 w = 0 := by
    rw [rawLocalCost_def, weightedLocalNormSq_eq_double_sum _ Matrix.PosDef.one,
      show spaceIdxCast dd rfl 0 = {0} by ext s; rw [mem_spaceIdxCast_iff]; simp [dd]]
    simp [prob, w]
  have hlocU : rawLocalCost prob dd rfl rfl obsIdx 0 0 u = 4 := by
    rw [rawLocalCost_def, weightedLocalNormSq_eq_double_sum _ Matrix.PosDef.one,
      show spaceIdxCast dd rfl 0 = {0} by ext s; rw [mem_spaceIdxCast_iff]; simp [dd]]
    simp [prob, u]; norm_num
  exact ⟨prob, dd, rfl, rfl, obsIdx, u, w, 0, 0, by decide, by decide, by decide, by decide,
    hcov, Matrix.PosDef.one, fun _ ↦ Matrix.PosDef.one, by norm_num [prob],
    by rw [hJu, hJw]; norm_num, by rw [hlocW, hlocU]; norm_num⟩

/-- Non-degenerate overlapping space-time witness (`K = 3, M = 2, Q = 2, P = 2`) with overlapping
temporal and spatial indices, verifying covering multiplicities, vector reconstruction, exact
weighted decomposition, zero overlap penalty on compatible states, and global minimality. -/
theorem exists_decomposition_nondegenerate_witness :
    ∃ (prob : VarAssimilationProb) (dd : DiscreteSpaceTimeDecomp)
      (hK : dd.K = prob.K) (hM : dd.M = prob.M)
      (obsIdx : Fin dd.P → Finset (Fin prob.nobs))
      (uDA : EuclideanSpace ℝ (Fin prob.K)) (k₀ : Fin dd.M) (s₁ : Fin dd.K),
      dd.IsCovering ∧ dd.discTimeMult k₀ = 2 ∧ dd.discSpaceMult s₁ = 2 ∧
      prob.B.PosDef ∧ (∀ k, (prob.R k).PosDef) ∧
      (∑ i : Fin dd.P, dd.discSpaceExtend i (dd.discSpaceRO i (castSpaceVec hK.symm uDA))) =
        castSpaceVec hK.symm uDA ∧
      (∑ j : Fin dd.Q, ∑ i : Fin dd.P, weightedLocalCost prob dd hK hM obsIdx j i uDA) =
        prob.costFunctional uDA ∧
      (∀ j i, overlapPenalty prob dd hK j i uDA (fun _ _ ↦ uDA) = 0) ∧
      IsGlobalMinimizer prob.costFunctional uDA := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 4, 2]
  have hB : B.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let Rmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
  have hRmat : Rmat.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let uDA : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 3]
  let prob : VarAssimilationProb :=
    { M := 2, K := 3, nobs := 2, t0 := 0, dt := 1, lam := 1, u0b := uDA, B := B, R := fun _ ↦ Rmat
      H := fun _ x ↦ WithLp.toLp 2 ![x 0, x 2], rollout := fun u k ↦ ((1 / ((k : ℝ) + 1))) • u
      v := fun k ↦ WithLp.toLp 2 ![((1 / ((k : ℝ) + 1))) * uDA 0,
        ((1 / ((k : ℝ) + 1))) * uDA 2] }
  let dd : DiscreteSpaceTimeDecomp :=
    { Q := 2, P := 2, M := 2, K := 3
      timeIdx := fun j ↦ if j = 0 then {0} else {0, 1}
      spaceIdx := fun i ↦ if i = 0 then {0, 1} else {1, 2} }
  let obsIdx : Fin dd.P → Finset (Fin prob.nobs) := fun i ↦ if i = 0 then {0} else {1}
  have hcov : dd.IsCovering := by
    rw [dd.isCovering_iff]; refine ⟨fun k ↦ ?_, fun s ↦ ?_⟩
    · fin_cases k <;> [exact ⟨0, by simp [dd]⟩; exact ⟨1, by simp [dd]⟩]
    · fin_cases s <;> [exact ⟨0, by simp [dd]⟩; exact ⟨0, by simp [dd]⟩; exact ⟨1, by simp [dd]⟩]
  have htMult : dd.discTimeMult 0 = 2 := by
    rw [dd.discTimeMult_def, show Finset.univ.filter (fun j : Fin dd.Q ↦
      (0 : Fin dd.M) ∈ dd.timeIdx j) = Finset.univ by ext j; fin_cases j <;> simp [dd]]; decide
  have hsMult : dd.discSpaceMult 1 = 2 := by
    rw [dd.discSpaceMult_def, show Finset.univ.filter (fun i : Fin dd.P ↦
      (1 : Fin dd.K) ∈ dd.spaceIdx i) = Finset.univ by ext i; fin_cases i <;> simp [dd]]; decide
  have hBdiag : ∀ r s : Fin prob.K, r ≠ s → prob.B⁻¹ r s = 0 := fun r s hrs ↦ by
    change B⁻¹ r s = 0; simp only [B, Matrix.inv_diagonal]; exact Matrix.diagonal_apply_ne _ hrs
  have hODisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (obsIdx i₁) (obsIdx i₂) := fun i₁ i₂ hi ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all [obsIdx]
  have hRSep : ∀ k : Fin prob.M, ∀ r s : Fin prob.nobs, (prob.R k)⁻¹ r s ≠ 0 →
      ∃ i : Fin dd.P, r ∈ obsIdx i ∧ s ∈ obsIdx i := by
    intro k r s hrs; by_cases h : r = s
    · subst h; fin_cases r <;> [exact ⟨0, by simp [obsIdx]⟩; exact ⟨1, by simp [obsIdx]⟩]
    · refine absurd ?_ hrs
      change Rmat⁻¹ r s = 0; simp only [Rmat, Matrix.inv_diagonal]
      exact Matrix.diagonal_apply_ne _ h
  have huDA_cost0 : prob.costFunctional uDA = 0 := by
    rw [prob.costFunctional_def]
    have hdiff : ∀ k : Fin prob.M, prob.H k (prob.rollout uDA k) - prob.v k = 0 := fun k ↦ by
      ext i; fin_cases i <;> simp [prob]
    simp [prob]
  refine ⟨prob, dd, rfl, rfl, obsIdx, uDA, 0, 1, hcov, htMult, hsMult, hB, fun _ ↦ hRmat,
    dd.sum_discSpaceExtend_discSpaceRO_eq_of_isCovering hcov (castSpaceVec rfl uDA),
    sum_weightedLocalCost_eq_costFunctional_of_diagonal prob dd rfl rfl obsIdx (by decide) hcov
      hODisj hB hBdiag (fun _ ↦ hRmat) hRSep uDA,
    fun j i ↦ overlapPenalty_self prob dd rfl j i uDA,
    fun u ↦ by rw [huDA_cost0]; exact prob.costFunctional_nonneg (by norm_num [prob]) u⟩

end LocalMinimization

end Papers.arxiv_2205_06649

end
