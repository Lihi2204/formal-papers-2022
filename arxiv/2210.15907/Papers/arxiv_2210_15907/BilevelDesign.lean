module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Jessica Lazarus, Alexandre
   Bayen, Marco Pavone, "Credit-Based Congestion Pricing: Equilibrium Properties and Optimal
   Scheme Design", arXiv:2210.15907 (v1), https://arxiv.org/abs/2210.15907v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15907.BilevelContinuity

import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Algebra.Monoid

/-!
# Bi-Level CBCP Scheme Design, Dense Sampling, and San Mateo 101 Calibration

Formalization of Section 6, Section 7.1,
Section 7.3, and Appendix C.9 Corollary 1 of Jalota, Lazarus, Bayen, and Pavone
(`arXiv:2210.15907v1`) under
standard Lean axioms:

- Bi-level scheme design Program `(5a)-(5b)` (`IsBilevelOptimal`).
- Upper-level feasibility examples: interval box constraints (`intervalSchemeSet`, Example 1)
  and time-invariant static tolls (`timeInvariantSchemeSet` and
  the `(T + 1) → 2` homeomorphism `timeInvariantSchemeHomeomorph`, Example 2).
- Societal cost functions: group-weighted Pareto travel cost (`paretoSocietalCost`, Example 3),
  revenue maximization (`negTollRevenue`, Example 4), three-weight Pareto objective
  (`paretoWeightedObjective`, Section 7.3),
  and system total travel time (`totalTravelTime`, Corollary 1).
- Corollary 1: continuity of aggregate edge-flow societal cost
  functions in `(τ, B)` (`continuousOn_comp_uniqueEquilibriumEdgeFlow`,
  `continuousOn_comp_uniqueEquilibriumEdgeFlow_open`,
  `continuousOn_totalTravelTime_of_uniqueEquilibriumEdgeFlow`).
- Dense sampling grids (`denseSamplingGrid`, `timeInvariantDenseSamplingGrid`), grid cardinality
  bounds (`card_denseSamplingGrid_le`, `card_timeInvariantDenseSamplingGrid_le`), and uniform
  `ε`-approximation guarantee (`denseSampling_approx_optimal`).
- Piecewise-linear BPR travel-time calibration (`piecewiseLinearBPR`, Section 7.1) and a
  multi-group San Mateo 101 BPR intended-domain witness (`sanMateo_intendedDomain_witness`).

## Main declarations

- `Papers.arxiv_2210_15907.IsBilevelOptimal`,
  `Papers.arxiv_2210_15907.intervalSchemeSet`,
  `Papers.arxiv_2210_15907.timeInvariantSchemeSet`,
  `Papers.arxiv_2210_15907.timeInvariantSchemeHomeomorph`.
- `Papers.arxiv_2210_15907.paretoSocietalCost`,
  `Papers.arxiv_2210_15907.negTollRevenue`,
  `Papers.arxiv_2210_15907.paretoWeightedObjective`,
  `Papers.arxiv_2210_15907.totalTravelTime`.
- `Papers.arxiv_2210_15907.continuousOn_comp_uniqueEquilibriumEdgeFlow`,
  `Papers.arxiv_2210_15907.continuousOn_comp_uniqueEquilibriumEdgeFlow_open`,
  `Papers.arxiv_2210_15907.continuousOn_totalTravelTime_of_uniqueEquilibriumEdgeFlow`.
- `Papers.arxiv_2210_15907.denseSamplingGrid`,
  `Papers.arxiv_2210_15907.card_denseSamplingGrid_le`,
  `Papers.arxiv_2210_15907.timeInvariantDenseSamplingGrid`,
  `Papers.arxiv_2210_15907.card_timeInvariantDenseSamplingGrid_le`,
  `Papers.arxiv_2210_15907.denseSampling_approx_optimal`.
- `Papers.arxiv_2210_15907.piecewiseLinearBPR`,
  `Papers.arxiv_2210_15907.sanMateo_piecewiseLinearBPR_regular`,
  `Papers.arxiv_2210_15907.sanMateo_intendedDomain_witness`.

## Source correspondence

Corresponds to `Jalota.ea.Arxiv_Oct27_2022.tex` (`\arxivtrue`):

- Section 6.1 (Program `(5a)-(5b)`): `IsBilevelOptimal`.
- Examples 1–4: `intervalSchemeSet`,
  `timeInvariantSchemeSet`, `timeInvariantSchemeHomeomorph`, `paretoSocietalCost`,
  `negTollRevenue`.
- Section 6.2 and Corollary 1 (Appendix C.9): `denseSamplingGrid`, `card_denseSamplingGrid_le`,
  `timeInvariantDenseSamplingGrid`, `card_timeInvariantDenseSamplingGrid_le`,
  `denseSampling_approx_optimal`, `totalTravelTime`, `continuousOn_comp_uniqueEquilibriumEdgeFlow`,
  `continuousOn_comp_uniqueEquilibriumEdgeFlow_open`,
  `continuousOn_totalTravelTime_of_uniqueEquilibriumEdgeFlow`.
- Section 7.1 and Section 7.3:
  `piecewiseLinearBPR`, `sanMateo_piecewiseLinearBPR_regular`, `paretoWeightedObjective`,
  `sanMateo_intendedDomain_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_15907

open Filter Set Topology

/-! ### Bi-Level Optimization Framework and Upper-Level Feasibility Sets -/

section BilevelFramework

/-- Optimality of `(pStar, yStar)` for the bi-level program `(5a)-(5b)` minimizing `f` over
`FU`. -/
def IsBilevelOptimal (GE GI : Type*) [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (f : CBCPParams T → Flow GE GI T → ℝ)
    (FU : Set (CBCPParams T)) (pStar : CBCPParams T) (yStar : Flow GE GI T) : Prop :=
  pStar ∈ FU ∧ yStar ∈ equilibriumSet GE GI v l pStar ∧
    ∀ p ∈ FU, ∀ y ∈ equilibriumSet GE GI v l p, f pStar yStar ≤ f p y

/-- Definitional equality for `IsBilevelOptimal`. -/
theorem isBilevelOptimal_def (GE GI : Type*) [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (f : CBCPParams T → Flow GE GI T → ℝ)
    (FU : Set (CBCPParams T)) (pStar : CBCPParams T) (yStar : Flow GE GI T) :
    IsBilevelOptimal GE GI v l f FU pStar yStar =
      (pStar ∈ FU ∧ yStar ∈ equilibriumSet GE GI v l pStar ∧
        ∀ p ∈ FU, ∀ y ∈ equilibriumSet GE GI v l p, f pStar yStar ≤ f p y) := by rfl

/-- Logical equivalence unfolding `IsBilevelOptimal`. -/
@[grind =]
theorem isBilevelOptimal_iff {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} {l : Fin 2 → ℝ → ℝ} {f : CBCPParams T → Flow GE GI T → ℝ}
    {FU : Set (CBCPParams T)} {pStar : CBCPParams T} {yStar : Flow GE GI T} :
    IsBilevelOptimal GE GI v l f FU pStar yStar ↔
      pStar ∈ FU ∧ yStar ∈ equilibriumSet GE GI v l pStar ∧
        ∀ p ∈ FU, ∀ y ∈ equilibriumSet GE GI v l p, f pStar yStar ≤ f p y := by exact Iff.rfl

/-- Box-constrained upper-level feasibility set of CBCP schemes (Example 1). -/
def intervalSchemeSet (T : ℕ) (τLo τHi BLo BHi : ℝ) : Set (CBCPParams T) :=
  {p | (∀ t, p.1 t ∈ Set.Icc τLo τHi) ∧ p.2 ∈ Set.Icc BLo BHi}

/-- Definitional equality for `intervalSchemeSet`. -/
theorem intervalSchemeSet_def (T : ℕ) (τLo τHi BLo BHi : ℝ) :
    intervalSchemeSet T τLo τHi BLo BHi =
      {p | (∀ t, p.1 t ∈ Set.Icc τLo τHi) ∧ p.2 ∈ Set.Icc BLo BHi} := by rfl

/-- Membership characterization for `intervalSchemeSet`. -/
@[grind =]
theorem mem_intervalSchemeSet_iff {T : ℕ} {τLo τHi BLo BHi : ℝ} {p : CBCPParams T} :
    p ∈ intervalSchemeSet T τLo τHi BLo BHi ↔
      (∀ t, p.1 t ∈ Set.Icc τLo τHi) ∧ p.2 ∈ Set.Icc BLo BHi := by exact Iff.rfl

/-- `intervalSchemeSet T τLo τHi BLo BHi` is compact in `CBCPParams T`. -/
theorem isCompact_intervalSchemeSet (T : ℕ) (τLo τHi BLo BHi : ℝ) :
    IsCompact (intervalSchemeSet T τLo τHi BLo BHi) := by
  rw [show intervalSchemeSet T τLo τHi BLo BHi =
    (Set.pi Set.univ fun _ : Fin T ↦ Set.Icc τLo τHi) ×ˢ Set.Icc BLo BHi from by
      ext p; simp only [mem_intervalSchemeSet_iff, Set.mem_prod, Set.mem_pi, Set.mem_univ,
        forall_true_left]]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc

/-- `intervalSchemeSet T τLo τHi BLo BHi` is nonempty whenever `τLo ≤ τHi` and `BLo ≤ BHi`. -/
theorem nonempty_intervalSchemeSet {T : ℕ} {τLo τHi BLo BHi : ℝ} (hτ : τLo ≤ τHi)
    (hB : BLo ≤ BHi) : (intervalSchemeSet T τLo τHi BLo BHi).Nonempty :=
  ⟨(fun _ ↦ τLo, BLo), fun _ ↦ left_mem_Icc.mpr hτ, left_mem_Icc.mpr hB⟩

/-- An interval box with `0 < τLo` and `0 ≤ BLo` lies inside `positiveCBCPSet T`. -/
theorem intervalSchemeSet_subset_positiveCBCPSet {T : ℕ} {τLo τHi BLo BHi : ℝ}
    (hτ : 0 < τLo) (hB : 0 ≤ BLo) : intervalSchemeSet T τLo τHi BLo BHi ⊆ positiveCBCPSet T :=
  fun _ hp ↦ mem_positiveCBCPSet_iff.mpr ⟨fun t ↦ hτ.trans_le (hp.1 t).1, hB.trans hp.2.1⟩

/-- Time-invariant toll subset of `intervalSchemeSet` with constant tolls across all periods
(Example 2). -/
def timeInvariantSchemeSet (T : ℕ) (τLo τHi BLo BHi : ℝ) : Set (CBCPParams T) :=
  {p ∈ intervalSchemeSet T τLo τHi BLo BHi | ∀ t₁ t₂ : Fin T, p.1 t₁ = p.1 t₂}

/-- Definitional equality for `timeInvariantSchemeSet`. -/
theorem timeInvariantSchemeSet_def (T : ℕ) (τLo τHi BLo BHi : ℝ) :
    timeInvariantSchemeSet T τLo τHi BLo BHi =
      {p ∈ intervalSchemeSet T τLo τHi BLo BHi | ∀ t₁ t₂ : Fin T, p.1 t₁ = p.1 t₂} := by rfl

/-- Membership characterization for `timeInvariantSchemeSet`. -/
@[grind =]
theorem mem_timeInvariantSchemeSet_iff {T : ℕ} {τLo τHi BLo BHi : ℝ} {p : CBCPParams T} :
    p ∈ timeInvariantSchemeSet T τLo τHi BLo BHi ↔
      p ∈ intervalSchemeSet T τLo τHi BLo BHi ∧ ∀ t₁ t₂ : Fin T, p.1 t₁ = p.1 t₂ := by exact Iff.rfl

/-- Inclusion of `timeInvariantSchemeSet` into `intervalSchemeSet`. -/
theorem timeInvariantSchemeSet_subset (T : ℕ) (τLo τHi BLo BHi : ℝ) :
    timeInvariantSchemeSet T τLo τHi BLo BHi ⊆ intervalSchemeSet T τLo τHi BLo BHi := fun _ h ↦ h.1

/-- `timeInvariantSchemeSet T τLo τHi BLo BHi` is compact in `CBCPParams T`. -/
theorem isCompact_timeInvariantSchemeSet (T : ℕ) (τLo τHi BLo BHi : ℝ) :
    IsCompact (timeInvariantSchemeSet T τLo τHi BLo BHi) := by
  rw [show timeInvariantSchemeSet T τLo τHi BLo BHi = intervalSchemeSet T τLo τHi BLo BHi ∩
      ⋂ (t₁ : Fin T) (t₂ : Fin T), {p : CBCPParams T | p.1 t₁ = p.1 t₂} from by
    ext p; simp [mem_timeInvariantSchemeSet_iff]]
  exact (isCompact_intervalSchemeSet T τLo τHi BLo BHi).inter_right
    (isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦ isClosed_eq
      ((continuous_apply t₁).comp continuous_fst) ((continuous_apply t₂).comp continuous_fst))

/-- `timeInvariantSchemeSet T τLo τHi BLo BHi` is nonempty whenever `τLo ≤ τHi` and `BLo ≤ BHi`. -/
theorem nonempty_timeInvariantSchemeSet {T : ℕ} {τLo τHi BLo BHi : ℝ} (hτ : τLo ≤ τHi)
    (hB : BLo ≤ BHi) : (timeInvariantSchemeSet T τLo τHi BLo BHi).Nonempty :=
  ⟨(fun _ ↦ τLo, BLo), ⟨fun _ ↦ left_mem_Icc.mpr hτ, left_mem_Icc.mpr hB⟩, fun _ _ ↦ rfl⟩

/-- Homeomorphism witnessing the `(T + 1) → 2`-dimensional reduction from
`Set.Icc τLo τHi ×ˢ Set.Icc BLo BHi` to `timeInvariantSchemeSet T τLo τHi BLo BHi` for `0 < T`. -/
def timeInvariantSchemeHomeomorph (T : ℕ) (hT : 0 < T) (τLo τHi BLo BHi : ℝ) :
    ↥(Set.Icc τLo τHi ×ˢ Set.Icc BLo BHi) ≃ₜ ↥(timeInvariantSchemeSet T τLo τHi BLo BHi) where
  toFun q := ⟨(fun _ ↦ q.1.1, q.1.2), ⟨fun _ ↦ q.2.1, q.2.2⟩, fun _ _ ↦ rfl⟩
  invFun p := ⟨(p.1.1 ⟨0, hT⟩, p.1.2), ⟨p.2.1.1 ⟨0, hT⟩, p.2.1.2⟩⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv p := Subtype.ext (Prod.ext (funext fun t ↦ p.2.2 ⟨0, hT⟩ t) rfl)
  continuous_toFun := (((continuous_pi fun _ ↦ continuous_fst).prodMk continuous_snd).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := (((continuous_apply (⟨0, hT⟩ : Fin T)).comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- Forward evaluation of `timeInvariantSchemeHomeomorph`. -/
@[simp]
theorem timeInvariantSchemeHomeomorph_apply (T : ℕ) (hT : 0 < T) (τLo τHi BLo BHi : ℝ)
    (q : ↥(Set.Icc τLo τHi ×ˢ Set.Icc BLo BHi)) :
    (timeInvariantSchemeHomeomorph T hT τLo τHi BLo BHi q : CBCPParams T) =
      (fun _ ↦ q.1.1, q.1.2) := by rfl

/-- Inverse evaluation of `timeInvariantSchemeHomeomorph`. -/
@[simp]
theorem timeInvariantSchemeHomeomorph_symm_apply (T : ℕ) (hT : 0 < T) (τLo τHi BLo BHi : ℝ)
    (p : ↥(timeInvariantSchemeSet T τLo τHi BLo BHi)) :
    ((timeInvariantSchemeHomeomorph T hT τLo τHi BLo BHi).symm p : ℝ × ℝ) =
      (p.1.1 ⟨0, hT⟩, p.1.2) := by rfl

end BilevelFramework

/-! ### Societal Cost Functions and Corollary 1 -/

section SocietalObjectives

/-- Pareto-weighted societal travel cost under group welfare weights `lam : GE ⊕ GI → ℝ`
(Example 3). -/
def paretoSocietalCost {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (lam : GE ⊕ GI → ℝ)
    (p : CBCPParams T) (y : Flow GE GI T) : ℝ :=
  (∑ g : GE, lam (.inl g) * eligibleCost v l (edgeFlow y) g (GameTheory.blockSlice y (.inl g))) +
    ∑ g : GI, lam (.inr g) *
      ineligibleCost v l p.1 (edgeFlow y) g (GameTheory.blockSlice y (.inr g))

/-- Definitional equality for `paretoSocietalCost`. -/
theorem paretoSocietalCost_def {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (lam : GE ⊕ GI → ℝ)
    (p : CBCPParams T) (y : Flow GE GI T) : paretoSocietalCost v l lam p y =
    (∑ g : GE, lam (.inl g) * eligibleCost v l (edgeFlow y) g (GameTheory.blockSlice y (.inl g))) +
      ∑ g : GI, lam (.inr g) *
        ineligibleCost v l p.1 (edgeFlow y) g (GameTheory.blockSlice y (.inr g)) := by rfl

/-- Expansion of `paretoSocietalCost` factoring out time-invariant eligible values of time. -/
theorem paretoSocietalCost_eq_of_timeInvariant {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv_time : ∀ (g : GE) (t₁ t₂ : Fin T), v t₁ (.inl g) = v t₂ (.inl g))
    (t₀ : Fin T) (l : Fin 2 → ℝ → ℝ) (lam : GE ⊕ GI → ℝ) (p : CBCPParams T) (y : Flow GE GI T) :
    paretoSocietalCost v l lam p y = (∑ g : GE, lam (.inl g) * v t₀ (.inl g) *
        ∑ t : Fin T, ∑ e : Fin 2, l e (edgeFlow y (e, t)) * y (.inl g, t, e)) +
      ∑ g : GI, lam (.inr g) * ∑ t : Fin T, ∑ e : Fin 2,
        ineligibleEdgeCost v l p.1 (edgeFlow y) g e t * y (.inr g, t, e) := by
  rw [paretoSocietalCost_def]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun g _ ↦ by
    simp only [ineligibleCost_def, GameTheory.blockSlice_apply])
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [eligibleCost_def, mul_assoc]; refine congrArg _ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [GameTheory.blockSlice_apply, hv_time g t t₀]; ring

/-- Joint continuity of `paretoSocietalCost` on `Set.univ ×ˢ {y | ∀ e t, 0 ≤ edgeFlow y (e, t)}`. -/
theorem continuousOn_paretoSocietalCost {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) {l : Fin 2 → ℝ → ℝ} (hl : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (lam : GE ⊕ GI → ℝ) :
    ContinuousOn (fun q : CBCPParams T × Flow GE GI T ↦ paretoSocietalCost v l lam q.1 q.2)
      (Set.univ ×ˢ {y : Flow GE GI T | ∀ e t, 0 ≤ edgeFlow y (e, t)}) := by
  let D : Set (CBCPParams T × Flow GE GI T) :=
    Set.univ ×ˢ {y : Flow GE GI T | ∀ e t, 0 ≤ edgeFlow y (e, t)}
  have hlat : ∀ (e : Fin 2) (t : Fin T), ContinuousOn
      (fun q : CBCPParams T × Flow GE GI T ↦ l e (edgeFlow q.2 (e, t))) D := fun e t ↦
    (hl e).comp (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) (e, t)).comp
      continuous_edgeFlow).comp continuous_snd).continuousOn fun _ hq ↦ hq.2 e t
  have hyc : ∀ (i : GE ⊕ GI) (t : Fin T) (e : Fin 2),
      ContinuousOn (fun q : CBCPParams T × Flow GE GI T ↦ q.2 (i, t, e)) D := fun i t e ↦
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) (i, t, e)).comp continuous_snd).continuousOn
  rw [show (fun q : CBCPParams T × Flow GE GI T ↦ paretoSocietalCost v l lam q.1 q.2) =
    fun q ↦ (∑ g : GE, lam (.inl g) * ∑ t : Fin T, ∑ e : Fin 2,
        v t (.inl g) * l e (edgeFlow q.2 (e, t)) * q.2 (.inl g, t, e)) +
      ∑ g : GI, lam (.inr g) * ∑ t : Fin T, ∑ e : Fin 2, (v t (.inr g) * l e (edgeFlow q.2 (e, t))
        + if e = 0 then q.1.1 t else 0) * q.2 (.inr g, t, e) from funext fun _ ↦ by
    simp only [paretoSocietalCost_def, eligibleCost_def, ineligibleCost_def,
      ineligibleEdgeCost_def, GameTheory.blockSlice_apply]]
  refine ContinuousOn.add (continuousOn_finsetSum Finset.univ fun g _ ↦ continuousOn_const.mul
    (continuousOn_finsetSum Finset.univ fun t _ ↦ continuousOn_finsetSum Finset.univ fun e _ ↦
      (continuousOn_const.mul (hlat e t)).mul (hyc (.inl g) t e)))
    (continuousOn_finsetSum Finset.univ fun g _ ↦ continuousOn_const.mul
      (continuousOn_finsetSum Finset.univ fun t _ ↦ continuousOn_finsetSum Finset.univ fun e _ ↦
        ((continuousOn_const.mul (hlat e t)).add ?_).mul (hyc (.inr g) t e)))
  by_cases he : e = 0
  · rw [show (fun q : CBCPParams T × Flow GE GI T ↦ if e = 0 then q.1.1 t else 0) =
      fun q ↦ q.1.1 t from funext fun _ ↦ by split_ifs; rfl]
    exact ((continuous_apply t).comp (continuous_fst.comp continuous_fst)).continuousOn
  · rw [show (fun q : CBCPParams T × Flow GE GI T ↦ if e = 0 then q.1.1 t else 0) =
      fun _ ↦ 0 from funext fun _ ↦ by split_ifs; rfl]; exact continuousOn_const

/-- Negative total toll revenue collected from ineligible users on the express lane
(Example 4). -/
def negTollRevenue {GE GI : Type*} [Fintype GI] {T : ℕ} (p : CBCPParams T) (y : Flow GE GI T) :
    ℝ := - ∑ t : Fin T, ∑ g : GI, p.1 t * y (.inr g, t, 0)

/-- Definitional equality for `negTollRevenue`. -/
theorem negTollRevenue_def {GE GI : Type*} [Fintype GI] {T : ℕ} (p : CBCPParams T)
    (y : Flow GE GI T) :
    negTollRevenue p y = - ∑ t : Fin T, ∑ g : GI, p.1 t * y (.inr g, t, 0) := by rfl

/-- Joint continuity of `negTollRevenue` on `CBCPParams T × Flow GE GI T`. -/
theorem continuous_negTollRevenue {GE GI : Type*} [Fintype GI] {T : ℕ} :
    Continuous (fun q : CBCPParams T × Flow GE GI T ↦ negTollRevenue (GE := GE) q.1 q.2) := by
  rw [show (fun q : CBCPParams T × Flow GE GI T ↦ negTollRevenue (GE := GE) q.1 q.2) =
    fun q ↦ - ∑ t : Fin T, ∑ g : GI, q.1.1 t * q.2 (.inr g, t, 0) from
      funext fun q ↦ negTollRevenue_def q.1 q.2]
  exact Continuous.neg (continuous_finsetSum Finset.univ fun t _ ↦
    continuous_finsetSum Finset.univ fun g _ ↦ ((continuous_apply t).comp
      (continuous_fst.comp continuous_fst)).mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ)
        ((Sum.inr g, t, 0) : (GE ⊕ GI) × Fin T × Fin 2)).comp continuous_snd))

/-- Three-weight Pareto societal objective `f_λ` from Section 7.3, combining eligible travel
costs, ineligible travel costs,
and negative toll revenue with weights `(lamE, lamI, lamR)`. -/
def paretoWeightedObjective {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (lamE lamI lamR : ℝ)
    (p : CBCPParams T) (y : Flow GE GI T) : ℝ :=
  lamE * (∑ g : GE, eligibleCost v l (edgeFlow y) g (GameTheory.blockSlice y (.inl g))) +
    lamI * (∑ g : GI, ineligibleCost v l p.1 (edgeFlow y) g (GameTheory.blockSlice y (.inr g))) +
    lamR * negTollRevenue p y

/-- Definitional equality for `paretoWeightedObjective`. -/
theorem paretoWeightedObjective_def {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (lamE lamI lamR : ℝ)
    (p : CBCPParams T) (y : Flow GE GI T) :
    paretoWeightedObjective v l lamE lamI lamR p y =
      lamE * (∑ g : GE, eligibleCost v l (edgeFlow y) g (GameTheory.blockSlice y (.inl g))) +
        lamI *
          (∑ g : GI, ineligibleCost v l p.1 (edgeFlow y) g (GameTheory.blockSlice y (.inr g))) +
        lamR * negTollRevenue p y := by rfl

/-- Joint continuity of `paretoWeightedObjective` on
`Set.univ ×ˢ {y | ∀ e t, 0 ≤ edgeFlow y (e, t)}`. -/
theorem continuousOn_paretoWeightedObjective {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) {l : Fin 2 → ℝ → ℝ} (hl : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (lamE lamI lamR : ℝ) :
    ContinuousOn
      (fun q : CBCPParams T × Flow GE GI T ↦
        paretoWeightedObjective v l lamE lamI lamR q.1 q.2)
      (Set.univ ×ˢ {y : Flow GE GI T | ∀ e t, 0 ≤ edgeFlow y (e, t)}) := by
  let lam : GE ⊕ GI → ℝ := Sum.elim (fun _ ↦ lamE) (fun _ ↦ lamI)
  have hrew : (fun q : CBCPParams T × Flow GE GI T ↦
      paretoWeightedObjective v l lamE lamI lamR q.1 q.2) =
      fun q ↦ paretoSocietalCost v l lam q.1 q.2 + lamR * negTollRevenue (GE := GE) q.1 q.2 := by
    ext q
    simp only [paretoWeightedObjective_def, paretoSocietalCost_def, lam, Sum.elim_inl,
      Sum.elim_inr, ← Finset.mul_sum]
  rw [hrew]
  exact (continuousOn_paretoSocietalCost v hl lam).add
    (continuousOn_const.mul (continuous_negTollRevenue (GE := GE)).continuousOn)

/-- System total travel time `∑ t, ∑ e, x (e, t) * l e (x (e, t))` on `EdgeFlow T`
(Corollary 1 example). -/
def totalTravelTime {T : ℕ} (l : Fin 2 → ℝ → ℝ) (x : EdgeFlow T) : ℝ :=
  ∑ t : Fin T, ∑ e : Fin 2, x (e, t) * l e (x (e, t))

/-- Definitional equality for `totalTravelTime`. -/
theorem totalTravelTime_def {T : ℕ} (l : Fin 2 → ℝ → ℝ) (x : EdgeFlow T) :
    totalTravelTime l x = ∑ t : Fin T, ∑ e : Fin 2, x (e, t) * l e (x (e, t)) := by rfl

/-- Continuity of `totalTravelTime l` on `{x : EdgeFlow T | ∀ e t, 0 ≤ x (e, t)}`. -/
theorem continuousOn_totalTravelTime {T : ℕ} {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, ContinuousOn (l e) (Set.Ici 0)) :
    ContinuousOn (totalTravelTime l) {x : EdgeFlow T | ∀ e t, 0 ≤ x (e, t)} := by
  rw [show totalTravelTime l = fun x : EdgeFlow T ↦
    ∑ t : Fin T, ∑ e : Fin 2, x (e, t) * l e (x (e, t)) from funext (totalTravelTime_def l)]
  refine continuousOn_finsetSum Finset.univ fun t _ ↦ continuousOn_finsetSum Finset.univ fun e _ ↦
    ?_
  have hx : Continuous (fun x : EdgeFlow T ↦ x (e, t)) := PiLp.continuous_apply 2 (fun _ ↦ ℝ) (e, t)
  exact hx.continuousOn.mul ((hl e).comp hx.continuousOn fun _ hxnn ↦ hxnn e t)

/-- Corollary 1: continuity of `f ∘ uniqueEquilibriumEdgeFlow` on
`S ⊆ positiveCBCPSet T`. -/
theorem continuousOn_comp_uniqueEquilibriumEdgeFlow {GE GI : Type*} [Fintype GE] [Fintype GI]
    {T : ℕ} {v : Fin T → GE ⊕ GI → ℝ} (hv_pos : ∀ t g, 0 < v t g)
    (hv_time : ∀ (g : GE) (t₁ t₂ : Fin T), v t₁ (.inl g) = v t₂ (.inl g)) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (hl_strict : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {f : EdgeFlow T → ℝ}
    (hf : ContinuousOn f {x : EdgeFlow T | ∀ e t, 0 ≤ x (e, t)}) {S : Set (CBCPParams T)}
    (hS : S ⊆ positiveCBCPSet T) :
    ContinuousOn (fun p : CBCPParams T ↦ f (uniqueEquilibriumEdgeFlow GE GI v l p.1 p.2)) S :=
  hf.comp (continuousOn_uniqueEquilibriumEdgeFlow hv_pos hv_time hl_cont hl_strict hS)
    fun _ hp ↦ uniqueEquilibriumEdgeFlow_nonneg hv_pos hl_cont hl_strict (hS hp)

/-- Subset version of Corollary 1 over any `U ⊆ FU` with
`FU ⊆ positiveCBCPSet T`. -/
theorem continuousOn_comp_uniqueEquilibriumEdgeFlow_open {GE GI : Type*} [Fintype GE] [Fintype GI]
    {T : ℕ} {v : Fin T → GE ⊕ GI → ℝ} (hv_pos : ∀ t g, 0 < v t g)
    (hv_time : ∀ (g : GE) (t₁ t₂ : Fin T), v t₁ (.inl g) = v t₂ (.inl g)) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (hl_strict : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {f : EdgeFlow T → ℝ}
    (hf : ContinuousOn f {x : EdgeFlow T | ∀ e t, 0 ≤ x (e, t)})
    {FU U : Set (CBCPParams T)} (hFU : FU ⊆ positiveCBCPSet T) (hU_sub : U ⊆ FU) :
    ContinuousOn (fun p : CBCPParams T ↦ f (uniqueEquilibriumEdgeFlow GE GI v l p.1 p.2)) U :=
  continuousOn_comp_uniqueEquilibriumEdgeFlow hv_pos hv_time hl_cont hl_strict hf
    (hU_sub.trans hFU)

/-- Continuity of equilibrium total travel time on `S ⊆ positiveCBCPSet T`. -/
theorem continuousOn_totalTravelTime_of_uniqueEquilibriumEdgeFlow {GE GI : Type*} [Fintype GE]
    [Fintype GI] {T : ℕ} {v : Fin T → GE ⊕ GI → ℝ} (hv_pos : ∀ t g, 0 < v t g)
    (hv_time : ∀ (g : GE) (t₁ t₂ : Fin T), v t₁ (.inl g) = v t₂ (.inl g)) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (hl_strict : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {S : Set (CBCPParams T)}
    (hS : S ⊆ positiveCBCPSet T) : ContinuousOn (fun p : CBCPParams T ↦
      totalTravelTime l (uniqueEquilibriumEdgeFlow GE GI v l p.1 p.2)) S :=
  continuousOn_comp_uniqueEquilibriumEdgeFlow hv_pos hv_time hl_cont hl_strict
    (continuousOn_totalTravelTime hl_cont) hS

end SocietalObjectives

/-! ### Dense Sampling Grids, Cardinality Bounds, and Approximation Guarantee -/

section DenseSampling

/-- Discretized grid `C_s` of CBCP schemes inside `intervalSchemeSet T τLo τHi BLo BHi`. -/
noncomputable def denseSamplingGrid (T : ℕ) (τLo τHi BLo BHi s : ℝ) : Finset (CBCPParams T) :=
  @Finset.image _ (CBCPParams T) (Classical.decEq _)
    (fun km : (Fin T → ℕ) × ℕ ↦ (fun t ↦ τLo + (km.1 t : ℝ) * s, BLo + (km.2 : ℝ) * s))
    ((Fintype.piFinset fun _ : Fin T ↦ Finset.range (Nat.floor ((τHi - τLo) / s) + 1)) ×ˢ
      Finset.range (Nat.floor ((BHi - BLo) / s) + 1))

/-- Definitional equality for `denseSamplingGrid`. -/
theorem denseSamplingGrid_def (T : ℕ) (τLo τHi BLo BHi s : ℝ) :
    denseSamplingGrid T τLo τHi BLo BHi s = @Finset.image _ (CBCPParams T) (Classical.decEq _)
      (fun km : (Fin T → ℕ) × ℕ ↦ (fun t ↦ τLo + (km.1 t : ℝ) * s, BLo + (km.2 : ℝ) * s))
      ((Fintype.piFinset fun _ : Fin T ↦ Finset.range (Nat.floor ((τHi - τLo) / s) + 1)) ×ˢ
        Finset.range (Nat.floor ((BHi - BLo) / s) + 1)) := by rfl

/-- `denseSamplingGrid T τLo τHi BLo BHi s` is nonempty for all parameters. -/
theorem nonempty_denseSamplingGrid (T : ℕ) (τLo τHi BLo BHi s : ℝ) :
    (denseSamplingGrid T τLo τHi BLo BHi s).Nonempty := by
  refine ⟨(fun _ ↦ τLo, BLo), ?_⟩
  rw [denseSamplingGrid_def, @Finset.mem_image _ _ (Classical.decEq _)]
  exact ⟨(fun _ ↦ 0, 0), Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦
    Finset.mem_range.mpr (Nat.zero_lt_succ _), Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩,
    by ext <;> simp⟩

/-- Cardinality upper bound for `denseSamplingGrid` scaling as
`O(((τHi - τLo)/s)^T * (BHi - BLo)/s)` (Section 6.2 and Appendix C). -/
theorem card_denseSamplingGrid_le (T : ℕ) (τLo τHi BLo BHi s : ℝ) :
    (denseSamplingGrid T τLo τHi BLo BHi s).card ≤
      (Nat.floor ((τHi - τLo) / s) + 1) ^ T * (Nat.floor ((BHi - BLo) / s) + 1) := by
  rw [denseSamplingGrid_def]
  refine (@Finset.card_image_le _ _ _ _ (Classical.decEq _)).trans ?_
  rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin,
    Finset.card_range, Finset.card_range]

/-- Every scheme in `denseSamplingGrid` lies in `intervalSchemeSet` when `τLo ≤ τHi`, `BLo ≤ BHi`,
and `0 < s`. -/
theorem denseSamplingGrid_subset_intervalSchemeSet {T : ℕ} {τLo τHi BLo BHi s : ℝ}
    (hτ : τLo ≤ τHi) (hB : BLo ≤ BHi) (hs : 0 < s) :
    ∀ q ∈ denseSamplingGrid T τLo τHi BLo BHi s, q ∈ intervalSchemeSet T τLo τHi BLo BHi := by
  intro q hq; rw [denseSamplingGrid_def, @Finset.mem_image _ _ (Classical.decEq _)] at hq
  obtain ⟨⟨k, m⟩, hkm, rfl⟩ := hq; obtain ⟨hk, hm⟩ := Finset.mem_product.mp hkm
  have hle : ∀ {n : ℕ} {lo hi : ℝ}, lo ≤ hi → n ≤ Nat.floor ((hi - lo) / s) →
      lo + (n : ℝ) * s ≤ hi := fun hlo hn ↦ by
    linarith [(le_div_iff₀ hs).mp
      ((Nat.cast_le.mpr hn).trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hlo) hs.le)))]
  exact ⟨fun t ↦ ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs.le),
    hle hτ (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hk t)))⟩,
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs.le),
    hle hB (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))⟩

/-- Two-dimensional dense sampling grid for static time-invariant tolls inside
`timeInvariantSchemeSet T τLo τHi BLo BHi`. -/
noncomputable def timeInvariantDenseSamplingGrid (T : ℕ) (τLo τHi BLo BHi s : ℝ) :
    Finset (CBCPParams T) :=
  @Finset.image _ (CBCPParams T) (Classical.decEq _)
    (fun km : ℕ × ℕ ↦ (fun _ : Fin T ↦ τLo + (km.1 : ℝ) * s, BLo + (km.2 : ℝ) * s))
    (Finset.range (Nat.floor ((τHi - τLo) / s) + 1) ×ˢ
      Finset.range (Nat.floor ((BHi - BLo) / s) + 1))

/-- Definitional equality for `timeInvariantDenseSamplingGrid`. -/
theorem timeInvariantDenseSamplingGrid_def (T : ℕ) (τLo τHi BLo BHi s : ℝ) :
    timeInvariantDenseSamplingGrid T τLo τHi BLo BHi s =
      @Finset.image _ (CBCPParams T) (Classical.decEq _)
        (fun km : ℕ × ℕ ↦ (fun _ : Fin T ↦ τLo + (km.1 : ℝ) * s, BLo + (km.2 : ℝ) * s))
        (Finset.range (Nat.floor ((τHi - τLo) / s) + 1) ×ˢ
          Finset.range (Nat.floor ((BHi - BLo) / s) + 1)) := by rfl

/-- `timeInvariantDenseSamplingGrid` has two-dimensional grid cardinality bound
`(⌊(τHi - τLo)/s⌋ + 1) * (⌊(BHi - BLo)/s⌋ + 1)` independent of `T`. -/
theorem card_timeInvariantDenseSamplingGrid_le (T : ℕ) (τLo τHi BLo BHi s : ℝ) :
    (timeInvariantDenseSamplingGrid T τLo τHi BLo BHi s).card ≤
      (Nat.floor ((τHi - τLo) / s) + 1) * (Nat.floor ((BHi - BLo) / s) + 1) := by
  rw [timeInvariantDenseSamplingGrid_def]
  refine (@Finset.card_image_le _ _ _ _ (Classical.decEq _)).trans ?_
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- Every point in `timeInvariantDenseSamplingGrid` lies in `timeInvariantSchemeSet`. -/
theorem timeInvariantDenseSamplingGrid_subset_timeInvariantSchemeSet {T : ℕ}
    {τLo τHi BLo BHi s : ℝ} (hτ : τLo ≤ τHi) (hB : BLo ≤ BHi) (hs : 0 < s) :
    ∀ q ∈ timeInvariantDenseSamplingGrid T τLo τHi BLo BHi s,
      q ∈ timeInvariantSchemeSet T τLo τHi BLo BHi := by
  intro q hq
  rw [timeInvariantDenseSamplingGrid_def, @Finset.mem_image _ _ (Classical.decEq _)] at hq
  obtain ⟨⟨k, m⟩, hkm, rfl⟩ := hq
  obtain ⟨hk, hm⟩ := Finset.mem_product.mp hkm
  have hle : ∀ {n : ℕ} {lo hi : ℝ}, lo ≤ hi → n ≤ Nat.floor ((hi - lo) / s) →
      lo + (n : ℝ) * s ≤ hi := fun hlo hn ↦ by
    linarith [(le_div_iff₀ hs).mp
      ((Nat.cast_le.mpr hn).trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hlo) hs.le)))]
  exact ⟨⟨fun _ ↦ ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs.le),
    hle hτ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩,
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs.le),
    hle hB (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))⟩, fun _ _ ↦ rfl⟩

/-- Every point in `intervalSchemeSet T τLo τHi BLo BHi` is within `dist < s` of a grid point. -/
theorem exists_mem_denseSamplingGrid_dist_lt {T : ℕ} {τLo τHi BLo BHi s : ℝ}
    (hs : 0 < s) {p : CBCPParams T} (hp : p ∈ intervalSchemeSet T τLo τHi BLo BHi) :
    ∃ q ∈ denseSamplingGrid T τLo τHi BLo BHi s, dist p q < s := by
  let k : Fin T → ℕ := fun t ↦ Nat.floor ((p.1 t - τLo) / s)
  let m : ℕ := Nat.floor ((p.2 - BLo) / s)
  have hbound : ∀ x lo : ℝ, lo ≤ x → dist x (lo + (Nat.floor ((x - lo) / s) : ℝ) * s) < s :=
    fun x lo hlo ↦ by
      have h1 := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hlo) hs.le))
      have h2 := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one ((x - lo) / s))
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  refine ⟨(fun t ↦ τLo + (k t : ℝ) * s, BLo + (m : ℝ) * s), ?_, by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff hs).mpr fun t ↦ hbound _ _ (hp.1 t).1, hbound _ _ hp.2.1⟩⟩
  rw [denseSamplingGrid_def, @Finset.mem_image _ _ (Classical.decEq _)]
  exact ⟨(k, m), Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun t ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right
      (hp.1 t).2 τLo) hs.le))), Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (sub_le_sub_right hp.2.2 BLo) hs.le)))⟩, rfl⟩

/-- **Dense sampling `ε`-approximation guarantee**: for any continuous edge-flow objective `g` on
`intervalSchemeSet T τLo τHi BLo BHi` (`0 < τLo ≤ τHi`, `0 ≤ BLo ≤ BHi`) and `ε > 0`, some
step size `s > 0` yields a grid-optimal scheme within `ε` of the global infimum. -/
theorem denseSampling_approx_optimal {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv_pos : ∀ t g, 0 < v t g)
    (hv_time : ∀ (g : GE) (t₁ t₂ : Fin T), v t₁ (.inl g) = v t₂ (.inl g)) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (hl_strict : ∀ e, StrictMonoOn (l e) (Set.Ici 0))
    {g : EdgeFlow T → ℝ} (hg : ContinuousOn g {x : EdgeFlow T | ∀ e t, 0 ≤ x (e, t)})
    {τLo τHi BLo BHi ε : ℝ} (hτLo : 0 < τLo) (hτ : τLo ≤ τHi) (hBLo : 0 ≤ BLo) (hB : BLo ≤ BHi)
    (hε : 0 < ε) : ∃ s > 0, ∃ qStar ∈ denseSamplingGrid T τLo τHi BLo BHi s,
      qStar ∈ intervalSchemeSet T τLo τHi BLo BHi ∧ (∀ q ∈ denseSamplingGrid T τLo τHi BLo BHi s,
        g (uniqueEquilibriumEdgeFlow GE GI v l qStar.1 qStar.2) ≤
          g (uniqueEquilibriumEdgeFlow GE GI v l q.1 q.2)) ∧
      ∀ p ∈ intervalSchemeSet T τLo τHi BLo BHi,
        g (uniqueEquilibriumEdgeFlow GE GI v l qStar.1 qStar.2) ≤
          g (uniqueEquilibriumEdgeFlow GE GI v l p.1 p.2) + ε := by
  let φ : CBCPParams T → ℝ := fun p ↦ g (uniqueEquilibriumEdgeFlow GE GI v l p.1 p.2)
  obtain ⟨s, hs, hs_close⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_intervalSchemeSet T τLo τHi BLo BHi).uniformContinuousOn_of_continuous
      (continuousOn_comp_uniqueEquilibriumEdgeFlow hv_pos hv_time hl_cont hl_strict hg
        (intervalSchemeSet_subset_positiveCBCPSet hτLo hBLo))) ε hε
  obtain ⟨qStar, hqStar_mem, hqStar_min⟩ := Finset.exists_min_image
    (denseSamplingGrid T τLo τHi BLo BHi s) φ (nonempty_denseSamplingGrid T τLo τHi BLo BHi s)
  refine ⟨s, hs, qStar, hqStar_mem, denseSamplingGrid_subset_intervalSchemeSet hτ hB hs qStar
    hqStar_mem, hqStar_min, fun p hp ↦ ?_⟩
  obtain ⟨q, hq_mem, hdist⟩ := exists_mem_denseSamplingGrid_dist_lt hs hp
  have hdiff : dist (φ q) (φ p) < ε := by
    rw [dist_comm]
    exact hs_close p hp q (denseSamplingGrid_subset_intervalSchemeSet hτ hB hs q hq_mem) hdist
  rw [Real.dist_eq] at hdiff; linarith [hqStar_min q hq_mem, le_abs_self (φ q - φ p)]

end DenseSampling

/-! ### Piecewise-Linear BPR Calibration and San Mateo 101 Witness -/

section CalibrationAndWitness

/-- Piecewise-linear approximation to the BPR travel-time function (Section 7.1): constant `l₀`
up to threshold `lam * κ` and slope `β` above
`lam * κ`. -/
noncomputable def piecewiseLinearBPR (l₀ lam κ β x : ℝ) : ℝ :=
  l₀ + if x ≤ lam * κ then 0 else β * (x - lam * κ)

/-- Definitional equality for `piecewiseLinearBPR`. -/
theorem piecewiseLinearBPR_def (l₀ lam κ β x : ℝ) :
    piecewiseLinearBPR l₀ lam κ β x =
      l₀ + if x ≤ lam * κ then 0 else β * (x - lam * κ) := by rfl

/-- When `0 ≤ β`, `piecewiseLinearBPR` equals `l₀ + max 0 (β * (x - lam * κ))`. -/
theorem piecewiseLinearBPR_eq_add_max {l₀ lam κ β : ℝ} (hβ : 0 ≤ β) (x : ℝ) :
    piecewiseLinearBPR l₀ lam κ β x = l₀ + max 0 (β * (x - lam * κ)) := by
  rw [piecewiseLinearBPR_def]
  congr 1
  split_ifs with hle
  · have hnonpos : β * (x - lam * κ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ (sub_nonpos.mpr hle)
    exact (max_eq_left hnonpos).symm
  · have hnonneg : 0 ≤ β * (x - lam * κ) :=
      mul_nonneg hβ (sub_nonneg.mpr (le_of_not_ge hle))
    exact (max_eq_right hnonneg).symm

/-- Continuity of `piecewiseLinearBPR l₀ lam κ β` when `0 ≤ β`. -/
theorem continuous_piecewiseLinearBPR {l₀ lam κ β : ℝ} (hβ : 0 ≤ β) :
    Continuous (piecewiseLinearBPR l₀ lam κ β) := by
  rw [show piecewiseLinearBPR l₀ lam κ β = fun x ↦ l₀ + max 0 (β * (x - lam * κ)) from
    funext (piecewiseLinearBPR_eq_add_max hβ)]
  fun_prop

/-- Weak monotonicity of `piecewiseLinearBPR l₀ lam κ β` when `0 ≤ β`. -/
theorem monotone_piecewiseLinearBPR {l₀ lam κ β : ℝ} (hβ : 0 ≤ β) :
    Monotone (piecewiseLinearBPR l₀ lam κ β) := by
  intro x y hxy
  rw [piecewiseLinearBPR_eq_add_max hβ, piecewiseLinearBPR_eq_add_max hβ]
  gcongr

/-- Global convexity of `piecewiseLinearBPR l₀ lam κ β` when `0 ≤ β`. -/
theorem convexOn_piecewiseLinearBPR {l₀ lam κ β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ Set.univ (piecewiseLinearBPR l₀ lam κ β) := by
  rw [show piecewiseLinearBPR l₀ lam κ β = fun x ↦ max 0 (β * (x - lam * κ)) + l₀ from
    funext fun x ↦ by rw [piecewiseLinearBPR_eq_add_max hβ, add_comm]]
  have haff : ConvexOn ℝ Set.univ (fun x : ℝ ↦ β * (x - lam * κ)) := by
    let L : ℝ →ₗ[ℝ] ℝ := β • LinearMap.id
    have hL : ConvexOn ℝ Set.univ (fun x : ℝ ↦ L x + (- (β * (lam * κ)))) :=
      (L.convexOn convex_univ).add_const _
    refine hL.congr fun x _ ↦ ?_
    simp [L]; ring
  exact ((convexOn_const 0 convex_univ).sup haff).add_const l₀

/-- Regularity verification for the San Mateo 101 calibrated piecewise-linear BPR latency model
(`l₀ = 19.4`, `lam = 0.786`, `κ₀ = 1650`, `κ₁ = 3 * 1650`, `β₀ = 0.1256`, `β₁ = β₀ / 3`). -/
theorem sanMateo_piecewiseLinearBPR_regular :
    let l : Fin 2 → ℝ → ℝ := fun e x ↦
      if e = 0 then piecewiseLinearBPR (97 / 5) (393 / 500) 1650 (157 / 1250) x
      else piecewiseLinearBPR (97 / 5) (393 / 500) (3 * 1650) ((157 / 1250) / 3) x
    (∀ e, ContinuousOn (l e) (Set.Ici 0)) ∧
      (∀ e, MonotoneOn (l e) (Set.Ici 0)) ∧
      (∀ e, ConvexOn ℝ (Set.Ici 0) (l e)) ∧
      (∀ e, ∀ x ∈ Set.Ici 0, 0 ≤ l e x) := by
  intro l
  have hreg : ∀ {κ β : ℝ}, 0 ≤ β →
      ContinuousOn (piecewiseLinearBPR (97 / 5) (393 / 500) κ β) (Set.Ici 0) ∧
      MonotoneOn (piecewiseLinearBPR (97 / 5) (393 / 500) κ β) (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) (piecewiseLinearBPR (97 / 5) (393 / 500) κ β) ∧
      ∀ x ∈ Set.Ici 0, 0 ≤ piecewiseLinearBPR (97 / 5) (393 / 500) κ β x := fun {κ β} hβ ↦
    ⟨(continuous_piecewiseLinearBPR hβ).continuousOn,
      (monotone_piecewiseLinearBPR hβ).monotoneOn (Set.Ici 0),
      (convexOn_piecewiseLinearBPR hβ).subset (Set.subset_univ _) (convex_Ici 0),
      fun x _ ↦ by
        rw [piecewiseLinearBPR_eq_add_max hβ]
        linarith [le_max_left (0 : ℝ) (β * (x - 393 / 500 * κ))]⟩
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩ <;> fin_cases e
  · simpa [l] using (hreg (by norm_num : (0 : ℝ) ≤ 157 / 1250)).1
  · simpa [l] using (hreg (by norm_num : (0 : ℝ) ≤ (157 / 1250) / 3)).1
  · simpa [l] using (hreg (by norm_num : (0 : ℝ) ≤ 157 / 1250)).2.1
  · simpa [l] using (hreg (by norm_num : (0 : ℝ) ≤ (157 / 1250) / 3)).2.1
  · simpa [l] using (hreg (by norm_num : (0 : ℝ) ≤ 157 / 1250)).2.2.1
  · simpa [l] using (hreg (by norm_num : (0 : ℝ) ≤ (157 / 1250) / 3)).2.2.1
  · simpa [l] using (hreg (by norm_num : (0 : ℝ) ≤ 157 / 1250)).2.2.2
  · simpa [l] using (hreg (by norm_num : (0 : ℝ) ≤ (157 / 1250) / 3)).2.2.2

/-- Intended-domain mixed-economy witness calibrated to the San Mateo 101 Express Lanes study:
`T = 5` periods, two eligible groups with positive time-invariant VoTs, two ineligible groups with
positive time-varying VoTs, BPR latencies (`ξ = 97 / 5`, `a = 1 / 5`, `κ₀ = 1650`,
`κ₁ = 3 * 1650`, `b = 6`), and box `S = intervalSchemeSet 5 1 20 0 90`. -/
theorem sanMateo_intendedDomain_witness :
    let v : Fin 5 → Fin 2 ⊕ Fin 2 → ℝ := fun t g ↦ match g with
      | .inl i => 1 + (i : ℝ) | .inr i => 3 + (i : ℝ) + (t : ℝ) / 10
    let l : Fin 2 → ℝ → ℝ := fun e x ↦ if e = 0 then bprLatency (97 / 5) (1 / 5) 1650 6 x
      else bprLatency (97 / 5) (1 / 5) (3 * 1650) 6 x
    let S : Set (CBCPParams 5) := intervalSchemeSet 5 1 20 0 90
    ((∀ e, StrictMonoOn (l e) (Set.Ici 0)) ∧ (∀ e, StrictConvexOn ℝ (Set.Ici 0) (l e))) ∧
      (S ⊆ positiveCBCPSet 5 ∧ S.Nonempty ∧ IsCompact S) ∧
      (∀ p ∈ S, ∃ y : Flow (Fin 2) (Fin 2) 5, IsCBCPEquilibrium v l p.1 p.2 y ∧
        IsMinOn (convexProgramObj v l p.1) (feasibleFlows (Fin 2) (Fin 2) p.1 p.2) y ∧
        edgeFlow y = uniqueEquilibriumEdgeFlow (Fin 2) (Fin 2) v l p.1 p.2) ∧
      ContinuousOn (fun p : CBCPParams 5 ↦
        uniqueEquilibriumEdgeFlow (Fin 2) (Fin 2) v l p.1 p.2) S ∧
      ContinuousOn (fun p : CBCPParams 5 ↦
        totalTravelTime l (uniqueEquilibriumEdgeFlow (Fin 2) (Fin 2) v l p.1 p.2)) S := by
  intro v l S
  have hv_pos : ∀ (t : Fin 5) (g : Fin 2 ⊕ Fin 2), 0 < v t g := fun t g ↦ by
    cases g <;> dsimp only [v] <;> positivity
  have hv_time : ∀ (g : Fin 2) (t₁ t₂ : Fin 5), v t₁ (.inl g) = v t₂ (.inl g) := fun _ _ _ ↦ rfl
  have hl_reg : ∀ e : Fin 2, ContinuousOn (l e) (Set.Ici 0) ∧
      StrictMonoOn (l e) (Set.Ici 0) ∧ StrictConvexOn ℝ (Set.Ici 0) (l e) := by
    have bpr : ∀ {κ : ℝ}, 0 < κ → ContinuousOn (bprLatency (97 / 5) (1 / 5) κ 6) (Set.Ici 0) ∧
        StrictMonoOn (bprLatency (97 / 5) (1 / 5) κ 6) (Set.Ici 0) ∧
        StrictConvexOn ℝ (Set.Ici 0) (bprLatency (97 / 5) (1 / 5) κ 6) := fun hκ ↦
      ⟨(differentiable_bprLatency _ _ _ _).continuous.continuousOn,
        strictMonoOn_bprLatency (by norm_num) (by norm_num) hκ (by decide),
        strictConvexOn_bprLatency (by norm_num) (by norm_num) hκ (by decide)⟩
    intro e; fin_cases e
    · rw [show l ⟨0, by decide⟩ = bprLatency (97 / 5) (1 / 5) 1650 6 from
        funext fun _ ↦ by simp [l]]; exact bpr (by norm_num)
    · rw [show l ⟨1, by decide⟩ = bprLatency (97 / 5) (1 / 5) (3 * 1650) 6 from
        funext fun _ ↦ by simp [l]]; exact bpr (by norm_num)
  have hS_sub : S ⊆ positiveCBCPSet 5 := intervalSchemeSet_subset_positiveCBCPSet zero_lt_one le_rfl
  refine ⟨⟨fun e ↦ (hl_reg e).2.1, fun e ↦ (hl_reg e).2.2⟩, ⟨hS_sub,
    nonempty_intervalSchemeSet (by norm_num) (by norm_num),
    isCompact_intervalSchemeSet 5 1 20 0 90⟩, fun p hp ↦ ?_,
    continuousOn_uniqueEquilibriumEdgeFlow hv_pos hv_time (fun e ↦ (hl_reg e).1)
      (fun e ↦ (hl_reg e).2.1) hS_sub, continuousOn_totalTravelTime_of_uniqueEquilibriumEdgeFlow
      hv_pos hv_time (fun e ↦ (hl_reg e).1) (fun e ↦ (hl_reg e).2.1) hS_sub⟩
  have hpPos := mem_positiveCBCPSet_iff.mp (hS_sub hp)
  obtain ⟨y, hy⟩ := exists_isCBCPEquilibrium (Fin 2) (Fin 2) v (fun e ↦ (hl_reg e).1)
    p.1 hpPos.2
  exact ⟨y, hy, ((isMinOn_convexProgramObj_iff_isCBCPEquilibrium hv_pos hv_time
    (fun e ↦ (hl_reg e).1) (fun e ↦ (hl_reg e).2.1.monotoneOn)).mpr hy).2,
    uniqueEquilibriumEdgeFlow_spec hv_pos (fun e ↦ (hl_reg e).2.1)
      (fun t ↦ (hpPos.1 t).le) hpPos.2 hy⟩

end CalibrationAndWitness

end Papers.arxiv_2210_15907
