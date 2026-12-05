module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kaan Kurbanzade, Julia Gaudio, "Joint
   Facility and Demand Location Problem", arXiv:2211.12587, https://arxiv.org/abs/2211.12587.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12587.RegionalConstraints

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.Network.Rounding

/-!
# Regional Demand Integrality, Figure 1 Witness, and Dyadic Grid Partitions

Lean 4 formalization of integer rounding for regional demand flows, the concrete Figure 1
five-region instance (`d = 25`), and Section 4 dyadic `2 ^ (2 * g)` square grid partitions with
70% population-proportional lower bounds from Ali Kaan Kurbanzade and Julia Gaudio, *Joint
Facility and Demand Location Problem* (`arXiv:2211.12587`, 2022-11-22).

## Main declarations

- `Papers.arxiv_2211_12587.exists_binary_regional_demand_iff_exists_real`:
  integrality of fractional regional demand vectors via `TauCeti.Flow.exists_integerRounding`.
- `Papers.arxiv_2211_12587.fig1Region`, `Papers.arxiv_2211_12587.fig1Flow`,
  `Papers.arxiv_2211_12587.fig1Flow_val`,
  `Papers.arxiv_2211_12587.fig1Flow_source_saturated`,
  `Papers.arxiv_2211_12587.fig1Flow_satisfiesRegionalBounds`,
  `Papers.arxiv_2211_12587.fig1_infeasible_flow_fourteen`,
  `Papers.arxiv_2211_12587.fig1_infeasible_demand_fourteen`:
  concrete five-region witness on 30 demand sites with `d = 25` and infeasibility witness when
  `∑ q, lb q > d`.
- `Papers.arxiv_2211_12587.gridAxisCoord`, `Papers.arxiv_2211_12587.gridCell`,
  `Papers.arxiv_2211_12587.gridCellBox`, `Papers.arxiv_2211_12587.gridRegionFinset`,
  `Papers.arxiv_2211_12587.gridCell_card`,
  `Papers.arxiv_2211_12587.gridRegionFinset_pairwiseDisjoint`,
  `Papers.arxiv_2211_12587.gridRegionFinset_biUnion`,
  `Papers.arxiv_2211_12587.mem_gridCellBox_gridCell`,
  `Papers.arxiv_2211_12587.gridCellBox_iUnion`,
  `Papers.arxiv_2211_12587.propRegionalLowerBound`,
  `Papers.arxiv_2211_12587.propRegionalLowerBound_eq_floor`,
  `Papers.arxiv_2211_12587.ten_mul_sum_propRegionalLowerBound_le`,
  `Papers.arxiv_2211_12587.sum_propRegionalLowerBound_le`,
  `Papers.arxiv_2211_12587.exists_binary_grid_proportional_demand_iff_exists_real`:
  Section 4 `2 ^ (2 * g)` dyadic grid partition, geometric cell containment, and 70%
  population-proportional lower-bound rounding.

## Source correspondence

- `main.tex`, Section 2.1 (Figure 1 ,
  lines 212–220).
- `main.tex`, Section 4 ("Case Study", grid partitions and
  70%-proportional lower bounds, lines 400–406).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_12587

open Finset

universe u v

private def regionFlowCapInt {Q : Type u} {I : Type v} [Fintype Q] [DecidableEq I]
    (d : ℕ) (R : Q → Finset I) (lb ub : Q → ℕ) (allowedInt : I → ℤ) :
    TauCeti.Assignment (RegionFlowHom Q I) ℤ
  | _, _, .srcToReg q => (lb q : ℤ)
  | _, _, .srcToDummy => (d : ℤ) - ∑ q : Q, (lb q : ℤ)
  | _, _, .dummyToReg q => (ub q : ℤ) - (lb q : ℤ)
  | _, _, .regToDem q i => if i ∈ R q then 1 else 0
  | _, _, .demToSnk i => allowedInt i

private theorem map_regionFlowCapInt {Q : Type u} {I : Type v} [Fintype Q] [DecidableEq I]
    (d : ℕ) (R : Q → Finset I) (lb ub : Q → ℕ) (allowed : I → ℝ)
    (hallowed : ∀ i, allowed i = 0 ∨ allowed i = 1) :
    (regionFlowCapInt d R lb ub (fun i ↦ if allowed i = 1 then 1 else 0)).map
        (Int.castAddHom ℝ) =
      regionFlowCap d R lb ub allowed := by
  funext x y e
  rw [TauCeti.Assignment.map_apply, Int.coe_castAddHom]
  cases e with
  | srcToReg q => rfl
  | srcToDummy => simp [regionFlowCapInt]
  | dummyToReg q => simp [regionFlowCapInt]
  | regToDem q i =>
    dsimp only [regionFlowCapInt]
    rw [regionFlowCap_regToDem]
    split_ifs <;> simp
  | demToSnk i =>
    dsimp only [regionFlowCapInt]
    rw [regionFlowCap_demToSnk]
    rcases hallowed i with hi | hi <;> simp [hi]

/-- Integrality of regional demand constraints: for pairwise disjoint regions `R` and `{0, 1}`
capacities `allowed`, a fractional demand vector `z` satisfying `0 ≤ z i ≤ allowed i`,
`∑ i, z i = d`, and `SatisfiesRegionalBounds R lb ub z` exists if and only if a binary `{0, 1}`
demand vector `z'` satisfying the same constraints exists. -/
theorem exists_binary_regional_demand_iff_exists_real {I Q : Type*}
    [Fintype I] [Finite Q]
    (d : ℕ) (R : Q → Finset I) (lb ub : Q → ℕ) (allowed : I → ℝ)
    (hallowed : ∀ i, allowed i = 0 ∨ allowed i = 1)
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R) :
    (∃ z : I → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ allowed i) ∧ ∑ i, z i = (d : ℝ) ∧
        SatisfiesRegionalBounds R lb ub z) ↔
      (∃ z' : I → ℝ, (∀ i, z' i = 0 ∨ z' i = 1) ∧ (∀ i, z' i ≤ allowed i) ∧
        ∑ i, z' i = (d : ℝ) ∧ SatisfiesRegionalBounds R lb ub z') := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  constructor
  · rintro ⟨z, hz_bounds, hz_sum, hz_reg⟩
    let R' : Option Q → Finset I := fun q' ↦ match q' with
      | some q => R q
      | none => Finset.univ \ Finset.univ.biUnion R
    let lb' : Option Q → ℕ := fun q' ↦ match q' with
      | some q => lb q
      | none => 0
    let ub' : Option Q → ℕ := fun q' ↦ match q' with
      | some q => ub q
      | none => d
    have hdisj' : (Set.univ : Set (Option Q)).PairwiseDisjoint R' := by
      rintro q₁ - q₂ - hne
      rcases q₁ with _ | q₁ <;> rcases q₂ with _ | q₂
      · exact absurd rfl hne
      · refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
        exact (Finset.mem_sdiff.mp hi1).2
          (Finset.mem_biUnion.mpr ⟨q₂, Finset.mem_univ q₂, hi2⟩)
      · refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
        exact (Finset.mem_sdiff.mp hi2).2
          (Finset.mem_biUnion.mpr ⟨q₁, Finset.mem_univ q₁, hi1⟩)
      · exact hdisj (Set.mem_univ q₁) (Set.mem_univ q₂) (fun h ↦ hne (congrArg some h))
    have hcov' : ∀ i, ∃ q', i ∈ R' q' := by
      intro i
      by_cases hex : ∃ q, i ∈ R q
      · exact ⟨some hex.choose, hex.choose_spec⟩
      · refine ⟨none, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, ?_⟩⟩
        intro hmem
        obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.mp hmem
        exact hex ⟨q, hq⟩
    have hallowed_le : ∀ i, allowed i ≤ 1 := fun i ↦ by
      rcases hallowed i with h | h <;> linarith
    have hz_reg' : SatisfiesRegionalBounds R' lb' ub' z := by
      intro q'
      cases q' with
      | some q => exact hz_reg q
      | none =>
        refine ⟨?_, ?_⟩
        · simpa [lb'] using Finset.sum_nonneg fun i _ ↦ (hz_bounds i).1
        · calc ∑ i ∈ R' none, z i ≤ ∑ i : I, z i :=
                Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hz_bounds i).1
            _ = (ub' none : ℝ) := hz_sum
    obtain ⟨f, hf_val, -⟩ :=
      demand_to_regionFlow_of_partition hdisj' hcov' hallowed_le hz_bounds hz_sum hz_reg'
    let allowedInt : I → ℤ := fun i ↦ if allowed i = 1 then 1 else 0
    let capInt := regionFlowCapInt d R' lb' ub' allowedInt
    have hcap_eq : capInt.map (Int.castAddHom ℝ) = regionFlowCap d R' lb' ub' allowed :=
      map_regionFlowCapInt d R' lb' ub' allowed hallowed
    let f' : TauCeti.Flow (capInt.map (Int.castAddHom ℝ)) .src .snk :=
      { toFun := f.toFun
        mem_Icc := ⟨f.mem_Icc.1, fun x y e ↦ by simpa only [hcap_eq] using f.mem_Icc.2 x y e⟩
        conserve := f.conserve
        excessAt_sink_nonneg := f.excessAt_sink_nonneg }
    have hf'_val : f'.val = ((d : ℤ) : ℝ) := by
      rw [TauCeti.BoundedFlow.val_def] at hf_val ⊢
      simpa using hf_val
    obtain ⟨g, hg_val⟩ := TauCeti.Flow.exists_integerRounding f' (d : ℤ) hf'_val
    let gR : TauCeti.Flow (regionFlowCap d R' lb' ub' allowed) .src .snk :=
      { toFun := g.toFun.map (Int.castAddHom ℝ)
        mem_Icc := by
          have hm := TauCeti.Assignment.map_mem_Icc (φ := ⇑(Int.castAddHom ℝ))
            (fun (_ _ : ℤ) (h : _ ≤ _) ↦ (Int.cast_mono h : (_ : ℝ) ≤ _)) g.mem_Icc
          have hm' : g.toFun.map (Int.castAddHom ℝ) ∈
              Set.Icc ((0 : TauCeti.Assignment (RegionFlowHom (Option Q) I) ℤ).map
                (Int.castAddHom ℝ)) (capInt.map (Int.castAddHom ℝ)) := hm
          rw [TauCeti.Assignment.map_zero, hcap_eq] at hm'
          exact hm'
        conserve := fun v hvs hvt ↦ by
          rw [← TauCeti.map_excessAt (Int.castAddHom ℝ), g.conserve v hvs hvt, map_zero]
        excessAt_sink_nonneg := by
          rw [← TauCeti.map_excessAt (Int.castAddHom ℝ)]
          change (0 : ℝ) ≤ ((TauCeti.excessAt g.toFun .snk : ℤ) : ℝ)
          exact_mod_cast g.excessAt_sink_nonneg }
    have hgR_val : gR.val = (d : ℝ) := by
      rw [TauCeti.BoundedFlow.val_def, ← TauCeti.map_excessAt (Int.castAddHom ℝ),
        ← TauCeti.BoundedFlow.val_def, hg_val]
      simp
    obtain ⟨hg_bounds, -, -, hg_sum, hg_reg⟩ := regionFlow_to_demand hdisj' gR hgR_val
    refine ⟨fun i ↦ gR.toFun (.demToSnk i), fun i ↦ ?_, fun i ↦ (hg_bounds i).2, hg_sum,
      fun q ↦ hg_reg (some q)⟩
    have h0 : 0 ≤ g.toFun (.demToSnk i) := g.nonneg (.demToSnk i)
    have h1 : g.toFun (.demToSnk i) ≤ allowedInt i := g.le_upper (.demToSnk i)
    have h2 : allowedInt i ≤ 1 := by
      dsimp only [allowedInt]
      split_ifs <;> omega
    have h01 : g.toFun (.demToSnk i) = 0 ∨ g.toFun (.demToSnk i) = 1 := by omega
    rcases h01 with hi | hi
    · left
      change ((g.toFun (.demToSnk i) : ℤ) : ℝ) = 0
      simp [hi]
    · right
      change ((g.toFun (.demToSnk i) : ℤ) : ℝ) = 1
      simp [hi]
  · rintro ⟨z', hz'_bin, hz'_allowed, hz'_sum, hz'_reg⟩
    refine ⟨z', fun i ↦ ⟨?_, hz'_allowed i⟩, hz'_sum, hz'_reg⟩
    rcases hz'_bin i with h0 | h1
    · linarith
    · linarith


/-! ### Section 2.1 / Figure 1: Concrete five-region witness (`d = 25`, `I = Fin 30`) -/

/-- Region index assignment partitioning `Fin 30` into five disjoint regions (`B`–`F`) of sizes
`4, 8, 3, 7, 8`. -/
def fig1RegionIdx (i : Fin 30) : Fin 5 :=
  if i.val < 4 then 0
  else if i.val < 12 then 1
  else if i.val < 15 then 2
  else if i.val < 22 then 3
  else 4

/-- Five disjoint regions on `Fin 30` for the Figure 1 example. -/
def fig1Region (q : Fin 5) : Finset (Fin 30) :=
  Finset.univ.filter (fun i ↦ fig1RegionIdx i = q)

/-- Regional lower bounds for Figure 1: `B: 0`, `C: 0`, `D (= 2): 2`, `E (≥ 6): 6`,
`F (≥ 7): 7`. -/
def fig1Lb : Fin 5 → ℕ := ![0, 0, 2, 6, 7]

/-- Regional upper bounds for Figure 1: `B (≤ 3): 3`, `C (≤ 7): 7`, `D (= 2): 2`,
`E (≥ 6): 7 = |R 3|`, `F (≥ 7): 8 = |R 4|`. -/
def fig1Ub : Fin 5 → ℕ := ![3, 7, 2, 7, 8]

/-- Indicator demand vector (`0` or `1` in `ℕ`) for the Figure 1 five-region instance. -/
def fig1DemandNat (i : Fin 30) : ℕ :=
  if i.val < 3 ∨ (4 ≤ i.val ∧ i.val < 9) ∨ (12 ≤ i.val ∧ i.val < 14) ∨ 15 ≤ i.val
  then 1 else 0

/-- Explicit 25-unit binary demand witness on `Fin 30` with regional totals `(3, 5, 2, 7, 8)`. -/
def fig1Demand (i : Fin 30) : ℝ :=
  (fig1DemandNat i : ℝ)

/-- The five Figure 1 regions are pairwise disjoint. -/
theorem fig1Region_pairwiseDisjoint :
    (Set.univ : Set (Fin 5)).PairwiseDisjoint fig1Region :=
  Set.pairwiseDisjoint_filter fig1RegionIdx Set.univ Finset.univ

/-- Every candidate location in `Fin 30` belongs to one of the five Figure 1 regions. -/
theorem fig1Region_cov : ∀ i : Fin 30, ∃ q : Fin 5, i ∈ fig1Region q := fun i ↦
  ⟨fig1RegionIdx i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

/-- Each coordinate of `fig1Demand` lies in `[0, 1]`. -/
theorem fig1Demand_bounds : ∀ i : Fin 30, 0 ≤ fig1Demand i ∧ fig1Demand i ≤ 1 := by
  intro i
  dsimp only [fig1Demand, fig1DemandNat]
  split_ifs <;> norm_num

/-- Total demand of `fig1Demand` across `Fin 30` equals `25`. -/
theorem fig1Demand_sum : ∑ i : Fin 30, fig1Demand i = (25 : ℝ) := by
  have hnat : ∑ i : Fin 30, fig1DemandNat i = 25 := by decide
  have hcast : ∑ i : Fin 30, fig1Demand i = ((∑ i : Fin 30, fig1DemandNat i : ℕ) : ℝ) := by
    simp [fig1Demand]
  rw [hcast, hnat]
  norm_num

/-- `fig1Demand` satisfies the Figure 1 regional bounds `(fig1Lb, fig1Ub)`. -/
theorem fig1Demand_regBounds :
    SatisfiesRegionalBounds fig1Region fig1Lb fig1Ub fig1Demand := by
  have hnat : ∀ q : Fin 5,
      fig1Lb q ≤ ∑ i ∈ fig1Region q, fig1DemandNat i ∧
      ∑ i ∈ fig1Region q, fig1DemandNat i ≤ fig1Ub q := by decide
  intro q
  have hsum : ∑ i ∈ fig1Region q, fig1Demand i =
      ((∑ i ∈ fig1Region q, fig1DemandNat i : ℕ) : ℝ) := by
    simp [fig1Demand]
  rw [hsum]
  exact ⟨by exact_mod_cast (hnat q).1, by exact_mod_cast (hnat q).2⟩

/-- Explicit `TauCeti.Flow` of value `25` for the Figure 1 five-region instance. -/
def fig1Flow :
    TauCeti.Flow (regionFlowCap 25 fig1Region fig1Lb fig1Ub (fun _ ↦ 1)) .src .snk :=
  mkRegionFlow fig1Region_pairwiseDisjoint fig1Demand_bounds
    (fun i ↦ (fig1Demand_bounds i).2)
    (fun i hi ↦ let ⟨q, hq⟩ := fig1Region_cov i; absurd hq (hi q))
    fig1Demand_sum fig1Demand_regBounds

/-- The Figure 1 flow carries `25` units of demand. -/
theorem fig1Flow_val : fig1Flow.val = 25 := by
  simp [fig1Flow]

/-- Source-edge saturation on the Figure 1 flow: `A → D = 2`, `A → E = 6`, `A → F = 7`, and
`A → G = 10` (with `A → B = 0` and `A → C = 0`). -/
theorem fig1Flow_source_saturated :
    fig1Flow.toFun (.srcToReg 2) = 2 ∧
    fig1Flow.toFun (.srcToReg 3) = 6 ∧
    fig1Flow.toFun (.srcToReg 4) = 7 ∧
    fig1Flow.toFun .srcToDummy = 10 := by
  have hsat := regionFlow_source_saturated fig1Flow (by simpa using fig1Flow_val)
  have hsum : ∑ q : Fin 5, (fig1Lb q : ℝ) = 15 := by
    simp [Fin.sum_univ_five, fig1Lb]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [fig1Lb] using hsat.1 2
  · simpa [fig1Lb] using hsat.1 3
  · simpa [fig1Lb] using hsat.1 4
  · rw [hsat.2, hsum]
    norm_num

/-- The demand vector induced by `fig1Flow` satisfies `SatisfiesRegionalBounds` (and in
particular meets the equality constraint `∑ i ∈ R 2, z i = 2`). -/
theorem fig1Flow_satisfiesRegionalBounds :
    SatisfiesRegionalBounds fig1Region fig1Lb fig1Ub (fun i ↦ fig1Flow.toFun (.demToSnk i)) ∧
      ∑ i ∈ fig1Region 2, fig1Flow.toFun (.demToSnk i) = 2 := by
  have h := regionFlow_to_demand fig1Region_pairwiseDisjoint fig1Flow (by simpa using fig1Flow_val)
  have hreg := h.2.2.2.2
  have h2 := hreg 2
  simp [fig1Lb, fig1Ub] at h2
  exact ⟨hreg, by linarith⟩

/-- Negative infeasibility witness for Figure 1 when `∑ q, lb q = 15 > d = 14`: no `TauCeti.Flow`
exists in `regionFlowCap 14 fig1Region fig1Lb fig1Ub (fun _ ↦ 1)`. -/
theorem fig1_infeasible_flow_fourteen :
    IsEmpty (TauCeti.Flow (regionFlowCap 14 fig1Region fig1Lb fig1Ub (fun _ ↦ 1)) .src .snk) :=
  regionFlow_isEmpty_of_lt_sum_lb fig1Region fig1Ub (fun _ ↦ 1) (by decide)

/-- Negative demand-LP infeasibility witness for Figure 1 when `∑ q, lb q = 15 > d = 14`. -/
theorem fig1_infeasible_demand_fourteen :
    ¬ ∃ z : Fin 30 → ℝ, (∀ i, 0 ≤ z i) ∧ ∑ i : Fin 30, z i = 14 ∧
      SatisfiesRegionalBounds fig1Region fig1Lb fig1Ub z :=
  not_exists_regional_demand_of_lt_sum_lb fig1Region_pairwiseDisjoint (by decide)

/-! ### Section 4: Dyadic grid partitions and 70% proportional lower bounds -/

/-- One-dimensional dyadic grid coordinate mapping `x : ℝ` along `[x0, x0 + side)` into
`Fin (2 ^ g)`. Points outside `[x0, x0 + side)` are clamped to `0` or `2 ^ g - 1`. -/
noncomputable def gridAxisCoord (x0 side : ℝ) (g : ℕ) (x : ℝ) : Fin (2 ^ g) :=
  ⟨min (Nat.floor (((x - x0) / side) * (2 ^ g : ℝ))) (2 ^ g - 1),
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.two_pow_pos g) Nat.zero_lt_one)⟩

theorem gridAxisCoord_def (x0 side : ℝ) (g : ℕ) (x : ℝ) :
    (gridAxisCoord x0 side g x : ℕ) =
      min (Nat.floor (((x - x0) / side) * (2 ^ g : ℝ))) (2 ^ g - 1) :=
  rfl

@[simp, grind =]
theorem gridAxisCoord_val (x0 side : ℝ) (g : ℕ) (x : ℝ) :
    (gridAxisCoord x0 side g x).val =
      min (Nat.floor (((x - x0) / side) * (2 ^ g : ℝ))) (2 ^ g - 1) :=
  rfl

/-- Two-dimensional dyadic grid cell index `(gridAxisCoord x0 side g p.1, gridAxisCoord y0 side g
p.2)` in `Fin (2 ^ g) × Fin (2 ^ g)`. -/
noncomputable def gridCell (x0 y0 side : ℝ) (g : ℕ) (p : ℝ × ℝ) :
    Fin (2 ^ g) × Fin (2 ^ g) :=
  (gridAxisCoord x0 side g p.1, gridAxisCoord y0 side g p.2)

theorem gridCell_def (x0 y0 side : ℝ) (g : ℕ) (p : ℝ × ℝ) :
    gridCell x0 y0 side g p = (gridAxisCoord x0 side g p.1, gridAxisCoord y0 side g p.2) :=
  rfl

@[simp, grind =]
theorem gridCell_fst (x0 y0 side : ℝ) (g : ℕ) (p : ℝ × ℝ) :
    (gridCell x0 y0 side g p).1 = gridAxisCoord x0 side g p.1 :=
  rfl

@[simp, grind =]
theorem gridCell_snd (x0 y0 side : ℝ) (g : ℕ) (p : ℝ × ℝ) :
    (gridCell x0 y0 side g p).2 = gridAxisCoord y0 side g p.2 :=
  rfl

/-- Geometric half-open square `[x0 + q₁ · side/2ᵍ, x0 + (q₁ + 1) · side/2ᵍ) × [y0 + q₂ ·
side/2ᵍ, y0 + (q₂ + 1) · side/2ᵍ)` corresponding to grid cell `q : Fin (2 ^ g) × Fin (2 ^ g)`. -/
noncomputable def gridCellBox (x0 y0 side : ℝ) (g : ℕ) (q : Fin (2 ^ g) × Fin (2 ^ g)) :
    Set (ℝ × ℝ) :=
  Set.Ico (x0 + ((q.1 : ℕ) : ℝ) * (side / (2 ^ g : ℝ)))
      (x0 + (((q.1 : ℕ) : ℝ) + 1) * (side / (2 ^ g : ℝ))) ×ˢ
    Set.Ico (y0 + ((q.2 : ℕ) : ℝ) * (side / (2 ^ g : ℝ)))
      (y0 + (((q.2 : ℕ) : ℝ) + 1) * (side / (2 ^ g : ℝ)))

theorem gridCellBox_def (x0 y0 side : ℝ) (g : ℕ) (q : Fin (2 ^ g) × Fin (2 ^ g)) :
    gridCellBox x0 y0 side g q =
      Set.Ico (x0 + ((q.1 : ℕ) : ℝ) * (side / (2 ^ g : ℝ)))
          (x0 + (((q.1 : ℕ) : ℝ) + 1) * (side / (2 ^ g : ℝ))) ×ˢ
        Set.Ico (y0 + ((q.2 : ℕ) : ℝ) * (side / (2 ^ g : ℝ)))
          (y0 + (((q.2 : ℕ) : ℝ) + 1) * (side / (2 ^ g : ℝ))) :=
  rfl

@[simp, grind =]
theorem mem_gridCellBox (x0 y0 side : ℝ) (g : ℕ) (q : Fin (2 ^ g) × Fin (2 ^ g))
    (p : ℝ × ℝ) :
    p ∈ gridCellBox x0 y0 side g q ↔
      p.1 ∈ Set.Ico (x0 + ((q.1 : ℕ) : ℝ) * (side / (2 ^ g : ℝ)))
          (x0 + (((q.1 : ℕ) : ℝ) + 1) * (side / (2 ^ g : ℝ))) ∧
        p.2 ∈ Set.Ico (y0 + ((q.2 : ℕ) : ℝ) * (side / (2 ^ g : ℝ)))
          (y0 + (((q.2 : ℕ) : ℝ) + 1) * (side / (2 ^ g : ℝ))) :=
  Iff.rfl

/-- Finset of candidate demand nodes falling into grid cell `q` (`R_q = I ∩ q`). -/
noncomputable def gridRegionFinset {I : Type*} [Fintype I] (coords : I → ℝ × ℝ)
    (x0 y0 side : ℝ) (g : ℕ) (q : Fin (2 ^ g) × Fin (2 ^ g)) : Finset I :=
  Finset.univ.filter (fun i ↦ gridCell x0 y0 side g (coords i) = q)

theorem gridRegionFinset_def {I : Type*} [Fintype I] (coords : I → ℝ × ℝ)
    (x0 y0 side : ℝ) (g : ℕ) (q : Fin (2 ^ g) × Fin (2 ^ g)) :
    gridRegionFinset coords x0 y0 side g q =
      Finset.univ.filter (fun i ↦ gridCell x0 y0 side g (coords i) = q) :=
  rfl

@[simp, grind =]
theorem mem_gridRegionFinset {I : Type*} [Fintype I] (coords : I → ℝ × ℝ)
    (x0 y0 side : ℝ) (g : ℕ) (q : Fin (2 ^ g) × Fin (2 ^ g)) (i : I) :
    i ∈ gridRegionFinset coords x0 y0 side g q ↔ gridCell x0 y0 side g (coords i) = q := by
  simp [gridRegionFinset_def]

/-- There are `2 ^ (2 * g)` cells in the `g`-level dyadic grid. -/
theorem gridCell_card (g : ℕ) : Fintype.card (Fin (2 ^ g) × Fin (2 ^ g)) = 2 ^ (2 * g) := by
  rw [Fintype.card_prod, Fintype.card_fin, ← pow_add, two_mul]

/-- The grid-cell candidate subsets `gridRegionFinset coords x0 y0 side g q` are pairwise disjoint
across `q : Fin (2 ^ g) × Fin (2 ^ g)`. -/
theorem gridRegionFinset_pairwiseDisjoint {I : Type*} [Fintype I] (coords : I → ℝ × ℝ)
    (x0 y0 side : ℝ) (g : ℕ) :
    (Set.univ : Set (Fin (2 ^ g) × Fin (2 ^ g))).PairwiseDisjoint
      (gridRegionFinset coords x0 y0 side g) :=
  Set.pairwiseDisjoint_filter (fun i ↦ gridCell x0 y0 side g (coords i)) Set.univ Finset.univ

/-- The union of `gridRegionFinset coords x0 y0 side g q` over all grid cells `q` is
`Finset.univ`. -/
theorem gridRegionFinset_biUnion {I : Type*} [Fintype I] [DecidableEq I] (coords : I → ℝ × ℝ)
    (x0 y0 side : ℝ) (g : ℕ) :
    (Finset.univ : Finset (Fin (2 ^ g) × Fin (2 ^ g))).biUnion
        (gridRegionFinset coords x0 y0 side g) =
      Finset.univ := by
  ext i
  simp

private theorem gridAxisCoord_mem_Ico {x0 side : ℝ} (hside : 0 < side) (g : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico x0 (x0 + side)) :
    x ∈ Set.Ico (x0 + ((gridAxisCoord x0 side g x : ℕ) : ℝ) * (side / (2 ^ g : ℝ)))
      (x0 + (((gridAxisCoord x0 side g x : ℕ) : ℝ) + 1) * (side / (2 ^ g : ℝ))) := by
  have h2g_pos : (0 : ℝ) < (2 ^ g : ℝ) := by positivity
  have hu_nonneg : 0 ≤ ((x - x0) / side) * (2 ^ g : ℝ) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hside.le) h2g_pos.le
  have hdiv_lt : (x - x0) / side < 1 := (div_lt_one hside).mpr (by linarith [hx.2])
  have hu_lt : ((x - x0) / side) * (2 ^ g : ℝ) < ((2 ^ g : ℕ) : ℝ) := by
    calc ((x - x0) / side) * (2 ^ g : ℝ) < 1 * (2 ^ g : ℝ) :=
          mul_lt_mul_of_pos_right hdiv_lt h2g_pos
      _ = ((2 ^ g : ℕ) : ℝ) := by norm_num
  have hfl_lt : Nat.floor (((x - x0) / side) * (2 ^ g : ℝ)) < 2 ^ g :=
    (Nat.floor_lt hu_nonneg).mpr hu_lt
  have hcoord : (gridAxisCoord x0 side g x : ℕ) = Nat.floor (((x - x0) / side) * (2 ^ g : ℝ)) := by
    rw [gridAxisCoord_def, min_eq_left (Nat.le_sub_one_of_lt hfl_lt)]
  rw [hcoord]
  have hfl_le : (Nat.floor (((x - x0) / side) * (2 ^ g : ℝ)) : ℝ) ≤
      ((x - x0) / side) * (2 ^ g : ℝ) :=
    Nat.floor_le hu_nonneg
  have hlt_fl : ((x - x0) / side) * (2 ^ g : ℝ) <
      (Nat.floor (((x - x0) / side) * (2 ^ g : ℝ)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hstep_pos : 0 < side / (2 ^ g : ℝ) := div_pos hside h2g_pos
  have hu_mul : (((x - x0) / side) * (2 ^ g : ℝ)) * (side / (2 ^ g : ℝ)) = x - x0 := by
    field_simp
  refine ⟨?_, ?_⟩
  · calc x0 + (Nat.floor (((x - x0) / side) * (2 ^ g : ℝ)) : ℝ) * (side / (2 ^ g : ℝ))
        ≤ x0 + (((x - x0) / side) * (2 ^ g : ℝ)) * (side / (2 ^ g : ℝ)) := by
          gcongr
      _ = x := by rw [hu_mul]; ring
  · calc x = x0 + (((x - x0) / side) * (2 ^ g : ℝ)) * (side / (2 ^ g : ℝ)) := by
          rw [hu_mul]; ring
      _ < x0 + ((Nat.floor (((x - x0) / side) * (2 ^ g : ℝ)) : ℝ) + 1) *
            (side / (2 ^ g : ℝ)) := by
          gcongr

private theorem gridAxisCoord_eq_of_mem_Ico {x0 side : ℝ} (hside : 0 < side) {g : ℕ}
    {q : Fin (2 ^ g)} {x : ℝ}
    (hx : x ∈ Set.Ico (x0 + ((q : ℕ) : ℝ) * (side / (2 ^ g : ℝ)))
      (x0 + (((q : ℕ) : ℝ) + 1) * (side / (2 ^ g : ℝ)))) :
    gridAxisCoord x0 side g x = q := by
  have h2g_pos : (0 : ℝ) < (2 ^ g : ℝ) := by positivity
  have hu_ge : ((q : ℕ) : ℝ) ≤ ((x - x0) / side) * (2 ^ g : ℝ) := by
    have hlo := hx.1
    have hmul : (((q : ℕ) : ℝ) * (side / (2 ^ g : ℝ))) * ((2 ^ g : ℝ) / side) ≤
        (x - x0) * ((2 ^ g : ℝ) / side) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg h2g_pos.le hside.le)
    have hL : (((q : ℕ) : ℝ) * (side / (2 ^ g : ℝ))) * ((2 ^ g : ℝ) / side) = ((q : ℕ) : ℝ) := by
      field_simp
    have hR : (x - x0) * ((2 ^ g : ℝ) / side) = ((x - x0) / side) * (2 ^ g : ℝ) := by
      field_simp
    linarith
  have hu_lt : ((x - x0) / side) * (2 ^ g : ℝ) < ((q : ℕ) : ℝ) + 1 := by
    have hhi := hx.2
    have hmul : (x - x0) * ((2 ^ g : ℝ) / side) <
        ((((q : ℕ) : ℝ) + 1) * (side / (2 ^ g : ℝ))) * ((2 ^ g : ℝ) / side) :=
      mul_lt_mul_of_pos_right (by linarith) (div_pos h2g_pos hside)
    have hL : (x - x0) * ((2 ^ g : ℝ) / side) = ((x - x0) / side) * (2 ^ g : ℝ) := by
      field_simp
    have hR : ((((q : ℕ) : ℝ) + 1) * (side / (2 ^ g : ℝ))) * ((2 ^ g : ℝ) / side) =
        ((q : ℕ) : ℝ) + 1 := by
      field_simp
    linarith
  have hu_nonneg : 0 ≤ ((x - x0) / side) * (2 ^ g : ℝ) :=
    le_trans (Nat.cast_nonneg _) hu_ge
  have hfl : Nat.floor (((x - x0) / side) * (2 ^ g : ℝ)) = (q : ℕ) :=
    (Nat.floor_eq_iff hu_nonneg).mpr ⟨hu_ge, hu_lt⟩
  apply Fin.ext
  rw [gridAxisCoord_def, hfl, min_eq_left (Nat.le_sub_one_of_lt q.isLt)]

/-- Geometric cell containment: if `0 < side` and `p ∈ [x0, x0 + side) × [y0, y0 + side)`, then
`p` lies in the geometric grid square `gridCellBox x0 y0 side g (gridCell x0 y0 side g p)`. -/
theorem mem_gridCellBox_gridCell {x0 y0 side : ℝ} (hside : 0 < side) (g : ℕ) {p : ℝ × ℝ}
    (hx : p.1 ∈ Set.Ico x0 (x0 + side)) (hy : p.2 ∈ Set.Ico y0 (y0 + side)) :
    p ∈ gridCellBox x0 y0 side g (gridCell x0 y0 side g p) :=
  ⟨gridAxisCoord_mem_Ico hside g hx, gridAxisCoord_mem_Ico hside g hy⟩

/-- Exact equivalence between geometric cell membership `p ∈ gridCellBox x0 y0 side g q` and
grid-cell index equality `gridCell x0 y0 side g p = q` on `[x0, x0 + side) × [y0, y0 + side)`. -/
theorem mem_gridCellBox_iff_gridCell_eq {x0 y0 side : ℝ} (hside : 0 < side) (g : ℕ)
    {p : ℝ × ℝ} (hx : p.1 ∈ Set.Ico x0 (x0 + side)) (hy : p.2 ∈ Set.Ico y0 (y0 + side))
    (q : Fin (2 ^ g) × Fin (2 ^ g)) :
    p ∈ gridCellBox x0 y0 side g q ↔ gridCell x0 y0 side g p = q := by
  constructor
  · intro hp
    exact Prod.ext (gridAxisCoord_eq_of_mem_Ico hside hp.1)
      (gridAxisCoord_eq_of_mem_Ico hside hp.2)
  · rintro rfl
    exact mem_gridCellBox_gridCell hside g hx hy

/-- The geometric grid squares `gridCellBox x0 y0 side g q` cover
`[x0, x0 + side) × [y0, y0 + side)`. -/
theorem gridCellBox_iUnion {x0 y0 side : ℝ} (hside : 0 < side) (g : ℕ) :
    (⋃ q : Fin (2 ^ g) × Fin (2 ^ g), gridCellBox x0 y0 side g q) =
      Set.Ico x0 (x0 + side) ×ˢ Set.Ico y0 (y0 + side) := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_prod]
  constructor
  · rintro ⟨q, hpx, hpy⟩
    have h2g_pos : (0 : ℝ) < (2 ^ g : ℝ) := by positivity
    have hstep_nonneg : 0 ≤ side / (2 ^ g : ℝ) := div_nonneg hside.le h2g_pos.le
    have hq1_le : ((q.1 : ℕ) : ℝ) + 1 ≤ (2 ^ g : ℝ) := by exact_mod_cast q.1.isLt
    have hq2_le : ((q.2 : ℕ) : ℝ) + 1 ≤ (2 ^ g : ℝ) := by exact_mod_cast q.2.isLt
    have hmul_end : (2 ^ g : ℝ) * (side / (2 ^ g : ℝ)) = side := by field_simp
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have : 0 ≤ ((q.1 : ℕ) : ℝ) * (side / (2 ^ g : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg _) hstep_nonneg
      linarith [hpx.1]
    · have : (((q.1 : ℕ) : ℝ) + 1) * (side / (2 ^ g : ℝ)) ≤ side := by
        calc (((q.1 : ℕ) : ℝ) + 1) * (side / (2 ^ g : ℝ))
            ≤ (2 ^ g : ℝ) * (side / (2 ^ g : ℝ)) := mul_le_mul_of_nonneg_right hq1_le hstep_nonneg
          _ = side := hmul_end
      linarith [hpx.2]
    · have : 0 ≤ ((q.2 : ℕ) : ℝ) * (side / (2 ^ g : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg _) hstep_nonneg
      linarith [hpy.1]
    · have : (((q.2 : ℕ) : ℝ) + 1) * (side / (2 ^ g : ℝ)) ≤ side := by
        calc (((q.2 : ℕ) : ℝ) + 1) * (side / (2 ^ g : ℝ))
            ≤ (2 ^ g : ℝ) * (side / (2 ^ g : ℝ)) := mul_le_mul_of_nonneg_right hq2_le hstep_nonneg
          _ = side := hmul_end
      linarith [hpy.2]
  · rintro ⟨hx, hy⟩
    exact ⟨gridCell x0 y0 side g p, mem_gridCellBox_gridCell hside g hx hy⟩

/-- Distinct grid cells have disjoint geometric squares `gridCellBox x0 y0 side g q`. -/
theorem gridCellBox_pairwiseDisjoint {x0 y0 side : ℝ} (hside : 0 < side) (g : ℕ) :
    (Set.univ : Set (Fin (2 ^ g) × Fin (2 ^ g))).PairwiseDisjoint
      (gridCellBox x0 y0 side g) := by
  rintro q₁ - q₂ - hne
  refine Set.disjoint_left.mpr fun p hp1 hp2 ↦ hne ?_
  have hx1 := gridAxisCoord_eq_of_mem_Ico hside hp1.1
  have hy1 := gridAxisCoord_eq_of_mem_Ico hside hp1.2
  have hx2 := gridAxisCoord_eq_of_mem_Ico hside hp2.1
  have hy2 := gridAxisCoord_eq_of_mem_Ico hside hp2.2
  exact Prod.ext (hx1.symm.trans hx2) (hy1.symm.trans hy2)

/-- The Section 4 70% population-proportional regional lower bound
`μ_q = ⌊0.7 · d · pop q / ∑ r, pop r⌋`. -/
def propRegionalLowerBound {Q : Type*} [Fintype Q] (d : ℕ) (pop : Q → ℕ) (q : Q) : ℕ :=
  (7 * d * pop q) / (10 * ∑ r : Q, pop r)

theorem propRegionalLowerBound_def {Q : Type*} [Fintype Q] (d : ℕ) (pop : Q → ℕ) (q : Q) :
    propRegionalLowerBound d pop q = (7 * d * pop q) / (10 * ∑ r : Q, pop r) :=
  rfl

/-- When the total population `∑ r, pop r` is positive, `propRegionalLowerBound d pop q` agrees
with `Nat.floor ((7 / 10 : ℝ) * d * (pop q : ℝ) / (∑ r, pop r : ℝ))`. -/
theorem propRegionalLowerBound_eq_floor {Q : Type*} [Fintype Q] (d : ℕ) (pop : Q → ℕ)
    (hpop : 0 < ∑ r : Q, pop r) (q : Q) :
    propRegionalLowerBound d pop q =
      Nat.floor ((7 / 10 : ℝ) * (d : ℝ) * (pop q : ℝ) / ((∑ r : Q, pop r : ℕ) : ℝ)) := by
  have hden_pos : 0 < 10 * ∑ r : Q, pop r := Nat.mul_pos (by norm_num) hpop
  have hden_posR : (0 : ℝ) < ((10 * ∑ r : Q, pop r : ℕ) : ℝ) := by exact_mod_cast hden_pos
  have hx_eq : (7 / 10 : ℝ) * (d : ℝ) * (pop q : ℝ) / ((∑ r : Q, pop r : ℕ) : ℝ) =
      ((7 * d * pop q : ℕ) : ℝ) / ((10 * ∑ r : Q, pop r : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hx_eq, eq_comm, Nat.floor_eq_iff (by positivity)]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hden_posR]
    exact_mod_cast Nat.div_mul_le_self (7 * d * pop q) (10 * ∑ r : Q, pop r)
  · rw [div_lt_iff₀ hden_posR]
    have hlt : 7 * d * pop q < (propRegionalLowerBound d pop q + 1) * (10 * ∑ r : Q, pop r) := by
      rw [propRegionalLowerBound_def, Nat.add_mul, Nat.one_mul]
      exact Nat.lt_div_mul_add hden_pos
    exact_mod_cast hlt

/-- The sum of the rounded 70% proportional lower bounds satisfies
`10 * ∑ q, propRegionalLowerBound d pop q ≤ 7 * d`. -/
theorem ten_mul_sum_propRegionalLowerBound_le {Q : Type*} [Fintype Q]
    (d : ℕ) (pop : Q → ℕ) :
    10 * ∑ q : Q, propRegionalLowerBound d pop q ≤ 7 * d := by
  by_cases hS : ∑ r : Q, pop r = 0
  · have hzero : ∀ q : Q, pop q = 0 := fun q ↦
      Nat.eq_zero_of_le_zero
        (hS ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q))
    simp [propRegionalLowerBound_def, hzero]
  · have hS_pos : 0 < ∑ r : Q, pop r := Nat.pos_of_ne_zero hS
    have hmul : ∑ q : Q, (10 * ∑ r : Q, pop r) * propRegionalLowerBound d pop q ≤
        ∑ q : Q, 7 * d * pop q :=
      Finset.sum_le_sum fun q _ ↦ Nat.mul_div_le (7 * d * pop q) (10 * ∑ r : Q, pop r)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hmul
    have hmul' : (10 * ∑ q : Q, propRegionalLowerBound d pop q) * ∑ r : Q, pop r ≤
        (7 * d) * ∑ r : Q, pop r := by
      calc (10 * ∑ q : Q, propRegionalLowerBound d pop q) * ∑ r : Q, pop r
          = (10 * ∑ r : Q, pop r) * ∑ q : Q, propRegionalLowerBound d pop q := by ring
        _ ≤ 7 * d * ∑ q : Q, pop q := hmul
    exact Nat.le_of_mul_le_mul_right hmul' hS_pos

/-- The rounded 70% proportional regional lower bounds always sum to at most `d`. -/
theorem sum_propRegionalLowerBound_le {Q : Type*} [Fintype Q] (d : ℕ) (pop : Q → ℕ) :
    ∑ q : Q, propRegionalLowerBound d pop q ≤ d := by
  have h := ten_mul_sum_propRegionalLowerBound_le d pop
  omega

/-- Combined Section 2.1 + Section 4 integrality theorem: on a `g`-level dyadic grid partition
with 70% proportional lower bounds `μ := propRegionalLowerBound d pop` and `{0, 1}` site
availability `allowed`, a fractional demand vector satisfying `SatisfiesRegionalLowerBounds`
exists if and only if a binary `{0, 1}` demand vector does. -/
theorem exists_binary_grid_proportional_demand_iff_exists_real {I : Type*} [Fintype I]
    (coords : I → ℝ × ℝ) (x0 y0 side : ℝ) (g d : ℕ)
    (pop : Fin (2 ^ g) × Fin (2 ^ g) → ℕ) (allowed : I → ℝ)
    (hallowed : ∀ i, allowed i = 0 ∨ allowed i = 1) :
    let R := gridRegionFinset coords x0 y0 side g
    let μ := propRegionalLowerBound d pop
    (∃ z : I → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ allowed i) ∧ ∑ i, z i = (d : ℝ) ∧
        SatisfiesRegionalLowerBounds R μ z) ↔
      (∃ z' : I → ℝ, (∀ i, z' i = 0 ∨ z' i = 1) ∧ (∀ i, z' i ≤ allowed i) ∧
        ∑ i, z' i = (d : ℝ) ∧ SatisfiesRegionalLowerBounds R μ z') := by
  intro R μ
  have hdisj := gridRegionFinset_pairwiseDisjoint coords x0 y0 side g
  have hiff := exists_binary_regional_demand_iff_exists_real d R μ (fun q ↦ (R q).card) allowed
    hallowed hdisj
  have hle : ∀ i, allowed i ≤ 1 := fun i ↦ by
    rcases hallowed i with h | h <;> linarith
  constructor
  · rintro ⟨z, hz_bounds, hz_sum, hz_lb⟩
    have hz_b : SatisfiesRegionalBounds R μ (fun q ↦ (R q).card) z :=
      (satisfiesRegionalLowerBounds_iff_satisfiesRegionalBounds_card R μ
        (fun i ↦ (hz_bounds i).2.trans (hle i))).mp hz_lb
    obtain ⟨z', hz'_bin, hz'_allowed, hz'_sum, hz'_b⟩ := hiff.mp ⟨z, hz_bounds, hz_sum, hz_b⟩
    refine ⟨z', hz'_bin, hz'_allowed, hz'_sum, ?_⟩
    exact (satisfiesRegionalLowerBounds_iff_satisfiesRegionalBounds_card R μ
      (fun i ↦ (hz'_allowed i).trans (hle i))).mpr hz'_b
  · rintro ⟨z', hz'_bin, hz'_allowed, hz'_sum, hz'_lb⟩
    exact ⟨z', fun i ↦ ⟨by rcases hz'_bin i with h | h <;> linarith, hz'_allowed i⟩,
      hz'_sum, hz'_lb⟩


end Papers.arxiv_2211_12587
