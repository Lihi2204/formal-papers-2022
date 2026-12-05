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

public import PaperLib.Combinatorics.Network.MinCostFlow
public import Papers.arxiv_2211_12587.Formulation
public import Papers.arxiv_2211_12587.RegionalConstraints

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Fixed-Facility Network Flow Reduction

Lean 4 formalization of the fixed-facility demand-location predicates and network flow reduction
(Section 1, Figure 2(c); Algorithm 2 `FindOptimalDemand` for $k$-median; Algorithm 3 LP subproblem
for $k$-center) from Ali Kaan Kurbanzade and Julia Gaudio, *Joint Facility and Demand Location
Problem* (`arXiv:2211.12587`, 2022-11-22).

## Main declarations

- **Predicates**: `Papers.arxiv_2211_12587.IsFixedFacMedianLPFeasible`,
  `Papers.arxiv_2211_12587.IsFixedFacMedianIPFeasible`,
  `Papers.arxiv_2211_12587.isFixedFacMedianLPFeasible_iff_isJfdlpLPFeasible`,
  `Papers.arxiv_2211_12587.isFixedFacMedianIPFeasible_iff_isJfdlpFeasible`,
  `Papers.arxiv_2211_12587.isNonColocated_combToBinaryY_iff_eq_zero`,
  `Papers.arxiv_2211_12587.IsFixedFacConstrainedLPFeasible`,
  `Papers.arxiv_2211_12587.IsFixedFacConstrainedIPFeasible`,
  `Papers.arxiv_2211_12587.IsFixedFacCenterLPFeasible`,
  `Papers.arxiv_2211_12587.IsFixedFacCenterIPFeasible`,
  `Papers.arxiv_2211_12587.center_cutoff_equiv_constrained`,
  `Papers.arxiv_2211_12587.isFixedFacCenterLPFeasible_iff_constrained`,
  `Papers.arxiv_2211_12587.isFixedFacCenterIPFeasible_iff_constrained`.
- **Network flow construction**: `Papers.arxiv_2211_12587.FixedFacVertex`,
  `Papers.arxiv_2211_12587.FixedFacHom`, `Papers.arxiv_2211_12587.fixedFacCap`,
  `Papers.arxiv_2211_12587.fixedFacCost`, `Papers.arxiv_2211_12587.fixedFacExcess`,
  `Papers.arxiv_2211_12587.fixedFacCap_nonneg`,
  `Papers.arxiv_2211_12587.assignmentCost_fixedFacCost`,
  `Papers.arxiv_2211_12587.fixedFacFlow_source_saturated`,
  `Papers.arxiv_2211_12587.excessFlow_to_constrainedLP`,
  `Papers.arxiv_2211_12587.mkFixedFacExcessFlow`,
  `Papers.arxiv_2211_12587.constrainedLP_to_excessFlow`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2211.12587`, 2022-11-22):
Section 1 & Figure 2 (, lines 127, 226–234); Algorithm 2 (,
lines 262–288); Algorithm 3 LP subproblem (, , lines 307–320).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_12587
open Finset
universe u v w

/-! ### Fixed-facility LP, IP, constrained, and center threshold predicates -/

section Predicates
variable {I J Q : Type*} [Fintype I] [Fintype J]

/-- Linear programming feasibility for Algorithm 2's fixed-facility $k$-median subproblem with
total demand `d`, facility capacity `C`, and fixed open facility set `F`. -/
def IsFixedFacMedianLPFeasible (d C : ℕ) (F : Finset J) (x : I → J → ℝ) (z : I → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ Optimization.IsUnitIntervalVec z ∧
    (∀ i, ∑ j, x i j = z i) ∧ (∀ j ∈ F, ∑ i, x i j ≤ (C : ℝ)) ∧
    (∀ j ∉ F, ∑ i, x i j = 0) ∧ (∑ i, z i = (d : ℝ))
lemma isFixedFacMedianLPFeasible_def (d C : ℕ) (F : Finset J) (x : I → J → ℝ) (z : I → ℝ) :
    IsFixedFacMedianLPFeasible d C F x z = ((∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧
      Optimization.IsUnitIntervalVec z ∧ (∀ i, ∑ j, x i j = z i) ∧
      (∀ j ∈ F, ∑ i, x i j ≤ (C : ℝ)) ∧ (∀ j ∉ F, ∑ i, x i j = 0) ∧
      (∑ i, z i = (d : ℝ))) := rfl
@[simp, grind =] lemma isFixedFacMedianLPFeasible_iff {d C : ℕ} {F : Finset J}
    {x : I → J → ℝ} {z : I → ℝ} : IsFixedFacMedianLPFeasible d C F x z ↔
      (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ Optimization.IsUnitIntervalVec z ∧
        (∀ i, ∑ j, x i j = z i) ∧ (∀ j ∈ F, ∑ i, x i j ≤ (C : ℝ)) ∧
        (∀ j ∉ F, ∑ i, x i j = 0) ∧ (∑ i, z i = (d : ℝ)) := Iff.rfl

/-- Binary integer programming feasibility for the fixed-facility $k$-median problem with fixed
open facility set `F`. -/
def IsFixedFacMedianIPFeasible (d C : ℕ) (F : Finset J) (x : I → J → ℝ) (z : I → ℝ) : Prop :=
  IsFixedFacMedianLPFeasible d C F x z ∧
    (∀ i j, Optimization.IsBinary (x i j)) ∧ Optimization.IsBinaryVec z
lemma isFixedFacMedianIPFeasible_def (d C : ℕ) (F : Finset J) (x : I → J → ℝ) (z : I → ℝ) :
    IsFixedFacMedianIPFeasible d C F x z = (IsFixedFacMedianLPFeasible d C F x z ∧
      (∀ i j, Optimization.IsBinary (x i j)) ∧ Optimization.IsBinaryVec z) := rfl
@[simp, grind =] lemma isFixedFacMedianIPFeasible_iff {d C : ℕ} {F : Finset J}
    {x : I → J → ℝ} {z : I → ℝ} : IsFixedFacMedianIPFeasible d C F x z ↔
      IsFixedFacMedianLPFeasible d C F x z ∧
        (∀ i j, Optimization.IsBinary (x i j)) ∧ Optimization.IsBinaryVec z := Iff.rfl

/-- Every binary fixed-facility IP-feasible solution is LP-feasible. -/
theorem IsFixedFacMedianIPFeasible.isFixedFacMedianLPFeasible {d C : ℕ} {F : Finset J}
    {x : I → J → ℝ} {z : I → ℝ} (h : IsFixedFacMedianIPFeasible d C F x z) :
    IsFixedFacMedianLPFeasible d C F x z := h.1

/-- Fixing `y = combToBinaryY F` in the JFDLP LP relaxation is equivalent to
`IsFixedFacMedianLPFeasible d C F x z`. -/
theorem isFixedFacMedianLPFeasible_iff_isJfdlpLPFeasible (d C : ℕ) (F : Finset J)
    (x : I → J → ℝ) (z : I → ℝ) :
    IsFixedFacMedianLPFeasible d C F x z ↔ IsJfdlpLPFeasible d F.card C x (combToBinaryY F) z := by
  classical
  rw [isFixedFacMedianLPFeasible_iff, isJfdlpLPFeasible_iff]
  constructor
  · rintro ⟨hx, hz, hrow, hcapF, hzero, hzSum⟩
    refine ⟨hx, (isBinaryVec_combToBinaryY F).isUnitIntervalVec, hz, hrow,
      sum_combToBinaryY F, fun j ↦ ?_, hzSum⟩
    rw [combToBinaryY_eq_ite]; split_ifs with hj <;> [simpa using hcapF j hj; simp [hzero j hj]]
  · rintro ⟨hx, _, hz, hrow, _, hcap, hzSum⟩
    refine ⟨hx, hz, hrow, fun j hj ↦ ?_, fun j hj ↦ ?_, hzSum⟩
    · have hle := hcap j; rw [combToBinaryY_eq_ite] at hle; simpa [hj] using hle
    · have hle := hcap j; rw [combToBinaryY_eq_ite] at hle
      simp only [hj, ↓reduceIte, mul_zero] at hle
      exact le_antisymm hle (Finset.sum_nonneg fun i _ ↦ (hx i j).1)

/-- Binary fixed-facility feasibility `IsFixedFacMedianIPFeasible d C F x z` is equivalent to
full JFDLP binary feasibility with facility vector `y = combToBinaryY F`. -/
theorem isFixedFacMedianIPFeasible_iff_isJfdlpFeasible (d C : ℕ) (F : Finset J)
    (x : I → J → ℝ) (z : I → ℝ) :
    IsFixedFacMedianIPFeasible d C F x z ↔ IsJfdlpFeasible d F.card C x (combToBinaryY F) z := by
  rw [isFixedFacMedianIPFeasible_iff, isJfdlpFeasible_iff,
    isFixedFacMedianLPFeasible_iff_isJfdlpLPFeasible, isJfdlpLPFeasible_iff]
  exact ⟨fun ⟨⟨_, _, _, hrow, hySum, hcap, hzSum⟩, hxBin, hzBin⟩ ↦
      ⟨hxBin, isBinaryVec_combToBinaryY F, hzBin, hrow, hySum, hcap, hzSum⟩,
    fun ⟨hxBin, hyBin, hzBin, hrow, hySum, hcap, hzSum⟩ ↦ ⟨⟨fun i j ↦ (hxBin i j).mem_Icc,
      hyBin.isUnitIntervalVec, hzBin.isUnitIntervalVec, hrow, hySum, hcap, hzSum⟩, hxBin, hzBin⟩⟩

/-- When candidate sets coincide (`I = J`) and `z ∈ [0, 1]^J`, non-colocation against
`combToBinaryY F` is equivalent to `∀ j ∈ F, z j = 0`. -/
theorem isNonColocated_combToBinaryY_iff_eq_zero {J : Type*} (F : Finset J) {z : J → ℝ}
    (hz : Optimization.IsUnitIntervalVec z) :
    IsNonColocated (combToBinaryY F) z ↔ ∀ j ∈ F, z j = 0 := by
  classical
  rw [isNonColocated_iff, Optimization.isUnitIntervalVec_iff] at *
  refine ⟨fun h j hj ↦ ?_, fun h j ↦ ?_⟩
  · have hle := h j; rw [combToBinaryY_eq_ite] at hle
    simp only [hj, ↓reduceIte] at hle; exact le_antisymm (by linarith) (hz j).1
  · rw [combToBinaryY_eq_ite]; split_ifs with hj <;> [simp [h j hj]; simp [(hz j).2]]

/-- Generalized constrained fixed-facility LP feasibility combining Algorithm 2's constraints
with site availability `z i ≤ allowed i`, edge capacities `x i j ≤ edgeCap i j`, and
regional demand bounds `SatisfiesRegionalBounds R lb ub z`. -/
def IsFixedFacConstrainedLPFeasible (d C : ℕ) (F : Finset J) (R : Q → Finset I) (lb ub : Q → ℕ)
    (allowed : I → ℝ) (edgeCap : I → J → ℝ) (x : I → J → ℝ) (z : I → ℝ) : Prop :=
  IsFixedFacMedianLPFeasible d C F x z ∧ (∀ i, z i ≤ allowed i) ∧
    (∀ i j, x i j ≤ edgeCap i j) ∧ SatisfiesRegionalBounds R lb ub z
lemma isFixedFacConstrainedLPFeasible_def (d C : ℕ) (F : Finset J) (R : Q → Finset I)
    (lb ub : Q → ℕ) (allowed : I → ℝ) (edgeCap : I → J → ℝ) (x : I → J → ℝ) (z : I → ℝ) :
    IsFixedFacConstrainedLPFeasible d C F R lb ub allowed edgeCap x z =
      (IsFixedFacMedianLPFeasible d C F x z ∧ (∀ i, z i ≤ allowed i) ∧
        (∀ i j, x i j ≤ edgeCap i j) ∧ SatisfiesRegionalBounds R lb ub z) := rfl
@[simp, grind =] lemma isFixedFacConstrainedLPFeasible_iff {d C : ℕ} {F : Finset J}
    {R : Q → Finset I} {lb ub : Q → ℕ} {allowed : I → ℝ} {edgeCap : I → J → ℝ}
    {x : I → J → ℝ} {z : I → ℝ} :
    IsFixedFacConstrainedLPFeasible d C F R lb ub allowed edgeCap x z ↔
      IsFixedFacMedianLPFeasible d C F x z ∧ (∀ i, z i ≤ allowed i) ∧
        (∀ i j, x i j ≤ edgeCap i j) ∧ SatisfiesRegionalBounds R lb ub z := Iff.rfl

/-- Generalized constrained fixed-facility binary IP feasibility. -/
def IsFixedFacConstrainedIPFeasible (d C : ℕ) (F : Finset J) (R : Q → Finset I) (lb ub : Q → ℕ)
    (allowed : I → ℝ) (edgeCap : I → J → ℝ) (x : I → J → ℝ) (z : I → ℝ) : Prop :=
  IsFixedFacConstrainedLPFeasible d C F R lb ub allowed edgeCap x z ∧
    (∀ i j, Optimization.IsBinary (x i j)) ∧ Optimization.IsBinaryVec z
lemma isFixedFacConstrainedIPFeasible_def (d C : ℕ) (F : Finset J) (R : Q → Finset I)
    (lb ub : Q → ℕ) (allowed : I → ℝ) (edgeCap : I → J → ℝ) (x : I → J → ℝ) (z : I → ℝ) :
    IsFixedFacConstrainedIPFeasible d C F R lb ub allowed edgeCap x z =
      (IsFixedFacConstrainedLPFeasible d C F R lb ub allowed edgeCap x z ∧
        (∀ i j, Optimization.IsBinary (x i j)) ∧ Optimization.IsBinaryVec z) := rfl
@[simp, grind =] lemma isFixedFacConstrainedIPFeasible_iff {d C : ℕ} {F : Finset J}
    {R : Q → Finset I} {lb ub : Q → ℕ} {allowed : I → ℝ} {edgeCap : I → J → ℝ}
    {x : I → J → ℝ} {z : I → ℝ} :
    IsFixedFacConstrainedIPFeasible d C F R lb ub allowed edgeCap x z ↔
      IsFixedFacConstrainedLPFeasible d C F R lb ub allowed edgeCap x z ∧
        (∀ i j, Optimization.IsBinary (x i j)) ∧ Optimization.IsBinaryVec z := Iff.rfl

/-- Every constrained fixed-facility IP-feasible solution is Algorithm 2 IP-feasible. -/
theorem IsFixedFacConstrainedIPFeasible.isFixedFacMedianIPFeasible {d C : ℕ} {F : Finset J}
    {R : Q → Finset I} {lb ub : Q → ℕ} {allowed : I → ℝ} {edgeCap : I → J → ℝ}
    {x : I → J → ℝ} {z : I → ℝ}
    (h : IsFixedFacConstrainedIPFeasible d C F R lb ub allowed edgeCap x z) :
    IsFixedFacMedianIPFeasible d C F x z := ⟨h.1.1, h.2⟩

/-- Linear programming feasibility for Algorithm 3's center-threshold subproblem with distance
cutoff `cTemp`: every edge `(i, j)` with `cTemp < c i j` has assignment `x i j = 0`. -/
def IsFixedFacCenterLPFeasible (c : I → J → ℝ) (d C : ℕ) (F : Finset J)
    (cTemp : ℝ) (x : I → J → ℝ) (z : I → ℝ) : Prop :=
  IsFixedFacMedianLPFeasible d C F x z ∧ ∀ i j, cTemp < c i j → x i j = 0
lemma isFixedFacCenterLPFeasible_def (c : I → J → ℝ) (d C : ℕ) (F : Finset J)
    (cTemp : ℝ) (x : I → J → ℝ) (z : I → ℝ) : IsFixedFacCenterLPFeasible c d C F cTemp x z =
      (IsFixedFacMedianLPFeasible d C F x z ∧ ∀ i j, cTemp < c i j → x i j = 0) := rfl
@[simp, grind =] lemma isFixedFacCenterLPFeasible_iff {c : I → J → ℝ} {d C : ℕ} {F : Finset J}
    {cTemp : ℝ} {x : I → J → ℝ} {z : I → ℝ} : IsFixedFacCenterLPFeasible c d C F cTemp x z ↔
      IsFixedFacMedianLPFeasible d C F x z ∧ ∀ i j, cTemp < c i j → x i j = 0 := Iff.rfl

/-- Binary integer programming feasibility for Algorithm 3's center-threshold subproblem. -/
def IsFixedFacCenterIPFeasible (c : I → J → ℝ) (d C : ℕ) (F : Finset J)
    (cTemp : ℝ) (x : I → J → ℝ) (z : I → ℝ) : Prop :=
  IsFixedFacCenterLPFeasible c d C F cTemp x z ∧
    (∀ i j, Optimization.IsBinary (x i j)) ∧ Optimization.IsBinaryVec z
lemma isFixedFacCenterIPFeasible_def (c : I → J → ℝ) (d C : ℕ) (F : Finset J)
    (cTemp : ℝ) (x : I → J → ℝ) (z : I → ℝ) : IsFixedFacCenterIPFeasible c d C F cTemp x z =
      (IsFixedFacCenterLPFeasible c d C F cTemp x z ∧
        (∀ i j, Optimization.IsBinary (x i j)) ∧ Optimization.IsBinaryVec z) := rfl
@[simp, grind =] lemma isFixedFacCenterIPFeasible_iff {c : I → J → ℝ} {d C : ℕ} {F : Finset J}
    {cTemp : ℝ} {x : I → J → ℝ} {z : I → ℝ} : IsFixedFacCenterIPFeasible c d C F cTemp x z ↔
      IsFixedFacCenterLPFeasible c d C F cTemp x z ∧
        (∀ i j, Optimization.IsBinary (x i j)) ∧ Optimization.IsBinaryVec z := Iff.rfl

/-- Equivalence between Algorithm 3's constrained center-threshold LP and
`IsFixedFacConstrainedLPFeasible` with indicator edge capacities
`if c i j ≤ cTemp then 1 else 0`. -/
theorem center_cutoff_equiv_constrained (c : I → J → ℝ) (d C : ℕ) (F : Finset J)
    (cTemp : ℝ) (R : Q → Finset I) (lb ub : Q → ℕ) (allowed : I → ℝ)
    (x : I → J → ℝ) (z : I → ℝ) :
    (IsFixedFacCenterLPFeasible c d C F cTemp x z ∧
      (∀ i, z i ≤ allowed i) ∧ SatisfiesRegionalBounds R lb ub z) ↔
    IsFixedFacConstrainedLPFeasible d C F R lb ub allowed
      (fun i j ↦ @ite ℝ (c i j ≤ cTemp) (Classical.propDecidable _) 1 0) x z := by
  classical
  rw [isFixedFacCenterLPFeasible_iff, isFixedFacConstrainedLPFeasible_iff,
    isFixedFacMedianLPFeasible_iff]
  constructor
  · rintro ⟨⟨⟨hx, hz, hrow, hcapF, hzero, hzSum⟩, hcut⟩, hal, hreg⟩
    refine ⟨⟨hx, hz, hrow, hcapF, hzero, hzSum⟩, hal, fun i j ↦ ?_, hreg⟩
    split_ifs with hle <;> [exact (hx i j).2; rw [hcut i j (lt_of_not_ge hle)]]
  · rintro ⟨⟨hx, hz, hrow, hcapF, hzero, hzSum⟩, hal, hedge, hreg⟩
    refine ⟨⟨⟨hx, hz, hrow, hcapF, hzero, hzSum⟩, fun i j hgt ↦ ?_⟩, hal, hreg⟩
    have hle := hedge i j; simp only [not_le.mpr hgt, ↓reduceIte] at hle
    exact le_antisymm hle (hx i j).1

/-- Algorithm 3's center-threshold LP feasibility is equivalent to `IsFixedFacConstrainedLPFeasible`
with unit site availability, trivial single region `Finset.univ`, bounds `[0, d]`, and cutoff edge
capacities `if c i j ≤ cTemp then 1 else 0`. -/
theorem isFixedFacCenterLPFeasible_iff_constrained (c : I → J → ℝ) (d C : ℕ) (F : Finset J)
    (cTemp : ℝ) (x : I → J → ℝ) (z : I → ℝ) :
    IsFixedFacCenterLPFeasible c d C F cTemp x z ↔
      IsFixedFacConstrainedLPFeasible d C F (fun _ : Unit ↦ Finset.univ)
        (fun _ ↦ 0) (fun _ ↦ d) (fun _ ↦ 1)
        (fun i j ↦ @ite ℝ (c i j ≤ cTemp) (Classical.propDecidable _) 1 0) x z := by
  rw [← center_cutoff_equiv_constrained c d C F cTemp (fun _ : Unit ↦ Finset.univ)
    (fun _ ↦ 0) (fun _ ↦ d) (fun _ ↦ 1) x z]
  refine ⟨fun h ↦ ⟨h, fun i ↦ (Optimization.isUnitIntervalVec_iff.mp h.1.2.1 i).2, ?_⟩, fun h ↦ h.1⟩
  rw [satisfiesRegionalBounds_iff]; intro _; rw [h.1.2.2.2.2.2]; exact ⟨by simp, le_rfl⟩

/-- Algorithm 3's center-threshold IP feasibility is equivalent to
`IsFixedFacConstrainedIPFeasible` with cutoff edge capacities `if c i j ≤ cTemp then 1 else 0`. -/
theorem isFixedFacCenterIPFeasible_iff_constrained (c : I → J → ℝ) (d C : ℕ) (F : Finset J)
    (cTemp : ℝ) (x : I → J → ℝ) (z : I → ℝ) :
    IsFixedFacCenterIPFeasible c d C F cTemp x z ↔
      IsFixedFacConstrainedIPFeasible d C F (fun _ : Unit ↦ Finset.univ)
        (fun _ ↦ 0) (fun _ ↦ d) (fun _ ↦ 1)
        (fun i j ↦ @ite ℝ (c i j ≤ cTemp) (Classical.propDecidable _) 1 0) x z := by
  simp only [isFixedFacCenterIPFeasible_iff, isFixedFacConstrainedIPFeasible_iff,
    isFixedFacCenterLPFeasible_iff_constrained]
end Predicates

/-! ### Fixed-facility network flow construction -/

section NetworkDef

/-- Vertices of the fixed-facility demand-location network combining regional constraints (`src`,
`dummy`, `region q`) with candidate demand sites (`demand i`), candidate facility sites
(`fac j`), and terminal sink (`snk`). -/
inductive FixedFacVertex (Q : Type u) (I : Type v) (J : Type w) where
  | src | dummy | region (q : Q) | demand (i : I) | fac (j : J) | snk
  deriving DecidableEq

/-- Equivalence between `FixedFacVertex Q I J` and a standard nested sum type. -/
def fixedFacVertexEquiv (Q : Type u) (I : Type v) (J : Type w) :
    FixedFacVertex Q I J ≃ Unit ⊕ Unit ⊕ Q ⊕ I ⊕ J ⊕ Unit where
  toFun
    | .src => Sum.inl () | .dummy => Sum.inr (Sum.inl ())
    | .region q => Sum.inr (Sum.inr (Sum.inl q))
    | .demand i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
    | .fac j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    | .snk => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  invFun
    | Sum.inl _ => .src | Sum.inr (Sum.inl _) => .dummy
    | Sum.inr (Sum.inr (Sum.inl q)) => .region q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .demand i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => .fac j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => .snk
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | q | i | j | ⟨⟩ <;> rfl

/-- Canonical `Fintype` instance on `FixedFacVertex Q I J`. -/
instance instFintypeFixedFacVertex {Q : Type u} {I : Type v} {J : Type w}
    [Fintype Q] [Fintype I] [Fintype J] : Fintype (FixedFacVertex Q I J) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ Q ⊕ I ⊕ J ⊕ Unit) (fixedFacVertexEquiv Q I J).symm

/-- Directed arrows of the fixed-facility network. -/
inductive FixedFacHom (Q : Type u) (I : Type v) (J : Type w) :
    FixedFacVertex Q I J → FixedFacVertex Q I J → Type (max u v w) where
  | srcToReg (q : Q) : FixedFacHom Q I J .src (.region q)
  | srcToDummy : FixedFacHom Q I J .src .dummy
  | dummyToReg (q : Q) : FixedFacHom Q I J .dummy (.region q)
  | regToDem (q : Q) (i : I) : FixedFacHom Q I J (.region q) (.demand i)
  | demToFac (i : I) (j : J) : FixedFacHom Q I J (.demand i) (.fac j)
  | facToSnk (j : J) : FixedFacHom Q I J (.fac j) .snk

/-- Canonical `Fintype` instance on each hom type `FixedFacHom Q I J x y`. -/
instance instFintypeFixedFacHom {Q : Type u} {I : Type v} {J : Type w} :
    ∀ x y : FixedFacVertex Q I J, Fintype (FixedFacHom Q I J x y)
  | .src, .dummy =>
    Fintype.ofEquiv Unit ⟨fun _ ↦ .srcToDummy, fun _ ↦ (), fun _ ↦ rfl, fun e ↦ by cases e; rfl⟩
  | .src, .region q =>
    Fintype.ofEquiv Unit ⟨fun _ ↦ .srcToReg q, fun _ ↦ (), fun _ ↦ rfl, fun e ↦ by cases e; rfl⟩
  | .dummy, .region q =>
    Fintype.ofEquiv Unit ⟨fun _ ↦ .dummyToReg q, fun _ ↦ (), fun _ ↦ rfl, fun e ↦ by cases e; rfl⟩
  | .region q, .demand i =>
    Fintype.ofEquiv Unit ⟨fun _ ↦ .regToDem q i, fun _ ↦ (), fun _ ↦ rfl, fun e ↦ by cases e; rfl⟩
  | .demand i, .fac j =>
    Fintype.ofEquiv Unit ⟨fun _ ↦ .demToFac i j, fun _ ↦ (), fun _ ↦ rfl, fun e ↦ by cases e; rfl⟩
  | .fac j, .snk =>
    Fintype.ofEquiv Unit ⟨fun _ ↦ .facToSnk j, fun _ ↦ (), fun _ ↦ rfl, fun e ↦ by cases e; rfl⟩
  | .src, .src | .src, .demand _ | .src, .fac _ | .src, .snk | .dummy, .src | .dummy, .dummy
  | .dummy, .demand _ | .dummy, .fac _ | .dummy, .snk | .region _, .src | .region _, .dummy
  | .region _, .region _ | .region _, .fac _ | .region _, .snk | .demand _, .src
  | .demand _, .dummy | .demand _, .region _ | .demand _, .demand _ | .demand _, .snk
  | .fac _, .src | .fac _, .dummy | .fac _, .region _ | .fac _, .demand _ | .fac _, .fac _
  | .snk, .src | .snk, .dummy | .snk, .region _ | .snk, .demand _ | .snk, .fac _
  | .snk, .snk => ⟨∅, fun e ↦ nomatch e⟩

end NetworkDef

section HomCalculus
variable {Q : Type u} {I : Type v} {J : Type w} {K : Type*}

private theorem sum_fixedFacVertex [Fintype Q] [Fintype I] [Fintype J] [AddCommMonoid K]
    (φ : FixedFacVertex Q I J → K) :
    ∑ v : FixedFacVertex Q I J, φ v = φ .src + (φ .dummy + (∑ q : Q, φ (.region q) +
      (∑ i : I, φ (.demand i) + (∑ j : J, φ (.fac j) + φ .snk)))) := by
  rw [Fintype.sum_equiv (fixedFacVertexEquiv Q I J) φ
    (fun x ↦ φ ((fixedFacVertexEquiv Q I J).symm x)) (fun v ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, fixedFacVertexEquiv, Equiv.coe_fn_symm_mk]

private theorem sum_hom_unique [AddCommMonoid K] {x y : FixedFacVertex Q I J}
    (e₀ : FixedFacHom Q I J x y) (he : ∀ e : FixedFacHom Q I J x y, e = e₀)
    (g : FixedFacHom Q I J x y → K) : ∑ e, g e = g e₀ :=
  Fintype.sum_eq_single e₀ fun e h ↦ absurd (he e) h

private theorem sum_hom_zero [AddCommMonoid K] {x y : FixedFacVertex Q I J}
    (hempty : IsEmpty (FixedFacHom Q I J x y)) (g : FixedFacHom Q I J x y → K) : ∑ e, g e = 0 :=
  Finset.sum_eq_zero fun e _ ↦ hempty.elim e

private theorem sum_hom_zero_family {α : Type*} [Fintype α] [AddCommMonoid K]
    (u v : α → FixedFacVertex Q I J) (hempty : ∀ a, IsEmpty (FixedFacHom Q I J (u a) (v a)))
    (g : ∀ a, FixedFacHom Q I J (u a) (v a) → K) :
    ∑ a : α, ∑ e : FixedFacHom Q I J (u a) (v a), g a e = 0 :=
  Finset.sum_eq_zero fun a _ ↦ sum_hom_zero (hempty a) (g a)

private theorem sum_out_demand [Fintype Q] [Fintype I] [Fintype J] [AddCommMonoid K] (i : I)
    (g : ∀ w, FixedFacHom Q I J (.demand i) w → K) :
    ∑ w, ∑ e : FixedFacHom Q I J (.demand i) w, g w e = ∑ j : J, g (.fac j) (.demToFac i j) := by
  rw [sum_fixedFacVertex, sum_hom_zero (x := .demand i) (y := .src) ⟨fun e ↦ by cases e⟩,
    sum_hom_zero (x := .demand i) (y := .dummy) ⟨fun e ↦ by cases e⟩,
    sum_hom_zero_family (fun _ : Q ↦ .demand i) .region (fun _ ↦ ⟨fun e ↦ by cases e⟩),
    sum_hom_zero_family (fun _ : I ↦ .demand i) .demand (fun _ ↦ ⟨fun e ↦ by cases e⟩),
    sum_hom_zero (x := .demand i) (y := .snk) ⟨fun e ↦ by cases e⟩,
    Finset.sum_congr rfl fun j _ ↦ sum_hom_unique (.demToFac i j) (fun e ↦ by cases e; rfl) _]
  simp only [zero_add, add_zero]

section GroupExcess
variable [Fintype Q] [Fintype I] [Fintype J] [AddCommGroup K]
  (f : TauCeti.Assignment (FixedFacHom Q I J) K)

private theorem excessAt_fixedFac_src :
    TauCeti.excessAt f .src = -(f .srcToDummy + ∑ q : Q, f (.srcToReg q)) := by
  rw [TauCeti.excessAt_def, Finset.sum_eq_zero fun x _ ↦
    sum_hom_zero (x := x) (y := .src) ⟨fun e ↦ by cases e⟩ _, sum_fixedFacVertex,
    sum_hom_unique .srcToDummy (fun e ↦ by cases e; rfl) _,
    sum_hom_zero (x := .src) (y := .src) ⟨fun e ↦ by cases e⟩,
    sum_hom_zero_family (fun _ : I ↦ .src) .demand (fun _ ↦ ⟨fun e ↦ by cases e⟩),
    sum_hom_zero_family (fun _ : J ↦ .src) .fac (fun _ ↦ ⟨fun e ↦ by cases e⟩),
    sum_hom_zero (x := .src) (y := .snk) ⟨fun e ↦ by cases e⟩,
    Finset.sum_congr rfl fun q _ ↦ sum_hom_unique (.srcToReg q) (fun e ↦ by cases e; rfl) _]
  abel

private theorem excessAt_fixedFac_dummy :
    TauCeti.excessAt f .dummy = f .srcToDummy - ∑ q : Q, f (.dummyToReg q) := by
  rw [TauCeti.excessAt_def,
    Fintype.sum_eq_single .src fun x hx ↦ sum_hom_zero ⟨fun e ↦ by cases e; exact hx rfl⟩ _,
    sum_hom_unique .srcToDummy (fun e ↦ by cases e; rfl) _, sum_fixedFacVertex,
    sum_hom_zero (x := .dummy) (y := .src) ⟨fun e ↦ by cases e⟩,
    sum_hom_zero (x := .dummy) (y := .dummy) ⟨fun e ↦ by cases e⟩,
    sum_hom_zero_family (fun _ : I ↦ .dummy) .demand (fun _ ↦ ⟨fun e ↦ by cases e⟩),
    sum_hom_zero_family (fun _ : J ↦ .dummy) .fac (fun _ ↦ ⟨fun e ↦ by cases e⟩),
    sum_hom_zero (x := .dummy) (y := .snk) ⟨fun e ↦ by cases e⟩,
    Finset.sum_congr rfl fun q _ ↦ sum_hom_unique (.dummyToReg q) (fun e ↦ by cases e; rfl) _]
  abel

private theorem excessAt_fixedFac_region (q : Q) : TauCeti.excessAt f (.region q) =
    (f (.srcToReg q) + f (.dummyToReg q)) - ∑ i : I, f (.regToDem q i) := by
  rw [TauCeti.excessAt_def, Fintype.sum_eq_add .src .dummy (by simp) fun x hx ↦
    sum_hom_zero ⟨fun e ↦ by cases e <;> [exact hx.1 rfl; exact hx.2 rfl]⟩ _,
    sum_hom_unique (.srcToReg q) (fun e ↦ by cases e; rfl) _,
    sum_hom_unique (.dummyToReg q) (fun e ↦ by cases e; rfl) _, sum_fixedFacVertex,
    sum_hom_zero (x := .region q) (y := .src) ⟨fun e ↦ by cases e⟩,
    sum_hom_zero (x := .region q) (y := .dummy) ⟨fun e ↦ by cases e⟩,
    sum_hom_zero_family (fun _ : Q ↦ .region q) .region (fun _ ↦ ⟨fun e ↦ by cases e⟩),
    sum_hom_zero_family (fun _ : J ↦ .region q) .fac (fun _ ↦ ⟨fun e ↦ by cases e⟩),
    sum_hom_zero (x := .region q) (y := .snk) ⟨fun e ↦ by cases e⟩,
    Finset.sum_congr rfl fun i _ ↦ sum_hom_unique (.regToDem q i) (fun e ↦ by cases e; rfl) _]
  abel

private theorem excessAt_fixedFac_demand (i : I) : TauCeti.excessAt f (.demand i) =
    (∑ q : Q, f (.regToDem q i)) - ∑ j : J, f (.demToFac i j) := by
  rw [TauCeti.excessAt_def, sum_out_demand i (fun _ e ↦ f e), sum_fixedFacVertex,
    sum_hom_zero (x := .src) (y := .demand i) ⟨fun e ↦ by cases e⟩,
    sum_hom_zero (x := .dummy) (y := .demand i) ⟨fun e ↦ by cases e⟩,
    sum_hom_zero_family .demand (fun _ : I ↦ .demand i) (fun _ ↦ ⟨fun e ↦ by cases e⟩),
    sum_hom_zero_family .fac (fun _ : J ↦ .demand i) (fun _ ↦ ⟨fun e ↦ by cases e⟩),
    sum_hom_zero (x := .snk) (y := .demand i) ⟨fun e ↦ by cases e⟩,
    Finset.sum_congr rfl fun q _ ↦ sum_hom_unique (.regToDem q i) (fun e ↦ by cases e; rfl) _]
  abel

private theorem excessAt_fixedFac_fac (j : J) :
    TauCeti.excessAt f (.fac j) = (∑ i : I, f (.demToFac i j)) - f (.facToSnk j) := by
  rw [TauCeti.excessAt_def]
  have hout : ∑ w, ∑ e : FixedFacHom Q I J (.fac j) w, f e = f (.facToSnk j) := by
    rw [Fintype.sum_eq_single .snk fun w hw ↦ sum_hom_zero ⟨fun e ↦ by cases e; exact hw rfl⟩ _,
      sum_hom_unique (.facToSnk j) (fun e ↦ by cases e; rfl) _]
  rw [hout, sum_fixedFacVertex, sum_hom_zero (x := .src) (y := .fac j) ⟨fun e ↦ by cases e⟩,
    sum_hom_zero (x := .dummy) (y := .fac j) ⟨fun e ↦ by cases e⟩,
    sum_hom_zero_family .region (fun _ : Q ↦ .fac j) (fun _ ↦ ⟨fun e ↦ by cases e⟩),
    sum_hom_zero_family .fac (fun _ : J ↦ .fac j) (fun _ ↦ ⟨fun e ↦ by cases e⟩),
    sum_hom_zero (x := .snk) (y := .fac j) ⟨fun e ↦ by cases e⟩,
    Finset.sum_congr rfl fun i _ ↦ sum_hom_unique (.demToFac i j) (fun e ↦ by cases e; rfl) _]
  abel

private theorem excessAt_fixedFac_snk :
    TauCeti.excessAt f .snk = ∑ j : J, f (.facToSnk j) := by
  rw [TauCeti.excessAt_def]
  have hout : ∑ w, ∑ e : FixedFacHom Q I J .snk w, f e = 0 :=
    Finset.sum_eq_zero fun w _ ↦ sum_hom_zero ⟨fun e ↦ by cases e⟩ _
  rw [hout, sub_zero, sum_fixedFacVertex,
    sum_hom_zero (x := .src) (y := .snk) ⟨fun e ↦ by cases e⟩,
    sum_hom_zero (x := .dummy) (y := .snk) ⟨fun e ↦ by cases e⟩,
    sum_hom_zero_family .region (fun _ : Q ↦ .snk) (fun _ ↦ ⟨fun e ↦ by cases e⟩),
    sum_hom_zero_family .demand (fun _ : I ↦ .snk) (fun _ ↦ ⟨fun e ↦ by cases e⟩),
    sum_hom_zero (x := .snk) (y := .snk) ⟨fun e ↦ by cases e⟩,
    Finset.sum_congr rfl fun j _ ↦ sum_hom_unique (.facToSnk j) (fun e ↦ by cases e; rfl) _]
  abel
end GroupExcess
end HomCalculus

section NetworkCapAndCost

/-- Capacity assignment for the fixed-facility network flow formulation. -/
def fixedFacCap {Q : Type u} {I : Type v} {J : Type w}
    [Fintype Q] [DecidableEq I] [DecidableEq J]
    (d C : ℕ) (F : Finset J) (R : Q → Finset I) (lb ub : Q → ℕ)
    (allowed : I → ℝ) (edgeCap : I → J → ℝ) : TauCeti.Assignment (FixedFacHom Q I J) ℝ
  | _, _, .srcToReg q => (lb q : ℝ)
  | _, _, .srcToDummy => (d : ℝ) - ∑ q : Q, (lb q : ℝ)
  | _, _, .dummyToReg q => (ub q : ℝ) - (lb q : ℝ)
  | _, _, .regToDem q i => if i ∈ R q then allowed i else 0
  | _, _, .demToFac i j => if j ∈ F then edgeCap i j else 0
  | _, _, .facToSnk j => if j ∈ F then (C : ℝ) else 0

section CapEval
variable {Q : Type u} {I : Type v} {J : Type w} [Fintype Q] [DecidableEq I] [DecidableEq J]
  (d C : ℕ) (F : Finset J) (R : Q → Finset I) (lb ub : Q → ℕ)
  (allowed : I → ℝ) (edgeCap : I → J → ℝ)
@[simp, grind =] theorem fixedFacCap_srcToReg (q : Q) :
    fixedFacCap d C F R lb ub allowed edgeCap (.srcToReg q) = (lb q : ℝ) := rfl
@[simp, grind =] theorem fixedFacCap_srcToDummy :
    fixedFacCap d C F R lb ub allowed edgeCap .srcToDummy = (d : ℝ) - ∑ q : Q, (lb q : ℝ) := rfl
@[simp, grind =] theorem fixedFacCap_dummyToReg (q : Q) :
    fixedFacCap d C F R lb ub allowed edgeCap (.dummyToReg q) = (ub q : ℝ) - (lb q : ℝ) := rfl
@[simp, grind =] theorem fixedFacCap_regToDem (q : Q) (i : I) :
    fixedFacCap d C F R lb ub allowed edgeCap (.regToDem q i) =
      if i ∈ R q then allowed i else 0 := rfl
@[simp, grind =] theorem fixedFacCap_demToFac (i : I) (j : J) :
    fixedFacCap d C F R lb ub allowed edgeCap (.demToFac i j) =
      if j ∈ F then edgeCap i j else 0 := rfl
@[simp, grind =] theorem fixedFacCap_facToSnk (j : J) :
    fixedFacCap d C F R lb ub allowed edgeCap (.facToSnk j) =
      if j ∈ F then (C : ℝ) else 0 := rfl
end CapEval

/-- The capacities of `fixedFacCap` are nonnegative whenever `∑ q, lb q ≤ d`, `lb q ≤ ub q`,
`0 ≤ allowed i`, and `0 ≤ edgeCap i j`. -/
theorem fixedFacCap_nonneg {Q : Type u} {I : Type v} {J : Type w}
    [Fintype Q] [DecidableEq I] [DecidableEq J]
    {d C : ℕ} (F : Finset J) (R : Q → Finset I) {lb ub : Q → ℕ}
    {allowed : I → ℝ} {edgeCap : I → J → ℝ}
    (hlb : ∑ q : Q, lb q ≤ d) (hlbub : ∀ q, lb q ≤ ub q)
    (hallowed : ∀ i, 0 ≤ allowed i) (hedgeCap : ∀ i j, 0 ≤ edgeCap i j) :
    0 ≤ fixedFacCap d C F R lb ub allowed edgeCap := by
  intro x y e; change (0 : ℝ) ≤ fixedFacCap d C F R lb ub allowed edgeCap e
  cases e with
  | srcToReg q => exact Nat.cast_nonneg _
  | srcToDummy => rw [fixedFacCap_srcToDummy, sub_nonneg]; exact_mod_cast hlb
  | dummyToReg q => rw [fixedFacCap_dummyToReg, sub_nonneg]; exact_mod_cast hlbub q
  | regToDem q i => rw [fixedFacCap_regToDem]; split_ifs <;> [exact hallowed i; exact le_rfl]
  | demToFac i j => rw [fixedFacCap_demToFac]; split_ifs <;> [exact hedgeCap i j; exact le_rfl]
  | facToSnk j => rw [fixedFacCap_facToSnk]; split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]

/-- Edge cost assignment for the fixed-facility network (`c i j` on `demToFac`, `0` elsewhere). -/
def fixedFacCost {Q : Type u} {I : Type v} {J : Type w} (c : I → J → ℝ) :
    TauCeti.Assignment (FixedFacHom Q I J) ℝ
  | _, _, .demToFac i j => c i j
  | _, _, _ => 0

/-- Prescribed vertex excess vector for `d` units of demand routed from `src` to `snk`. -/
def fixedFacExcess {Q : Type u} {I : Type v} {J : Type w} (d : ℕ) :
    FixedFacVertex Q I J → ℝ
  | .src => -(d : ℝ) | .snk => (d : ℝ) | _ => 0

section CostExcessEval
variable {Q : Type u} {I : Type v} {J : Type w} (c : I → J → ℝ) (d : ℕ)
@[simp, grind =] theorem fixedFacCost_srcToReg (q : Q) :
    fixedFacCost (Q := Q) c (.srcToReg q) = 0 := rfl
@[simp, grind =] theorem fixedFacCost_srcToDummy :
    fixedFacCost (Q := Q) (I := I) (J := J) c .srcToDummy = 0 := rfl
@[simp, grind =] theorem fixedFacCost_dummyToReg (q : Q) :
    fixedFacCost (Q := Q) (I := I) (J := J) c (.dummyToReg q) = 0 := rfl
@[simp, grind =] theorem fixedFacCost_regToDem (q : Q) (i : I) :
    fixedFacCost (Q := Q) (J := J) c (.regToDem q i) = 0 := rfl
@[simp, grind =] theorem fixedFacCost_demToFac (i : I) (j : J) :
    fixedFacCost (Q := Q) c (.demToFac i j) = c i j := rfl
@[simp, grind =] theorem fixedFacCost_facToSnk (j : J) :
    fixedFacCost (Q := Q) (I := I) c (.facToSnk j) = 0 := rfl
@[simp, grind =] theorem fixedFacExcess_src :
    fixedFacExcess (Q := Q) (I := I) (J := J) d .src = -(d : ℝ) := rfl
@[simp, grind =] theorem fixedFacExcess_dummy :
    fixedFacExcess (Q := Q) (I := I) (J := J) d .dummy = 0 := rfl
@[simp, grind =] theorem fixedFacExcess_region (q : Q) :
    fixedFacExcess (Q := Q) (I := I) (J := J) d (.region q) = 0 := rfl
@[simp, grind =] theorem fixedFacExcess_demand (i : I) :
    fixedFacExcess (Q := Q) (I := I) (J := J) d (.demand i) = 0 := rfl
@[simp, grind =] theorem fixedFacExcess_fac (j : J) :
    fixedFacExcess (Q := Q) (I := I) (J := J) d (.fac j) = 0 := rfl
@[simp, grind =] theorem fixedFacExcess_snk :
    fixedFacExcess (Q := Q) (I := I) (J := J) d .snk = (d : ℝ) := rfl
end CostExcessEval

/-- The network assignment cost under `fixedFacCost c` equals `medianObj c`. -/
theorem assignmentCost_fixedFacCost {Q : Type u} {I : Type v} {J : Type w}
    [Fintype Q] [Fintype I] [Fintype J]
    (c : I → J → ℝ) (f : TauCeti.Assignment (FixedFacHom Q I J) ℝ) :
    TauCeti.assignmentCost (fixedFacCost c) f =
      medianObj c (fun i j ↦ f (.demToFac i j)) := by
  rw [TauCeti.assignmentCost_def, medianObj_apply, sum_fixedFacVertex]
  have hzero_row : ∀ u : FixedFacVertex Q I J, (∀ i : I, u ≠ .demand i) →
      ∑ v, ∑ e : FixedFacHom Q I J u v, f e • fixedFacCost (Q := Q) c e = 0 := fun u hu ↦
    Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun e _ ↦ by
      cases e with
      | srcToReg _ | srcToDummy | dummyToReg _ | regToDem _ _ | facToSnk _ => simp
      | demToFac i _ => exact absurd rfl (hu i)
  rw [hzero_row .src (by simp), hzero_row .dummy (by simp),
    Finset.sum_eq_zero (fun q _ ↦ hzero_row (.region q) (by simp)),
    Finset.sum_eq_zero (fun j _ ↦ hzero_row (.fac j) (by simp)), hzero_row .snk (by simp)]
  simp only [zero_add, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_out_demand i (fun _ e ↦ f e • fixedFacCost (Q := Q) c e)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [fixedFacCost_demToFac, smul_eq_mul, mul_comm]
end NetworkCapAndCost

section FlowEquivalence

/-- Every prescribed-excess flow of value `d` in `fixedFacCap` saturates all edges leaving `src`. -/
theorem fixedFacFlow_source_saturated {Q : Type u} {I : Type v} {J : Type w}
    [Fintype Q] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {d C : ℕ} {F : Finset J} {R : Q → Finset I} {lb ub : Q → ℕ}
    {allowed : I → ℝ} {edgeCap : I → J → ℝ}
    (f : TauCeti.ExcessFlow 0 (fixedFacCap d C F R lb ub allowed edgeCap) (fixedFacExcess d)) :
    (∀ q : Q, f.val (.srcToReg q) = (lb q : ℝ)) ∧
      f.val .srcToDummy = (d : ℝ) - ∑ q : Q, (lb q : ℝ) := by
  have hsrc : TauCeti.excessAt f.val .src = -(d : ℝ) := by
    rw [f.excessAt_eq .src, fixedFacExcess_src]
  rw [excessAt_fixedFac_src] at hsrc
  have hslack_dummy : 0 ≤ ((d : ℝ) - ∑ q : Q, (lb q : ℝ)) - f.val .srcToDummy :=
    sub_nonneg.mpr (by simpa using f.mem_Icc.2 _ _ .srcToDummy)
  have hslack_reg : ∀ q : Q, 0 ≤ (lb q : ℝ) - f.val (.srcToReg q) := fun q ↦
    sub_nonneg.mpr (by simpa using f.mem_Icc.2 _ _ (.srcToReg q))
  have hslack_sum : (((d : ℝ) - ∑ q : Q, (lb q : ℝ)) - f.val .srcToDummy) +
      ∑ q : Q, ((lb q : ℝ) - f.val (.srcToReg q)) = 0 := by rw [Finset.sum_sub_distrib]; linarith
  have hreg_nonneg : 0 ≤ ∑ q : Q, ((lb q : ℝ) - f.val (.srcToReg q)) :=
    Finset.sum_nonneg fun q _ ↦ hslack_reg q
  have hr_zero : ∑ q : Q, ((lb q : ℝ) - f.val (.srcToReg q)) = 0 := by linarith
  refine ⟨fun q ↦ ?_, by linarith⟩
  linarith [(Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hslack_reg r).mp hr_zero q
    (Finset.mem_univ q)]

private lemma isBinary_of_mem_zmultiples_of_Icc {x : ℝ}
    (hx_mem : x ∈ AddSubgroup.zmultiples (1 : ℝ)) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Optimization.IsBinary x := by
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx_mem
  simp only [zsmul_eq_mul, mul_one] at hx0 hx1 ⊢
  have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast hx0
  have hk1 : k ≤ (1 : ℤ) := by exact_mod_cast hx1
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · rw [Int.cast_zero]; exact Optimization.isBinary_zero
  · rw [Int.cast_one]; exact Optimization.isBinary_one

/-- Extraction from fixed-facility network flows to constrained LP solutions (and binary IP
solutions when `f.val` lies in `AddSubgroup.zmultiples (1 : ℝ)`). -/
theorem excessFlow_to_constrainedLP {Q : Type u} {I : Type v} {J : Type w}
    [Fintype Q] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {d C : ℕ} {F : Finset J} {R : Q → Finset I} {lb ub : Q → ℕ}
    {allowed : I → ℝ} {edgeCap : I → J → ℝ} (c : I → J → ℝ)
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R) (hcov : ∀ i, ∃ q, i ∈ R q)
    (hallowed : ∀ i, allowed i ≤ 1)
    (hedgeCap_nonneg : ∀ i j, 0 ≤ edgeCap i j) (hedgeCap_le : ∀ i j, edgeCap i j ≤ 1)
    (f : TauCeti.ExcessFlow 0 (fixedFacCap d C F R lb ub allowed edgeCap) (fixedFacExcess d)) :
    let x : I → J → ℝ := fun i j ↦ f.val (.demToFac i j)
    let z : I → ℝ := fun i ↦ ∑ j : J, x i j
    IsFixedFacConstrainedLPFeasible d C F R lb ub allowed edgeCap x z ∧
      medianObj c x = TauCeti.assignmentCost (fixedFacCost c) f.val ∧
      ((∀ ⦃u v : FixedFacVertex Q I J⦄ (e : FixedFacHom Q I J u v),
        f.val e ∈ AddSubgroup.zmultiples (1 : ℝ)) →
        IsFixedFacConstrainedIPFeasible d C F R lb ub allowed edgeCap x z) := by
  intro x z; have hsat := fixedFacFlow_source_saturated f
  have hx_nonneg : ∀ i j, 0 ≤ x i j := fun i j ↦ f.mem_Icc.1 _ _ (.demToFac i j)
  have hx_edgeCap : ∀ i j, x i j ≤ edgeCap i j := fun i j ↦ by
    by_cases hj : j ∈ F
    · simpa [x, hj] using f.mem_Icc.2 _ _ (.demToFac i j)
    · rw [le_antisymm (by simpa [hj] using f.mem_Icc.2 _ _ (.demToFac i j)) (hx_nonneg i j)]
      exact hedgeCap_nonneg i j
  have hx_le_one : ∀ i j, x i j ≤ 1 := fun i j ↦ (hx_edgeCap i j).trans (hedgeCap_le i j)
  have hreg_dem_out : ∀ q i, i ∉ R q → f.val (.regToDem q i) = 0 := fun q i hi ↦
    le_antisymm (by simpa [hi] using f.mem_Icc.2 _ _ (.regToDem q i))
      (f.mem_Icc.1 _ _ (.regToDem q i))
  have hdem_conserve : ∀ i, ∑ q : Q, f.val (.regToDem q i) = z i := fun i ↦ by
    have hcon := f.excessAt_eq (.demand i)
    rw [excessAt_fixedFac_demand, fixedFacExcess_demand] at hcon; exact sub_eq_zero.mp hcon
  have hreg_dem_mem : ∀ q i, i ∈ R q → f.val (.regToDem q i) = z i := fun q i hi ↦ by
    rw [← hdem_conserve i, Finset.sum_eq_single q (fun q' _ hne ↦ hreg_dem_out q' i fun hi' ↦
        Finset.disjoint_left.mp (hdisj (Set.mem_univ q') (Set.mem_univ q) hne) hi' hi)
      (fun h ↦ absurd (Finset.mem_univ q) h)]
  have hz_nonneg : ∀ i, 0 ≤ z i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hx_nonneg i j
  have hz_allowed : ∀ i, z i ≤ allowed i := fun i ↦ by
    obtain ⟨q, hq⟩ := hcov i; rw [← hreg_dem_mem q i hq]
    simpa [hq] using f.mem_Icc.2 _ _ (.regToDem q i)
  have hz_unit : Optimization.IsUnitIntervalVec z :=
    Optimization.isUnitIntervalVec_iff.mpr fun i ↦ ⟨hz_nonneg i, (hz_allowed i).trans (hallowed i)⟩
  have hfac_conserve : ∀ j, ∑ i : I, x i j = f.val (.facToSnk j) := fun j ↦ by
    have hcon := f.excessAt_eq (.fac j)
    rw [excessAt_fixedFac_fac, fixedFacExcess_fac] at hcon; exact sub_eq_zero.mp hcon
  have hz_sum : ∑ i : I, z i = (d : ℝ) := by
    have hsnk := f.excessAt_eq .snk; rw [excessAt_fixedFac_snk, fixedFacExcess_snk] at hsnk
    exact Finset.sum_comm.trans ((Finset.sum_congr rfl fun j _ ↦ hfac_conserve j).trans hsnk)
  have hreg_bounds : SatisfiesRegionalBounds R lb ub z := fun q ↦ by
    have hcon := f.excessAt_eq (.region q)
    rw [excessAt_fixedFac_region, fixedFacExcess_region] at hcon
    have hsum_reg : ∑ i : I, f.val (.regToDem q i) = ∑ i ∈ R q, z i :=
      (Finset.sum_subset (Finset.subset_univ (R q)) fun i _ hi ↦ hreg_dem_out q i hi).symm.trans
        (Finset.sum_congr rfl fun i hi ↦ hreg_dem_mem q i hi)
    have hflow_q : (lb q : ℝ) + f.val (.dummyToReg q) = ∑ i ∈ R q, z i := by
      rw [← hsat.1 q, ← hsum_reg]; linarith
    have hdummy_nonneg : 0 ≤ f.val (.dummyToReg q) := f.mem_Icc.1 _ _ (.dummyToReg q)
    have hdummy_le : f.val (.dummyToReg q) ≤ (ub q : ℝ) - (lb q : ℝ) := by
      simpa using f.mem_Icc.2 _ _ (.dummyToReg q)
    exact ⟨by linarith, by linarith⟩
  have hLP : IsFixedFacConstrainedLPFeasible d C F R lb ub allowed edgeCap x z :=
    ⟨⟨fun i j ↦ ⟨hx_nonneg i j, hx_le_one i j⟩, hz_unit, fun _ ↦ rfl,
      fun j hj ↦ by rw [hfac_conserve j]; simpa [hj] using f.mem_Icc.2 _ _ (.facToSnk j),
      fun j hj ↦ by
        rw [hfac_conserve j]
        exact le_antisymm (by simpa [hj] using f.mem_Icc.2 _ _ (.facToSnk j))
          (f.mem_Icc.1 _ _ (.facToSnk j)),
      hz_sum⟩, hz_allowed, hx_edgeCap, hreg_bounds⟩
  exact ⟨hLP, (assignmentCost_fixedFacCost c f.val).symm, fun hf_int ↦ ⟨hLP,
    fun i j ↦ isBinary_of_mem_zmultiples_of_Icc (hf_int (.demToFac i j))
      (hx_nonneg i j) (hx_le_one i j),
    Optimization.isBinaryVec_iff.mpr fun i ↦ isBinary_of_mem_zmultiples_of_Icc
      (sum_mem fun j _ ↦ hf_int (.demToFac i j)) (hz_nonneg i)
      ((Optimization.isUnitIntervalVec_iff.mp hz_unit i).2)⟩⟩

/-- Explicit prescribed-excess flow construction lifting a constrained fixed-facility LP solution
`(x, z)` into `TauCeti.ExcessFlow 0 (fixedFacCap ...) (fixedFacExcess d)`. -/
def mkFixedFacExcessFlow {Q : Type u} {I : Type v} {J : Type w}
    [Fintype Q] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {d C : ℕ} {F : Finset J} {R : Q → Finset I} {lb ub : Q → ℕ}
    {allowed : I → ℝ} {edgeCap : I → J → ℝ} {x : I → J → ℝ} {z : I → ℝ}
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R) (hcov : ∀ i, ∃ q, i ∈ R q)
    (hFeas : IsFixedFacConstrainedLPFeasible d C F R lb ub allowed edgeCap x z) :
    TauCeti.ExcessFlow 0 (fixedFacCap d C F R lb ub allowed edgeCap) (fixedFacExcess d) :=
  let fFun : TauCeti.Assignment (FixedFacHom Q I J) ℝ
    | _, _, .srcToReg q => (lb q : ℝ) | _, _, .srcToDummy => (d : ℝ) - ∑ q : Q, (lb q : ℝ)
    | _, _, .dummyToReg q => (∑ i ∈ R q, z i) - (lb q : ℝ)
    | _, _, .regToDem q i => if i ∈ R q then z i else 0
    | _, _, .demToFac i j => x i j | _, _, .facToSnk j => ∑ i : I, x i j
  have hsum_biUnion : ∑ q : Q, ∑ i ∈ R q, z i = (d : ℝ) := by
    have hdisj' : ((Finset.univ : Finset Q) : Set Q).PairwiseDisjoint R := by simpa using hdisj
    rw [← Finset.sum_biUnion hdisj', ← hFeas.1.2.2.2.2.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
      let ⟨q, hq⟩ := hcov i; absurd (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, hq⟩) hi
  have hlb_sum : ∑ q : Q, (lb q : ℝ) ≤ (d : ℝ) :=
    (Finset.sum_le_sum fun q _ ↦ (hFeas.2.2.2 q).1).trans_eq hsum_biUnion
  { val := fFun
    property := by
      have hzU := Optimization.isUnitIntervalVec_iff.mp hFeas.1.2.1
      refine ⟨⟨fun u v e ↦ ?_, fun u v e ↦ ?_⟩, funext fun v ↦ ?_⟩
      · cases e with
        | srcToReg q => exact Nat.cast_nonneg _
        | srcToDummy => exact sub_nonneg.mpr hlb_sum
        | dummyToReg q => exact sub_nonneg.mpr (hFeas.2.2.2 q).1
        | regToDem q i => dsimp only [fFun]; split_ifs <;> [exact (hzU i).1; exact le_rfl]
        | demToFac i j => exact (hFeas.1.1 i j).1
        | facToSnk j => exact Finset.sum_nonneg fun i _ ↦ (hFeas.1.1 i j).1
      · cases e with
        | srcToReg q => exact le_rfl
        | srcToDummy => exact le_rfl
        | dummyToReg q => exact sub_le_sub_right (hFeas.2.2.2 q).2 _
        | regToDem q i =>
          dsimp only [fFun]; rw [fixedFacCap_regToDem]
          split_ifs <;> [exact hFeas.2.1 i; exact le_rfl]
        | demToFac i j =>
          dsimp only [fFun]; rw [fixedFacCap_demToFac]; split_ifs with hj
          · exact hFeas.2.2.1 i j
          · exact (hFeas.1.2.2.2.2.1 j hj) ▸
              Finset.single_le_sum (fun i' _ ↦ (hFeas.1.1 i' j).1) (Finset.mem_univ i)
        | facToSnk j =>
          dsimp only [fFun]; rw [fixedFacCap_facToSnk]
          split_ifs with hj <;> [exact hFeas.1.2.2.2.1 j hj; exact (hFeas.1.2.2.2.2.1 j hj).le]
      · cases v with
        | src => rw [excessAt_fixedFac_src, fixedFacExcess_src]; dsimp only [fFun]; ring
        | dummy =>
          rw [excessAt_fixedFac_dummy, fixedFacExcess_dummy]
          dsimp only [fFun]; rw [Finset.sum_sub_distrib, hsum_biUnion]; ring
        | region q =>
          rw [excessAt_fixedFac_region, fixedFacExcess_region]; dsimp only [fFun]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; ring
        | demand i =>
          rw [excessAt_fixedFac_demand, fixedFacExcess_demand]; dsimp only [fFun]
          obtain ⟨q, hq⟩ := hcov i
          rw [Finset.sum_eq_single q (fun q' _ hne ↦ by
              have hnot : i ∉ R q' := fun hq' ↦
                Finset.disjoint_left.mp (hdisj (Set.mem_univ q') (Set.mem_univ q) hne) hq' hq
              simp [hnot]) (fun h ↦ absurd (Finset.mem_univ q) h)]
          simp only [hq, ↓reduceIte, hFeas.1.2.2.1 i, sub_self]
        | fac j => rw [excessAt_fixedFac_fac, fixedFacExcess_fac]; exact sub_self _
        | snk =>
          rw [excessAt_fixedFac_snk, fixedFacExcess_snk]; dsimp only [fFun]
          exact Finset.sum_comm.trans ((Finset.sum_congr rfl fun i _ ↦ hFeas.1.2.2.1 i).trans
            hFeas.1.2.2.2.2.2) }

@[simp, grind =] theorem mkFixedFacExcessFlow_demToFac {Q : Type u} {I : Type v} {J : Type w}
    [Fintype Q] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {d C : ℕ} {F : Finset J} {R : Q → Finset I} {lb ub : Q → ℕ}
    {allowed : I → ℝ} {edgeCap : I → J → ℝ} {x : I → J → ℝ} {z : I → ℝ}
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R) (hcov : ∀ i, ∃ q, i ∈ R q)
    (hFeas : IsFixedFacConstrainedLPFeasible d C F R lb ub allowed edgeCap x z) (i : I) (j : J) :
    (mkFixedFacExcessFlow hdisj hcov hFeas).val (.demToFac i j) = x i j := rfl

/-- Conversely, under pairwise disjoint covering regions `R`, every constrained fixed-facility LP
solution `(x, z)` lifts to a `TauCeti.ExcessFlow` with identical objective cost. -/
theorem constrainedLP_to_excessFlow {Q : Type u} {I : Type v} {J : Type w}
    [Fintype Q] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {d C : ℕ} {F : Finset J} {R : Q → Finset I} {lb ub : Q → ℕ}
    {allowed : I → ℝ} {edgeCap : I → J → ℝ} (c : I → J → ℝ) {x : I → J → ℝ} {z : I → ℝ}
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R) (hcov : ∀ i, ∃ q, i ∈ R q)
    (hFeas : IsFixedFacConstrainedLPFeasible d C F R lb ub allowed edgeCap x z) :
    ∃ f : TauCeti.ExcessFlow 0 (fixedFacCap d C F R lb ub allowed edgeCap) (fixedFacExcess d),
      (∀ i j, f.val (.demToFac i j) = x i j) ∧
      TauCeti.assignmentCost (fixedFacCost c) f.val = medianObj c x :=
  ⟨mkFixedFacExcessFlow hdisj hcov hFeas, fun _ _ ↦ rfl, by
    rw [assignmentCost_fixedFacCost]; simp only [mkFixedFacExcessFlow_demToFac]⟩
end FlowEquivalence


end Papers.arxiv_2211_12587
