module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Alberto Ravagnani,
   Emina Soljanin, "Dual-Code Bounds on Multiple Concurrent (Local) Data Recovery",
   arXiv:2201.07503 (v2), https://arxiv.org/abs/2201.07503. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ServiceRate.Region
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Distributed Coded Recovery Systems and Minimal Recovery Sets

This module formalizes Section 2 and Section 3 of Alfarano, Ravagnani, and Soljanin
(`arXiv:2201.07503v2`), defining recovery `G`-systems, feasible rate allocations, and the service
rate region `Λ(R, μ)` on canonical `TauCeti` linear-code recovery carriers, establishing linear
capacity scaling, monotonicity under recovery-system inclusion, and invariance of the service rate
region when restricting from all recovery sets to minimal recovery sets.

## Main declarations

- `Papers.arxiv_2201_07503.RecoverySystem`: recovery `G`-system `R = (R_1, ..., R_k)` of
  nonempty families of recovery sets.
- `Papers.arxiv_2201_07503.allRecoverySystem`, `Papers.arxiv_2201_07503.minRecoverySystem`:
  the canonical recovery `G`-systems `R^{all}` and `R^{min}` for a full-row-rank matrix `G`.
- `Papers.arxiv_2201_07503.FeasibleAllocation`,
  `Papers.arxiv_2201_07503.serviceRateRegionOfSystem`: feasible request-rate allocations and
  service rate region `Λ(R, μ)`.
- `Papers.arxiv_2201_07503.serviceRateRegionOfSystem_allRecoverySystem_eq`,
  `Papers.arxiv_2201_07503.serviceRateRegionOfSystem_minRecoverySystem_eq`: identification of
  `Λ(R^{all}, μ)` and `Λ(R^{min}, μ)` with `TauCeti.allRecoveryServiceRateRegion` and
  `TauCeti.serviceRateRegion`.
- `Papers.arxiv_2201_07503.serviceRateRegionOfSystem_smul_one`: capacity scaling
  `Λ(R, μ) = μ • Λ(R, 1)` for `μ > 0`.
- `Papers.arxiv_2201_07503.serviceRateRegionOfSystem_mono`,
  `Papers.arxiv_2201_07503.serviceRateRegionOfSystem_minRecoverySystem_eq_all`: subsystem
  monotonicity and equality `Λ(R^{min}, μ) = Λ(R^{all}, μ)`.

## Source correspondence

- `forarxiv.tex` (`arXiv:2201.07503v2`):
  - Section 2, Definition 2.2: `TauCeti.IsRecoverySet`, `allRecoverySetFinset`,
    `isRecoverySet_univ_of_rank_eq`.
  - Section 2, Definition 2.4 (recovery `G`-system): `RecoverySystem`, `allRecoverySystem`.
  - Section 2, Definition 2.5: `FeasibleAllocation`, `serviceRateRegionOfSystem`.
  - Section 2, Remark 2.6: `serviceRateRegionOfSystem_smul_one`.
  - Section 3, Proposition 3.1: `serviceRateRegionOfSystem_mono`,
    `serviceRateRegionOfSystem_subset_all`.
  - Section 3, Definition 3.2 & Proposition 3.3: `minRecoverySetFinset`, `minRecoverySystem`,
    `serviceRateRegionOfSystem_minRecoverySystem_eq_all`.
-/

@[expose] public section

open scoped Matrix Pointwise

namespace Papers.arxiv_2201_07503

section RecoverySystems

variable {F κ ι : Type*} [Field F]

/-- A *recovery `G`-system* `R = (R_1, ..., R_k)` assigns to each data symbol `i : κ` a nonempty
finite family `sets i` of recovery sets for `i` with respect to `G : Matrix κ ι F`. -/
@[ext]
structure RecoverySystem (G : Matrix κ ι F) where
  /-- The finite family of allowed recovery sets for each symbol `i : κ`. -/
  sets : κ → Finset (Finset ι)
  /-- Every set in `sets i` is a recovery set for symbol `i`. -/
  isRecoverySet : ∀ i : κ, ∀ R ∈ sets i, TauCeti.IsRecoverySet G i R
  /-- Each symbol has at least one recovery set in the system. -/
  nonempty : ∀ i : κ, (sets i).Nonempty

/-- A recovery `G`-system `R'` is a *subsystem* of `R` if `R'.sets i ⊆ R.sets i` for every `i`. -/
def IsSubSystem {G : Matrix κ ι F} (R' R : RecoverySystem G) : Prop :=
  ∀ i : κ, R'.sets i ⊆ R.sets i

/-- Definitional unfolding of `IsSubSystem`. -/
lemma isSubSystem_def {G : Matrix κ ι F} (R' R : RecoverySystem G) :
    IsSubSystem R' R = ∀ i : κ, R'.sets i ⊆ R.sets i := rfl

/-- Characterization of `IsSubSystem`. -/
@[simp, grind =] lemma isSubSystem_iff {G : Matrix κ ι F} {R' R : RecoverySystem G} :
    IsSubSystem R' R ↔ ∀ i : κ, R'.sets i ⊆ R.sets i := Iff.rfl

/-- `IsSubSystem` is reflexive. -/
lemma IsSubSystem.refl {G : Matrix κ ι F} (R : RecoverySystem G) : IsSubSystem R R :=
  fun _ ↦ Finset.Subset.refl _

/-- `IsSubSystem` is transitive. -/
lemma IsSubSystem.trans {G : Matrix κ ι F} {R₁ R₂ R₃ : RecoverySystem G}
    (h₁₂ : IsSubSystem R₁ R₂) (h₂₃ : IsSubSystem R₂ R₃) : IsSubSystem R₁ R₃ :=
  fun i ↦ (h₁₂ i).trans (h₂₃ i)

section FiniteAmbient

variable [Fintype ι]

/-- The finite set `R_i^{all}` of all recovery sets for symbol `i` of `G`. -/
noncomputable def allRecoverySetFinset (G : Matrix κ ι F) (i : κ) : Finset (Finset ι) :=
  let _ := Classical.decPred (fun R : Finset ι ↦ TauCeti.IsRecoverySet G i R)
  Finset.univ.filter (fun R ↦ TauCeti.IsRecoverySet G i R)

/-- Definitional unfolding of `allRecoverySetFinset`. -/
lemma allRecoverySetFinset_def (G : Matrix κ ι F) (i : κ) :
    allRecoverySetFinset G i =
      let _ := Classical.decPred (fun R : Finset ι ↦ TauCeti.IsRecoverySet G i R)
      Finset.univ.filter (fun R ↦ TauCeti.IsRecoverySet G i R) := rfl

/-- Membership characterization of `allRecoverySetFinset`. -/
@[simp, grind =] lemma mem_allRecoverySetFinset_iff {G : Matrix κ ι F} {i : κ} {R : Finset ι} :
    R ∈ allRecoverySetFinset G i ↔ TauCeti.IsRecoverySet G i R := by
  classical
  simp [allRecoverySetFinset_def]

/-- The finite set `R_i^{min}` of all minimal recovery sets for symbol `i` of `G`. -/
noncomputable def minRecoverySetFinset (G : Matrix κ ι F) (i : κ) : Finset (Finset ι) :=
  let _ := Classical.decPred (fun R : Finset ι ↦ TauCeti.IsMinimalRecoverySet G i R)
  Finset.univ.filter (fun R ↦ TauCeti.IsMinimalRecoverySet G i R)

/-- Definitional unfolding of `minRecoverySetFinset`. -/
lemma minRecoverySetFinset_def (G : Matrix κ ι F) (i : κ) :
    minRecoverySetFinset G i =
      let _ := Classical.decPred (fun R : Finset ι ↦ TauCeti.IsMinimalRecoverySet G i R)
      Finset.univ.filter (fun R ↦ TauCeti.IsMinimalRecoverySet G i R) := rfl

/-- Membership characterization of `minRecoverySetFinset`. -/
@[simp, grind =] lemma mem_minRecoverySetFinset_iff {G : Matrix κ ι F} {i : κ} {R : Finset ι} :
    R ∈ minRecoverySetFinset G i ↔ TauCeti.IsMinimalRecoverySet G i R := by
  classical
  simp [minRecoverySetFinset_def]

/-- When `G` has full row rank `Fintype.card κ`, the full column index set `Finset.univ` is a
recovery set for every symbol `i : κ`. -/
theorem isRecoverySet_univ_of_rank_eq [Fintype κ] {G : Matrix κ ι F}
    (hG : G.rank = Fintype.card κ) (i : κ) :
    TauCeti.IsRecoverySet G i Finset.univ := by
  classical
  rw [TauCeti.isRecoverySet_iff]
  have hgt_eq : Gᵀ.generatedBy = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_generatedBy, Matrix.rank_transpose, hG, Module.finrank_fintype_fun_eq_card]
  have hmem : Pi.single i (1 : F) ∈ Gᵀ.generatedBy := by
    rw [hgt_eq]; trivial
  obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hmem
  have hspan :
      ∑ j : ι, c j • G.col j ∈
        Submodule.span F (G.col '' ((Finset.univ : Finset ι) : Set ι)) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (c j)
      (Submodule.subset_span ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), rfl⟩)
  have hcol_sum : ∑ j : ι, c j • G.col j = Pi.single i (1 : F) := by
    rw [← hc]
    ext r
    simp [Matrix.vecMul_apply, dotProduct, Finset.sum_apply, mul_comm]
  rwa [hcol_sum] at hspan

/-- Every symbol has at least one recovery set when `G` has full row rank. -/
theorem nonempty_allRecoverySetFinset_of_rank_eq [Fintype κ] {G : Matrix κ ι F}
    (hG : G.rank = Fintype.card κ) (i : κ) :
    (allRecoverySetFinset G i).Nonempty :=
  ⟨Finset.univ, mem_allRecoverySetFinset_iff.mpr (isRecoverySet_univ_of_rank_eq hG i)⟩

/-- Every symbol has at least one minimal recovery set when `G` has full row rank. -/
theorem nonempty_minRecoverySetFinset_of_rank_eq [Fintype κ] {G : Matrix κ ι F}
    (hG : G.rank = Fintype.card κ) (i : κ) :
    (minRecoverySetFinset G i).Nonempty := by
  obtain ⟨R, _, hmin⟩ :=
    TauCeti.exists_subset_isMinimalRecoverySet (isRecoverySet_univ_of_rank_eq hG i)
  exact ⟨R, mem_minRecoverySetFinset_iff.mpr hmin⟩

/-- The recovery `G`-system `R^{all}` consisting of all recovery sets for every symbol. -/
noncomputable def allRecoverySystem [Fintype κ] (G : Matrix κ ι F)
    (hG : G.rank = Fintype.card κ) : RecoverySystem G where
  sets := allRecoverySetFinset G
  isRecoverySet _ _ hR := mem_allRecoverySetFinset_iff.mp hR
  nonempty := nonempty_allRecoverySetFinset_of_rank_eq hG

/-- Evaluation of `(allRecoverySystem G hG).sets`. -/
@[simp, grind =] lemma allRecoverySystem_sets [Fintype κ] (G : Matrix κ ι F)
    (hG : G.rank = Fintype.card κ) (i : κ) :
    (allRecoverySystem G hG).sets i = allRecoverySetFinset G i := rfl

/-- The recovery `G`-system `R^{min}` consisting of all minimal recovery sets for every symbol. -/
noncomputable def minRecoverySystem [Fintype κ] (G : Matrix κ ι F)
    (hG : G.rank = Fintype.card κ) : RecoverySystem G where
  sets := minRecoverySetFinset G
  isRecoverySet _ _ hR := (mem_minRecoverySetFinset_iff.mp hR).isRecoverySet
  nonempty := nonempty_minRecoverySetFinset_of_rank_eq hG

/-- Evaluation of `(minRecoverySystem G hG).sets`. -/
@[simp, grind =] lemma minRecoverySystem_sets [Fintype κ] (G : Matrix κ ι F)
    (hG : G.rank = Fintype.card κ) (i : κ) :
    (minRecoverySystem G hG).sets i = minRecoverySetFinset G i := rfl

/-- Every recovery `G`-system is a subsystem of `R^{all}`. -/
theorem isSubSystem_allRecoverySystem [Fintype κ] {G : Matrix κ ι F}
    (hG : G.rank = Fintype.card κ) (R : RecoverySystem G) :
    IsSubSystem R (allRecoverySystem G hG) :=
  fun i S hS ↦ mem_allRecoverySetFinset_iff.mpr (R.isRecoverySet i S hS)

/-- `R^{min}` is a subsystem of `R^{all}`. -/
theorem isSubSystem_minRecoverySystem_all [Fintype κ] (G : Matrix κ ι F)
    (hG : G.rank = Fintype.card κ) :
    IsSubSystem (minRecoverySystem G hG) (allRecoverySystem G hG) :=
  isSubSystem_allRecoverySystem hG (minRecoverySystem G hG)

end FiniteAmbient

end RecoverySystems

/-! ### Feasible allocations and the service rate region `Λ(R, μ)` -/

section ServiceRateRegion

variable {F κ ι : Type*} [Field F] [Fintype κ]

/-- A *feasible allocation* for `(R, μ)` assigns a nonnegative request rate `rate i S` to each
allowed recovery set `S ∈ R.sets i` such that the total rate routed through each server `j : ι` is
at most `μ`. -/
@[ext]
structure FeasibleAllocation {G : Matrix κ ι F} (R : RecoverySystem G) (μ : ℝ) where
  /-- Rate allocated to recovery set `S` for symbol `i`. -/
  rate : ∀ i : κ, {S : Finset ι // S ∈ R.sets i} → ℝ
  /-- All allocated rates are nonnegative. -/
  nonneg : ∀ (i : κ) (S : {S : Finset ι // S ∈ R.sets i}), 0 ≤ rate i S
  /-- Total rate served by each server `j : ι` does not exceed capacity `μ`. -/
  server_cap : ∀ j : ι,
    ∑ i : κ, ∑ S : {S : Finset ι // S ∈ R.sets i},
      (@ite _ (j ∈ S.val) (Classical.dec _) (rate i S) 0) ≤ μ

/-- The request-rate vector `λ : κ → ℝ` achieved by a feasible allocation. -/
def FeasibleAllocation.demand {G : Matrix κ ι F} {R : RecoverySystem G} {μ : ℝ}
    (alloc : FeasibleAllocation R μ) (i : κ) : ℝ :=
  ∑ S : {S : Finset ι // S ∈ R.sets i}, alloc.rate i S

/-- Definitional unfolding of `FeasibleAllocation.demand`. -/
lemma FeasibleAllocation.demand_def {G : Matrix κ ι F} {R : RecoverySystem G} {μ : ℝ}
    (alloc : FeasibleAllocation R μ) (i : κ) :
    alloc.demand i = ∑ S : {S : Finset ι // S ∈ R.sets i}, alloc.rate i S := rfl

/-- Every coordinate of `alloc.demand` is nonnegative. -/
theorem FeasibleAllocation.demand_nonneg {G : Matrix κ ι F} {R : RecoverySystem G} {μ : ℝ}
    (alloc : FeasibleAllocation R μ) (i : κ) : 0 ≤ alloc.demand i :=
  Finset.sum_nonneg fun S _ ↦ alloc.nonneg i S

/-- Every individual rate `alloc.rate i S` is bounded above by `alloc.demand i`. -/
theorem FeasibleAllocation.rate_le_demand {G : Matrix κ ι F} {R : RecoverySystem G} {μ : ℝ}
    (alloc : FeasibleAllocation R μ) (i : κ) (S : {S : Finset ι // S ∈ R.sets i}) :
    alloc.rate i S ≤ alloc.demand i :=
  Finset.single_le_sum (fun S' _ ↦ alloc.nonneg i S') (Finset.mem_univ S)

/-- Every individual rate `alloc.rate i S` on a nonempty recovery set is bounded above by `μ`. -/
theorem FeasibleAllocation.rate_le_cap {G : Matrix κ ι F} {R : RecoverySystem G} {μ : ℝ}
    (alloc : FeasibleAllocation R μ) (i : κ) (S : {S : Finset ι // S ∈ R.sets i}) :
    alloc.rate i S ≤ μ := by
  obtain ⟨j, hj⟩ := (R.isRecoverySet i S.1 S.2).nonempty
  let term : ∀ (i' : κ), {S' : Finset ι // S' ∈ R.sets i'} → ℝ := fun i' S' ↦
    @ite _ (j ∈ S'.val) (Classical.dec _) (alloc.rate i' S') 0
  have hterm_nonneg : ∀ (i' : κ) (S' : {S' : Finset ι // S' ∈ R.sets i'}), 0 ≤ term i' S' := by
    intro i' S'
    dsimp only [term]
    split_ifs
    · exact alloc.nonneg i' S'
    · exact le_rfl
  have h1 : alloc.rate i S ≤ ∑ S' : {S' : Finset ι // S' ∈ R.sets i}, term i S' := by
    have hite : alloc.rate i S = term i S := by
      dsimp only [term]
      split_ifs
      rfl
    rw [hite]
    exact Finset.single_le_sum (f := term i) (fun S' _ ↦ hterm_nonneg i S') (Finset.mem_univ S)
  have h2 :
      (∑ S' : {S' : Finset ι // S' ∈ R.sets i}, term i S') ≤
        ∑ i' : κ, ∑ S' : {S' : Finset ι // S' ∈ R.sets i'}, term i' S' :=
    Finset.single_le_sum
      (f := fun i' : κ ↦ ∑ S' : {S' : Finset ι // S' ∈ R.sets i'}, term i' S')
      (fun i' _ ↦ Finset.sum_nonneg fun S' _ ↦ hterm_nonneg i' S')
      (Finset.mem_univ i)
  exact h1.trans (h2.trans (alloc.server_cap j))

/-- Every individual rate `alloc.rate i S` is bounded above by `min (alloc.demand i) μ`. -/
theorem FeasibleAllocation.rate_le_min_demand_cap {G : Matrix κ ι F} {R : RecoverySystem G} {μ : ℝ}
    (alloc : FeasibleAllocation R μ) (i : κ) (S : {S : Finset ι // S ∈ R.sets i}) :
    alloc.rate i S ≤ min (alloc.demand i) μ :=
  le_min (alloc.rate_le_demand i S) (alloc.rate_le_cap i S)

/-- The *service rate region* `Λ(R, μ) ⊆ (κ → ℝ)` of a recovery `G`-system `R` with uniform server
capacity `μ`. -/
def serviceRateRegionOfSystem {G : Matrix κ ι F} (R : RecoverySystem G) (μ : ℝ) : Set (κ → ℝ) :=
  {lam : κ → ℝ | ∃ alloc : FeasibleAllocation R μ, alloc.demand = lam}

/-- Definitional unfolding of `serviceRateRegionOfSystem`. -/
lemma serviceRateRegionOfSystem_def {G : Matrix κ ι F} (R : RecoverySystem G) (μ : ℝ) :
    serviceRateRegionOfSystem R μ =
      {lam : κ → ℝ | ∃ alloc : FeasibleAllocation R μ, alloc.demand = lam} := rfl

/-- Membership characterization of `serviceRateRegionOfSystem`. -/
@[simp, grind =] lemma mem_serviceRateRegionOfSystem_iff {G : Matrix κ ι F}
    {R : RecoverySystem G} {μ : ℝ} {lam : κ → ℝ} :
    lam ∈ serviceRateRegionOfSystem R μ ↔ ∃ alloc : FeasibleAllocation R μ, alloc.demand = lam :=
  Iff.rfl

/-- Every vector in `serviceRateRegionOfSystem R μ` is coordinatewise nonnegative. -/
theorem nonneg_of_mem_serviceRateRegionOfSystem {G : Matrix κ ι F} {R : RecoverySystem G} {μ : ℝ}
    {lam : κ → ℝ} (hlam : lam ∈ serviceRateRegionOfSystem R μ) (i : κ) : 0 ≤ lam i := by
  obtain ⟨alloc, rfl⟩ := hlam
  exact alloc.demand_nonneg i

/-- **Capacity scaling.** For `μ > 0`, `Λ(R, μ) = μ • Λ(R, 1)`. -/
theorem serviceRateRegionOfSystem_smul_one {G : Matrix κ ι F} (R : RecoverySystem G)
    {μ : ℝ} (hμ : 0 < μ) :
    serviceRateRegionOfSystem R μ = μ • serviceRateRegionOfSystem R 1 := by
  ext lam
  constructor
  · rintro ⟨alloc, rfl⟩
    refine ⟨μ⁻¹ • alloc.demand, ⟨{
      rate := fun i S ↦ μ⁻¹ * alloc.rate i S
      nonneg := fun i S ↦ mul_nonneg (inv_nonneg.mpr hμ.le) (alloc.nonneg i S)
      server_cap := fun j ↦ by
        have hsum :
            (∑ i : κ, ∑ S : {S : Finset ι // S ∈ R.sets i},
              @ite _ (j ∈ S.val) (Classical.dec _) (μ⁻¹ * alloc.rate i S) 0) =
              μ⁻¹ * ∑ i : κ, ∑ S : {S : Finset ι // S ∈ R.sets i},
                @ite _ (j ∈ S.val) (Classical.dec _) (alloc.rate i S) 0 := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
          split_ifs <;> ring
        rw [hsum]
        calc μ⁻¹ * ∑ i : κ, ∑ S : {S : Finset ι // S ∈ R.sets i},
              (@ite _ (j ∈ S.val) (Classical.dec _) (alloc.rate i S) 0)
            ≤ μ⁻¹ * μ := mul_le_mul_of_nonneg_left (alloc.server_cap j) (inv_nonneg.mpr hμ.le)
          _ = 1 := inv_mul_cancel₀ hμ.ne'
    }, ?_⟩, ?_⟩
    · ext i
      rw [Pi.smul_apply, smul_eq_mul, FeasibleAllocation.demand_def, FeasibleAllocation.demand_def,
        Finset.mul_sum]
    · ext i
      dsimp only
      rw [Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hμ.ne']
  · rintro ⟨lam₁, ⟨alloc, rfl⟩, rfl⟩
    refine ⟨{
      rate := fun i S ↦ μ * alloc.rate i S
      nonneg := fun i S ↦ mul_nonneg hμ.le (alloc.nonneg i S)
      server_cap := fun j ↦ by
        have hsum :
            (∑ i : κ, ∑ S : {S : Finset ι // S ∈ R.sets i},
              @ite _ (j ∈ S.val) (Classical.dec _) (μ * alloc.rate i S) 0) =
              μ * ∑ i : κ, ∑ S : {S : Finset ι // S ∈ R.sets i},
                @ite _ (j ∈ S.val) (Classical.dec _) (alloc.rate i S) 0 := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
          split_ifs <;> ring
        rw [hsum]
        calc μ * ∑ i : κ, ∑ S : {S : Finset ι // S ∈ R.sets i},
              (@ite _ (j ∈ S.val) (Classical.dec _) (alloc.rate i S) 0)
            ≤ μ * 1 := mul_le_mul_of_nonneg_left (alloc.server_cap j) hμ.le
          _ = μ := mul_one μ
    }, ?_⟩
    ext i
    dsimp only
    rw [Pi.smul_apply, smul_eq_mul, FeasibleAllocation.demand_def, FeasibleAllocation.demand_def,
      Finset.mul_sum]

/-- **Subsystem monotonicity.** If `R'` is a subsystem of `R`, then `Λ(R', μ) ⊆ Λ(R, μ)`. -/
theorem serviceRateRegionOfSystem_mono {G : Matrix κ ι F} {R' R : RecoverySystem G}
    (hsub : IsSubSystem R' R) (μ : ℝ) :
    serviceRateRegionOfSystem R' μ ⊆ serviceRateRegionOfSystem R μ := by
  classical
  rintro lam ⟨alloc, rfl⟩
  let rateExt : ∀ i : κ, {S : Finset ι // S ∈ R.sets i} → ℝ := fun i S ↦
    if h : S.1 ∈ R'.sets i then alloc.rate i ⟨S.1, h⟩ else 0
  have hsum_restrict : ∀ (i : κ) (f : Finset ι → ℝ),
      (∑ S : {S : Finset ι // S ∈ R.sets i}, if S.1 ∈ R'.sets i then f S.1 else 0) =
        ∑ S : {S : Finset ι // S ∈ R'.sets i}, f S.1 := by
    intro i f
    rw [Finset.sum_coe_sort (R.sets i) (fun S ↦ if S ∈ R'.sets i then f S else 0),
      Finset.sum_coe_sort (R'.sets i) f, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hS ↦ hsub i hS
  refine ⟨{
    rate := rateExt
    nonneg := fun i S ↦ by
      dsimp only [rateExt]; split_ifs with h
      · exact alloc.nonneg i ⟨S.1, h⟩
      · exact le_rfl
    server_cap := fun j ↦ by
      have hterm : ∀ i : κ,
          (∑ S : {S : Finset ι // S ∈ R.sets i},
            @ite _ (j ∈ S.val) (Classical.dec _) (rateExt i S) 0) =
            ∑ S : {S : Finset ι // S ∈ R'.sets i},
              @ite _ (j ∈ S.val) (Classical.dec _) (alloc.rate i S) 0 := by
        intro i
        have hrew :
            (∑ S : {S : Finset ι // S ∈ R.sets i},
              @ite _ (j ∈ S.val) (Classical.dec _) (rateExt i S) 0) =
              ∑ S : {S : Finset ι // S ∈ R.sets i},
                if S.1 ∈ R'.sets i then
                  (@ite _ (j ∈ S.val) (Classical.dec _)
                    (if h : S.1 ∈ R'.sets i then alloc.rate i ⟨S.1, h⟩ else 0) 0)
                else 0 := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          dsimp only [rateExt]
          split_ifs <;> rfl
        rw [hrew, hsum_restrict i (fun S ↦ @ite _ (j ∈ S) (Classical.dec _)
          (if h : S ∈ R'.sets i then alloc.rate i ⟨S, h⟩ else 0) 0)]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        have hS : S.1 ∈ R'.sets i := S.2
        simp [hS]
      simp_rw [hterm]
      exact alloc.server_cap j
  }, ?_⟩
  ext i
  dsimp only [FeasibleAllocation.demand, rateExt]
  have hrew :
      (∑ S : {S : Finset ι // S ∈ R.sets i},
        if h : S.1 ∈ R'.sets i then alloc.rate i ⟨S.1, h⟩ else 0) =
        ∑ S : {S : Finset ι // S ∈ R.sets i},
          if S.1 ∈ R'.sets i then
            (if h : S.1 ∈ R'.sets i then alloc.rate i ⟨S.1, h⟩ else 0)
          else 0 := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs <;> rfl
  rw [hrew, hsum_restrict i (fun S ↦ if h : S ∈ R'.sets i then alloc.rate i ⟨S, h⟩ else 0)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hS : S.1 ∈ R'.sets i := S.2
  simp [hS]

/-- Every recovery `G`-system's service rate region is contained in `Λ(R^{all}, μ)`. -/
theorem serviceRateRegionOfSystem_subset_all [Fintype ι] {G : Matrix κ ι F}
    (hG : G.rank = Fintype.card κ) (R : RecoverySystem G) (μ : ℝ) :
    serviceRateRegionOfSystem R μ ⊆ serviceRateRegionOfSystem (allRecoverySystem G hG) μ :=
  serviceRateRegionOfSystem_mono (isSubSystem_allRecoverySystem hG R) μ

section TauCetiBridge

variable [Fintype ι]

private def allEdgeEquiv (G : Matrix κ ι F) (hG : G.rank = Fintype.card κ) :
    TauCeti.AllRecoveryEdge G ≃ Σ i : κ, {S : Finset ι // S ∈ (allRecoverySystem G hG).sets i} where
  toFun p := ⟨p.1.1, ⟨p.1.2, mem_allRecoverySetFinset_iff.mpr p.2⟩⟩
  invFun q := ⟨(q.1, q.2.1), mem_allRecoverySetFinset_iff.mp q.2.2⟩
  left_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl
  right_inv q := by rcases q with ⟨_, ⟨_, _⟩⟩; rfl

private def minEdgeEquiv (G : Matrix κ ι F) (hG : G.rank = Fintype.card κ) :
    TauCeti.RecoveryEdge G ≃ Σ i : κ, {S : Finset ι // S ∈ (minRecoverySystem G hG).sets i} where
  toFun e := ⟨e.1.1, ⟨e.1.2, mem_minRecoverySetFinset_iff.mpr e.2⟩⟩
  invFun q := ⟨(q.1, q.2.1), mem_minRecoverySetFinset_iff.mp q.2.2⟩
  left_inv e := by rcases e with ⟨⟨_, _⟩, _⟩; rfl
  right_inv q := by rcases q with ⟨_, ⟨_, _⟩⟩; rfl

/-- Identification of `Λ(R^{all}, μ)` with `TauCeti.allRecoveryServiceRateRegion`. -/
theorem serviceRateRegionOfSystem_allRecoverySystem_eq (G : Matrix κ ι F)
    (hG : G.rank = Fintype.card κ) (μ : ℝ) :
    serviceRateRegionOfSystem (allRecoverySystem G hG) μ =
      TauCeti.allRecoveryServiceRateRegion G (fun _ ↦ μ) := by
  classical
  let eAll := allEdgeEquiv G hG
  have hsum_all : ∀ (w : TauCeti.AllRecoveryEdge G → ℝ) (P : κ → Finset ι → Prop),
      (∑ p ∈ @Finset.filter (TauCeti.AllRecoveryEdge G) (fun p ↦ P p.1.1 p.1.2)
        (Classical.decPred _) (TauCeti.allRecoveryEdgeFinset G), w p) =
        ∑ i : κ, ∑ S : {S : Finset ι // S ∈ (allRecoverySystem G hG).sets i},
          @ite _ (P i S.1) (Classical.dec _) (w (eAll.symm ⟨i, S⟩)) 0 := by
    intro w P
    have h1 :
        (∑ p ∈ @Finset.filter (TauCeti.AllRecoveryEdge G) (fun p ↦ P p.1.1 p.1.2)
          (Classical.decPred _) (TauCeti.allRecoveryEdgeFinset G), w p) =
          ∑ p : TauCeti.AllRecoveryEdge G, if P p.1.1 p.1.2 then w p else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p
      simp [TauCeti.mem_allRecoveryEdgeFinset]
    rw [h1, Fintype.sum_equiv eAll _ (fun q ↦ @ite _ (P q.1 q.2.1) (Classical.dec _)
      (w (eAll.symm q)) 0), Fintype.sum_sigma]
    intro p
    have hsym : eAll.symm (eAll p) = p := eAll.symm_apply_apply p
    rw [hsym]
    congr!
  ext lam
  rw [mem_serviceRateRegionOfSystem_iff, TauCeti.mem_allRecoveryServiceRateRegion_iff]
  constructor
  · rintro ⟨alloc, rfl⟩
    let w : TauCeti.AllRecoveryEdge G → ℝ := fun p ↦ alloc.rate (eAll p).1 (eAll p).2
    refine ⟨w, fun p ↦ alloc.nonneg _ _, ?_, fun j ↦ ?_⟩
    · ext i
      rw [TauCeti.allRecoveryServiceRateVec_apply,
        hsum_all w (fun i' _ ↦ i' = i), FeasibleAllocation.demand_def]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun S _ ↦ ?_
        have hsym : eAll (eAll.symm ⟨i, S⟩) = ⟨i, S⟩ := eAll.apply_symm_apply ⟨i, S⟩
        dsimp only [w]
        rw [hsym]
        simp
      · intro i' _ hi'
        simp [hi']
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    · have hsum_j := hsum_all w (fun _ S ↦ j ∈ S)
      have hcongr :
          (∑ i : κ, ∑ S : {S : Finset ι // S ∈ (allRecoverySystem G hG).sets i},
            @ite _ (j ∈ S.val) (Classical.dec _) (w (eAll.symm ⟨i, S⟩)) 0) =
            ∑ i : κ, ∑ S : {S : Finset ι // S ∈ (allRecoverySystem G hG).sets i},
              @ite _ (j ∈ S.val) (Classical.dec _) (alloc.rate i S) 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
        have hsym : eAll (eAll.symm ⟨i, S⟩) = ⟨i, S⟩ := eAll.apply_symm_apply ⟨i, S⟩
        dsimp only [w]
        rw [hsym]
      exact hsum_j.trans_le (hcongr.trans_le (alloc.server_cap j))
  · rintro ⟨w, hw0, rfl, hwc⟩
    refine ⟨{
      rate := fun i S ↦ w (eAll.symm ⟨i, S⟩)
      nonneg := fun i S ↦ hw0 _
      server_cap := fun j ↦ ?_
    }, ?_⟩
    · exact (hsum_all w (fun _ S ↦ j ∈ S)).symm.trans_le (hwc j)
    · ext i
      rw [FeasibleAllocation.demand_def, TauCeti.allRecoveryServiceRateVec_apply,
        hsum_all w (fun i' _ ↦ i' = i)]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'
        simp [hi']
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))

/-- Identification of `Λ(R^{min}, μ)` with `TauCeti.serviceRateRegion`. -/
theorem serviceRateRegionOfSystem_minRecoverySystem_eq (G : Matrix κ ι F)
    (hG : G.rank = Fintype.card κ) (μ : ℝ) :
    serviceRateRegionOfSystem (minRecoverySystem G hG) μ =
      TauCeti.serviceRateRegion G (fun _ ↦ μ) := by
  classical
  let eMin := minEdgeEquiv G hG
  have hsum_min : ∀ (w : TauCeti.RecoveryEdge G → ℝ) (P : κ → Finset ι → Prop),
      (∑ e ∈ @Finset.filter (TauCeti.RecoveryEdge G) (fun e ↦ P e.1.1 e.1.2)
        (Classical.decPred _) (TauCeti.recoveryHypergraph G).edges, w e) =
        ∑ i : κ, ∑ S : {S : Finset ι // S ∈ (minRecoverySystem G hG).sets i},
          @ite _ (P i S.1) (Classical.dec _) (w (eMin.symm ⟨i, S⟩)) 0 := by
    intro w P
    have h1 :
        (∑ e ∈ @Finset.filter (TauCeti.RecoveryEdge G) (fun e ↦ P e.1.1 e.1.2)
          (Classical.decPred _) (TauCeti.recoveryHypergraph G).edges, w e) =
          ∑ e : TauCeti.RecoveryEdge G, if P e.1.1 e.1.2 then w e else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e
      simp [TauCeti.mem_recoveryHypergraph_edges]
    rw [h1, Fintype.sum_equiv eMin _ (fun q ↦ @ite _ (P q.1 q.2.1) (Classical.dec _)
      (w (eMin.symm q)) 0), Fintype.sum_sigma]
    intro e
    have hsym : eMin.symm (eMin e) = e := eMin.symm_apply_apply e
    rw [hsym]
    congr!
  ext lam
  rw [mem_serviceRateRegionOfSystem_iff, TauCeti.mem_serviceRateRegion_iff]
  constructor
  · rintro ⟨alloc, rfl⟩
    let w : TauCeti.RecoveryEdge G → ℝ := fun e ↦ alloc.rate (eMin e).1 (eMin e).2
    refine ⟨w, fun e ↦ alloc.nonneg _ _, ?_, fun j ↦ ?_⟩
    · ext i
      rw [TauCeti.serviceRateVec_apply,
        hsum_min w (fun i' _ ↦ i' = i), FeasibleAllocation.demand_def]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun S _ ↦ ?_
        have hsym : eMin (eMin.symm ⟨i, S⟩) = ⟨i, S⟩ := eMin.apply_symm_apply ⟨i, S⟩
        dsimp only [w]
        rw [hsym]
        simp
      · intro i' _ hi'
        simp [hi']
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    · have hsum_j := hsum_min w (fun _ S ↦ j ∈ S)
      have hcongr :
          (∑ i : κ, ∑ S : {S : Finset ι // S ∈ (minRecoverySystem G hG).sets i},
            @ite _ (j ∈ S.val) (Classical.dec _) (w (eMin.symm ⟨i, S⟩)) 0) =
            ∑ i : κ, ∑ S : {S : Finset ι // S ∈ (minRecoverySystem G hG).sets i},
              @ite _ (j ∈ S.val) (Classical.dec _) (alloc.rate i S) 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
        have hsym : eMin (eMin.symm ⟨i, S⟩) = ⟨i, S⟩ := eMin.apply_symm_apply ⟨i, S⟩
        dsimp only [w]
        rw [hsym]
      exact hsum_j.trans_le (hcongr.trans_le (alloc.server_cap j))
  · rintro ⟨w, hw0, rfl, hwc⟩
    refine ⟨{
      rate := fun i S ↦ w (eMin.symm ⟨i, S⟩)
      nonneg := fun i S ↦ hw0 _
      server_cap := fun j ↦ ?_
    }, ?_⟩
    · exact (hsum_min w (fun _ S ↦ j ∈ S)).symm.trans_le (hwc j)
    · ext i
      rw [FeasibleAllocation.demand_def, TauCeti.serviceRateVec_apply,
        hsum_min w (fun i' _ ↦ i' = i)]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'
        simp [hi']
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))

/-- **Invariance under restriction to minimal recovery sets.** Restricting to minimal recovery
sets does not change the service rate region: `Λ(R^{min}, μ) = Λ(R^{all}, μ)`. -/
theorem serviceRateRegionOfSystem_minRecoverySystem_eq_all (G : Matrix κ ι F)
    (hG : G.rank = Fintype.card κ) (μ : ℝ) :
    serviceRateRegionOfSystem (minRecoverySystem G hG) μ =
      serviceRateRegionOfSystem (allRecoverySystem G hG) μ := by
  rw [serviceRateRegionOfSystem_minRecoverySystem_eq,
    serviceRateRegionOfSystem_allRecoverySystem_eq,
    TauCeti.allRecoveryServiceRateRegion_eq_serviceRateRegion]

end TauCetiBridge

end ServiceRateRegion

end Papers.arxiv_2201_07503
