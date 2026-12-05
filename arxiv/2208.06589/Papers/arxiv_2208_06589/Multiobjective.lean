module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Musavvir Ali and Ehtesham Akhter, "$X$-convexity and Applications of Quasi-$X$-Convex Functions",
arXiv:2208.06589 (dated 2022-08-13), https://arxiv.org/abs/2208.06589.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements, definitions, and proofs translated and formalized in
Lean 4, with errata notes; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Papers.arxiv_2208_06589.Minimality

/-!
# Multiobjective Optimization and Applications of Quasi-$X$-Convex Functions

Formalizes Section 5 of Musavvir Ali and Ehtesham Akhter, *"$X$-convexity and Applications of
Quasi-$X$-Convex Functions"* (`arXiv:2208.06589v1`, dated 2022-08-13), in
`namespace Papers.arxiv_2208_06589` under standard Lean axioms: cone-difference efficiency
definitions bridged to `PaperLib.Optimization.Multiobjective`, repaired local-to-global
multiobjective efficiency theorems under neighborhood reachability (along with fixed-point and
uniform norm-bound specializations), and single-objective uniqueness and $X$-convexity of solution
sets. The simultaneous counterexample refuting the unguarded Section 5 statements and
the joint-satisfiability witnesses live in `Papers.arxiv_2208_06589.MultiobjectiveExamples`.

## Main declarations

- `Papers.arxiv_2208_06589.paretoNonnegCone`, `Papers.arxiv_2208_06589.paretoPosCone`,
  `Papers.arxiv_2208_06589.IsConeGlobalEfficient`,
  `Papers.arxiv_2208_06589.IsConeLocalEfficient`,
  `Papers.arxiv_2208_06589.IsConeGlobalWeaklyEfficient`,
  `Papers.arxiv_2208_06589.IsConeLocalWeaklyEfficient`, and bridges to
  `Multiobjective.IsEfficient` / `Multiobjective.IsLocallyEfficient` /
  `Multiobjective.IsWeaklyEfficient` / `Multiobjective.IsLocallyWeaklyEfficient`.
- `Papers.arxiv_2208_06589.thm53_globalEfficient_of_reach`,
  `Papers.arxiv_2208_06589.thm54_globalEfficient_of_localMin_weightedObj_reach`,
  `Papers.arxiv_2208_06589.thm55_globalEfficient_of_strict_reach`,
  `Papers.arxiv_2208_06589.thm56_globalWeaklyEfficient_of_reach`,
  `Papers.arxiv_2208_06589.thm57_globalWeaklyEfficient_of_localMin_weightedObj_reach`, plus
  `_of_eq_self` and `_of_norm_lt` specializations.
- Single-objective specialization (`p = 1`): `Papers.arxiv_2208_06589.isEfficient_fin_one_iff`,
  `Papers.arxiv_2208_06589.mem_globalMinimizerSet_iff_isEfficient_fin_one`,
  `Papers.arxiv_2208_06589.thm58_unique_solution`,
  `Papers.arxiv_2208_06589.thm58_eq_of_isMinOn`,
  `Papers.arxiv_2208_06589.thm59_isXConvexClosedOn_solutionSet`,
  `Papers.arxiv_2208_06589.thm59_isXConvexSet_solutionSet`,
  `Papers.arxiv_2208_06589.thm59_isXConvexSet_sInf_solutionSet`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2208.06589v1`, dated 2022-08-13):

- Section 5, Problem (5.1) and Definitions 5.1–5.2: `paretoNonnegCone`, `paretoPosCone`,
  `IsConeGlobalEfficient`, `isConeGlobalEfficient_iff_isEfficient`, `IsConeLocalEfficient`,
  `isConeLocalEfficient_iff_isLocallyEfficient`, `IsConeGlobalWeaklyEfficient`,
  `isConeGlobalWeaklyEfficient_iff_isWeaklyEfficient`, `IsConeLocalWeaklyEfficient`,
  `isConeLocalWeaklyEfficient_iff_isLocallyWeaklyEfficient`.
- Section 5, Theorem 5.3: `thm53_globalEfficient_of_reach`, `thm53_globalEfficient_of_eq_self`,
  `thm53_globalEfficient_of_norm_lt`.
- Section 5, Theorem 5.4: `thm54_globalEfficient_of_localMin_weightedObj_reach`,
  `thm54_globalEfficient_of_localMin_weightedObj_eq_self`,
  `thm54_globalEfficient_of_localMin_weightedObj_norm_lt`.
- Section 5, Theorem 5.5: `thm55_globalEfficient_of_strict_reach`,
  `thm55_globalEfficient_of_strict_eq_self`, `thm55_globalEfficient_of_strict_norm_lt`.
- Section 5, Theorem 5.6: `thm56_globalWeaklyEfficient_of_reach`,
  `thm56_globalWeaklyEfficient_of_eq_self`, `thm56_globalWeaklyEfficient_of_norm_lt`.
- Section 5, Theorem 5.7: `thm57_globalWeaklyEfficient_of_localMin_weightedObj_reach`,
  `thm57_globalWeaklyEfficient_of_localMin_weightedObj_eq_self`,
  `thm57_globalWeaklyEfficient_of_localMin_weightedObj_norm_lt`.
- Section 5, Problem (5.6) and Theorems 5.8–5.9: `isEfficient_fin_one_iff`,
  `mem_globalMinimizerSet_iff_isEfficient_fin_one`, `thm58_unique_solution`,
  `thm58_eq_of_isMinOn`, `thm59_isXConvexClosedOn_solutionSet`,
  `thm59_isXConvexSet_solutionSet`, `thm59_isXConvexSet_sInf_solutionSet`.

## Formalization notes

- Theorems 5.3–5.7 omit any local reachability assumption ensuring `\delta(s - r) + g(r)`
  enters the local-optimality neighborhood `N(r)`. The simultaneous counterexample refuting the
  unguarded Section 5 statements and the joint-satisfiability witnesses are formalized in
  `Papers.arxiv_2208_06589.MultiobjectiveExamples` (see `README.md ## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2208_06589

open Set Filter Topology

/-! ### Cone-difference Pareto efficiency and Multiobjective bridges -/

section ConeDefinitions

/-- The nonnegative orthant cone `{μ : ι → ℝ | ∀ i, 0 ≤ μ i}`. -/
def paretoNonnegCone (ι : Type*) : Set (ι → ℝ) :=
  {μ | ∀ i, 0 ≤ μ i}

theorem paretoNonnegCone_def (ι : Type*) : paretoNonnegCone ι = {μ | ∀ i, 0 ≤ μ i} := (rfl)

@[simp, grind =]
theorem mem_paretoNonnegCone_iff {ι : Type*} {μ : ι → ℝ} :
    μ ∈ paretoNonnegCone ι ↔ ∀ i, 0 ≤ μ i := Iff.rfl

/-- The strictly positive orthant cone `{μ : ι → ℝ | ∀ i, 0 < μ i}`. -/
def paretoPosCone (ι : Type*) : Set (ι → ℝ) :=
  {μ | ∀ i, 0 < μ i}

theorem paretoPosCone_def (ι : Type*) : paretoPosCone ι = {μ | ∀ i, 0 < μ i} := (rfl)

@[simp, grind =]
theorem mem_paretoPosCone_iff {ι : Type*} {μ : ι → ℝ} :
    μ ∈ paretoPosCone ι ↔ ∀ i, 0 < μ i := Iff.rfl

variable {U ι : Type*}

/-- Global efficient solution of a multiobjective problem on `M` via the nonnegative orthant
cone difference `φ r - φ t ∉ paretoNonnegCone ι \ {0}`. -/
def IsConeGlobalEfficient (M : Set U) (φ : U → ι → ℝ) (r : U) : Prop :=
  r ∈ M ∧ ¬ ∃ t ∈ M, φ r - φ t ∈ paretoNonnegCone ι \ ({0} : Set (ι → ℝ))

theorem isConeGlobalEfficient_def (M : Set U) (φ : U → ι → ℝ) (r : U) :
    IsConeGlobalEfficient M φ r =
      (r ∈ M ∧ ¬ ∃ t ∈ M, φ r - φ t ∈ paretoNonnegCone ι \ ({0} : Set (ι → ℝ))) := (rfl)

@[simp, grind =]
theorem isConeGlobalEfficient_iff {M : Set U} {φ : U → ι → ℝ} {r : U} :
    IsConeGlobalEfficient M φ r ↔
      r ∈ M ∧ ¬ ∃ t ∈ M, φ r - φ t ∈ paretoNonnegCone ι \ ({0} : Set (ι → ℝ)) := Iff.rfl

/-- Global weakly efficient solution on `M` via the strictly positive orthant cone difference
`φ r - φ t ∉ paretoPosCone ι`. -/
def IsConeGlobalWeaklyEfficient (M : Set U) (φ : U → ι → ℝ) (r : U) : Prop :=
  r ∈ M ∧ ¬ ∃ t ∈ M, φ r - φ t ∈ paretoPosCone ι

theorem isConeGlobalWeaklyEfficient_def (M : Set U) (φ : U → ι → ℝ) (r : U) :
    IsConeGlobalWeaklyEfficient M φ r =
      (r ∈ M ∧ ¬ ∃ t ∈ M, φ r - φ t ∈ paretoPosCone ι) := (rfl)

@[simp, grind =]
theorem isConeGlobalWeaklyEfficient_iff {M : Set U} {φ : U → ι → ℝ} {r : U} :
    IsConeGlobalWeaklyEfficient M φ r ↔
      r ∈ M ∧ ¬ ∃ t ∈ M, φ r - φ t ∈ paretoPosCone ι := Iff.rfl

/-- Local efficient solution on `M` via the nonnegative orthant cone difference on some
neighborhood `N ∈ 𝓝 r`. -/
def IsConeLocalEfficient [TopologicalSpace U] (M : Set U) (φ : U → ι → ℝ) (r : U) : Prop :=
  r ∈ M ∧ ∃ N ∈ 𝓝 r, ¬ ∃ t ∈ M ∩ N, φ r - φ t ∈ paretoNonnegCone ι \ ({0} : Set (ι → ℝ))

theorem isConeLocalEfficient_def [TopologicalSpace U] (M : Set U) (φ : U → ι → ℝ) (r : U) :
    IsConeLocalEfficient M φ r =
      (r ∈ M ∧ ∃ N ∈ 𝓝 r,
        ¬ ∃ t ∈ M ∩ N, φ r - φ t ∈ paretoNonnegCone ι \ ({0} : Set (ι → ℝ))) := (rfl)

@[simp, grind =]
theorem isConeLocalEfficient_iff [TopologicalSpace U] {M : Set U} {φ : U → ι → ℝ} {r : U} :
    IsConeLocalEfficient M φ r ↔
      r ∈ M ∧ ∃ N ∈ 𝓝 r,
        ¬ ∃ t ∈ M ∩ N, φ r - φ t ∈ paretoNonnegCone ι \ ({0} : Set (ι → ℝ)) := Iff.rfl

/-- Local weakly efficient solution on `M` via the strictly positive orthant cone difference on
some neighborhood `N ∈ 𝓝 r`. -/
def IsConeLocalWeaklyEfficient [TopologicalSpace U] (M : Set U) (φ : U → ι → ℝ) (r : U) : Prop :=
  r ∈ M ∧ ∃ N ∈ 𝓝 r, ¬ ∃ t ∈ M ∩ N, φ r - φ t ∈ paretoPosCone ι

theorem isConeLocalWeaklyEfficient_def [TopologicalSpace U] (M : Set U) (φ : U → ι → ℝ) (r : U) :
    IsConeLocalWeaklyEfficient M φ r =
      (r ∈ M ∧ ∃ N ∈ 𝓝 r, ¬ ∃ t ∈ M ∩ N, φ r - φ t ∈ paretoPosCone ι) := (rfl)

@[simp, grind =]
theorem isConeLocalWeaklyEfficient_iff [TopologicalSpace U] {M : Set U} {φ : U → ι → ℝ}
    {r : U} :
    IsConeLocalWeaklyEfficient M φ r ↔
      r ∈ M ∧ ∃ N ∈ 𝓝 r, ¬ ∃ t ∈ M ∩ N, φ r - φ t ∈ paretoPosCone ι := Iff.rfl

private lemma sub_mem_paretoNonnegCone_sdiff_zero_iff {y z : ι → ℝ} :
    z - y ∈ paretoNonnegCone ι \ ({0} : Set (ι → ℝ)) ↔ y < z := by
  simp only [Set.mem_sdiff, mem_paretoNonnegCone_iff, mem_singleton_iff, Pi.sub_apply, sub_nonneg,
    sub_eq_zero, eq_comm (a := z), lt_iff_le_and_ne]
  rfl

private lemma sub_mem_paretoPosCone_iff {y z : ι → ℝ} :
    z - y ∈ paretoPosCone ι ↔ Multiobjective.StronglyDominates y z := by
  simp only [mem_paretoPosCone_iff, Pi.sub_apply, sub_pos, Multiobjective.stronglyDominates_iff]

/-- Equivalence between cone-difference global Pareto efficiency and `Multiobjective.IsEfficient`.
-/
theorem isConeGlobalEfficient_iff_isEfficient {M : Set U} {φ : U → ι → ℝ} {r : U} :
    IsConeGlobalEfficient M φ r ↔ Multiobjective.IsEfficient M φ r := by
  simp only [isConeGlobalEfficient_iff, Multiobjective.isEfficient_iff,
    sub_mem_paretoNonnegCone_sdiff_zero_iff, not_exists, not_and]

/-- Equivalence between cone-difference global weak Pareto efficiency and
`Multiobjective.IsWeaklyEfficient`. -/
theorem isConeGlobalWeaklyEfficient_iff_isWeaklyEfficient {M : Set U} {φ : U → ι → ℝ} {r : U} :
    IsConeGlobalWeaklyEfficient M φ r ↔ Multiobjective.IsWeaklyEfficient M φ r := by
  simp only [isConeGlobalWeaklyEfficient_iff, Multiobjective.isWeaklyEfficient_iff,
    sub_mem_paretoPosCone_iff, not_exists, not_and]

/-- Equivalence between cone-difference local Pareto efficiency and
`Multiobjective.IsLocallyEfficient`. -/
theorem isConeLocalEfficient_iff_isLocallyEfficient [TopologicalSpace U] {M : Set U}
    {φ : U → ι → ℝ} {r : U} :
    IsConeLocalEfficient M φ r ↔ Multiobjective.IsLocallyEfficient M φ r := by
  simp only [isConeLocalEfficient_iff, Multiobjective.isLocallyEfficient_iff,
    Multiobjective.isEfficient_iff, sub_mem_paretoNonnegCone_sdiff_zero_iff, not_exists, not_and]
  refine and_congr_right fun hr ↦ exists_congr fun N ↦ and_congr_right fun hN ↦ ?_
  constructor
  · intro h
    refine ⟨⟨hr, mem_of_mem_nhds hN⟩, h⟩
  · rintro ⟨_, h⟩
    exact h

/-- Equivalence between cone-difference local weak Pareto efficiency and
`Multiobjective.IsLocallyWeaklyEfficient`. -/
theorem isConeLocalWeaklyEfficient_iff_isLocallyWeaklyEfficient [TopologicalSpace U] {M : Set U}
    {φ : U → ι → ℝ} {r : U} :
    IsConeLocalWeaklyEfficient M φ r ↔ Multiobjective.IsLocallyWeaklyEfficient M φ r := by
  simp only [isConeLocalWeaklyEfficient_iff, Multiobjective.isLocallyWeaklyEfficient_iff,
    Multiobjective.isWeaklyEfficient_iff, sub_mem_paretoPosCone_iff, not_exists, not_and]
  refine and_congr_right fun hr ↦ exists_congr fun N ↦ and_congr_right fun hN ↦ ?_
  constructor
  · intro h
    refine ⟨⟨hr, mem_of_mem_nhds hN⟩, h⟩
  · rintro ⟨_, h⟩
    exact h

end ConeDefinitions

/-! ### Local-to-global multiobjective efficiency theorems -/

section ReachabilityMultiobjective

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- If every component `φ · i` is both quasi-$X$-convex and semi-strictly quasi-$X$-convex w.r.t.
`g` on `M`, and `r` is Pareto efficient on `M ∩ N` with neighborhood reachability
`∀ s ∈ M, ∃ δ ∈ (0, 1), δ • (s - r) + g r ∈ N`, then `r` is globally Pareto efficient on `M`. -/
theorem thm53_globalEfficient_of_reach {M N : Set E} {g : E → E} {φ : E → ι → ℝ} {r : E}
    (hM : IsXConvexSet g M)
    (hq : ∀ i, IsQuasiXConvexFunOn M g (fun x ↦ φ x i))
    (hsq : ∀ i, IsSemistrictlyQuasiXConvexFunOn M g (fun x ↦ φ x i))
    (hloc : Multiobjective.IsEfficient (M ∩ N) φ r)
    (hreach : ∀ s ∈ M, ∃ δ ∈ Ioo (0 : ℝ) 1, δ • (s - r) + g r ∈ N) :
    Multiobjective.IsEfficient M φ r := by
  have hr : r ∈ M := hloc.mem.1
  refine Multiobjective.isEfficient_iff.mpr ⟨hr, fun s hs hlt ↦ ?_⟩
  obtain ⟨hle, j, hj⟩ := Pi.lt_def.mp hlt
  obtain ⟨δ, hδ, hzN⟩ := hreach s hs
  let z := δ • (s - r) + g r
  have hzM : z ∈ M := hM.mem_xConvex hs hr ⟨hδ.1.le, hδ.2.le⟩
  have hz_le : ∀ i, φ z i ≤ φ r i := fun i ↦ by
    have hq_i := (hq i).le hs hr ⟨hδ.1.le, hδ.2.le⟩
    rwa [max_eq_right (hle i)] at hq_i
  have hz_j : φ z j < φ r j := by
    have hsq_j := (hsq j).lt hs hr hj.ne hδ
    rwa [max_eq_right hj.le] at hsq_j
  exact hloc.not_lt ⟨hzM, hzN⟩ (Pi.lt_def.mpr ⟨hz_le, j, hz_j⟩)

/-- If every component `φ · i` is quasi-$X$-convex w.r.t. `g`, some component `k` is strictly
quasi-$X$-convex w.r.t. `g`, `μ ≥ 0` with `μ k > 0`, and `r ∈ M` minimizes `weightedObj μ φ` on
`M ∩ N` with neighborhood reachability, then `r` is globally Pareto efficient on `M`. -/
theorem thm54_globalEfficient_of_localMin_weightedObj_reach [Fintype ι] {M N : Set E}
    {g : E → E} {φ : E → ι → ℝ} {μ : ι → ℝ} {r : E}
    (hq : ∀ i, IsQuasiXConvexFunOn M g (fun x ↦ φ x i)) (k : ι)
    (hst : IsStrictlyQuasiXConvexFunOn M g (fun x ↦ φ x k))
    (hμ : ∀ i, 0 ≤ μ i) (hμk : 0 < μ k) (hr : r ∈ M)
    (hloc : IsMinOn (Multiobjective.weightedObj μ φ) (M ∩ N) r)
    (hreach : ∀ s ∈ M, ∃ δ ∈ Ioo (0 : ℝ) 1, δ • (s - r) + g r ∈ N) :
    Multiobjective.IsEfficient M φ r := by
  refine Multiobjective.isEfficient_iff.mpr ⟨hr, fun s hs hlt ↦ ?_⟩
  have hle : φ s ≤ φ r := hlt.le
  have hne : s ≠ r := fun heq ↦ by subst heq; exact lt_irrefl _ hlt
  obtain ⟨δ, hδ, hzN⟩ := hreach s hs
  let z := δ • (s - r) + g r
  have hzM : z ∈ M := hst.isXConvexSet.mem_xConvex hs hr ⟨hδ.1.le, hδ.2.le⟩
  have hz_le : ∀ i, φ z i ≤ φ r i := fun i ↦ by
    have hq_i := (hq i).le hs hr ⟨hδ.1.le, hδ.2.le⟩
    rwa [max_eq_right (hle i)] at hq_i
  have hz_k : φ z k < φ r k := by
    have hst_k := hst.lt hs hr hne hδ
    rwa [max_eq_right (hle k)] at hst_k
  have hw_lt : Multiobjective.weightedObj μ φ z < Multiobjective.weightedObj μ φ r := by
    simp only [Multiobjective.weightedObj_apply]
    exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hz_le i) (hμ i))
      ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left hz_k hμk⟩
  exact hw_lt.not_ge ((isMinOn_iff.mp hloc) z ⟨hzM, hzN⟩)

/-- If every component `φ · i` is quasi-$X$-convex w.r.t. `g` and some component `k` is strictly
quasi-$X$-convex w.r.t. `g`, then any locally Pareto-efficient `r` on `M ∩ N` with neighborhood
reachability is globally Pareto efficient on `M`. -/
theorem thm55_globalEfficient_of_strict_reach {M N : Set E} {g : E → E} {φ : E → ι → ℝ} {r : E}
    (hq : ∀ i, IsQuasiXConvexFunOn M g (fun x ↦ φ x i)) (k : ι)
    (hst : IsStrictlyQuasiXConvexFunOn M g (fun x ↦ φ x k))
    (hloc : Multiobjective.IsEfficient (M ∩ N) φ r)
    (hreach : ∀ s ∈ M, ∃ δ ∈ Ioo (0 : ℝ) 1, δ • (s - r) + g r ∈ N) :
    Multiobjective.IsEfficient M φ r := by
  have hr : r ∈ M := hloc.mem.1
  refine Multiobjective.isEfficient_iff.mpr ⟨hr, fun s hs hlt ↦ ?_⟩
  have hle : φ s ≤ φ r := hlt.le
  have hne : s ≠ r := fun heq ↦ by subst heq; exact lt_irrefl _ hlt
  obtain ⟨δ, hδ, hzN⟩ := hreach s hs
  let z := δ • (s - r) + g r
  have hzM : z ∈ M := hst.isXConvexSet.mem_xConvex hs hr ⟨hδ.1.le, hδ.2.le⟩
  have hz_le : ∀ i, φ z i ≤ φ r i := fun i ↦ by
    have hq_i := (hq i).le hs hr ⟨hδ.1.le, hδ.2.le⟩
    rwa [max_eq_right (hle i)] at hq_i
  have hz_k : φ z k < φ r k := by
    have hst_k := hst.lt hs hr hne hδ
    rwa [max_eq_right (hle k)] at hst_k
  exact hloc.not_lt ⟨hzM, hzN⟩ (Pi.lt_def.mpr ⟨hz_le, k, hz_k⟩)

/-- If every component `φ · i` is semi-strictly quasi-$X$-convex w.r.t. `g` on `M`, then any
weakly Pareto-efficient `r` on `M ∩ N` with neighborhood reachability is globally weakly Pareto
efficient on `M`. -/
theorem thm56_globalWeaklyEfficient_of_reach {M N : Set E} {g : E → E} {φ : E → ι → ℝ} {r : E}
    (hM : IsXConvexSet g M)
    (hsq : ∀ i, IsSemistrictlyQuasiXConvexFunOn M g (fun x ↦ φ x i))
    (hloc : Multiobjective.IsWeaklyEfficient (M ∩ N) φ r)
    (hreach : ∀ s ∈ M, ∃ δ ∈ Ioo (0 : ℝ) 1, δ • (s - r) + g r ∈ N) :
    Multiobjective.IsWeaklyEfficient M φ r := by
  have hr : r ∈ M := hloc.mem.1
  refine Multiobjective.isWeaklyEfficient_iff.mpr ⟨hr, fun s hs hdom ↦ ?_⟩
  obtain ⟨δ, hδ, hzN⟩ := hreach s hs
  let z := δ • (s - r) + g r
  have hzM : z ∈ M := hM.mem_xConvex hs hr ⟨hδ.1.le, hδ.2.le⟩
  have hz_dom : Multiobjective.StronglyDominates (φ z) (φ r) := fun i ↦ by
    have hsq_i := (hsq i).lt hs hr (hdom i).ne hδ
    rwa [max_eq_right (hdom i).le] at hsq_i
  exact hloc.not_stronglyDominates ⟨hzM, hzN⟩ hz_dom

/-- If every component `φ · i` is semi-strictly quasi-$X$-convex w.r.t. `g`, `μ ≥ 0` with
`μ k > 0`, and `r ∈ M` minimizes `weightedObj μ φ` on `M ∩ N` with neighborhood reachability,
then `r` is globally weakly Pareto efficient on `M`. -/
theorem thm57_globalWeaklyEfficient_of_localMin_weightedObj_reach [Fintype ι] {M N : Set E}
    {g : E → E} {φ : E → ι → ℝ} {μ : ι → ℝ} {r : E}
    (hsq : ∀ i, IsSemistrictlyQuasiXConvexFunOn M g (fun x ↦ φ x i))
    (hμ : ∀ i, 0 ≤ μ i) (k : ι) (hμk : 0 < μ k) (hr : r ∈ M)
    (hloc : IsMinOn (Multiobjective.weightedObj μ φ) (M ∩ N) r)
    (hreach : ∀ s ∈ M, ∃ δ ∈ Ioo (0 : ℝ) 1, δ • (s - r) + g r ∈ N) :
    Multiobjective.IsWeaklyEfficient M φ r := by
  refine Multiobjective.isWeaklyEfficient_iff.mpr ⟨hr, fun s hs hdom ↦ ?_⟩
  obtain ⟨δ, hδ, hzN⟩ := hreach s hs
  let z := δ • (s - r) + g r
  have hzM : z ∈ M := (hsq k).isXConvexSet.mem_xConvex hs hr ⟨hδ.1.le, hδ.2.le⟩
  have hz_lt : ∀ i, φ z i < φ r i := fun i ↦ by
    have hsq_i := (hsq i).lt hs hr (hdom i).ne hδ
    rwa [max_eq_right (hdom i).le] at hsq_i
  have hw_lt : Multiobjective.weightedObj μ φ z < Multiobjective.weightedObj μ φ r := by
    simp only [Multiobjective.weightedObj_apply]
    exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hz_lt i).le (hμ i))
      ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left (hz_lt k) hμk⟩
  exact hw_lt.not_ge ((isMinOn_iff.mp hloc) z ⟨hzM, hzN⟩)

end ReachabilityMultiobjective

section FixedPointAndNormSpecializations

section TVS

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- Specialization of `thm53_globalEfficient_of_reach` when `g r = r`. -/
theorem thm53_globalEfficient_of_eq_self {M : Set E} {g : E → E} {φ : E → ι → ℝ} {r : E}
    (hM : IsXConvexSet g M) (hq : ∀ i, IsQuasiXConvexFunOn M g (fun x ↦ φ x i))
    (hsq : ∀ i, IsSemistrictlyQuasiXConvexFunOn M g (fun x ↦ φ x i))
    (hgr : g r = r) (hloc : Multiobjective.IsLocallyEfficient M φ r) :
    Multiobjective.IsEfficient M φ r := by
  obtain ⟨_, N, hN, hEN⟩ := hloc
  exact thm53_globalEfficient_of_reach hM hq hsq hEN
    (fun s _ ↦ exists_Ioo_xConvex_mem_of_eq_self hgr hN s)

/-- Specialization of `thm54_globalEfficient_of_localMin_weightedObj_reach` when `g r = r`. -/
theorem thm54_globalEfficient_of_localMin_weightedObj_eq_self [Fintype ι] {M : Set E}
    {g : E → E} {φ : E → ι → ℝ} {μ : ι → ℝ} {r : E}
    (hq : ∀ i, IsQuasiXConvexFunOn M g (fun x ↦ φ x i)) (k : ι)
    (hst : IsStrictlyQuasiXConvexFunOn M g (fun x ↦ φ x k))
    (hμ : ∀ i, 0 ≤ μ i) (hμk : 0 < μ k) (hgr : g r = r) (hr : r ∈ M)
    (hloc : IsLocalMinOn (Multiobjective.weightedObj μ φ) M r) :
    Multiobjective.IsEfficient M φ r := by
  obtain ⟨N, hN, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hloc
  exact thm54_globalEfficient_of_localMin_weightedObj_reach hq k hst hμ hμk hr
    (fun y hy ↦ hsub ⟨hy.2, hy.1⟩) (fun s _ ↦ exists_Ioo_xConvex_mem_of_eq_self hgr hN s)

/-- Specialization of `thm55_globalEfficient_of_strict_reach` when `g r = r`. -/
theorem thm55_globalEfficient_of_strict_eq_self {M : Set E} {g : E → E} {φ : E → ι → ℝ} {r : E}
    (hq : ∀ i, IsQuasiXConvexFunOn M g (fun x ↦ φ x i)) (k : ι)
    (hst : IsStrictlyQuasiXConvexFunOn M g (fun x ↦ φ x k))
    (hgr : g r = r) (hloc : Multiobjective.IsLocallyEfficient M φ r) :
    Multiobjective.IsEfficient M φ r := by
  obtain ⟨_, N, hN, hEN⟩ := hloc
  exact thm55_globalEfficient_of_strict_reach hq k hst hEN
    (fun s _ ↦ exists_Ioo_xConvex_mem_of_eq_self hgr hN s)

/-- Specialization of `thm56_globalWeaklyEfficient_of_reach` when `g r = r`. -/
theorem thm56_globalWeaklyEfficient_of_eq_self {M : Set E} {g : E → E} {φ : E → ι → ℝ}
    {r : E} (hM : IsXConvexSet g M)
    (hsq : ∀ i, IsSemistrictlyQuasiXConvexFunOn M g (fun x ↦ φ x i))
    (hgr : g r = r) (hloc : Multiobjective.IsLocallyWeaklyEfficient M φ r) :
    Multiobjective.IsWeaklyEfficient M φ r := by
  obtain ⟨_, N, hN, hWN⟩ := hloc
  exact thm56_globalWeaklyEfficient_of_reach hM hsq hWN
    (fun s _ ↦ exists_Ioo_xConvex_mem_of_eq_self hgr hN s)

/-- Specialization of `thm57_globalWeaklyEfficient_of_localMin_weightedObj_reach` when `g r = r`.
-/
theorem thm57_globalWeaklyEfficient_of_localMin_weightedObj_eq_self [Fintype ι] {M : Set E}
    {g : E → E} {φ : E → ι → ℝ} {μ : ι → ℝ} {r : E}
    (hsq : ∀ i, IsSemistrictlyQuasiXConvexFunOn M g (fun x ↦ φ x i))
    (hμ : ∀ i, 0 ≤ μ i) (k : ι) (hμk : 0 < μ k) (hgr : g r = r) (hr : r ∈ M)
    (hloc : IsLocalMinOn (Multiobjective.weightedObj μ φ) M r) :
    Multiobjective.IsWeaklyEfficient M φ r := by
  obtain ⟨N, hN, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hloc
  exact thm57_globalWeaklyEfficient_of_localMin_weightedObj_reach hsq hμ k hμk hr
    (fun y hy ↦ hsub ⟨hy.2, hy.1⟩) (fun s _ ↦ exists_Ioo_xConvex_mem_of_eq_self hgr hN s)

end TVS

section UniformNormBound

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Specialization under the Section 4 uniform norm bound `‖δ • (s - r) + g r - r‖ < ν` for all
`s, r ∈ M` and `δ ∈ [0, 1]`. -/
theorem thm53_globalEfficient_of_norm_lt {M : Set E} {g : E → E} {φ : E → ι → ℝ} {ν : ℝ} {r : E}
    (hM : IsXConvexSet g M)
    (hbnd : ∀ s ∈ M, ∀ r ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ‖δ • (s - r) + g r - r‖ < ν)
    (hq : ∀ i, IsQuasiXConvexFunOn M g (fun x ↦ φ x i))
    (hsq : ∀ i, IsSemistrictlyQuasiXConvexFunOn M g (fun x ↦ φ x i))
    (hloc : Multiobjective.IsLocallyEfficient M φ r) :
    Multiobjective.IsEfficient M φ r :=
  thm53_globalEfficient_of_eq_self hM hq hsq
    (eqOn_id_of_isXConvexSet_norm_lt hM hbnd r hloc.mem) hloc

/-- Uniform norm-bound specialization of weighted-sum local minimality to global efficiency. -/
theorem thm54_globalEfficient_of_localMin_weightedObj_norm_lt [Fintype ι] {M : Set E}
    {g : E → E} {φ : E → ι → ℝ} {μ : ι → ℝ} {ν : ℝ} {r : E}
    (hbnd : ∀ s ∈ M, ∀ r ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ‖δ • (s - r) + g r - r‖ < ν)
    (hq : ∀ i, IsQuasiXConvexFunOn M g (fun x ↦ φ x i)) (k : ι)
    (hst : IsStrictlyQuasiXConvexFunOn M g (fun x ↦ φ x k))
    (hμ : ∀ i, 0 ≤ μ i) (hμk : 0 < μ k) (hr : r ∈ M)
    (hloc : IsLocalMinOn (Multiobjective.weightedObj μ φ) M r) :
    Multiobjective.IsEfficient M φ r :=
  thm54_globalEfficient_of_localMin_weightedObj_eq_self hq k hst hμ hμk
    (eqOn_id_of_isXConvexSet_norm_lt hst.isXConvexSet hbnd r hr) hr hloc

/-- Uniform norm-bound specialization of strict-component local efficiency to global efficiency. -/
theorem thm55_globalEfficient_of_strict_norm_lt {M : Set E} {g : E → E} {φ : E → ι → ℝ} {ν : ℝ}
    {r : E} (hbnd : ∀ s ∈ M, ∀ r ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ‖δ • (s - r) + g r - r‖ < ν)
    (hq : ∀ i, IsQuasiXConvexFunOn M g (fun x ↦ φ x i)) (k : ι)
    (hst : IsStrictlyQuasiXConvexFunOn M g (fun x ↦ φ x k))
    (hloc : Multiobjective.IsLocallyEfficient M φ r) :
    Multiobjective.IsEfficient M φ r :=
  thm55_globalEfficient_of_strict_eq_self hq k hst
    (eqOn_id_of_isXConvexSet_norm_lt hst.isXConvexSet hbnd r hloc.mem) hloc

/-- Uniform norm-bound specialization of local weak efficiency to global weak efficiency. -/
theorem thm56_globalWeaklyEfficient_of_norm_lt {M : Set E} {g : E → E} {φ : E → ι → ℝ} {ν : ℝ}
    {r : E} (hM : IsXConvexSet g M)
    (hbnd : ∀ s ∈ M, ∀ r ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ‖δ • (s - r) + g r - r‖ < ν)
    (hsq : ∀ i, IsSemistrictlyQuasiXConvexFunOn M g (fun x ↦ φ x i))
    (hloc : Multiobjective.IsLocallyWeaklyEfficient M φ r) :
    Multiobjective.IsWeaklyEfficient M φ r :=
  thm56_globalWeaklyEfficient_of_eq_self hM hsq
    (eqOn_id_of_isXConvexSet_norm_lt hM hbnd r hloc.mem) hloc

/-- Uniform norm-bound specialization of weighted-sum local minimality to global weak efficiency.
-/
theorem thm57_globalWeaklyEfficient_of_localMin_weightedObj_norm_lt [Fintype ι] {M : Set E}
    {g : E → E} {φ : E → ι → ℝ} {μ : ι → ℝ} {ν : ℝ} {r : E}
    (hbnd : ∀ s ∈ M, ∀ r ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ‖δ • (s - r) + g r - r‖ < ν)
    (hsq : ∀ i, IsSemistrictlyQuasiXConvexFunOn M g (fun x ↦ φ x i))
    (hμ : ∀ i, 0 ≤ μ i) (k : ι) (hμk : 0 < μ k) (hr : r ∈ M)
    (hloc : IsLocalMinOn (Multiobjective.weightedObj μ φ) M r) :
    Multiobjective.IsWeaklyEfficient M φ r :=
  thm57_globalWeaklyEfficient_of_localMin_weightedObj_eq_self hsq hμ k hμk
    (eqOn_id_of_isXConvexSet_norm_lt (hsq k).isXConvexSet hbnd r hr) hr hloc

end UniformNormBound

end FixedPointAndNormSpecializations

/-! ### Single-objective specialization (`p = 1`) -/

section SingleObjective

/-- When `p = 1` (`Fin 1`), Pareto efficiency of `Φ : E → Fin 1 → ℝ` on `M` reduces to
feasibility `r ∈ M` and scalar minimization of `fun x ↦ Φ x 0` on `M`. -/
theorem isEfficient_fin_one_iff {U : Type*} {M : Set U} {Φ : U → Fin 1 → ℝ} {r : U} :
    Multiobjective.IsEfficient M Φ r ↔ r ∈ M ∧ IsMinOn (fun x ↦ Φ x 0) M r :=
  Multiobjective.isEfficient_iff_mem_and_isMinOn_unique

/-- Membership in `globalMinimizerSet M φ` is equivalent to Pareto efficiency of the
single-objective vector map `fun x (_ : Fin 1) ↦ φ x` on `M`. -/
theorem mem_globalMinimizerSet_iff_isEfficient_fin_one {E : Type*} {M : Set E} {φ : E → ℝ}
    {r : E} :
    r ∈ globalMinimizerSet M φ ↔
      Multiobjective.IsEfficient M (fun x (_ : Fin 1) ↦ φ x) r := by
  rw [mem_globalMinimizerSet_iff, isEfficient_fin_one_iff]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A strictly quasi-$X$-convex single-objective problem attains its global minimum at most once
on `M`. -/
theorem thm58_unique_solution {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsStrictlyQuasiXConvexFunOn M g φ) : (globalMinimizerSet M φ).Subsingleton :=
  hφ.subsingleton_globalMinimizerSet

/-- Equality form of uniqueness for single-objective global minimizers under strict
quasi-$X$-convexity. -/
theorem thm58_eq_of_isMinOn {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsStrictlyQuasiXConvexFunOn M g φ) {u₁ u₂ : E} (hu₁ : u₁ ∈ M) (hu₂ : u₂ ∈ M)
    (hmin₁ : IsMinOn φ M u₁) (hmin₂ : IsMinOn φ M u₂) : u₁ = u₂ :=
  thm48_unique_globalMin hφ hu₁ hu₂ hmin₁ hmin₂

/-- The global solution set of a quasi-$X$-convex single-objective problem is closed under
`δ • (r - t) + g t`. -/
theorem thm59_isXConvexClosedOn_solutionSet {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsQuasiXConvexFunOn M g φ) : IsXConvexClosedOn g (globalMinimizerSet M φ) :=
  hφ.isXConvexClosedOn_globalMinimizerSet

/-- When nonempty, the global solution set of a quasi-$X$-convex single-objective problem is
$X$-convex w.r.t. `g`. -/
theorem thm59_isXConvexSet_solutionSet {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsQuasiXConvexFunOn M g φ) (hne : (globalMinimizerSet M φ).Nonempty) :
    IsXConvexSet g (globalMinimizerSet M φ) :=
  hφ.isXConvexSet_globalMinimizerSet hne

/-- Infimum-level-set formulation: when a quasi-$X$-convex function `φ` attains its global minimum
on `M`, `{r ∈ M | φ r = sInf (φ '' M)}` is an $X$-convex set w.r.t. `g`. -/
theorem thm59_isXConvexSet_sInf_solutionSet {M : Set E} {g : E → E} {φ : E → ℝ}
    (hφ : IsQuasiXConvexFunOn M g φ) (hne : (globalMinimizerSet M φ).Nonempty) :
    IsXConvexSet g {r ∈ M | φ r = sInf (φ '' M)} := by
  have hEq : {r ∈ M | φ r = sInf (φ '' M)} = globalMinimizerSet M φ := by
    rw [globalMinimizerSet_eq_lowerLevelSet_sInf hne]
    ext r
    simp only [mem_ofPred_eq, mem_lowerLevelSet_iff, and_congr_right_iff]
    intro hrM
    have hbdd : BddBelow (φ '' M) := by
      obtain ⟨r₀, hr₀⟩ := hne
      exact (mem_globalMinimizerSet_iff.mp hr₀).2.bddBelow
    exact ⟨le_of_eq, fun hle ↦ le_antisymm hle (csInf_le hbdd ⟨r, hrM, rfl⟩)⟩
  rw [hEq]
  exact thm59_isXConvexSet_solutionSet hφ hne

end SingleObjective

end Papers.arxiv_2208_06589
