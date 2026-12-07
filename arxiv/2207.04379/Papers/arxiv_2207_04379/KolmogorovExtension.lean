module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, I. A. Sattarov, and
   A. M. Tukhtabaev, "Periodic points of a p-adic operator and their p-adic Gibbs measures",
   arXiv:2207.04379 (v1), https://arxiv.org/abs/2207.04379. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2207_04379.FiniteVolumeGibbs

import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# $p$-adic Kolmogorov Extension on Cylinder Sets for the Hard-Core Model (§4.1)

This module constructs infinite-volume $p$-adic cylinder probability measures on the space of
admissible countable-spin Hard-Core configurations on a Cayley tree `IsCayleyTree` via the
$p$-adic Kolmogorov extension theorem (`main.tex`, `arXiv:2207.04379v1`, §4.1, lines 553–562) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Global admissible configurations, restrictions, and the cylinder algebra**:
   `AdmissibleConfig`, `restrictToBall`, `restrictToBall_surjective`, `restrictBallConfigLe`,
   `ballCylinder`, `ballCylinderSet`, `IsCylinderSet`, and closure of `IsCylinderSet` under `∅`,
   `Set.univ`, complements, unions, and intersections.
2. **$p$-adic cylinder probability measures & Kolmogorov extension**:
   `PadicCylinderMeasure`, `PadicCylinderMeasure.ext_ballCylinder`, multi-step consistency
   `tsum_fiber_isConsistentGibbsFamily`, `kolmogorovCylinderMeasure`,
   `kolmogorovCylinderMeasure_ballCylinder`, and
   `existsUnique_padicCylinderMeasure_of_isConsistentGibbsFamily`.
3. **Cylinder-ratio recovery & injectivity onto effective boundary fields**:
   `finiteVolumeGibbsDist_eq_of_effectiveBoundaryField_eq`,
   `kolmogorovCylinderMeasure_eq_of_effectiveBoundaryField_eq`,
   `padicCylinderMeasure_ratio_eq_effectiveBoundaryField`,
   `effectiveBoundaryField_eq_of_padicCylinderMeasure_eq`, and the concrete witness
   `exists_kolmogorovCylinderMeasure_involutionCayleyTree_two` on
   `SimpleGraph.involutionCayleyTree (Fin 3)`.

## Main declarations

- `Papers.arxiv_2207_04379.AdmissibleConfig`, `Papers.arxiv_2207_04379.restrictToBall`,
  `Papers.arxiv_2207_04379.restrictToBall_surjective`,
  `Papers.arxiv_2207_04379.restrictBallConfigLe`, `Papers.arxiv_2207_04379.ballCylinder`,
  `Papers.arxiv_2207_04379.ballCylinderSet`, `Papers.arxiv_2207_04379.IsCylinderSet`.
- `Papers.arxiv_2207_04379.PadicCylinderMeasure`,
  `Papers.arxiv_2207_04379.PadicCylinderMeasure.ext_ballCylinder`,
  `Papers.arxiv_2207_04379.kolmogorovCylinderMeasure`,
  `Papers.arxiv_2207_04379.kolmogorovCylinderMeasure_ballCylinder`,
  `Papers.arxiv_2207_04379.existsUnique_padicCylinderMeasure_of_isConsistentGibbsFamily`.
- `Papers.arxiv_2207_04379.finiteVolumeGibbsDist_eq_of_effectiveBoundaryField_eq`,
  `Papers.arxiv_2207_04379.kolmogorovCylinderMeasure_eq_of_effectiveBoundaryField_eq`,
  `Papers.arxiv_2207_04379.padicCylinderMeasure_ratio_eq_effectiveBoundaryField`,
  `Papers.arxiv_2207_04379.effectiveBoundaryField_eq_of_padicCylinderMeasure_eq`,
  `Papers.arxiv_2207_04379.finiteVolumePartitionFunction_one_eq`,
  `Papers.arxiv_2207_04379.exists_kolmogorovCylinderMeasure_involutionCayleyTree_two`.

## Source correspondence

- `main.tex` (`arXiv:2207.04379v1`, §4.1, lines 553–562):
  `AdmissibleConfig`, `ballCylinder`, `IsCylinderSet`, `PadicCylinderMeasure`,
  `kolmogorovCylinderMeasure`, `existsUnique_padicCylinderMeasure_of_isConsistentGibbsFamily`.

## Source formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_04379

open Filter Topology
open scoped ZeroAtInfty

section CylinderAlgebra

/-- The type of global admissible countable-spin Hard-Core configurations on $V$. -/
abbrev AdmissibleConfig {V : Type*} (G : SimpleGraph V) : Type _ :=
  {σ : V → ℕ // IsAdmissibleConfig G σ}

/-- Restriction of a global admissible configuration $\sigma$ on $V$ to the finite ball $V_n$. -/
def restrictToBall {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) (σ : AdmissibleConfig G) :
    AdmissibleBallConfig hG x₀ n :=
  ⟨fun x ↦ σ.1 x.1, isAdmissibleBallConfig_iff.mpr fun _ _ hadj ↦
    isAdmissibleConfig_iff.mp σ.2 hadj⟩

@[simp]
theorem restrictToBall_apply {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) (σ : AdmissibleConfig G)
    (x : cayleyBallFinset hG x₀ n) :
    (restrictToBall hG x₀ n σ).1 x = σ.1 x.1 := by rfl

/-- Zero-extending any admissible configuration on $V_n$ to all of $V$ witnesses that
`restrictToBall` is surjective. -/
theorem restrictToBall_surjective {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) :
    Function.Surjective (restrictToBall hG x₀ n) := by
  classical
  intro σ₀
  refine ⟨⟨fun v ↦ if hv : v ∈ cayleyBallFinset hG x₀ n then σ₀.1 ⟨v, hv⟩ else 0,
    isAdmissibleConfig_iff.mpr fun u v hadj ↦ ?_⟩, ?_⟩
  · by_cases hu : u ∈ cayleyBallFinset hG x₀ n
    · by_cases hv : v ∈ cayleyBallFinset hG x₀ n
      · simp only [hu, hv, ↓reduceDIte]
        exact isAdmissibleBallConfig_iff.mp σ₀.2
          (x := ⟨u, mem_cayleyBall_iff.mpr (mem_cayleyBallFinset_iff.mp hu)⟩)
          (y := ⟨v, mem_cayleyBall_iff.mpr (mem_cayleyBallFinset_iff.mp hv)⟩) hadj
      · simp [hu, hv]
    · simp [hu]
  · ext x
    dsimp only [restrictToBall]
    simp [x.2]

/-- Restriction of an admissible configuration on $V_n$ to a smaller ball $V_m$ ($m \le n$). -/
def restrictBallConfigLe {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {m n : ℕ} (hmn : m ≤ n)
    (σ : AdmissibleBallConfig hG x₀ n) : AdmissibleBallConfig hG x₀ m :=
  ⟨fun x ↦ σ.1 ⟨x.1, mem_cayleyBallFinset_iff.mpr ((mem_cayleyBallFinset_iff.mp x.2).trans hmn)⟩,
    isAdmissibleBallConfig_iff.mpr fun x y hadj ↦
      isAdmissibleBallConfig_iff.mp σ.2
        (x := ⟨x.1, mem_cayleyBall_iff.mpr ((mem_cayleyBall_iff.mp x.2).trans hmn)⟩)
        (y := ⟨y.1, mem_cayleyBall_iff.mpr ((mem_cayleyBall_iff.mp y.2).trans hmn)⟩) hadj⟩

@[simp]
theorem restrictBallConfigLe_apply {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {m n : ℕ} (hmn : m ≤ n)
    (σ : AdmissibleBallConfig hG x₀ n) (x : cayleyBallFinset hG x₀ m) :
    (restrictBallConfigLe hG x₀ hmn σ).1 x =
      σ.1 ⟨x.1, mem_cayleyBallFinset_iff.mpr ((mem_cayleyBallFinset_iff.mp x.2).trans hmn)⟩ := by
  rfl

@[simp]
theorem restrictBallConfigLe_self {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) (σ : AdmissibleBallConfig hG x₀ n) :
    restrictBallConfigLe hG x₀ le_rfl σ = σ := by
  ext x; rfl

theorem restrictBallConfigLe_trans {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {m r n : ℕ} (hmr : m ≤ r) (hrn : r ≤ n)
    (σ : AdmissibleBallConfig hG x₀ n) :
    restrictBallConfigLe hG x₀ (hmr.trans hrn) σ =
      restrictBallConfigLe hG x₀ hmr (restrictBallConfigLe hG x₀ hrn σ) := by
  ext x; rfl

@[simp]
theorem restrictBallConfigLe_succ {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) (σ : AdmissibleBallConfig hG x₀ (n + 1)) :
    restrictBallConfigLe hG x₀ (Nat.le_succ n) σ = restrictBallConfig hG x₀ n σ := by
  ext x
  rw [restrictBallConfigLe_apply, restrictBallConfig_apply]

@[simp]
theorem restrictBallConfigLe_restrictToBall {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) {m n : ℕ} (hmn : m ≤ n)
    (σ : AdmissibleConfig G) :
    restrictBallConfigLe hG x₀ hmn (restrictToBall hG x₀ n σ) = restrictToBall hG x₀ m σ := by
  ext x; rfl

/-- Elementary cylinder set with base $\sigma_0 \in \Omega_{V_n}^{\mathrm{adm}}$: all global
admissible configurations agreeing with $\sigma_0$ on $V_n$. -/
def ballCylinder {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) (σ₀ : AdmissibleBallConfig hG x₀ n) :
    Set (AdmissibleConfig G) :=
  {σ | restrictToBall hG x₀ n σ = σ₀}

@[simp, grind =]
theorem mem_ballCylinder_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    {hG : IsCayleyTree G k} {x₀ : V} {n : ℕ} {σ₀ : AdmissibleBallConfig hG x₀ n}
    {σ : AdmissibleConfig G} :
    σ ∈ ballCylinder hG x₀ n σ₀ ↔ restrictToBall hG x₀ n σ = σ₀ := by rfl

/-- Level-$n$ cylinder event generated by a subset $S \subseteq \Omega_{V_n}^{\mathrm{adm}}$. -/
def ballCylinderSet {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) (S : Set (AdmissibleBallConfig hG x₀ n)) :
    Set (AdmissibleConfig G) :=
  {σ | restrictToBall hG x₀ n σ ∈ S}

@[simp, grind =]
theorem mem_ballCylinderSet_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    {hG : IsCayleyTree G k} {x₀ : V} {n : ℕ} {S : Set (AdmissibleBallConfig hG x₀ n)}
    {σ : AdmissibleConfig G} :
    σ ∈ ballCylinderSet hG x₀ n S ↔ restrictToBall hG x₀ n σ ∈ S := by rfl

@[simp]
theorem ballCylinderSet_singleton {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) (σ₀ : AdmissibleBallConfig hG x₀ n) :
    ballCylinderSet hG x₀ n ({σ₀} : Set (AdmissibleBallConfig hG x₀ n)) =
      ballCylinder hG x₀ n σ₀ := by
  ext σ; simp

theorem ballCylinderSet_lift {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {m n : ℕ} (hmn : m ≤ n)
    (S : Set (AdmissibleBallConfig hG x₀ m)) :
    ballCylinderSet hG x₀ m S =
      ballCylinderSet hG x₀ n (restrictBallConfigLe hG x₀ hmn ⁻¹' S) := by
  ext σ
  simp [restrictBallConfigLe_restrictToBall]

/-- A subset $C$ of global admissible configurations is a cylinder set if it is determined on
some finite ball $V_n$ ($n \ge 1$). -/
def IsCylinderSet {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (C : Set (AdmissibleConfig G)) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∃ S : Set (AdmissibleBallConfig hG x₀ n), C = ballCylinderSet hG x₀ n S

theorem isCylinderSet_def {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (C : Set (AdmissibleConfig G)) :
    IsCylinderSet hG x₀ C ↔
      ∃ n : ℕ, 1 ≤ n ∧ ∃ S : Set (AdmissibleBallConfig hG x₀ n),
        C = ballCylinderSet hG x₀ n S := by rfl

theorem isCylinderSet_ballCylinder {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {n : ℕ} (hn : 1 ≤ n)
    (σ₀ : AdmissibleBallConfig hG x₀ n) :
    IsCylinderSet hG x₀ (ballCylinder hG x₀ n σ₀) :=
  ⟨n, hn, {σ₀}, (ballCylinderSet_singleton hG x₀ n σ₀).symm⟩

theorem isCylinderSet_empty {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) :
    IsCylinderSet hG x₀ ∅ :=
  ⟨1, le_rfl, ∅, by ext σ; simp⟩

theorem isCylinderSet_univ {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) :
    IsCylinderSet hG x₀ Set.univ :=
  ⟨1, le_rfl, Set.univ, by ext σ; simp⟩

theorem isCylinderSet_compl {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {A : Set (AdmissibleConfig G)}
    (hA : IsCylinderSet hG x₀ A) :
    IsCylinderSet hG x₀ Aᶜ := by
  rcases hA with ⟨n, hn, S, rfl⟩
  exact ⟨n, hn, Sᶜ, by ext σ; simp⟩

theorem isCylinderSet_union {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {A B : Set (AdmissibleConfig G)}
    (hA : IsCylinderSet hG x₀ A) (hB : IsCylinderSet hG x₀ B) :
    IsCylinderSet hG x₀ (A ∪ B) := by
  rcases hA with ⟨n₁, hn₁, S₁, rfl⟩
  rcases hB with ⟨n₂, hn₂, S₂, rfl⟩
  let N := max n₁ n₂
  refine ⟨N, hn₁.trans (le_max_left n₁ n₂),
    (restrictBallConfigLe hG x₀ (le_max_left n₁ n₂) ⁻¹' S₁) ∪
      (restrictBallConfigLe hG x₀ (le_max_right n₁ n₂) ⁻¹' S₂), ?_⟩
  rw [ballCylinderSet_lift hG x₀ (le_max_left n₁ n₂) S₁,
    ballCylinderSet_lift hG x₀ (le_max_right n₁ n₂) S₂]
  ext σ; simp

theorem isCylinderSet_inter {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {A B : Set (AdmissibleConfig G)}
    (hA : IsCylinderSet hG x₀ A) (hB : IsCylinderSet hG x₀ B) :
    IsCylinderSet hG x₀ (A ∩ B) := by
  have h := isCylinderSet_compl hG x₀ (isCylinderSet_union hG x₀
    (isCylinderSet_compl hG x₀ hA) (isCylinderSet_compl hG x₀ hB))
  simpa [Set.compl_union] using h

end CylinderAlgebra

section KolmogorovMeasure

/-- A $\mathbb{Q}_p$-valued probability measure on the cylinder algebra of global admissible
configurations `AdmissibleConfig G`: normalized ($\mu(\Omega) = 1$, $\mu(\emptyset) = 0$), finitely
additive on disjoint cylinder sets, unconditionally summable on each ball level $n \ge 1$, and
supported on `IsCylinderSet hG x₀`. -/
structure PadicCylinderMeasure {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (p : ℕ) [Fact p.Prime] where
  /-- Mass assigned to a set of global admissible configurations (zero outside cylinder sets). -/
  toFun : Set (AdmissibleConfig G) → ℚ_[p]
  /-- The empty cylinder set has mass $0$. -/
  measure_empty' : toFun ∅ = 0
  /-- The full admissible configuration space has total mass $1$. -/
  measure_univ' : toFun Set.univ = 1
  /-- Finite additivity on disjoint cylinder sets. -/
  measure_union_disjoint' : ∀ {A B : Set (AdmissibleConfig G)},
    IsCylinderSet hG x₀ A → IsCylinderSet hG x₀ B → Disjoint A B →
    toFun (A ∪ B) = toFun A + toFun B
  /-- Unconditional summability of elementary cylinder masses on every ball level $n \ge 1$. -/
  summable_ballCylinder' : ∀ (n : ℕ), 1 ≤ n → ∀ S : Set (AdmissibleBallConfig hG x₀ n),
    Summable (S.indicator fun σ : AdmissibleBallConfig hG x₀ n ↦
      toFun (ballCylinder hG x₀ n σ))
  /-- Mass of a level-$n$ cylinder set equals the unconditional sum over its base configurations. -/
  measure_ballCylinderSet' : ∀ (n : ℕ), 1 ≤ n → ∀ S : Set (AdmissibleBallConfig hG x₀ n),
    toFun (ballCylinderSet hG x₀ n S) =
      ∑' σ : AdmissibleBallConfig hG x₀ n,
        S.indicator (fun σ ↦ toFun (ballCylinder hG x₀ n σ)) σ
  /-- Non-cylinder sets are assigned canonical default value $0$. -/
  zero_of_not_isCylinderSet' : ∀ {A : Set (AdmissibleConfig G)},
    ¬ IsCylinderSet hG x₀ A → toFun A = 0

instance {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (p : ℕ) [Fact p.Prime] :
    CoeFun (PadicCylinderMeasure hG x₀ p) (fun _ ↦ Set (AdmissibleConfig G) → ℚ_[p]) :=
  ⟨PadicCylinderMeasure.toFun⟩

namespace PadicCylinderMeasure

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
  {hG : IsCayleyTree G k} {x₀ : V} {p : ℕ} [Fact p.Prime]

theorem measure_empty (μ : PadicCylinderMeasure hG x₀ p) : μ ∅ = 0 := μ.measure_empty'

theorem measure_univ (μ : PadicCylinderMeasure hG x₀ p) : μ Set.univ = 1 := μ.measure_univ'

theorem measure_union_disjoint (μ : PadicCylinderMeasure hG x₀ p)
    {A B : Set (AdmissibleConfig G)} (hA : IsCylinderSet hG x₀ A) (hB : IsCylinderSet hG x₀ B)
    (hdisj : Disjoint A B) :
    μ (A ∪ B) = μ A + μ B :=
  μ.measure_union_disjoint' hA hB hdisj

theorem measure_compl (μ : PadicCylinderMeasure hG x₀ p) {A : Set (AdmissibleConfig G)}
    (hA : IsCylinderSet hG x₀ A) :
    μ Aᶜ = 1 - μ A := by
  have h := μ.measure_union_disjoint hA (isCylinderSet_compl hG x₀ hA) disjoint_compl_right
  rw [Set.union_compl_self, μ.measure_univ] at h
  exact eq_sub_of_add_eq' h.symm

theorem summable_ballCylinder (μ : PadicCylinderMeasure hG x₀ p) (n : ℕ) (hn : 1 ≤ n)
    (S : Set (AdmissibleBallConfig hG x₀ n)) :
    Summable (S.indicator fun σ : AdmissibleBallConfig hG x₀ n ↦
      μ (ballCylinder hG x₀ n σ)) :=
  μ.summable_ballCylinder' n hn S

theorem measure_ballCylinderSet (μ : PadicCylinderMeasure hG x₀ p) (n : ℕ) (hn : 1 ≤ n)
    (S : Set (AdmissibleBallConfig hG x₀ n)) :
    μ (ballCylinderSet hG x₀ n S) =
      ∑' σ : AdmissibleBallConfig hG x₀ n,
        S.indicator (fun σ ↦ μ (ballCylinder hG x₀ n σ)) σ :=
  μ.measure_ballCylinderSet' n hn S

theorem zero_of_not_isCylinderSet (μ : PadicCylinderMeasure hG x₀ p)
    {A : Set (AdmissibleConfig G)} (hA : ¬ IsCylinderSet hG x₀ A) :
    μ A = 0 :=
  μ.zero_of_not_isCylinderSet' hA

/-- Extensionality on elementary ball cylinders: two `PadicCylinderMeasure`s coinciding on all
elementary ball cylinders `ballCylinder hG x₀ n σ₀` ($n \ge 1$) are identical. -/
@[ext]
theorem ext_ballCylinder {μ₁ μ₂ : PadicCylinderMeasure hG x₀ p}
    (h : ∀ (n : ℕ), 1 ≤ n → ∀ σ₀ : AdmissibleBallConfig hG x₀ n,
      μ₁ (ballCylinder hG x₀ n σ₀) = μ₂ (ballCylinder hG x₀ n σ₀)) :
    μ₁ = μ₂ := by
  classical
  cases μ₁ with | mk f₁ e₁ u₁ ud₁ s₁ m₁ z₁ =>
  cases μ₂ with | mk f₂ e₂ u₂ ud₂ s₂ m₂ z₂ =>
  congr 1
  funext A
  by_cases hA : IsCylinderSet hG x₀ A
  · rcases hA with ⟨n, hn, S, rfl⟩
    rw [m₁ n hn S, m₂ n hn S]
    refine tsum_congr fun σ ↦ ?_
    by_cases hσ : σ ∈ S
    · simp only [Set.indicator_of_mem hσ]
      exact h n hn σ
    · simp [hσ]
  · rw [z₁ hA, z₂ hA]

end PadicCylinderMeasure

private lemma summable_indicator_mem {α : Type*} {p : ℕ} [Fact p.Prime] (f : α → ℚ_[p])
    (hf : Summable f) (S : Set α) :
    Summable (S.indicator f) :=
  hf.indicator S

/-- Multi-step marginal consistency: for any consistent family $(\mu^{(n)})$ and $1 \le m \le n$,
summing $\mu^{(n)}$ over all admissible extensions of $\sigma_0 \in \Omega_{V_m}^{\mathrm{adm}}$
recovers $\mu^{(m)}(\sigma_0)$. -/
theorem tsum_fiber_isConsistentGibbsFamily {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    {lam nu : ℕ → ℚ_[p]} (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    {z : V → ℕ → ℚ_[p]} (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (hcons : IsConsistentGibbsFamily hG x₀ lam nu z)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (σ₀ : AdmissibleBallConfig hG x₀ m) :
    (∑' σ : {σ : AdmissibleBallConfig hG x₀ n // restrictBallConfigLe hG x₀ hmn σ = σ₀},
        finiteVolumeGibbsDist hG x₀ n lam nu z σ.1.1) =
      finiteVolumeGibbsDist hG x₀ m lam nu z σ₀.1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  suffices h_main : ∀ (d : ℕ) (hmd : m ≤ m + d),
      (∑' σ : {σ : AdmissibleBallConfig hG x₀ (m + d) //
          restrictBallConfigLe hG x₀ hmd σ = σ₀},
          finiteVolumeGibbsDist hG x₀ (m + d) lam nu z σ.1.1) =
        finiteVolumeGibbsDist hG x₀ m lam nu z σ₀.1 from
    h_main d hmn
  intro d
  induction d with
  | zero =>
    intro hmd
    have hsub : Subsingleton {σ : AdmissibleBallConfig hG x₀ (m + 0) //
        restrictBallConfigLe hG x₀ hmd σ = σ₀} :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (by
        have ha' : a = σ₀ := by simpa using ha
        have hb' : b = σ₀ := by simpa using hb
        exact ha'.trans hb'.symm)⟩
    let σ_uniq : {σ : AdmissibleBallConfig hG x₀ (m + 0) //
        restrictBallConfigLe hG x₀ hmd σ = σ₀} := ⟨σ₀, by simp⟩
    have hts : (∑' σ : {σ : AdmissibleBallConfig hG x₀ (m + 0) //
          restrictBallConfigLe hG x₀ hmd σ = σ₀},
          finiteVolumeGibbsDist hG x₀ (m + 0) lam nu z σ.1.1) =
        finiteVolumeGibbsDist hG x₀ (m + 0) lam nu z σ_uniq.1.1 :=
      tsum_eq_single σ_uniq (fun x hx ↦ absurd (Subsingleton.elim x σ_uniq) hx)
    simpa [σ_uniq] using hts
  | succ d ih =>
    intro hm_s
    have hm_d : m ≤ m + d := Nat.le_add_right m d
    let e : {σ : AdmissibleBallConfig hG x₀ (m + (d + 1)) //
        restrictBallConfigLe hG x₀ hm_s σ = σ₀} ≃
        Σ τ : {τ : AdmissibleBallConfig hG x₀ (m + d) //
          restrictBallConfigLe hG x₀ hm_d τ = σ₀},
          {σ : AdmissibleBallConfig hG x₀ (m + d + 1) //
            restrictBallConfig hG x₀ (m + d) σ = τ.1} :=
      { toFun := fun σ ↦
          ⟨⟨restrictBallConfig hG x₀ (m + d) σ.1, by
            have h := σ.2
            rwa [restrictBallConfigLe_trans hG x₀ hm_d (Nat.le_succ (m + d)) σ.1,
              restrictBallConfigLe_succ] at h⟩,
           ⟨σ.1, rfl⟩⟩
        invFun := fun p ↦
          ⟨p.2.1, by
            rw [restrictBallConfigLe_trans hG x₀ hm_d (Nat.le_succ (m + d)) p.2.1,
              restrictBallConfigLe_succ, p.2.2, p.1.2]⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext rfl
        right_inv := fun ⟨⟨τ, hτ⟩, ⟨σ, hσ⟩⟩ ↦
          Sigma.ext (Subtype.ext hσ) (by cases hσ; rfl) }
    have hsum_succ := summable_finiteVolumeGibbsDist hG x₀ (m + d + 1) htend hz
    have hsum_e :
        Summable (fun p : Σ τ : {τ : AdmissibleBallConfig hG x₀ (m + d) //
          restrictBallConfigLe hG x₀ hm_d τ = σ₀},
          {σ : AdmissibleBallConfig hG x₀ (m + d + 1) //
            restrictBallConfig hG x₀ (m + d) σ = τ.1} ↦
          finiteVolumeGibbsDist hG x₀ (m + d + 1) lam nu z p.2.1.1) := by
      let g : (Σ τ : {τ : AdmissibleBallConfig hG x₀ (m + d) //
            restrictBallConfigLe hG x₀ hm_d τ = σ₀},
            {σ : AdmissibleBallConfig hG x₀ (m + d + 1) //
              restrictBallConfig hG x₀ (m + d) σ = τ.1}) →
          AdmissibleBallConfig hG x₀ (m + d + 1) := fun p ↦ p.2.1
      change Summable ((fun σ : AdmissibleBallConfig hG x₀ (m + d + 1) ↦
        finiteVolumeGibbsDist hG x₀ (m + d + 1) lam nu z σ.1) ∘ g)
      refine hsum_succ.comp_injective fun p₁ p₂ hp ↦ ?_
      dsimp only [g] at hp
      have hfst : p₁.1 = p₂.1 := Subtype.ext (by
        calc p₁.1.1 = restrictBallConfig hG x₀ (m + d) p₁.2.1 := p₁.2.2.symm
          _ = restrictBallConfig hG x₀ (m + d) p₂.2.1 := congrArg _ hp
          _ = p₂.1.1 := p₂.2.2)
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      dsimp only at hfst hp
      subst hfst
      congr 1
      exact Subtype.ext hp
    calc (∑' σ : {σ : AdmissibleBallConfig hG x₀ (m + (d + 1)) //
            restrictBallConfigLe hG x₀ hm_s σ = σ₀},
            finiteVolumeGibbsDist hG x₀ (m + (d + 1)) lam nu z σ.1.1)
        = ∑' p : Σ τ : {τ : AdmissibleBallConfig hG x₀ (m + d) //
            restrictBallConfigLe hG x₀ hm_d τ = σ₀},
            {σ : AdmissibleBallConfig hG x₀ (m + d + 1) //
              restrictBallConfig hG x₀ (m + d) σ = τ.1},
            finiteVolumeGibbsDist hG x₀ (m + d + 1) lam nu z p.2.1.1 :=
          e.tsum_eq (fun p ↦ finiteVolumeGibbsDist hG x₀ (m + d + 1) lam nu z p.2.1.1)
      _ = ∑' τ : {τ : AdmissibleBallConfig hG x₀ (m + d) //
            restrictBallConfigLe hG x₀ hm_d τ = σ₀},
            ∑' σ : {σ : AdmissibleBallConfig hG x₀ (m + d + 1) //
              restrictBallConfig hG x₀ (m + d) σ = τ.1},
              finiteVolumeGibbsDist hG x₀ (m + d + 1) lam nu z σ.1.1 :=
          hsum_e.tsum_sigma' (fun _ ↦ hsum_succ.comp_injective Subtype.coe_injective)
      _ = ∑' τ : {τ : AdmissibleBallConfig hG x₀ (m + d) //
            restrictBallConfigLe hG x₀ hm_d τ = σ₀},
            finiteVolumeGibbsDist hG x₀ (m + d) lam nu z τ.1.1 := by
          refine tsum_congr fun τ ↦ (isConsistentGibbsFamily_iff.mp hcons).2 (m + d) (by omega) τ.1
      _ = finiteVolumeGibbsDist hG x₀ m lam nu z σ₀.1 := ih hm_d

private lemma tsum_ballCylinderSet_lift_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    {lam nu : ℕ → ℚ_[p]} (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    {z : V → ℕ → ℚ_[p]} (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (hcons : IsConsistentGibbsFamily hG x₀ lam nu z)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (S : Set (AdmissibleBallConfig hG x₀ m)) :
    (∑' σ : AdmissibleBallConfig hG x₀ n,
        (restrictBallConfigLe hG x₀ hmn ⁻¹' S).indicator
          (fun σ ↦ finiteVolumeGibbsDist hG x₀ n lam nu z σ.1) σ) =
      ∑' σ₀ : AdmissibleBallConfig hG x₀ m,
        S.indicator (fun σ₀ ↦ finiteVolumeGibbsDist hG x₀ m lam nu z σ₀.1) σ₀ := by
  have hsum_n := summable_finiteVolumeGibbsDist hG x₀ n htend hz
  have hsum_ind : Summable ((restrictBallConfigLe hG x₀ hmn ⁻¹' S).indicator
      fun σ : AdmissibleBallConfig hG x₀ n ↦ finiteVolumeGibbsDist hG x₀ n lam nu z σ.1) :=
    summable_indicator_mem _ hsum_n _
  rw [← (Equiv.sigmaFiberEquiv (restrictBallConfigLe hG x₀ hmn)).tsum_eq
    ((restrictBallConfigLe hG x₀ hmn ⁻¹' S).indicator
      fun σ ↦ finiteVolumeGibbsDist hG x₀ n lam nu z σ.1)]
  have hsum_sig := hsum_ind.comp_injective
    (Equiv.sigmaFiberEquiv (restrictBallConfigLe hG x₀ hmn)).injective
  erw [hsum_sig.tsum_sigma' (fun _ ↦ hsum_ind.comp_injective Subtype.coe_injective)]
  dsimp only [Function.comp_apply]
  refine tsum_congr fun σ₀ ↦ ?_
  by_cases hσ₀ : σ₀ ∈ S
  · have hcongr : (∑' σ : {x : AdmissibleBallConfig hG x₀ n //
        restrictBallConfigLe hG x₀ hmn x = σ₀},
        (restrictBallConfigLe hG x₀ hmn ⁻¹' S).indicator
          (fun τ ↦ finiteVolumeGibbsDist hG x₀ n lam nu z τ.1)
          ((Equiv.sigmaFiberEquiv (restrictBallConfigLe hG x₀ hmn)) ⟨σ₀, σ⟩)) =
        ∑' σ : {x : AdmissibleBallConfig hG x₀ n //
          restrictBallConfigLe hG x₀ hmn x = σ₀},
          finiteVolumeGibbsDist hG x₀ n lam nu z σ.1.1 :=
      tsum_congr fun σ ↦ Set.indicator_of_mem (by simpa [σ.2] using hσ₀) _
    rw [hcongr, tsum_fiber_isConsistentGibbsFamily hG x₀ htend hz hcons hm hmn σ₀,
      Set.indicator_of_mem hσ₀]
  · have hcongr : (∑' σ : {x : AdmissibleBallConfig hG x₀ n //
        restrictBallConfigLe hG x₀ hmn x = σ₀},
        (restrictBallConfigLe hG x₀ hmn ⁻¹' S).indicator
          (fun τ ↦ finiteVolumeGibbsDist hG x₀ n lam nu z τ.1)
          ((Equiv.sigmaFiberEquiv (restrictBallConfigLe hG x₀ hmn)) ⟨σ₀, σ⟩)) = 0 := by
      have hzero : ∀ σ : {x : AdmissibleBallConfig hG x₀ n //
            restrictBallConfigLe hG x₀ hmn x = σ₀},
          (restrictBallConfigLe hG x₀ hmn ⁻¹' S).indicator
            (fun τ ↦ finiteVolumeGibbsDist hG x₀ n lam nu z τ.1)
            ((Equiv.sigmaFiberEquiv (restrictBallConfigLe hG x₀ hmn)) ⟨σ₀, σ⟩) = 0 :=
        fun σ ↦ Set.indicator_of_notMem (by simpa [σ.2] using hσ₀) _
      exact (tsum_congr hzero).trans tsum_zero
    rw [hcongr, Set.indicator_of_notMem hσ₀]

private lemma levelMass_eq_of_ballCylinderSet_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    {lam nu : ℕ → ℚ_[p]} (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    {z : V → ℕ → ℚ_[p]} (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (hcons : IsConsistentGibbsFamily hG x₀ lam nu z)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {S₁ : Set (AdmissibleBallConfig hG x₀ m)} {S₂ : Set (AdmissibleBallConfig hG x₀ n)}
    (heq : ballCylinderSet hG x₀ m S₁ = ballCylinderSet hG x₀ n S₂) :
    (∑' σ₁ : AdmissibleBallConfig hG x₀ m,
        S₁.indicator (fun σ₁ ↦ finiteVolumeGibbsDist hG x₀ m lam nu z σ₁.1) σ₁) =
      ∑' σ₂ : AdmissibleBallConfig hG x₀ n,
        S₂.indicator (fun σ₂ ↦ finiteVolumeGibbsDist hG x₀ n lam nu z σ₂.1) σ₂ := by
  let N := max m n
  have h1 : restrictBallConfigLe hG x₀ (le_max_left m n) ⁻¹' S₁ =
      restrictBallConfigLe hG x₀ (le_max_right m n) ⁻¹' S₂ := by
    ext τ
    obtain ⟨σ, rfl⟩ := restrictToBall_surjective hG x₀ N τ
    have hmem := Set.ext_iff.mp heq σ
    simp only [mem_ballCylinderSet_iff] at hmem
    rw [Set.mem_preimage, Set.mem_preimage, restrictBallConfigLe_restrictToBall,
      restrictBallConfigLe_restrictToBall]
    exact hmem
  calc (∑' σ₁ : AdmissibleBallConfig hG x₀ m,
          S₁.indicator (fun σ₁ ↦ finiteVolumeGibbsDist hG x₀ m lam nu z σ₁.1) σ₁)
      = ∑' τ : AdmissibleBallConfig hG x₀ N,
          (restrictBallConfigLe hG x₀ (le_max_left m n) ⁻¹' S₁).indicator
            (fun τ ↦ finiteVolumeGibbsDist hG x₀ N lam nu z τ.1) τ :=
          (tsum_ballCylinderSet_lift_eq hG x₀ htend hz hcons hm (le_max_left m n) S₁).symm
    _ = ∑' τ : AdmissibleBallConfig hG x₀ N,
          (restrictBallConfigLe hG x₀ (le_max_right m n) ⁻¹' S₂).indicator
            (fun τ ↦ finiteVolumeGibbsDist hG x₀ N lam nu z τ.1) τ := by rw [h1]
    _ = ∑' σ₂ : AdmissibleBallConfig hG x₀ n,
          S₂.indicator (fun σ₂ ↦ finiteVolumeGibbsDist hG x₀ n lam nu z σ₂.1) σ₂ :=
          tsum_ballCylinderSet_lift_eq hG x₀ htend hz hcons hn (le_max_right m n) S₂

private noncomputable def kolmogorovMass {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (A : Set (AdmissibleConfig G)) : ℚ_[p] :=
  @dite ℚ_[p] (IsCylinderSet hG x₀ A) (Classical.propDecidable _)
    (fun hA ↦
      let n := Classical.choose hA
      let S := Classical.choose (Classical.choose_spec hA).2
      ∑' σ : AdmissibleBallConfig hG x₀ n,
        S.indicator (fun σ ↦ finiteVolumeGibbsDist hG x₀ n lam nu z σ.1) σ)
    (fun _ ↦ 0)

private lemma kolmogorovMass_ballCylinderSet {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (hcons : IsConsistentGibbsFamily hG x₀ lam nu z)
    {n : ℕ} (hn : 1 ≤ n) (S : Set (AdmissibleBallConfig hG x₀ n)) :
    kolmogorovMass hG x₀ lam nu z (ballCylinderSet hG x₀ n S) =
      ∑' σ : AdmissibleBallConfig hG x₀ n,
        S.indicator (fun σ ↦ finiteVolumeGibbsDist hG x₀ n lam nu z σ.1) σ := by
  have hc : IsCylinderSet hG x₀ (ballCylinderSet hG x₀ n S) := ⟨n, hn, S, rfl⟩
  dsimp only [kolmogorovMass]
  simp only [hc, ↓reduceDIte]
  exact levelMass_eq_of_ballCylinderSet_eq hG x₀ htend hz hcons
    (Classical.choose_spec hc).1 hn (Classical.choose_spec (Classical.choose_spec hc).2).symm

private lemma kolmogorovMass_ballCylinder {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (hcons : IsConsistentGibbsFamily hG x₀ lam nu z)
    {n : ℕ} (hn : 1 ≤ n) (σ₀ : AdmissibleBallConfig hG x₀ n) :
    kolmogorovMass hG x₀ lam nu z (ballCylinder hG x₀ n σ₀) =
      finiteVolumeGibbsDist hG x₀ n lam nu z σ₀.1 := by
  rw [← ballCylinderSet_singleton hG x₀ n σ₀,
    kolmogorovMass_ballCylinderSet hG x₀ lam nu z htend hz hcons hn]
  exact (tsum_eq_single σ₀ (fun σ hσ ↦ Set.indicator_of_notMem hσ _)).trans
    (Set.indicator_of_mem rfl _)

/-- The infinite-volume $p$-adic Gibbs cylinder measure on `AdmissibleConfig G` obtained by
$p$-adic Kolmogorov extension from a consistent family of finite-volume Hard-Core distributions
$(\mu^{(n)})_{n \ge 1}$. -/
noncomputable def kolmogorovCylinderMeasure {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (hcons : IsConsistentGibbsFamily hG x₀ lam nu z) :
    PadicCylinderMeasure hG x₀ p where
  toFun := kolmogorovMass hG x₀ lam nu z
  measure_empty' := by
    have he : (∅ : Set (AdmissibleConfig G)) =
        ballCylinderSet hG x₀ 1 (∅ : Set (AdmissibleBallConfig hG x₀ 1)) := by
      ext σ; simp
    rw [he, kolmogorovMass_ballCylinderSet hG x₀ lam nu z htend hz hcons le_rfl]
    simp
  measure_univ' := by
    have hu : (Set.univ : Set (AdmissibleConfig G)) =
        ballCylinderSet hG x₀ 1 (Set.univ : Set (AdmissibleBallConfig hG x₀ 1)) := by
      ext σ; simp
    rw [hu, kolmogorovMass_ballCylinderSet hG x₀ lam nu z htend hz hcons le_rfl]
    simpa using tsum_finiteVolumeGibbsDist_eq_one hG x₀ 1 htend hz
      ((isConsistentGibbsFamily_iff.mp hcons).1 1 le_rfl)
  measure_union_disjoint' {A B} hA hB hdisj := by
    rcases hA with ⟨n₁, hn₁, S₁, rfl⟩
    rcases hB with ⟨n₂, hn₂, S₂, rfl⟩
    let N := max n₁ n₂
    let T₁ := restrictBallConfigLe hG x₀ (le_max_left n₁ n₂) ⁻¹' S₁
    let T₂ := restrictBallConfigLe hG x₀ (le_max_right n₁ n₂) ⁻¹' S₂
    have hN : 1 ≤ N := hn₁.trans (le_max_left n₁ n₂)
    have hA_eq : ballCylinderSet hG x₀ n₁ S₁ = ballCylinderSet hG x₀ N T₁ :=
      ballCylinderSet_lift hG x₀ (le_max_left n₁ n₂) S₁
    have hB_eq : ballCylinderSet hG x₀ n₂ S₂ = ballCylinderSet hG x₀ N T₂ :=
      ballCylinderSet_lift hG x₀ (le_max_right n₁ n₂) S₂
    have hT_disj : Disjoint T₁ T₂ := by
      rw [Set.disjoint_left]
      intro τ hτ₁ hτ₂
      obtain ⟨σ, rfl⟩ := restrictToBall_surjective hG x₀ N τ
      have h1 : σ ∈ ballCylinderSet hG x₀ N T₁ := hτ₁
      have h2 : σ ∈ ballCylinderSet hG x₀ N T₂ := hτ₂
      rw [← hA_eq] at h1
      rw [← hB_eq] at h2
      exact (Set.disjoint_left.mp hdisj h1) h2
    have hU_eq : ballCylinderSet hG x₀ n₁ S₁ ∪ ballCylinderSet hG x₀ n₂ S₂ =
        ballCylinderSet hG x₀ N (T₁ ∪ T₂) := by
      rw [hA_eq, hB_eq]; ext σ; simp
    rw [hU_eq, hA_eq, hB_eq,
      kolmogorovMass_ballCylinderSet hG x₀ lam nu z htend hz hcons hN (T₁ ∪ T₂),
      kolmogorovMass_ballCylinderSet hG x₀ lam nu z htend hz hcons hN T₁,
      kolmogorovMass_ballCylinderSet hG x₀ lam nu z htend hz hcons hN T₂]
    have hsumN := summable_finiteVolumeGibbsDist hG x₀ N htend hz
    have hsum1 := summable_indicator_mem _ hsumN T₁
    have hsum2 := summable_indicator_mem _ hsumN T₂
    rw [← hsum1.tsum_add hsum2]
    refine tsum_congr fun σ ↦ ?_
    exact Set.indicator_union_of_notMem_inter
      (fun hmem ↦ (Set.disjoint_left.mp hT_disj hmem.1) hmem.2) _
  summable_ballCylinder' n hn S := by
    have hcongr : (S.indicator fun σ₀ : AdmissibleBallConfig hG x₀ n ↦
        kolmogorovMass hG x₀ lam nu z (ballCylinder hG x₀ n σ₀)) =
        S.indicator fun σ₀ ↦ finiteVolumeGibbsDist hG x₀ n lam nu z σ₀.1 := by
      ext σ₀
      by_cases hσ₀ : σ₀ ∈ S
      · simp [Set.indicator_of_mem hσ₀,
          kolmogorovMass_ballCylinder hG x₀ lam nu z htend hz hcons hn σ₀]
      · simp [Set.indicator_of_notMem hσ₀]
    rw [hcongr]
    exact summable_indicator_mem _ (summable_finiteVolumeGibbsDist hG x₀ n htend hz) S
  measure_ballCylinderSet' n hn S := by
    rw [kolmogorovMass_ballCylinderSet hG x₀ lam nu z htend hz hcons hn S]
    refine tsum_congr fun σ₀ ↦ ?_
    by_cases hσ₀ : σ₀ ∈ S
    · simp [Set.indicator_of_mem hσ₀,
        kolmogorovMass_ballCylinder hG x₀ lam nu z htend hz hcons hn σ₀]
    · simp [Set.indicator_of_notMem hσ₀]
  zero_of_not_isCylinderSet' {A} hA := by
    dsimp only [kolmogorovMass]
    simp only [hA, ↓reduceDIte]

/-- On every elementary ball cylinder `ballCylinder hG x₀ n σ₀` ($n \ge 1$), the Kolmogorov
extension `kolmogorovCylinderMeasure` coincides with the finite-volume distribution
`finiteVolumeGibbsDist`. -/
@[simp]
theorem kolmogorovCylinderMeasure_ballCylinder {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (hcons : IsConsistentGibbsFamily hG x₀ lam nu z)
    {n : ℕ} (hn : 1 ≤ n) (σ₀ : AdmissibleBallConfig hG x₀ n) :
    kolmogorovCylinderMeasure hG x₀ lam nu z htend hz hcons (ballCylinder hG x₀ n σ₀) =
      finiteVolumeGibbsDist hG x₀ n lam nu z σ₀.1 :=
  kolmogorovMass_ballCylinder hG x₀ lam nu z htend hz hcons hn σ₀

/-- **$p$-adic Kolmogorov extension theorem on Cayley trees** (`main.tex`, lines 553–554):
every consistent family of finite-volume Hard-Core distributions $(\mu^{(n)})_{n \ge 1}$ extends
uniquely to an infinite-volume `PadicCylinderMeasure` coinciding with $\mu^{(n)}$ on all
elementary ball cylinders `ballCylinder hG x₀ n σ₀` ($n \ge 1$). -/
theorem existsUnique_padicCylinderMeasure_of_isConsistentGibbsFamily
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (hcons : IsConsistentGibbsFamily hG x₀ lam nu z) :
    ∃! μ : PadicCylinderMeasure hG x₀ p,
      ∀ (n : ℕ), 1 ≤ n → ∀ σ₀ : AdmissibleBallConfig hG x₀ n,
        μ (ballCylinder hG x₀ n σ₀) = finiteVolumeGibbsDist hG x₀ n lam nu z σ₀.1 := by
  refine ⟨kolmogorovCylinderMeasure hG x₀ lam nu z htend hz hcons,
    fun n hn σ₀ ↦ kolmogorovCylinderMeasure_ballCylinder hG x₀ lam nu z htend hz hcons hn σ₀,
    fun μ hμ ↦ PadicCylinderMeasure.ext_ballCylinder fun n hn σ₀ ↦ by
      rw [hμ n hn σ₀,
        kolmogorovCylinderMeasure_ballCylinder hG x₀ lam nu z htend hz hcons hn σ₀]⟩

end KolmogorovMeasure

section BridgeAndRecovery

/-- Under vacuum normalization $\lambda_0 \nu(0) = 1$ and $z_{0, x} = 1$, `finiteVolumeGibbsWeight`
on $V_n$ ($n \ge 1$) depends only on `effectiveBoundaryField` at vertices $x \neq x_0$ (and on
$\lambda_i \nu(i)$ inside $V_n \setminus W_n$). -/
theorem finiteVolumeGibbsWeight_eq_of_effectiveBoundaryField_eq
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z₁ z₂ : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz₁ : ∀ x, BddAbove (Set.range fun i ↦ ‖z₁ x i‖))
    (hz₂ : ∀ x, BddAbove (Set.range fun i ↦ ‖z₂ x i‖))
    (h0 : lam 0 * nu 0 = 1) (hz0₁ : ∀ x, z₁ x 0 = 1) (hz0₂ : ∀ x, z₂ x 0 = 1)
    (heff : ∀ x ≠ x₀,
      effectiveBoundaryField lam nu z₁ htend hz₁ x =
        effectiveBoundaryField lam nu z₂ htend hz₂ x)
    {n : ℕ} (hn : 1 ≤ n) (σ : cayleyBallFinset hG x₀ n → ℕ) :
    finiteVolumeGibbsWeight hG x₀ n lam nu z₁ σ =
      finiteVolumeGibbsWeight hG x₀ n lam nu z₂ σ := by
  classical
  have hsp_ne : ∀ x ∈ cayleySphereFinset hG x₀ n, x ≠ x₀ := by
    intro x hx hxeq
    have hd := mem_cayleySphereFinset_iff.mp hx
    rw [hxeq, SimpleGraph.dist_self] at hd; omega
  let g : V → ℚ_[p] := fun v ↦
    if hv : v ∈ cayleyBallFinset hG x₀ n then lam (σ ⟨v, hv⟩) * nu (σ ⟨v, hv⟩) else 1
  have hsplit : ∀ (z : V → ℕ → ℚ_[p]) (hz0 : ∀ x, z x 0 = 1)
      (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖)),
      finiteVolumeGibbsWeight hG x₀ n lam nu z σ =
        (∏ v ∈ cayleyBallFinset hG x₀ n \ cayleySphereFinset hG x₀ n, g v) *
          ∏ x : cayleySphereFinset hG x₀ n,
            if σ ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2⟩ = 0 then 1
            else effectiveBoundaryField lam nu z htend hz x.1
              (σ ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2⟩ - 1) := by
    intro z hz0 hz
    rw [finiteVolumeGibbsWeight_def]
    have hball_split :
        (∏ v : cayleyBallFinset hG x₀ n, lam (σ v) * nu (σ v)) =
          (∏ v ∈ cayleyBallFinset hG x₀ n \ cayleySphereFinset hG x₀ n, g v) *
          ∏ x : cayleySphereFinset hG x₀ n,
            lam (σ ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2⟩) *
              nu (σ ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2⟩) := by
      have h1 : (∏ v : cayleyBallFinset hG x₀ n, lam (σ v) * nu (σ v)) =
          ∏ v ∈ cayleyBallFinset hG x₀ n, g v := by
        rw [← Finset.prod_coe_sort (cayleyBallFinset hG x₀ n) g]
        exact Finset.prod_congr rfl fun v _ ↦ by
          dsimp only [g]
          split_ifs with h
          · rfl
          · exact absurd v.2 h
      have h3 : (∏ x : cayleySphereFinset hG x₀ n,
          lam (σ ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2⟩) *
            nu (σ ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2⟩)) =
          ∏ x ∈ cayleySphereFinset hG x₀ n, g x := by
        rw [← Finset.prod_coe_sort (cayleySphereFinset hG x₀ n) g]
        exact Finset.prod_congr rfl fun x _ ↦ by
          dsimp only [g]
          split_ifs with h
          · rfl
          · exact absurd (cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2) h
      rw [h1, h3]
      have hsdiff : cayleyBallFinset hG x₀ n \ cayleySphereFinset hG x₀ n ∪
          cayleySphereFinset hG x₀ n = cayleyBallFinset hG x₀ n :=
        Finset.sdiff_union_of_subset (fun x hx ↦
          mem_cayleyBallFinset_iff.mpr ((mem_cayleySphereFinset_iff.mp hx).le))
      rw [← Finset.prod_union Finset.sdiff_disjoint, hsdiff]
    rw [hball_split, mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    cases hval : σ ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2⟩ with
    | zero => simp [h0, hz0]
    | succ i =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, effectiveBoundaryField_apply]
  rw [hsplit z₁ hz0₁ hz₁, hsplit z₂ hz0₂ hz₂]
  congr 1
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  by_cases hval : σ ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2⟩ = 0
  · simp [hval]
  · simp only [hval, ↓reduceIte]
    exact congrFun (congrArg (fun f : C₀(ℕ, ℚ_[p]) ↦ (f : ℕ → ℚ_[p]))
      (heff x.1 (hsp_ne x.1 x.2))) _

/-- Under $\lambda_0 \nu(0) = 1$ and $z_{0, x} = 1$, `finiteVolumeGibbsDist` depends only on
`effectiveBoundaryField` on $V \setminus \{x_0\}$. -/
theorem finiteVolumeGibbsDist_eq_of_effectiveBoundaryField_eq
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z₁ z₂ : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz₁ : ∀ x, BddAbove (Set.range fun i ↦ ‖z₁ x i‖))
    (hz₂ : ∀ x, BddAbove (Set.range fun i ↦ ‖z₂ x i‖))
    (h0 : lam 0 * nu 0 = 1) (hz0₁ : ∀ x, z₁ x 0 = 1) (hz0₂ : ∀ x, z₂ x 0 = 1)
    (heff : ∀ x ≠ x₀,
      effectiveBoundaryField lam nu z₁ htend hz₁ x =
        effectiveBoundaryField lam nu z₂ htend hz₂ x)
    {n : ℕ} (hn : 1 ≤ n) (σ : cayleyBallFinset hG x₀ n → ℕ) :
    finiteVolumeGibbsDist hG x₀ n lam nu z₁ σ =
      finiteVolumeGibbsDist hG x₀ n lam nu z₂ σ := by
  have hw := finiteVolumeGibbsWeight_eq_of_effectiveBoundaryField_eq hG x₀ lam nu z₁ z₂
    htend hz₁ hz₂ h0 hz0₁ hz0₂ heff hn
  have hZ : finiteVolumePartitionFunction hG x₀ n lam nu z₁ =
      finiteVolumePartitionFunction hG x₀ n lam nu z₂ := by
    simp only [finiteVolumePartitionFunction_def]
    exact tsum_congr fun τ ↦ hw τ.1
  rw [finiteVolumeGibbsDist_def, finiteVolumeGibbsDist_def, hw σ, hZ]

/-- Two consistent families with identical `effectiveBoundaryField` on $V \setminus \{x_0\}$ induce
the exact same infinite-volume `PadicCylinderMeasure`. -/
theorem kolmogorovCylinderMeasure_eq_of_effectiveBoundaryField_eq
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z₁ z₂ : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz₁ : ∀ x, BddAbove (Set.range fun i ↦ ‖z₁ x i‖))
    (hz₂ : ∀ x, BddAbove (Set.range fun i ↦ ‖z₂ x i‖))
    (h0 : lam 0 * nu 0 = 1) (hz0₁ : ∀ x, z₁ x 0 = 1) (hz0₂ : ∀ x, z₂ x 0 = 1)
    (hcons₁ : IsConsistentGibbsFamily hG x₀ lam nu z₁)
    (hcons₂ : IsConsistentGibbsFamily hG x₀ lam nu z₂)
    (heff : ∀ x ≠ x₀,
      effectiveBoundaryField lam nu z₁ htend hz₁ x =
        effectiveBoundaryField lam nu z₂ htend hz₂ x) :
    kolmogorovCylinderMeasure hG x₀ lam nu z₁ htend hz₁ hcons₁ =
      kolmogorovCylinderMeasure hG x₀ lam nu z₂ htend hz₂ hcons₂ := by
  refine PadicCylinderMeasure.ext_ballCylinder fun n hn σ₀ ↦ ?_
  rw [kolmogorovCylinderMeasure_ballCylinder hG x₀ lam nu z₁ htend hz₁ hcons₁ hn σ₀,
    kolmogorovCylinderMeasure_ballCylinder hG x₀ lam nu z₂ htend hz₂ hcons₂ hn σ₀]
  exact finiteVolumeGibbsDist_eq_of_effectiveBoundaryField_eq hG x₀ lam nu z₁ z₂
    htend hz₁ hz₂ h0 hz0₁ hz0₂ heff hn σ₀.1

/-- Recovering the effective boundary field directly from cylinder probabilities of an
infinite-volume `PadicCylinderMeasure`: for any $x \neq x_0$ at distance $n = d(x_0, x) \ge 1$,
the ratio of the single-site excitation cylinder at $(x, i+1)$ to the vacuum cylinder equals
`effectiveBoundaryField lam nu z htend hz x i`. -/
theorem padicCylinderMeasure_ratio_eq_effectiveBoundaryField
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (h0 : lam 0 * nu 0 = 1) (hz0 : ∀ x, z x 0 = 1)
    (μ : PadicCylinderMeasure hG x₀ p)
    (hμ : ∀ (n : ℕ), 1 ≤ n → ∀ σ₀ : AdmissibleBallConfig hG x₀ n,
      μ (ballCylinder hG x₀ n σ₀) = finiteVolumeGibbsDist hG x₀ n lam nu z σ₀.1)
    {x : V} (hx : x ≠ x₀) (i : ℕ)
    (hZn : finiteVolumePartitionFunction hG x₀ (G.dist x₀ x) lam nu z ≠ 0) :
    let σ₀ : AdmissibleBallConfig hG x₀ (G.dist x₀ x) :=
      ⟨fun _ ↦ 0, isAdmissibleBallConfig_iff.mpr fun _ _ _ ↦ by simp⟩
    let σᵢ : AdmissibleBallConfig hG x₀ (G.dist x₀ x) :=
      ⟨fun v ↦ if v.1 = x then i + 1 else 0, isAdmissibleBallConfig_iff.mpr fun u v hadj ↦ by
        by_cases hu : u.1 = x
        · have hv_ne : v.1 ≠ x := fun h ↦ hadj.ne (hu.trans h.symm)
          simp [hu, hv_ne]
        · simp [hu]⟩
    μ (ballCylinder hG x₀ (G.dist x₀ x) σᵢ) / μ (ballCylinder hG x₀ (G.dist x₀ x) σ₀) =
      effectiveBoundaryField lam nu z htend hz x i := by
  have hn : 1 ≤ G.dist x₀ x := by
    by_contra hlt
    exact hx ((isCayleyTree_iff.mp hG).2.1.connected.dist_eq_zero_iff.mp (by omega)).symm
  dsimp only
  rw [hμ _ hn, hμ _ hn]
  exact finiteVolumeGibbsDist_ratio_eq_effectiveBoundaryField hG x₀ lam nu z
    htend hz h0 hz0 i hZn

/-- Injectivity of infinite-volume `PadicCylinderMeasure` onto the effective boundary field on
$V \setminus \{x_0\}$: if two consistent boundary fields induce the same `PadicCylinderMeasure`,
their shifted effective boundary fields agree at every $x \neq x_0$. -/
theorem effectiveBoundaryField_eq_of_padicCylinderMeasure_eq
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z₁ z₂ : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz₁ : ∀ x, BddAbove (Set.range fun i ↦ ‖z₁ x i‖))
    (hz₂ : ∀ x, BddAbove (Set.range fun i ↦ ‖z₂ x i‖))
    (h0 : lam 0 * nu 0 = 1) (hz0₁ : ∀ x, z₁ x 0 = 1) (hz0₂ : ∀ x, z₂ x 0 = 1)
    (hcons₁ : IsConsistentGibbsFamily hG x₀ lam nu z₁)
    (hcons₂ : IsConsistentGibbsFamily hG x₀ lam nu z₂)
    (hμ : kolmogorovCylinderMeasure hG x₀ lam nu z₁ htend hz₁ hcons₁ =
      kolmogorovCylinderMeasure hG x₀ lam nu z₂ htend hz₂ hcons₂) :
    ∀ x ≠ x₀,
      effectiveBoundaryField lam nu z₁ htend hz₁ x =
        effectiveBoundaryField lam nu z₂ htend hz₂ x := by
  refine effectiveBoundaryField_eq_of_finiteVolumeGibbsDist_eq hG x₀ lam nu z₁ z₂
    htend hz₁ hz₂ h0 hz0₁ hz0₂ (isConsistentGibbsFamily_iff.mp hcons₁).1
    (isConsistentGibbsFamily_iff.mp hcons₂).1 fun n hn σ₀ ↦ ?_
  rw [← kolmogorovCylinderMeasure_ballCylinder hG x₀ lam nu z₁ htend hz₁ hcons₁ hn σ₀,
    ← kolmogorovCylinderMeasure_ballCylinder hG x₀ lam nu z₂ htend hz₂ hcons₂ hn σ₀, hμ]

/-- Concrete non-vacuity witness for the $p$-adic Kolmogorov extension theorem on the Cayley tree
of order $2$ (`SimpleGraph.involutionCayleyTree (Fin 3)`, root `1`) for every prime $p$: there
exist $\lambda$, boundary field $z$, discrete $p$-adic probability measure $\nu$, and a unique
infinite-volume `PadicCylinderMeasure` $\mu$ coinciding with $\mu^{(n)}$ on all ball cylinders
and giving non-trivial mass to single-site excitations. -/
theorem exists_kolmogorovCylinderMeasure_involutionCayleyTree_two (p : ℕ) [hp : Fact p.Prime] :
    ∃ (lam : ℕ → ℚ_[p]) (z : Group.InvolutionFreeProduct (Fin 3) → ℕ → ℚ_[p]),
      ∃ (htend : Tendsto (fun i ↦ lam i *
          ((1 - (p : ℚ_[p])) * (p : ℚ_[p]) ^ i)) cofinite (𝓝 0))
        (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
        (hcons : IsConsistentGibbsFamily (isCayleyTree_involutionCayleyTree (k := 2) (by decide))
          1 lam (fun i ↦ (1 - (p : ℚ_[p])) * (p : ℚ_[p]) ^ i) z),
        let μ := kolmogorovCylinderMeasure
          (isCayleyTree_involutionCayleyTree (k := 2) (by decide)) 1 lam
          (fun i ↦ (1 - (p : ℚ_[p])) * (p : ℚ_[p]) ^ i) z htend hz hcons
        μ Set.univ = 1 ∧
          (∀ (n : ℕ), 1 ≤ n → ∀ σ₀ : AdmissibleBallConfig
              (isCayleyTree_involutionCayleyTree (k := 2) (by decide)) 1 n,
            μ (ballCylinder (isCayleyTree_involutionCayleyTree (k := 2) (by decide)) 1 n σ₀) =
              finiteVolumeGibbsDist (isCayleyTree_involutionCayleyTree (k := 2) (by decide)) 1 n
                lam (fun i ↦ (1 - (p : ℚ_[p])) * (p : ℚ_[p]) ^ i) z σ₀.1) ∧
          (∀ x ≠ (1 : Group.InvolutionFreeProduct (Fin 3)), ∀ i : ℕ,
            μ (ballCylinder (isCayleyTree_involutionCayleyTree (k := 2) (by decide)) 1
                ((SimpleGraph.involutionCayleyTree (Fin 3)).dist 1 x)
                ⟨fun v ↦ if v.1 = x then i + 1 else 0,
                  isAdmissibleBallConfig_iff.mpr fun u v hadj ↦ by
                    by_cases hu : u.1 = x
                    · have hv_ne : v.1 ≠ x := fun h ↦ hadj.ne (hu.trans h.symm)
                      simp [hu, hv_ne]
                    · simp [hu]⟩) /
              μ (ballCylinder (isCayleyTree_involutionCayleyTree (k := 2) (by decide)) 1
                  ((SimpleGraph.involutionCayleyTree (Fin 3)).dist 1 x)
                  ⟨fun _ ↦ 0, isAdmissibleBallConfig_iff.mpr fun _ _ _ ↦ by simp⟩) =
              effectiveBoundaryField lam (fun i ↦ (1 - (p : ℚ_[p])) * (p : ℚ_[p]) ^ i) z
                htend hz x i) := by
  let hG : IsCayleyTree (SimpleGraph.involutionCayleyTree (Fin 3)) 2 :=
    isCayleyTree_involutionCayleyTree (k := 2) (by decide)
  obtain ⟨lam, z, _, htend, hz, h0, hz0, _, _, _, _, hcons⟩ :=
    exists_consistent_finiteVolumeGibbs_involutionCayleyTree_two p
  let nu : ℕ → ℚ_[p] := fun i ↦ (1 - (p : ℚ_[p])) * (p : ℚ_[p]) ^ i
  refine ⟨lam, z, htend, hz, hcons,
    (kolmogorovCylinderMeasure hG 1 lam nu z htend hz hcons).measure_univ,
    fun n hn σ₀ ↦ kolmogorovCylinderMeasure_ballCylinder hG 1 lam nu z htend hz hcons hn σ₀,
      fun x hx i ↦ padicCylinderMeasure_ratio_eq_effectiveBoundaryField hG 1 lam nu z htend hz h0
        hz0 _ (fun n hn σ₀ ↦ kolmogorovCylinderMeasure_ballCylinder hG 1 lam nu z htend hz hcons
          hn σ₀) hx i ((isConsistentGibbsFamily_iff.mp hcons).1 _ (by
            by_contra hlt
            exact hx ((isCayleyTree_iff.mp hG).2.1.connected.dist_eq_zero_iff.mp
              (by omega)).symm))⟩

/-- Exact $n = 1$ partition function on any Cayley tree ball $V_1$: under vacuum normalization
$\lambda_0 \nu(0) = 1$ and $z_{0, x} = 1$, $Z_1 = \prod_{y \in S(x_0)} (1 + \sum_j
z^{\mathrm{eff}}_{j, y}) + \sum_j \lambda^{\mathrm{eff}}_j$. -/
theorem finiteVolumePartitionFunction_one_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (h0 : lam 0 * nu 0 = 1) (hz0 : ∀ x, z x 0 = 1) :
    finiteVolumePartitionFunction hG x₀ 1 lam nu z =
      (∏ y ∈ directSuccessorsFinset G x₀ x₀,
        (1 + hcSum (effectiveBoundaryField lam nu z htend hz y))) +
        hcSum (effectiveActivity lam nu htend) := by
  classical
  have hTree := (isCayleyTree_iff.mp hG).2.1
  have hsum1 := summable_finiteVolumeGibbsWeight hG x₀ 1 htend hz
  have hZ1_eq : finiteVolumePartitionFunction hG x₀ 1 lam nu z =
      ∑' σ₀ : AdmissibleBallConfig hG x₀ 0,
        ∑' σ : {σ : AdmissibleBallConfig hG x₀ 1 // restrictBallConfig hG x₀ 0 σ = σ₀},
          finiteVolumeGibbsWeight hG x₀ 1 lam nu z σ.1.1 := by
    rw [finiteVolumePartitionFunction_def, ← (Equiv.sigmaFiberEquiv
      (restrictBallConfig hG x₀ 0)).tsum_eq
      (fun σ ↦ finiteVolumeGibbsWeight hG x₀ 1 lam nu z σ.1)]
    simp only [Equiv.sigmaFiberEquiv_apply]
    exact (hsum1.comp_injective
      (Equiv.sigmaFiberEquiv (restrictBallConfig hG x₀ 0)).injective).tsum_sigma'
      (fun _ ↦ hsum1.comp_injective Subtype.coe_injective)
  have hball0 : cayleyBallFinset hG x₀ 0 = {x₀} := by
    ext v; rw [mem_cayleyBallFinset_iff, Finset.mem_singleton, Nat.le_zero,
      hTree.connected.dist_eq_zero_iff, eq_comm]
  have hsphere0 : cayleySphereFinset hG x₀ 0 = {x₀} := by
    ext v; rw [mem_cayleySphereFinset_iff, Finset.mem_singleton,
      hTree.connected.dist_eq_zero_iff, eq_comm]
  let e0 : ℕ ≃ AdmissibleBallConfig hG x₀ 0 :=
    { toFun := fun j ↦ ⟨fun _ ↦ j, isAdmissibleBallConfig_iff.mpr fun u v hadj ↦ by
        have hu : u.1 = x₀ := (hTree.connected.dist_eq_zero_iff.mp
          (Nat.le_zero.mp (mem_cayleyBall_iff.mp u.2))).symm
        have hv : v.1 = x₀ := (hTree.connected.dist_eq_zero_iff.mp
          (Nat.le_zero.mp (mem_cayleyBall_iff.mp v.2))).symm
        exact absurd (hu.trans hv.symm) hadj.ne⟩
      invFun := fun σ₀ ↦ σ₀.1 ⟨x₀, mem_cayleyBallFinset_iff.mpr (by simp)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun σ₀ ↦ Subtype.ext (funext fun v ↦ congrArg σ₀.1 (Subtype.ext
        (hTree.connected.dist_eq_zero_iff.mp
          (Nat.le_zero.mp (mem_cayleyBallFinset_iff.mp v.2))))) }
  let P : ℚ_[p] := ∏ y ∈ directSuccessorsFinset G x₀ x₀,
    (1 + hcSum (effectiveBoundaryField lam nu z htend hz y))
  have hterm : ∀ j : ℕ,
      (∑' σ : {σ : AdmissibleBallConfig hG x₀ 1 // restrictBallConfig hG x₀ 0 σ = e0 j},
        finiteVolumeGibbsWeight hG x₀ 1 lam nu z σ.1.1) =
      if j = 0 then P else effectiveActivity lam nu htend (j - 1) := fun j ↦ by
    rw [fiber_tsum_finiteVolumeGibbsWeight hG x₀ 0 lam nu z htend hz h0 hz0 (e0 j)]
    have he0_val : ∀ v, (e0 j).1 v = j := fun _ ↦ rfl
    have hball_j : (∏ v : cayleyBallFinset hG x₀ 0, lam ((e0 j).1 v) * nu ((e0 j).1 v)) =
        lam j * nu j := by
      simp_rw [he0_val]
      rw [Finset.prod_coe_sort (cayleyBallFinset hG x₀ 0) (fun _ ↦ lam j * nu j),
        hball0, Finset.prod_singleton]
    have hsphere_j : (∏ x : cayleySphereFinset hG x₀ 0,
        if (e0 j).1 ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ 0 x.2⟩ = 0 then
          ∏ y ∈ directSuccessorsFinset G x₀ x.1,
            (1 + hcSum (effectiveBoundaryField lam nu z htend hz y))
        else 1) = if j = 0 then P else 1 := by
      simp_rw [he0_val]
      rw [Finset.prod_coe_sort (cayleySphereFinset hG x₀ 0)
        (fun x ↦ if j = 0 then ∏ y ∈ directSuccessorsFinset G x₀ x,
          (1 + hcSum (effectiveBoundaryField lam nu z htend hz y)) else 1),
        hsphere0, Finset.prod_singleton]
    rw [hball_j, hsphere_j]
    rcases j with _ | m
    · simp [h0]
    · simp [effectiveActivity_apply]
  let f : ℕ → ℚ_[p] := fun j ↦ if j = 0 then P else effectiveActivity lam nu htend (j - 1)
  have hsum_eff : Summable (fun i : ℕ ↦ effectiveActivity lam nu htend i) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (effectiveActivity lam nu htend).tendsto_cofinite
  have hsum_f : Summable f := (summable_nat_add_iff 1).mp (by simpa [f] using hsum_eff)
  rw [hZ1_eq, ← e0.tsum_eq]
  simp_rw [hterm]
  change ∑' j : ℕ, f j = P + hcSum (effectiveActivity lam nu htend)
  rw [hsum_f.tsum_eq_zero_add]
  simp [f, hcSum_def]

end BridgeAndRecovery

end Papers.arxiv_2207_04379
