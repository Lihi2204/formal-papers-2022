module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bezuglyi, Palle E. T. Jorgensen,
   "IFS measures on generalized Bratteli diagrams", arXiv:2210.14059,
   https://arxiv.org/abs/2210.14059. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Papers.arxiv_2210_14059.Measures

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Probability.Martingale.Convergence

/-!
# Semibranching Function Systems on Stationary Generalized Bratteli Diagrams

Semibranching function systems, saturated systems, the Cuntz–Krieger condition, stationary
Bratteli branch families, Radon–Nikodym derivatives for Perron, stationary Markov, and
quasi-stationary Markov measures, exact a.e. quasi-stationarity equivalence, and concrete
non-atomic probability witnesses from Section 2.3 of `arXiv:2210.14059`, formalized under
standard Lean axioms.

## Main declarations

- `SemibranchingFamily`, `SemibranchingFamily.branchPullback`, `SemibranchingFamily.rnRho`,
  `SemibranchingFamily.IsSemibranching`, `SemibranchingFamily.IsSaturated`,
  `SemibranchingFamily.IsCuntzKrieger`, `ckMatrix`: abstract semibranching systems and 0-1 matrices.
- `StationaryGenBratteli.semibranchingFamily`, `StationaryGenBratteli.edgeCKAdj`,
  `StationaryGenBratteli.edgeCKMatrix`, `StationaryGenBratteli.semibranchingFamily_set_properties`.
- `StationaryGenBratteli.isCuntzKrieger_perronMeasure`,
  `StationaryGenBratteli.isCuntzKrieger_stationaryMarkovMeasure`,
  `MarkovMatrixSeq.IsQuasiStationary`, `StationaryGenBratteli.tailRatioPartialProd`,
  `StationaryGenBratteli.rnRho_markovMeasure_ae_eq`,
  `StationaryGenBratteli.branchPullback_equiv_iff_ae_tendsto`,
  `StationaryGenBratteli.semibranching_summary_perron`,
  `StationaryGenBratteli.semibranching_summary_stationaryMarkov`,
  `StationaryGenBratteli.semibranching_summary_quasiStationary`, `biasedWalkQuasiStationarySeq`.

## Source correspondence

Corresponds to `IFS.tex` Section 2.3 (`\label{s.f.s.}`,
`\label{C-K defines A}`, `\label{defn of D_e}`, `\label{defn of R_e}`, `\label{defn of sigma_e}`,
`\label{rem contractive}`, `\label{defn of sigma}`, `\label{checking C-K}`,
`\label{eq-matrix tilde A}`, `\label{eq:Possel's}`, `\label{RN for mu}`, `\label{RN for nu}`,
`\label{RN for m}`, `\label{product convergence}`, `\label{example summary}`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators ENNReal NNReal

universe u v

namespace Papers.arxiv_2210_14059

/-! ### 1. Semibranching Function Systems and the Cuntz–Krieger Condition -/

section AbstractSemibranching

/-- A family of measurable branch maps `branch i` defined on measurable domains `dom i` together
with a measurable coding map `coding` on a measurable space `X`. -/
structure SemibranchingFamily (X : Type u) [MeasurableSpace X] (Λ : Type v) :
    Type (max u v) where
  /-- Domain `D_i ⊆ X` of the `i`-th branch. -/
  dom : Λ → Set X
  /-- Branch map `σ_i : X → X` (restricted to `D_i`). -/
  branch : Λ → X → X
  /-- Coding endomorphism `σ : X → X`. -/
  coding : X → X
  /-- Measurability of each domain `D_i`. -/
  measurableSet_dom : ∀ i : Λ, MeasurableSet (dom i)
  /-- Measurability of each branch map `σ_i`. -/
  measurable_branch : ∀ i : Λ, Measurable (branch i)
  /-- Measurability of the coding map `σ`. -/
  measurable_coding : Measurable coding
  /-- Injectivity of `σ_i` on `D_i`. -/
  injOn_branch : ∀ i : Λ, Set.InjOn (branch i) (dom i)
  /-- Measurability of each range `R_i = σ_i(D_i)`. -/
  measurableSet_range : ∀ i : Λ, MeasurableSet (branch i '' dom i)

namespace SemibranchingFamily

variable {X : Type u} [MeasurableSpace X] {Λ : Type v} (S : SemibranchingFamily X Λ)

/-- Range set `R_i = σ_i(D_i)` of the `i`-th branch of `S`. -/
def rangeSet (i : Λ) : Set X := S.branch i '' S.dom i

/-- Definitional unfolding of `SemibranchingFamily.rangeSet`. -/
theorem rangeSet_def (i : Λ) : S.rangeSet i = S.branch i '' S.dom i := rfl

/-- Every range set `S.rangeSet i` is measurable. -/
@[measurability]
theorem measurableSet_rangeSet (i : Λ) : MeasurableSet (S.rangeSet i) := S.measurableSet_range i

/-- Pullback measure `μ ∘ σ_i` supported on `D_i`, realized as
`((μ.restrict (S.rangeSet i)).map S.coding).restrict (S.dom i)`. -/
noncomputable def branchPullback (μ : Measure X) (i : Λ) : Measure X :=
  ((μ.restrict (S.rangeSet i)).map S.coding).restrict (S.dom i)

/-- Definitional unfolding of `SemibranchingFamily.branchPullback`. -/
theorem branchPullback_def (μ : Measure X) (i : Λ) :
    S.branchPullback μ i = ((μ.restrict (S.rangeSet i)).map S.coding).restrict (S.dom i) := rfl

/-- Evaluation of `S.branchPullback μ i` on any measurable set `A`. -/
theorem branchPullback_apply (μ : Measure X) (i : Λ) {A : Set X} (hA : MeasurableSet A) :
    S.branchPullback μ i A = μ ((S.coding ⁻¹' (A ∩ S.dom i)) ∩ S.rangeSet i) := by
  rw [branchPullback_def, Measure.restrict_apply hA,
    Measure.map_apply S.measurable_coding (hA.inter (S.measurableSet_dom i)),
    Measure.restrict_apply ((hA.inter (S.measurableSet_dom i)).preimage S.measurable_coding)]

/-- When `coding (branch i x) = x` on `dom i`, `branchPullback μ i A = μ (branch i '' (A ∩ dom i))`
for every measurable set `A`. -/
theorem branchPullback_apply_eq_image (μ : Measure X) (i : Λ)
    (hinv : ∀ x ∈ S.dom i, S.coding (S.branch i x) = x) {A : Set X} (hA : MeasurableSet A) :
    S.branchPullback μ i A = μ (S.branch i '' (A ∩ S.dom i)) := by
  rw [S.branchPullback_apply μ i hA]
  congr 1; ext y
  simp only [mem_inter_iff, mem_preimage, mem_image, rangeSet_def]
  refine ⟨fun ⟨hyc, x, hxD, hxy⟩ ↦ ⟨x, ?_, hxy⟩, fun ⟨x, ⟨hxA, hxD⟩, hxy⟩ ↦ ?_⟩
  · rwa [← hxy, hinv x hxD] at hyc
  · rw [← hxy, hinv x hxD]; exact ⟨⟨hxA, hxD⟩, x, hxD, rfl⟩

/-- Radon–Nikodym derivative `ρ_μ(x, σ_i) = d(μ ∘ σ_i)/dμ` on `X`. -/
noncomputable def rnRho (μ : Measure X) (i : Λ) : X → ℝ≥0∞ :=
  (S.branchPullback μ i).rnDeriv μ

/-- Definitional unfolding of `SemibranchingFamily.rnRho`. -/
theorem rnRho_def (μ : Measure X) (i : Λ) :
    S.rnRho μ i = (S.branchPullback μ i).rnDeriv μ := rfl

/-- Measurability of `S.rnRho μ i`. -/
@[fun_prop]
theorem measurable_rnRho (μ : Measure X) (i : Λ) : Measurable (S.rnRho μ i) :=
  Measure.measurable_rnDeriv _ _

/-- Condition that `S` forms a semibranching function system with respect to a measure `μ` on `X`.
Applies uniformly to probability, finite, and `σ`-finite measures (with non-atomicity and
probability normalization captured via `[IsProbabilityMeasure μ] [NullSingletonClass μ]`). -/
def IsSemibranching (μ : Measure X) : Prop :=
  (∀ i j : Λ, i ≠ j → μ (S.rangeSet i ∩ S.rangeSet j) = 0) ∧
  μ (univ \ ⋃ i : Λ, S.rangeSet i) = 0 ∧
  (∀ i : Λ, S.branchPullback μ i ≪ μ.restrict (S.dom i) ∧
    μ.restrict (S.dom i) ≪ S.branchPullback μ i) ∧
  (∀ (i : Λ) (x : X), x ∈ S.dom i → S.coding (S.branch i x) = x)

/-- Definitional unfolding of `SemibranchingFamily.IsSemibranching`. -/
theorem isSemibranching_def (μ : Measure X) :
    S.IsSemibranching μ =
      ((∀ i j : Λ, i ≠ j → μ (S.rangeSet i ∩ S.rangeSet j) = 0) ∧
      μ (univ \ ⋃ i : Λ, S.rangeSet i) = 0 ∧
      (∀ i : Λ, S.branchPullback μ i ≪ μ.restrict (S.dom i) ∧
        μ.restrict (S.dom i) ≪ S.branchPullback μ i) ∧
      (∀ (i : Λ) (x : X), x ∈ S.dom i → S.coding (S.branch i x) = x)) := rfl

/-- Logical characterization of `SemibranchingFamily.IsSemibranching`. -/
@[simp, grind =]
theorem isSemibranching_iff (μ : Measure X) :
    S.IsSemibranching μ ↔
      (∀ i j : Λ, i ≠ j → μ (S.rangeSet i ∩ S.rangeSet j) = 0) ∧
      μ (univ \ ⋃ i : Λ, S.rangeSet i) = 0 ∧
      (∀ i : Λ, S.branchPullback μ i ≪ μ.restrict (S.dom i) ∧
        μ.restrict (S.dom i) ≪ S.branchPullback μ i) ∧
      (∀ (i : Λ) (x : X), x ∈ S.dom i → S.coding (S.branch i x) = x) := Iff.rfl

/-- Under `S.IsSemibranching μ`, `S.branchPullback μ i` evaluates on every measurable set `A` as
the exact pullback measure `μ (σ_i '' (A ∩ D_i))`. -/
theorem IsSemibranching.branchPullback_apply {S : SemibranchingFamily X Λ} {μ : Measure X}
    (hS : S.IsSemibranching μ) (i : Λ) {A : Set X} (hA : MeasurableSet A) :
    S.branchPullback μ i A = μ (S.branch i '' (A ∩ S.dom i)) :=
  S.branchPullback_apply_eq_image μ i (hS.2.2.2 i) hA

/-- For a `σ`-finite measure `μ`, mutual absolute continuity of `branchPullback μ i` and
`μ.restrict (dom i)` is equivalent to `branchPullback μ i ≪ μ.restrict (dom i)` together with
`0 < rnRho μ i` almost everywhere on `dom i`. -/
theorem branchPullback_equiv_iff_rnRho_pos (μ : Measure X) [SigmaFinite μ] (i : Λ)
    [SigmaFinite (S.branchPullback μ i)] :
    (S.branchPullback μ i ≪ μ.restrict (S.dom i) ∧
      μ.restrict (S.dom i) ≪ S.branchPullback μ i) ↔
      (S.branchPullback μ i ≪ μ.restrict (S.dom i) ∧
        ∀ᵐ x ∂(μ.restrict (S.dom i)), 0 < S.rnRho μ i x) := by
  have hwd : S.branchPullback μ i ≪ μ.restrict (S.dom i) →
      (μ.restrict (S.dom i)).withDensity (S.rnRho μ i) = S.branchPullback μ i := fun h1 ↦ by
    rw [← restrict_withDensity (S.measurableSet_dom i), rnRho_def,
      Measure.withDensity_rnDeriv_eq _ _ (h1.trans Measure.restrict_le_self.absolutelyContinuous),
      branchPullback_def, Measure.restrict_restrict_of_subset Subset.rfl]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, hpos⟩ ↦ ⟨h1, fun A hA ↦ ?_⟩⟩
  · have hres : (S.branchPullback μ i).rnDeriv (μ.restrict (S.dom i)) =ᵐ[μ.restrict (S.dom i)]
        S.rnRho μ i :=
      ((withDensity_eq_iff_of_sigmaFinite (S.measurable_rnRho μ i).aemeasurable
        (Measure.measurable_rnDeriv _ _).aemeasurable).1
        ((hwd h1).trans (Measure.withDensity_rnDeriv_eq _ _ h1).symm)).symm
    filter_upwards [Measure.rnDeriv_pos' h2, hres] with _ hx hxeq using hxeq ▸ hx
  · obtain ⟨B, hAB, hBm, hB0⟩ := exists_measurable_superset_of_null hA
    have hzero : ∀ᵐ x ∂((μ.restrict (S.dom i)).restrict B), S.rnRho μ i x = 0 :=
      (lintegral_eq_zero_iff (S.measurable_rnRho μ i)).1
        (by rw [← withDensity_apply _ hBm, hwd h1, hB0])
    have hfalse : ∀ᵐ x ∂((μ.restrict (S.dom i)).restrict B), False := by
      filter_upwards [hzero, ae_restrict_of_ae hpos] with _ hx0 hxp using hxp.ne' hx0
    have hμB : (μ.restrict (S.dom i)) B = 0 := by
      simpa [Measure.restrict_apply_univ, ae_iff] using hfalse
    exact measure_mono_null hAB hμB

/-- A semibranching family `S` is saturated for `μ` when the domains `D_i` cover `X` up to a
`μ`-null set. -/
def IsSaturated (μ : Measure X) : Prop :=
  S.IsSemibranching μ ∧ μ (univ \ ⋃ i : Λ, S.dom i) = 0

/-- Definitional unfolding of `SemibranchingFamily.IsSaturated`. -/
theorem isSaturated_def (μ : Measure X) :
    S.IsSaturated μ = (S.IsSemibranching μ ∧ μ (univ \ ⋃ i : Λ, S.dom i) = 0) := rfl

/-- Logical characterization of `SemibranchingFamily.IsSaturated`. -/
@[simp, grind =]
theorem isSaturated_iff (μ : Measure X) :
    S.IsSaturated μ ↔ S.IsSemibranching μ ∧ μ (univ \ ⋃ i : Λ, S.dom i) = 0 := Iff.rfl

/-- A saturated semibranching family satisfies the Cuntz–Krieger condition with adjacency family
`adj : Λ → Set Λ` when `D_i = ⋃_{j ∈ adj i} R_j` up to a `μ`-null set for every `i`. -/
def IsCuntzKrieger (μ : Measure X) (adj : Λ → Set Λ) : Prop :=
  S.IsSaturated μ ∧ ∀ i : Λ, μ (symmDiff (S.dom i) (⋃ j ∈ adj i, S.rangeSet j)) = 0

/-- Definitional unfolding of `SemibranchingFamily.IsCuntzKrieger`. -/
theorem isCuntzKrieger_def (μ : Measure X) (adj : Λ → Set Λ) :
    S.IsCuntzKrieger μ adj =
      (S.IsSaturated μ ∧ ∀ i : Λ, μ (symmDiff (S.dom i) (⋃ j ∈ adj i, S.rangeSet j)) = 0) := rfl

/-- Logical characterization of `SemibranchingFamily.IsCuntzKrieger`. -/
@[simp, grind =]
theorem isCuntzKrieger_iff (μ : Measure X) (adj : Λ → Set Λ) :
    S.IsCuntzKrieger μ adj ↔
      S.IsSaturated μ ∧ ∀ i : Λ, μ (symmDiff (S.dom i) (⋃ j ∈ adj i, S.rangeSet j)) = 0 := Iff.rfl

end SemibranchingFamily

/-- The `|Λ| × |Λ|` 0-1 Cuntz–Krieger matrix `Ã` associated with an adjacency family `adj`, defined
by `Ã_{i, j} = 1 ↔ j ∈ adj i`. -/
noncomputable def ckMatrix {Λ : Type v} (adj : Λ → Set Λ) (i j : Λ) : ℕ := by
  classical exact if j ∈ adj i then 1 else 0

/-- Definitional unfolding of `ckMatrix`. -/
theorem ckMatrix_def {Λ : Type v} (adj : Λ → Set Λ) (i j : Λ) :
    ckMatrix adj i j = let _ := Classical.propDecidable; if j ∈ adj i then 1 else 0 := rfl

/-- Entry `(i, j)` of `ckMatrix adj` equals `1` if and only if `j ∈ adj i`. -/
@[simp, grind =]
theorem ckMatrix_eq_one_iff {Λ : Type v} (adj : Λ → Set Λ) (i j : Λ) :
    ckMatrix adj i j = 1 ↔ j ∈ adj i := by
  classical dsimp only [ckMatrix]; split_ifs with h <;> simp [h]

/-- Entry `(i, j)` of `ckMatrix adj` is nonzero if and only if `j ∈ adj i`. -/
theorem ckMatrix_ne_zero_iff {Λ : Type v} (adj : Λ → Set Λ) (i j : Λ) :
    ckMatrix adj i j ≠ 0 ↔ j ∈ adj i := by
  classical dsimp only [ckMatrix]; split_ifs with h <;> simp [h]

/-- Every entry of `ckMatrix adj` is at most `1`. -/
theorem ckMatrix_le_one {Λ : Type v} (adj : Λ → Set Λ) (i j : Λ) : ckMatrix adj i j ≤ 1 := by
  classical dsimp only [ckMatrix]; split_ifs <;> norm_num

end AbstractSemibranching

/-! ### 2. Cylinder Decomposition, Fatou–Sandwich, and Martingale Differentiation Tools -/

namespace GenBratteliDiagram

section CylinderTools

variable {B₀ : GenBratteliDiagram.{u, v}}

/-- Every open set `U` in `B₀.PathSpace` is a countable pairwise disjoint union of cylinders. -/
theorem exists_disjoint_cylinder_iUnion_of_isOpen {U : Set B₀.PathSpace} (hU : IsOpen U) :
    ∃ (I : Type (max u v)) (_ : Countable I) (len : I → ℕ)
      (p : ∀ i : I, B₀.RootPath (len i)),
      Pairwise (Disjoint on fun i : I ↦ B₀.cylinder (p i)) ∧
      (⋃ i : I, B₀.cylinder (p i)) = U := by
  classical
  let IsMin (m : ℕ) (r : B₀.RootPath m) : Prop :=
    B₀.cylinder r ⊆ U ∧ ∀ (k : ℕ) (hk : k < m), ¬ B₀.cylinder (r.take k hk.le) ⊆ U
  let I := {pr : Σ m : ℕ, B₀.RootPath m // IsMin pr.1 pr.2}
  have _ : Countable I := inferInstance
  refine ⟨I, inferInstance, fun i ↦ i.1.1, fun i ↦ i.1.2, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, disjoint_left]
    intro x hxi hxj
    have hxi' : x.prefixPath i.1.1 = i.1.2 := hxi
    have hxj' : x.prefixPath j.1.1 = j.1.2 := hxj
    rcases lt_trichotomy i.1.1 j.1.1 with hlt | heq | hgt
    · have htake : j.1.2.take i.1.1 hlt.le = i.1.2 := by
        rw [← hxj', x.prefixPath_take hlt.le, hxi']
      exact j.2.2 i.1.1 hlt (htake.symm ▸ i.2.1)
    · apply hij; apply Subtype.ext
      rcases i with ⟨⟨m₁, p₁⟩, _⟩; rcases j with ⟨⟨m₂, p₂⟩, _⟩
      dsimp only at heq hxi' hxj'; subst heq
      have hp : p₁ = p₂ := hxi'.symm.trans hxj'
      subst hp; rfl
    · have htake : i.1.2.take j.1.1 hgt.le = j.1.2 := by
        rw [← hxi', x.prefixPath_take hgt.le, hxj']
      exact i.2.2 j.1.1 hgt (htake.symm ▸ j.2.1)
  · refine Subset.antisymm (iUnion_subset fun i ↦ i.2.1) fun x hx ↦ ?_
    have hex : ∃ m : ℕ, B₀.cylinder (x.prefixPath m) ⊆ U :=
      (B₀.isOpen_iff_forall_exists_cylinder.1 hU) x hx
    let m := Nat.find hex
    have hm : IsMin m (x.prefixPath m) :=
      ⟨Nat.find_spec hex, fun k hk ↦ by
        rw [x.prefixPath_take hk.le]; exact Nat.find_min hex hk⟩
    exact mem_iUnion.2 ⟨⟨⟨m, x.prefixPath m⟩, hm⟩, rfl⟩

/-- If `ν C ≤ μ C` on every cylinder set `C` and `μ` is finite, then `ν ≤ μ` everywhere. -/
theorem measure_le_of_cylinder_le {ν μ : Measure B₀.PathSpace} [IsFiniteMeasure μ]
    (hcyl : ∀ (n : ℕ) (p : B₀.RootPath n), ν (B₀.cylinder p) ≤ μ (B₀.cylinder p)) :
    ν ≤ μ := by
  have hopen : ∀ U : Set B₀.PathSpace, IsOpen U → ν U ≤ μ U := fun U hU ↦ by
    obtain ⟨I, _, len, p, hdisj, hunion⟩ := exists_disjoint_cylinder_iUnion_of_isOpen hU
    rw [← hunion, measure_iUnion hdisj fun i ↦ B₀.measurableSet_cylinder (p i),
      measure_iUnion hdisj fun i ↦ B₀.measurableSet_cylinder (p i)]
    exact tsum_le_tsum fun i ↦ hcyl (len i) (p i)
  refine Measure.le_iff'.2 fun A ↦ ?_
  have _ : μ.OuterRegular := inferInstance
  rw [A.measure_eq_iInf_isOpen μ]
  exact le_iInf₂ fun U hAU ↦ le_iInf fun hUo ↦ (measure_mono hAU).trans (hopen U hUo)

/-- Level-`N` cylinder ratio `μ₂([x|_N]) / μ₁([x|_N])` on `B₀.PathSpace`. -/
noncomputable def cylRatio (B₀ : GenBratteliDiagram.{u, v})
    (μ₁ μ₂ : Measure B₀.PathSpace) (N : ℕ) (x : B₀.PathSpace) : ℝ≥0∞ :=
  μ₂ (B₀.cylinder (x.prefixPath N)) / μ₁ (B₀.cylinder (x.prefixPath N))

/-- Definitional unfolding of `GenBratteliDiagram.cylRatio`. -/
theorem cylRatio_def (B₀ : GenBratteliDiagram.{u, v})
    (μ₁ μ₂ : Measure B₀.PathSpace) (N : ℕ) (x : B₀.PathSpace) :
    B₀.cylRatio μ₁ μ₂ N x =
      μ₂ (B₀.cylinder (x.prefixPath N)) / μ₁ (B₀.cylinder (x.prefixPath N)) := rfl

/-- Measurability of `B₀.cylRatio μ₁ μ₂ N`. -/
@[fun_prop]
theorem measurable_cylRatio (B₀ : GenBratteliDiagram.{u, v})
    (μ₁ μ₂ : Measure B₀.PathSpace) (N : ℕ) : Measurable (B₀.cylRatio μ₁ μ₂ N) := by
  let _ : MeasurableSpace (B₀.RootPath N) := ⊤
  have hpre : Measurable (fun x : B₀.PathSpace ↦ x.prefixPath N) := fun s _ ↦ by
    have heq : (fun x : B₀.PathSpace ↦ x.prefixPath N) ⁻¹' s =
        ⋃ p : {p : B₀.RootPath N // p ∈ s}, B₀.cylinder p.1 := by
      ext x; simp [GenBratteliDiagram.mem_cylinder_iff]
    rw [heq]
    exact MeasurableSet.iUnion fun p ↦ B₀.measurableSet_cylinder p.1
  exact (Measurable.of_discrete (f := fun p : B₀.RootPath N ↦
    μ₂ (B₀.cylinder p) / μ₁ (B₀.cylinder p))).comp hpre

/-- Decomposition of any length-`k` cylinder as a countable disjoint union of length-`N` cylinders
for `k ≤ N`. -/
theorem cylinder_eq_iUnion_of_le {k N : ℕ} (hkN : k ≤ N) (p : B₀.RootPath k) :
    B₀.cylinder p = ⋃ q : {q : B₀.RootPath N // q.take k hkN = p}, B₀.cylinder q.1 := by
  ext x; simp only [GenBratteliDiagram.mem_cylinder_iff, mem_iUnion, Subtype.exists]
  refine ⟨fun hx ↦ ⟨x.prefixPath N, ?_, rfl⟩, fun ⟨q, hqt, hxq⟩ ↦ ?_⟩
  · rw [x.prefixPath_take hkN, hx]
  · rw [← x.prefixPath_take hkN, hxq, hqt]

/-- On any cylinder `[p]` of length `k ≤ N`, integrating `B₀.cylRatio μ₁ μ₂ N` against `μ₁` gives
at most `μ₂ [p]`. -/
theorem setLIntegral_cylRatio_le {μ₁ μ₂ : Measure B₀.PathSpace} [IsFiniteMeasure μ₁]
    {k N : ℕ} (hkN : k ≤ N) (p : B₀.RootPath k) :
    ∫⁻ x in B₀.cylinder p, B₀.cylRatio μ₁ μ₂ N x ∂μ₁ ≤ μ₂ (B₀.cylinder p) := by
  let J := {q : B₀.RootPath N // q.take k hkN = p}
  have hdisj : Pairwise (Disjoint on fun q : J ↦ B₀.cylinder q.1) := fun _ _ hne ↦
    B₀.cylinder_disjoint_of_ne (Subtype.coe_ne_coe.2 hne)
  rw [cylinder_eq_iUnion_of_le hkN p,
    lintegral_iUnion (s := fun q : J ↦ B₀.cylinder q.1) (fun q ↦ B₀.measurableSet_cylinder q.1)
      hdisj,
    measure_iUnion hdisj fun q ↦ B₀.measurableSet_cylinder q.1]
  refine tsum_le_tsum fun q ↦ ?_
  have hcongr : ∫⁻ x in B₀.cylinder q.1, B₀.cylRatio μ₁ μ₂ N x ∂μ₁ =
      ∫⁻ _ in B₀.cylinder q.1, (μ₂ (B₀.cylinder q.1) / μ₁ (B₀.cylinder q.1)) ∂μ₁ := by
    refine setLIntegral_congr_fun (B₀.measurableSet_cylinder q.1) fun x hx ↦ ?_
    simp [cylRatio_def, GenBratteliDiagram.mem_cylinder_iff.1 hx]
  rw [hcongr, setLIntegral_const]
  by_cases h0 : μ₁ (B₀.cylinder q.1) = 0
  · simp [h0]
  · rw [ENNReal.div_mul_cancel h0 (measure_ne_top μ₁ _)]

/-- One-sided Fatou bound on `PathSpace`: if `B₀.cylRatio μ₁ μ₂ N` converges `μ₁`-a.e. to `f` for
finite Borel measures `μ₁, μ₂`, then `μ₁.withDensity f ≤ μ₂`. -/
theorem withDensity_le_of_ae_tendsto_cylRatio
    {μ₁ μ₂ : Measure B₀.PathSpace} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {f : B₀.PathSpace → ℝ≥0∞}
    (htend : ∀ᵐ x ∂μ₁, Tendsto (fun N ↦ B₀.cylRatio μ₁ μ₂ N x) atTop (𝓝 (f x))) :
    μ₁.withDensity f ≤ μ₂ := by
  refine measure_le_of_cylinder_le fun k p ↦ ?_
  rw [withDensity_apply _ (B₀.measurableSet_cylinder p)]
  have hae : ∀ᵐ x ∂(μ₁.restrict (B₀.cylinder p)),
      f x = liminf (fun N ↦ B₀.cylRatio μ₁ μ₂ (N + k) x) atTop := by
    filter_upwards [ae_restrict_of_ae htend] with x hx
    exact (hx.comp (tendsto_add_atTop_nat k)).liminf_eq.symm
  rw [lintegral_congr_ae hae]
  refine (lintegral_liminf_le fun N ↦ B₀.measurable_cylRatio μ₁ μ₂ (N + k)).trans ?_
  exact liminf_le_of_le (by isBoundedDefault) fun b hb ↦
    (Eventually.exists hb).elim fun N hN ↦
      hN.trans (setLIntegral_cylRatio_le (Nat.le_add_left k N) p)

/-- Fatou-sandwich theorem on `PathSpace`: for finite Borel measures `μ₁, μ₂`, if
`B₀.cylRatio μ₁ μ₂ N` converges `(μ₁ + μ₂)`-a.e. to a measurable `f` with `0 < f x < ⊤`
`(μ₁ + μ₂)`-a.e., then `μ₂ = μ₁.withDensity f`, `μ₂ ≪ μ₁`, and `μ₁ ≪ μ₂`. -/
theorem withDensity_eq_of_ae_tendsto_cylRatio
    {μ₁ μ₂ : Measure B₀.PathSpace} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {f : B₀.PathSpace → ℝ≥0∞} (hf : Measurable f)
    (hpos : ∀ᵐ x ∂(μ₁ + μ₂), 0 < f x) (hfin : ∀ᵐ x ∂(μ₁ + μ₂), f x < ⊤)
    (htend : ∀ᵐ x ∂(μ₁ + μ₂), Tendsto (fun N ↦ B₀.cylRatio μ₁ μ₂ N x) atTop (𝓝 (f x))) :
    μ₂ = μ₁.withDensity f ∧ μ₂ ≪ μ₁ ∧ μ₁ ≪ μ₂ := by
  have hac1 : μ₁ ≪ μ₁ + μ₂ := Measure.AbsolutelyContinuous.rfl.add_right μ₂
  have hac2 : μ₂ ≪ μ₁ + μ₂ := by
    rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right μ₁
  have hle1 : μ₁.withDensity f ≤ μ₂ := withDensity_le_of_ae_tendsto_cylRatio (hac1.ae_le htend)
  have htend_inv : ∀ᵐ x ∂μ₂, Tendsto (fun N ↦ B₀.cylRatio μ₂ μ₁ N x) atTop (𝓝 (f⁻¹ x)) := by
    filter_upwards [hac2.ae_le htend, hac2.ae_le hpos, hac2.ae_le hfin] with x hx hxp hxf
    refine (tendsto_inv_iff.2 hx).congr' ?_
    filter_upwards [hx.eventually (gt_mem_nhds hxf), hx.eventually (lt_mem_nhds hxp)]
      with N _ hN0
    dsimp only [cylRatio] at hN0 ⊢
    rw [ENNReal.inv_div]
    · exact Or.inl (measure_ne_top μ₁ _)
    · refine Or.inr fun h0 ↦ hN0.ne' ?_; rw [h0, ENNReal.zero_div]
  have hle2 : μ₂.withDensity f⁻¹ ≤ μ₁ := withDensity_le_of_ae_tendsto_cylRatio htend_inv
  have heq : μ₂ = μ₁.withDensity f := by
    refine le_antisymm (Measure.le_iff.2 fun A hA ↦ ?_) hle1
    have hid : μ₂ A = (μ₂.withDensity f⁻¹).withDensity f A := by
      rw [withDensity_apply _ hA, setLIntegral_withDensity_eq_setLIntegral_mul μ₂ hf.inv hf hA]
      have h1 : ∀ᵐ x ∂(μ₂.restrict A), (f⁻¹ * f) x = 1 := by
        filter_upwards [ae_restrict_of_ae (hac2.ae_le hpos),
          ae_restrict_of_ae (hac2.ae_le hfin)] with x hxp hxf
        exact ENNReal.inv_mul_cancel hxp.ne' hxf.ne
      rw [lintegral_congr_ae h1, setLIntegral_one]
    rw [hid, withDensity_apply _ hA, withDensity_apply _ hA]
    exact lintegral_mono' (Measure.restrict_mono Subset.rfl hle2) le_rfl
  refine ⟨heq, heq ▸ withDensity_absolutelyContinuous μ₁ f, ?_⟩
  have h1le : μ₁ ≤ μ₂.withDensity f⁻¹ := Measure.le_iff.2 fun A hA ↦ by
    rw [heq, withDensity_apply _ hA, setLIntegral_withDensity_eq_setLIntegral_mul μ₁ hf hf.inv hA]
    have h1 : ∀ᵐ x ∂(μ₁.restrict A), (f * f⁻¹) x = 1 := by
      filter_upwards [ae_restrict_of_ae (hac1.ae_le hpos),
        ae_restrict_of_ae (hac1.ae_le hfin)] with x hxp hxf
      exact ENNReal.mul_inv_cancel hxp.ne' hxf.ne
    rw [lintegral_congr_ae h1, setLIntegral_one]
  exact (Measure.absolutelyContinuous_of_le h1le).trans (withDensity_absolutelyContinuous μ₂ _)

private def cylinderFiltration (B₀ : GenBratteliDiagram.{u, v}) :
    Filtration ℕ (inferInstance : MeasurableSpace B₀.PathSpace) where
  seq N := MeasurableSpace.generateFrom
    {S : Set B₀.PathSpace | ∃ p : B₀.RootPath N, S = B₀.cylinder p}
  mono' m n hmn := MeasurableSpace.generateFrom_le fun S ⟨p, hp⟩ ↦ by
    subst hp; rw [cylinder_eq_iUnion_of_le hmn p]
    exact MeasurableSet.iUnion fun q ↦ MeasurableSpace.measurableSet_generateFrom ⟨q.1, rfl⟩
  le' N := MeasurableSpace.generateFrom_le fun _ ⟨p, hp⟩ ↦ hp ▸ B₀.measurableSet_cylinder p

private lemma iSup_cylinderFiltration (B₀ : GenBratteliDiagram.{u, v}) :
    ⨆ N : ℕ, cylinderFiltration B₀ N = (inferInstance : MeasurableSpace B₀.PathSpace) := by
  refine le_antisymm (iSup_le fun N ↦ (cylinderFiltration B₀).le N) ?_
  have hle : MeasurableSpace.generateFrom B₀.cylinderPiSystem ≤
      ⨆ N : ℕ, cylinderFiltration B₀ N := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro S (rfl | ⟨N, p, rfl⟩)
    · exact @MeasurableSet.empty _ (⨆ N : ℕ, cylinderFiltration B₀ N)
    · exact (le_iSup (cylinderFiltration B₀) N) _
        (MeasurableSpace.measurableSet_generateFrom ⟨p, rfl⟩)
  exact (B₀.borel_eq_generateFrom_cylinderPiSystem).le.trans hle

private lemma measurableSet_cylinderFiltration_iff {N : ℕ} {s : Set B₀.PathSpace} :
    MeasurableSet[cylinderFiltration B₀ N] s ↔
      ∃ T : Set (B₀.RootPath N), s = ⋃ p ∈ T, B₀.cylinder p := by
  let mT : MeasurableSpace B₀.PathSpace :=
    MeasurableSpace.comap (fun x : B₀.PathSpace ↦ x.prefixPath N) ⊤
  have hle : cylinderFiltration B₀ N = mT := by
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le fun S ⟨p, hp⟩ ↦ ⟨{p}, trivial, ?_⟩
      ext x; simp [hp, GenBratteliDiagram.mem_cylinder_iff]
    · rintro _ ⟨T, -, rfl⟩
      have heq : (fun x : B₀.PathSpace ↦ x.prefixPath N) ⁻¹' T =
          ⋃ p : {p : B₀.RootPath N // p ∈ T}, B₀.cylinder p.1 := by
        ext x; simp [GenBratteliDiagram.mem_cylinder_iff]
      rw [heq]
      exact MeasurableSet.iUnion fun p ↦ MeasurableSpace.measurableSet_generateFrom ⟨p.1, rfl⟩
  rw [hle]
  constructor
  · rintro ⟨T, -, hT⟩
    exact ⟨T, by ext x; simp [← hT, GenBratteliDiagram.mem_cylinder_iff]⟩
  · rintro ⟨T, hT⟩
    exact ⟨T, trivial, by ext x; simp [hT, GenBratteliDiagram.mem_cylinder_iff]⟩

/-- Martingale differentiation (de Possel's theorem on `PathSpace`): if `μ₂ ≪ μ₁` for finite
Borel measures on `B₀.PathSpace`, then `B₀.cylRatio μ₁ μ₂ N` converges `μ₁`-a.e. to
`μ₂.rnDeriv μ₁`. -/
theorem ae_tendsto_cylRatio_of_absolutelyContinuous
    {μ₁ μ₂ : Measure B₀.PathSpace} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hac : μ₂ ≪ μ₁) :
    ∀ᵐ x ∂μ₁, Tendsto (fun N ↦ B₀.cylRatio μ₁ μ₂ N x) atTop (𝓝 (μ₂.rnDeriv μ₁ x)) := by
  let f : B₀.PathSpace → ℝ≥0∞ := μ₂.rnDeriv μ₁
  let g : B₀.PathSpace → ℝ := fun x ↦ (f x).toReal
  have hf_lt : ∀ᵐ x ∂μ₁, f x < ⊤ := Measure.rnDeriv_lt_top μ₂ μ₁
  have hg_int : Integrable g μ₁ := by
    refine integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv μ₂ μ₁).aemeasurable ?_
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      Measure.withDensity_rnDeriv_eq μ₂ μ₁ hac]
    exact measure_ne_top μ₂ univ
  have hg_sm : StronglyMeasurable[⨆ N, cylinderFiltration B₀ N] g := by
    rw [iSup_cylinderFiltration B₀]
    exact (Measure.measurable_rnDeriv μ₂ μ₁).ennreal_toReal.stronglyMeasurable
  have htend_ce : ∀ᵐ x ∂μ₁,
      Tendsto (fun N ↦ (μ₁[g | cylinderFiltration B₀ N]) x) atTop (𝓝 (g x)) :=
    hg_int.tendsto_ae_condExp hg_sm
  have hnull : ∀ (N : ℕ) (p : B₀.RootPath N),
      ∀ᵐ x ∂(μ₁.restrict (B₀.cylinder p)), B₀.cylRatio μ₁ μ₂ N x < ⊤ := fun N p ↦ by
    by_cases h0 : μ₁ (B₀.cylinder p) = 0
    · simp [Measure.restrict_eq_zero.2 h0]
    · refine (ae_restrict_iff' (B₀.measurableSet_cylinder p)).2 (ae_of_all _ fun x hx ↦ ?_)
      simp only [cylRatio_def, GenBratteliDiagram.mem_cylinder_iff.1 hx]
      exact ENNReal.div_lt_top (measure_ne_top μ₂ _) h0
  have hce_eq : ∀ N : ℕ,
      ∀ᵐ x ∂μ₁, (B₀.cylRatio μ₁ μ₂ N x).toReal = (μ₁[g | cylinderFiltration B₀ N]) x := fun N ↦ by
    let rN : B₀.PathSpace → ℝ := fun x ↦ (B₀.cylRatio μ₁ μ₂ N x).toReal
    have hrN_meas : Measurable[cylinderFiltration B₀ N] rN := by
      let mT : MeasurableSpace (B₀.RootPath N) := ⊤
      have hpre : @Measurable _ _ (cylinderFiltration B₀ N) mT
          (fun x : B₀.PathSpace ↦ x.prefixPath N) := fun T _ ↦ by
        rw [measurableSet_cylinderFiltration_iff]
        exact ⟨T, by ext x; simp [GenBratteliDiagram.mem_cylinder_iff]⟩
      exact (@Measurable.of_discrete _ _ mT _ _
        (f := fun p : B₀.RootPath N ↦ (μ₂ (B₀.cylinder p) / μ₁ (B₀.cylinder p)).toReal)).comp hpre
    have hrN_int_cyl : ∀ p : B₀.RootPath N,
        ∫⁻ x in B₀.cylinder p, B₀.cylRatio μ₁ μ₂ N x ∂μ₁ = μ₂ (B₀.cylinder p) := fun p ↦ by
      have hcongr : ∫⁻ x in B₀.cylinder p, B₀.cylRatio μ₁ μ₂ N x ∂μ₁ =
          ∫⁻ _ in B₀.cylinder p, (μ₂ (B₀.cylinder p) / μ₁ (B₀.cylinder p)) ∂μ₁ := by
        refine setLIntegral_congr_fun (B₀.measurableSet_cylinder p) fun x hx ↦ ?_
        simp [cylRatio_def, GenBratteliDiagram.mem_cylinder_iff.1 hx]
      rw [hcongr, setLIntegral_const]
      by_cases h0 : μ₁ (B₀.cylinder p) = 0
      · rw [h0, mul_zero, hac h0]
      · rw [ENNReal.div_mul_cancel h0 (measure_ne_top μ₁ _)]
    have hrN_int : Integrable rN μ₁ := by
      refine integrable_toReal_of_lintegral_ne_top (B₀.measurable_cylRatio μ₁ μ₂ N).aemeasurable ?_
      have hunion : (⋃ p : B₀.RootPath N, B₀.cylinder p) = univ :=
        eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨x.prefixPath N, rfl⟩
      have hdisj : Pairwise (Disjoint on fun p : B₀.RootPath N ↦ B₀.cylinder p) :=
        fun _ _ hne ↦ B₀.cylinder_disjoint_of_ne hne
      rw [← setLIntegral_univ, ← hunion,
        lintegral_iUnion (fun p ↦ B₀.measurableSet_cylinder p) hdisj]
      simp_rw [hrN_int_cyl]
      rw [← measure_iUnion hdisj (fun p ↦ B₀.measurableSet_cylinder p), hunion]
      exact measure_ne_top μ₂ univ
    refine ae_eq_condExp_of_forall_setIntegral_eq ((cylinderFiltration B₀).le N) hg_int
      (fun _ _ _ ↦ hrN_int.integrableOn) (fun s hs _ ↦ ?_)
      hrN_meas.stronglyMeasurable.aestronglyMeasurable
    obtain ⟨T, rfl⟩ := measurableSet_cylinderFiltration_iff.1 hs
    let J := {p : B₀.RootPath N // p ∈ T}
    have hT_eq : (⋃ p ∈ T, B₀.cylinder p) = ⋃ p : J, B₀.cylinder p.1 := by ext x; simp [J]
    have hdisj : Pairwise (Disjoint on fun p : J ↦ B₀.cylinder p.1) :=
      fun _ _ hne ↦ B₀.cylinder_disjoint_of_ne (Subtype.coe_ne_coe.2 hne)
    rw [hT_eq,
      integral_iUnion (s := fun p : J ↦ B₀.cylinder p.1) (f := rN)
        (fun p ↦ B₀.measurableSet_cylinder p.1) hdisj hrN_int.integrableOn,
      integral_iUnion (s := fun p : J ↦ B₀.cylinder p.1) (f := g)
        (fun p ↦ B₀.measurableSet_cylinder p.1) hdisj hg_int.integrableOn]
    refine tsum_congr fun p ↦ ?_
    have h1 : ∫ x in B₀.cylinder p.1, rN x ∂μ₁ = (μ₂ (B₀.cylinder p.1)).toReal := by
      rw [integral_toReal (B₀.measurable_cylRatio μ₁ μ₂ N).aemeasurable (hnull N p.1),
        hrN_int_cyl p.1]
    have h2 : ∫ x in B₀.cylinder p.1, g x ∂μ₁ = (μ₂ (B₀.cylinder p.1)).toReal := by
      rw [integral_toReal (Measure.measurable_rnDeriv μ₂ μ₁).aemeasurable (ae_restrict_of_ae hf_lt)]
      change (∫⁻ x in B₀.cylinder p.1, μ₂.rnDeriv μ₁ x ∂μ₁).toReal = _
      rw [← withDensity_apply _ (B₀.measurableSet_cylinder p.1),
        Measure.withDensity_rnDeriv_eq μ₂ μ₁ hac]
    exact h1.trans h2.symm
  rw [← ae_all_iff] at hce_eq
  have hcyl_ne_top : ∀ N : ℕ, ∀ᵐ x ∂μ₁, B₀.cylRatio μ₁ μ₂ N x ≠ ⊤ := fun N ↦ by
    have hunion : (⋃ p : B₀.RootPath N, B₀.cylinder p) = univ :=
      eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨x.prefixPath N, rfl⟩
    have hres_all : ∀ᵐ x ∂(μ₁.restrict (⋃ p : B₀.RootPath N, B₀.cylinder p)),
        B₀.cylRatio μ₁ μ₂ N x ≠ ⊤ :=
      (ae_restrict_iUnion_iff _ _).2 fun p ↦ (hnull N p).mono fun _ h ↦ h.ne
    rwa [hunion, Measure.restrict_univ] at hres_all
  rw [← ae_all_iff] at hcyl_ne_top
  filter_upwards [htend_ce, hce_eq, hf_lt, hcyl_ne_top] with x htx hxeq hxlt hnt
  have ht' : Tendsto (fun N ↦ (B₀.cylRatio μ₁ μ₂ N x).toReal) atTop (𝓝 (f x).toReal) :=
    htx.congr fun N ↦ (hxeq N).symm
  have hof := (ENNReal.continuous_ofReal.tendsto (f x).toReal).comp ht'
  rw [ENNReal.ofReal_toReal hxlt.ne] at hof
  exact hof.congr fun N ↦ ENNReal.ofReal_toReal (hnt N)

end CylinderTools
end GenBratteliDiagram

/-! ### 3. Stationary Bratteli Semibranching Family and Edge 0-1 Matrix -/

namespace StationaryGenBratteli

section BratteliSemibranching

variable (B : StationaryGenBratteli.{u, v})

/-- Canonical semibranching family `{D_e, R_e, τ_e : e ∈ E}` with left-shift coding map `σ` on the
path space of a stationary generalized Bratteli diagram `B`. -/
noncomputable def semibranchingFamily :
    SemibranchingFamily B.toGenBratteliDiagram.PathSpace B.E where
  dom := B.domEdge
  branch := B.tau
  coding := B.shift
  measurableSet_dom := B.measurableSet_domEdge
  measurable_branch := B.measurable_tau
  measurable_coding := B.measurable_shift
  injOn_branch := B.injOn_tau
  measurableSet_range e := by rw [B.tau_image_domEdge e]; exact B.measurableSet_rangeEdge e

/-- The `e`-th domain of `B.semibranchingFamily` is `B.domEdge e`. -/
@[simp, grind =]
theorem semibranchingFamily_dom (e : B.E) : B.semibranchingFamily.dom e = B.domEdge e := rfl

/-- The `e`-th branch map of `B.semibranchingFamily` is `B.tau e`. -/
@[simp, grind =]
theorem semibranchingFamily_branch (e : B.E) : B.semibranchingFamily.branch e = B.tau e := rfl

/-- The coding map of `B.semibranchingFamily` is `B.shift`. -/
@[simp, grind =]
theorem semibranchingFamily_coding : B.semibranchingFamily.coding = B.shift := rfl

/-- The `e`-th range set of `B.semibranchingFamily` equals `B.rangeEdge e`. -/
@[simp, grind =]
theorem semibranchingFamily_rangeSet (e : B.E) :
    B.semibranchingFamily.rangeSet e = B.rangeEdge e :=
  B.tau_image_domEdge e

/-- Edge Cuntz–Krieger adjacency set `Λ_e = {f ∈ E | s(f) = r(e)}` for `B`. -/
def edgeCKAdj (e : B.E) : Set B.E := {f : B.E | B.s f = B.r e}

/-- Definitional unfolding of `StationaryGenBratteli.edgeCKAdj`. -/
theorem edgeCKAdj_def (e : B.E) : B.edgeCKAdj e = {f : B.E | B.s f = B.r e} := rfl

/-- Membership characterization for `StationaryGenBratteli.edgeCKAdj`. -/
@[simp, grind =]
theorem mem_edgeCKAdj_iff {e f : B.E} : f ∈ B.edgeCKAdj e ↔ B.s f = B.r e := Iff.rfl

/-- Edge Cuntz–Krieger 0-1 matrix `Ã_{e, f} = 1 ↔ s(f) = r(e)` associated with `B`. -/
noncomputable def edgeCKMatrix (e f : B.E) : ℕ := ckMatrix B.edgeCKAdj e f

/-- Definitional unfolding of `StationaryGenBratteli.edgeCKMatrix`. -/
theorem edgeCKMatrix_def (e f : B.E) : B.edgeCKMatrix e f = ckMatrix B.edgeCKAdj e f := rfl

/-- Entry `(e, f)` of `B.edgeCKMatrix` equals `1` if and only if `B.s f = B.r e`. -/
@[simp, grind =]
theorem edgeCKMatrix_eq_one_iff (e f : B.E) : B.edgeCKMatrix e f = 1 ↔ B.s f = B.r e :=
  ckMatrix_eq_one_iff B.edgeCKAdj e f

/-- Every column of `B.edgeCKMatrix` has finitely many nonzero entries. -/
theorem finite_col_edgeCKMatrix (f : B.E) : Finite {e : B.E | B.edgeCKMatrix e f ≠ 0} := by
  have heq : {e : B.E | B.edgeCKMatrix e f ≠ 0} = {e : B.E | B.r e = B.s f} := by
    ext e
    simp only [mem_ofPred_eq, edgeCKMatrix_def, ckMatrix_ne_zero_iff, mem_edgeCKAdj_iff, eq_comm]
  rw [heq]
  exact B.finite_inEdges (B.s f)

/-- Every branch domain covers `X_B` as a union: `⋃ e, D_e = univ`. -/
theorem iUnion_domEdge_eq_univ : (⋃ e : B.E, B.domEdge e) = univ :=
  eq_univ_of_forall fun x ↦ by
    obtain ⟨e, he⟩ := B.surjective_r (B.s (x.edge 0))
    exact mem_iUnion.2 ⟨e, he.symm⟩

/-- Exact set-level properties of `B.semibranchingFamily`: clopen partition `{R_e}`, saturation
`⋃ D_e = univ`, exact Cuntz–Krieger decomposition `D_e = ⋃_{f ∈ Λ_e} R_f`, exact left-inverse
`σ ∘ τ_e = id` on `D_e`, and continuous finite-to-one surjective coding map `σ`. -/
theorem semibranchingFamily_set_properties :
    Pairwise (Disjoint on B.semibranchingFamily.rangeSet) ∧
    (⋃ e : B.E, B.semibranchingFamily.rangeSet e) = univ ∧
    (⋃ e : B.E, B.semibranchingFamily.dom e) = univ ∧
    (∀ e : B.E, B.semibranchingFamily.dom e =
      ⋃ f ∈ B.edgeCKAdj e, B.semibranchingFamily.rangeSet f) ∧
    (∀ (e : B.E) (x : B.toGenBratteliDiagram.PathSpace),
      x ∈ B.semibranchingFamily.dom e →
        B.semibranchingFamily.coding (B.semibranchingFamily.branch e x) = x) ∧
    Continuous B.semibranchingFamily.coding ∧
    Surjective B.semibranchingFamily.coding ∧
    (∀ x : B.toGenBratteliDiagram.PathSpace, Finite (B.semibranchingFamily.coding ⁻¹' {x})) := by
  refine ⟨?_, ?_, B.iUnion_domEdge_eq_univ, ?_, fun e x hx ↦ B.shift_tau hx,
    B.continuous_shift, B.surjective_shift, B.finite_preimage_shift⟩
  · intro e₁ e₂ hne
    rw [Function.onFun, B.semibranchingFamily_rangeSet, B.semibranchingFamily_rangeSet]
    exact B.pairwise_disjoint_rangeEdge hne
  · simp_rw [B.semibranchingFamily_rangeSet]; exact B.iUnion_rangeEdge_eq_univ
  · intro e
    simp_rw [B.semibranchingFamily_dom, B.semibranchingFamily_rangeSet, edgeCKAdj_def]
    exact B.domEdge_eq_biUnion_rangeEdge e

/-- For any Borel measure `m` on `B.toGenBratteliDiagram.PathSpace`, `B.semibranchingFamily` is a
saturated Cuntz–Krieger semibranching family if and only if each pullback `branchPullback m e` is
equivalent to `m.restrict (B.domEdge e)`. -/
theorem isCuntzKrieger_semibranchingFamily_iff (m : Measure B.toGenBratteliDiagram.PathSpace) :
    B.semibranchingFamily.IsCuntzKrieger m B.edgeCKAdj ↔
      ∀ e : B.E, B.semibranchingFamily.branchPullback m e ≪ m.restrict (B.domEdge e) ∧
        m.restrict (B.domEdge e) ≪ B.semibranchingFamily.branchPullback m e := by
  have hprops := B.semibranchingFamily_set_properties
  refine ⟨fun h ↦ h.1.1.2.2.1, fun heq ↦ ?_⟩
  refine ⟨⟨⟨fun i j hij ↦ ?_, ?_, heq, hprops.2.2.2.2.1⟩, ?_⟩, fun e ↦ ?_⟩
  · rw [Disjoint.inter_eq (hprops.1 hij), measure_empty]
  · rw [hprops.2.1, Set.sdiff_self, measure_empty]
  · rw [hprops.2.2.1, Set.sdiff_self, measure_empty]
  · rw [← hprops.2.2.2.1 e, symmDiff_self]; exact measure_empty

/-- Pullback of any Borel measure `m` along `τ_e` evaluates on a cylinder `[q]` contained in `D_e`
as `m([cons e q])` and vanishes when `q.start ≠ r(e)`. -/
theorem branchPullback_cylinder (m : Measure B.toGenBratteliDiagram.PathSpace) (e : B.E)
    {n : ℕ} (q : B.toGenBratteliDiagram.RootPath n) :
    B.semibranchingFamily.branchPullback m e (B.toGenBratteliDiagram.cylinder q) =
      let _ := Classical.propDecidable
      if hq : q.start = B.r e then
        m (B.toGenBratteliDiagram.cylinder (B.cons e q hq))
      else 0 := by
  classical
  rw [B.semibranchingFamily.branchPullback_apply_eq_image m e (fun x hx ↦ B.shift_tau hx)
    (B.toGenBratteliDiagram.measurableSet_cylinder q)]
  split_ifs with hq
  · congr 1; ext y
    simp only [mem_image, mem_inter_iff, GenBratteliDiagram.mem_cylinder_iff,
      semibranchingFamily_dom, mem_domEdge_iff, semibranchingFamily_branch]
    refine ⟨fun ⟨x, ⟨hxq, hxd⟩, hxy⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rw [← hxy]
      refine GenBratteliDiagram.RootPath.ext_edge_of_pos (Nat.zero_lt_succ n) fun k ↦
        Fin.cases ?_ (fun j ↦ ?_) k
      · exact B.tau_edge_zero_of_mem hxd
      · exact (B.tau_edge_succ_of_mem hxd j.1).trans
          (congrArg (fun r : B.toGenBratteliDiagram.RootPath n ↦ r.edge j) hxq)
    · have hyr : y ∈ B.rangeEdge e := by
        have h0 := congrArg (fun r : B.toGenBratteliDiagram.RootPath (n + 1) ↦ r.edge 0) hy
        exact h0
      refine ⟨B.shift y, ⟨?_, B.shift_mem_domEdge hyr⟩, B.tau_shift_of_mem_rangeEdge hyr⟩
      have hyt : B.r (y.edge 0) = B.s (y.edge 1) := y.tgt_eq_src 0
      refine GenBratteliDiagram.RootPath.ext_edge ?_ fun j ↦
        congrArg (fun r : B.toGenBratteliDiagram.RootPath (n + 1) ↦ r.edge j.succ) hy
      change B.s (y.edge 1) = q.start; rw [← hyt, hyr, hq]
  · have hemp : B.toGenBratteliDiagram.cylinder q ∩ B.domEdge e = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨hxq, hxd⟩ ↦ hq <| by
        have hs : B.s (x.edge 0) = q.start := congrArg GenBratteliDiagram.RootPath.start hxq
        exact hs.symm.trans hxd
    rw [semibranchingFamily_dom, hemp, image_empty, measure_empty]

/-- Pullback measure on `B.domEdge e` equals `m(R_e)` on `univ`. -/
theorem branchPullback_univ (m : Measure B.toGenBratteliDiagram.PathSpace) (e : B.E) :
    B.semibranchingFamily.branchPullback m e univ = m (B.rangeEdge e) := by
  rw [B.semibranchingFamily.branchPullback_apply_eq_image m e (fun x hx ↦ B.shift_tau hx)
    MeasurableSet.univ, univ_inter, semibranchingFamily_branch, semibranchingFamily_dom,
    B.tau_image_domEdge]

/-- Pullback measure `branchPullback m e` is finite whenever `m(R_e) < ⊤`. -/
theorem branchPullback_isFiniteMeasure (m : Measure B.toGenBratteliDiagram.PathSpace) (e : B.E)
    (hfin : m (B.rangeEdge e) < ⊤) :
    IsFiniteMeasure (B.semibranchingFamily.branchPullback m e) :=
  ⟨by rw [B.branchPullback_univ]; exact hfin⟩

/-! ### 4. Radon–Nikodym Derivatives for Perron, Stationary, and Quasi-Stationary Markov Measures -/

section PerronAndStationaryRN

private lemma branchPullback_eq_smul_of_cylinder
    (m : Measure B.toGenBratteliDiagram.PathSpace) (e : B.E) (c : ℝ≥0∞)
    (hfinR : m (B.rangeEdge e) < ⊤)
    (hcyl : ∀ (n : ℕ) (q : B.toGenBratteliDiagram.RootPath n) (hq : q.start = B.r e),
      m (B.toGenBratteliDiagram.cylinder (B.cons e q hq)) =
        c * m (B.toGenBratteliDiagram.cylinder q)) :
    B.semibranchingFamily.branchPullback m e = c • m.restrict (B.domEdge e) := by
  classical
  have hfin : ∀ v : B.toGenBratteliDiagram.V,
      B.semibranchingFamily.branchPullback m e (B.toGenBratteliDiagram.vertCylinder 0 v) < ⊤ :=
    fun _ ↦ (measure_mono (subset_univ _)).trans_lt (B.branchPullback_univ m e ▸ hfinR)
  refine B.toGenBratteliDiagram.measure_ext_of_cylinder hfin fun n q ↦ ?_
  have hdom : B.domEdge e = B.toGenBratteliDiagram.cylinder
      (GenBratteliDiagram.RootPath.nil B.toGenBratteliDiagram (B.r e)) :=
    (B.domEdge_eq_vertCylinder_zero e).trans
      (B.toGenBratteliDiagram.cylinder_nil_eq_vertCylinder_zero (B.r e)).symm
  rw [B.branchPullback_cylinder, smul_apply, smul_eq_mul,
    Measure.restrict_apply (B.toGenBratteliDiagram.measurableSet_cylinder q), hdom]
  dsimp only; split_ifs with hq
  · have htake : q.take 0 (Nat.zero_le n) = GenBratteliDiagram.RootPath.nil _ (B.r e) := by
      rw [q.take_zero, hq]
    rw [inter_comm, B.toGenBratteliDiagram.cylinder_inter_eq_of_take_eq (Nat.zero_le n) htake,
      hcyl n q hq]
  · have htake : q.take 0 (Nat.zero_le n) ≠ GenBratteliDiagram.RootPath.nil _ (B.r e) := fun h ↦
      hq (congrArg GenBratteliDiagram.RootPath.start h)
    rw [inter_comm, B.toGenBratteliDiagram.cylinder_inter_eq_empty_of_take_ne (Nat.zero_le n) htake,
      measure_empty, mul_zero]

private lemma rnRho_ae_eq_const_of_branchPullback_eq_smul
    (m : Measure B.toGenBratteliDiagram.PathSpace) [SigmaFinite m] (e : B.E) (c : ℝ≥0∞)
    (hpb : B.semibranchingFamily.branchPullback m e = c • m.restrict (B.domEdge e)) :
    B.semibranchingFamily.rnRho m e =ᵐ[m.restrict (B.domEdge e)] fun _ ↦ c := by
  have hwd : B.semibranchingFamily.branchPullback m e =
      m.withDensity ((B.domEdge e).indicator fun _ ↦ c) := by
    rw [withDensity_indicator (B.measurableSet_domEdge e), withDensity_const]; exact hpb
  have hrn : B.semibranchingFamily.rnRho m e =ᵐ[m] (B.domEdge e).indicator fun _ ↦ c := by
    rw [SemibranchingFamily.rnRho_def, hwd]
    exact Measure.rnDeriv_withDensity m (measurable_const.indicator (B.measurableSet_domEdge e))
  rw [Filter.EventuallyEq, ae_restrict_iff' (B.measurableSet_domEdge e)]
  filter_upwards [hrn] with x hx hxd
  rw [hx, indicator_of_mem hxd]

/-- Exact pullback identity for `B.perronMeasure`: `μ ∘ τ_e = λ⁻¹ • (μ|_{D_e})`. -/
theorem branchPullback_perronMeasure (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) (e : B.E) :
    B.semibranchingFamily.branchPullback (B.perronMeasure t lam hlam ht) e =
      (lam : ℝ≥0∞)⁻¹ • ((B.perronMeasure t lam hlam ht).restrict (B.domEdge e)) := by
  refine B.branchPullback_eq_smul_of_cylinder _ e _ ?_ fun n q hq ↦ ?_
  · rw [B.rangeEdge_eq_cylinder, B.perronMeasure_cylinder]
    exact ENNReal.div_lt_top ENNReal.coe_ne_top (pow_ne_zero 1 (ENNReal.coe_pos.2 hlam).ne')
  · rw [B.perronMeasure_cylinder, B.perronMeasure_cylinder]
    have htgt : (B.cons e q hq).target = q.target := by
      cases n with | zero => simp [hq] | succ m => rfl
    rw [htgt, pow_succ', div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl (ENNReal.coe_pos.2 hlam).ne') (Or.inl ENNReal.coe_ne_top)]
    ring

/-- Constant Radon–Nikodym derivative `ρ_μ(x, τ_e) = λ⁻¹` for a stationary Perron measure `μ`. -/
theorem rnRho_perronMeasure_ae_eq (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) (e : B.E) :
    B.semibranchingFamily.rnRho (B.perronMeasure t lam hlam ht) e =ᵐ[
        (B.perronMeasure t lam hlam ht).restrict (B.domEdge e)]
      fun _ ↦ (lam : ℝ≥0∞)⁻¹ :=
  B.rnRho_ae_eq_const_of_branchPullback_eq_smul _ e _
    (B.branchPullback_perronMeasure t lam hlam ht e)

/-- Every stationary Perron measure forms a saturated Cuntz–Krieger semibranching family. -/
theorem isCuntzKrieger_perronMeasure (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) :
    B.semibranchingFamily.IsCuntzKrieger (B.perronMeasure t lam hlam ht) B.edgeCKAdj := by
  rw [B.isCuntzKrieger_semibranchingFamily_iff]
  intro e
  rw [B.branchPullback_perronMeasure t lam hlam ht e]
  refine ⟨Measure.absolutelyContinuous_of_le_smul le_rfl, fun A hA ↦ ?_⟩
  rw [smul_apply, smul_eq_mul, mul_eq_zero] at hA
  exact hA.resolve_left (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top)

/-- Exact pullback identity for a stationary Markov measure `m(P)`:
`m ∘ τ_e = (q_{s(e)} p_{s(e), e} / q_{r(e)}) • (m|_{D_e})`. -/
theorem branchPullback_stationaryMarkovMeasure (P : StationaryMarkovMatrix B) (e : B.E) :
    B.semibranchingFamily.branchPullback (B.stationaryMarkovMeasure P) e =
      (((P.q (B.s e) * P.prob (B.s e) e) / P.q (B.r e) : ℝ≥0) : ℝ≥0∞) •
        ((B.stationaryMarkovMeasure P).restrict (B.domEdge e)) := by
  refine B.branchPullback_eq_smul_of_cylinder _ e _ ?_ fun n q hq ↦ ?_
  · rw [B.rangeEdge_eq_cylinder]
    exact B.toGenBratteliDiagram.markovMeasure_cylinder_lt_top P.toMarkovMatrixSeq _
  · rw [B.stationaryMarkovMeasure_cylinder, B.stationaryMarkovMeasure_cylinder,
      cons_start, Fin.prod_univ_succ, hq]
    simp only [cons_edge_zero, cons_edge_succ]
    rw [ENNReal.coe_div (P.q_pos (B.r e)).ne', ENNReal.coe_mul, ← mul_assoc _ (P.q (B.r e) : ℝ≥0∞),
      ENNReal.div_mul_cancel (ENNReal.coe_pos.2 (P.q_pos (B.r e))).ne' ENNReal.coe_ne_top,
      mul_assoc]

/-- Explicit Radon–Nikodym derivative `ρ_m(x, τ_e) = q_{s(e)} p_{s(e), e} / q_{s(x_0)}` for a
stationary Markov measure `m(P)`. -/
theorem rnRho_stationaryMarkovMeasure_ae_eq (P : StationaryMarkovMatrix B) (e : B.E) :
    B.semibranchingFamily.rnRho (B.stationaryMarkovMeasure P) e =ᵐ[
        (B.stationaryMarkovMeasure P).restrict (B.domEdge e)]
      fun x ↦ (((P.q (B.s e) * P.prob (B.s e) e) / P.q (B.s (x.edge 0)) : ℝ≥0) : ℝ≥0∞) := by
  have _ : SigmaFinite (B.stationaryMarkovMeasure P) :=
    B.toGenBratteliDiagram.instSigmaFiniteMarkovMeasure P.toMarkovMatrixSeq
  have hrn := B.rnRho_ae_eq_const_of_branchPullback_eq_smul _ e _
    (B.branchPullback_stationaryMarkovMeasure P e)
  refine hrn.trans ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' (B.measurableSet_domEdge e)]
  exact ae_of_all _ fun x (hxd : B.s (x.edge 0) = B.r e) ↦ by simp [hxd]

/-- Every stationary Markov measure of full support forms a saturated Cuntz–Krieger semibranching
family. -/
theorem isCuntzKrieger_stationaryMarkovMeasure (P : StationaryMarkovMatrix B) :
    B.semibranchingFamily.IsCuntzKrieger (B.stationaryMarkovMeasure P) B.edgeCKAdj := by
  rw [B.isCuntzKrieger_semibranchingFamily_iff]
  intro e
  rw [B.branchPullback_stationaryMarkovMeasure P e]
  have hc_pos : 0 < (P.q (B.s e) * P.prob (B.s e) e) / P.q (B.r e) :=
    div_pos (mul_pos (P.q_pos (B.s e)) ((P.prob_pos_iff (B.s e) e).2 rfl)) (P.q_pos (B.r e))
  refine ⟨Measure.absolutelyContinuous_of_le_smul le_rfl, fun A hA ↦ ?_⟩
  rw [smul_apply, smul_eq_mul, mul_eq_zero] at hA
  exact hA.resolve_left (ENNReal.coe_pos.2 hc_pos).ne'

end PerronAndStationaryRN

section QuasiStationary

/-- The `N`-th partial ratio product
`∏_{i=1}^{N-1} p^{(i+1)}_{s(x_i), x_i} / p^{(i)}_{s(x_i), x_i}` for `P` on `B`. -/
noncomputable def tailRatioPartialProd (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (x : B.toGenBratteliDiagram.PathSpace) (N : ℕ) : ℝ :=
  ∏ i ∈ Finset.Ico 1 N,
    ((P.prob (i + 1) (B.s (x.edge i)) (x.edge i) : ℝ) /
      (P.prob i (B.s (x.edge i)) (x.edge i) : ℝ))

/-- Definitional unfolding of `StationaryGenBratteli.tailRatioPartialProd`. -/
theorem tailRatioPartialProd_def (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (x : B.toGenBratteliDiagram.PathSpace) (N : ℕ) :
    B.tailRatioPartialProd P x N =
      ∏ i ∈ Finset.Ico 1 N,
        ((P.prob (i + 1) (B.s (x.edge i)) (x.edge i) : ℝ) /
          (P.prob i (B.s (x.edge i)) (x.edge i) : ℝ)) := rfl

/-- Every partial ratio product is strictly positive. -/
theorem tailRatioPartialProd_pos (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (x : B.toGenBratteliDiagram.PathSpace) (N : ℕ) :
    0 < B.tailRatioPartialProd P x N := by
  rw [tailRatioPartialProd_def]
  exact Finset.prod_pos fun i _ ↦ div_pos
    (NNReal.coe_pos.2 (P.prob_pos_of_eq (n := i + 1) rfl))
    (NNReal.coe_pos.2 (P.prob_pos_of_eq (n := i) rfl))

/-- Front factor
`(q_{s(e)} p^{(0)}_{s(e), e} / q_{r(e)}) * (p^{(1)}_{s(x_0), x_0} / p^{(0)}_{s(x_0), x_0})`
appearing in the Radon–Nikodym ratio for `branchPullback (markovMeasure P) e`. -/
noncomputable def markovBranchFrontFactor (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (e : B.E) (x : B.toGenBratteliDiagram.PathSpace) : ℝ :=
  (((P.q (B.s e) : ℝ) * (P.prob 0 (B.s e) e : ℝ)) / (P.q (B.r e) : ℝ)) *
    ((P.prob 1 (B.s (x.edge 0)) (x.edge 0) : ℝ) / (P.prob 0 (B.s (x.edge 0)) (x.edge 0) : ℝ))

/-- Definitional unfolding of `StationaryGenBratteli.markovBranchFrontFactor`. -/
theorem markovBranchFrontFactor_def (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (e : B.E) (x : B.toGenBratteliDiagram.PathSpace) :
    B.markovBranchFrontFactor P e x =
      (((P.q (B.s e) : ℝ) * (P.prob 0 (B.s e) e : ℝ)) / (P.q (B.r e) : ℝ)) *
        ((P.prob 1 (B.s (x.edge 0)) (x.edge 0) : ℝ) /
          (P.prob 0 (B.s (x.edge 0)) (x.edge 0) : ℝ)) := rfl

/-- The front factor `B.markovBranchFrontFactor P e x` is strictly positive for all `e, x`. -/
theorem markovBranchFrontFactor_pos (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (e : B.E) (x : B.toGenBratteliDiagram.PathSpace) :
    0 < B.markovBranchFrontFactor P e x := by
  rw [markovBranchFrontFactor_def]
  exact mul_pos
    (div_pos (mul_pos (NNReal.coe_pos.2 (P.q_pos _))
      (NNReal.coe_pos.2 (P.prob_pos_of_eq (n := 0) rfl))) (NNReal.coe_pos.2 (P.q_pos _)))
    (div_pos (NNReal.coe_pos.2 (P.prob_pos_of_eq (n := 1) rfl))
      (NNReal.coe_pos.2 (P.prob_pos_of_eq (n := 0) rfl)))

private lemma prod_Ico_one_succ (M : ℕ) (f : ℕ → ℝ) :
    ∏ i ∈ Finset.Ico 1 (M + 1), f i = ∏ k ∈ Finset.range M, f (k + 1) := by
  induction M with
  | zero => simp
  | succ m ih => rw [Finset.prod_Ico_succ_top (by omega), Finset.prod_range_succ, ih]

/-- Full level-`N` cylinder ratio `m(τ_e([x|_N])) / m([x|_N])` for `N ≥ 1` on `D_e`. -/
theorem markovMeasure_branch_cylinder_ratio (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (e : B.E) {x : B.toGenBratteliDiagram.PathSpace} (hx : x ∈ B.domEdge e)
    {N : ℕ} (hN : 1 ≤ N) :
    B.semibranchingFamily.branchPullback (B.toGenBratteliDiagram.markovMeasure P) e
        (B.toGenBratteliDiagram.cylinder (x.prefixPath N)) /
      (B.toGenBratteliDiagram.markovMeasure P)
        (B.toGenBratteliDiagram.cylinder (x.prefixPath N)) =
      ENNReal.ofReal (B.markovBranchFrontFactor P e x * B.tailRatioPartialProd P x N) := by
  classical
  have hstart : (x.prefixPath N).start = B.r e := hx
  rw [B.branchPullback_cylinder, dite_eq_left hstart,
    B.toGenBratteliDiagram.markovMeasure_cylinder,
    B.toGenBratteliDiagram.markovMeasure_cylinder,
    cons_start, Fin.prod_univ_succ, hstart]
  simp only [Fin.val_zero, Fin.val_succ, cons_edge_zero, cons_edge_succ,
    GenBratteliDiagram.PathSpace.prefixPath_edge, toGenBratteliDiagram_s]
  have hnum_lt :
      ((P.q (B.s e) : ℝ≥0∞) * ((P.prob 0 (B.s e) e : ℝ≥0∞) *
        ∏ k : Fin N, (P.prob (k.1 + 1) (B.s (x.edge k.1)) (x.edge k.1) : ℝ≥0∞))) =
      ENNReal.ofReal ((P.q (B.s e) : ℝ) * (P.prob 0 (B.s e) e : ℝ) *
        ∏ k ∈ Finset.range N, (P.prob (k + 1) (B.s (x.edge k)) (x.edge k) : ℝ)) := by
    rw [← Fin.prod_univ_eq_prod_range, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
    simp only [ENNReal.ofReal_coe_nnreal, mul_assoc]
  have hden_lt :
      ((P.q (B.r e) : ℝ≥0∞) *
        ∏ k : Fin N, (P.prob k.1 (B.s (x.edge k.1)) (x.edge k.1) : ℝ≥0∞)) =
      ENNReal.ofReal ((P.q (B.r e) : ℝ) *
        ∏ k ∈ Finset.range N, (P.prob k (B.s (x.edge k)) (x.edge k) : ℝ)) := by
    rw [← Fin.prod_univ_eq_prod_range, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
    simp only [ENNReal.ofReal_coe_nnreal]
  have hden_pos : 0 < (P.q (B.r e) : ℝ) *
      ∏ k ∈ Finset.range N, (P.prob k (B.s (x.edge k)) (x.edge k) : ℝ) :=
    mul_pos (NNReal.coe_pos.2 (P.q_pos _))
      (Finset.prod_pos fun k _ ↦ NNReal.coe_pos.2 (P.prob_pos_of_eq (n := k) rfl))
  change (((P.q (B.s e) : ℝ≥0∞) * ((P.prob 0 (B.s e) e : ℝ≥0∞) *
      ∏ k : Fin N, (P.prob (k.1 + 1) (B.s (x.edge k.1)) (x.edge k.1) : ℝ≥0∞))) /
    ((P.q (B.r e) : ℝ≥0∞) *
      ∏ k : Fin N, (P.prob k.1 (B.s (x.edge k.1)) (x.edge k.1) : ℝ≥0∞))) = _
  rw [hnum_lt, hden_lt, ← ENNReal.ofReal_div_of_pos hden_pos]
  congr 1
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [add_comm 1 M, Finset.prod_range_succ', Finset.prod_range_succ',
    tailRatioPartialProd_def, prod_Ico_one_succ, Finset.prod_div_distrib,
    markovBranchFrontFactor_def]
  have h0 : (P.prob 0 (B.s (x.edge 0)) (x.edge 0) : ℝ) ≠ 0 :=
    (NNReal.coe_pos.2 (P.prob_pos_of_eq (n := 0) rfl)).ne'
  have hq : (P.q (B.r e) : ℝ) ≠ 0 := (NNReal.coe_pos.2 (P.q_pos _)).ne'
  have hp :
      (∏ k ∈ Finset.range M, (P.prob (k + 1) (B.s (x.edge (k + 1))) (x.edge (k + 1)) : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun k _ ↦ NNReal.coe_pos.2 (P.prob_pos_of_eq (n := k + 1) rfl)).ne'
  field_simp

end QuasiStationary
end BratteliSemibranching
end StationaryGenBratteli

/-- A non-stationary Markov matrix sequence `P` on `B` is quasi-stationary if the tail ratio
product `∏_{i=1}^{∞} p^{(i+1)}_{s(x_i), x_i} / p^{(i)}_{s(x_i), x_i}` converges to a finite
strictly positive limit along every infinite path `x`. -/
def MarkovMatrixSeq.IsQuasiStationary
    {B : StationaryGenBratteli.{u, v}} (P : MarkovMatrixSeq B.toGenBratteliDiagram) : Prop :=
  ∀ x : B.toGenBratteliDiagram.PathSpace,
    ∃ L : ℝ, 0 < L ∧ Tendsto (B.tailRatioPartialProd P x) atTop (𝓝 L)

/-- Definitional unfolding of `MarkovMatrixSeq.IsQuasiStationary`. -/
theorem MarkovMatrixSeq.isQuasiStationary_def
    {B : StationaryGenBratteli.{u, v}} (P : MarkovMatrixSeq B.toGenBratteliDiagram) :
    P.IsQuasiStationary = ∀ x : B.toGenBratteliDiagram.PathSpace,
      ∃ L : ℝ, 0 < L ∧ Tendsto (B.tailRatioPartialProd P x) atTop (𝓝 L) := rfl

/-- Logical characterization of `MarkovMatrixSeq.IsQuasiStationary`. -/
@[simp, grind =]
theorem MarkovMatrixSeq.isQuasiStationary_iff
    {B : StationaryGenBratteli.{u, v}} {P : MarkovMatrixSeq B.toGenBratteliDiagram} :
    P.IsQuasiStationary ↔ ∀ x : B.toGenBratteliDiagram.PathSpace,
      ∃ L : ℝ, 0 < L ∧ Tendsto (B.tailRatioPartialProd P x) atTop (𝓝 L) := Iff.rfl

namespace StationaryGenBratteli
section BratteliSemibranching
variable (B : StationaryGenBratteli.{u, v})
section QuasiStationary

private lemma branchPullback_cylRatio_eq (P : MarkovMatrixSeq B.toGenBratteliDiagram) (e : B.E)
    {x : B.toGenBratteliDiagram.PathSpace} (hx : x ∈ B.domEdge e) {N : ℕ} (hN : 1 ≤ N) :
    B.toGenBratteliDiagram.cylRatio
        ((B.toGenBratteliDiagram.markovMeasure P).restrict (B.domEdge e))
        (B.semibranchingFamily.branchPullback (B.toGenBratteliDiagram.markovMeasure P) e) N x =
      ENNReal.ofReal (B.markovBranchFrontFactor P e x * B.tailRatioPartialProd P x N) := by
  have hsub : B.toGenBratteliDiagram.cylinder (x.prefixPath N) ⊆ B.domEdge e := fun y hy ↦ by
    have h0 : y.edge 0 = x.edge 0 :=
      congrArg (fun r : B.toGenBratteliDiagram.RootPath N ↦ r.edge ⟨0, hN⟩)
        (GenBratteliDiagram.mem_cylinder_iff.1 hy)
    rw [mem_domEdge_iff, h0]; exact hx
  dsimp only [GenBratteliDiagram.cylRatio]
  rw [Measure.restrict_apply (B.toGenBratteliDiagram.measurableSet_cylinder _),
    inter_eq_left.2 hsub]
  exact B.markovMeasure_branch_cylinder_ratio P e hx hN

private lemma withDensity_branchPullback_of_ae_tendsto
    (P : MarkovMatrixSeq B.toGenBratteliDiagram) (e : B.E)
    (hae : ∀ᵐ x ∂((B.toGenBratteliDiagram.markovMeasure P).restrict (B.domEdge e) +
        B.semibranchingFamily.branchPullback (B.toGenBratteliDiagram.markovMeasure P) e),
      ∃ L : ℝ, 0 < L ∧ Tendsto (B.tailRatioPartialProd P x) atTop (𝓝 L)) :
    let m := B.toGenBratteliDiagram.markovMeasure P
    let Rlim := fun x ↦ liminf (fun N ↦ B.toGenBratteliDiagram.cylRatio
      (m.restrict (B.domEdge e)) (B.semibranchingFamily.branchPullback m e) N x) atTop
    B.semibranchingFamily.branchPullback m e = (m.restrict (B.domEdge e)).withDensity Rlim ∧
      B.semibranchingFamily.branchPullback m e ≪ m.restrict (B.domEdge e) ∧
      m.restrict (B.domEdge e) ≪ B.semibranchingFamily.branchPullback m e := by
  let m := B.toGenBratteliDiagram.markovMeasure P
  let μ₁ := m.restrict (B.domEdge e)
  let μ₂ := B.semibranchingFamily.branchPullback m e
  have _ : IsFiniteMeasure μ₁ := ⟨by
    rw [Measure.restrict_apply_univ, B.domEdge_eq_vertCylinder_zero]
    exact (B.toGenBratteliDiagram.markovMeasure_vertCylinder_zero P (B.r e)).trans_lt
      ENNReal.coe_lt_top⟩
  have _ : IsFiniteMeasure μ₂ := B.branchPullback_isFiniteMeasure m e <| by
    rw [B.rangeEdge_eq_cylinder]; exact B.toGenBratteliDiagram.markovMeasure_cylinder_lt_top P _
  let Rlim : B.toGenBratteliDiagram.PathSpace → ℝ≥0∞ :=
    fun x ↦ liminf (fun N ↦ B.toGenBratteliDiagram.cylRatio μ₁ μ₂ N x) atTop
  have hRlim_meas : Measurable Rlim :=
    Measurable.liminf fun N ↦ B.toGenBratteliDiagram.measurable_cylRatio μ₁ μ₂ N
  have hdom_ae : ∀ᵐ x ∂(μ₁ + μ₂), x ∈ B.domEdge e :=
    ae_add_measure_iff.2 ⟨ae_restrict_mem (B.measurableSet_domEdge e),
      ae_restrict_mem (B.measurableSet_domEdge e)⟩
  have hconv : ∀ᵐ x ∂(μ₁ + μ₂),
      0 < Rlim x ∧ Rlim x < ⊤ ∧
        Tendsto (fun N ↦ B.toGenBratteliDiagram.cylRatio μ₁ μ₂ N x) atTop (𝓝 (Rlim x)) := by
    filter_upwards [hae, hdom_ae] with x ⟨L, hL, htL⟩ hxd
    let c := B.markovBranchFrontFactor P e x
    have hc : 0 < c := B.markovBranchFrontFactor_pos P e x
    have ht_enn : Tendsto (fun N ↦ B.toGenBratteliDiagram.cylRatio μ₁ μ₂ N x)
        atTop (𝓝 (ENNReal.ofReal (c * L))) := by
      refine ((ENNReal.continuous_ofReal.tendsto (c * L)).comp (htL.const_mul c)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (B.branchPullback_cylRatio_eq P e hxd hN).symm
    rw [show Rlim x = ENNReal.ofReal (c * L) from ht_enn.liminf_eq]
    exact ⟨ENNReal.ofReal_pos.2 (mul_pos hc hL), ENNReal.ofReal_lt_top, ht_enn⟩
  exact GenBratteliDiagram.withDensity_eq_of_ae_tendsto_cylRatio hRlim_meas
    (hconv.mono fun _ h ↦ h.1) (hconv.mono fun _ h ↦ h.2.1) (hconv.mono fun _ h ↦ h.2.2)

/-- Exact measure-theoretic characterization for non-stationary Markov measures: for any
`P : MarkovMatrixSeq B.toGenBratteliDiagram` and `e : B.E`, `branchPullback (markovMeasure P) e`
and `(markovMeasure P).restrict (domEdge e)` are mutually absolutely continuous if and only if the
tail ratio product converges in `(0, ∞)` almost everywhere with respect to `m|_{D_e} + m ∘ τ_e`. -/
theorem branchPullback_equiv_iff_ae_tendsto (P : MarkovMatrixSeq B.toGenBratteliDiagram) (e : B.E) :
    (B.semibranchingFamily.branchPullback (B.toGenBratteliDiagram.markovMeasure P) e ≪
        (B.toGenBratteliDiagram.markovMeasure P).restrict (B.domEdge e) ∧
      (B.toGenBratteliDiagram.markovMeasure P).restrict (B.domEdge e) ≪
        B.semibranchingFamily.branchPullback (B.toGenBratteliDiagram.markovMeasure P) e) ↔
      ∀ᵐ x ∂((B.toGenBratteliDiagram.markovMeasure P).restrict (B.domEdge e) +
          B.semibranchingFamily.branchPullback (B.toGenBratteliDiagram.markovMeasure P) e),
        ∃ L : ℝ, 0 < L ∧ Tendsto (B.tailRatioPartialProd P x) atTop (𝓝 L) := by
  let m := B.toGenBratteliDiagram.markovMeasure P
  let μ₁ := m.restrict (B.domEdge e)
  let μ₂ := B.semibranchingFamily.branchPullback m e
  have _ : IsFiniteMeasure μ₁ := ⟨by
    rw [Measure.restrict_apply_univ, B.domEdge_eq_vertCylinder_zero]
    exact (B.toGenBratteliDiagram.markovMeasure_vertCylinder_zero P (B.r e)).trans_lt
      ENNReal.coe_lt_top⟩
  have _ : IsFiniteMeasure μ₂ := B.branchPullback_isFiniteMeasure m e <| by
    rw [B.rangeEdge_eq_cylinder]; exact B.toGenBratteliDiagram.markovMeasure_cylinder_lt_top P _
  refine ⟨fun ⟨h21, h12⟩ ↦ ?_, fun hae ↦ (B.withDensity_branchPullback_of_ae_tendsto P e hae).2⟩
  have hres1 : ∀ᵐ x ∂μ₁, ∃ L : ℝ, 0 < L ∧ Tendsto (B.tailRatioPartialProd P x) atTop (𝓝 L) := by
    filter_upwards [GenBratteliDiagram.ae_tendsto_cylRatio_of_absolutelyContinuous h21,
      Measure.rnDeriv_pos' h12, Measure.rnDeriv_lt_top μ₂ μ₁,
      ae_restrict_mem (B.measurableSet_domEdge e)] with x htx hpx hltx hxd
    let c := B.markovBranchFrontFactor P e x
    have hc : 0 < c := B.markovBranchFrontFactor_pos P e x
    refine ⟨(μ₂.rnDeriv μ₁ x).toReal / c, div_pos (ENNReal.toReal_pos hpx.ne' hltx.ne) hc, ?_⟩
    refine (((ENNReal.continuousAt_toReal hltx.ne).tendsto.comp htx).div_const c).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    dsimp only [Function.comp_apply, μ₁, m]
    rw [B.branchPullback_cylRatio_eq P e hxd hN,
      ENNReal.toReal_ofReal (mul_pos hc (B.tailRatioPartialProd_pos P x N)).le,
      mul_div_cancel_left₀ _ hc.ne']
  exact ae_add_measure_iff.2 ⟨hres1, h21.ae_le hres1⟩

/-- Explicit Radon–Nikodym derivative formula for a quasi-stationary non-stationary Markov measure:
`ρ_m(x, τ_e)` equals `markovBranchFrontFactor P e x * lim_{N→∞} tailRatioPartialProd P x N`
almost everywhere on `D_e`. -/
theorem rnRho_markovMeasure_ae_eq (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (hqs : P.IsQuasiStationary) (e : B.E) :
    B.semibranchingFamily.rnRho (B.toGenBratteliDiagram.markovMeasure P) e =ᵐ[
        (B.toGenBratteliDiagram.markovMeasure P).restrict (B.domEdge e)]
      fun x ↦ ENNReal.ofReal (B.markovBranchFrontFactor P e x *
        limUnder atTop (B.tailRatioPartialProd P x)) := by
  let m := B.toGenBratteliDiagram.markovMeasure P
  let Rlim := fun x ↦ liminf (fun N ↦ B.toGenBratteliDiagram.cylRatio
    (m.restrict (B.domEdge e)) (B.semibranchingFamily.branchPullback m e) N x) atTop
  have hRlim_meas : Measurable Rlim :=
    Measurable.liminf fun N ↦ B.toGenBratteliDiagram.measurable_cylRatio _ _ N
  have hwd_m : B.semibranchingFamily.branchPullback m e =
      m.withDensity ((B.domEdge e).indicator Rlim) := by
    rw [withDensity_indicator (B.measurableSet_domEdge e)]
    exact (B.withDensity_branchPullback_of_ae_tendsto P e (ae_of_all _ hqs)).1
  have hrn : B.semibranchingFamily.rnRho m e =ᵐ[m] (B.domEdge e).indicator Rlim := by
    rw [SemibranchingFamily.rnRho_def, hwd_m]
    exact Measure.rnDeriv_withDensity m (hRlim_meas.indicator (B.measurableSet_domEdge e))
  rw [Filter.EventuallyEq, ae_restrict_iff' (B.measurableSet_domEdge e)]
  filter_upwards [hrn] with x hx hxd
  obtain ⟨L, _, htL⟩ := hqs x
  have ht_enn : Tendsto (fun N ↦ B.toGenBratteliDiagram.cylRatio
      (m.restrict (B.domEdge e)) (B.semibranchingFamily.branchPullback m e) N x)
      atTop (𝓝 (ENNReal.ofReal (B.markovBranchFrontFactor P e x * L))) := by
    refine ((ENNReal.continuous_ofReal.tendsto _).comp
      (htL.const_mul (B.markovBranchFrontFactor P e x))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (B.branchPullback_cylRatio_eq P e hxd hN).symm
  rw [hx, indicator_of_mem hxd, htL.limUnder_eq]
  exact ht_enn.liminf_eq

/-- Every quasi-stationary Markov measure forms a saturated Cuntz–Krieger semibranching family. -/
theorem isCuntzKrieger_quasiStationary_markovMeasure (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (hqs : P.IsQuasiStationary) :
    B.semibranchingFamily.IsCuntzKrieger (B.toGenBratteliDiagram.markovMeasure P) B.edgeCKAdj := by
  rw [B.isCuntzKrieger_semibranchingFamily_iff]
  intro e
  rw [B.branchPullback_equiv_iff_ae_tendsto P e]
  exact ae_of_all _ hqs

/-- Summary theorem (part 1): stationary Perron measure gives a saturated Cuntz–Krieger
semibranching family with explicit Radon–Nikodym derivative `λ⁻¹`. -/
theorem semibranching_summary_perron (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) :
    B.semibranchingFamily.IsCuntzKrieger (B.perronMeasure t lam hlam ht) B.edgeCKAdj ∧
      ∀ e : B.E, B.semibranchingFamily.rnRho (B.perronMeasure t lam hlam ht) e =ᵐ[
        (B.perronMeasure t lam hlam ht).restrict (B.domEdge e)] fun _ ↦ (lam : ℝ≥0∞)⁻¹ :=
  ⟨B.isCuntzKrieger_perronMeasure t lam hlam ht, B.rnRho_perronMeasure_ae_eq t lam hlam ht⟩

/-- Summary theorem (part 2): stationary Markov measure of full support gives a saturated
Cuntz–Krieger semibranching family with explicit Radon–Nikodym derivative
`q_{s(e)} p_{s(e), e} / q_{s(x_0)}`. -/
theorem semibranching_summary_stationaryMarkov (P : StationaryMarkovMatrix B) :
    B.semibranchingFamily.IsCuntzKrieger (B.stationaryMarkovMeasure P) B.edgeCKAdj ∧
      ∀ e : B.E, B.semibranchingFamily.rnRho (B.stationaryMarkovMeasure P) e =ᵐ[
        (B.stationaryMarkovMeasure P).restrict (B.domEdge e)]
        fun x ↦ (((P.q (B.s e) * P.prob (B.s e) e) / P.q (B.s (x.edge 0)) : ℝ≥0) : ℝ≥0∞) :=
  ⟨B.isCuntzKrieger_stationaryMarkovMeasure P, B.rnRho_stationaryMarkovMeasure_ae_eq P⟩

/-- Summary theorem (part 3): quasi-stationary Markov measure of full support gives a saturated
Cuntz–Krieger semibranching family with explicit infinite-product Radon–Nikodym derivative. -/
theorem semibranching_summary_quasiStationary (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (hqs : P.IsQuasiStationary) :
    B.semibranchingFamily.IsCuntzKrieger (B.toGenBratteliDiagram.markovMeasure P) B.edgeCKAdj ∧
      ∀ e : B.E, B.semibranchingFamily.rnRho (B.toGenBratteliDiagram.markovMeasure P) e =ᵐ[
        (B.toGenBratteliDiagram.markovMeasure P).restrict (B.domEdge e)]
        fun x ↦ ENNReal.ofReal (B.markovBranchFrontFactor P e x *
          limUnder atTop (B.tailRatioPartialProd P x)) :=
  ⟨B.isCuntzKrieger_quasiStationary_markovMeasure P hqs, B.rnRho_markovMeasure_ae_eq P hqs⟩

end QuasiStationary

end BratteliSemibranching

end StationaryGenBratteli

/-! ### 5. Concrete Non-Atomic Probability Witnesses for All Three Classes -/

section ConcreteWitnesses

private def biasedWalkOutEquiv' (n : ℕ) (w : ℕ) :
    biasedWalkDiagram.toGenBratteliDiagram.outEdges n w ≃ Bool where
  toFun e := e.1.outTag
  invFun b := match w, b with
    | 0, false => ⟨.loopZero, rfl⟩
    | 0, true => ⟨.up 0, rfl⟩
    | m + 1, false => ⟨.down m, rfl⟩
    | m + 1, true => ⟨.up (m + 1), rfl⟩
  left_inv := fun ⟨e, he⟩ ↦ Subtype.ext <| by
    change WalkEdge.src e = w at he
    cases e with
    | up m => subst he; cases m <;> rfl
    | down _ => subst he; rfl
    | loopZero => subst he; rfl
  right_inv b := by cases w <;> cases b <;> rfl

/-- Geometric initial probability distribution `q_n = (1 / 2)^{n + 1}` on `ℕ`. -/
noncomputable def geomInitDist (n : ℕ) : ℝ≥0 := (1 / 2 : ℝ≥0) ^ (n + 1)

/-- Strict positivity of `geomInitDist`. -/
theorem geomInitDist_pos (n : ℕ) : 0 < geomInitDist n := by dsimp only [geomInitDist]; positivity

/-- `geomInitDist` sums to `1` over `ℕ`. -/
theorem tsum_geomInitDist : ∑' n : ℕ, (geomInitDist n : ℝ≥0∞) = 1 := by
  have hreal : HasSum (fun n : ℕ ↦ ((geomInitDist n : ℝ≥0) : ℝ)) ((1 : ℝ≥0) : ℝ) := by
    have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n)
        ((1 / 2 : ℝ) * (1 - 1 / 2)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2)
    have hval : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
    rw [hval, ← NNReal.coe_one] at hgeom
    exact hgeom.congr_fun fun n ↦ by dsimp only [geomInitDist]; push_cast; ring
  rw [ENNReal.tsum_coe_eq (NNReal.hasSum_coe.1 hreal), ENNReal.coe_one]

private lemma nnreal_quarter_pow_lt_half (n : ℕ) : (1 / 4 : ℝ≥0) ^ (n + 2) < (1 / 2 : ℝ≥0) := by
  rw [← NNReal.coe_lt_coe]; push_cast
  calc (1 / 4 : ℝ) ^ (n + 2) ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ < 1 / 2 := by norm_num

/-- Level-`n` transition weight `1/2 ± 1/4^{n+2}` on `biasedWalkDiagram` for the quasi-stationary
Markov witness. -/
noncomputable def biasedWalkQSProb (n w : ℕ) (e : WalkEdge) : ℝ≥0 :=
  if e.src = w then
    if e.outTag then (1 / 2 : ℝ≥0) + (1 / 4 : ℝ≥0) ^ (n + 2)
    else (1 / 2 : ℝ≥0) - (1 / 4 : ℝ≥0) ^ (n + 2)
  else 0

private lemma biasedWalkQSProb_src (n : ℕ) (e : WalkEdge) :
    biasedWalkQSProb n e.src e =
      if e.outTag then (1 / 2 : ℝ≥0) + (1 / 4 : ℝ≥0) ^ (n + 2)
      else (1 / 2 : ℝ≥0) - (1 / 4 : ℝ≥0) ^ (n + 2) := by
  dsimp only [biasedWalkQSProb]; exact ite_eq_left rfl

/-- Genuinely non-stationary, exponentially decaying perturbation of the fair random walk on
`biasedWalkDiagram`: at level `n`, the two outgoing edges from each vertex carry weights
`1/2 + 1/4^{n+2}` (`outTag = true`) and `1/2 - 1/4^{n+2}` (`outTag = false`). -/
noncomputable def biasedWalkQuasiStationarySeq :
    MarkovMatrixSeq biasedWalkDiagram.toGenBratteliDiagram where
  q := geomInitDist
  q_pos := geomInitDist_pos
  prob := biasedWalkQSProb
  prob_pos_iff n (w : ℕ) (e : WalkEdge) := by
    change (0 < biasedWalkQSProb n w e) ↔ e.src = w
    dsimp only [biasedWalkQSProb]
    split_ifs with hs ht
    · simp only [hs, iff_true]; positivity
    · simp only [hs, iff_true, tsub_pos_iff_lt]; exact nnreal_quarter_pow_lt_half n
    · simp [hs]
  tsum_prob_eq_one n (w : ℕ) := by
    have hle : (1 / 4 : ℝ≥0) ^ (n + 2) ≤ (1 / 2 : ℝ≥0) := (nnreal_quarter_pow_lt_half n).le
    change ∑' e : biasedWalkDiagram.toGenBratteliDiagram.outEdges n w, _ = 1
    rw [← Equiv.tsum_eq (biasedWalkOutEquiv' n w).symm, tsum_fintype, Fintype.sum_bool]
    have hsum : ((1 / 2 : ℝ≥0) + (1 / 4 : ℝ≥0) ^ (n + 2)) +
        ((1 / 2 : ℝ≥0) - (1 / 4 : ℝ≥0) ^ (n + 2)) = 1 := by
      apply NNReal.coe_inj.1
      rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_sub hle, NNReal.coe_one]; push_cast; ring
    let et : WalkEdge := ((biasedWalkOutEquiv' n w).symm true).1
    let ef : WalkEdge := ((biasedWalkOutEquiv' n w).symm false).1
    have h1 : biasedWalkQSProb n w et = (1 / 2 : ℝ≥0) + (1 / 4 : ℝ≥0) ^ (n + 2) := by
      have hs : et.src = w := ((biasedWalkOutEquiv' n w).symm true).2
      have ht : et.outTag = true := by dsimp [et, biasedWalkOutEquiv']; cases w <;> rfl
      rw [← hs, biasedWalkQSProb_src, ht]; rfl
    have h2 : biasedWalkQSProb n w ef = (1 / 2 : ℝ≥0) - (1 / 4 : ℝ≥0) ^ (n + 2) := by
      have hs : ef.src = w := ((biasedWalkOutEquiv' n w).symm false).2
      have ht : ef.outTag = false := by dsimp [ef, biasedWalkOutEquiv']; cases w <;> rfl
      rw [← hs, biasedWalkQSProb_src, ht]; rfl
    change (biasedWalkQSProb n w et : ℝ≥0∞) + (biasedWalkQSProb n w ef : ℝ≥0∞) = 1
    rw [h1, h2, ← ENNReal.coe_add, hsum, ENNReal.coe_one]

/-- `biasedWalkQuasiStationarySeq` is genuinely non-stationary. -/
theorem biasedWalkQuasiStationarySeq_nonStationary :
    biasedWalkQuasiStationarySeq.prob 0 (0 : ℕ) (.up 0) ≠
      biasedWalkQuasiStationarySeq.prob 1 (0 : ℕ) (.up 0) := by
  intro h
  have h0 : biasedWalkQuasiStationarySeq.prob 0 (0 : ℕ) (.up 0) =
      (1 / 2 : ℝ≥0) + (1 / 4 : ℝ≥0) ^ 2 := rfl
  have h1 : biasedWalkQuasiStationarySeq.prob 1 (0 : ℕ) (.up 0) =
      (1 / 2 : ℝ≥0) + (1 / 4 : ℝ≥0) ^ 3 := rfl
  rw [h0, h1, ← NNReal.coe_inj] at h
  push_cast at h
  norm_num at h

/-- `biasedWalkQuasiStationarySeq` is quasi-stationary on `biasedWalkDiagram`. -/
theorem isQuasiStationary_biasedWalkQuasiStationarySeq :
    biasedWalkQuasiStationarySeq.IsQuasiStationary := by
  intro x
  let a : ℕ → ℝ := fun i ↦
    ((biasedWalkQuasiStationarySeq.prob (i + 1)
        (biasedWalkDiagram.s (x.edge i)) (x.edge i) : ℝ) /
      (biasedWalkQuasiStationarySeq.prob i
        (biasedWalkDiagram.s (x.edge i)) (x.edge i) : ℝ))
  have ha_pos : ∀ i : ℕ, 0 < a i := fun i ↦
    div_pos (NNReal.coe_pos.2 (biasedWalkQuasiStationarySeq.prob_pos_of_eq (n := i + 1) rfl))
      (NNReal.coe_pos.2 (biasedWalkQuasiStationarySeq.prob_pos_of_eq (n := i) rfl))
  have ha_sub_bound : ∀ i : ℕ, ‖a i - 1‖ ≤ 8 * (1 / 4 : ℝ) ^ (i + 2) := fun i ↦ by
    let ei : WalkEdge := x.edge i
    have hpow_le : (1 / 4 : ℝ≥0) ^ (i + 2) ≤ (1 / 2 : ℝ≥0) := (nnreal_quarter_pow_lt_half i).le
    have hpow_le1 : (1 / 4 : ℝ≥0) ^ (i + 3) ≤ (1 / 2 : ℝ≥0) :=
      (nnreal_quarter_pow_lt_half (i + 1)).le
    have hpow_r : (1 / 4 : ℝ) ^ (i + 2) ≤ 1 / 16 := by
      calc (1 / 4 : ℝ) ^ (i + 2) ≤ (1 / 4 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 16 := by norm_num
    have hnum : a i - 1 =
        (if ei.outTag then -(3 / 4 : ℝ) * (1 / 4 : ℝ) ^ (i + 2)
          else (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ (i + 2)) /
        (if ei.outTag then (1 / 2 : ℝ) + (1 / 4 : ℝ) ^ (i + 2)
          else (1 / 2 : ℝ) - (1 / 4 : ℝ) ^ (i + 2)) := by
      change (biasedWalkQSProb (i + 1) ei.src ei : ℝ) / (biasedWalkQSProb i ei.src ei : ℝ) - 1 = _
      rw [biasedWalkQSProb_src, biasedWalkQSProb_src]
      cases ei.outTag
      · simp only [Bool.false_eq_true, ↓reduceIte, NNReal.coe_sub hpow_le, NNReal.coe_sub hpow_le1]
        push_cast
        have hden : (1 / 2 : ℝ) - (1 / 4 : ℝ) ^ (i + 2) ≠ 0 := by linarith
        rw [div_sub_one hden]; congr 1; ring
      · simp only [↓reduceIte, NNReal.coe_add]
        push_cast
        have hden : (1 / 2 : ℝ) + (1 / 4 : ℝ) ^ (i + 2) ≠ 0 := by positivity
        rw [div_sub_one hden]; congr 1; ring
    rw [hnum, Real.norm_eq_abs, abs_div]
    cases ei.outTag
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_nonneg (by positivity), abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (i + 2)]
    · simp only [↓reduceIte]
      have hneg : |-(3 / 4 : ℝ) * (1 / 4 : ℝ) ^ (i + 2)| =
          (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ (i + 2) := by
        rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
      rw [hneg, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (i + 2)]
  have hsum_norm : Summable (fun i : ℕ ↦ ‖a (i + 1) - 1‖) := by
    have hgeom : Summable (fun i : ℕ ↦ 8 * (1 / 4 : ℝ) ^ (i + 3)) :=
      ((summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (8 * (1 / 4 : ℝ) ^ 3)).congr fun i ↦ by ring
    exact hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ha_sub_bound (i + 1)
  have hmult : Multipliable (fun i : ℕ ↦ a (i + 1)) :=
    (multipliable_one_add_of_summable hsum_norm).congr fun i ↦ by ring
  have hne0 : (∏' i : ℕ, a (i + 1)) ≠ 0 := by
    simpa only [add_sub_cancel] using tprod_one_add_ne_zero_of_summable
      (f := fun i : ℕ ↦ a (i + 1) - 1) (fun i ↦ by linarith [ha_pos (i + 1)]) hsum_norm
  have hlim : Tendsto (fun M : ℕ ↦ ∏ k ∈ Finset.range M, a (k + 1)) atTop
      (𝓝 (∏' i : ℕ, a (i + 1))) := hmult.hasProd.tendsto_prod_nat
  have hposL : 0 < ∏' i : ℕ, a (i + 1) :=
    lt_of_le_of_ne (ge_of_tendsto' hlim fun _ ↦ Finset.prod_nonneg fun k _ ↦ (ha_pos (k + 1)).le)
      hne0.symm
  refine ⟨∏' i : ℕ, a (i + 1), hposL, (hlim.comp (tendsto_sub_atTop_nat 1)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  change (∏ k ∈ Finset.range (1 + M - 1), a (k + 1)) = _
  rw [Nat.add_sub_cancel_left, add_comm 1 M, StationaryGenBratteli.tailRatioPartialProd_def,
    StationaryGenBratteli.prod_Ico_one_succ]

/-- Concrete non-atomic probability semibranching witness (class 1 & 2): `summableWalkPerronMeasure`
on `summableWalkDiagram` is a non-atomic probability measure satisfying `IsCuntzKrieger`. -/
theorem summableWalkPerronMeasure_isCuntzKrieger :
    IsProbabilityMeasure summableWalkPerronMeasure ∧
    NullSingletonClass summableWalkPerronMeasure ∧
    summableWalkDiagram.semibranchingFamily.IsCuntzKrieger
      summableWalkPerronMeasure summableWalkDiagram.edgeCKAdj :=
  ⟨inferInstance, inferInstance, summableWalkDiagram.isCuntzKrieger_perronMeasure _ _ _ _⟩

/-- Concrete non-atomic probability semibranching witness (class 3, genuinely non-stationary):
the quasi-stationary Markov measure of `biasedWalkQuasiStationarySeq` on `biasedWalkDiagram` is
a non-atomic Borel probability measure satisfying `IsCuntzKrieger`. -/
theorem biasedWalkQuasiStationaryMeasure_isCuntzKrieger :
    IsProbabilityMeasure
      (biasedWalkDiagram.toGenBratteliDiagram.markovMeasure biasedWalkQuasiStationarySeq) ∧
    NullSingletonClass
      (biasedWalkDiagram.toGenBratteliDiagram.markovMeasure biasedWalkQuasiStationarySeq) ∧
    biasedWalkDiagram.semibranchingFamily.IsCuntzKrieger
      (biasedWalkDiagram.toGenBratteliDiagram.markovMeasure biasedWalkQuasiStationarySeq)
      biasedWalkDiagram.edgeCKAdj := by
  have hprob : biasedWalkQuasiStationarySeq.IsProbInit := tsum_geomInitDist
  refine ⟨(biasedWalkDiagram.toGenBratteliDiagram.isProbabilityMeasure_markovMeasure_iff _).2 hprob,
    ?_, biasedWalkDiagram.isCuntzKrieger_quasiStationary_markovMeasure _
      isQuasiStationary_biasedWalkQuasiStationarySeq⟩
  refine biasedWalkDiagram.toGenBratteliDiagram.nullSingletonClass_markovMeasure_of_le
    biasedWalkQuasiStationarySeq (c := ((3 / 4 : ℝ≥0) : ℝ≥0∞))
    (ENNReal.coe_lt_one_iff.2 (by norm_num)) fun n v e ↦ ?_
  rw [ENNReal.coe_le_coe]
  let v' : ℕ := v; let e' : WalkEdge := e
  change biasedWalkQSProb n v' e' ≤ 3 / 4
  dsimp only [biasedWalkQSProb]
  have hpow : (1 / 4 : ℝ≥0) ^ (n + 2) ≤ (1 / 4 : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]; push_cast
    calc (1 / 4 : ℝ) ^ (n + 2) ≤ (1 / 4 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := pow_one _
  have h34 : (1 / 2 : ℝ≥0) ≤ (3 / 4 : ℝ≥0) := by rw [← NNReal.coe_le_coe]; norm_num
  split_ifs
  · calc (1 / 2 : ℝ≥0) + (1 / 4 : ℝ≥0) ^ (n + 2) ≤ (1 / 2 : ℝ≥0) + (1 / 4 : ℝ≥0) :=
          add_le_add_right hpow _
      _ = 3 / 4 := by rw [← NNReal.coe_inj]; push_cast; norm_num
  · exact tsub_le_self.trans h34
  · exact bot_le

end ConcreteWitnesses

end Papers.arxiv_2210_14059
