module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Slodkowski, "Compact pseudoconcave
   sets", arXiv:2211.05887, https://arxiv.org/abs/2211.05887v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.ManifoldStrict

import PaperLib.Data.EReal.Lattice

/-!
# Definitions, Basic Properties, and Regularized Maximum (`arXiv:2211.05887`)

Formalizes Conventions 0.1, Definition 1.1, Proposition 1.2, Definition 1.3, Proposition 1.8, and
the characterization of the empty core from Zbigniew Slodkowski, *On compact pseudoconcave sets*
(`arXiv:2211.05887v1`).

## Main declarations

* `Papers.arxiv_2211_05887.relBoundary`: topological relative boundary `bA = closure A \ A`.
* `Papers.arxiv_2211_05887.IsSmoothPshOn`,
  `Papers.arxiv_2211_05887.IsSmoothPshOnSet`,
  `Papers.arxiv_2211_05887.IsSmoothStrictlyPshNear`,
  `Papers.arxiv_2211_05887.IsSmoothStrictlyPshOnSet`,
  `Papers.arxiv_2211_05887.pshCore`: `C^k` (`k : ℕ∞`) plurisubharmonic and strictly/strongly
  plurisubharmonic functions on open sets and neighborhoods of sets, and the core `c(K)`.
* `Papers.arxiv_2211_05887.IsLocalMaximumSet`,
  `Papers.arxiv_2211_05887.IsPseudoconcaveSet`,
  `Papers.arxiv_2211_05887.pshNucleus`: local maximum sets, pseudoconcave sets, and the nucleus
  `n(K)` (Definition 1.1).
* `Papers.arxiv_2211_05887.isPseudoconcaveSet_sUnion`,
  `Papers.arxiv_2211_05887.IsLocalMaximumSet.sdiff_of_relClosed`: closed unions and relative
  differences of local maximum sets (Proposition 1.2(a),(b)).
* `Papers.arxiv_2211_05887.IsLiouvilleSet`,
  `Papers.arxiv_2211_05887.IsMinimalPseudoconcaveSet`: Liouville sets (Definition 1.3, including
  nontriviality used in [HST20] and the paper) and minimal pseudoconcave sets.
* `Papers.arxiv_2211_05887.exists_smooth_convex_regMax`: smooth convex regularized maximum
  `M_δ` (Proposition 1.8, [HM88, 4.13-14]).
* `Papers.arxiv_2211_05887.pshCore_eq_empty_iff_exists_isSmoothStrictlyPshOnSet`: empty core
  characterization via existence of a `C^k` strictly plurisubharmonic function on a compact `K`.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff ENNReal Manifold

namespace Papers.arxiv_2211_05887

/-! ### Conventions 0.1: relative boundary, `C^k` plurisubharmonic functions, and core -/

section RelativeBoundary

variable {M : Type*} [TopologicalSpace M]

/-- The relative topological boundary `bA := closure A \ A` (Conventions 0.1). -/
def relBoundary (A : Set M) : Set M := closure A \ A

/-- Definitional unfolding of `relBoundary`. -/
theorem relBoundary_def (A : Set M) : relBoundary A = closure A \ A := by rfl

/-- Membership characterization of `relBoundary`. -/
@[simp]
theorem mem_relBoundary_iff {A : Set M} {x : M} :
    x ∈ relBoundary A ↔ x ∈ closure A ∧ x ∉ A := by
  rfl

/-- On any open set `A`, `relBoundary A` coincides with `frontier A`. -/
theorem relBoundary_eq_frontier_of_isOpen {A : Set M} (hA : IsOpen A) :
    relBoundary A = frontier A := by
  rw [relBoundary_def, frontier, hA.interior_eq]

end RelativeBoundary

section SmoothPsh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A real function `u : M → ℝ` is `C^k` (`k : ℕ∞`) **plurisubharmonic on an open set `U`** if
`U` is open, `u` is `C^k` in the underlying real manifold structure `I.restrictScalars ℝ`, and `u`
is manifold plurisubharmonic on `U` (Conventions 0.1). -/
def IsSmoothPshOn (k : ℕ∞) (u : M → ℝ) (U : Set M) : Prop :=
  IsOpen U ∧ ContMDiffOn (I.restrictScalars ℝ) 𝓘(ℝ) (k : ℕ∞ω) u U ∧
    Complex.IsManifoldPlurisubharmonicOn I (fun z ↦ (u z : EReal)) U

/-- Definitional unfolding of `IsSmoothPshOn`. -/
theorem isSmoothPshOn_def (k : ℕ∞) (u : M → ℝ) (U : Set M) :
    IsSmoothPshOn I k u U =
      (IsOpen U ∧ ContMDiffOn (I.restrictScalars ℝ) 𝓘(ℝ) (k : ℕ∞ω) u U ∧
        Complex.IsManifoldPlurisubharmonicOn I (fun z ↦ (u z : EReal)) U) := by
  rfl

/-- Equivalence characterization of `IsSmoothPshOn`. -/
theorem isSmoothPshOn_iff {k : ℕ∞} {u : M → ℝ} {U : Set M} :
    IsSmoothPshOn I k u U ↔
      IsOpen U ∧ ContMDiffOn (I.restrictScalars ℝ) 𝓘(ℝ) (k : ℕ∞ω) u U ∧
        Complex.IsManifoldPlurisubharmonicOn I (fun z ↦ (u z : EReal)) U := by
  rfl

/-- A function `u : M → ℝ` is `C^k` **plurisubharmonic on a set `K`** if it is `C^k`
plurisubharmonic on some open neighborhood `U` of `K` (Conventions 0.1). -/
def IsSmoothPshOnSet (k : ℕ∞) (K : Set M) (u : M → ℝ) : Prop :=
  ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ IsSmoothPshOn I k u U

/-- Definitional unfolding of `IsSmoothPshOnSet`. -/
theorem isSmoothPshOnSet_def (k : ℕ∞) (K : Set M) (u : M → ℝ) :
    IsSmoothPshOnSet I k K u =
      (∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ IsSmoothPshOn I k u U) := by
  rfl

/-- Equivalence characterization of `IsSmoothPshOnSet`. -/
theorem isSmoothPshOnSet_iff {k : ℕ∞} {K : Set M} {u : M → ℝ} :
    IsSmoothPshOnSet I k K u ↔
      ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ IsSmoothPshOn I k u U := by
  rfl

/-- A function `u : M → ℝ` is `C^k` **strictly plurisubharmonic near `p`** in `U` (understood in
Richberg's perturbation sense for all `k = 0, 1, ..., ∞`) if it is `C^k` plurisubharmonic on `U`
and manifold strictly plurisubharmonic near `p` in `U` (Conventions 0.1). -/
def IsSmoothStrictlyPshNear (k : ℕ∞) (u : M → ℝ) (U : Set M) (p : M) : Prop :=
  IsSmoothPshOn I k u U ∧
    Complex.IsManifoldStrictlyPlurisubharmonicNear I (fun z ↦ (u z : EReal)) U p

/-- Definitional unfolding of `IsSmoothStrictlyPshNear`. -/
theorem isSmoothStrictlyPshNear_def (k : ℕ∞) (u : M → ℝ) (U : Set M) (p : M) :
    IsSmoothStrictlyPshNear I k u U p =
      (IsSmoothPshOn I k u U ∧
        Complex.IsManifoldStrictlyPlurisubharmonicNear I (fun z ↦ (u z : EReal)) U p) := by
  rfl

/-- Equivalence characterization of `IsSmoothStrictlyPshNear`. -/
theorem isSmoothStrictlyPshNear_iff {k : ℕ∞} {u : M → ℝ} {U : Set M} {p : M} :
    IsSmoothStrictlyPshNear I k u U p ↔
      IsSmoothPshOn I k u U ∧
        Complex.IsManifoldStrictlyPlurisubharmonicNear I (fun z ↦ (u z : EReal)) U p := by
  rfl

/-- A function `u : M → ℝ` is `C^k` **strictly plurisubharmonic on a set `K`** if it extends to a
`C^k` plurisubharmonic function on an open neighborhood `U ⊇ K` that is strictly plurisubharmonic
near every point `p ∈ K` (Conventions 0.1). -/
def IsSmoothStrictlyPshOnSet (k : ℕ∞) (K : Set M) (u : M → ℝ) : Prop :=
  ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ IsSmoothPshOn I k u U ∧
    ∀ p ∈ K, Complex.IsManifoldStrictlyPlurisubharmonicNear I (fun z ↦ (u z : EReal)) U p

/-- Definitional unfolding of `IsSmoothStrictlyPshOnSet`. -/
theorem isSmoothStrictlyPshOnSet_def (k : ℕ∞) (K : Set M) (u : M → ℝ) :
    IsSmoothStrictlyPshOnSet I k K u =
      (∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ IsSmoothPshOn I k u U ∧
        ∀ p ∈ K,
          Complex.IsManifoldStrictlyPlurisubharmonicNear I (fun z ↦ (u z : EReal)) U p) := by
  rfl

/-- Equivalence characterization of `IsSmoothStrictlyPshOnSet`. -/
theorem isSmoothStrictlyPshOnSet_iff {k : ℕ∞} {K : Set M} {u : M → ℝ} :
    IsSmoothStrictlyPshOnSet I k K u ↔
      ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ IsSmoothPshOn I k u U ∧
        ∀ p ∈ K,
          Complex.IsManifoldStrictlyPlurisubharmonicNear I (fun z ↦ (u z : EReal)) U p := by
  rfl

/-- The `C^k`-**core** `c(K)` consists of all `p ∈ K` such that no `C^k` plurisubharmonic function
on an open neighborhood `U ⊇ K` is strictly plurisubharmonic near `p` (Section 0, Conventions 0.1).
-/
def pshCore (k : ℕ∞) (K : Set M) : Set M :=
  {p ∈ K | ∀ (u : M → ℝ) (U : Set M), IsOpen U → K ⊆ U → IsSmoothPshOn I k u U →
    ¬ Complex.IsManifoldStrictlyPlurisubharmonicNear I (fun z ↦ (u z : EReal)) U p}

/-- Definitional unfolding of `pshCore`. -/
theorem pshCore_def (k : ℕ∞) (K : Set M) :
    pshCore I k K =
      {p ∈ K | ∀ (u : M → ℝ) (U : Set M), IsOpen U → K ⊆ U → IsSmoothPshOn I k u U →
        ¬ Complex.IsManifoldStrictlyPlurisubharmonicNear I (fun z ↦ (u z : EReal)) U p} := by
  rfl

/-- Membership characterization of `pshCore`. -/
theorem mem_pshCore_iff {k : ℕ∞} {K : Set M} {p : M} :
    p ∈ pshCore I k K ↔ p ∈ K ∧
      ∀ (u : M → ℝ) (U : Set M), IsOpen U → K ⊆ U → IsSmoothPshOn I k u U →
        ¬ Complex.IsManifoldStrictlyPlurisubharmonicNear I (fun z ↦ (u z : EReal)) U p := by
  rfl

/-- The core of `K` is a subset of `K`. -/
theorem pshCore_subset (k : ℕ∞) (K : Set M) : pshCore I k K ⊆ K :=
  fun _ hp ↦ hp.1

theorem IsSmoothPshOn.isOpen {k : ℕ∞} {u : M → ℝ} {U : Set M}
    (hu : IsSmoothPshOn I k u U) : IsOpen U := hu.1

theorem IsSmoothPshOn.contMDiffOn {k : ℕ∞} {u : M → ℝ} {U : Set M}
    (hu : IsSmoothPshOn I k u U) : ContMDiffOn (I.restrictScalars ℝ) 𝓘(ℝ) (k : ℕ∞ω) u U :=
  hu.2.1

theorem IsSmoothPshOn.continuousOn {k : ℕ∞} {u : M → ℝ} {U : Set M}
    (hu : IsSmoothPshOn I k u U) : ContinuousOn u U :=
  (hu.contMDiffOn I).continuousOn

theorem IsSmoothPshOn.isManifoldPlurisubharmonicOn {k : ℕ∞} {u : M → ℝ} {U : Set M}
    (hu : IsSmoothPshOn I k u U) :
    Complex.IsManifoldPlurisubharmonicOn I (fun z ↦ (u z : EReal)) U := hu.2.2

theorem IsSmoothPshOn.mono {k : ℕ∞} {u : M → ℝ} {U V : Set M}
    (hu : IsSmoothPshOn I k u U) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsSmoothPshOn I k u V :=
  ⟨hV, (hu.contMDiffOn I).mono hVU, (hu.isManifoldPlurisubharmonicOn I).mono I hVU⟩

theorem IsSmoothPshOn.of_le {k k' : ℕ∞} (hle : k' ≤ k) {u : M → ℝ} {U : Set M}
    (hu : IsSmoothPshOn I k u U) : IsSmoothPshOn I k' u U :=
  ⟨hu.1, (hu.contMDiffOn I).of_le (WithTop.coe_le_coe.mpr hle),
    hu.isManifoldPlurisubharmonicOn I⟩

theorem isSmoothPshOn_const {k : ℕ∞} (c : ℝ) {U : Set M} (hU : IsOpen U) :
    IsSmoothPshOn I k (fun _ ↦ c) U :=
  ⟨hU, contMDiffOn_const, Complex.isManifoldPlurisubharmonicOn_coe_const I c U⟩

theorem IsSmoothPshOn.add {k : ℕ∞} {u v : M → ℝ} {U : Set M}
    (hu : IsSmoothPshOn I k u U) (hv : IsSmoothPshOn I k v U) :
    IsSmoothPshOn I k (fun z ↦ u z + v z) U := by
  refine ⟨hu.1, (hu.contMDiffOn I).add (hv.contMDiffOn I), ?_⟩
  have hpsh := (hu.isManifoldPlurisubharmonicOn I).add I (hv.isManifoldPlurisubharmonicOn I)
  exact hpsh.congr I fun z _ ↦ (EReal.coe_add (u z) (v z)).symm

theorem IsSmoothPshOn.const_mul {k : ℕ∞} {u : M → ℝ} {U : Set M}
    (hu : IsSmoothPshOn I k u U) {c : ℝ} (hc : 0 ≤ c) :
    IsSmoothPshOn I k (fun z ↦ c * u z) U := by
  refine ⟨hu.1, contMDiffOn_const.mul (hu.contMDiffOn I), ?_⟩
  have hpsh := (hu.isManifoldPlurisubharmonicOn I).const_mul I hc
  exact hpsh.congr I fun z _ ↦ (EReal.coe_mul c (u z)).symm

theorem isSmoothPshOn_finset_sum {ι : Type*} (s : Finset ι) {k : ℕ∞} {u : ι → M → ℝ}
    {U : Set M} (hU : IsOpen U) (hu : ∀ i ∈ s, IsSmoothPshOn I k (u i) U) :
    IsSmoothPshOn I k (fun z ↦ ∑ i ∈ s, u i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmoothPshOn_const I 0 hU
  | @insert a s ha ih =>
    have hadd := (hu a (Finset.mem_insert_self _ _)).add I
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
    have heq : (fun z ↦ u a z + ∑ i ∈ s, u i z) = fun z ↦ ∑ i ∈ insert a s, u i z := by
      ext z; rw [Finset.sum_insert ha]
    rwa [heq] at hadd

theorem IsSmoothPshOn.regMaxTwo {k : ℕ∞} {u₁ u₂ : M → ℝ} {U : Set M} {δ : ℝ} (hδ : 0 < δ)
    (hu₁ : IsSmoothPshOn I k u₁ U) (hu₂ : IsSmoothPshOn I k u₂ U) :
    IsSmoothPshOn I k (fun z ↦ Complex.regMaxTwo δ (u₁ z, u₂ z)) U := by
  have hM : ContDiff ℝ (k : ℕ∞ω) (Complex.regMaxTwo δ) :=
    (Complex.contDiff_regMaxTwo δ).of_le (WithTop.coe_le_coe.mpr le_top)
  have hpair : ContMDiffOn (I.restrictScalars ℝ) 𝓘(ℝ, ℝ × ℝ) (k : ℕ∞ω)
      (fun z ↦ (u₁ z, u₂ z)) U :=
    (hu₁.contMDiffOn I).prodMk_space (hu₂.contMDiffOn I)
  have hcomp : ContMDiffOn (I.restrictScalars ℝ) 𝓘(ℝ) (k : ℕ∞ω)
      (fun z ↦ Complex.regMaxTwo δ (u₁ z, u₂ z)) U :=
    hM.contMDiff.comp_contMDiffOn hpair
  have hpsh := (Complex.IsManifoldPlurisubharmonicOn.regMaxTwo I hδ
    (hu₁.continuousOn I) (hu₂.continuousOn I)
    (hu₁.isManifoldPlurisubharmonicOn I) (hu₂.isManifoldPlurisubharmonicOn I)).2
  exact ⟨hu₁.1, hcomp, hpsh⟩

theorem IsSmoothPshOnSet.mono {k : ℕ∞} {K L : Set M} {u : M → ℝ}
    (hu : IsSmoothPshOnSet I k L u) (hKL : K ⊆ L) : IsSmoothPshOnSet I k K u :=
  let ⟨U, hU, hLU, hsm⟩ := hu; ⟨U, hU, hKL.trans hLU, hsm⟩

theorem IsSmoothPshOnSet.add {k : ℕ∞} {K : Set M} {u v : M → ℝ}
    (hu : IsSmoothPshOnSet I k K u) (hv : IsSmoothPshOnSet I k K v) :
    IsSmoothPshOnSet I k K (fun z ↦ u z + v z) := by
  obtain ⟨U₁, hU₁, hKU₁, hu₁⟩ := hu
  obtain ⟨U₂, hU₂, hKU₂, hv₂⟩ := hv
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, subset_inter hKU₁ hKU₂, ?_⟩
  exact (hu₁.mono I (hU₁.inter hU₂) inter_subset_left).add I
    (hv₂.mono I (hU₁.inter hU₂) inter_subset_right)

theorem IsSmoothPshOnSet.const_mul {k : ℕ∞} {K : Set M} {u : M → ℝ}
    (hu : IsSmoothPshOnSet I k K u) {c : ℝ} (hc : 0 ≤ c) :
    IsSmoothPshOnSet I k K (fun z ↦ c * u z) :=
  let ⟨U, hU, hKU, hsm⟩ := hu; ⟨U, hU, hKU, hsm.const_mul I hc⟩

theorem isSmoothPshOnSet_const {k : ℕ∞} (c : ℝ) (K : Set M) :
    IsSmoothPshOnSet I k K (fun _ ↦ c) :=
  ⟨univ, isOpen_univ, subset_univ K, isSmoothPshOn_const I c isOpen_univ⟩

/-- Germ invariance of manifold strict plurisubharmonicity under shrinking open neighborhoods. -/
theorem isManifoldStrictlyPlurisubharmonicNear_iff_of_isOpen_subset
    [FiniteDimensional ℂ E] [IsManifold I ω M] [T2Space M]
    {φ : M → EReal} {W Ω : Set M} (hW : IsOpen W) (hΩ : IsOpen Ω)
    {z : M} (hz : z ∈ W) (hWΩ : W ⊆ Ω) :
    Complex.IsManifoldStrictlyPlurisubharmonicNear I φ W z ↔
      Complex.IsManifoldStrictlyPlurisubharmonicNear I φ Ω z := by
  refine ⟨fun h ↦ h.mono I hWΩ, fun h ↦ ?_⟩
  have hzΩ : z ∈ Ω := hWΩ hz
  rw [Complex.isManifoldStrictlyPlurisubharmonicNear_iff_chart I hW hz]
  rw [Complex.isManifoldStrictlyPlurisubharmonicNear_iff_chart I hΩ hzΩ] at h
  have hW_open : IsOpen ((extChartAt I z).target ∩ (extChartAt I z).symm ⁻¹' W) :=
    (continuousOn_extChartAt_symm z).isOpen_inter_preimage (isOpen_extChartAt_target z) hW
  have hz_tgt : extChartAt I z z ∈ (extChartAt I z).target ∩ (extChartAt I z).symm ⁻¹' W := by
    refine ⟨mem_extChartAt_target z, ?_⟩
    rw [Set.mem_preimage, (extChartAt I z).left_inv (mem_extChartAt_source z)]
    exact hz
  exact (Complex.isStrictlyPlurisubharmonicNear_iff_of_isOpen_subset hW_open hz_tgt
    (inter_subset_inter_right _ (preimage_mono hWΩ))).2 h

/-- A compact subset `K ⊆ M` has empty `C^k`-core if and only if there exists a `C^k` strictly
plurisubharmonic function on `K`. Moreover, when `K` is nonempty, such a function is globally
manifold strictly plurisubharmonic on an open neighborhood of `K`. -/
theorem pshCore_eq_empty_iff_exists_isSmoothStrictlyPshOnSet
    [FiniteDimensional ℂ E] [IsManifold I ω M] [T2Space M]
    {k : ℕ∞} {K : Set M} (hK : IsCompact K) :
    pshCore I k K = ∅ ↔ ∃ u : M → ℝ, IsSmoothStrictlyPshOnSet I k K u := by
  classical
  constructor
  · intro hcore
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨fun _ ↦ 0, univ, isOpen_univ, subset_univ _, isSmoothPshOn_const I 0 isOpen_univ,
        fun _ h ↦ h.elim⟩
    · have hcov : ∀ p : K, ∃ (u : M → ℝ) (U W : Set M),
          IsOpen U ∧ K ⊆ U ∧ IsSmoothPshOn I k u U ∧
          IsOpen W ∧ IsConnected W ∧ p.1 ∈ W ∧ W ⊆ U ∧
          Complex.IsManifoldStrictlyPlurisubharmonicOn I (fun z ↦ (u z : EReal)) W := fun p ↦ by
        have hp_not : p.1 ∉ pshCore I k K := by rw [hcore]; exact notMem_empty _
        simp only [mem_pshCore_iff, p.2, true_and, not_forall, not_not] at hp_not
        obtain ⟨u, U, hU_open, hKU, hu_sm, hnear⟩ := hp_not
        obtain ⟨W, hW_open, hW_conn, hpW, hWU, hW_strict⟩ :=
          (Complex.isManifoldStrictlyPlurisubharmonicNear_iff I).1 hnear
        exact ⟨u, U, W, hU_open, hKU, hu_sm, hW_open, hW_conn, hpW, hWU, hW_strict⟩
      choose u U W hU_open hKU hu_sm hW_open hW_conn hpW hWU hW_strict using hcov
      have hK_cov : K ⊆ ⋃ p : K, W p := fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hpW ⟨z, hz⟩⟩
      obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover W hW_open hK_cov
      let U₀ : Set M := ⋂ q ∈ s, U q
      have hU₀_open : IsOpen U₀ := isOpen_biInter_finset fun q _ ↦ hU_open q
      have hKU₀ : K ⊆ U₀ := subset_iInter₂ fun q _ ↦ hKU q
      let u₀ : M → ℝ := fun z ↦ ∑ q ∈ s, u q z
      have hu₀_sm : IsSmoothPshOn I k u₀ U₀ :=
        isSmoothPshOn_finset_sum I s hU₀_open fun q hq ↦
          (hu_sm q).mono I hU₀_open (biInter_subset_of_mem hq)
      refine ⟨u₀, U₀, hU₀_open, hKU₀, hu₀_sm, fun p hp ↦ ?_⟩
      obtain ⟨q₀, hq₀s, hpWq₀⟩ := mem_iUnion₂.1 (hs_cov hp)
      have hnear_q₀_Uq₀ : Complex.IsManifoldStrictlyPlurisubharmonicNear I
          (fun z ↦ (u q₀ z : EReal)) (U q₀) p :=
        (Complex.isManifoldStrictlyPlurisubharmonicNear_iff I).2
          ⟨W q₀, hW_open q₀, hW_conn q₀, hpWq₀, hWU q₀, hW_strict q₀⟩
      have hnear_q₀_U₀ : Complex.IsManifoldStrictlyPlurisubharmonicNear I
          (fun z ↦ (u q₀ z : EReal)) U₀ p :=
        (isManifoldStrictlyPlurisubharmonicNear_iff_of_isOpen_subset I hU₀_open (hU_open q₀)
          (hKU₀ hp) (biInter_subset_of_mem hq₀s)).2 hnear_q₀_Uq₀
      let rest : M → ℝ := fun z ↦ ∑ q ∈ s.erase q₀, u q z
      have hrest_sm : IsSmoothPshOn I k rest U₀ :=
        isSmoothPshOn_finset_sum I (s.erase q₀) hU₀_open fun q hq ↦
          (hu_sm q).mono I hU₀_open (biInter_subset_of_mem (Finset.mem_of_mem_erase hq))
      have hsum_strict := hnear_q₀_U₀.add_right I
        (hrest_sm.isManifoldPlurisubharmonicOn I) (EReal.coe_ne_bot _) (EReal.coe_ne_bot _)
      refine hsum_strict.congr I fun z _ ↦ ?_
      dsimp only [Pi.add_apply, rest, u₀]
      rw [← EReal.coe_add, Finset.add_sum_erase s (fun q ↦ u q z) hq₀s]
  · rintro ⟨u, U, hU_open, hKU, hu_sm, hstrict⟩
    ext p
    simp only [mem_pshCore_iff, mem_empty_iff_false, iff_false, not_and]
    intro hp
    push Not
    exact ⟨u, U, hU_open, hKU, hu_sm, hstrict p hp⟩

/-- A `C^k` strictly plurisubharmonic function on a nonempty set `K` extends to a `C^k`
plurisubharmonic function on an open neighborhood `W ⊇ K` that is globally manifold strictly
plurisubharmonic on `W`. -/
theorem exists_isManifoldStrictlyPlurisubharmonicOn_nhd_of_isSmoothStrictlyPshOnSet
    [FiniteDimensional ℂ E] [IsManifold I ω M] [T2Space M]
    {k : ℕ∞} {K : Set M} (hKne : K.Nonempty) {u : M → ℝ}
    (hu : IsSmoothStrictlyPshOnSet I k K u) :
    ∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ IsSmoothPshOn I k u W ∧
      Complex.IsManifoldStrictlyPlurisubharmonicOn I (fun z ↦ (u z : EReal)) W := by
  obtain ⟨U, hU_open, hKU, hu_sm, hnear⟩ := hu
  obtain ⟨W, hW_open, hKW, hWU, hW_strict⟩ :=
    Complex.exists_isManifoldStrictlyPlurisubharmonicOn_of_forall_near I hKne hnear
  exact ⟨W, hW_open, hKW, hu_sm.mono I hW_open hWU, hW_strict⟩

end SmoothPsh

/-! ### Definition 1.1, Proposition 1.2, Definition 1.3, Proposition 1.8 -/

section PseudoconcaveAndLiouville

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A subset `X ⊆ M` is a **local maximum set** (Definition 1.1(a)) if `X` is locally closed and
there do not exist `p ∈ X`, an open neighborhood `V` of `p`, and a `C^∞` strictly plurisubharmonic
function `v : M → ℝ` on `V` such that `v|_{V ∩ X}` attains a strict maximum at `p`. -/
def IsLocalMaximumSet (X : Set M) : Prop :=
  IsLocallyClosed X ∧ ¬ ∃ (p : M) (V : Set M) (v : M → ℝ),
    p ∈ X ∧ IsOpen V ∧ p ∈ V ∧ IsSmoothPshOn I ⊤ v V ∧
      Complex.IsManifoldStrictlyPlurisubharmonicOn I (fun z ↦ (v z : EReal)) V ∧
      ∀ x ∈ V ∩ X, x ≠ p → v x < v p

/-- Definitional unfolding of `IsLocalMaximumSet`. -/
theorem isLocalMaximumSet_def (X : Set M) :
    IsLocalMaximumSet I X =
      (IsLocallyClosed X ∧ ¬ ∃ (p : M) (V : Set M) (v : M → ℝ),
        p ∈ X ∧ IsOpen V ∧ p ∈ V ∧ IsSmoothPshOn I ⊤ v V ∧
          Complex.IsManifoldStrictlyPlurisubharmonicOn I (fun z ↦ (v z : EReal)) V ∧
          ∀ x ∈ V ∩ X, x ≠ p → v x < v p) := by
  rfl

/-- Equivalence characterization of `IsLocalMaximumSet`. -/
theorem isLocalMaximumSet_iff {X : Set M} :
    IsLocalMaximumSet I X ↔
      IsLocallyClosed X ∧ ¬ ∃ (p : M) (V : Set M) (v : M → ℝ),
        p ∈ X ∧ IsOpen V ∧ p ∈ V ∧ IsSmoothPshOn I ⊤ v V ∧
          Complex.IsManifoldStrictlyPlurisubharmonicOn I (fun z ↦ (v z : EReal)) V ∧
          ∀ x ∈ V ∩ X, x ≠ p → v x < v p := by
  rfl

/-- A subset `X ⊆ M` is **pseudoconcave** (Definition 1.1(b)) if it is closed and a local maximum
set. -/
def IsPseudoconcaveSet (X : Set M) : Prop :=
  IsClosed X ∧ IsLocalMaximumSet I X

/-- Definitional unfolding of `IsPseudoconcaveSet`. -/
theorem isPseudoconcaveSet_def (X : Set M) :
    IsPseudoconcaveSet I X = (IsClosed X ∧ IsLocalMaximumSet I X) := by
  rfl

/-- Equivalence characterization of `IsPseudoconcaveSet`. -/
theorem isPseudoconcaveSet_iff {X : Set M} :
    IsPseudoconcaveSet I X ↔ IsClosed X ∧ IsLocalMaximumSet I X := by
  rfl

theorem IsPseudoconcaveSet.isClosed {X : Set M} (hX : IsPseudoconcaveSet I X) :
    IsClosed X := hX.1

theorem IsPseudoconcaveSet.isLocalMaximumSet {X : Set M} (hX : IsPseudoconcaveSet I X) :
    IsLocalMaximumSet I X := hX.2

theorem isLocalMaximumSet_empty : IsLocalMaximumSet I (∅ : Set M) :=
  ⟨isClosed_empty.isLocallyClosed, by rintro ⟨p, _, _, hp, _⟩; exact hp⟩

theorem isPseudoconcaveSet_empty : IsPseudoconcaveSet I (∅ : Set M) :=
  ⟨isClosed_empty, isLocalMaximumSet_empty I⟩

/-- The **nucleus** `n(K)` of `K ⊆ M` (Section 0, [Sh21]) is the union of all pseudoconcave
subsets contained in `K`. -/
def pshNucleus (K : Set M) : Set M :=
  ⋃₀ {X : Set M | IsPseudoconcaveSet I X ∧ X ⊆ K}

/-- Definitional unfolding of `pshNucleus`. -/
theorem pshNucleus_def (K : Set M) :
    pshNucleus I K = ⋃₀ {X : Set M | IsPseudoconcaveSet I X ∧ X ⊆ K} := by
  rfl

/-- Membership characterization of `pshNucleus`. -/
theorem mem_pshNucleus_iff {K : Set M} {p : M} :
    p ∈ pshNucleus I K ↔ ∃ X : Set M, IsPseudoconcaveSet I X ∧ X ⊆ K ∧ p ∈ X := by
  simp only [pshNucleus_def, mem_sUnion, mem_ofPred_eq]
  exact ⟨fun ⟨X, ⟨h1, h2⟩, h3⟩ ↦ ⟨X, h1, h2, h3⟩, fun ⟨X, h1, h2, h3⟩ ↦ ⟨X, ⟨h1, h2⟩, h3⟩⟩

theorem subset_pshNucleus_of_isPseudoconcaveSet {K X : Set M}
    (hX : IsPseudoconcaveSet I X) (hXK : X ⊆ K) : X ⊆ pshNucleus I K :=
  subset_sUnion_of_mem ⟨hX, hXK⟩

theorem pshNucleus_subset (K : Set M) : pshNucleus I K ⊆ K :=
  sUnion_subset fun _ h ↦ h.2

/-- **Proposition 1.2(a).** The union of a family of local maximum subsets of `M` is
pseudoconcave, provided it is closed. -/
theorem isPseudoconcaveSet_sUnion {ℱ : Set (Set M)} (hclosed : IsClosed (⋃₀ ℱ))
    (hloc : ∀ X ∈ ℱ, IsLocalMaximumSet I X) : IsPseudoconcaveSet I (⋃₀ ℱ) := by
  refine ⟨hclosed, hclosed.isLocallyClosed, ?_⟩
  rintro ⟨p, V, v, hpU, hV_open, hpV, hv_sm, hv_strict, hmax⟩
  obtain ⟨X, hXℱ, hpX⟩ := mem_sUnion.1 hpU
  exact (hloc X hXℱ).2 ⟨p, V, v, hpX, hV_open, hpV, hv_sm, hv_strict,
    fun x hx hne ↦ hmax x ⟨hx.1, mem_sUnion.2 ⟨X, hXℱ, hx.2⟩⟩ hne⟩

/-- Indexed-union form of Proposition 1.2(a). -/
theorem isPseudoconcaveSet_iUnion {ι : Type*} {f : ι → Set M} (hclosed : IsClosed (⋃ i, f i))
    (hloc : ∀ i, IsLocalMaximumSet I (f i)) : IsPseudoconcaveSet I (⋃ i, f i) := by
  rw [← sUnion_range]
  refine isPseudoconcaveSet_sUnion I (by rwa [sUnion_range]) ?_
  rintro _ ⟨i, rfl⟩
  exact hloc i

/-- **Proposition 1.2(b).** If `Z ⊆ X ⊆ M` is relatively closed in `X` and `X` is a local maximum
set, then `X \ Z` is a local maximum set as well. -/
theorem IsLocalMaximumSet.sdiff_of_relClosed {X Z : Set M} (hX : IsLocalMaximumSet I X)
    (hZ_sub : Z ⊆ X) (hZ_closed : IsClosed ((Subtype.val : X → M) ⁻¹' Z)) :
    IsLocalMaximumSet I (X \ Z) := by
  obtain ⟨F, hF_closed, hF_eq⟩ := isClosed_induced_iff.1 hZ_closed
  have hZ_eq : Z = X ∩ F := by
    ext x
    constructor
    · intro hx
      have hxX : x ∈ X := hZ_sub hx
      exact ⟨hxX, (Set.ext_iff.1 hF_eq ⟨x, hxX⟩).2 hx⟩
    · rintro ⟨hxX, hxF⟩
      exact (Set.ext_iff.1 hF_eq ⟨x, hxX⟩).1 hxF
  have hdiff_eq : X \ Z = X ∩ Fᶜ := by
    ext x; simp [hZ_eq]
  refine ⟨hdiff_eq ▸ hX.1.inter hF_closed.isOpen_compl.isLocallyClosed, ?_⟩
  rintro ⟨p, V, v, hp_diff, hV_open, hpV, hv_sm, hv_strict, hmax⟩
  have hp_mem : p ∈ V ∩ Fᶜ := by
    refine ⟨hpV, ?_⟩
    intro hpF
    exact hp_diff.2 (hZ_eq ▸ ⟨hp_diff.1, hpF⟩)
  have hVF_open : IsOpen (V ∩ Fᶜ) := hV_open.inter hF_closed.isOpen_compl
  have hv_sm' : IsSmoothPshOn I ⊤ v (V ∩ Fᶜ) := hv_sm.mono I hVF_open inter_subset_left
  have hv_strict' : Complex.IsManifoldStrictlyPlurisubharmonicOn I
      (fun z ↦ (v z : EReal)) (V ∩ Fᶜ) :=
    hv_strict.mono I inter_subset_left ⟨p, hp_mem, EReal.coe_ne_bot _⟩
  refine hX.2 ⟨p, V ∩ Fᶜ, v, hp_diff.1, hVF_open, hp_mem, hv_sm', hv_strict', fun x hx hne ↦ ?_⟩
  refine hmax x ⟨hx.1.1, ?_⟩ hne
  rw [hdiff_eq]
  exact ⟨hx.2, hx.1.2⟩

/-- Closed-ambient special case of Proposition 1.2(b): subtracting any closed set `F` from a local
maximum set `X` yields a local maximum set `X \ F`. -/
theorem IsLocalMaximumSet.sdiff_of_isClosed {X F : Set M} (hX : IsLocalMaximumSet I X)
    (hF : IsClosed F) : IsLocalMaximumSet I (X \ F) := by
  have hsub : X ∩ F ⊆ X := inter_subset_left
  have hclosed : IsClosed ((Subtype.val : X → M) ⁻¹' (X ∩ F)) :=
    isClosed_induced_iff.2 ⟨F, hF, by ext ⟨x, _⟩; simp⟩
  have heq : X \ F = X \ (X ∩ F) := by ext x; simp
  rw [heq]
  exact hX.sdiff_of_relClosed I hsub hclosed

/-- A closed subset `X ⊆ M` is a `C^k`-**Liouville set** (Definition 1.3, [HST20]) if `X`
contains at least two points (`X.Nontrivial`) and every `C^k` plurisubharmonic function `u` on a
neighborhood of `X` that is bounded above on `X` is constant on `X`. Note: the nontriviality
condition (`X.Nontrivial`, explicitly used in Proposition 1.4(b), Theorem 2.1(b), and Example 2.3)
is omitted in the statement of Definition 1.3 in `main.tex:290-292`; see
`README.md#formalization-notes`. -/
def IsLiouvilleSet (k : ℕ∞) (X : Set M) : Prop :=
  IsClosed X ∧ X.Nontrivial ∧
    ∀ u : M → ℝ, IsSmoothPshOnSet I k X u → BddAbove (u '' X) → ∀ x ∈ X, ∀ y ∈ X, u x = u y

/-- Definitional unfolding of `IsLiouvilleSet`. -/
theorem isLiouvilleSet_def (k : ℕ∞) (X : Set M) :
    IsLiouvilleSet I k X =
      (IsClosed X ∧ X.Nontrivial ∧
        ∀ u : M → ℝ, IsSmoothPshOnSet I k X u → BddAbove (u '' X) →
          ∀ x ∈ X, ∀ y ∈ X, u x = u y) := by
  rfl

/-- Equivalence characterization of `IsLiouvilleSet`. -/
theorem isLiouvilleSet_iff {k : ℕ∞} {X : Set M} :
    IsLiouvilleSet I k X ↔
      IsClosed X ∧ X.Nontrivial ∧
        ∀ u : M → ℝ, IsSmoothPshOnSet I k X u → BddAbove (u '' X) →
          ∀ x ∈ X, ∀ y ∈ X, u x = u y := by
  rfl

theorem IsLiouvilleSet.isClosed {k : ℕ∞} {X : Set M} (hX : IsLiouvilleSet I k X) :
    IsClosed X := hX.1

theorem IsLiouvilleSet.nontrivial {k : ℕ∞} {X : Set M} (hX : IsLiouvilleSet I k X) :
    X.Nontrivial := hX.2.1

theorem IsLiouvilleSet.nonempty {k : ℕ∞} {X : Set M} (hX : IsLiouvilleSet I k X) :
    X.Nonempty := hX.2.1.nonempty

theorem IsLiouvilleSet.eq_on {k : ℕ∞} {X : Set M} (hX : IsLiouvilleSet I k X)
    {u : M → ℝ} (hu : IsSmoothPshOnSet I k X u) (hbdd : BddAbove (u '' X)) :
    ∀ x ∈ X, ∀ y ∈ X, u x = u y := hX.2.2 u hu hbdd

/-- A nonempty pseudoconcave set `Z ⊆ M` is **minimal** if it contains no nonempty proper
pseudoconcave subset (Section 1). -/
def IsMinimalPseudoconcaveSet (Z : Set M) : Prop :=
  Z.Nonempty ∧ IsPseudoconcaveSet I Z ∧
    ∀ W : Set M, W.Nonempty → IsPseudoconcaveSet I W → W ⊆ Z → W = Z

/-- Definitional unfolding of `IsMinimalPseudoconcaveSet`. -/
theorem isMinimalPseudoconcaveSet_def (Z : Set M) :
    IsMinimalPseudoconcaveSet I Z =
      (Z.Nonempty ∧ IsPseudoconcaveSet I Z ∧
        ∀ W : Set M, W.Nonempty → IsPseudoconcaveSet I W → W ⊆ Z → W = Z) := by
  rfl

/-- Equivalence characterization of `IsMinimalPseudoconcaveSet`. -/
theorem isMinimalPseudoconcaveSet_iff {Z : Set M} :
    IsMinimalPseudoconcaveSet I Z ↔
      Z.Nonempty ∧ IsPseudoconcaveSet I Z ∧
        ∀ W : Set M, W.Nonempty → IsPseudoconcaveSet I W → W ⊆ Z → W = Z := by
  rfl

end PseudoconcaveAndLiouville

/-! ### Proposition 1.8: Smooth convex regularized maximum function (`[HM88, 4.13-14]`) -/

section RegularizedMax

/-- **Proposition 1.8 ([HM88, 4.13-14]).** For every `δ > 0`, there exists a smooth (`C^∞`) convex
function `M_δ : ℝ × ℝ → ℝ` with both partial derivatives nonnegative and satisfying
`M_δ(t, s) = max t s` whenever `|t - s| ≥ δ`. -/
theorem exists_smooth_convex_regMax {δ : ℝ} (hδ : 0 < δ) :
    ∃ Mδ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Mδ ∧ ConvexOn ℝ Set.univ Mδ ∧
      (∀ t s, 0 ≤ deriv (fun x ↦ Mδ (x, s)) t) ∧
      (∀ t s, 0 ≤ deriv (fun y ↦ Mδ (t, y)) s) ∧
      ∀ t s, δ ≤ |t - s| → Mδ (t, s) = max t s :=
  ⟨Complex.regMaxTwo δ, Complex.contDiff_regMaxTwo δ, Complex.convexOn_regMaxTwo hδ,
    Complex.deriv_regMaxTwo_fst_nonneg δ, Complex.deriv_regMaxTwo_snd_nonneg δ,
    fun _ _ h ↦ Complex.regMaxTwo_eq_max_of_abs_sub_ge hδ h⟩

end RegularizedMax

end Papers.arxiv_2211_05887
