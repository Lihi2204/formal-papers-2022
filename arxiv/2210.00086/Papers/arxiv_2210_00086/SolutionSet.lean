module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Mandel, Alexander Ushakov, "The
   Diophantine problem for systems of algebraic equations with exponents", arXiv:2210.00086,
   https://arxiv.org/abs/2210.00086, DOI: https://doi.org/10.1016/j.jalgebra.2023.08.025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00086.GeneralSystems
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs

/-!
# Semilinear Structure of the Solution Set (`arXiv:2210.00086`, §6)

This module formalizes Section 6 (`\label{se:semenov-solution-set}`, `main.tex:1185–1239`) of
Mandel–Ushakov (`arXiv:2210.00086v2`), characterizing the full integer solution set
`solutionSet E = {x : Fin k → ℤ | E.IsSolution x}` of any system of algebraic equations with
exponents:

## Main declarations

- `Papers.arxiv_2210_00086.solutionSet`: integer solution set `{x : Fin k → ℤ | E.IsSolution x}`.
- `Papers.arxiv_2210_00086.clusterPeriodVec`, `Papers.arxiv_2210_00086.clusterPeriodSubgroup`,
  `Papers.arxiv_2210_00086.clusterCoset`: period generators `N_E • Δ_J`, the additive period
  subgroup `≤ ℤ^k`, and the coset `S_{x, 𝒥}` (`main.tex:1200–1206`).
- `Papers.arxiv_2210_00086.clusterCoset_eq_vadd_subgroup` and
  `Papers.arxiv_2210_00086.isLinearSet_clusterCoset`: each `S_{x, 𝒥}` is both a subgroup coset in
  `Fin k → ℤ` and a Presburger linear set (`_root_.IsLinearSet`).
- `Papers.arxiv_2210_00086.boundedClusterPairs` and
  `Papers.arxiv_2210_00086.finite_boundedClusterPairs`: the finite index set `𝒯(E)` of bounded
  solution-cluster pairs (`main.tex:1206–1214`).
- `Papers.arxiv_2210_00086.solutionSet_eq_biUnion_clusterCoset`: completeness decomposition
  `S(E) = ⋃_{(x, 𝒥) ∈ 𝒯(E)} S_{x, 𝒥}` (`\label{pr:completeness}`).
- `Papers.arxiv_2210_00086.IsSubgroupCosetSemilinear`: finite union of additive subgroup cosets
  (`main.tex:1188–1194`).
- `Papers.arxiv_2210_00086.isSemilinearSet_solutionSet_of_isSplitROU`,
  `Papers.arxiv_2210_00086.dehomogHom`, `Papers.arxiv_2210_00086.dehomogHom_image_clusterCoset`,
  `Papers.arxiv_2210_00086.isSemilinearSet_solutionSet`, and
  `Papers.arxiv_2210_00086.isSubgroupCosetSemilinear_solutionSet`: semilinearity of `S(E)` (in
  both Mathlib's `_root_.IsSemilinearSet` sense and the subgroup-coset sense of `main.tex:1188`)
  for homogeneous split systems as well as arbitrary non-homogeneous mixed-base systems.

## Source correspondence

- `main.tex:1188–1214`: `IsSubgroupCosetSemilinear`, `clusterCoset`, `boundedClusterPairs`,
  `finite_boundedClusterPairs`.
- `\label{pr:completeness}` (`main.tex:1217–1230`): `solutionSet_eq_biUnion_clusterCoset`.
- Unlabelled corollary (`main.tex:1232–1234`) & non-homogeneous extension (`main.tex:1238`):
  `isSemilinearSet_solutionSet_of_isSplitROU`, `dehomogHom_image_clusterCoset`,
  `isSemilinearSet_solutionSet`, `isSubgroupCosetSemilinear_solutionSet`.

## Formalization notes

None in Section 6 (`rouOrderLcm E t` matches the piecewise definition `N_E` in
`main.tex:1196–1199`).
-/

public section

namespace Papers.arxiv_2210_00086

open scoped Pointwise

/-! ### Section 6.1: Subgroup-Coset Semilinearity and Period Subgroups -/

/-- A subset `S` of an additive commutative group `M` is subgroup-coset semilinear
(`main.tex:1188–1194`) if `S = ⋃ i : Fin n, δ i +ᵥ (A i : Set M)` for finitely many shifts `δ i`
and additive subgroups `A i : AddSubgroup M`. -/
def IsSubgroupCosetSemilinear {M : Type*} [AddCommGroup M] (S : Set M) : Prop :=
  ∃ (n : ℕ) (δ : Fin n → M) (A : Fin n → AddSubgroup M),
    S = ⋃ i : Fin n, δ i +ᵥ (A i : Set M)

/-- Equivalence characterization of `IsSubgroupCosetSemilinear`. -/
theorem isSubgroupCosetSemilinear_iff {M : Type*} [AddCommGroup M] (S : Set M) :
    IsSubgroupCosetSemilinear S ↔
      ∃ (n : ℕ) (δ : Fin n → M) (A : Fin n → AddSubgroup M),
        S = ⋃ i : Fin n, δ i +ᵥ (A i : Set M) :=
  Iff.rfl

private lemma addSubgroup_closure_coe_eq_mclosure {M : Type*} [AddCommGroup M] (U : Set M) :
    (AddSubgroup.closure U : Set M) = (AddSubmonoid.closure (U ∪ -U) : Set M) := by
  apply Set.Subset.antisymm
  · intro z hz
    change z ∈ AddSubgroup.closure U at hz
    change z ∈ AddSubmonoid.closure (U ∪ -U)
    refine AddSubgroup.closure_induction
      (fun u hu ↦ AddSubmonoid.subset_closure (Or.inl hu))
      (zero_mem _)
      (fun a b _ _ ha hb ↦ add_mem ha hb)
      (fun a _ ha ↦ ?_) hz
    refine AddSubmonoid.closure_induction
      (fun v hv ↦ ?_)
      (by rw [neg_zero]; exact zero_mem _)
      (fun x y _ _ hx hy ↦ by rw [neg_add]; exact add_mem hx hy) ha
    rcases hv with hvU | hvNeg
    · exact AddSubmonoid.subset_closure (Or.inr (Set.neg_mem_neg.mpr hvU))
    · exact AddSubmonoid.subset_closure (Or.inl (Set.neg_mem_neg.mp (by simpa using hvNeg)))
  · intro z hz
    change z ∈ AddSubmonoid.closure (U ∪ -U) at hz
    change z ∈ AddSubgroup.closure U
    refine AddSubmonoid.closure_induction
      (fun v hv ↦ ?_)
      (zero_mem _)
      (fun a b _ _ ha hb ↦ add_mem ha hb) hz
    rcases hv with hvU | hvNeg
    · exact AddSubgroup.subset_closure hvU
    · rw [← neg_neg v]
      exact neg_mem (AddSubgroup.subset_closure (Set.mem_neg.mp hvNeg))

private lemma isLinearSet_vadd_addSubgroup_closure {M : Type*} [AddCommGroup M] (a : M)
    {U : Set M} (hU : U.Finite) :
    _root_.IsLinearSet (a +ᵥ (AddSubgroup.closure U : Set M)) := by
  refine ⟨a, U ∪ -U, hU.union hU.neg, ?_⟩
  rw [addSubgroup_closure_coe_eq_mclosure]

/-- Full integer solution set `S(E) = {x : Fin k → ℤ | E.IsSolution x}` of `E : ExpSystem s k`. -/
@[expose] def solutionSet {s k : ℕ} (E : ExpSystem s k) : Set (Fin k → ℤ) :=
  {x | E.IsSolution x}

theorem mem_solutionSet_iff {s k : ℕ} (E : ExpSystem s k) (x : Fin k → ℤ) :
    x ∈ solutionSet E ↔ E.IsSolution x :=
  Iff.rfl

/-- Period vector `N_E • Δ_J ∈ ℤ^k` associated with a cluster `J : Finset (Fin k)`
(`main.tex:1200`). -/
@[expose] noncomputable def clusterPeriodVec {s k : ℕ} (E : ExpSystem s k) (t : ℕ)
    (J : Finset (Fin k)) : Fin k → ℤ :=
  fun j ↦ (rouOrderLcm E t : ℤ) * blockDelta J j

/-- Additive period subgroup of `Fin k → ℤ` generated by `{N_E • Δ_J | J ∈ 𝒥}`. -/
noncomputable def clusterPeriodSubgroup {s k : ℕ} (E : ExpSystem s k) (t : ℕ)
    (𝒥 : Finset (Finset (Fin k))) : AddSubgroup (Fin k → ℤ) := by
  classical
  exact AddSubgroup.closure ((𝒥.image (clusterPeriodVec E t) : Finset (Fin k → ℤ)) :
    Set (Fin k → ℤ))

/-- Shift coset `S_{x, 𝒥} = {x + ∑_{J ∈ 𝒥} N_E β_J Δ_J | β : Finset (Fin k) → ℤ} ⊆ ℤ^k`
(`main.tex:1202–1205`). -/
@[expose] noncomputable def clusterCoset {s k : ℕ} (E : ExpSystem s k) (t : ℕ) (x : Fin k → ℤ)
    (𝒥 : Finset (Finset (Fin k))) : Set (Fin k → ℤ) :=
  {y | ∃ β : Finset (Fin k) → ℤ,
    y = fun j ↦ x j + ∑ J ∈ 𝒥, ((rouOrderLcm E t : ℤ) * β J) * blockDelta J j}

/-- `clusterCoset E t x 𝒥` is the coset `x +ᵥ clusterPeriodSubgroup E t 𝒥` in `Fin k → ℤ`
(`main.tex:1206`). -/
theorem clusterCoset_eq_vadd_subgroup {s k : ℕ} (E : ExpSystem s k) (t : ℕ) (x : Fin k → ℤ)
    (𝒥 : Finset (Finset (Fin k))) :
    clusterCoset E t x 𝒥 = x +ᵥ (clusterPeriodSubgroup E t 𝒥 : Set (Fin k → ℤ)) := by
  classical
  have hsum_eq : ∀ β : Finset (Fin k) → ℤ,
      (fun j ↦ ∑ J ∈ 𝒥, ((rouOrderLcm E t : ℤ) * β J) * blockDelta J j) =
        ∑ J ∈ 𝒥, β J • clusterPeriodVec E t J := fun β ↦ by
    ext j
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun J _ ↦ by
      rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
      dsimp only [clusterPeriodVec]
      ring
  ext y
  constructor
  · rintro ⟨β, rfl⟩
    refine ⟨∑ J ∈ 𝒥, β J • clusterPeriodVec E t J, ?_, ?_⟩
    · change (∑ J ∈ 𝒥, β J • clusterPeriodVec E t J) ∈ clusterPeriodSubgroup E t 𝒥
      rw [clusterPeriodSubgroup]
      refine sum_mem fun J hJ ↦ zsmul_mem (AddSubgroup.subset_closure ?_) (β J)
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hJ)
    · ext j
      have h := congrFun (hsum_eq β) j
      simp only [vadd_eq_add, Pi.add_apply]
      linarith
  · rintro ⟨w, hw, rfl⟩
    change w ∈ clusterPeriodSubgroup E t 𝒥 at hw
    rw [clusterPeriodSubgroup] at hw
    have hw_span : ∃ β : Finset (Fin k) → ℤ, w = ∑ J ∈ 𝒥, β J • clusterPeriodVec E t J := by
      refine AddSubgroup.closure_induction
        (fun v hv ↦ ?_)
        ⟨0, by simp⟩
        (fun a b _ _ ⟨β₁, h₁⟩ ⟨β₂, h₂⟩ ↦
          ⟨fun J ↦ β₁ J + β₂ J, by rw [h₁, h₂]; simp [add_smul, Finset.sum_add_distrib]⟩)
        (fun a _ ⟨β, h⟩ ↦
          ⟨fun J ↦ -β J, by rw [h]; simp [neg_smul, Finset.sum_neg_distrib]⟩) hw
      obtain ⟨J₀, hJ₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      refine ⟨fun J ↦ if J = J₀ then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single J₀
        (fun J _ hne ↦ by simp [hne])
        (fun hm ↦ absurd hJ₀ hm)]
      simp
    obtain ⟨β, rfl⟩ := hw_span
    refine ⟨β, ?_⟩
    ext j
    have h := congrFun (hsum_eq β) j
    simp only [vadd_eq_add, Pi.add_apply]
    linarith

/-- Every `clusterCoset E t x 𝒥` is a linear set in `Fin k → ℤ` in Mathlib's Presburger sense. -/
theorem isLinearSet_clusterCoset {s k : ℕ} (E : ExpSystem s k) (t : ℕ) (x : Fin k → ℤ)
    (𝒥 : Finset (Finset (Fin k))) :
    _root_.IsLinearSet (clusterCoset E t x 𝒥) := by
  classical
  rw [clusterCoset_eq_vadd_subgroup, clusterPeriodSubgroup]
  exact isLinearSet_vadd_addSubgroup_closure x (Finset.finite_toSet _)

/-! ### Section 6.2: Completeness (`Proposition 6.1`) and Semilinearity for Split Systems -/

/-- Bounded solution-cluster index set `𝒯(E)` (`main.tex:1206–1214`), consisting of all pairs
`(x, 𝒥)` where `x` solves `E`, `𝒥` is a cluster structure for `x` with respect to
`E.nonROUSubsystem t`, and `0 ≤ x j < rouOrderLcm E t + maxSpanSys (E.nonROUSubsystem t)` for all
`j : Fin k`. -/
def boundedClusterPairs {s k : ℕ} (E : ExpSystem s k) (t : ℕ) :
    Set ((Fin k → ℤ) × Finset (Finset (Fin k))) :=
  {p | E.IsSolution p.1 ∧ (E.nonROUSubsystem t).IsClusterStructure p.1 p.2 ∧
    ∀ j : Fin k, 0 ≤ p.1 j ∧
      p.1 j < (rouOrderLcm E t : ℤ) + (maxSpanSys (E.nonROUSubsystem t) : ℤ)}

/-- `boundedClusterPairs E t` (`𝒯(E)`) is finite (`main.tex:1214`). -/
theorem finite_boundedClusterPairs {s k : ℕ} (E : ExpSystem s k) (t : ℕ) :
    (boundedClusterPairs E t).Finite := by
  let B : ℤ := (rouOrderLcm E t : ℤ) + (maxSpanSys (E.nonROUSubsystem t) : ℤ)
  let box : Set (Fin k → ℤ) := {f | ∀ j : Fin k, f j ∈ Set.Ico (0 : ℤ) B}
  have hbox : box.Finite := Set.Finite.pi' fun _ ↦ Set.finite_Ico 0 B
  have hall : (box ×ˢ (Set.univ : Set (Finset (Finset (Fin k))))).Finite :=
    hbox.prod Set.finite_univ
  exact hall.subset fun p hp ↦ ⟨fun j ↦ hp.2.2 j, trivial⟩

/-- Completeness of the bounded cluster-coset decomposition (`\label{pr:completeness}`,
`main.tex:1217–1230`): for every homogeneous system `E` satisfying `E.IsSplitROU t`, the full
solution set `solutionSet E` equals `⋃ p ∈ boundedClusterPairs E t, clusterCoset E t p.1 p.2`. -/
theorem solutionSet_eq_biUnion_clusterCoset {s k t : ℕ} {E : ExpSystem s k}
    (hHom : E.IsHomogeneous) (hSplit : E.IsSplitROU t) :
    solutionSet E = ⋃ p ∈ boundedClusterPairs E t, clusterCoset E t p.1 p.2 := by
  apply Set.Subset.antisymm
  · intro y hy
    rw [mem_solutionSet_iff] at hy
    have hsub_hom : (E.nonROUSubsystem t).IsHomogeneous := fun r ↦
      hHom ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right t s)⟩
    have hsub_sol : (E.nonROUSubsystem t).IsSolution y := fun r ↦
      hy ⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right t s)⟩
    obtain ⟨𝒥, h𝒥⟩ := exists_isClusterStructure_of_isSolution hsub_hom hsub_sol
    obtain ⟨β, hx_sol, hx_cl, hx_bd⟩ :=
      exists_bounded_solution_of_isSplitROU_with_cluster hHom hSplit hy h𝒥
    set x : Fin k → ℤ := fun j ↦ y j + ∑ J ∈ 𝒥, ((rouOrderLcm E t : ℤ) * β J) * blockDelta J j
    refine Set.mem_biUnion (x := (x, 𝒥)) ⟨hx_sol, hx_cl, hx_bd⟩ ⟨fun J ↦ -β J, ?_⟩
    ext j
    dsimp only [x]
    have hneg : ∑ J ∈ 𝒥, ((rouOrderLcm E t : ℤ) * -β J) * blockDelta J j =
        -(∑ J ∈ 𝒥, ((rouOrderLcm E t : ℤ) * β J) * blockDelta J j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J _ ↦ by ring
    rw [hneg, add_neg_cancel_right]
  · intro y hy
    simp only [Set.mem_iUnion, exists_prop] at hy
    obtain ⟨p, hp, β, rfl⟩ := hy
    exact (isSolution_add_rouOrderLcm_mul_clusterDelta hHom hp.1 hp.2.1 β).1

/-- Semilinearity of the solution set of a homogeneous split system (`main.tex:1232–1234`). -/
theorem isSemilinearSet_solutionSet_of_isSplitROU {s k t : ℕ} {E : ExpSystem s k}
    (hHom : E.IsHomogeneous) (hSplit : E.IsSplitROU t) :
    _root_.IsSemilinearSet (solutionSet E) := by
  rw [solutionSet_eq_biUnion_clusterCoset hHom hSplit]
  exact IsSemilinearSet.biUnion (finite_boundedClusterPairs E t) fun p _ ↦
    (isLinearSet_clusterCoset E t p.1 p.2).isSemilinearSet

/-! ### Section 6.3: Non-Homogeneous and General Mixed-Base Systems (`main.tex:1238`) -/

/-- Additive group homomorphism `(Fin (k + 1) → ℤ) →+ (Fin k → ℤ)` mapping a homogeneous solution
`(x_0, x_1, …, x_k)` of `E.homogenize` to `(x_1 - x_0, …, x_k - x_0)` (`eq:semenov6 → eq:semenov5`).
-/
@[expose] def dehomogHom (k : ℕ) : (Fin (k + 1) → ℤ) →+ (Fin k → ℤ) where
  toFun y j := y j.succ - y 0
  map_zero' := by ext; simp
  map_add' y₁ y₂ := by ext j; simp only [Pi.add_apply]; ring

@[simp]
theorem dehomogHom_apply {k : ℕ} (y : Fin (k + 1) → ℤ) (j : Fin k) :
    dehomogHom k y j = y j.succ - y 0 :=
  rfl

/-- `solutionSet E` is the image of `solutionSet E.homogenize` under `dehomogHom k`. -/
theorem solutionSet_eq_image_dehomogHom {s k : ℕ} (E : ExpSystem s k) :
    solutionSet E = dehomogHom k '' solutionSet E.homogenize := by
  ext x
  constructor
  · intro hx
    refine ⟨Fin.cons 0 x, ?_, ?_⟩
    · intro i
      rw [Fin.sum_univ_succ]
      simp only [ExpSystem.homogenize_lhsCoeff_zero, ExpSystem.homogenize_lhsCoeff_succ,
        ExpSystem.rhsCoeff_eq_zero_of_isHomogeneous E.homogenize_isHomogeneous i,
        Fin.cons_zero, Fin.cons_succ, zpow_zero, mul_one]
      have hbase : E.homogenize.base i = E.base i := rfl
      simp only [hbase, hx i, neg_add_cancel]
    · ext j; simp
  · rintro ⟨y, hy, rfl⟩
    exact dehomogenize_isSolution hy

/-- Explicit pinned-`J_0` coset identity (`main.tex:1238`): for any cluster structure `𝒥` of
`y : Fin (k + 1) → ℤ` (covering `Fin (k + 1)` pairwise disjointly), projecting
`clusterCoset E t y 𝒥` under `dehomogHom k` yields the coset around `dehomogHom k y` obtained by
shifting *only* the clusters `J ∈ 𝒥` with `0 ∉ J` (keeping the cluster `J_0` containing `0`
unshifted). -/
theorem dehomogHom_image_clusterCoset {s k : ℕ} (E : ExpSystem s (k + 1)) (t : ℕ)
    (y : Fin (k + 1) → ℤ) {𝒥 : Finset (Finset (Fin (k + 1)))}
    (hdisj : (𝒥 : Set (Finset (Fin (k + 1)))).PairwiseDisjoint id)
    (huni : 𝒥.biUnion id = Finset.univ) :
    dehomogHom k '' clusterCoset E t y 𝒥 =
      {x : Fin k → ℤ | ∃ γ : Finset (Fin (k + 1)) → ℤ,
        x = fun j ↦ (y j.succ - y 0) +
          ∑ J ∈ 𝒥.filter (fun J ↦ (0 : Fin (k + 1)) ∉ J),
            ((rouOrderLcm E t : ℤ) * γ J) * blockDelta J j.succ} := by
  classical
  obtain ⟨J₀, hJ₀, h0J₀⟩ := Finset.mem_biUnion.mp (huni.symm ▸ Finset.mem_univ (0 : Fin (k + 1)))
  change (0 : Fin (k + 1)) ∈ J₀ at h0J₀
  have hsum_at : ∀ (β : Finset (Fin (k + 1)) → ℤ) (m : Fin (k + 1))
      (Jm : Finset (Fin (k + 1))), Jm ∈ 𝒥 → m ∈ Jm →
      ∑ J ∈ 𝒥, ((rouOrderLcm E t : ℤ) * β J) * blockDelta J m =
        (rouOrderLcm E t : ℤ) * β Jm := fun β m Jm hJm hm ↦ by
    rw [Finset.sum_eq_single Jm
      (fun J hJ hne ↦ by
        have hnm : m ∉ J := Finset.disjoint_right.mp (hdisj hJ hJm hne) hm
        rw [blockDelta_def]; simp only [hnm, ↓reduceIte, mul_zero])
      (fun habs ↦ absurd hJm habs), blockDelta_def]
    simp only [hm, ↓reduceIte, mul_one]
  apply Set.Subset.antisymm
  · rintro _ ⟨y', ⟨β, rfl⟩, rfl⟩
    refine ⟨fun J ↦ β J - β J₀, ?_⟩
    ext j
    rw [dehomogHom_apply]
    dsimp only
    obtain ⟨Jj, hJj, hjJj⟩ := Finset.mem_biUnion.mp (huni.symm ▸ Finset.mem_univ j.succ)
    change j.succ ∈ Jj at hjJj
    rw [hsum_at β j.succ Jj hJj hjJj, hsum_at β 0 J₀ hJ₀ h0J₀]
    by_cases h0Jj : (0 : Fin (k + 1)) ∈ Jj
    · have hJeq : Jj = J₀ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hJj hJ₀ hne) h0Jj h0J₀
      subst hJeq
      have hzero : ∑ J ∈ 𝒥.filter (fun J ↦ (0 : Fin (k + 1)) ∉ J),
          ((rouOrderLcm E t : ℤ) * (β J - β Jj)) * blockDelta J j.succ = 0 := by
        refine Finset.sum_eq_zero fun J hJ ↦ ?_
        have hJ_in : J ∈ 𝒥 := (Finset.mem_filter.mp hJ).1
        have h0nJ : (0 : Fin (k + 1)) ∉ J := (Finset.mem_filter.mp hJ).2
        have hne : J ≠ Jj := fun heq ↦ h0nJ (heq ▸ h0J₀)
        have hnj : j.succ ∉ J := Finset.disjoint_right.mp (hdisj hJ_in hJj hne) hjJj
        rw [blockDelta_def]; simp only [hnj, ↓reduceIte, mul_zero]
      rw [hzero]; ring
    · have hmemF : Jj ∈ 𝒥.filter (fun J ↦ (0 : Fin (k + 1)) ∉ J) :=
        Finset.mem_filter.mpr ⟨hJj, h0Jj⟩
      have hsingle : ∑ J ∈ 𝒥.filter (fun J ↦ (0 : Fin (k + 1)) ∉ J),
          ((rouOrderLcm E t : ℤ) * (β J - β J₀)) * blockDelta J j.succ =
          (rouOrderLcm E t : ℤ) * (β Jj - β J₀) := by
        rw [Finset.sum_eq_single Jj
          (fun J hJ hne ↦ by
            have hnj : j.succ ∉ J :=
              Finset.disjoint_right.mp (hdisj (Finset.mem_filter.mp hJ).1 hJj hne) hjJj
            rw [blockDelta_def]; simp only [hnj, ↓reduceIte, mul_zero])
          (fun habs ↦ absurd hmemF habs), blockDelta_def]
        simp only [hjJj, ↓reduceIte, mul_one]
      rw [hsingle]; ring
  · rintro _ ⟨γ, rfl⟩
    let β : Finset (Fin (k + 1)) → ℤ := fun J ↦ if (0 : Fin (k + 1)) ∈ J then 0 else γ J
    refine ⟨fun m ↦ y m + ∑ J ∈ 𝒥, ((rouOrderLcm E t : ℤ) * β J) * blockDelta J m, ⟨β, rfl⟩, ?_⟩
    ext j
    rw [dehomogHom_apply]
    obtain ⟨Jj, hJj, hjJj⟩ := Finset.mem_biUnion.mp (huni.symm ▸ Finset.mem_univ j.succ)
    change j.succ ∈ Jj at hjJj
    rw [hsum_at β j.succ Jj hJj hjJj, hsum_at β 0 J₀ hJ₀ h0J₀]
    have hβ0 : β J₀ = 0 := by dsimp only [β]; simp [h0J₀]
    rw [hβ0, mul_zero]
    by_cases h0Jj : (0 : Fin (k + 1)) ∈ Jj
    · have hβj : β Jj = 0 := by dsimp only [β]; simp [h0Jj]
      have hzero : ∑ J ∈ 𝒥.filter (fun J ↦ (0 : Fin (k + 1)) ∉ J),
          ((rouOrderLcm E t : ℤ) * γ J) * blockDelta J j.succ = 0 := by
        refine Finset.sum_eq_zero fun J hJ ↦ ?_
        have hJ_in : J ∈ 𝒥 := (Finset.mem_filter.mp hJ).1
        have hne : J ≠ Jj := fun heq ↦ (Finset.mem_filter.mp hJ).2 (heq ▸ h0Jj)
        have hnj : j.succ ∉ J := Finset.disjoint_right.mp (hdisj hJ_in hJj hne) hjJj
        rw [blockDelta_def]; simp only [hnj, ↓reduceIte, mul_zero]
      rw [hβj, mul_zero, hzero]; ring
    · have hβj : β Jj = γ Jj := by dsimp only [β]; simp [h0Jj]
      have hmemF : Jj ∈ 𝒥.filter (fun J ↦ (0 : Fin (k + 1)) ∉ J) :=
        Finset.mem_filter.mpr ⟨hJj, h0Jj⟩
      have hsingle : ∑ J ∈ 𝒥.filter (fun J ↦ (0 : Fin (k + 1)) ∉ J),
          ((rouOrderLcm E t : ℤ) * γ J) * blockDelta J j.succ =
          (rouOrderLcm E t : ℤ) * γ Jj := by
        rw [Finset.sum_eq_single Jj
          (fun J hJ hne ↦ by
            have hnj : j.succ ∉ J :=
              Finset.disjoint_right.mp (hdisj (Finset.mem_filter.mp hJ).1 hJj hne) hjJj
            rw [blockDelta_def]; simp only [hnj, ↓reduceIte, mul_zero])
          (fun habs ↦ absurd hmemF habs), blockDelta_def]
        simp only [hjJj, ↓reduceIte, mul_one]
      rw [hβj, hsingle]; ring

/-- General semilinearity theorem (`main.tex:1232–1239`): for *every* system of algebraic equations
with exponents `E : ExpSystem s k` (arbitrary bases in `ℚ̄ \ {0, 1}`, homogeneous or
non-homogeneous), `solutionSet E` is a semilinear set in `Fin k → ℤ`. -/
theorem isSemilinearSet_solutionSet {s k : ℕ} (E : ExpSystem s k) :
    _root_.IsSemilinearSet (solutionSet E) := by
  obtain ⟨t, σ, hSplit⟩ := exists_perm_isSplitROU E.homogenize
  have hHom' : (E.homogenize.reindexEqs σ).IsHomogeneous :=
    fun i ↦ E.homogenize_isHomogeneous (σ i)
  have hsol_eq : solutionSet E.homogenize = solutionSet (E.homogenize.reindexEqs σ) := by
    ext y; exact (E.homogenize.reindexEqs_isSolution_iff σ y).symm
  rw [solutionSet_eq_image_dehomogHom, hsol_eq]
  exact (isSemilinearSet_solutionSet_of_isSplitROU hHom' hSplit).image (dehomogHom k)

/-- General subgroup-coset semilinearity (`main.tex:1188–1194, 1232–1239`): for *every* system
`E : ExpSystem s k` (homogeneous or non-homogeneous, arbitrary mixed bases), `solutionSet E` is a
finite union of cosets of additive subgroups `A i : AddSubgroup (Fin k → ℤ)`. -/
theorem isSubgroupCosetSemilinear_solutionSet {s k : ℕ} (E : ExpSystem s k) :
    IsSubgroupCosetSemilinear (solutionSet E) := by
  classical
  obtain ⟨t, σ, hSplit⟩ := exists_perm_isSplitROU E.homogenize
  let E' := E.homogenize.reindexEqs σ
  have hHom' : E'.IsHomogeneous := fun i ↦ E.homogenize_isHomogeneous (σ i)
  have hsol_eq : solutionSet E.homogenize = solutionSet E' := by
    ext y; exact (E.homogenize.reindexEqs_isSolution_iff σ y).symm
  let T : Finset ((Fin (k + 1) → ℤ) × Finset (Finset (Fin (k + 1)))) :=
    (finite_boundedClusterPairs E' t).toFinset
  let e : Fin T.card ≃ T := T.equivFin.symm
  refine ⟨T.card, fun i ↦ dehomogHom k (e i).1.1,
    fun i ↦ (clusterPeriodSubgroup E' t (e i).1.2).map (dehomogHom k), ?_⟩
  rw [solutionSet_eq_image_dehomogHom, hsol_eq, solutionSet_eq_biUnion_clusterCoset hHom' hSplit]
  ext x
  simp only [Set.mem_image, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨y, ⟨p, hp, hy_cos⟩, rfl⟩
    rw [clusterCoset_eq_vadd_subgroup] at hy_cos
    obtain ⟨w, hw, rfl⟩ := hy_cos
    have hpT : p ∈ T := (Set.Finite.mem_toFinset _).mpr hp
    refine ⟨e.symm ⟨p, hpT⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
    refine ⟨dehomogHom k w, AddSubgroup.mem_map_of_mem (dehomogHom k) hw, ?_⟩
    simp [vadd_eq_add, map_add]
  · rintro ⟨i, z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hz
    have hp : (e i).1 ∈ boundedClusterPairs E' t := (Set.Finite.mem_toFinset _).mp (e i).2
    refine ⟨(e i).1.1 +ᵥ w, ⟨(e i).1, hp, ?_⟩, by simp [vadd_eq_add, map_add]⟩
    rw [clusterCoset_eq_vadd_subgroup]
    exact ⟨w, hw, rfl⟩

end Papers.arxiv_2210_00086

end
