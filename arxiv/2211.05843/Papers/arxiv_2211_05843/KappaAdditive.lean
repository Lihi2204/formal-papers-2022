module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Bartl and Miklós Pintér,
   "The κ-core and the κ-balancedness of TU games", arXiv:2211.05843 (v1),
   https://arxiv.org/abs/2211.05843. Original paper copyright (c) 2022 David Bartl and
   Miklós Pintér, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.MeasureTheory.SetAlgebra

import Mathlib.Logic.Equiv.Finset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# $\kappa$-Additive Set Functions and Bounded Charges

This module formalizes chargeable spaces, real-valued additive and $\sigma$-additive set functions,
upper and lower $\kappa$-continuity, $\kappa$-additivity, equivalence characterizations of
$\kappa$-continuity, the real vector spaces $\mathrm{ba}(\mathcal{A})$, $\mathrm{ca}(\mathcal{A})$,
and $\mathrm{ba}^\kappa(\mathcal{A})$, Dirac point-mass charges, and Nikodym–Vitali–Hahn–Saks
automatic boundedness on $\sigma$-algebras from Section 3 of David Bartl and Miklós Pintér,
*"The $\kappa$-core and the $\kappa$-balancedness of TU games"* (`arXiv:2211.05843v1`).

## Main declarations

- `Papers.arxiv_2211_05843.isSetAlgebra_univ`,
  `Papers.arxiv_2211_05843.isSetAlgebra_iff_univ_sdiff_biUnion`:
  characterizations of algebras (fields) of sets.
- `Papers.arxiv_2211_05843.IsAdditiveSetFun`, `Papers.arxiv_2211_05843.IsBoundedSetFun`,
  `Papers.arxiv_2211_05843.IsSigmaAdditiveSetFun`,
  `Papers.arxiv_2211_05843.isSigmaAdditiveSetFun_iff_tendsto_range`:
  finitely additive, bounded, and $\sigma$-additive real-valued set functions on an algebra of sets.
- `Papers.arxiv_2211_05843.IsUpperKappaContinuousAt`,
  `Papers.arxiv_2211_05843.IsLowerKappaContinuousAt`,
  `Papers.arxiv_2211_05843.IsUpperKappaContinuous`,
  `Papers.arxiv_2211_05843.IsLowerKappaContinuous`,
  `Papers.arxiv_2211_05843.IsKappaContinuous`, `Papers.arxiv_2211_05843.IsKappaAdditive`:
  directed-net $\kappa$-continuity and $\kappa$-additivity, together with universe-lift invariance
  and antitone monotonicity in $\kappa$.
- `Papers.arxiv_2211_05843.IsAdditiveSetFun.isUpperKappaContinuous_iff_isLowerKappaContinuous`,
  `Papers.arxiv_2211_05843.IsAdditiveSetFun.isKappaContinuous_iff_isUpperKappaContinuousAt_empty`,
  `Papers.arxiv_2211_05843.IsAdditiveSetFun.isKappaContinuous_iff_isLowerKappaContinuousAt_univ`,
  `Papers.arxiv_2211_05843.IsAdditiveSetFun.isKappaContinuous_aleph0_iff_isSigmaAdditiveSetFun`:
  equivalence characterizations of $\kappa$-continuity and $\aleph_0$-continuity.
- `Papers.arxiv_2211_05843.BoundedCharge`,
  `Papers.arxiv_2211_05843.BoundedCharge.toAddContent`,
  `Papers.arxiv_2211_05843.BoundedCharge.dirac`,
  `Papers.arxiv_2211_05843.countablyAdditiveSubmodule`,
  `Papers.arxiv_2211_05843.kappaAdditiveSubmodule`,
  `Papers.arxiv_2211_05843.kappaAdditiveSubmodule_aleph0_eq`:
  the vector spaces $\mathrm{ba}(\mathcal{A})$, $\mathrm{ca}(\mathcal{A})$, and
  $\mathrm{ba}^\kappa(\mathcal{A})$, together with Dirac charges
  $\delta_x \in \mathrm{ba}^\kappa(\mathcal{A})$.
- `Papers.arxiv_2211_05843.IsSigmaAdditiveSetFun.isBoundedSetFun_of_iUnion_mem`,
  `Papers.arxiv_2211_05843.IsKappaAdditive.isBoundedSetFun_of_iUnion_mem`:
  automatic boundedness of $\sigma$-additive and $\kappa$-additive ($\kappa \ge \aleph_0$) charges
  on any $\sigma$-algebra.

## Source correspondence

- `main.tex` (`arXiv:2211.05843v1`, ):
  - Lines 217–235: chargeable spaces, $\mathrm{ba}(\mathcal{A})$, $\mathrm{ca}(\mathcal{A})$,
    $\kappa$-nets, and upper/lower $\kappa$-continuity.
  - Lines 238–244 (Definition 4, ): `IsKappaAdditive`, `BoundedCharge`,
    `countablyAdditiveSubmodule`, `kappaAdditiveSubmodule`, and automatic $\sigma$-algebra
    boundedness `IsKappaAdditive.isBoundedSetFun_of_iUnion_mem`.
  - Lines 246–259 (Proposition 5):
    `IsAdditiveSetFun.isUpperKappaContinuous_iff_isLowerKappaContinuous`,
    `IsAdditiveSetFun.isKappaContinuous_iff_isUpperKappaContinuousAt_empty`, and
    `IsAdditiveSetFun.isKappaContinuous_aleph0_iff_isSigmaAdditiveSetFun`.
  - Lines 281–283 (Example 7, ): `BoundedCharge.dirac` and
    `BoundedCharge.dirac_mem_kappaAdditiveSubmodule`.

## Formalization Notes

Two minor statement discrepancies in Section 3 of `arXiv:2211.05843v1` are resolved here and
documented with counterexamples in `README.md#formalization-notes` and `KappaExamples`:
1. Line 244 notes that $\mathrm{ba}^\kappa(\mathcal{A})$ is a linear subspace of
   $\mathrm{ba}(\mathcal{A})$ (matching lines 148, 163, 402, 432, and 1199, where elements of
   $\mathrm{ba}^\kappa(\mathcal{A})$ are bounded $\kappa$-additive charges and
   $\mathrm{ba}^{\aleph_0}(\mathcal{A}) = \mathrm{ca}(\mathcal{A})$), whereas Definition 4
   (, line 239) omits the word "bounded". Automatic boundedness holds on every
   $\sigma$-algebra (`IsKappaAdditive.isBoundedSetFun_of_iUnion_mem`), while on a general field of
   sets an unbounded $\kappa$-additive real-valued set function exists (`cantorUnboundedCharge`).
   Accordingly, `IsKappaAdditive` formalizes Definition 4 verbatim and `kappaAdditiveSubmodule`
   models the bounded subspace $\mathrm{ba}^\kappa(\mathcal{A}) \le \mathrm{ba}(\mathcal{A})$.
2. In Proposition 5, second bullet (line 253), "lower $\kappa$-continuous at $\emptyset$" is a
   typographical slip for "upper $\kappa$-continuous at $\emptyset$" (continuity from above at
   $\emptyset$, proved in `IsAdditiveSetFun.isKappaContinuous_iff_isUpperKappaContinuousAt_empty`);
   literal lower $\kappa$-continuity at $\emptyset$ holds trivially for every set function
   (`isLowerKappaContinuousAt_empty`).
-/

@[expose] public section

namespace Papers.arxiv_2211_05843

open Filter Function MeasureTheory Set
open scoped Cardinal ENNReal NNReal Topology

universe u v w

/-! ### Chargeable spaces and finitely/countably additive set functions -/

section SetAlgebraAndSetFunctions

variable {N : Type u} {𝒜 : Set (Set N)}

/-- All subsets of a type form an algebra of sets (`IsSetAlgebra Set.univ`). -/
theorem isSetAlgebra_univ : IsSetAlgebra (Set.univ : Set (Set N)) where
  empty_mem := Set.mem_univ _
  compl_mem _ _ := Set.mem_univ _
  union_mem _ _ _ _ := Set.mem_univ _

/-- Characterization of an algebra (field) of sets via membership of `Set.univ`, closure under
relative complement `Set.univ \ S`, and closure under nonempty finite unions. -/
theorem isSetAlgebra_iff_univ_sdiff_biUnion :
    IsSetAlgebra 𝒜 ↔
      Set.univ ∈ 𝒜 ∧
      (∀ S ∈ 𝒜, Set.univ \ S ∈ 𝒜) ∧
      ∀ {ι : Type v} (F : Finset ι) (S : ι → Set N),
        F.Nonempty → (∀ j ∈ F, S j ∈ 𝒜) → (⋃ j ∈ F, S j) ∈ 𝒜 := by
  refine ⟨fun h𝒜 ↦ ⟨h𝒜.univ_mem, fun S hS ↦ h𝒜.sdiff_mem h𝒜.univ_mem hS,
    fun F _ _ hS ↦ h𝒜.biUnion_mem F hS⟩, ?_⟩
  rintro ⟨huniv, hcompl, hunion⟩
  refine ⟨by simpa using hcompl Set.univ huniv,
    fun s hs ↦ by simpa [Set.compl_eq_univ_sdiff] using hcompl s hs, fun s t hs ht ↦ ?_⟩
  classical
  let F : Finset (ULift.{v} Bool) := {ULift.up false, ULift.up true}
  let S : ULift.{v} Bool → Set N := fun b ↦ if b.down then t else s
  have hmem : ∀ j ∈ F, S j ∈ 𝒜 := by intro j _; rcases j with ⟨_ | _⟩ <;> simpa [S]
  have hu := @hunion (ULift.{v} Bool) F S ⟨ULift.up false, by simp [F]⟩ hmem
  have heq : (⋃ j ∈ F, S j) = s ∪ t := by ext x; simp [F, S]
  rwa [heq] at hu

/-- Finite additivity of a real-valued set function `μ : 𝒜 → ℝ` on an algebra of sets `𝒜`. -/
def IsAdditiveSetFun (h𝒜 : IsSetAlgebra 𝒜) (μ : 𝒜 → ℝ) : Prop :=
  ∀ ⦃S T : Set N⦄ (hS : S ∈ 𝒜) (hT : T ∈ 𝒜), Disjoint S T →
    μ ⟨S ∪ T, h𝒜.union_mem hS hT⟩ = μ ⟨S, hS⟩ + μ ⟨T, hT⟩

/-- Definitional unfolding of `IsAdditiveSetFun`. -/
theorem isAdditiveSetFun_def (h𝒜 : IsSetAlgebra 𝒜) (μ : 𝒜 → ℝ) :
    IsAdditiveSetFun h𝒜 μ ↔
      ∀ ⦃S T : Set N⦄ (hS : S ∈ 𝒜) (hT : T ∈ 𝒜), Disjoint S T →
        μ ⟨S ∪ T, h𝒜.union_mem hS hT⟩ = μ ⟨S, hS⟩ + μ ⟨T, hT⟩ :=
  Iff.rfl

namespace IsAdditiveSetFun

/-- Any additive real-valued set function on an algebra of sets vanishes at the empty set. -/
theorem apply_empty_eq_zero {h𝒜 : IsSetAlgebra 𝒜} {μ : 𝒜 → ℝ} (hμ : IsAdditiveSetFun h𝒜 μ) :
    μ ⟨∅, h𝒜.empty_mem⟩ = 0 := by
  have h := hμ h𝒜.empty_mem h𝒜.empty_mem (by simp)
  have heq : (⟨∅ ∪ ∅, h𝒜.union_mem h𝒜.empty_mem h𝒜.empty_mem⟩ : 𝒜) = ⟨∅, h𝒜.empty_mem⟩ := by
    ext; simp
  rw [heq] at h; linarith

/-- Difference formula `μ (S \ T) = μ S - μ T` for nested sets `T ⊆ S` in `𝒜`. -/
theorem apply_sdiff_eq_sub {h𝒜 : IsSetAlgebra 𝒜} {μ : 𝒜 → ℝ} (hμ : IsAdditiveSetFun h𝒜 μ)
    {S T : Set N} (hS : S ∈ 𝒜) (hT : T ∈ 𝒜) (hTS : T ⊆ S) :
    μ ⟨S \ T, h𝒜.sdiff_mem hS hT⟩ = μ ⟨S, hS⟩ - μ ⟨T, hT⟩ := by
  have h := hμ (h𝒜.sdiff_mem hS hT) hT disjoint_sdiff_left
  have heq : (⟨(S \ T) ∪ T, h𝒜.union_mem (h𝒜.sdiff_mem hS hT) hT⟩ : 𝒜) = ⟨S, hS⟩ := by
    ext x; simp [Set.sdiff_union_of_subset hTS]
  rw [heq] at h; linarith

/-- Complement formula `μ Sᶜ = μ Set.univ - μ S` on an algebra of sets `𝒜`. -/
theorem apply_compl_eq_sub {h𝒜 : IsSetAlgebra 𝒜} {μ : 𝒜 → ℝ} (hμ : IsAdditiveSetFun h𝒜 μ)
    {S : Set N} (hS : S ∈ 𝒜) :
    μ ⟨Sᶜ, h𝒜.compl_mem hS⟩ = μ ⟨Set.univ, h𝒜.univ_mem⟩ - μ ⟨S, hS⟩ := by
  have h := hμ.apply_sdiff_eq_sub h𝒜.univ_mem hS (Set.subset_univ S)
  have heq : (⟨Set.univ \ S, h𝒜.sdiff_mem h𝒜.univ_mem hS⟩ : 𝒜) = ⟨Sᶜ, h𝒜.compl_mem hS⟩ := by
    ext x; simp [Set.compl_eq_univ_sdiff]
  rwa [heq] at h

/-- Finite additivity of `μ` across any pairwise disjoint `Finset`-indexed family in `𝒜`. -/
theorem apply_biUnion_finset {ι : Type*} {h𝒜 : IsSetAlgebra 𝒜} {μ : 𝒜 → ℝ}
    (hμ : IsAdditiveSetFun h𝒜 μ) (F : Finset ι) {S : ι → Set N}
    (hS : ∀ i ∈ F, S i ∈ 𝒜) (hdisj : (F : Set ι).PairwiseDisjoint S) :
    μ ⟨⋃ i ∈ F, S i, h𝒜.biUnion_mem F hS⟩ = ∑ i ∈ F.attach, μ ⟨S i.1, hS i.1 i.2⟩ := by
  classical
  induction F using Finset.induction with
  | empty =>
    have heq : (⟨⋃ i ∈ (∅ : Finset ι), S i, h𝒜.biUnion_mem ∅ hS⟩ : 𝒜) = ⟨∅, h𝒜.empty_mem⟩ := by
      ext x; simp
    rw [heq, Finset.attach_empty, Finset.sum_empty, hμ.apply_empty_eq_zero]
  | insert a G haG ih =>
    have hSa : S a ∈ 𝒜 := hS a (Finset.mem_insert_self a G)
    have hSG : ∀ i ∈ G, S i ∈ 𝒜 := fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)
    have hdisj' := (Set.pairwiseDisjoint_insert_of_notMem haG).mp (Finset.coe_insert a G ▸ hdisj)
    have hunion := hμ hSa (h𝒜.biUnion_mem G hSG)
      (Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hdisj'.2 i hi)
    have heq : (⟨⋃ i ∈ insert a G, S i, h𝒜.biUnion_mem (insert a G) hS⟩ : 𝒜) =
        ⟨S a ∪ ⋃ i ∈ G, S i, h𝒜.union_mem hSa (h𝒜.biUnion_mem G hSG)⟩ := by ext x; simp
    rw [heq, hunion, ih hSG hdisj'.1, Finset.attach_insert,
      Finset.sum_insert (by simp [haG]), Finset.sum_image]
    intro x _ y _ hxy
    exact Subtype.ext (congrArg (fun z : {i // i ∈ insert a G} ↦ z.1) hxy)

/-- Finite additivity of `μ` across any pairwise disjoint `Finset`-indexed family `S : ι → 𝒜`. -/
theorem apply_biUnion_finset_coe {ι : Type*} {h𝒜 : IsSetAlgebra 𝒜} {μ : 𝒜 → ℝ}
    (hμ : IsAdditiveSetFun h𝒜 μ) (F : Finset ι) (S : ι → 𝒜)
    (hdisj : (F : Set ι).PairwiseDisjoint (fun i ↦ (S i : Set N))) :
    μ ⟨⋃ i ∈ F, (S i : Set N), h𝒜.biUnion_mem F (fun i _ ↦ (S i).2)⟩ = ∑ i ∈ F, μ (S i) := by
  rw [hμ.apply_biUnion_finset F (fun i _ ↦ (S i).2) hdisj]
  simpa using Finset.sum_attach F (fun i ↦ μ (S i))

end IsAdditiveSetFun

/-- Boundedness of a real-valued set function `μ : 𝒜 → ℝ`: `∃ M : ℝ, ∀ S : 𝒜, |μ S| ≤ M`. -/
def IsBoundedSetFun (μ : 𝒜 → ℝ) : Prop :=
  ∃ M : ℝ, ∀ S : 𝒜, |μ S| ≤ M

/-- Definitional unfolding of `MeasureTheory.IsBoundedSetFun`. -/
@[simp, grind =]
theorem isBoundedSetFun_iff (μ : 𝒜 → ℝ) :
    IsBoundedSetFun μ ↔ ∃ M : ℝ, ∀ S : 𝒜, |μ S| ≤ M :=
  Iff.rfl

private lemma summable_of_forall_perm_tendsto (a : ℕ → ℝ)
    (h : ∀ σ : Equiv.Perm ℕ, ∃ l : ℝ,
      Tendsto (fun m ↦ ∑ n ∈ Finset.range m, a (σ n)) atTop (𝓝 l)) :
    Summable a := by
  by_contra hnsum
  rw [summable_iff_vanishing_norm] at hnsum
  push Not at hnsum
  obtain ⟨ε, hε, hbad⟩ := hnsum
  have hex_block : ∀ M : ℕ, ∃ t : Finset ℕ,
      t.Nonempty ∧ (∀ n ∈ t, M ≤ n) ∧ ε / 2 ≤ |∑ n ∈ t, a n| := by
    intro M
    obtain ⟨u, hudisj, hu⟩ := hbad (Finset.range M)
    rw [Real.norm_eq_abs] at hu
    have huM : ∀ n ∈ u, M ≤ n := fun n hn ↦
      le_of_not_gt fun hlt ↦ Finset.disjoint_left.mp hudisj hn (Finset.mem_range.mpr hlt)
    let uPos := u.filter (fun n ↦ 0 ≤ a n)
    let uNeg := u.filter (fun n ↦ a n < 0)
    have hsplit : ∑ n ∈ u, a n = ∑ n ∈ uPos, a n + ∑ n ∈ uNeg, a n := by
      rw [← Finset.sum_union]
      · congr 1; ext n
        simp only [uPos, uNeg, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hn ↦ (le_or_gt 0 (a n)).elim (fun h ↦ Or.inl ⟨hn, h⟩) (fun h ↦ Or.inr ⟨hn, h⟩),
          by rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn⟩
      · rw [Finset.disjoint_filter]; intro _ _ h1 h2; linarith
    have habs : ε ≤ |∑ n ∈ uPos, a n| + |∑ n ∈ uNeg, a n| := hu.trans (hsplit ▸ abs_add_le _ _)
    by_cases hpos : ε / 2 ≤ |∑ n ∈ uPos, a n|
    · refine ⟨uPos, ?_, fun n hn ↦ huM n (Finset.mem_of_mem_filter n hn), hpos⟩
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hpos; linarith
    · have hneg : ε / 2 ≤ |∑ n ∈ uNeg, a n| := by linarith
      refine ⟨uNeg, ?_, fun n hn ↦ huM n (Finset.mem_of_mem_filter n hn), hneg⟩
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hneg; linarith
  let step : ℕ → ℕ × Finset ℕ := fun k ↦
    Nat.rec (0, (hex_block 0).choose)
      (fun _ prev ↦
        let M' := max (prev.1 + 1) (prev.2.sup id + 1)
        (M', (hex_block M').choose)) k
  let M : ℕ → ℕ := fun k ↦ (step k).1
  let T : ℕ → Finset ℕ := fun k ↦ (step k).2
  have hT_spec : ∀ k, (T k).Nonempty ∧ (∀ n ∈ T k, M k ≤ n) ∧ ε / 2 ≤ |∑ n ∈ T k, a n| := by
    intro k; cases k <;> exact (hex_block _).choose_spec
  have hM_zero : M 0 = 0 := rfl
  have hM_succ : ∀ k, M (k + 1) = max (M k + 1) ((T k).sup id + 1) := fun _ ↦ rfl
  have hM_strict : StrictMono M :=
    strictMono_nat_of_lt_succ fun k ↦
      hM_succ k ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hT_sub : ∀ k, T k ⊆ Finset.Ico (M k) (M (k + 1)) := fun k n hn ↦ by
    rw [Finset.mem_Ico, hM_succ]
    exact ⟨(hT_spec k).2.1 n hn, Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hn)
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))⟩
  have hex_local_perm : ∀ k, ∃ π : Equiv.Perm ℕ,
      (∀ n ∈ Finset.Ico (M k) (M (k + 1)), π n ∈ Finset.Ico (M k) (M (k + 1)) ∧
        π.symm n ∈ Finset.Ico (M k) (M (k + 1))) ∧
      (Finset.Ico (M k) (M k + (T k).card)).image π = T k := by
    intro k
    let I_k := Finset.Ico (M k) (M (k + 1))
    have hcard_le : (T k).card ≤ I_k.card := Finset.card_le_card (hT_sub k)
    let A : Finset I_k := I_k.attach.filter (fun x ↦ x.1 < M k + (T k).card)
    let B : Finset I_k := I_k.attach.filter (fun x ↦ x.1 ∈ T k)
    have hA_map : A.map ⟨Subtype.val, Subtype.val_injective⟩ =
        Finset.Ico (M k) (M k + (T k).card) := by
      ext n
      simp only [A, I_k, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_Ico]
      constructor
      · rintro ⟨m, ⟨h1, _⟩, h3, rfl⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        have hc : I_k.card = M (k + 1) - M k := Nat.card_Ico _ _
        have hle : M k ≤ M (k + 1) := (hM_strict (Nat.lt_succ_self k)).le
        exact ⟨n, ⟨h1, by omega⟩, h2, rfl⟩
    have hB_map : B.map ⟨Subtype.val, Subtype.val_injective⟩ = T k := by
      ext n
      simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨by rintro ⟨m, _, hm, rfl⟩; exact hm, fun hn ↦ ⟨n, hT_sub k hn, hn, rfl⟩⟩
    have hAB_card : A.card = B.card :=
      (by simpa using congrArg Finset.card hA_map : A.card = (T k).card).trans
        (by simpa using congrArg Finset.card hB_map : B.card = (T k).card).symm
    obtain ⟨π₀, hπ₀⟩ := Equiv.Perm.exists_map_finset_eq A B hAB_card
    let π : Equiv.Perm ℕ := Equiv.Perm.subtypeCongr π₀ (Equiv.refl {n : ℕ // n ∉ I_k})
    refine ⟨π, fun n hnI ↦ ?_, ?_⟩
    · have h1 : π n = (π₀ ⟨n, hnI⟩).1 := Equiv.Perm.subtypeCongr.left_apply π₀ _ hnI
      have h2 : π.symm n = (π₀.symm ⟨n, hnI⟩).1 := by
        rw [Equiv.Perm.subtypeCongr.symm]
        exact Equiv.Perm.subtypeCongr.left_apply π₀.symm _ hnI
      exact ⟨h1 ▸ (π₀ ⟨n, hnI⟩).2, h2 ▸ (π₀.symm ⟨n, hnI⟩).2⟩
    · ext m; simp only [Finset.mem_image]
      constructor
      · rintro ⟨n, hn, rfl⟩
        obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp (hA_map.symm ▸ hn)
        have hπx : π x.1 = (π₀ x).1 := Equiv.Perm.subtypeCongr.left_apply π₀ _ x.2
        have hxB : π₀ x ∈ B := hπ₀ ▸ Finset.mem_map_of_mem π₀.toEmbedding hxA
        change π x.1 ∈ T k
        rw [hπx]
        exact (Finset.mem_filter.mp hxB).2
      · intro hmT
        obtain ⟨y, hyB, rfl⟩ := Finset.mem_map.mp (hB_map.symm ▸ hmT)
        obtain ⟨x, hxA, hxy⟩ := Finset.mem_map.mp (hπ₀.symm ▸ hyB)
        refine ⟨x.1, hA_map ▸ Finset.mem_map_of_mem ⟨Subtype.val, Subtype.val_injective⟩ hxA, ?_⟩
        rw [Equiv.Perm.subtypeCongr.left_apply π₀ _ x.2]
        exact congrArg Subtype.val hxy
  choose π hπ_in hπ_img using hex_local_perm
  have hex_k : ∀ n : ℕ, ∃ k, n ∈ Finset.Ico (M k) (M (k + 1)) := by
    intro n; induction n with
    | zero => exact ⟨0, Finset.mem_Ico.mpr ⟨by simp [hM_zero], hM_zero ▸ hM_strict Nat.zero_lt_one⟩⟩
    | succ m ihm =>
      obtain ⟨k, hk⟩ := ihm; rw [Finset.mem_Ico] at hk
      by_cases h1 : m + 1 < M (k + 1)
      · exact ⟨k, Finset.mem_Ico.mpr ⟨by omega, h1⟩⟩
      · have heq : m + 1 = M (k + 1) := by omega
        exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, heq ▸ hM_strict (Nat.lt_succ_self (k + 1))⟩⟩
  have huniq_k : ∀ {n k₁ k₂},
      n ∈ Finset.Ico (M k₁) (M (k₁ + 1)) → n ∈ Finset.Ico (M k₂) (M (k₂ + 1)) → k₁ = k₂ := by
    intro n k₁ k₂ h1 h2; rw [Finset.mem_Ico] at h1 h2
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hle : M (k₁ + 1) ≤ M k₂ := hM_strict.monotone (Nat.succ_le_of_lt hlt); omega
    · rfl
    · have hle : M (k₂ + 1) ≤ M k₁ := hM_strict.monotone (Nat.succ_le_of_lt hgt); omega
  let idx : ℕ → ℕ := fun n ↦ (hex_k n).choose
  have hidx_mem : ∀ n, n ∈ Finset.Ico (M (idx n)) (M (idx n + 1)) := fun n ↦ (hex_k n).choose_spec
  have hidx_eq : ∀ {n k}, n ∈ Finset.Ico (M k) (M (k + 1)) → idx n = k :=
    fun hn ↦ huniq_k (hidx_mem _) hn
  let σ : Equiv.Perm ℕ :=
    { toFun := fun n ↦ π (idx n) n
      invFun := fun n ↦ (π (idx n)).symm n
      left_inv := fun n ↦ by
        dsimp only
        rw [hidx_eq (hπ_in (idx n) n (hidx_mem n)).1]
        exact (π (idx n)).symm_apply_apply n
      right_inv := fun n ↦ by
        dsimp only
        rw [hidx_eq (hπ_in (idx n) n (hidx_mem n)).2]
        exact (π (idx n)).apply_symm_apply n }
  obtain ⟨l, hl⟩ := h σ
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε / 2) (half_pos hε)
  have hMK : K ≤ M K := hM_strict.id_le K
  have hdist := hK (M K + (T K).card) (by omega) (M K) hMK
  rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ (Nat.le_add_right _ _)] at hdist
  have hσ_on : ∀ n ∈ Finset.Ico (M K) (M K + (T K).card), a (σ n) = a (π K n) := by
    intro n hn
    have hnI : n ∈ Finset.Ico (M K) (M (K + 1)) := by
      apply Finset.Ico_subset_Ico_right _ hn
      have hc : (Finset.Ico (M K) (M (K + 1))).card = M (K + 1) - M K := Nat.card_Ico _ _
      have hcard_le := Finset.card_le_card (hT_sub K)
      have hle : M K ≤ M (K + 1) := (hM_strict (Nat.lt_succ_self K)).le
      omega
    exact congrArg a (congrArg (fun k ↦ π k n) (hidx_eq hnI))
  have hsub : ∑ n ∈ Finset.Ico (M K) (M K + (T K).card), a (σ n) = ∑ m ∈ T K, a m := by
    calc ∑ n ∈ Finset.Ico (M K) (M K + (T K).card), a (σ n)
      _ = ∑ n ∈ Finset.Ico (M K) (M K + (T K).card), a (π K n) := Finset.sum_congr rfl hσ_on
      _ = ∑ m ∈ (Finset.Ico (M K) (M K + (T K).card)).image (π K), a m := by
        rw [Finset.sum_image]; intro x _ y _ hxy; exact (π K).injective hxy
      _ = ∑ m ∈ T K, a m := by rw [hπ_img K]
  rw [hsub] at hdist; linarith [(hT_spec K).2.2]

/-- Countable (`σ`-)additivity of a real-valued set function `μ : 𝒜 → ℝ` on an algebra of sets `𝒜`,
requiring finite additivity together with unconditional summability `HasSum` over every pairwise
disjoint countable family in `𝒜` whose union also lies in `𝒜`. -/
def IsSigmaAdditiveSetFun (h𝒜 : IsSetAlgebra 𝒜) (μ : 𝒜 → ℝ) : Prop :=
  IsAdditiveSetFun h𝒜 μ ∧
    ∀ (f : ℕ → Set N) (hf : ∀ n, f n ∈ 𝒜),
      Pairwise (Disjoint on f) →
      ∀ (hU : (⋃ n, f n) ∈ 𝒜), HasSum (fun n ↦ μ ⟨f n, hf n⟩) (μ ⟨⋃ n, f n, hU⟩)

/-- Definitional unfolding of `IsSigmaAdditiveSetFun`. -/
theorem isSigmaAdditiveSetFun_def (h𝒜 : IsSetAlgebra 𝒜) (μ : 𝒜 → ℝ) :
    IsSigmaAdditiveSetFun h𝒜 μ ↔
      IsAdditiveSetFun h𝒜 μ ∧
        ∀ (f : ℕ → Set N) (hf : ∀ n, f n ∈ 𝒜),
          Pairwise (Disjoint on f) →
          ∀ (hU : (⋃ n, f n) ∈ 𝒜), HasSum (fun n ↦ μ ⟨f n, hf n⟩) (μ ⟨⋃ n, f n, hU⟩) :=
  Iff.rfl

/-- Equivalence between unconditional `HasSum` countable additivity and convergence of sequential
partial sums `∑ n ∈ Finset.range m, μ (f n)` for all pairwise disjoint sequences in `𝒜`. -/
theorem isSigmaAdditiveSetFun_iff_tendsto_range (h𝒜 : IsSetAlgebra 𝒜) (μ : 𝒜 → ℝ) :
    IsSigmaAdditiveSetFun h𝒜 μ ↔
      IsAdditiveSetFun h𝒜 μ ∧
        ∀ (f : ℕ → Set N) (hf : ∀ n, f n ∈ 𝒜),
          Pairwise (Disjoint on f) →
          ∀ (hU : (⋃ n, f n) ∈ 𝒜),
            Tendsto (fun m ↦ ∑ n ∈ Finset.range m, μ ⟨f n, hf n⟩)
              atTop (𝓝 (μ ⟨⋃ n, f n, hU⟩)) := by
  refine and_congr_right fun _ ↦ ⟨fun h f hf hdisj hU ↦ (h f hf hdisj hU).tendsto_sum_nat, ?_⟩
  intro h f hf hdisj hU
  have hsum : Summable (fun n ↦ μ ⟨f n, hf n⟩) := by
    apply summable_of_forall_perm_tendsto
    intro σ
    have hdisj_σ : Pairwise (Disjoint on (fun n ↦ f (σ n))) :=
      fun i j hij ↦ hdisj (σ.injective.ne hij)
    have hU_σ : (⋃ n, f (σ n)) ∈ 𝒜 := (σ.surjective.iUnion_comp f).symm ▸ hU
    exact ⟨μ ⟨⋃ n, f (σ n), hU_σ⟩, h (fun n ↦ f (σ n)) (fun n ↦ hf (σ n)) hdisj_σ hU_σ⟩
  exact hsum.hasSum_iff_tendsto_nat.mpr (h f hf hdisj hU)

/-! ### $\kappa$-continuity and $\kappa$-additivity -/

/-- Upper `κ`-continuity of `μ : 𝒜 → ℝ` at `S ∈ 𝒜`: along every monotone decreasing directed net
`(F i)_{i ∈ I}` in `𝒜` with `#I ≤ κ` and `⋂ i, F i = S`, `μ (F i)` converges to `μ S`. -/
def IsUpperKappaContinuousAt (κ : Cardinal.{v}) (𝒜 : Set (Set N)) (μ : 𝒜 → ℝ) (S : 𝒜) : Prop :=
  ∀ (I : Type v) [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I],
    #I ≤ κ → ∀ (F : I → 𝒜),
      Antitone (fun i ↦ (F i : Set N)) →
      (⋂ i, (F i : Set N)) = S.1 →
      Tendsto (fun i ↦ μ (F i)) atTop (𝓝 (μ S))

/-- Definitional unfolding of `IsUpperKappaContinuousAt`. -/
theorem isUpperKappaContinuousAt_def (κ : Cardinal.{v}) (𝒜 : Set (Set N)) (μ : 𝒜 → ℝ) (S : 𝒜) :
    IsUpperKappaContinuousAt κ 𝒜 μ S ↔
      ∀ (I : Type v) [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I],
        #I ≤ κ → ∀ (F : I → 𝒜),
          Antitone (fun i ↦ (F i : Set N)) →
          (⋂ i, (F i : Set N)) = S.1 →
          Tendsto (fun i ↦ μ (F i)) atTop (𝓝 (μ S)) :=
  Iff.rfl

/-- Lower `κ`-continuity of `μ : 𝒜 → ℝ` at `S ∈ 𝒜`: along every monotone increasing directed net
`(F i)_{i ∈ I}` in `𝒜` with `#I ≤ κ` and `⋃ i, F i = S`, `μ (F i)` converges to `μ S`. -/
def IsLowerKappaContinuousAt (κ : Cardinal.{v}) (𝒜 : Set (Set N)) (μ : 𝒜 → ℝ) (S : 𝒜) : Prop :=
  ∀ (I : Type v) [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I],
    #I ≤ κ → ∀ (F : I → 𝒜),
      Monotone (fun i ↦ (F i : Set N)) →
      (⋃ i, (F i : Set N)) = S.1 →
      Tendsto (fun i ↦ μ (F i)) atTop (𝓝 (μ S))

/-- Definitional unfolding of `IsLowerKappaContinuousAt`. -/
theorem isLowerKappaContinuousAt_def (κ : Cardinal.{v}) (𝒜 : Set (Set N)) (μ : 𝒜 → ℝ) (S : 𝒜) :
    IsLowerKappaContinuousAt κ 𝒜 μ S ↔
      ∀ (I : Type v) [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I],
        #I ≤ κ → ∀ (F : I → 𝒜),
          Monotone (fun i ↦ (F i : Set N)) →
          (⋃ i, (F i : Set N)) = S.1 →
          Tendsto (fun i ↦ μ (F i)) atTop (𝓝 (μ S)) :=
  Iff.rfl

/-- Upper `κ`-continuity of `μ : 𝒜 → ℝ` at every set `S ∈ 𝒜`. -/
def IsUpperKappaContinuous (κ : Cardinal.{v}) (𝒜 : Set (Set N)) (μ : 𝒜 → ℝ) : Prop :=
  ∀ S : 𝒜, IsUpperKappaContinuousAt κ 𝒜 μ S

/-- Definitional unfolding of `IsUpperKappaContinuous`. -/
theorem isUpperKappaContinuous_def (κ : Cardinal.{v}) (𝒜 : Set (Set N)) (μ : 𝒜 → ℝ) :
    IsUpperKappaContinuous κ 𝒜 μ ↔ ∀ S : 𝒜, IsUpperKappaContinuousAt κ 𝒜 μ S :=
  Iff.rfl

/-- Lower `κ`-continuity of `μ : 𝒜 → ℝ` at every set `S ∈ 𝒜`. -/
def IsLowerKappaContinuous (κ : Cardinal.{v}) (𝒜 : Set (Set N)) (μ : 𝒜 → ℝ) : Prop :=
  ∀ S : 𝒜, IsLowerKappaContinuousAt κ 𝒜 μ S

/-- Definitional unfolding of `IsLowerKappaContinuous`. -/
theorem isLowerKappaContinuous_def (κ : Cardinal.{v}) (𝒜 : Set (Set N)) (μ : 𝒜 → ℝ) :
    IsLowerKappaContinuous κ 𝒜 μ ↔ ∀ S : 𝒜, IsLowerKappaContinuousAt κ 𝒜 μ S :=
  Iff.rfl

/-- `κ`-continuity of `μ : 𝒜 → ℝ`: both upper and lower `κ`-continuous at every `S ∈ 𝒜`. -/
def IsKappaContinuous (κ : Cardinal.{v}) (𝒜 : Set (Set N)) (μ : 𝒜 → ℝ) : Prop :=
  IsUpperKappaContinuous κ 𝒜 μ ∧ IsLowerKappaContinuous κ 𝒜 μ

/-- Definitional unfolding of `IsKappaContinuous`. -/
@[simp, grind =]
theorem isKappaContinuous_iff (κ : Cardinal.{v}) (𝒜 : Set (Set N)) (μ : 𝒜 → ℝ) :
    IsKappaContinuous κ 𝒜 μ ↔ IsUpperKappaContinuous κ 𝒜 μ ∧ IsLowerKappaContinuous κ 𝒜 μ :=
  Iff.rfl

/-- `κ`-additivity of a set function `μ : 𝒜 → ℝ` on an algebra of sets `𝒜`: finite additivity
combined with `κ`-continuity. -/
def IsKappaAdditive (h𝒜 : IsSetAlgebra 𝒜) (κ : Cardinal.{v}) (μ : 𝒜 → ℝ) : Prop :=
  IsAdditiveSetFun h𝒜 μ ∧ IsKappaContinuous κ 𝒜 μ

/-- Definitional unfolding of `IsKappaAdditive`. -/
@[simp, grind =]
theorem isKappaAdditive_iff (h𝒜 : IsSetAlgebra 𝒜) (κ : Cardinal.{v}) (μ : 𝒜 → ℝ) :
    IsKappaAdditive h𝒜 κ μ ↔ IsAdditiveSetFun h𝒜 μ ∧ IsKappaContinuous κ 𝒜 μ :=
  Iff.rfl

/-- Antitone monotonicity of `IsUpperKappaContinuousAt` in `κ`. -/
theorem IsUpperKappaContinuousAt.anti {κ₁ κ₂ : Cardinal.{v}} (hκ : κ₁ ≤ κ₂) {μ : 𝒜 → ℝ} {S : 𝒜}
    (h : IsUpperKappaContinuousAt κ₂ 𝒜 μ S) : IsUpperKappaContinuousAt κ₁ 𝒜 μ S :=
  fun I _ _ _ hI F hanti hinter ↦ h I (hI.trans hκ) F hanti hinter

/-- Antitone monotonicity of `IsLowerKappaContinuousAt` in `κ`. -/
theorem IsLowerKappaContinuousAt.anti {κ₁ κ₂ : Cardinal.{v}} (hκ : κ₁ ≤ κ₂) {μ : 𝒜 → ℝ} {S : 𝒜}
    (h : IsLowerKappaContinuousAt κ₂ 𝒜 μ S) : IsLowerKappaContinuousAt κ₁ 𝒜 μ S :=
  fun I _ _ _ hI F hmono hunion ↦ h I (hI.trans hκ) F hmono hunion

/-- Antitone monotonicity of `IsKappaContinuous` in `κ`. -/
theorem IsKappaContinuous.anti {κ₁ κ₂ : Cardinal.{v}} (hκ : κ₁ ≤ κ₂) {μ : 𝒜 → ℝ}
    (h : IsKappaContinuous κ₂ 𝒜 μ) : IsKappaContinuous κ₁ 𝒜 μ :=
  ⟨fun S ↦ (h.1 S).anti hκ, fun S ↦ (h.2 S).anti hκ⟩

/-- Antitone monotonicity of `IsKappaAdditive` in `κ`. -/
theorem IsKappaAdditive.anti {h𝒜 : IsSetAlgebra 𝒜} {κ₁ κ₂ : Cardinal.{v}} (hκ : κ₁ ≤ κ₂)
    {μ : 𝒜 → ℝ} (h : IsKappaAdditive h𝒜 κ₂ μ) : IsKappaAdditive h𝒜 κ₁ μ :=
  ⟨h.1, h.2.anti hκ⟩

private lemma tendsto_atTop_of_equiv {I : Type*} {J : Type*} [Preorder I] [Preorder J]
    {X : Type*} [TopologicalSpace X] {x : X} (e : J ≃ I)
    (he : ∀ j₁ j₂ : J, j₁ ≤ j₂ ↔ e j₁ ≤ e j₂) {g : I → X}
    (hg : Tendsto (fun j ↦ g (e j)) atTop (𝓝 x)) : Tendsto g atTop (𝓝 x) := by
  let eo : J ≃o I := ⟨e, fun {a b} ↦ (he a b).symm⟩
  simpa [eo, Function.comp_def] using hg.comp eo.symm.tendsto_atTop

/-- Universe-lift invariance of `IsUpperKappaContinuousAt`. -/
@[simp]
theorem isUpperKappaContinuousAt_lift_iff (κ : Cardinal.{v}) (𝒜 : Set (Set N)) (μ : 𝒜 → ℝ)
    (S : 𝒜) :
    IsUpperKappaContinuousAt (Cardinal.lift.{w} κ) 𝒜 μ S ↔ IsUpperKappaContinuousAt κ 𝒜 μ S := by
  constructor
  · intro h I _ _ _ hI F hanti hinter
    let J := ULift.{w} I
    let instPreJ : Preorder J := Preorder.lift ULift.down
    have hdirJ : IsDirected J (· ≤ ·) :=
      ⟨fun a b ↦ let ⟨c, hac, hbc⟩ := directed_of (· ≤ ·) a.down b.down; ⟨ULift.up c, hac, hbc⟩⟩
    have hneJ : Nonempty J := ⟨ULift.up (Classical.arbitrary I)⟩
    have hcardJ : #J ≤ Cardinal.lift.{w} κ := by
      rw [Cardinal.mk_uLift]; exact Cardinal.lift_le.mpr hI
    have hinterJ : (⋂ j : J, (F j.down : Set N)) = S.1 :=
      (ULift.down_surjective.iInter_comp (fun i ↦ (F i : Set N))).trans hinter
    have ht := @h J instPreJ hdirJ hneJ hcardJ (fun j ↦ F j.down) (fun _ _ hle ↦ hanti hle) hinterJ
    exact tendsto_atTop_of_equiv Equiv.ulift (fun _ _ ↦ Iff.rfl) ht
  · intro h I _ _ _ hI F hanti hinter
    obtain ⟨κ', hκ'le, hκ'eq⟩ := Cardinal.le_lift_iff.mp hI
    let J := κ'.out
    have hm : Cardinal.lift.{max v w} #J = Cardinal.lift.{v} #I :=
      (congrFun Cardinal.lift_umax.{v, w} #J).trans
        ((congrArg Cardinal.lift.{w} (Cardinal.mk_out κ')).trans
          (hκ'eq.trans (Cardinal.lift_id'.{v, w} #I).symm))
    let e : J ≃ I := (Cardinal.lift_mk_eq'.mp hm).some
    let instPreJ : Preorder J := Preorder.lift e
    have hdirJ : IsDirected J (· ≤ ·) := ⟨fun a b ↦
      let ⟨c, hac, hbc⟩ := directed_of (· ≤ ·) (e a) (e b)
      ⟨e.symm c, show e a ≤ e (e.symm c) by simpa using hac,
        show e b ≤ e (e.symm c) by simpa using hbc⟩⟩
    have hneJ : Nonempty J := ⟨e.symm (Classical.arbitrary I)⟩
    have hcardJ : #J ≤ κ := by simpa [J] using hκ'le
    have hinterJ : (⋂ j : J, (F (e j) : Set N)) = S.1 :=
      (e.surjective.iInter_comp (fun i ↦ (F i : Set N))).trans hinter
    have ht := @h J instPreJ hdirJ hneJ hcardJ (fun j ↦ F (e j))
      (fun _ _ hle ↦ hanti hle) hinterJ
    exact @tendsto_atTop_of_equiv I J _ instPreJ ℝ _ (μ S) e (fun _ _ ↦ Iff.rfl)
      (fun i ↦ μ (F i)) ht

/-- Universe-lift invariance of `IsLowerKappaContinuousAt`. -/
@[simp]
theorem isLowerKappaContinuousAt_lift_iff (κ : Cardinal.{v}) (𝒜 : Set (Set N)) (μ : 𝒜 → ℝ)
    (S : 𝒜) :
    IsLowerKappaContinuousAt (Cardinal.lift.{w} κ) 𝒜 μ S ↔ IsLowerKappaContinuousAt κ 𝒜 μ S := by
  constructor
  · intro h I _ _ _ hI F hmono hunion
    let J := ULift.{w} I
    let instPreJ : Preorder J := Preorder.lift ULift.down
    have hdirJ : IsDirected J (· ≤ ·) :=
      ⟨fun a b ↦ let ⟨c, hac, hbc⟩ := directed_of (· ≤ ·) a.down b.down; ⟨ULift.up c, hac, hbc⟩⟩
    have hneJ : Nonempty J := ⟨ULift.up (Classical.arbitrary I)⟩
    have hcardJ : #J ≤ Cardinal.lift.{w} κ := by
      rw [Cardinal.mk_uLift]; exact Cardinal.lift_le.mpr hI
    have hunionJ : (⋃ j : J, (F j.down : Set N)) = S.1 :=
      (ULift.down_surjective.iUnion_comp (fun i ↦ (F i : Set N))).trans hunion
    have ht := @h J instPreJ hdirJ hneJ hcardJ (fun j ↦ F j.down) (fun _ _ hle ↦ hmono hle) hunionJ
    exact tendsto_atTop_of_equiv Equiv.ulift (fun _ _ ↦ Iff.rfl) ht
  · intro h I _ _ _ hI F hmono hunion
    obtain ⟨κ', hκ'le, hκ'eq⟩ := Cardinal.le_lift_iff.mp hI
    let J := κ'.out
    have hm : Cardinal.lift.{max v w} #J = Cardinal.lift.{v} #I :=
      (congrFun Cardinal.lift_umax.{v, w} #J).trans
        ((congrArg Cardinal.lift.{w} (Cardinal.mk_out κ')).trans
          (hκ'eq.trans (Cardinal.lift_id'.{v, w} #I).symm))
    let e : J ≃ I := (Cardinal.lift_mk_eq'.mp hm).some
    let instPreJ : Preorder J := Preorder.lift e
    have hdirJ : IsDirected J (· ≤ ·) := ⟨fun a b ↦
      let ⟨c, hac, hbc⟩ := directed_of (· ≤ ·) (e a) (e b)
      ⟨e.symm c, show e a ≤ e (e.symm c) by simpa using hac,
        show e b ≤ e (e.symm c) by simpa using hbc⟩⟩
    have hneJ : Nonempty J := ⟨e.symm (Classical.arbitrary I)⟩
    have hcardJ : #J ≤ κ := by simpa [J] using hκ'le
    have hunionJ : (⋃ j : J, (F (e j) : Set N)) = S.1 :=
      (e.surjective.iUnion_comp (fun i ↦ (F i : Set N))).trans hunion
    have ht := @h J instPreJ hdirJ hneJ hcardJ (fun j ↦ F (e j))
      (fun _ _ hle ↦ hmono hle) hunionJ
    exact @tendsto_atTop_of_equiv I J _ instPreJ ℝ _ (μ S) e (fun _ _ ↦ Iff.rfl)
      (fun i ↦ μ (F i)) ht

/-- Universe-lift invariance of `IsUpperKappaContinuous`. -/
@[simp]
theorem isUpperKappaContinuous_lift_iff (κ : Cardinal.{v}) (𝒜 : Set (Set N)) (μ : 𝒜 → ℝ) :
    IsUpperKappaContinuous (Cardinal.lift.{w} κ) 𝒜 μ ↔ IsUpperKappaContinuous κ 𝒜 μ :=
  forall_congr' fun S ↦ isUpperKappaContinuousAt_lift_iff κ 𝒜 μ S

/-- Universe-lift invariance of `IsLowerKappaContinuous`. -/
@[simp]
theorem isLowerKappaContinuous_lift_iff (κ : Cardinal.{v}) (𝒜 : Set (Set N)) (μ : 𝒜 → ℝ) :
    IsLowerKappaContinuous (Cardinal.lift.{w} κ) 𝒜 μ ↔ IsLowerKappaContinuous κ 𝒜 μ :=
  forall_congr' fun S ↦ isLowerKappaContinuousAt_lift_iff κ 𝒜 μ S

/-- Universe-lift invariance of `IsKappaContinuous`. -/
theorem isKappaContinuous_lift_iff (κ : Cardinal.{v}) (𝒜 : Set (Set N)) (μ : 𝒜 → ℝ) :
    IsKappaContinuous (Cardinal.lift.{w} κ) 𝒜 μ ↔ IsKappaContinuous κ 𝒜 μ := by
  simp [IsKappaContinuous]

/-- Universe-lift invariance of `IsKappaAdditive`. -/
theorem isKappaAdditive_lift_iff (h𝒜 : IsSetAlgebra 𝒜) (κ : Cardinal.{v}) (μ : 𝒜 → ℝ) :
    IsKappaAdditive h𝒜 (Cardinal.lift.{w} κ) μ ↔ IsKappaAdditive h𝒜 κ μ := by
  simp [IsKappaAdditive]

/-! ### Characterizations of $\kappa$-continuity and $\sigma$-additivity -/

namespace IsAdditiveSetFun

/-- An additive set function on an algebra of sets is upper `κ`-continuous if and only if it is
lower `κ`-continuous. -/
theorem isUpperKappaContinuous_iff_isLowerKappaContinuous {h𝒜 : IsSetAlgebra 𝒜} {μ : 𝒜 → ℝ}
    (hμ : IsAdditiveSetFun h𝒜 μ) (κ : Cardinal.{v}) :
    IsUpperKappaContinuous κ 𝒜 μ ↔ IsLowerKappaContinuous κ 𝒜 μ := by
  constructor
  · intro hup S I _ _ _ hI F hmono hunion
    let S_c : 𝒜 := ⟨S.1ᶜ, h𝒜.compl_mem S.2⟩
    let F_c : I → 𝒜 := fun i ↦ ⟨(F i : Set N)ᶜ, h𝒜.compl_mem (F i).2⟩
    have hinter : (⋂ i, (F_c i : Set N)) = S_c.1 := by
      simp only [F_c, S_c, ← Set.compl_iUnion, hunion]
    have ht := hup S_c I hI F_c (fun _ _ hij ↦ Set.compl_subset_compl.mpr (hmono hij)) hinter
    have hval : ∀ i, μ (F i) = μ ⟨Set.univ, h𝒜.univ_mem⟩ - μ (F_c i) := fun i ↦ by
      have hc := hμ.apply_compl_eq_sub (F i).2; dsimp only [F_c]; linarith
    have hSval : μ S = μ ⟨Set.univ, h𝒜.univ_mem⟩ - μ S_c := by
      have hc := hμ.apply_compl_eq_sub S.2; dsimp only [S_c]; linarith
    simp_rw [hval, hSval]; exact tendsto_const_nhds.sub ht
  · intro hlow S I _ _ _ hI F hanti hinter
    let S_c : 𝒜 := ⟨S.1ᶜ, h𝒜.compl_mem S.2⟩
    let F_c : I → 𝒜 := fun i ↦ ⟨(F i : Set N)ᶜ, h𝒜.compl_mem (F i).2⟩
    have hunion : (⋃ i, (F_c i : Set N)) = S_c.1 := by
      simp only [F_c, S_c, ← Set.compl_iInter, hinter]
    have ht := hlow S_c I hI F_c (fun _ _ hij ↦ Set.compl_subset_compl.mpr (hanti hij)) hunion
    have hval : ∀ i, μ (F i) = μ ⟨Set.univ, h𝒜.univ_mem⟩ - μ (F_c i) := fun i ↦ by
      have hc := hμ.apply_compl_eq_sub (F i).2; dsimp only [F_c]; linarith
    have hSval : μ S = μ ⟨Set.univ, h𝒜.univ_mem⟩ - μ S_c := by
      have hc := hμ.apply_compl_eq_sub S.2; dsimp only [S_c]; linarith
    simp_rw [hval, hSval]; exact tendsto_const_nhds.sub ht

/-- An additive set function on an algebra of sets is `κ`-continuous if and only if it is upper
`κ`-continuous at `∅`. -/
theorem isKappaContinuous_iff_isUpperKappaContinuousAt_empty {h𝒜 : IsSetAlgebra 𝒜} {μ : 𝒜 → ℝ}
    (hμ : IsAdditiveSetFun h𝒜 μ) (κ : Cardinal.{v}) :
    IsKappaContinuous κ 𝒜 μ ↔ IsUpperKappaContinuousAt κ 𝒜 μ ⟨∅, h𝒜.empty_mem⟩ := by
  refine ⟨fun h ↦ h.1 ⟨∅, h𝒜.empty_mem⟩, fun hemp ↦ ?_⟩
  have hup : IsUpperKappaContinuous κ 𝒜 μ := by
    intro S I _ _ _ hI F hanti hinter
    let G : I → 𝒜 := fun i ↦ ⟨(F i : Set N) \ S.1, h𝒜.sdiff_mem (F i).2 S.2⟩
    have hG_inter : (⋂ i, (G i : Set N)) = ∅ := by
      ext x
      simp only [G, Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_forall,
        not_and, Classical.not_not]
      by_cases hxS : x ∈ S.1
      · exact ⟨Classical.arbitrary I, fun _ ↦ hxS⟩
      · obtain ⟨i, hi⟩ := not_forall.mp (Set.mem_iInter.not.mp (hinter.symm ▸ hxS))
        exact ⟨i, fun hxi ↦ (hi hxi).elim⟩
    have ht := hemp I hI G (fun _ _ hij ↦ Set.sdiff_subset_sdiff_left (hanti hij)) hG_inter
    rw [hμ.apply_empty_eq_zero] at ht
    have hval : ∀ i, μ (F i) = μ S + μ (G i) := fun i ↦ by
      have hsdiff := hμ.apply_sdiff_eq_sub (F i).2 S.2 (hinter ▸ Set.iInter_subset _ i)
      dsimp only [G]; linarith
    simp_rw [hval]; simpa using tendsto_const_nhds.add ht
  exact ⟨hup, (hμ.isUpperKappaContinuous_iff_isLowerKappaContinuous κ).mp hup⟩

/-- An additive set function on an algebra of sets is `κ`-continuous if and only if it is lower
`κ`-continuous at `Set.univ`. -/
theorem isKappaContinuous_iff_isLowerKappaContinuousAt_univ {h𝒜 : IsSetAlgebra 𝒜} {μ : 𝒜 → ℝ}
    (hμ : IsAdditiveSetFun h𝒜 μ) (κ : Cardinal.{v}) :
    IsKappaContinuous κ 𝒜 μ ↔ IsLowerKappaContinuousAt κ 𝒜 μ ⟨Set.univ, h𝒜.univ_mem⟩ := by
  rw [hμ.isKappaContinuous_iff_isUpperKappaContinuousAt_empty]
  constructor
  · intro hemp I _ _ _ hI F hmono hunion
    let G : I → 𝒜 := fun i ↦ ⟨(F i : Set N)ᶜ, h𝒜.compl_mem (F i).2⟩
    have ht := hemp I hI G (fun _ _ hij ↦ Set.compl_subset_compl.mpr (hmono hij))
      (by simp [G, ← Set.compl_iUnion, hunion])
    rw [hμ.apply_empty_eq_zero] at ht
    have hval : ∀ i, μ (F i) = μ ⟨Set.univ, h𝒜.univ_mem⟩ - μ (G i) := fun i ↦ by
      have hc := hμ.apply_compl_eq_sub (F i).2; dsimp only [G]; linarith
    simp_rw [hval]; simpa using tendsto_const_nhds.sub ht
  · intro huniv I _ _ _ hI F hanti hinter
    let G : I → 𝒜 := fun i ↦ ⟨(F i : Set N)ᶜ, h𝒜.compl_mem (F i).2⟩
    have ht := huniv I hI G (fun _ _ hij ↦ Set.compl_subset_compl.mpr (hanti hij))
      (by simp [G, ← Set.compl_iInter, hinter])
    have hval : ∀ i, μ (F i) = μ ⟨Set.univ, h𝒜.univ_mem⟩ - μ (G i) := fun i ↦ by
      have hc := hμ.apply_compl_eq_sub (F i).2; dsimp only [G]; linarith
    simp_rw [hval, hμ.apply_empty_eq_zero]
    simpa using (tendsto_const_nhds (x := μ ⟨Set.univ, h𝒜.univ_mem⟩)).sub ht

/-- An additive set function on an algebra of sets is `ℵ₀`-continuous if and only if it is
`σ`-additive (`IsSigmaAdditiveSetFun`). -/
theorem isKappaContinuous_aleph0_iff_isSigmaAdditiveSetFun {h𝒜 : IsSetAlgebra 𝒜} {μ : 𝒜 → ℝ}
    (hμ : IsAdditiveSetFun h𝒜 μ) :
    IsKappaContinuous (ℵ₀ : Cardinal.{v}) 𝒜 μ ↔ IsSigmaAdditiveSetFun h𝒜 μ := by
  constructor
  · intro hκ
    refine ⟨hμ, fun f hf hdisj hU ↦ ?_⟩
    let I := ULift.{v} (Finset ℕ)
    let instPreI : Preorder I := Preorder.lift ULift.down
    have hdirI : IsDirected I (· ≤ ·) :=
      ⟨fun a b ↦ ⟨ULift.up (a.down ∪ b.down), Finset.subset_union_left, Finset.subset_union_right⟩⟩
    have hneI : Nonempty I := ⟨ULift.up ∅⟩
    have hcardI : #I ≤ (ℵ₀ : Cardinal.{v}) := by rw [Cardinal.mk_uLift]; simp
    let F : I → 𝒜 := fun s ↦ ⟨⋃ n ∈ s.down, f n, h𝒜.biUnion_mem s.down (fun n _ ↦ hf n)⟩
    have hunion : (⋃ s : I, (F s : Set N)) = ⋃ n, f n := by
      ext x; simp only [F, Set.mem_iUnion]
      exact ⟨fun ⟨_, n, _, hxn⟩ ↦ ⟨n, hxn⟩, fun ⟨n, hxn⟩ ↦ ⟨ULift.up {n}, n, by simp, hxn⟩⟩
    have ht := @hκ.2 ⟨⋃ n, f n, hU⟩ I instPreI hdirI hneI hcardI F
      (fun _ _ hab ↦ Set.biUnion_mono hab (fun _ _ ↦ Subset.rfl)) hunion
    have hF_val : ∀ s : Finset ℕ, μ (F (ULift.up s)) = ∑ n ∈ s, μ ⟨f n, hf n⟩ := by
      intro s
      have hdisj_s : (s : Set ℕ).PairwiseDisjoint f := fun i _ j _ hij ↦ hdisj hij
      simpa [F] using hμ.apply_biUnion_finset_coe s (fun n ↦ ⟨f n, hf n⟩) hdisj_s
    have hup : Tendsto (ULift.up : Finset ℕ → I) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b.down, fun _ ha ↦ ha⟩
    rw [HasSum, SummationFilter.unconditional_filter]
    simpa only [Function.comp_def, hF_val] using ht.comp hup
  · intro hσ
    rw [hμ.isKappaContinuous_iff_isUpperKappaContinuousAt_empty]
    intro I _ _ _ hI F hanti hinter
    rw [hμ.apply_empty_eq_zero]
    by_contra hnot
    rw [Metric.tendsto_nhds] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hex_bad : ∀ i : I, ∃ j : I, i ≤ j ∧ ε ≤ |μ (F j)| := fun i ↦ by
      obtain ⟨j, hij, hj⟩ := Filter.frequently_atTop.mp hfreq i
      rw [Real.dist_eq, sub_zero] at hj; exact ⟨j, hij, hj⟩
    have hcount : Countable I := Cardinal.mk_le_aleph0_iff.mp hI
    obtain ⟨e, he⟩ := exists_surjective_nat I
    let step : ℕ → I := fun n ↦
      Nat.rec ((hex_bad (e 0)).choose)
        (fun m prev ↦ (hex_bad (directed_of (· ≤ ·) prev (e (m + 1))).choose).choose) n
    have hstep_mono : Monotone step := monotone_nat_of_le_succ fun m ↦
      ((directed_of (· ≤ ·) (step m) (e (m + 1))).choose_spec.1).trans (hex_bad _).choose_spec.1
    have hstep_cofinal : ∀ m, e m ≤ step m := fun m ↦ by
      cases m with
      | zero => exact (hex_bad (e 0)).choose_spec.1
      | succ m =>
        exact ((directed_of (· ≤ ·) (step m) (e (m + 1))).choose_spec.2).trans
          (hex_bad _).choose_spec.1
    have hstep_eps : ∀ m, ε ≤ |μ (F (step m))| := fun m ↦ by
      cases m <;> exact (hex_bad _).choose_spec.2
    have hinter_seq : (⋂ m : ℕ, (F (step m) : Set N)) = ∅ := by
      apply Set.Subset.antisymm _ (Set.empty_subset _)
      have hinter' : (⋂ i, (F i : Set N)) = ∅ := hinter
      rw [← hinter']; intro x hx; rw [Set.mem_iInter] at hx ⊢
      intro i; obtain ⟨m, rfl⟩ := he i; exact hanti (hstep_cofinal m) (hx m)
    let D : ℕ → Set N := fun m ↦ (F (step m) : Set N) \ (F (step (m + 1)) : Set N)
    have hD_mem : ∀ m, D m ∈ 𝒜 := fun m ↦ h𝒜.sdiff_mem (F (step m)).2 (F (step (m + 1))).2
    have hD_disj : Pairwise (Disjoint on D) := by
      intro m₁ m₂ hm
      wlog hlt : m₁ < m₂ generalizing m₁ m₂
      · exact (this hm.symm (lt_of_le_of_ne (le_of_not_gt hlt) hm.symm)).symm
      exact Set.disjoint_left.mpr fun x hx1 hx2 ↦
        hx1.2 (hanti (hstep_mono (Nat.succ_le_of_lt hlt)) hx2.1)
    have hD_union : (⋃ m, D m) = (F (step 0) : Set N) := by
      ext x; simp only [D, Set.mem_iUnion, Set.mem_sdiff]
      refine ⟨fun ⟨m, hxm, _⟩ ↦ hanti (hstep_mono (Nat.zero_le m)) hxm, fun hx0 ↦ ?_⟩
      have hxnot : x ∉ ⋂ m, (F (step m) : Set N) := by simp [hinter_seq]
      rw [Set.mem_iInter, not_forall] at hxnot
      classical
      let k := Nat.find hxnot
      have hk_spec : x ∉ (F (step k) : Set N) := Nat.find_spec hxnot
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hk_spec (hk0 ▸ hx0)
      refine ⟨k - 1, ?_, by simpa [Nat.sub_add_cancel hk_pos] using hk_spec⟩
      by_contra hxk1; exact Nat.find_min hxnot (Nat.sub_lt hk_pos Nat.zero_lt_one) hxk1
    have hU_mem : (⋃ m, D m) ∈ 𝒜 := hD_union.symm ▸ (F (step 0)).2
    have hhasSum := (hσ.2 D hD_mem hD_disj hU_mem).tendsto_sum_nat
    have hsum_eq : ∀ m, ∑ k ∈ Finset.range m, μ ⟨D k, hD_mem k⟩ =
        μ (F (step 0)) - μ (F (step m)) := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        have hd := hμ.apply_sdiff_eq_sub (F (step m)).2 (F (step (m + 1))).2
          (hanti (hstep_mono (Nat.le_succ m)))
        have heqD : (⟨D m, hD_mem m⟩ : 𝒜) =
            ⟨(F (step m) : Set N) \ (F (step (m + 1)) : Set N),
              h𝒜.sdiff_mem (F (step m)).2 (F (step (m + 1))).2⟩ := rfl
        rw [heqD, hd]; ring
    have heqU : (⟨⋃ m, D m, hU_mem⟩ : 𝒜) = F (step 0) := Subtype.ext hD_union
    rw [heqU] at hhasSum; simp_rw [hsum_eq] at hhasSum
    have ht0 : Tendsto (fun m ↦ μ (F (step m))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := μ (F (step 0)))).sub hhasSum
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp ht0) ε hε
    have hlt := hM M le_rfl; rw [Real.dist_eq, sub_zero] at hlt; linarith [hstep_eps M]

/-- Sequential partial-sum form of the equivalence between `ℵ₀`-continuity and `σ`-additivity for
additive set functions on an algebra of sets. -/
theorem isKappaContinuous_aleph0_iff_tendsto_range {h𝒜 : IsSetAlgebra 𝒜} {μ : 𝒜 → ℝ}
    (hμ : IsAdditiveSetFun h𝒜 μ) :
    IsKappaContinuous (ℵ₀ : Cardinal.{v}) 𝒜 μ ↔
      ∀ (f : ℕ → Set N) (hf : ∀ n, f n ∈ 𝒜),
        Pairwise (Disjoint on f) →
        ∀ (hU : (⋃ n, f n) ∈ 𝒜),
          Tendsto (fun m ↦ ∑ n ∈ Finset.range m, μ ⟨f n, hf n⟩)
            atTop (𝓝 (μ ⟨⋃ n, f n, hU⟩)) := by
  rw [hμ.isKappaContinuous_aleph0_iff_isSigmaAdditiveSetFun,
    isSigmaAdditiveSetFun_iff_tendsto_range]
  exact and_iff_right hμ

end IsAdditiveSetFun

/-- Every set function `μ : 𝒜 → ℝ` is unconditionally lower `κ`-continuous at `∅` for every
cardinal `κ`, since any union `⋃ i, F i = ∅` forces `F i = ∅` for every `i`. -/
theorem isLowerKappaContinuousAt_empty (κ : Cardinal.{v}) (𝒜 : Set (Set N)) (μ : 𝒜 → ℝ)
    (hempty : ∅ ∈ 𝒜) :
    IsLowerKappaContinuousAt κ 𝒜 μ ⟨∅, hempty⟩ := by
  intro I _ _ _ _ F _ hunion
  have hunion' : (⋃ i, (F i : Set N)) = ∅ := hunion
  have hF : ∀ i, F i = ⟨∅, hempty⟩ := fun i ↦ by
    ext x
    have hsub : (F i : Set N) ⊆ ∅ := hunion' ▸ Set.subset_iUnion (fun j ↦ (F j : Set N)) i
    simpa using @hsub x
  simp_rw [hF]; exact tendsto_const_nhds

end SetAlgebraAndSetFunctions

/-! ### Bounded charges and $\kappa$-additive submodules -/

section BoundedCharges

variable {N : Type u}

/-- The space $\mathrm{ba}(\mathcal{A})$ of bounded finitely additive real-valued set functions on a
family of sets `𝒜 : Set (Set N)`. -/
@[ext]
structure BoundedCharge (𝒜 : Set (Set N)) where
  /-- Underlying real-valued set function on `𝒜`. -/
  toFun : 𝒜 → ℝ
  /-- Vanishing at the empty set whenever `∅ ∈ 𝒜`. -/
  map_empty' : ∀ h : ∅ ∈ 𝒜, toFun ⟨∅, h⟩ = 0
  /-- Finite additivity on disjoint pairs whose union lies in `𝒜`. -/
  map_union_disjoint' :
    ∀ ⦃S T : Set N⦄ (hS : S ∈ 𝒜) (hT : T ∈ 𝒜) (hST : S ∪ T ∈ 𝒜),
      Disjoint S T → toFun ⟨S ∪ T, hST⟩ = toFun ⟨S, hS⟩ + toFun ⟨T, hT⟩
  /-- Uniform boundedness on `𝒜`. -/
  bdd' : ∃ M : ℝ, ∀ S : 𝒜, |toFun S| ≤ M

namespace BoundedCharge

variable {𝒜 : Set (Set N)}

/-- `FunLike` instance coercing a `BoundedCharge 𝒜` to a function `𝒜 → ℝ`. -/
instance instFunLike : FunLike (BoundedCharge 𝒜) 𝒜 ℝ where
  coe := BoundedCharge.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Coercion of `BoundedCharge.toFun` agrees with `⇑μ`. -/
@[simp, grind =]
theorem toFun_eq_coe (μ : BoundedCharge 𝒜) : μ.toFun = ⇑μ := rfl

/-- Evaluation of `BoundedCharge.mk` on a set. -/
@[simp, grind =]
theorem coe_mk (f : 𝒜 → ℝ) (h0 hu hbdd) : ⇑(BoundedCharge.mk f h0 hu hbdd) = f := rfl

/-- A `BoundedCharge` vanishes on `∅`. -/
@[simp, grind =]
theorem apply_empty (μ : BoundedCharge 𝒜) (h : ∅ ∈ 𝒜) : μ ⟨∅, h⟩ = 0 := μ.map_empty' h

/-- Disjoint binary union additivity for a `BoundedCharge`. -/
theorem apply_union_disjoint (μ : BoundedCharge 𝒜) {S T : Set N}
    (hS : S ∈ 𝒜) (hT : T ∈ 𝒜) (hST : S ∪ T ∈ 𝒜) (hdisj : Disjoint S T) :
    μ ⟨S ∪ T, hST⟩ = μ ⟨S, hS⟩ + μ ⟨T, hT⟩ :=
  μ.map_union_disjoint' hS hT hST hdisj

/-- Every `BoundedCharge` is a bounded set function (`IsBoundedSetFun`). -/
theorem isBoundedSetFun (μ : BoundedCharge 𝒜) : IsBoundedSetFun ⇑μ := μ.bdd'

/-- On an algebra of sets `𝒜`, every `BoundedCharge 𝒜` is finitely additive (`IsAdditiveSetFun`). -/
theorem isAdditiveSetFun (h𝒜 : IsSetAlgebra 𝒜) (μ : BoundedCharge 𝒜) :
    IsAdditiveSetFun h𝒜 ⇑μ :=
  fun _ _ hS hT hdisj ↦ μ.map_union_disjoint' hS hT (h𝒜.union_mem hS hT) hdisj

/-- Construct a `BoundedCharge 𝒜` on an algebra of sets from `IsAdditiveSetFun` and
`IsBoundedSetFun`. -/
def ofIsAdditiveSetFun (h𝒜 : IsSetAlgebra 𝒜) (μ : 𝒜 → ℝ)
    (hadd : IsAdditiveSetFun h𝒜 μ) (hbdd : IsBoundedSetFun μ) : BoundedCharge 𝒜 where
  toFun := μ
  map_empty' _ := hadd.apply_empty_eq_zero
  map_union_disjoint' _ _ hS hT _ hdisj := hadd hS hT hdisj
  bdd' := hbdd

/-- Evaluation of `BoundedCharge.ofIsAdditiveSetFun`. -/
@[simp, grind =]
theorem ofIsAdditiveSetFun_apply (h𝒜 : IsSetAlgebra 𝒜) (μ : 𝒜 → ℝ)
    (hadd : IsAdditiveSetFun h𝒜 μ) (hbdd : IsBoundedSetFun μ) (S : 𝒜) :
    ofIsAdditiveSetFun h𝒜 μ hadd hbdd S = μ S := rfl

/-- Zero bounded charge on `𝒜`. -/
instance instZero : Zero (BoundedCharge 𝒜) where
  zero := ⟨0, fun _ ↦ rfl, fun _ _ _ _ _ _ ↦ by simp, ⟨0, fun _ ↦ by simp⟩⟩

/-- Evaluation of the zero bounded charge. -/
@[simp, grind =]
theorem zero_apply (S : 𝒜) : (0 : BoundedCharge 𝒜) S = 0 := rfl

/-- Function coercion of the zero bounded charge. -/
@[simp]
theorem coe_zero : ⇑(0 : BoundedCharge 𝒜) = 0 := rfl

/-- Pointwise sum of two bounded charges on `𝒜`. -/
instance instAdd : Add (BoundedCharge 𝒜) where
  add μ ν :=
    { toFun := fun S ↦ μ S + ν S
      map_empty' := fun h ↦ by simp [μ.apply_empty h, ν.apply_empty h]
      map_union_disjoint' := fun _ _ hS hT hST hd ↦ by
        rw [μ.apply_union_disjoint hS hT hST hd, ν.apply_union_disjoint hS hT hST hd]; ring
      bdd' := by
        obtain ⟨M₁, hM₁⟩ := μ.bdd'; obtain ⟨M₂, hM₂⟩ := ν.bdd'
        exact ⟨M₁ + M₂, fun S ↦ (abs_add_le _ _).trans (add_le_add (hM₁ S) (hM₂ S))⟩ }

/-- Pointwise evaluation of the sum of two bounded charges. -/
@[simp, grind =]
theorem add_apply (μ ν : BoundedCharge 𝒜) (S : 𝒜) : (μ + ν) S = μ S + ν S := rfl

/-- Function coercion of the sum of two bounded charges. -/
@[simp]
theorem coe_add (μ ν : BoundedCharge 𝒜) : ⇑(μ + ν) = ⇑μ + ⇑ν := rfl

/-- Pointwise negation of a bounded charge on `𝒜`. -/
instance instNeg : Neg (BoundedCharge 𝒜) where
  neg μ :=
    { toFun := fun S ↦ -μ S
      map_empty' := fun h ↦ by simp [μ.apply_empty h]
      map_union_disjoint' := fun _ _ hS hT hST hd ↦ by
        rw [μ.apply_union_disjoint hS hT hST hd]; ring
      bdd' := by obtain ⟨M, hM⟩ := μ.bdd'; exact ⟨M, fun S ↦ by simpa using hM S⟩ }

/-- Pointwise evaluation of the negation of a bounded charge. -/
@[simp, grind =]
theorem neg_apply (μ : BoundedCharge 𝒜) (S : 𝒜) : (-μ) S = -μ S := rfl

/-- Function coercion of the negation of a bounded charge. -/
@[simp]
theorem coe_neg (μ : BoundedCharge 𝒜) : ⇑(-μ) = -⇑μ := rfl

/-- Pointwise difference of two bounded charges on `𝒜`. -/
instance instSub : Sub (BoundedCharge 𝒜) where
  sub μ ν := μ + -ν

/-- Pointwise evaluation of the difference of two bounded charges. -/
@[simp, grind =]
theorem sub_apply (μ ν : BoundedCharge 𝒜) (S : 𝒜) : (μ - ν) S = μ S - ν S :=
  (sub_eq_add_neg (μ S) (ν S)).symm

/-- Function coercion of the difference of two bounded charges. -/
@[simp]
theorem coe_sub (μ ν : BoundedCharge 𝒜) : ⇑(μ - ν) = ⇑μ - ⇑ν := by
  ext S; exact sub_apply μ ν S

/-- Scalar multiplication on `BoundedCharge 𝒜` by `ℝ`. -/
instance instSMulReal : SMul ℝ (BoundedCharge 𝒜) where
  smul c μ :=
    { toFun := fun S ↦ c * μ S
      map_empty' := fun h ↦ by simp [μ.apply_empty h]
      map_union_disjoint' := fun _ _ hS hT hST hd ↦ by
        rw [μ.apply_union_disjoint hS hT hST hd]; ring
      bdd' := by
        obtain ⟨M, hM⟩ := μ.bdd'
        refine ⟨|c| * max M 0, fun S ↦ ?_⟩
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((hM S).trans (le_max_left _ _)) (abs_nonneg c) }

/-- Pointwise evaluation of scalar multiplication on `BoundedCharge 𝒜`. -/
@[simp, grind =]
theorem smul_apply (c : ℝ) (μ : BoundedCharge 𝒜) (S : 𝒜) : (c • μ) S = c * μ S := rfl

/-- Function coercion of scalar multiplication on `BoundedCharge 𝒜`. -/
@[simp]
theorem coe_smul (c : ℝ) (μ : BoundedCharge 𝒜) : ⇑(c • μ) = c • ⇑μ := rfl

/-- Additive commutative group structure on `BoundedCharge 𝒜`. -/
instance instAddCommGroup : AddCommGroup (BoundedCharge 𝒜) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; simp
  sub_eq_add_neg _ _ := rfl
  add_comm _ _ := by ext; simp [add_comm]

/-- Real vector space structure on `BoundedCharge 𝒜`. -/
instance instModuleReal : Module ℝ (BoundedCharge 𝒜) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

/-- Bridge from `BoundedCharge 𝒜` on an algebra of sets `𝒜` to `MeasureTheory.AddContent ℝ 𝒜`
(extended by `0` outside `𝒜`). -/
noncomputable def toAddContent (h𝒜 : IsSetAlgebra 𝒜) (μ : BoundedCharge 𝒜) :
    AddContent ℝ 𝒜 :=
  h𝒜.isSetRing.addContent_of_union
    (fun S ↦ @dite ℝ (S ∈ 𝒜) (Classical.propDecidable _) (fun hS ↦ μ ⟨S, hS⟩) (fun _ ↦ 0))
    (by classical simp [h𝒜.empty_mem])
    (fun {S T} hS hT hdisj ↦ by
      classical
      have hST : S ∪ T ∈ 𝒜 := h𝒜.union_mem hS hT
      simp [hS, hT, hST, μ.apply_union_disjoint hS hT hST hdisj])

/-- Evaluation of `BoundedCharge.toAddContent` on a set `S ∈ 𝒜`. -/
@[simp, grind =]
theorem toAddContent_apply (h𝒜 : IsSetAlgebra 𝒜) (μ : BoundedCharge 𝒜) {S : Set N} (hS : S ∈ 𝒜) :
    μ.toAddContent h𝒜 S = μ ⟨S, hS⟩ := by
  change @dite ℝ (S ∈ 𝒜) (Classical.propDecidable _) (fun h ↦ μ ⟨S, h⟩) (fun _ ↦ 0) = μ ⟨S, hS⟩
  exact dite_eq_left hS

/-- The Dirac point-mass bounded charge $\delta_x \in \mathrm{ba}(\mathcal{A})$ concentrated at
`x : N`. -/
noncomputable def dirac (𝒜 : Set (Set N)) (x : N) : BoundedCharge 𝒜 where
  toFun S := S.1.indicator (fun _ ↦ (1 : ℝ)) x
  map_empty' _ := by simp
  map_union_disjoint' S T _ _ _ hdisj :=
    congrFun (Set.indicator_union_of_disjoint hdisj (fun _ ↦ (1 : ℝ))) x
  bdd' := ⟨1, fun S ↦ by by_cases hx : x ∈ S.1 <;> simp [hx]⟩

/-- Definitional unfolding of `BoundedCharge.dirac`. -/
theorem dirac_def (𝒜 : Set (Set N)) (x : N) (S : 𝒜) :
    dirac 𝒜 x S = S.1.indicator (fun _ ↦ (1 : ℝ)) x := rfl

/-- `BoundedCharge.dirac 𝒜 x` evaluates to `1` on sets containing `x`. -/
@[simp, grind =]
theorem dirac_apply_of_mem {𝒜 : Set (Set N)} {x : N} {S : 𝒜} (hx : x ∈ S.1) :
    dirac 𝒜 x S = 1 := by simp [dirac_def, hx]

/-- `BoundedCharge.dirac 𝒜 x` evaluates to `0` on sets not containing `x`. -/
@[simp, grind =]
theorem dirac_apply_of_notMem {𝒜 : Set (Set N)} {x : N} {S : 𝒜} (hx : x ∉ S.1) :
    dirac 𝒜 x S = 0 := by simp [dirac_def, hx]

/-- Every Dirac charge satisfies `|dirac 𝒜 x S| ≤ 1`. -/
theorem abs_dirac_le_one {𝒜 : Set (Set N)} (x : N) (S : 𝒜) :
    |dirac 𝒜 x S| ≤ 1 := by by_cases hx : x ∈ S.1 <;> simp [hx]

end BoundedCharge

/-- The linear subspace $\mathrm{ca}(\mathcal{A}) \subseteq \mathrm{ba}(\mathcal{A})$ of bounded
`σ`-additive real-valued set functions on an algebra of sets `𝒜`. -/
def countablyAdditiveSubmodule {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜) :
    Submodule ℝ (BoundedCharge 𝒜) where
  carrier := {μ | IsSigmaAdditiveSetFun h𝒜 ⇑μ}
  zero_mem' := ⟨fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  add_mem' {μ ν} hμ hν :=
    ⟨fun S T hS hT hd ↦ by
        simp only [BoundedCharge.add_apply, hμ.1 hS hT hd, hν.1 hS hT hd]; ring,
      fun f hf hdisj hU ↦ (hμ.2 f hf hdisj hU).add (hν.2 f hf hdisj hU)⟩
  smul_mem' c {μ} hμ :=
    ⟨fun S T hS hT hd ↦ by simp only [BoundedCharge.smul_apply, hμ.1 hS hT hd]; ring,
      fun f hf hdisj hU ↦ (hμ.2 f hf hdisj hU).mul_left c⟩

/-- Membership in `countablyAdditiveSubmodule h𝒜`. -/
@[simp, grind =]
theorem mem_countablyAdditiveSubmodule_iff {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : BoundedCharge 𝒜) :
    μ ∈ countablyAdditiveSubmodule h𝒜 ↔ IsSigmaAdditiveSetFun h𝒜 ⇑μ := Iff.rfl

/-- The linear subspace $\mathrm{ba}^\kappa(\mathcal{A}) \subseteq \mathrm{ba}(\mathcal{A})$ of
bounded `κ`-additive real-valued set functions on an algebra of sets `𝒜`. -/
def kappaAdditiveSubmodule (κ : Cardinal.{v}) {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜) :
    Submodule ℝ (BoundedCharge 𝒜) where
  carrier := {μ | IsKappaAdditive h𝒜 κ ⇑μ}
  zero_mem' :=
    ⟨fun _ _ _ _ _ ↦ by simp,
      ⟨fun _ _ _ _ _ _ _ _ _ ↦ tendsto_const_nhds,
        fun _ _ _ _ _ _ _ _ _ ↦ tendsto_const_nhds⟩⟩
  add_mem' {μ ν} hμ hν :=
    ⟨fun S T hS hT hd ↦ by
        simp only [BoundedCharge.add_apply, hμ.1 hS hT hd, hν.1 hS hT hd]; ring,
      ⟨fun S I _ _ _ hI F hanti hinter ↦
          (hμ.2.1 S I hI F hanti hinter).add (hν.2.1 S I hI F hanti hinter),
        fun S I _ _ _ hI F hmono hunion ↦
          (hμ.2.2 S I hI F hmono hunion).add (hν.2.2 S I hI F hmono hunion)⟩⟩
  smul_mem' c {μ} hμ :=
    ⟨fun S T hS hT hd ↦ by simp only [BoundedCharge.smul_apply, hμ.1 hS hT hd]; ring,
      ⟨fun S I _ _ _ hI F hanti hinter ↦ (hμ.2.1 S I hI F hanti hinter).const_mul c,
        fun S I _ _ _ hI F hmono hunion ↦ (hμ.2.2 S I hI F hmono hunion).const_mul c⟩⟩

/-- Membership in `kappaAdditiveSubmodule κ h𝒜`. -/
@[simp, grind =]
theorem mem_kappaAdditiveSubmodule_iff (κ : Cardinal.{v}) {𝒜 : Set (Set N)}
    (h𝒜 : IsSetAlgebra 𝒜) (μ : BoundedCharge 𝒜) :
    μ ∈ kappaAdditiveSubmodule κ h𝒜 ↔ IsKappaAdditive h𝒜 κ ⇑μ := Iff.rfl

/-- At `κ = ℵ₀`, $\mathrm{ba}^{\aleph_0}(\mathcal{A}) = \mathrm{ca}(\mathcal{A})$. -/
@[simp]
theorem kappaAdditiveSubmodule_aleph0_eq {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜) :
    kappaAdditiveSubmodule (ℵ₀ : Cardinal.{v}) h𝒜 = countablyAdditiveSubmodule h𝒜 := by
  ext μ
  simp only [mem_kappaAdditiveSubmodule_iff, mem_countablyAdditiveSubmodule_iff,
    isKappaAdditive_iff, (μ.isAdditiveSetFun h𝒜).isKappaContinuous_aleph0_iff_isSigmaAdditiveSetFun,
    and_iff_right (μ.isAdditiveSetFun h𝒜)]

/-- Antitone monotonicity of `kappaAdditiveSubmodule` in `κ`. -/
theorem kappaAdditiveSubmodule_anti {κ₁ κ₂ : Cardinal.{v}} (hκ : κ₁ ≤ κ₂)
    {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜) :
    kappaAdditiveSubmodule κ₂ h𝒜 ≤ kappaAdditiveSubmodule κ₁ h𝒜 :=
  fun _ hμ ↦ hμ.anti hκ

/-- Every Dirac charge `BoundedCharge.dirac 𝒜 x` belongs to `kappaAdditiveSubmodule κ h𝒜` for
every cardinal `κ`. -/
theorem BoundedCharge.dirac_mem_kappaAdditiveSubmodule (κ : Cardinal.{v}) {𝒜 : Set (Set N)}
    (h𝒜 : IsSetAlgebra 𝒜) (x : N) :
    BoundedCharge.dirac 𝒜 x ∈ kappaAdditiveSubmodule κ h𝒜 := by
  rw [mem_kappaAdditiveSubmodule_iff]
  have hadd := (BoundedCharge.dirac 𝒜 x).isAdditiveSetFun h𝒜
  refine ⟨hadd, (hadd.isKappaContinuous_iff_isUpperKappaContinuousAt_empty κ).mpr ?_⟩
  intro I _ _ _ _ F hanti hinter
  have hxnot : x ∉ ⋂ i : I, (F i : Set N) := by simp [hinter]
  obtain ⟨i₀, hi₀⟩ := not_forall.mp (Set.mem_iInter.not.mp hxnot)
  rw [BoundedCharge.dirac_apply_of_notMem (Set.notMem_empty x)]
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Filter.eventually_ge_atTop i₀] with i hi
  exact BoundedCharge.dirac_apply_of_notMem fun hxi ↦ hi₀ (hanti hi hxi)

/-- On any `σ`-algebra (an algebra of sets closed under countable unions), every `σ`-additive
real-valued set function is automatically bounded (`IsBoundedSetFun`). -/
theorem IsSigmaAdditiveSetFun.isBoundedSetFun_of_iUnion_mem {𝒜 : Set (Set N)}
    (h𝒜 : IsSetAlgebra 𝒜) (hσ_alg : ∀ f : ℕ → Set N, (∀ n, f n ∈ 𝒜) → (⋃ n, f n) ∈ 𝒜)
    {μ : 𝒜 → ℝ} (hμ : IsSigmaAdditiveSetFun h𝒜 μ) :
    IsBoundedSetFun μ := by
  let mN : MeasurableSpace N := ⟨(· ∈ 𝒜), h𝒜.empty_mem, fun _ hs ↦ h𝒜.compl_mem hs, hσ_alg⟩
  let s : @SignedMeasure N mN :=
    @VectorMeasure.mk N mN ℝ _ _
      (fun S ↦ @dite ℝ (S ∈ 𝒜) (Classical.propDecidable _) (fun hS ↦ μ ⟨S, hS⟩) (fun _ ↦ 0))
      (by classical simp only [h𝒜.empty_mem, ↓reduceDIte]; exact hμ.1.apply_empty_eq_zero)
      (fun S hS ↦ by classical have hnot : S ∉ 𝒜 := hS; simp [hnot])
      (fun f hf hdisj ↦ by
        classical
        have hf' : ∀ n, f n ∈ 𝒜 := hf
        have hU : (⋃ n, f n) ∈ 𝒜 := hσ_alg f hf'
        have hfun : (fun n ↦ @dite ℝ (f n ∈ 𝒜) (Classical.propDecidable _)
            (fun h ↦ μ ⟨f n, h⟩) (fun _ ↦ 0)) =
            fun n ↦ μ ⟨f n, hf' n⟩ := funext fun n ↦ dite_eq_left (hf' n)
        have hUval : @dite ℝ ((⋃ n, f n) ∈ 𝒜) (Classical.propDecidable _)
            (fun h ↦ μ ⟨⋃ n, f n, h⟩) (fun _ ↦ 0) =
            μ ⟨⋃ n, f n, hU⟩ := dite_eq_left hU
        rw [hfun, hUval]; exact hμ.2 f hf' hdisj hU)
  refine ⟨(@SignedMeasure.totalVariation N mN s).real Set.univ, fun S ↦ ?_⟩
  have hle := @SignedMeasure.norm_le_totalVariation N mN s S.1
  have hs_val : s S.1 = μ S := dite_eq_left S.2
  rw [hs_val, Real.norm_eq_abs] at hle
  exact hle.trans (@measureReal_mono N mN (@SignedMeasure.totalVariation N mN s) S.1 Set.univ
    (Set.subset_univ S.1) (measure_ne_top _ _))

/-- On any `σ`-algebra, every `κ`-additive real-valued set function with `ℵ₀ ≤ κ` is automatically
bounded (`IsBoundedSetFun`). -/
theorem IsKappaAdditive.isBoundedSetFun_of_iUnion_mem {𝒜 : Set (Set N)}
    (h𝒜 : IsSetAlgebra 𝒜) (hσ_alg : ∀ f : ℕ → Set N, (∀ n, f n ∈ 𝒜) → (⋃ n, f n) ∈ 𝒜)
    {κ : Cardinal.{v}} (hκ : ℵ₀ ≤ κ) {μ : 𝒜 → ℝ} (hμ : IsKappaAdditive h𝒜 κ μ) :
    IsBoundedSetFun μ := by
  have hlift : IsKappaContinuous (Cardinal.lift.{v} (ℵ₀ : Cardinal.{0})) 𝒜 μ := by
    rw [Cardinal.lift_aleph0]; exact hμ.2.anti hκ
  have h0 : IsKappaContinuous (ℵ₀ : Cardinal.{0}) 𝒜 μ :=
    (isKappaContinuous_lift_iff.{u, 0, v} (ℵ₀ : Cardinal.{0}) 𝒜 μ).mp hlift
  exact ((hμ.1.isKappaContinuous_aleph0_iff_isSigmaAdditiveSetFun).mp
    h0).isBoundedSetFun_of_iUnion_mem h𝒜 hσ_alg

end BoundedCharges

end Papers.arxiv_2211_05843
