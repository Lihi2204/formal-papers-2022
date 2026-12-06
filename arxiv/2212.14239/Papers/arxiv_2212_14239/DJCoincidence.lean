module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mosarof Sarkar, Shubh N. Singh, "Green's
   relations and unit-regularity for semigroup of transformations whose characters are
   bijective", arXiv:2212.14239 (v1), https://arxiv.org/abs/2212.14239v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Stability
public import Papers.arxiv_2212_14239.GreensRelations

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Cardinal.Finite
import Papers.arxiv_2212_14239.DJSeparation

/-!
# Coincidence of Green's $\mathcal{D}$- and $\mathcal{J}$-Relations on $\mathcal{B}(X, \mathcal{P})$

This module formalizes the Section 4 $\mathcal{D} = \mathcal{J}$ coincidence criteria, cardinal
strata characterizations, consecutive-cardinal sufficient conditions, and complete resolution of
the closing Section 4 conjecture of Sarkar and Singh (`arXiv:2212.14239v1`) on the submonoid
$\mathcal{B}(X, \mathcal{P})$ (`Semigroup.bijectiveCharacterSubmonoid hP`):

1. **Finite-partition coincidence**:
   when the block index type $I$ is finite, $\mathcal{D} = \mathcal{J}$ holds on
   $\mathcal{B}(X, \mathcal{P})$ (`greenD_iff_greenJ_bijectiveCharacterSubmonoid_of_finite`,
   `greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_finite`,
   `greenD_eq_greenJ_bijectiveCharacterSubmonoid_of_finite`), proved at arbitrary block
   cardinalities via finite permutation orbits.
2. **Range partition $\mathcal{P}_f$, singleton blocks, and trivial partitions**:
   the pullback of $\mathcal{P}_f = \{f(P_i) : i \in I\}$ to the range $\mathrm{im}(f)$ is a
   partition (`isPartition_preimage_blockImagePartition`), and $\mathcal{D} = \mathcal{J}$ holds on
   $\mathcal{B}(X, \mathcal{P})$ whenever every block is a subsingleton
   (`greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_subsingleton_blocks`) or
   $\mathcal{P}$ is trivial
   (`greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_isTrivial`).
3. **Block-image cardinal strata and alternative $\mathcal{D}$-characterization**:
   the nonempty strata $I_\kappa^f = \{i \in I : |f(P_i)| = \kappa\}$ for $\kappa \le |X|$
   partition $I$ (`isPartition_blockImageCardIndexSet`), and $(f, g) \in \mathcal{D}$ holds if and
   only if $n_\kappa^f = n_\kappa^g$ for every cardinal $\kappa$
   (`greenD_bijectiveCharacterSubmonoid_iff_blockImageCardCount_eq`).
4. **Consecutive-cardinal conditions and exact $\mathcal{D} = \mathcal{J}$ criterion**:
   the unified sufficiency theorem establishing $D_f = J_f$ whenever all but finitely many block
   images $f(P_i)$ have cardinalities in a pair of consecutive cardinals $\{\kappa_1, \kappa_2\}$
   (`greenDClass_eq_greenJClass_of_areConsecutive_of_finite_compl`), its consequences when
   $n_\kappa^f = 0$ outside $\{\kappa_1, \kappa_2\}$
   (`greenDClass_eq_greenJClass_of_areConsecutive`) and when $n_\kappa^f = 0$ for all
   $\kappa \ge 3$ (`greenDClass_eq_greenJClass_of_blockImageCardCount_eq_zero_of_three_le`), and the
   necessary and sufficient condition
   $\mathcal{D} = \mathcal{J} \iff \{i \in I : |P_i| \ge 3\}\text{ is finite}$
   (`greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_iff`,
   `greenD_eq_greenJ_bijectiveCharacterSubmonoid_iff`).
5. **Closing Section 4 conjecture — positive theorem and unbounded-block counterexample**:
   the element-level statement `BijectiveCharacterGreenDJConjectureFor hP f` has unconditional
   sufficiency (`bijectiveCharacterGreenDJConjectureFor_iff_mp`) and holds whenever
   $\{i \in I : |P_i| \ge 3\}$ is finite
   (`bijectiveCharacterGreenDJConjectureFor_of_finite_atLeastThree`), whereas global necessity is
   refuted on $X = \Sigma_{n : \mathbb{N}} \mathrm{Fin}(n + 1)$ (`sigmaFinSuccPartition`) at $f = 1$
   via finite sublevel-set saturation (`greenDClass_eq_greenJClass_of_finite_blockImageCard_le`,
   `greenDClass_eq_greenJClass_one_sigmaFinSuccPartition`,
   `not_bijectiveCharacterGreenDJConjectureFor_one_sigmaFinSuccPartition`).
6. **Non-degenerate intended-domain benchmark on $\mathbb{N}$**:
   an explicit infinite, non-trivial, non-uniform partition `natOneThreeRestTwoPartition` of
   $\mathbb{N}$ with one block of cardinality $3$ and infinitely many blocks of cardinality $2$,
   witnessing `greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_iff` outside finite,
   trivial, and uniform regimes
   (`not_isTrivial_and_greenDSetoid_eq_greenJSetoid_natOneThreeRestTwoPartition`).

## Main declarations

All declarations below live in the `Papers.arxiv_2212_14239` namespace:

- `greenD_iff_greenJ_bijectiveCharacterSubmonoid_of_finite`,
  `greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_finite`,
  `greenD_eq_greenJ_bijectiveCharacterSubmonoid_of_finite`
- `isPartition_preimage_blockImagePartition`,
  `greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_subsingleton_blocks`,
  `greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_isTrivial`
- `isPartition_blockImageCardIndexSet`,
  `greenD_bijectiveCharacterSubmonoid_iff_blockImageCardCount_eq`
- `greenDClass_eq_greenJClass_of_areConsecutive_of_finite_compl`,
  `greenDClass_eq_greenJClass_of_areConsecutive`,
  `greenDClass_eq_greenJClass_of_blockImageCardCount_eq_zero_of_three_le`,
  `greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_finite_atLeastThree`,
  `greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_iff`,
  `greenD_eq_greenJ_bijectiveCharacterSubmonoid_iff`
- `BijectiveCharacterGreenDJConjectureFor`,
  `bijectiveCharacterGreenDJConjectureFor_iff_mp`,
  `bijectiveCharacterGreenDJConjectureFor_of_finite_atLeastThree`,
  `greenDClass_eq_greenJClass_of_finite_blockImageCard_le`,
  `sigmaFinSuccBlock`, `sigmaFinSuccPartition`, `card_sigmaFinSuccBlock`,
  `greenDClass_eq_greenJClass_one_sigmaFinSuccPartition`,
  `not_bijectiveCharacterGreenDJConjectureFor_one_sigmaFinSuccPartition`
- `natOneThreeRestTwoBlock`, `natOneThreeRestTwoPartition`,
  `not_isTrivial_and_greenDSetoid_eq_greenJSetoid_natOneThreeRestTwoPartition`

## Source correspondence

- `main.tex` (`arXiv:2212.14239v1`, Section 4, lines 520–554 &
  634–807; declarations in `Papers.arxiv_2212_14239`):
  - Proposition 4.8 (`\label{p-finite}`, lines 523–538):
    `greenD_iff_greenJ_bijectiveCharacterSubmonoid_of_finite`,
    `greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_finite`,
    `greenD_eq_greenJ_bijectiveCharacterSubmonoid_of_finite`.
  - Range partition $\mathcal{P}_f$ and singleton-block remark (lines 547–553) and trivial-partition
    remark (line 803):
    `isPartition_preimage_blockImagePartition`,
    `greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_subsingleton_blocks`,
    `greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_isTrivial`.
  - Cardinal strata partition $\{I_\lambda^f\}$ and Proposition 4.11 (`\label{d-green-alter}`,
    lines 637–649):
    `isPartition_blockImageCardIndexSet`,
    `greenD_bijectiveCharacterSubmonoid_iff_blockImageCardCount_eq`.
  - Theorem 4.12 (`\label{two-consecutative}`, lines 658–717):
    `greenDClass_eq_greenJClass_of_areConsecutive`.
  - Corollary 4.13 (`\label{lambda-1-2}`, lines 725–727):
    `greenDClass_eq_greenJClass_of_blockImageCardCount_eq_zero_of_three_le`.
  - Theorem 4.14 (`\label{D=J-BXP-size-3-finite}`, lines 735–796) and intended-domain witness:
    `greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_finite_atLeastThree`,
    `greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_iff`,
    `greenD_eq_greenJ_bijectiveCharacterSubmonoid_iff`,
    `not_isTrivial_and_greenDSetoid_eq_greenJSetoid_natOneThreeRestTwoPartition`.
  - Section 4 Conjecture (lines 806–807):
    `BijectiveCharacterGreenDJConjectureFor`,
    `greenDClass_eq_greenJClass_of_areConsecutive_of_finite_compl`,
    `bijectiveCharacterGreenDJConjectureFor_iff_mp`,
    `bijectiveCharacterGreenDJConjectureFor_of_finite_atLeastThree`,
    `greenDClass_eq_greenJClass_of_finite_blockImageCard_le`,
    `greenDClass_eq_greenJClass_one_sigmaFinSuccPartition`,
    `not_bijectiveCharacterGreenDJConjectureFor_one_sigmaFinSuccPartition`.

## Formalization Notes

- Section 4, closing Conjecture (lines 806–807): the backward (sufficiency) direction holds
  unconditionally (`greenDClass_eq_greenJClass_of_areConsecutive_of_finite_compl`), and the full
  equivalence holds whenever `{i : I | 3 ≤ #↥(P i)}` is finite
  (`bijectiveCharacterGreenDJConjectureFor_of_finite_atLeastThree`), whereas the forward
  (necessity) direction fails globally on partitions with blocks of unbounded finite cardinalities:
  on $X = \Sigma_{n : \mathbb{N}} \mathrm{Fin}(n + 1)$ partitioned into `sigmaFinSuccBlock n` of
  size $n + 1$, the identity element $1 \in \mathcal{B}(X, \mathcal{P})$ satisfies $D_1 = J_1$
  (`greenDClass_eq_greenJClass_one_sigmaFinSuccPartition`) even though $|1(P_n)| = n + 1$ takes
  infinitely many distinct values outside every finite subset $K \subseteq \mathbb{N}$
  (`not_bijectiveCharacterGreenDJConjectureFor_one_sigmaFinSuccPartition`). See
  `README.md#formalization-notes`.
-/

public section

universe u v

namespace Papers.arxiv_2212_14239

open Semigroup

/-! ### Shared private setoid/class helpers -/

section Helpers

private lemma greenDSetoid_eq_greenJSetoid_iff {S : Type*} [Semigroup S] :
    greenDSetoid S = greenJSetoid S ↔ ∀ a b : S, GreenJ a b → GreenD a b :=
  ⟨fun h a b hj ↦ (Setoid.ext_iff.mp h a b).mpr hj,
    fun h ↦ Setoid.ext fun a b ↦ ⟨GreenD.greenJ, h a b⟩⟩

private lemma greenDClass_eq_greenJClass_iff {S : Type*} [Semigroup S] {a : S} :
    greenDClass a = greenJClass a ↔ ∀ b : S, GreenJ a b → GreenD a b :=
  ⟨fun h _ hj ↦ (mem_greenDClass_iff.mp (h ▸ mem_greenJClass_iff.mpr hj.symm)).symm,
    fun h ↦ Set.ext fun b ↦ ⟨fun hd ↦ hd.greenJ, fun hj ↦ (h b hj.symm).symm⟩⟩

end Helpers

/-! ### 1. Finite-orbit monotonicity and $\mathcal{D} = \mathcal{J}$ for finite partitions -/

section FinitePartition

private lemma le_iterate_perm_of_forall_le {γ : Type*} {α : Type*} [Preorder α]
    (σ : Equiv.Perm γ) {w : γ → α} (hw : ∀ x : γ, w x ≤ w (σ x)) :
    ∀ (n : ℕ) (x : γ), w x ≤ w ((σ^[n]) x)
  | 0, x => le_refl (w x)
  | n + 1, x => by
      rw [Function.iterate_succ_apply']
      exact (le_iterate_perm_of_forall_le σ hw n x).trans (hw ((σ^[n]) x))

/-- On a finite type `γ`, any `Cardinal`-valued weight nondecreasing along a permutation `σ` is
invariant along `σ`. -/
private lemma eq_perm_of_forall_le_of_finite {γ : Type*} [Finite γ] (σ : Equiv.Perm γ)
    {w : γ → Cardinal.{u}} (hw : ∀ x : γ, w x ≤ w (σ x)) (x : γ) :
    w x = w (σ x) := by
  have hex : ∀ y : γ, ∃ m n : ℕ, m < n ∧ (σ^[m]) y = (σ^[n]) y := fun y ↦ by
    obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (σ^[k]) y)
    rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
    · exact ⟨m, n, hlt, heq⟩
    · exact ⟨n, m, hgt, heq.symm⟩
  obtain ⟨m, n, hmn, heq⟩ := hex x
  let d : ℕ := n - m - 1
  have hnm : n = m + (d + 1) := by omega
  rw [hnm, Function.iterate_add_apply] at heq
  have hiter : (σ^[d + 1]) x = x := (σ.injective.iterate m) heq.symm
  rw [Function.iterate_succ_apply] at hiter
  have hge : w (σ x) ≤ w x := by
    simpa only [hiter] using le_iterate_perm_of_forall_le σ hw d (σ x)
  exact le_antisymm (hw x) hge

/-- When the block index type `I` is finite, Green's relations $\mathcal{D}$ and $\mathcal{J}$
coincide pointwise on `bijectiveCharacterSubmonoid hP` (Proposition 4.8). -/
theorem greenD_iff_greenJ_bijectiveCharacterSubmonoid_of_finite
    {I : Type v} {X : Type u} {P : I → Set X} [Finite I] (hP : IndexedPartition P)
    (f g : bijectiveCharacterSubmonoid hP) :
    GreenD f g ↔ GreenJ f g := by
  refine ⟨fun h ↦ h.greenJ, fun hj ↦ ?_⟩
  obtain ⟨α, β, hαβ⟩ := (greenJ_bijectiveCharacterSubmonoid_iff hP f g).mp hj
  let σ : Equiv.Perm I := α.trans β
  have hw : ∀ i : I,
      Cardinal.mk ↥(f.1.unop '' P i) ≤ Cardinal.mk ↥(f.1.unop '' P (σ i)) := fun i ↦
    (hαβ i).1.trans (hαβ (α i)).2
  refine (greenD_bijectiveCharacterSubmonoid_iff hP f g).mpr ⟨α, fun i ↦ ?_⟩
  have heq : Cardinal.mk ↥(f.1.unop '' P i) = Cardinal.mk ↥(f.1.unop '' P (σ i)) :=
    eq_perm_of_forall_le_of_finite σ hw i
  exact le_antisymm (hαβ i).1 (heq ▸ (hαβ (α i)).2)

/-- When the block index type `I` is finite, Green's setoids `greenDSetoid` and `greenJSetoid`
coincide on `bijectiveCharacterSubmonoid hP`. -/
theorem greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_finite
    {I : Type v} {X : Type u} {P : I → Set X} [Finite I] (hP : IndexedPartition P) :
    greenDSetoid (bijectiveCharacterSubmonoid hP) =
      greenJSetoid (bijectiveCharacterSubmonoid hP) :=
  greenDSetoid_eq_greenJSetoid_iff.mpr fun f g hj ↦
    (greenD_iff_greenJ_bijectiveCharacterSubmonoid_of_finite hP f g).mpr hj

/-- When the block index type `I` is finite, the binary relations `Semigroup.GreenD` and
`Semigroup.GreenJ` are equal on `bijectiveCharacterSubmonoid hP`. -/
theorem greenD_eq_greenJ_bijectiveCharacterSubmonoid_of_finite
    {I : Type v} {X : Type u} {P : I → Set X} [Finite I] (hP : IndexedPartition P) :
    (@GreenD (bijectiveCharacterSubmonoid hP) _) =
      (@GreenJ (bijectiveCharacterSubmonoid hP) _) :=
  funext fun f ↦ funext fun g ↦
    propext (greenD_iff_greenJ_bijectiveCharacterSubmonoid_of_finite hP f g)

end FinitePartition

/-! ### 2. Range partition $\mathcal{P}_f$, singleton blocks, and trivial partitions -/

section RangeAndTrivialPartitions

/-- For every `f : bijectiveCharacterSubmonoid hP`, the preimages of the block images
`f.1.unop '' P i` under `Subtype.val` form a partition of the range `↥(Set.range f.1.unop)`. -/
theorem isPartition_preimage_blockImagePartition
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP) :
    Setoid.IsPartition
      (Set.range fun i : I ↦
        (Subtype.val : ↥(Set.range f.1.unop) → X) ⁻¹' (f.1.unop '' P i)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    let y : ↥(Set.range f.1.unop) := ⟨f.1.unop (hP.some i), hP.some i, rfl⟩
    have hy : y ∈ (Subtype.val : ↥(Set.range f.1.unop) → X) ⁻¹' (f.1.unop '' P i) :=
      ⟨hP.some i, hP.some_mem i, rfl⟩
    exact Set.notMem_empty y (hi ▸ hy)
  · intro y
    have hy_union : y.1 ∈ ⋃₀ blockImagePartition hP f :=
      (sUnion_blockImagePartition hP f).symm ▸ y.2
    rw [blockImagePartition_def, Set.mem_sUnion] at hy_union
    obtain ⟨_, ⟨i, rfl⟩, hyi⟩ := hy_union
    refine ⟨(Subtype.val : ↥(Set.range f.1.unop) → X) ⁻¹' (f.1.unop '' P i), ⟨⟨i, rfl⟩, hyi⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, hyj⟩
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwiseDisjoint_image_block hP f hne) hyi hyj
    cases hij
    rfl

private lemma card_image_block_eq_one_of_subsingleton
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (hsing : ∀ i : I, (P i).Subsingleton) (f : bijectiveCharacterSubmonoid hP) (i : I) :
    Cardinal.mk ↥(f.1.unop '' P i) = 1 := by
  let g : X → X := f.1.unop
  have hsub : (g '' P i).Subsingleton := (hsing i).image g
  have : Subsingleton ↥(f.1.unop '' P i) := hsub.coe_sort
  have : Nonempty ↥(f.1.unop '' P i) :=
    ⟨⟨f.1.unop (hP.some i), hP.some i, hP.some_mem i, rfl⟩⟩
  exact Cardinal.mk_eq_one _

/-- When every block `P i` has at most one element (hence is a singleton), Green's setoids
`greenDSetoid` and `greenJSetoid` coincide on `bijectiveCharacterSubmonoid hP`. -/
theorem greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_subsingleton_blocks
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (hsing : ∀ i : I, (P i).Subsingleton) :
    greenDSetoid (bijectiveCharacterSubmonoid hP) =
      greenJSetoid (bijectiveCharacterSubmonoid hP) := by
  rw [greenDSetoid_eq_greenJSetoid_iff]
  intro f g hj
  obtain ⟨α, _, _⟩ := (greenJ_bijectiveCharacterSubmonoid_iff hP f g).mp hj
  refine (greenD_bijectiveCharacterSubmonoid_iff hP f g).mpr ⟨α, fun i ↦ ?_⟩
  rw [card_image_block_eq_one_of_subsingleton hP hsing f i,
    card_image_block_eq_one_of_subsingleton hP hsing g (α i)]

/-- When the indexed partition `P` is trivial (`(∀ i, (P i).Subsingleton) ∨ Subsingleton I`),
Green's setoids `greenDSetoid` and `greenJSetoid` coincide on `bijectiveCharacterSubmonoid hP`. -/
theorem greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_isTrivial
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (htriv : IndexedPartition.IsTrivial P) :
    greenDSetoid (bijectiveCharacterSubmonoid hP) =
      greenJSetoid (bijectiveCharacterSubmonoid hP) := by
  rcases IndexedPartition.isTrivial_iff.mp htriv with hsing | hsub
  · exact greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_subsingleton_blocks hP hsing
  · have : Finite I := @Finite.of_subsingleton I hsub
    exact greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_finite hP

end RangeAndTrivialPartitions

/-! ### 3. Block-image cardinal strata and alternative characterization of $\mathcal{D}$ -/

section CardinalStrata

/-- For every `f : bijectiveCharacterSubmonoid hP`, the collection of nonempty cardinal strata
`blockImageCardIndexSet hP f κ` with `κ ≤ Cardinal.mk X` is a partition of `I`. -/
theorem isPartition_blockImageCardIndexSet
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP) :
    Setoid.IsPartition
      {S : Set I | ∃ κ ≤ Cardinal.mk X,
        (blockImageCardIndexSet hP f κ).Nonempty ∧ S = blockImageCardIndexSet hP f κ} := by
  refine ⟨?_, ?_⟩
  · rintro ⟨κ, -, hne, hS⟩
    exact hne.ne_empty hS.symm
  · intro i
    let κ : Cardinal.{u} := Cardinal.mk ↥(f.1.unop '' P i)
    have hle : κ ≤ Cardinal.mk X := Cardinal.mk_subtype_le (· ∈ f.1.unop '' P i)
    have hi : i ∈ blockImageCardIndexSet hP f κ :=
      (mem_blockImageCardIndexSet_iff hP f κ).mpr rfl
    refine ⟨blockImageCardIndexSet hP f κ, ⟨⟨κ, hle, ⟨i, hi⟩, rfl⟩, hi⟩, ?_⟩
    rintro _ ⟨⟨κ', -, -, rfl⟩, hi'⟩
    have hκ : κ' = κ := ((mem_blockImageCardIndexSet_iff hP f κ').mp hi').symm
    rw [hκ]

/-- In `bijectiveCharacterSubmonoid hP`, two transformations `f` and `g` are $\mathcal{D}$-related
if and only if `blockImageCardCount hP f κ = blockImageCardCount hP g κ` for every cardinal `κ`
(Proposition 4.11). -/
theorem greenD_bijectiveCharacterSubmonoid_iff_blockImageCardCount_eq
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (f g : bijectiveCharacterSubmonoid hP) :
    GreenD f g ↔
      ∀ κ : Cardinal.{u}, blockImageCardCount hP f κ = blockImageCardCount hP g κ := by
  rw [greenD_bijectiveCharacterSubmonoid_iff]
  constructor
  · rintro ⟨α, hα⟩ κ
    rw [blockImageCardCount_def, blockImageCardCount_def]
    refine Cardinal.mk_congr
      { toFun := fun x ↦ ⟨α x.1, by
          rw [mem_blockImageCardIndexSet_iff, ← hα x.1]
          exact (mem_blockImageCardIndexSet_iff hP f κ).mp x.2⟩
        invFun := fun y ↦ ⟨α.symm y.1, by
          rw [mem_blockImageCardIndexSet_iff, hα (α.symm y.1), α.apply_symm_apply]
          exact (mem_blockImageCardIndexSet_iff hP g κ).mp y.2⟩
        left_inv := fun x ↦ Subtype.ext (α.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (α.apply_symm_apply y.1) }
  · intro hcount
    have heq : ∀ κ : Cardinal.{u},
        Nonempty (↥(blockImageCardIndexSet hP f κ) ≃ ↥(blockImageCardIndexSet hP g κ)) :=
      fun κ ↦ Cardinal.eq.mp (by simpa only [blockImageCardCount_def] using hcount κ)
    let e : ∀ κ : Cardinal.{u},
        ↥(blockImageCardIndexSet hP f κ) ≃ ↥(blockImageCardIndexSet hP g κ) :=
      fun κ ↦ Classical.choice (heq κ)
    let wf : I → Cardinal.{u} := fun i ↦ Cardinal.mk ↥(f.1.unop '' P i)
    let wg : I → Cardinal.{u} := fun j ↦ Cardinal.mk ↥(g.1.unop '' P j)
    let toF : I → I := fun i ↦
      (e (wf i) ⟨i, (mem_blockImageCardIndexSet_iff hP f (wf i)).mpr rfl⟩).1
    let invF : I → I := fun j ↦
      ((e (wg j)).symm ⟨j, (mem_blockImageCardIndexSet_iff hP g (wg j)).mpr rfl⟩).1
    have htoF : ∀ (κ : Cardinal.{u}) (i : I) (hi : i ∈ blockImageCardIndexSet hP f κ),
        toF i = (e κ ⟨i, hi⟩).1 := by
      intro κ i hi
      obtain rfl : wf i = κ := (mem_blockImageCardIndexSet_iff hP f κ).mp hi
      rfl
    have hinvF : ∀ (κ : Cardinal.{u}) (j : I) (hj : j ∈ blockImageCardIndexSet hP g κ),
        invF j = ((e κ).symm ⟨j, hj⟩).1 := by
      intro κ j hj
      obtain rfl : wg j = κ := (mem_blockImageCardIndexSet_iff hP g κ).mp hj
      rfl
    let α : Equiv.Perm I :=
      { toFun := toF
        invFun := invF
        left_inv := fun i ↦ by
          let x : ↥(blockImageCardIndexSet hP f (wf i)) :=
            ⟨i, (mem_blockImageCardIndexSet_iff hP f (wf i)).mpr rfl⟩
          rw [htoF (wf i) i x.2, hinvF (wf i) (e (wf i) x).1 (e (wf i) x).2]
          exact congrArg Subtype.val ((e (wf i)).symm_apply_apply x)
        right_inv := fun j ↦ by
          let y : ↥(blockImageCardIndexSet hP g (wg j)) :=
            ⟨j, (mem_blockImageCardIndexSet_iff hP g (wg j)).mpr rfl⟩
          rw [hinvF (wg j) j y.2, htoF (wg j) ((e (wg j)).symm y).1 ((e (wg j)).symm y).2]
          exact congrArg Subtype.val ((e (wg j)).apply_symm_apply y) }
    refine ⟨α, fun i ↦ ?_⟩
    have hmem : α i ∈ blockImageCardIndexSet hP g (wf i) :=
      (e (wf i) ⟨i, (mem_blockImageCardIndexSet_iff hP f (wf i)).mpr rfl⟩).2
    exact ((mem_blockImageCardIndexSet_iff hP g (wf i)).mp hmem).symm

end CardinalStrata

/-! ### 4. Consecutive-cardinal sufficient conditions and exact $\mathcal{D} = \mathcal{J}$ -/

section ConsecutiveCardinals

/-- If permutations `π₁, π₂ : Equiv.Perm I` satisfy `π₁ '' S ⊆ T` and `π₂ '' T ⊆ S` with `S`
finite, then `π₁` restricts to a bijection `↥S ≃ ↥T`. -/
private noncomputable def equivOfFiniteMapsToPerm {I : Type v} {S T : Set I} (hS : S.Finite)
    (π₁ π₂ : Equiv.Perm I) (hST : ∀ x ∈ S, π₁ x ∈ T) (hTS : ∀ y ∈ T, π₂ y ∈ S) :
    ↥S ≃ ↥T := by
  have : Finite ↥S := hS
  let u₁ : ↥S → ↥T := fun x ↦ ⟨π₁ x.1, hST x.1 x.2⟩
  let u₂ : ↥T → ↥S := fun y ↦ ⟨π₂ y.1, hTS y.1 y.2⟩
  have hu₁ : Function.Injective u₁ :=
    fun _ _ h ↦ Subtype.ext (π₁.injective (congrArg Subtype.val h))
  have hu₂ : Function.Injective u₂ :=
    fun _ _ h ↦ Subtype.ext (π₂.injective (congrArg Subtype.val h))
  have hbij_comp : Function.Bijective (u₂ ∘ u₁) :=
    Finite.injective_iff_bijective.mp (hu₂.comp hu₁)
  have hsurj₁ : Function.Surjective u₁ := fun y ↦ by
    obtain ⟨x, hx⟩ := hbij_comp.2 (u₂ y)
    exact ⟨x, hu₂ hx⟩
  exact Equiv.ofBijective u₁ ⟨hu₁, hsurj₁⟩

@[simp]
private lemma coe_equivOfFiniteMapsToPerm_apply {I : Type v} {S T : Set I} (hS : S.Finite)
    (π₁ π₂ : Equiv.Perm I) (hST : ∀ x ∈ S, π₁ x ∈ T) (hTS : ∀ y ∈ T, π₂ y ∈ S) (x : ↥S) :
    ((equivOfFiniteMapsToPerm hS π₁ π₂ hST hTS x : ↥T) : I) = π₁ x.1 := by
  rfl

private lemma mem_iff_of_finite_mapsTo_perm {I : Type v} {S T : Set I} (hS : S.Finite)
    (π₁ π₂ : Equiv.Perm I) (hST : ∀ x ∈ S, π₁ x ∈ T) (hTS : ∀ y ∈ T, π₂ y ∈ S) (x : I) :
    π₁ x ∈ T ↔ x ∈ S :=
  ⟨fun hxT ↦ by
    let e := equivOfFiniteMapsToPerm hS π₁ π₂ hST hTS
    have hz : π₁ (e.symm ⟨π₁ x, hxT⟩).1 = π₁ x :=
      congrArg Subtype.val (e.apply_symm_apply ⟨π₁ x, hxT⟩)
    rw [← π₁.injective hz]
    exact (e.symm ⟨π₁ x, hxT⟩).2, hST x⟩

private lemma card_subtype_eq_of_mapsTo_perm {I : Type v} {S T : Set I}
    (π₁ π₂ : Equiv.Perm I) (hST : ∀ x : ↥S, π₁ x.1 ∈ T) (hTS : ∀ y : ↥T, π₂ y.1 ∈ S) :
    Cardinal.mk ↥S = Cardinal.mk ↥T :=
  le_antisymm
    (Cardinal.mk_le_of_injective (f := fun x ↦ ⟨π₁ x.1, hST x⟩)
      fun _ _ h ↦ Subtype.ext (π₁.injective (congrArg Subtype.val h)))
    (Cardinal.mk_le_of_injective (f := fun y ↦ ⟨π₂ y.1, hTS y⟩)
      fun _ _ h ↦ Subtype.ext (π₂.injective (congrArg Subtype.val h)))

private lemma card_blockImageCardIndexSet_eq_of_equiv_sub
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (f g : bijectiveCharacterSubmonoid hP) {S T : Set I} (e : ↥S ≃ ↥T)
    (hw : ∀ x : ↥S, Cardinal.mk ↥(f.1.unop '' P x.1) =
      Cardinal.mk ↥(g.1.unop '' P (e x).1))
    {κ : Cardinal.{u}}
    (hS : blockImageCardIndexSet hP f κ ⊆ S) (hT : blockImageCardIndexSet hP g κ ⊆ T) :
    Cardinal.mk ↥(blockImageCardIndexSet hP f κ) =
      Cardinal.mk ↥(blockImageCardIndexSet hP g κ) :=
  Cardinal.mk_congr
    { toFun := fun i ↦ ⟨(e ⟨i.1, hS i.2⟩).1, (mem_blockImageCardIndexSet_iff hP g κ).mpr <| by
        rw [← hw ⟨i.1, hS i.2⟩]
        exact (mem_blockImageCardIndexSet_iff hP f κ).mp i.2⟩
      invFun := fun j ↦
        ⟨(e.symm ⟨j.1, hT j.2⟩).1, (mem_blockImageCardIndexSet_iff hP f κ).mpr <| by
          rw [hw (e.symm ⟨j.1, hT j.2⟩), e.apply_symm_apply]
          exact (mem_blockImageCardIndexSet_iff hP g κ).mp j.2⟩
      left_inv := fun _ ↦ Subtype.ext <| by
        dsimp only
        exact congrArg Subtype.val (e.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext <| by
        dsimp only
        exact congrArg Subtype.val (e.apply_symm_apply _) }

private lemma greenDClass_eq_greenJClass_of_covBy_of_finite_compl
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP) {κ₁ κ₂ : Cardinal.{u}} {K : Set I}
    (hcov : CovBy κ₁ κ₂) (hK : K.Finite)
    (hcard : ∀ i ∈ Set.univ \ K,
      Cardinal.mk ↥(f.1.unop '' P i) = κ₁ ∨ Cardinal.mk ↥(f.1.unop '' P i) = κ₂) :
    greenDClass f = greenJClass f := by
  rw [greenDClass_eq_greenJClass_iff]
  intro g hj
  obtain ⟨α, β, hαβ⟩ := (greenJ_bijectiveCharacterSubmonoid_iff hP f g).mp hj
  rw [greenD_bijectiveCharacterSubmonoid_iff_blockImageCardCount_eq]
  let wf : I → Cardinal.{u} := fun i ↦ Cardinal.mk ↥(f.1.unop '' P i)
  let wg : I → Cardinal.{u} := fun i ↦ Cardinal.mk ↥(g.1.unop '' P i)
  have hα : ∀ i : I, wf i ≤ wg (α i) := fun i ↦ (hαβ i).1
  have hβ : ∀ i : I, wg i ≤ wf (β i) := fun i ↦ (hαβ i).2
  let Af : Set I := {i : I | wf i < κ₁}
  let Ag : Set I := {i : I | wg i < κ₁}
  let Bf : Set I := {i : I | κ₂ < wf i}
  let Bg : Set I := {i : I | κ₂ < wg i}
  have hAf_fin : Af.Finite := hK.subset fun i hi ↦ by
    by_contra hiK
    exact (hcard i ⟨Set.mem_univ i, hiK⟩).elim (ne_of_lt hi) (ne_of_lt (hi.trans hcov.lt))
  have hBf_fin : Bf.Finite := hK.subset fun i hi ↦ by
    by_contra hiK
    exact (hcard i ⟨Set.mem_univ i, hiK⟩).elim (ne_of_gt (hcov.lt.trans hi)) (ne_of_gt hi)
  have : Finite ↥Af := hAf_fin
  have : Finite ↥Bf := hBf_fin
  have hAf_to_Ag : ∀ i ∈ Af, β.symm i ∈ Ag := fun i hi ↦
    lt_of_le_of_lt (by simpa only [β.apply_symm_apply] using hβ (β.symm i)) hi
  have hAg_to_Af : ∀ j ∈ Ag, α.symm j ∈ Af := fun j hj ↦
    lt_of_le_of_lt (by simpa only [α.apply_symm_apply] using hα (α.symm j)) hj
  let eA₁ : ↥Af ≃ ↥Ag := equivOfFiniteMapsToPerm hAf_fin β.symm α.symm hAf_to_Ag hAg_to_Af
  have hAg_fin : Ag.Finite := Set.finite_coe_iff.mp (Finite.of_equiv ↥Af eA₁)
  let eA₂ : ↥Ag ≃ ↥Af := equivOfFiniteMapsToPerm hAg_fin α.symm β.symm hAg_to_Af hAf_to_Ag
  let eA : ↥Af ≃ ↥Ag := eA₂.symm
  have heA_coe : ∀ x : ↥Af, (eA x).1 = α x.1 := fun x ↦ by
    have hx : (eA₂ (eA x)).1 = x.1 := congrArg Subtype.val (eA₂.apply_symm_apply x)
    rw [coe_equivOfFiniteMapsToPerm_apply] at hx
    exact α.symm_apply_eq.mp hx
  have hwA : ∀ x : ↥Af, wf x.1 = wg (eA x).1 := by
    let σA : Equiv.Perm ↥Af := eA.trans eA₁.symm
    have hstepA : ∀ x : ↥Af, wf x.1 ≤ wg (eA x).1 ∧ wg (eA x).1 ≤ wf (σA x).1 := fun x ↦ by
      refine ⟨by rw [heA_coe x]; exact hα x.1, ?_⟩
      have hy : (eA₁ (σA x)).1 = (eA x).1 := congrArg Subtype.val (eA₁.apply_symm_apply (eA x))
      rw [coe_equivOfFiniteMapsToPerm_apply] at hy
      have hβy : β (eA x).1 = (σA x).1 := (β.symm_apply_eq.mp hy).symm
      simpa only [hβy] using hβ (eA x).1
    intro x
    have heq : wf x.1 = wf (σA x).1 :=
      eq_perm_of_forall_le_of_finite σA (fun z ↦ (hstepA z).1.trans (hstepA z).2) x
    exact le_antisymm (hstepA x).1 (heq ▸ (hstepA x).2)
  have hBf_to_Bg : ∀ i ∈ Bf, α i ∈ Bg := fun i hi ↦ lt_of_lt_of_le hi (hα i)
  have hBg_to_Bf : ∀ j ∈ Bg, β j ∈ Bf := fun j hj ↦ lt_of_lt_of_le hj (hβ j)
  let eB₁ : ↥Bf ≃ ↥Bg := equivOfFiniteMapsToPerm hBf_fin α β hBf_to_Bg hBg_to_Bf
  have hBg_fin : Bg.Finite := Set.finite_coe_iff.mp (Finite.of_equiv ↥Bf eB₁)
  let eB₂ : ↥Bg ≃ ↥Bf := equivOfFiniteMapsToPerm hBg_fin β α hBg_to_Bf hBf_to_Bg
  have hwB : ∀ x : ↥Bf, wf x.1 = wg (eB₁ x).1 := by
    let σB : Equiv.Perm ↥Bf := eB₁.trans eB₂
    intro x
    have heq : wf x.1 = wf (σB x).1 :=
      eq_perm_of_forall_le_of_finite σB (fun z ↦ (hα z.1).trans (hβ (α z.1))) x
    exact le_antisymm (hα x.1) (heq ▸ hβ (α x.1))
  have hα_mem_Ag : ∀ i : I, α i ∈ Ag ↔ i ∈ Af := fun i ↦ by
    simpa only [α.symm_apply_apply] using
      (mem_iff_of_finite_mapsTo_perm hAg_fin α.symm β.symm hAg_to_Af hAf_to_Ag (α i)).symm
  have hβ_mem_Af : ∀ j : I, β j ∈ Af ↔ j ∈ Ag := fun j ↦ by
    simpa only [β.symm_apply_apply] using
      (mem_iff_of_finite_mapsTo_perm hAf_fin β.symm α.symm hAf_to_Ag hAg_to_Af (β j)).symm
  have hα_mem_Bg : ∀ i : I, α i ∈ Bg ↔ i ∈ Bf :=
    mem_iff_of_finite_mapsTo_perm hBf_fin α β hBf_to_Bg hBg_to_Bf
  have hβ_mem_Bf : ∀ j : I, β j ∈ Bf ↔ j ∈ Bg :=
    mem_iff_of_finite_mapsTo_perm hBg_fin β α hBg_to_Bf hBf_to_Bg
  intro κ
  rw [blockImageCardCount_def, blockImageCardCount_def]
  rcases lt_trichotomy κ κ₁ with hlt₁ | hκ₁ | hgt₁
  · exact card_blockImageCardIndexSet_eq_of_equiv_sub hP f g eA hwA
      (fun i hi ↦ by
        change Cardinal.mk ↥(f.1.unop '' P i) < κ₁
        rwa [(mem_blockImageCardIndexSet_iff hP f κ).mp hi])
      (fun j hj ↦ by
        change Cardinal.mk ↥(g.1.unop '' P j) < κ₁
        rwa [(mem_blockImageCardIndexSet_iff hP g κ).mp hj])
  · rw [hκ₁]
    refine card_subtype_eq_of_mapsTo_perm β.symm α.symm (fun i ↦ ?_) (fun j ↦ ?_)
    · rw [mem_blockImageCardIndexSet_iff]
      have hle : wg (β.symm i.1) ≤ κ₁ := by
        calc wg (β.symm i.1) ≤ wf (β (β.symm i.1)) := hβ (β.symm i.1)
          _ = wf i.1 := by rw [β.apply_symm_apply]
          _ = κ₁ := (mem_blockImageCardIndexSet_iff hP f κ₁).mp i.2
      have hnlt : ¬ wg (β.symm i.1) < κ₁ := fun hlt ↦ by
        have hiA : i.1 ∈ Af := by
          simpa only [β.apply_symm_apply] using (hβ_mem_Af (β.symm i.1)).mpr hlt
        exact ne_of_lt hiA ((mem_blockImageCardIndexSet_iff hP f κ₁).mp i.2)
      exact le_antisymm hle (not_lt.mp hnlt)
    · rw [mem_blockImageCardIndexSet_iff]
      have hle : wf (α.symm j.1) ≤ κ₁ := by
        calc wf (α.symm j.1) ≤ wg (α (α.symm j.1)) := hα (α.symm j.1)
          _ = wg j.1 := by rw [α.apply_symm_apply]
          _ = κ₁ := (mem_blockImageCardIndexSet_iff hP g κ₁).mp j.2
      have hnlt : ¬ wf (α.symm j.1) < κ₁ := fun hlt ↦ by
        have hjA : j.1 ∈ Ag := by
          simpa only [α.apply_symm_apply] using (hα_mem_Ag (α.symm j.1)).mpr hlt
        exact ne_of_lt hjA ((mem_blockImageCardIndexSet_iff hP g κ₁).mp j.2)
      exact le_antisymm hle (not_lt.mp hnlt)
  · rcases lt_trichotomy κ κ₂ with hlt₂ | hκ₂ | hgt₂
    · exact False.elim (hcov.2 hgt₁ hlt₂)
    · rw [hκ₂]
      refine card_subtype_eq_of_mapsTo_perm α β (fun i ↦ ?_) (fun j ↦ ?_)
      · rw [mem_blockImageCardIndexSet_iff]
        have hge : κ₂ ≤ wg (α i.1) :=
          ((mem_blockImageCardIndexSet_iff hP f κ₂).mp i.2).symm.trans_le (hα i.1)
        have hngt : ¬ κ₂ < wg (α i.1) := fun hgt ↦
          ne_of_gt ((hα_mem_Bg i.1).mp hgt) ((mem_blockImageCardIndexSet_iff hP f κ₂).mp i.2)
        exact le_antisymm (not_lt.mp hngt) hge
      · rw [mem_blockImageCardIndexSet_iff]
        have hge : κ₂ ≤ wf (β j.1) :=
          ((mem_blockImageCardIndexSet_iff hP g κ₂).mp j.2).symm.trans_le (hβ j.1)
        have hngt : ¬ κ₂ < wf (β j.1) := fun hgt ↦
          ne_of_gt ((hβ_mem_Bf j.1).mp hgt) ((mem_blockImageCardIndexSet_iff hP g κ₂).mp j.2)
        exact le_antisymm (not_lt.mp hngt) hge
    · exact card_blockImageCardIndexSet_eq_of_equiv_sub hP f g eB₁ hwB
        (fun i hi ↦ by
          change κ₂ < Cardinal.mk ↥(f.1.unop '' P i)
          rwa [(mem_blockImageCardIndexSet_iff hP f κ).mp hi])
        (fun j hj ↦ by
          change κ₂ < Cardinal.mk ↥(g.1.unop '' P j)
          rwa [(mem_blockImageCardIndexSet_iff hP g κ).mp hj])

/-- Sufficiency direction of the Sarkar–Singh conjecture: if `κ₁` and `κ₂` are consecutive
cardinals and `K : Set I` is a finite set outside of which every block image `f.1.unop '' P i` has
cardinality `κ₁` or `κ₂`, then `Semigroup.greenDClass f = Semigroup.greenJClass f` in
`bijectiveCharacterSubmonoid hP`. -/
theorem greenDClass_eq_greenJClass_of_areConsecutive_of_finite_compl
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP) {κ₁ κ₂ : Cardinal.{u}} {K : Set I}
    (hconsec : Cardinal.AreConsecutive κ₁ κ₂) (hK : K.Finite)
    (hcard : ∀ i ∈ Set.univ \ K,
      Cardinal.mk ↥(f.1.unop '' P i) = κ₁ ∨ Cardinal.mk ↥(f.1.unop '' P i) = κ₂) :
    greenDClass f = greenJClass f := by
  rcases Cardinal.areConsecutive_iff.mp hconsec with hcov | hcov
  · exact greenDClass_eq_greenJClass_of_covBy_of_finite_compl hP f hcov hK hcard
  · exact greenDClass_eq_greenJClass_of_covBy_of_finite_compl hP f hcov hK
      fun i hi ↦ (hcard i hi).symm

/-- If `κ₁` and `κ₂` are consecutive cardinals such that `blockImageCardCount hP f κ = 0` for every
cardinal `κ ∉ {κ₁, κ₂}`, then `Semigroup.greenDClass f = Semigroup.greenJClass f` in
`bijectiveCharacterSubmonoid hP` (Theorem 4.12). -/
theorem greenDClass_eq_greenJClass_of_areConsecutive {I : Type v} {X : Type u}
    {P : I → Set X} (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP)
    {κ₁ κ₂ : Cardinal.{u}} (hconsec : Cardinal.AreConsecutive κ₁ κ₂)
    (hzero : ∀ κ : Cardinal.{u}, κ ≠ κ₁ → κ ≠ κ₂ → blockImageCardCount hP f κ = 0) :
    greenDClass f = greenJClass f := by
  refine greenDClass_eq_greenJClass_of_areConsecutive_of_finite_compl hP f hconsec
    Set.finite_empty fun i _ ↦ ?_
  by_contra! hne
  let κ : Cardinal.{u} := Cardinal.mk ↥(f.1.unop '' P i)
  have h0 : blockImageCardCount hP f κ = 0 := hzero κ hne.1 hne.2
  rw [blockImageCardCount_def, Cardinal.mk_eq_zero_iff] at h0
  exact h0.false ⟨i, (mem_blockImageCardIndexSet_iff hP f κ).mpr rfl⟩

private lemma eq_one_or_eq_two_of_ne_zero_of_lt_three {κ : Cardinal.{u}}
    (h0 : κ ≠ 0) (h3 : κ < 3) : κ = 1 ∨ κ = 2 := by
  have h21 : ((2 : ℕ) : Cardinal.{u}) + 1 = 3 := by norm_cast
  have hle2 : κ ≤ 2 := Cardinal.lt_natCast_add_one_iff.mp (h21.symm ▸ h3)
  have hge1 : (1 : Cardinal.{u}) ≤ κ := Cardinal.one_le_iff_ne_zero.mpr h0
  exact Cardinal.areConsecutive_one_two.eq_or_eq_of_le_of_le
    (by simpa using hge1) (by simpa using hle2)

/-- If `blockImageCardCount hP f κ = 0` for every cardinal `κ ≥ 3`, then
`Semigroup.greenDClass f = Semigroup.greenJClass f` in `bijectiveCharacterSubmonoid hP`
(Corollary 4.13). -/
theorem greenDClass_eq_greenJClass_of_blockImageCardCount_eq_zero_of_three_le
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP)
    (hzero : ∀ κ : Cardinal.{u}, 3 ≤ κ → blockImageCardCount hP f κ = 0) :
    greenDClass f = greenJClass f := by
  refine greenDClass_eq_greenJClass_of_areConsecutive hP f Cardinal.areConsecutive_one_two
    fun κ h1 h2 ↦ ?_
  by_cases h3 : 3 ≤ κ
  · exact hzero κ h3
  · rcases eq_or_ne κ 0 with rfl | h0
    · exact blockImageCardCount_zero hP f
    · rcases eq_one_or_eq_two_of_ne_zero_of_lt_three h0 (lt_of_not_ge h3) with rfl | rfl
      · exact False.elim (h1 rfl)
      · exact False.elim (h2 rfl)

private lemma card_image_block_eq_one_or_two_of_lt_three
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP) {i : I} (hlt3 : Cardinal.mk ↥(P i) < 3) :
    Cardinal.mk ↥(f.1.unop '' P i) = 1 ∨ Cardinal.mk ↥(f.1.unop '' P i) = 2 := by
  have hsurj : Function.Surjective
      (fun x : ↥(P i) ↦ (⟨f.1.unop x.1, x.1, x.2, rfl⟩ : ↥(f.1.unop '' P i))) := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hle : Cardinal.mk ↥(f.1.unop '' P i) ≤ Cardinal.mk ↥(P i) :=
    Cardinal.mk_le_of_surjective hsurj
  have hne0 : Cardinal.mk ↥(f.1.unop '' P i) ≠ 0 := by
    have : Nonempty ↥(f.1.unop '' P i) :=
      ⟨⟨f.1.unop (hP.some i), hP.some i, hP.some_mem i, rfl⟩⟩
    exact Cardinal.mk_ne_zero _
  exact eq_one_or_eq_two_of_ne_zero_of_lt_three hne0 (lt_of_le_of_lt hle hlt3)

/-- If only finitely many blocks `P i` have cardinality at least `3`, then Green's setoids
`greenDSetoid` and `greenJSetoid` coincide on `bijectiveCharacterSubmonoid hP`. -/
theorem greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_finite_atLeastThree
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (hfin : {i : I | (3 : Cardinal.{u}) ≤ Cardinal.mk ↥(P i)}.Finite) :
    greenDSetoid (bijectiveCharacterSubmonoid hP) =
      greenJSetoid (bijectiveCharacterSubmonoid hP) := by
  rw [greenDSetoid_eq_greenJSetoid_iff]
  intro f g hj
  have hcl : greenDClass f = greenJClass f :=
    greenDClass_eq_greenJClass_of_areConsecutive_of_finite_compl hP f
      Cardinal.areConsecutive_one_two hfin fun i hi ↦
        card_image_block_eq_one_or_two_of_lt_three hP f (lt_of_not_ge hi.2)
  exact greenDClass_eq_greenJClass_iff.mp hcl g hj

/-- Green's setoids `greenDSetoid` and `greenJSetoid` coincide on `bijectiveCharacterSubmonoid hP`
if and only if only finitely many blocks `P i` have cardinality at least `3` (Theorem 4.14). -/
theorem greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_iff
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P) :
    greenDSetoid (bijectiveCharacterSubmonoid hP) =
        greenJSetoid (bijectiveCharacterSubmonoid hP) ↔
      {i : I | (3 : Cardinal.{u}) ≤ Cardinal.mk ↥(P i)}.Finite :=
  ⟨fun heq ↦ Set.not_infinite.mp fun hinf ↦
      greenDSetoid_ne_greenJSetoid_bijectiveCharacterSubmonoid_of_infinite hP hinf heq,
    greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_finite_atLeastThree hP⟩

/-- The binary relations `Semigroup.GreenD` and `Semigroup.GreenJ` are equal on
`bijectiveCharacterSubmonoid hP` if and only if only finitely many blocks `P i` have cardinality at
least `3` (Theorem 4.14, relation form). -/
theorem greenD_eq_greenJ_bijectiveCharacterSubmonoid_iff
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P) :
    (@GreenD (bijectiveCharacterSubmonoid hP) _) =
        (@GreenJ (bijectiveCharacterSubmonoid hP) _) ↔
      {i : I | (3 : Cardinal.{u}) ≤ Cardinal.mk ↥(P i)}.Finite := by
  refine ⟨fun heq ↦ Set.not_infinite.mp fun hinf ↦
    greenD_ne_greenJ_bijectiveCharacterSubmonoid_of_infinite hP hinf heq, fun hfin ↦ ?_⟩
  have hsetoid :=
    greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_finite_atLeastThree hP hfin
  funext f g
  exact propext ⟨fun hd ↦ hd.greenJ, greenDSetoid_eq_greenJSetoid_iff.mp hsetoid f g⟩

end ConsecutiveCardinals

/-! ### 5. Closing Section 4 conjecture: positive regime and unbounded-block counterexample -/

section ClosingConjecture

/-- Element-level statement of the closing Section 4 conjecture of Sarkar and Singh
(`arXiv:2212.14239v1`, lines 806–807) for `f : bijectiveCharacterSubmonoid hP`:
`greenDClass f = greenJClass f` iff there exist consecutive cardinals `κ₁, κ₂` and a finite
exceptional index set `K : Set I` outside of which every block image `f.1.unop '' P i` has
cardinality `κ₁` or `κ₂`. -/
def BijectiveCharacterGreenDJConjectureFor {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP) : Prop :=
  greenDClass f = greenJClass f ↔
    ∃ (κ₁ κ₂ : Cardinal.{u}) (K : Set I),
      Cardinal.AreConsecutive κ₁ κ₂ ∧ K.Finite ∧
        ∀ i ∈ Set.univ \ K,
          Cardinal.mk ↥(f.1.unop '' P i) = κ₁ ∨ Cardinal.mk ↥(f.1.unop '' P i) = κ₂

lemma bijectiveCharacterGreenDJConjectureFor_def {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP) :
    BijectiveCharacterGreenDJConjectureFor hP f =
      (greenDClass f = greenJClass f ↔
        ∃ (κ₁ κ₂ : Cardinal.{u}) (K : Set I),
          Cardinal.AreConsecutive κ₁ κ₂ ∧ K.Finite ∧
            ∀ i ∈ Set.univ \ K,
              Cardinal.mk ↥(f.1.unop '' P i) = κ₁ ∨ Cardinal.mk ↥(f.1.unop '' P i) = κ₂) := by
  rfl

@[simp, grind =]
theorem bijectiveCharacterGreenDJConjectureFor_iff {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP) :
    BijectiveCharacterGreenDJConjectureFor hP f ↔
      (greenDClass f = greenJClass f ↔
        ∃ (κ₁ κ₂ : Cardinal.{u}) (K : Set I),
          Cardinal.AreConsecutive κ₁ κ₂ ∧ K.Finite ∧
            ∀ i ∈ Set.univ \ K,
              Cardinal.mk ↥(f.1.unop '' P i) = κ₁ ∨ Cardinal.mk ↥(f.1.unop '' P i) = κ₂) := by
  rfl

/-- Because the backward direction holds unconditionally, `BijectiveCharacterGreenDJConjectureFor`
at `f` is equivalent to its forward implication. -/
theorem bijectiveCharacterGreenDJConjectureFor_iff_mp
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP) :
    BijectiveCharacterGreenDJConjectureFor hP f ↔
      (greenDClass f = greenJClass f →
        ∃ (κ₁ κ₂ : Cardinal.{u}) (K : Set I),
          Cardinal.AreConsecutive κ₁ κ₂ ∧ K.Finite ∧
            ∀ i ∈ Set.univ \ K,
              Cardinal.mk ↥(f.1.unop '' P i) = κ₁ ∨ Cardinal.mk ↥(f.1.unop '' P i) = κ₂) := by
  rw [bijectiveCharacterGreenDJConjectureFor_iff]
  exact ⟨fun h ↦ h.mp, fun h ↦ ⟨h, fun ⟨_, _, _, hc, hK, hcard⟩ ↦
    greenDClass_eq_greenJClass_of_areConsecutive_of_finite_compl hP f hc hK hcard⟩⟩

/-- Whenever `{i : I | 3 ≤ #↥(P i)}` is finite, `BijectiveCharacterGreenDJConjectureFor hP f` holds
for every `f : bijectiveCharacterSubmonoid hP`. -/
theorem bijectiveCharacterGreenDJConjectureFor_of_finite_atLeastThree
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (hfin : {i : I | (3 : Cardinal.{u}) ≤ Cardinal.mk ↥(P i)}.Finite)
    (f : bijectiveCharacterSubmonoid hP) :
    BijectiveCharacterGreenDJConjectureFor hP f :=
  (bijectiveCharacterGreenDJConjectureFor_iff_mp hP f).mpr fun _ ↦
    ⟨1, 2, {i : I | (3 : Cardinal.{u}) ≤ Cardinal.mk ↥(P i)},
      Cardinal.areConsecutive_one_two, hfin, fun _ hi ↦
        card_image_block_eq_one_or_two_of_lt_three hP f (lt_of_not_ge hi.2)⟩

/-- **Finite sublevel-set criterion for $D_f = J_f$**: if for every block index `i : I` only
finitely many indices `j : I` satisfy `#↥(f.1.unop '' P j) ≤ #↥(f.1.unop '' P i)`, then
`Semigroup.greenDClass f = Semigroup.greenJClass f` in `bijectiveCharacterSubmonoid hP`. -/
theorem greenDClass_eq_greenJClass_of_finite_blockImageCard_le
    {I : Type v} {X : Type u} {P : I → Set X} (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP)
    (hsub : ∀ i : I,
      {j : I | Cardinal.mk ↥(f.1.unop '' P j) ≤ Cardinal.mk ↥(f.1.unop '' P i)}.Finite) :
    greenDClass f = greenJClass f := by
  rw [greenDClass_eq_greenJClass_iff]
  intro g hj
  obtain ⟨α, β, hαβ⟩ := (greenJ_bijectiveCharacterSubmonoid_iff hP f g).mp hj
  refine (greenD_bijectiveCharacterSubmonoid_iff hP f g).mpr ⟨α, fun i ↦ ?_⟩
  let wf : I → Cardinal.{u} := fun j ↦ Cardinal.mk ↥(f.1.unop '' P j)
  let wg : I → Cardinal.{u} := fun j ↦ Cardinal.mk ↥(g.1.unop '' P j)
  let Sf : Set I := {j : I | wf j ≤ wf i}
  let Sg : Set I := {j : I | wg j ≤ wf i}
  have hSf_fin : Sf.Finite := hsub i
  have : Finite ↥Sf := hSf_fin
  have hSf_to_Sg : ∀ j ∈ Sf, β.symm j ∈ Sg := fun j (hj : wf j ≤ wf i) ↦
    show wg (β.symm j) ≤ wf i from
      (by simpa only [β.apply_symm_apply] using (hαβ (β.symm j)).2 : wg (β.symm j) ≤ wf j).trans hj
  have hSg_to_Sf : ∀ j ∈ Sg, α.symm j ∈ Sf := fun j (hj : wg j ≤ wf i) ↦
    show wf (α.symm j) ≤ wf i from
      (by simpa only [α.apply_symm_apply] using (hαβ (α.symm j)).1 : wf (α.symm j) ≤ wg j).trans hj
  let eA₁ : ↥Sf ≃ ↥Sg := equivOfFiniteMapsToPerm hSf_fin β.symm α.symm hSf_to_Sg hSg_to_Sf
  have hSg_fin : Sg.Finite := Set.finite_coe_iff.mp (Finite.of_equiv ↥Sf eA₁)
  let eA₂ : ↥Sg ≃ ↥Sf := equivOfFiniteMapsToPerm hSg_fin α.symm β.symm hSg_to_Sf hSf_to_Sg
  let eA : ↥Sf ≃ ↥Sg := eA₂.symm
  have heA_coe : ∀ x : ↥Sf, (eA x).1 = α x.1 := fun x ↦ by
    have hx : (eA₂ (eA x)).1 = x.1 := congrArg Subtype.val (eA₂.apply_symm_apply x)
    rw [coe_equivOfFiniteMapsToPerm_apply] at hx
    exact α.symm_apply_eq.mp hx
  let σA : Equiv.Perm ↥Sf := eA.trans eA₁.symm
  have hstepA : ∀ x : ↥Sf, wf x.1 ≤ wg (eA x).1 ∧ wg (eA x).1 ≤ wf (σA x).1 := fun x ↦ by
    refine ⟨by rw [heA_coe x]; exact (hαβ x.1).1, ?_⟩
    have hy : (eA₁ (σA x)).1 = (eA x).1 := congrArg Subtype.val (eA₁.apply_symm_apply (eA x))
    rw [coe_equivOfFiniteMapsToPerm_apply] at hy
    have hβy : β (eA x).1 = (σA x).1 := (β.symm_apply_eq.mp hy).symm
    simpa only [hβy] using (hαβ (eA x).1).2
  let x₀ : ↥Sf := ⟨i, show wf i ≤ wf i from le_rfl⟩
  have heq : wf x₀.1 = wf (σA x₀).1 :=
    eq_perm_of_forall_le_of_finite σA (fun z ↦ (hstepA z).1.trans (hstepA z).2) x₀
  have hwx₀ : wf x₀.1 = wg (eA x₀).1 := le_antisymm (hstepA x₀).1 (heq ▸ (hstepA x₀).2)
  exact (heA_coe x₀) ▸ hwx₀

/-- The $n$-th fiber block `sigmaFinSuccBlock n = {p | p.1 = n}` of cardinality `n + 1` in
`Σ k : ℕ, Fin (k + 1)`. -/
def sigmaFinSuccBlock (n : ℕ) : Set (Σ k : ℕ, Fin (k + 1)) :=
  {p | p.1 = n}

lemma sigmaFinSuccBlock_def (n : ℕ) :
    sigmaFinSuccBlock n = {p : Σ k : ℕ, Fin (k + 1) | p.1 = n} := by
  rfl

@[simp, grind =]
theorem mem_sigmaFinSuccBlock_iff {n : ℕ} {p : Σ k : ℕ, Fin (k + 1)} :
    p ∈ sigmaFinSuccBlock n ↔ p.1 = n := by
  rfl

/-- Canonical `IndexedPartition` of `Σ k : ℕ, Fin (k + 1)` into fiber blocks `sigmaFinSuccBlock n`
of strictly increasing finite cardinalities `1, 2, 3, …`. -/
def sigmaFinSuccPartition : IndexedPartition sigmaFinSuccBlock where
  eq_of_mem hi hj := hi.symm.trans hj
  some n := ⟨n, 0⟩
  some_mem _ := rfl
  index p := p.1
  mem_index _ := rfl

private def sigmaFinSuccBlockEquiv (n : ℕ) : ↥(sigmaFinSuccBlock n) ≃ Fin (n + 1) where
  toFun x := ⟨x.1.2.1, by have hx : x.1.1 = n := x.2; omega⟩
  invFun k := ⟨⟨n, k⟩, rfl⟩
  left_inv x := Subtype.ext <| by
    rcases x with ⟨⟨m, j⟩, hm⟩
    change (⟨n, ⟨j.1, _⟩⟩ : Σ k : ℕ, Fin (k + 1)) = ⟨m, j⟩
    subst hm
    rfl
  right_inv _ := Fin.ext rfl

/-- The `n`-th block `sigmaFinSuccBlock n` has cardinality `n + 1`. -/
theorem card_sigmaFinSuccBlock (n : ℕ) :
    Cardinal.mk ↥(sigmaFinSuccBlock n) = (n : Cardinal.{0}) + 1 := by
  rw [Cardinal.mk_congr (sigmaFinSuccBlockEquiv n), Cardinal.mk_fin]
  norm_cast

private lemma card_image_one_sigmaFinSuccBlock (n : ℕ) :
    Cardinal.mk
        ↥((1 : bijectiveCharacterSubmonoid sigmaFinSuccPartition).1.unop ''
          sigmaFinSuccBlock n) =
      (n : Cardinal.{0}) + 1 := by
  have himg :
      (1 : bijectiveCharacterSubmonoid sigmaFinSuccPartition).1.unop '' sigmaFinSuccBlock n =
        sigmaFinSuccBlock n := by
    ext p
    exact ⟨fun ⟨q, hq, hpq⟩ ↦ hpq ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩
  rw [himg, card_sigmaFinSuccBlock]

/-- On `sigmaFinSuccPartition`, the identity element `1` satisfies
`Semigroup.greenDClass 1 = Semigroup.greenJClass 1` even though infinitely many blocks have
cardinality at least `3`. -/
theorem greenDClass_eq_greenJClass_one_sigmaFinSuccPartition :
    greenDClass (1 : bijectiveCharacterSubmonoid sigmaFinSuccPartition) =
      greenJClass (1 : bijectiveCharacterSubmonoid sigmaFinSuccPartition) := by
  refine greenDClass_eq_greenJClass_of_finite_blockImageCard_le sigmaFinSuccPartition 1 fun i ↦ ?_
  refine (Set.finite_le_nat i).subset fun j hj ↦ ?_
  change Cardinal.mk ↥((1 : bijectiveCharacterSubmonoid sigmaFinSuccPartition).1.unop ''
      sigmaFinSuccBlock j) ≤
    Cardinal.mk ↥((1 : bijectiveCharacterSubmonoid sigmaFinSuccPartition).1.unop ''
      sigmaFinSuccBlock i) at hj
  rw [card_image_one_sigmaFinSuccBlock, card_image_one_sigmaFinSuccBlock] at hj
  have hj' : j + 1 ≤ i + 1 := by exact_mod_cast hj
  change j ≤ i
  omega

/-- **Counterexample to the global necessity of the closing Section 4 conjecture**: on
`X = Σ k : ℕ, Fin (k + 1)` with `sigmaFinSuccPartition`, `greenDClass 1 = greenJClass 1` holds
(`greenDClass_eq_greenJClass_one_sigmaFinSuccPartition`), yet no finite index set `K : Set ℕ` and
pair of cardinals `κ₁, κ₂` bound all block-image cardinalities outside `K` into `{κ₁, κ₂}`. -/
theorem not_bijectiveCharacterGreenDJConjectureFor_one_sigmaFinSuccPartition :
    ¬ BijectiveCharacterGreenDJConjectureFor sigmaFinSuccPartition
        (1 : bijectiveCharacterSubmonoid sigmaFinSuccPartition) := by
  intro hconj
  obtain ⟨κ₁, κ₂, K, -, hK, hcard⟩ :=
    ((bijectiveCharacterGreenDJConjectureFor_iff sigmaFinSuccPartition 1).mp hconj).mp
      greenDClass_eq_greenJClass_one_sigmaFinSuccPartition
  have hinf : (Set.univ \ K).Infinite := Set.infinite_univ.sdiff hK
  let e : ℕ ↪ ↥(Set.univ \ K) := hinf.natEmbedding
  have hval_ne : ∀ {a b : ℕ}, a ≠ b →
      ((e a).1 : Cardinal.{0}) + 1 ≠ ((e b).1 : Cardinal.{0}) + 1 := fun {a b} hab heq ↦ by
    have hnat : (e a).1 + 1 = (e b).1 + 1 := by exact_mod_cast heq
    exact hab (e.injective (Subtype.ext (Nat.add_right_cancel hnat)))
  have hc01 := hval_ne (show (0 : ℕ) ≠ 1 by decide)
  have hc02 := hval_ne (show (0 : ℕ) ≠ 2 by decide)
  have hc12 := hval_ne (show (1 : ℕ) ≠ 2 by decide)
  have hmem : ∀ r : ℕ,
      ((e r).1 : Cardinal.{0}) + 1 = κ₁ ∨ ((e r).1 : Cardinal.{0}) + 1 = κ₂ := fun r ↦ by
    simpa only [card_image_one_sigmaFinSuccBlock] using hcard (e r).1 (e r).2
  rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1 <;> rcases hmem 2 with h2 | h2
  · exact hc01 (h0.trans h1.symm)
  · exact hc01 (h0.trans h1.symm)
  · exact hc02 (h0.trans h2.symm)
  · exact hc12 (h1.trans h2.symm)
  · exact hc12 (h1.trans h2.symm)
  · exact hc02 (h0.trans h2.symm)
  · exact hc01 (h0.trans h1.symm)
  · exact hc01 (h0.trans h1.symm)

end ClosingConjecture

/-! ### 6. Non-degenerate intended-domain benchmark on $\mathbb{N}$ -/

section Benchmark

/-- Indexed family of blocks of `ℕ` with `natOneThreeRestTwoBlock 0 = {0, 1, 2}` (size `3`) and
`natOneThreeRestTwoBlock (n + 1) = {2 * n + 3, 2 * n + 4}` (size `2`). -/
def natOneThreeRestTwoBlock (i : ℕ) : Set ℕ :=
  match i with
  | 0 => {0, 1, 2}
  | n + 1 => {2 * n + 3, 2 * n + 4}

lemma natOneThreeRestTwoBlock_def (i : ℕ) :
    natOneThreeRestTwoBlock i =
      match i with
      | 0 => {0, 1, 2}
      | n + 1 => {2 * n + 3, 2 * n + 4} := by
  rfl

@[simp, grind =]
theorem natOneThreeRestTwoBlock_zero :
    natOneThreeRestTwoBlock 0 = {0, 1, 2} := by
  rfl

@[simp, grind =]
theorem natOneThreeRestTwoBlock_succ (n : ℕ) :
    natOneThreeRestTwoBlock (n + 1) = {2 * n + 3, 2 * n + 4} := by
  rfl

/-- Canonical `IndexedPartition` of `ℕ` into one three-element block `{0, 1, 2}` and infinitely
many two-element blocks `{2 * n + 3, 2 * n + 4}`. -/
def natOneThreeRestTwoPartition : IndexedPartition natOneThreeRestTwoBlock where
  eq_of_mem {_ i j} hi hj := by
    cases i <;> cases j
    · rfl
    · simp only [natOneThreeRestTwoBlock_zero, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      simp only [natOneThreeRestTwoBlock_succ, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
      omega
    · simp only [natOneThreeRestTwoBlock_succ, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      simp only [natOneThreeRestTwoBlock_zero, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
      omega
    · simp only [natOneThreeRestTwoBlock_succ, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hi hj
      omega
  some i :=
    match i with
    | 0 => 0
    | n + 1 => 2 * n + 3
  some_mem i := by
    cases i <;> simp
  index x := if x < 3 then 0 else (x - 3) / 2 + 1
  mem_index x := by
    by_cases hx : x < 3
    · simp only [hx, ↓reduceIte, natOneThreeRestTwoBlock_zero, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      omega
    · simp only [hx, ↓reduceIte, natOneThreeRestTwoBlock_succ, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      omega

@[simp, grind =]
theorem natOneThreeRestTwoPartition_some_zero :
    natOneThreeRestTwoPartition.some 0 = 0 := by
  rfl

@[simp, grind =]
theorem natOneThreeRestTwoPartition_some_succ (n : ℕ) :
    natOneThreeRestTwoPartition.some (n + 1) = 2 * n + 3 := by
  rfl

@[simp, grind =]
theorem natOneThreeRestTwoPartition_index (x : ℕ) :
    natOneThreeRestTwoPartition.index x = if x < 3 then 0 else (x - 3) / 2 + 1 := by
  rfl

private def natOneThreeRestTwoBlockZeroEquiv : ↥(natOneThreeRestTwoBlock 0) ≃ Fin 3 where
  toFun x := ⟨x.1, by
    have hx := x.2
    simp only [natOneThreeRestTwoBlock_zero, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    omega⟩
  invFun k := ⟨k.1, by
    simp only [natOneThreeRestTwoBlock_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega⟩
  left_inv _ := rfl
  right_inv _ := Fin.ext rfl

private def natOneThreeRestTwoBlockSuccEquiv (n : ℕ) :
    ↥(natOneThreeRestTwoBlock (n + 1)) ≃ Fin 2 where
  toFun x := ⟨x.1 - (2 * n + 3), by
    have hx := x.2
    simp only [natOneThreeRestTwoBlock_succ, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    omega⟩
  invFun k := ⟨2 * n + 3 + k.1, by
    simp only [natOneThreeRestTwoBlock_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega⟩
  left_inv x := Subtype.ext <| by
    have hx := x.2
    simp only [natOneThreeRestTwoBlock_succ, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    dsimp only
    omega
  right_inv _ := Fin.ext <| by
    dsimp only
    omega

private lemma card_natOneThreeRestTwoBlock_zero :
    Cardinal.mk ↥(natOneThreeRestTwoBlock 0) = 3 :=
  (Cardinal.mk_congr natOneThreeRestTwoBlockZeroEquiv).trans (Cardinal.mk_fin 3)

private lemma card_natOneThreeRestTwoBlock_succ (n : ℕ) :
    Cardinal.mk ↥(natOneThreeRestTwoBlock (n + 1)) = 2 :=
  (Cardinal.mk_congr (natOneThreeRestTwoBlockSuccEquiv n)).trans (Cardinal.mk_fin 2)

/-- On the infinite carrier `ℕ`, the partition `natOneThreeRestTwoPartition` is neither trivial nor
uniform, its set of blocks of cardinality at least `3` is `{0}` (nonempty and finite), and Green's
setoids `greenDSetoid` and `greenJSetoid` coincide on
`bijectiveCharacterSubmonoid natOneThreeRestTwoPartition`. -/
theorem not_isTrivial_and_greenDSetoid_eq_greenJSetoid_natOneThreeRestTwoPartition :
    Infinite ℕ ∧
      ¬ IndexedPartition.IsTrivial natOneThreeRestTwoBlock ∧
      ¬ IndexedPartition.IsUniform natOneThreeRestTwoBlock ∧
      {i : ℕ | (3 : Cardinal.{0}) ≤ Cardinal.mk ↥(natOneThreeRestTwoBlock i)} = {0} ∧
      greenDSetoid (bijectiveCharacterSubmonoid natOneThreeRestTwoPartition) =
        greenJSetoid (bijectiveCharacterSubmonoid natOneThreeRestTwoPartition) := by
  have hnot_triv : ¬ IndexedPartition.IsTrivial natOneThreeRestTwoBlock := by
    rw [IndexedPartition.isTrivial_iff]
    rintro (hsing | hsub)
    · have h01 : (0 : ℕ) = 1 := hsing 0 (by simp) (by simp)
      omega
    · exact Nat.zero_ne_one (hsub.elim 0 1)
  have hnot_unif : ¬ IndexedPartition.IsUniform natOneThreeRestTwoBlock := by
    rw [IndexedPartition.isUniform_iff]
    intro hunif
    have h01 := hunif 0 1
    rw [card_natOneThreeRestTwoBlock_zero, card_natOneThreeRestTwoBlock_succ 0] at h01
    exact absurd h01 (by norm_cast)
  have hatLeast3 :
      {i : ℕ | (3 : Cardinal.{0}) ≤ Cardinal.mk ↥(natOneThreeRestTwoBlock i)} = {0} := by
    ext i
    cases i with
    | zero =>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, card_natOneThreeRestTwoBlock_zero,
        le_refl]
    | succ n =>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, card_natOneThreeRestTwoBlock_succ,
        Nat.succ_ne_zero, iff_false]
      norm_cast
  have hfin : {i : ℕ | (3 : Cardinal.{0}) ≤ Cardinal.mk ↥(natOneThreeRestTwoBlock i)}.Finite := by
    rw [hatLeast3]
    exact Set.finite_singleton 0
  exact ⟨inferInstance, hnot_triv, hnot_unif, hatLeast3,
    greenDSetoid_eq_greenJSetoid_bijectiveCharacterSubmonoid_of_finite_atLeastThree
      natOneThreeRestTwoPartition hfin⟩

end Benchmark

end Papers.arxiv_2212_14239
