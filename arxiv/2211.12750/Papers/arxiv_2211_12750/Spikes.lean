module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Bence Mátravölgyi, Tamás
   Schwarcz, "Weighted exchange distance of basis pairs", arXiv:2211.12750 (v1),
   https://arxiv.org/abs/2211.12750. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Minor.Delete
public import Papers.arxiv_2211_12750.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spike Matroids, Circuit Characterization, and Deletion Colorings

This module formalizes the spike matroid preliminaries, circuit-elimination characterization,
explicit `Fin 7` circuit counterexample, and single-element deletion coloring existence from
Section 2 of Kristóf Bérczi, Bence Mátravölgyi, and Tamás Schwarcz, *Weighted exchange distance of
basis pairs* (`arXiv:2211.12750v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_12750.SpikeFrame`, `Papers.arxiv_2211_12750.spikeCircuitFamily`,
  `Papers.arxiv_2211_12750.exists_matroid_isCircuit_spikeCircuitFamily_iff`,
  `Papers.arxiv_2211_12750.spikeMatroid`, `Papers.arxiv_2211_12750.IsSpikeWith`,
  `Papers.arxiv_2211_12750.IsSpike`,
  `Papers.arxiv_2211_12750.IsSpike.exists_isColoring_deleteElem`,
  `Papers.arxiv_2211_12750.spikeCircuitFamily_not_isCircuit_fin7`.

## Source correspondence

In `weighted.tex`:
- Section 2 (, line 173): `SpikeFrame`, `spikeCircuitFamily`,
  `exists_matroid_isCircuit_spikeCircuitFamily_iff`, `spikeMatroid`, `IsSpikeWith`, `IsSpike`,
  `IsSpike.exists_isColoring_deleteElem`.

## Formalization Notes

In Section 2 (`weighted.tex`, line 173, `arXiv:2211.12750v1`), for `c1 ∪ c2 ∪ C₃ ∪ c4` to satisfy
circuit elimination, distinct transversal leg sets `Z₁, Z₂ ∈ C₃` must satisfy
`(Z₁ ∩ Z₂).ncard ≤ r - 2` (subsequently used in Lemma 9, Case 1.3, line 664); see
`spikeCircuitFamily_not_isCircuit_fin7` and `exists_matroid_isCircuit_spikeCircuitFamily_iff`.
Because `IsSpikeWith` requires `M` to have circuit family `spikeCircuitFamily F C₃`, this bound
holds automatically for every `M` satisfying `IsSpike M`.
-/

@[expose] public section

namespace Papers.arxiv_2211_12750

open Set Function Matroid
open scoped ENNReal

/-! ### 1. Spike frames, circuit characterization, and matroid construction -/

section SpikeMatroid

variable {α : Type*} {r : ℕ}

private lemma ncard_iUnion_fintype {ι : Type*} [Fintype ι] {f : ι → Set α}
    (hfin : ∀ i, (f i).Finite) (hdj : Pairwise fun i j ↦ Disjoint (f i) (f j)) :
    (⋃ i, f i).ncard = ∑ i, (f i).ncard := by
  classical
  have hU : (⋃ i, f i).Finite := finite_iUnion hfin
  rw [ncard_eq_toFinset_card _ hU,
    show hU.toFinset = Finset.univ.biUnion fun i ↦ (hfin i).toFinset by ext x; simp,
    Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ (ncard_eq_toFinset_card _ (hfin i)).symm
  · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro x hxi hxj
    exact (hdj hij).notMem_of_mem_left ((hfin i).mem_toFinset.mp hxi)
      ((hfin j).mem_toFinset.mp hxj)

private lemma ncard_sdiff_singleton_mem {X : Set α} {x : α} (hx : x ∈ X) (hfin : X.Finite) :
    (X \ {x}).ncard + 1 = X.ncard := by
  have := ncard_insert_of_notMem (show x ∉ X \ {x} by simp) hfin.sdiff
  rw [insert_sdiff_singleton, insert_eq_of_mem hx] at this; exact this.symm

/-- Presentation of a rank-`r` spike ground set `{t, x₀, y₀, …, x_{r-1}, y_{r-1}}` in `α` via an
embedding `emb : Option (Fin r × Bool) ↪ α`. -/
@[ext]
structure SpikeFrame (α : Type*) (r : ℕ) where
  /-- Embedding of `{none} ∪ (Fin r × Bool)` into `α`. -/
  emb : Option (Fin r × Bool) ↪ α

/-- Construct a `SpikeFrame α r` from a tip `t` and two leg maps `x, y : Fin r → α` whose
`2 * r + 1` values are pairwise distinct. -/
def SpikeFrame.ofTipLegs (t : α) (x y : Fin r → α) (hx : Injective x) (hy : Injective y)
    (hdj : Disjoint (range x) (range y)) (htx : t ∉ range x) (hty : t ∉ range y) :
    SpikeFrame α r where
  emb :=
    { toFun := fun | none => t | some (i, false) => x i | some (i, true) => y i
      inj' := by
        rintro (_ | ⟨i, _ | _⟩) (_ | ⟨j, _ | _⟩) h
        exacts [rfl, False.elim (htx ⟨j, h.symm⟩), False.elim (hty ⟨j, h.symm⟩),
          False.elim (htx ⟨i, h⟩), congrArg (fun k ↦ some (k, false)) (hx h),
          False.elim (hdj.notMem_of_mem_left ⟨i, rfl⟩ ⟨j, h.symm⟩), False.elim (hty ⟨i, h⟩),
          False.elim (hdj.notMem_of_mem_left ⟨j, rfl⟩ ⟨i, h⟩),
          congrArg (fun k ↦ some (k, true)) (hy h)] }

namespace SpikeFrame

/-- The tip element `t` of a spike frame. -/
def tip (F : SpikeFrame α r) : α := F.emb none
/-- The first element `xᵢ` of leg `i`. -/
def legX (F : SpikeFrame α r) (i : Fin r) : α := F.emb (some (i, false))
/-- The second element `yᵢ` of leg `i`. -/
def legY (F : SpikeFrame α r) (i : Fin r) : α := F.emb (some (i, true))
/-- The `i`-th two-element leg `{xᵢ, yᵢ}` of `F`. -/
def leg (F : SpikeFrame α r) (i : Fin r) : Set α := {F.legX i, F.legY i}
/-- The `(2 * r + 1)`-element ground set of `F`. -/
def ground (F : SpikeFrame α r) : Set α := range F.emb
/-- Partition of `F.ground` into `{F.tip}` (`none`) and the `r` legs `F.leg i` (`some i`). -/
def part (F : SpikeFrame α r) : Option (Fin r) → Set α
  | none => {F.tip}
  | some i => F.leg i

lemma tip_def (F : SpikeFrame α r) : F.tip = F.emb none := rfl
lemma legX_def (F : SpikeFrame α r) (i : Fin r) : F.legX i = F.emb (some (i, false)) := rfl
lemma legY_def (F : SpikeFrame α r) (i : Fin r) : F.legY i = F.emb (some (i, true)) := rfl
lemma leg_def (F : SpikeFrame α r) (i : Fin r) : F.leg i = {F.legX i, F.legY i} := rfl
lemma ground_def (F : SpikeFrame α r) : F.ground = range F.emb := rfl

@[simp] lemma ofTipLegs_tip (t : α) (x y : Fin r → α) hx hy hdj htx hty :
    (ofTipLegs t x y hx hy hdj htx hty).tip = t := rfl
@[simp] lemma ofTipLegs_legX (t : α) (x y : Fin r → α) hx hy hdj htx hty (i : Fin r) :
    (ofTipLegs t x y hx hy hdj htx hty).legX i = x i := rfl
@[simp] lemma ofTipLegs_legY (t : α) (x y : Fin r → α) hx hy hdj htx hty (i : Fin r) :
    (ofTipLegs t x y hx hy hdj htx hty).legY i = y i := rfl

lemma tip_mem_ground (F : SpikeFrame α r) : F.tip ∈ F.ground := ⟨none, rfl⟩
lemma legX_mem_ground (F : SpikeFrame α r) (i : Fin r) : F.legX i ∈ F.ground :=
  ⟨some (i, false), rfl⟩
lemma legY_mem_ground (F : SpikeFrame α r) (i : Fin r) : F.legY i ∈ F.ground :=
  ⟨some (i, true), rfl⟩
lemma legX_mem_leg (F : SpikeFrame α r) (i : Fin r) : F.legX i ∈ F.leg i := Or.inl rfl
lemma legY_mem_leg (F : SpikeFrame α r) (i : Fin r) : F.legY i ∈ F.leg i := Or.inr rfl
lemma leg_subset_ground (F : SpikeFrame α r) (i : Fin r) : F.leg i ⊆ F.ground :=
  pair_subset (F.legX_mem_ground i) (F.legY_mem_ground i)

@[simp] lemma legX_inj (F : SpikeFrame α r) {i j : Fin r} : F.legX i = F.legX j ↔ i = j :=
  ⟨fun h ↦ by have h' := F.emb.injective h; injection h' with hp; exact (Prod.ext_iff.mp hp).1,
    congrArg _⟩

@[simp] lemma legY_inj (F : SpikeFrame α r) {i j : Fin r} : F.legY i = F.legY j ↔ i = j :=
  ⟨fun h ↦ by have h' := F.emb.injective h; injection h' with hp; exact (Prod.ext_iff.mp hp).1,
    congrArg _⟩

lemma legX_injective (F : SpikeFrame α r) : Injective F.legX := fun _ _ ↦ F.legX_inj.mp
lemma legY_injective (F : SpikeFrame α r) : Injective F.legY := fun _ _ ↦ F.legY_inj.mp
lemma legX_ne_legY (F : SpikeFrame α r) (i j : Fin r) : F.legX i ≠ F.legY j :=
  fun h ↦ by have := F.emb.injective h; simp at this
lemma tip_ne_legX (F : SpikeFrame α r) (i : Fin r) : F.tip ≠ F.legX i :=
  fun h ↦ by have := F.emb.injective h; simp at this
lemma tip_ne_legY (F : SpikeFrame α r) (i : Fin r) : F.tip ≠ F.legY i :=
  fun h ↦ by have := F.emb.injective h; simp at this
lemma tip_notMem_leg (F : SpikeFrame α r) (i : Fin r) : F.tip ∉ F.leg i := by
  rintro (h | h); exacts [F.tip_ne_legX i h, F.tip_ne_legY i h]

lemma mem_leg_inj (F : SpikeFrame α r) {i j : Fin r} {x : α}
    (hi : x ∈ F.leg i) (hj : x ∈ F.leg j) : i = j := by
  rcases hi with rfl | rfl <;> rcases hj with h | h
  exacts [F.legX_inj.mp h, False.elim (F.legX_ne_legY i j h),
    False.elim (F.legX_ne_legY j i h.symm), F.legY_inj.mp h]

lemma disjoint_leg (F : SpikeFrame α r) {i j : Fin r} (hne : i ≠ j) :
    Disjoint (F.leg i) (F.leg j) := disjoint_left.mpr fun _ hi hj ↦ hne (F.mem_leg_inj hi hj)

lemma disjoint_part (F : SpikeFrame α r) {p q : Option (Fin r)} (hne : p ≠ q) :
    Disjoint (F.part p) (F.part q) := by
  cases p <;> cases q
  exacts [False.elim (hne rfl), disjoint_singleton_left.mpr (F.tip_notMem_leg _),
    disjoint_singleton_right.mpr (F.tip_notMem_leg _),
    F.disjoint_leg fun hij ↦ hne (congrArg some hij)]

lemma ground_eq_insert_iUnion_leg (F : SpikeFrame α r) :
    F.ground = insert F.tip (⋃ i, F.leg i) := by
  ext x; simp only [ground, mem_range, mem_insert_iff, mem_iUnion, leg, mem_singleton_iff]
  constructor
  · rintro ⟨_ | ⟨i, _ | _⟩, rfl⟩
    exacts [Or.inl rfl, Or.inr ⟨i, Or.inl rfl⟩, Or.inr ⟨i, Or.inr rfl⟩]
  · rintro (rfl | ⟨i, rfl | rfl⟩)
    exacts [⟨none, rfl⟩, ⟨some (i, false), rfl⟩, ⟨some (i, true), rfl⟩]

lemma ground_eq_iUnion_part (F : SpikeFrame α r) : F.ground = ⋃ p, F.part p := by
  rw [F.ground_eq_insert_iUnion_leg]
  ext x; simp only [mem_insert_iff, mem_iUnion, Option.exists, part, mem_singleton_iff]

lemma eq_of_tip_and_inter_leg (F : SpikeFrame α r) {X Y : Set α}
    (hX : X ⊆ F.ground) (hY : Y ⊆ F.ground) (ht : F.tip ∈ X ↔ F.tip ∈ Y)
    (hleg : ∀ i : Fin r, X ∩ F.leg i = Y ∩ F.leg i) : X = Y := by
  ext x; refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
  · rcases mem_insert_iff.mp (F.ground_eq_insert_iUnion_leg ▸ hX hx) with rfl | h
    · exact ht.mp hx
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h; exact ((Set.ext_iff.mp (hleg i) x).mp ⟨hx, hi⟩).1
  · rcases mem_insert_iff.mp (F.ground_eq_insert_iUnion_leg ▸ hY hy) with rfl | h
    · exact ht.mpr hy
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h; exact ((Set.ext_iff.mp (hleg i) x).mpr ⟨hy, hi⟩).1

lemma ground_finite (F : SpikeFrame α r) : F.ground.Finite := finite_range F.emb
lemma leg_finite (F : SpikeFrame α r) (i : Fin r) : (F.leg i).Finite :=
  F.ground_finite.subset (F.leg_subset_ground i)
@[simp] lemma ncard_leg (F : SpikeFrame α r) (i : Fin r) : (F.leg i).ncard = 2 :=
  ncard_pair (F.legX_ne_legY i i)

@[simp] lemma ncard_ground (F : SpikeFrame α r) : F.ground.ncard = 2 * r + 1 := by
  rw [ground, ncard_range_of_injective F.emb.injective, Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega

lemma sdiff_tip_eq_iUnion_leg (F : SpikeFrame α r) {X : Set α} (hX : X ⊆ F.ground) :
    X \ {F.tip} = ⋃ i, (X ∩ F.leg i) := by
  ext x; simp only [mem_sdiff, mem_singleton_iff, mem_iUnion, mem_inter_iff]
  refine ⟨fun ⟨hxX, hxt⟩ ↦ ?_, fun ⟨i, hxX, hxi⟩ ↦ ⟨hxX, fun h ↦ F.tip_notMem_leg i (h ▸ hxi)⟩⟩
  rcases mem_insert_iff.mp (F.ground_eq_insert_iUnion_leg ▸ hX hxX) with rfl | h
  · exact False.elim (hxt rfl)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h; exact ⟨i, hxX, hi⟩

lemma ncard_sdiff_tip_eq_sum_leg (F : SpikeFrame α r) {X : Set α} (hX : X ⊆ F.ground) :
    (X \ {F.tip}).ncard = ∑ i : Fin r, (X ∩ F.leg i).ncard := by
  rw [F.sdiff_tip_eq_iUnion_leg hX]
  exact ncard_iUnion_fintype (fun i ↦ (F.ground_finite.subset hX).subset inter_subset_left)
    (fun i j hij ↦ (F.disjoint_leg hij).mono inter_subset_right inter_subset_right)

/-- Re-index a `SpikeFrame α r` by permuting the `r` legs along `σ : Equiv.Perm (Fin r)` and
swapping `legX i ↔ legY i` on legs where `flip i = true`. -/
def reindex (F : SpikeFrame α r) (σ : Equiv.Perm (Fin r)) (flip : Fin r → Bool) :
    SpikeFrame α r where
  emb :=
    (Equiv.toEmbedding
      { toFun := fun | none => none | some (i, b) => some (σ i, bne (flip i) b)
        invFun := fun | none => none | some (j, b) => some (σ.symm j, bne (flip (σ.symm j)) b)
        left_inv := by
          rintro (_ | ⟨i, b⟩); · rfl
          simp only [Equiv.symm_apply_apply]; cases flip i <;> cases b <;> rfl
        right_inv := by
          rintro (_ | ⟨j, b⟩); · rfl
          simp only [Equiv.apply_symm_apply]; cases flip (σ.symm j) <;> cases b <;> rfl }).trans
      F.emb

@[simp] lemma reindex_tip (F : SpikeFrame α r) (σ : Equiv.Perm (Fin r)) (flip : Fin r → Bool) :
    (F.reindex σ flip).tip = F.tip := rfl
lemma reindex_legX (F : SpikeFrame α r) (σ : Equiv.Perm (Fin r)) (flip : Fin r → Bool)
    (i : Fin r) : (F.reindex σ flip).legX i = if flip i then F.legY (σ i) else F.legX (σ i) := by
  change F.emb (some (σ i, flip i != false)) = _; cases flip i <;> rfl
lemma reindex_legY (F : SpikeFrame α r) (σ : Equiv.Perm (Fin r)) (flip : Fin r → Bool)
    (i : Fin r) : (F.reindex σ flip).legY i = if flip i then F.legX (σ i) else F.legY (σ i) := by
  change F.emb (some (σ i, flip i != true)) = _; cases flip i <;> rfl
@[simp] lemma reindex_leg (F : SpikeFrame α r) (σ : Equiv.Perm (Fin r)) (flip : Fin r → Bool)
    (i : Fin r) : (F.reindex σ flip).leg i = F.leg (σ i) := by
  rw [leg, reindex_legX, reindex_legY]; cases flip i <;> [rfl; simp [leg, pair_comm]]

@[simp] lemma reindex_ground (F : SpikeFrame α r) (σ : Equiv.Perm (Fin r)) (flip : Fin r → Bool) :
    (F.reindex σ flip).ground = F.ground := by
  rw [ground_eq_insert_iUnion_leg, ground_eq_insert_iUnion_leg, reindex_tip]
  congr 1; ext x; simp only [mem_iUnion, reindex_leg]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

/-- Three-element circuits `{t, xᵢ, yᵢ}` containing the tip and one full leg. -/
def c1 (F : SpikeFrame α r) : Set (Set α) := range fun i ↦ insert F.tip (F.leg i)
/-- Four-element circuits `{xᵢ, yᵢ, xⱼ, yⱼ}` consisting of two distinct full legs. -/
def c2 (F : SpikeFrame α r) : Set (Set α) := {C | ∃ i j : Fin r, i ≠ j ∧ C = F.leg i ∪ F.leg j}

/-- A subset `Z ⊆ F.ground` is a transversal leg set if `Z.ncard = r` and `Z` meets every leg of `F`
in exactly one element. -/
def IsTransversalLegSet (F : SpikeFrame α r) (Z : Set α) : Prop :=
  Z ⊆ F.ground ∧ Z.ncard = r ∧ ∀ i : Fin r, (Z ∩ F.leg i).ncard = 1

lemma IsTransversalLegSet.subset_ground {F : SpikeFrame α r} {Z : Set α}
    (hZ : F.IsTransversalLegSet Z) : Z ⊆ F.ground := hZ.1
lemma IsTransversalLegSet.finite {F : SpikeFrame α r} {Z : Set α}
    (hZ : F.IsTransversalLegSet Z) : Z.Finite := F.ground_finite.subset hZ.1
lemma IsTransversalLegSet.ncard_eq {F : SpikeFrame α r} {Z : Set α}
    (hZ : F.IsTransversalLegSet Z) : Z.ncard = r := hZ.2.1
lemma IsTransversalLegSet.ncard_inter_leg {F : SpikeFrame α r} {Z : Set α}
    (hZ : F.IsTransversalLegSet Z) (i : Fin r) : (Z ∩ F.leg i).ncard = 1 := hZ.2.2 i

lemma IsTransversalLegSet.tip_notMem {F : SpikeFrame α r} {Z : Set α}
    (hZ : F.IsTransversalLegSet Z) : F.tip ∉ Z := fun ht ↦ by
  have h1 := ncard_sdiff_singleton_mem ht hZ.finite
  have h2 := F.ncard_sdiff_tip_eq_sum_leg hZ.subset_ground
  simp only [hZ.ncard_inter_leg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at h2
  have := hZ.ncard_eq; omega

lemma IsTransversalLegSet.eq_iUnion_inter_leg {F : SpikeFrame α r} {Z : Set α}
    (hZ : F.IsTransversalLegSet Z) : Z = ⋃ i, (Z ∩ F.leg i) := by
  simpa [sdiff_singleton_eq_self hZ.tip_notMem] using F.sdiff_tip_eq_iUnion_leg hZ.subset_ground

/-- Transversal leg set selecting `F.legY i` when `b i = true` and `F.legX i` when `b i = false`. -/
def transversalSet (F : SpikeFrame α r) (b : Fin r → Bool) : Set α :=
  range fun i ↦ if b i then F.legY i else F.legX i

lemma transversalSet_def (F : SpikeFrame α r) (b : Fin r → Bool) :
    F.transversalSet b = range fun i ↦ if b i then F.legY i else F.legX i := rfl

lemma isTransversalLegSet_transversalSet (F : SpikeFrame α r) (b : Fin r → Bool) :
    F.IsTransversalLegSet (F.transversalSet b) := by
  have hmem : ∀ i, (if b i then F.legY i else F.legX i) ∈ F.leg i := fun i ↦ by
    cases b i <;> [exact F.legX_mem_leg i; exact F.legY_mem_leg i]
  have hinj : Injective (fun i : Fin r ↦ if b i then F.legY i else F.legX i) := fun i j h ↦ by
    have hj' : (if b i then F.legY i else F.legX i) ∈ F.leg j := by
      dsimp only at h; rw [h]; exact hmem j
    exact F.mem_leg_inj (hmem i) hj'
  refine ⟨by rintro _ ⟨i, rfl⟩; exact F.leg_subset_ground i (hmem i),
    by rw [transversalSet, ncard_range_of_injective hinj, Nat.card_fin], fun i ↦ ?_⟩
  have heq : F.transversalSet b ∩ F.leg i = {if b i then F.legY i else F.legX i} := by
    ext x; simp only [transversalSet, mem_inter_iff, mem_range, mem_singleton_iff]
    refine ⟨fun ⟨⟨j, hx⟩, hxi⟩ ↦ ?_, fun h ↦ ⟨⟨i, h.symm⟩, h.symm ▸ hmem i⟩⟩
    exact F.mem_leg_inj (hx ▸ hmem j) hxi ▸ hx.symm
  rw [heq, ncard_singleton]

/-- Non-spanning `(r + 1)`-subsets of `F.ground` containing no member of `c1 ∪ c2 ∪ C₃`. -/
def c4 (F : SpikeFrame α r) (C₃ : Set (Set α)) : Set (Set α) :=
  {C | C ⊆ F.ground ∧ C.ncard = r + 1 ∧ ∀ C' ∈ F.c1 ∪ F.c2 ∪ C₃, ¬ C' ⊆ C}

@[simp] lemma reindex_c1 (F : SpikeFrame α r) (σ : Equiv.Perm (Fin r)) (flip : Fin r → Bool) :
    (F.reindex σ flip).c1 = F.c1 := by
  ext C; simp only [c1, mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, by simpa using hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

@[simp] lemma reindex_c2 (F : SpikeFrame α r) (σ : Equiv.Perm (Fin r)) (flip : Fin r → Bool) :
    (F.reindex σ flip).c2 = F.c2 := by
  ext C; simp only [c2, mem_ofPred_eq, reindex_leg]
  exact ⟨fun ⟨i, j, hne, hC⟩ ↦ ⟨σ i, σ j, σ.injective.ne hne, hC⟩,
    fun ⟨i, j, hne, hC⟩ ↦ ⟨σ.symm i, σ.symm j, σ.symm.injective.ne hne, by simpa using hC⟩⟩

@[simp] lemma reindex_isTransversalLegSet_iff (F : SpikeFrame α r) (σ : Equiv.Perm (Fin r))
    (flip : Fin r → Bool) {Z : Set α} :
    (F.reindex σ flip).IsTransversalLegSet Z ↔ F.IsTransversalLegSet Z := by
  simp only [IsTransversalLegSet, reindex_ground, reindex_leg]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h j ↦ by simpa using h (σ.symm j), fun h i ↦ h (σ i)⟩

@[simp] lemma reindex_c4 (F : SpikeFrame α r) (σ : Equiv.Perm (Fin r)) (flip : Fin r → Bool)
    (C₃ : Set (Set α)) : (F.reindex σ flip).c4 C₃ = F.c4 C₃ := by simp [c4]

end SpikeFrame

/-- Full circuit family `c1 ∪ c2 ∪ C₃ ∪ c4 C₃` associated with `(F, C₃)`. -/
def spikeCircuitFamily (F : SpikeFrame α r) (C₃ : Set (Set α)) : Set (Set α) :=
  F.c1 ∪ F.c2 ∪ C₃ ∪ F.c4 C₃

@[simp] lemma spikeCircuitFamily_reindex (F : SpikeFrame α r) (σ : Equiv.Perm (Fin r))
    (flip : Fin r → Bool) (C₃ : Set (Set α)) :
    spikeCircuitFamily (F.reindex σ flip) C₃ = spikeCircuitFamily F C₃ := by
  simp [spikeCircuitFamily]

private lemma c1_subset_ground_and_ncard (F : SpikeFrame α r) {C : Set α} (hC : C ∈ F.c1) :
    C ⊆ F.ground ∧ C.ncard = 3 := by
  obtain ⟨i, rfl⟩ := hC
  exact ⟨insert_subset F.tip_mem_ground (F.leg_subset_ground i),
    by rw [ncard_insert_of_notMem (F.tip_notMem_leg i) (F.leg_finite i), F.ncard_leg]⟩

private lemma c2_subset_ground_and_ncard (F : SpikeFrame α r) {C : Set α} (hC : C ∈ F.c2) :
    C ⊆ F.ground ∧ C.ncard = 4 ∧ F.tip ∉ C := by
  obtain ⟨i, j, hne, rfl⟩ := hC
  exact ⟨union_subset (F.leg_subset_ground i) (F.leg_subset_ground j),
    by rw [ncard_union_eq (F.disjoint_leg hne) (F.leg_finite i) (F.leg_finite j),
      F.ncard_leg, F.ncard_leg], by simp [F.tip_notMem_leg]⟩

private lemma spikeCircuitFamily_subset_ground {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hC₃ : ∀ Z ∈ C₃, F.IsTransversalLegSet Z) {C : Set α} (hC : C ∈ spikeCircuitFamily F C₃) :
    C ⊆ F.ground := by
  rcases hC with ((h1 | h2) | h3) | h4
  exacts [(c1_subset_ground_and_ncard F h1).1, (c2_subset_ground_and_ncard F h2).1,
    (hC₃ C h3).subset_ground, h4.1]

private lemma spikeCircuitFamily_antichain {F : SpikeFrame α r} (hr : 3 ≤ r) {C₃ : Set (Set α)}
    (hC₃ : ∀ Z ∈ C₃, F.IsTransversalLegSet Z) {C C' : Set α}
    (hC : C ∈ spikeCircuitFamily F C₃) (hC' : C' ∈ spikeCircuitFamily F C₃) (hsub : C' ⊆ C) :
    C' = C := by
  have hCfin : C.Finite := F.ground_finite.subset (spikeCircuitFamily_subset_ground hC₃ hC)
  have hle : C'.ncard ≤ C.ncard := ncard_le_ncard hsub hCfin
  rcases hC with ((hc1 | hc2) | hc3) | hc4
  · have ⟨_, hcardC⟩ := c1_subset_ground_and_ncard F hc1
    rcases hC' with ((h1' | h2') | h3') | h4'
    · exact eq_of_subset_of_ncard_le hsub (by rw [hcardC, (c1_subset_ground_and_ncard F h1').2])
        hCfin
    · have := (c2_subset_ground_and_ncard F h2').2.1; omega
    · obtain ⟨i, rfl⟩ := hc1
      have hsub' : C' ⊆ F.leg i := fun x hx ↦
        (mem_insert_iff.mp (hsub hx)).resolve_left fun hxt ↦ (hC₃ C' h3').tip_notMem (hxt ▸ hx)
      have := ncard_le_ncard hsub' (F.leg_finite i)
      rw [(hC₃ C' h3').ncard_eq, F.ncard_leg] at this; omega
    · have := h4'.2.1; omega
  · have ⟨_, hcardC, htipC⟩ := c2_subset_ground_and_ncard F hc2
    rcases hC' with ((h1' | h2') | h3') | h4'
    · obtain ⟨i, rfl⟩ := h1'; exact False.elim (htipC (hsub (mem_insert _ _)))
    · exact eq_of_subset_of_ncard_le hsub
        (by rw [hcardC, (c2_subset_ground_and_ncard F h2').2.1]) hCfin
    · obtain ⟨i, j, hne, rfl⟩ := hc2
      have h1 := ncard_sdiff_singleton_mem (mem_univ i) finite_univ
      have h2 := ncard_sdiff_singleton_mem (show j ∈ univ \ {i} by simp [hne.symm])
        finite_univ.sdiff
      rw [ncard_univ, Nat.card_fin] at h1
      obtain ⟨k, ⟨_, hki⟩, hkj⟩ :=
        nonempty_of_ncard_ne_zero (s := ((univ : Set (Fin r)) \ {i}) \ {j}) (by omega)
      obtain ⟨x, hxC', hxleg⟩ := nonempty_of_ncard_ne_zero
        (by rw [(hC₃ C' h3').ncard_inter_leg k]; exact one_ne_zero)
      rcases hsub hxC' with hxi | hxj
      · exact False.elim (hki (mem_singleton_iff.mpr (F.mem_leg_inj hxleg hxi)))
      · exact False.elim (hkj (mem_singleton_iff.mpr (F.mem_leg_inj hxleg hxj)))
    · have hEq : C' = C := eq_of_subset_of_ncard_le hsub (by have := h4'.2.1; omega) hCfin
      exact False.elim (h4'.2.2 C (Or.inl (Or.inr hc2)) hEq.symm.subset)
  · have htrC := hC₃ C hc3
    rcases hC' with ((h1' | h2') | h3') | h4'
    · obtain ⟨i, rfl⟩ := h1'; exact False.elim (htrC.tip_notMem (hsub (mem_insert _ _)))
    · obtain ⟨i, j, _, rfl⟩ := h2'
      have := ncard_le_ncard (subset_inter (subset_union_left.trans hsub) Subset.rfl)
        (htrC.finite.subset inter_subset_left)
      rw [F.ncard_leg, htrC.ncard_inter_leg] at this; omega
    · exact eq_of_subset_of_ncard_le hsub (by rw [htrC.ncard_eq, (hC₃ C' h3').ncard_eq]) hCfin
    · have := h4'.2.1; have := htrC.ncard_eq; omega
  · rcases hC' with (h12 | h3') | h4'
    · exact False.elim (hc4.2.2 C' (Or.inl h12) hsub)
    · exact False.elim (hc4.2.2 C' (Or.inr h3') hsub)
    · exact eq_of_subset_of_ncard_le hsub (by rw [hc4.2.1, h4'.2.1]) hCfin

/-- If `Z₁, Z₂ ∈ C₃` are distinct transversal leg sets with `(Z₁ ∩ Z₂).ncard ≥ r - 1` and
`e ∈ Z₁ ∩ Z₂`, then `(Z₁ ∪ Z₂) \ {e}` contains no subset in `spikeCircuitFamily F C₃`. -/
lemma not_subset_spikeCircuitFamily_union_sdiff {F : SpikeFrame α r} (hr : 3 ≤ r)
    {C₃ : Set (Set α)} (hC₃ : ∀ Z ∈ C₃, F.IsTransversalLegSet Z) {Z₁ Z₂ : Set α}
    (hZ₁ : Z₁ ∈ C₃) (hZ₂ : Z₂ ∈ C₃) (hne : Z₁ ≠ Z₂)
    (hinter : r - 1 ≤ (Z₁ ∩ Z₂).ncard) {e : α} (he : e ∈ Z₁ ∩ Z₂)
    {C : Set α} (hC : C ∈ spikeCircuitFamily F C₃) : ¬ C ⊆ (Z₁ ∪ Z₂) \ {e} := by
  intro hsub
  have htr₁ := hC₃ Z₁ hZ₁; have htr₂ := hC₃ Z₂ hZ₂
  have hcard_inter : (Z₁ ∩ Z₂).ncard = r - 1 := by
    refine le_antisymm ?_ hinter
    by_contra hgt; push Not at hgt; have _ := hr
    have heq1 := eq_of_subset_of_ncard_le (inter_subset_left : Z₁ ∩ Z₂ ⊆ Z₁)
      (by have := htr₁.ncard_eq; omega) htr₁.finite
    have heq2 := eq_of_subset_of_ncard_le (inter_subset_right : Z₁ ∩ Z₂ ⊆ Z₂)
      (by have := htr₂.ncard_eq; omega) htr₂.finite
    exact hne (heq1.symm.trans heq2)
  set W := (Z₁ ∪ Z₂) \ {e}
  have hWsub : W ⊆ F.ground :=
    sdiff_subset.trans (union_subset htr₁.subset_ground htr₂.subset_ground)
  have hWfin : W.Finite := F.ground_finite.subset hWsub
  have hWcard : W.ncard = r := by
    have h1 := ncard_union_add_ncard_inter Z₁ Z₂ htr₁.finite htr₂.finite
    have h2 : W.ncard + 1 = (Z₁ ∪ Z₂).ncard :=
      ncard_sdiff_singleton_mem (Or.inl he.1 : e ∈ Z₁ ∪ Z₂) (htr₁.finite.union htr₂.finite)
    have := htr₁.ncard_eq; have := htr₂.ncard_eq; omega
  have hWt : F.tip ∉ W := fun ⟨htU, _⟩ ↦ htU.elim htr₁.tip_notMem htr₂.tip_notMem
  obtain ⟨i₀, _, hi₀⟩ := mem_iUnion.mp (htr₁.eq_iUnion_inter_leg ▸ he.1)
  have hW_leg0 : W ∩ F.leg i₀ = ∅ := by
    have h1 : Z₁ ∩ F.leg i₀ = {e} := (eq_of_subset_of_ncard_le
      (singleton_subset_iff.mpr (⟨he.1, hi₀⟩ : e ∈ Z₁ ∩ F.leg i₀))
      (by rw [htr₁.ncard_inter_leg, ncard_singleton]) (htr₁.finite.subset inter_subset_left)).symm
    have h2 : Z₂ ∩ F.leg i₀ = {e} := (eq_of_subset_of_ncard_le
      (singleton_subset_iff.mpr (⟨he.2, hi₀⟩ : e ∈ Z₂ ∩ F.leg i₀))
      (by rw [htr₂.ncard_inter_leg, ncard_singleton]) (htr₂.finite.subset inter_subset_left)).symm
    ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hxW hxleg; rcases hxW.1 with hx₁ | hx₂
    · exact hxW.2 (mem_singleton_iff.mp (h1 ▸ ⟨hx₁, hxleg⟩))
    · exact hxW.2 (mem_singleton_iff.mp (h2 ▸ ⟨hx₂, hxleg⟩))
  rcases hC with ((⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩) | hc3) | hc4
  · exact hWt (hsub (mem_insert _ _))
  · classical
    have hni : i ≠ i₀ := fun h ↦ notMem_empty (F.legX i)
      (hW_leg0 ▸ ⟨hsub (Or.inl (F.legX_mem_leg i)), h ▸ F.legX_mem_leg i⟩)
    have hnj : j ≠ i₀ := fun h ↦ notMem_empty (F.legX j)
      (hW_leg0 ▸ ⟨hsub (Or.inr (F.legX_mem_leg j)), h ▸ F.legX_mem_leg j⟩)
    have hge1 : ∀ k : Fin r, k ≠ i₀ → 1 ≤ (W ∩ F.leg k).ncard := fun k hk ↦ by
      obtain ⟨z, hzZ₁, hzleg⟩ := nonempty_of_ncard_ne_zero
        (by rw [htr₁.ncard_inter_leg k]; exact one_ne_zero)
      exact (ncard_pos (hWfin.subset inter_subset_left)).mpr
        ⟨z, ⟨Or.inl hzZ₁, fun h ↦ hk (F.mem_leg_inj hzleg (h ▸ hi₀))⟩, hzleg⟩
    have hsum := F.ncard_sdiff_tip_eq_sum_leg hWsub; rw [sdiff_singleton_eq_self hWt] at hsum
    have hsplit := (Finset.sum_sdiff (s₁ := {i₀, i, j}) (s₂ := Finset.univ)
      (f := fun k ↦ (W ∩ F.leg k).ncard) (Finset.subset_univ _)).symm
    have hgi : (W ∩ F.leg i).ncard = 2 := by
      rw [inter_eq_self_of_subset_right (subset_union_left.trans hsub), F.ncard_leg]
    have hgj : (W ∩ F.leg j).ncard = 2 := by
      rw [inter_eq_self_of_subset_right (subset_union_right.trans hsub), F.ncard_leg]
    have h3sum : ({i₀, i, j} : Finset (Fin r)).sum (fun k ↦ (W ∩ F.leg k).ncard) = 4 := by
      rw [Finset.sum_insert (by simp [hni.symm, hnj.symm]),
        Finset.sum_insert (by simp [hij]), Finset.sum_singleton, hW_leg0, ncard_empty, hgi, hgj]
      rfl
    have hrest : (Finset.univ \ {i₀, i, j}).card ≤
        (Finset.univ \ {i₀, i, j}).sum (fun k ↦ (W ∩ F.leg k).ncard) := by
      simpa using Finset.sum_le_sum fun k hk ↦
        hge1 k fun h ↦ (Finset.mem_sdiff.mp hk).2 (by simp [h])
    have hcard_sdiff : (Finset.univ \ {i₀, i, j} : Finset (Fin r)).card = r - 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem (by simp [hni.symm, hnj.symm]),
        Finset.card_insert_of_notMem (by simp [hij]), Finset.card_singleton]
    omega
  · obtain ⟨x, hxC, hxleg⟩ := nonempty_of_ncard_ne_zero
      (by rw [(hC₃ C hc3).ncard_inter_leg i₀]; exact one_ne_zero)
    exact notMem_empty x (hW_leg0 ▸ ⟨hsub hxC, hxleg⟩)
  · have := ncard_le_ncard hsub hWfin; have := hc4.2.1; omega

/-- Concrete `r = 3` counterexample on `Fin 7` demonstrating that if `C₃` contains two transversal
leg sets `{x₀, x₁, x₂}` and `{x₀, x₁, y₂}` meeting in `r - 1 = 2` elements, then
`spikeCircuitFamily F C₃` violates circuit elimination. -/
theorem spikeCircuitFamily_not_isCircuit_fin7 :
    let F : SpikeFrame (Fin 7) 3 :=
      { emb :=
          { toFun := fun
              | none => ⟨0, by omega⟩
              | some (i, false) => ⟨i.1 + 1, by omega⟩
              | some (i, true) => ⟨i.1 + 4, by omega⟩
            inj' := by intro a b h; revert a b h; decide } }
    let Z₁ : Set (Fin 7) := {F.legX 0, F.legX 1, F.legX 2}
    let Z₂ : Set (Fin 7) := {F.legX 0, F.legX 1, F.legY 2}
    let C₃ : Set (Set (Fin 7)) := {Z₁, Z₂}
    (∀ Z ∈ C₃, F.IsTransversalLegSet Z) ∧
      (∀ C ∈ spikeCircuitFamily F C₃, ¬ C ⊆ (Z₁ ∪ Z₂) \ {F.legX 0}) ∧
      ¬ ∃ M : Matroid (Fin 7), ∀ C, M.IsCircuit C ↔ C ∈ spikeCircuitFamily F C₃ := by
  intro F Z₁ Z₂ C₃
  have hZ₁_eq : Z₁ = F.transversalSet (fun _ ↦ false) := by
    ext x; simp only [Z₁, SpikeFrame.transversalSet, mem_insert_iff, mem_singleton_iff, mem_range,
      Bool.false_eq_true, ite_false]
    constructor
    · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨i, rfl⟩; fin_cases i; exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  have hZ₂_eq : Z₂ = F.transversalSet (fun i ↦ i == 2) := by
    ext x; simp only [Z₂, SpikeFrame.transversalSet, mem_insert_iff, mem_singleton_iff, mem_range]
    constructor
    · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨i, rfl⟩; fin_cases i; exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  have htr₁ : F.IsTransversalLegSet Z₁ := hZ₁_eq ▸ F.isTransversalLegSet_transversalSet _
  have htr₂ : F.IsTransversalLegSet Z₂ := hZ₂_eq ▸ F.isTransversalLegSet_transversalSet _
  have hC₃ : ∀ Z ∈ C₃, F.IsTransversalLegSet Z := by rintro Z (rfl | rfl); exacts [htr₁, htr₂]
  have hne : Z₁ ≠ Z₂ := fun h ↦ by
    rcases (h ▸ Or.inr (Or.inr rfl) : F.legX 2 ∈ Z₂) with h0 | h1 | h2
    exacts [absurd (F.legX_inj.mp h0) (by decide), absurd (F.legX_inj.mp h1) (by decide),
      F.legX_ne_legY 2 2 h2]
  have hinter : 2 ≤ (Z₁ ∩ Z₂).ncard := by
    have hsub : {F.legX 0, F.legX 1} ⊆ Z₁ ∩ Z₂ := fun x hx ↦ by
      rcases hx with rfl | rfl <;> exact ⟨by simp [Z₁], by simp [Z₂]⟩
    have := ncard_le_ncard hsub (htr₁.finite.subset inter_subset_left)
    rwa [ncard_pair (by simp [F.legX_inj])] at this
  have hno : ∀ C ∈ spikeCircuitFamily F C₃, ¬ C ⊆ (Z₁ ∪ Z₂) \ {F.legX 0} := fun C hC ↦
    not_subset_spikeCircuitFamily_union_sdiff (r := 3) (by omega) hC₃
      (Or.inl rfl) (Or.inr rfl) hne hinter ⟨Or.inl rfl, Or.inl rfl⟩ hC
  refine ⟨hC₃, hno, fun ⟨M, hM⟩ ↦ ?_⟩
  obtain ⟨C, hCW, hCM⟩ := ((hM Z₁).mpr (Or.inl (Or.inr (Or.inl rfl)))).elimination
    ((hM Z₂).mpr (Or.inl (Or.inr (Or.inr rfl)))) hne (F.legX 0)
  exact hno C ((hM C).mp hCM) hCW

/-- Independence predicate of the spike determined by `(F, C₃)`. -/
def spikeIndep (F : SpikeFrame α r) (C₃ : Set (Set α)) (I : Set α) : Prop :=
  I ⊆ F.ground ∧ I.ncard ≤ r ∧ ∀ C ∈ F.c1 ∪ F.c2 ∪ C₃, ¬ C ⊆ I

lemma spikeIndep_def (F : SpikeFrame α r) (C₃ : Set (Set α)) (I : Set α) :
    spikeIndep F C₃ I = (I ⊆ F.ground ∧ I.ncard ≤ r ∧ ∀ C ∈ F.c1 ∪ F.c2 ∪ C₃, ¬ C ⊆ I) := rfl

private lemma spikeIndep_iff_forall_not_subset (F : SpikeFrame α r) (C₃ : Set (Set α))
    {I : Set α} :
    spikeIndep F C₃ I ↔ I ⊆ F.ground ∧ ∀ C ∈ spikeCircuitFamily F C₃, ¬ C ⊆ I := by
  refine ⟨fun ⟨hE, hcard, hno⟩ ↦ ⟨hE, fun C hC hCI ↦ ?_⟩, fun ⟨hE, hno⟩ ↦ ⟨hE, ?_, ?_⟩⟩
  · rcases hC with h123 | h4
    · exact hno C h123 hCI
    · have := ncard_le_ncard hCI (F.ground_finite.subset hE); have := h4.2.1; omega
  · by_contra hgt; push Not at hgt
    obtain ⟨C, hCI, hCcard⟩ := exists_subset_card_eq (s := I) hgt
    exact hno C (Or.inr ⟨hCI.trans hE, hCcard, fun C' hC' hC'C ↦
      hno C' (Or.inl hC') (hC'C.trans hCI)⟩) hCI
  · exact fun C hC ↦ hno C (Or.inl hC)

private lemma c1_c2_free_iff_subsingleton_full_parts (F : SpikeFrame α r) {X : Set α} :
    (∀ C ∈ F.c1 ∪ F.c2, ¬ C ⊆ X) ↔ {p : Option (Fin r) | F.part p ⊆ X}.Subsingleton := by
  refine ⟨fun h p₁ hp₁ p₂ hp₂ ↦ by
    by_contra hne; cases p₁ <;> cases p₂
    exacts [hne rfl, h _ (Or.inl ⟨_, rfl⟩) (insert_subset (hp₁ rfl) hp₂),
      h _ (Or.inl ⟨_, rfl⟩) (insert_subset (hp₂ rfl) hp₁),
      h _ (Or.inr ⟨_, _, fun hij ↦ hne (congrArg some hij), rfl⟩) (union_subset hp₁ hp₂)], ?_⟩
  rintro hsub C (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩) hCX
  · exact (Option.some_ne_none i).symm
      (hsub (singleton_subset_iff.mpr (hCX (mem_insert _ _))) ((subset_insert _ _).trans hCX))
  · exact hij (Option.some_injective _
      (hsub (subset_union_left.trans hCX) (subset_union_right.trans hCX)))

private lemma ncard_inter_leg_le_one_of_not_subset (F : SpikeFrame α r) {X : Set α} {i : Fin r}
    (hnot : ¬ F.leg i ⊆ X) : (X ∩ F.leg i).ncard ≤ 1 := by
  have hlt := ncard_lt_ncard ((inter_subset_right : X ∩ F.leg i ⊆ F.leg i).ssubset_of_ne fun heq ↦
    hnot (heq ▸ inter_subset_left)) (F.leg_finite i)
  rw [F.ncard_leg] at hlt; omega

private lemma spikeIndep_aug {F : SpikeFrame α r} (hr : 3 ≤ r) {C₃ : Set (Set α)}
    (hC₃_sub : ∀ Z ∈ C₃, F.IsTransversalLegSet Z)
    (hC₃_inter : ∀ Z₁ ∈ C₃, ∀ Z₂ ∈ C₃, Z₁ ≠ Z₂ → (Z₁ ∩ Z₂).ncard ≤ r - 2)
    ⦃I J : Set α⦄ (hI : spikeIndep F C₃ I) (hJ : spikeIndep F C₃ J) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ spikeIndep F C₃ (insert e I) := by
  classical
  have hIfin : I.Finite := F.ground_finite.subset hI.1
  have hJfin : J.Finite := F.ground_finite.subset hJ.1
  have hIfull := (c1_c2_free_iff_subsingleton_full_parts F).mp fun C hC ↦ hI.2.2 C (Or.inl hC)
  have hJfull := (c1_c2_free_iff_subsingleton_full_parts F).mp fun C hC ↦ hJ.2.2 C (Or.inl hC)
  by_cases hex_full : ∃ p₀ : Option (Fin r), F.part p₀ ⊆ I
  · obtain ⟨p₀, hp₀⟩ := hex_full
    let L : Finset (Fin r) := Finset.univ.filter fun i ↦ (I ∩ F.leg i).Nonempty
    let U : Set α := insert F.tip (⋃ i ∈ L, F.leg i)
    have hIL_sum : (I \ {F.tip}).ncard = ∑ i ∈ L, (I ∩ F.leg i).ncard := by
      rw [F.ncard_sdiff_tip_eq_sum_leg hI.1]
      symm; refine Finset.sum_subset (Finset.subset_univ L) fun i _ hiL ↦ ?_
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_nonempty_iff_eq_empty] at hiL
      rw [hiL, ncard_empty]
    have hIcard : I.ncard = L.card + 1 := by
      cases p₀ with
      | none =>
        have htI : F.tip ∈ I := hp₀ rfl
        have h1 : ∀ i ∈ L, (I ∩ F.leg i).ncard = 1 := fun i hi ↦ by
          have hle := ncard_inter_leg_le_one_of_not_subset F fun hsub ↦
            Option.some_ne_none i (hIfull hsub hp₀)
          have hpos := (ncard_pos (hIfin.subset inter_subset_left)).mpr (Finset.mem_filter.mp hi).2
          omega
        have := ncard_sdiff_singleton_mem htI hIfin
        rw [hIL_sum, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one] at this; omega
      | some i₀ =>
        have htI : F.tip ∉ I := fun ht ↦
          (Option.some_ne_none i₀).symm (hIfull (singleton_subset_iff.mpr ht) hp₀)
        have hp₀' : F.leg i₀ ⊆ I := hp₀
        have hi₀L : i₀ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨F.legX i₀, hp₀' (F.legX_mem_leg i₀), F.legX_mem_leg i₀⟩⟩
        have h1 : ∀ i ∈ L.erase i₀, (I ∩ F.leg i).ncard = 1 := fun i hi ↦ by
          have hle := ncard_inter_leg_le_one_of_not_subset F fun hsub ↦
            (Finset.mem_erase.mp hi).1 (Option.some_injective _ (hIfull hsub hp₀))
          have hpos := (ncard_pos (hIfin.subset inter_subset_left)).mpr
            (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
          omega
        have hsum : (I \ {F.tip}).ncard = L.card + 1 := by
          rw [hIL_sum, ← Finset.add_sum_erase _ _ hi₀L, inter_eq_self_of_subset_right hp₀',
            F.ncard_leg, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem hi₀L]
          have := Finset.card_pos.mpr ⟨i₀, hi₀L⟩; omega
        rwa [sdiff_singleton_eq_self htI] at hsum
    have hJU_le : (J ∩ U).ncard ≤ L.card + 1 := by
      have hJUsdiff : ((J ∩ U) \ {F.tip}).ncard = ∑ i ∈ L, (J ∩ F.leg i).ncard := by
        rw [F.ncard_sdiff_tip_eq_sum_leg (inter_subset_left.trans hJ.1)]
        have hcongr : ∀ i : Fin r, (J ∩ U ∩ F.leg i).ncard =
            if i ∈ L then (J ∩ F.leg i).ncard else 0 := fun i ↦ by
          by_cases hiL : i ∈ L
          · have heq : J ∩ U ∩ F.leg i = J ∩ F.leg i := by
              ext x; simp only [U, mem_inter_iff, mem_insert_iff, mem_iUnion]
              exact ⟨fun ⟨⟨hxJ, _⟩, hxi⟩ ↦ ⟨hxJ, hxi⟩,
                fun ⟨hxJ, hxi⟩ ↦ ⟨⟨hxJ, Or.inr ⟨i, hiL, hxi⟩⟩, hxi⟩⟩
            simp [hiL, heq]
          · have heq : J ∩ U ∩ F.leg i = ∅ := by
              ext x; simp only [U, mem_inter_iff, mem_insert_iff, mem_iUnion,
                mem_empty_iff_false, iff_false, not_and]
              rintro ⟨_, rfl | ⟨j, hjL, hxj⟩⟩ hxi
              exacts [F.tip_notMem_leg i hxi, hiL (F.mem_leg_inj hxi hxj ▸ hjL)]
            simp [hiL, heq]
        rw [Finset.sum_congr rfl fun i _ ↦ hcongr i, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
      by_cases htJ : F.tip ∈ J
      · have hcard1 := ncard_sdiff_singleton_mem (⟨htJ, Or.inl rfl⟩ : F.tip ∈ J ∩ U)
          (hJfin.subset inter_subset_left)
        have hsum : ∑ i ∈ L, (J ∩ F.leg i).ncard ≤ ∑ _ ∈ L, 1 := Finset.sum_le_sum fun i _ ↦
          ncard_inter_leg_le_one_of_not_subset F fun hsub ↦
            Option.some_ne_none i (hJfull hsub (singleton_subset_iff.mpr htJ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum; omega
      · rw [sdiff_singleton_eq_self (fun (h : F.tip ∈ J ∩ U) ↦ htJ h.1)] at hJUsdiff
        rw [hJUsdiff]
        by_cases hexJ : ∃ j₀ ∈ L, F.leg j₀ ⊆ J
        · obtain ⟨j₀, hj₀L, hj₀J⟩ := hexJ
          rw [← Finset.add_sum_erase _ _ hj₀L]
          have hj₀2 : (J ∩ F.leg j₀).ncard ≤ 2 :=
            (ncard_le_ncard inter_subset_right (F.leg_finite j₀)).trans_eq (F.ncard_leg j₀)
          have hsum : ∑ i ∈ L.erase j₀, (J ∩ F.leg i).ncard ≤ ∑ _ ∈ L.erase j₀, 1 :=
            Finset.sum_le_sum fun i hi ↦ ncard_inter_leg_le_one_of_not_subset F fun hsub ↦
              (Finset.mem_erase.mp hi).1 (Option.some_injective _ (hJfull hsub hj₀J))
          simp only [Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem hj₀L] at hsum
          have := Finset.card_pos.mpr ⟨j₀, hj₀L⟩; omega
        · push Not at hexJ
          have hsum : ∑ i ∈ L, (J ∩ F.leg i).ncard ≤ ∑ _ ∈ L, 1 :=
            Finset.sum_le_sum fun i hi ↦ ncard_inter_leg_le_one_of_not_subset F (hexJ i hi)
          simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum; omega
    have hJnotU : (J \ U).Nonempty := by
      by_contra hempty
      have hsub : J ⊆ U := fun x hxJ ↦ by_contra fun hxU ↦ hempty ⟨x, hxJ, hxU⟩
      rw [inter_eq_self_of_subset_left hsub] at hJU_le; omega
    obtain ⟨e, heJ, heU⟩ := hJnotU
    have het : e ≠ F.tip := fun h ↦ heU (Or.inl h)
    obtain ⟨ke, hke⟩ : ∃ ke : Fin r, e ∈ F.leg ke := by
      rcases mem_insert_iff.mp (F.ground_eq_insert_iUnion_leg ▸ hJ.1 heJ) with rfl | h
      exacts [False.elim (het rfl), mem_iUnion.mp h]
    have hIke : I ∩ F.leg ke = ∅ := by
      by_contra hne
      exact heU (Or.inr (mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, nonempty_iff_ne_empty.mpr hne⟩) hke))
    have heI : e ∉ I := fun heI ↦ notMem_empty e (hIke ▸ ⟨heI, hke⟩)
    have hcard_ins : (insert e I).ncard ≤ r := by
      rw [ncard_insert_of_notMem heI hIfin]; have := hJ.2.1; omega
    refine ⟨e, heJ, heI, insert_subset (hJ.1 heJ) hI.1, hcard_ins, ?_⟩
    rintro C (h12 | h3) hCsub
    · refine (c1_c2_free_iff_subsingleton_full_parts F).mpr (fun q₁ hq₁ q₂ hq₂ ↦ ?_) C h12 hCsub
      have hsame : ∀ q, F.part q ⊆ insert e I → F.part q ⊆ I := fun q hq ↦ by
        cases q with
        | none =>
          exact singleton_subset_iff.mpr ((mem_insert_iff.mp (hq rfl)).resolve_left het.symm)
        | some i =>
          by_cases hike : i = ke
          · subst hike
            have hsub_leg : F.leg i ⊆ {e} := fun x hx ↦
              (mem_insert_iff.mp (hq hx)).resolve_right fun hxI ↦ notMem_empty x (hIke ▸ ⟨hxI, hx⟩)
            have := ncard_le_ncard hsub_leg (finite_singleton e)
            rw [F.ncard_leg, ncard_singleton] at this; omega
          · exact fun x hx ↦ (mem_insert_iff.mp (hq hx)).resolve_left fun hxe ↦
              hike (F.mem_leg_inj hx (hxe ▸ hke))
      exact hIfull (hsame q₁ hq₁) (hsame q₂ hq₂)
    · have htr := hC₃_sub C h3
      cases p₀ with
      | none =>
        have h1 := ncard_sdiff_singleton_mem (mem_insert_of_mem e (hp₀ rfl)) (hIfin.insert e)
        have h2 := ncard_le_ncard (subset_sdiff_singleton hCsub htr.tip_notMem)
          (hIfin.insert e).sdiff
        have := htr.ncard_eq; omega
      | some i₀ =>
        have hlt_leg : (C ∩ F.leg i₀).ncard < (F.leg i₀).ncard := by
          rw [htr.ncard_inter_leg, F.ncard_leg]; omega
        obtain ⟨u, hu_leg, huC⟩ := exists_of_ssubset
          (inter_subset_right.ssubset_of_ne fun heq ↦ hlt_leg.ne (congrArg Set.ncard heq))
        have h1 := ncard_sdiff_singleton_mem (mem_insert_of_mem e (hp₀ hu_leg)) (hIfin.insert e)
        have h2 := ncard_le_ncard
          (subset_sdiff_singleton hCsub fun h ↦ huC ⟨h, hu_leg⟩) (hIfin.insert e).sdiff
        have := htr.ncard_eq; omega
  · push Not at hex_full
    have h_c12_any : ∀ e ∈ J \ I, ∀ C ∈ F.c1 ∪ F.c2, ¬ C ⊆ insert e I := by
      intro e ⟨heJ, _⟩
      obtain ⟨pe, hpe⟩ := mem_iUnion.mp (F.ground_eq_iUnion_part ▸ hJ.1 heJ)
      refine (c1_c2_free_iff_subsingleton_full_parts F).mpr fun q₁ hq₁ q₂ hq₂ ↦ ?_
      have hq_pe : ∀ q, F.part q ⊆ insert e I → q = pe := fun q hq ↦ by
        by_contra hne
        exact hex_full q fun x hx ↦ (mem_insert_iff.mp (hq hx)).resolve_left fun hxe ↦
          (F.disjoint_part hne).notMem_of_mem_left hx (hxe ▸ hpe)
      exact (hq_pe q₁ hq₁).trans (hq_pe q₂ hq₂).symm
    have hne_JI : (J \ I).Nonempty := by
      by_contra hempty
      have hsub : J ⊆ I := fun x hxJ ↦ by_contra fun hxI ↦ hempty ⟨x, hxJ, hxI⟩
      have := ncard_le_ncard hsub hIfin; omega
    obtain ⟨e₁, he₁J, he₁I⟩ := hne_JI
    have he₁JI : e₁ ∈ J \ I := ⟨he₁J, he₁I⟩
    by_cases hIlt : I.ncard < r - 1
    · refine ⟨e₁, he₁J, he₁I, insert_subset (hJ.1 he₁J) hI.1,
        by rw [ncard_insert_of_notMem he₁I hIfin]; omega, ?_⟩
      rintro C (h12 | h3) hCsub
      · exact h_c12_any e₁ he₁JI C h12 hCsub
      · have hle := ncard_le_ncard hCsub (hIfin.insert e₁)
        rw [(hC₃_sub C h3).ncard_eq, ncard_insert_of_notMem he₁I hIfin] at hle; omega
    · have hIeq : I.ncard = r - 1 := by have := hJ.2.1; omega
      have hJeq : J.ncard = r := by have := hJ.2.1; omega
      by_cases hJI1 : (J \ I).ncard ≤ 1
      · have hJIsing : J \ I = {e₁} := (eq_of_subset_of_ncard_le
          (singleton_subset_iff.mpr he₁JI) (by rwa [ncard_singleton]) hJfin.sdiff).symm
        have hIJ : I ⊆ J := by
          have h1 := ncard_inter_add_ncard_sdiff_eq_ncard J I hJfin
          rw [hJIsing, ncard_singleton, hJeq] at h1
          exact (eq_of_subset_of_ncard_le (inter_subset_right : J ∩ I ⊆ I) (by omega) hIfin) ▸
            inter_subset_left
        have hins_eq : insert e₁ I = J := by
          ext x; simp only [mem_insert_iff]
          refine ⟨fun h ↦ h.elim (fun hxe ↦ hxe ▸ he₁J) (fun hxI ↦ hIJ hxI), fun hxJ ↦ ?_⟩
          by_cases hxI : x ∈ I
          exacts [Or.inr hxI, Or.inl (mem_singleton_iff.mp (hJIsing ▸ (⟨hxJ, hxI⟩ : x ∈ J \ I)))]
        exact ⟨e₁, he₁J, he₁I, hins_eq ▸ hJ⟩
      · have h1 := ncard_sdiff_singleton_mem he₁JI hJfin.sdiff
        obtain ⟨e₂, he₂JI, hne21⟩ := nonempty_of_ncard_ne_zero (s := (J \ I) \ {e₁}) (by omega)
        replace hne21 : e₁ ≠ e₂ := Ne.symm (by simpa using hne21)
        by_contra hnone; push Not at hnone
        have hmemC3 : ∀ e ∈ J \ I, insert e I ∈ C₃ := fun e ⟨heJ, heI⟩ ↦ by
          have hcard_ins : (insert e I).ncard = r := by
            rw [ncard_insert_of_notMem heI hIfin]; omega
          have hnot := hnone e heJ heI
          simp only [spikeIndep, insert_subset (hJ.1 heJ) hI.1, hcard_ins, le_rfl, true_and] at hnot
          push Not at hnot; obtain ⟨C, h12 | h3, hCsub⟩ := hnot
          · exact False.elim (h_c12_any e ⟨heJ, heI⟩ C h12 hCsub)
          · rwa [← eq_of_subset_of_ncard_le hCsub (by rw [hcard_ins, (hC₃_sub C h3).ncard_eq])
              (hIfin.insert e)]
        have hZne : insert e₁ I ≠ insert e₂ I := fun heq ↦ by
          have hmem : e₁ ∈ insert e₂ I := heq ▸ mem_insert e₁ I
          rcases mem_insert_iff.mp hmem with rfl | h
          exacts [hne21 rfl, he₁I h]
        have hle := (ncard_le_ncard (subset_inter (subset_insert e₁ I) (subset_insert e₂ I))
          ((hIfin.insert e₁).subset inter_subset_left)).trans
            (hC₃_inter _ (hmemC3 e₁ he₁JI) _ (hmemC3 e₂ he₂JI) hZne)
        omega

/-- Construct the rank-`r` spike matroid on `F.ground` from `F : SpikeFrame α r` (`3 ≤ r`) and a
family `C₃` of transversal leg sets whose distinct members meet in at most `r - 2` elements. -/
def spikeMatroid (F : SpikeFrame α r) (hr : 3 ≤ r) (C₃ : Set (Set α))
    (hC₃_sub : ∀ Z ∈ C₃, F.IsTransversalLegSet Z)
    (hC₃_inter : ∀ Z₁ ∈ C₃, ∀ Z₂ ∈ C₃, Z₁ ≠ Z₂ → (Z₁ ∩ Z₂).ncard ≤ r - 2) : Matroid α :=
  (IndepMatroid.ofFinite F.ground_finite (spikeIndep F C₃)
    (by
      refine ⟨empty_subset _, by simp, fun C hC hsub ↦ ?_⟩
      rw [subset_empty_iff] at hsub; subst hsub
      rcases hC with (⟨i, h⟩ | ⟨i, j, _, h⟩) | h3
      · exact (insert_nonempty F.tip (F.leg i)).ne_empty h
      · have hleg_empty : F.leg i = ∅ := subset_empty_iff.mp (h ▸ subset_union_left)
        have := F.ncard_leg i; rw [hleg_empty, ncard_empty] at this; omega
      · have := (hC₃_sub _ h3).ncard_eq; rw [ncard_empty] at this; omega)
    (by
      exact fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1,
        (ncard_le_ncard hIJ (F.ground_finite.subset hJ.1)).trans hJ.2.1,
        fun C hC hCI ↦ hJ.2.2 C hC (hCI.trans hIJ)⟩)
    (by exact spikeIndep_aug hr hC₃_sub hC₃_inter)
    (by exact fun _ hI ↦ hI.1)).matroid

@[simp] lemma spikeMatroid_ground (F : SpikeFrame α r) (hr : 3 ≤ r) (C₃ : Set (Set α))
    hC₃_sub hC₃_inter : (spikeMatroid F hr C₃ hC₃_sub hC₃_inter).E = F.ground := rfl
@[simp] lemma spikeMatroid_indep_iff (F : SpikeFrame α r) (hr : 3 ≤ r) (C₃ : Set (Set α))
    hC₃_sub hC₃_inter {I : Set α} :
    (spikeMatroid F hr C₃ hC₃_sub hC₃_inter).Indep I ↔ spikeIndep F C₃ I := Iff.rfl

instance instFiniteSpikeMatroid (F : SpikeFrame α r) (hr : 3 ≤ r) (C₃ : Set (Set α))
    hC₃_sub hC₃_inter : (spikeMatroid F hr C₃ hC₃_sub hC₃_inter).Finite := ⟨F.ground_finite⟩

/-- The circuits of `spikeMatroid F hr C₃ hC₃_sub hC₃_inter` are precisely the sets in
`spikeCircuitFamily F C₃`. -/
@[simp] theorem spikeMatroid_isCircuit_iff (F : SpikeFrame α r) (hr : 3 ≤ r) (C₃ : Set (Set α))
    (hC₃_sub : ∀ Z ∈ C₃, F.IsTransversalLegSet Z)
    (hC₃_inter : ∀ Z₁ ∈ C₃, ∀ Z₂ ∈ C₃, Z₁ ≠ Z₂ → (Z₁ ∩ Z₂).ncard ≤ r - 2) {C : Set α} :
    (spikeMatroid F hr C₃ hC₃_sub hC₃_inter).IsCircuit C ↔ C ∈ spikeCircuitFamily F C₃ := by
  set M := spikeMatroid F hr C₃ hC₃_sub hC₃_inter
  have hdep : ∀ X, M.Dep X ↔ X ⊆ F.ground ∧ ∃ C' ∈ spikeCircuitFamily F C₃, C' ⊆ X := fun X ↦ by
    rw [Matroid.dep_iff, show M.E = F.ground from rfl, show M.Indep X ↔ _ from
      spikeIndep_iff_forall_not_subset F C₃]
    exact ⟨fun ⟨hnot, hXE⟩ ↦ ⟨hXE, by by_contra hno; push Not at hno; exact hnot ⟨hXE, hno⟩⟩,
      fun ⟨hXE, C', hC', hsub⟩ ↦ ⟨fun ⟨_, hno⟩ ↦ hno C' hC' hsub, hXE⟩⟩
  rw [Matroid.isCircuit_iff]; simp only [hdep]
  refine ⟨fun ⟨⟨_, C', hC', hC'C⟩, hmin⟩ ↦
      hmin ⟨spikeCircuitFamily_subset_ground hC₃_sub hC', C', hC', Subset.rfl⟩ hC'C ▸ hC',
    fun hC ↦ ⟨⟨spikeCircuitFamily_subset_ground hC₃_sub hC, C, hC, Subset.rfl⟩,
      fun D ⟨_, _, hC', hC'D⟩ hDC ↦ subset_antisymm hDC
        ((spikeCircuitFamily_antichain hr hC₃_sub hC hC' (hC'D.trans hDC)) ▸ hC'D)⟩⟩

/-- Necessary and sufficient condition for `spikeCircuitFamily F C₃` (`3 ≤ r`, `C₃` consisting of
transversal leg sets) to be the circuit family of a matroid on `F.ground`: distinct sets in `C₃`
intersect in at most `r - 2` elements. -/
theorem exists_matroid_isCircuit_spikeCircuitFamily_iff {F : SpikeFrame α r} (hr : 3 ≤ r)
    {C₃ : Set (Set α)} (hC₃_sub : ∀ Z ∈ C₃, F.IsTransversalLegSet Z) :
    (∃ M : Matroid α, M.E = F.ground ∧ ∀ C, M.IsCircuit C ↔ C ∈ spikeCircuitFamily F C₃) ↔
      ∀ Z₁ ∈ C₃, ∀ Z₂ ∈ C₃, Z₁ ≠ Z₂ → (Z₁ ∩ Z₂).ncard ≤ r - 2 := by
  refine ⟨fun ⟨M, _, hM⟩ Z₁ hZ₁ Z₂ hZ₂ hne ↦ ?_,
    fun hinter ↦ ⟨spikeMatroid F hr C₃ hC₃_sub hinter, rfl, fun _ ↦
      spikeMatroid_isCircuit_iff F hr C₃ hC₃_sub hinter⟩⟩
  by_contra hgt; push Not at hgt
  obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (s := Z₁ ∩ Z₂) (by omega)
  obtain ⟨C, hCW, hCM⟩ := ((hM Z₁).mpr (Or.inl (Or.inr hZ₁))).elimination
    ((hM Z₂).mpr (Or.inl (Or.inr hZ₂))) hne e
  exact not_subset_spikeCircuitFamily_union_sdiff hr hC₃_sub hZ₁ hZ₂ hne (by omega) he
    ((hM C).mp hCM) hCW

/-- `IsSpikeWith M r F C₃` states that `M` is a rank-`r` spike (`3 ≤ r`) presented by frame `F` and
transversal circuit family `C₃`. -/
def IsSpikeWith (M : Matroid α) (r : ℕ) (F : SpikeFrame α r) (C₃ : Set (Set α)) : Prop :=
  3 ≤ r ∧ (∀ Z ∈ C₃, F.IsTransversalLegSet Z) ∧ M.E = F.ground ∧
    ∀ C, M.IsCircuit C ↔ C ∈ spikeCircuitFamily F C₃

lemma isSpikeWith_def (M : Matroid α) (r : ℕ) (F : SpikeFrame α r) (C₃ : Set (Set α)) :
    IsSpikeWith M r F C₃ = (3 ≤ r ∧ (∀ Z ∈ C₃, F.IsTransversalLegSet Z) ∧ M.E = F.ground ∧
      ∀ C, M.IsCircuit C ↔ C ∈ spikeCircuitFamily F C₃) := rfl

@[simp, grind =] lemma isSpikeWith_iff {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)} :
    IsSpikeWith M r F C₃ ↔ 3 ≤ r ∧ (∀ Z ∈ C₃, F.IsTransversalLegSet Z) ∧ M.E = F.ground ∧
      ∀ C, M.IsCircuit C ↔ C ∈ spikeCircuitFamily F C₃ := Iff.rfl

/-- `IsSpike M` states that `M` is a spike of some rank `r ≥ 3`. -/
def IsSpike (M : Matroid α) : Prop :=
  ∃ r : ℕ, ∃ F : SpikeFrame α r, ∃ C₃ : Set (Set α), IsSpikeWith M r F C₃

lemma isSpike_def (M : Matroid α) :
    IsSpike M = ∃ r : ℕ, ∃ F : SpikeFrame α r, ∃ C₃ : Set (Set α), IsSpikeWith M r F C₃ := rfl
lemma isSpike_iff {M : Matroid α} :
    IsSpike M ↔ ∃ r : ℕ, ∃ F : SpikeFrame α r, ∃ C₃ : Set (Set α), IsSpikeWith M r F C₃ := Iff.rfl

lemma isSpikeWith_spikeMatroid (F : SpikeFrame α r) (hr : 3 ≤ r) (C₃ : Set (Set α))
    (hC₃_sub : ∀ Z ∈ C₃, F.IsTransversalLegSet Z)
    (hC₃_inter : ∀ Z₁ ∈ C₃, ∀ Z₂ ∈ C₃, Z₁ ≠ Z₂ → (Z₁ ∩ Z₂).ncard ≤ r - 2) :
    IsSpikeWith (spikeMatroid F hr C₃ hC₃_sub hC₃_inter) r F C₃ :=
  ⟨hr, hC₃_sub, rfl, fun _ ↦ spikeMatroid_isCircuit_iff F hr C₃ hC₃_sub hC₃_inter⟩

lemma IsSpikeWith.isSpike {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) : IsSpike M := ⟨r, F, C₃, hM⟩
lemma IsSpikeWith.three_le {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) : 3 ≤ r := hM.1
lemma IsSpikeWith.transversal_of_mem {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) {Z : Set α} (hZ : Z ∈ C₃) : F.IsTransversalLegSet Z := hM.2.1 Z hZ
lemma IsSpikeWith.ground_eq {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) : M.E = F.ground := hM.2.2.1
lemma IsSpikeWith.isCircuit_iff {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) {C : Set α} : M.IsCircuit C ↔ C ∈ spikeCircuitFamily F C₃ :=
  hM.2.2.2 C

/-- Distinct members of `C₃` in any spike `IsSpikeWith M r F C₃` intersect in at most `r - 2`
elements. -/
lemma IsSpikeWith.ncard_inter_le {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) {Z₁ Z₂ : Set α} (hZ₁ : Z₁ ∈ C₃) (hZ₂ : Z₂ ∈ C₃) (hne : Z₁ ≠ Z₂) :
    (Z₁ ∩ Z₂).ncard ≤ r - 2 :=
  (exists_matroid_isCircuit_spikeCircuitFamily_iff hM.three_le hM.2.1).mp
    ⟨M, hM.ground_eq, hM.2.2.2⟩ Z₁ hZ₁ Z₂ hZ₂ hne

/-- Every matroid satisfying `IsSpikeWith M r F C₃` coincides with `spikeMatroid`. -/
lemma IsSpikeWith.eq_spikeMatroid {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) :
    M = spikeMatroid F hM.three_le C₃ hM.2.1 (fun _ h₁ _ h₂ hne ↦ hM.ncard_inter_le h₁ h₂ hne) :=
  Matroid.ext_iff_isCircuit.mpr ⟨hM.ground_eq, fun _ ↦
    hM.isCircuit_iff.trans (spikeMatroid_isCircuit_iff _ _ _ _ _).symm⟩

lemma IsSpikeWith.indep_iff {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) {I : Set α} : M.Indep I ↔ spikeIndep F C₃ I := by
  conv_lhs => rw [hM.eq_spikeMatroid]
  rfl

lemma IsSpikeWith.finite {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) : M.Finite := ⟨hM.ground_eq ▸ F.ground_finite⟩
lemma IsSpikeWith.rankFinite {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) : M.RankFinite := by have := hM.finite; infer_instance
lemma IsSpike.finite {M : Matroid α} (hM : IsSpike M) : M.Finite :=
  let ⟨_, _, _, h⟩ := hM; h.finite
lemma IsSpike.rankFinite {M : Matroid α} (hM : IsSpike M) : M.RankFinite := by
  have := hM.finite; infer_instance

/-- Re-indexing `F` by any leg permutation and leg-wise swap preserves `IsSpikeWith` with the same
`C₃`. -/
lemma IsSpikeWith.reindex {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) (σ : Equiv.Perm (Fin r)) (flip : Fin r → Bool) :
    IsSpikeWith M r (F.reindex σ flip) C₃ := by
  refine ⟨hM.three_le, fun Z hZ ↦ (F.reindex_isTransversalLegSet_iff σ flip).mpr (hM.2.1 Z hZ),
    by simpa using hM.ground_eq, fun C ↦ ?_⟩
  rw [spikeCircuitFamily_reindex]; exact hM.isCircuit_iff

lemma isSpikeWith_reindex_iff {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (σ : Equiv.Perm (Fin r)) (flip : Fin r → Bool) :
    IsSpikeWith M r (F.reindex σ flip) C₃ ↔ IsSpikeWith M r F C₃ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reindex σ flip⟩
  have hEq : (F.reindex σ flip).reindex σ.symm (fun i ↦ flip (σ.symm i)) = F := by
    ext o; rcases o with _ | ⟨i, b⟩; · rfl
    change F.emb _ = F.emb _; congr 1; simp
  exact hEq ▸ h.reindex σ.symm (fun i ↦ flip (σ.symm i))

private lemma nonTransv_tip_base {F : SpikeFrame α r} (hr : 3 ≤ r) {C₃ : Set (Set α)}
    (hC₃_sub : ∀ Z ∈ C₃, F.IsTransversalLegSet Z) (ℓ : Fin r) :
    let B₀ : Set α := insert F.tip (F.legX '' {i : Fin r | i ≠ ℓ})
    spikeIndep F C₃ B₀ ∧ B₀.ncard = r := by
  intro B₀
  have hsub : B₀ ⊆ F.ground := insert_subset F.tip_mem_ground <|
    image_subset_iff.mpr fun i _ ↦ F.legX_mem_ground i
  have htnot : F.tip ∉ F.legX '' {i : Fin r | i ≠ ℓ} := fun ⟨i, _, h⟩ ↦ F.tip_ne_legX i h.symm
  have hcard_im : (F.legX '' {i : Fin r | i ≠ ℓ}).ncard = r - 1 := by
    rw [ncard_image_of_injective _ F.legX_injective,
      show ({i : Fin r | i ≠ ℓ} : Set (Fin r)) = univ \ {ℓ} by ext i; simp]
    have := ncard_sdiff_singleton_mem (mem_univ ℓ) finite_univ
    rw [ncard_univ, Nat.card_fin] at this; omega
  have hcard : B₀.ncard = r := by
    rw [ncard_insert_of_notMem htnot (finite_univ.subset (subset_univ _) |>.image _), hcard_im]
    omega
  refine ⟨⟨hsub, hcard.le, ?_⟩, hcard⟩
  rintro C ((⟨k, rfl⟩ | ⟨k, m, _, rfl⟩) | h3) hCB₀
  · rcases hCB₀ (Or.inr (Or.inr rfl)) with hyt | ⟨j, _, hj⟩
    exacts [F.tip_ne_legY k hyt.symm, F.legX_ne_legY j k hj]
  · rcases hCB₀ (Or.inl (Or.inr rfl)) with hyt | ⟨j, _, hj⟩
    exacts [F.tip_ne_legY k hyt.symm, F.legX_ne_legY j k hj]
  · have htr := hC₃_sub C h3
    have hCsub' : C ⊆ F.legX '' {i : Fin r | i ≠ ℓ} := fun x hx ↦
      (mem_insert_iff.mp (hCB₀ hx)).resolve_left fun hxt ↦ htr.tip_notMem (hxt ▸ hx)
    have := ncard_le_ncard hCsub' (finite_univ.subset (subset_univ _) |>.image _)
    rw [htr.ncard_eq, hcard_im] at this; omega

/-- In `IsSpikeWith M r F C₃`, `B` is a basis of `M` iff `spikeIndep F C₃ B` and `B.ncard = r`. -/
theorem IsSpikeWith.isBase_iff {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) {B : Set α} :
    M.IsBase B ↔ spikeIndep F C₃ B ∧ B.ncard = r := by
  have hr := hM.three_le; have _hfin := hM.finite
  obtain ⟨hB₀_ind, hB₀_card⟩ := nonTransv_tip_base hr hM.2.1 ⟨0, by omega⟩
  have hmax : ∀ X, spikeIndep F C₃ X → X.ncard = r → M.IsBase X := fun X hXi hXc ↦ by
    rw [Matroid.isBase_iff_maximal_indep, maximal_subset_iff]
    refine ⟨hM.indep_iff.mpr hXi, fun J hJ hsub ↦ eq_of_subset_of_ncard_le hsub ?_
      (F.ground_finite.subset (hM.indep_iff.mp hJ).1)⟩
    have := (hM.indep_iff.mp hJ).2.1; omega
  have hrank : M.rank = r := ((hmax _ hB₀_ind hB₀_card).ncard_eq_rank).symm.trans hB₀_card
  exact ⟨fun hB ↦ ⟨hM.indep_iff.mp hB.indep, hB.ncard_eq_rank.trans hrank⟩,
    fun ⟨hi, hc⟩ ↦ hmax B hi hc⟩

/-- Every spike `IsSpikeWith M r F C₃` has rank `r`. -/
theorem IsSpikeWith.rank_eq {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) : M.rank = r := by
  have hr := hM.three_le
  obtain ⟨hB₀_ind, hB₀_card⟩ := nonTransv_tip_base hr hM.2.1 ⟨0, by omega⟩
  exact ((hM.isBase_iff.mpr ⟨hB₀_ind, hB₀_card⟩).ncard_eq_rank).symm.trans hB₀_card

@[simp] theorem spikeMatroid_rank (F : SpikeFrame α r) (hr : 3 ≤ r) (C₃ : Set (Set α))
    hC₃_sub hC₃_inter : (spikeMatroid F hr C₃ hC₃_sub hC₃_inter).rank = r :=
  (isSpikeWith_spikeMatroid F hr C₃ hC₃_sub hC₃_inter).rank_eq

lemma IsSpikeWith.union_eq_ground_sdiff_of_notMem {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) {P : Set α × Set α}
    (hBP : IsBasisPair M P) {s : α} (hs : s ∈ M.E) (hsnot : s ∉ P.1 ∪ P.2) :
    P.1 ∪ P.2 = M.E \ {s} := by
  refine eq_of_subset_of_ncard_le (subset_sdiff_singleton hBP.union_subset_ground hsnot) ?_
    (hM.ground_eq ▸ F.ground_finite).sdiff
  have h1 := ncard_sdiff_singleton_mem hs (hM.ground_eq ▸ F.ground_finite)
  have h2 : M.E.ncard = 2 * r + 1 := by rw [hM.ground_eq, F.ncard_ground]
  have h3 : (P.1 ∪ P.2).ncard = 2 * r := by simpa [hM.rank_eq] using hBP.ncard_union
  omega

lemma IsSpikeWith.isColoring_deleteElem_of_notMem {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) {P : Set α × Set α}
    (hBP : IsBasisPair M P) {s : α} (hs : s ∈ M.E) (hsnot : s ∉ P.1 ∪ P.2) :
    IsColoring (M ＼ {s}) P := by
  rw [Matroid.delete_eq_restrict, ← hM.union_eq_ground_sdiff_of_notMem hBP hs hsnot]
  exact hBP.isColoring_restrict

lemma IsSpikeWith.exists_missing_elem_of_isBasisPair {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) {P : Set α × Set α} (hBP : IsBasisPair M P) :
    ∃ s ∈ M.E, P.1 ∪ P.2 = M.E \ {s} := by
  have hEfin : M.E.Finite := hM.ground_eq ▸ F.ground_finite
  have hEcard : M.E.ncard = 2 * r + 1 := by rw [hM.ground_eq, F.ncard_ground]
  have hUcard : (P.1 ∪ P.2).ncard = 2 * r := by simpa [hM.rank_eq] using hBP.ncard_union
  have h1 := ncard_inter_add_ncard_sdiff_eq_ncard M.E (P.1 ∪ P.2) hEfin
  rw [inter_eq_self_of_subset_right hBP.union_subset_ground] at h1
  obtain ⟨s, hsE, hsnot⟩ := nonempty_of_ncard_ne_zero (s := M.E \ (P.1 ∪ P.2)) (by omega)
  exact ⟨s, hsE, hM.union_eq_ground_sdiff_of_notMem hBP hsE hsnot⟩

lemma isBase_full_leg_miss_leg {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) {Z : Set α} {k ℓ : Fin r}
    (hsub : Z ⊆ F.ground \ {F.tip}) (hcard : Z.ncard = r)
    (hmiss : Disjoint (F.leg ℓ) Z) (hsplit : ∀ i, i ≠ k → i ≠ ℓ → (Z ∩ F.leg i).ncard = 1) :
    M.IsBase Z := by
  rw [hM.isBase_iff]
  refine ⟨⟨hsub.trans sdiff_subset, hcard.le, ?_⟩, hcard⟩
  rintro C ((⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩) | h3) hCZ
  · exact (hsub (hCZ (mem_insert _ _))).2 rfl
  · have hk_eq : ∀ m, F.leg m ⊆ Z → m = k := fun m hm ↦ by
      by_contra hmk; by_cases hmℓ : m = ℓ
      · subst hmℓ; exact hmiss.notMem_of_mem_left (F.legX_mem_leg m) (hm (F.legX_mem_leg m))
      · have := hsplit m hmk hmℓ; rw [inter_eq_self_of_subset_right hm, F.ncard_leg] at this; omega
    exact hij ((hk_eq i (subset_union_left.trans hCZ)).trans
      (hk_eq j (subset_union_right.trans hCZ)).symm)
  · obtain ⟨x, hxC, hxleg⟩ := nonempty_of_ncard_ne_zero
      (by rw [(hM.transversal_of_mem h3).ncard_inter_leg ℓ]; exact one_ne_zero)
    exact hmiss.notMem_of_mem_left hxleg (hCZ hxC)

lemma isBase_tip_miss_leg {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) {Z : Set α} {ℓ : Fin r}
    (hsub : Z ⊆ F.ground) (hcard : Z.ncard = r)
    (hmiss : Disjoint (F.leg ℓ) Z) (hsplit : ∀ i ≠ ℓ, (Z ∩ F.leg i).ncard ≤ 1) :
    M.IsBase Z := by
  rw [hM.isBase_iff]
  refine ⟨⟨hsub, hcard.le, ?_⟩, hcard⟩
  rintro C ((⟨i, rfl⟩ | ⟨i, j, _, rfl⟩) | h3) hCZ
  · by_cases hiℓ : i = ℓ
    · subst hiℓ; exact hmiss.notMem_of_mem_left (F.legX_mem_leg i) (hCZ (Or.inr (F.legX_mem_leg i)))
    · have := hsplit i hiℓ
      rw [inter_eq_self_of_subset_right ((subset_insert _ _).trans hCZ), F.ncard_leg] at this; omega
  · by_cases hiℓ : i = ℓ
    · subst hiℓ; exact hmiss.notMem_of_mem_left (F.legX_mem_leg i) (hCZ (Or.inl (F.legX_mem_leg i)))
    · have := hsplit i hiℓ
      rw [inter_eq_self_of_subset_right (subset_union_left.trans hCZ), F.ncard_leg] at this; omega
  · obtain ⟨x, hxC, hxleg⟩ := nonempty_of_ncard_ne_zero
      (by rw [(hM.transversal_of_mem h3).ncard_inter_leg ℓ]; exact one_ne_zero)
    exact hmiss.notMem_of_mem_left hxleg (hCZ hxC)

lemma not_isTransversalLegSet_of_disjoint_leg (F : SpikeFrame α r) {Z : Set α} {ℓ : Fin r}
    (hmiss : Disjoint (F.leg ℓ) Z) : ¬ F.IsTransversalLegSet Z := fun htr ↦ by
  obtain ⟨x, hxZ, hxleg⟩ := nonempty_of_ncard_ne_zero
    (by rw [htr.ncard_inter_leg ℓ]; exact one_ne_zero)
  exact hmiss.notMem_of_mem_left hxleg hxZ

private lemma isBase_leg_union_image {M : Matroid α} {F : SpikeFrame α r} {C₃ : Set (Set α)}
    (hM : IsSpikeWith M r F C₃) {a b : Fin r} (hab : a ≠ b) {f : Fin r → α}
    (hfinj : Injective f) (hf_leg : ∀ i, f i ∈ F.leg i) :
    M.IsBase (F.leg a ∪ f '' {i : Fin r | i ≠ a ∧ i ≠ b}) := by
  have hr := hM.three_le
  set mid : Set (Fin r) := {i : Fin r | i ≠ a ∧ i ≠ b}
  have hmid_card : mid.ncard = r - 2 := by
    have : mid = (univ \ {a}) \ {b} := by
      ext i; simp only [mid, mem_ofPred_eq, mem_sdiff, mem_univ, mem_singleton_iff, true_and]
    rw [this]
    have h1 := ncard_sdiff_singleton_mem (mem_univ a) finite_univ
    have h2 := ncard_sdiff_singleton_mem (show b ∈ univ \ {a} by simp [hab.symm]) finite_univ.sdiff
    rw [ncard_univ, Nat.card_fin] at h1; omega
  have hdj : Disjoint (F.leg a) (f '' mid) := by
    rw [disjoint_left]; rintro x hxa ⟨j, hj, rfl⟩; exact hj.1 (F.mem_leg_inj (hf_leg j) hxa)
  have hsub : F.leg a ∪ f '' mid ⊆ F.ground \ {F.tip} :=
    subset_sdiff_singleton (union_subset (F.leg_subset_ground a)
      (by rintro _ ⟨j, _, rfl⟩; exact F.leg_subset_ground j (hf_leg j)))
      (by rintro (ht | ⟨j, _, hj⟩)
          exacts [F.tip_notMem_leg a ht, F.tip_notMem_leg j (hj ▸ hf_leg j)])
  have hcard : (F.leg a ∪ f '' mid).ncard = r := by
    rw [ncard_union_eq hdj (F.leg_finite a) (finite_univ.subset (subset_univ _) |>.image _),
      F.ncard_leg, ncard_image_of_injective _ hfinj, hmid_card]; omega
  refine isBase_full_leg_miss_leg (k := a) (ℓ := b) hM hsub hcard
    (disjoint_left.mpr fun x hxb hx ↦ hx.elim (fun hxa ↦ hab (F.mem_leg_inj hxa hxb))
      (fun ⟨j, hj, hjx⟩ ↦ hj.2 (F.mem_leg_inj (hjx ▸ hf_leg j) hxb)))
    (fun j hja hjb ↦ ?_)
  have heq : (F.leg a ∪ f '' mid) ∩ F.leg j = {f j} := by
    ext x; simp only [mem_inter_iff, mem_union, mem_image, mem_singleton_iff]
    refine ⟨fun ⟨hx, hxj⟩ ↦ ?_, fun h ↦ h ▸ ⟨Or.inr ⟨j, (⟨hja, hjb⟩ : j ∈ mid), rfl⟩, hf_leg j⟩⟩
    rcases hx with hxa | ⟨m, _, rfl⟩
    exacts [False.elim (hja (F.mem_leg_inj hxj hxa)), congrArg f (F.mem_leg_inj (hf_leg m) hxj)]
  rw [heq, ncard_singleton]

/-- Deleting any element `s ∈ M.E` from a spike `M` yields a matroid whose ground set decomposes
into two disjoint bases (a coloring). -/
theorem IsSpikeWith.exists_isColoring_deleteElem {M : Matroid α} {F : SpikeFrame α r}
    {C₃ : Set (Set α)} (hM : IsSpikeWith M r F C₃) {s : α} (hs : s ∈ M.E) :
    ∃ P, IsColoring (M ＼ {s}) P := by
  have hr := hM.three_le
  let i₀ : Fin r := ⟨0, by omega⟩; let i₁ : Fin r := ⟨r - 1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]; omega
  let mid : Set (Fin r) := {i : Fin r | i ≠ i₀ ∧ i ≠ i₁}
  have hmid_symm : {i : Fin r | i ≠ i₁ ∧ i ≠ i₀} = mid := by
    ext i; simp only [mid, mem_ofPred_eq]; tauto
  by_cases hst : s = F.tip
  · subst hst
    let R : Set α := F.leg i₀ ∪ F.legX '' mid
    let B : Set α := F.leg i₁ ∪ F.legY '' mid
    have hB : M.IsBase B := by
      change M.IsBase (F.leg i₁ ∪ F.legY '' mid); rw [← hmid_symm]
      exact isBase_leg_union_image hM hi₀₁.symm F.legY_injective F.legY_mem_leg
    have hdj : Disjoint R B := by
      rw [disjoint_left]; rintro x (hx₀ | ⟨j, hj, rfl⟩) (hx₁ | ⟨m, hm, hmEq⟩)
      exacts [hi₀₁ (F.mem_leg_inj hx₀ hx₁), hm.1 (F.mem_leg_inj (hmEq ▸ Or.inr rfl) hx₀),
        hj.2 (F.mem_leg_inj (Or.inl rfl) hx₁), F.legX_ne_legY j m hmEq.symm]
    refine ⟨(R, B), hM.isColoring_deleteElem_of_notMem
      ⟨isBase_leg_union_image hM hi₀₁ F.legX_injective F.legX_mem_leg, hB, hdj⟩ hs ?_⟩
    rintro ((ht | ⟨j, _, hj⟩) | (ht | ⟨j, _, hj⟩))
    exacts [F.tip_notMem_leg i₀ ht, F.tip_ne_legX j hj.symm, F.tip_notMem_leg i₁ ht,
      F.tip_ne_legY j hj.symm]
  · classical
    obtain ⟨k, hk⟩ : ∃ k : Fin r, s ∈ F.leg k := by
      rcases mem_insert_iff.mp (F.ground_eq_insert_iUnion_leg ▸ hM.ground_eq ▸ hs) with rfl | h
      exacts [False.elim (hst rfl), mem_iUnion.mp h]
    let F' := F.reindex (Equiv.swap i₀ k)
      (fun i ↦ if i = i₀ then decide (s = F.legY k) else false)
    have hsF' : F'.legX i₀ = s := by
      simp only [F', SpikeFrame.reindex_legX, ite_true, Equiv.swap_apply_left]
      rcases hk with rfl | rfl <;> simp [F.legX_ne_legY k k]
    have hM' : IsSpikeWith M r F' C₃ := hM.reindex _ _
    let F'' := F'.reindex (Equiv.refl _) (fun i ↦ i == i₀)
    have hM'' : IsSpikeWith M r F'' C₃ := hM'.reindex _ _
    let R' : Set α := insert F''.tip (F''.legX '' {i : Fin r | i ≠ i₁})
    let B' : Set α := F'.leg i₁ ∪ F'.legY '' mid
    have hB' : M.IsBase B' := by
      change M.IsBase (F'.leg i₁ ∪ F'.legY '' mid); rw [← hmid_symm]
      exact isBase_leg_union_image hM' hi₀₁.symm F'.legY_injective F'.legY_mem_leg
    have hR'eq : R' = {F'.tip, F'.legY i₀} ∪ F'.legX '' mid := by
      ext x
      change (x = F''.tip ∨ ∃ j : Fin r, j ≠ i₁ ∧ F''.legX j = x) ↔
        (x = F'.tip ∨ x = F'.legY i₀) ∨ ∃ j : Fin r, j ∈ mid ∧ F'.legX j = x
      rw [SpikeFrame.reindex_tip]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨j, hj₁, rfl⟩)
        · exact Or.inl (Or.inl rfl)
        · rw [SpikeFrame.reindex_legX]; dsimp only [Equiv.refl_apply]
          by_cases hj₀ : j = i₀
          · subst hj₀; simp
          · simp only [beq_iff_eq, hj₀, ↓reduceIte]; exact Or.inr ⟨j, (⟨hj₀, hj₁⟩ : j ∈ mid), rfl⟩
      · rintro ((rfl | rfl) | ⟨j, hj, rfl⟩)
        exacts [Or.inl rfl, Or.inr ⟨i₀, hi₀₁, by rw [SpikeFrame.reindex_legX]; simp⟩,
          Or.inr ⟨j, hj.2, by rw [SpikeFrame.reindex_legX]; simp [hj.1]⟩]
    have hdj : Disjoint R' B' := by
      rw [hR'eq, disjoint_left]; rintro x ((rfl | rfl) | ⟨j, hj, rfl⟩) (hx₁ | ⟨m, hm, hmEq⟩)
      exacts [F'.tip_notMem_leg i₁ hx₁, F'.tip_ne_legY m hmEq.symm,
        hi₀₁ (F'.mem_leg_inj (Or.inr rfl) hx₁),
        hm.1 (F'.mem_leg_inj (hmEq ▸ Or.inr rfl) (Or.inr rfl)),
        hj.2 (F'.mem_leg_inj (Or.inl rfl) hx₁), F'.legX_ne_legY j m hmEq.symm]
    refine ⟨(R', B'), hM'.isColoring_deleteElem_of_notMem
      ⟨hM''.isBase_iff.mpr (nonTransv_tip_base hM''.three_le hM''.2.1 i₁), hB', hdj⟩ hs ?_⟩
    rw [← hsF', hR'eq]; rintro (((h | h) | ⟨j, hj, hjEq⟩) | (hx₁ | ⟨m, _, hmEq⟩))
    exacts [F'.tip_ne_legX i₀ h.symm, F'.legX_ne_legY i₀ i₀ h, hj.1 (F'.legX_inj.mp hjEq),
      hi₀₁ (F'.mem_leg_inj (Or.inl rfl) hx₁), F'.legX_ne_legY i₀ m hmEq.symm]

/-- Deleting any element `s ∈ M.E` from a spike `M` admits a coloring into two disjoint bases. -/
theorem IsSpike.exists_isColoring_deleteElem {M : Matroid α} (hM : IsSpike M) {s : α}
    (hs : s ∈ M.E) : ∃ P, IsColoring (M ＼ {s}) P := by
  obtain ⟨_, _, _, h⟩ := hM; exact h.exists_isColoring_deleteElem hs

end SpikeMatroid

end Papers.arxiv_2211_12750
