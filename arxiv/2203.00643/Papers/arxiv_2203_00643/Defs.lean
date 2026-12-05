module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Brendan Mallery, Adélie Garin, and Justin Curry, "A Lattice-Theoretic Perspective on the
Persistence Map", arXiv:2203.00643 (2022-03-01), https://arxiv.org/abs/2203.00643. Original
paper copyright (c) 2022 Brendan Mallery, Adélie Garin, Justin Curry, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Partition.Join
public import PaperLib.Order.Partition.TwoRefinement
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Combinatorial Barcodes, Merge Trees, and Lattice Filtrations

Core combinatorial and order-theoretic objects for `arXiv:2203.00643v1`: `FinPos n` ($[n]$),
`SubsetLattice n` ($\Pi_n$), `PartitionLattice n` ($\mathcal{P}_n$), combinatorial and partial
barcodes (`CombBarcode n`, `PartialBarcode n` $= \mathcal{PCB}_n$), and combinatorial and partial
merge trees (`CombMergeTree n`, `PartialMergeTree n` $= \mathcal{PCT}_n$) with stage filtrations,
covering characterizations, and connected-component leaf partitions.

## Main declarations

- `FinPos`, `FinPos.mkPos`, `FinPos.orderIsoFin`, `FinPos.card_eq`, `SubsetLattice`,
  `PartitionLattice`.
- `CombBarcode`, `CombBarcode.graph`, `CombBarcode.graph_injective`, `CombBarcode.partialStage`,
  `PartialBarcode`, `PartialBarcode.numBars`, `PartialBarcode.birthSet`, `PartialBarcode.deathSet`,
  `PartialBarcode.deathSet_eq_filter`, `PartialBarcode.exists_combBarcode_partialStage`,
  `PartialBarcode.prefixStage`, `PartialBarcode.le_iff_prefix`, `PartialBarcode.covBy_iff`,
  `PartialBarcode.birthSet_covBy_of_covBy`.
- `MergeVertex`, `isLowerVertex`, `vertexHeight`, `rootVertex`, `stageVerts`, `CombMergeTree`,
  `CombMergeTree.ofParentMap`, `CombMergeTree.canonical`, `CombMergeTree.stage`, `PartialMergeTree`,
  `PartialMergeTree.stageLevel`, `PartialMergeTree.prefixStage`, `PartialMergeTree.le_iff_prefix`,
  `PartialMergeTree.covBy_iff_stageLevel_add_one`, `PartialMergeTree.childrenOfInternal`,
  `PartialMergeTree.leafPartition`, `PartialMergeTree.leafPartition_covBy_of_covBy`.

## Source correspondence

- `arXiv:2203.00643v1` (`socg_arXiv_submission.tex`), Sections 1–2 (,
  Partition Lattice $\mathcal{P}_n$, posets $\mathcal{PCB}_n$ and $\mathcal{PCT}_n$, and leaf
  connected-component partitions).

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2203_00643

/-! ### 1. Index sets and canonical lattices -/

/-- The positive integer index set $[n] = \{1, \dots, n\}$, realized as `↥(Finset.Icc 1 n)`. -/
abbrev FinPos (n : ℕ) : Type := ↥(Icc 1 n)

namespace FinPos
section Basic
variable {n : ℕ}
/-- Every element of `FinPos n` is at least `1`. -/
theorem one_le (i : FinPos n) : 1 ≤ i.1 := (mem_Icc.mp i.2).1
/-- Every element of `FinPos n` is strictly positive. -/
theorem val_pos (i : FinPos n) : 0 < i.1 := one_le i
/-- Every element of `FinPos n` is bounded above by `n`. -/
theorem val_le (i : FinPos n) : i.1 ≤ n := (mem_Icc.mp i.2).2
/-- Construct an element of `FinPos n` from `k : ℕ` satisfying `1 ≤ k` and `k ≤ n`. -/
def mkPos (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) : FinPos n := ⟨k, mem_Icc.mpr ⟨hk1, hkn⟩⟩
/-- Definitional formula for `FinPos.mkPos`. -/
theorem mkPos_def (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    mkPos k hk1 hkn = ⟨k, mem_Icc.mpr ⟨hk1, hkn⟩⟩ := rfl
@[simp, grind =] theorem val_mkPos (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (mkPos (n := n) k hk1 hkn).1 = k := rfl
/-- Order isomorphism `FinPos n ≃o Fin n` shifting `{1, ..., n}` to `{0, ..., n - 1}`. -/
def orderIsoFin : FinPos n ≃o Fin n where
  toEquiv :=
    { toFun := fun i ↦ ⟨i.1 - 1, by have := val_pos i; have := val_le i; omega⟩
      invFun := fun k ↦ mkPos (k.1 + 1) (by omega) (by omega)
      left_inv := fun i ↦ Subtype.ext (by have := val_pos i; simp only [val_mkPos]; omega)
      right_inv := fun k ↦ Fin.ext (by simp only [val_mkPos]; omega) }
  map_rel_iff' {i j} := by
    change (⟨i.1 - 1, _⟩ : Fin n) ≤ ⟨j.1 - 1, _⟩ ↔ i ≤ j
    rw [Fin.mk_le_mk, ← Subtype.coe_le_coe]; have := val_pos i; have := val_pos j; omega
@[simp, grind =] theorem val_orderIsoFin (i : FinPos n) : (orderIsoFin i).1 = i.1 - 1 := rfl
@[simp, grind =] theorem val_orderIsoFin_symm (k : Fin n) :
    ((orderIsoFin (n := n)).symm k).1 = k.1 + 1 := rfl
/-- The cardinality of `FinPos n` equals `n`. -/
theorem card_eq : Fintype.card (FinPos n) = n :=
  (Fintype.card_congr orderIsoFin.toEquiv).trans (Fintype.card_fin n)
end Basic
/-- `FinPos 0` is empty since no natural number lies in `[1, 0]`. -/
instance instIsEmptyZero : IsEmpty (FinPos 0) :=
  ⟨fun i ↦ by have := one_le i; have := val_le i; omega⟩
private lemma card_filter_val_le (n k : ℕ) :
    #(univ.filter fun j : FinPos n ↦ j.1 ≤ k) = min k n := by
  have himg : (univ.filter fun j : FinPos n ↦ j.1 ≤ k).image Subtype.val = Icc 1 (min k n) := by
    ext m; simp only [mem_image, mem_filter, mem_univ, true_and, mem_Icc]
    exact ⟨fun ⟨j, hjk, hjm⟩ ↦ hjm ▸ ⟨one_le j, le_min hjk (val_le j)⟩, fun ⟨hm1, hmk⟩ ↦
      ⟨mkPos m hm1 (hmk.trans (Nat.min_le_right k n)), hmk.trans (Nat.min_le_left k n), rfl⟩⟩
  rw [← card_image_of_injective _ Subtype.val_injective, himg, Nat.card_Icc]; omega
end FinPos

/-- The subset lattice $\Pi_n = \mathcal{P}([n])$ of subsets of `FinPos n`, ordered by `⊆`. -/
abbrev SubsetLattice (n : ℕ) : Type := Finset (FinPos n)
/-- The partition lattice $\mathcal{P}_n$ of finite partitions of $\mathbf{n} = \{0, \dots, n\}$. -/
abbrev PartitionLattice (n : ℕ) : Type := Finpartition (univ : Finset (Fin (n + 1)))

/-! ### 2. Combinatorial barcodes and partial combinatorial barcodes -/

/-- A combinatorial barcode with `n` bars, encoded as a permutation of $[n] = \{1, \dots, n\}$. -/
abbrev CombBarcode (n : ℕ) : Type := Equiv.Perm (FinPos n)

section CombBarcodeGraph
variable {n : ℕ}
/-- The graph $\{(i, \sigma(i)) \mid i \in [n]\}$ of a combinatorial barcode $\sigma$. -/
def CombBarcode.graph (σ : CombBarcode n) : Finset (FinPos n × FinPos n) :=
  univ.image fun i ↦ (i, σ i)
/-- Definitional formula for `CombBarcode.graph`. -/
theorem CombBarcode.graph_def (σ : CombBarcode n) : σ.graph = univ.image fun i ↦ (i, σ i) := rfl
@[simp, grind =] theorem CombBarcode.mem_graph_iff {σ : CombBarcode n} {p : FinPos n × FinPos n} :
    p ∈ σ.graph ↔ σ p.1 = p.2 := by
  rw [CombBarcode.graph_def, mem_image]
  exact ⟨fun ⟨_, _, h⟩ ↦ by rw [← h], fun h ↦ ⟨p.1, mem_univ _, Prod.ext rfl h⟩⟩
@[simp, grind =] theorem CombBarcode.card_graph (σ : CombBarcode n) : #σ.graph = n := by
  rw [CombBarcode.graph_def, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    card_univ, FinPos.card_eq]
/-- A combinatorial barcode is uniquely determined by its bar-set graph. -/
theorem CombBarcode.graph_injective : Function.Injective (CombBarcode.graph (n := n)) :=
  fun σ₁ σ₂ h ↦ Equiv.ext fun i ↦ by
    have hm : (i, σ₁ i) ∈ σ₂.graph := h ▸ CombBarcode.mem_graph_iff.mpr rfl
    exact (CombBarcode.mem_graph_iff.mp hm).symm
@[simp, grind =] theorem CombBarcode.graph_inj {σ₁ σ₂ : CombBarcode n} :
    σ₁.graph = σ₂.graph ↔ σ₁ = σ₂ := CombBarcode.graph_injective.eq_iff
end CombBarcodeGraph

/-- A partial combinatorial barcode ($\mathcal{PCB}_n$) with at most `n` bars: a partial matching
on `[n] × [n]` whose death indices are downward closed. The empty barcode `⊥` has `0` bars. -/
@[ext]
structure PartialBarcode (n : ℕ) where
  /-- Underlying finset of `(birth, death)` index pairs in `[n] × [n]`. -/
  bars : Finset (FinPos n × FinPos n)
  /-- Distinct bars have distinct birth indices. -/
  injOn_fst : Set.InjOn Prod.fst (bars : Set (FinPos n × FinPos n))
  /-- Distinct bars have distinct death indices. -/
  injOn_snd : Set.InjOn Prod.snd (bars : Set (FinPos n × FinPos n))
  /-- Every death index strictly below the death index of a bar is also paired in `bars`. -/
  downward_closed : ∀ p ∈ bars, ∀ j : FinPos n, j < p.2 → ∃ i : FinPos n, (i, j) ∈ bars

namespace PartialBarcode
section OrderAndEndpoints
variable {n : ℕ}
/-- Partial order on `PartialBarcode n` given by inclusion `⊆` of bar finsets. -/
instance instPartialOrder : PartialOrder (PartialBarcode n) :=
  { PartialOrder.lift bars fun _ _ ↦ PartialBarcode.ext with le B₁ B₂ := B₁.bars ⊆ B₂.bars }
/-- Characterization of `B₁ ≤ B₂` via bar-finset inclusion. -/
theorem le_def {B₁ B₂ : PartialBarcode n} : B₁ ≤ B₂ ↔ B₁.bars ⊆ B₂.bars := Iff.rfl
/-- Bottom element of `PartialBarcode n`: the empty partial barcode with `0` bars. -/
instance instOrderBot : OrderBot (PartialBarcode n) where
  bot := ⟨∅, by simp, by simp, by simp⟩; bot_le B := empty_subset B.bars
@[simp, grind =] theorem bars_bot : (⊥ : PartialBarcode n).bars = ∅ := rfl
/-- Decidable equality on `PartialBarcode n` inherited from `bars`. -/
instance instDecidableEq : DecidableEq (PartialBarcode n) :=
  fun B₁ B₂ ↦ decidable_of_iff (B₁.bars = B₂.bars) PartialBarcode.ext_iff.symm
/-- Decidable partial order on `PartialBarcode n` inherited from `Finset` subset decidability. -/
instance instDecidableLE : DecidableLE (PartialBarcode n) :=
  fun B₁ B₂ ↦ inferInstanceAs (Decidable (B₁.bars ⊆ B₂.bars))
/-- Decidable strict order on `PartialBarcode n`. -/
instance instDecidableLT : DecidableLT (PartialBarcode n) := decidableLTOfDecidableLE
/-- Finite enumeration of `PartialBarcode n` as a subtype of `Finset (FinPos n × FinPos n)`. -/
noncomputable instance instFintype : Fintype (PartialBarcode n) :=
  let instSub : Fintype {s : Finset (FinPos n × FinPos n) //
      Set.InjOn Prod.fst (s : Set (FinPos n × FinPos n)) ∧
      Set.InjOn Prod.snd (s : Set (FinPos n × FinPos n)) ∧
        ∀ p ∈ s, ∀ j : FinPos n, j < p.2 → ∃ i : FinPos n, (i, j) ∈ s} :=
    @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  @Fintype.ofEquiv _ _ instSub
    { toFun := fun s ↦ ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩
      invFun := fun B ↦ ⟨B.bars, B.injOn_fst, B.injOn_snd, B.downward_closed⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
/-- Locally finite order structure on `PartialBarcode n`. -/
noncomputable instance instLocallyFiniteOrder : LocallyFiniteOrder (PartialBarcode n) :=
  Fintype.toLocallyFiniteOrder
/-- The number of bars `#B.bars` in a partial barcode `B`. -/
def numBars (B : PartialBarcode n) : ℕ := #B.bars
/-- Definitional formula for `PartialBarcode.numBars`. -/
theorem numBars_def (B : PartialBarcode n) : B.numBars = #B.bars := rfl
@[simp, grind =] theorem numBars_bot : (⊥ : PartialBarcode n).numBars = 0 := rfl
/-- Monotonicity of `numBars` under partial barcode inclusion. -/
theorem numBars_mono : Monotone (numBars (n := n)) := fun _ _ h ↦ card_le_card h
private lemma numBars_strictMono : StrictMono (numBars (n := n)) := fun _ _ h ↦ card_lt_card h
/-- The set of birth indices $A_k \in \Pi_n$ paired in a partial barcode `B`. -/
def birthSet (B : PartialBarcode n) : SubsetLattice n := B.bars.image Prod.fst
/-- Definitional formula for `PartialBarcode.birthSet`. -/
theorem birthSet_def (B : PartialBarcode n) : B.birthSet = B.bars.image Prod.fst := rfl
@[simp, grind =] theorem mem_birthSet_iff {B : PartialBarcode n} {i : FinPos n} :
    i ∈ B.birthSet ↔ ∃ j : FinPos n, (i, j) ∈ B.bars := by simp [birthSet_def]
@[simp, grind =] theorem card_birthSet (B : PartialBarcode n) : #B.birthSet = B.numBars :=
  card_image_of_injOn B.injOn_fst
@[simp, grind =] theorem birthSet_bot : (⊥ : PartialBarcode n).birthSet = ∅ := rfl
/-- Monotonicity of `birthSet` from `PartialBarcode n` to `SubsetLattice n`. -/
theorem birthSet_mono : Monotone (birthSet (n := n)) := fun _ _ h ↦ image_subset_image h
/-- Every partial barcode in `PartialBarcode n` has at most `n` bars. -/
theorem numBars_le (B : PartialBarcode n) : B.numBars ≤ n :=
  B.card_birthSet.symm.trans_le ((card_le_card (subset_univ _)).trans_eq
    (card_univ.trans FinPos.card_eq))
/-- If `i : FinPos n` is not yet in `B.birthSet`, then `B.numBars < n`. -/
theorem numBars_lt_of_notMem_birthSet {B : PartialBarcode n} {i : FinPos n} (hi : i ∉ B.birthSet) :
    B.numBars < n :=
  B.card_birthSet.symm.trans_lt
    ((card_lt_card ⟨subset_univ _, fun h ↦ hi (h (mem_univ i))⟩).trans_eq
      (card_univ.trans FinPos.card_eq))
/-- The set of death indices paired in a partial barcode `B`. -/
def deathSet (B : PartialBarcode n) : SubsetLattice n := B.bars.image Prod.snd
/-- Definitional formula for `PartialBarcode.deathSet`. -/
theorem deathSet_def (B : PartialBarcode n) : B.deathSet = B.bars.image Prod.snd := rfl
@[simp, grind =] theorem mem_deathSet_iff {B : PartialBarcode n} {j : FinPos n} :
    j ∈ B.deathSet ↔ ∃ i : FinPos n, (i, j) ∈ B.bars := by simp [deathSet_def]
@[simp, grind =] theorem card_deathSet (B : PartialBarcode n) : #B.deathSet = B.numBars :=
  card_image_of_injOn B.injOn_snd
@[simp, grind =] theorem deathSet_bot : (⊥ : PartialBarcode n).deathSet = ∅ := rfl
/-- Downward closure of `B.deathSet` recovers `{j : FinPos n | j.1 ≤ B.numBars}`. -/
theorem deathSet_eq_filter (B : PartialBarcode n) :
    B.deathSet = univ.filter fun j ↦ j.1 ≤ B.numBars := by
  refine eq_of_subset_of_card_le (fun j₀ hj₀ ↦ ?_)
    (by rw [FinPos.card_filter_val_le, min_eq_left B.numBars_le, B.card_deathSet])
  rw [mem_filter]; refine ⟨mem_univ j₀, ?_⟩; obtain ⟨i₀, hi₀⟩ := mem_deathSet_iff.mp hj₀
  have hsub : (univ.filter fun j : FinPos n ↦ j.1 ≤ j₀.1) ⊆ B.deathSet := fun j hj ↦ by
    have hle : j ≤ j₀ := Subtype.mk_le_mk.mpr (mem_filter.mp hj).2
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hj₀
    · exact mem_deathSet_iff.mpr (B.downward_closed (i₀, j₀) hi₀ j hlt)
  have hcard := card_le_card hsub
  rwa [FinPos.card_filter_val_le, min_eq_left j₀.val_le, B.card_deathSet] at hcard
private lemma mem_deathSet_iff_val_le {B : PartialBarcode n} {j : FinPos n} :
    j ∈ B.deathSet ↔ j.1 ≤ B.numBars := by
  rw [B.deathSet_eq_filter, mem_filter, and_iff_right (mem_univ j)]
end OrderAndEndpoints
end PartialBarcode

section PartialStage
variable {n : ℕ}
/-- The `k`-th partial barcode filtration stage $B_k = \{(i, \sigma(i)) \mid \sigma(i) \le k\}$
of a combinatorial barcode $\sigma \in S_n$. -/
def CombBarcode.partialStage (σ : CombBarcode n) (k : ℕ) : PartialBarcode n where
  bars := σ.graph.filter fun p ↦ p.2.1 ≤ k
  injOn_fst _ hp₁ _ hp₂ hfst :=
    have h₁ := CombBarcode.mem_graph_iff.mp (mem_of_mem_filter _ hp₁)
    have h₂ := CombBarcode.mem_graph_iff.mp (mem_of_mem_filter _ hp₂)
    Prod.ext hfst (h₁.symm.trans ((congrArg σ hfst).trans h₂))
  injOn_snd _ hp₁ _ hp₂ hsnd :=
    have h₁ := CombBarcode.mem_graph_iff.mp (mem_of_mem_filter _ hp₁)
    have h₂ := CombBarcode.mem_graph_iff.mp (mem_of_mem_filter _ hp₂)
    Prod.ext (σ.injective (h₁.trans (hsnd.trans h₂.symm))) hsnd
  downward_closed _ hp j hj :=
    ⟨σ.symm j, mem_filter.mpr ⟨CombBarcode.mem_graph_iff.mpr (σ.apply_symm_apply j),
      (Subtype.coe_lt_coe.mp hj).le.trans (mem_filter.mp hp).2⟩⟩
/-- Definitional formula for `(σ.partialStage k).bars`. -/
theorem CombBarcode.partialStage_def (σ : CombBarcode n) (k : ℕ) :
    (σ.partialStage k).bars = σ.graph.filter fun p ↦ p.2.1 ≤ k := rfl
@[simp, grind =] theorem CombBarcode.mem_bars_partialStage_iff {σ : CombBarcode n} {k : ℕ}
    {p : FinPos n × FinPos n} : p ∈ (σ.partialStage k).bars ↔ σ p.1 = p.2 ∧ p.2.1 ≤ k := by
  rw [CombBarcode.partialStage_def, mem_filter, CombBarcode.mem_graph_iff]
/-- Monotonicity of `σ.partialStage` in the stage parameter `k`. -/
theorem CombBarcode.partialStage_mono (σ : CombBarcode n) : Monotone σ.partialStage :=
  fun _ _ h _ hp ↦ mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans h⟩
end PartialStage

namespace PartialBarcode
section PrefixAndCovers
variable {n : ℕ}
/-- Every partial barcode `B : PartialBarcode n` arises as `σ.partialStage B.numBars` for some
`σ : CombBarcode n`. -/
theorem exists_combBarcode_partialStage (B : PartialBarcode n) :
    ∃ σ : CombBarcode n, B = σ.partialStage B.numBars := by
  let eFst : B.bars ≃ B.birthSet :=
    Equiv.ofBijective (fun p ↦ ⟨p.1.1, mem_birthSet_iff.mpr ⟨p.1.2, p.2⟩⟩)
      ⟨fun p₁ p₂ h ↦ Subtype.ext (B.injOn_fst p₁.2 p₂.2 (congrArg Subtype.val h)),
       fun ⟨i, hi⟩ ↦ let ⟨j, hj⟩ := mem_birthSet_iff.mp hi; ⟨⟨(i, j), hj⟩, rfl⟩⟩
  let eSnd : B.bars ≃ B.deathSet :=
    Equiv.ofBijective (fun p ↦ ⟨p.1.2, mem_deathSet_iff.mpr ⟨p.1.1, p.2⟩⟩)
      ⟨fun p₁ p₂ h ↦ Subtype.ext (B.injOn_snd p₁.2 p₂.2 (congrArg Subtype.val h)),
       fun ⟨j, hj⟩ ↦ let ⟨i, hi⟩ := mem_deathSet_iff.mp hj; ⟨⟨(i, j), hi⟩, rfl⟩⟩
  let eCompl := Fintype.equivOfCardEq (show Fintype.card {x : FinPos n // x ∉ B.birthSet} =
      Fintype.card {y : FinPos n // y ∉ B.deathSet} by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, B.card_birthSet, B.card_deathSet])
  let σ : CombBarcode n := (Equiv.sumCompl (· ∈ B.birthSet)).symm.trans
    (((eFst.symm.trans eSnd).sumCongr eCompl).trans (Equiv.sumCompl (· ∈ B.deathSet)))
  have hσ_on_bars : ∀ {i j : FinPos n}, (i, j) ∈ B.bars → σ i = j := fun {i j} hij ↦ by
    have hi : i ∈ B.birthSet := mem_birthSet_iff.mpr ⟨j, hij⟩
    have hf : eFst.symm ⟨i, hi⟩ = ⟨(i, j), hij⟩ :=
      eFst.injective (by rw [Equiv.apply_symm_apply]; rfl)
    have hg : (eSnd ⟨(i, j), hij⟩).1 = j := rfl
    simpa [σ, Equiv.sumCompl_symm_apply_of_pos hi, hf] using hg
  refine ⟨σ, PartialBarcode.ext ?_⟩; ext ⟨i, j⟩; rw [CombBarcode.mem_bars_partialStage_iff]
  refine ⟨fun hij ↦ ⟨hσ_on_bars hij, B.mem_deathSet_iff_val_le.mp (mem_deathSet_iff.mpr ⟨i, hij⟩)⟩,
    fun ⟨hσ, hjk⟩ ↦ ?_⟩
  by_cases hi : i ∈ B.birthSet
  · obtain ⟨j', hj'⟩ := mem_birthSet_iff.mp hi
    obtain rfl : j' = j := (hσ_on_bars hj').symm.trans hσ; exact hj'
  · have hsub : σ i = (eCompl ⟨i, hi⟩).1 := by simp [σ, Equiv.sumCompl_symm_apply_of_neg hi]
    exact False.elim ((eCompl ⟨i, hi⟩).2 (hsub ▸ hσ ▸ B.mem_deathSet_iff_val_le.mpr hjk))

/-- Prefix stage `B.prefixStage r` retaining all bars of `B` with death index `≤ r`. -/
def prefixStage (B : PartialBarcode n) (r : ℕ) : PartialBarcode n where
  bars := B.bars.filter fun p ↦ p.2.1 ≤ r
  injOn_fst := B.injOn_fst.mono (coe_subset.mpr (filter_subset _ _))
  injOn_snd := B.injOn_snd.mono (coe_subset.mpr (filter_subset _ _))
  downward_closed p hp j hj :=
    let ⟨hp_mem, hpr⟩ := mem_filter.mp hp; let ⟨i, hij⟩ := B.downward_closed p hp_mem j hj
    ⟨i, mem_filter.mpr ⟨hij, (Subtype.coe_lt_coe.mp hj).le.trans hpr⟩⟩
/-- Definitional formula for `(B.prefixStage r).bars`. -/
theorem prefixStage_def (B : PartialBarcode n) (r : ℕ) :
    (B.prefixStage r).bars = B.bars.filter fun p ↦ p.2.1 ≤ r := rfl
@[simp, grind =] theorem mem_bars_prefixStage_iff {B : PartialBarcode n} {r : ℕ}
    {p : FinPos n × FinPos n} : p ∈ (B.prefixStage r).bars ↔ p ∈ B.bars ∧ p.2.1 ≤ r := mem_filter
/-- Every prefix stage `B.prefixStage r` is `≤ B`. -/
theorem prefixStage_le (B : PartialBarcode n) (r : ℕ) : B.prefixStage r ≤ B := filter_subset _ _
/-- Monotonicity of `B.prefixStage` in `r`. -/
theorem prefixStage_mono_right (B : PartialBarcode n) : Monotone B.prefixStage :=
  fun _ _ h _ hp ↦ mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans h⟩
@[simp, grind =] theorem prefixStage_zero (B : PartialBarcode n) : B.prefixStage 0 = ⊥ := by
  ext p; simp only [mem_bars_prefixStage_iff, bars_bot, notMem_empty, iff_false, not_and]
  intro _ hr; have := p.2.one_le; omega
@[simp, grind =] theorem prefixStage_numBars (B : PartialBarcode n) : B.prefixStage B.numBars = B :=
  PartialBarcode.ext <| filter_true_of_mem fun p hp ↦
    B.mem_deathSet_iff_val_le.mp (mem_deathSet_iff.mpr ⟨p.1, hp⟩)
@[simp, grind =] theorem numBars_prefixStage (B : PartialBarcode n) (r : ℕ) :
    (B.prefixStage r).numBars = min r B.numBars := by
  have hd : (B.prefixStage r).deathSet = univ.filter fun j : FinPos n ↦ j.1 ≤ min r B.numBars := by
    ext j; simp only [mem_deathSet_iff, mem_bars_prefixStage_iff, mem_filter, mem_univ, true_and,
      Nat.le_min]
    exact ⟨fun ⟨i, hij, hjr⟩ ↦ ⟨hjr, B.mem_deathSet_iff_val_le.mp (mem_deathSet_iff.mpr ⟨i, hij⟩)⟩,
      fun ⟨hjr, hjb⟩ ↦
        let ⟨i, hij⟩ := mem_deathSet_iff.mp (B.mem_deathSet_iff_val_le.mpr hjb); ⟨i, hij, hjr⟩⟩
  rw [← (B.prefixStage r).card_deathSet, hd, FinPos.card_filter_val_le,
    min_eq_left ((Nat.min_le_right r B.numBars).trans B.numBars_le)]
/-- `B₁ ≤ B₂` in `PartialBarcode n` iff `B₁ = B₂.prefixStage B₁.numBars`. -/
theorem le_iff_prefix {B₁ B₂ : PartialBarcode n} : B₁ ≤ B₂ ↔ B₁ = B₂.prefixStage B₁.numBars := by
  refine ⟨fun h ↦ PartialBarcode.ext ?_, fun h ↦ h ▸ B₂.prefixStage_le B₁.numBars⟩
  ext p; rw [mem_bars_prefixStage_iff]
  refine ⟨fun hp ↦ ⟨h hp, B₁.mem_deathSet_iff_val_le.mp (mem_deathSet_iff.mpr ⟨p.1, hp⟩)⟩,
    fun ⟨hp₂, hle⟩ ↦ ?_⟩
  obtain ⟨i', hi'⟩ := mem_deathSet_iff.mp (B₁.mem_deathSet_iff_val_le.mpr hle)
  exact (B₂.injOn_snd (h hi') hp₂ rfl : (i', p.2) = p) ▸ hi'
/-- Covering characterization: `B₁ ⋖ B₂` iff `B₁ ≤ B₂` and `B₁.numBars + 1 = B₂.numBars`. -/
theorem covBy_iff_numBars_add_one {B₁ B₂ : PartialBarcode n} :
    B₁ ⋖ B₂ ↔ B₁ ≤ B₂ ∧ B₁.numBars + 1 = B₂.numBars := by
  refine ⟨fun hcov ↦ ⟨hcov.le, ?_⟩, fun ⟨hle, hcard⟩ ↦ ?_⟩
  · have hlt := numBars_strictMono hcov.lt; let B' := B₂.prefixStage (B₁.numBars + 1)
    have hnum' : B'.numBars = B₁.numBars + 1 := by rw [numBars_prefixStage, min_eq_left (by omega)]
    have hlt₁ : B₁ < B' := lt_of_le_of_ne
      (le_iff_prefix.mp hcov.le ▸ B₂.prefixStage_mono_right (Nat.le_succ _))
      fun heq ↦ by have := congrArg numBars heq; omega
    rw [← (hcov.eq_or_eq hlt₁.le (B₂.prefixStage_le _)).resolve_left hlt₁.ne', hnum']
  · refine ⟨lt_of_le_of_ne hle fun heq ↦ by subst heq; omega, fun _ h₁₃ h₃₂ ↦ ?_⟩
    have := numBars_strictMono h₁₃; have := numBars_strictMono h₃₂; omega
/-- Explicit bar-insertion characterization of `B₁ ⋖ B₂` in `PartialBarcode n`. -/
theorem covBy_iff {B₁ B₂ : PartialBarcode n} :
    B₁ ⋖ B₂ ↔ ∃ (i : FinPos n) (hi : i ∉ B₁.birthSet),
      B₂.bars = insert (i, FinPos.mkPos (B₁.numBars + 1) (Nat.le_add_left 1 _)
        (B₁.numBars_lt_of_notMem_birthSet hi)) B₁.bars := by
  constructor
  · intro hcov; obtain ⟨hle, hnum⟩ := covBy_iff_numBars_add_one.mp hcov
    let jstar : FinPos n :=
      FinPos.mkPos (B₁.numBars + 1) (Nat.le_add_left 1 _) (hnum ▸ B₂.numBars_le)
    obtain ⟨i, hij₂⟩ := mem_deathSet_iff.mp
      ((B₂.mem_deathSet_iff_val_le (j := jstar)).mpr (by rw [FinPos.val_mkPos, hnum]))
    have hi_not : i ∉ B₁.birthSet := fun hi₁ ↦ by
      obtain ⟨j', hij₁⟩ := mem_birthSet_iff.mp hi₁
      have heq : (i, j') = (i, jstar) := B₂.injOn_fst (hle hij₁) hij₂ rfl
      have := B₁.mem_deathSet_iff_val_le.mp (mem_deathSet_iff.mpr ⟨i, hij₁⟩)
      have : j'.1 = B₁.numBars + 1 := congrArg (fun p ↦ p.2.1) heq; omega
    have hnot_mem : (i, jstar) ∉ B₁.bars := fun hm ↦ hi_not (mem_birthSet_iff.mpr ⟨jstar, hm⟩)
    refine ⟨i, hi_not, (eq_of_subset_of_card_le (insert_subset hij₂ hle) ?_).symm⟩
    rw [card_insert_of_notMem hnot_mem, ← numBars_def, ← numBars_def, hnum]
  · rintro ⟨i, hi, hbars⟩
    have hnot_mem : (i, FinPos.mkPos (B₁.numBars + 1) (Nat.le_add_left 1 _)
        (B₁.numBars_lt_of_notMem_birthSet hi)) ∉ B₁.bars :=
      fun hm ↦ hi (mem_birthSet_iff.mpr ⟨_, hm⟩)
    exact covBy_iff_numBars_add_one.mpr ⟨by rw [le_def, hbars]; exact subset_insert _ _,
      by rw [numBars_def, numBars_def, hbars, card_insert_of_notMem hnot_mem]⟩
/-- Covering steps in `PartialBarcode n` project to covers in `SubsetLattice n` via `birthSet`. -/
theorem birthSet_covBy_of_covBy {B₁ B₂ : PartialBarcode n} (h : B₁ ⋖ B₂) :
    B₁.birthSet ⋖ B₂.birthSet := by
  obtain ⟨i, hi, hbars⟩ := covBy_iff.mp h
  have hb : B₂.birthSet = insert i B₁.birthSet := by
    rw [birthSet_def, hbars, image_insert, birthSet_def]
  rw [hb]; refine ⟨ssubset_insert hi, fun _ h₁ h₂ ↦ ?_⟩
  have := card_lt_card h₁; have hc₂ := card_lt_card h₂
  rw [card_insert_of_notMem hi] at hc₂; omega
end PrefixAndCovers
end PartialBarcode

/-! ### 3. Combinatorial merge trees and partial combinatorial merge trees -/

/-- Vertex type of a combinatorial merge tree: leaves $\mathbf{n}$ (`Sum.inl`) and internal merge
nodes $[n]$ (`Sum.inr`). -/
abbrev MergeVertex (n : ℕ) : Type := Fin (n + 1) ⊕ FinPos n

section VertexOrder
variable {n : ℕ}
/-- Strict height comparison on `MergeVertex n`: leaves lie strictly below internal nodes, and
internal nodes are compared in `FinPos n`. -/
def isLowerVertex : MergeVertex n → MergeVertex n → Prop
  | .inl _, .inr _ => True | .inr j₁, .inr j₂ => j₁ < j₂ | _, _ => False
@[simp, grind =] theorem isLowerVertex_inl_inr (i : Fin (n + 1)) (j : FinPos n) :
    isLowerVertex (.inl i : MergeVertex n) (.inr j) ↔ True := Iff.rfl
@[simp, grind =] theorem isLowerVertex_inr_inr (j₁ j₂ : FinPos n) :
    isLowerVertex (.inr j₁ : MergeVertex n) (.inr j₂) ↔ j₁ < j₂ := Iff.rfl
@[simp] theorem not_isLowerVertex_inl (u : MergeVertex n) (i : Fin (n + 1)) :
    ¬ isLowerVertex u (.inl i) := by cases u <;> exact not_false
/-- Decidability of `isLowerVertex`. -/
instance instDecidableRelIsLowerVertex : DecidableRel (isLowerVertex (n := n))
  | .inl _, .inr _ => isTrue trivial | .inr j₁, .inr j₂ => inferInstanceAs (Decidable (j₁ < j₂))
  | .inl _, .inl _ => isFalse not_false | .inr _, .inl _ => isFalse not_false
/-- Numerical height of a vertex in `MergeVertex n`: `0` on leaves and `j.1` on internal nodes. -/
def vertexHeight : MergeVertex n → ℕ | .inl _ => 0 | .inr j => j.1
@[simp, grind =] theorem vertexHeight_inl (i : Fin (n + 1)) :
    vertexHeight (.inl i : MergeVertex n) = 0 := rfl
@[simp, grind =] theorem vertexHeight_inr (j : FinPos n) :
    vertexHeight (.inr j : MergeVertex n) = j.1 := rfl
/-- Every vertex height in `MergeVertex n` is at most `n`. -/
theorem vertexHeight_le : ∀ u : MergeVertex n, vertexHeight u ≤ n
  | .inl _ => Nat.zero_le n | .inr j => j.val_le
private lemma vertexHeight_eq_zero_iff {u : MergeVertex n} :
    vertexHeight u = 0 ↔ ∃ i : Fin (n + 1), u = .inl i := by
  rcases u with i | j
  · exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ rfl⟩
  · refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ nomatch h⟩
    have := j.one_le; simp only [vertexHeight_inr] at h; omega
/-- `isLowerVertex u v` holds if and only if `vertexHeight u < vertexHeight v`. -/
theorem isLowerVertex_iff_vertexHeight_lt {u v : MergeVertex n} :
    isLowerVertex u v ↔ vertexHeight u < vertexHeight v := by
  rcases u with _ | _ <;> rcases v with _ | j₂
  · simp [isLowerVertex]
  · simp [j₂.val_pos]
  · simp
  · simp [Subtype.coe_lt_coe]
/-- Irreflexivity of `isLowerVertex`. -/
theorem isLowerVertex_irrefl (u : MergeVertex n) : ¬ isLowerVertex u u := by
  rw [isLowerVertex_iff_vertexHeight_lt]; exact Nat.lt_irrefl _
/-- Transitivity of `isLowerVertex`. -/
theorem isLowerVertex_trans {u v w : MergeVertex n}
    (huv : isLowerVertex u v) (hvw : isLowerVertex v w) : isLowerVertex u w := by
  rw [isLowerVertex_iff_vertexHeight_lt] at huv hvw ⊢; exact huv.trans hvw
private lemma isLowerVertex_asymm {u v : MergeVertex n} (huv : isLowerVertex u v) :
    ¬ isLowerVertex v u := fun hvu ↦ isLowerVertex_irrefl u (isLowerVertex_trans huv hvu)
end VertexOrder

/-- The root vertex of a combinatorial merge tree on `MergeVertex n`: internal node `n` when
`1 ≤ n`, and the unique leaf `0` when `n = 0`. -/
def rootVertex (n : ℕ) : MergeVertex n :=
  if hn : 1 ≤ n then .inr (FinPos.mkPos n hn le_rfl) else .inl 0
/-- Definitional formula for `rootVertex`. -/
theorem rootVertex_def (n : ℕ) :
    rootVertex n = if hn : 1 ≤ n then .inr (FinPos.mkPos n hn le_rfl) else .inl 0 := rfl
@[simp, grind =] theorem vertexHeight_rootVertex (n : ℕ) : vertexHeight (rootVertex n) = n := by
  rw [rootVertex_def]; split_ifs with hn
  · rfl
  · simp only [vertexHeight_inl]; omega
private lemma eq_rootVertex_iff_vertexHeight_eq {n : ℕ} {u : MergeVertex n} :
    u = rootVertex n ↔ vertexHeight u = n := by
  refine ⟨fun h ↦ h ▸ vertexHeight_rootVertex n, fun h ↦ ?_⟩
  rw [rootVertex_def]; split_ifs with hn
  · rcases u with i | j
    · simp only [vertexHeight_inl] at h; omega
    · exact congrArg Sum.inr (Subtype.ext h)
  · rcases u with i | j
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · have := j.one_le; have := j.val_le; omega
private lemma ne_rootVertex_iff_vertexHeight_lt {n : ℕ} {u : MergeVertex n} :
    u ≠ rootVertex n ↔ vertexHeight u < n := by
  rw [ne_eq, eq_rootVertex_iff_vertexHeight_eq]; have := vertexHeight_le u; omega
@[simp] theorem not_isLowerVertex_rootVertex {n : ℕ} (v : MergeVertex n) :
    ¬ isLowerVertex (rootVertex n) v := by
  rw [isLowerVertex_iff_vertexHeight_lt, vertexHeight_rootVertex]
  exact Nat.not_lt.mpr (vertexHeight_le v)

/-- Vertex support of the `k`-th filtration stage: all leaves plus internal nodes with `j.1 ≤ k`. -/
def stageVerts (n k : ℕ) : Set (MergeVertex n) := {u | vertexHeight u ≤ k}
/-- Definitional characterization of membership in `stageVerts n k`. -/
theorem mem_stageVerts_iff {n k : ℕ} {u : MergeVertex n} :
    u ∈ stageVerts n k ↔ vertexHeight u ≤ k := Iff.rfl
@[simp, grind .] theorem inl_mem_stageVerts (n k : ℕ) (i : Fin (n + 1)) :
    (.inl i : MergeVertex n) ∈ stageVerts n k := Nat.zero_le k
@[simp, grind =] theorem inr_mem_stageVerts_iff {n k : ℕ} {j : FinPos n} :
    (.inr j : MergeVertex n) ∈ stageVerts n k ↔ j.1 ≤ k := Iff.rfl
/-- Decidability of membership in `stageVerts n k`. -/
instance instDecidablePredMemStageVerts (n k : ℕ) : DecidablePred (· ∈ stageVerts n k) :=
  fun u ↦ inferInstanceAs (Decidable (vertexHeight u ≤ k))
/-- Monotonicity of `stageVerts n` in the stage level `k`. -/
theorem stageVerts_mono {n : ℕ} : Monotone (stageVerts n) := fun _ _ h _ hu ↦ le_trans hu h
@[simp, grind =] theorem stageVerts_self (n : ℕ) : stageVerts n n = Set.univ :=
  Set.eq_univ_of_forall fun u ↦ vertexHeight_le u

/-- A combinatorial merge tree with $n + 1$ leaves $\mathbf{n} = \{0, \dots, n\}$ and $n$ internal
merge nodes $[n] = \{1, \dots, n\}$: a binary, rooted, death-ordered combinatorial tree. -/
@[ext]
structure CombMergeTree (n : ℕ) where
  /-- Underlying simple graph on `MergeVertex n`. -/
  graph : SimpleGraph (MergeVertex n)
  /-- The underlying graph is connected and acyclic. -/
  isTree : graph.IsTree
  /-- No two leaves are directly adjacent. -/
  no_leaf_adj : ∀ i₁ i₂ : Fin (n + 1), ¬ graph.Adj (.inl i₁) (.inl i₂)
  /-- Every internal merge node has exact lower-neighbor degree `2`. -/
  binary_internal : ∀ j : FinPos n,
    (@Finset.filter (MergeVertex n) (fun u ↦ graph.Adj u (.inr j) ∧ isLowerVertex u (.inr j))
      (Classical.decPred _) univ).card = 2
  /-- Every non-root vertex has a unique adjacent strictly higher neighbor (its parent). -/
  unique_parent : ∀ u : MergeVertex n, u ≠ rootVertex n →
    ∃! v : MergeVertex n, graph.Adj u v ∧ isLowerVertex u v

namespace CombMergeTree
section OfParentMap
variable {n : ℕ}
/-- Every edge of a combinatorial merge tree connects vertices comparable under `isLowerVertex`. -/
theorem adj_orientation (T : CombMergeTree n) {u v : MergeVertex n} (h : T.graph.Adj u v) :
    isLowerVertex u v ∨ isLowerVertex v u := by
  have hne : u ≠ v := T.graph.ne_of_adj h
  rcases u with i₁ | _ <;> rcases v with i₂ | _
  · exact False.elim (T.no_leaf_adj i₁ i₂ h)
  · exact Or.inl trivial
  · exact Or.inr trivial
  · exact lt_or_gt_of_ne fun heq ↦ hne (congrArg Sum.inr heq)

/-- Simple graph on `MergeVertex n` generated by a strictly height-increasing parent map `p`. -/
def parentGraph (p : ∀ u : MergeVertex n, u ≠ rootVertex n → FinPos n)
    (hp_lower : ∀ (u : MergeVertex n) (hu : u ≠ rootVertex n), isLowerVertex u (.inr (p u hu))) :
    SimpleGraph (MergeVertex n) where
  Adj u v :=
    (∃ hu : u ≠ rootVertex n, v = .inr (p u hu)) ∨ (∃ hv : v ≠ rootVertex n, u = .inr (p v hv))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;>
      { have hlow := hp_lower u hu; rw [← heq] at hlow; exact isLowerVertex_irrefl u hlow }⟩
private lemma parentGraph_adj_and_isLowerVertex_iff
    (p : ∀ u : MergeVertex n, u ≠ rootVertex n → FinPos n)
    (hp_lower : ∀ (u : MergeVertex n) (hu : u ≠ rootVertex n), isLowerVertex u (.inr (p u hu)))
    {u v : MergeVertex n} :
    (parentGraph p hp_lower).Adj u v ∧ isLowerVertex u v ↔
      ∃ hu : u ≠ rootVertex n, v = .inr (p u hu) :=
  ⟨fun ⟨hadj, hlow⟩ ↦ hadj.elim id fun ⟨hv, hv_eq⟩ ↦
    False.elim (isLowerVertex_asymm hlow (hv_eq ▸ hp_lower v hv)),
   fun ⟨hu, hv⟩ ↦ ⟨Or.inl ⟨hu, hv⟩, hv ▸ hp_lower u hu⟩⟩
private lemma parentGraph_adj_orientation
    (p : ∀ u : MergeVertex n, u ≠ rootVertex n → FinPos n)
    (hp_lower : ∀ (u : MergeVertex n) (hu : u ≠ rootVertex n), isLowerVertex u (.inr (p u hu)))
    {u v : MergeVertex n} (h : (parentGraph p hp_lower).Adj u v) :
    isLowerVertex u v ∨ isLowerVertex v u :=
  h.elim (fun ⟨hu, hv⟩ ↦ Or.inl (hv ▸ hp_lower u hu)) fun ⟨hv, hu⟩ ↦ Or.inr (hu ▸ hp_lower v hv)
private lemma parentGraph_reachable_root
    (p : ∀ u : MergeVertex n, u ≠ rootVertex n → FinPos n)
    (hp_lower : ∀ (u : MergeVertex n) (hu : u ≠ rootVertex n), isLowerVertex u (.inr (p u hu))) :
    ∀ d (u : MergeVertex n), n - vertexHeight u ≤ d →
      (parentGraph p hp_lower).Reachable u (rootVertex n)
  | 0, u, hd => by
      have heq : u = rootVertex n := by
        rw [eq_rootVertex_iff_vertexHeight_eq]; have := vertexHeight_le u; omega
      exact heq ▸ Reachable.refl _
  | d + 1, u, hd => by
      by_cases hu : u = rootVertex n
      · exact hu ▸ Reachable.refl _
      · let v : MergeVertex n := .inr (p u hu)
        have hlt : vertexHeight u < vertexHeight v :=
          isLowerVertex_iff_vertexHeight_lt.mp (hp_lower u hu)
        have hle : vertexHeight v ≤ n := vertexHeight_le v
        exact (show (parentGraph p hp_lower).Adj u v from Or.inl ⟨hu, rfl⟩).reachable.trans
          (parentGraph_reachable_root p hp_lower d v (by omega))

/-- Construct a `CombMergeTree n` from a parent function
`p : ∀ u : MergeVertex n, u ≠ rootVertex n → FinPos n` that strictly increases vertex height and
has exact fiber cardinality `2` at every internal node `j : FinPos n`. -/
def ofParentMap (p : ∀ u : MergeVertex n, u ≠ rootVertex n → FinPos n)
    (hp_lower : ∀ (u : MergeVertex n) (hu : u ≠ rootVertex n), isLowerVertex u (.inr (p u hu)))
    (hp_fiber : ∀ j : FinPos n,
      (univ.filter fun u : {u : MergeVertex n // u ≠ rootVertex n} ↦ p u.1 u.2 = j).card = 2) :
    CombMergeTree n where
  graph := parentGraph p hp_lower
  isTree := by
    refine ⟨Connected.mk fun u v ↦
      (parentGraph_reachable_root p hp_lower (n - vertexHeight u) u le_rfl).trans
        (parentGraph_reachable_root p hp_lower (n - vertexHeight v) v le_rfl).symm, ?_⟩
    intro w c hc
    obtain ⟨u, hu_fin, hu_min⟩ := exists_min_image c.support.toFinset vertexHeight
      ⟨w, List.mem_toFinset.mpr c.start_mem_support⟩
    have hu_supp : u ∈ c.support := List.mem_toFinset.mp hu_fin
    let c' := c.rotate u hu_supp; have hc' : c'.IsCycle := hc.rotate hu_supp
    have hparent {x} (hx : x ∈ c'.support) (hadj : (parentGraph p hp_lower).Adj u x) :
        ∃ hu : u ≠ rootVertex n, x = .inr (p u hu) := by
      have hmin := hu_min x (List.mem_toFinset.mpr ((c.mem_support_rotate_iff u hu_supp).mp hx))
      have hlow := (parentGraph_adj_orientation p hp_lower hadj).resolve_right fun h ↦ by
        have := isLowerVertex_iff_vertexHeight_lt.mp h; omega
      exact (parentGraph_adj_and_isLowerVertex_iff p hp_lower).mp ⟨hadj, hlow⟩
    obtain ⟨_, heq₁⟩ := hparent (c'.getVert_mem_support 1) (c'.adj_snd hc'.not_nil)
    obtain ⟨_, heq₂⟩ := hparent (c'.getVert_mem_support (c'.length - 1))
      (c'.adj_penultimate hc'.not_nil).symm
    exact hc'.snd_ne_penultimate (heq₁.trans heq₂.symm)
  no_leaf_adj _ _ h := by rcases h with ⟨_, heq⟩ | ⟨_, heq⟩ <;> nomatch heq
  binary_internal j := by
    have heq_set : @Finset.filter (MergeVertex n)
        (fun u ↦ (parentGraph p hp_lower).Adj u (.inr j) ∧ isLowerVertex u (.inr j))
        (Classical.decPred _) univ =
        (univ.filter fun u : {u : MergeVertex n // u ≠ rootVertex n} ↦ p u.1 u.2 = j).map
          (Function.Embedding.subtype _) := by
      ext u; simp only [mem_filter, mem_univ, true_and, parentGraph_adj_and_isLowerVertex_iff,
        mem_map, Function.Embedding.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨hu, h⟩ ↦ ⟨u, hu, Sum.inr.inj h.symm, rfl⟩,
        fun ⟨_, hu, h, rfl⟩ ↦ ⟨hu, congrArg Sum.inr h.symm⟩⟩
    rw [heq_set, card_map, hp_fiber j]
  unique_parent u hu := by
    refine ⟨.inr (p u hu), (parentGraph_adj_and_isLowerVertex_iff p hp_lower).mpr ⟨hu, rfl⟩,
      fun _ hv ↦ ?_⟩
    obtain ⟨_, rfl⟩ := (parentGraph_adj_and_isLowerVertex_iff p hp_lower).mp hv; rfl

private def cParent (u : MergeVertex n) (hu : u ≠ rootVertex n) : FinPos n :=
  match u with
  | .inl i =>
      have hn : 0 < n := by have := ne_rootVertex_iff_vertexHeight_lt.mp hu; omega
      FinPos.mkPos (max 1 i.1) (Nat.le_max_left 1 i.1) (max_le hn (Nat.lt_succ_iff.mp i.isLt))
  | .inr j =>
      FinPos.mkPos (j.1 + 1) (by omega) (by simpa using ne_rootVertex_iff_vertexHeight_lt.mp hu)
private lemma cParent_lower :
    ∀ (u : MergeVertex n) (hu : u ≠ rootVertex n), isLowerVertex u (.inr (cParent u hu))
  | .inl _, _ => trivial
  | .inr _, _ => Subtype.coe_lt_coe.mp (by dsimp [cParent]; omega)
private lemma cParent_fiber (j : FinPos n) :
    (univ.filter fun u : {u : MergeVertex n // u ≠ rootVertex n} ↦ cParent u.1 u.2 = j).card =
      2 := by
  have hj1_le : 1 ≤ j.1 := j.one_le; have hjle : j.1 ≤ n := j.val_le
  let uA : {u : MergeVertex n // u ≠ rootVertex n} :=
    if hj1 : j.1 = 1 then
      ⟨.inl ⟨0, by omega⟩, ne_rootVertex_iff_vertexHeight_lt.mpr (by simp; omega)⟩
    else ⟨.inr (FinPos.mkPos (j.1 - 1) (by omega) (by omega)),
      ne_rootVertex_iff_vertexHeight_lt.mpr (by simp; omega)⟩
  let uB : {u : MergeVertex n // u ≠ rootVertex n} :=
    ⟨.inl ⟨j.1, by omega⟩, ne_rootVertex_iff_vertexHeight_lt.mpr (by simp; omega)⟩
  have hne : uA ≠ uB := by
    dsimp only [uA, uB]; split_ifs with hj1
    · intro h
      have : (0 : ℕ) = j.1 := congrArg (fun x : {u // u ≠ rootVertex n} ↦
        match x.1 with | .inl i => i.1 | .inr _ => 2) h; omega
    · exact fun h ↦ nomatch congrArg Subtype.val h
  suffices (univ.filter fun u : {u : MergeVertex n // u ≠ rootVertex n} ↦
      cParent u.1 u.2 = j) = {uA, uB} by rw [this, card_pair hne]
  ext ⟨u, _⟩; rw [mem_filter, and_iff_right (mem_univ _), mem_insert, mem_singleton,
    Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
  dsimp only [uA, uB]; split_ifs with hj1 <;> rcases u with ⟨m, _⟩ | k
  · dsimp [cParent]; simp only [Sum.inl.injEq, Fin.ext_iff, Fin.val_zero, hj1]; omega
  · dsimp [cParent]; simp only [hj1, reduceCtorEq, or_self, iff_false]; have := k.one_le; omega
  · dsimp [cParent]; simp only [Sum.inl.injEq, Fin.ext_iff, reduceCtorEq, false_or]; omega
  · dsimp [cParent]; simp only [reduceCtorEq, or_false, Sum.inr.injEq, Subtype.ext_iff,
      FinPos.val_mkPos]; have := k.one_le; omega
end OfParentMap

/-- `CombMergeTree n` is nonempty for every `n : ℕ`. -/
theorem nonempty (n : ℕ) : Nonempty (CombMergeTree n) :=
  ⟨ofParentMap cParent cParent_lower cParent_fiber⟩
/-- Canonical caterpillar `CombMergeTree n` witnessing `Inhabited (CombMergeTree n)` for all `n`. -/
noncomputable def canonical (n : ℕ) : CombMergeTree n := Classical.choice (nonempty n)
/-- `CombMergeTree n` is inhabited for all `n : ℕ`. -/
noncomputable instance instInhabited (n : ℕ) : Inhabited (CombMergeTree n) := ⟨canonical n⟩

section Stage
variable {n : ℕ}
/-- The `k`-th filtration stage $T_k$ of a combinatorial merge tree $T$: the full subgraph of
`T.graph` supported on `stageVerts n k`, viewed in `(⊤ : SimpleGraph (MergeVertex n)).Subgraph`. -/
def stage (T : CombMergeTree n) (k : ℕ) : (⊤ : SimpleGraph (MergeVertex n)).Subgraph where
  verts := stageVerts n k; Adj u v := u ∈ stageVerts n k ∧ v ∈ stageVerts n k ∧ T.graph.Adj u v
  adj_sub h := T.graph.ne_of_adj h.2.2; edge_vert h := h.1
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
/-- Definitional formula for `CombMergeTree.stage`. -/
theorem stage_def (T : CombMergeTree n) (k : ℕ) :
    T.stage k = { verts := stageVerts n k
                  Adj := fun u v ↦ u ∈ stageVerts n k ∧ v ∈ stageVerts n k ∧ T.graph.Adj u v
                  adj_sub := fun h ↦ T.graph.ne_of_adj h.2.2, edge_vert := fun h ↦ h.1
                  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩ } := rfl
@[simp, grind =] theorem verts_stage (T : CombMergeTree n) (k : ℕ) :
    (T.stage k).verts = stageVerts n k := rfl
@[simp, grind =] theorem stage_adj {T : CombMergeTree n} {k : ℕ} {u v : MergeVertex n} :
    (T.stage k).Adj u v ↔ u ∈ stageVerts n k ∧ v ∈ stageVerts n k ∧ T.graph.Adj u v := Iff.rfl
/-- Monotonicity of `T.stage` in the stage parameter `k`. -/
theorem stage_mono (T : CombMergeTree n) : Monotone T.stage := fun _ _ h ↦
  ⟨stageVerts_mono h, fun _ _ hadj ↦ ⟨stageVerts_mono h hadj.1, stageVerts_mono h hadj.2.1,
    hadj.2.2⟩⟩
/-- At stage `k = 0`, `T.stage 0` has no edges. -/
theorem stage_zero_adj (T : CombMergeTree n) (u v : MergeVertex n) : ¬ (T.stage 0).Adj u v :=
  fun ⟨hu, hv, hadj⟩ ↦ by
    obtain ⟨i₁, rfl⟩ := vertexHeight_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu)
    obtain ⟨i₂, rfl⟩ := vertexHeight_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hv)
    exact T.no_leaf_adj i₁ i₂ hadj
/-- At stage `k = n`, `T.stage n` coincides with `SimpleGraph.toSubgraph T.graph le_top`. -/
theorem stage_n_eq_toSubgraph (T : CombMergeTree n) : T.stage n = toSubgraph T.graph le_top :=
  Subgraph.ext (stageVerts_self n) (funext₂ fun _ _ ↦ propext (by simp))
@[simp, grind =] private lemma induce_stage_min (T : CombMergeTree n) (k r : ℕ) :
    (T.stage k).induce (stageVerts n (min r k)) = T.stage (min r k) :=
  Subgraph.ext rfl (funext₂ fun _ _ ↦ propext <| by
    simp only [Subgraph.induce_adj, stage_adj, mem_stageVerts_iff, Nat.le_min]; tauto)
end Stage
end CombMergeTree

/-- A partial combinatorial merge tree ($\mathcal{PCT}_n$) on $n + 1$ leaves: a subgraph of
`⊤ : SimpleGraph (MergeVertex n)` realized as `T.stage k` for some `T` and `k ≤ n`. -/
@[ext]
structure PartialMergeTree (n : ℕ) where
  /-- Underlying subgraph on `MergeVertex n`. -/
  subgraph : (⊤ : SimpleGraph (MergeVertex n)).Subgraph
  /-- Witness that `subgraph = T.stage k` for some `T : CombMergeTree n` and `k ≤ n`. -/
  exists_tree_stage : ∃ T : CombMergeTree n, ∃ k ≤ n, subgraph = T.stage k

namespace PartialMergeTree
section OrderAndStageLevel
variable {n : ℕ}
/-- Partial order on `PartialMergeTree n` given by subgraph containment. -/
instance instPartialOrder : PartialOrder (PartialMergeTree n) :=
  { PartialOrder.lift subgraph fun _ _ ↦ PartialMergeTree.ext with
    le H₁ H₂ := H₁.subgraph ≤ H₂.subgraph }
/-- Characterization of `H₁ ≤ H₂` via subgraph containment. -/
theorem le_def {H₁ H₂ : PartialMergeTree n} : H₁ ≤ H₂ ↔ H₁.subgraph ≤ H₂.subgraph := Iff.rfl
/-- Bottom element of `PartialMergeTree n`, given by the edgeless leaf-only stage `T.stage 0`. -/
instance instOrderBot : OrderBot (PartialMergeTree n) where
  bot :=
    { subgraph := { verts := stageVerts n 0, Adj := ⊥, adj_sub := False.elim,
                    edge_vert := False.elim, symm := ⟨fun _ _ ↦ False.elim⟩ }
      exists_tree_stage := ⟨CombMergeTree.canonical n, 0, Nat.zero_le n,
        Subgraph.ext rfl (funext₂ fun u v ↦ propext ⟨False.elim, fun h ↦
          (CombMergeTree.canonical n).stage_zero_adj u v h⟩)⟩ }
  bot_le H := by
    obtain ⟨_, k, -, hsub⟩ := H.exists_tree_stage
    exact ⟨hsub ▸ stageVerts_mono (Nat.zero_le k), fun _ _ ↦ False.elim⟩
@[simp, grind =] theorem verts_bot : (⊥ : PartialMergeTree n).subgraph.verts = stageVerts n 0 := rfl
@[simp] theorem not_bot_adj (u v : MergeVertex n) : ¬ (⊥ : PartialMergeTree n).subgraph.Adj u v :=
  not_false
/-- Classical decidable equality on `PartialMergeTree n`. -/
noncomputable instance instDecidableEq : DecidableEq (PartialMergeTree n) := Classical.decEq _
/-- Classical decidable partial order on `PartialMergeTree n`. -/
noncomputable instance instDecidableLE : DecidableLE (PartialMergeTree n) := Classical.decRel _
/-- Classical decidable strict order on `PartialMergeTree n`. -/
noncomputable instance instDecidableLT : DecidableLT (PartialMergeTree n) :=
  decidableLTOfDecidableLE
/-- Classical finite enumeration of `PartialMergeTree n` via `SimpleGraph.Subgraph`. -/
noncomputable instance instFintype : Fintype (PartialMergeTree n) :=
  let instSub : Fintype {G' : (⊤ : SimpleGraph (MergeVertex n)).Subgraph //
      ∃ T : CombMergeTree n, ∃ k ≤ n, G' = T.stage k} :=
    @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  @Fintype.ofEquiv _ _ instSub
    { toFun := fun G' ↦ ⟨G'.1, G'.2⟩, invFun := fun H ↦ ⟨H.subgraph, H.exists_tree_stage⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
/-- Locally finite order structure on `PartialMergeTree n`. -/
noncomputable instance instLocallyFiniteOrder : LocallyFiniteOrder (PartialMergeTree n) :=
  Fintype.toLocallyFiniteOrder

/-- Stage level of a partial merge tree `H`: the number of internal nodes in `H.subgraph.verts`. -/
noncomputable def stageLevel (H : PartialMergeTree n) : ℕ :=
  (@Finset.filter (FinPos n) (fun j ↦ (.inr j : MergeVertex n) ∈ H.subgraph.verts)
    (Classical.decPred _) univ).card
/-- Definitional formula for `PartialMergeTree.stageLevel`. -/
theorem stageLevel_def (H : PartialMergeTree n) :
    H.stageLevel = (@Finset.filter (FinPos n) (fun j ↦ (.inr j : MergeVertex n) ∈ H.subgraph.verts)
      (Classical.decPred _) univ).card := rfl
private lemma stageLevel_eq_of_eq_stage {H : PartialMergeTree n} {T : CombMergeTree n} {k : ℕ}
    (hk : k ≤ n) (hsub : H.subgraph = T.stage k) : H.stageLevel = k := by
  have heq : @Finset.filter (FinPos n) (fun j ↦ (.inr j : MergeVertex n) ∈ H.subgraph.verts)
      (Classical.decPred _) univ = univ.filter fun j : FinPos n ↦ j.1 ≤ k := by ext j; simp [hsub]
  rw [stageLevel_def, heq, FinPos.card_filter_val_le, min_eq_left hk]
/-- Every partial merge tree in `PartialMergeTree n` has `stageLevel ≤ n`. -/
theorem stageLevel_le (H : PartialMergeTree n) : H.stageLevel ≤ n := by
  obtain ⟨T, k, hk, hsub⟩ := H.exists_tree_stage
  exact (stageLevel_eq_of_eq_stage (T := T) hk hsub).trans_le hk
/-- Every partial merge tree `H` arises as `T.stage H.stageLevel` for some `T : CombMergeTree n`. -/
theorem exists_tree_eq_stage (H : PartialMergeTree n) :
    ∃ T : CombMergeTree n, H.subgraph = T.stage H.stageLevel := by
  obtain ⟨T, k, hk, hsub⟩ := H.exists_tree_stage
  exact ⟨T, (stageLevel_eq_of_eq_stage (T := T) hk hsub) ▸ hsub⟩
/-- The vertex set of `H.subgraph` is precisely `stageVerts n H.stageLevel`. -/
theorem verts_eq_stageVerts (H : PartialMergeTree n) :
    H.subgraph.verts = stageVerts n H.stageLevel := by
  obtain ⟨T, hsub⟩ := H.exists_tree_eq_stage; rw [hsub, CombMergeTree.verts_stage]
@[simp, grind .] theorem inl_mem_verts (H : PartialMergeTree n) (i : Fin (n + 1)) :
    (.inl i : MergeVertex n) ∈ H.subgraph.verts :=
  H.verts_eq_stageVerts ▸ inl_mem_stageVerts n H.stageLevel i
@[simp, grind =] theorem inr_mem_verts_iff {H : PartialMergeTree n} {j : FinPos n} :
    (.inr j : MergeVertex n) ∈ H.subgraph.verts ↔ j.1 ≤ H.stageLevel := by
  rw [H.verts_eq_stageVerts, inr_mem_stageVerts_iff]
@[simp, grind =] theorem stageLevel_bot : (⊥ : PartialMergeTree n).stageLevel = 0 := by
  rw [stageLevel_def]; convert card_empty
  exact eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
    have hle : j.1 ≤ 0 := (@mem_filter _ _ (Classical.decPred _) _ _).mp hj |>.2
    have := j.one_le; omega
@[simp, grind =] theorem stageLevel_eq_zero_iff {H : PartialMergeTree n} :
    H.stageLevel = 0 ↔ H = ⊥ := by
  refine ⟨fun h0 ↦ PartialMergeTree.ext ?_, fun h ↦ h ▸ stageLevel_bot⟩
  obtain ⟨T, hsub⟩ := H.exists_tree_eq_stage; rw [h0] at hsub
  exact Subgraph.ext (by rw [hsub]; rfl) (funext₂ fun u v ↦ propext
    ⟨fun h ↦ T.stage_zero_adj u v (hsub ▸ h), False.elim⟩)
/-- Monotonicity of `stageLevel` under partial merge tree inclusion. -/
theorem stageLevel_mono : Monotone (stageLevel (n := n)) := fun H₁ H₂ h ↦ by
  by_contra hnot
  let j : FinPos n := FinPos.mkPos H₁.stageLevel (by omega) H₁.stageLevel_le
  have hj₂ : j.1 ≤ H₂.stageLevel := inr_mem_verts_iff.mp (h.1 (inr_mem_verts_iff.mpr le_rfl))
  simp only [j, FinPos.val_mkPos] at hj₂; omega

/-- Prefix stage `H.prefixStage r`: induced subgraph of `H.subgraph` on
`stageVerts n (min r H.stageLevel)`. -/
noncomputable def prefixStage (H : PartialMergeTree n) (r : ℕ) : PartialMergeTree n where
  subgraph := H.subgraph.induce (stageVerts n (min r H.stageLevel))
  exists_tree_stage := by
    obtain ⟨T, hsub⟩ := H.exists_tree_eq_stage
    exact ⟨T, min r H.stageLevel, (Nat.min_le_right r H.stageLevel).trans H.stageLevel_le,
      by rw [hsub, T.induce_stage_min]⟩
@[simp, grind =] theorem subgraph_prefixStage (H : PartialMergeTree n) (r : ℕ) :
    (H.prefixStage r).subgraph = H.subgraph.induce (stageVerts n (min r H.stageLevel)) := rfl
@[simp, grind =] theorem stageLevel_prefixStage (H : PartialMergeTree n) (r : ℕ) :
    (H.prefixStage r).stageLevel = min r H.stageLevel := by
  obtain ⟨T, hsub⟩ := H.exists_tree_eq_stage
  exact stageLevel_eq_of_eq_stage (T := T)
    ((Nat.min_le_right r H.stageLevel).trans H.stageLevel_le)
    (by rw [subgraph_prefixStage, hsub, T.induce_stage_min])
/-- Every prefix stage `H.prefixStage r` is `≤ H`. -/
theorem prefixStage_le (H : PartialMergeTree n) (r : ℕ) : H.prefixStage r ≤ H := by
  rw [le_def, subgraph_prefixStage]
  exact (Subgraph.induce_mono_right
    (stageVerts_mono (Nat.min_le_right r H.stageLevel))).trans_eq
    (by rw [← H.verts_eq_stageVerts, Subgraph.induce_self_verts])
/-- Monotonicity of `H.prefixStage` in `r`. -/
theorem prefixStage_mono_right (H : PartialMergeTree n) : Monotone H.prefixStage :=
  fun _ _ h ↦ Subgraph.induce_mono_right (stageVerts_mono (min_le_min_right H.stageLevel h))
@[simp, grind =] theorem prefixStage_zero (H : PartialMergeTree n) : H.prefixStage 0 = ⊥ :=
  stageLevel_eq_zero_iff.mp (by simp)
@[simp, grind =] theorem prefixStage_stageLevel (H : PartialMergeTree n) :
    H.prefixStage H.stageLevel = H :=
  PartialMergeTree.ext (by rw [subgraph_prefixStage, min_self, ← H.verts_eq_stageVerts,
    Subgraph.induce_self_verts])

/-- The finset of lower neighbors (children) of internal node `j : FinPos n` in `H.subgraph`. -/
noncomputable def childrenOfInternal (H : PartialMergeTree n) (j : FinPos n) :
    Finset (MergeVertex n) :=
  @Finset.filter (MergeVertex n) (fun u ↦ H.subgraph.Adj u (.inr j) ∧ isLowerVertex u (.inr j))
    (Classical.decPred _) univ
/-- Definitional formula for `PartialMergeTree.childrenOfInternal`. -/
theorem childrenOfInternal_def (H : PartialMergeTree n) (j : FinPos n) :
    H.childrenOfInternal j = @Finset.filter (MergeVertex n)
      (fun u ↦ H.subgraph.Adj u (.inr j) ∧ isLowerVertex u (.inr j))
      (Classical.decPred _) univ := rfl
@[simp, grind =] theorem mem_childrenOfInternal_iff {H : PartialMergeTree n} {j : FinPos n}
    {u : MergeVertex n} :
    u ∈ H.childrenOfInternal j ↔ H.subgraph.Adj u (.inr j) ∧ isLowerVertex u (.inr j) := by
  simp [childrenOfInternal_def]
private lemma childrenOfInternal_eq_tree {H : PartialMergeTree n} {T : CombMergeTree n}
    {k : ℕ} (hsub : H.subgraph = T.stage k) {j : FinPos n} (hj : j.1 ≤ k) :
    H.childrenOfInternal j = @Finset.filter (MergeVertex n)
      (fun u ↦ T.graph.Adj u (.inr j) ∧ isLowerVertex u (.inr j)) (Classical.decPred _) univ := by
  ext u; simp only [mem_childrenOfInternal_iff, mem_filter, mem_univ, true_and, hsub,
    CombMergeTree.stage_adj, inr_mem_stageVerts_iff]
  exact ⟨fun ⟨⟨_, _, hadj⟩, hlow⟩ ↦ ⟨hadj, hlow⟩, fun ⟨hadj, hlow⟩ ↦
    ⟨⟨(isLowerVertex_iff_vertexHeight_lt.mp hlow).le.trans hj, hj, hadj⟩, hlow⟩⟩
/-- For `j.1 ≤ H.stageLevel`, `H.childrenOfInternal j` has exact cardinality `2`. -/
theorem card_childrenOfInternal {H : PartialMergeTree n} {j : FinPos n} (hj : j.1 ≤ H.stageLevel) :
    #(H.childrenOfInternal j) = 2 := by
  obtain ⟨T, hsub⟩ := H.exists_tree_eq_stage
  rw [childrenOfInternal_eq_tree hsub hj]; exact T.binary_internal j
/-- For `j.1 ≤ H.stageLevel`, `H.childrenOfInternal j` consists of two distinct lower vertices. -/
theorem exists_pair_childrenOfInternal {H : PartialMergeTree n} {j : FinPos n}
    (hj : j.1 ≤ H.stageLevel) : ∃ c₁ c₂ : MergeVertex n, c₁ ≠ c₂ ∧ H.childrenOfInternal j = {c₁, c₂}
  := card_eq_two.mp (H.card_childrenOfInternal hj)
private lemma adj_orientation (H : PartialMergeTree n) {u v : MergeVertex n}
    (hadj : H.subgraph.Adj u v) : isLowerVertex u v ∨ isLowerVertex v u := by
  obtain ⟨T, hsub⟩ := H.exists_tree_eq_stage
  rw [hsub, CombMergeTree.stage_adj] at hadj; exact T.adj_orientation hadj.2.2
private lemma mem_stageVerts_sub_one_of_mem_childrenOfInternal {H : PartialMergeTree n}
    {j : FinPos n} {u : MergeVertex n} (hu : u ∈ H.childrenOfInternal j) :
    u ∈ stageVerts n (j.1 - 1) := by
  have hlt : vertexHeight u < j.1 :=
    isLowerVertex_iff_vertexHeight_lt.mp (mem_childrenOfInternal_iff.mp hu).2
  rw [mem_stageVerts_iff]; omega
private lemma adj_inr_iff_mem_childrenOfInternal_of_eq_stageLevel {H : PartialMergeTree n}
    {j : FinPos n} (hj : j.1 = H.stageLevel) {u : MergeVertex n} :
    H.subgraph.Adj u (.inr j) ↔ u ∈ H.childrenOfInternal j := by
  rw [mem_childrenOfInternal_iff]
  refine ⟨fun hadj ↦ ⟨hadj, (H.adj_orientation hadj).resolve_right fun hrev ↦ ?_⟩, And.left⟩
  have hlt : H.stageLevel < vertexHeight u := hj ▸ isLowerVertex_iff_vertexHeight_lt.mp hrev
  have hle : vertexHeight u ≤ H.stageLevel := by
    rw [← mem_stageVerts_iff, ← H.verts_eq_stageVerts]; exact H.subgraph.edge_vert hadj
  omega

/-- `H₁ ≤ H₂` in `PartialMergeTree n` iff `H₁ = H₂.prefixStage H₁.stageLevel`. -/
theorem le_iff_prefix {H₁ H₂ : PartialMergeTree n} :
    H₁ ≤ H₂ ↔ H₁ = H₂.prefixStage H₁.stageLevel := by
  refine ⟨fun h ↦ PartialMergeTree.ext ?_, fun h ↦ h ▸ H₂.prefixStage_le H₁.stageLevel⟩
  have hlev : H₁.stageLevel ≤ H₂.stageLevel := stageLevel_mono h
  let H' := H₂.prefixStage H₁.stageLevel
  have hlev' : H'.stageLevel = H₁.stageLevel := by rw [stageLevel_prefixStage, min_eq_left hlev]
  have hverts : H₁.subgraph.verts = H'.subgraph.verts := by
    rw [H₁.verts_eq_stageVerts, H'.verts_eq_stageVerts, hlev']
  have hle' : H₁ ≤ H' := ⟨hverts.le, fun u v hadj ↦ by
    rw [subgraph_prefixStage, min_eq_left hlev, Subgraph.induce_adj, ← H₁.verts_eq_stageVerts]
    exact ⟨H₁.subgraph.edge_vert hadj, H₁.subgraph.edge_vert hadj.symm, h.2 hadj⟩⟩
  have hchild_eq : ∀ j : FinPos n, j.1 ≤ H₁.stageLevel →
      H₁.childrenOfInternal j = H'.childrenOfInternal j := fun j hj ↦
    eq_of_subset_of_card_le
      (fun u hu ↦ mem_childrenOfInternal_iff.mpr
        ⟨hle'.2 (mem_childrenOfInternal_iff.mp hu).1, (mem_childrenOfInternal_iff.mp hu).2⟩)
      (by rw [H₁.card_childrenOfInternal hj, H'.card_childrenOfInternal (hlev' ▸ hj)])
  have hdir {x y} (hadj : H'.subgraph.Adj x y) (hlow : isLowerVertex x y) : H₁.subgraph.Adj x y :=
    match y with
    | .inl i => False.elim (not_isLowerVertex_inl x i hlow)
    | .inr j =>
        have hj : j.1 ≤ H₁.stageLevel :=
          hlev' ▸ inr_mem_verts_iff.mp (H'.subgraph.edge_vert hadj.symm)
        (mem_childrenOfInternal_iff.mp
          (hchild_eq j hj ▸ mem_childrenOfInternal_iff.mpr ⟨hadj, hlow⟩)).1
  exact Subgraph.ext hverts (funext₂ fun u v ↦ propext ⟨fun hadj ↦ hle'.2 hadj, fun hadj ↦
    (H'.adj_orientation hadj).elim (hdir hadj) fun hlow ↦ (hdir hadj.symm hlow).symm⟩)

private lemma stageLevel_lt_of_lt {H₁ H₂ : PartialMergeTree n} (h : H₁ < H₂) :
    H₁.stageLevel < H₂.stageLevel :=
  lt_of_le_of_ne (stageLevel_mono h.le) fun heq ↦
    h.ne (by rw [le_iff_prefix.mp h.le, heq, H₂.prefixStage_stageLevel])
/-- Unconditional covering characterization: `H₁ ⋖ H₂` iff `H₁ ≤ H₂` and
`H₁.stageLevel + 1 = H₂.stageLevel`. -/
theorem covBy_iff_le_and_stageLevel_add_one {H₁ H₂ : PartialMergeTree n} :
    H₁ ⋖ H₂ ↔ H₁ ≤ H₂ ∧ H₁.stageLevel + 1 = H₂.stageLevel := by
  refine ⟨fun hcov ↦ ⟨hcov.le, ?_⟩, fun ⟨hle, hlev⟩ ↦ ?_⟩
  · have hlt := stageLevel_lt_of_lt hcov.lt; let H' := H₂.prefixStage (H₁.stageLevel + 1)
    have hlev' : H'.stageLevel = H₁.stageLevel + 1 := by
      rw [stageLevel_prefixStage, min_eq_left (by omega)]
    have hlt₁ : H₁ < H' := lt_of_le_of_ne
      (le_iff_prefix.mp hcov.le ▸ H₂.prefixStage_mono_right (Nat.le_succ _))
      fun heq ↦ by have := congrArg stageLevel heq; omega
    rw [← (hcov.eq_or_eq hlt₁.le (H₂.prefixStage_le _)).resolve_left hlt₁.ne', hlev']
  · refine ⟨lt_of_le_of_ne hle fun heq ↦ by subst heq; omega, fun _ h₁₃ h₃₂ ↦ ?_⟩
    have := stageLevel_lt_of_lt h₁₃; have := stageLevel_lt_of_lt h₃₂; omega
/-- For `H₁ ≤ H₂` in `PartialMergeTree n`, `H₁ ⋖ H₂` iff `H₁.stageLevel + 1 = H₂.stageLevel`. -/
theorem covBy_iff_stageLevel_add_one {H₁ H₂ : PartialMergeTree n} (h : H₁ ≤ H₂) :
    H₁ ⋖ H₂ ↔ H₁.stageLevel + 1 = H₂.stageLevel := by
  rw [covBy_iff_le_and_stageLevel_add_one, and_iff_right h]
private lemma isAcyclic_coe (H : PartialMergeTree n) : H.subgraph.coe.IsAcyclic := by
  obtain ⟨T, hsub⟩ := H.exists_tree_eq_stage
  refine T.isTree.isAcyclic.comap ⟨Subtype.val, fun {u v} hadj ↦ ?_⟩ Subtype.val_injective
  have h' : (T.stage H.stageLevel).Adj u.1 v.1 := hsub ▸ (hadj : H.subgraph.Adj u.1 v.1)
  exact h'.2.2
end OrderAndStageLevel

section LeafPartition
variable {n : ℕ}
/-- Equivalence relation on leaves `Fin (n + 1)` induced by connected components in
`H.subgraph.coe`. -/
def leafSetoid (H : PartialMergeTree n) : Setoid (Fin (n + 1)) where
  r i₁ i₂ := H.subgraph.coe.Reachable ⟨.inl i₁, H.inl_mem_verts i₁⟩ ⟨.inl i₂, H.inl_mem_verts i₂⟩
  iseqv := ⟨fun _ ↦ Reachable.refl _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Partition of the leaf set $\mathbf{n} = \{0, \dots, n\}$ induced by the connected components
of `H.subgraph.coe`, constructed via `Finpartition.ofSetoid`. -/
noncomputable def leafPartition (H : PartialMergeTree n) : PartitionLattice n :=
  @Finpartition.ofSetoid (Fin (n + 1)) _ _ H.leafSetoid (Classical.decRel H.leafSetoid.r)
/-- Definitional formula for `PartialMergeTree.leafPartition`. -/
theorem leafPartition_def (H : PartialMergeTree n) :
    H.leafPartition =
      @Finpartition.ofSetoid (Fin (n + 1)) _ _ H.leafSetoid (Classical.decRel H.leafSetoid.r) := rfl
@[simp, grind =] theorem mem_part_leafPartition_iff {H : PartialMergeTree n} {i₁ i₂ : Fin (n + 1)} :
    i₂ ∈ H.leafPartition.part i₁ ↔
      H.subgraph.coe.Reachable ⟨.inl i₁, H.inl_mem_verts i₁⟩ ⟨.inl i₂, H.inl_mem_verts i₂⟩ :=
  @Finpartition.mem_part_ofSetoid_iff_rel (Fin (n + 1)) _ i₁ _ H.leafSetoid (Classical.decRel _) _
@[grind =] theorem sameBlock_leafPartition_iff {H : PartialMergeTree n} {i₁ i₂ : Fin (n + 1)} :
    H.leafPartition.SameBlock i₁ i₂ ↔
      H.subgraph.coe.Reachable ⟨.inl i₁, H.inl_mem_verts i₁⟩ ⟨.inl i₂, H.inl_mem_verts i₂⟩ := by
  rw [Finpartition.sameBlock_iff_mem_part, mem_part_leafPartition_iff, reachable_comm]
/-- Monotonicity of `leafPartition` from `PartialMergeTree n` to `PartitionLattice n`. -/
theorem leafPartition_mono : Monotone (leafPartition (n := n)) := fun _ _ h ↦
  Finpartition.le_iff_sameBlock.mpr fun _ _ _ _ hsame ↦ sameBlock_leafPartition_iff.mpr
    ((sameBlock_leafPartition_iff.mp hsame).map (Subgraph.inclusion h))
/-- At `⊥ : PartialMergeTree n`, `leafPartition` is the discrete partition `⊥`. -/
@[simp, grind =] theorem leafPartition_bot : leafPartition (⊥ : PartialMergeTree n) = ⊥ := by
  apply Finpartition.toSetoid_injective; rw [Finpartition.toSetoid_bot]; ext ⟨i₁, _⟩ ⟨i₂, _⟩
  rw [Finpartition.toSetoid_r_iff, Setoid.bot_def, sameBlock_leafPartition_iff]
  dsimp only; rw [Subtype.mk.injEq]
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ by subst h; exact Reachable.refl _⟩
  cases p with | nil => rfl | cons hadj _ => exact False.elim (not_bot_adj _ _ hadj)
/-- The `0`-th prefix stage of any partial merge tree induces the discrete leaf partition `⊥`. -/
theorem leafPartition_prefixStage_zero (H : PartialMergeTree n) :
    (H.prefixStage 0).leafPartition = ⊥ := by rw [H.prefixStage_zero, leafPartition_bot]

private lemma exists_leaf_reachable_aux (H : PartialMergeTree n) :
    ∀ d {u : MergeVertex n} (hu : u ∈ H.subgraph.verts), vertexHeight u ≤ d →
      ∃ i : Fin (n + 1), H.subgraph.coe.Reachable ⟨u, hu⟩ ⟨.inl i, H.inl_mem_verts i⟩
  | 0, _, _, hd =>
      let ⟨i, hi⟩ := vertexHeight_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
      ⟨i, by subst hi; exact Reachable.refl _⟩
  | _ + 1, .inl i, _, _ => ⟨i, Reachable.refl _⟩
  | d + 1, .inr j, hu, hd => by
      obtain ⟨c₁, _, -, hpair⟩ := H.exists_pair_childrenOfInternal (inr_mem_verts_iff.mp hu)
      obtain ⟨hadj, hlow⟩ := mem_childrenOfInternal_iff.mp (hpair ▸ mem_insert_self _ _)
      have hc₁_v : c₁ ∈ H.subgraph.verts := H.subgraph.edge_vert hadj
      have hlt : vertexHeight c₁ < j.1 := isLowerVertex_iff_vertexHeight_lt.mp hlow
      obtain ⟨i, hreach⟩ := exists_leaf_reachable_aux H d hc₁_v
        (by simp only [vertexHeight_inr] at hd; omega)
      exact ⟨i, (show H.subgraph.coe.Adj ⟨.inr j, hu⟩ ⟨c₁, hc₁_v⟩ from hadj.symm).reachable.trans
        hreach⟩
/-- Every vertex in `H.subgraph.verts` reaches at least one leaf `.inl i` in `H.subgraph.coe`. -/
theorem exists_leaf_reachable (H : PartialMergeTree n) {u : MergeVertex n}
    (hu : u ∈ H.subgraph.verts) :
    ∃ i : Fin (n + 1), H.subgraph.coe.Reachable ⟨u, hu⟩ ⟨.inl i, H.inl_mem_verts i⟩ :=
  exists_leaf_reachable_aux H (vertexHeight u) hu le_rfl

/-- The finset of leaves in the connected component of `u ∈ H.subgraph.verts` in `H.subgraph.coe`.
-/
noncomputable def leafComponent (H : PartialMergeTree n) (u : MergeVertex n)
    (hu : u ∈ H.subgraph.verts) : Finset (Fin (n + 1)) :=
  @Finset.filter (Fin (n + 1))
    (fun i ↦ H.subgraph.coe.Reachable ⟨.inl i, H.inl_mem_verts i⟩ ⟨u, hu⟩)
    (Classical.decPred _) univ
/-- Definitional formula for `PartialMergeTree.leafComponent`. -/
theorem leafComponent_def (H : PartialMergeTree n) (u : MergeVertex n)
    (hu : u ∈ H.subgraph.verts) :
    H.leafComponent u hu = @Finset.filter (Fin (n + 1))
      (fun i ↦ H.subgraph.coe.Reachable ⟨.inl i, H.inl_mem_verts i⟩ ⟨u, hu⟩)
      (Classical.decPred _) univ := rfl
@[simp, grind =] theorem mem_leafComponent_iff {H : PartialMergeTree n} {u : MergeVertex n}
    {hu : u ∈ H.subgraph.verts} {i : Fin (n + 1)} :
    i ∈ H.leafComponent u hu ↔ H.subgraph.coe.Reachable ⟨.inl i, H.inl_mem_verts i⟩ ⟨u, hu⟩ := by
  simp [leafComponent_def]
private lemma leafComponent_eq_part_of_reachable {H : PartialMergeTree n} {u : MergeVertex n}
    {hu : u ∈ H.subgraph.verts} {i₀ : Fin (n + 1)}
    (hr : H.subgraph.coe.Reachable ⟨u, hu⟩ ⟨.inl i₀, H.inl_mem_verts i₀⟩) :
    H.leafComponent u hu = H.leafPartition.part i₀ := by
  ext i; rw [mem_leafComponent_iff, mem_part_leafPartition_iff]
  exact ⟨fun hi ↦ hr.symm.trans hi.symm, fun hi ↦ hi.symm.trans hr.symm⟩
/-- Every vertex `u ∈ H.subgraph.verts` has `H.leafComponent u hu ∈ H.leafPartition.parts`. -/
theorem leafComponent_mem_parts (H : PartialMergeTree n) {u : MergeVertex n}
    (hu : u ∈ H.subgraph.verts) : H.leafComponent u hu ∈ H.leafPartition.parts := by
  obtain ⟨i₀, hr⟩ := H.exists_leaf_reachable hu
  rw [leafComponent_eq_part_of_reachable hr]; exact H.leafPartition.part_mem.mpr (mem_univ _)

private lemma walk_avoid_top_to_prefix {H₁ H₂ : PartialMergeTree n} (hcov : H₁ ⋖ H₂)
    {j : FinPos n} (hj : j.1 = H₂.stageLevel) {j_in : (.inr j : MergeVertex n) ∈ H₂.subgraph.verts}
    {u v : H₂.subgraph.verts} (p : H₂.subgraph.coe.Walk u v)
    (havoid : (⟨.inr j, j_in⟩ : H₂.subgraph.verts) ∉ p.support) :
    ∃ (hu₁ : u.1 ∈ H₁.subgraph.verts) (hv₁ : v.1 ∈ H₁.subgraph.verts),
      H₁.subgraph.coe.Reachable ⟨u.1, hu₁⟩ ⟨v.1, hv₁⟩ := by
  obtain ⟨hle, hlev⟩ := covBy_iff_le_and_stageLevel_add_one.mp hcov
  have hsub₁ := congrArg PartialMergeTree.subgraph (le_iff_prefix.mp hle)
  have hmem₁ : ∀ w : H₂.subgraph.verts, w ≠ ⟨.inr j, j_in⟩ → w.1 ∈ H₁.subgraph.verts := by
    intro ⟨w, hw⟩ hne; rw [H₁.verts_eq_stageVerts, mem_stageVerts_iff]
    have hw₂ : vertexHeight w ≤ H₂.stageLevel := by
      rw [← mem_stageVerts_iff, ← H₂.verts_eq_stageVerts]; exact hw
    rcases Nat.lt_or_eq_of_le hw₂ with hlt | heq_h
    · dsimp only; omega
    · rcases w with i | j'
      · simp only [vertexHeight_inl] at heq_h; omega
      · obtain rfl : j' = j := Subtype.ext (heq_h.trans hj.symm); exact False.elim (hne rfl)
  induction p with
  | @nil x =>
      have hx₁ := hmem₁ x fun hx ↦ havoid (hx ▸ Walk.start_mem_support _)
      exact ⟨hx₁, hx₁, Reachable.refl _⟩
  | @cons x y _ hadj _ ih =>
      simp only [Walk.support_cons, List.mem_cons, not_or] at havoid
      obtain ⟨hy₁, hz₁, hreach⟩ := ih havoid.2; have hx₁ := hmem₁ x (Ne.symm havoid.1)
      have hadj₁ : H₁.subgraph.coe.Adj ⟨x.1, hx₁⟩ ⟨y.1, hy₁⟩ := by
        change H₁.subgraph.Adj x.1 y.1
        rw [hsub₁, subgraph_prefixStage, min_eq_left (by omega), Subgraph.induce_adj,
          ← H₁.verts_eq_stageVerts]
        exact ⟨hx₁, hy₁, hadj⟩
      exact ⟨hx₁, hz₁, hadj₁.reachable.trans hreach⟩

private lemma exists_child_reachable_of_path_from_top {H₁ H₂ : PartialMergeTree n} (hcov : H₁ ⋖ H₂)
    {j : FinPos n} (hj : j.1 = H₂.stageLevel) {j_in : (.inr j : MergeVertex n) ∈ H₂.subgraph.verts}
    {w : H₂.subgraph.verts} (q : H₂.subgraph.coe.Walk ⟨.inr j, j_in⟩ w) (hq : q.IsPath)
    (hne : (⟨.inr j, j_in⟩ : H₂.subgraph.verts) ≠ w) :
    ∃ c ∈ H₂.childrenOfInternal j, ∃ (hc₁ : c ∈ H₁.subgraph.verts) (hw₁ : w.1 ∈ H₁.subgraph.verts),
      H₁.subgraph.coe.Reachable ⟨c, hc₁⟩ ⟨w.1, hw₁⟩ := by
  cases q with
  | nil => exact False.elim (hne rfl)
  | @cons _ u _ hadj r =>
      rw [Walk.cons_isPath_iff] at hq
      obtain ⟨hu₁, hw₁, hr⟩ := walk_avoid_top_to_prefix hcov hj r hq.2
      exact ⟨u.1, (adj_inr_iff_mem_childrenOfInternal_of_eq_stageLevel hj).mp hadj.symm,
        hu₁, hw₁, hr⟩

private lemma not_reachable_children_of_covBy {H₁ H₂ : PartialMergeTree n} (hcov : H₁ ⋖ H₂)
    {j : FinPos n} (hj : j.1 = H₂.stageLevel) {c₁ c₂ : MergeVertex n} (hne : c₁ ≠ c₂)
    (hc₁ : c₁ ∈ H₂.childrenOfInternal j) (hc₂ : c₂ ∈ H₂.childrenOfInternal j)
    (hc₁_v : c₁ ∈ H₁.subgraph.verts) (hc₂_v : c₂ ∈ H₁.subgraph.verts) :
    ¬ H₁.subgraph.coe.Reachable ⟨c₁, hc₁_v⟩ ⟨c₂, hc₂_v⟩ := by
  classical
  rintro ⟨p⟩; obtain ⟨hle, hlev⟩ := covBy_iff_le_and_stageLevel_add_one.mp hcov
  let vstar : H₂.subgraph.verts := ⟨.inr j, inr_mem_verts_iff.mpr hj.le⟩
  let u₁ := Subgraph.inclusion hle ⟨c₁, hc₁_v⟩; let u₂ := Subgraph.inclusion hle ⟨c₂, hc₂_v⟩
  let q₀ := (p.map (Subgraph.inclusion hle)).toPath
  have hv_not : vstar ∉ q₀.1.support := fun hmem ↦ by
    have hsub := Walk.support_toPath_subset_support _ hmem
    rw [Walk.support_map, List.mem_map] at hsub; obtain ⟨w, -, hw⟩ := hsub
    have hw_lev : vertexHeight w.1 ≤ H₁.stageLevel := by
      rw [← mem_stageVerts_iff, ← H₁.verts_eq_stageVerts]; exact w.2
    have hvw : w.1 = .inr j := congrArg Subtype.val hw
    rw [hvw, vertexHeight_inr, hj] at hw_lev; omega
  have hadj₁ : H₂.subgraph.coe.Adj vstar u₁ := (mem_childrenOfInternal_iff.mp hc₁).1.symm
  have hadj₂ : H₂.subgraph.coe.Adj vstar u₂ := (mem_childrenOfInternal_iff.mp hc₂).1.symm
  let path₁ : H₂.subgraph.coe.Path vstar u₂ := ⟨Walk.cons hadj₁ q₀.1, Walk.IsPath.cons q₀.2 hv_not⟩
  let path₂ : H₂.subgraph.coe.Path vstar u₂ := ⟨Walk.cons hadj₂ .nil, by simp [hadj₂.ne]⟩
  have hsnd := congrArg (fun r ↦ (r.1.getVert 1).1)
    ((H₂.isAcyclic_coe.subsingleton_path vstar u₂).elim path₁ path₂)
  dsimp only [path₁, path₂] at hsnd
  rw [Walk.getVert_cons_succ, Walk.getVert_zero, Walk.getVert_cons_succ, Walk.getVert_zero] at hsnd
  exact hne hsnd

/-- Explicit block-merging formula for a covering step `H₁ ⋖ H₂` in `PartialMergeTree n`: for the
newly added internal node `j` at height `H₂.stageLevel` and its two distinct children `c₁, c₂` in
`H₂` (`H₂.childrenOfInternal j = {c₁, c₂}`), both `c₁` and `c₂` lie in `H₁`, their leaf components
in `H₁` are distinct blocks of `H₁.leafPartition`, and `H₂.leafPartition` merges those two blocks.
-/
theorem leafPartition_eq_mergeParts_of_covBy {H₁ H₂ : PartialMergeTree n} (hcov : H₁ ⋖ H₂)
    {j : FinPos n} (hj : j.1 = H₂.stageLevel) {c₁ c₂ : MergeVertex n} (hne : c₁ ≠ c₂)
    (hpair : H₂.childrenOfInternal j = {c₁, c₂}) :
    ∃ (hc₁ : c₁ ∈ H₁.subgraph.verts) (hc₂ : c₂ ∈ H₁.subgraph.verts),
      H₁.leafComponent c₁ hc₁ ≠ H₁.leafComponent c₂ hc₂ ∧
      H₂.leafPartition = H₁.leafPartition.mergeParts
        (H₁.leafComponent_mem_parts hc₁) (H₁.leafComponent_mem_parts hc₂) := by
  classical
  obtain ⟨hle, hlev⟩ := covBy_iff_le_and_stageLevel_add_one.mp hcov
  have hch_v {c} (hc : c ∈ H₂.childrenOfInternal j) : c ∈ H₁.subgraph.verts := by
    rw [H₁.verts_eq_stageVerts]; have hm := mem_stageVerts_sub_one_of_mem_childrenOfInternal hc
    rwa [hj, ← hlev, Nat.add_sub_cancel] at hm
  have hc₁_ch : c₁ ∈ H₂.childrenOfInternal j := hpair ▸ mem_insert_self _ _
  have hc₂_ch : c₂ ∈ H₂.childrenOfInternal j := hpair ▸ mem_insert_of_mem (mem_singleton_self _)
  have hc₁_v := hch_v hc₁_ch; have hc₂_v := hch_v hc₂_ch
  obtain ⟨i₁, hr₁⟩ := H₁.exists_leaf_reachable hc₁_v
  obtain ⟨i₂, hr₂⟩ := H₁.exists_leaf_reachable hc₂_v
  have hcomp₁ := leafComponent_eq_part_of_reachable hr₁
  have hcomp₂ := leafComponent_eq_part_of_reachable hr₂
  have hnot_reach := not_reachable_children_of_covBy hcov hj hne hc₁_ch hc₂_ch hc₁_v hc₂_v
  have hcomp_ne : H₁.leafComponent c₁ hc₁_v ≠ H₁.leafComponent c₂ hc₂_v := by
    rw [hcomp₁, hcomp₂]
    intro h; have hs := (H₁.leafPartition.sameBlock_iff_part_eq (mem_univ i₂)).mpr h
    exact hnot_reach ((hr₁.trans (sameBlock_leafPartition_iff.mp hs)).trans hr₂.symm)
  refine ⟨hc₁_v, hc₂_v, hcomp_ne, ?_⟩
  rw [H₁.leafPartition.mergeParts_eq_sup_pairPartition _ _
      (hcomp₁ ▸ H₁.leafPartition.mem_part (mem_univ i₁))
      (hcomp₂ ▸ H₁.leafPartition.mem_part (mem_univ i₂)) (subset_univ _)]
  apply Finpartition.toSetoid_injective; ext ⟨a, -⟩ ⟨b, -⟩
  rw [Finpartition.toSetoid_r_iff, Finpartition.toSetoid_r_iff,
    Finpartition.sameBlock_sup_pairPartition_iff]; simp only [sameBlock_leafPartition_iff]
  let vstar : H₂.subgraph.verts := ⟨.inr j, inr_mem_verts_iff.mpr hj.le⟩
  let inc := Subgraph.inclusion hle
  constructor
  · intro hab₂; let p := hab₂.some.toPath
    by_cases hv_mem : vstar ∈ p.1.support
    · obtain ⟨w₁, hw₁_ch, _, _, hr_w₁a⟩ :=
        exists_child_reachable_of_path_from_top hcov hj (p.1.takeUntil vstar hv_mem).reverse
          ((p.1.takeUntil vstar hv_mem).isPath_reverse_iff.mpr (p.2.takeUntil hv_mem))
          (fun h ↦ nomatch congrArg Subtype.val h)
      obtain ⟨w₂, hw₂_ch, _, _, hr_w₂b⟩ :=
        exists_child_reachable_of_path_from_top hcov hj (p.1.dropUntil vstar hv_mem)
          (p.2.dropUntil hv_mem) (fun h ↦ nomatch congrArg Subtype.val h)
      rw [hpair, mem_insert, mem_singleton] at hw₁_ch hw₂_ch
      rcases hw₁_ch with rfl | rfl <;> rcases hw₂_ch with rfl | rfl
      · exact Or.inl (hr_w₁a.symm.trans hr_w₂b)
      · exact Or.inr (Or.inl ⟨hr_w₁a.symm.trans hr₁, hr_w₂b.symm.trans hr₂⟩)
      · exact Or.inr (Or.inr ⟨hr_w₁a.symm.trans hr₂, hr_w₂b.symm.trans hr₁⟩)
      · exact Or.inl (hr_w₁a.symm.trans hr_w₂b)
    · obtain ⟨_, _, hr_ab⟩ := walk_avoid_top_to_prefix hcov hj p.1 hv_mem; exact Or.inl hr_ab
  · have hc₁₂_reach : H₂.subgraph.coe.Reachable ⟨c₁, hle.1 hc₁_v⟩ ⟨c₂, hle.1 hc₂_v⟩ :=
      (show H₂.subgraph.coe.Adj ⟨c₁, hle.1 hc₁_v⟩ vstar from
        (mem_childrenOfInternal_iff.mp hc₁_ch).1).reachable.trans
      (show H₂.subgraph.coe.Adj vstar ⟨c₂, hle.1 hc₂_v⟩ from
        (mem_childrenOfInternal_iff.mp hc₂_ch).1.symm).reachable
    rintro (hab | ⟨hai₁, hbi₂⟩ | ⟨hai₂, hbi₁⟩)
    · exact hab.map inc
    · exact (((hai₁.trans hr₁.symm).map inc).trans hc₁₂_reach).trans ((hr₂.trans hbi₂.symm).map inc)
    · exact (((hai₂.trans hr₂.symm).map inc).trans hc₁₂_reach.symm).trans
        ((hr₁.trans hbi₁.symm).map inc)

/-- Covering steps `H₁ ⋖ H₂` in `PartialMergeTree n` project to covering steps
`H₁.leafPartition ⋖ H₂.leafPartition` in `PartitionLattice n`, merging the leaf components of the
two children of internal node `H₂.stageLevel`. -/
theorem leafPartition_covBy_of_covBy {H₁ H₂ : PartialMergeTree n} (hcov : H₁ ⋖ H₂) :
    H₁.leafPartition ⋖ H₂.leafPartition := by
  obtain ⟨_, hlev⟩ := covBy_iff_le_and_stageLevel_add_one.mp hcov
  let j : FinPos n := FinPos.mkPos H₂.stageLevel (by omega) H₂.stageLevel_le
  obtain ⟨c₁, c₂, hne, hpair⟩ := H₂.exists_pair_childrenOfInternal (j := j) le_rfl
  obtain ⟨hc₁, hc₂, hcomp_ne, hmerge⟩ :=
    leafPartition_eq_mergeParts_of_covBy hcov (j := j) rfl hne hpair
  rw [hmerge]
  exact Finpartition.covBy_of_mergeParts H₁.leafPartition
    (H₁.leafComponent_mem_parts hc₁) (H₁.leafComponent_mem_parts hc₂) hcomp_ne
end LeafPartition
end PartialMergeTree

end Papers.arxiv_2203_00643
