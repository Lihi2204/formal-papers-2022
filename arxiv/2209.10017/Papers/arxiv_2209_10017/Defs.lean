module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ponniah, "Compress-Forward Schemes
   for General Networks", arXiv:2209.10017 (v1), https://arxiv.org/abs/2209.10017. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.RelayCompressForward

/-!
# Layered Partitions, the Shift Operator, and Compress-Forward Rate Regions

This module formalizes the core combinatorial and information-theoretic definitions for
compress-forward schemes in $d$-node discrete memoryless relay networks ($3 \le d$):
layered partitions (`Layering`) of `relayNodes d` with possibly empty intermediate layers and
nonempty top layer; active, prefix, and conditioning relay subsets; the layer-shift operator
(`shiftLayering`) and its set-level invariance and shift identities; the layerwise conditional
entropy functional (`layerCondEntropy`), layering rate region (`layerRateRegion`), and composite
rate region (`compositeRateRegion`); violating subsets, maximum-cardinality violating set
selection (`maxViolatingSet`), valid relay subsets, iterative shifted layering sequences
(`shiftLayeringSeq`, `violatingSeq`, `validSeq`), and the finite-set limit inferior
(`liminfFinset`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_10017.Layering`, `Papers.arxiv_2209_10017.singleLayering`,
  `Papers.arxiv_2209_10017.Layering.layerIndex`, `Papers.arxiv_2209_10017.Layering.layerSet`,
  `Papers.arxiv_2209_10017.Layering.activeSet`, `Papers.arxiv_2209_10017.Layering.prefixLayers`,
  `Papers.arxiv_2209_10017.Layering.condSet`: layered partitions and node subsets.
- `Papers.arxiv_2209_10017.shiftNumLayers`, `Papers.arxiv_2209_10017.shiftLayering`,
  `Papers.arxiv_2209_10017.activeSet_sdiff_eq_shift_of_disjoint`,
  `Papers.arxiv_2209_10017.activeSet_shift_sdiff`,
  `Papers.arxiv_2209_10017.activeSet_pred_inter_eq_shift`,
  `Papers.arxiv_2209_10017.prefixLayers_shift`: the layer-shift operator and shift identities.
- `Papers.arxiv_2209_10017.layerCondEntropy`, `Papers.arxiv_2209_10017.layerRateBound`,
  `Papers.arxiv_2209_10017.layerRateRegion`, `Papers.arxiv_2209_10017.compositeRateBound`,
  `Papers.arxiv_2209_10017.compositeRateRegion`: layerwise conditional entropy and rate regions.
- `Papers.arxiv_2209_10017.IsViolatingSet`, `Papers.arxiv_2209_10017.IsMaximalViolatingSet`,
  `Papers.arxiv_2209_10017.maxViolatingSet`, `Papers.arxiv_2209_10017.IsValidSubset`,
  `Papers.arxiv_2209_10017.shiftLayeringSeq`, `Papers.arxiv_2209_10017.violatingSeq`,
  `Papers.arxiv_2209_10017.validSeq`, `Papers.arxiv_2209_10017.liminfFinset`.

## Source correspondence

In `arXiv:2209.10017`:
- `layerings.tex:19-46` (`(L1)`–`(L5)`, `\label{A}`, `\label{Atilde}`): `Layering`,
  `Layering.layerIndex`, `Layering.layerSet`, `Layering.activeSet`, `Layering.prefixLayers`,
  `Layering.condSet`; `layerings.tex:85-92` (`\label{compdecomp3}`): `layerRateBound`,
  `layerRateRegion`; `mainresult.tex:3-9` (`\label{boundary}`): `compositeRateBound`,
  `compositeRateRegion`.
- `compressforward.tex:584-589` (`\label{shift2}`): `shiftNumLayers`, `shiftLayering`,
  `layerIndex_shiftLayering`, `layerSet_shiftLayering`; `disjoint.tex:1-9` (`\label{disjoint}`),
  `remain.tex:1-7` (`\label{remain}`), `join.tex:1-7` (`\label{join}`), `induction.tex:53-60`
  (`\label{subclaim}`, `\label{subclaim2}`): `activeSet_sdiff_eq_shift_of_disjoint`,
  `activeSet_shift_eq_of_disjoint`, `activeSet_shift_sdiff`, `activeSet_pred_inter_eq_shift`,
  `prefixLayers_shift`.
- `compressforward.tex:641-645` (`\label{hdef}`), `induction.tex:299-326` (`\label{shift4}`,
  `\label{inductionupdate}`), `lemma7.tex:7-19` (`\label{liminf}`, `\label{U}`):
  `layerCondEntropy`, `IsViolatingSet`, `IsMaximalViolatingSet`, `maxViolatingSet`,
  `IsValidSubset`, `shiftLayeringSeq`, `violatingSeq`, `validSeq`, `liminfFinset`,
  `coe_liminfFinset`.

## Formalization notes

- In `layerings.tex:91` and `mainresult.tex:8`, strict compression-rate bounds are written over
  all $S \subseteq \mathcal{S}(d)$; at $S = \emptyset$ both sides vanish, so `layerRateRegion`,
  `compositeRateRegion`, and `IsValidSubset` quantify over nonempty $S \subseteq \mathcal{S}(d)$.
-/

public section
noncomputable section
open scoped BigOperators

namespace Papers.arxiv_2209_10017
open InformationTheory

/-! ### Layered partitions and active, prefix, and conditioning subsets -/

/-- Ordered partition $\mathbf{L}_d = (L_0, \dots, L_{m-1})$ of `relayNodes d` into pairwise
disjoint relay subsets covering `relayNodes d`, with intermediate layers allowed to be empty and
the final layer required to be nonempty. -/
@[ext]
structure Layering (d : ℕ) where
  /-- Total number of layers $|\mathbf{L}_d| \ge 1$. -/
  numLayers : ℕ
  /-- Positivity of `numLayers`, ensuring the top layer index `numLayers - 1` is well-defined. -/
  numLayers_pos : 0 < numLayers
  /-- Ordered family of layer subsets $L_0, \dots, L_{|\mathbf{L}_d|-1}$. -/
  layers : Fin numLayers → Finset (Fin d)
  /-- Every layer subset is contained in `relayNodes d`. -/
  subset_relay : ∀ l : Fin numLayers, layers l ⊆ relayNodes d
  /-- Distinct layers are pairwise disjoint. -/
  pairwiseDisjoint : ∀ l q : Fin numLayers, l ≠ q → Disjoint (layers l) (layers q)
  /-- The union of all layers equals `relayNodes d`. -/
  biUnion_eq : Finset.univ.biUnion layers = relayNodes d
  /-- The top layer $L_{|\mathbf{L}_d|-1}$ is nonempty. -/
  last_nonempty : (layers ⟨numLayers - 1, Nat.sub_lt numLayers_pos zero_lt_one⟩).Nonempty

/-- Single-layer partition `(relayNodes d)` on `Fin d` for `3 ≤ d`. -/
def singleLayering (d : ℕ) (hd : 3 ≤ d := by omega) : Layering d :=
  { numLayers := 1, numLayers_pos := zero_lt_one, layers := fun _ ↦ relayNodes d
    subset_relay := fun _ ↦ Finset.Subset.rfl
    pairwiseDisjoint := fun l q hne ↦ False.elim (hne (Subsingleton.elim l q))
    biUnion_eq := by simp, last_nonempty := relayNodes_nonempty d hd }
/-- Number of layers of `singleLayering d hd`. -/
@[simp] theorem singleLayering_numLayers (d : ℕ) (hd : 3 ≤ d := by omega) :
    (singleLayering d hd).numLayers = 1 := by rfl
/-- Layer evaluation of `singleLayering d hd`. -/
@[simp] theorem singleLayering_layers (d : ℕ) (hd : 3 ≤ d := by omega)
    (l : Fin (singleLayering d hd).numLayers) :
    (singleLayering d hd).layers l = relayNodes d := by rfl
/-- Every `Layering d` witnesses `3 ≤ d` via its nonempty top layer. -/
theorem Layering.three_le {d : ℕ} (L : Layering d) : 3 ≤ d := by
  obtain ⟨i, hi⟩ := L.last_nonempty; have := mem_relayNodes_iff.mp (L.subset_relay _ hi); omega

section LayeringSets
variable {d : ℕ} (L : Layering d)
/-- Unique layer index containing relay `i`, or `0` when `i ∉ relayNodes d`. -/
def Layering.layerIndex (i : Fin d) : ℕ :=
  if h : ∃ l : Fin L.numLayers, i ∈ L.layers l then (Classical.choose h).val else 0
/-- Definitional unfolding of `Layering.layerIndex`. -/
lemma Layering.layerIndex_def (i : Fin d) : L.layerIndex i =
    if h : ∃ l : Fin L.numLayers, i ∈ L.layers l then (Classical.choose h).val else 0 := by rfl
/-- Every relay node `i ∈ relayNodes d` belongs to some layer of `L`. -/
theorem Layering.exists_mem_layers {i : Fin d} (hi : i ∈ relayNodes d) :
    ∃ l : Fin L.numLayers, i ∈ L.layers l := by
  rw [← L.biUnion_eq, Finset.mem_biUnion] at hi; obtain ⟨l, _, hil⟩ := hi; exact ⟨l, hil⟩
/-- For every relay `i ∈ relayNodes d`, `L.layerIndex i < L.numLayers`. -/
theorem Layering.layerIndex_lt {i : Fin d} (hi : i ∈ relayNodes d) :
    L.layerIndex i < L.numLayers := by
  have hex := L.exists_mem_layers hi; simp only [Layering.layerIndex_def, hex, ↓reduceDIte]
  exact (Classical.choose hex).isLt
/-- Every `i ∈ relayNodes d` belongs to `L.layers ⟨L.layerIndex i, L.layerIndex_lt hi⟩`. -/
theorem Layering.mem_layers_layerIndex {i : Fin d} (hi : i ∈ relayNodes d) :
    i ∈ L.layers ⟨L.layerIndex i, L.layerIndex_lt hi⟩ := by
  have hex := L.exists_mem_layers hi
  have hval : (⟨L.layerIndex i, L.layerIndex_lt hi⟩ : Fin L.numLayers) = Classical.choose hex := by
    ext; simp [Layering.layerIndex_def, hex]
  exact hval ▸ Classical.choose_spec hex
/-- If `i ∈ L.layers l`, then `L.layerIndex i = l.val`. -/
theorem Layering.layerIndex_eq_of_mem {l : Fin L.numLayers} {i : Fin d} (hi : i ∈ L.layers l) :
    L.layerIndex i = l.val := by
  have hrel : i ∈ relayNodes d := L.subset_relay l hi
  by_contra hne
  exact Finset.disjoint_left.mp
    (L.pairwiseDisjoint ⟨L.layerIndex i, L.layerIndex_lt hrel⟩ l (fun h ↦ hne (congrArg Fin.val h)))
    (L.mem_layers_layerIndex hrel) hi
/-- Characterization of membership in `L.layers l` via `L.layerIndex`. -/
theorem Layering.mem_layers_iff {l : Fin L.numLayers} {i : Fin d} :
    i ∈ L.layers l ↔ i ∈ relayNodes d ∧ L.layerIndex i = l.val :=
  ⟨fun hi ↦ ⟨L.subset_relay l hi, L.layerIndex_eq_of_mem hi⟩, fun ⟨hrel, heq⟩ ↦
    (show (⟨L.layerIndex i, L.layerIndex_lt hrel⟩ : Fin L.numLayers) = l from Fin.ext heq) ▸
      L.mem_layers_layerIndex hrel⟩

/-- Integer-indexed layer subset $L_l$, equal to `∅` outside `0 ≤ l < L.numLayers`. -/
def Layering.layerSet (l : ℤ) : Finset (Fin d) :=
  if h : 0 ≤ l ∧ l.toNat < L.numLayers then L.layers ⟨l.toNat, h.2⟩ else ∅
/-- Definitional unfolding of `Layering.layerSet`. -/
lemma Layering.layerSet_def (l : ℤ) : L.layerSet l =
    if h : 0 ≤ l ∧ l.toNat < L.numLayers then L.layers ⟨l.toNat, h.2⟩ else ∅ := by rfl
/-- Membership characterization for `L.layerSet l` across all $l \in \mathbb{Z}$. -/
@[simp] theorem Layering.mem_layerSet_iff {l : ℤ} {i : Fin d} :
    i ∈ L.layerSet l ↔ i ∈ relayNodes d ∧ (L.layerIndex i : ℤ) = l := by
  rw [Layering.layerSet_def]; split_ifs with h
  · rw [L.mem_layers_iff]; refine and_congr_right fun _ ↦ ?_; dsimp only; omega
  · simp only [Finset.notMem_empty, false_iff, not_and]
    intro hrel _; exact h ⟨by omega, by have := L.layerIndex_lt hrel; omega⟩
/-- Evaluating `L.layerSet` at `(l.val : ℤ)` recovers `L.layers l`. -/
@[simp] theorem Layering.layerSet_coe (l : Fin L.numLayers) :
    L.layerSet (l.val : ℤ) = L.layers l := by simp [Layering.layerSet_def, l.isLt]
/-- Every `L.layerSet l` is contained in `relayNodes d`. -/
theorem Layering.layerSet_subset_relay (l : ℤ) : L.layerSet l ⊆ relayNodes d :=
  fun _ hi ↦ (L.mem_layerSet_iff.mp hi).1
/-- For `l < 0`, `L.layerSet l = ∅`. -/
@[simp] theorem Layering.layerSet_of_neg {l : ℤ} (hl : l < 0) : L.layerSet l = ∅ := by
  ext i; simp only [L.mem_layerSet_iff, Finset.notMem_empty, iff_false, not_and]; intro _; omega
/-- For `(L.numLayers : ℤ) ≤ l`, `L.layerSet l = ∅`. -/
@[simp] theorem Layering.layerSet_of_ge {l : ℤ} (hl : (L.numLayers : ℤ) ≤ l) :
    L.layerSet l = ∅ := by
  ext i; simp only [L.mem_layerSet_iff, Finset.notMem_empty, iff_false, not_and]
  intro hrel; have := L.layerIndex_lt hrel; omega

/-- Active subset $A_l(S) = S \cap L_l$ of `S` at layer `l : ℤ`. -/
def Layering.activeSet (S : Finset (Fin d)) (l : ℤ) : Finset (Fin d) := S ∩ L.layerSet l
/-- Definitional unfolding of `Layering.activeSet`. -/
lemma Layering.activeSet_def (S : Finset (Fin d)) (l : ℤ) :
    L.activeSet S l = S ∩ L.layerSet l := by rfl
/-- Membership characterization for `L.activeSet S l`. -/
@[simp] theorem Layering.mem_activeSet_iff {S : Finset (Fin d)} {l : ℤ} {i : Fin d} :
    i ∈ L.activeSet S l ↔ i ∈ S ∧ i ∈ relayNodes d ∧ (L.layerIndex i : ℤ) = l := by
  rw [L.activeSet_def, Finset.mem_inter, L.mem_layerSet_iff]
/-- `L.activeSet S l` is contained in `L.layerSet l`. -/
theorem Layering.activeSet_subset_layerSet (S : Finset (Fin d)) (l : ℤ) :
    L.activeSet S l ⊆ L.layerSet l := by rw [L.activeSet_def]; exact Finset.inter_subset_right
/-- `L.activeSet S l` is contained in `S`. -/
theorem Layering.activeSet_subset_self (S : Finset (Fin d)) (l : ℤ) : L.activeSet S l ⊆ S := by
  rw [L.activeSet_def]; exact Finset.inter_subset_left
/-- `L.activeSet S l` is contained in `relayNodes d`. -/
theorem Layering.activeSet_subset_relay (S : Finset (Fin d)) (l : ℤ) :
    L.activeSet S l ⊆ relayNodes d :=
  (L.activeSet_subset_layerSet S l).trans (L.layerSet_subset_relay l)
/-- Active subset of the empty set is empty. -/
@[simp] theorem Layering.activeSet_empty (l : ℤ) : L.activeSet ∅ l = ∅ := by simp [L.activeSet_def]
/-- Active subset of `relayNodes d` at layer `l` equals `L.layerSet l`. -/
@[simp] theorem Layering.activeSet_relayNodes (l : ℤ) :
    L.activeSet (relayNodes d) l = L.layerSet l := by
  rw [L.activeSet_def]; exact Finset.inter_eq_right.mpr (L.layerSet_subset_relay l)
/-- For `l < 0`, `L.activeSet S l = ∅`. -/
@[simp] theorem Layering.activeSet_of_neg (S : Finset (Fin d)) {l : ℤ} (hl : l < 0) :
    L.activeSet S l = ∅ := by simp [L.activeSet_def, L.layerSet_of_neg hl]
/-- For `(L.numLayers : ℤ) ≤ l`, `L.activeSet S l = ∅`. -/
@[simp] theorem Layering.activeSet_of_ge (S : Finset (Fin d)) {l : ℤ}
    (hl : (L.numLayers : ℤ) ≤ l) : L.activeSet S l = ∅ := by
  simp [L.activeSet_def, L.layerSet_of_ge hl]
/-- `Layering.activeSet` distributes over finite-set union. -/
theorem Layering.activeSet_union (S T : Finset (Fin d)) (l : ℤ) :
    L.activeSet (S ∪ T) l = L.activeSet S l ∪ L.activeSet T l := by
  simp only [L.activeSet_def]; exact Finset.union_inter_distrib_right S T (L.layerSet l)
/-- `Layering.activeSet` distributes over finite-set difference. -/
theorem Layering.activeSet_sdiff (S T : Finset (Fin d)) (l : ℤ) :
    L.activeSet (S \ T) l = L.activeSet S l \ L.activeSet T l := by
  ext i; simp only [L.activeSet_def, Finset.mem_inter, Finset.mem_sdiff]; tauto

/-- Prefix union $\bigcup_{q=0}^l L_q$ of layers up to index `l : ℤ`. -/
def Layering.prefixLayers (l : ℤ) : Finset (Fin d) := (Finset.Icc (0 : ℤ) l).biUnion L.layerSet
/-- Definitional unfolding of `Layering.prefixLayers`. -/
lemma Layering.prefixLayers_def (l : ℤ) :
    L.prefixLayers l = (Finset.Icc (0 : ℤ) l).biUnion L.layerSet := by rfl
/-- Membership characterization for `L.prefixLayers l`. -/
@[simp] theorem Layering.mem_prefixLayers_iff {l : ℤ} {i : Fin d} :
    i ∈ L.prefixLayers l ↔ i ∈ relayNodes d ∧ (L.layerIndex i : ℤ) ≤ l := by
  rw [L.prefixLayers_def, Finset.mem_biUnion]
  refine ⟨fun ⟨q, hq, hiq⟩ ↦ ?_, fun ⟨hrel, hle⟩ ↦ ?_⟩
  · obtain ⟨hrel, heq⟩ := L.mem_layerSet_iff.mp hiq
    exact ⟨hrel, heq ▸ (Finset.mem_Icc.mp hq).2⟩
  · exact ⟨(L.layerIndex i : ℤ), Finset.mem_Icc.mpr ⟨Nat.cast_nonneg _, hle⟩,
      L.mem_layerSet_iff.mpr ⟨hrel, rfl⟩⟩
/-- For `l < 0`, `L.prefixLayers l = ∅`. -/
@[simp] theorem Layering.prefixLayers_of_neg {l : ℤ} (hl : l < 0) : L.prefixLayers l = ∅ := by
  ext i; simp only [L.mem_prefixLayers_iff, Finset.notMem_empty, iff_false, not_and]; intro _; omega
/-- Whenever `(L.numLayers : ℤ) - 1 ≤ l`, `L.prefixLayers l = relayNodes d`. -/
theorem Layering.prefixLayers_of_ge_numLayers_sub_one {l : ℤ} (hl : (L.numLayers : ℤ) - 1 ≤ l) :
    L.prefixLayers l = relayNodes d := by
  ext i; simp only [L.mem_prefixLayers_iff]
  exact ⟨fun h ↦ h.1, fun hrel ↦ ⟨hrel, by have := L.layerIndex_lt hrel; omega⟩⟩
/-- Monotonicity of `L.prefixLayers` in the integer layer index. -/
theorem Layering.prefixLayers_mono {k l : ℤ} (hkl : k ≤ l) :
    L.prefixLayers k ⊆ L.prefixLayers l := fun _ hi ↦ by
  rw [L.mem_prefixLayers_iff] at hi ⊢; exact ⟨hi.1, hi.2.trans hkl⟩
/-- Every `L.activeSet S l` is contained in `L.prefixLayers l`. -/
theorem Layering.activeSet_subset_prefixLayers (S : Finset (Fin d)) (l : ℤ) :
    L.activeSet S l ⊆ L.prefixLayers l := fun _ hi ↦ by
  obtain ⟨_, hrel, heq⟩ := L.mem_activeSet_iff.mp hi
  exact L.mem_prefixLayers_iff.mpr ⟨hrel, heq.le⟩

/-- Conditioning subset $\tilde{A}_l(S) = (\bigcup_{q=0}^l L_q) \setminus A_l(S)$ at `l : ℤ`. -/
def Layering.condSet (S : Finset (Fin d)) (l : ℤ) : Finset (Fin d) :=
  L.prefixLayers l \ L.activeSet S l
/-- Definitional unfolding of `Layering.condSet`. -/
lemma Layering.condSet_def (S : Finset (Fin d)) (l : ℤ) :
    L.condSet S l = L.prefixLayers l \ L.activeSet S l := by rfl
/-- Membership characterization for `L.condSet S l`. -/
@[simp] theorem Layering.mem_condSet_iff {S : Finset (Fin d)} {l : ℤ} {i : Fin d} :
    i ∈ L.condSet S l ↔
      i ∈ relayNodes d ∧ (L.layerIndex i : ℤ) ≤ l ∧ ¬(i ∈ S ∧ (L.layerIndex i : ℤ) = l) := by
  simp only [L.condSet_def, L.mem_prefixLayers_iff, L.mem_activeSet_iff, Finset.mem_sdiff]; tauto
/-- `L.activeSet S l` and `L.condSet S l` are disjoint. -/
theorem Layering.disjoint_activeSet_condSet (S : Finset (Fin d)) (l : ℤ) :
    Disjoint (L.activeSet S l) (L.condSet S l) := by rw [L.condSet_def]; exact Finset.disjoint_sdiff
/-- Partition identity `L.activeSet S l ∪ L.condSet S l = L.prefixLayers l`. -/
theorem Layering.activeSet_union_condSet (S : Finset (Fin d)) (l : ℤ) :
    L.activeSet S l ∪ L.condSet S l = L.prefixLayers l := by
  rw [L.condSet_def]; exact Finset.union_sdiff_of_subset (L.activeSet_subset_prefixLayers S l)
/-- Each `L.layerSet l` equals the prefix increment `L.prefixLayers l \ L.prefixLayers (l - 1)`. -/
theorem Layering.layerSet_eq_prefixLayers_sdiff (l : ℤ) :
    L.layerSet l = L.prefixLayers l \ L.prefixLayers (l - 1) := by
  ext i; simp only [L.mem_layerSet_iff, Finset.mem_sdiff, L.mem_prefixLayers_iff]
  exact ⟨fun ⟨hrel, heq⟩ ↦ ⟨⟨hrel, heq.le⟩, fun ⟨_, hle⟩ ↦ by omega⟩,
    fun ⟨⟨hrel, hle⟩, hnot⟩ ↦ ⟨hrel, by by_contra hne; exact hnot ⟨hrel, by omega⟩⟩⟩
/-- Conditioning subset at `S = relayNodes d` equals the strict prefix `L.prefixLayers (l - 1)`. -/
theorem Layering.condSet_relayNodes (l : ℤ) :
    L.condSet (relayNodes d) l = L.prefixLayers (l - 1) := by
  ext i; simp only [L.mem_condSet_iff, L.mem_prefixLayers_iff]
  exact ⟨fun ⟨hrel, hle, hnot⟩ ↦ ⟨hrel, by by_contra hgt; exact hnot ⟨hrel, by omega⟩⟩,
    fun ⟨hrel, hle⟩ ↦ ⟨hrel, by omega, fun ⟨_, heq⟩ ↦ by omega⟩⟩
end LayeringSets

/-! ### The layer-shift operator and set-level shift identities -/

section ShiftOperator
variable {d : ℕ} (L : Layering d)
/-- Shifted layer count: `L.numLayers` if the top layer is disjoint from `U`, else `+ 1`. -/
def shiftNumLayers (U : Finset (Fin d)) : ℕ :=
  if Disjoint (L.layers ⟨L.numLayers - 1, Nat.sub_lt L.numLayers_pos zero_lt_one⟩) U
    then L.numLayers else L.numLayers + 1
/-- Definitional unfolding of `shiftNumLayers`. -/
lemma shiftNumLayers_def (U : Finset (Fin d)) : shiftNumLayers L U =
    if Disjoint (L.layers ⟨L.numLayers - 1, Nat.sub_lt L.numLayers_pos zero_lt_one⟩) U
      then L.numLayers else L.numLayers + 1 := by rfl

/-- Layer-shift operator advancing relays in `U` by one layer and fixing relays outside `U`. -/
def shiftLayering (U : Finset (Fin d)) : Layering d where
  numLayers := shiftNumLayers L U
  numLayers_pos := by
    rw [shiftNumLayers_def]; split_ifs <;> [exact L.numLayers_pos; exact Nat.succ_pos _]
  layers := fun l ↦ (L.layerSet l.val \ U) ∪ (L.layerSet (l.val - 1) ∩ U)
  subset_relay := fun _ ↦ Finset.union_subset
    (Finset.sdiff_subset.trans (L.layerSet_subset_relay _))
    (Finset.inter_subset_left.trans (L.layerSet_subset_relay _))
  pairwiseDisjoint := fun l q hne ↦ by
    rw [Finset.disjoint_left]; intro i hil hiq
    by_cases hiU : i ∈ U <;>
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, L.mem_layerSet_iff, hiU,
        not_true_eq_false, not_false_eq_true, and_false, and_true, false_or, or_false] at hil hiq
    · exact hne (Fin.ext (by omega))
    · exact hne (Fin.ext (by omega))
  biUnion_eq := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_inter, L.mem_layerSet_iff]
    refine ⟨by rintro ⟨_, ⟨⟨hrel, _⟩, _⟩ | ⟨⟨hrel, _⟩, _⟩⟩ <;> exact hrel, fun hrel ↦ ?_⟩
    have hlt := L.layerIndex_lt hrel
    by_cases hiU : i ∈ U
    · by_cases htop : L.layerIndex i = L.numLayers - 1
      · have hnotdisj :
            ¬Disjoint (L.layers ⟨L.numLayers - 1, Nat.sub_lt L.numLayers_pos zero_lt_one⟩) U :=
          Finset.not_disjoint_iff.mpr ⟨i, L.mem_layers_iff.mpr ⟨hrel, htop⟩, hiU⟩
        have hnum : shiftNumLayers L U = L.numLayers + 1 := by simp [shiftNumLayers_def, hnotdisj]
        exact ⟨⟨L.numLayers, by rw [hnum]; omega⟩, Or.inr ⟨⟨hrel, by dsimp only; omega⟩, hiU⟩⟩
      · refine ⟨⟨L.layerIndex i + 1, by rw [shiftNumLayers_def]; split_ifs <;> omega⟩,
          Or.inr ⟨⟨hrel, by dsimp only; omega⟩, hiU⟩⟩
    · refine ⟨⟨L.layerIndex i, by rw [shiftNumLayers_def]; split_ifs <;> omega⟩,
        Or.inl ⟨⟨hrel, rfl⟩, hiU⟩⟩
  last_nonempty := by
    dsimp only [shiftNumLayers]; split_ifs with hdisj
    · obtain ⟨i, hi⟩ := L.last_nonempty
      obtain ⟨hrel, heq⟩ := L.mem_layers_iff.mp hi
      exact ⟨i, Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨L.mem_layerSet_iff.mpr ⟨hrel, by dsimp only at heq ⊢; omega⟩,
          Finset.disjoint_left.mp hdisj hi⟩)⟩
    · obtain ⟨i, hiL, hiU⟩ := Finset.not_disjoint_iff.mp hdisj
      obtain ⟨hrel, heq⟩ := L.mem_layers_iff.mp hiL
      have := L.numLayers_pos
      exact ⟨i, Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨L.mem_layerSet_iff.mpr ⟨hrel, by dsimp only at heq ⊢; omega⟩, hiU⟩)⟩

/-- Number of layers of `shiftLayering L U`. -/
@[simp] theorem numLayers_shiftLayering (U : Finset (Fin d)) :
    (shiftLayering L U).numLayers = shiftNumLayers L U := by rfl
/-- Shifted layer-count bounds `L.numLayers ≤ (shiftLayering L U).numLayers ≤ L.numLayers + 1`. -/
theorem numLayers_shiftLayering_bounds (U : Finset (Fin d)) :
    L.numLayers ≤ (shiftLayering L U).numLayers ∧
      (shiftLayering L U).numLayers ≤ L.numLayers + 1 := by
  rw [numLayers_shiftLayering, shiftNumLayers_def]; split_ifs <;> omega
/-- Exact formula for `(shiftLayering L U).layerIndex` on `relayNodes d`. -/
theorem layerIndex_shiftLayering (U : Finset (Fin d)) {i : Fin d} (hi : i ∈ relayNodes d) :
    (shiftLayering L U).layerIndex i = if i ∈ U then L.layerIndex i + 1 else L.layerIndex i := by
  have hlt := L.layerIndex_lt hi
  split_ifs with hiU
  · have hlt' : L.layerIndex i + 1 < (shiftLayering L U).numLayers := by
      rw [numLayers_shiftLayering, shiftNumLayers_def]; split_ifs with hdisj
      · by_contra hge
        exact Finset.disjoint_left.mp hdisj
          (L.mem_layers_iff.mpr ⟨hi, show L.layerIndex i = L.numLayers - 1 by omega⟩) hiU
      · omega
    exact (shiftLayering L U).layerIndex_eq_of_mem (l := ⟨L.layerIndex i + 1, hlt'⟩)
      (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨L.mem_layerSet_iff.mpr ⟨hi, by dsimp only; omega⟩, hiU⟩))
  · have hlt' : L.layerIndex i < (shiftLayering L U).numLayers :=
      lt_of_lt_of_le hlt (numLayers_shiftLayering_bounds L U).1
    exact (shiftLayering L U).layerIndex_eq_of_mem (l := ⟨L.layerIndex i, hlt'⟩)
      (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨L.mem_layerSet_iff.mpr ⟨hi, rfl⟩, hiU⟩))
/-- Set-level formula `(shiftLayering L U).layerSet l = (L.layerSet l \ U) ∪ (L.layerSet (l-1) ∩ U)`
for all `l : ℤ`. -/
theorem layerSet_shiftLayering (U : Finset (Fin d)) (l : ℤ) :
    (shiftLayering L U).layerSet l = (L.layerSet l \ U) ∪ (L.layerSet (l - 1) ∩ U) := by
  ext i
  simp only [(shiftLayering L U).mem_layerSet_iff, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_inter, L.mem_layerSet_iff]
  refine ⟨fun ⟨hrel, heq⟩ ↦ ?_, ?_⟩
  · rw [layerIndex_shiftLayering L U hrel] at heq; split_ifs at heq with hiU
    · exact Or.inr ⟨⟨hrel, by omega⟩, hiU⟩
    · exact Or.inl ⟨⟨hrel, heq⟩, hiU⟩
  · rintro (⟨⟨hrel, heq⟩, hiU⟩ | ⟨⟨hrel, heq⟩, hiU⟩)
    · exact ⟨hrel, by rw [layerIndex_shiftLayering L U hrel,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hiU h)]; exact heq⟩
    · exact ⟨hrel, by rw [layerIndex_shiftLayering L U hrel,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hiU)]; omega⟩

/-- When `Disjoint S U`, shifting `L` by `U` preserves `activeSet S l` for all `l : ℤ`. -/
theorem activeSet_shift_eq_of_disjoint {S U : Finset (Fin d)} (hdisj : Disjoint S U) (l : ℤ) :
    (shiftLayering L U).activeSet S l = L.activeSet S l := by
  ext i
  simp only [Layering.activeSet_def, layerSet_shiftLayering, Finset.mem_inter, Finset.mem_union,
    Finset.mem_sdiff]
  have : i ∈ S → i ∉ U := fun hiS ↦ Finset.disjoint_left.mp hdisj hiS
  tauto
/-- Disjoint active-set difference identity: when `Disjoint S U`,
`L.activeSet S l \ L.activeSet U l = (shiftLayering L U).activeSet S l`. -/
theorem activeSet_sdiff_eq_shift_of_disjoint {S U : Finset (Fin d)} (hdisj : Disjoint S U)
    (l : ℤ) : L.activeSet S l \ L.activeSet U l = (shiftLayering L U).activeSet S l := by
  rw [activeSet_shift_eq_of_disjoint L hdisj l, Finset.sdiff_eq_self_iff_disjoint]
  exact hdisj.mono (L.activeSet_subset_self S l) (L.activeSet_subset_self U l)
/-- Remaining-subset invariance:
`(shiftLayering L U).activeSet (S \ U) l = L.activeSet (S \ U) l`. -/
theorem activeSet_shift_sdiff (S U : Finset (Fin d)) (l : ℤ) :
    (shiftLayering L U).activeSet (S \ U) l = L.activeSet (S \ U) l :=
  activeSet_shift_eq_of_disjoint L Finset.sdiff_disjoint l
/-- Shifted-intersection identity
`L.activeSet (S ∩ U) (l - 1) = (shiftLayering L U).activeSet (S ∩ U) l`. -/
theorem activeSet_pred_inter_eq_shift (S U : Finset (Fin d)) (l : ℤ) :
    L.activeSet (S ∩ U) (l - 1) = (shiftLayering L U).activeSet (S ∩ U) l := by
  ext i; simp only [Layering.activeSet_def, layerSet_shiftLayering, Finset.mem_inter,
    Finset.mem_union, Finset.mem_sdiff]; tauto
/-- Prefix-shift identity:
`L.prefixLayers k \ L.activeSet U k = (shiftLayering L U).prefixLayers k`. -/
theorem prefixLayers_shift (U : Finset (Fin d)) (k : ℤ) :
    L.prefixLayers k \ L.activeSet U k = (shiftLayering L U).prefixLayers k := by
  ext i
  simp only [Finset.mem_sdiff, L.mem_prefixLayers_iff, L.mem_activeSet_iff,
    (shiftLayering L U).mem_prefixLayers_iff]
  refine ⟨fun ⟨⟨hrel, hle⟩, hnot⟩ ↦ ⟨hrel, ?_⟩, fun ⟨hrel, hle⟩ ↦ ?_⟩
  · rw [layerIndex_shiftLayering L U hrel]; split_ifs with hiU
    · have : (L.layerIndex i : ℤ) ≠ k := fun heq ↦ hnot ⟨hiU, hrel, heq⟩; omega
    · exact hle
  · rw [layerIndex_shiftLayering L U hrel] at hle; split_ifs at hle with hiU
    · exact ⟨⟨hrel, by omega⟩, fun ⟨_, _, heq⟩ ↦ by omega⟩
    · exact ⟨⟨hrel, hle⟩, fun ⟨hU, _⟩ ↦ hiU hU⟩
end ShiftOperator

/-! ### Layerwise conditional entropy and compression rate regions -/

section RateRegions
variable {d : ℕ} {X Y Yhat : Fin d → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]

section EntropyAndBounds
variable (hd : 3 ≤ d)
  (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
/-- Layerwise conditional entropy functional $h[B_l \mid \tilde{B}_l]$ in bits. -/
def layerCondEntropy (B Btilde : ℤ → Finset (Fin d)) (l : ℤ) : ℝ :=
  stageCondEntropy hd P B Btilde l
/-- Bridge identifying `layerCondEntropy` with `InformationTheory.stageCondEntropy`. -/
theorem layerCondEntropy_eq_stageCondEntropy (B Btilde : ℤ → Finset (Fin d)) (l : ℤ) :
    layerCondEntropy hd P B Btilde l = stageCondEntropy hd P B Btilde l := by rfl
/-- Explicit unfolding of `layerCondEntropy` in terms of `condEntropyRVBits`. -/
theorem layerCondEntropy_def (B Btilde : ℤ → Finset (Fin d)) (l : ℤ) :
    layerCondEntropy hd P B Btilde l =
      condEntropyRVBits P (fun ω ↦ (xSubRV (B l) ω, yhatSubRV (B (l - 1)) ω))
        (fun ω ↦ (xSubRV (Btilde l) ω, yhatSubRV (Btilde (l - 1)) ω, yDestRV hd ω)) :=
  stageCondEntropy_def hd P B Btilde l
/-- Nonnegativity of `layerCondEntropy`. -/
theorem layerCondEntropy_nonneg (B Btilde : ℤ → Finset (Fin d)) (l : ℤ) :
    0 ≤ layerCondEntropy hd P B Btilde l := stageCondEntropy_nonneg hd P B Btilde l
/-- Composite compression-rate upper bound at `S`. -/
def compositeRateBound (S : Finset (Fin d)) : ℝ :=
  sumNodeJointEntropyBits P S -
    condEntropyRVBits P (xySubRV S) (fun ω ↦ (xySubRV (relayNodes d \ S) ω, yDestRV hd ω))
/-- Definitional unfolding of `compositeRateBound`. -/
lemma compositeRateBound_def (S : Finset (Fin d)) :
    compositeRateBound hd P S = sumNodeJointEntropyBits P S -
      condEntropyRVBits P (xySubRV S)
        (fun ω ↦ (xySubRV (relayNodes d \ S) ω, yDestRV hd ω)) := by rfl
/-- Composite compression-rate region $\hat{\mathcal{R}}_d$ over nonempty `S ⊆ relayNodes d`. -/
def compositeRateRegion : Set (relayNodes d → ℝ) :=
  {Rhat | ∀ S : Finset (Fin d), S ⊆ relayNodes d → S.Nonempty →
    rateSum Rhat S < compositeRateBound hd P S}
/-- Definitional unfolding of `compositeRateRegion`. -/
lemma compositeRateRegion_def : compositeRateRegion hd P =
    {Rhat | ∀ S : Finset (Fin d), S ⊆ relayNodes d → S.Nonempty →
      rateSum Rhat S < compositeRateBound hd P S} := by rfl
end EntropyAndBounds

section LayerRateDefs
variable (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
  (L : Layering d)
/-- Layering compression-rate upper bound at `S`. -/
def layerRateBound (S : Finset (Fin d)) : ℝ :=
  sumNodeJointEntropyBits P S -
    ∑ l ∈ Finset.Icc (0 : ℤ) (L.numLayers : ℤ),
      layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) l
/-- Definitional unfolding of `layerRateBound`. -/
lemma layerRateBound_def (S : Finset (Fin d)) :
    layerRateBound P L S = sumNodeJointEntropyBits P S -
      ∑ l ∈ Finset.Icc (0 : ℤ) (L.numLayers : ℤ),
        layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) l := by rfl
/-- Open compression-rate region $\hat{\mathcal{R}}(\mathbf{L}_d)$ over nonempty `S ⊆ relayNodes d`.
-/
def layerRateRegion : Set (relayNodes d → ℝ) :=
  {Rhat | ∀ S : Finset (Fin d), S ⊆ relayNodes d → S.Nonempty →
    rateSum Rhat S < layerRateBound P L S}
/-- Definitional unfolding of `layerRateRegion`. -/
lemma layerRateRegion_def : layerRateRegion P L =
    {Rhat | ∀ S : Finset (Fin d), S ⊆ relayNodes d → S.Nonempty →
      rateSum Rhat S < layerRateBound P L S} := by rfl
end LayerRateDefs

section RateRegionMemIff
variable {hd : 3 ≤ d}
  {P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1))}
  {L : Layering d} {Rhat : relayNodes d → ℝ}
/-- Membership characterization for `layerRateRegion P L`. -/
@[simp, grind =] theorem mem_layerRateRegion_iff :
    Rhat ∈ layerRateRegion P L ↔
      ∀ S : Finset (Fin d), S ⊆ relayNodes d → S.Nonempty →
        rateSum Rhat S < layerRateBound P L S := by rfl
/-- Membership characterization for `compositeRateRegion hd P`. -/
@[simp, grind =] theorem mem_compositeRateRegion_iff :
    Rhat ∈ compositeRateRegion hd P ↔
      ∀ S : Finset (Fin d), S ⊆ relayNodes d → S.Nonempty →
        rateSum Rhat S < compositeRateBound hd P S := by rfl
end RateRegionMemIff
end RateRegions

/-! ### Violating sets, valid subsets, shifted layering sequences, and `liminf` -/

section ViolatingAndSequences
variable {d : ℕ} {X Y Yhat : Fin d → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]

section ViolatingAndValidDefs
variable (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
  (L : Layering d) (Rhat : relayNodes d → ℝ)
/-- Nonempty relay subset `S ⊆ relayNodes d` satisfying `layerRateBound P L S ≤ rateSum Rhat S`. -/
def IsViolatingSet (S : Finset (Fin d)) : Prop :=
  S ⊆ relayNodes d ∧ S.Nonempty ∧ layerRateBound P L S ≤ rateSum Rhat S
/-- Definitional unfolding of `IsViolatingSet`. -/
lemma isViolatingSet_def (S : Finset (Fin d)) : IsViolatingSet P L Rhat S =
    (S ⊆ relayNodes d ∧ S.Nonempty ∧ layerRateBound P L S ≤ rateSum Rhat S) := by rfl
/-- Inclusion-maximal violating relay subset `U` for `L` and `Rhat`. -/
def IsMaximalViolatingSet (U : Finset (Fin d)) : Prop :=
  IsViolatingSet P L Rhat U ∧ ∀ T : Finset (Fin d), U ⊂ T → ¬IsViolatingSet P L Rhat T
/-- Definitional unfolding of `IsMaximalViolatingSet`. -/
lemma isMaximalViolatingSet_def (U : Finset (Fin d)) : IsMaximalViolatingSet P L Rhat U =
    (IsViolatingSet P L Rhat U ∧
      ∀ T : Finset (Fin d), U ⊂ T → ¬IsViolatingSet P L Rhat T) := by rfl

private lemma exists_max_card_violatingSet (h : ∃ S, IsViolatingSet P L Rhat S) :
    ∃ U, IsViolatingSet P L Rhat U ∧ ∀ S, IsViolatingSet P L Rhat S → S.card ≤ U.card := by
  classical
  let V := (relayNodes d).powerset.filter (IsViolatingSet P L Rhat)
  obtain ⟨S, hS⟩ := h
  obtain ⟨U, hUmem, hUmax⟩ := Finset.exists_max_image V Finset.card
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS.1, hS⟩⟩
  exact ⟨U, (Finset.mem_filter.mp hUmem).2,
    fun T hT ↦ hUmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT.1, hT⟩)⟩

/-- Maximum-cardinality violating relay subset for `L` and `Rhat`, or `∅` if none exists. -/
def maxViolatingSet : Finset (Fin d) := by
  classical
  exact if h : ∃ S, IsViolatingSet P L Rhat S then
    Classical.choose (exists_max_card_violatingSet P L Rhat h)
  else ∅
/-- Relay subset `Z ⊆ relayNodes d` whose nonempty subsets satisfy `rateSum < layerRateBound`. -/
def IsValidSubset (Z : Finset (Fin d)) : Prop :=
  Z ⊆ relayNodes d ∧
    ∀ S : Finset (Fin d), S ⊆ Z → S.Nonempty → rateSum Rhat S < layerRateBound P L S
/-- Definitional unfolding of `IsValidSubset`. -/
lemma isValidSubset_def (Z : Finset (Fin d)) : IsValidSubset P L Rhat Z =
    (Z ⊆ relayNodes d ∧
      ∀ S : Finset (Fin d), S ⊆ Z → S.Nonempty → rateSum Rhat S < layerRateBound P L S) := by rfl
end ViolatingAndValidDefs

section ViolatingAndValidIff
variable {P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1))}
  {L : Layering d} {Rhat : relayNodes d → ℝ}
/-- Characterization of `IsViolatingSet P L Rhat S`. -/
@[simp] theorem isViolatingSet_iff {S : Finset (Fin d)} :
    IsViolatingSet P L Rhat S ↔
      S ⊆ relayNodes d ∧ S.Nonempty ∧ layerRateBound P L S ≤ rateSum Rhat S := by rfl
/-- Characterization of `IsMaximalViolatingSet P L Rhat U`. -/
@[simp] theorem isMaximalViolatingSet_iff {U : Finset (Fin d)} :
    IsMaximalViolatingSet P L Rhat U ↔
      IsViolatingSet P L Rhat U ∧
        ∀ T : Finset (Fin d), U ⊂ T → ¬IsViolatingSet P L Rhat T := by rfl
/-- Characterization of `IsValidSubset P L Rhat Z`. -/
@[simp] theorem isValidSubset_iff {Z : Finset (Fin d)} :
    IsValidSubset P L Rhat Z ↔
      Z ⊆ relayNodes d ∧
        ∀ S : Finset (Fin d), S ⊆ Z → S.Nonempty → rateSum Rhat S < layerRateBound P L S := by rfl
end ViolatingAndValidIff

section ViolatingAndValidProps
variable (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
  (L : Layering d) (Rhat : relayNodes d → ℝ)
/-- Non-membership in `layerRateRegion P L` is equivalent to the existence of a violating set. -/
theorem not_mem_layerRateRegion_iff_exists_isViolatingSet :
    Rhat ∉ layerRateRegion P L ↔ ∃ S : Finset (Fin d), IsViolatingSet P L Rhat S := by
  simp only [mem_layerRateRegion_iff, isViolatingSet_iff]; push Not; rfl
/-- `maxViolatingSet P L Rhat` is always contained in `relayNodes d`. -/
theorem maxViolatingSet_subset_relay : maxViolatingSet P L Rhat ⊆ relayNodes d := by
  classical dsimp only [maxViolatingSet]; split_ifs with h
  · exact (Classical.choose_spec (exists_max_card_violatingSet P L Rhat h)).1.1
  · exact Finset.empty_subset _
/-- When `Rhat ∈ layerRateRegion P L`, `maxViolatingSet P L Rhat = ∅`. -/
theorem maxViolatingSet_eq_empty_of_mem (h : Rhat ∈ layerRateRegion P L) :
    maxViolatingSet P L Rhat = ∅ := by
  have hnot : ¬∃ S, IsViolatingSet P L Rhat S :=
    fun hex ↦ (not_mem_layerRateRegion_iff_exists_isViolatingSet P L Rhat).mpr hex h
  simp only [maxViolatingSet, hnot, ↓reduceDIte]
/-- Every violating subset has cardinality at most `(maxViolatingSet P L Rhat).card`. -/
theorem card_le_card_maxViolatingSet {S : Finset (Fin d)} (hS : IsViolatingSet P L Rhat S) :
    S.card ≤ (maxViolatingSet P L Rhat).card := by
  have hex : ∃ T, IsViolatingSet P L Rhat T := ⟨S, hS⟩
  simp only [maxViolatingSet, hex, ↓reduceDIte]
  exact (Classical.choose_spec (exists_max_card_violatingSet P L Rhat hex)).2 S hS
/-- When `Rhat ∉ layerRateRegion P L`, `maxViolatingSet P L Rhat` is inclusion-maximal violating. -/
theorem isMaximalViolatingSet_maxViolatingSet (h : Rhat ∉ layerRateRegion P L) :
    IsMaximalViolatingSet P L Rhat (maxViolatingSet P L Rhat) := by
  have hex : ∃ S, IsViolatingSet P L Rhat S :=
    (not_mem_layerRateRegion_iff_exists_isViolatingSet P L Rhat).mp h
  have hviol : IsViolatingSet P L Rhat (maxViolatingSet P L Rhat) := by
    simp only [maxViolatingSet, hex, ↓reduceDIte]
    exact (Classical.choose_spec (exists_max_card_violatingSet P L Rhat hex)).1
  exact ⟨hviol, fun _ hsub hT ↦
    Nat.not_lt.mpr (card_le_card_maxViolatingSet P L Rhat hT) (Finset.card_lt_card hsub)⟩
/-- The empty subset is valid for every layering and compression-rate vector. -/
theorem isValidSubset_empty : IsValidSubset P L Rhat ∅ :=
  ⟨Finset.empty_subset _, fun _ hS hne ↦
    False.elim (Finset.not_nonempty_empty (Finset.subset_empty.mp hS ▸ hne))⟩
/-- If `relayNodes d` is a valid subset for `L` and `Rhat`, then `Rhat ∈ layerRateRegion P L`. -/
theorem mem_layerRateRegion_of_isValidSubset_relayNodes
    (h : IsValidSubset P L Rhat (relayNodes d)) : Rhat ∈ layerRateRegion P L :=
  mem_layerRateRegion_iff.mpr h.2
end ViolatingAndValidProps

section IterativeSequences
variable (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
  (Rhat : relayNodes d → ℝ) (L₀ : Layering d)
/-- Iterative sequence of shifted layerings starting at `L₀`. -/
def shiftLayeringSeq : ℕ → Layering d
  | 0 => L₀
  | n + 1 => shiftLayering (shiftLayeringSeq n) (maxViolatingSet P (shiftLayeringSeq n) Rhat)
/-- Initial term of `shiftLayeringSeq`. -/
@[simp] theorem shiftLayeringSeq_zero : shiftLayeringSeq P Rhat L₀ 0 = L₀ := by rfl
/-- Step recurrence of `shiftLayeringSeq`. -/
theorem shiftLayeringSeq_succ (n : ℕ) :
    shiftLayeringSeq P Rhat L₀ (n + 1) =
      shiftLayering (shiftLayeringSeq P Rhat L₀ n)
        (maxViolatingSet P (shiftLayeringSeq P Rhat L₀ n) Rhat) := by rfl
/-- Sequence of maximum-cardinality violating subsets $U_n$ along `shiftLayeringSeq`. -/
def violatingSeq (n : ℕ) : Finset (Fin d) :=
  maxViolatingSet P (shiftLayeringSeq P Rhat L₀ n) Rhat
/-- Definitional unfolding of `violatingSeq`. -/
lemma violatingSeq_def (n : ℕ) :
    violatingSeq P Rhat L₀ n = maxViolatingSet P (shiftLayeringSeq P Rhat L₀ n) Rhat := by rfl
/-- Every term of `violatingSeq` is contained in `relayNodes d`. -/
theorem violatingSeq_subset_relay (n : ℕ) : violatingSeq P Rhat L₀ n ⊆ relayNodes d := by
  rw [violatingSeq_def]; exact maxViolatingSet_subset_relay P (shiftLayeringSeq P Rhat L₀ n) Rhat
/-- Cumulative sequence of valid relay subsets $Z_n$, updating via
$Z_{n+1} = (\mathcal{R}(d) \setminus U_n) \cup Z_n$. -/
def validSeq : ℕ → Finset (Fin d)
  | 0 => ∅
  | n + 1 => (relayNodes d \ violatingSeq P Rhat L₀ n) ∪ validSeq n
/-- Initial term of `validSeq`. -/
@[simp] theorem validSeq_zero : validSeq P Rhat L₀ 0 = ∅ := by rfl
/-- Step recurrence of `validSeq`. -/
theorem validSeq_succ (n : ℕ) :
    validSeq P Rhat L₀ (n + 1) =
      (relayNodes d \ violatingSeq P Rhat L₀ n) ∪ validSeq P Rhat L₀ n := by rfl
/-- One-step inclusion `validSeq P Rhat L₀ n ⊆ validSeq P Rhat L₀ (n + 1)`. -/
theorem validSeq_subset_succ (n : ℕ) : validSeq P Rhat L₀ n ⊆ validSeq P Rhat L₀ (n + 1) := by
  rw [validSeq_succ]; exact Finset.subset_union_right
/-- Monotonicity of `validSeq`: `m ≤ n → validSeq P Rhat L₀ m ⊆ validSeq P Rhat L₀ n`. -/
theorem validSeq_mono : Monotone (validSeq P Rhat L₀) :=
  monotone_nat_of_le_succ (validSeq_subset_succ P Rhat L₀)
/-- Every term of `validSeq` is contained in `relayNodes d`. -/
theorem validSeq_subset_relay (n : ℕ) : validSeq P Rhat L₀ n ⊆ relayNodes d := by
  induction n with
  | zero => rw [validSeq_zero]; exact Finset.empty_subset _
  | succ n ih => rw [validSeq_succ]; exact Finset.union_subset Finset.sdiff_subset ih
end IterativeSequences
end ViolatingAndSequences

/-! ### Set-theoretic limit inferior on finite node subsets -/

section LiminfFinset
/-- Limit inferior $\liminf_n U_n = \bigcup_{n=1}^\infty \bigcap_{q=n}^\infty U_q$ as a `Finset`. -/
def liminfFinset {d : ℕ} (U : ℕ → Finset (Fin d)) : Finset (Fin d) :=
  @Finset.filter (Fin d) (fun i ↦ ∃ n ≥ 1, ∀ q ≥ n, i ∈ U q) (Classical.decPred _) Finset.univ
/-- Definitional unfolding of `liminfFinset`. -/
lemma liminfFinset_def {d : ℕ} (U : ℕ → Finset (Fin d)) :
    liminfFinset U =
      @Finset.filter (Fin d) (fun i ↦ ∃ n ≥ 1, ∀ q ≥ n, i ∈ U q) (Classical.decPred _)
        Finset.univ := by rfl
/-- Membership characterization for `liminfFinset U`. -/
@[simp] theorem mem_liminfFinset_iff {d : ℕ} {U : ℕ → Finset (Fin d)} {i : Fin d} :
    i ∈ liminfFinset U ↔ ∃ n ≥ 1, ∀ q ≥ n, i ∈ U q := by
  classical simp [liminfFinset_def]
/-- Equivalent eventual-membership characterization of `liminfFinset U`. -/
theorem mem_liminfFinset_iff_atTop {d : ℕ} {U : ℕ → Finset (Fin d)} {i : Fin d} :
    i ∈ liminfFinset U ↔ ∃ N : ℕ, ∀ q ≥ N, i ∈ U q := by
  rw [mem_liminfFinset_iff]
  exact ⟨fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩,
    fun ⟨N, hN⟩ ↦ ⟨max N 1, le_max_right N 1, fun q hq ↦ hN q ((le_max_left N 1).trans hq)⟩⟩
/-- Set-coercion bridge identifying `liminfFinset U` with
$\bigcup_{n \ge 1} \bigcap_{q \ge n} U_q$. -/
theorem coe_liminfFinset {d : ℕ} (U : ℕ → Finset (Fin d)) :
    (↑(liminfFinset U) : Set (Fin d)) = ⋃ n ≥ (1 : ℕ), ⋂ q ≥ n, (↑(U q) : Set (Fin d)) := by
  ext i; simp [mem_liminfFinset_iff]
/-- If `U n ⊆ T` for all `n ≥ 1`, then `liminfFinset U ⊆ T`. -/
theorem liminfFinset_subset {d : ℕ} {U : ℕ → Finset (Fin d)} {T : Finset (Fin d)}
    (h : ∀ n ≥ 1, U n ⊆ T) : liminfFinset U ⊆ T := fun _ hi ↦ by
  obtain ⟨n, hn1, hnq⟩ := mem_liminfFinset_iff.mp hi
  exact h n hn1 (hnq n le_rfl)
end LiminfFinset

end Papers.arxiv_2209_10017
