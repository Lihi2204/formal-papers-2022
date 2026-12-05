module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Leśniak, Magdalena Nowak, "Split
   square and split carpet as examples of non-metrizable IFS attractors", arXiv:2208.14253,
   https://arxiv.org/abs/2208.14253, DOI: https://doi.org/10.4064/bc125-6. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14253.SierpinskiCarpetIFS
public import Papers.arxiv_2208_14253.SplitSquare

import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Maps.Basic

/-!
# The Split Carpet $\mathbb{SC}$ as a Non-Metrizable IFS Attractor

This module formalizes the split carpet $\mathbb{SC}$ and its iterated function system from
Section 4 of Krzysztof Leśniak and Magdalena Nowak, *Split square and split carpet as examples of
non-metrizable IFS attractors* (`arXiv:2208.14253`), inside `namespace Papers.arxiv_2208_14253`.

We define the nested clopen-complement approximation stages $SC_k$ and their intersection
$\mathbb{SC} = \bigcap_{k \in \mathbb{N}} SC_k \subseteq \mathbb{Q}$, prove that
$\mathbb{SC}$ contains a homeomorphic copy of $\mathbb{I}$ along
$\mathbb{SC} \cap ([0, 1] \times \{0\} \times \{3, 4\})$ and is therefore non-metrizable, prove the
hole-bridge lemma relating $Q(a, b; c, d) \cap \mathbb{SC}$ to $(a, b) \times (c, d) \cap
\mathbb{C}$, establish the exact identity $F^n(\mathbb{Q}) = SC_n$, and prove that $\mathbb{SC}$
is a strict attractor with full basin of
$\mathcal{F} = (\mathbb{Q}; f_{ij} : (i, j) \in \{0, 1, 2\}^2 \setminus \{(1, 1)\})$.

## Main declarations

- `Papers.arxiv_2208_14253.splitCarpetHole`,
  `Papers.arxiv_2208_14253.splitCarpetStage`,
  `Papers.arxiv_2208_14253.splitCarpetSet`,
  `Papers.arxiv_2208_14253.splitCarpetStageCompacts`,
  `Papers.arxiv_2208_14253.splitCarpetCompacts`:
  inductive stages $SC_k$ and the split carpet $\mathbb{SC} = \bigcap_{k \in \mathbb{N}} SC_k$
  in `TopologicalSpace.NonemptyCompacts SplitSquare`.
- `Papers.arxiv_2208_14253.homeomorphSliceSplitCarpet`,
  `Papers.arxiv_2208_14253.not_metrizableSpace_splitCarpet`:
  homeomorphic copy $\mathbb{I} \simeq_t \mathbb{SC} \cap ([0, 1] \times \{0\} \times \{3, 4\})$
  and non-metrizability of $\mathbb{SC}$.
- `Papers.arxiv_2208_14253.inter_planarCarpet_nonempty_of_basicQ_inter_splitCarpet`:
  hole-bridge lemma from $Q(a, b; c, d) \cap \mathbb{SC} \ne \emptyset$ to
  $(a, b) \times (c, d) \cap \mathbb{C} \ne \emptyset$.
- `Papers.arxiv_2208_14253.splitCarpetIFS`,
  `Papers.arxiv_2208_14253.continuous_splitCarpetIFS`,
  `Papers.arxiv_2208_14253.iterate_hutchinsonOp_splitCarpetIFS_top`,
  `Papers.arxiv_2208_14253.isStrictAttractorFullBasin_splitCarpetIFS`,
  `Papers.arxiv_2208_14253.isStrictAttractor_splitCarpetIFS`:
  the eight-map IFS $\mathcal{F}$ on $\mathbb{Q}$, the iterate formula $F^n(\mathbb{Q}) = SC_n$,
  and the main theorem that $\mathbb{SC}$ is a strict attractor with full basin of $\mathcal{F}$.

## Source correspondence

- `NonmetrizIFS-Quadrat_ver22_arxive.tex` Section 4:
  - lines 677–698: `splitCarpetHole`, `splitCarpetStage`, `splitCarpetSet`,
    `splitCarpetStageCompacts`, `splitCarpetCompacts`;
  - lines 711–715: `homeomorphSliceSplitCarpet`, `not_metrizableSpace_splitCarpet`;
  - : `inter_planarCarpet_nonempty_of_basicQ_inter_splitCarpet`;
  - lines 756–819, : `splitCarpetIFS`, `continuous_splitCarpetIFS`,
    `iterate_hutchinsonOp_splitCarpetIFS_top`, `isStrictAttractorFullBasin_splitCarpetIFS`,
    `isStrictAttractor_splitCarpetIFS`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14253

open Dynamics Filter Set TopologicalSpace
open scoped Topology

/-! #### Split carpet stages $SC_k$ and $\mathbb{SC}$ -/

/-- Union of $3^{-(k+1)}$-scale split-rectangle holes removed at step $k + 1$ in the
construction of the split carpet. -/
noncomputable def splitCarpetHole (k : ℕ) : Set SplitSquare :=
  ⋃ (l : ℕ) (_ : l < 3 ^ k) (m : ℕ) (_ : m < 3 ^ k),
    SplitSquare.basicQ
      ((3 * (l : ℝ) + 1) / 3 ^ (k + 1)) ((3 * (l : ℝ) + 2) / 3 ^ (k + 1))
      ((3 * (m : ℝ) + 1) / 3 ^ (k + 1)) ((3 * (m : ℝ) + 2) / 3 ^ (k + 1))

lemma splitCarpetHole_def (k : ℕ) :
    splitCarpetHole k =
      ⋃ (l : ℕ) (_ : l < 3 ^ k) (m : ℕ) (_ : m < 3 ^ k),
        SplitSquare.basicQ
          ((3 * (l : ℝ) + 1) / 3 ^ (k + 1)) ((3 * (l : ℝ) + 2) / 3 ^ (k + 1))
          ((3 * (m : ℝ) + 1) / 3 ^ (k + 1)) ((3 * (m : ℝ) + 2) / 3 ^ (k + 1)) := (rfl)

lemma mem_splitCarpetHole_iff {k : ℕ} {p : SplitSquare} :
    p ∈ splitCarpetHole k ↔
      ∃ l : ℕ, l < 3 ^ k ∧ ∃ m : ℕ, m < 3 ^ k ∧
        p ∈ SplitSquare.basicQ
          ((3 * (l : ℝ) + 1) / 3 ^ (k + 1)) ((3 * (l : ℝ) + 2) / 3 ^ (k + 1))
          ((3 * (m : ℝ) + 1) / 3 ^ (k + 1)) ((3 * (m : ℝ) + 2) / 3 ^ (k + 1)) := by
  simp [splitCarpetHole]

/-- Each hole union `splitCarpetHole k` is open in `SplitSquare`. -/
theorem isOpen_splitCarpetHole (k : ℕ) : IsOpen (splitCarpetHole k) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
    SplitSquare.isOpen_basicQ _ _ _ _

/-- Each hole union `splitCarpetHole k` is closed in `SplitSquare`. -/
theorem isClosed_splitCarpetHole (k : ℕ) : IsClosed (splitCarpetHole k) :=
  (Set.finite_lt_nat (3 ^ k)).isClosed_biUnion fun _ _ ↦
    (Set.finite_lt_nat (3 ^ k)).isClosed_biUnion fun _ _ ↦
      SplitSquare.isClosed_basicQ _ _ _ _

/-- Inductive approximation stages $SC_k$ of the split carpet inside `SplitSquare`. -/
noncomputable def splitCarpetStage : ℕ → Set SplitSquare
  | 0 => SplitSquare.basicQ 0 1 0 1
  | k + 1 => splitCarpetStage k \ splitCarpetHole k

@[simp] lemma splitCarpetStage_zero : splitCarpetStage 0 = Set.univ :=
  SplitSquare.basicQ_zero_one

@[simp] lemma splitCarpetStage_succ (k : ℕ) :
    splitCarpetStage (k + 1) = splitCarpetStage k \ splitCarpetHole k := (rfl)

/-- Membership characterization for `splitCarpetStage n`. -/
theorem mem_splitCarpetStage_iff {n : ℕ} {p : SplitSquare} :
    p ∈ splitCarpetStage n ↔ ∀ k < n, p ∉ splitCarpetHole k := by
  induction n with
  | zero =>
    simp only [splitCarpetStage_zero, Set.mem_univ, true_iff]
    exact fun _ hk ↦ absurd hk (Nat.not_lt_zero _)
  | succ n ih =>
    rw [splitCarpetStage_succ, Set.mem_sdiff, ih]
    refine ⟨fun ⟨hk, hnm⟩ k hklt ↦ ?_,
      fun hk ↦ ⟨fun k hklt ↦ hk k (Nat.lt_succ_of_lt hklt), hk n (Nat.lt_succ_self n)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hklt with h | rfl
    exacts [hk k h, hnm]

/-- The approximation stages $SC_k$ form a decreasing sequence. -/
theorem splitCarpetStage_antitone : Antitone splitCarpetStage := by
  intro m n hmn p hp
  rw [mem_splitCarpetStage_iff] at hp ⊢
  exact fun k hk ↦ hp k (lt_of_lt_of_le hk hmn)

/-- Each stage $SC_k$ is closed in `SplitSquare`. -/
theorem isClosed_splitCarpetStage (k : ℕ) : IsClosed (splitCarpetStage k) := by
  induction k with
  | zero => rw [splitCarpetStage_zero]; exact isClosed_univ
  | succ k ih => rw [splitCarpetStage_succ]; exact ih.sdiff (isOpen_splitCarpetHole k)

/-- Each stage $SC_k$ is compact in `SplitSquare`. -/
theorem isCompact_splitCarpetStage (k : ℕ) : IsCompact (splitCarpetStage k) :=
  (isClosed_splitCarpetStage k).isCompact

/-- The split carpet $\mathbb{SC} = \bigcap_{k \in \mathbb{N}} SC_k$ as a subset of
`SplitSquare`. -/
noncomputable def splitCarpetSet : Set SplitSquare := ⋂ k : ℕ, splitCarpetStage k

lemma splitCarpetSet_def : splitCarpetSet = ⋂ k : ℕ, splitCarpetStage k := (rfl)

/-- Explicit hole-avoidance characterization of `splitCarpetSet`. -/
@[simp, grind =] theorem mem_splitCarpetSet_iff {p : SplitSquare} :
    p ∈ splitCarpetSet ↔ ∀ k : ℕ, p ∉ splitCarpetHole k := by
  simp only [splitCarpetSet, Set.mem_iInter, mem_splitCarpetStage_iff]
  exact ⟨fun h k ↦ h (k + 1) k (Nat.lt_succ_self k), fun h n k _ ↦ h k⟩

private lemma zero_mem_Ico01 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩

private lemma zero_notMem_splitCarpetHole (k : ℕ) :
    SplitSquare.mk4 0 0 zero_mem_Ico01 zero_mem_Ico01 ∉ splitCarpetHole k := by
  rw [mem_splitCarpetHole_iff]
  rintro ⟨l, -, m, -, hmem⟩
  rw [SplitSquare.mem_basicQ_iff] at hmem
  have hpow : (0 : ℝ) < 3 ^ (k + 1) := by positivity
  have hpos : (0 : ℝ) < (3 * (l : ℝ) + 1) / 3 ^ (k + 1) :=
    div_pos (by positivity) hpow
  rcases hmem with ⟨⟨h1, -⟩, -, hs⟩ | ⟨⟨h1, -⟩, -, hs⟩ |
      ⟨⟨h1, -⟩, -, hs⟩ | ⟨⟨h1, -⟩, -, hs⟩ <;>
    simp only [SplitSquare.x_mk4, SplitSquare.sheet_mk4] at h1 hs
  · norm_num at hs
  · norm_num at hs
  · norm_num at hs
  · linarith

/-- The origin $(0, 0, 4)$ belongs to `splitCarpetSet`. -/
theorem zero_mem_splitCarpetSet :
    SplitSquare.mk4 0 0 ⟨le_rfl, zero_lt_one⟩ ⟨le_rfl, zero_lt_one⟩ ∈ splitCarpetSet :=
  mem_splitCarpetSet_iff.mpr zero_notMem_splitCarpetHole

/-- Each stage $SC_n$ as a `TopologicalSpace.NonemptyCompacts SplitSquare`. -/
noncomputable def splitCarpetStageCompacts (n : ℕ) : NonemptyCompacts SplitSquare where
  carrier := splitCarpetStage n
  isCompact' := isCompact_splitCarpetStage n
  nonempty' := ⟨_, mem_splitCarpetStage_iff.mpr fun k _ ↦ zero_notMem_splitCarpetHole k⟩

@[simp, grind =] lemma coe_splitCarpetStageCompacts (n : ℕ) :
    (splitCarpetStageCompacts n : Set SplitSquare) = splitCarpetStage n := (rfl)

lemma splitCarpetStageCompacts_antitone : Antitone splitCarpetStageCompacts := fun _ _ hmn ↦
  splitCarpetStage_antitone hmn

/-- The split carpet $\mathbb{SC}$ as a `TopologicalSpace.NonemptyCompacts SplitSquare`. -/
noncomputable def splitCarpetCompacts : NonemptyCompacts SplitSquare :=
  NonemptyCompacts.antitoneInter splitCarpetStageCompacts splitCarpetStageCompacts_antitone

@[simp, grind =] lemma coe_splitCarpetCompacts :
    (splitCarpetCompacts : Set SplitSquare) = splitCarpetSet := (rfl)

@[simp, grind =] lemma mem_splitCarpetCompacts_iff {p : SplitSquare} :
    p ∈ splitCarpetCompacts ↔ p ∈ splitCarpetSet := Iff.rfl

/-! #### Embedded copy of $\mathbb{I}$ inside $\mathbb{SC}$ and non-metrizability -/

/-- Every point of $\mathbb{Q}$ with $y = 0$ lies on sheet `3` or `4` and belongs to
$\mathbb{SC}$. -/
theorem bottomEdge_subset_splitCarpetSet :
    {p : SplitSquare | p.y = 0 ∧ (p.sheet = 3 ∨ p.sheet = 4)} ⊆ splitCarpetSet := by
  rintro p ⟨hp0, hps⟩
  rw [mem_splitCarpetSet_iff]
  intro k hhole
  rw [mem_splitCarpetHole_iff] at hhole
  obtain ⟨l, -, m, -, hmem⟩ := hhole
  rw [SplitSquare.mem_basicQ_iff] at hmem
  have hpow : (0 : ℝ) < 3 ^ (k + 1) := by positivity
  have hpos : (0 : ℝ) < (3 * (m : ℝ) + 1) / 3 ^ (k + 1) := div_pos (by positivity) hpow
  rcases hmem with ⟨-, hy, hs⟩ | ⟨-, hy, hs⟩ | ⟨-, hy, hs⟩ | ⟨-, hy, hs⟩
  · omega
  · omega
  · linarith [hy.1]
  · linarith [hy.1]

/-- Forward map sending `q : TrimmedSplitInterval` into the bottom edge
$\mathbb{SC} \cap ([0, 1] \times \{0\} \times \{3, 4\})$. -/
def sliceToSplitCarpet (q : TrimmedSplitInterval) :
    ↥(splitCarpetSet ∩ {p : SplitSquare | p.y = 0 ∧ (p.sheet = 3 ∨ p.sheet = 4)}) :=
  let p : SplitSquare :=
    SplitSquare.homeomorphProd.symm (q, TrimmedSplitInterval.mk1 0 zero_mem_Ico01)
  have hp_edge : p ∈ {p : SplitSquare | p.y = 0 ∧ (p.sheet = 3 ∨ p.sheet = 4)} := by
    refine ⟨by simp [p], ?_⟩
    rcases q.sheet_eq_zero_or_one with hq | hq <;> simp [p, hq]
  ⟨p, bottomEdge_subset_splitCarpetSet hp_edge, hp_edge⟩

/-- Inverse map from $\mathbb{SC} \cap ([0, 1] \times \{0\} \times \{3, 4\})$ to
`TrimmedSplitInterval`. -/
def splitCarpetSliceToInterval
    (p : ↥(splitCarpetSet ∩ {p : SplitSquare | p.y = 0 ∧ (p.sheet = 3 ∨ p.sheet = 4)})) :
    TrimmedSplitInterval :=
  (SplitSquare.homeomorphProd p.1).1

lemma splitCarpetSliceToInterval_def
    (p : ↥(splitCarpetSet ∩ {p : SplitSquare | p.y = 0 ∧ (p.sheet = 3 ∨ p.sheet = 4)})) :
    splitCarpetSliceToInterval p = (SplitSquare.homeomorphProd p.1).1 := (rfl)

private lemma sliceToSplitCarpet_leftInv (q : TrimmedSplitInterval) :
    splitCarpetSliceToInterval (sliceToSplitCarpet q) = q := by
  simp [splitCarpetSliceToInterval, sliceToSplitCarpet]

private lemma sliceToSplitCarpet_rightInv
    (p : ↥(splitCarpetSet ∩ {p : SplitSquare | p.y = 0 ∧ (p.sheet = 3 ∨ p.sheet = 4)})) :
    sliceToSplitCarpet (splitCarpetSliceToInterval p) = p := by
  apply Subtype.ext
  apply SplitSquare.homeomorphProd.injective
  change SplitSquare.homeomorphProd (SplitSquare.homeomorphProd.symm
    (splitCarpetSliceToInterval p, TrimmedSplitInterval.mk1 0 zero_mem_Ico01)) =
    SplitSquare.homeomorphProd p.1
  rw [SplitSquare.homeomorphProd.apply_symm_apply]
  apply Prod.ext
  · rfl
  · apply TrimmedSplitInterval.ext
    · rw [TrimmedSplitInterval.x_mk1 0 zero_mem_Ico01,
        SplitSquare.homeomorphProd_apply_snd_x, p.2.2.1]
    · rw [TrimmedSplitInterval.sheet_mk1 0 zero_mem_Ico01,
        SplitSquare.homeomorphProd_apply_snd_sheet]
      rcases p.2.2.2 with hs | hs <;> simp [hs]

/-- Explicit homeomorphism between the trimmed split interval $\mathbb{I}$ and the bottom slice
$\mathbb{SC} \cap ([0, 1] \times \{0\} \times \{3, 4\})$. -/
def homeomorphSliceSplitCarpet :
    TrimmedSplitInterval ≃ₜ
      ↥(splitCarpetSet ∩ {p : SplitSquare | p.y = 0 ∧ (p.sheet = 3 ∨ p.sheet = 4)}) where
  toFun := sliceToSplitCarpet
  invFun := splitCarpetSliceToInterval
  left_inv := sliceToSplitCarpet_leftInv
  right_inv := sliceToSplitCarpet_rightInv
  continuous_toFun := Continuous.subtype_mk
    (SplitSquare.homeomorphProd.symm.continuous.comp
      (Continuous.prodMk continuous_id continuous_const))
    _
  continuous_invFun := continuous_fst.comp
    (SplitSquare.homeomorphProd.continuous.comp continuous_subtype_val)

@[simp] lemma homeomorphSliceSplitCarpet_apply (q : TrimmedSplitInterval) :
    homeomorphSliceSplitCarpet q = sliceToSplitCarpet q := (rfl)

@[simp] lemma homeomorphSliceSplitCarpet_symm_apply
    (p : ↥(splitCarpetSet ∩ {p : SplitSquare | p.y = 0 ∧ (p.sheet = 3 ∨ p.sheet = 4)})) :
    homeomorphSliceSplitCarpet.symm p = splitCarpetSliceToInterval p := (rfl)

@[simp, grind =] lemma x_sliceToSplitCarpet (q : TrimmedSplitInterval) :
    (sliceToSplitCarpet q).1.x = q.x := by
  simp [sliceToSplitCarpet]

@[simp, grind =] lemma y_sliceToSplitCarpet (q : TrimmedSplitInterval) :
    (sliceToSplitCarpet q).1.y = 0 := by
  simp [sliceToSplitCarpet]

@[simp, grind =] lemma sheet_sliceToSplitCarpet (q : TrimmedSplitInterval) :
    (sliceToSplitCarpet q).1.sheet = if q.sheet = 0 then 3 else 4 := by
  rcases q.sheet_eq_zero_or_one with hq | hq <;> simp [sliceToSplitCarpet, hq]

/-- The split carpet $\mathbb{SC}$ is non-metrizable. -/
theorem not_metrizableSpace_splitCarpet : ¬ MetrizableSpace ↥splitCarpetSet := by
  intro hmet
  let emb : TrimmedSplitInterval → ↥splitCarpetSet :=
    fun q ↦ ⟨(homeomorphSliceSplitCarpet q).1, (homeomorphSliceSplitCarpet q).2.1⟩
  have hemb_cont : Continuous emb :=
    Continuous.subtype_mk (continuous_subtype_val.comp homeomorphSliceSplitCarpet.continuous) _
  have hcomp : Subtype.val ∘ emb =
      SplitSquare.homeomorphProd.symm ∘
        (fun q : TrimmedSplitInterval ↦
          (q, TrimmedSplitInterval.mk1 0 zero_mem_Ico01)) := rfl
  have hemb_comp : Topology.IsEmbedding (Subtype.val ∘ emb) := by
    rw [hcomp]
    exact SplitSquare.homeomorphProd.symm.isEmbedding.comp
      (isEmbedding_prodMkLeft (TrimmedSplitInterval.mk1 0 zero_mem_Ico01))
  have hemb : Topology.IsEmbedding emb :=
    Topology.IsEmbedding.of_comp hemb_cont continuous_subtype_val hemb_comp
  exact TrimmedSplitInterval.not_metrizableSpace hemb.metrizableSpace

/-! #### Hole-bridge lemma and eight-map split-carpet IFS $\mathcal{F}$ -/

/-- If $0 \le a < b \le 1$, $0 \le c < d \le 1$, and $Q(a, b; c, d) \cap \mathbb{SC} \ne \emptyset$,
then $(a, b) \times (c, d) \cap \mathbb{C} \ne \emptyset$. -/
theorem inter_planarCarpet_nonempty_of_basicQ_inter_splitCarpet {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1)
    (hne : (SplitSquare.basicQ a b c d ∩ splitCarpetSet).Nonempty) :
    (Set.Ioo a b ×ˢ Set.Ioo c d ∩ planarCarpet).Nonempty := by
  by_contra hnot
  rw [Set.not_nonempty_iff_eq_empty] at hnot
  obtain ⟨k, l, m, hl, hm, ha', hb', hc', hd'⟩ :=
    exists_hole_subset_of_Ioo_prod_disjoint_planarCarpet ha hab hb hc hcd hd hnot
  obtain ⟨p, hpQ, hpSC⟩ := hne
  have hpHole : p ∈ splitCarpetHole k := by
    rw [mem_splitCarpetHole_iff]
    exact ⟨l, hl, m, hm, SplitSquare.basicQ_mono ha' hb' hc' hd' hpQ⟩
  exact mem_splitCarpetSet_iff.mp hpSC k hpHole

/-- Underlying 9-tile $1/3$-contraction coordinate map $f_{ij}(x, y, t) = ((x + i)/3, (y + j)/3, t)$
on `SplitSquare` for $i, j \in \{0, 1, 2\}$. -/
noncomputable def splitCarpetTileMap (i j : Fin 3) : SplitSquare → SplitSquare :=
  SplitSquare.mapCoords (carpetCoordMap i) (carpetCoordMap j)
    (strictMono_carpetCoordMap i) (strictMono_carpetCoordMap j)

lemma splitCarpetTileMap_def (i j : Fin 3) :
    splitCarpetTileMap i j =
      SplitSquare.mapCoords (carpetCoordMap i) (carpetCoordMap j)
        (strictMono_carpetCoordMap i) (strictMono_carpetCoordMap j) := (rfl)

@[simp, grind =] lemma x_splitCarpetTileMap (i j : Fin 3) (p : SplitSquare) :
    (splitCarpetTileMap i j p).x = (p.x + ((i : ℕ) : ℝ)) / 3 := by
  simp [splitCarpetTileMap]

@[simp, grind =] lemma y_splitCarpetTileMap (i j : Fin 3) (p : SplitSquare) :
    (splitCarpetTileMap i j p).y = (p.y + ((j : ℕ) : ℝ)) / 3 := by
  simp [splitCarpetTileMap]

@[simp, grind =] lemma xIcc_splitCarpetTileMap (i j : Fin 3) (p : SplitSquare) :
    (splitCarpetTileMap i j p).xIcc = carpetCoordMap i p.xIcc := by
  ext; simp [splitCarpetTileMap]

@[simp, grind =] lemma yIcc_splitCarpetTileMap (i j : Fin 3) (p : SplitSquare) :
    (splitCarpetTileMap i j p).yIcc = carpetCoordMap j p.yIcc := by
  ext; simp [splitCarpetTileMap]

@[simp, grind =] lemma sheet_splitCarpetTileMap (i j : Fin 3) (p : SplitSquare) :
    (splitCarpetTileMap i j p).sheet = p.sheet := by
  simp [splitCarpetTileMap]

/-- Eight-map IFS
$\mathcal{F} = (\mathbb{Q}; f_{ij} : (i, j) \in \{0, 1, 2\}^2 \setminus \{(1, 1)\})$
on the split square $\mathbb{Q}$. -/
noncomputable def splitCarpetIFS (p : CarpetIndex) : SplitSquare → SplitSquare :=
  splitCarpetTileMap p.1.1 p.1.2

lemma splitCarpetIFS_def (p : CarpetIndex) :
    splitCarpetIFS p = splitCarpetTileMap p.1.1 p.1.2 := (rfl)

@[simp, grind =] lemma x_splitCarpetIFS (p : CarpetIndex) (q : SplitSquare) :
    (splitCarpetIFS p q).x = (q.x + ((p.1.1 : ℕ) : ℝ)) / 3 :=
  x_splitCarpetTileMap p.1.1 p.1.2 q

@[simp, grind =] lemma y_splitCarpetIFS (p : CarpetIndex) (q : SplitSquare) :
    (splitCarpetIFS p q).y = (q.y + ((p.1.2 : ℕ) : ℝ)) / 3 :=
  y_splitCarpetTileMap p.1.1 p.1.2 q

@[simp, grind =] lemma xIcc_splitCarpetIFS (p : CarpetIndex) (q : SplitSquare) :
    (splitCarpetIFS p q).xIcc = carpetCoordMap p.1.1 q.xIcc :=
  xIcc_splitCarpetTileMap p.1.1 p.1.2 q

@[simp, grind =] lemma yIcc_splitCarpetIFS (p : CarpetIndex) (q : SplitSquare) :
    (splitCarpetIFS p q).yIcc = carpetCoordMap p.1.2 q.yIcc :=
  yIcc_splitCarpetTileMap p.1.1 p.1.2 q

@[simp, grind =] lemma sheet_splitCarpetIFS (p : CarpetIndex) (q : SplitSquare) :
    (splitCarpetIFS p q).sheet = q.sheet :=
  sheet_splitCarpetTileMap p.1.1 p.1.2 q

/-- Continuity of each branch of `splitCarpetIFS` on `SplitSquare`. -/
theorem continuous_splitCarpetIFS (p : CarpetIndex) : Continuous (splitCarpetIFS p) :=
  SplitSquare.continuous_mapCoords (strictMono_carpetCoordMap p.1.1)
    (continuous_carpetCoordMap p.1.1) (strictMono_carpetCoordMap p.1.2)
    (continuous_carpetCoordMap p.1.2)

private lemma exists_mapCoord_carpet_eq (s : TrimmedSplitInterval) :
    ∃ i : Fin 3, ∃ s' : TrimmedSplitInterval,
      TrimmedSplitInterval.mapCoord (carpetCoordMap i) (strictMono_carpetCoordMap i) s' = s := by
  rcases s.mem_cases with ⟨⟨hx0, hx1⟩, hs⟩ | ⟨⟨hx0, hx1⟩, hs⟩
  · by_cases h1 : s.x ≤ 1 / 3
    · have hm : 3 * s.x ∈ Set.Ioc 0 1 := ⟨by linarith, by linarith⟩
      refine ⟨0, TrimmedSplitInterval.mk0 (3 * s.x) hm,
        TrimmedSplitInterval.ext ?_ (by simp [hs])⟩
      simp
    · by_cases h2 : s.x ≤ 2 / 3
      · have hm : 3 * s.x - 1 ∈ Set.Ioc 0 1 := ⟨by linarith, by linarith⟩
        refine ⟨1, TrimmedSplitInterval.mk0 (3 * s.x - 1) hm,
          TrimmedSplitInterval.ext ?_ (by simp [hs])⟩
        simp
      · have hm : 3 * s.x - 2 ∈ Set.Ioc 0 1 := ⟨by linarith, by linarith⟩
        refine ⟨2, TrimmedSplitInterval.mk0 (3 * s.x - 2) hm,
          TrimmedSplitInterval.ext ?_ (by simp [hs])⟩
        simp
  · by_cases h1 : s.x < 1 / 3
    · have hm : 3 * s.x ∈ Set.Ico 0 1 := ⟨by linarith, by linarith⟩
      refine ⟨0, TrimmedSplitInterval.mk1 (3 * s.x) hm,
        TrimmedSplitInterval.ext ?_ (by simp [hs])⟩
      simp
    · by_cases h2 : s.x < 2 / 3
      · have hm : 3 * s.x - 1 ∈ Set.Ico 0 1 := ⟨by linarith, by linarith⟩
        refine ⟨1, TrimmedSplitInterval.mk1 (3 * s.x - 1) hm,
          TrimmedSplitInterval.ext ?_ (by simp [hs])⟩
        simp
      · have hm : 3 * s.x - 2 ∈ Set.Ico 0 1 := ⟨by linarith, by linarith⟩
        refine ⟨2, TrimmedSplitInterval.mk1 (3 * s.x - 2) hm,
          TrimmedSplitInterval.ext ?_ (by simp [hs])⟩
        simp

private lemma exists_splitCarpetTileMap_eq (w : SplitSquare) :
    ∃ i j : Fin 3, ∃ q : SplitSquare, splitCarpetTileMap i j q = w := by
  obtain ⟨i, s₁', hs₁⟩ := exists_mapCoord_carpet_eq (SplitSquare.homeomorphProd w).1
  obtain ⟨j, s₂', hs₂⟩ := exists_mapCoord_carpet_eq (SplitSquare.homeomorphProd w).2
  refine ⟨i, j, SplitSquare.homeomorphProd.symm (s₁', s₂'), SplitSquare.homeomorphProd.injective ?_⟩
  rw [splitCarpetTileMap, SplitSquare.homeomorphProd_mapCoords_apply, Prod.map_apply,
    SplitSquare.homeomorphProd.apply_symm_apply, hs₁, hs₂]

private lemma carpet_div_three_mem_Ico_iff {i : Fin 3} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (x + ((i : ℕ) : ℝ)) / 3 ∈ Set.Ico (1 / 3 : ℝ) (2 / 3) ↔ i = 1 := by
  rw [Set.mem_Ico] at hx ⊢
  fin_cases i <;> simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;>
    exact ⟨fun ⟨h1, h2⟩ ↦ by first | rfl | exfalso; linarith,
      fun h ↦ by first | exact ⟨by linarith, by linarith⟩ | cases h⟩

private lemma carpet_div_three_mem_Ioc_iff {i : Fin 3} {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (x + ((i : ℕ) : ℝ)) / 3 ∈ Set.Ioc (1 / 3 : ℝ) (2 / 3) ↔ i = 1 := by
  rw [Set.mem_Ioc] at hx ⊢
  fin_cases i <;> simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;>
    exact ⟨fun ⟨h1, h2⟩ ↦ by first | rfl | exfalso; linarith,
      fun h ↦ by first | exact ⟨by linarith, by linarith⟩ | cases h⟩

private lemma splitCarpetTileMap_mem_hole_zero_iff (i j : Fin 3) (q : SplitSquare) :
    splitCarpetTileMap i j q ∈ splitCarpetHole 0 ↔ i = 1 ∧ j = 1 := by
  rw [mem_splitCarpetHole_iff]
  simp only [Nat.pow_zero, Nat.lt_one_iff, exists_eq_left, Nat.cast_zero, mul_zero, zero_add,
    pow_one]
  rw [SplitSquare.mem_basicQ_iff, x_splitCarpetTileMap, y_splitCarpetTileMap,
    sheet_splitCarpetTileMap]
  norm_num only
  rcases q.mem_cases with ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩ <;>
    simp only [hs, OfNat.one_ne_ofNat, Nat.reduceEqDiff, OfNat.ofNat_ne_one, and_false,
      or_false, false_or, and_true]
  · rw [carpet_div_three_mem_Ico_iff hx, carpet_div_three_mem_Ioc_iff hy]
  · rw [carpet_div_three_mem_Ioc_iff hx, carpet_div_three_mem_Ioc_iff hy]
  · rw [carpet_div_three_mem_Ioc_iff hx, carpet_div_three_mem_Ico_iff hy]
  · rw [carpet_div_three_mem_Ico_iff hx, carpet_div_three_mem_Ico_iff hy]

private lemma splitCarpetTileMap_mem_hole_succ_iff (i j : Fin 3) (k : ℕ) (q : SplitSquare) :
    splitCarpetTileMap i j q ∈ splitCarpetHole (k + 1) ↔ q ∈ splitCarpetHole k := by
  have hpowk : (0 : ℝ) < 3 ^ k := by positivity
  have hpow1 : (0 : ℝ) < 3 ^ (k + 1) := by positivity
  have hpow2 : (0 : ℝ) < 3 ^ (k + 2) := by positivity
  have hexp2 : (3 : ℝ) ^ (k + 2) = 3 * 3 ^ (k + 1) := by ring
  have hscale (c : ℕ) (l : ℕ) :
      ((3 * ((c * 3 ^ k + l : ℕ) : ℝ) + 1) / 3 ^ (k + 2) =
        (((c : ℝ) + (3 * (l : ℝ) + 1) / 3 ^ (k + 1)) / 3)) ∧
      ((3 * ((c * 3 ^ k + l : ℕ) : ℝ) + 2) / 3 ^ (k + 2) =
        (((c : ℝ) + (3 * (l : ℝ) + 2) / 3 ^ (k + 1)) / 3)) := by
    have hpow1_eq : (3 : ℝ) ^ (k + 1) = 3 * 3 ^ k := by ring
    constructor <;>
    · rw [hexp2]; push_cast
      field_simp [hpow1.ne']
      rw [hpow1_eq]; ring
  have hcoord_match {i c : Fin 3} {l : ℕ} (hl : l < 3 ^ k) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
      (hlo : ((c : ℕ) : ℝ) + (3 * (l : ℝ) + 1) / 3 ^ (k + 1) ≤ x + ((i : ℕ) : ℝ))
      (hhi : x + ((i : ℕ) : ℝ) ≤ ((c : ℕ) : ℝ) + (3 * (l : ℝ) + 2) / 3 ^ (k + 1)) :
      c = i := by
    have hpos1 : (0 : ℝ) < (3 * (l : ℝ) + 1) / 3 ^ (k + 1) := div_pos (by positivity) hpow1
    have hlt1 : (3 * (l : ℝ) + 2) / 3 ^ (k + 1) < 1 := by
      rw [div_lt_one hpow1]
      have hl_le : (l : ℝ) + 1 ≤ 3 ^ k := by exact_mod_cast hl
      have hpow_eq : (3 : ℝ) ^ (k + 1) = 3 * 3 ^ k := by ring
      linarith
    have hlt_left : ((c : ℕ) : ℤ) < 1 + ((i : ℕ) : ℤ) := by
      exact_mod_cast (by linarith [hx.2] : (((c : ℕ) : ℝ)) < 1 + ((i : ℕ) : ℝ))
    have hlt_right : ((i : ℕ) : ℤ) < ((c : ℕ) : ℤ) + 1 := by
      exact_mod_cast (by linarith [hx.1] : (((i : ℕ) : ℝ)) < ((c : ℕ) : ℝ) + 1)
    apply Fin.ext; omega
  rw [mem_splitCarpetHole_iff, mem_splitCarpetHole_iff]
  constructor
  · rintro ⟨L, hL, M, hM, hmem⟩
    have ha_lt : L / 3 ^ k < 3 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by simpa [pow_succ, mul_comm] using hL)
    have hb_lt : M / 3 ^ k < 3 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by simpa [pow_succ, mul_comm] using hM)
    let a : Fin 3 := ⟨L / 3 ^ k, ha_lt⟩
    let b : Fin 3 := ⟨M / 3 ^ k, hb_lt⟩
    let l : ℕ := L % 3 ^ k
    let m : ℕ := M % 3 ^ k
    have hl : l < 3 ^ k := Nat.mod_lt L (by positivity)
    have hm : m < 3 ^ k := Nat.mod_lt M (by positivity)
    have hL_eq : L = (a : ℕ) * 3 ^ k + l := by
      dsimp only [a, l]; rw [mul_comm, Nat.div_add_mod]
    have hM_eq : M = (b : ℕ) * 3 ^ k + m := by
      dsimp only [b, m]; rw [mul_comm, Nat.div_add_mod]
    rw [hL_eq, hM_eq, SplitSquare.mem_basicQ_iff, x_splitCarpetTileMap, y_splitCarpetTileMap,
      sheet_splitCarpetTileMap] at hmem
    obtain ⟨hL1, hL2⟩ := hscale a l
    obtain ⟨hM1, hM2⟩ := hscale b m
    rw [hL1, hL2, hM1, hM2] at hmem
    have ha_eq : a = i := by
      rcases hmem with ⟨⟨hx1, hx2⟩, -, -⟩ | ⟨⟨hx1, hx2⟩, -, -⟩ |
          ⟨⟨hx1, hx2⟩, -, -⟩ | ⟨⟨hx1, hx2⟩, -, -⟩ <;>
        exact hcoord_match hl q.x_mem_Icc (by linarith) (by linarith)
    have hb_eq : b = j := by
      rcases hmem with ⟨-, ⟨hy1, hy2⟩, -⟩ | ⟨-, ⟨hy1, hy2⟩, -⟩ |
          ⟨-, ⟨hy1, hy2⟩, -⟩ | ⟨-, ⟨hy1, hy2⟩, -⟩ <;>
        exact hcoord_match hm q.y_mem_Icc (by linarith) (by linarith)
    subst ha_eq hb_eq
    refine ⟨l, hl, m, hm, SplitSquare.mem_basicQ_iff.mpr ?_⟩
    rcases hmem with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hs⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hs⟩ |
        ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hs⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hs⟩
    · exact Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hs⟩
    · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hs⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hs⟩))
  · rintro ⟨l, hl, m, hm, hmem⟩
    have hL_lt : (i : ℕ) * 3 ^ k + l < 3 ^ (k + 1) := by
      have hi_le : (i : ℕ) ≤ 2 := Nat.le_of_lt_succ i.2
      rw [pow_succ, mul_comm]; nlinarith
    have hM_lt : (j : ℕ) * 3 ^ k + m < 3 ^ (k + 1) := by
      have hj_le : (j : ℕ) ≤ 2 := Nat.le_of_lt_succ j.2
      rw [pow_succ, mul_comm]; nlinarith
    refine ⟨(i : ℕ) * 3 ^ k + l, hL_lt, (j : ℕ) * 3 ^ k + m, hM_lt, ?_⟩
    rw [SplitSquare.mem_basicQ_iff] at hmem ⊢
    rw [x_splitCarpetTileMap, y_splitCarpetTileMap, sheet_splitCarpetTileMap]
    obtain ⟨hL1, hL2⟩ := hscale i l
    obtain ⟨hM1, hM2⟩ := hscale j m
    rw [hL1, hL2, hM1, hM2]
    rcases hmem with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hs⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hs⟩ |
        ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hs⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hs⟩
    · exact Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hs⟩
    · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hs⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hs⟩))

private theorem splitCarpetStage_succ_eq_iUnion (n : ℕ) :
    splitCarpetStage (n + 1) =
      ⋃ p : CarpetIndex, splitCarpetIFS p '' splitCarpetStage n := by
  ext w; simp only [Set.mem_iUnion, Set.mem_image]; constructor
  · intro hw
    rw [mem_splitCarpetStage_iff] at hw
    obtain ⟨i, j, q, rfl⟩ := exists_splitCarpetTileMap_eq w
    have hne : (i, j) ≠ (1, 1) := fun h ↦ by
      have hi1 : i = 1 := congrArg Prod.fst h
      have hj1 : j = 1 := congrArg Prod.snd h
      exact hw 0 (Nat.zero_lt_succ n) ((splitCarpetTileMap_mem_hole_zero_iff i j q).mpr ⟨hi1, hj1⟩)
    refine ⟨⟨(i, j), hne⟩, q, mem_splitCarpetStage_iff.mpr fun k hk ↦ ?_, rfl⟩
    rw [← splitCarpetTileMap_mem_hole_succ_iff i j k q]
    exact hw (k + 1) (Nat.succ_lt_succ hk)
  · rintro ⟨p, q, hq, rfl⟩
    rw [mem_splitCarpetStage_iff] at hq ⊢
    intro k hk
    cases k with
    | zero =>
      rw [splitCarpetIFS, splitCarpetTileMap_mem_hole_zero_iff]
      exact fun ⟨hi, hj⟩ ↦ p.2 (Prod.ext hi hj)
    | succ k =>
      rw [splitCarpetIFS, splitCarpetTileMap_mem_hole_succ_iff]
      exact hq k (Nat.lt_of_succ_lt_succ hk)

/-- Iterates of the split-carpet Hutchinson operator starting from $\mathbb{Q}$ match the
inductive stages: $F^n(\mathbb{Q}) = SC_n$. -/
theorem iterate_hutchinsonOp_splitCarpetIFS_top (n : ℕ) :
    (hutchinsonOp splitCarpetIFS continuous_splitCarpetIFS)^[n] ⊤ =
      splitCarpetStageCompacts n := by
  induction n with
  | zero =>
    apply NonemptyCompacts.ext
    simp
  | succ n ih =>
    apply NonemptyCompacts.ext
    rw [Function.iterate_succ_apply', coe_hutchinsonOp, ih, coe_splitCarpetStageCompacts,
      coe_splitCarpetStageCompacts, splitCarpetStage_succ_eq_iUnion n]

/-- The sequence $F^n(\mathbb{Q}) = SC_n$ converges in the Vietoris topology to $\mathbb{SC}$. -/
theorem tendsto_iterate_splitCarpetIFS_top :
    Tendsto (fun n ↦ (hutchinsonOp splitCarpetIFS continuous_splitCarpetIFS)^[n] ⊤)
      atTop (𝓝 splitCarpetCompacts) := by
  have heq : (fun n ↦ (hutchinsonOp splitCarpetIFS continuous_splitCarpetIFS)^[n] ⊤) =
      splitCarpetStageCompacts := funext iterate_hutchinsonOp_splitCarpetIFS_top
  rw [heq]
  exact NonemptyCompacts.tendsto_antitoneInter splitCarpetStageCompacts
    splitCarpetStageCompacts_antitone

private theorem exists_mem_iterate_splitCarpetIFS_singleton (p : SplitSquare) (n : ℕ) :
    ∀ u ∈ ((hutchinsonOp planarCarpetIFS continuous_planarCarpetIFS)^[n] {(p.xIcc, p.yIcc)} :
      Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)),
      ∃ q ∈ ((hutchinsonOp splitCarpetIFS continuous_splitCarpetIFS)^[n] {p} : Set SplitSquare),
        q.xIcc = u.1 ∧ q.yIcc = u.2 ∧ q.sheet = p.sheet := by
  induction n with
  | zero =>
    intro u hu
    rw [Function.iterate_zero_apply] at hu ⊢
    obtain rfl : u = (p.xIcc, p.yIcc) := by simpa using hu
    exact ⟨p, by simp, rfl, rfl, rfl⟩
  | succ n ih =>
    intro u hu
    rw [Function.iterate_succ_apply', SetLike.mem_coe, mem_hutchinsonOp] at hu
    obtain ⟨idx, u', hu', rfl⟩ := hu
    obtain ⟨q', hq', hqx, hqy, hqs⟩ := ih u' hu'
    refine ⟨splitCarpetIFS idx q', ?_, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', SetLike.mem_coe, mem_hutchinsonOp]
      exact ⟨idx, q', hq', rfl⟩
    · ext; simp [hqx]
    · ext; simp [hqy]
    · simp [hqs]

private theorem tendstoLowerVietoris_splitCarpetIFS_singleton (p : SplitSquare) :
    NonemptyCompacts.TendstoLowerVietoris
      (fun n ↦ (hutchinsonOp splitCarpetIFS continuous_splitCarpetIFS)^[n] {p})
      atTop splitCarpetCompacts := by
  refine NonemptyCompacts.tendstoLowerVietoris_of_isTopologicalBasis
    SplitSquare.isTopologicalBasis_basicQ ?_
  rintro _ ⟨a, b, c, d, ha, hab, hb, hc, hcd, hd, rfl⟩ hne
  rw [coe_splitCarpetCompacts, Set.inter_comm] at hne
  obtain ⟨⟨ux, uy⟩, ⟨hux, huy⟩, hucarpet⟩ :=
    inter_planarCarpet_nonempty_of_basicQ_inter_splitCarpet ha hab hb hc hcd hd hne
  let U : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
    (Subtype.val ⁻¹' Set.Ioo a b) ×ˢ (Subtype.val ⁻¹' Set.Ioo c d)
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage continuous_subtype_val).prod
      (isOpen_Ioo.preimage continuous_subtype_val)
  have hu_mem : (⟨ux, ha.trans hux.1.le, hux.2.le.trans hb⟩,
      ⟨uy, hc.trans huy.1.le, huy.2.le.trans hd⟩) ∈ (planarCarpetCompacts : Set _) ∩ U :=
    ⟨mem_planarCarpetCompacts_iff.mpr hucarpet, hux, huy⟩
  have hlow := (NonemptyCompacts.tendsto_iff_upper_and_lower.mp
    (isStrictAttractorFullBasin_planarCarpetIFS {(p.xIcc, p.yIcc)})).2
    U hU_open ⟨_, hu_mem⟩
  refine hlow.mono fun n ⟨u, huG, huU⟩ ↦ ?_
  obtain ⟨q, hqF, hqx, hqy, -⟩ := exists_mem_iterate_splitCarpetIFS_singleton p n u huG
  have hq_x : q.x ∈ Set.Ioo a b := by rw [← q.coe_xIcc, hqx]; exact huU.1
  have hq_y : q.y ∈ Set.Ioo c d := by rw [← q.coe_yIcc, hqy]; exact huU.2
  exact ⟨q, hqF, SplitSquare.mem_basicQ_of_mem_Ioo hq_x hq_y⟩

/-- The split carpet $\mathbb{SC}$ is a strict attractor with full basin of the eight-map IFS
$\mathcal{F} = (\mathbb{Q}; f_{ij} : (i, j) \in \{0, 1, 2\}^2 \setminus \{(1, 1)\})$. -/
theorem isStrictAttractorFullBasin_splitCarpetIFS :
    IsStrictAttractorFullBasin splitCarpetIFS continuous_splitCarpetIFS splitCarpetCompacts := by
  intro K
  obtain ⟨p, hpK⟩ := K.nonempty
  have hLK : ∀ n : ℕ,
      (hutchinsonOp splitCarpetIFS continuous_splitCarpetIFS)^[n] {p} ≤
        (hutchinsonOp splitCarpetIFS continuous_splitCarpetIFS)^[n] K := fun n ↦
    iterate_hutchinsonOp_mono splitCarpetIFS continuous_splitCarpetIFS n
      (NonemptyCompacts.singleton_le_iff.mpr hpK)
  have hKM : ∀ n : ℕ,
      (hutchinsonOp splitCarpetIFS continuous_splitCarpetIFS)^[n] K ≤
        (hutchinsonOp splitCarpetIFS continuous_splitCarpetIFS)^[n] ⊤ := fun n ↦
    iterate_hutchinsonOp_mono splitCarpetIFS continuous_splitCarpetIFS n le_top
  exact NonemptyCompacts.tendsto_of_eventually_le (Eventually.of_forall hLK)
    (Eventually.of_forall hKM) (tendstoLowerVietoris_splitCarpetIFS_singleton p)
    (NonemptyCompacts.tendsto_iff_upper_and_lower.mp tendsto_iterate_splitCarpetIFS_top).1

/-- The split carpet $\mathbb{SC}$ is a strict attractor of the eight-map IFS
$\mathcal{F} = (\mathbb{Q}; f_{ij} : (i, j) \in \{0, 1, 2\}^2 \setminus \{(1, 1)\})$. -/
theorem isStrictAttractor_splitCarpetIFS :
    IsStrictAttractor splitCarpetIFS continuous_splitCarpetIFS splitCarpetCompacts :=
  isStrictAttractorFullBasin_splitCarpetIFS.isStrictAttractor

end Papers.arxiv_2208_14253
