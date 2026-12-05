module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameez Raja, "Degenerations and order of
   graphs realized by finite abelian groups", arXiv:2205.08795 (v1),
   https://arxiv.org/abs/2205.08795. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.BoxMove
import PaperLib.Combinatorics.Young.RowLens
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Threshold Creation Sequences, Degree Diagrams, and Laplacian Spectra

Creation sequences, Ferrers/Young degree diagrams, Merris--Hammer--Kelmans Laplacian spectra,
threshold eigenvalue partitions, and partition majorization for Section 4 of Rameez Raja,
*"Degenerations and order of graphs realized by finite abelian groups"* (`arXiv:2205.08795v1`),
inside `namespace Papers.arxiv_2205_08795`.

## Main declarations
- **Dominating vertices and creation codes**: `IsDominating`, `isDominating_def`,
  `isDominating_iff`, `isIsolated_def`, `isIsolated_iff`, `thresholdOfCode`,
  `instDecidableRelThresholdOfCode`, `thresholdOfCode_def`, `thresholdOfCode_adj`,
  `thresholdOfCode_adj_of_lt`, `isThresholdGraph_thresholdOfCode`,
  `exists_isIsolated_or_isDominating_of_isThresholdGraph`,
  `isThresholdGraph_iff_exists_iso_thresholdOfCode`, `connected_thresholdOfCode_iff`.
- **Young diagram trace and degree diagrams**: `diagramTrace`, `diagramTrace_def`,
  `diagramTrace_eq_card_filter_lt_rowLen`, `diag_mem_iff_lt_diagramTrace`,
  `lt_diagramTrace_iff_lt_rowLen`, `lt_diagramTrace_iff_lt_colLen`, `diagramTrace_transpose`,
  `degreeDiagram`, `degreeDiagram_def`, `rowLens_degreeDiagram`, `degreeDiagram_congr_iso`,
  `colLen_degreeDiagram`, `card_degreeDiagram`, `sum_rowLens_degreeDiagram_eq_transpose`.
- **Degree-diagram uniqueness and subgraph embeddings**:
  `nonempty_iso_of_card_eq_of_degreeDiagram_eq`, `card_eq_rowLen_zero_degreeDiagram_add_one`,
  `nonempty_iso_of_connected_of_degreeDiagram_eq`, `exists_subgraph_emb_iff_transpose_le`.
- **Merris--Hammer--Kelmans Laplacian spectra**: `charpoly_lapMatrix_congr_iso`,
  `spectrum_lapMatrix_congr_iso`, `charpoly_lapMatrix_of_isThresholdGraph`,
  `roots_charpoly_lapMatrix_of_isThresholdGraph`,
  `roots_charpoly_lapMatrix_of_isThresholdGraph_connected`,
  `spectrum_lapMatrix_of_isThresholdGraph`.
- **Threshold eigenvalue partitions and majorization**: `IsThresholdEigenPartition`,
  `isThresholdEigenPartition_def`, `isThresholdEigenPartition_iff`,
  `isThresholdEigenPartition_transpose_degreeDiagram`,
  `isThresholdEigenPartition_iff_exists_connected_thresholdOfCode`, `WeaklyMajorizes`,
  `weaklyMajorizes_def`, `weaklyMajorizes_iff`, `Majorizes`, `majorizes_def`, `majorizes_iff`,
  `dominates_iff_majorizes`, `dominates_iff_boxMoves`, `strictlyDominates_iff_boxMoves`,
  `majorizes_iff_boxMoves`.

## Source correspondence
`Degenerations.tex` (`arXiv:2205.08795v1`, Section 4):
- Lines 410--459: `IsDominating`, `thresholdOfCode`, `degreeDiagram`, `colLen_degreeDiagram`,
  `card_degreeDiagram`, `diagramTrace`, `diagramTrace_transpose`.
- `\label{prp2}` & `\label{thm5}` (lines 463--464, 566--588):
  `nonempty_iso_of_card_eq_of_degreeDiagram_eq`, `nonempty_iso_of_connected_of_degreeDiagram_eq`,
  `exists_subgraph_emb_iff_transpose_le`.
- `\label{thm3}`, `\label{eq1}`--`\label{eq2}` (lines 465--540):
  `spectrum_lapMatrix_of_isThresholdGraph`, `IsThresholdEigenPartition`, `WeaklyMajorizes`,
  `Majorizes`, `dominates_iff_majorizes`, `dominates_iff_boxMoves`,
  `strictlyDominates_iff_boxMoves`.

## Formalization Notes
- `\label{eq2}` (line 510): the total-sum limits $r, s$ in $\sum_{i=1}^r b_i \ge \sum_{i=1}^s a_i$
  are transposed relative to $a = (a_1, \dots, a_r)$ and $b = (b_1, \dots, b_s)$; `WeaklyMajorizes`
  uses `a.sum ≤ b.sum`.
- Formalization note on `\label{prp2}` (lines 463--464): because $\pi(\Gamma)$ omits zero degrees
  (line 451), we state isomorphism both under the paper's standing connectedness convention
  (line 200, `nonempty_iso_of_connected_of_degreeDiagram_eq`) and under equal vertex count
  (`nonempty_iso_of_card_eq_of_degreeDiagram_eq`).
-/

public section

namespace Papers.arxiv_2205_08795

open scoped BigOperators Matrix Polynomial

/-! ### 1. Dominating/isolated vertices, creation sequences, and `IsThresholdGraph` -/

section CreationSequences
open SimpleGraph
variable {V : Type*} {n : ℕ}
/-- A vertex `v` in `G` is *dominating* if it is adjacent to every other vertex `w ≠ v`. -/
def IsDominating (G : SimpleGraph V) (v : V) : Prop := ∀ w : V, w ≠ v → G.Adj v w
theorem isDominating_def (G : SimpleGraph V) (v : V) :
    IsDominating G v = ∀ w : V, w ≠ v → G.Adj v w := (rfl)
@[simp, grind =] theorem isDominating_iff {G : SimpleGraph V} {v : V} :
    IsDominating G v ↔ ∀ w : V, w ≠ v → G.Adj v w := Iff.rfl
/-- Definitional expansion of `SimpleGraph.IsIsolated`. -/
theorem isIsolated_def (G : SimpleGraph V) (v : V) :
    G.IsIsolated v = ∀ w : V, ¬ G.Adj v w := (rfl)
/-- Equivalence form of `SimpleGraph.IsIsolated`. -/
theorem isIsolated_iff {G : SimpleGraph V} {v : V} :
    G.IsIsolated v ↔ ∀ w : V, ¬ G.Adj v w := Iff.rfl
private lemma not_reachable_of_isIsolated {G : SimpleGraph V} {u v : V} (hiso : G.IsIsolated u)
    (hne : u ≠ v) : ¬ G.Reachable u v := by
  rintro ⟨w⟩; cases w with | nil => exact hne rfl | cons hadj _ => exact hiso _ hadj
/-- Threshold graph on `Fin n` generated by a binary creation code `b : Fin n → Bool`. -/
def thresholdOfCode (b : Fin n → Bool) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i < j → b j = true) ∧ (j < i → b i = true)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩; loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Decidable adjacency instance for `thresholdOfCode`. -/
instance instDecidableRelThresholdOfCode (b : Fin n → Bool) :
    DecidableRel (thresholdOfCode b).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ (i < j → b j = true) ∧ (j < i → b i = true)))
theorem thresholdOfCode_def (b : Fin n → Bool) : thresholdOfCode b =
    { Adj := fun i j ↦ i ≠ j ∧ (i < j → b j = true) ∧ (j < i → b i = true)
      symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := (rfl)
@[simp, grind =] theorem thresholdOfCode_adj {b : Fin n → Bool} {i j : Fin n} :
    (thresholdOfCode b).Adj i j ↔ i ≠ j ∧ (i < j → b j = true) ∧ (j < i → b i = true) := Iff.rfl
/-- For `i < j`, `i` and `j` are adjacent in `thresholdOfCode b` iff `b j = true`. -/
theorem thresholdOfCode_adj_of_lt {b : Fin n → Bool} {i j : Fin n} (hij : i < j) :
    (thresholdOfCode b).Adj i j ↔ b j = true :=
  ⟨fun h ↦ h.2.1 hij, fun hb ↦ ⟨hij.ne, fun _ ↦ hb, fun hji ↦ absurd hji hij.asymm⟩⟩
private lemma thresholdOfCode_snoc_adj_castSucc_castSucc (b : Fin n → Bool) (bit : Bool)
    (i j : Fin n) :
    (thresholdOfCode (Fin.snoc b bit)).Adj i.castSucc j.castSucc ↔ (thresholdOfCode b).Adj i j := by
  simp [Fin.castSucc_inj.ne, Fin.castSucc_lt_castSucc_iff]
private lemma thresholdOfCode_snoc_adj_castSucc_last (b : Fin n → Bool) (bit : Bool)
    (i : Fin n) : (thresholdOfCode (Fin.snoc b bit)).Adj i.castSucc (Fin.last n) ↔ bit = true := by
  rw [thresholdOfCode_adj_of_lt (Fin.castSucc_lt_last i), Fin.snoc_last]
private lemma thresholdOfCode_snoc_adj_last_castSucc (b : Fin n → Bool) (bit : Bool)
    (i : Fin n) : (thresholdOfCode (Fin.snoc b bit)).Adj (Fin.last n) i.castSucc ↔ bit = true := by
  rw [adj_comm, thresholdOfCode_snoc_adj_castSucc_last]
/-- Every `thresholdOfCode b` is a threshold graph (weights `± 2 ^ k`, threshold `0`). -/
@[simp] theorem isThresholdGraph_thresholdOfCode (b : Fin n → Bool) :
    (thresholdOfCode b).IsThresholdGraph := by
  let w : Fin n → ℝ := fun k ↦ if b k then (2 : ℝ) ^ k.val else -((2 : ℝ) ^ k.val)
  have hadj_lt {i j : Fin n} (hij : i < j) :
      (thresholdOfCode b).Adj i j ↔ (weightedThresholdGraph w 0).Adj i j := by
    rw [thresholdOfCode_adj_of_lt hij, weightedThresholdGraph_adj]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ i.val := by positivity
    have hpow : (2 : ℝ) ^ i.val < (2 : ℝ) ^ j.val := pow_lt_pow_right₀ (by norm_num) hij
    dsimp only [w]; cases b j <;> cases b i <;>
      simp only [hij.ne, ne_eq, not_false_eq_true, true_and, Bool.false_eq_true, ↓reduceIte,
        true_iff, false_iff, not_lt] <;> linarith
  have heq : thresholdOfCode b = weightedThresholdGraph w 0 := by
    ext i j; rcases lt_trichotomy i j with hij | rfl | hji
    · exact hadj_lt hij
    · simp
    · rw [adj_comm, @adj_comm _ (weightedThresholdGraph w 0)]; exact hadj_lt hji
  exact heq ▸ isThresholdGraph_weightedThresholdGraph w 0
/-- Every finite nonempty threshold graph has either an isolated vertex or a dominating vertex. -/
theorem exists_isIsolated_or_isDominating_of_isThresholdGraph [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsThresholdGraph) :
    ∃ v : V, G.IsIsolated v ∨ IsDominating G v := by
  let _ := Fintype.ofFinite V; obtain ⟨w, t, rfl⟩ := isThresholdGraph_iff.mp hG
  obtain ⟨vmax, -, hmax⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  obtain ⟨vmin, -, hmin⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  by_cases ht : t < w vmin + w vmax
  · exact ⟨vmax, Or.inr fun u hu ↦ ⟨hu.symm, by linarith [hmin u (Finset.mem_univ u)]⟩⟩
  · exact ⟨vmin, Or.inl fun u ⟨_, hlt⟩ ↦ ht (by linarith [hmax u (Finset.mem_univ u)])⟩
private lemma exists_iso_thresholdOfCode_aux :
    ∀ (m : ℕ) {W : Type*} [Fintype W] (G : SimpleGraph W), Fintype.card W = m →
      G.IsThresholdGraph → ∃ b : Fin m → Bool, Nonempty (G ≃g thresholdOfCode b)
  | 0, W, _, _, hcard, _ => by
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Fin.elim0, ⟨⟨Equiv.equivOfIsEmpty W (Fin 0), fun {a} ↦ isEmptyElim a⟩⟩⟩
  | m + 1, W, _, G, hcard, hG => by
    classical
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := exists_isIsolated_or_isDominating_of_isThresholdGraph hG
    let S : Set W := {u : W | u ≠ v₀}
    have hcardS : Fintype.card S = m := by
      change Fintype.card {u : W // u ≠ v₀} = m
      rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ v₀),
        Finset.card_univ, hcard]; rfl
    obtain ⟨b', ⟨e'⟩⟩ := exists_iso_thresholdOfCode_aux m (G.induce S) hcardS (hG.induce S)
    let bit : Bool := decide (IsDominating G v₀)
    have hbit : ∀ u : W, u ≠ v₀ → (G.Adj u v₀ ↔ bit = true) := fun u hu ↦ by
      rcases hv₀ with hiso | hdom
      · simp only [bit, show ¬ IsDominating G v₀ from fun hd ↦ hiso u (hd u hu), decide_false,
          Bool.false_eq_true, iff_false]; exact fun hadj ↦ hiso u hadj.symm
      · simp only [bit, hdom, decide_true, iff_true]; exact (hdom u hu).symm
    let θ : W ≃ Fin (m + 1) :=
      { toFun := fun u ↦ if hu : u = v₀ then Fin.last m else (e' ⟨u, hu⟩).castSucc
        invFun := Fin.lastCases v₀ (fun i ↦ (e'.symm i).1)
        left_inv := fun u ↦ by by_cases hu : u = v₀ <;> simp [hu]
        right_inv := fun i ↦ by cases i using Fin.lastCases with
          | last => simp | cast i => have hi : (e'.symm i).1 ≠ v₀ := (e'.symm i).2; simp [hi] }
    refine ⟨Fin.snoc b' bit, ⟨⟨θ, fun {x y} ↦ ?_⟩⟩⟩
    change (thresholdOfCode (Fin.snoc b' bit)).Adj
      (if hx : x = v₀ then Fin.last m else (e' ⟨x, hx⟩).castSucc)
      (if hy : y = v₀ then Fin.last m else (e' ⟨y, hy⟩).castSucc) ↔ G.Adj x y
    by_cases hx : x = v₀ <;> by_cases hy : y = v₀
    · simp [hx, hy]
    · simp only [hx, hy, ↓reduceDIte, thresholdOfCode_snoc_adj_last_castSucc,
        @adj_comm _ G v₀ y, hbit y hy]
    · simp only [hx, hy, ↓reduceDIte, thresholdOfCode_snoc_adj_castSucc_last, hbit x hx]
    · simp only [hx, hy, ↓reduceDIte, thresholdOfCode_snoc_adj_castSucc_castSucc,
        e'.map_adj_iff]; rfl
/-- A finite graph `G` is threshold iff it is isomorphic to `thresholdOfCode b` for some `b`. -/
theorem isThresholdGraph_iff_exists_iso_thresholdOfCode [Fintype V] {G : SimpleGraph V} :
    G.IsThresholdGraph ↔ ∃ b : Fin (Fintype.card V) → Bool, Nonempty (G ≃g thresholdOfCode b) :=
  ⟨exists_iso_thresholdOfCode_aux (Fintype.card V) G rfl,
    fun ⟨b, ⟨e⟩⟩ ↦ e.isThresholdGraph_iff.mpr (isThresholdGraph_thresholdOfCode b)⟩
/-- `thresholdOfCode b` on `Fin (n + 1)` is connected iff `n = 0` or `b (Fin.last n) = true`. -/
theorem connected_thresholdOfCode_iff {b : Fin (n + 1) → Bool} :
    (thresholdOfCode b).Connected ↔ n = 0 ∨ b (Fin.last n) = true := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · by_cases hn : n = 0; · exact Or.inl hn
    right; by_contra hbf; have hfalse : b (Fin.last n) = false := Bool.eq_false_iff.mpr hbf
    have hiso : (thresholdOfCode b).IsIsolated (Fin.last n) := fun k hk ↦ by
      have hkl : k < Fin.last n := lt_of_le_of_ne (Fin.le_last k) hk.ne.symm
      rw [adj_comm, thresholdOfCode_adj_of_lt hkl, hfalse] at hk; exact Bool.false_ne_true hk
    have hne : Fin.last n ≠ (0 : Fin (n + 1)) := fun h ↦ by
      have := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_zero] at this; omega
    exact not_reachable_of_isIsolated hiso hne (hc.preconnected (Fin.last n) 0)
  · rintro (rfl | hlast); · exact ⟨fun u v ↦ by rw [Fin.eq_zero u, Fin.eq_zero v]⟩
    have hr : ∀ x : Fin (n + 1), (thresholdOfCode b).Reachable x (Fin.last n) := fun x ↦ by
      rcases eq_or_ne x (Fin.last n) with rfl | hne; · exact Reachable.refl _
      exact ((thresholdOfCode_adj_of_lt (lt_of_le_of_ne (Fin.le_last x) hne)).mpr hlast).reachable
    exact ⟨fun u v ↦ (hr u).trans (hr v).symm⟩
end CreationSequences
/-! ### 2. Degree diagrams, conjugate partitions, and Young diagram trace -/
section DiagramTrace
open YoungDiagram
/-- The *trace* `diagramTrace μ` of a Young diagram `μ`, counting diagonal cells `(i, i) ∈ μ`. -/
def diagramTrace (μ : YoungDiagram) : ℕ := (μ.cells.filter fun c ↦ c.1 = c.2).card
theorem diagramTrace_def (μ : YoungDiagram) :
    diagramTrace μ = (μ.cells.filter fun c ↦ c.1 = c.2).card := (rfl)
/-- `diagramTrace μ` equals the number of rows `i < μ.colLen 0` with `i < μ.rowLen i`. -/
theorem diagramTrace_eq_card_filter_lt_rowLen (μ : YoungDiagram) :
    diagramTrace μ = ((Finset.range (μ.colLen 0)).filter fun i ↦ i < μ.rowLen i).card := by
  rw [diagramTrace_def, show (μ.cells.filter fun c ↦ c.1 = c.2) =
      ((Finset.range (μ.colLen 0)).filter fun i ↦ i < μ.rowLen i).image (fun i ↦ (i, i)) by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, mem_cells, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    exact ⟨fun ⟨hij, heq⟩ ↦ ⟨i, ⟨lt_colLen_zero_of_mem hij,
      mem_iff_lt_rowLen.mp (heq.symm ▸ hij)⟩, rfl, heq⟩,
      fun ⟨k, ⟨_, hk⟩, hi, hj⟩ ↦ hi ▸ hj ▸ ⟨mem_iff_lt_rowLen.mpr hk, rfl⟩⟩,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
private theorem filter_lt_rowLen_eq_range_diagramTrace (μ : YoungDiagram) :
    ((Finset.range (μ.colLen 0)).filter fun i ↦ i < μ.rowLen i) =
      Finset.range (diagramTrace μ) := by
  set S := (Finset.range (μ.colLen 0)).filter fun i ↦ i < μ.rowLen i
  have hdown : ∀ j i, j ≤ i → i ∈ S → j ∈ S := fun j i hji hi ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_range] at hi ⊢; have := μ.rowLen_anti j i hji; omega
  have hsub : Finset.range S.card ⊆ S := fun k hk ↦ by
    have hk_lt := Finset.mem_range.mp hk; by_contra hkS
    have hle := Finset.card_le_card (s := S) (t := Finset.range k) fun i hi ↦
      Finset.mem_range.mpr (lt_of_not_ge fun hki ↦ hkS (hdown k i hki hi))
    rw [Finset.card_range] at hle; omega
  rw [← (diagramTrace_eq_card_filter_lt_rowLen μ).symm]
  exact (Finset.eq_of_subset_of_card_le hsub (by simp)).symm
/-- Diagonal membership `(i, i) ∈ μ` holds iff `i < diagramTrace μ`. -/
theorem diag_mem_iff_lt_diagramTrace {μ : YoungDiagram} {i : ℕ} :
    (i, i) ∈ μ ↔ i < diagramTrace μ := by
  rw [← Finset.mem_range, ← filter_lt_rowLen_eq_range_diagramTrace, Finset.mem_filter,
    Finset.mem_range]
  exact ⟨fun h ↦ ⟨lt_colLen_zero_of_mem h, mem_iff_lt_rowLen.mp h⟩,
    fun ⟨_, h⟩ ↦ mem_iff_lt_rowLen.mpr h⟩
/-- Row-length characterization `i < diagramTrace μ ↔ i < μ.rowLen i`. -/
theorem lt_diagramTrace_iff_lt_rowLen {μ : YoungDiagram} {i : ℕ} :
    i < diagramTrace μ ↔ i < μ.rowLen i :=
  diag_mem_iff_lt_diagramTrace.symm.trans mem_iff_lt_rowLen
/-- Column-length characterization `i < diagramTrace μ ↔ i < μ.colLen i`. -/
theorem lt_diagramTrace_iff_lt_colLen {μ : YoungDiagram} {i : ℕ} :
    i < diagramTrace μ ↔ i < μ.colLen i :=
  diag_mem_iff_lt_diagramTrace.symm.trans mem_iff_lt_colLen
private lemma diagramTrace_eq_zero_iff {μ : YoungDiagram} : diagramTrace μ = 0 ↔ μ = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [diagramTrace_def]⟩
  ext ⟨i, j⟩; simp only [mem_cells, notMem_bot, iff_false]; intro hmem
  have := diag_mem_iff_lt_diagramTrace.mp (μ.up_left_mem i.zero_le j.zero_le hmem); omega
/-- Transposing a Young diagram preserves its trace (`tr(Y(d^*)) = tr(Y(d))`). -/
@[simp] theorem diagramTrace_transpose (μ : YoungDiagram) :
    diagramTrace μ.transpose = diagramTrace μ :=
  Finset.card_equiv (Equiv.prodComm ℕ ℕ) fun ⟨_, _⟩ ↦ by simp [eq_comm]
end DiagramTrace
section DegreeDiagram
open SimpleGraph
variable {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂]
/-- Young diagram of decreasingly sorted positive vertex degrees of `G`. -/
def degreeDiagram (G : SimpleGraph V) [DecidableRel G.Adj] : YoungDiagram :=
  YoungDiagram.ofRowLens (((Finset.univ.val.map fun v ↦ G.degree v).filter (0 < ·)).sort (· ≥ ·))
    (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE
theorem degreeDiagram_def (G : SimpleGraph V) [DecidableRel G.Adj] : degreeDiagram G =
    YoungDiagram.ofRowLens (((Finset.univ.val.map fun v ↦ G.degree v).filter (0 < ·)).sort (· ≥ ·))
      (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE := (rfl)
@[simp, grind =] theorem rowLens_degreeDiagram (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeDiagram G).rowLens =
      (((Finset.univ.val.map fun v ↦ G.degree v).filter (0 < ·)).sort (· ≥ ·)) :=
  YoungDiagram.rowLens_ofRowLens_eq_self fun _ hd ↦
    (Multiset.mem_filter.mp ((Multiset.mem_sort (· ≥ ·)).mp hd)).2
private theorem coe_rowLens_degreeDiagram (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((degreeDiagram G).rowLens : Multiset ℕ) =
      (Finset.univ.val.map fun v ↦ G.degree v).filter (0 < ·) := by
  rw [rowLens_degreeDiagram, Multiset.sort_eq]
/-- Graph isomorphisms preserve `degreeDiagram`. -/
theorem degreeDiagram_congr_iso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    degreeDiagram G₁ = degreeDiagram G₂ := by
  have huniv : Finset.univ.val.map e.toEquiv = (Finset.univ : Finset V₂).val := by
    simpa only [Finset.map_val, Equiv.coe_toEmbedding] using
      congrArg Finset.val (Finset.map_univ_equiv e.toEquiv)
  simp only [degreeDiagram_def, show (Finset.univ.val.map fun v ↦ G₁.degree v) =
      (Finset.univ.val.map fun v ↦ G₂.degree v) by
    rw [← huniv, Multiset.map_map]; exact Multiset.map_congr rfl fun v _ ↦ (e.degree_eq v).symm]
/-- The `k`-th column length of `degreeDiagram G` counts vertices of degree `≥ k + 1`. -/
theorem colLen_degreeDiagram (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (degreeDiagram G).colLen k = (Finset.univ.filter fun v : V ↦ k + 1 ≤ G.degree v).card := by
  have hcol : ∀ μ : YoungDiagram, μ.colLen k = ((μ.rowLens : Multiset ℕ).filter (k < ·)).card := by
    intro μ; rw [YoungDiagram.card_filter_coe_rowLens, show
      (Finset.range (μ.colLen 0)).filter (fun i ↦ k < μ.rowLen i) = Finset.range (μ.colLen k) by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, ← YoungDiagram.mem_iff_lt_rowLen,
          ← YoungDiagram.mem_iff_lt_colLen]
        exact ⟨And.right, fun h ↦ ⟨μ.up_left_mem le_rfl k.zero_le h, h⟩⟩, Finset.card_range]
  rw [hcol, coe_rowLens_degreeDiagram, Multiset.filter_filter,
    Multiset.filter_congr (fun d _ ↦ show (k < d ∧ 0 < d) ↔ k + 1 ≤ d by omega),
    Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val]; rfl
/-- The number of cells in `degreeDiagram G` equals `2 * G.edgeFinset.card`. -/
@[simp] theorem card_degreeDiagram (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeDiagram G).card = 2 * G.edgeFinset.card := by
  rw [← YoungDiagram.sum_rowLens_eq_card, ← Multiset.sum_coe, coe_rowLens_degreeDiagram]
  have hzero : ((Finset.univ.val.map fun v ↦ G.degree v).filter fun d ↦ ¬ 0 < d).sum = 0 :=
    Multiset.sum_eq_zero fun x hx ↦ by have := (Multiset.mem_filter.mp hx).2; omega
  have hsum : ((Finset.univ.val.map fun v ↦ G.degree v).filter (0 < ·)).sum =
      (Finset.univ.val.map fun v ↦ G.degree v).sum := by
    conv_rhs => rw [← Multiset.filter_add_not (0 < ·) (Finset.univ.val.map fun v ↦ G.degree v)]
    rw [Multiset.sum_add, hzero, add_zero]
  rw [hsum, ← Finset.sum_eq_multiset_sum, G.sum_degrees_eq_twice_card_edges]
/-- Sum of positive vertex degrees equals sum of conjugate degree partition parts. -/
theorem sum_rowLens_degreeDiagram_eq_transpose (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeDiagram G).rowLens.sum = (degreeDiagram G).transpose.rowLens.sum :=
  (YoungDiagram.sum_rowLens_eq_card _).trans
    ((YoungDiagram.card_transpose _).symm.trans (YoungDiagram.sum_rowLens_eq_card _).symm)
end DegreeDiagram

/-! ### 3. Uniqueness from degree diagrams and subgraph-embedding dominance -/

section ThresholdDegreeCharacterization
open SimpleGraph
variable {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂]
private lemma degree_le_of_weight_le (w : V → ℝ) (t : ℝ)
    [DecidableRel (weightedThresholdGraph w t).Adj] {u v : V} (hw : w v ≤ w u) :
    (weightedThresholdGraph w t).degree v ≤ (weightedThresholdGraph w t).degree u := by
  classical
  let G := weightedThresholdGraph w t; let φ : V → V := fun z ↦ if z = u then v else z
  rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn φ (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ hφ ↦ ?_)
  · simp only [Finset.mem_coe, mem_neighborFinset] at hz ⊢; by_cases hzu : z = u
    · subst hzu; simpa only [φ, ↓reduceIte] using hz.symm
    · simpa only [φ, hzu, ↓reduceIte] using weightedThresholdGraph_neighbor_mono hz hw (Ne.symm hzu)
  · simp only [Finset.mem_coe, mem_neighborFinset] at hz₁ hz₂
    by_cases h1 : z₁ = u <;> by_cases h2 : z₂ = u
    · exact h1.trans h2.symm
    · simp only [φ, h1, h2, ↓reduceIte] at hφ; exact False.elim ((G.loopless.irrefl v) (hφ ▸ hz₂))
    · simp only [φ, h1, h2, ↓reduceIte] at hφ
      exact False.elim ((G.loopless.irrefl v) (hφ.symm ▸ hz₁))
    · simpa only [φ, h1, h2, ↓reduceIte] using hφ
private lemma ofRowLensFin_degree_eq_degreeDiagram (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (σ : Fin n ≃ V) (hanti : Antitone (fun i ↦ G.degree (σ i))) :
    YoungDiagram.ofRowLensFin (fun i ↦ G.degree (σ i)) hanti = degreeDiagram G := by
  rw [← YoungDiagram.transpose_eq_iff]; refine YoungDiagram.rowLen_injective (funext fun k ↦ ?_)
  rw [YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose,
    YoungDiagram.colLen_ofRowLensFin, colLen_degreeDiagram]
  exact Finset.card_equiv σ fun _ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
private lemma exists_antitone_degree_equiv {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsThresholdGraph) : ∃ σ : Fin (Fintype.card V) ≃ V,
      (∀ i : Fin (Fintype.card V), G.degree (σ i) = (degreeDiagram G).rowLen i) ∧
      (∀ i j : Fin (Fintype.card V), i < j →
        (G.Adj (σ i) (σ j) ↔ (i : ℕ) < (degreeDiagram G).rowLen j)) := by
  classical
  obtain ⟨w, t, hGt⟩ := isThresholdGraph_iff.mp hG
  let e₀ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let σ : Fin (Fintype.card V) ≃ V := (Tuple.sort (fun i ↦ -w (e₀ i))).trans e₀
  have hw_anti : Antitone (w ∘ σ) := fun i j hij ↦ by
    have hm := Tuple.monotone_sort (fun k ↦ -w (e₀ k)) hij
    simp only [Function.comp_apply, σ, Equiv.trans_apply] at hm ⊢; linarith
  have hdeg_wt : ∀ v : V, G.degree v = (weightedThresholdGraph w t).degree v := fun v ↦ by
    subst hGt; convert rfl
  have hdeg_anti : Antitone (fun i ↦ G.degree (σ i)) := fun i j hij ↦ by
    dsimp only; rw [hdeg_wt (σ j), hdeg_wt (σ i)]; exact degree_le_of_weight_le w t (hw_anti hij)
  have hdiag := ofRowLensFin_degree_eq_degreeDiagram G σ hdeg_anti
  have hrow : ∀ i : Fin (Fintype.card V), G.degree (σ i) = (degreeDiagram G).rowLen i := fun i ↦ by
    rw [← hdiag, YoungDiagram.rowLen_ofRowLensFin]
  refine ⟨σ, hrow, fun i j hij ↦ ?_⟩
  rw [← hrow j, show G.degree (σ j) =
      (Finset.univ.filter fun k : Fin (Fintype.card V) ↦ G.Adj (σ j) (σ k)).card by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_equiv σ.symm fun v ↦ by simp [mem_neighborFinset]]
  refine ⟨fun hadj ↦ ?_, fun hlt ↦ ?_⟩
  · have hsub : Finset.Iic i ⊆ Finset.univ.filter fun k ↦ G.Adj (σ j) (σ k) := fun k hk ↦ by
      rw [Finset.mem_Iic] at hk; rw [Finset.mem_filter]
      have hadj' : (weightedThresholdGraph w t).Adj (σ i) (σ j) := hGt ▸ hadj
      exact ⟨Finset.mem_univ k, (hGt ▸ weightedThresholdGraph_neighbor_mono hadj' (hw_anti hk)
        (σ.injective.ne (lt_of_le_of_lt hk hij).ne)).symm⟩
    have hle := Finset.card_le_card hsub; rw [Fin.card_Iic] at hle; omega
  · by_contra hnot
    have hsub : (Finset.univ.filter fun k ↦ G.Adj (σ j) (σ k)) ⊆ Finset.Iio i := fun k hk ↦ by
      rw [Finset.mem_filter] at hk; rw [Finset.mem_Iio]; by_contra hge
      have hadj_kj : (weightedThresholdGraph w t).Adj (σ k) (σ j) := hGt ▸ hk.2.symm
      exact hnot (hGt ▸ weightedThresholdGraph_neighbor_mono hadj_kj
        (hw_anti (not_lt.mp hge)) (σ.injective.ne hij.ne))
    have hle := Finset.card_le_card hsub; rw [Fin.card_Iio] at hle; omega
/-- Finite threshold graphs with equal vertex counts and equal degree diagrams are isomorphic. -/
theorem nonempty_iso_of_card_eq_of_degreeDiagram_eq
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hG₁ : G₁.IsThresholdGraph) (hG₂ : G₂.IsThresholdGraph)
    (hcard : Fintype.card V₁ = Fintype.card V₂) (hdeg : degreeDiagram G₁ = degreeDiagram G₂) :
    Nonempty (G₁ ≃g G₂) := by
  obtain ⟨σ₁, -, hadj₁⟩ := exists_antitone_degree_equiv hG₁
  obtain ⟨σ₂, -, hadj₂⟩ := exists_antitone_degree_equiv hG₂
  let c : Fin (Fintype.card V₁) ≃ Fin (Fintype.card V₂) := finCongr hcard
  refine ⟨⟨σ₁.symm.trans (c.trans σ₂), fun {u v} ↦ ?_⟩⟩
  obtain ⟨i, rfl⟩ := σ₁.surjective u; obtain ⟨j, rfl⟩ := σ₁.surjective v
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hadj₂ (c i) (c j) (by simpa [c] using hij), hadj₁ i j hij, hdeg]; rfl
  · simp
  · rw [adj_comm, @adj_comm _ G₁, hadj₂ (c j) (c i) (by simpa [c] using hji), hadj₁ j i hji,
      hdeg]; rfl
/-- Connected finite threshold graphs satisfy `Fintype.card V = (degreeDiagram G).rowLen 0 + 1`. -/
theorem card_eq_rowLen_zero_degreeDiagram_add_one {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) (hc : G.Connected) :
    Fintype.card V = (degreeDiagram G).rowLen 0 + 1 := by
  have : Nonempty V := hc.nonempty
  rcases eq_or_lt_of_le (show 1 ≤ Fintype.card V from Fintype.card_pos) with h1 | hgt
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    have hr0 : (degreeDiagram G).rowLen 0 = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le
      (by rw [colLen_degreeDiagram, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _; simp)
    omega
  · obtain ⟨σ, hrow, hadj⟩ := exists_antitone_degree_equiv hG
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hgt
    let z : Fin (Fintype.card V) := ⟨0, by omega⟩
    have hdom : ∀ j : Fin (Fintype.card V), z < j → G.Adj (σ z) (σ j) := fun j hj ↦ by
      rw [hadj z j hj, ← hrow j]; refine (G.degree_pos (v := σ j)).mpr fun hiso ↦ ?_
      obtain ⟨u, hu⟩ := exists_ne (σ j)
      exact not_reachable_of_isIsolated hiso hu.symm (hc.preconnected (σ j) u)
    have hset : G.neighborFinset (σ z) =
        ((Finset.univ : Finset (Fin (Fintype.card V))).erase z).map σ.toEmbedding := by
      ext u; obtain ⟨j, rfl⟩ := σ.surjective u
      simp only [mem_neighborFinset, Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h hzj ↦ G.loopless.irrefl (σ z) (hzj ▸ h),
        fun hzj ↦ hdom j (lt_of_le_of_ne (Fin.zero_le j) hzj.symm)⟩
    have hdeg_z : G.degree (σ z) = Fintype.card V - 1 := by
      rw [← G.card_neighborFinset_eq_degree, hset, Finset.card_map,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
    have hz := hrow z; change G.degree (σ z) = (degreeDiagram G).rowLen 0 at hz; omega
/-- Two connected finite threshold graphs with equal degree diagrams are isomorphic. -/
theorem nonempty_iso_of_connected_of_degreeDiagram_eq
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hG₁ : G₁.IsThresholdGraph) (hG₂ : G₂.IsThresholdGraph) (hc₁ : G₁.Connected)
    (hc₂ : G₂.Connected) (hdeg : degreeDiagram G₁ = degreeDiagram G₂) : Nonempty (G₁ ≃g G₂) :=
  nonempty_iso_of_card_eq_of_degreeDiagram_eq hG₁ hG₂ (by
    rw [card_eq_rowLen_zero_degreeDiagram_add_one hG₁ hc₁,
      card_eq_rowLen_zero_degreeDiagram_add_one hG₂ hc₂, hdeg]) hdeg
/-- Connected finite threshold `G₁` embeds in `G₂` iff transposed degree diagrams satisfy `≤`. -/
theorem exists_subgraph_emb_iff_transpose_le
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hG₁ : G₁.IsThresholdGraph) (hG₂ : G₂.IsThresholdGraph) (hc₁ : G₁.Connected)
    (hc₂ : G₂.Connected) : (∃ f : V₁ ↪ V₂, ∀ u v : V₁, G₁.Adj u v → G₂.Adj (f u) (f v)) ↔
      (degreeDiagram G₁).transpose ≤ (degreeDiagram G₂).transpose := by
  classical
  refine ⟨?_, fun hle ↦ ?_⟩
  · rintro ⟨f, hf⟩; rw [YoungDiagram.le_iff_forall_rowLen_le]; intro k
    rw [YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose,
      colLen_degreeDiagram, colLen_degreeDiagram]
    have hdeg_le : ∀ u : V₁, G₁.degree u ≤ G₂.degree (f u) := fun u ↦ by
      rw [← G₁.card_neighborFinset_eq_degree, ← G₂.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn f (fun v hv ↦ ?_) f.injective.injOn
      simp only [Finset.mem_coe, mem_neighborFinset] at hv ⊢; exact hf u v hv
    refine Finset.card_le_card_of_injOn f (fun u hu ↦ ?_) f.injective.injOn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.trans (hdeg_le u)
  · have hrow_le := YoungDiagram.le_iff_forall_rowLen_le.mp (YoungDiagram.transpose_le_iff.mp hle)
    have hcard_le : Fintype.card V₁ ≤ Fintype.card V₂ := by
      rw [card_eq_rowLen_zero_degreeDiagram_add_one hG₁ hc₁,
        card_eq_rowLen_zero_degreeDiagram_add_one hG₂ hc₂]
      exact Nat.add_le_add_right (hrow_le 0) 1
    obtain ⟨σ₁, -, hadj₁⟩ := exists_antitone_degree_equiv hG₁
    obtain ⟨σ₂, -, hadj₂⟩ := exists_antitone_degree_equiv hG₂
    let g : Fin (Fintype.card V₁) ↪ Fin (Fintype.card V₂) := Fin.castLEEmb hcard_le
    refine ⟨σ₁.symm.toEmbedding.trans (g.trans σ₂.toEmbedding), fun u v huv ↦ ?_⟩
    obtain ⟨i, rfl⟩ := σ₁.surjective u; obtain ⟨j, rfl⟩ := σ₁.surjective v
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hadj₂ (g i) (g j) (by simpa [g] using hij)).mpr
        (((hadj₁ i j hij).mp huv).trans_le (hrow_le j.val))
    · exact False.elim (G₁.loopless.irrefl _ huv)
    · exact ((hadj₂ (g j) (g i) (by simpa [g] using hji)).mpr
        (((hadj₁ j i hji).mp huv.symm).trans_le (hrow_le i.val))).symm
end ThresholdDegreeCharacterization
/-! ### 4. Merris--Hammer--Kelmans Laplacian spectrum of threshold graphs -/
section ThresholdLaplacianSpectrum
open SimpleGraph
/-- Graph isomorphisms preserve the characteristic polynomial of `SimpleGraph.lapMatrix`. -/
theorem charpoly_lapMatrix_congr_iso {V₁ V₂ R : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] [CommRing R] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    (G₁.lapMatrix R).charpoly = (G₂.lapMatrix R).charpoly := by
  have hre : Matrix.reindex e.toEquiv e.toEquiv (G₁.lapMatrix R) = G₂.lapMatrix R := by
    ext i j; change G₁.lapMatrix R (e.symm i) (e.symm j) = G₂.lapMatrix R i j
    by_cases hij : i = j
    · subst hij; have hdeg := e.degree_eq (e.symm i); rw [e.apply_symm_apply] at hdeg
      simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply, ↓reduceIte,
        adjMatrix_apply, SimpleGraph.irrefl, hdeg]
    · simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply, hij,
        e.symm.injective.ne hij, ↓reduceIte, adjMatrix_apply, e.symm.map_adj_iff]
  rw [← hre, Matrix.charpoly_reindex]
/-- Graph isomorphisms preserve `spectrum ℝ (G.lapMatrix ℝ)`. -/
theorem spectrum_lapMatrix_congr_iso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    spectrum ℝ (G₁.lapMatrix ℝ) = spectrum ℝ (G₂.lapMatrix ℝ) := by
  ext r; simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_lapMatrix_congr_iso e]
private lemma charpoly_eq_prod_of_orthogonal_eigenvectors {m : ℕ} [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → (Fin m → ℝ)) (lam : Fin m → ℝ)
    (hne : ∀ k : Fin m, v k ≠ 0) (horth : Pairwise fun j k ↦ dotProduct (v j) (v k) = 0)
    (heig : ∀ k : Fin m, A *ᵥ v k = lam k • v k) :
    A.charpoly = ∏ k : Fin m, (Polynomial.X - Polynomial.C (lam k)) := by
  classical
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have hdot : dotProduct (∑ j : Fin m, c j • v j) (v k) = 0 := by rw [hc, zero_dotProduct]
    rw [sum_dotProduct, Finset.sum_eq_single k
      (fun j _ hjk ↦ by rw [smul_dotProduct, horth hjk, smul_zero])
      (fun hk ↦ absurd (Finset.mem_univ k) hk), smul_dotProduct, smul_eq_mul] at hdot
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hne k)
    have hpos : 0 < dotProduct (v k) (v k) := lt_of_lt_of_le (mul_self_pos.mpr hi)
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v k j)) (Finset.mem_univ i))
    exact (mul_eq_zero.mp hdot).resolve_right hpos.ne'
  let u : Module.Basis (Fin m) ℝ (Fin m → ℝ) := Module.Basis.mk hli
    (hli.span_eq_top_of_card_eq_finrank (by simp [Module.finrank_fintype_fun_eq_card])).ge
  have hu : ∀ k : Fin m, u k = v k := congrFun (Module.Basis.coe_mk hli _)
  have hmat : LinearMap.toMatrix u u A.mulVecLin = Matrix.diagonal lam := by
    ext i j; rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, hu j, heig j, ← hu j, map_smul,
      u.repr_self, Finsupp.smul_single', mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [← Matrix.charpoly_mulVecLin, ← LinearMap.charpoly_toMatrix A.mulVecLin u, hmat,
    Matrix.charpoly_diagonal]
private lemma lapMatrix_mulVec_eq_sum_ite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (vec : V → ℝ) :
    (G.lapMatrix ℝ *ᵥ vec) x = ∑ y : V, if G.Adj x y then vec x - vec y else 0 := by
  rw [G.lapMatrix_mulVec_apply' x vec, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext y; simp [mem_neighborFinset]) fun _ _ ↦ rfl
private lemma degree_thresholdOfCode_snoc_castSucc {n : ℕ} (b : Fin n → Bool) (bit : Bool)
    (i : Fin n) : (thresholdOfCode (Fin.snoc b bit)).degree i.castSucc =
      (thresholdOfCode b).degree i + (if bit then 1 else 0) := by
  have h1 := (thresholdOfCode (Fin.snoc b bit)).degree_eq_sum_if_adj (R := ℕ) i.castSucc
  have h2 := (thresholdOfCode b).degree_eq_sum_if_adj (R := ℕ) i
  simp only [Nat.cast_id] at h1 h2; rw [h1, h2, Fin.sum_univ_castSucc]
  simp only [thresholdOfCode_snoc_adj_castSucc_castSucc, thresholdOfCode_snoc_adj_castSucc_last]
private lemma degree_thresholdOfCode_snoc_last {n : ℕ} (b : Fin n → Bool) (bit : Bool) :
    (thresholdOfCode (Fin.snoc b bit)).degree (Fin.last n) = if bit then n else 0 := by
  have h1 := (thresholdOfCode (Fin.snoc b bit)).degree_eq_sum_if_adj (R := ℕ) (Fin.last n)
  simp only [Nat.cast_id] at h1; rw [h1, Fin.sum_univ_castSucc]
  simp only [thresholdOfCode_snoc_adj_last_castSucc, SimpleGraph.irrefl, ↓reduceIte, add_zero]
  cases bit <;> simp
private lemma colLen_degreeDiagram_thresholdOfCode_snoc_false {n : ℕ} (b : Fin n → Bool) (k : ℕ) :
    (degreeDiagram (thresholdOfCode (Fin.snoc b false))).colLen k =
      (degreeDiagram (thresholdOfCode b)).colLen k := by
  rw [colLen_degreeDiagram, colLen_degreeDiagram, show (Finset.univ.filter fun v : Fin (n + 1) ↦
      k + 1 ≤ (thresholdOfCode (Fin.snoc b false)).degree v) =
      (Finset.univ.filter fun i : Fin n ↦ k + 1 ≤ (thresholdOfCode b).degree i).map
        Fin.castSuccEmb by
    ext v; cases v using Fin.lastCases <;>
      simp [degree_thresholdOfCode_snoc_last, degree_thresholdOfCode_snoc_castSucc],
    Finset.card_map]
private lemma colLen_zero_degreeDiagram_thresholdOfCode_snoc_true {n : ℕ}
    (b : Fin (n + 1) → Bool) :
    (degreeDiagram (thresholdOfCode (Fin.snoc b true))).colLen 0 = n + 2 := by
  rw [colLen_degreeDiagram, show (Finset.univ.filter fun v : Fin (n + 2) ↦
      1 ≤ (thresholdOfCode (Fin.snoc b true)).degree v) = Finset.univ by
    ext v; cases v using Fin.lastCases <;>
      simp [degree_thresholdOfCode_snoc_last, degree_thresholdOfCode_snoc_castSucc],
    Finset.card_univ, Fintype.card_fin]
private lemma colLen_succ_degreeDiagram_thresholdOfCode_snoc_true {n : ℕ} (b : Fin (n + 1) → Bool)
    (k : ℕ) (hk : k < n) : (degreeDiagram (thresholdOfCode (Fin.snoc b true))).colLen (k + 1) =
      (degreeDiagram (thresholdOfCode b)).colLen k + 1 := by
  rw [colLen_degreeDiagram, colLen_degreeDiagram, show (Finset.univ.filter fun v : Fin (n + 2) ↦
      k + 2 ≤ (thresholdOfCode (Fin.snoc b true)).degree v) = insert (Fin.last (n + 1))
        ((Finset.univ.filter fun i : Fin (n + 1) ↦ k + 1 ≤ (thresholdOfCode b).degree i).map
          Fin.castSuccEmb) by
    ext v; cases v using Fin.lastCases with
    | last =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, degree_thresholdOfCode_snoc_last,
        ↓reduceIte, Finset.mem_insert, true_or, iff_true]; omega
    | cast i =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.castSucc_ne_last, false_or, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj,
        exists_eq_right, degree_thresholdOfCode_snoc_castSucc, ↓reduceIte]; omega,
    Finset.card_insert_of_notMem (by simp), Finset.card_map]
private lemma exists_eigenbasis_thresholdOfCode :
    ∀ (n : ℕ) (b : Fin (n + 1) → Bool),
      ∃ (v : Fin (n + 1) → Fin (n + 1) → ℝ) (lam : Fin (n + 1) → ℕ),
        v 0 = 1 ∧ lam 0 = 0 ∧ (∀ k, v k ≠ 0) ∧ (Pairwise fun j k ↦ dotProduct (v j) (v k) = 0) ∧
        (∀ k, (thresholdOfCode b).lapMatrix ℝ *ᵥ v k = (lam k : ℝ) • v k) ∧
        (∏ k : Fin (n + 1), (Polynomial.X - Polynomial.C (lam k : ℝ))) =
          Polynomial.X * ∏ j : Fin n,
            (Polynomial.X - Polynomial.C ((degreeDiagram (thresholdOfCode b)).colLen j : ℝ))
  | 0, b => ⟨fun _ ↦ 1, fun _ ↦ 0, rfl, rfl, fun _ h ↦ one_ne_zero (congrFun h 0),
      fun i j hij ↦ absurd (Fin.eq_zero i ▸ (Fin.eq_zero j).symm) hij,
      fun _ ↦ by simpa using (thresholdOfCode b).lapMatrix_mulVec_one_eq_zero ℝ, by simp⟩
  | m + 1, b => by
    let b' := Fin.init b; let bit := b (Fin.last (m + 1))
    rw [show b = Fin.snoc b' bit from (Fin.snoc_init_self b).symm]
    obtain ⟨u, μ, hu0, hμ0, hune, huorth, hueig, huprod⟩ := exists_eigenbasis_thresholdOfCode m b'
    have hsum0 : ∀ k : Fin (m + 1), k ≠ 0 → (∑ i : Fin (m + 1), u k i) = 0 := fun k hk ↦ by
      have h0 : dotProduct (u k) (u 0) = 0 := huorth hk
      rw [hu0] at h0; simpa [dotProduct] using h0
    let v : Fin (m + 2) → Fin (m + 2) → ℝ := Fin.lastCases
      (fun x ↦ if x = Fin.last (m + 1) then ((m + 1 : ℕ) : ℝ) else -1)
      (fun k ↦ if k = 0 then 1 else Fin.snoc (u k) 0)
    let lam : Fin (m + 2) → ℕ := Fin.lastCases (if bit then m + 2 else 0)
      (fun k ↦ if k = 0 then 0 else μ k + (if bit then 1 else 0))
    have hv0 : v 0 = 1 := by
      rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl]
      dsimp only [v]; rw [Fin.lastCases_castSucc]; simp
    have hlam0 : lam 0 = 0 := by
      rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl]
      dsimp only [lam]; rw [Fin.lastCases_castSucc]; simp
    have hlast_orth : ∀ k : Fin (m + 1), dotProduct (v k.castSucc) (v (Fin.last (m + 1))) = 0 :=
      fun k ↦ by
      simp only [v, Fin.lastCases_castSucc, Fin.lastCases_last, dotProduct]
      rw [Fin.sum_univ_castSucc]; simp only [Fin.castSucc_ne_last, ↓reduceIte]
      by_cases hk : k = 0 <;> simp [hk, Finset.sum_const, Fintype.card_fin,
        Finset.sum_neg_distrib, hsum0]
    refine ⟨v, lam, hv0, hlam0, ?_, ?_, ?_, ?_⟩
    · intro k; cases k using Fin.lastCases with
      | last =>
        intro h; have hl := congrFun h (Fin.last (m + 1))
        simp only [v, Fin.lastCases_last, ↓reduceIte, Pi.zero_apply, Nat.cast_eq_zero] at hl
        omega
      | cast k₀ =>
        simp only [v, Fin.lastCases_castSucc]; by_cases hk₀ : k₀ = 0
        · simp only [hk₀, ↓reduceIte]; exact fun h ↦ one_ne_zero (congrFun h 0)
        · simp only [hk₀, ↓reduceIte]; intro h; obtain ⟨i, hi⟩ := Function.ne_iff.mp (hune k₀)
          exact hi (by simpa using congrFun h i.castSucc)
    · have hlt_orth : ∀ {j k : Fin (m + 2)}, j < k → dotProduct (v j) (v k) = 0 := by
        intro j k hjk; cases k using Fin.lastCases with
        | last =>
          cases j using Fin.lastCases with
          | last => exact absurd hjk (lt_irrefl _) | cast j₀ => exact hlast_orth j₀
        | cast k₀ =>
          cases j using Fin.lastCases with
          | last => exact absurd hjk (not_lt.mpr (Fin.le_last _))
          | cast j₀ =>
            have hjlt : j₀ < k₀ := Fin.castSucc_lt_castSucc_iff.mp hjk
            have hk₀ : k₀ ≠ 0 := by rintro rfl; exact not_lt_of_ge (Fin.zero_le j₀) hjlt
            simp only [v, Fin.lastCases_castSucc, dotProduct]; rw [Fin.sum_univ_castSucc]
            by_cases hj₀ : j₀ = 0; · simp [hj₀, hk₀, hsum0 k₀ hk₀]
            have hij : dotProduct (u j₀) (u k₀) = 0 := huorth hjlt.ne
            simpa [hj₀, hk₀, dotProduct] using hij
      intro j k hjk; rcases lt_trichotomy j k with hlt | rfl | hgt
      · exact hlt_orth hlt
      · exact absurd rfl hjk
      · exact (dotProduct_comm _ _).trans (hlt_orth hgt)
    · intro k; cases k using Fin.lastCases with
      | last =>
        simp only [v, lam, Fin.lastCases_last]; ext x
        rw [lapMatrix_mulVec_eq_sum_ite, Fin.sum_univ_castSucc]
        simp only [Pi.smul_apply, smul_eq_mul, Fin.castSucc_ne_last, ↓reduceIte]
        cases x using Fin.lastCases with
        | last =>
          simp only [thresholdOfCode_snoc_adj_last_castSucc, SimpleGraph.irrefl, ↓reduceIte,
            add_zero]; cases bit <;> simp [Finset.sum_const, Fintype.card_fin]; ring
        | cast i =>
          simp only [Fin.castSucc_ne_last, ↓reduceIte, thresholdOfCode_snoc_adj_castSucc_castSucc,
            thresholdOfCode_snoc_adj_castSucc_last, sub_self, ite_self, Finset.sum_const_zero,
            zero_add]; cases bit <;> simp; ring
      | cast k₀ =>
        by_cases hk₀ : k₀ = 0
        · subst hk₀; rw [show v (0 : Fin (m + 1)).castSucc = 1 from hv0,
            show lam (0 : Fin (m + 1)).castSucc = 0 from hlam0]
          simpa using (thresholdOfCode (Fin.snoc b' bit)).lapMatrix_mulVec_one_eq_zero ℝ
        · simp only [v, lam, Fin.lastCases_castSucc, hk₀, ↓reduceIte]; ext x
          rw [lapMatrix_mulVec_eq_sum_ite, Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul]
          cases x using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last, thresholdOfCode_snoc_adj_last_castSucc, SimpleGraph.irrefl,
              ↓reduceIte, zero_sub, add_zero, mul_zero]
            cases bit <;> simp [Finset.sum_neg_distrib, hsum0 k₀ hk₀]
          | cast i =>
            have ih_i := congrFun (hueig k₀) i
            rw [lapMatrix_mulVec_eq_sum_ite, Pi.smul_apply, smul_eq_mul] at ih_i
            simp only [Fin.snoc_castSucc, thresholdOfCode_snoc_adj_castSucc_castSucc,
              thresholdOfCode_snoc_adj_castSucc_last, sub_zero, ih_i]
            cases bit <;> simp; ring
    · rw [Fin.prod_univ_castSucc]; simp only [lam, Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [Fin.prod_univ_succ]; simp only [↓reduceIte, Nat.cast_zero, map_zero, sub_zero,
        Fin.succ_ne_zero]
      rw [Fin.prod_univ_succ, hμ0, Nat.cast_zero, map_zero, sub_zero] at huprod
      have ih_c := mul_left_cancel₀ Polynomial.X_ne_zero huprod
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_zero, map_zero, sub_zero]
        have hcol_m : (degreeDiagram (thresholdOfCode b')).colLen m = 0 := by
          rw [colLen_degreeDiagram, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _
          have hlt := (thresholdOfCode b').degree_lt_card_verts i
          rw [Fintype.card_fin] at hlt; omega
        rw [ih_c, Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last,
          colLen_degreeDiagram_thresholdOfCode_snoc_false, hcol_m, Nat.cast_zero, map_zero,
          sub_zero]; ring
      · simp only [↓reduceIte]
        have hshift : (∏ x : Fin m, (Polynomial.X - Polynomial.C ((μ x.succ + 1 : ℕ) : ℝ))) =
            ∏ j : Fin m, (Polynomial.X -
              Polynomial.C (((degreeDiagram (thresholdOfCode b')).colLen j + 1 : ℕ) : ℝ)) := by
          have hc := congrArg (fun p : ℝ[X] ↦ p.comp (Polynomial.X - 1)) ih_c
          rw [Polynomial.prod_comp, Polynomial.prod_comp] at hc
          simpa [sub_sub, add_comm] using hc
        rw [hshift, Fin.prod_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ,
          colLen_zero_degreeDiagram_thresholdOfCode_snoc_true]
        rw [Finset.prod_congr rfl fun (i : Fin m) _ ↦ (show Polynomial.X - Polynomial.C
            ((degreeDiagram (thresholdOfCode (Fin.snoc b' true))).colLen (i.val + 1) : ℝ) =
            Polynomial.X - Polynomial.C
              (((degreeDiagram (thresholdOfCode b')).colLen i + 1 : ℕ) : ℝ) by
          rw [colLen_succ_degreeDiagram_thresholdOfCode_snoc_true b' i.val i.isLt])]; ring
private lemma rowLen_zero_degreeDiagram_lt_card {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (degreeDiagram G).rowLen 0 < Fintype.card V := by
  rcases Nat.eq_zero_or_pos ((degreeDiagram G).rowLen 0) with h0 | hpos
  · rw [h0]; exact Fintype.card_pos
  · have hlen : 0 < (degreeDiagram G).rowLens.length := by
      rw [YoungDiagram.length_rowLens]
      exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
    have hmem : (degreeDiagram G).rowLen 0 ∈ (degreeDiagram G).rowLens := by
      rw [← YoungDiagram.get_rowLens (h := hlen)]; exact List.getElem_mem hlen
    rw [rowLens_degreeDiagram, Multiset.mem_sort, Multiset.mem_filter, Multiset.mem_map] at hmem
    rcases hmem with ⟨⟨v, -, hdv⟩, -⟩; rw [← hdv]; exact G.degree_lt_card_verts v
private lemma prod_range_rowLen_eq (μ : YoungDiagram) {n : ℕ} (hn : μ.colLen 0 ≤ n) :
    (∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (μ.rowLen j : ℝ))) =
      Polynomial.X ^ (n - μ.rowLens.length) *
        ((μ.rowLens.map fun d : ℕ ↦ Polynomial.X - Polynomial.C (d : ℝ)).prod) := by
  rw [YoungDiagram.length_rowLens]; induction n, hn using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, pow_zero, one_mul, YoungDiagram.rowLens, List.map_map]
    have hl : ∀ m : ℕ, (((List.range m).map fun j ↦
        Polynomial.X - Polynomial.C (μ.rowLen j : ℝ)).prod) =
        ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (μ.rowLen j : ℝ)) := fun m ↦ by
      induction m with | zero => simp | succ m ihm =>
        rw [List.range_succ, List.map_append, List.prod_append, ihm, Finset.prod_range_succ]; simp
    exact (hl (μ.colLen 0)).symm
  | succ k hle ih =>
    rw [Finset.prod_range_succ, ih, YoungDiagram.rowLen_eq_zero_of_colLen_le hle, Nat.cast_zero,
      map_zero, sub_zero, show k + 1 - μ.colLen 0 = (k - μ.colLen 0) + 1 by omega, pow_succ]; ring
section GraphSpectrum
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
/-- **Merris--Hammer--Kelmans characteristic polynomial** of a finite threshold graph
Laplacian. -/
theorem charpoly_lapMatrix_of_isThresholdGraph (hG : G.IsThresholdGraph) :
    (G.lapMatrix ℝ).charpoly =
      Polynomial.X ^ (Fintype.card V - (degreeDiagram G).transpose.rowLens.length) *
        (((degreeDiagram G).transpose.rowLens.map fun d : ℕ ↦
          Polynomial.X - Polynomial.C (d : ℝ)).prod) := by
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · have hbt : (⊥ : YoungDiagram).transpose = ⊥ := by ext c; simp
    have hdiag0 : degreeDiagram G = ⊥ := by
      apply YoungDiagram.rowLen_injective; ext i
      rw [← YoungDiagram.getD_rowLens, rowLens_degreeDiagram]; simp
    simp [Fintype.card_eq_zero, hdiag0, hbt, YoungDiagram.rowLens, Matrix.charpoly]
  · obtain ⟨b, ⟨e⟩⟩ := isThresholdGraph_iff_exists_iso_thresholdOfCode.mp hG
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := V)).ne'
    let c : Fin (Fintype.card V) ≃ Fin (n + 1) := finCongr hn; let b' := b ∘ c.symm
    let e' : G ≃g thresholdOfCode b' := e.trans ⟨c, fun {i j} ↦ by
      simp only [thresholdOfCode_adj, c.injective.ne_iff, b', Function.comp_apply,
        c.symm_apply_apply]; rfl⟩
    obtain ⟨v, lam, -, -, hvne, hvorth, hveig, hvprod⟩ := exists_eigenbasis_thresholdOfCode n b'
    set E := degreeDiagram (thresholdOfCode b'); set D := E.transpose
    rw [charpoly_lapMatrix_congr_iso e', degreeDiagram_congr_iso e', hn,
      charpoly_eq_prod_of_orthogonal_eigenvectors _ v (fun k ↦ (lam k : ℝ)) hvne hvorth hveig,
      hvprod, Fin.prod_univ_eq_prod_range
        (fun j : ℕ ↦ Polynomial.X - Polynomial.C (E.colLen j : ℝ)) n]
    have hr_lt : D.colLen 0 ≤ n := by
      rw [YoungDiagram.colLen_transpose]
      have hlt := rowLen_zero_degreeDiagram_lt_card (thresholdOfCode b')
      rw [Fintype.card_fin] at hlt; change E.rowLen 0 < n + 1 at hlt; omega
    have hlen_le : D.rowLens.length ≤ n := by rwa [YoungDiagram.length_rowLens]
    rw [Finset.prod_congr rfl fun j _ ↦ (show Polynomial.X - Polynomial.C (E.colLen j : ℝ) =
        Polynomial.X - Polynomial.C (D.rowLen j : ℝ) by rw [YoungDiagram.rowLen_transpose]),
      prod_range_rowLen_eq D hr_lt,
      show n + 1 - D.rowLens.length = 1 + (n - D.rowLens.length) by omega, pow_add, pow_one]; ring
/-- **Laplacian eigenvalue multiset** of a finite threshold graph `G`. -/
theorem roots_charpoly_lapMatrix_of_isThresholdGraph (hG : G.IsThresholdGraph) :
    (G.lapMatrix ℝ).charpoly.roots =
      Multiset.replicate (Fintype.card V - (degreeDiagram G).transpose.rowLens.length) (0 : ℝ) +
        ((degreeDiagram G).transpose.rowLens.map (Nat.cast : ℕ → ℝ) : Multiset ℝ) := by
  rw [charpoly_lapMatrix_of_isThresholdGraph hG]
  set k := Fintype.card V - (degreeDiagram G).transpose.rowLens.length
  set L : List ℝ := (degreeDiagram G).transpose.rowLens.map (Nat.cast : ℕ → ℝ)
  rw [show (((degreeDiagram G).transpose.rowLens.map fun d : ℕ ↦
      Polynomial.X - Polynomial.C (d : ℝ)).prod) =
      ((L : Multiset ℝ).map fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod by
    simp [L, List.map_map, Function.comp_def]]
  have hne1 : (Polynomial.X ^ k : ℝ[X]) ≠ 0 := pow_ne_zero k Polynomial.X_ne_zero
  have hne2 : (((L : Multiset ℝ).map fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod) ≠ 0 := by
    rw [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]; rintro ⟨a, -, ha⟩
    exact Polynomial.X_sub_C_ne_zero a ha
  rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_pow,
    Polynomial.roots_multiset_prod_X_sub_C, Multiset.nsmul_singleton]
/-- Connected threshold Laplacian eigenvalues equal
`0 ::ₘ (degreeDiagram G).transpose.rowLens`. -/
theorem roots_charpoly_lapMatrix_of_isThresholdGraph_connected (hG : G.IsThresholdGraph)
    (hc : G.Connected) : (G.lapMatrix ℝ).charpoly.roots =
      0 ::ₘ ((degreeDiagram G).transpose.rowLens.map (Nat.cast : ℕ → ℝ) : Multiset ℝ) := by
  rw [roots_charpoly_lapMatrix_of_isThresholdGraph hG,
    card_eq_rowLen_zero_degreeDiagram_add_one hG hc,
    YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose]; simp
/-- **Merris--Hammer--Kelmans Laplacian spectrum** of a finite nonempty threshold graph. -/
theorem spectrum_lapMatrix_of_isThresholdGraph [Nonempty V] (hG : G.IsThresholdGraph) :
    spectrum ℝ (G.lapMatrix ℝ) = {0} ∪ {(d : ℝ) | d ∈ (degreeDiagram G).transpose.rowLens} := by
  have hlen_lt : (degreeDiagram G).transpose.rowLens.length < Fintype.card V := by
    rw [YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose]
    exact rowLen_zero_degreeDiagram_lt_card G
  ext x; rw [Matrix.mem_spectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots
    (G.lapMatrix ℝ).charpoly_monic.ne_zero, roots_charpoly_lapMatrix_of_isThresholdGraph hG]
  simp only [Multiset.mem_add, Multiset.mem_replicate, ne_eq, Multiset.mem_coe, List.mem_map,
    Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  exact or_congr ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨by omega, hx⟩⟩ Iff.rfl
end GraphSpectrum
end ThresholdLaplacianSpectrum
/-! ### 5. Threshold eigenvalue partitions and majorization -/
section ThresholdEigenPartition
open SimpleGraph YoungDiagram
/-- Threshold eigenvalue partition (`π.rowLen i = π.transpose.rowLen i + 1` for
`i < diagramTrace π`). -/
def IsThresholdEigenPartition (π : YoungDiagram) : Prop :=
  ∀ i < diagramTrace π, π.rowLen i = π.transpose.rowLen i + 1
theorem isThresholdEigenPartition_def (π : YoungDiagram) :
    IsThresholdEigenPartition π =
      ∀ i < diagramTrace π, π.rowLen i = π.transpose.rowLen i + 1 := (rfl)
@[simp, grind =] theorem isThresholdEigenPartition_iff {π : YoungDiagram} :
    IsThresholdEigenPartition π ↔
      ∀ i < diagramTrace π, π.rowLen i = π.transpose.rowLen i + 1 := Iff.rfl
/-- For any finite threshold graph `G`,
`IsThresholdEigenPartition (degreeDiagram G).transpose`. -/
theorem isThresholdEigenPartition_transpose_degreeDiagram {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsThresholdGraph) :
    IsThresholdEigenPartition (degreeDiagram G).transpose := by
  classical
  intro i hi; rw [diagramTrace_transpose] at hi
  rw [rowLen_transpose, transpose_transpose]
  obtain ⟨σ, hrow, hadj⟩ := exists_antitone_degree_equiv hG
  have hi_row : i < (degreeDiagram G).rowLen i := lt_diagramTrace_iff_lt_rowLen.mp hi
  have hi_card : i < Fintype.card V := lt_of_lt_of_le (lt_diagramTrace_iff_lt_colLen.mp hi)
    (((degreeDiagram G).colLen_anti 0 i i.zero_le).trans ((colLen_degreeDiagram G 0).trans_le
      ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)))
  let i₀ : Fin (Fintype.card V) := ⟨i, hi_card⟩
  have hcol_c : (degreeDiagram G).colLen i =
      (Finset.univ.filter
        fun k : Fin (Fintype.card V) ↦ i < (degreeDiagram G).rowLen k).card := by
    rw [colLen_degreeDiagram]; refine Finset.card_equiv σ.symm fun v ↦ ?_
    obtain ⟨k, rfl⟩ := σ.surjective v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply, hrow k]
    omega
  have hrow_c : (degreeDiagram G).rowLen i =
      (Finset.univ.filter fun k : Fin (Fintype.card V) ↦ G.Adj (σ i₀) (σ k)).card := by
    rw [show (degreeDiagram G).rowLen i = G.degree (σ i₀) from (hrow i₀).symm,
      ← G.card_neighborFinset_eq_degree]
    exact Finset.card_equiv σ.symm fun v ↦ by simp [mem_neighborFinset]
  rw [hcol_c, hrow_c, show
      (Finset.univ.filter fun k : Fin (Fintype.card V) ↦ i < (degreeDiagram G).rowLen k) =
      insert i₀ (Finset.univ.filter fun k : Fin (Fintype.card V) ↦ G.Adj (σ i₀) (σ k)) by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rcases lt_trichotomy k i₀ with hlt | rfl | hgt
    · have hk_lt_i : k.val < i := hlt
      exact ⟨fun _ ↦ Or.inr (((hadj k i₀ hlt).mpr (lt_trans hk_lt_i hi_row)).symm),
        fun _ ↦ lt_of_lt_of_le hi_row ((degreeDiagram G).rowLen_anti k.val i hk_lt_i.le)⟩
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ show i < (degreeDiagram G).rowLen i from hi_row⟩
    · simp only [hgt.ne', false_or]; exact (hadj i₀ k hgt).symm,
    Finset.card_insert_of_notMem (by simp)]
private lemma eq_of_forall_lt_iff {a b : ℕ} (h : ∀ k, k < a ↔ k < b) : a = b :=
  le_antisymm (not_lt.mp fun hlt ↦ (lt_irrefl b) ((h b).mp hlt))
    (not_lt.mp fun hlt ↦ (lt_irrefl a) ((h a).mpr hlt))
private lemma exists_padFalse_le {k m : ℕ} (hkm : k ≤ m) (b₀ : Fin (k + 1) → Bool) :
    ∃ b' : Fin (m + 1) → Bool, degreeDiagram (thresholdOfCode b') =
      degreeDiagram (thresholdOfCode b₀) := by
  induction m, hkm using Nat.le_induction with
  | base => exact ⟨b₀, rfl⟩
  | succ c _ ih =>
    obtain ⟨b₁, hb₁⟩ := ih; refine ⟨Fin.snoc b₁ false, ?_⟩
    rw [← hb₁, ← transpose_eq_iff]; refine rowLen_injective (funext fun r ↦ ?_)
    rw [rowLen_transpose, rowLen_transpose]
    exact colLen_degreeDiagram_thresholdOfCode_snoc_false b₁ r
private lemma exists_connected_thresholdOfCode_of_trace :
    ∀ (t : ℕ) (π : YoungDiagram), diagramTrace π = t → IsThresholdEigenPartition π →
      ∃ (n : ℕ) (b : Fin (n + 1) → Bool), (thresholdOfCode b).Connected ∧
        (degreeDiagram (thresholdOfCode b)).transpose = π
  | 0, π, ht, _ => by
    have hbot := diagramTrace_eq_zero_iff.mp ht; subst hbot
    refine ⟨0, fun _ ↦ false, connected_thresholdOfCode_iff.mpr (Or.inl rfl),
      rowLen_injective (funext fun r ↦ ?_)⟩
    rw [rowLen_transpose, rowLen_bot, colLen_degreeDiagram, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]; intro v _ _
    have hlt := (thresholdOfCode (fun _ : Fin (0 + 1) ↦ false)).degree_lt_card_verts v
    rw [Fintype.card_fin] at hlt; omega
  | t + 1, π, ht, hπ => by
    have h0_lt : 0 < diagramTrace π := by omega
    have hcol0_pos : 0 < π.colLen 0 := lt_diagramTrace_iff_lt_colLen.mp h0_lt
    have hrow0_eq : π.rowLen 0 = π.colLen 0 + 1 := by simpa using hπ 0 h0_lt
    set m := π.colLen 0 - 1
    have hanti_p : Antitone (fun i : Fin m ↦ π.rowLen (i.val + 1) - 1) := fun a b hab ↦
      Nat.sub_le_sub_right (π.rowLen_anti _ _ (Nat.add_le_add_right hab 1)) 1
    let π' := ofRowLensFin (fun i : Fin m ↦ π.rowLen (i.val + 1) - 1) hanti_p
    have hrow_p : ∀ i : ℕ, π'.rowLen i = π.rowLen (i + 1) - 1 := fun i ↦ by
      by_cases hi : i < m; · exact rowLen_ofRowLensFin _ hanti_p ⟨i, hi⟩
      rw [rowLen_ofRowLensFin_eq_zero_of_le _ hanti_p (Nat.not_lt.mp hi),
        rowLen_eq_zero_of_colLen_le (by omega)]
    have hmem_p : ∀ i j : ℕ, (i, j) ∈ π' ↔ (i + 1, j + 1) ∈ π := fun i j ↦ by
      rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, hrow_p]; omega
    have hcol_p : ∀ j : ℕ, π'.colLen j = π.colLen (j + 1) - 1 := fun j ↦
      eq_of_forall_lt_iff fun i ↦ by rw [← mem_iff_lt_colLen, hmem_p, mem_iff_lt_colLen]; omega
    have htr' : diagramTrace π' = t := by
      have : diagramTrace π' = diagramTrace π - 1 := eq_of_forall_lt_iff fun i ↦ by
        rw [← diag_mem_iff_lt_diagramTrace, hmem_p, diag_mem_iff_lt_diagramTrace]; omega
      omega
    have hπ' : IsThresholdEigenPartition π' := by
      rw [isThresholdEigenPartition_iff]; intro i hi; rw [htr'] at hi
      have hi1 : i + 1 < diagramTrace π := by omega
      have := lt_of_le_of_lt (Nat.zero_le _) (lt_diagramTrace_iff_lt_colLen.mp hi1)
      have heq := hπ (i + 1) hi1; rw [rowLen_transpose] at heq ⊢; rw [hrow_p, hcol_p]; omega
    obtain ⟨k, b₀, hc₀, hb₀⟩ := exists_connected_thresholdOfCode_of_trace t π' htr' hπ'
    have hkm : k ≤ m := by
      have hk_c :=
        card_eq_rowLen_zero_degreeDiagram_add_one (isThresholdGraph_thresholdOfCode b₀) hc₀
      rw [Fintype.card_fin, ← colLen_transpose, hb₀, hcol_p 0] at hk_c
      change k + 1 = π.colLen 1 - 1 + 1 at hk_c; have := π.colLen_anti 0 1 (by omega); omega
    obtain ⟨b', hb'⟩ := exists_padFalse_le hkm b₀
    refine ⟨m + 1, Fin.snoc b' true, connected_thresholdOfCode_iff.mpr
      (Or.inr (by simp)), rowLen_injective (funext fun r ↦ ?_)⟩
    rw [rowLen_transpose]; rcases r with _ | r
    · rw [colLen_zero_degreeDiagram_thresholdOfCode_snoc_true]; omega
    · by_cases hrm : r < m
      · rw [colLen_succ_degreeDiagram_thresholdOfCode_snoc_true b' r hrm,
          show (degreeDiagram (thresholdOfCode b')).colLen r =
            π.rowLen (r + 1) - 1 by rw [← rowLen_transpose, hb', hb₀, hrow_p]]
        have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : r + 1 < π.colLen 0))
        omega
      · rw [show (degreeDiagram
            (thresholdOfCode (Fin.snoc b' true))).colLen (r + 1) = 0 by
          rw [colLen_degreeDiagram, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _
          have hlt := (thresholdOfCode (Fin.snoc b' true)).degree_lt_card_verts v
          rw [Fintype.card_fin] at hlt; omega, rowLen_eq_zero_of_colLen_le (by omega)]
/-- `IsThresholdEigenPartition π` iff `π` is realized by a connected `thresholdOfCode b`. -/
theorem isThresholdEigenPartition_iff_exists_connected_thresholdOfCode {π : YoungDiagram} :
    IsThresholdEigenPartition π ↔ ∃ (n : ℕ) (b : Fin (n + 1) → Bool),
      (thresholdOfCode b).Connected ∧ (degreeDiagram (thresholdOfCode b)).transpose = π :=
  ⟨exists_connected_thresholdOfCode_of_trace (diagramTrace π) π rfl, fun ⟨_, b, _, hπ⟩ ↦ hπ ▸
    isThresholdEigenPartition_transpose_degreeDiagram (isThresholdGraph_thresholdOfCode b)⟩
end ThresholdEigenPartition
section Majorization
/-- Weak majorization `b ⪰ a` of non-increasing real sequences `b, a : List ℝ`. -/
def WeaklyMajorizes (b a : List ℝ) : Prop :=
  b.SortedGE ∧ a.SortedGE ∧ b.length ≤ a.length ∧
    (∀ k ≤ b.length, (a.take k).sum ≤ (b.take k).sum) ∧ a.sum ≤ b.sum
theorem weaklyMajorizes_def (b a : List ℝ) :
    WeaklyMajorizes b a = (b.SortedGE ∧ a.SortedGE ∧ b.length ≤ a.length ∧
      (∀ k ≤ b.length, (a.take k).sum ≤ (b.take k).sum) ∧ a.sum ≤ b.sum) := (rfl)
@[simp, grind =] theorem weaklyMajorizes_iff {b a : List ℝ} :
    WeaklyMajorizes b a ↔ b.SortedGE ∧ a.SortedGE ∧ b.length ≤ a.length ∧
      (∀ k ≤ b.length, (a.take k).sum ≤ (b.take k).sum) ∧ a.sum ≤ b.sum := Iff.rfl
/-- Majorization `b ≻ a` (`WeaklyMajorizes b a ∧ b.sum = a.sum`). -/
def Majorizes (b a : List ℝ) : Prop := WeaklyMajorizes b a ∧ b.sum = a.sum
theorem majorizes_def (b a : List ℝ) :
    Majorizes b a = (WeaklyMajorizes b a ∧ b.sum = a.sum) := (rfl)
@[simp, grind =] theorem majorizes_iff {b a : List ℝ} :
    Majorizes b a ↔ WeaklyMajorizes b a ∧ b.sum = a.sum := Iff.rfl
section PartitionMajorization
open Nat.Partition
private lemma sortedGE_map_natCast (l : List ℕ) (hl : l.SortedGE) :
    (l.map (Nat.cast : ℕ → ℝ)).SortedGE :=
  List.sortedGE_iff_pairwise.mpr
    (hl.pairwise.map (Nat.cast : ℕ → ℝ) fun _ _ h ↦ Nat.cast_le.mpr h)
private lemma sum_map_natCast (l : List ℕ) : (l.map (Nat.cast : ℕ → ℝ)).sum = (l.sum : ℝ) := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, Nat.cast_add]
/-- Partition dominance `π.Dominates σ` coincides with `Majorizes` on sorted real parts. -/
theorem dominates_iff_majorizes {n : ℕ} {π σ : n.Partition} :
    π.Dominates σ ↔ Majorizes ((π.parts.sort (· ≥ ·)).map Nat.cast)
      ((σ.parts.sort (· ≥ ·)).map Nat.cast) := by
  set lp := π.parts.sort (· ≥ ·); set ls := σ.parts.sort (· ≥ ·)
  have hsump : lp.sum = n := sum_sort_parts π; have hsums : ls.sum = n := sum_sort_parts σ
  refine ⟨fun hdom ↦ ?_, fun hmaj ↦ ?_⟩
  · have htake1 : ∀ l : List ℕ, (l.take 1).sum = l.getD 0 0 := fun l ↦ by cases l <;> simp
    have hcard_eq : ∀ ξ : n.Partition,
        ((ξ.conjugate.parts.sort (· ≥ ·)).take 1).sum = (ξ.parts.sort (· ≥ ·)).length :=
      fun ξ ↦ by
        rw [conjugate_parts_sort, htake1, YoungDiagram.getD_rowLens,
          YoungDiagram.rowLen_transpose, YoungDiagram.colLen_zero_ofPartition,
          Multiset.length_sort]
    have hlen : lp.length ≤ ls.length := by
      have hk1 := dominates_iff.mp (Dominates.conjugate hdom) 1
      rwa [hcard_eq π, hcard_eq σ] at hk1
    refine majorizes_iff.mpr ⟨weaklyMajorizes_iff.mpr
      ⟨sortedGE_map_natCast lp (Multiset.pairwise_sort π.parts (· ≥ ·)).sortedGE,
       sortedGE_map_natCast ls (Multiset.pairwise_sort σ.parts (· ≥ ·)).sortedGE,
       by simpa using hlen, fun k _ ↦ ?_, ?_⟩, ?_⟩
    · rw [← List.map_take, ← List.map_take, sum_map_natCast, sum_map_natCast]
      exact_mod_cast dominates_iff.mp hdom k
    · rw [sum_map_natCast, sum_map_natCast, hsump, hsums]
    · rw [sum_map_natCast, sum_map_natCast, hsump, hsums]
  · rcases weaklyMajorizes_iff.mp (majorizes_iff.mp hmaj).1 with ⟨-, -, hlen, htake, -⟩
    simp only [List.length_map] at hlen htake; rw [dominates_iff]; intro k
    by_cases hk : k ≤ lp.length
    · have hk_r := htake k hk
      rw [← List.map_take, ← List.map_take, sum_map_natCast, sum_map_natCast] at hk_r
      exact_mod_cast hk_r
    · rw [List.take_of_length_le (by omega : lp.length ≤ k), hsump]
      exact ((List.take_sublist k ls).sum_le_sum fun _ _ ↦ Nat.zero_le _).trans_eq hsums
/-- A partition `π` dominates `σ` iff `π` is obtained from `σ` by a finite sequence of box
moves. -/
theorem dominates_iff_boxMoves {n : ℕ} {π σ : n.Partition} :
    π.Dominates σ ↔ Relation.ReflTransGen IsBoxMove σ π := dominates_iff_reflTransGen_isBoxMove
/-- `π` strictly dominates `σ` iff `π` is obtained from `σ` by a nonempty sequence of box
moves. -/
theorem strictlyDominates_iff_boxMoves {n : ℕ} {π σ : n.Partition} :
    π.StrictlyDominates σ ↔ Relation.TransGen IsBoxMove σ π :=
  strictlyDominates_iff_transGen_isBoxMove
/-- Sorted parts of `π` majorize those of `σ` iff `π` is obtained from `σ` by box moves. -/
theorem majorizes_iff_boxMoves {n : ℕ} {π σ : n.Partition} :
    Majorizes ((π.parts.sort (· ≥ ·)).map Nat.cast)
      ((σ.parts.sort (· ≥ ·)).map Nat.cast) ↔ Relation.ReflTransGen IsBoxMove σ π :=
  dominates_iff_majorizes.symm.trans dominates_iff_boxMoves
end PartitionMajorization
end Majorization
end Papers.arxiv_2205_08795
