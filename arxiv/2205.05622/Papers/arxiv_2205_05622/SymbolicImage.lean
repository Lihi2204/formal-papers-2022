module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Decardi-Nelson, Jinfeng Liu,
   "Computing control invariant sets of nonlinear systems: decomposition and distributed
   computing", arXiv:2205.05622 (v1), https://arxiv.org/abs/2205.05622. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05622.InvariantSets
public import PaperLib.Combinatorics.Digraph.Components
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Symbolic Image Digraphs and the GIS Non-Leaving Cell Approximation

Formalization of Section 2.3 (`arXiv:2205.05622v1`): set-valued dynamics `F(x) = f(x, U)`,
quantization cell covers and their diameters, symbolic image digraphs `G = (V, E)`, strongly
connected graphs and nontrivial strongly connected components, infinite forward admissible paths,
the non-leaving cell operator $I^+(G)$, and Proposition 1.

## Main declarations

- `setValuedMap`, `cellImage`, `cellCollectionDiam`, `exists_diam_eq_cellCollectionDiam`,
  `symbolicImage`
- `IsNontrivialSCC`, `isNontrivialSCC_iff_forall_transGen`, `HasInfiniteAdmissiblePath`,
  `nonLeavingCells`, `nonLeavingSet`, `nonLeavingCells_mono`
- `mem_nonLeavingCells_of_isNontrivialSCC`, `mem_nonLeavingCells_of_reaches_isNontrivialSCC`,
  `mem_nonLeavingCells_iff_reaches_nontrivialSCC`
- `largestControlInvariantSet_subset_nonLeavingSet`, `isClosed_nonLeavingSet`,
  `largestControlInvariantSet_subset_interior_nonLeavingSet`,
  `iInter_nonLeavingSet_eq_largestControlInvariantSet`, `prop1_nonVacuity_witness`

## Source correspondence

In `main.tex` (`arXiv:2205.05622v1`):
- , : `setValuedMap`,
  `cellImage`.
-  and diameter equation (lines 151--160): `cellCollectionDiam`,
  `diam_le_cellCollectionDiam`, `exists_diam_eq_cellCollectionDiam`,
  `metric_diam_euclideanSpace_eq`.
- , : `symbolicImage`, `symbolicImage_adj`.
- : `Digraph.IsStronglyConnected` (upstream),
  `isStronglyConnected_iff_mutual_paths`.
- : `Digraph.SCC`, `Digraph.SCC.carrier` (upstream),
  `IsNontrivialSCC`.
- :
  - part (i): `mem_nonLeavingCells_of_isNontrivialSCC`
  - part (ii): `mem_nonLeavingCells_of_reaches_isNontrivialSCC`,
    `mem_nonLeavingCells_iff_reaches_nontrivialSCC`
  - part (iii): `largestControlInvariantSet_subset_nonLeavingSet`, `isClosed_nonLeavingSet`,
    `largestControlInvariantSet_subset_interior_nonLeavingSet`, `prop1_nonVacuity_witness`.
- Convergence as quantization diameter tends to zero (`main.tex:199`, Decardi-Nelson & Liu 2021):
  `iInter_nonLeavingSet_eq_largestControlInvariantSet`.

## Formalization notes

In Proposition 1, "the SCC of $G$" is formalized faithfully as the family
of nontrivial strongly connected components (`IsNontrivialSCC C`, those containing at least one
directed arc), since trivial singleton components without self-loops lack infinite forward paths
and a general digraph may have multiple nontrivial SCCs.
-/

@[expose] public section

namespace Papers.arxiv_2205_05622

section SetValuedDynamics
variable {X U : Type*}

/-- **Difference inclusion map**:
$F(x) := \{f(x, u) \mid u \in \mathbb{U}\}$. -/
def setValuedMap (f : X → U → X) (𝕌 : Set U) (x : X) : Set X :=
  {y | ∃ u ∈ 𝕌, f x u = y}

/-- Membership characterization for `setValuedMap`. -/
@[simp] lemma mem_setValuedMap_iff {f : X → U → X} {𝕌 : Set U} {x y : X} :
    y ∈ setValuedMap f 𝕌 x ↔ ∃ u ∈ 𝕌, f x u = y := .rfl

/-- Set image of a cell `B` under a set-valued map `F : X → Set X`: $F(B) = \bigcup_{x \in B} F(x)$.
-/
def cellImage (F : X → Set X) (B : Set X) : Set X :=
  ⋃ x ∈ B, F x

/-- Membership characterization for `cellImage`. -/
@[simp] lemma mem_cellImage_iff {F : X → Set X} {B : Set X} {y : X} :
    y ∈ cellImage F B ↔ ∃ x ∈ B, y ∈ F x := by
  simp only [cellImage, Set.mem_iUnion, exists_prop]

/-- Evaluation of `cellImage` for `setValuedMap f 𝕌`. -/
lemma mem_cellImage_setValuedMap_iff {f : X → U → X} {𝕌 : Set U} {B : Set X} {y : X} :
    y ∈ cellImage (setValuedMap f 𝕌) B ↔ ∃ x ∈ B, ∃ u ∈ 𝕌, f x u = y := by
  simp only [mem_cellImage_iff, mem_setValuedMap_iff]

/-- Diameter of a finite cell collection `cells : ι → Set X` on a pseudo-metric space
(in particular `EuclideanSpace ℝ (Fin d)`). -/
noncomputable def cellCollectionDiam {ι X : Type*} [PseudoMetricSpace X] (cells : ι → Set X) : ℝ :=
  ⨆ i : ι, Metric.diam (cells i)

/-- Every cell in a finite collection has diameter at most `cellCollectionDiam cells`. -/
theorem diam_le_cellCollectionDiam {ι X : Type*} [PseudoMetricSpace X] [Finite ι]
    (cells : ι → Set X) (i : ι) :
    Metric.diam (cells i) ≤ cellCollectionDiam cells := by
  unfold cellCollectionDiam
  exact le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨i, rfl⟩

/-- On any nonempty finite cell collection, `cellCollectionDiam cells` is attained as the
maximum cell diameter (`main.tex:157`). -/
theorem exists_diam_eq_cellCollectionDiam {ι X : Type*} [PseudoMetricSpace X] [Nonempty ι]
    [Finite ι] (cells : ι → Set X) :
    ∃ i : ι, Metric.diam (cells i) = cellCollectionDiam cells := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun j : ι ↦ Metric.diam (cells j)
  refine ⟨i, le_antisymm (diam_le_cellCollectionDiam cells i) ?_⟩
  unfold cellCollectionDiam
  exact csSup_le ⟨Metric.diam (cells i), i, rfl⟩ fun _ ⟨j, hj⟩ ↦ hj ▸ hi j

/-- Least-upper-bound characterization of `Metric.diam` on `EuclideanSpace ℝ (Fin d)` matching
$\mathrm{diam}(B) = \sup \{ |x - y| : x, y \in B \}$ for nonempty bounded cells. -/
theorem isLUB_diam_euclideanSpace {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hne : B.Nonempty) (hB : Bornology.IsBounded B) :
    IsLUB {r : ℝ | ∃ x ∈ B, ∃ y ∈ B, ‖x - y‖ = r} (Metric.diam B) := by
  refine ⟨?_, fun C hC ↦ ?_⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact dist_eq_norm x y ▸ Metric.dist_le_diam_of_mem hB hx hy
  · exact Metric.diam_le_of_forall_dist_le_of_nonempty hne fun x hx y hy ↦
      dist_eq_norm x y ▸ hC ⟨x, hx, y, hy, rfl⟩

/-- `sSup` characterization of `Metric.diam` on `EuclideanSpace ℝ (Fin d)` matching
$\mathrm{diam}(B_i) = \sup \{ |x - y| : x, y \in B_i \}$ for nonempty bounded cells. -/
theorem metric_diam_euclideanSpace_eq {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hne : B.Nonempty) (hB : Bornology.IsBounded B) :
    Metric.diam B = sSup {r : ℝ | ∃ x ∈ B, ∃ y ∈ B, ‖x - y‖ = r} := by
  obtain ⟨x, hx⟩ := hne
  exact (isLUB_diam_euclideanSpace ⟨x, hx⟩ hB).csSup_eq ⟨‖x - x‖, x, hx, x, hx, rfl⟩ |>.symm

end SetValuedDynamics

section SymbolicImageGraph
variable {X V : Type*}

/-- **Symbolic image digraph**:
directed graph on vertex set `V` indexing cells `cells : V → Set X` with directed arc `(u, v)`
whenever $F(\mathrm{cells}\ u) \cap \mathrm{cells}\ v \neq \emptyset$. -/
def symbolicImage (F : X → Set X) (cells : V → Set X) : Digraph V where
  Adj u v := (cellImage F (cells u) ∩ cells v).Nonempty

/-- Adjacency characterization for `symbolicImage`. -/
@[simp] lemma symbolicImage_adj {F : X → Set X} {cells : V → Set X} {u v : V} :
    (symbolicImage F cells).Adj u v ↔ ∃ x ∈ cells u, ∃ y ∈ F x, y ∈ cells v := by
  simp only [symbolicImage, Set.Nonempty, Set.mem_inter_iff, mem_cellImage_iff]
  exact ⟨fun ⟨y, ⟨x, hx, hyF⟩, hy⟩ ↦ ⟨x, hx, y, hyF, hy⟩,
    fun ⟨x, hx, y, hyF, hy⟩ ↦ ⟨y, ⟨x, hx, hyF⟩, hy⟩⟩

/-- Adjacency characterization for the symbolic image of a controlled system
`F = setValuedMap f 𝕌`. -/
lemma symbolicImage_setValuedMap_adj {U : Type*} {f : X → U → X} {𝕌 : Set U}
    {cells : V → Set X} {u v : V} :
    (symbolicImage (setValuedMap f 𝕌) cells).Adj u v ↔
      ∃ x ∈ cells u, ∃ u_ctl ∈ 𝕌, f x u_ctl ∈ cells v := by
  rw [symbolicImage_adj]
  constructor
  · rintro ⟨x, hx, y, ⟨u_ctl, hu, rfl⟩, hy⟩; exact ⟨x, hx, u_ctl, hu, hy⟩
  · rintro ⟨x, hx, u_ctl, hu, hy⟩; exact ⟨x, hx, f x u_ctl, ⟨u_ctl, hu, rfl⟩, hy⟩

/-- Pointwise inclusion of set-valued maps induces spanning subdigraph inclusion of symbolic
images. -/
theorem symbolicImage_mono {F₁ F₂ : X → Set X} (hF : ∀ x, F₁ x ⊆ F₂ x) (cells : V → Set X) :
    symbolicImage F₁ cells ≤ symbolicImage F₂ cells := by
  intro u v huv
  rw [symbolicImage_adj] at huv ⊢
  obtain ⟨x, hx, y, hyF, hy⟩ := huv
  exact ⟨x, hx, y, hF x hyF, hy⟩

/-- **Definition 4**: characterization of
`Digraph.IsStronglyConnected` via mutual directed reachability between every pair of vertices. -/
theorem isStronglyConnected_iff_mutual_paths (D : Digraph V) :
    D.IsStronglyConnected ↔
      ∀ u v : V, Relation.ReflTransGen D.Adj u v ∧ Relation.ReflTransGen D.Adj v u := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  exact ⟨fun h u v ↦ ⟨h u v, h v u⟩, fun h u v ↦ (h u v).1⟩

/-- **Definition 5**: a strongly connected component
`C : D.SCC` is nontrivial if it contains at least one directed arc `(u, v)` within `C.carrier`
(covering both cycles of length `≥ 2` and self-loops). -/
def IsNontrivialSCC {D : Digraph V} (C : D.SCC) : Prop :=
  ∃ u ∈ C.carrier, ∃ v ∈ C.carrier, D.Adj u v

/-- A strongly connected component `C` is nontrivial iff every vertex in `C.carrier` lies on a
nonempty directed closed walk (`Relation.TransGen D.Adj u u`). -/
theorem isNontrivialSCC_iff_forall_transGen {D : Digraph V} {C : D.SCC} :
    IsNontrivialSCC C ↔ ∀ u ∈ C.carrier, Relation.TransGen D.Adj u u := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩ u hu
    have hua := Digraph.SCC.reflTransGen_of_mem_carrier hu ha
    have hbu := Digraph.SCC.reflTransGen_of_mem_carrier hb hu
    exact Relation.TransGen.trans_left (Relation.TransGen.tail' hua hab) hbu
  · intro h
    obtain ⟨u, hu⟩ := C.carrier_nonempty
    obtain ⟨v, huv, hvu⟩ := Relation.TransGen.head'_iff.mp (h u hu)
    have hv : v ∈ C.carrier :=
      Digraph.SCC.mem_carrier_of_reflTransGen_between hu hu (.single huv) hvu
    exact ⟨u, hu, v, hv, huv⟩

/-- A vertex `v` belongs to a nontrivial SCC iff `Relation.TransGen D.Adj v v`. -/
theorem isNontrivialSCC_toSCC_iff_transGen (D : Digraph V) (v : V) :
    IsNontrivialSCC (D.toSCC v) ↔ Relation.TransGen D.Adj v v :=
  ⟨fun h ↦ isNontrivialSCC_iff_forall_transGen.mp h v (Digraph.SCC.mem_carrier_self D v),
    fun h ↦ by
      obtain ⟨w, hvw, hwv⟩ := Relation.TransGen.head'_iff.mp h
      have hw : w ∈ (D.toSCC v).carrier :=
        Digraph.SCC.mem_carrier_of_reflTransGen_between
          (Digraph.SCC.mem_carrier_self D v) (Digraph.SCC.mem_carrier_self D v) (.single hvw) hwv
      exact ⟨v, Digraph.SCC.mem_carrier_self D v, w, hw, hvw⟩⟩

/-- Infinite forward admissible path starting at vertex `v` in a digraph `D`:
`γ 0 = v` and `D.Adj (γ k) (γ (k + 1))` for every `k : ℕ`. -/
def HasInfiniteAdmissiblePath (D : Digraph V) (v : V) : Prop :=
  ∃ γ : ℕ → V, γ 0 = v ∧ ∀ k, D.Adj (γ k) (γ (k + 1))

/-- **Non-leaving cells** $I^+(G)$ at the vertex level: vertices admitting an infinite forward
admissible path in `D`. -/
def nonLeavingCells (D : Digraph V) : Set V :=
  {v | HasInfiniteAdmissiblePath D v}

@[simp] lemma mem_nonLeavingCells_iff {D : Digraph V} {v : V} :
    v ∈ nonLeavingCells D ↔ HasInfiniteAdmissiblePath D v := .rfl

/-- **Non-leaving region** $I^+(G)$ in state space: the union of all cells belonging to
`nonLeavingCells D`. -/
def nonLeavingSet (D : Digraph V) (cells : V → Set X) : Set X :=
  ⋃ v ∈ nonLeavingCells D, cells v

@[simp] lemma mem_nonLeavingSet_iff {D : Digraph V} {cells : V → Set X} {x : X} :
    x ∈ nonLeavingSet D cells ↔ ∃ v ∈ nonLeavingCells D, x ∈ cells v := by
  simp only [nonLeavingSet, Set.mem_iUnion, exists_prop]

/-- Non-leaving cells are monotone under spanning subdigraph inclusion `D₁ ≤ D₂`. -/
theorem nonLeavingCells_mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) :
    nonLeavingCells D₁ ⊆ nonLeavingCells D₂ := fun _ ⟨γ, h0, hadj⟩ ↦
  ⟨γ, h0, fun k ↦ hle (hadj k)⟩

/-- Non-leaving state-space regions are monotone under spanning subdigraph inclusion. -/
theorem nonLeavingSet_mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (cells : V → Set X) :
    nonLeavingSet D₁ cells ⊆ nonLeavingSet D₂ cells :=
  Set.biUnion_subset_biUnion_left (nonLeavingCells_mono hle)

end SymbolicImageGraph

section NonLeavingCellsProposition
variable {X U V : Type*}

private lemma exists_seg_of_reflTransGen {D : Digraph V} {a b : V}
    (hab : Relation.ReflTransGen D.Adj a b) :
    ∃ (n : ℕ) (seg : ℕ → V), seg 0 = a ∧ seg n = b ∧ ∀ k < n, D.Adj (seg k) (seg (k + 1)) := by
  induction hab with
  | refl => exact ⟨0, fun _ ↦ a, rfl, rfl, fun k hk ↦ False.elim (Nat.not_lt_zero k hk)⟩
  | @tail c d _ hcd ih =>
    obtain ⟨n, seg, h0, hnc, hstep⟩ := ih
    refine ⟨n + 1, fun k ↦ if k ≤ n then seg k else d, by simp [h0], by simp, fun k hk ↦ ?_⟩
    by_cases hkn : k < n
    · have h1 : k ≤ n := hkn.le
      have h2 : k + 1 ≤ n := hkn
      simp [h1, h2, hstep k hkn]
    · have hk_eq : k = n := by omega
      subst hk_eq
      simp [hnc, hcd]

private lemma exists_cycle_seq_of_transGen {D : Digraph V} {v : V}
    (hv : Relation.TransGen D.Adj v v) :
    ∃ γ : ℕ → V, γ 0 = v ∧ ∀ k, D.Adj (γ k) (γ (k + 1)) := by
  obtain ⟨u, huv, huv'⟩ := Relation.TransGen.head'_iff.mp hv
  obtain ⟨m, seg, h0, hm, hstep⟩ := exists_seg_of_reflTransGen huv'
  let n : ℕ := m + 1
  have hn : 0 < n := Nat.succ_pos m
  let cyc : ℕ → V := fun j ↦ if j = 0 then v else seg (j - 1)
  have hcyc0 : cyc 0 = v := rfl
  have hcycn : cyc n = v := by simp [cyc, n, hm]
  have hcyc_step : ∀ j < n, D.Adj (cyc j) (cyc (j + 1)) := by
    intro j hj
    cases j with
    | zero => simpa [cyc, h0] using huv
    | succ j =>
      have hj' : j < m := by omega
      simpa [cyc] using hstep j hj'
  refine ⟨fun k ↦ cyc (k % n), by simp [Nat.zero_mod, hcyc0], fun k ↦ ?_⟩
  dsimp only
  have hlt : k % n < n := Nat.mod_lt k hn
  by_cases hwrap : k % n + 1 = n
  · have hdiv_add : k + 1 = n * (k / n + 1) := by
      calc k + 1 = (n * (k / n) + k % n) + 1 := by rw [Nat.div_add_mod]
        _ = n * (k / n) + n := by rw [Nat.add_assoc, hwrap]
        _ = n * (k / n + 1) := by rw [Nat.mul_add, Nat.mul_one]
    have hzero : (k + 1) % n = 0 := by rw [hdiv_add]; exact Nat.mul_mod_right n (k / n + 1)
    have hcyc_wrap : cyc 0 = cyc (k % n + 1) := by rw [hcyc0, ← hcycn, hwrap]
    rw [hzero, hcyc_wrap]
    exact hcyc_step (k % n) hlt
  · have hmod_succ : (k + 1) % n = k % n + 1 := by
      have hlt' : k % n + 1 < n := by omega
      have hdecomp : k + 1 = k % n + 1 + n * (k / n) := by
        have hda := Nat.div_add_mod k n
        omega
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
    rw [hmod_succ]
    exact hcyc_step (k % n) hlt

private lemma hasInfiniteAdmissiblePath_of_reflTransGen {D : Digraph V} {u v : V}
    (huv : Relation.ReflTransGen D.Adj u v) (hv : HasInfiniteAdmissiblePath D v) :
    HasInfiniteAdmissiblePath D u := by
  obtain ⟨γ, hγ0, hγstep⟩ := hv
  obtain ⟨n, seg, h0, hn, hstep⟩ := exists_seg_of_reflTransGen huv
  refine ⟨fun k ↦ if k < n then seg k else γ (k - n), ?_, fun k ↦ ?_⟩
  · by_cases hn0 : n = 0
    · subst hn0; simp [← h0, hn, hγ0]
    · simp [Nat.pos_of_ne_zero hn0, h0]
  · by_cases hkn : k + 1 < n
    · have hk : k < n := by omega
      simpa [hk, hkn] using hstep k hk
    · by_cases hkeq : k + 1 = n
      · have hk : k < n := by omega
        have hsub : k + 1 - n = 0 := by omega
        simp only [hk, hkn, ↓reduceIte, hsub, hγ0, ← hn]
        simpa [← hkeq] using hstep k hk
      · have hk : ¬ k < n := by omega
        have hsub : k + 1 - n = (k - n) + 1 := by omega
        simp only [hk, hkn, ↓reduceIte, hsub]
        exact hγstep (k - n)

/-- **Proposition 1(i)**: every vertex belonging to a
nontrivial strongly connected component `C` of `D` has an infinite forward admissible path starting
at it, hence belongs to `nonLeavingCells D`. -/
theorem mem_nonLeavingCells_of_isNontrivialSCC {D : Digraph V} {C : D.SCC}
    (hC : IsNontrivialSCC C) {v : V} (hv : v ∈ C.carrier) :
    v ∈ nonLeavingCells D :=
  exists_cycle_seq_of_transGen (isNontrivialSCC_iff_forall_transGen.mp hC v hv)

/-- **Proposition 1(ii)**: any vertex `v` having a directed
path (`Relation.ReflTransGen D.Adj v c`) to a vertex `c` in a nontrivial strongly connected
component `C` also has an infinite forward admissible path, hence belongs to `nonLeavingCells D`.
-/
theorem mem_nonLeavingCells_of_reaches_isNontrivialSCC {D : Digraph V} {C : D.SCC}
    (hC : IsNontrivialSCC C) {v c : V} (hc : c ∈ C.carrier)
    (hvc : Relation.ReflTransGen D.Adj v c) :
    v ∈ nonLeavingCells D :=
  hasInfiniteAdmissiblePath_of_reflTransGen hvc (mem_nonLeavingCells_of_isNontrivialSCC hC hc)

/-- **Exact finite characterization of non-leaving cells**: on any finite digraph `D`, a vertex
belongs to `nonLeavingCells D` if and only if it belongs to or can reach a nontrivial strongly
connected component. -/
theorem mem_nonLeavingCells_iff_reaches_nontrivialSCC [Finite V] {D : Digraph V} {v : V} :
    v ∈ nonLeavingCells D ↔
      ∃ C : D.SCC, IsNontrivialSCC C ∧ ∃ c ∈ C.carrier, Relation.ReflTransGen D.Adj v c := by
  constructor
  · rintro ⟨γ, rfl, hstep⟩
    obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite γ
    have hlt : i < j ∨ j < i := hij.lt_or_gt
    have hreach : ∀ a b : ℕ, a ≤ b → Relation.ReflTransGen D.Adj (γ a) (γ b) := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => exact .refl
      | succ d ih => exact (ih (Nat.le_add_right a d)).tail (hstep (a + d))
    have htrans : ∀ a b : ℕ, a < b → γ a = γ b → Relation.TransGen D.Adj (γ a) (γ a) := by
      intro a b hab heq
      have hrest : Relation.ReflTransGen D.Adj (γ (a + 1)) (γ b) := hreach (a + 1) b hab
      have h1 : Relation.TransGen D.Adj (γ a) (γ b) := Relation.TransGen.head' (hstep a) hrest
      exact heq ▸ h1
    rcases hlt with hij | hji
    · refine ⟨D.toSCC (γ i), (isNontrivialSCC_toSCC_iff_transGen D (γ i)).mpr (htrans i j hij hEq),
        γ i, Digraph.SCC.mem_carrier_self D (γ i), hreach 0 i (Nat.zero_le i)⟩
    · refine ⟨D.toSCC (γ j),
        (isNontrivialSCC_toSCC_iff_transGen D (γ j)).mpr (htrans j i hji hEq.symm),
        γ j, Digraph.SCC.mem_carrier_self D (γ j), hreach 0 j (Nat.zero_le j)⟩
  · rintro ⟨C, hC, c, hc, hvc⟩
    exact mem_nonLeavingCells_of_reaches_isNontrivialSCC hC hc hvc

/-- Any cell `v` intersecting `largestControlInvariantSet f 𝕏 𝕌` under a covering `cells`
belongs to `nonLeavingCells (symbolicImage (setValuedMap f 𝕌) cells)`. -/
theorem mem_nonLeavingCells_of_inter_largestControlInvariantSet {f : X → U → X}
    {𝕏 : Set X} {𝕌 : Set U} {cells : V → Set X}
    (hcov : largestControlInvariantSet f 𝕏 𝕌 ⊆ ⋃ w, cells w) {v : V}
    (hv : (cells v ∩ largestControlInvariantSet f 𝕏 𝕌).Nonempty) :
    v ∈ nonLeavingCells (symbolicImage (setValuedMap f 𝕌) cells) := by
  obtain ⟨x₀, hxv, hx₀R⟩ := hv
  obtain ⟨u, huU, htraj⟩ := exists_trajectory_mem_largestControlInvariantSet hx₀R
  let xSeq : ℕ → X := Dynamics.stateRollout (fun _ ↦ f) x₀ u
  have hcell : ∀ k, ∃ w, xSeq k ∈ cells w := fun k ↦
    Set.mem_iUnion.mp (hcov (htraj k))
  classical
  let γ : ℕ → V := fun k ↦ if k = 0 then v else Classical.choose (hcell k)
  refine ⟨γ, rfl, fun k ↦ ?_⟩
  rw [symbolicImage_setValuedMap_adj]
  have hxk : xSeq k ∈ cells (γ k) := by
    cases k with
    | zero => simpa [γ, xSeq] using hxv
    | succ k => simpa [γ] using Classical.choose_spec (hcell (k + 1))
  have hxk1 : xSeq (k + 1) ∈ cells (γ (k + 1)) := by
    simpa [γ] using Classical.choose_spec (hcell (k + 1))
  exact ⟨xSeq k, hxk, u k, huU k, by simpa [xSeq, Dynamics.stateRollout_succ] using hxk1⟩

/-- **Proposition 1(iii)**: if `cells` covers the largest
control invariant set $R_X$, then $R_X$ is contained in the non-leaving region $I^+(G)$. -/
theorem largestControlInvariantSet_subset_nonLeavingSet {f : X → U → X}
    {𝕏 : Set X} {𝕌 : Set U} {cells : V → Set X}
    (hcov : largestControlInvariantSet f 𝕏 𝕌 ⊆ ⋃ w, cells w) :
    largestControlInvariantSet f 𝕏 𝕌 ⊆
      nonLeavingSet (symbolicImage (setValuedMap f 𝕌) cells) cells := by
  intro x hx
  obtain ⟨v, hxv⟩ := Set.mem_iUnion.mp (hcov hx)
  have hv_nl := mem_nonLeavingCells_of_inter_largestControlInvariantSet hcov ⟨x, hxv, hx⟩
  exact mem_nonLeavingSet_iff.mpr ⟨v, hv_nl, hxv⟩

/-- **Proposition 1(iii) (closedness)**: for any finite collection of closed cells, the
non-leaving region $I^+(G)$ is a closed subset of `X`. -/
theorem isClosed_nonLeavingSet [TopologicalSpace X] [Finite V] (D : Digraph V)
    {cells : V → Set X} (hclosed : ∀ v, IsClosed (cells v)) :
    IsClosed (nonLeavingSet D cells) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let s : Finset V := Finset.univ.filter fun v ↦ v ∈ nonLeavingCells D
  have hEq : nonLeavingSet D cells = ⋃ v ∈ s, cells v := by
    ext x
    simp [nonLeavingSet, s]
  rw [hEq]
  exact isClosed_biUnion_finset fun v _ ↦ hclosed v

/-- **Proposition 1(iii) (closed neighborhood)**: if `cells` is a finite collection of closed
cells covering a neighborhood of $R_X$, then $I^+(G)$ is a closed neighborhood of $R_X$, i.e.,
$R_X \subseteq \mathrm{int}(I^+(G))$ and $I^+(G)$ is closed. -/
theorem largestControlInvariantSet_subset_interior_nonLeavingSet [TopologicalSpace X] [Finite V]
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {cells : V → Set X}
    (hclosed : ∀ v, IsClosed (cells v))
    (hnhd : largestControlInvariantSet f 𝕏 𝕌 ⊆ interior (⋃ v, cells v)) :
    largestControlInvariantSet f 𝕏 𝕌 ⊆
      interior (nonLeavingSet (symbolicImage (setValuedMap f 𝕌) cells) cells) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcov : largestControlInvariantSet f 𝕏 𝕌 ⊆ ⋃ v, cells v :=
    hnhd.trans interior_subset
  let bad : Finset V :=
    Finset.univ.filter fun v ↦ Disjoint (cells v) (largestControlInvariantSet f 𝕏 𝕌)
  let U_good : Set X := interior (⋃ v, cells v) ∩ ⋂ v ∈ bad, (cells v)ᶜ
  have hU_open : IsOpen U_good :=
    isOpen_interior.inter (isOpen_biInter_finset fun v _ ↦ (hclosed v).isOpen_compl)
  have hR_sub : largestControlInvariantSet f 𝕏 𝕌 ⊆ U_good := by
    intro x hx
    refine ⟨hnhd hx, Set.mem_iInter₂.mpr fun v hv hxv ↦ ?_⟩
    have hdisj : Disjoint (cells v) (largestControlInvariantSet f 𝕏 𝕌) :=
      (Finset.mem_filter.mp hv).2
    exact Set.disjoint_left.mp hdisj hxv hx
  have hU_sub : U_good ⊆ nonLeavingSet (symbolicImage (setValuedMap f 𝕌) cells) cells := by
    intro y ⟨hy_int, hy_compl⟩
    obtain ⟨v, hyv⟩ := Set.mem_iUnion.mp (interior_subset hy_int)
    have hv_not_bad : v ∉ bad := fun hv_bad ↦
      Set.mem_iInter₂.mp hy_compl v hv_bad hyv
    have hv_inter : (cells v ∩ largestControlInvariantSet f 𝕏 𝕌).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hv_not_bad
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Set.disjoint_iff_inter_eq_empty.mpr hempty⟩)
    exact mem_nonLeavingSet_iff.mpr
      ⟨v, mem_nonLeavingCells_of_inter_largestControlInvariantSet hcov hv_inter, hyv⟩
  exact hR_sub.trans (interior_maximal hU_sub hU_open)

end NonLeavingCellsProposition

section ConvergenceAndNonVacuity

/-- **Convergence of GIS outer approximations** (`main.tex:199`, Decardi-Nelson & Liu 2021):
for continuous dynamics `f : X → U → X` on compact state and input spaces `𝕏` and `𝕌` (`X` metric,
`U` first-countable), if a sequence of finite cell coverings `cells k` of `𝕏` has maximal
diameter tending to `0`, then the intersection of the non-leaving regions equals
`largestControlInvariantSet f 𝕏 𝕌`. -/
theorem iInter_nonLeavingSet_eq_largestControlInvariantSet
    {X U : Type*} [MetricSpace X] [TopologicalSpace U] [FirstCountableTopology U]
    {f : X → U → X} (hf : Continuous (Function.uncurry f))
    {𝕏 : Set X} (h𝕏 : IsCompact 𝕏) {𝕌 : Set U} (h𝕌 : IsCompact 𝕌)
    {V : ℕ → Type*} [∀ k, Finite (V k)] {cells : ∀ k, V k → Set X}
    (hcov : ∀ k, 𝕏 ⊆ ⋃ v, cells k v) (hsub : ∀ k v, cells k v ⊆ 𝕏)
    (hdiam : Filter.Tendsto (fun k ↦ cellCollectionDiam (cells k)) Filter.atTop (nhds 0)) :
    ⋂ k : ℕ, nonLeavingSet (symbolicImage (setValuedMap f 𝕌) (cells k)) (cells k) =
      largestControlInvariantSet f 𝕏 𝕌 := by
  refine Set.Subset.antisymm ?_ (Set.subset_iInter fun k ↦
    largestControlInvariantSet_subset_nonLeavingSet
      ((largestControlInvariantSet_subset f 𝕏 𝕌).trans (hcov k)))
  intro x₀ hx₀
  classical
  have hex_path : ∀ k : ℕ, ∃ γ : ℕ → V k,
      x₀ ∈ cells k (γ 0) ∧
      ∀ t, (symbolicImage (setValuedMap f 𝕌) (cells k)).Adj (γ t) (γ (t + 1)) := by
    intro k
    obtain ⟨v₀, ⟨γ, rfl, hadj⟩, hx₀v⟩ := mem_nonLeavingSet_iff.mp (Set.mem_iInter.mp hx₀ k)
    exact ⟨γ, hx₀v, hadj⟩
  let γ : ∀ k : ℕ, ℕ → V k := fun k ↦ Classical.choose (hex_path k)
  have hγ0 : ∀ k, x₀ ∈ cells k (γ k 0) := fun k ↦ (Classical.choose_spec (hex_path k)).1
  have hγadj : ∀ k t, (symbolicImage (setValuedMap f 𝕌) (cells k)).Adj (γ k t) (γ k (t + 1)) :=
    fun k ↦ (Classical.choose_spec (hex_path k)).2
  have hex_step : ∀ k t, ∃ y ∈ cells k (γ k t), ∃ u ∈ 𝕌, f y u ∈ cells k (γ k (t + 1)) :=
    fun k t ↦ symbolicImage_setValuedMap_adj.mp (hγadj k t)
  let y : ℕ → ℕ → X := fun k t ↦ Classical.choose (hex_step k t)
  let u : ℕ → ℕ → U := fun k t ↦ Classical.choose (Classical.choose_spec (hex_step k t)).2
  have hy_cell : ∀ k t, y k t ∈ cells k (γ k t) :=
    fun k t ↦ (Classical.choose_spec (hex_step k t)).1
  have hu_mem : ∀ k t, u k t ∈ 𝕌 :=
    fun k t ↦ (Classical.choose_spec (Classical.choose_spec (hex_step k t)).2).1
  have hfyu_cell : ∀ k t, f (y k t) (u k t) ∈ cells k (γ k (t + 1)) :=
    fun k t ↦ (Classical.choose_spec (Classical.choose_spec (hex_step k t)).2).2
  let z : ℕ → (ℕ → X × U) := fun k t ↦ (y k t, u k t)
  let K : Set (ℕ → X × U) := Set.pi Set.univ fun _ : ℕ ↦ 𝕏 ×ˢ 𝕌
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ h𝕏.prod h𝕌
  have hz_mem : ∀ k, z k ∈ K := fun k t _ ↦ ⟨hsub k (γ k t) (hy_cell k t), hu_mem k t⟩
  obtain ⟨zStar, hzStar, φ, hφ_mono, hφ_tendsto⟩ := hK_compact.isSeqCompact hz_mem
  have hz_tendsto : ∀ t, Filter.Tendsto (fun m ↦ z (φ m) t) Filter.atTop (nhds (zStar t)) :=
    fun t ↦ tendsto_pi_nhds.mp hφ_tendsto t
  have hy_tendsto : ∀ t,
      Filter.Tendsto (fun m ↦ y (φ m) t) Filter.atTop (nhds (zStar t).1) :=
    fun t ↦ (continuous_fst.tendsto (zStar t)).comp (hz_tendsto t)
  have hcell_dist : ∀ k v {a b : X},
      a ∈ cells k v → b ∈ cells k v → dist a b ≤ cellCollectionDiam (cells k) := by
    intro k v a b ha hb
    exact (Metric.dist_le_diam_of_mem (h𝕏.isBounded.subset (hsub k v)) ha hb).trans
      (diam_le_cellCollectionDiam (cells k) v)
  have hdiam_sub :
      Filter.Tendsto (fun m ↦ cellCollectionDiam (cells (φ m))) Filter.atTop (nhds 0) :=
    hdiam.comp hφ_mono.tendsto_atTop
  have hz0 : x₀ = (zStar 0).1 := by
    have hdist_lim :
        Filter.Tendsto (fun m ↦ dist x₀ (y (φ m) 0)) Filter.atTop (nhds (dist x₀ (zStar 0).1)) :=
      tendsto_const_nhds.dist (hy_tendsto 0)
    have hdist_zero : Filter.Tendsto (fun m ↦ dist x₀ (y (φ m) 0)) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiam_sub
        (fun _ ↦ dist_nonneg)
        (fun m ↦ hcell_dist (φ m) (γ (φ m) 0) (hγ0 (φ m)) (hy_cell (φ m) 0))
    exact dist_eq_zero.mp (tendsto_nhds_unique hdist_lim hdist_zero)
  have hstep_eq : ∀ t, f (zStar t).1 (zStar t).2 = (zStar (t + 1)).1 := by
    intro t
    have hf_lim : Filter.Tendsto (fun m ↦ f (y (φ m) t) (u (φ m) t)) Filter.atTop
        (nhds (f (zStar t).1 (zStar t).2)) :=
      (hf.tendsto (zStar t)).comp (hz_tendsto t)
    have hdist_lim : Filter.Tendsto
        (fun m ↦ dist (f (y (φ m) t) (u (φ m) t)) (y (φ m) (t + 1))) Filter.atTop
        (nhds (dist (f (zStar t).1 (zStar t).2) (zStar (t + 1)).1)) :=
      hf_lim.dist (hy_tendsto (t + 1))
    have hdist_zero : Filter.Tendsto
        (fun m ↦ dist (f (y (φ m) t) (u (φ m) t)) (y (φ m) (t + 1))) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiam_sub
        (fun _ ↦ dist_nonneg)
        (fun m ↦ hcell_dist (φ m) (γ (φ m) (t + 1)) (hfyu_cell (φ m) t) (hy_cell (φ m) (t + 1)))
    exact dist_eq_zero.mp (tendsto_nhds_unique hdist_lim hdist_zero)
  rw [mem_largestControlInvariantSet_iff_exists_trajectory]
  refine ⟨fun t ↦ (zStar t).2, fun t ↦ (hzStar t (Set.mem_univ t)).2, fun t ↦ ?_⟩
  have hroll : Dynamics.stateRollout (fun _ ↦ f) x₀ (fun s ↦ (zStar s).2) t = (zStar t).1 := by
    induction t with
    | zero => simpa [Dynamics.stateRollout_zero] using hz0
    | succ t ih => simp only [Dynamics.stateRollout_succ, ih, hstep_eq t]
  rw [hroll]
  exact (hzStar t (Set.mem_univ t)).1

/-- Non-degenerate intended-domain witness jointly satisfying `isClosed_nonLeavingSet` and
`largestControlInvariantSet_subset_interior_nonLeavingSet` on `ℝ` with `f x u = 2 * x + u`,
`𝕏 = [-5, 5]`, `𝕌 = [-1, 1]`, and the 3-cell closed cover `{[-5, -1], [-1, 1], [1, 5]}`. -/
theorem prop1_nonVacuity_witness :
    let f : ℝ → ℝ → ℝ := fun x u ↦ 2 * x + u
    let 𝕏 : Set ℝ := Set.Icc (-5 : ℝ) 5
    let 𝕌 : Set ℝ := Set.Icc (-1 : ℝ) 1
    let cells : Fin 3 → Set ℝ := ![Set.Icc (-5 : ℝ) (-1), Set.Icc (-1 : ℝ) 1, Set.Icc (1 : ℝ) 5]
    (0 : ℝ) ∈ largestControlInvariantSet f 𝕏 𝕌 ∧
      (∀ v, IsClosed (cells v)) ∧
      largestControlInvariantSet f 𝕏 𝕌 ⊆ interior (⋃ v, cells v) ∧
      IsClosed (nonLeavingSet (symbolicImage (setValuedMap f 𝕌) cells) cells) ∧
      largestControlInvariantSet f 𝕏 𝕌 ⊆
        interior (nonLeavingSet (symbolicImage (setValuedMap f 𝕌) cells) cells) := by
  intro f 𝕏 𝕌 cells
  have hzero : (0 : ℝ) ∈ largestControlInvariantSet f 𝕏 𝕌 := by
    have hinv : Dynamics.IsControlInvariantSet f 𝕏 𝕌 {(0 : ℝ)} := by
      refine ⟨by rintro _ rfl; simp [𝕏], by
        rintro _ rfl
        exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp [f]⟩⟩
    exact subset_largestControlInvariantSet hinv rfl
  have hclosed : ∀ v, IsClosed (cells v) := by
    intro v
    fin_cases v <;> exact isClosed_Icc
  have hX_cov : 𝕏 ⊆ ⋃ v, cells v := by
    intro x hx
    simp only [𝕏, Set.mem_Icc] at hx
    by_cases h1 : x ≤ -1
    · exact Set.mem_iUnion.mpr ⟨0, show x ∈ Set.Icc (-5 : ℝ) (-1) from ⟨hx.1, h1⟩⟩
    · by_cases h2 : x ≤ 1
      · exact Set.mem_iUnion.mpr ⟨1, show x ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith, h2⟩⟩
      · exact Set.mem_iUnion.mpr ⟨2, show x ∈ Set.Icc (1 : ℝ) 5 from ⟨by linarith, hx.2⟩⟩
  have hnhd : largestControlInvariantSet f 𝕏 𝕌 ⊆ interior (⋃ v, cells v) := by
    have hsub_oo : largestControlInvariantSet f 𝕏 𝕌 ⊆ Set.Ioo (-5 : ℝ) 5 := by
      intro x hx
      obtain ⟨u, hu, hfx⟩ := (isControlInvariantSet_largestControlInvariantSet f 𝕏 𝕌).2 x hx
      have hfx' := largestControlInvariantSet_subset f 𝕏 𝕌 hfx
      simp only [𝕌, 𝕏, f, Set.mem_Icc] at hu hfx'
      exact ⟨by linarith, by linarith⟩
    have hint_eq : interior 𝕏 = Set.Ioo (-5 : ℝ) 5 := interior_Icc
    exact hsub_oo.trans (hint_eq ▸ interior_mono hX_cov)
  exact ⟨hzero, hclosed, hnhd,
    isClosed_nonLeavingSet (symbolicImage (setValuedMap f 𝕌) cells) hclosed,
    largestControlInvariantSet_subset_interior_nonLeavingSet hclosed hnhd⟩

end ConvergenceAndNonVacuity

end Papers.arxiv_2205_05622
