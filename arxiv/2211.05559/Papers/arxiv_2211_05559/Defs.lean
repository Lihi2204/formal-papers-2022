module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Damnjanović and Dragan Stevanović,
   "Greedy trees have minimum Sombor indices", arXiv:2211.05559v1,
   https://arxiv.org/abs/2211.05559v1 (Publ. Inst. Math. 113 (2023) 57-65;
   DOI: 10.2298/PIM2327057D). Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GreedyTree
public import PaperLib.Combinatorics.TopologicalIndex.Degree

/-!
# Core Definitions for Greedy Trees and the Pseudo-Sombor Index (`arXiv:2211.05559`)

This module defines the paper-specific quantities from Sections 1–2 of Ivan Damnjanović and
Dragan Stevanović, *"Greedy trees have minimum Sombor indices"* (`arXiv:2211.05559`), strictly
inside `namespace Papers.«arxiv-2211.05559»` on top of the canonical `PaperLib` carriers
(`SimpleGraph.somborIndex`, `SimpleGraph.treesWithDegreeSeq`, `SimpleGraph.greedyTree`,
`SimpleGraph.bfsOrder`):

- `somborValues` ($Z_D$), `minSomborValue` ($z_D^{(1)}$), `secondMinSomborValue` ($z_D^{(2)}$), and
  perturbation step `scoreStep` ($q_D$).
- `vertexScore` ($\mathrm{scr}(u) = \deg(u) - (u + 1)\,q_D$ for 0-indexed `u : Fin n`),
  `pseudoSomborIndex` ($\mathrm{pSO}(T)$), and `pseudoSomborValues`.
- Definitional unfolding lemmas (`*_def`), `DecidableRel`-congruence lemmas
  (`somborIndex_congr_decidable`, `vertexScore_congr_decidable`,
  `pseudoSomborIndex_congr_decidable`), `@[simp]` membership characterizations, and 1-to-1 recalls
  of `PaperLib` lemmas (`somborIndex_eq_edgeDegreeSum`, `greedyTree_mem_treesWithDegreeSeq`,
  `bfsOrder_eq_finRange_iff_eq_greedyTree`).
-/

public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2211_05559

/-! ### 1. Section 1 Recalls: Sombor Index, Degree-Prescribed Trees, and Greedy Tree -/

section Section1Recalls

/-- Recall of `SimpleGraph.somborIndex_def`: the Sombor index
$\mathrm{SO}(G) = \sum_{u \sim v} \sqrt{\deg(u)^2 + \deg(v)^2}$. -/
theorem somborIndex_eq_edgeDegreeSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.somborIndex =
      G.edgeDegreeSum (fun x y ↦ Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
        (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) :=
  G.somborIndex_def

/-- `SimpleGraph.somborIndex` does not depend on the `DecidableRel` instance on adjacency. -/
theorem somborIndex_congr_decidable {V : Type*} [Fintype V] (G : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel G.Adj) :
    @SimpleGraph.somborIndex V _ G inst₁ = @SimpleGraph.somborIndex V _ G inst₂ :=
  Subsingleton.elim inst₁ inst₂ ▸ rfl

/-- Recall of `SimpleGraph.greedyTree_mem_treesWithDegreeSeq`: for any antitone degree sequence
`d : Fin n → ℕ` with `(treesWithDegreeSeq d).Nonempty`, `greedyTree d ∈ treesWithDegreeSeq d`. -/
theorem greedyTree_mem_treesWithDegreeSeq {n : ℕ} {d : Fin n → ℕ} (hd : Antitone d)
    (hne : (treesWithDegreeSeq d).Nonempty) :
    greedyTree d ∈ treesWithDegreeSeq d :=
  SimpleGraph.greedyTree_mem_treesWithDegreeSeq hd hne

/-- Recall of `SimpleGraph.bfsOrder_eq_finRange_iff_eq_greedyTree`: `greedyTree d` is the unique
tree in `treesWithDegreeSeq d` whose breadth-first traversal from `0` is `List.finRange n`. -/
theorem bfsOrder_eq_finRange_iff_eq_greedyTree {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : Antitone d) {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T ∈ treesWithDegreeSeq d) :
    T.bfsOrder ⟨0, hn⟩ = List.finRange n ↔ T = greedyTree d :=
  SimpleGraph.bfsOrder_eq_finRange_iff_eq_greedyTree hn hd hT

end Section1Recalls

/-! ### 2. Sombor Value Spectrum $Z_D$ and Perturbation Step $q_D$ -/

section SpectrumAndStep

/-- The finite set $Z_D = \{\mathrm{SO}(T) : T \in \mathcal{T}_D\}$ of Sombor index values attained
by trees on `Fin n` with degree sequence `d`. -/
@[expose] noncomputable def somborValues {n : ℕ} (d : Fin n → ℕ) : Finset ℝ :=
  (finite_treesWithDegreeSeq d).toFinset.image
    (fun T ↦ @SimpleGraph.somborIndex _ _ T (Classical.decRel T.Adj))

/-- Definitional unfolding of `somborValues`. -/
theorem somborValues_def {n : ℕ} (d : Fin n → ℕ) :
    somborValues d =
      (finite_treesWithDegreeSeq d).toFinset.image
        (fun T ↦ @SimpleGraph.somborIndex _ _ T (Classical.decRel T.Adj)) := rfl

@[simp, grind =]
theorem mem_somborValues_iff {n : ℕ} {d : Fin n → ℕ} {x : ℝ} :
    x ∈ somborValues d ↔
      ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
        T ∈ treesWithDegreeSeq d ∧ T.somborIndex = x := by
  rw [somborValues_def, Finset.mem_image]
  constructor
  · rintro ⟨T, hT, hx⟩
    exact ⟨T, Classical.decRel T.Adj, (Set.Finite.mem_toFinset _).mp hT, hx⟩
  · rintro ⟨T, inst, hT, rfl⟩
    exact ⟨T, (Set.Finite.mem_toFinset _).mpr hT,
      somborIndex_congr_decidable T (Classical.decRel T.Adj) inst⟩

/-- The Sombor index of every tree in `treesWithDegreeSeq d` belongs to `somborValues d`. -/
theorem somborIndex_mem_somborValues {n : ℕ} {d : Fin n → ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d) :
    T.somborIndex ∈ somborValues d :=
  mem_somborValues_iff.mpr ⟨T, inferInstance, hT, rfl⟩

/-- The minimum Sombor value $z_D^{(1)} = \min Z_D$ over `treesWithDegreeSeq d` (or `0` if empty).
-/
@[expose] noncomputable def minSomborValue {n : ℕ} (d : Fin n → ℕ) : ℝ :=
  if h : (somborValues d).Nonempty then (somborValues d).min' h else 0

/-- Definitional unfolding of `minSomborValue`. -/
theorem minSomborValue_def {n : ℕ} (d : Fin n → ℕ) :
    minSomborValue d = if h : (somborValues d).Nonempty then (somborValues d).min' h else 0 := rfl

/-- The second-smallest Sombor value $z_D^{(2)} = \min (Z_D \setminus \{z_D^{(1)}\})$ (or `0` when
`#(somborValues d) < 2`). -/
@[expose] noncomputable def secondMinSomborValue {n : ℕ} (d : Fin n → ℕ) : ℝ :=
  let s := (somborValues d).erase (minSomborValue d)
  if h : s.Nonempty then s.min' h else 0

/-- Definitional unfolding of `secondMinSomborValue`. -/
theorem secondMinSomborValue_def {n : ℕ} (d : Fin n → ℕ) :
    secondMinSomborValue d =
      let s := (somborValues d).erase (minSomborValue d)
      if h : s.Nonempty then s.min' h else 0 := rfl

/-- Perturbation step constant $q_D$: $\min\{1/(2n),\, (z_D^{(2)} - z_D^{(1)}) / (4 n^3 \sqrt{2})\}$
when `2 ≤ #(somborValues d)`, and $1/(2n)$ otherwise. -/
@[expose] noncomputable def scoreStep {n : ℕ} (d : Fin n → ℕ) : ℝ :=
  if 2 ≤ #(somborValues d) then
    min (1 / (2 * (n : ℝ)))
      ((secondMinSomborValue d - minSomborValue d) / (4 * (n : ℝ) ^ 3 * Real.sqrt 2))
  else
    1 / (2 * (n : ℝ))

/-- Definitional unfolding of `scoreStep`. -/
theorem scoreStep_def {n : ℕ} (d : Fin n → ℕ) :
    scoreStep d =
      if 2 ≤ #(somborValues d) then
        min (1 / (2 * (n : ℝ)))
          ((secondMinSomborValue d - minSomborValue d) / (4 * (n : ℝ) ^ 3 * Real.sqrt 2))
      else
        1 / (2 * (n : ℝ)) := rfl

end SpectrumAndStep

/-! ### 3. Vertex Score $\mathrm{scr}(u)$ and Pseudo-Sombor Index $\mathrm{pSO}(T)$ -/

section ScoreAndPseudoSombor

/-- Perturbed **vertex score** $\mathrm{scr}(u) = \deg_T(u) - (u + 1)\,q_D$ of vertex `u : Fin n`
in `T` (where `(u : ℕ) + 1` represents the 1-based vertex label in `{1, ..., n}`). -/
@[expose] noncomputable def vertexScore {n : ℕ} (d : Fin n → ℕ) (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (u : Fin n) : ℝ :=
  (T.degree u : ℝ) - ((u : ℕ) + 1 : ℝ) * scoreStep d

/-- Definitional unfolding of `vertexScore`. -/
theorem vertexScore_def {n : ℕ} (d : Fin n → ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (u : Fin n) :
    vertexScore d T u = (T.degree u : ℝ) - ((u : ℕ) + 1 : ℝ) * scoreStep d := rfl

/-- `vertexScore` is independent of the `DecidableRel` instance on `T.Adj`. -/
theorem vertexScore_congr_decidable {n : ℕ} (d : Fin n → ℕ) (T : SimpleGraph (Fin n))
    (inst₁ inst₂ : DecidableRel T.Adj) (u : Fin n) :
    @vertexScore n d T inst₁ u = @vertexScore n d T inst₂ u :=
  Subsingleton.elim inst₁ inst₂ ▸ rfl

/-- The auxiliary **pseudo-Sombor index**
$\mathrm{pSO}(T) = \sum_{uv \in E(T)} \sqrt{\mathrm{scr}(u)^2 + \mathrm{scr}(v)^2}$. -/
@[expose] noncomputable def pseudoSomborIndex {n : ℕ} (d : Fin n → ℕ) (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] : ℝ :=
  T.edgeWeightSum
    (fun u v ↦ Real.sqrt (vertexScore d T u ^ 2 + vertexScore d T v ^ 2))
    (fun u v ↦ by rw [add_comm])

/-- Definitional unfolding of `pseudoSomborIndex`. -/
theorem pseudoSomborIndex_def {n : ℕ} (d : Fin n → ℕ) (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] :
    pseudoSomborIndex d T =
      T.edgeWeightSum
        (fun u v ↦ Real.sqrt (vertexScore d T u ^ 2 + vertexScore d T v ^ 2))
        (fun u v ↦ by rw [add_comm]) := rfl

/-- `pseudoSomborIndex` is independent of the `DecidableRel` instance on `T.Adj`. -/
theorem pseudoSomborIndex_congr_decidable {n : ℕ} (d : Fin n → ℕ) (T : SimpleGraph (Fin n))
    (inst₁ inst₂ : DecidableRel T.Adj) :
    @pseudoSomborIndex n d T inst₁ = @pseudoSomborIndex n d T inst₂ :=
  Subsingleton.elim inst₁ inst₂ ▸ rfl

/-- The finite set of pseudo-Sombor index values attained on `treesWithDegreeSeq d`. -/
@[expose] noncomputable def pseudoSomborValues {n : ℕ} (d : Fin n → ℕ) : Finset ℝ :=
  (finite_treesWithDegreeSeq d).toFinset.image
    (fun T ↦ @pseudoSomborIndex n d T (Classical.decRel T.Adj))

/-- Definitional unfolding of `pseudoSomborValues`. -/
theorem pseudoSomborValues_def {n : ℕ} (d : Fin n → ℕ) :
    pseudoSomborValues d =
      (finite_treesWithDegreeSeq d).toFinset.image
        (fun T ↦ @pseudoSomborIndex n d T (Classical.decRel T.Adj)) := rfl

@[simp, grind =]
theorem mem_pseudoSomborValues_iff {n : ℕ} {d : Fin n → ℕ} {x : ℝ} :
    x ∈ pseudoSomborValues d ↔
      ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
        T ∈ treesWithDegreeSeq d ∧ pseudoSomborIndex d T = x := by
  rw [pseudoSomborValues_def, Finset.mem_image]
  constructor
  · rintro ⟨T, hT, hx⟩
    exact ⟨T, Classical.decRel T.Adj, (Set.Finite.mem_toFinset _).mp hT, hx⟩
  · rintro ⟨T, inst, hT, rfl⟩
    exact ⟨T, (Set.Finite.mem_toFinset _).mpr hT,
      pseudoSomborIndex_congr_decidable d T (Classical.decRel T.Adj) inst⟩

/-- The pseudo-Sombor index of every tree in `treesWithDegreeSeq d` belongs to
`pseudoSomborValues d`. -/
theorem pseudoSomborIndex_mem_pseudoSomborValues {n : ℕ} {d : Fin n → ℕ}
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T ∈ treesWithDegreeSeq d) :
    pseudoSomborIndex d T ∈ pseudoSomborValues d :=
  mem_pseudoSomborValues_iff.mpr ⟨T, inferInstance, hT, rfl⟩

end ScoreAndPseudoSombor

end Papers.arxiv_2211_05559
