/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiling Zheng, Xian'an Jin,
   "Arithmetic-Geometric spectral radii of Unicyclic graphs", arXiv:2205.04924,
   https://arxiv.org/abs/2205.04924. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import PaperLib.Combinatorics.WeightedSpectrum.Weights
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Star

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Definitions and Candidate Unicyclic Graph Families for `arxiv-2205.04924`

This module formalizes the core definitions and candidate unicyclic graph families from
Ruiling Zheng and Xian'an Jin, *"Arithmetic-Geometric spectral radii of Unicyclic graphs"*
(`arXiv:2205.04924v1`):

1. **Arithmetic-geometric matrix, spectral radius, and characteristic polynomial**:
   - `agMatrix G`: the arithmetic-geometric matrix $A_{ag}(G) = G.\text{weightedAdjMatrix }
     \text{agWeight}$ whose $(u, v)$-entry is $\frac{d_u + d_v}{2\sqrt{d_u d_v}}$ if $u \sim v$
     and $0$ otherwise.
   - `agSpectralRadius G`: the arithmetic-geometric spectral radius $\rho_{ag}(G) =
     \rho(A_{ag}(G))$, bridged with `Matrix.IsSymm.maxEigenvalue` and
     `SimpleGraph.weightedSpectralRadius`.
   - `agCharpoly G`: the characteristic polynomial $\Phi(G, \rho) = \det(\rho I - A_{ag}(G))$.
   - `randicMatrix G`, `abcIndex G`, `abcMatrix G`, and `firstZagrebIndex G` from Section 1.
2. **Candidate unicyclic graphs of order $n \ge 5$**:
   - `starPlusEdgeGraph n` ($S_n + e$, imported from
     `PaperLib.Combinatorics.WeightedSpectrum.Graphs`): maximum degree $\Delta = n - 1$.
   - `unicyclicG1 n` ($G_1$, Fig. 1): quadrangle $0 - 1 - 2 - 3 - 0$ with $n - 4$ pendant edges
     incident to vertex $0$ ($\Delta = n - 2$).
   - `unicyclicG2 n` ($G_2$, Fig. 1): $S_{n-1} + e$ (triangle $0 - 1 - 2 - 0$ with $n - 4$
     pendant edges at $0$) plus a pendant edge $\{1, 3\}$ at degree-2 vertex $1$ ($\Delta = n - 2$).
   - `unicyclicG3 n` ($G_3$, Fig. 1): $S_{n-1} + e$ plus a pendant edge $\{3, 4\}$ at degree-1
     vertex $3$ ($\Delta = n - 2$).
   - `unicyclicU n i` ($U_{n,1}, \dots, U_{n,12}$, Fig. 2): the twelve unicyclic graphs of order
     $n$ with maximum degree $\Delta = n - 3$.
3. **Characteristic polynomial factor functions**:
   - `g1Poly`, `g2Poly`, `g3Poly`, `t1Poly`, and `Phi1`, `Phi2`, `Phi3`, `PhiStarPlusEdge` from
     Section 3 (Lemmas 3.3 and 3.4).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2205_04924

open SimpleGraph

/-! ### 1. Arithmetic-Geometric Matrix, Spectral Radius, and Topological Indices (§1) -/

section AgMatrix

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **arithmetic-geometric matrix** $A_{ag}(G)$ of a finite simple graph $G$ (§1, p. 2),
whose $(u, v)$-entry is $\frac{d_u + d_v}{2\sqrt{d_u d_v}}$ if $u$ and $v$ are adjacent and $0$
otherwise. -/
noncomputable def agMatrix : Matrix V V ℝ :=
  G.weightedAdjMatrix agWeight

theorem agMatrix_def : agMatrix G = G.weightedAdjMatrix agWeight := by rfl

@[simp]
theorem agMatrix_apply (u v : V) :
    agMatrix G u v =
      if G.Adj u v then
        ((G.degree u : ℝ) + (G.degree v : ℝ)) /
          (2 * Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)))
      else 0 := by
  rw [agMatrix_def, weightedAdjMatrix_apply, agWeight_def]

theorem agMatrix_apply_self (u : V) : agMatrix G u u = 0 := by
  simp [agMatrix_apply]

theorem isSymm_agMatrix : (agMatrix G).IsSymm :=
  G.isSymm_weightedAdjMatrix agWeight agWeight_comm

theorem isHermitian_agMatrix : (agMatrix G).IsHermitian :=
  G.isHermitian_weightedAdjMatrix agWeight agWeight_comm

theorem agMatrix_entry_nonneg (u v : V) : 0 ≤ agMatrix G u v := by
  rw [agMatrix_apply]
  split_ifs with h
  · positivity
  · exact le_rfl

private lemma degree_cast_pos_of_adj {u v : V} (h : G.Adj u v) : 0 < (G.degree u : ℝ) := by
  rw [Nat.cast_pos, ← G.card_neighborFinset_eq_degree, Finset.card_pos]
  exact ⟨v, (G.mem_neighborFinset u v).mpr h⟩

theorem agMatrix_entry_pos {u v : V} (h : G.Adj u v) : 0 < agMatrix G u v := by
  have hu : 0 < (G.degree u : ℝ) := degree_cast_pos_of_adj G h
  have hv : 0 < (G.degree v : ℝ) := degree_cast_pos_of_adj G h.symm
  rw [agMatrix_def, weightedAdjMatrix_apply]
  simp only [h, ↓reduceIte]
  exact agWeight_pos hu hv

theorem one_le_agMatrix_of_adj {u v : V} (h : G.Adj u v) : 1 ≤ agMatrix G u v := by
  have hu : 0 < (G.degree u : ℝ) := degree_cast_pos_of_adj G h
  have hv : 0 < (G.degree v : ℝ) := degree_cast_pos_of_adj G h.symm
  rw [agMatrix_def, weightedAdjMatrix_apply]
  simp only [h, ↓reduceIte]
  exact one_le_agWeight hu hv

theorem adjMatrix_le_agMatrix (u v : V) : G.adjMatrix ℝ u v ≤ agMatrix G u v := by
  by_cases h : G.Adj u v
  · simp only [adjMatrix_apply, h, ↓reduceIte]
    exact one_le_agMatrix_of_adj G h
  · simp [adjMatrix_apply, agMatrix_apply, h]

/-- On any $d$-regular graph with $d \ge 1$, the arithmetic-geometric matrix coincides with the
ordinary adjacency matrix $A(G)$. -/
theorem agMatrix_eq_adjMatrix_of_isRegularOfDegree {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 1 ≤ d) : agMatrix G = G.adjMatrix ℝ := by
  rw [agMatrix_def, G.weightedAdjMatrix_eq_smul_adjMatrix_of_isRegularOfDegree agWeight hreg,
    agWeight_self (Nat.cast_pos.mpr hd), one_smul]

/-- The **arithmetic-geometric spectral radius** $\rho_{ag}(G) = \rho(A_{ag}(G))$ of a finite
simple graph $G$ (§1, p. 2). -/
noncomputable def agSpectralRadius : ℝ :=
  (agMatrix G).realSpectralRadius

theorem agSpectralRadius_def : agSpectralRadius G = (agMatrix G).realSpectralRadius := by rfl

theorem agSpectralRadius_nonneg : 0 ≤ agSpectralRadius G :=
  (agMatrix G).realSpectralRadius_nonneg

theorem agSpectralRadius_eq_maxEigenvalue [Nonempty V] :
    agSpectralRadius G = (isSymm_agMatrix G).maxEigenvalue :=
  (isSymm_agMatrix G).realSpectralRadius_eq_maxEigenvalue_of_nonneg (agMatrix_entry_nonneg G)

theorem agSpectralRadius_eq_weightedSpectralRadius [DecidableEq V] [Nonempty V] :
    agSpectralRadius G = G.weightedSpectralRadius agWeight agWeight_comm := by
  rw [agSpectralRadius_eq_maxEigenvalue, (isSymm_agMatrix G).maxEigenvalue_eq_eigenvalues₀_zero,
    weightedSpectralRadius_def, weightedAdjEigenvalues_def]
  rfl

/-- The **arithmetic-geometric characteristic polynomial** $\Phi(G, \rho) =
\det(\rho I - A_{ag}(G))$ (§1, p. 2). -/
noncomputable def agCharpoly [DecidableEq V] : ℝ[X] :=
  (agMatrix G).charpoly

theorem agCharpoly_def [DecidableEq V] : agCharpoly G = (agMatrix G).charpoly := by rfl

/-- The Randić matrix $R(G)$ (§1, p. 1). -/
noncomputable def randicMatrix : Matrix V V ℝ :=
  G.weightedAdjMatrix randicWeight

theorem randicMatrix_def : randicMatrix G = G.weightedAdjMatrix randicWeight := by rfl

/-- The atom-bond connectivity ($ABC$) index $ABC(G)$ (§1, p. 2). -/
noncomputable def abcIndex : ℝ :=
  G.degreeTopologicalIndex abcWeight

theorem abcIndex_def : abcIndex G = G.degreeTopologicalIndex abcWeight := by rfl

/-- The atom-bond connectivity ($ABC$) matrix $\Omega(G)$ (§1, p. 2). -/
noncomputable def abcMatrix : Matrix V V ℝ :=
  G.weightedAdjMatrix abcWeight

theorem abcMatrix_def : abcMatrix G = G.weightedAdjMatrix abcWeight := by rfl

/-- The first Zagreb index $M_1(G) = \sum_{u v \in E(G)} (d_u + d_v)$ (§1, p. 2). -/
noncomputable def firstZagrebIndex : ℝ :=
  G.degreeTopologicalIndex firstZagrebWeight

theorem firstZagrebIndex_def :
    firstZagrebIndex G = G.degreeTopologicalIndex firstZagrebWeight := by rfl

end AgMatrix

section AgIso

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Graph-isomorphism invariance of the arithmetic-geometric characteristic polynomial. -/
theorem Iso.agCharpoly_eq [DecidableEq V] [DecidableEq W] (e : G ≃g H) :
    agCharpoly G = agCharpoly H :=
  e.charpoly_weightedAdjMatrix_eq agWeight

/-- Graph-isomorphism invariance of the arithmetic-geometric spectral radius. -/
theorem Iso.agSpectralRadius_eq (e : G ≃g H) :
    agSpectralRadius G = agSpectralRadius H := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rcases isEmpty_or_nonempty W with hW | hW
    · simp [agSpectralRadius_def]
    · exact False.elim (hV.false (e.symm (Classical.arbitrary W)))
  · rcases isEmpty_or_nonempty W with hW | hW
    · exact False.elim (hW.false (e (Classical.arbitrary V)))
    · rw [agSpectralRadius_eq_weightedSpectralRadius, agSpectralRadius_eq_weightedSpectralRadius]
      exact e.weightedSpectralRadius_eq agWeight agWeight_comm

end AgIso

section AgPerronFrobenius

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma pos_of_adj_of_agMatrix_mulVec_eq_smul {w : V → ℝ} (hw : ∀ u, 0 ≤ w u) {r : ℝ}
    (hAw : agMatrix G *ᵥ w = r • w) {u v : V} (h : G.Adj u v) (hu : 0 < w u) : 0 < w v := by
  have hrow : r * w v = ∑ x : V, agMatrix G v x * w x := by
    simpa [Matrix.mulVec, dotProduct] using (congrFun hAw v).symm
  have hterm : 0 < agMatrix G v u * w u := mul_pos (agMatrix_entry_pos G h.symm) hu
  have hsum : agMatrix G v u * w u ≤ ∑ x : V, agMatrix G v x * w x :=
    Finset.single_le_sum (fun x _ ↦ mul_nonneg (agMatrix_entry_nonneg G v x) (hw x))
      (Finset.mem_univ u)
  have hrw : 0 < r * w v := by linarith
  by_contra hnp
  have hwv0 : w v = 0 := le_antisymm (not_lt.mp hnp) (hw v)
  rw [hwv0, mul_zero] at hrw
  exact lt_irrefl 0 hrw

private lemma pos_of_walk_of_agMatrix_mulVec_eq_smul {w : V → ℝ} (hw : ∀ u, 0 ≤ w u) {r : ℝ}
    (hAw : agMatrix G *ᵥ w = r • w) :
    ∀ {u v : V}, G.Walk u v → 0 < w u → 0 < w v
  | _, _, .nil, hu => hu
  | _, _, .cons h p, hu =>
    pos_of_walk_of_agMatrix_mulVec_eq_smul hw hAw p
      (pos_of_adj_of_agMatrix_mulVec_eq_smul hw hAw h hu)

/-- For any connected graph $G$, $A_{ag}(G)$ admits a strictly positive eigenvector for
$\rho_{ag}(G)$. -/
theorem Connected.exists_pos_eigenvector_agMatrix (hG : G.Connected) :
    ∃ w : V → ℝ, (∀ u : V, 0 < w u) ∧ agMatrix G *ᵥ w = agSpectralRadius G • w := by
  have : Nonempty V := hG.nonempty
  obtain ⟨r, hr0, hρ, w, hw_nonneg, hw_ne, hAw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (agMatrix_entry_nonneg G)
  have hr_eq : agSpectralRadius G = r := by
    rw [agSpectralRadius_def, Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ ((agMatrix G).map (↑) : Matrix V V ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  obtain ⟨u₀, hu₀_ne⟩ := Function.ne_iff.mp hw_ne
  have hu₀_pos : 0 < w u₀ := lt_of_le_of_ne (hw_nonneg u₀) (Ne.symm hu₀_ne)
  refine ⟨w, fun u ↦ ?_, hr_eq ▸ hAw⟩
  obtain ⟨p⟩ := hG u₀ u
  exact pos_of_walk_of_agMatrix_mulVec_eq_smul hw_nonneg hAw p hu₀_pos

end AgPerronFrobenius

/-! ### 2. Candidate Unicyclic Graph Families $G_1, G_2, G_3$ (Fig. 1) and $U_{n,1..12}$ (Fig. 2) -/

/-- The unicyclic graph $G_1$ of order $n \ge 5$ (§3, p. 5, Fig. 1), obtained from a quadrangle
$0 - 1 - 2 - 3 - 0$ by adding $n - 4$ pendant edges incident to vertex $0$. -/
def unicyclicG1 (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧
      ((u.val = 0 ∧ (v.val = 1 ∨ 3 ≤ v.val)) ∨
       (v.val = 0 ∧ (u.val = 1 ∨ 3 ≤ u.val)) ∨
       (u.val = 2 ∧ (v.val = 1 ∨ v.val = 3)) ∨
       (v.val = 2 ∧ (u.val = 1 ∨ u.val = 3)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem unicyclicG1_adj {n : ℕ} (u v : Fin n) :
    (unicyclicG1 n).Adj u v ↔
      u ≠ v ∧
        ((u.val = 0 ∧ (v.val = 1 ∨ 3 ≤ v.val)) ∨
         (v.val = 0 ∧ (u.val = 1 ∨ 3 ≤ u.val)) ∨
         (u.val = 2 ∧ (v.val = 1 ∨ v.val = 3)) ∨
         (v.val = 2 ∧ (u.val = 1 ∨ u.val = 3))) := by rfl

instance instDecidableRelUnicyclicG1 (n : ℕ) : DecidableRel (unicyclicG1 n).Adj :=
  fun u v ↦ decidable_of_iff' _ (unicyclicG1_adj u v)

/-- The unicyclic graph $G_2$ of order $n \ge 5$ (§3, p. 5, Fig. 1), obtained from $S_{n-1} + e$
by adding a pendant edge incident to a vertex of degree two. -/
def unicyclicG2 (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧
      ((u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ 4 ≤ v.val)) ∨
       (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ 4 ≤ u.val)) ∨
       (u.val = 1 ∧ (v.val = 2 ∨ v.val = 3)) ∨
       (v.val = 1 ∧ (u.val = 2 ∨ u.val = 3)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem unicyclicG2_adj {n : ℕ} (u v : Fin n) :
    (unicyclicG2 n).Adj u v ↔
      u ≠ v ∧
        ((u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ 4 ≤ v.val)) ∨
         (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ 4 ≤ u.val)) ∨
         (u.val = 1 ∧ (v.val = 2 ∨ v.val = 3)) ∨
         (v.val = 1 ∧ (u.val = 2 ∨ u.val = 3))) := by rfl

instance instDecidableRelUnicyclicG2 (n : ℕ) : DecidableRel (unicyclicG2 n).Adj :=
  fun u v ↦ decidable_of_iff' _ (unicyclicG2_adj u v)

/-- The unicyclic graph $G_3$ of order $n \ge 5$ (§3, p. 5, Fig. 1), obtained from $S_{n-1} + e$
by adding a pendant edge incident to a vertex of degree one. -/
def unicyclicG3 (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧
      ((u.val = 0 ∧ v.val ≠ 4) ∨
       (v.val = 0 ∧ u.val ≠ 4) ∨
       (u.val = 1 ∧ v.val = 2) ∨
       (v.val = 1 ∧ u.val = 2) ∨
       (u.val = 3 ∧ v.val = 4) ∨
       (v.val = 3 ∧ u.val = 4))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem unicyclicG3_adj {n : ℕ} (u v : Fin n) :
    (unicyclicG3 n).Adj u v ↔
      u ≠ v ∧
        ((u.val = 0 ∧ v.val ≠ 4) ∨
         (v.val = 0 ∧ u.val ≠ 4) ∨
         (u.val = 1 ∧ v.val = 2) ∨
         (v.val = 1 ∧ u.val = 2) ∨
         (u.val = 3 ∧ v.val = 4) ∨
         (v.val = 3 ∧ u.val = 4)) := by rfl

instance instDecidableRelUnicyclicG3 (n : ℕ) : DecidableRel (unicyclicG3 n).Adj :=
  fun u v ↦ decidable_of_iff' _ (unicyclicG3_adj u v)

/-- Directed core/pendant edge specification for the twelve unicyclic graphs $U_{n,1}, \dots,
U_{n,12}$ with maximum degree $\Delta = n - 3$ (Fig. 2, p. 9 and Table 2, p. 11). -/
@[expose]
def unicyclicUDirEdge (idx : Fin 12) (a b : ℕ) : Prop :=
  match idx.val with
  | 0 => (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3 ∨ 6 ≤ b)) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨
      (a = 4 ∧ b = 5)
  | 1 => (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3 ∨ 6 ≤ b)) ∨ (a = 1 ∧ b = 2) ∨
      (a = 3 ∧ (b = 4 ∨ b = 5))
  | 2 => (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 5 ∨ 7 ≤ b)) ∨ (a = 1 ∧ b = 2) ∨
      (a = 3 ∧ b = 4) ∨ (a = 5 ∧ b = 6)
  | 3 => (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 4 ∨ 6 ≤ b)) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
      (a = 4 ∧ b = 5)
  | 4 => (a = 0 ∧ (b = 1 ∨ b = 2 ∨ 5 ≤ b)) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
      (a = 3 ∧ b = 4)
  | 5 => (a = 0 ∧ (b = 1 ∨ b = 2 ∨ 5 ≤ b)) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ (b = 3 ∨ b = 4))
  | 6 => (a = 0 ∧ (b = 1 ∨ b = 2 ∨ 5 ≤ b)) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
      (a = 2 ∧ b = 4)
  | 7 => (a = 0 ∧ (b = 1 ∨ 4 ≤ b)) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 1 ∧ b = 3)
  | 8 => (a = 0 ∧ (b = 1 ∨ b = 3 ∨ b = 4 ∨ 6 ≤ b)) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
      (a = 4 ∧ b = 5)
  | 9 => (a = 0 ∧ (b = 1 ∨ b = 3 ∨ 5 ≤ b)) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
      (a = 3 ∧ b = 4)
  | 10 => (a = 0 ∧ (b = 1 ∨ b = 3 ∨ 5 ≤ b)) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
      (a = 2 ∧ b = 4)
  | _ => (a = 0 ∧ (b = 1 ∨ b = 4 ∨ 5 ≤ b)) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
      (a = 3 ∧ b = 4)

instance instDecidableUnicyclicUDirEdge (idx : Fin 12) (a b : ℕ) :
    Decidable (unicyclicUDirEdge idx a b) := by
  unfold unicyclicUDirEdge
  split <;> infer_instance

/-- The twelve unicyclic graphs $U_{n,1}, \dots, U_{n,12}$ of order $n$ with maximum degree
$\Delta = n - 3$ (Fig. 2, p. 9; indexed by `idx : Fin 12` corresponding to $i = 1, \dots, 12$). -/
def unicyclicU (n : ℕ) (idx : Fin 12) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (unicyclicUDirEdge idx u.val v.val ∨ unicyclicUDirEdge idx v.val u.val)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem unicyclicU_adj {n : ℕ} (idx : Fin 12) (u v : Fin n) :
    (unicyclicU n idx).Adj u v ↔
      u ≠ v ∧ (unicyclicUDirEdge idx u.val v.val ∨ unicyclicUDirEdge idx v.val u.val) := by rfl

instance instDecidableRelUnicyclicU (n : ℕ) (idx : Fin 12) :
    DecidableRel (unicyclicU n idx).Adj :=
  fun u v ↦ decidable_of_iff' _ (unicyclicU_adj idx u v)

/-! ### 3. Neighbor Finsets and Degrees of $G_1, G_2, G_3$ -/

section DegreesG1

theorem neighborFinset_unicyclicG1_zero {n : ℕ} (hn : 4 ≤ n) :
    (unicyclicG1 n).neighborFinset ⟨0, by omega⟩ =
      ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n))ᶜ := by
  ext v
  simp only [mem_neighborFinset, unicyclicG1_adj, Finset.mem_compl, Finset.mem_insert,
    Finset.mem_singleton, ne_eq, Fin.ext_iff]
  grind

theorem neighborFinset_unicyclicG1_one {n : ℕ} (hn : 4 ≤ n) :
    (unicyclicG1 n).neighborFinset ⟨1, by omega⟩ = {⟨0, by omega⟩, ⟨2, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, unicyclicG1_adj, Finset.mem_insert, Finset.mem_singleton,
    ne_eq, Fin.ext_iff]
  grind

theorem neighborFinset_unicyclicG1_two {n : ℕ} (hn : 4 ≤ n) :
    (unicyclicG1 n).neighborFinset ⟨2, by omega⟩ = {⟨1, by omega⟩, ⟨3, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, unicyclicG1_adj, Finset.mem_insert, Finset.mem_singleton,
    ne_eq, Fin.ext_iff]
  grind

theorem neighborFinset_unicyclicG1_three {n : ℕ} (hn : 4 ≤ n) :
    (unicyclicG1 n).neighborFinset ⟨3, by omega⟩ = {⟨0, by omega⟩, ⟨2, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, unicyclicG1_adj, Finset.mem_insert, Finset.mem_singleton,
    ne_eq, Fin.ext_iff]
  grind

theorem neighborFinset_unicyclicG1_of_four_le {n : ℕ} {v : Fin n} (hv : 4 ≤ v.val) :
    (unicyclicG1 n).neighborFinset v = {⟨0, by omega⟩} := by
  ext u
  simp only [mem_neighborFinset, unicyclicG1_adj, Finset.mem_singleton, ne_eq, Fin.ext_iff]
  omega

@[simp]
theorem degree_unicyclicG1_zero {n : ℕ} (hn : 4 ≤ n) :
    (unicyclicG1 n).degree ⟨0, by omega⟩ = n - 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_unicyclicG1_zero hn, Finset.card_compl,
    Finset.card_pair (by simp [Fin.ext_iff]), Fintype.card_fin]

@[simp]
theorem degree_unicyclicG1_one {n : ℕ} (hn : 4 ≤ n) :
    (unicyclicG1 n).degree ⟨1, by omega⟩ = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_unicyclicG1_one hn,
    Finset.card_pair (by simp [Fin.ext_iff])]

@[simp]
theorem degree_unicyclicG1_two {n : ℕ} (hn : 4 ≤ n) :
    (unicyclicG1 n).degree ⟨2, by omega⟩ = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_unicyclicG1_two hn,
    Finset.card_pair (by simp [Fin.ext_iff])]

@[simp]
theorem degree_unicyclicG1_three {n : ℕ} (hn : 4 ≤ n) :
    (unicyclicG1 n).degree ⟨3, by omega⟩ = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_unicyclicG1_three hn,
    Finset.card_pair (by simp [Fin.ext_iff])]

theorem degree_unicyclicG1_of_four_le {n : ℕ} {v : Fin n} (hv : 4 ≤ v.val) :
    (unicyclicG1 n).degree v = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_unicyclicG1_of_four_le hv,
    Finset.card_singleton]

end DegreesG1

section DegreesG2

theorem neighborFinset_unicyclicG2_zero {n : ℕ} (hn : 4 ≤ n) :
    (unicyclicG2 n).neighborFinset ⟨0, by omega⟩ =
      ({⟨0, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n))ᶜ := by
  ext v
  simp only [mem_neighborFinset, unicyclicG2_adj, Finset.mem_compl, Finset.mem_insert,
    Finset.mem_singleton, ne_eq, Fin.ext_iff]
  grind

theorem neighborFinset_unicyclicG2_one {n : ℕ} (hn : 4 ≤ n) :
    (unicyclicG2 n).neighborFinset ⟨1, by omega⟩ =
      {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, unicyclicG2_adj, Finset.mem_insert, Finset.mem_singleton,
    ne_eq, Fin.ext_iff]
  grind

theorem neighborFinset_unicyclicG2_two {n : ℕ} (hn : 4 ≤ n) :
    (unicyclicG2 n).neighborFinset ⟨2, by omega⟩ = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, unicyclicG2_adj, Finset.mem_insert, Finset.mem_singleton,
    ne_eq, Fin.ext_iff]
  grind

theorem neighborFinset_unicyclicG2_three {n : ℕ} (hn : 4 ≤ n) :
    (unicyclicG2 n).neighborFinset ⟨3, by omega⟩ = {⟨1, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, unicyclicG2_adj, Finset.mem_singleton, ne_eq, Fin.ext_iff]
  grind

theorem neighborFinset_unicyclicG2_of_four_le {n : ℕ} {v : Fin n} (hv : 4 ≤ v.val) :
    (unicyclicG2 n).neighborFinset v = {⟨0, by omega⟩} := by
  ext u
  simp only [mem_neighborFinset, unicyclicG2_adj, Finset.mem_singleton, ne_eq, Fin.ext_iff]
  omega

@[simp]
theorem degree_unicyclicG2_zero {n : ℕ} (hn : 4 ≤ n) :
    (unicyclicG2 n).degree ⟨0, by omega⟩ = n - 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_unicyclicG2_zero hn, Finset.card_compl,
    Finset.card_pair (by simp [Fin.ext_iff]), Fintype.card_fin]

@[simp]
theorem degree_unicyclicG2_one {n : ℕ} (hn : 4 ≤ n) :
    (unicyclicG2 n).degree ⟨1, by omega⟩ = 3 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_unicyclicG2_one hn,
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
    Finset.card_pair (by simp [Fin.ext_iff])]

@[simp]
theorem degree_unicyclicG2_two {n : ℕ} (hn : 4 ≤ n) :
    (unicyclicG2 n).degree ⟨2, by omega⟩ = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_unicyclicG2_two hn,
    Finset.card_pair (by simp [Fin.ext_iff])]

@[simp]
theorem degree_unicyclicG2_three {n : ℕ} (hn : 4 ≤ n) :
    (unicyclicG2 n).degree ⟨3, by omega⟩ = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_unicyclicG2_three hn,
    Finset.card_singleton]

theorem degree_unicyclicG2_of_four_le {n : ℕ} {v : Fin n} (hv : 4 ≤ v.val) :
    (unicyclicG2 n).degree v = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_unicyclicG2_of_four_le hv,
    Finset.card_singleton]

end DegreesG2

section DegreesG3

theorem neighborFinset_unicyclicG3_zero {n : ℕ} (hn : 5 ≤ n) :
    (unicyclicG3 n).neighborFinset ⟨0, by omega⟩ =
      ({⟨0, by omega⟩, ⟨4, by omega⟩} : Finset (Fin n))ᶜ := by
  ext v
  simp only [mem_neighborFinset, unicyclicG3_adj, Finset.mem_compl, Finset.mem_insert,
    Finset.mem_singleton, ne_eq, Fin.ext_iff]
  grind

theorem neighborFinset_unicyclicG3_one {n : ℕ} (hn : 5 ≤ n) :
    (unicyclicG3 n).neighborFinset ⟨1, by omega⟩ = {⟨0, by omega⟩, ⟨2, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, unicyclicG3_adj, Finset.mem_insert, Finset.mem_singleton,
    ne_eq, Fin.ext_iff]
  grind

theorem neighborFinset_unicyclicG3_two {n : ℕ} (hn : 5 ≤ n) :
    (unicyclicG3 n).neighborFinset ⟨2, by omega⟩ = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, unicyclicG3_adj, Finset.mem_insert, Finset.mem_singleton,
    ne_eq, Fin.ext_iff]
  grind

theorem neighborFinset_unicyclicG3_three {n : ℕ} (hn : 5 ≤ n) :
    (unicyclicG3 n).neighborFinset ⟨3, by omega⟩ = {⟨0, by omega⟩, ⟨4, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, unicyclicG3_adj, Finset.mem_insert, Finset.mem_singleton,
    ne_eq, Fin.ext_iff]
  grind

theorem neighborFinset_unicyclicG3_four {n : ℕ} (hn : 5 ≤ n) :
    (unicyclicG3 n).neighborFinset ⟨4, by omega⟩ = {⟨3, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, unicyclicG3_adj, Finset.mem_singleton, ne_eq, Fin.ext_iff]
  grind

theorem neighborFinset_unicyclicG3_of_five_le {n : ℕ} {v : Fin n} (hv : 5 ≤ v.val) :
    (unicyclicG3 n).neighborFinset v = {⟨0, by omega⟩} := by
  ext u
  simp only [mem_neighborFinset, unicyclicG3_adj, Finset.mem_singleton, ne_eq, Fin.ext_iff]
  omega

@[simp]
theorem degree_unicyclicG3_zero {n : ℕ} (hn : 5 ≤ n) :
    (unicyclicG3 n).degree ⟨0, by omega⟩ = n - 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_unicyclicG3_zero hn, Finset.card_compl,
    Finset.card_pair (by simp [Fin.ext_iff]), Fintype.card_fin]

@[simp]
theorem degree_unicyclicG3_one {n : ℕ} (hn : 5 ≤ n) :
    (unicyclicG3 n).degree ⟨1, by omega⟩ = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_unicyclicG3_one hn,
    Finset.card_pair (by simp [Fin.ext_iff])]

@[simp]
theorem degree_unicyclicG3_two {n : ℕ} (hn : 5 ≤ n) :
    (unicyclicG3 n).degree ⟨2, by omega⟩ = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_unicyclicG3_two hn,
    Finset.card_pair (by simp [Fin.ext_iff])]

@[simp]
theorem degree_unicyclicG3_three {n : ℕ} (hn : 5 ≤ n) :
    (unicyclicG3 n).degree ⟨3, by omega⟩ = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_unicyclicG3_three hn,
    Finset.card_pair (by simp [Fin.ext_iff])]

@[simp]
theorem degree_unicyclicG3_four {n : ℕ} (hn : 5 ≤ n) :
    (unicyclicG3 n).degree ⟨4, by omega⟩ = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_unicyclicG3_four hn,
    Finset.card_singleton]

theorem degree_unicyclicG3_of_five_le {n : ℕ} {v : Fin n} (hv : 5 ≤ v.val) :
    (unicyclicG3 n).degree v = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_unicyclicG3_of_five_le hv,
    Finset.card_singleton]

end DegreesG3

/-! ### 4. Characteristic Polynomial Factor Functions (§3, Lemmas 3.3 and 3.4) -/

/-- The quartic factor $g_1(\rho, n) = 8(n - 2)\rho^4 - (2n^3 - 10n^2 + 34n - 40)\rho^2 +
4(n - 4)(n - 1)^2$ of $\Phi_1(\rho, n)$ (§3, proof of Lemma 3.3, p. 5). -/
def g1Poly (ρ : ℝ) (n : ℕ) : ℝ :=
  8 * ((n : ℝ) - 2) * ρ ^ 4 -
    (2 * (n : ℝ) ^ 3 - 10 * (n : ℝ) ^ 2 + 34 * (n : ℝ) - 40) * ρ ^ 2 +
    4 * ((n : ℝ) - 4) * ((n : ℝ) - 1) ^ 2

theorem g1Poly_def (ρ : ℝ) (n : ℕ) :
    g1Poly ρ n =
      8 * ((n : ℝ) - 2) * ρ ^ 4 -
        (2 * (n : ℝ) ^ 3 - 10 * (n : ℝ) ^ 2 + 34 * (n : ℝ) - 40) * ρ ^ 2 +
        4 * ((n : ℝ) - 4) * ((n : ℝ) - 1) ^ 2 := by rfl

/-- The characteristic polynomial expression $\Phi_1(\rho, n) = \frac{\rho^{n-4}}{8(n-2)}
g_1(\rho, n)$ of $G_1$ (§3, equation (1), p. 5). -/
noncomputable def Phi1 (ρ : ℝ) (n : ℕ) : ℝ :=
  (ρ ^ (n - 4) / (8 * ((n : ℝ) - 2))) * g1Poly ρ n

theorem Phi1_def (ρ : ℝ) (n : ℕ) :
    Phi1 ρ n = (ρ ^ (n - 4) / (8 * ((n : ℝ) - 2))) * g1Poly ρ n := by rfl

/-- The quartic factor $g_2(\rho, n) = 4(n - 2)\rho^4 - \frac{6n^3 - 31n^2 + 115n - 136}{6}\rho^2
- \frac{5n^2 + 5n}{6}\rho + \frac{2n^2}{3} + \frac{19(n - 4)(n - 1)^2}{8}$ of $\Phi_2(\rho, n)$
(§3, proof of Lemma 3.3, p. 6). -/
noncomputable def g2Poly (ρ : ℝ) (n : ℕ) : ℝ :=
  4 * ((n : ℝ) - 2) * ρ ^ 4 -
    ((6 * (n : ℝ) ^ 3 - 31 * (n : ℝ) ^ 2 + 115 * (n : ℝ) - 136) / 6) * ρ ^ 2 -
    ((5 * (n : ℝ) ^ 2 + 5 * (n : ℝ)) / 6) * ρ +
    (2 * (n : ℝ) ^ 2) / 3 +
    (19 * ((n : ℝ) - 4) * ((n : ℝ) - 1) ^ 2) / 8

theorem g2Poly_def (ρ : ℝ) (n : ℕ) :
    g2Poly ρ n =
      4 * ((n : ℝ) - 2) * ρ ^ 4 -
        ((6 * (n : ℝ) ^ 3 - 31 * (n : ℝ) ^ 2 + 115 * (n : ℝ) - 136) / 6) * ρ ^ 2 -
        ((5 * (n : ℝ) ^ 2 + 5 * (n : ℝ)) / 6) * ρ +
        (2 * (n : ℝ) ^ 2) / 3 +
        (19 * ((n : ℝ) - 4) * ((n : ℝ) - 1) ^ 2) / 8 := by rfl

/-- The characteristic polynomial expression $\Phi_2(\rho, n) = \frac{\rho^{n-4}}{4(n-2)}
g_2(\rho, n)$ of $G_2$ (§3, equation (2), p. 5). -/
noncomputable def Phi2 (ρ : ℝ) (n : ℕ) : ℝ :=
  (ρ ^ (n - 4) / (4 * ((n : ℝ) - 2))) * g2Poly ρ n

theorem Phi2_def (ρ : ℝ) (n : ℕ) :
    Phi2 ρ n = (ρ ^ (n - 4) / (4 * ((n : ℝ) - 2))) * g2Poly ρ n := by rfl

/-- The sextic factor $g_3(\rho, n) = 8(n - 2)\rho^6 - (2n^3 - 11n^2 + 39n - 44)\rho^4 -
2n^2\rho^3 + [\frac{13n^2}{4} + 9(n - 2) + \frac{17}{4}(n - 5)(n - 1)^2]\rho^2 +
\frac{9}{4}n^2\rho - \frac{9}{4}(n - 5)(n - 1)^2$ of $\Phi_3(\rho, n)$ (§3, proof of Lemma 3.3,
p. 6). -/
noncomputable def g3Poly (ρ : ℝ) (n : ℕ) : ℝ :=
  8 * ((n : ℝ) - 2) * ρ ^ 6 -
    (2 * (n : ℝ) ^ 3 - 11 * (n : ℝ) ^ 2 + 39 * (n : ℝ) - 44) * ρ ^ 4 -
    2 * (n : ℝ) ^ 2 * ρ ^ 3 +
    ((13 * (n : ℝ) ^ 2) / 4 + 9 * ((n : ℝ) - 2) +
      (17 / 4 : ℝ) * ((n : ℝ) - 5) * ((n : ℝ) - 1) ^ 2) * ρ ^ 2 +
    (9 / 4 : ℝ) * (n : ℝ) ^ 2 * ρ -
    (9 / 4 : ℝ) * ((n : ℝ) - 5) * ((n : ℝ) - 1) ^ 2

theorem g3Poly_def (ρ : ℝ) (n : ℕ) :
    g3Poly ρ n =
      8 * ((n : ℝ) - 2) * ρ ^ 6 -
        (2 * (n : ℝ) ^ 3 - 11 * (n : ℝ) ^ 2 + 39 * (n : ℝ) - 44) * ρ ^ 4 -
        2 * (n : ℝ) ^ 2 * ρ ^ 3 +
        ((13 * (n : ℝ) ^ 2) / 4 + 9 * ((n : ℝ) - 2) +
          (17 / 4 : ℝ) * ((n : ℝ) - 5) * ((n : ℝ) - 1) ^ 2) * ρ ^ 2 +
        (9 / 4 : ℝ) * (n : ℝ) ^ 2 * ρ -
        (9 / 4 : ℝ) * ((n : ℝ) - 5) * ((n : ℝ) - 1) ^ 2 := by rfl

/-- The characteristic polynomial expression $\Phi_3(\rho, n) = \frac{\rho^{n-6}}{8(n-2)}
g_3(\rho, n)$ of $G_3$ (§3, equation (3), p. 5). -/
noncomputable def Phi3 (ρ : ℝ) (n : ℕ) : ℝ :=
  (ρ ^ (n - 6) / (8 * ((n : ℝ) - 2))) * g3Poly ρ n

theorem Phi3_def (ρ : ℝ) (n : ℕ) :
    Phi3 ρ n = (ρ ^ (n - 6) / (8 * ((n : ℝ) - 2))) * g3Poly ρ n := by rfl

/-- The cubic factor $t_1(\rho, n) = \rho^3 - \rho^2 - \frac{n^3 - 2n^2 + 2n + 1}{4(n - 1)}\rho +
\frac{(n - 3)n^2}{4(n - 1)}$ of $\Phi(S_n + e, \rho)$ (§3, proof of Lemma 3.4, p. 7). -/
noncomputable def t1Poly (ρ : ℝ) (n : ℕ) : ℝ :=
  ρ ^ 3 - ρ ^ 2 -
    (((n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / (4 * ((n : ℝ) - 1))) * ρ +
    (((n : ℝ) - 3) * (n : ℝ) ^ 2) / (4 * ((n : ℝ) - 1))

theorem t1Poly_def (ρ : ℝ) (n : ℕ) :
    t1Poly ρ n =
      ρ ^ 3 - ρ ^ 2 -
        (((n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / (4 * ((n : ℝ) - 1))) * ρ +
        (((n : ℝ) - 3) * (n : ℝ) ^ 2) / (4 * ((n : ℝ) - 1)) := by rfl

/-- The characteristic polynomial expression $\Phi(S_n + e, \rho) =
\rho^{n-4}(\rho + 1) t_1(\rho, n)$ of $S_n + e$ (§3, proof of Lemma 3.4, p. 7). -/
noncomputable def PhiStarPlusEdge (ρ : ℝ) (n : ℕ) : ℝ :=
  ρ ^ (n - 4) * (ρ + 1) * t1Poly ρ n

theorem PhiStarPlusEdge_def (ρ : ℝ) (n : ℕ) :
    PhiStarPlusEdge ρ n = ρ ^ (n - 4) * (ρ + 1) * t1Poly ρ n := by rfl

end Papers.arxiv_2205_04924
