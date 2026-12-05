module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Cores of Games via
   Total Dual Integrality, with Applications to Perfect Graphs and Polymatroids",
   arXiv:2209.04903, https://arxiv.org/abs/2209.04903. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Papers.arxiv_2209_04903.TUMAndTDI

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SimpleGraph.WeakPerfect.Replication
import PaperLib.Combinatorics.SimpleGraph.WeakPerfect.WeakPerfect

/-!
# The Stable Set Game and Clique Game in Perfect Graphs

This module formalizes Section 4 of Vijay V. Vazirani, *Cores of Games via Total Dual
Integrality, with Applications to Perfect Graphs and Polymatroids* (`arXiv:2209.04903`),
under standard Lean axioms (with zero megatheorems):

- **Definitions 8–10** (`\label{def.omega-chi}`,
  `main.tex:615-633`): clique number `cliqueNumber`, chromatic number `chromaticNumber`, perfect
  graphs `IsPerfectGraph` (reusing `PaperLib.Combinatorics.SimpleGraph.Chordal.Defs`), Lovász's
  Weak Perfect Graph Theorem (`isPerfectGraph_compl_iff`, reusing
  `PaperLib.Combinatorics.SimpleGraph.WeakPerfect.WeakPerfect`), stable sets `IsStableSet`, and
  stable-set game worth `stableSetWorth` / `stableSetWorthOn`.
- **TDI of the clique constraint system** (`\label{eq.stable-primal}`,
  `main.tex:645-670`): proved directly via Lovász's Weak Perfect Graph Theorem and clique
  replication (`stableSetLP_isTDINonneg`, `stableSetLP_isTDI`), yielding integrality of the
  stable-set polytope (`extremePoints_stableSetPolytope`) and exact primal-dual optimality.
- **Top-down allocation & Definition 11** (`\label{def.stable-core}`, `main.tex:685-704`):
  `stableSatisfaction`, `stableInducedAlloc`, `stableSatisfactionOn`, and `InStableSetCore`.
- **Theorem 3** (`\label{thm.stable}`, `main.tex:712-715`) and **Corollary 1**
  (`\label{cor.stable}`, `main.tex:731-734`): `inStableSetCore_iff_isStableDualOptimal` (with
  `ℚ`-weight specialization `inStableSetCore_iff_isStableDualOptimal_rat`) and
  `stableSetCore_nonempty`.
- **Remark 1** (`\label{rem.complement}`, `main.tex:637-640`): analogous characterization and
  non-emptiness for the clique game in perfect graphs via complementation
  (`inCliqueGameCore_iff_isCliqueDualOptimal`, `cliqueGameCore_nonempty`).
-/

public section

namespace Papers.arxiv_2209_04903

open Matrix SimpleGraph

/-! ## Definitions 8–10: Perfect Graphs and the Stable Set Game -/

/-- **Definition 8** (`\label{def.omega-chi}`, `main.tex:616-619`): clique number `ω(G)`,
reusing Mathlib's `SimpleGraph.cliqueNum`. -/
public noncomputable abbrev cliqueNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  G.cliqueNum

/-- **Definition 8** (`\label{def.omega-chi}`, `main.tex:616-619`): chromatic number `χ(G)`,
reusing Mathlib's `SimpleGraph.chromaticNumber`. -/
public noncomputable abbrev chromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  G.chromaticNumber

/-- **Definition 9** (`\label{def.perfect}`, `main.tex:622-625`): a graph `G` is perfect if every
finite vertex-induced subgraph `G'` satisfies `χ(G') = ω(G')`, reusing `SimpleGraph.IsPerfect`. -/
public abbrev IsPerfectGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  G.IsPerfect

/-- **Weak Perfect Graph Theorem** (`main.tex:627`): `G` is perfect if and only if its complement
`Gᶜ` is perfect (reusing `SimpleGraph.isPerfect_compl_iff_of_weakPerfect`, proved under standard
Lean axioms). -/
theorem isPerfectGraph_compl_iff {V : Type*} (G : SimpleGraph V) :
    IsPerfectGraph Gᶜ ↔ IsPerfectGraph G :=
  G.isPerfect_compl_iff_of_weakPerfect

/-- **Definition 10** (`\label{def.stable-set}`, `main.tex:630-633`): a subset `V' ⊆ V` is a
stable (independent) set in `G`, reusing Mathlib's `SimpleGraph.IsIndepSet`. -/
public abbrev IsStableSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsIndepSet S

/-- A nonempty finite clique of `G`. -/
@[ext]
structure NonemptyClique {V : Type*} (G : SimpleGraph V) where
  /-- The underlying finite set of vertices. -/
  verts : Finset V
  /-- The clique is nonempty. -/
  nonempty : verts.Nonempty
  /-- Every pair of distinct vertices in `verts` is adjacent in `G`. -/
  isClique : G.IsClique (verts : Set V)

noncomputable instance NonemptyClique.instFintype {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype (NonemptyClique G) := by
  classical
  have : Finite (NonemptyClique G) := Finite.of_injective NonemptyClique.verts
    (fun _ _ h ↦ NonemptyClique.ext h)
  exact Fintype.ofFinite (NonemptyClique G)

instance NonemptyClique.instDecidableEq {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    DecidableEq (NonemptyClique G) :=
  fun Q₁ Q₂ ↦ decidable_of_iff (Q₁.verts = Q₂.verts) ⟨NonemptyClique.ext, congrArg _⟩

/-- Worth of the stable set game restricted to a sub-coalition `T ⊆ V`: maximum total weight of
a stable set of `G` contained in `T` (`main.tex:630-633`, `main.tex:701`). -/
noncomputable def stableSetWorthOn {V : Type*} (G : SimpleGraph V) (w : V → ℝ)
    (T : Finset V) : ℝ := by
  classical
  let ss : Finset (Finset V) := T.powerset.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V)
  have hne : ss.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  exact ss.sup' hne fun I ↦ ∑ v ∈ I, w v

/-- **Definition 10** (`\label{def.stable-set}`, `main.tex:630-633`): the worth of the stable set
game on `G`, equal to the maximum weight of a stable set in `G`. -/
noncomputable def stableSetWorth {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  stableSetWorthOn G w Finset.univ

/-- Every stable set `I ⊆ T` has weight at most `stableSetWorthOn G w T`. -/
theorem sum_le_stableSetWorthOn {V : Type*} {G : SimpleGraph V} {w : V → ℝ} {T I : Finset V}
    (hIT : I ⊆ T) (hI : G.IsIndepSet (I : Set V)) :
    ∑ v ∈ I, w v ≤ stableSetWorthOn G w T := by
  classical
  unfold stableSetWorthOn
  exact Finset.le_sup' (fun S : Finset V ↦ ∑ v ∈ S, w v)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIT, hI⟩)

/-- There exists a stable set `I ⊆ T` attaining `stableSetWorthOn G w T`. -/
theorem exists_stableSet_eq_worthOn {V : Type*} (G : SimpleGraph V) (w : V → ℝ) (T : Finset V) :
    ∃ I : Finset V, I ⊆ T ∧ G.IsIndepSet (I : Set V) ∧ ∑ v ∈ I, w v = stableSetWorthOn G w T := by
  classical
  unfold stableSetWorthOn
  obtain ⟨I, hI, hEq⟩ := Finset.exists_mem_eq_sup'
    (s := T.powerset.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V))
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
    (fun I : Finset V ↦ ∑ v ∈ I, w v)
  obtain ⟨hpow, hind⟩ := Finset.mem_filter.mp hI
  exact ⟨I, Finset.mem_powerset.mp hpow, hind, hEq.symm⟩

/-- For a singleton sub-coalition `{v}` with `0 ≤ w v`, `stableSetWorthOn G w {v} = w v`
(`main.tex:726`). -/
theorem stableSetWorthOn_singleton {V : Type*} (G : SimpleGraph V) {w : V → ℝ} {v : V}
    (hw : 0 ≤ w v) :
    stableSetWorthOn G w {v} = w v := by
  apply le_antisymm
  · obtain ⟨I, hIsub, -, hEq⟩ := exists_stableSet_eq_worthOn G w {v}
    rw [← hEq]
    rcases Finset.subset_singleton_iff.mp hIsub with rfl | rfl
    · simpa using hw
    · simp
  · have hind : G.IsIndepSet (({v} : Finset V) : Set V) := by
      simp [SimpleGraph.IsIndepSet]
    simpa using sum_le_stableSetWorthOn (Finset.Subset.refl {v}) hind

/-! ## Primal & Dual LPs (`eq.stable-primal`, `eq.stable-dual`) and TDI for Perfect Graphs -/

/-- The clique-constrained fractional stable set polytope of LP (`\label{eq.stable-primal}`,
`main.tex:645-651`). -/
def stableSetPolytope {V : Type*} (G : SimpleGraph V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∀ Q : NonemptyClique G, ∑ v ∈ Q.verts, x v ≤ 1}

/-- The clique–vertex incidence matrix of `G` with `0/1` integer entries. -/
def cliqueIncidenceMatrix {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    Matrix (NonemptyClique G) V ℤ :=
  Matrix.of fun Q v ↦ if v ∈ Q.verts then 1 else 0

/-- Dual feasibility for LP (`\label{eq.stable-dual}`, `main.tex:661-667`). -/
def IsStableDualFeasible {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (y : NonemptyClique G → ℝ) : Prop :=
  (∀ Q, 0 ≤ y Q) ∧ ∀ v : V, w v ≤ ∑ Q : NonemptyClique G, if v ∈ Q.verts then y Q else 0

/-- Dual optimality for LP (`\label{eq.stable-dual}`, `main.tex:661-667`). -/
def IsStableDualOptimal {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (y : NonemptyClique G → ℝ) : Prop :=
  IsStableDualFeasible G w y ∧
    ∀ y', IsStableDualFeasible G w y' → ∑ Q, y Q ≤ ∑ Q, y' Q

/-- Weak duality between any stable set `I ⊆ T` and any nonnegative clique allocation covering
every `v ∈ T`. -/
private lemma stableSet_weak_duality_on {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : V → ℝ} {T : Finset V} {z : NonemptyClique G → ℝ}
    (hz0 : ∀ Q, 0 ≤ z Q)
    (hzcov : ∀ v ∈ T, w v ≤ ∑ Q : NonemptyClique G, if v ∈ Q.verts then z Q else 0) :
    stableSetWorthOn G w T ≤ ∑ Q : NonemptyClique G, z Q := by
  obtain ⟨I, hIT, hIind, hIeq⟩ := exists_stableSet_eq_worthOn G w T
  rw [← hIeq]
  calc
    ∑ v ∈ I, w v ≤ ∑ v ∈ I, ∑ Q : NonemptyClique G, if v ∈ Q.verts then z Q else 0 :=
      Finset.sum_le_sum fun v hv ↦ hzcov v (hIT hv)
    _ = ∑ Q : NonemptyClique G, ∑ v ∈ I, if v ∈ Q.verts then z Q else 0 := Finset.sum_comm
    _ ≤ ∑ Q : NonemptyClique G, z Q := by
      refine Finset.sum_le_sum fun Q _ ↦ ?_
      rw [← Finset.sum_filter]
      have hcard : (I.filter fun v ↦ v ∈ Q.verts).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
        obtain ⟨huI, huQ⟩ := Finset.mem_filter.mp hu
        obtain ⟨hvI, hvQ⟩ := Finset.mem_filter.mp hv
        by_contra hne
        exact hIind huI hvI hne (Q.isClique huQ hvQ hne)
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcardR : ((I.filter fun v ↦ v ∈ Q.verts).card : ℝ) ≤ 1 := by exact_mod_cast hcard
      nlinarith [hz0 Q]

/-- Weak duality for LP and LP. -/
theorem stableLP_weak_duality {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V → ℝ} {x : V → ℝ} {y : NonemptyClique G → ℝ}
    (hx : x ∈ stableSetPolytope G) (hy : IsStableDualFeasible G w y) :
    ∑ v : V, w v * x v ≤ ∑ Q : NonemptyClique G, y Q := by
  calc
    ∑ v : V, w v * x v ≤ ∑ v : V, (∑ Q : NonemptyClique G, if v ∈ Q.verts then y Q else 0) * x v :=
      Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hy.2 v) (hx.1 v)
    _ = ∑ v : V, ∑ Q : NonemptyClique G, if v ∈ Q.verts then y Q * x v else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun Q _ ↦ by split_ifs <;> simp
    _ = ∑ Q : NonemptyClique G, ∑ v : V, if v ∈ Q.verts then y Q * x v else 0 := Finset.sum_comm
    _ = ∑ Q : NonemptyClique G, y Q * ∑ v ∈ Q.verts, x v := by
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ Q.verts) = Q.verts := by ext v; simp
      rw [hfilt]
    _ ≤ ∑ Q : NonemptyClique G, y Q * 1 :=
      Finset.sum_le_sum fun Q _ ↦ mul_le_mul_of_nonneg_left (hx.2 Q) (hy.1 Q)
    _ = ∑ Q : NonemptyClique G, y Q := by simp

/-- **Weighted Clique-Cover Duality for Perfect Graphs** (Lovász 1972 / Fulkerson 1972): for every
finite perfect graph `G` and nonnegative integer vertex weights `w : V → ℕ`, there exist a
nonnegative integer clique cover `y : NonemptyClique G → ℕ` and a stable set `I : Finset V` with
`∑ Q, y Q = ∑ v ∈ I, w v` and `∀ v, w v ≤ ∑ Q ∋ v, y Q`. -/
theorem IsPerfectGraph.exists_nat_cliqueCover_eq_max_stableSet {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hG : IsPerfectGraph G) (w : V → ℕ) :
    ∃ (y : NonemptyClique G → ℕ) (I : Finset V),
      G.IsIndepSet (I : Set V) ∧
      (∀ v : V, w v ≤ ∑ Q : NonemptyClique G, if v ∈ Q.verts then y Q else 0) ∧
      ∑ Q : NonemptyClique G, y Q = ∑ v ∈ I, w v := by
  classical
  -- Step 1: Apply Weak Perfect Graph Theorem and Lovász's Clique Replication Lemma to `Gᶜ`.
  have hGc : Gᶜ.IsPerfect := hG.compl_of_weakPerfect
  let H := Gᶜ.cliqueReplication w
  have hH : H.IsPerfect := hGc.cliqueReplication w
  have hH_eq : H.chromaticNumber = H.cliqueNum := by
    rw [← SimpleGraph.chromaticNumber_congr (SimpleGraph.induceUnivIso (G := H)),
      ← SimpleGraph.cliqueNum_congr (SimpleGraph.induceUnivIso (G := H))]
    exact hH (Set.toFinite Set.univ)
  obtain ⟨col⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hH_eq.le
  -- Step 2: Project a maximum clique of `H = Gᶜ.cliqueReplication w` to a stable set `I` of `G`.
  obtain ⟨K, hK⟩ := H.exists_isNClique_cliqueNum
  let I : Finset V := K.image Sigma.fst
  have hI_ind : G.IsIndepSet (I : Set V) := by
    intro u hu v hv hne
    obtain ⟨p, hpK, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨q, hqK, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hpq : p ≠ q := fun h ↦ hne (congrArg Sigma.fst h)
    have hadj := hK.isClique hpK hqK hpq
    rw [SimpleGraph.cliqueReplication_adj] at hadj
    rcases hadj with ⟨heq, _⟩ | hGc_adj
    · exact (hne heq).elim
    · exact hGc_adj.2
  have hK_le : H.cliqueNum ≤ ∑ v ∈ I, w v := by
    rw [← hK.card_eq]
    have hsplit : K.card = ∑ v ∈ I, (K.filter fun p ↦ p.1 = v).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, I, Finset.mem_image]
        exact ⟨fun hp ↦ ⟨p.1, ⟨p, hp, rfl⟩, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [hsplit]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hinj : Function.Injective (fun p : {p // p ∈ K.filter fun p ↦ p.1 = v} ↦
        (show Fin (w v) from p.2 |> Finset.mem_filter.mp |>.2 ▸ p.1.2)) := by
      intro ⟨⟨v₁, i₁⟩, h₁⟩ ⟨⟨v₂, i₂⟩, h₂⟩ heq
      have hv₁ : v₁ = v := (Finset.mem_filter.mp h₁).2
      have hv₂ : v₂ = v := (Finset.mem_filter.mp h₂).2
      subst hv₁
      subst hv₂
      exact Subtype.ext (Sigma.ext rfl (heq_of_eq heq))
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    exact hle
  -- Step 3: Turn each color class of `col : H.Coloring (Fin H.cliqueNum)` into a clique of `G`.
  let Qof : Fin H.cliqueNum → Finset V := fun j ↦
    Finset.univ.filter fun v ↦ ∃ i : Fin (w v), col ⟨v, i⟩ = j
  have hQof_clique : ∀ j : Fin H.cliqueNum, G.IsClique (Qof j : Set V) := by
    intro j u hu v hv hne
    obtain ⟨_, i₁, hi₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
    obtain ⟨_, i₂, hi₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
    have hnadj : ¬ H.Adj ⟨u, i₁⟩ ⟨v, i₂⟩ := fun hadj ↦ col.valid hadj (hi₁.trans hi₂.symm)
    rw [SimpleGraph.cliqueReplication_adj] at hnadj
    by_contra hnotG
    exact hnadj (Or.inr ⟨hne, hnotG⟩)
  let y : NonemptyClique G → ℕ := fun Q ↦
    (Finset.univ.filter fun j : Fin H.cliqueNum ↦ Qof j = Q.verts).card
  have hcov : ∀ v : V, w v ≤ ∑ Q : NonemptyClique G, if v ∈ Q.verts then y Q else 0 := by
    intro v
    have hinj : Function.Injective (fun i : Fin (w v) ↦ col ⟨v, i⟩) := by
      intro i₁ i₂ heq
      by_contra hne
      have hadj : H.Adj ⟨v, i₁⟩ ⟨v, i₂⟩ := by
        rw [SimpleGraph.cliqueReplication_adj]
        exact Or.inl ⟨rfl, Fin.val_ne_of_ne hne⟩
      exact col.valid hadj heq
    have hsub : Finset.univ.image (fun i : Fin (w v) ↦ col ⟨v, i⟩) ⊆
        Finset.univ.filter fun j : Fin H.cliqueNum ↦ v ∈ Qof j := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, i, rfl⟩⟩
    have hcard_le : w v ≤ (Finset.univ.filter fun j : Fin H.cliqueNum ↦ v ∈ Qof j).card := by
      calc
        w v = (Finset.univ : Finset (Fin (w v))).card := by simp
        _ = (Finset.univ.image fun i : Fin (w v) ↦ col ⟨v, i⟩).card :=
          (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ.filter fun j : Fin H.cliqueNum ↦ v ∈ Qof j).card :=
          Finset.card_le_card hsub
    have hsum_eq : (∑ Q : NonemptyClique G, if v ∈ Q.verts then y Q else 0) =
        (Finset.univ.filter fun j : Fin H.cliqueNum ↦ v ∈ Qof j).card := by
      rw [← Finset.sum_filter]
      have hbi : (Finset.univ.filter fun j : Fin H.cliqueNum ↦ v ∈ Qof j) =
          (Finset.univ.filter fun Q : NonemptyClique G ↦ v ∈ Q.verts).biUnion
            (fun Q ↦ Finset.univ.filter fun j : Fin H.cliqueNum ↦ Qof j = Q.verts) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro hvj
          exact ⟨⟨Qof j, ⟨v, hvj⟩, hQof_clique j⟩, hvj, rfl⟩
        · rintro ⟨Q, hvQ, hEq⟩
          rwa [hEq]
      rw [hbi, Finset.card_biUnion]
      intro Q₁ _ Q₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact hne (NonemptyClique.ext
        ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp hj2).2))
    omega
  have hsum_le : ∑ Q : NonemptyClique G, y Q ≤ H.cliqueNum := by
    have hdisj :
        ((Finset.univ : Finset (NonemptyClique G)) : Set (NonemptyClique G)).PairwiseDisjoint
          (fun Q ↦ Finset.univ.filter fun j : Fin H.cliqueNum ↦ Qof j = Q.verts) := by
      intro Q₁ _ Q₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact hne (NonemptyClique.ext
        ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp hj2).2))
    calc
      ∑ Q : NonemptyClique G, y Q =
          (Finset.univ.biUnion fun Q : NonemptyClique G ↦
            Finset.univ.filter fun j : Fin H.cliqueNum ↦ Qof j = Q.verts).card :=
        (Finset.card_biUnion fun Q₁ h₁ Q₂ h₂ hne ↦ hdisj h₁ h₂ hne).symm
      _ ≤ (Finset.univ : Finset (Fin H.cliqueNum)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = H.cliqueNum := by simp
  have hweak : ∑ v ∈ I, w v ≤ ∑ Q : NonemptyClique G, y Q := by
    have hR : ∑ v ∈ I, (w v : ℝ) ≤ ∑ Q : NonemptyClique G, (y Q : ℝ) := by
      have h1 := stableSet_weak_duality_on (G := G) (w := fun v ↦ (w v : ℝ)) (T := Finset.univ)
        (z := fun Q ↦ (y Q : ℝ)) (fun Q ↦ Nat.cast_nonneg _)
        (fun v _ ↦ by
          have hv : (w v : ℝ) ≤
              ((∑ Q : NonemptyClique G, if v ∈ Q.verts then y Q else 0 : ℕ) : ℝ) := by
            exact_mod_cast hcov v
          simpa using hv)
      exact (sum_le_stableSetWorthOn (Finset.subset_univ I) hI_ind).trans h1
    exact_mod_cast hR
  exact ⟨y, I, hI_ind, hcov, le_antisymm (hsum_le.trans hK_le) hweak⟩

/-- **TDI of the stable set LP for perfect graphs** (`main.tex:656`, nonnegative-variable form):
for every finite perfect graph `G`, the clique constraint system `x ≥ 0, x(Q) ≤ 1` is TDI. -/
theorem IsPerfectGraph.stableSetLP_isTDINonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsPerfectGraph G) :
    IsTDINonneg ((cliqueIncidenceMatrix G).map Int.cast) (fun _ ↦ 1) := by
  apply isTDINonneg_of_forall_exists_primal_dual
  intro c AR bR cR
  let w : V → ℕ := fun v ↦ (c v).toNat
  obtain ⟨y, I, hIind, hcov, hyEq⟩ := hG.exists_nat_cliqueCover_eq_max_stableSet w
  let I' : Finset V := I.filter fun v ↦ 0 ≤ c v
  have hI'ind : G.IsIndepSet (I' : Set V) :=
    hIind.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  let xI : V → ℝ := fun v ↦ if v ∈ I' then 1 else 0
  have hxI_poly : xI ∈ stableSetPolytope G := by
    refine ⟨fun v ↦ by dsimp only [xI]; split_ifs <;> norm_num, fun Q ↦ ?_⟩
    have hcard : (Q.verts.filter fun v ↦ v ∈ I').card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
      obtain ⟨huQ, huI⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvQ, hvI⟩ := Finset.mem_filter.mp hv
      by_contra hne
      exact hI'ind huI hvI hne (Q.isClique huQ hvQ hne)
    dsimp only [xI]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  have hxI_feas : 0 ≤ xI ∧ AR *ᵥ xI ≤ bR := by
    refine ⟨hxI_poly.1, fun Q ↦ ?_⟩
    have hrow : (AR *ᵥ xI) Q = ∑ v ∈ Q.verts, xI v := by
      simp only [AR, Matrix.mulVec, dotProduct, Matrix.map_apply, cliqueIncidenceMatrix,
        Matrix.of_apply]
      have hterm : (∑ v : V, (((if v ∈ Q.verts then (1 : ℤ) else 0 : ℤ) : ℚ) : ℝ) * xI v) =
          ∑ v : V, if v ∈ Q.verts then xI v else 0 :=
        Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
      rw [hterm, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ Q.verts) = Q.verts := by ext v; simp
      rw [hfilt]
    simpa [hrow, bR] using hxI_poly.2 Q
  have hsumI' : ∑ v ∈ I', (c v : ℝ) = ∑ v ∈ I, (w v : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun v ↦ 0 ≤ c v)]
    have hpos : ∑ v ∈ I', (c v : ℝ) = ∑ v ∈ I', (w v : ℝ) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hc0 : 0 ≤ c v := (Finset.mem_filter.mp hv).2
      have hw : ((c v).toNat : ℤ) = c v := Int.toNat_of_nonneg hc0
      dsimp only [w]
      exact_mod_cast hw.symm
    have hneg : ∑ v ∈ I.filter (fun v ↦ ¬ 0 ≤ c v), (w v : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hlt : c v ≤ 0 := le_of_not_ge (Finset.mem_filter.mp hv).2
      simp [w, Int.toNat_eq_zero.mpr hlt]
    rw [hpos, hneg, add_zero]
  have hy_vecMul : ∀ v : V, ((fun Q ↦ ((y Q : ℤ) : ℝ)) ᵥ* AR) v =
      ∑ Q : NonemptyClique G, if v ∈ Q.verts then (y Q : ℝ) else 0 := fun v ↦ by
    simp only [AR, Matrix.vecMul, dotProduct, Matrix.map_apply, cliqueIncidenceMatrix,
      Matrix.of_apply, Int.cast_natCast]
    refine Finset.sum_congr rfl fun Q _ ↦ by split_ifs <;> simp
  have hcy : cR ≤ (fun Q ↦ ((y Q : ℤ) : ℝ)) ᵥ* AR := by
    intro v
    rw [hy_vecMul v]
    have h1 : (c v : ℝ) ≤ (w v : ℝ) := by
      have : c v ≤ ((c v).toNat : ℤ) := Int.self_le_toNat (c v)
      exact_mod_cast this
    have h2 : (w v : ℝ) ≤ ∑ Q : NonemptyClique G, if v ∈ Q.verts then (y Q : ℝ) else 0 := by
      have hv : (w v : ℝ) ≤
          ((∑ Q : NonemptyClique G, if v ∈ Q.verts then y Q else 0 : ℕ) : ℝ) := by
        exact_mod_cast hcov v
      simpa using hv
    exact h1.trans h2
  have hdot_eq : (fun Q ↦ ((y Q : ℤ) : ℝ)) ⬝ᵥ bR = cR ⬝ᵥ xI := by
    have hL : (fun Q ↦ ((y Q : ℤ) : ℝ)) ⬝ᵥ bR = ∑ Q : NonemptyClique G, (y Q : ℝ) := by
      simp [bR, dotProduct]
    have hR : cR ⬝ᵥ xI = ∑ v ∈ I', (c v : ℝ) := by
      simp only [cR, xI, dotProduct, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ I') = I' := by ext v; simp
      rw [hfilt]
    rw [hL, hR, hsumI']
    exact_mod_cast hyEq
  exact ⟨xI, fun Q ↦ (y Q : ℤ), hxI_feas.1, hxI_feas.2, fun Q ↦ Nat.cast_nonneg (y Q), hcy,
    hdot_eq⟩

/-- **TDI of the stable set LP in inequality form** (`main.tex:656`). -/
theorem IsPerfectGraph.stableSetLP_isTDI {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsPerfectGraph G) :
    IsTDI (Matrix.fromRows ((cliqueIncidenceMatrix G).map Int.cast) (-1 : Matrix V V ℚ))
      (Sum.elim (fun _ ↦ 1) 0) :=
  isTDI_fromRows_neg_one_of_isTDINonneg hG.stableSetLP_isTDINonneg

/-- **Integrality of the Stable Set Polytope for Perfect Graphs** (`main.tex:656`): the extreme
points (vertices) of the clique-constrained polytope `stableSetPolytope G` are precisely the
`0/1` indicator vectors of stable sets of `G`. -/
theorem IsPerfectGraph.extremePoints_stableSetPolytope {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsPerfectGraph G) :
    (stableSetPolytope G).extremePoints ℝ =
      {x : V → ℝ | ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
        x = fun v ↦ if v ∈ I then 1 else 0} := by
  have := Fintype.ofFinite V
  let A : Matrix (NonemptyClique G ⊕ V) V ℚ :=
    Matrix.fromRows ((cliqueIncidenceMatrix G).map Int.cast) (-1 : Matrix V V ℚ)
  let b : NonemptyClique G ⊕ V → ℤ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have hpoly_eq : stableSetPolytope G = polyhedron (A.map Rat.cast) (fun r ↦ (b r : ℝ)) := by
    ext x
    rw [mem_polyhedron_iff]
    constructor
    · rintro ⟨hx0, hQ⟩ (Q | v)
      · simp only [b, Sum.elim_inl, Int.cast_one]
        have hrow : (A.map Rat.cast *ᵥ x) (Sum.inl Q) = ∑ v ∈ Q.verts, x v := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inl,
            cliqueIncidenceMatrix, Matrix.of_apply]
          have hterm : (∑ v : V, (((if v ∈ Q.verts then (1 : ℤ) else 0 : ℤ) : ℚ) : ℝ) * x v) =
              ∑ v : V, if v ∈ Q.verts then x v else 0 :=
            Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
          rw [hterm, ← Finset.sum_filter]
          have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ Q.verts) = Q.verts := by ext v; simp
          rw [hfilt]
        rw [hrow]; exact hQ Q
      · simp only [b, Sum.elim_inr, Int.cast_zero]
        have hrow : (A.map Rat.cast *ᵥ x) (Sum.inr v) = -x v := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inr,
            Matrix.neg_apply, Matrix.one_apply]
          have hterm : (∑ v' : V, ((-(if v = v' then (1 : ℚ) else 0) : ℚ) : ℝ) * x v') =
              ∑ v' : V, if v = v' then -x v' else 0 :=
            Finset.sum_congr rfl fun v' _ ↦ by split_ifs <;> simp
          rw [hterm]
          simp
        rw [hrow, neg_nonpos]; exact hx0 v
    · intro hx
      refine ⟨fun v ↦ ?_, fun Q ↦ ?_⟩
      · have hv := hx (Sum.inr v)
        have hrow : (A.map Rat.cast *ᵥ x) (Sum.inr v) = -x v := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inr,
            Matrix.neg_apply, Matrix.one_apply]
          have hterm : (∑ v' : V, ((-(if v = v' then (1 : ℚ) else 0) : ℚ) : ℝ) * x v') =
              ∑ v' : V, if v = v' then -x v' else 0 :=
            Finset.sum_congr rfl fun v' _ ↦ by split_ifs <;> simp
          rw [hterm]
          simp
        rw [hrow] at hv
        have hb : (b (Sum.inr v) : ℝ) = 0 := by simp [b]
        linarith
      · have hQ := hx (Sum.inl Q)
        have hrow : (A.map Rat.cast *ᵥ x) (Sum.inl Q) = ∑ v ∈ Q.verts, x v := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inl,
            cliqueIncidenceMatrix, Matrix.of_apply]
          have hterm : (∑ v : V, (((if v ∈ Q.verts then (1 : ℤ) else 0 : ℤ) : ℚ) : ℝ) * x v) =
              ∑ v : V, if v ∈ Q.verts then x v else 0 :=
            Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
          rw [hterm, ← Finset.sum_filter]
          have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ Q.verts) = Q.verts := by ext v; simp
          rw [hfilt]
        rw [hrow] at hQ
        simpa [b] using hQ
  have hTDI : IsTDI A (fun r ↦ (b r : ℚ)) := by
    have hb : (fun r ↦ (b r : ℚ)) = Sum.elim (fun _ ↦ 1) 0 := by
      ext (Q | v) <;> simp [b]
    rw [hb]
    exact hG.stableSetLP_isTDI
  ext x
  constructor
  · intro hx
    have hx' : x ∈ (polyhedron (A.map Rat.cast) (fun r ↦ (b r : ℝ))).extremePoints ℝ := by
      rwa [← hpoly_eq]
    have hint : IsIntegralVec x := hTDI.integral_extremePoints hx'
    have h01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hge : 0 ≤ x v := hx.1.1 v
      let hv_clique : NonemptyClique G := ⟨{v}, Finset.singleton_nonempty v, by simp⟩
      have hle : x v ≤ 1 := by simpa [hv_clique] using hx.1.2 hv_clique
      obtain ⟨k, hk⟩ := isIntegralVec_iff.mp hint v
      rw [hk] at hge hle
      have hk0 : 0 ≤ k := by exact_mod_cast hge
      have hk1 : k ≤ 1 := by exact_mod_cast hle
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp [hk]
    let I : Finset V := Finset.univ.filter fun v ↦ x v = 1
    refine ⟨I, ?_, ?_⟩
    · intro u hu v hv hne hadj
      have hu1 : x u = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      have hv1 : x v = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      let hQ : NonemptyClique G := ⟨{u, v}, by simp, by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hadj
        · exact hadj.symm
        · exact (hab rfl).elim⟩
      have hsum := hx.1.2 hQ
      simp only [hQ, Finset.sum_pair hne, hu1, hv1] at hsum
      linarith
    · ext v
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases h01 v with h0 | h1
      · simp [h0]
      · simp [h1]
  · rintro ⟨I, hIind, rfl⟩
    have hmem : (fun v ↦ if v ∈ I then (1 : ℝ) else 0) ∈ stableSetPolytope G := by
      refine ⟨fun v ↦ by dsimp only; split_ifs <;> norm_num, fun Q ↦ ?_⟩
      have hcard : (Q.verts.filter fun v ↦ v ∈ I).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
        obtain ⟨huQ, huI⟩ := Finset.mem_filter.mp hu
        obtain ⟨hvQ, hvI⟩ := Finset.mem_filter.mp hv
        by_contra hne
        exact hIind huI hvI hne (Q.isClique huQ hvQ hne)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard
    rw [mem_extremePoints_iff_left]
    refine ⟨hmem, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
    obtain ⟨a, b', ha, hb', hab, hcomb⟩ := hseg
    ext v
    let hv_clique : NonemptyClique G := ⟨{v}, Finset.singleton_nonempty v, by simp⟩
    have hx₁_le : x₁ v ≤ 1 := by simpa [hv_clique] using hx₁.2 hv_clique
    have hx₂_le : x₂ v ≤ 1 := by simpa [hv_clique] using hx₂.2 hv_clique
    have hv := congrFun hcomb v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
    split_ifs at hv ⊢ <;> nlinarith [hx₁.1 v, hx₂.1 v]

private lemma isCompact_stableSetPolytope {V : Type*} [Finite V] (G : SimpleGraph V) :
    IsCompact (stableSetPolytope G) := by
  have := Fintype.ofFinite V
  have hbox : IsCompact (Set.univ.pi fun _ : V ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : stableSetPolytope G ⊆ Set.univ.pi fun _ : V ↦ Set.Icc (0 : ℝ) 1 := by
    intro x hx v _
    let hv_clique : NonemptyClique G := ⟨{v}, Finset.singleton_nonempty v, by simp⟩
    exact ⟨hx.1 v, by simpa [hv_clique] using hx.2 hv_clique⟩
  have hclosed : IsClosed (stableSetPolytope G) := by
    have heq : stableSetPolytope G =
        (⋂ v : V, {x : V → ℝ | 0 ≤ x v}) ∩
        (⋂ Q : NonemptyClique G, {x : V → ℝ | ∑ v ∈ Q.verts, x v ≤ 1}) := by
      ext x
      simp [stableSetPolytope]
    rw [heq]
    refine (isClosed_iInter fun v ↦ isClosed_le continuous_const (continuous_apply v)).inter ?_
    exact isClosed_iInter fun Q ↦ isClosed_le
      (continuous_finsetSum _ fun v _ ↦ continuous_apply v) continuous_const
  exact hbox.of_isClosed_subset hclosed hsub

private lemma convex_stableSetPolytope {V : Type*} (G : SimpleGraph V) :
    Convex ℝ (stableSetPolytope G) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun v ↦ ?_, fun Q ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.1 v, hy.1 v]
  · have hsplit : (∑ v ∈ Q.verts, (a • x + b • y) v) =
        a * (∑ v ∈ Q.verts, x v) + b * (∑ v ∈ Q.verts, y v) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsplit]
    calc
      a * (∑ v ∈ Q.verts, x v) + b * (∑ v ∈ Q.verts, y v) ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 Q) ha) (mul_le_mul_of_nonneg_left (hy.2 Q) hb)
      _ = 1 := by linarith

/-- Primal LP optimality for perfect graphs with arbitrary real weights `w : V → ℝ`: every point
of `stableSetPolytope G` has objective value at most `stableSetWorth G w`. -/
theorem IsPerfectGraph.primalLP_le_stableSetWorth {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsPerfectGraph G) (w : V → ℝ) {x : V → ℝ} (hx : x ∈ stableSetPolytope G) :
    ∑ v : V, w v * x v ≤ stableSetWorth G w := by
  classical
  let H : Set (V → ℝ) := {z | ∑ v : V, w v * z v ≤ stableSetWorth G w}
  have hH_closed : IsClosed H :=
    isClosed_le (continuous_finsetSum _ fun v _ ↦ continuous_const.mul (continuous_apply v))
      continuous_const
  have hH_conv : Convex ℝ H := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    have hx₁' : ∑ v : V, w v * x₁ v ≤ stableSetWorth G w := hx₁
    have hx₂' : ∑ v : V, w v * x₂ v ≤ stableSetWorth G w := hx₂
    change ∑ v : V, w v * (a * x₁ v + b * x₂ v) ≤ stableSetWorth G w
    have hsplit : (∑ v : V, w v * (a * x₁ v + b * x₂ v)) =
        a * (∑ v : V, w v * x₁ v) + b * (∑ v : V, w v * x₂ v) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hsplit]
    calc
      a * (∑ v : V, w v * x₁ v) + b * (∑ v : V, w v * x₂ v)
          ≤ a * stableSetWorth G w + b * stableSetWorth G w :=
        add_le_add (mul_le_mul_of_nonneg_left hx₁' ha) (mul_le_mul_of_nonneg_left hx₂' hb)
      _ = stableSetWorth G w := by rw [← add_mul, hab, one_mul]
  have hext : (stableSetPolytope G).extremePoints ℝ ⊆ H := by
    rw [hG.extremePoints_stableSetPolytope]
    rintro z ⟨I, hIind, rfl⟩
    change ∑ v : V, w v * (if v ∈ I then (1 : ℝ) else 0) ≤ stableSetWorth G w
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ I) = I := by ext v; simp
    rw [hfilt]
    exact sum_le_stableSetWorthOn (Finset.subset_univ I) hIind
  have hsub : stableSetPolytope G ⊆ H := by
    rw [← closure_convexHull_extremePoints (isCompact_stableSetPolytope G)
      (convex_stableSetPolytope G)]
    exact closure_minimal (convexHull_min hext hH_conv) hH_closed
  exact hsub hx

/-- Strong LP duality for the stable set game over a perfect graph: there exists a dual feasible
solution `y : NonemptyClique G → ℝ` whose total satisfaction equals `stableSetWorth G w`. -/
theorem IsPerfectGraph.exists_stableDual_eq_worth {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsPerfectGraph G) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ y : NonemptyClique G → ℝ,
      IsStableDualFeasible G w y ∧ ∑ Q : NonemptyClique G, y Q = stableSetWorth G w := by
  let A : Matrix (NonemptyClique G) V ℝ := (cliqueIncidenceMatrix G).map Int.cast
  let b : NonemptyClique G → ℝ := fun _ ↦ 1
  have hP : ∃ x : V → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b := ⟨0, le_rfl, fun Q ↦ by simp [b]⟩
  have hD : ∃ y : NonemptyClique G → ℝ, 0 ≤ y ∧ w ≤ y ᵥ* A := by
    let y₀ : NonemptyClique G → ℝ := fun Q ↦
      if Q.verts.card = 1 then w Q.nonempty.choose else 0
    refine ⟨y₀, fun Q ↦ ?_, fun v ↦ ?_⟩
    · dsimp only [y₀]
      split_ifs
      · exact hw _
      · exact le_rfl
    · let Qv : NonemptyClique G := ⟨{v}, Finset.singleton_nonempty v, by simp⟩
      have hsingle : y₀ Qv * A Qv v ≤ (y₀ ᵥ* A) v := by
        simp only [Matrix.vecMul, dotProduct]
        refine Finset.single_le_sum (f := fun Q : NonemptyClique G ↦ y₀ Q * A Q v) (fun Q _ ↦ ?_)
          (Finset.mem_univ Qv)
        refine mul_nonneg (by dsimp only [y₀]; split_ifs <;> [exact hw _; exact le_rfl]) ?_
        simp only [A, Matrix.map_apply, cliqueIncidenceMatrix, Matrix.of_apply]
        split_ifs <;> norm_num
      have hchoose : Qv.nonempty.choose = v := Finset.mem_singleton.mp Qv.nonempty.choose_spec
      have hAv : A Qv v = 1 := by
        simp [A, cliqueIncidenceMatrix, Qv]
      have hcard : Qv.verts.card = 1 := Finset.card_singleton v
      simpa [y₀, hcard, hchoose, hAv] using hsingle
  obtain ⟨val, hPopt, hDopt⟩ := Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b w hP hD
  obtain ⟨x, ⟨hx0, hAx⟩, hxval⟩ := hPopt.1
  obtain ⟨y, ⟨hy0, hcy⟩, hyval⟩ := hDopt.1
  have hfeas : IsStableDualFeasible G w y := by
    refine ⟨hy0, fun v ↦ ?_⟩
    have hsum : (y ᵥ* A) v = ∑ Q : NonemptyClique G, if v ∈ Q.verts then y Q else 0 := by
      simp only [A, Matrix.vecMul, dotProduct, Matrix.map_apply, cliqueIncidenceMatrix,
        Matrix.of_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero]
    simpa [hsum] using hcy v
  have hval_le : val ≤ stableSetWorth G w := by
    have hxpoly : x ∈ stableSetPolytope G := by
      refine ⟨hx0, fun Q ↦ ?_⟩
      have hrow : (A *ᵥ x) Q = ∑ v ∈ Q.verts, x v := by
        simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, cliqueIncidenceMatrix,
          Matrix.of_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ Q.verts) = Q.verts := by ext v; simp
        rw [hfilt]
      simpa [hrow, b] using hAx Q
    rw [← hxval]
    exact hG.primalLP_le_stableSetWorth w hxpoly
  have hsum_eq : ∑ Q : NonemptyClique G, y Q = val := by simpa [b, dotProduct] using hyval
  have hge : stableSetWorth G w ≤ ∑ Q : NonemptyClique G, y Q :=
    stableSet_weak_duality_on hfeas.1 fun v _ ↦ hfeas.2 v
  exact ⟨y, hfeas, le_antisymm (hsum_eq.le.trans hval_le) hge⟩

/-! ## Top-Down Allocation, Definition 11, Theorem 3, and Corollary 1 -/

/-- Total satisfaction `satisfaction(G) = ∑_Q y_Q` (`main.tex:686`). -/
noncomputable def stableSatisfaction {V : Type*} [Fintype V] (G : SimpleGraph V)
    (y : NonemptyClique G → ℝ) : ℝ :=
  ∑ Q : NonemptyClique G, y Q

/-- Top-down induced satisfaction `z_{Q'}` allocated to a clique `Q'` of the induced subgraph
`G[T]` (`main.tex:689`): each clique `Q` in `G` with `Q ∩ T ≠ ∅` allocates `y_Q` to `Q ∩ T`. -/
noncomputable def stableInducedAlloc {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (y : NonemptyClique G → ℝ) (T : Finset V) (Q' : NonemptyClique G) : ℝ :=
  if Q'.verts ⊆ T then ∑ Q : NonemptyClique G with Q.verts ∩ T = Q'.verts, y Q else 0

/-- Total satisfaction `satisfaction(G') = ∑_{Q'} z_{Q'}` of the induced subgraph `G[T]`
(`main.tex:693`). -/
noncomputable def stableSatisfactionOn {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (y : NonemptyClique G → ℝ) (T : Finset V) : ℝ :=
  ∑ Q' : NonemptyClique G, stableInducedAlloc G y T Q'

/-- Key top-down conservation identity (`main.tex:720`): for every vertex `v ∈ T`, the total
induced satisfaction on cliques of `G[T]` containing `v` equals the total satisfaction on
cliques of `G` containing `v`. -/
theorem stableInducedAlloc_sum_containing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (y : NonemptyClique G → ℝ) {T : Finset V} {v : V} (hv : v ∈ T) :
    (∑ Q' : NonemptyClique G, if v ∈ Q'.verts then stableInducedAlloc G y T Q' else 0) =
      ∑ Q : NonemptyClique G, if v ∈ Q.verts then y Q else 0 := by
  let S : Finset (NonemptyClique G) := Finset.univ.filter fun Q ↦ v ∈ Q.verts
  let S' : Finset (NonemptyClique G) := Finset.univ.filter fun Q' ↦ v ∈ Q'.verts ∧ Q'.verts ⊆ T
  let f : NonemptyClique G → NonemptyClique G := fun Q ↦
    if h : (Q.verts ∩ T).Nonempty then
      ⟨Q.verts ∩ T, h, Q.isClique.subset (Finset.coe_subset.mpr Finset.inter_subset_left)⟩
    else Q
  have hmaps : ∀ Q ∈ S, f Q ∈ S' := by
    intro Q hQ
    have hvQ : v ∈ Q.verts := (Finset.mem_filter.mp hQ).2
    have hne : (Q.verts ∩ T).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvQ, hv⟩⟩
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, f, hne, ↓reduceDIte]
    exact ⟨Finset.mem_inter.mpr ⟨hvQ, hv⟩, Finset.inter_subset_right⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (g := f) (f := y) hmaps
  have hL : (∑ Q' : NonemptyClique G, if v ∈ Q'.verts then stableInducedAlloc G y T Q' else 0) =
      ∑ Q' ∈ S', ∑ Q ∈ S with f Q = Q', y Q := by
    rw [← Finset.sum_filter]
    have hS' : (∑ Q' ∈ S, stableInducedAlloc G y T Q') =
        ∑ Q' ∈ S', ∑ Q : NonemptyClique G with Q.verts ∩ T = Q'.verts, y Q := by
      have hsplit : (∑ Q' ∈ S, stableInducedAlloc G y T Q') =
          ∑ Q' ∈ S.filter (fun Q' : NonemptyClique G ↦ Q'.verts ⊆ T),
            ∑ Q : NonemptyClique G with Q.verts ∩ T = Q'.verts, y Q := by
        simp only [stableInducedAlloc, ← Finset.sum_filter]
      have hfilt_eq : S.filter (fun Q' : NonemptyClique G ↦ Q'.verts ⊆ T) = S' := by
        ext Q'; simp [S, S']
      rw [hsplit, hfilt_eq]
    rw [hS']
    refine Finset.sum_congr rfl fun Q' hQ' ↦ ?_
    obtain ⟨hvQ', hQ'T⟩ := (Finset.mem_filter.mp hQ').2
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · intro hcap
      have hvQ : v ∈ Q.verts := (Finset.mem_inter.mp (hcap.symm ▸ hvQ')).1
      have hne : (Q.verts ∩ T).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvQ, hv⟩⟩
      exact ⟨hvQ, NonemptyClique.ext (by simp [f, hcap, Q'.nonempty])⟩
    · rintro ⟨hvQ, hfQ⟩
      have hne : (Q.verts ∩ T).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvQ, hv⟩⟩
      have hval := congrArg NonemptyClique.verts hfQ
      simpa [f, hne] using hval
  rw [hL, hfib, ← Finset.sum_filter]

/-- On a singleton sub-coalition `{v}`, `stableSatisfactionOn G y {v}` equals the total
satisfaction of cliques containing `v` (`main.tex:726`). -/
theorem stableSatisfactionOn_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (y : NonemptyClique G → ℝ) (v : V) :
    stableSatisfactionOn G y {v} = ∑ Q : NonemptyClique G, if v ∈ Q.verts then y Q else 0 := by
  have hcons := stableInducedAlloc_sum_containing G y (T := {v}) (Finset.mem_singleton_self v)
  rw [← hcons, stableSatisfactionOn]
  refine Finset.sum_congr rfl fun Q' _ ↦ ?_
  by_cases hv : v ∈ Q'.verts
  · simp [hv]
  · simp only [hv, ↓reduceIte, stableInducedAlloc]
    split_ifs with hsub
    · exfalso
      obtain ⟨u, hu⟩ := Q'.nonempty
      have huv : u = v := Finset.mem_singleton.mp (hsub hu)
      exact hv (huv ▸ hu)
    · rfl

/-- **Definition 11** (`\label{def.stable-core}`, `main.tex:697-704`): a nonnegative clique
allocation `y` is in the core of the stable set game over `G` if `worth(G) = satisfaction(G)` and
`worth(G[T]) ≤ satisfaction(G[T])` for every sub-coalition `T ⊆ V`. -/
def InStableSetCore {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (y : NonemptyClique G → ℝ) : Prop :=
  (∀ Q, 0 ≤ y Q) ∧
    stableSetWorth G w = stableSatisfaction G y ∧
    ∀ T : Finset V, stableSetWorthOn G w T ≤ stableSatisfactionOn G y T

/-- **Theorem 3** (`\label{thm.stable}`, `main.tex:712-715`): an imputation `y` is in the core of
the stable set game over a perfect graph `G` if and only if it is an optimal solution to the dual
LP. -/
theorem inStableSetCore_iff_isStableDualOptimal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsPerfectGraph G) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (y : NonemptyClique G → ℝ) :
    InStableSetCore G w y ↔ IsStableDualOptimal G w y := by
  constructor
  · rintro ⟨hy0, hsat_eq, hsub⟩
    have hfeas : IsStableDualFeasible G w y := by
      refine ⟨hy0, fun v ↦ ?_⟩
      calc
        w v = stableSetWorthOn G w {v} := (stableSetWorthOn_singleton G (hw v)).symm
        _ ≤ stableSatisfactionOn G y {v} := hsub {v}
        _ = ∑ Q : NonemptyClique G, if v ∈ Q.verts then y Q else 0 :=
          stableSatisfactionOn_singleton G y v
    refine ⟨hfeas, fun y' hy' ↦ ?_⟩
    change stableSatisfaction G y ≤ ∑ Q : NonemptyClique G, y' Q
    rw [← hsat_eq]
    exact stableSet_weak_duality_on hy'.1 fun v _ ↦ hy'.2 v
  · rintro ⟨hfeas, hopt⟩
    obtain ⟨y₀, hy₀_feas, hy₀_sum⟩ := hG.exists_stableDual_eq_worth hw
    have hle : ∑ Q, y Q ≤ stableSetWorth G w := by
      rw [← hy₀_sum]; exact hopt y₀ hy₀_feas
    have hge : stableSetWorth G w ≤ ∑ Q, y Q :=
      stableSet_weak_duality_on hfeas.1 fun v _ ↦ hfeas.2 v
    refine ⟨hfeas.1, (le_antisymm hle hge).symm, fun T ↦ ?_⟩
    have hz0 : ∀ Q' : NonemptyClique G, 0 ≤ stableInducedAlloc G y T Q' := fun Q' ↦ by
      dsimp only [stableInducedAlloc]
      split_ifs
      · exact Finset.sum_nonneg fun Q _ ↦ hfeas.1 Q
      · exact le_rfl
    have hzcov : ∀ v ∈ T,
        w v ≤ ∑ Q' : NonemptyClique G, if v ∈ Q'.verts then stableInducedAlloc G y T Q' else 0 := by
      intro v hvT
      rw [stableInducedAlloc_sum_containing G y hvT]
      exact hfeas.2 v
    exact stableSet_weak_duality_on hz0 hzcov

/-- Exact `ℚ`-weight specialization of **Theorem 3** (`\label{thm.stable}`, matching
`w : V → ℚ₊` in `main.tex:631`). -/
theorem inStableSetCore_iff_isStableDualOptimal_rat {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsPerfectGraph G) {w : V → ℚ} (hw : ∀ v, 0 ≤ w v)
    (y : NonemptyClique G → ℝ) :
    InStableSetCore G (fun v ↦ (w v : ℝ)) y ↔ IsStableDualOptimal G (fun v ↦ (w v : ℝ)) y :=
  inStableSetCore_iff_isStableDualOptimal hG (fun v ↦ Rat.cast_nonneg.mpr (hw v)) y

/-- **Corollary 1** (`\label{cor.stable}`, `main.tex:731-734`): the core of the stable set game
over every finite perfect graph is nonempty. -/
theorem stableSetCore_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsPerfectGraph G) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ y : NonemptyClique G → ℝ, InStableSetCore G w y := by
  obtain ⟨y, hfeas, hsum⟩ := hG.exists_stableDual_eq_worth hw
  refine ⟨y, (inStableSetCore_iff_isStableDualOptimal hG hw y).mpr ⟨hfeas, fun y' hy' ↦ ?_⟩⟩
  rw [hsum]
  exact stableSet_weak_duality_on hy'.1 fun v _ ↦ hy'.2 v

/-! ## Remark 1: The Clique Game in Perfect Graphs via Complementation -/

/-- **Remark 1** (`\label{rem.complement}`, `main.tex:637-640`): worth of the clique game in `G`
on sub-coalition `T`, defined as the stable set game worth on `Gᶜ`. -/
noncomputable def cliqueGameWorth {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  stableSetWorth Gᶜ w

/-- Core membership for the clique game in `G` (stable set game core in `Gᶜ`,
`main.tex:637-640`). -/
def InCliqueGameCore {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (y : NonemptyClique Gᶜ → ℝ) : Prop :=
  InStableSetCore Gᶜ w y

/-- Dual optimality for the clique game in `G` (`\label{rem.complement}`, `main.tex:637-640`). -/
def IsCliqueDualOptimal {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (y : NonemptyClique Gᶜ → ℝ) : Prop :=
  IsStableDualOptimal Gᶜ w y

/-- **Remark 1** (`\label{rem.complement}`, `main.tex:637-640`): an imputation `y` is in the core
of the clique game over a perfect graph `G` if and only if it is an optimal dual solution. -/
theorem inCliqueGameCore_iff_isCliqueDualOptimal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsPerfectGraph G) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (y : NonemptyClique Gᶜ → ℝ) :
    InCliqueGameCore G w y ↔ IsCliqueDualOptimal G w y :=
  inStableSetCore_iff_isStableDualOptimal ((isPerfectGraph_compl_iff G).mpr hG) hw y

/-- **Remark 1** (`\label{rem.complement}`, `main.tex:637-640`): the core of the clique game over
every finite perfect graph is nonempty. -/
theorem cliqueGameCore_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsPerfectGraph G) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ y : NonemptyClique Gᶜ → ℝ, InCliqueGameCore G w y :=
  stableSetCore_nonempty ((isPerfectGraph_compl_iff G).mpr hG) hw

/-! ## Concrete Non-Degenerate Witness on `cycleGraph 4` -/

/-- Non-degenerate witness on the 4-cycle `cycleGraph 4` (a non-complete, non-empty, non-chordal
perfect graph) with non-constant weights `w = ![3, 1, 4, 2]`: exhibits an explicit optimal dual
clique cover `y` in the core with worth `7 = w 0 + w 2`. -/
theorem stableSetGame_cycleGraph_four_witness :
    ∃ (w : Fin 4 → ℝ) (y : NonemptyClique (cycleGraph 4) → ℝ),
      IsPerfectGraph (cycleGraph 4) ∧
      (∀ v, 0 ≤ w v) ∧
      stableSetWorth (cycleGraph 4) w = 7 ∧
      InStableSetCore (cycleGraph 4) w y ∧
      IsStableDualOptimal (cycleGraph 4) w y := by
  have hC4 : IsPerfectGraph (cycleGraph 4) := by
    have htwin := SimpleGraph.isPerfect_addTrueTwin_cycleGraph_four
    let emb : cycleGraph 4 ↪g (cycleGraph 4).addTrueTwin 0 :=
      ⟨⟨some, Option.some_injective _⟩, Iff.rfl⟩
    exact emb.isPerfect htwin
  let w : Fin 4 → ℝ := ![3, 1, 4, 2]
  have hw : ∀ v, 0 ≤ w v := fun v ↦ by fin_cases v <;> norm_num [w]
  let Q₀₁ : NonemptyClique (cycleGraph 4) := ⟨{0, 1}, by simp, by decide⟩
  let Q₂₃ : NonemptyClique (cycleGraph 4) := ⟨{2, 3}, by simp, by decide⟩
  let y : NonemptyClique (cycleGraph 4) → ℝ := fun Q ↦
    if Q = Q₀₁ then 3 else if Q = Q₂₃ then 4 else 0
  have hQne : Q₀₁ ≠ Q₂₃ := by decide
  have hy0 : ∀ Q, 0 ≤ y Q := fun Q ↦ by dsimp only [y]; split_ifs <;> norm_num
  have hsum_y : ∑ Q : NonemptyClique (cycleGraph 4), y Q = 7 := by
    have hsub : ({Q₀₁, Q₂₃} : Finset (NonemptyClique (cycleGraph 4))) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hQne]
      simp [y, hQne.symm]
      norm_num
    · intro Q _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [y, hnot.1, hnot.2]
  have hfeas : IsStableDualFeasible (cycleGraph 4) w y := by
    refine ⟨hy0, fun v ↦ ?_⟩
    have hsub : ({Q₀₁, Q₂₃} : Finset (NonemptyClique (cycleGraph 4))) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hsum_v : (∑ Q : NonemptyClique (cycleGraph 4), if v ∈ Q.verts then y Q else 0) =
        (if v ∈ Q₀₁.verts then y Q₀₁ else 0) + (if v ∈ Q₂₃.verts then y Q₂₃ else 0) := by
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hQne]
      · intro Q _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [y, hnot.1, hnot.2]
    rw [hsum_v]
    fin_cases v <;> simp [w, y, Q₀₁, Q₂₃, hQne.symm]
    norm_num
  have hworth_ge : 7 ≤ stableSetWorth (cycleGraph 4) w := by
    have hI : (cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by decide
    have h1 := sum_le_stableSetWorthOn (G := cycleGraph 4) (w := w)
      (Finset.subset_univ ({0, 2} : Finset (Fin 4))) hI
    rw [Finset.sum_pair (by decide)] at h1
    simpa [w, stableSetWorth] using (by norm_num [w] : (7 : ℝ) = w 0 + w 2).le.trans h1
  have hworth_le : stableSetWorth (cycleGraph 4) w ≤ 7 := by
    rw [← hsum_y]
    exact stableSet_weak_duality_on hfeas.1 fun v _ ↦ hfeas.2 v
  have hworth : stableSetWorth (cycleGraph 4) w = 7 := le_antisymm hworth_le hworth_ge
  have hopt : IsStableDualOptimal (cycleGraph 4) w y := by
    refine ⟨hfeas, fun y' hy' ↦ ?_⟩
    rw [hsum_y, ← hworth]
    exact stableSet_weak_duality_on hy'.1 fun v _ ↦ hy'.2 v
  exact ⟨w, y, hC4, hw, hworth,
    (inStableSetCore_iff_isStableDualOptimal hC4 hw y).mpr hopt, hopt⟩

end Papers.arxiv_2209_04903
