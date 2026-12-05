module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Kobayashi, "Optimal General Factor
   Problem and Jump System Intersection", arXiv:2209.00779, https://arxiv.org/abs/2209.00779.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Combinatorics.Matroid.Basic
public import PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic
public import Papers.arxiv_2209_00779.Algorithms
public import Papers.arxiv_2209_00779.Boxes
public import Papers.arxiv_2209_00779.Defs
public import Papers.arxiv_2209_00779.GraphExamples
public import Papers.arxiv_2209_00779.MatroidExamples
public import Papers.arxiv_2209_00779.ReachableAndRatio

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted General Factor Problem and Concrete Witnesses

This module formalizes Section 6 (`sec:weightedGF`, `main.tex:1163-1209`) and the self-loop
parity-factor reduction (`main.tex:113`) of Kobayashi, *Optimal General Factor Problem and Jump
System Intersection* (`arXiv:2209.00779`), together with unconditional non-degenerate
joint-hypothesis non-vacuity witnesses for Theorems 1.4, 5.1, 6.1 and Examples 1.1–1.3:

* `IsBFactor`, `edgeWeight`, `maxDegreeWeight`: `B`-factors, edge weights, and maximum weight
  `f(x) = max { w(F) | d_F = x }` over degree sequences (`main.tex:98-102, 1168-1186`).
* `mem_parityProdSet_iff_exists_bFactor`: the self-loop reduction converting `(a, b)`-parity
  factors to `b`-factors by adding `(b(v) - a(v)) / 2` zero-weight self-loops at each vertex `v`
  (`main.tex:113`).
* `isSBOMJump_maxDegreeWeight`: verifies `(C2')` (`(SBO-M-JUMP)`) for `f(x)` via the alternating
  path/cycle decomposition (`main.tex:1192-1201`), together with local optimality and update-ratio
  corollaries.
* `theorem_weighted_general_factor`: **Theorem 6.1 (Dudycz–Paluch reduction, `main.tex:1177-1209`)**
  reducing the weighted optimal general factor problem with no gap `> 1` to Cornuéjols feasibility
  `(C1')` and weighted `(a, b)`-parity factor `(C3')` via `alg2Query` and
  `theorem_valuated_jump_system_intersection`, with explicit polynomial query and `TimeM` step
  bounds.
* `theorem_optimal_general_factor`: unweighted optimal general factor specialization
  (`main.tex:130-142, 173-175, 277-285`).
* Concrete non-degenerate joint-hypothesis non-vacuity witnesses on a 4-vertex non-bipartite
  diamond graph with gap-1 degree constraints and signed edge weights, and on the uniform matroid
  `U_{2, 4}`.
-/

public section

namespace Papers.arxiv_2209_00779

/-! ### `B`-Factors, Edge Weights, and Maximum Degree-Sequence Weight -/

section WeightedGFBasics

variable {V E : Type*}

/-- An edge subset `F ⊆ E` is a `B`-factor of `G` if `d_F(v) ∈ B(v)` for all `v ∈ V`
(`main.tex:100-102`). -/
def IsBFactor [DecidableEq V] (G : Combinatorics.Multigraph V E) (B : V → Set ℤ)
    (F : Finset E) : Prop :=
  ∀ v : V, degreeVec G F v ∈ B v

theorem isBFactor_jumpBox_iff [DecidableEq V] (G : Combinatorics.Multigraph V E)
    (B : JumpBox V) (F : Finset E) :
    IsBFactor G (fun v ↦ (B.sets v : Set ℤ)) F ↔ B.mem (degreeVec G F) := by
  simp [IsBFactor, JumpBox.mem_iff]

/-- Total edge weight `w(F) = ∑_{e ∈ F} w(e)` (`main.tex:1170`). -/
def edgeWeight (w : E → ℤ) (F : Finset E) : ℤ :=
  ∑ e ∈ F, w e

@[simp]
theorem edgeWeight_empty (w : E → ℤ) : edgeWeight w ∅ = 0 := by
  simp [edgeWeight]

theorem edgeWeight_union [DecidableEq E] (w : E → ℤ) {F₁ F₂ : Finset E} (h : Disjoint F₁ F₂) :
    edgeWeight w (F₁ ∪ F₂) = edgeWeight w F₁ + edgeWeight w F₂ :=
  Finset.sum_union h

theorem edgeWeight_sdiff_add [DecidableEq E] (w : E → ℤ) {F₁ F₂ : Finset E} (h : F₂ ⊆ F₁) :
    edgeWeight w (F₁ \ F₂) + edgeWeight w F₂ = edgeWeight w F₁ :=
  Finset.sum_sdiff h

theorem edgeWeight_symmDiff_sub [DecidableEq E] (w : E → ℤ) (M N : Finset E) :
    edgeWeight w N - edgeWeight w M = edgeWeight w (N \ M) - edgeWeight w (M \ N) := by
  have hdisj1 : Disjoint (M ∩ N) (M \ N) :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdisj2 : Disjoint (N ∩ M) (N \ M) :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have h1 : edgeWeight w M = edgeWeight w (M ∩ N) + edgeWeight w (M \ N) := by
    have hun : (M ∩ N) ∪ (M \ N) = M := by ext e; simp
    rw [← edgeWeight_union w hdisj1, hun]
  have h2 : edgeWeight w N = edgeWeight w (M ∩ N) + edgeWeight w (N \ M) := by
    have hun : (N ∩ M) ∪ (N \ M) = N := by ext e; simp
    rw [Finset.inter_comm M N, ← edgeWeight_union w hdisj2, hun]
  linarith

theorem edgeWeight_natAbs_le [Fintype E] (w : E → ℤ) (F : Finset E) :
    (edgeWeight w F).natAbs ≤ ∑ e : E, (w e).natAbs := by
  classical
  have h1 : (∑ e ∈ F, w e).natAbs ≤ ∑ e ∈ F, (w e).natAbs := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  have h2 : ∑ e ∈ F, (w e).natAbs ≤ ∑ e : E, (w e).natAbs :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  exact h1.trans h2

/-- Maximum edge weight `f(x) = max { w(F) | d_F = x, F ⊆ E }` for `x ∈ degreeSeqSet G`
(`main.tex:1185`), returning `0` when `x ∉ degreeSeqSet G`. -/
noncomputable def maxDegreeWeight [Fintype E] [DecidableEq V]
    (G : Combinatorics.Multigraph V E) (w : E → ℤ) (x : V → ℤ) : ℤ := by
  classical
  let fibers : Finset (Finset E) := Finset.univ.filter fun F ↦ degreeVec G F = x
  exact if h : fibers.Nonempty then (fibers.image (edgeWeight w)).max' (h.image _) else 0

theorem exists_edgeSet_eq_maxDegreeWeight [Fintype E] [DecidableEq V]
    (G : Combinatorics.Multigraph V E) (w : E → ℤ) {x : V → ℤ} (hx : x ∈ degreeSeqSet G) :
    ∃ F : Finset E, degreeVec G F = x ∧ edgeWeight w F = maxDegreeWeight G w x := by
  classical
  obtain ⟨F₀, hF₀⟩ := (mem_degreeSeqSet_iff G x).mp hx
  let fibers : Finset (Finset E) := Finset.univ.filter fun F ↦ degreeVec G F = x
  have hne : fibers.Nonempty := ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₀⟩⟩
  have hmem : (fibers.image (edgeWeight w)).max' (hne.image _) ∈ fibers.image (edgeWeight w) :=
    Finset.max'_mem _ _
  obtain ⟨F, hF_mem, hFw⟩ := Finset.mem_image.mp hmem
  have hFd : degreeVec G F = x := (Finset.mem_filter.mp hF_mem).2
  refine ⟨F, hFd, ?_⟩
  rw [hFw]
  unfold maxDegreeWeight
  dsimp only
  rw [dite_eq_left hne]

theorem edgeWeight_le_maxDegreeWeight [Fintype E] [DecidableEq V]
    (G : Combinatorics.Multigraph V E) (w : E → ℤ) (F : Finset E) :
    edgeWeight w F ≤ maxDegreeWeight G w (degreeVec G F) := by
  classical
  let fibers : Finset (Finset E) := Finset.univ.filter fun F' ↦ degreeVec G F' = degreeVec G F
  have hF_in : F ∈ fibers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hne : fibers.Nonempty := ⟨F, hF_in⟩
  unfold maxDegreeWeight
  dsimp only
  rw [dite_eq_left hne]
  exact Finset.le_max' (fibers.image (edgeWeight w)) (edgeWeight w F)
    (Finset.mem_image.mpr ⟨F, hF_in, rfl⟩)

theorem maxDegreeWeight_natAbs_le [Fintype E] [DecidableEq V]
    (G : Combinatorics.Multigraph V E) (w : E → ℤ) (x : V → ℤ) :
    (maxDegreeWeight G w x).natAbs ≤ ∑ e : E, (w e).natAbs := by
  classical
  by_cases hx : x ∈ degreeSeqSet G
  · obtain ⟨F, _, hFw⟩ := exists_edgeSet_eq_maxDegreeWeight G w hx
    rw [← hFw]
    exact edgeWeight_natAbs_le w F
  · let fibers : Finset (Finset E) := Finset.univ.filter fun F ↦ degreeVec G F = x
    have hne : ¬ fibers.Nonempty := by
      rintro ⟨F, hF⟩
      exact hx ((mem_degreeSeqSet_iff G x).mpr ⟨F, (Finset.mem_filter.mp hF).2⟩)
    have h0 : maxDegreeWeight G w x = 0 := by
      unfold maxDegreeWeight
      dsimp only
      rw [dite_eq_right hne]
    rw [h0]; simp

end WeightedGFBasics

/-! ### Self-Loop Reduction of `(a, b)`-Parity Factors to `b`-Factors (`main.tex:113`) -/

section SelfLoopReduction

variable {V E : Type*}

/-- Edge type obtained by attaching `(B'(v).hi - B'(v).lo) / 2` auxiliary self-loops to each
vertex `v ∈ V` (`main.tex:113`). -/
abbrev ParityLoopEdge (V E : Type*) (B' : V → ParityInterval) :=
  E ⊕ Σ v : V, Fin (((B' v).hi - (B' v).lo).toNat / 2)

/-- Augmented multigraph obtained by attaching `(B'(v).hi - B'(v).lo) / 2` self-loops to each
vertex `v ∈ V` (`main.tex:113`). -/
def addParitySelfLoops (G : Combinatorics.Multigraph V E) (B' : V → ParityInterval) :
    Combinatorics.Multigraph V (ParityLoopEdge V E B') where
  ends
    | .inl e => G.ends e
    | .inr ⟨v, _⟩ => s(v, v)

/-- Zero-weight extension of an edge-weight function `w` to the auxiliary self-loops. -/
def extendWeightZero (w : E → ℤ) (B' : V → ParityInterval) : ParityLoopEdge V E B' → ℤ
  | .inl e => w e
  | .inr _ => 0

/-- **Self-loop reduction (`main.tex:113`)**: An edge set `F ⊆ E` is an `(a, b)`-parity factor
for `B' : V → ParityInterval` if and only if it extends by a subset of the auxiliary zero-weight
self-loops to a `b`-factor (`d_{F'}(v) = (B' v).hi` for all `v`) of `addParitySelfLoops G B'`,
preserving the total edge weight. -/
theorem mem_parityProdSet_iff_exists_bFactor [Finite V] [DecidableEq V]
    (G : Combinatorics.Multigraph V E) (w : E → ℤ) (B' : V → ParityInterval) (F : Finset E) :
    degreeVec G F ∈ ParityInterval.prodSet B' ↔
      ∃ F' : Finset (ParityLoopEdge V E B'),
        (∀ e : E, Sum.inl e ∈ F' ↔ e ∈ F) ∧
        (∀ v : V, degreeVec (addParitySelfLoops G B') F' v = (B' v).hi) ∧
        edgeWeight (extendWeightZero w B') F' = edgeWeight w F := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [ParityInterval.mem_prodSet_iff]
  constructor
  · intro hmem
    let loopsOf : V → Finset (ParityLoopEdge V E B') := fun v ↦
      (Finset.univ.filter fun i : Fin (((B' v).hi - (B' v).lo).toNat / 2) ↦
        i.val < ((B' v).hi - degreeVec G F v).toNat / 2).image fun i ↦ Sum.inr ⟨v, i⟩
    let F_orig : Finset (ParityLoopEdge V E B') := F.image Sum.inl
    let F_loops : Finset (ParityLoopEdge V E B') := Finset.univ.biUnion loopsOf
    have hdisj : Disjoint F_orig F_loops := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨e, _, rfl⟩
      rcases Finset.mem_biUnion.mp hx2 with ⟨v, _, hv⟩
      rcases Finset.mem_image.mp hv with ⟨i, _, hi⟩
      cases hi
    have hloops_disj : Pairwise fun u v : V ↦ Disjoint (loopsOf u) (loopsOf v) := by
      intro u v huv
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, hj⟩
      have hsig : (⟨v, j⟩ : Σ w : V, Fin (((B' w).hi - (B' w).lo).toNat / 2)) = ⟨u, i⟩ :=
        Sum.inr.inj hj
      exact huv (congrArg Sigma.fst hsig).symm
    refine ⟨F_orig ∪ F_loops, ?_, ?_, ?_⟩
    · intro e
      simp only [Finset.mem_union, F_orig, F_loops, Finset.mem_image, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Sum.inl.injEq, exists_eq_right, loopsOf]
      constructor
      · rintro (h | ⟨_, _, _, h⟩)
        · exact h
        · cases h
      · exact Or.inl
    · intro v
      rw [degreeVec_union _ hdisj, Pi.add_apply]
      have horig : degreeVec (addParitySelfLoops G B') F_orig v = degreeVec G F v := by
        simp only [degreeVec_apply, F_orig]
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
        rfl
      have hloop_v : degreeVec (addParitySelfLoops G B') F_loops v =
          2 * ((((B' v).hi - degreeVec G F v).toNat / 2 : ℕ) : ℤ) := by
        rw [degreeVec_apply]
        dsimp only [F_loops]
        rw [Finset.sum_biUnion fun u _ w _ huw ↦ hloops_disj huw]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
        have h0 : ∑ u ∈ (Finset.univ : Finset V).erase v,
            ∑ e ∈ loopsOf u, (if (addParitySelfLoops G B').ends e = s(v, v) then (2 : ℤ)
              else if v ∈ (addParitySelfLoops G B').ends e then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun e he ↦ ?_
          have huv : u ≠ v := Finset.ne_of_mem_erase hu
          rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
          have hns : (addParitySelfLoops G B').ends (Sum.inr ⟨u, i⟩) = s(u, u) := rfl
          have hne1 : s(u, u) ≠ s(v, v) := fun hEq ↦ huv (by
            rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h)
          have hnm : v ∉ s(u, u) := by simp [Sym2.mem_iff, huv.symm]
          simp [hns, hne1, hnm]
        rw [h0, add_zero]
        have hv_sum : ∑ e ∈ loopsOf v,
            (if (addParitySelfLoops G B').ends e = s(v, v) then (2 : ℤ)
              else if v ∈ (addParitySelfLoops G B').ends e then 1 else 0) =
            2 * ((loopsOf v).card : ℤ) := by
          have h2 : ∀ e ∈ loopsOf v,
              (if (addParitySelfLoops G B').ends e = s(v, v) then (2 : ℤ)
                else if v ∈ (addParitySelfLoops G B').ends e then 1 else 0) = 2 := by
            intro e he
            rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
            change (if s(v, v) = s(v, v) then (2 : ℤ) else _) = 2
            simp
          rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hv_sum]
        have hcard : (loopsOf v).card = ((B' v).hi - degreeVec G F v).toNat / 2 := by
          have hinj : Function.Injective
              (fun i : Fin (((B' v).hi - (B' v).lo).toNat / 2) ↦
                (Sum.inr ⟨v, i⟩ : ParityLoopEdge V E B')) := fun i j h ↦ by
            have hsig := Sum.inr.inj h
            exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
          rw [Finset.card_image_of_injective _ hinj]
          have hle : ((B' v).hi - degreeVec G F v).toNat / 2 ≤
              ((B' v).hi - (B' v).lo).toNat / 2 := by
            have hv := (ParityInterval.mem_iff (B' v) _).mp (hmem v)
            omega
          have hbij : (Finset.univ.filter fun i : Fin (((B' v).hi - (B' v).lo).toNat / 2) ↦
              i.val < ((B' v).hi - degreeVec G F v).toNat / 2).card =
              (Finset.range (((B' v).hi - degreeVec G F v).toNat / 2)).card := by
            refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
            · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
            · intro i _ j _ h; exact Fin.ext h
            · intro m hm
              have hm' := Finset.mem_range.mp hm
              exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
          rw [hbij, Finset.card_range]
        rw [hcard]
      rw [horig, hloop_v]
      obtain ⟨hlo, hhi, k, hk⟩ := (ParityInterval.mem_iff (B' v) _).mp (hmem v)
      obtain ⟨m, hm⟩ := (B' v).even_sub
      omega
    · rw [edgeWeight_union _ hdisj]
      have hw1 : edgeWeight (extendWeightZero w B') F_orig = edgeWeight w F := by
        simp only [edgeWeight, F_orig]
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
        rfl
      have hw2 : edgeWeight (extendWeightZero w B') F_loops = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rcases Finset.mem_biUnion.mp hx with ⟨v, _, hv⟩
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        rfl
      rw [hw1, hw2, add_zero]
  · rintro ⟨F', hF'_inl, hF'_deg, _⟩ v
    rw [ParityInterval.mem_iff]
    let F_orig : Finset (ParityLoopEdge V E B') := F.image Sum.inl
    let F_loops : Finset (ParityLoopEdge V E B') := F' \ F_orig
    have horig_sub : F_orig ⊆ F' := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, heF, rfl⟩
      exact (hF'_inl e).mpr heF
    have hloops_inr : ∀ x ∈ F_loops, ∃ u i, x = Sum.inr ⟨u, i⟩ := by
      intro x hx
      rcases x with e | ⟨u, i⟩
      · exfalso
        have heF' : Sum.inl e ∈ F' := (Finset.mem_sdiff.mp hx).1
        have heF : e ∈ F := (hF'_inl e).mp heF'
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨e, heF, rfl⟩)
      · exact ⟨u, i, rfl⟩
    have hdeg_split := congrFun (degreeVec_sdiff_add (addParitySelfLoops G B') horig_sub) v
    simp only [Pi.add_apply] at hdeg_split
    have horig_deg : degreeVec (addParitySelfLoops G B') F_orig v = degreeVec G F v := by
      simp only [degreeVec_apply, F_orig]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
      rfl
    let Lv : Finset (ParityLoopEdge V E B') := F_loops.filter fun x ↦
      match x with
      | .inl _ => False
      | .inr ⟨u, _⟩ => u = v
    have hloops_deg : degreeVec (addParitySelfLoops G B') F_loops v = 2 * (Lv.card : ℤ) := by
      have hterm : ∀ x ∈ F_loops,
          (if (addParitySelfLoops G B').ends x = s(v, v) then (2 : ℤ)
            else if v ∈ (addParitySelfLoops G B').ends x then 1 else 0) =
          if x ∈ Lv then 2 else 0 := by
        intro x hx
        obtain ⟨u, i, rfl⟩ := hloops_inr x hx
        by_cases huv : u = v
        · subst huv
          have hxLv : Sum.inr ⟨u, i⟩ ∈ Lv := by simp [Lv, hx]
          change (if s(u, u) = s(u, u) then (2 : ℤ) else _) = _
          simp [hxLv]
        · have hxLv : Sum.inr ⟨u, i⟩ ∉ Lv := by simp [Lv, huv]
          have hne1 : s(u, u) ≠ s(v, v) := fun hEq ↦ huv (by
            rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h)
          have hnm : v ∉ s(u, u) := by simp [Sym2.mem_iff, Ne.symm huv]
          change (if s(u, u) = s(v, v) then (2 : ℤ) else if v ∈ s(u, u) then 1 else 0) = _
          simp [hne1, hnm, hxLv]
      simp only [degreeVec_apply]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul,
        mul_comm]
    have hLv_le : Lv.card ≤ ((B' v).hi - (B' v).lo).toNat / 2 := by
      have hsub : Lv ⊆ (Finset.univ : Finset (Fin (((B' v).hi - (B' v).lo).toNat / 2))).image
          fun i ↦ Sum.inr ⟨v, i⟩ := by
        intro x hx
        have hxF := (Finset.mem_filter.mp hx).1
        have hxP := (Finset.mem_filter.mp hx).2
        obtain ⟨u, i, rfl⟩ := hloops_inr x hxF
        dsimp only at hxP
        subst hxP
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      calc
        Lv.card ≤ ((Finset.univ : Finset (Fin (((B' v).hi - (B' v).lo).toNat / 2))).image
            fun i ↦ Sum.inr ⟨v, i⟩).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (((B' v).hi - (B' v).lo).toNat / 2))).card :=
          Finset.card_image_le
        _ = ((B' v).hi - (B' v).lo).toNat / 2 := by simp
    have hEq : 2 * (Lv.card : ℤ) + degreeVec G F v = (B' v).hi := by
      rw [← hloops_deg, ← horig_deg, hdeg_split, hF'_deg v]
    have hlo_le_hi := (B' v).lo_le_hi
    obtain ⟨m, hm⟩ := (B' v).even_sub
    refine ⟨by omega, by omega, ⟨m - (Lv.card : ℤ), by omega⟩⟩

end SelfLoopReduction

/-! ### Condition `(C2')` (`(SBO-M-JUMP)`) and Structural Corollaries (`main.tex:1192-1201`) -/

section ConditionC2Prime

variable {V E : Type*}

/-- **Section 6 `(C2')` (`main.tex:1192-1201`)**: For any finite multigraph `G` and integer edge
weights `w : E → ℤ`, the maximum-weight degree-sequence function
`f(x) = max { w(F) | d_F = x }` on `J = { d_F | F ⊆ E }` satisfies `(SBO-M-JUMP)`. -/
theorem isSBOMJump_maxDegreeWeight [Fintype V] [DecidableEq V] [Fintype E]
    (G : Combinatorics.Multigraph V E) (w : E → ℤ) :
    IsSBOMJump (degreeSeqSet G) (maxDegreeWeight G w) := by
  classical
  rw [isSBOMJump_iff]
  refine ⟨⟨0, (mem_degreeSeqSet_iff G 0).mpr ⟨∅, degreeVec_empty G⟩⟩, ?_⟩
  intro x hx y hy
  obtain ⟨M, hMd, hMw⟩ := exists_edgeSet_eq_maxDegreeWeight G w hx
  obtain ⟨N, hNd, hNw⟩ := exists_edgeSet_eq_maxDegreeWeight G w hy
  obtain ⟨ℓ, Rp, Bp, R₀, B₀, hRpSub, hBpSub, hR₀Sub, hB₀Sub,
    hRpDisj, hBpDisj, hRp0, hBp0, hRcov, hBcov, h0eq, hdec0⟩ :=
    exists_alternating_path_cycle_decomp G (M \ N) (N \ M)
  have hdec : IsTwoStepDecomp x y (fun i ↦ signedDeg G (Rp i) (Bp i)) := by
    rw [isTwoStepDecomp_iff] at hdec0 ⊢
    rw [signedDeg_eq, ← degreeVec_symmDiff_sub G M N, hMd, hNd, sub_zero] at hdec0
    exact hdec0
  have hR₀_sub_M : R₀ ⊆ M := hR₀Sub.trans Finset.sdiff_subset
  have hB₀_disj_M : Disjoint M B₀ :=
    Finset.disjoint_right.mpr fun e he ↦ (Finset.mem_sdiff.mp (hB₀Sub he)).2
  have hB₀_sub_N : B₀ ⊆ N := hB₀Sub.trans Finset.sdiff_subset
  have hR₀_disj_N : Disjoint N R₀ :=
    Finset.disjoint_right.mpr fun e he ↦ (Finset.mem_sdiff.mp (hR₀Sub he)).2
  have hw0_eq : edgeWeight w B₀ = edgeWeight w R₀ := by
    have hM0_disj : Disjoint (M \ R₀) B₀ :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset hB₀_disj_M
    have hM0_deg : degreeVec G ((M \ R₀) ∪ B₀) = x := by
      rw [degreeVec_union G hM0_disj]
      ext v
      have h1 := congrFun (degreeVec_sdiff_add G hR₀_sub_M) v
      have h2 := congrFun h0eq v
      have h3 := congrFun hMd v
      rw [signedDeg_eq] at h2
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 h3 ⊢
      linarith
    have hle1 : edgeWeight w B₀ ≤ edgeWeight w R₀ := by
      have hmax := edgeWeight_le_maxDegreeWeight G w ((M \ R₀) ∪ B₀)
      rw [hM0_deg, ← hMw, edgeWeight_union w hM0_disj] at hmax
      have hs := edgeWeight_sdiff_add w hR₀_sub_M
      linarith
    have hN0_disj : Disjoint (N \ B₀) R₀ :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset hR₀_disj_N
    have hN0_deg : degreeVec G ((N \ B₀) ∪ R₀) = y := by
      rw [degreeVec_union G hN0_disj]
      ext v
      have h1 := congrFun (degreeVec_sdiff_add G hB₀_sub_N) v
      have h2 := congrFun h0eq v
      have h3 := congrFun hNd v
      rw [signedDeg_eq] at h2
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 h3 ⊢
      linarith
    have hle2 : edgeWeight w R₀ ≤ edgeWeight w B₀ := by
      have hmax := edgeWeight_le_maxDegreeWeight G w ((N \ B₀) ∪ R₀)
      rw [hN0_deg, ← hNw, edgeWeight_union w hN0_disj] at hmax
      have hs := edgeWeight_sdiff_add w hB₀_sub_N
      linarith
    omega
  let p : Fin ℓ → (V → ℤ) := fun i ↦ signedDeg G (Rp i) (Bp i)
  let g : Fin ℓ → ℝ := fun i ↦ ((edgeWeight w (Bp i) - edgeWeight w (Rp i) : ℤ) : ℝ)
  refine ⟨ℓ, p, g, hdec, ?_, ?_⟩
  · intro I
    let UR := I.biUnion Rp
    let UB := I.biUnion Bp
    have hUR_sub : UR ⊆ M :=
      Finset.biUnion_subset.mpr fun i _ ↦ (hRpSub i).trans Finset.sdiff_subset
    have hUB_disj : Disjoint M UB := Finset.disjoint_right.mpr fun e he ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_sdiff.mp (hBpSub i hi)).2
    have hdisj : Disjoint (M \ UR) UB :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset hUB_disj
    have hFI_deg : degreeVec G ((M \ UR) ∪ UB) = x + ∑ i ∈ I, p i := by
      rw [degreeVec_union G hdisj]
      have hsum_R : degreeVec G UR = ∑ i ∈ I, degreeVec G (Rp i) := by
        ext v
        simp only [degreeVec_apply, Finset.sum_apply, UR]
        exact Finset.sum_biUnion fun i _ j _ hij ↦ hRpDisj hij
      have hsum_B : degreeVec G UB = ∑ i ∈ I, degreeVec G (Bp i) := by
        ext v
        simp only [degreeVec_apply, Finset.sum_apply, UB]
        exact Finset.sum_biUnion fun i _ j _ hij ↦ hBpDisj hij
      ext v
      have hsdiff := congrFun (degreeVec_sdiff_add G hUR_sub) v
      have hRv := congrFun hsum_R v
      have hBv := congrFun hsum_B v
      have hMv := congrFun hMd v
      simp only [p, signedDeg_eq, Pi.add_apply, Finset.sum_apply, Pi.sub_apply,
        Finset.sum_sub_distrib] at hsdiff hRv hBv hMv ⊢
      linarith
    have hFI_w : edgeWeight w ((M \ UR) ∪ UB) =
        maxDegreeWeight G w x + ∑ i ∈ I, (edgeWeight w (Bp i) - edgeWeight w (Rp i)) := by
      rw [edgeWeight_union w hdisj]
      have hs := edgeWeight_sdiff_add w hUR_sub
      have hwR : edgeWeight w UR = ∑ i ∈ I, edgeWeight w (Rp i) :=
        Finset.sum_biUnion fun i _ j _ hij ↦ hRpDisj hij
      have hwB : edgeWeight w UB = ∑ i ∈ I, edgeWeight w (Bp i) :=
        Finset.sum_biUnion fun i _ j _ hij ↦ hBpDisj hij
      rw [Finset.sum_sub_distrib, ← hwR, ← hwB, ← hMw]
      linarith
    refine ⟨(mem_degreeSeqSet_iff G _).mpr ⟨(M \ UR) ∪ UB, hFI_deg⟩, ?_⟩
    have hle : edgeWeight w ((M \ UR) ∪ UB) ≤ maxDegreeWeight G w (x + ∑ i ∈ I, p i) := by
      rw [← hFI_deg]; exact edgeWeight_le_maxDegreeWeight G w _
    rw [hFI_w] at hle
    have hreal : ((maxDegreeWeight G w x +
        ∑ i ∈ I, (edgeWeight w (Bp i) - edgeWeight w (Rp i)) : ℤ) : ℝ) ≤
        (maxDegreeWeight G w (x + ∑ i ∈ I, p i) : ℝ) := by
      exact_mod_cast hle
    simpa only [g, Int.cast_add, Int.cast_sum] using hreal
  · have hdisj_R0 : Disjoint R₀ (Finset.univ.biUnion Rp) :=
      Finset.disjoint_right.mpr fun e he ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
        exact Finset.disjoint_left.mp (hRp0 i) hi
    have hdisj_B0 : Disjoint B₀ (Finset.univ.biUnion Bp) :=
      Finset.disjoint_right.mpr fun e he ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
        exact Finset.disjoint_left.mp (hBp0 i) hi
    have hwR_tot : edgeWeight w (M \ N) = edgeWeight w R₀ + ∑ i : Fin ℓ, edgeWeight w (Rp i) := by
      rw [← hRcov, edgeWeight_union w hdisj_R0]
      congr 1
      exact Finset.sum_biUnion fun i _ j _ hij ↦ hRpDisj hij
    have hwB_tot : edgeWeight w (N \ M) = edgeWeight w B₀ + ∑ i : Fin ℓ, edgeWeight w (Bp i) := by
      rw [← hBcov, edgeWeight_union w hdisj_B0]
      congr 1
      exact Finset.sum_biUnion fun i _ j _ hij ↦ hBpDisj hij
    have hInt : maxDegreeWeight G w y =
        maxDegreeWeight G w x + ∑ i : Fin ℓ, (edgeWeight w (Bp i) - edgeWeight w (Rp i)) := by
      have hsymm := edgeWeight_symmDiff_sub w M N
      rw [Finset.sum_sub_distrib]
      linarith
    have hreal : (maxDegreeWeight G w y : ℝ) =
        ((maxDegreeWeight G w x +
          ∑ i : Fin ℓ, (edgeWeight w (Bp i) - edgeWeight w (Rp i)) : ℤ) : ℝ) := by
      exact_mod_cast hInt
    simpa only [g, Int.cast_add, Int.cast_sum] using hreal

/-- Local-optimality characterization for the weighted general factor problem (Corollary 5.3
specialized to `G, w, B`). -/
theorem weightedGeneralFactor_optimal_iff_local [Fintype V] [DecidableEq V] [Fintype E]
    (G : Combinatorics.Multigraph V E) (w : E → ℤ) (B : JumpBox V)
    {F : Finset E} (hFB : B.mem (degreeVec G F)) :
    (∀ F' : Finset E, B.mem (degreeVec G F') → edgeWeight w F' ≤ edgeWeight w F) ↔
      (edgeWeight w F = maxDegreeWeight G w (degreeVec G F) ∧
        ∀ F' : Finset E, B.mem (degreeVec G F') →
          B.dist (degreeVec G F) (degreeVec G F') ≤ 2 → edgeWeight w F' ≤ edgeWeight w F) := by
  constructor
  · intro hopt
    refine ⟨?_, fun F' hF' _ ↦ hopt F' hF'⟩
    have h1 := edgeWeight_le_maxDegreeWeight G w F
    obtain ⟨F₀, hF₀d, hF₀w⟩ :=
      exists_edgeSet_eq_maxDegreeWeight G w ((mem_degreeSeqSet_iff G _).mpr ⟨F, rfl⟩)
    have h2 : edgeWeight w F₀ ≤ edgeWeight w F := hopt F₀ (hF₀d ▸ hFB)
    omega
  · rintro ⟨hFw, hloc⟩ F' hF'B
    have hloc_f : ∀ y ∈ degreeSeqSet G, B.mem y → B.dist (degreeVec G F) y ≤ 2 →
        maxDegreeWeight G w y ≤ maxDegreeWeight G w (degreeVec G F) := by
      intro y hy hyB hdist
      obtain ⟨Fy, hFyd, hFyw⟩ := exists_edgeSet_eq_maxDegreeWeight G w hy
      rw [← hFyw, ← hFw]
      exact hloc Fy (hFyd ▸ hyB) (hFyd ▸ hdist)
    have hglob := (optimal_iff_local_optimal_valuated (B := B) (isSBOMJump_maxDegreeWeight G w)
      ((mem_degreeSeqSet_iff G _).mpr ⟨F, rfl⟩) hFB).mpr hloc_f
    calc
      edgeWeight w F' ≤ maxDegreeWeight G w (degreeVec G F') :=
        edgeWeight_le_maxDegreeWeight G w F'
      _ ≤ maxDegreeWeight G w (degreeVec G F) :=
        hglob _ ((mem_degreeSeqSet_iff G _).mpr ⟨F', rfl⟩) hF'B
      _ = edgeWeight w F := hFw.symm

end ConditionC2Prime

/-! ### Theorem 6.1: Dudycz–Paluch Reduction for Weighted General Factor (`main.tex:1177-1209`) -/

section WeightedGFAlgorithm

universe u

variable {V E : Type u}

/-- Query interface for the Section 6 reduction (`main.tex:1188-1207`):
* `cornuejolsFeas B`: Cornuéjols's polynomial-time general-factor feasibility algorithm `(C1')`
  returning a `B`-factor `F₀ ⊆ E` if one exists (`main.tex:1188-1189`).
* `weightedParityFactor B'`: Schrijver's polynomial-time weighted `(a, b)`-parity factor algorithm
  `(C3')` (also covering weighted `b`-factor recovery on singleton parity intervals,
  `main.tex:1190-1191, 1205-1207`). -/
inductive WeightedGFQuery (V E : Type u) : Type u → Type u where
  | cornuejolsFeas (B : JumpBox V) : WeightedGFQuery V E (Option (Finset E))
  | weightedParityFactor (B' : V → ParityInterval) : WeightedGFQuery V E (Option (Finset E))

/-- Soundness and completeness specification for a Section 6 oracle (`main.tex:1188-1207`). -/
def IsWeightedGFOracle [DecidableEq V] (G : Combinatorics.Multigraph V E) (w : E → ℤ)
    (oracle : {ι : Type u} → WeightedGFQuery V E ι → ι) : Prop :=
  (∀ B : JumpBox V,
    (∀ F₀, oracle (WeightedGFQuery.cornuejolsFeas B) = some F₀ → B.mem (degreeVec G F₀)) ∧
    (oracle (WeightedGFQuery.cornuejolsFeas B) = none → ∀ F : Finset E, ¬ B.mem (degreeVec G F))) ∧
  (∀ B' : V → ParityInterval,
    (∀ F, oracle (WeightedGFQuery.weightedParityFactor B') = some F →
      degreeVec G F ∈ ParityInterval.prodSet B' ∧
      ∀ F' : Finset E, degreeVec G F' ∈ ParityInterval.prodSet B' →
        edgeWeight w F' ≤ edgeWeight w F) ∧
    (oracle (WeightedGFQuery.weightedParityFactor B') = none →
      ∀ F : Finset E, degreeVec G F ∉ ParityInterval.prodSet B'))

/-- Translating a valuated parity-interval box query into a weighted `(a, b)`-parity factor
query. -/
def translateValuatedQuery [DecidableEq V] (G : Combinatorics.Multigraph V E) (w : E → ℤ) :
    {ι : Type u} → ValuatedBoxQuery V ι → Cslib.FreeM (WeightedGFQuery V E) ι
  | _, .maxOnBox B' =>
    Cslib.FreeM.lift (WeightedGFQuery.weightedParityFactor B') >>= fun opt ↦
      pure (opt.map fun F ↦ (degreeVec G F, edgeWeight w F))

/-- Interpreting a Section 6 oracle as a valuated parity-interval box oracle `(C3')`. -/
def valOracleOfGF [DecidableEq V] (G : Combinatorics.Multigraph V E) (w : E → ℤ)
    (oracle : {ι : Type u} → WeightedGFQuery V E ι → ι) :
    {ι : Type u} → ValuatedBoxQuery V ι → ι
  | _, .maxOnBox B' =>
    (oracle (WeightedGFQuery.weightedParityFactor B')).map fun F ↦ (degreeVec G F, edgeWeight w F)

private theorem liftM_translate_eval_and_queries [DecidableEq V]
    (G : Combinatorics.Multigraph V E) (w : E → ℤ)
    (oracle : {ι : Type u} → WeightedGFQuery V E ι → ι)
    {α : Type u} (p : Cslib.FreeM (ValuatedBoxQuery V) α) :
    (p.liftM (translateValuatedQuery G w)).eval oracle = p.eval (valOracleOfGF G w oracle) ∧
    (p.liftM (translateValuatedQuery G w)).countQueries oracle =
      p.countQueries (valOracleOfGF G w oracle) := by
  induction p with
  | pure a => simp
  | lift_bind op cont ih =>
    cases op with
    | maxOnBox B' =>
      change
        ((translateValuatedQuery G w (ValuatedBoxQuery.maxOnBox B') >>=
          fun r ↦ (cont r).liftM (translateValuatedQuery G w)).eval oracle =
          (cont (valOracleOfGF G w oracle (ValuatedBoxQuery.maxOnBox B'))).eval
            (valOracleOfGF G w oracle)) ∧
        ((translateValuatedQuery G w (ValuatedBoxQuery.maxOnBox B') >>=
          fun r ↦ (cont r).liftM (translateValuatedQuery G w)).countQueries oracle =
          1 + (cont (valOracleOfGF G w oracle (ValuatedBoxQuery.maxOnBox B'))).countQueries
            (valOracleOfGF G w oracle))
      simp only [translateValuatedQuery, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift,
        Cslib.FreeM.eval_pure, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_lift,
        Cslib.FreeM.countQueries_pure, add_zero]
      obtain ⟨he, hq⟩ := ih (valOracleOfGF G w oracle (ValuatedBoxQuery.maxOnBox B'))
      exact ⟨he, congrArg (1 + ·) hq⟩

private theorem isValuatedBoxOracle_valOracleOfGF [Fintype E] [DecidableEq V]
    {G : Combinatorics.Multigraph V E} {w : E → ℤ}
    {oracle : {ι : Type u} → WeightedGFQuery V E ι → ι}
    (horacle : IsWeightedGFOracle G w oracle) :
    IsValuatedBoxOracle (degreeSeqSet G) (maxDegreeWeight G w) (valOracleOfGF G w oracle) := by
  rw [isValuatedBoxOracle_iff]
  intro B'
  constructor
  · intro x val h
    simp only [valOracleOfGF, Option.map_eq_some_iff] at h
    rcases h with ⟨F, hF, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨hF_mem, hF_max⟩ := (horacle.2 B').1 F hF
    have hFw_eq : edgeWeight w F = maxDegreeWeight G w (degreeVec G F) := by
      have h1 := edgeWeight_le_maxDegreeWeight G w F
      obtain ⟨F₀, hF₀d, hF₀w⟩ :=
        exists_edgeSet_eq_maxDegreeWeight G w ((mem_degreeSeqSet_iff G _).mpr ⟨F, rfl⟩)
      have h2 := hF_max F₀ (hF₀d ▸ hF_mem)
      omega
    refine ⟨(mem_degreeSeqSet_iff G _).mpr ⟨F, rfl⟩, hF_mem, hFw_eq, ?_⟩
    intro y hy hyB'
    obtain ⟨Fy, hFyd, hFyw⟩ := exists_edgeSet_eq_maxDegreeWeight G w hy
    rw [← hFyw, ← hFw_eq]
    exact hF_max Fy (hFyd ▸ hyB')
  · intro h y hy hyB'
    simp only [valOracleOfGF, Option.map_eq_none_iff] at h
    obtain ⟨F, rfl⟩ := (mem_degreeSeqSet_iff G y).mp hy
    exact (horacle.2 B').2 h F hyB'

/-- Computable Section 6 algorithm (`main.tex:1181-1209`) in `Cslib.FreeM`:
1. Find an initial `B`-factor `F₀` via `cornuejolsFeas B` (`main.tex:1188-1189`).
2. Run Algorithm 2 (`alg2Query B (degreeVec G F₀)`) translated to `weightedParityFactor` queries to
   compute an optimal degree sequence `x*` (`main.tex:1203-1204`).
3. Recover an optimal `B`-factor `F*` with `d_{F*} = x*` and `w(F*) = f(x*)` via a final singleton
   weighted `b`-factor query `weightedParityFactor (fun v ↦ ParityInterval.singleton (x* v))`
   (`main.tex:1205-1208`). -/
def weightedGFQuery [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : Combinatorics.Multigraph V E) (w : E → ℤ) (B : JumpBox V) :
    Cslib.FreeM (WeightedGFQuery V E) (Option (Finset E)) :=
  Cslib.FreeM.lift (WeightedGFQuery.cornuejolsFeas B) >>= fun opt₀ ↦
    match opt₀ with
    | none => pure none
    | some F₀ =>
      (alg2Query B (degreeVec G F₀)).liftM (translateValuatedQuery G w) >>= fun xstar ↦
        Cslib.FreeM.lift (WeightedGFQuery.weightedParityFactor
          fun v ↦ ParityInterval.singleton (xstar v))

/-- Executable `Cslib.Algorithms.Lean.TimeM ℕ` runner for `weightedGFQuery`, charging
`|V| + |E| + 1` host+oracle step units per oracle call. -/
def weightedGFTime [Fintype V] [DecidableEq V] [LinearOrder V] [Fintype E]
    (oracle : {ι : Type u} → WeightedGFQuery V E ι → ι)
    (G : Combinatorics.Multigraph V E) (w : E → ℤ) (B : JumpBox V) :
    Cslib.Algorithms.Lean.TimeM ℕ (Option (Finset E)) :=
  (weightedGFQuery G w B).liftM fun op ↦
    (⟨oracle op, Fintype.card V + Fintype.card E + 1⟩ : Cslib.Algorithms.Lean.TimeM ℕ _)

/-- Input bit-size for the weighted optimal general factor problem:
`valuatedBitSize B (∑ e, |w(e)|) + |E|`. -/
def weightedGFBitSize [Fintype V] [Fintype E] (B : JumpBox V) (w : E → ℤ) : ℕ :=
  valuatedBitSize B (∑ e : E, (w e).natAbs) + Fintype.card E

/-- **Theorem 6.1 (Dudycz–Paluch reduction, `main.tex:1177-1209`)**: Given a finite multigraph
`G`, edge weights `w : E → ℤ`, degree constraints `B : JumpBox V` (each `B(v)` finite, nonempty,
and having no gap of length `> 1`), and a sound/complete Cornuéjols feasibility + weighted
`(a, b)`-parity factor oracle `oracle`, `weightedGFQuery` / `weightedGFTime`:
1. returns `none` in `1` query iff no `B`-factor exists;
2. when a `B`-factor exists, returns `some F*` maximizing `w(F*)` over all `B`-factors of `G`;
3. makes at most `10 * (L + 1) ^ 4` oracle queries and takes at most `10 * (L + 1) ^ 5` `TimeM`
   steps in the input bit-size `L = weightedGFBitSize B w`. -/
theorem theorem_weighted_general_factor [Fintype V] [DecidableEq V] [LinearOrder V] [Fintype E]
    (G : Combinatorics.Multigraph V E) (w : E → ℤ) (B : JumpBox V)
    {oracle : {ι : Type u} → WeightedGFQuery V E ι → ι}
    (horacle : IsWeightedGFOracle G w oracle) :
    let out := (weightedGFQuery G w B).eval oracle
    let L := weightedGFBitSize B w
    (out = none ↔ ∀ F : Finset E, ¬ B.mem (degreeVec G F)) ∧
    (∀ Fstar : Finset E, out = some Fstar →
      B.mem (degreeVec G Fstar) ∧
      ∀ F : Finset E, B.mem (degreeVec G F) → edgeWeight w F ≤ edgeWeight w Fstar) ∧
    (weightedGFQuery G w B).countQueries oracle ≤ 10 * (L + 1) ^ 4 ∧
    (weightedGFTime oracle G w B).ret = out ∧
    (weightedGFTime oracle G w B).time ≤ 10 * (L + 1) ^ 5 := by
  classical
  set out := (weightedGFQuery G w B).eval oracle
  set L := weightedGFBitSize B w
  have htime_ret : (weightedGFTime oracle G w B).ret = out :=
    freeM_liftM_timeM_ret oracle (Fintype.card V + Fintype.card E + 1) (weightedGFQuery G w B)
  have htime_eq : (weightedGFTime oracle G w B).time =
      (Fintype.card V + Fintype.card E + 1) * (weightedGFQuery G w B).countQueries oracle :=
    freeM_liftM_timeM_time oracle (Fintype.card V + Fintype.card E + 1) (weightedGFQuery G w B)
  have hV_le : Fintype.card V ≤ valuatedBitSize B (∑ e : E, (w e).natAbs) :=
    (card_le_size B).trans (size_le_valuatedBitSize B (∑ e : E, (w e).natAbs))
  have hVE_le : Fintype.card V + Fintype.card E + 1 ≤ L + 1 := by
    dsimp only [L, weightedGFBitSize]; omega
  cases hfeas : oracle (WeightedGFQuery.cornuejolsFeas B) with
  | none =>
    have hout_none : out = none := by
      simp [out, weightedGFQuery, hfeas]
    have hq_one : (weightedGFQuery G w B).countQueries oracle = 1 := by
      simp [weightedGFQuery, hfeas]
    have hq_le : (weightedGFQuery G w B).countQueries oracle ≤ 10 * (L + 1) ^ 4 := by
      rw [hq_one]
      have hpos : 1 ≤ (L + 1) ^ 4 := Nat.one_le_pow 4 (L + 1) (by omega)
      omega
    have htime_le : (weightedGFTime oracle G w B).time ≤ 10 * (L + 1) ^ 5 := by
      rw [htime_eq]
      calc
        (Fintype.card V + Fintype.card E + 1) * (weightedGFQuery G w B).countQueries oracle ≤
            (L + 1) * (10 * (L + 1) ^ 4) := Nat.mul_le_mul hVE_le hq_le
        _ = 10 * (L + 1) ^ 5 := by ring
    refine ⟨⟨fun _ ↦ (horacle.1 B).2 hfeas, fun _ ↦ hout_none⟩, ?_, hq_le, htime_ret, htime_le⟩
    intro Fstar hEq
    rw [hout_none] at hEq
    cases hEq
  | some F₀ =>
    have hF₀B : B.mem (degreeVec G F₀) := (horacle.1 B).1 F₀ hfeas
    have hC1' : degreeVec G F₀ ∈ degreeSeqSet G ∧ B.mem (degreeVec G F₀) :=
      ⟨(mem_degreeSeqSet_iff G _).mpr ⟨F₀, rfl⟩, hF₀B⟩
    have hC2' : IsSBOMJump (degreeSeqSet G) (maxDegreeWeight G w) :=
      isSBOMJump_maxDegreeWeight G w
    have hC3' := isValuatedBoxOracle_valOracleOfGF horacle
    have hM : ∀ z ∈ degreeSeqSet G, B.mem z →
        (maxDegreeWeight G w z).natAbs ≤ ∑ e : E, (w e).natAbs :=
      fun z _ _ ↦ maxDegreeWeight_natAbs_le G w z
    have hthm5 := theorem_valuated_jump_system_intersection B hC1' hC2' hC3' hM
    set xstar := (alg2Query B (degreeVec G F₀)).eval (valOracleOfGF G w oracle)
    obtain ⟨hxstarJ, hxstarB, hxstarOpt, _, hq_alg2, _, _⟩ := hthm5
    have htr := liftM_translate_eval_and_queries G w oracle (alg2Query B (degreeVec G F₀))
    have hout_eq : out = oracle (WeightedGFQuery.weightedParityFactor
        fun v ↦ ParityInterval.singleton (xstar v)) := by
      simp only [out, weightedGFQuery, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift, hfeas,
        htr.1]
      rfl
    have hq_eq : (weightedGFQuery G w B).countQueries oracle =
        1 + (alg2Query B (degreeVec G F₀)).countQueries (valOracleOfGF G w oracle) + 1 := by
      simp only [weightedGFQuery, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_lift,
        Cslib.FreeM.eval_lift, hfeas, htr.2, add_assoc]
    have hL_le : valuatedBitSize B (∑ e : E, (w e).natAbs) ≤ L := by
      dsimp only [L, weightedGFBitSize]; omega
    have hpow_le : (valuatedBitSize B (∑ e : E, (w e).natAbs) + 1) ^ 4 ≤ (L + 1) ^ 4 :=
      Nat.pow_le_pow_left (by omega) 4
    have hpow_pos : 1 ≤ (L + 1) ^ 4 := Nat.one_le_pow 4 (L + 1) (by omega)
    have hq_le : (weightedGFQuery G w B).countQueries oracle ≤ 10 * (L + 1) ^ 4 := by
      omega
    have htime_le : (weightedGFTime oracle G w B).time ≤ 10 * (L + 1) ^ 5 := by
      rw [htime_eq]
      calc
        (Fintype.card V + Fintype.card E + 1) * (weightedGFQuery G w B).countQueries oracle ≤
            (L + 1) * (10 * (L + 1) ^ 4) := Nat.mul_le_mul hVE_le hq_le
        _ = 10 * (L + 1) ^ 5 := by ring
    obtain ⟨F_wit, hF_wit_d⟩ := (mem_degreeSeqSet_iff G xstar).mp hxstarJ
    have hF_wit_sing : degreeVec G F_wit ∈
        ParityInterval.prodSet (fun v ↦ ParityInterval.singleton (xstar v)) :=
      (ParityInterval.mem_prodSet_iff _ _).mpr fun v ↦
        (ParityInterval.mem_singleton_iff _ _).mpr (congrFun hF_wit_d v)
    have hout_ne_none : out ≠ none := by
      intro hnone
      rw [hout_eq] at hnone
      exact (horacle.2 _).2 hnone F_wit hF_wit_sing
    refine ⟨⟨fun h ↦ absurd h hout_ne_none, fun hall ↦ absurd hF₀B (hall F₀)⟩, ?_, hq_le,
      htime_ret, htime_le⟩
    intro Fstar hFstar
    rw [hout_eq] at hFstar
    obtain ⟨hFs_sing, hFs_max⟩ := (horacle.2 _).1 Fstar hFstar
    have hFs_deg : degreeVec G Fstar = xstar := funext fun v ↦
      (ParityInterval.mem_singleton_iff _ _).mp ((ParityInterval.mem_prodSet_iff _ _).mp hFs_sing v)
    refine ⟨hFs_deg ▸ hxstarB, fun F hFB ↦ ?_⟩
    obtain ⟨F_opt, hF_opt_d, hF_opt_w⟩ := exists_edgeSet_eq_maxDegreeWeight G w hxstarJ
    have hF_opt_sing : degreeVec G F_opt ∈
        ParityInterval.prodSet (fun v ↦ ParityInterval.singleton (xstar v)) :=
      (ParityInterval.mem_prodSet_iff _ _).mpr fun v ↦
        (ParityInterval.mem_singleton_iff _ _).mpr (congrFun hF_opt_d v)
    have hle1 : edgeWeight w F ≤ maxDegreeWeight G w (degreeVec G F) :=
      edgeWeight_le_maxDegreeWeight G w F
    have hle2 : maxDegreeWeight G w (degreeVec G F) ≤ maxDegreeWeight G w xstar :=
      hxstarOpt _ ((mem_degreeSeqSet_iff G _).mpr ⟨F, rfl⟩) hFB
    have hle3 : maxDegreeWeight G w xstar ≤ edgeWeight w Fstar := by
      rw [← hF_opt_w]
      exact hFs_max F_opt hF_opt_sing
    omega

/-- **Unweighted Optimal General Factor Problem (`main.tex:130-142, 173-175, 277-285`)**:
Specialization of `theorem_weighted_general_factor` to unit edge weights `w ≡ 1`, maximizing
`|F|` over all `B`-factors `F ⊆ E`. -/
theorem theorem_optimal_general_factor [Fintype V] [DecidableEq V] [LinearOrder V] [Fintype E]
    (G : Combinatorics.Multigraph V E) (B : JumpBox V)
    {oracle : {ι : Type u} → WeightedGFQuery V E ι → ι}
    (horacle : IsWeightedGFOracle G (fun _ : E ↦ (1 : ℤ)) oracle) :
    let out := (weightedGFQuery G (fun _ : E ↦ (1 : ℤ)) B).eval oracle
    let L := weightedGFBitSize B (fun _ : E ↦ (1 : ℤ))
    (out = none ↔ ∀ F : Finset E, ¬ B.mem (degreeVec G F)) ∧
    (∀ Fstar : Finset E, out = some Fstar →
      B.mem (degreeVec G Fstar) ∧
      ∀ F : Finset E, B.mem (degreeVec G F) → F.card ≤ Fstar.card) ∧
    (weightedGFQuery G (fun _ : E ↦ (1 : ℤ)) B).countQueries oracle ≤ 10 * (L + 1) ^ 4 ∧
    (weightedGFTime oracle G (fun _ : E ↦ (1 : ℤ)) B).ret = out ∧
    (weightedGFTime oracle G (fun _ : E ↦ (1 : ℤ)) B).time ≤ 10 * (L + 1) ^ 5 := by
  have h := theorem_weighted_general_factor G (fun _ : E ↦ (1 : ℤ)) B horacle
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  intro Fstar hFstar
  obtain ⟨hB, hopt⟩ := h.2.1 Fstar hFstar
  refine ⟨hB, fun F hFB ↦ ?_⟩
  have hw := hopt F hFB
  simp only [edgeWeight, Finset.sum_const, nsmul_eq_mul, mul_one] at hw
  exact_mod_cast hw

end WeightedGFAlgorithm

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

universe u

/-- Generic exact finite-graph oracle enumerating `Finset E`, proving unconditionally that every
finite multigraph `(G, w)` admits a sound and complete `IsWeightedGFOracle`. -/
noncomputable def exhaustiveGFOracle {V E : Type u} [Fintype V] [DecidableEq V]
    [Fintype E] (G : Combinatorics.Multigraph V E) (w : E → ℤ) :
    {ι : Type u} → WeightedGFQuery V E ι → ι
  | _, .cornuejolsFeas B =>
    let S : Finset (Finset E) :=
      Finset.univ.filter fun F ↦ ∀ v : V, degreeVec G F v ∈ B.sets v
    if h : S.Nonempty then some h.choose else none
  | _, .weightedParityFactor B' =>
    let S : Finset (Finset E) :=
      Finset.univ.filter fun F ↦ ∀ v : V, (B' v).mem (degreeVec G F v)
    if h : S.Nonempty then
      some ((Finset.exists_max_image S (edgeWeight w) h).choose)
    else none

/-- `exhaustiveGFOracle G w` satisfies `IsWeightedGFOracle G w`. -/
theorem isWeightedGFOracle_exhaustive {V E : Type u} [Fintype V] [DecidableEq V]
    [Fintype E] (G : Combinatorics.Multigraph V E) (w : E → ℤ) :
    IsWeightedGFOracle G w (exhaustiveGFOracle G w) := by
  constructor
  · intro B
    let S : Finset (Finset E) :=
      Finset.univ.filter fun F ↦ ∀ v : V, degreeVec G F v ∈ B.sets v
    constructor
    · intro F₀ hEq
      change (if h : S.Nonempty then some h.choose else none) = some F₀ at hEq
      by_cases hne : S.Nonempty
      · rw [dite_eq_left hne] at hEq
        have hch : hne.choose = F₀ := Option.some.inj hEq
        exact (JumpBox.mem_iff B _).mpr (Finset.mem_filter.mp (hch ▸ hne.choose_spec)).2
      · rw [dite_eq_right hne] at hEq
        cases hEq
    · intro hEq F hFB
      change (if h : S.Nonempty then some h.choose else none) = none at hEq
      have hne : S.Nonempty :=
        ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (JumpBox.mem_iff B _).mp hFB⟩⟩
      rw [dite_eq_left hne] at hEq
      cases hEq
  · intro B'
    let S : Finset (Finset E) :=
      Finset.univ.filter fun F ↦ ∀ v : V, (B' v).mem (degreeVec G F v)
    constructor
    · intro F hEq
      change (if h : S.Nonempty then
        some ((Finset.exists_max_image S (edgeWeight w) h).choose) else none) = some F at hEq
      by_cases hne : S.Nonempty
      · rw [dite_eq_left hne] at hEq
        have hch := Option.some.inj hEq
        have hspec := (Finset.exists_max_image S (edgeWeight w) hne).choose_spec
        rw [hch] at hspec
        refine ⟨(ParityInterval.mem_prodSet_iff _ _).mpr (Finset.mem_filter.mp hspec.1).2, ?_⟩
        intro F' hF'
        exact hspec.2 F' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (ParityInterval.mem_prodSet_iff _ _).mp hF'⟩)
      · rw [dite_eq_right hne] at hEq
        cases hEq
    · intro hEq F hF
      change (if h : S.Nonempty then
        some ((Finset.exists_max_image S (edgeWeight w) h).choose) else none) = none at hEq
      have hne : S.Nonempty := ⟨F, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (ParityInterval.mem_prodSet_iff _ _).mp hF⟩⟩
      rw [dite_eq_left hne] at hEq
      cases hEq

/-- Concrete 4-vertex, 5-edge non-bipartite diamond graph (`K₄` minus edge `1-3`). -/
def diamondGraph : Combinatorics.Multigraph (Fin 4) (Fin 5) where
  ends
    | 0 => s(0, 1)
    | 1 => s(1, 2)
    | 2 => s(2, 0)
    | 3 => s(2, 3)
    | 4 => s(0, 3)

/-- Signed edge weights `(3, -1, 4, 2, 5)` on `diamondGraph`. -/
def diamondWeight : Fin 5 → ℤ
  | 0 => 3
  | 1 => -1
  | 2 => 4
  | 3 => 2
  | 4 => 5

private theorem noGapGtOne_pair_02 : NoGapGtOne (({0, 2} : Finset ℤ) : Set ℤ) := by
  rw [noGapGtOne_iff]
  intro p hp hgap
  rw [hasGapOfLength_iff] at hgap
  obtain ⟨α, hα, _, hhi⟩ := hgap
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hα hhi
  rcases hα with rfl | rfl <;> rcases hhi with h | h <;> omega

private theorem noGapGtOne_pair_12 : NoGapGtOne (({1, 2} : Finset ℤ) : Set ℤ) := by
  rw [noGapGtOne_iff]
  intro p hp hgap
  rw [hasGapOfLength_iff] at hgap
  obtain ⟨α, hα, _, hhi⟩ := hgap
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hα hhi
  rcases hα with rfl | rfl <;> rcases hhi with h | h <;> omega

private theorem noGapGtOne_triple_023 : NoGapGtOne (({0, 2, 3} : Finset ℤ) : Set ℤ) := by
  rw [noGapGtOne_iff]
  intro p hp hgap
  rw [hasGapOfLength_iff] at hgap
  obtain ⟨α, hα, hmid, hhi⟩ := hgap
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hα hhi
  rcases hα with rfl | rfl | rfl <;> rcases hhi with h | h | h
  all_goals try omega
  · have h2 : (0 : ℤ) + ((2 : ℕ) : ℤ) ∉ (({0, 2, 3} : Finset ℤ) : Set ℤ) :=
      hmid 2 (by omega) (by omega)
    exact h2 (by simp)

/-- Non-degenerate gap-1 degree box on `diamondGraph`:
`B(0) = {0, 2}`, `B(1) = {1, 2}`, `B(2) = {0, 2, 3}`, `B(3) = {1, 2}`. -/
def diamondBox : JumpBox (Fin 4) where
  sets
    | 0 => {0, 2}
    | 1 => {1, 2}
    | 2 => {0, 2, 3}
    | 3 => {1, 2}
  nonempty v := by fin_cases v <;> simp
  no_gap v := by
    fin_cases v
    · exact noGapGtOne_pair_02
    · exact noGapGtOne_pair_12
    · exact noGapGtOne_triple_023
    · exact noGapGtOne_pair_12

/-- **Unconditional joint-hypothesis non-vacuity witness for Theorems 5.1 and 6.1**:
On the 4-vertex non-bipartite `diamondGraph` with signed edge weights `diamondWeight` and gap-1
degree box `diamondBox`, the optimal `B`-factor achieves weight `10` (strictly improving on the
feasible `B`-factor `{0, 2, 3}` of weight `9`). -/
theorem nonvacuity_witness_diamond :
    let F₀ : Finset (Fin 5) := {0, 2, 3}
    let F₁ : Finset (Fin 5) := {1, 2, 3, 4}
    let oracle : {ι : Type} → WeightedGFQuery (Fin 4) (Fin 5) ι → ι :=
      exhaustiveGFOracle diamondGraph diamondWeight
    diamondBox.mem (degreeVec diamondGraph F₀) ∧
    diamondBox.mem (degreeVec diamondGraph F₁) ∧
    edgeWeight diamondWeight F₀ = 9 ∧
    edgeWeight diamondWeight F₁ = 10 ∧
    IsWeightedGFOracle diamondGraph diamondWeight oracle ∧
    (∃ Fstar : Finset (Fin 5),
      (weightedGFQuery diamondGraph diamondWeight diamondBox).eval oracle = some Fstar ∧
      diamondBox.mem (degreeVec diamondGraph Fstar) ∧
      edgeWeight diamondWeight Fstar = 10 ∧
      ∀ F : Finset (Fin 5), diamondBox.mem (degreeVec diamondGraph F) →
        edgeWeight diamondWeight F ≤ edgeWeight diamondWeight Fstar) := by
  let F₀ : Finset (Fin 5) := {0, 2, 3}
  let F₁ : Finset (Fin 5) := {1, 2, 3, 4}
  let oracle : {ι : Type} → WeightedGFQuery (Fin 4) (Fin 5) ι → ι :=
    exhaustiveGFOracle diamondGraph diamondWeight
  have hF₀B : diamondBox.mem (degreeVec diamondGraph F₀) := by
    rw [JumpBox.mem_iff]
    intro v
    simp only [degreeVec_apply, diamondGraph, diamondBox, F₀]
    fin_cases v <;> decide
  have hF₁B : diamondBox.mem (degreeVec diamondGraph F₁) := by
    rw [JumpBox.mem_iff]
    intro v
    simp only [degreeVec_apply, diamondGraph, diamondBox, F₁]
    fin_cases v <;> decide
  have hw₀ : edgeWeight diamondWeight F₀ = 9 := by
    simp only [edgeWeight, diamondWeight, F₀]; decide
  have hw₁ : edgeWeight diamondWeight F₁ = 10 := by
    simp only [edgeWeight, diamondWeight, F₁]; decide
  have horacle : IsWeightedGFOracle diamondGraph diamondWeight oracle :=
    isWeightedGFOracle_exhaustive diamondGraph diamondWeight
  have hthm := theorem_weighted_general_factor diamondGraph diamondWeight diamondBox horacle
  have hne_none : (weightedGFQuery diamondGraph diamondWeight diamondBox).eval oracle ≠ none := by
    intro hnone
    exact (hthm.1.mp hnone) F₁ hF₁B
  obtain ⟨Fstar, hFstar⟩ := Option.ne_none_iff_exists'.mp hne_none
  obtain ⟨hFsB, hFsOpt⟩ := hthm.2.1 Fstar hFstar
  have hFs_le10 : edgeWeight diamondWeight Fstar ≤ 10 := by
    have hall : ∀ F : Finset (Fin 5),
        (∀ v : Fin 4,
          (∑ e ∈ F, if diamondGraph.ends e = s(v, v) then (2 : ℤ)
            else if v ∈ diamondGraph.ends e then 1 else 0) ∈ diamondBox.sets v) →
        (∑ e ∈ F, diamondWeight e) ≤ 10 := by decide
    have hmem' : ∀ v : Fin 4,
        (∑ e ∈ Fstar, if diamondGraph.ends e = s(v, v) then (2 : ℤ)
          else if v ∈ diamondGraph.ends e then 1 else 0) ∈ diamondBox.sets v := by
      intro v
      have hv := (JumpBox.mem_iff diamondBox _).mp hFsB v
      rwa [degreeVec_apply] at hv
    exact hall Fstar hmem'
  have hFs_ge10 : 10 ≤ edgeWeight diamondWeight Fstar := hw₁ ▸ hFsOpt F₁ hF₁B
  exact ⟨hF₀B, hF₁B, hw₀, hw₁, horacle, ⟨Fstar, hFstar, hFsB, by omega, hFsOpt⟩⟩

/-- Linear objective `(2, -1, 3, 1)` on `diamondGraph`. -/
def diamondLinearObj : Fin 4 → ℤ
  | 0 => 2
  | 1 => -1
  | 2 => 3
  | 3 => 1

/-- Linear parity-interval box oracle on `diamondGraph` for `diamondLinearObj`. -/
noncomputable def diamondLinOracle : {ι : Type} → LinearBoxQuery (Fin 4) ι → ι
  | _, .maxOnBox B' =>
    (exhaustiveGFOracle diamondGraph
      (fun e ↦ dotInt diamondLinearObj (degreeVec diamondGraph {e}))
      (WeightedGFQuery.weightedParityFactor B')).map (degreeVec diamondGraph)

/-- **Unconditional joint-hypothesis non-vacuity witness for Theorem 1.4 (`thm:main`)**:
On `degreeSeqSet diamondGraph`, `diamondBox`, and linear objective `diamondLinearObj`, the
feasible initial vector `d_{F₀}` jointly satisfies `(C1)`–`(C3)` and `alg1Query` produces an
optimal solution maximizing `cᵀ x` over `J ∩ B`. -/
theorem nonvacuity_witness_linear_diamond :
    let J := degreeSeqSet diamondGraph
    let c := diamondLinearObj
    let x₀ := degreeVec diamondGraph ({0, 2, 3} : Finset (Fin 5))
    let xOut := (alg1Query diamondBox c x₀).eval diamondLinOracle
    (x₀ ∈ J ∧ diamondBox.mem x₀) ∧
    IsSBOJumpSystem J ∧
    IsLinearBoxOracle J c diamondLinOracle ∧
    xOut ∈ J ∧ diamondBox.mem xOut ∧
    ∀ z ∈ J, diamondBox.mem z → dotInt c z ≤ dotInt c xOut := by
  let J := degreeSeqSet diamondGraph
  let c := diamondLinearObj
  let w_lin : Fin 5 → ℤ := fun e ↦ dotInt c (degreeVec diamondGraph {e})
  let x₀ := degreeVec diamondGraph ({0, 2, 3} : Finset (Fin 5))
  have hw_eq : ∀ F : Finset (Fin 5), edgeWeight w_lin F = dotInt c (degreeVec diamondGraph F) := by
    intro F
    rw [edgeWeight, dotInt_eq_sum]
    simp only [w_lin, dotInt_eq_sum, degreeVec_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ by simp
  have hC1 : x₀ ∈ J ∧ diamondBox.mem x₀ := by
    refine ⟨(mem_degreeSeqSet_iff diamondGraph x₀).mpr ⟨{0, 2, 3}, rfl⟩, ?_⟩
    rw [JumpBox.mem_iff]
    intro v
    simp only [x₀, degreeVec_apply, diamondGraph, diamondBox]
    fin_cases v <;> decide
  have hC2 : IsSBOJumpSystem J := isSBOJumpSystem_degreeSeqSet diamondGraph
  have hC3 : IsLinearBoxOracle J c diamondLinOracle := by
    rw [isLinearBoxOracle_iff]
    have hex := isWeightedGFOracle_exhaustive diamondGraph w_lin
    intro B'
    constructor
    · intro x h
      simp only [diamondLinOracle, Option.map_eq_some_iff] at h
      rcases h with ⟨F, hF, rfl⟩
      obtain ⟨hF_mem, hF_max⟩ := (hex.2 B').1 F hF
      refine ⟨(mem_degreeSeqSet_iff diamondGraph _).mpr ⟨F, rfl⟩, hF_mem, ?_⟩
      intro y hy hyB'
      obtain ⟨Fy, rfl⟩ := (mem_degreeSeqSet_iff diamondGraph y).mp hy
      rw [← hw_eq Fy, ← hw_eq F]
      exact hF_max Fy hyB'
    · intro h y hy hyB'
      simp only [diamondLinOracle, Option.map_eq_none_iff] at h
      obtain ⟨Fy, rfl⟩ := (mem_degreeSeqSet_iff diamondGraph y).mp hy
      exact (hex.2 B').2 h Fy hyB'
  have hthm := theorem_jump_system_intersection diamondBox c hC1 hC2 hC3
  exact ⟨hC1, hC2, hC3, hthm.1, hthm.2.1, hthm.2.2.1⟩

/-- Uniform matroid `U_{2, 4}` on `Fin 4` (rank `2`, 6 bases), providing a non-degenerate
strongly base orderable matroid witness for Examples 1.1 and 1.2. -/
def unif24 : Matroid (Fin 4) :=
  Matroid.ofExistsFiniteIsBase Set.univ
    (fun B ↦ ∃ t : Finset (Fin 4), (t : Set (Fin 4)) = B ∧ t.card = 2)
    ⟨({0, 1} : Finset (Fin 4)), ⟨{0, 1}, rfl, by decide⟩, Set.toFinite _⟩
    (by
      rintro B₁ B₂ ⟨t₁, rfl, hc₁⟩ ⟨t₂, rfl, hc₂⟩ e ⟨he₁, he₂⟩
      have he₁' : e ∈ t₁ := he₁
      have he₂' : e ∉ t₂ := he₂
      have hne : (t₂ \ t₁).Nonempty := by
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h0
        have heq : t₂ = t₁ := Finset.eq_of_subset_of_card_le h0 (by omega)
        exact he₂' (heq ▸ he₁')
      obtain ⟨y, hy⟩ := hne
      have hy2 : y ∈ t₂ := (Finset.mem_sdiff.mp hy).1
      have hy1 : y ∉ t₁ := (Finset.mem_sdiff.mp hy).2
      have hye : y ∉ t₁.erase e := fun h ↦ hy1 (Finset.mem_of_mem_erase h)
      refine ⟨y, ⟨hy2, hy1⟩, insert y (t₁.erase e), ?_, ?_⟩
      · ext z
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase,
          Set.mem_sdiff, Set.mem_singleton_iff]
        tauto
      · rw [Finset.card_insert_of_notMem hye, Finset.card_erase_of_mem he₁', hc₁])
    (fun _ _ ↦ Set.subset_univ _)

/-- **Unconditional non-degenerate witness for Examples 1.1 & 1.2**: `U_{2, 4}` is strongly base
orderable, so both its base indicators (Example 1.1) and its 2-block partition counts
`π(i) = i / 2` (Example 1.2) satisfy `(SBO-JUMP)`. -/
theorem nonvacuity_witness_unif24 :
    IsStronglyBaseOrderable unif24 ∧
    IsSBOJumpSystem (baseIndicatorSet unif24) ∧
    IsSBOJumpSystem
      (partitionBaseSet unif24 (fun i : Fin 4 ↦ (⟨i.val / 2, by omega⟩ : Fin 2))) := by
  classical
  have hSBO : IsStronglyBaseOrderable unif24 := by
    rw [isStronglyBaseOrderable_iff]
    rintro B₁ B₂ ⟨t₁, rfl, hc₁⟩ ⟨t₂, rfl, hc₂⟩
    have hcard_eq : Fintype.card ↑((t₁ : Set (Fin 4)) \ (t₂ : Set (Fin 4))) =
        Fintype.card ↑((t₂ : Set (Fin 4)) \ (t₁ : Set (Fin 4))) := by
      have hc1' : Fintype.card ↑((t₁ : Set (Fin 4)) \ (t₂ : Set (Fin 4))) = (t₁ \ t₂).card := by
        rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := (· ∈ t₁ \ t₂)) fun _ ↦ by simp),
          Fintype.card_coe]
      have hc2' : Fintype.card ↑((t₂ : Set (Fin 4)) \ (t₁ : Set (Fin 4))) = (t₂ \ t₁).card := by
        rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := (· ∈ t₂ \ t₁)) fun _ ↦ by simp),
          Fintype.card_coe]
      rw [hc1', hc2']
      have ha := Finset.card_sdiff_add_card_inter t₁ t₂
      have hb := Finset.card_sdiff_add_card_inter t₂ t₁
      rw [Finset.inter_comm] at hb
      omega
    let f : ↑((t₁ : Set (Fin 4)) \ (t₂ : Set (Fin 4))) ≃
        ↑((t₂ : Set (Fin 4)) \ (t₁ : Set (Fin 4))) := Fintype.equivOfCardEq hcard_eq
    refine ⟨f, fun X ↦ ?_⟩
    let Xf : Finset (Fin 4) := (Set.toFinite (Subtype.val '' X)).toFinset
    let Yf : Finset (Fin 4) := (Set.toFinite (Subtype.val '' (f '' X))).toFinset
    have hXf_sub : Xf ⊆ t₁ := fun a ha ↦ by
      rcases (Set.Finite.mem_toFinset _).mp ha with ⟨u, _, rfl⟩; exact u.2.1
    have hYf_disj : Disjoint (t₁ \ Xf) Yf := Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
      have ha_t1 : a ∈ t₁ := (Finset.mem_sdiff.mp ha1).1
      rcases (Set.Finite.mem_toFinset _).mp ha2 with ⟨v, _, rfl⟩
      exact v.2.2 ha_t1
    have hcard_XY : Xf.card = Yf.card := by
      refine Finset.card_bij (fun a ha ↦ (f ⟨a, by
        rcases (Set.Finite.mem_toFinset _).mp ha with ⟨u, _, rfl⟩; exact u.2⟩).1) ?_ ?_ ?_
      · intro a ha
        rcases (Set.Finite.mem_toFinset _).mp ha with ⟨u, huX, rfl⟩
        exact (Set.Finite.mem_toFinset _).mpr ⟨f u, ⟨u, huX, rfl⟩, rfl⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        exact congrArg Subtype.val (f.injective (Subtype.ext heq))
      · intro b hb
        rcases (Set.Finite.mem_toFinset _).mp hb with ⟨v, ⟨u, huX, rfl⟩, rfl⟩
        exact ⟨u.1, (Set.Finite.mem_toFinset _).mpr ⟨u, huX, rfl⟩, rfl⟩
    refine ⟨(t₁ \ Xf) ∪ Yf, ?_, ?_⟩
    · ext a
      simp only [Finset.coe_union, Finset.coe_sdiff, Set.mem_union, Set.mem_sdiff, Finset.mem_coe,
        Xf, Yf, Set.Finite.mem_toFinset]
    · rw [Finset.card_union_of_disjoint hYf_disj]
      have hs := Finset.card_sdiff_add_card_eq_card hXf_sub
      omega
  exact ⟨hSBO,
    (isSBOJumpSystem_baseIndicatorSet_iff unif24).mpr hSBO,
    isSBOJumpSystem_partitionBaseSet hSBO _⟩

end NonVacuityWitnesses

end Papers.arxiv_2209_00779
