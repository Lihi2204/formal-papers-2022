module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Gallo, Caio Pena, "Critical
   Parameter of the Frog Model on Homogeneous Trees with Geometric Lifetime", arXiv:2206.13695,
   https://arxiv.org/abs/2206.13695, DOI: https://doi.org/10.1007/s10955-022-03049-4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ContactProcessPhaseTransition.TreeGeometry
public import Papers.arxiv_2206_13695.Model
public import Papers.arxiv_2206_13695.RootBounds

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Independence.InfinitePi

/-!
# Tree Ray Geometry, Automorphism Invariance, and Single-Frog Hitting Probabilities

Formalization of the tree cut-vertex geometry, automorphism invariance of `frogMeasure`, and the
exact geometric single-frog hitting probability $\mathbb{P}_p(v \to v') = r(p, d)^{d(v, v')}$
(`\eqref{eq:geo_oriented}` and `\eqref{eq:r_e_p}`) from Subsection 3.2 of Sandro Gallo and
Caio Pena, *Critical Parameter of the Frog Model on Homogeneous Trees with Geometric Lifetime*
(`arXiv:2206.13695`).

## Main declarations

- `Papers.arxiv_2206_13695.rayVertex`: canonical depth-$n$ ray vertex $x_n$ along branch `0` of
  `RegularTreeBranch d`.
- `Papers.arxiv_2206_13695.treeDist_rayVertex_of_le`,
  `Papers.arxiv_2206_13695.isTreeAncestor_rayVertex_iff`,
  `Papers.arxiv_2206_13695.strictTreeAncestor_rayVertex_iff`: metric and ancestor
  characterizations along the canonical ray.
- `Papers.arxiv_2206_13695.autSampleMap`,
  `Papers.arxiv_2206_13695.measurePreserving_autSampleMap`: measure-preserving action of tree
  automorphisms `regularTreeBranchGraph d ≃g regularTreeBranchGraph d` on `frogMeasure d p`.
- `Papers.arxiv_2206_13695.measureReal_directVisits_eq_paramR_pow`: exact single-frog hitting
  probability $\mathbb{P}_p(v \to v') = r(p, d)^{d(v, v')}$ on $\mathbb{T}_d$ ($d \ge 2$).

## Source correspondence

`arxiv.tex`:
- Subsection 3.2 (`\eqref{eq:geo_oriented}` and `\eqref{eq:r_e_p}`):
  `Papers.arxiv_2206_13695.rayVertex`,
  `Papers.arxiv_2206_13695.measureReal_directVisits_eq_paramR_pow`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_13695

private instance instMeasurableSpaceRegularTreeBranch (d : ℕ) :
    MeasurableSpace (RegularTreeBranch d) := ⊤

private instance instDiscreteMeasurableSpaceRegularTreeBranch (d : ℕ) :
    DiscreteMeasurableSpace (RegularTreeBranch d) := ⟨fun _ ↦ trivial⟩

/-! ### 1. Ray vertices, ancestor structure, and cut-vertex separation -/

section RayAndCutVertices

/-- Canonical depth-$n$ ray vertex $x_n$ along branch `0` of `RegularTreeBranch d`. -/
def rayVertex (d : ℕ) : ℕ → RegularTreeBranch d
  | 0 => .base
  | n + 1 => if h : 0 < d then .branch 0 (List.replicate n ⟨0, h⟩) else .branch 0 []

/-- At $n = 0$, `rayVertex d 0 = .base`. -/
@[simp, grind =]
theorem rayVertex_zero (d : ℕ) : rayVertex d 0 = .base := rfl

/-- For $0 < d$, `rayVertex d n` agrees with `SimpleGraph.treeRayVertex`. -/
theorem rayVertex_eq_treeRayVertex {d : ℕ} (hd : 0 < d) (n : ℕ) :
    rayVertex d n = treeRayVertex hd n := by
  cases n <;> simp [rayVertex, hd]

/-- For $0 < d$, `rayVertex d (n + 1) = .branch 0 (List.replicate n ⟨0, hd⟩)`. -/
@[simp, grind =]
theorem rayVertex_succ {d : ℕ} (hd : 0 < d) (n : ℕ) :
    rayVertex d (n + 1) = .branch 0 (List.replicate n ⟨0, hd⟩) := by
  simp [rayVertex, hd]

/-- For $0 < d$, the depth of `rayVertex d n` is $n$. -/
@[simp, grind =]
theorem depth_rayVertex {d : ℕ} (hd : 0 < d) (n : ℕ) : (rayVertex d n).depth = n := by
  rw [rayVertex_eq_treeRayVertex hd, depth_treeRayVertex]

/-- Graph distance between `rayVertex d m` and `rayVertex d n` for $m \le n$ and $0 < d$. -/
theorem treeDist_rayVertex_of_le {d : ℕ} (hd : 0 < d) {m n : ℕ} (hmn : m ≤ n) :
    treeDist d (rayVertex d m) (rayVertex d n) = n - m := by
  induction n, hmn using Nat.le_induction with
  | base => simp [treeDist_def]
  | succ n _ ih =>
    have hadj : (regularTreeBranchGraph d).Adj (rayVertex d n) (rayVertex d (n + 1)) := by
      rw [rayVertex_eq_treeRayVertex hd, rayVertex_eq_treeRayVertex hd]
      cases n <;> simp [List.replicate_succ]
    have hconn : (regularTreeBranchGraph d).Connected := connected_regularTreeGraph (d + 1)
    have hle1 : treeDist d (rayVertex d m) (rayVertex d (n + 1)) ≤ (n + 1) - m := by
      calc treeDist d (rayVertex d m) (rayVertex d (n + 1))
          ≤ treeDist d (rayVertex d m) (rayVertex d n) +
              treeDist d (rayVertex d n) (rayVertex d (n + 1)) := hconn.dist_triangle
        _ = (n - m) + 1 := by
            rw [ih, treeDist_def, (regularTreeBranchGraph d).dist_eq_one_iff_adj.mpr hadj]
        _ = (n + 1) - m := by omega
    have htri := hconn.dist_triangle (u := .base) (v := rayVertex d m) (w := rayVertex d (n + 1))
    simp only [dist_base_regularTreeBranchGraph_eq_depth, depth_rayVertex hd,
      treeDist_def] at htri hle1 ⊢
    omega

/-- Along the canonical ray ($0 < d$), `IsTreeAncestor (rayVertex d m) (rayVertex d n) ↔ m ≤ n`. -/
theorem isTreeAncestor_rayVertex_iff {d : ℕ} (hd : 0 < d) {m n : ℕ} :
    IsTreeAncestor (rayVertex d m) (rayVertex d n) ↔ m ≤ n := by
  refine ⟨fun h ↦ by simpa [depth_rayVertex hd] using depth_le_of_isTreeAncestor h, fun hmn ↦ ?_⟩
  cases m with
  | zero => exact isTreeAncestor_base_left _
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [rayVertex, hd, ↓reduceDIte, isTreeAncestor_branch_iff, true_and]
      have hrep : List.replicate n (⟨0, hd⟩ : Fin d) =
          List.replicate (n - m) ⟨0, hd⟩ ++ List.replicate m ⟨0, hd⟩ := by
        rw [← List.replicate_add]; congr 1; omega
      rw [hrep]; exact List.suffix_append _ _

/-- Along the canonical ray ($0 < d$),
`StrictTreeAncestor (rayVertex d m) (rayVertex d n) ↔ m < n`. -/
theorem strictTreeAncestor_rayVertex_iff {d : ℕ} (hd : 0 < d) {m n : ℕ} :
    StrictTreeAncestor (rayVertex d m) (rayVertex d n) ↔ m < n := by
  refine ⟨fun h ↦ by simpa [depth_rayVertex hd] using depth_lt_of_strictTreeAncestor h,
    fun hmn ↦ ⟨(isTreeAncestor_rayVertex_iff hd).mpr hmn.le, fun heq ↦ ?_⟩⟩
  have hdep := congrArg RegularTreeBranch.depth heq; simp [depth_rayVertex hd] at hdep; omega

/-- Every ancestor of `rayVertex d n` ($0 < d$) lies on the canonical ray at its own depth. -/
theorem eq_rayVertex_of_isTreeAncestor_rayVertex {d : ℕ} (hd : 0 < d)
    {v : RegularTreeBranch d} {n : ℕ} (hanc : IsTreeAncestor v (rayVertex d n)) :
    v = rayVertex d v.depth := by
  cases v with
  | base => rfl
  | branch j l =>
    cases n with
    | zero => exact False.elim hanc
    | succ n =>
      simp only [rayVertex, hd, ↓reduceDIte, isTreeAncestor_branch_iff] at hanc
      rcases hanc with ⟨rfl, t, ht⟩; have htake := congrArg (List.drop t.length) ht
      simp only [List.drop_left, List.drop_replicate] at htake; simp [rayVertex, hd, htake]

/-- Two ancestors `u, v` of a common vertex `w` with `u.depth ≤ v.depth` satisfy
`IsTreeAncestor u v`. -/
theorem isTreeAncestor_of_isTreeAncestor_of_depth_le {d : ℕ}
    {u v w : RegularTreeBranch d} (huw : IsTreeAncestor u w) (hvw : IsTreeAncestor v w)
    (hdep : u.depth ≤ v.depth) : IsTreeAncestor u v := by
  cases u with
  | base => trivial
  | branch j₁ l₁ =>
    cases v with
    | base => simp at hdep
    | branch j₂ l₂ =>
      cases w with
      | base => exact False.elim huw
      | branch j₃ l₃ =>
        rcases huw with ⟨hj13, hsuf13⟩; rcases hvw with ⟨hj23, hsuf23⟩
        refine ⟨hj13.trans hj23.symm, ?_⟩
        rcases List.suffix_or_suffix_of_suffix hsuf13 hsuf23 with h12 | h21
        · exact h12
        · have hle21 := h21.length_le; simp only [RegularTreeBranch.depth_branch] at hdep
          exact (h21.eq_of_length (by omega)).symm ▸ List.suffix_refl l₁

/-- If `w.parent = some wPar`, then `IsTreeAncestor wPar w` and `w.depth = wPar.depth + 1`. -/
theorem parent_imp_isTreeAncestor_and_depth {d : ℕ} {w wPar : RegularTreeBranch d}
    (hw : w.parent = some wPar) : IsTreeAncestor wPar w ∧ w.depth = wPar.depth + 1 := by
  cases w with
  | base => simp at hw
  | branch j l =>
    cases l with
    | nil => cases hw; exact ⟨isTreeAncestor_base_left _, rfl⟩
    | cons c l' => cases hw; exact ⟨⟨rfl, List.suffix_cons c l'⟩, rfl⟩

private lemma parent_edge_of_isTreeAncestor_of_not_of_adj {d : ℕ}
    {x a b : RegularTreeBranch d} (hxa : IsTreeAncestor x a) (hnxb : ¬ IsTreeAncestor x b)
    (hadj : (regularTreeBranchGraph d).Adj a b) : a = x := by
  rcases regularTreeBranchGraph_adj.mp hadj with hbpar | hapar
  · exact False.elim (hnxb (isTreeAncestor_trans hxa (parent_imp_isTreeAncestor_and_depth hbpar).1))
  · by_cases hax : a = x
    · exact hax
    · exfalso; obtain ⟨hba, hdep⟩ := parent_imp_isTreeAncestor_and_depth hapar
      have hlt : x.depth < a.depth := depth_lt_of_strictTreeAncestor ⟨hxa, Ne.symm hax⟩
      exact hnxb (isTreeAncestor_of_isTreeAncestor_of_depth_le hxa hba (by omega))

/-- Cut-vertex separation for nearest-neighbor walks on $\mathbb{T}_d$: if `x` separates `u` from
`frogWalkPos d ω u k`, then the walk visits `x` at some time `m ≤ k`. -/
theorem exists_le_frogWalkPos_eq_of_sep {d : ℕ} (ω : FrogSample d)
    {u x : RegularTreeBranch d} {k : ℕ}
    (hsep : IsTreeAncestor x u ↔ ¬ IsTreeAncestor x (frogWalkPos d ω u k)) :
    ∃ m ≤ k, frogWalkPos d ω u m = x := by
  induction k with
  | zero => simp only [frogWalkPos_zero] at hsep; exact False.elim (by tauto)
  | succ k ih =>
    by_cases hmid : IsTreeAncestor x u ↔ ¬ IsTreeAncestor x (frogWalkPos d ω u k)
    · obtain ⟨m, hm, hpos⟩ := ih hmid; exact ⟨m, hm.trans (Nat.le_succ k), hpos⟩
    · have hsame : IsTreeAncestor x u ↔ IsTreeAncestor x (frogWalkPos d ω u k) := by tauto
      have hadj := stepNeighbor_adj d (frogWalkPos d ω u k) (ω u k).2
      by_cases hxk : IsTreeAncestor x (frogWalkPos d ω u k)
      · exact ⟨k, Nat.le_succ k,
          parent_edge_of_isTreeAncestor_of_not_of_adj hxk (hsame.mpr hxk |> hsep.mp) hadj⟩
      · have hyes : IsTreeAncestor x (frogWalkPos d ω u (k + 1)) := by
          by_contra hnot; exact hxk (hsame.mp (hsep.mpr hnot))
        exact ⟨k + 1, le_rfl, parent_edge_of_isTreeAncestor_of_not_of_adj hyes hxk hadj.symm⟩

/-- Along an ancestor relation `IsTreeAncestor u v`, graph distance equals `v.depth - u.depth`. -/
theorem dist_eq_depth_sub_of_isTreeAncestor {d : ℕ} {u v : RegularTreeBranch d}
    (huv : IsTreeAncestor u v) : (regularTreeBranchGraph d).dist u v = v.depth - u.depth := by
  have hconn : (regularTreeBranchGraph d).Connected := connected_regularTreeGraph (d + 1)
  have hle : (regularTreeBranchGraph d).dist u v ≤ v.depth - u.depth := by
    cases u with
    | base => rw [dist_base_regularTreeBranchGraph_eq_depth]; simp
    | branch j₁ l₁ =>
      cases v with
      | base => exact False.elim huv
      | branch j₂ l₂ =>
        rcases huv with ⟨rfl, p, rfl⟩
        induction p with
        | nil => simp
        | cons c t ih =>
          have hadj : (regularTreeBranchGraph d).Adj (.branch j₁ (t ++ l₁))
              (.branch j₁ (c :: (t ++ l₁))) := regularTreeBranchGraph_adj.mpr (Or.inl rfl)
          calc (regularTreeBranchGraph d).dist (.branch j₁ l₁) (.branch j₁ (c :: (t ++ l₁)))
              ≤ (regularTreeBranchGraph d).dist (.branch j₁ l₁) (.branch j₁ (t ++ l₁)) +
                  (regularTreeBranchGraph d).dist (.branch j₁ (t ++ l₁))
                    (.branch j₁ (c :: (t ++ l₁))) := hconn.dist_triangle
            _ ≤ ((RegularTreeBranch.branch j₁ (t ++ l₁)).depth -
                  (RegularTreeBranch.branch j₁ l₁).depth) + 1 :=
                Nat.add_le_add ih ((regularTreeBranchGraph d).dist_eq_one_iff_adj.mpr hadj).le
            _ = (RegularTreeBranch.branch j₁ (c :: (t ++ l₁))).depth -
                  (RegularTreeBranch.branch j₁ l₁).depth := by simp; omega
  have htri := hconn.dist_triangle (u := .base) (v := u) (w := v)
  simp only [dist_base_regularTreeBranchGraph_eq_depth] at htri; omega

private lemma isTreeAncestor_of_depth_add_dist {d : ℕ} {a b : RegularTreeBranch d}
    (hdist : a.depth + (regularTreeBranchGraph d).dist a b = b.depth) : IsTreeAncestor a b := by
  have hconn : (regularTreeBranchGraph d).Connected := connected_regularTreeGraph (d + 1)
  obtain ⟨p, hp⟩ : ∃ p : (regularTreeBranchGraph d).Walk a b,
      p.length = (regularTreeBranchGraph d).dist a b :=
    (hconn a b).exists_walk_length_eq_dist
  have hwalk : ∀ {x y : RegularTreeBranch d} (r : (regularTreeBranchGraph d).Walk x y),
      x.depth + r.length = y.depth → IsTreeAncestor x y := by
    intro x y r
    induction r with
    | nil => intro _; exact isTreeAncestor_refl _
    | @cons x z y hxz r' ihr =>
      intro hlen
      have := (regularTreeBranchGraph d).dist_le r'
      have htri := hconn.dist_triangle (u := .base) (v := z) (w := y)
      simp only [dist_base_regularTreeBranchGraph_eq_depth] at htri
      rcases regularTreeBranchGraph_adj.mp hxz with hz_par | hx_par
      · obtain ⟨hanc_xz, hdep_z⟩ := parent_imp_isTreeAncestor_and_depth hz_par
        simp only [SimpleGraph.Walk.length_cons] at hlen
        exact isTreeAncestor_trans hanc_xz (ihr (by omega))
      · have hdep_x := (parent_imp_isTreeAncestor_and_depth hx_par).2
        simp only [SimpleGraph.Walk.length_cons] at hlen; omega
  exact hwalk p (by omega)

/-- Any vertex `y` lying on a geodesic between `u` and a descendant `v` satisfies
`IsTreeAncestor u y ∧ IsTreeAncestor y v`. -/
theorem isTreeAncestor_of_dist_add_eq {d : ℕ} {u y v : RegularTreeBranch d}
    (huv : IsTreeAncestor u v)
    (hdist : (regularTreeBranchGraph d).dist u y + (regularTreeBranchGraph d).dist y v =
      (regularTreeBranchGraph d).dist u v) : IsTreeAncestor u y ∧ IsTreeAncestor y v := by
  have hconn : (regularTreeBranchGraph d).Connected := connected_regularTreeGraph (d + 1)
  have ht1 := hconn.dist_triangle (u := .base) (v := u) (w := y)
  have ht2 := hconn.dist_triangle (u := .base) (v := y) (w := v)
  simp only [dist_base_regularTreeBranchGraph_eq_depth] at ht1 ht2
  rw [dist_eq_depth_sub_of_isTreeAncestor huv] at hdist
  have hdep_uv := depth_le_of_isTreeAncestor huv
  exact ⟨isTreeAncestor_of_depth_add_dist (by omega), isTreeAncestor_of_depth_add_dist (by omega)⟩

/-- Metric characterization of descendants of `w` relative to its parent `wPar`. -/
theorem isTreeAncestor_iff_dist_parent {d : ℕ} {w wPar : RegularTreeBranch d}
    (hw : w.parent = some wPar) (x : RegularTreeBranch d) :
    IsTreeAncestor w x ↔
      (regularTreeBranchGraph d).dist wPar x = (regularTreeBranchGraph d).dist w x + 1 := by
  obtain ⟨hanc_pw, hdep_w⟩ := parent_imp_isTreeAncestor_and_depth hw
  refine ⟨fun hx ↦ ?_, fun hdist ↦ ?_⟩
  · have hdep_le := depth_le_of_isTreeAncestor hx
    rw [dist_eq_depth_sub_of_isTreeAncestor (isTreeAncestor_trans hanc_pw hx),
      dist_eq_depth_sub_of_isTreeAncestor hx]; omega
  · by_contra hnx; have hw_ne : w ≠ x := fun h ↦ hnx (h ▸ isTreeAncestor_refl w)
    obtain ⟨p, hp⟩ : ∃ p : (regularTreeBranchGraph d).Walk w x,
        p.length = (regularTreeBranchGraph d).dist w x :=
      (connected_regularTreeGraph (d + 1) w x).exists_walk_length_eq_dist
    revert hnx hw_ne
    cases p with
    | nil => intro _ h; exact h rfl
    | @cons _ y _ hwy q =>
      intro hnx _
      rw [regularTreeBranchGraph_adj] at hwy
      rcases hwy with hy_par | hw_par
      · clear hdist
        have hvisit : ∀ {a z : RegularTreeBranch d} (r : (regularTreeBranchGraph d).Walk a z),
            IsTreeAncestor w a → ¬ IsTreeAncestor w z →
            ∃ r' : (regularTreeBranchGraph d).Walk w z, r'.length ≤ r.length := by
          intro a z r
          induction r with
          | nil => intro ha hnz; exact False.elim (hnz ha)
          | @cons b c _ hbc r' ihr =>
            intro ha hnd
            by_cases hwc : IsTreeAncestor w c
            · obtain ⟨r'', hr''⟩ := ihr hwc hnd; exact ⟨r'', hr''.trans (Nat.le_succ _)⟩
            · have hbw : b = w := parent_edge_of_isTreeAncestor_of_not_of_adj ha hwc hbc
              subst hbw; exact ⟨SimpleGraph.Walk.cons hbc r', le_rfl⟩
        obtain ⟨q', hq'⟩ := hvisit q (parent_imp_isTreeAncestor_and_depth hy_par).1 hnx
        have hle := ((regularTreeBranchGraph d).dist_le q').trans hq'
        simp only [SimpleGraph.Walk.length_cons] at hp; omega
      · have hy_eq : y = wPar := Option.some.inj (hw_par.symm.trans hw)
        subst hy_eq; have hle := (regularTreeBranchGraph d).dist_le q
        simp only [SimpleGraph.Walk.length_cons] at hp; omega

/-- Among two descendants `a, b` of `u`, `IsTreeAncestor a b` holds iff `a` lies on the geodesic
from `u` to `b`. -/
theorem isTreeAncestor_of_isTreeAncestor_iff_dist_add {d : ℕ}
    {u a b : RegularTreeBranch d} (hua : IsTreeAncestor u a) (hub : IsTreeAncestor u b) :
    IsTreeAncestor a b ↔
      (regularTreeBranchGraph d).dist u a + (regularTreeBranchGraph d).dist a b =
        (regularTreeBranchGraph d).dist u b := by
  have h1 := depth_le_of_isTreeAncestor hua; have h2 := depth_le_of_isTreeAncestor hub
  refine ⟨fun hab ↦ ?_, fun hdist ↦ ?_⟩
  · have h3 := depth_le_of_isTreeAncestor hab
    rw [dist_eq_depth_sub_of_isTreeAncestor hua, dist_eq_depth_sub_of_isTreeAncestor hab,
      dist_eq_depth_sub_of_isTreeAncestor hub]; omega
  · rw [dist_eq_depth_sub_of_isTreeAncestor hua, dist_eq_depth_sub_of_isTreeAncestor hub] at hdist
    exact isTreeAncestor_of_depth_add_dist (by omega)

end RayAndCutVertices

/-! ### 2. Automorphism invariance and single-frog hitting (`\eqref{eq:geo_oriented}`) -/

section SingleFrogHitting

private abbrev SeqMeasure (d : ℕ) (p : ℝ) : Measure (ℕ → StepOutcome d) :=
  Measure.infinitePi (fun _ : ℕ ↦ stepMeasure d p)

/-- Unkilled walk trajectory driven by a single coordinate sequence `s : ℕ → StepOutcome d`. -/
def seqWalkPos (d : ℕ) (s : ℕ → StepOutcome d) (u : RegularTreeBranch d) :
    ℕ → RegularTreeBranch d
  | 0 => u
  | k + 1 => stepNeighbor d (seqWalkPos d s u k) (s k).2

private def SeqWalkVisits (d : ℕ) (s : ℕ → StepOutcome d) (u v : RegularTreeBranch d) : Prop :=
  ∃ k : ℕ, (∀ m < k, (s m).1 = true) ∧ seqWalkPos d s u k = v

/-- Agreement between `seqWalkPos d (ω u) u k` and `frogWalkPos d ω u k`. -/
theorem seqWalkPos_eq_frogWalkPos (d : ℕ) (ω : FrogSample d)
    (u : RegularTreeBranch d) (k : ℕ) : seqWalkPos d (ω u) u k = frogWalkPos d ω u k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [seqWalkPos, ih]

private lemma measurable_seqWalkPos (d : ℕ) (u : RegularTreeBranch d) (n : ℕ) :
    Measurable (fun s : ℕ → StepOutcome d ↦ seqWalkPos d s u n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_of_countable (fun q : RegularTreeBranch d × Fin (d + 1) ↦
      stepNeighbor d q.1 q.2)).comp (ih.prodMk (measurable_snd.comp (measurable_pi_apply n)))

private lemma measurableSet_alivePrefix (d : ℕ) (k : ℕ) :
    MeasurableSet (⋂ m ∈ Finset.range k, {s : ℕ → StepOutcome d | (s m).1 = true}) :=
  Finset.measurableSet_biInter _ fun m _ ↦
    (measurableSet_singleton true).preimage (measurable_fst.comp (measurable_pi_apply m))

/-- Local neighbor-index permutation induced at `u` by a tree automorphism `φ`. -/
def neighborPerm (d : ℕ) (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d)
    (u : RegularTreeBranch d) : Equiv.Perm (Fin (d + 1)) :=
  let f : Fin (d + 1) → Fin (d + 1) := fun i ↦ Classical.choose
    (existsUnique_stepNeighbor_of_adj (φ.map_rel_iff.mpr (stepNeighbor_adj d u i))).exists
  have hf_spec : ∀ i, stepNeighbor d (φ u) (f i) = φ (stepNeighbor d u i) := fun i ↦
    Classical.choose_spec
      (existsUnique_stepNeighbor_of_adj (φ.map_rel_iff.mpr (stepNeighbor_adj d u i))).exists
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun i₁ i₂ h ↦
    stepNeighbor_injective d u (φ.injective (by rw [← hf_spec i₁, ← hf_spec i₂, h])), rfl⟩)

private lemma stepNeighbor_neighborPerm (d : ℕ)
    (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d)
    (u : RegularTreeBranch d) (i : Fin (d + 1)) :
    stepNeighbor d (φ u) (neighborPerm d φ u i) = φ (stepNeighbor d u i) :=
  Classical.choose_spec
    (existsUnique_stepNeighbor_of_adj (φ.map_rel_iff.mpr (stepNeighbor_adj d u i))).exists

/-- Path-adapted pushforward of a step-outcome sequence `s` along a tree automorphism `φ` starting
at `u`. -/
def autSeq (d : ℕ) (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d)
    (u : RegularTreeBranch d) (s : ℕ → StepOutcome d) (k : ℕ) : StepOutcome d :=
  ((s k).1, neighborPerm d φ (seqWalkPos d s u k) (s k).2)

private lemma measurable_autSeq (d : ℕ)
    (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d) (u : RegularTreeBranch d) :
    Measurable (autSeq d φ u) :=
  Measurable.of_eval fun k ↦ (measurable_fst.comp (measurable_pi_apply k)).prodMk
    ((measurable_of_countable (fun q : RegularTreeBranch d × Fin (d + 1) ↦
      neighborPerm d φ q.1 q.2)).comp
      ((measurable_seqWalkPos d u k).prodMk (measurable_snd.comp (measurable_pi_apply k))))

private lemma seqWalkPos_autSeq (d : ℕ)
    (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d)
    (u : RegularTreeBranch d) (s : ℕ → StepOutcome d) (k : ℕ) :
    seqWalkPos d (autSeq d φ u s) (φ u) k = φ (seqWalkPos d s u k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [seqWalkPos, ih, autSeq]; exact stepNeighbor_neighborPerm d φ _ (s k).2

private lemma map_stepPerm_eq (d : ℕ) (p : ℝ) (σ : Equiv.Perm (Fin (d + 1))) :
    (stepMeasure d p).map (Prod.map id σ) = stepMeasure d p := by
  have hunif : (uniformOn (Set.univ : Set (Fin (d + 1)))).map σ =
      uniformOn (Set.univ : Set (Fin (d + 1))) := by
    refine Measure.ext_of_singleton fun j ↦ ?_
    rw [Measure.map_apply (measurable_of_countable σ) (measurableSet_singleton j),
      show (σ : Fin (d + 1) → Fin (d + 1)) ⁻¹' {j} = {σ.symm j} by
        ext i; simp [Equiv.eq_symm_apply],
      ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton,
      Finset.uniformOn_coe_finset_apply_singleton]; simp
  rw [stepMeasure_def, ← Measure.map_prod_map _ _ measurable_id (measurable_of_countable σ),
    Measure.map_id, hunif]

private def finWalkPos (d : ℕ) (u : RegularTreeBranch d) :
    ∀ {N : ℕ}, (Fin N → StepOutcome d) → RegularTreeBranch d
  | 0, _ => u
  | _ + 1, x => stepNeighbor d (finWalkPos d u (Fin.init x)) (x (Fin.last _)).2

private lemma measurable_finWalkPos (d : ℕ) (u : RegularTreeBranch d) (N : ℕ) :
    Measurable (finWalkPos d u (N := N)) := by
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
    exact (measurable_of_countable (fun q : RegularTreeBranch d × Fin (d + 1) ↦
      stepNeighbor d q.1 q.2)).comp
      ((ih.comp (Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc)).prodMk
        (measurable_snd.comp (measurable_pi_apply _)))

private def finAutMap (d : ℕ) (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d)
    (u : RegularTreeBranch d) : ∀ (N : ℕ), (Fin N → StepOutcome d) → (Fin N → StepOutcome d)
  | 0, x => x
  | N + 1, x => Fin.snoc (finAutMap d φ u N (Fin.init x))
      (Prod.map id (neighborPerm d φ (finWalkPos d u (Fin.init x))) (x (Fin.last N)))

private lemma measurable_finAutMap (d : ℕ)
    (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d) (u : RegularTreeBranch d) (N : ℕ) :
    Measurable (finAutMap d φ u N) := by
  induction N with
  | zero => exact measurable_id
  | succ N ih =>
    refine Measurable.of_eval fun i ↦ ?_
    induction i using Fin.lastCases with
    | last =>
      simp only [finAutMap, Fin.snoc_last]
      exact (measurable_fst.comp (measurable_pi_apply _)).prodMk
        ((measurable_of_countable (fun q : RegularTreeBranch d × Fin (d + 1) ↦
          neighborPerm d φ q.1 q.2)).comp
          (((measurable_finWalkPos d u N).comp
            (Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc)).prodMk
            (measurable_snd.comp (measurable_pi_apply _))))
    | cast j =>
      simp only [finAutMap, Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp
        (ih.comp (Measurable.of_eval fun k ↦ measurable_pi_apply k.castSucc))

private lemma finWalkPos_pref_eq (d : ℕ) (u : RegularTreeBranch d) (s : ℕ → StepOutcome d) :
    ∀ N : ℕ, finWalkPos d u (fun i : Fin N ↦ s i.val) = seqWalkPos d s u N
  | 0 => rfl
  | N + 1 => by
      dsimp only [finWalkPos, seqWalkPos]
      have hinit : Fin.init (fun i : Fin (N + 1) ↦ s i.val) = fun j : Fin N ↦ s j.val := rfl
      rw [hinit, finWalkPos_pref_eq d u s N]; rfl

private lemma finAutMap_pref_eq (d : ℕ)
    (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d) (u : RegularTreeBranch d)
    (s : ℕ → StepOutcome d) :
    ∀ (N : ℕ) (i : Fin N), finAutMap d φ u N (fun j : Fin N ↦ s j.val) i = autSeq d φ u s i.val
  | 0, i => Fin.elim0 i
  | N + 1, i => by
      induction i using Fin.lastCases with
      | last =>
        simp only [finAutMap, Fin.snoc_last, autSeq, Fin.val_last]
        have hinit : Fin.init (fun j : Fin (N + 1) ↦ s j.val) = fun j : Fin N ↦ s j.val := rfl
        rw [hinit, finWalkPos_pref_eq]; rfl
      | cast j =>
        simp only [finAutMap, Fin.snoc_castSucc, Fin.val_castSucc]
        exact finAutMap_pref_eq d φ u s N j

private lemma map_finAutMap_eq (d : ℕ) (p : ℝ)
    (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d) (u : RegularTreeBranch d) :
    ∀ N : ℕ, (Measure.infinitePi (fun _ : Fin N ↦ stepMeasure d p)).map (finAutMap d φ u N) =
      Measure.infinitePi (fun _ : Fin N ↦ stepMeasure d p)
  | 0 => by simp [finAutMap]
  | N + 1 => by
      let split (x : Fin (N + 1) → StepOutcome d) : (Fin N → StepOutcome d) × StepOutcome d :=
        (Fin.init x, x (Fin.last N))
      let join (q : (Fin N → StepOutcome d) × StepOutcome d) : Fin (N + 1) → StepOutcome d :=
        Fin.snoc q.1 q.2
      have hsplit_meas : Measurable split :=
        (Measurable.of_eval fun j : Fin N ↦ measurable_pi_apply j.castSucc).prodMk
          (measurable_pi_apply (Fin.last N))
      have hjoin_meas : Measurable join := by
        refine Measurable.of_eval fun i ↦ ?_
        induction i using Fin.lastCases with
        | last =>
          simp only [join, Fin.snoc_last]
          exact measurable_snd
        | cast j =>
          simp only [join, Fin.snoc_castSucc]
          exact (measurable_pi_apply j).comp measurable_fst
      have hjoin_split : join ∘ split = id := by
        funext x i
        induction i using Fin.lastCases <;> simp [join, split, Fin.init_def]
      have hsplit_map :
          (Measure.infinitePi (fun _ : Fin (N + 1) ↦ stepMeasure d p)).map split =
            (Measure.infinitePi (fun _ : Fin N ↦ stepMeasure d p)).prod (stepMeasure d p) := by
        have h := TauCeti.Probability.infinitePi_map_pair_comp
          (P := fun _ : Fin (N + 1) ↦ stepMeasure d p) (e := Fin.castSucc)
          (g := fun _ : Unit ↦ Fin.last N) (fun _ _ _ ↦ rfl)
          (Set.disjoint_left.mpr fun _ ⟨j, hj⟩ ⟨_, hlast⟩ ↦
            Fin.castSucc_ne_last j (hj.trans hlast.symm))
        have hcast :
            ((Measure.infinitePi (fun _ : Fin (N + 1) ↦ stepMeasure d p)).map
              fun x (a : Fin N) ↦ x a.castSucc) =
              Measure.infinitePi (fun _ : Fin N ↦ stepMeasure d p) :=
          Measure.map_infinitePi_infinitePi_of_inj
            (P := fun _ : Fin (N + 1) ↦ stepMeasure d p) (Fin.castSucc_injective N)
        have hunit :
            (Measure.infinitePi (fun _ : Unit ↦ stepMeasure d p)).map
              (fun f : Unit → StepOutcome d ↦ f ()) = stepMeasure d p :=
          (measurePreserving_eval_infinitePi (fun _ : Unit ↦ stepMeasure d p) ()).map_eq
        have hpm := congrArg (Measure.map (Prod.map id (fun f : Unit → StepOutcome d ↦ f ()))) h
        rw [Measure.map_map (by fun_prop) (by fun_prop),
          ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply ()),
          Measure.map_id, hcast, hunit] at hpm
        exact hpm
      let twist (q : (Fin N → StepOutcome d) × StepOutcome d) :
          (Fin N → StepOutcome d) × StepOutcome d :=
        (q.1, Prod.map id (neighborPerm d φ (finWalkPos d u q.1)) q.2)
      have htwist_meas : Measurable twist := measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_of_countable (fun r : RegularTreeBranch d × Fin (d + 1) ↦
            neighborPerm d φ r.1 r.2)).comp
            (((measurable_finWalkPos d u N).comp measurable_fst).prodMk
              (measurable_snd.comp measurable_snd))))
      have htwist_map :
          ((Measure.infinitePi (fun _ : Fin N ↦ stepMeasure d p)).prod (stepMeasure d p)).map
            twist =
          (Measure.infinitePi (fun _ : Fin N ↦ stepMeasure d p)).prod (stepMeasure d p) := by
        ext A hA
        rw [Measure.map_apply htwist_meas hA, Measure.prod_apply (htwist_meas hA),
          Measure.prod_apply hA]
        refine lintegral_congr fun pref ↦ ?_
        let σ := neighborPerm d φ (finWalkPos d u pref)
        have hpre : Prod.mk pref ⁻¹' (twist ⁻¹' A) =
            (Prod.map id σ) ⁻¹' (Prod.mk pref ⁻¹' A) := by ext x; rfl
        rw [hpre, ← Measure.map_apply (measurable_id.prodMap (measurable_of_countable σ))
          (hA.preimage measurable_prodMk_left), map_stepPerm_eq]
      have hcomp : finAutMap d φ u (N + 1) =
          join ∘ (Prod.map (finAutMap d φ u N) id) ∘ twist ∘ split := by
        funext x i
        induction i using Fin.lastCases <;> simp [finAutMap, join, twist, split]
      rw [hcomp, ← Measure.map_map hjoin_meas (by fun_prop),
        ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_map htwist_meas hsplit_meas, hsplit_map, htwist_map,
        ← Measure.map_prod_map _ _ (measurable_finAutMap d φ u N) measurable_id,
        map_finAutMap_eq d p φ u N, Measure.map_id, ← hsplit_map,
        Measure.map_map hjoin_meas hsplit_meas, hjoin_split, Measure.map_id]

private lemma map_autSeq_eq (d : ℕ) (p : ℝ)
    (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d) (u : RegularTreeBranch d) :
    (SeqMeasure d p).map (autSeq d φ u) = SeqMeasure d p := by
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ stepMeasure d p) fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_autSeq d φ u) (.pi s.countable_toSet fun i _ ↦ ht i)]
  let N := s.sup id + 1
  have hltN : ∀ k ∈ s, k < N := fun k hk ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  let tN (i : Fin N) : Set (StepOutcome d) := if i.val ∈ s then t i.val else Set.univ
  have htN : ∀ i : Fin N, MeasurableSet (tN i) := fun i ↦ by
    dsimp only [tN]
    split_ifs with hi
    · exact ht i.val
    · exact MeasurableSet.univ
  have hpre : autSeq d φ u ⁻¹' ((↑s : Set ℕ).pi t) =
      (finAutMap d φ u N ∘ fun (seq : ℕ → StepOutcome d) (i : Fin N) ↦ seq i.val) ⁻¹'
        ((↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).pi tN) := by
    ext seq; simp only [Function.comp_apply, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, tN,
      finAutMap_pref_eq]
    refine ⟨fun h i _ ↦ ?_, fun h k hk ↦ by simpa [hk] using h ⟨k, hltN k hk⟩ (Finset.mem_univ _)⟩
    split_ifs with hi
    · exact h i.val hi
    · trivial
  have hproj_meas : Measurable (fun (seq : ℕ → StepOutcome d) (i : Fin N) ↦ seq i.val) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  rw [hpre, ← Measure.map_apply ((measurable_finAutMap d φ u N).comp hproj_meas)
      (.pi (Finset.countable_toSet _) fun i _ ↦ htN i),
    ← Measure.map_map (measurable_finAutMap d φ u N) hproj_meas,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ stepMeasure d p) Fin.val_injective,
    map_finAutMap_eq d p φ u N, Measure.infinitePi_pi _ fun i _ ↦ htN i,
    Fin.prod_univ_eq_prod_range (fun k ↦ (stepMeasure d p) (if k ∈ s then t k else Set.univ)) N,
    ← Finset.prod_subset (fun k hk ↦ Finset.mem_range.mpr (hltN k hk))
      (fun k _ hnot ↦ by simp [hnot, measure_univ])]
  exact Finset.prod_congr rfl fun k hk ↦ by simp [hk]

/-- Induced action of a tree automorphism `φ` on `FrogSample d`. -/
def autSampleMap (d : ℕ) (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d)
    (ω : FrogSample d) (v : RegularTreeBranch d) : ℕ → StepOutcome d :=
  autSeq d φ (φ.symm v) (ω (φ.symm v))

/-- Measurability of `autSampleMap d φ`. -/
theorem measurable_autSampleMap (d : ℕ)
    (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d) :
    Measurable (autSampleMap d φ) :=
  Measurable.of_eval fun v ↦ (measurable_autSeq d φ (φ.symm v)).comp (measurable_pi_apply _)

private lemma frogMeasure_pi_eq_prod (d : ℕ) (p : ℝ) (s : Finset (RegularTreeBranch d))
    (t : RegularTreeBranch d → Set (ℕ → StepOutcome d))
    (ht : ∀ v ∈ s, MeasurableSet (t v)) :
    (frogMeasure d p) ((↑s : Set (RegularTreeBranch d)).pi t) =
      ∏ v ∈ s, (SeqMeasure d p) (t v) :=
  Measure.infinitePi_pi (fun _ : RegularTreeBranch d ↦ SeqMeasure d p) ht

/-- Every graph automorphism `φ` of `regularTreeBranchGraph d` preserves `frogMeasure d p`. -/
theorem measurePreserving_autSampleMap (d : ℕ) (p : ℝ)
    (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d) :
    MeasurePreserving (autSampleMap d φ) (frogMeasure d p) (frogMeasure d p) where
  measurable := measurable_autSampleMap d φ
  map_eq := by
    refine Measure.eq_infinitePi (fun _ : RegularTreeBranch d ↦ SeqMeasure d p) fun s t ht ↦ ?_
    rw [Measure.map_apply (measurable_autSampleMap d φ)
        (.pi s.countable_toSet fun i _ ↦ ht i)]
    have hpre : autSampleMap d φ ⁻¹' ((↑s : Set (RegularTreeBranch d)).pi t) =
        (↑(s.image φ.symm) : Set (RegularTreeBranch d)).pi
          fun u ↦ autSeq d φ u ⁻¹' t (φ u) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
      exact ⟨fun h u ⟨v, hv, huv⟩ ↦ huv ▸ (by simpa [autSampleMap] using h v hv),
        fun h v hv ↦ by simpa [autSampleMap] using h (φ.symm v) ⟨v, hv, rfl⟩⟩
    rw [hpre, frogMeasure_pi_eq_prod d p (s.image φ.symm) _
        (fun u _ ↦ (ht _).preimage (measurable_autSeq d φ u)),
      Finset.prod_image (fun _ _ _ _ h ↦ φ.symm.injective h)]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [RelIso.apply_symm_apply,
      ← Measure.map_apply (measurable_autSeq d φ (φ.symm v)) (ht v), map_autSeq_eq]

private lemma frogWalkPos_autSampleMap (d : ℕ)
    (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d)
    (ω : FrogSample d) (u : RegularTreeBranch d) (k : ℕ) :
    frogWalkPos d (autSampleMap d φ ω) (φ u) k = φ (frogWalkPos d ω u k) := by
  rw [← seqWalkPos_eq_frogWalkPos, ← seqWalkPos_eq_frogWalkPos]
  simpa [autSampleMap] using seqWalkPos_autSeq d φ u (ω u) k

/-- Equivariance of `DirectVisits` under `autSampleMap d φ`. -/
theorem directVisits_autSampleMap_iff (d : ℕ)
    (φ : regularTreeBranchGraph d ≃g regularTreeBranchGraph d)
    (ω : FrogSample d) (u v : RegularTreeBranch d) :
    DirectVisits d (autSampleMap d φ ω) (φ u) (φ v) ↔ DirectVisits d ω u v := by
  simp only [directVisits_iff, frogAliveBefore_iff, autSampleMap, autSeq,
    RelIso.symm_apply_apply, frogWalkPos_autSampleMap, φ.injective.eq_iff]

private lemma measurableSet_seqWalkVisits (d : ℕ) (u v : RegularTreeBranch d) :
    MeasurableSet {s : ℕ → StepOutcome d | SeqWalkVisits d s u v} := by
  have heq : {s : ℕ → StepOutcome d | SeqWalkVisits d s u v} =
      ⋃ k : ℕ, (⋂ m ∈ Finset.range k, {s | (s m).1 = true}) ∩ {s | seqWalkPos d s u k = v} := by
    ext s; simp [SeqWalkVisits]
  rw [heq]; exact MeasurableSet.iUnion fun k ↦ (measurableSet_alivePrefix d k).inter
    ((measurableSet_singleton v).preimage (measurable_seqWalkPos d u k))

/-- Measurability of the single-frog hitting event `{ω | DirectVisits d ω u v}`. -/
theorem measurableSet_directVisits_local (d : ℕ) (u v : RegularTreeBranch d) :
    MeasurableSet {ω : FrogSample d | DirectVisits d ω u v} := by
  have hpre : {ω : FrogSample d | DirectVisits d ω u v} =
      (fun ω : FrogSample d ↦ ω u) ⁻¹' {s | SeqWalkVisits d s u v} := by
    ext ω; simp [directVisits_iff, SeqWalkVisits, frogAliveBefore_iff, seqWalkPos_eq_frogWalkPos]
  rw [hpre]; exact (measurableSet_seqWalkVisits d u v).preimage (measurable_pi_apply u)

private lemma measureReal_directVisits_eq_seqWalkVisits (d : ℕ) (p : ℝ)
    (u v : RegularTreeBranch d) :
    (frogMeasure d p).real {ω | DirectVisits d ω u v} =
      (SeqMeasure d p).real {s | SeqWalkVisits d s u v} := by
  have hpre : {ω : FrogSample d | DirectVisits d ω u v} =
      (fun ω : FrogSample d ↦ ω u) ⁻¹' {s | SeqWalkVisits d s u v} := by
    ext ω; simp [directVisits_iff, SeqWalkVisits, frogAliveBefore_iff, seqWalkPos_eq_frogWalkPos]
  rw [hpre, measureReal_def,
    ← Measure.map_apply (measurable_pi_apply u) (measurableSet_seqWalkVisits d u v)]
  exact congrArg (fun μ : Measure (ℕ → StepOutcome d) ↦ (μ {s | SeqWalkVisits d s u v}).toReal)
    (measurePreserving_eval_infinitePi (fun _ : RegularTreeBranch d ↦
      Measure.infinitePi (fun _ : ℕ ↦ stepMeasure d p)) u).map_eq

private lemma measureReal_directVisits_eq_of_treeDist_eq {d : ℕ} (hd : 1 ≤ d) (p : ℝ)
    {u₁ v₁ u₂ v₂ : RegularTreeBranch d}
    (hdist : treeDist d u₁ v₁ = treeDist d u₂ v₂) :
    (frogMeasure d p).real {ω | DirectVisits d ω u₁ v₁} =
      (frogMeasure d p).real {ω | DirectVisits d ω u₂ v₂} := by
  obtain ⟨φ, hu, hv⟩ := exists_iso_map_pair_of_dist_eq hd hdist
  have hpre : autSampleMap d φ ⁻¹' {ω | DirectVisits d ω u₂ v₂} =
      {ω | DirectVisits d ω u₁ v₁} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← hu, ← hv]
    exact directVisits_autSampleMap_iff d φ ω u₁ v₁
  rw [← hpre, measureReal_def,
    (measurePreserving_autSampleMap d p φ).measure_preimage
      (measurableSet_directVisits_local d u₂ v₂).nullMeasurableSet, ← measureReal_def]

private lemma map_seqSplitHead_eq (d : ℕ) (p : ℝ) :
    (SeqMeasure d p).map (fun s : ℕ → StepOutcome d ↦ (s 0, fun m ↦ s (m + 1))) =
      (stepMeasure d p).prod (SeqMeasure d p) := by
  have h := TauCeti.Probability.infinitePi_map_pair_comp
    (P := fun _ : ℕ ↦ stepMeasure d p) (e := fun _ : Unit ↦ 0) (g := fun m : ℕ ↦ m + 1)
    (fun _ _ h ↦ Nat.succ.inj h)
    (Set.disjoint_left.mpr fun _ ⟨_, hu⟩ ⟨m, hm⟩ ↦ by dsimp only at hu hm; omega)
  have hunit : ((SeqMeasure d p).map fun s (_ : Unit) ↦ s 0).map
      (fun f : Unit → StepOutcome d ↦ f ()) = stepMeasure d p := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stepMeasure d p) 0).map_eq
  have hpm := congrArg (Measure.map (Prod.map (fun f : Unit → StepOutcome d ↦ f ()) id)) h
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (measurable_pi_apply ()) measurable_id,
    Measure.map_id] at hpm
  exact hpm.trans (by rw [hunit])

private lemma seqWalkPos_add (d : ℕ) (s : ℕ → StepOutcome d)
    (u : RegularTreeBranch d) (a b : ℕ) :
    seqWalkPos d s u (a + b) = seqWalkPos d (fun m ↦ s (a + m)) (seqWalkPos d s u a) b := by
  induction b with
  | zero => simp [seqWalkPos]
  | succ b ih => rw [← add_assoc, seqWalkPos, ih, seqWalkPos]

private lemma measureReal_seqSplit_first_step {d : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (P : Fin (d + 1) → Set (ℕ → StepOutcome d)) (hP : ∀ j : Fin (d + 1), MeasurableSet (P j)) :
    (SeqMeasure d p).real
        ((fun s : ℕ → StepOutcome d ↦ (s 0, fun m ↦ s (m + 1))) ⁻¹'
          ⋃ j : Fin (d + 1), ({true} ×ˢ {j}) ×ˢ P j) =
      p * (1 / ((d : ℝ) + 1)) * ∑ j : Fin (d + 1), (SeqMeasure d p).real (P j) := by
  have hsplit_meas : Measurable (fun s : ℕ → StepOutcome d ↦ (s 0, fun m ↦ s (m + 1))) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun m ↦ measurable_pi_apply (m + 1))
  let E (j : Fin (d + 1)) : Set (StepOutcome d × (ℕ → StepOutcome d)) := ({true} ×ˢ {j}) ×ˢ P j
  have hE_meas (j : Fin (d + 1)) : MeasurableSet (E j) :=
    ((measurableSet_singleton true).prod (measurableSet_singleton j)).prod (hP j)
  have hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (E j₁) (E j₂) := fun j₁ j₂ hne ↦
    Set.disjoint_left.mpr (by rintro ⟨⟨_, j⟩, _⟩ ⟨⟨_, rfl⟩, _⟩ ⟨⟨_, h2⟩, _⟩; exact hne h2)
  rw [measureReal_def, ← Measure.map_apply hsplit_meas (MeasurableSet.iUnion hE_meas),
    map_seqSplitHead_eq, measure_iUnion hdisj hE_meas, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hp_eq :
      (bernoulliMeasure true false ⟨clampUnit p, clampUnit_mem_Icc p⟩).real {true} = p := by
    rw [measureReal_def]; simp [clampUnit_eq_self hp]
  have hd_eq : (uniformOn (Set.univ : Set (Fin (d + 1)))).real {j} = 1 / ((d : ℝ) + 1) := by
    rw [measureReal_def, ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
    simp [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top d) ENNReal.one_ne_top]
  simp only [E, stepMeasure_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    at hp_eq hd_eq ⊢
  rw [hp_eq, hd_eq, mul_assoc]

private lemma measureReal_directVisits_first_step {d : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {u v : RegularTreeBranch d} (huv : u ≠ v) :
    (frogMeasure d p).real {ω | DirectVisits d ω u v} =
      p * (1 / ((d : ℝ) + 1)) *
        ∑ j : Fin (d + 1),
          (frogMeasure d p).real {ω | DirectVisits d ω (stepNeighbor d u j) v} := by
  simp_rw [measureReal_directVisits_eq_seqWalkVisits]
  have hpre : {s | SeqWalkVisits d s u v} =
      (fun s : ℕ → StepOutcome d ↦ (s 0, fun m ↦ s (m + 1))) ⁻¹'
        ⋃ j : Fin (d + 1), ({true} ×ˢ {j}) ×ˢ {s' | SeqWalkVisits d s' (stepNeighbor d u j) v} := by
    ext s; simp only [mem_ofPred_eq, Set.mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff,
      SeqWalkVisits]
    have hshift : (fun m ↦ s (1 + m)) = (fun m ↦ s (m + 1)) := funext fun m ↦ by rw [Nat.add_comm]
    constructor
    · rintro ⟨k, halive, hpos⟩
      cases k with
      | zero => exact (huv hpos).elim
      | succ k =>
        refine ⟨(s 0).2, ⟨halive 0 (Nat.zero_lt_succ k), rfl⟩, k,
          fun m hm ↦ halive (m + 1) (Nat.succ_lt_succ hm), ?_⟩
        have h1 := (seqWalkPos_add d s u 1 k).symm.trans
          (by rwa [Nat.add_comm] : seqWalkPos d s u (1 + k) = v)
        simpa [seqWalkPos, hshift] using h1
    · rintro ⟨j, ⟨h0, hj⟩, k, halive, hpos⟩
      refine ⟨k + 1, fun m hm ↦ ?_, ?_⟩
      · cases m with
        | zero => exact h0
        | succ m => exact halive m (Nat.lt_of_succ_lt_succ hm)
      · rw [Nat.add_comm]
        exact (seqWalkPos_add d s u 1 k).trans (by simpa [seqWalkPos, hj, hshift] using hpos)
  rw [hpre]
  exact measureReal_seqSplit_first_step hp _
    fun j ↦ measurableSet_seqWalkVisits d (stepNeighbor d u j) v

private lemma measureReal_directVisits_cut {d : ℕ} (p : ℝ) {u x v : RegularTreeBranch d}
    (hsep : IsTreeAncestor x u ↔ ¬ IsTreeAncestor x v) :
    (frogMeasure d p).real {ω | DirectVisits d ω u v} =
      (frogMeasure d p).real {ω | DirectVisits d ω u x} *
        (frogMeasure d p).real {ω | DirectVisits d ω x v} := by
  simp_rw [measureReal_directVisits_eq_seqWalkVisits]
  let FirstHit (τ : ℕ) : Set (ℕ → StepOutcome d) :=
    {s | (∀ m < τ, (s m).1 = true) ∧ seqWalkPos d s u τ = x ∧ ∀ m < τ, seqWalkPos d s u m ≠ x}
  have hFH_meas (τ : ℕ) : MeasurableSet (FirstHit τ) := by
    have heq : FirstHit τ =
        (⋂ m ∈ Finset.range τ, {s | (s m).1 = true}) ∩ {s | seqWalkPos d s u τ = x} ∩
          (⋂ m ∈ Finset.range τ, {s | seqWalkPos d s u m ≠ x}) := by
      ext s
      simp only [FirstHit, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, mem_ofPred_eq]
      tauto
    rw [heq]; exact ((measurableSet_alivePrefix d τ).inter
      ((measurableSet_singleton x).preimage (measurable_seqWalkPos d u τ))).inter
      (Finset.measurableSet_biInter _ fun m _ ↦
        (measurableSet_singleton x).compl.preimage (measurable_seqWalkPos d u m))
  have hFH_disj : Pairwise fun τ₁ τ₂ ↦ Disjoint (FirstHit τ₁) (FirstHit τ₂) := fun τ₁ τ₂ hne ↦
    Set.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
      rcases lt_trichotomy τ₁ τ₂ with hlt | rfl | hgt
      · exact hs₂.2.2 τ₁ hlt hs₁.2.1
      · exact hne rfl
      · exact hs₁.2.2 τ₂ hgt hs₂.2.1
  have hFH_union : (⋃ τ : ℕ, FirstHit τ) = {s | SeqWalkVisits d s u x} := by
    ext s; simp only [mem_iUnion, FirstHit, mem_ofPred_eq, SeqWalkVisits]
    refine ⟨fun ⟨τ, ha, hp, _⟩ ↦ ⟨τ, ha, hp⟩, fun ⟨k, ha, hp⟩ ↦ ?_⟩
    classical
    have hex : ∃ m, seqWalkPos d s u m = x := ⟨k, hp⟩
    exact ⟨Nat.find hex, fun m hm ↦ ha m (hm.trans_le (Nat.find_min' hex hp)),
      Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩
  let StepEvent (τ : ℕ) : Set (ℕ → StepOutcome d) :=
    FirstHit τ ∩ {s | SeqWalkVisits d (fun m ↦ s (τ + m)) x v}
  have hSE_meas (τ : ℕ) : MeasurableSet (StepEvent τ) :=
    (hFH_meas τ).inter ((measurableSet_seqWalkVisits d x v).preimage
      (Measurable.of_eval fun m ↦ measurable_pi_apply (τ + m)))
  have hSE_union : {s | SeqWalkVisits d s u v} = ⋃ τ : ℕ, StepEvent τ := by
    ext s; simp only [mem_ofPred_eq, mem_iUnion, StepEvent, mem_inter_iff]; constructor
    · rintro ⟨k, halive, hpos⟩
      have hpos_eq : ∀ m, seqWalkPos d s u m = frogWalkPos d (fun _ ↦ s) u m :=
        seqWalkPos_eq_frogWalkPos d (fun _ ↦ s) u
      obtain ⟨m₀, hm₀_le, hm₀_pos⟩ := exists_le_frogWalkPos_eq_of_sep (fun _ ↦ s)
        (by rw [← hpos_eq k, hpos]; exact hsep)
      classical
      have hex : ∃ m, seqWalkPos d s u m = x := ⟨m₀, (hpos_eq m₀).trans hm₀_pos⟩
      let τ := Nat.find hex
      have hτ_le : τ ≤ k := (Nat.find_min' hex ((hpos_eq m₀).trans hm₀_pos)).trans hm₀_le
      refine ⟨τ, ⟨fun m hm ↦ halive m (hm.trans_le hτ_le), Nat.find_spec hex,
        fun m hm ↦ Nat.find_min hex hm⟩, k - τ, fun m hm ↦ halive (τ + m) (by omega), ?_⟩
      have hadd := seqWalkPos_add d s u τ (k - τ)
      rw [Nat.find_spec hex, Nat.add_sub_of_le hτ_le] at hadd; exact hadd.symm.trans hpos
    · rintro ⟨τ, ⟨ha₁, hp₁, _⟩, k₂, ha₂, hp₂⟩
      refine ⟨τ + k₂, fun m hm ↦ ?_, by rw [seqWalkPos_add, hp₁, hp₂]⟩
      by_cases hmτ : m < τ
      · exact ha₁ m hmτ
      · rw [show m = τ + (m - τ) by omega]; exact ha₂ (m - τ) (by omega)
  have hSE_prob (τ : ℕ) :
      (SeqMeasure d p).real (StepEvent τ) =
        (SeqMeasure d p).real (FirstHit τ) * (SeqMeasure d p).real {s | SeqWalkVisits d s x v} := by
    let splitTau : (ℕ → StepOutcome d) → (Fin τ → StepOutcome d) × (ℕ → StepOutcome d) :=
      fun s ↦ (fun i : Fin τ ↦ s i.val, fun m ↦ s (τ + m))
    have hsplit_meas : Measurable splitTau :=
      (Measurable.of_eval fun i ↦ measurable_pi_apply i.val).prodMk
        (Measurable.of_eval fun m ↦ measurable_pi_apply (τ + m))
    have hsplit_map : (SeqMeasure d p).map splitTau =
        ((SeqMeasure d p).map (fun s (i : Fin τ) ↦ s i.val)).prod (SeqMeasure d p) :=
      TauCeti.Probability.infinitePi_map_pair_comp
        (P := fun _ : ℕ ↦ stepMeasure d p) (e := Fin.val) (g := fun m : ℕ ↦ τ + m)
        (fun _ _ h ↦ Nat.add_left_cancel h)
        (Set.disjoint_left.mpr (by
          rintro _ ⟨i, hi⟩ ⟨m, h⟩; have := i.isLt; dsimp only at hi h; omega))
    let fPref (p₀ : Fin τ → StepOutcome d) (m : ℕ) : StepOutcome d :=
      if hm : m < τ then p₀ ⟨m, hm⟩ else (false, ⟨0, Nat.succ_pos d⟩)
    let A : Set (Fin τ → StepOutcome d) := {p₀ | fPref p₀ ∈ FirstHit τ}
    have hA_meas : MeasurableSet A := (hFH_meas τ).preimage (Measurable.of_eval fun m ↦ by
      by_cases hm : m < τ
      · simp only [fPref, hm, ↓reduceDIte]; fun_prop
      · simp only [fPref, hm, ↓reduceDIte]; exact measurable_const)
    have hFH_pre : FirstHit τ = (fun s (i : Fin τ) ↦ s i.val) ⁻¹' A := by
      ext s; have hpos_agree : ∀ n ≤ τ, seqWalkPos d (fPref fun i : Fin τ ↦ s i.val) u n =
          seqWalkPos d s u n := by
        intro n hn
        induction n with
        | zero => rfl
        | succ n ih =>
          have hn' : n < τ := Nat.lt_of_succ_le hn
          dsimp only [seqWalkPos]; rw [ih hn'.le]; simp [fPref, hn']
      simp only [A, Set.mem_preimage, mem_ofPred_eq, FirstHit]
      exact ⟨fun ⟨ha, hp, hne⟩ ↦ ⟨fun m hm ↦ by simpa [fPref, hm] using ha m hm,
        by rw [hpos_agree τ le_rfl]; exact hp,
        fun m hm ↦ by rw [hpos_agree m hm.le]; exact hne m hm⟩,
        fun ⟨ha, hp, hne⟩ ↦ ⟨fun m hm ↦ by simpa [fPref, hm] using ha m hm,
        by rw [← hpos_agree τ le_rfl]; exact hp,
        fun m hm ↦ by rw [← hpos_agree m hm.le]; exact hne m hm⟩⟩
    have hSE_pre : StepEvent τ = splitTau ⁻¹' (A ×ˢ {s | SeqWalkVisits d s x v}) := by
      ext s; simp only [StepEvent, mem_inter_iff, Set.mem_preimage, splitTau, mem_prod]
      rw [hFH_pre]; rfl
    rw [hSE_pre, hFH_pre, measureReal_def, measureReal_def, measureReal_def,
      ← Measure.map_apply hsplit_meas (hA_meas.prod (measurableSet_seqWalkVisits d x v)),
      hsplit_map, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.map_apply (Measurable.of_eval fun i : Fin τ ↦ measurable_pi_apply i.val) hA_meas]
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ τ ∈ Finset.range N, (SeqMeasure d p).real (StepEvent τ))
      atTop (𝓝 ((SeqMeasure d p).real {s | SeqWalkVisits d s u v})) := by
    have hsum_eq : ∑' τ : ℕ, (SeqMeasure d p) (StepEvent τ) =
        (SeqMeasure d p) {s | SeqWalkVisits d s u v} := by
      rw [hSE_union, measure_iUnion
        (fun _ _ hne ↦ (hFH_disj hne).mono Set.inter_subset_left Set.inter_subset_left) hSE_meas]
    have ht0 := (ENNReal.tendsto_toReal (by rw [hsum_eq]; exact measure_ne_top _ _)).comp
      CompleteLattice.summable.hasSum.tendsto_sum_nat
    rw [hsum_eq, ← measureReal_def] at ht0
    refine ht0.congr' (Eventually.of_forall fun N ↦ ?_)
    dsimp only [Function.comp_apply, measureReal_def]
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  have ht2 : Tendsto (fun N : ℕ ↦ ∑ τ ∈ Finset.range N, (SeqMeasure d p).real (StepEvent τ))
      atTop (𝓝 ((SeqMeasure d p).real {s | SeqWalkVisits d s u x} *
        (SeqMeasure d p).real {s | SeqWalkVisits d s x v})) := by
    have hsum_eq : ∑' τ : ℕ, (SeqMeasure d p) (FirstHit τ) =
        (SeqMeasure d p) {s | SeqWalkVisits d s u x} := by
      rw [← hFH_union, measure_iUnion hFH_disj hFH_meas]
    have ht0 := ((ENNReal.tendsto_toReal (by rw [hsum_eq]; exact measure_ne_top _ _)).comp
      CompleteLattice.summable.hasSum.tendsto_sum_nat).mul_const
      ((SeqMeasure d p).real {s | SeqWalkVisits d s x v})
    rw [hsum_eq, ← measureReal_def] at ht0
    refine ht0.congr' (Eventually.of_forall fun N ↦ ?_)
    dsimp only [Function.comp_apply]; simp_rw [hSE_prob, measureReal_def]
    rw [← Finset.sum_mul, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  exact tendsto_nhds_unique ht1 ht2

private def SeqWalkVisitsWithin (d : ℕ) (s : ℕ → StepOutcome d)
    (u v : RegularTreeBranch d) (n : ℕ) : Prop :=
  ∃ k ≤ n, (∀ m < k, (s m).1 = true) ∧ seqWalkPos d s u k = v

private lemma measurableSet_seqWalkVisitsWithin (d : ℕ) (u v : RegularTreeBranch d) (n : ℕ) :
    MeasurableSet {s : ℕ → StepOutcome d | SeqWalkVisitsWithin d s u v n} := by
  have heq : {s : ℕ → StepOutcome d | SeqWalkVisitsWithin d s u v n} =
      ⋃ k ∈ Finset.range (n + 1),
        (⋂ m ∈ Finset.range k, {s | (s m).1 = true}) ∩ {s | seqWalkPos d s u k = v} := by
    ext s; simp only [SeqWalkVisitsWithin, mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
      Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨k, hk, ha, hp⟩ ↦ ⟨k, Nat.lt_succ_of_le hk, ha, hp⟩,
      fun ⟨k, hk, ha, hp⟩ ↦ ⟨k, Nat.lt_succ_iff.mp hk, ha, hp⟩⟩
  rw [heq]; exact Finset.measurableSet_biUnion _ fun k _ ↦ (measurableSet_alivePrefix d k).inter
    ((measurableSet_singleton v).preimage (measurable_seqWalkPos d u k))

private lemma measureReal_seqWalkVisitsWithin_base_le {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ∀ u : RegularTreeBranch d, 1 ≤ u.depth →
      (SeqMeasure d p).real {s | SeqWalkVisitsWithin d s u .base n} ≤ (1 / (d : ℝ)) ^ u.depth := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  induction n with
  | zero =>
    intro u hu; have heq : {s : ℕ → StepOutcome d | SeqWalkVisitsWithin d s u .base 0} = ∅ := by
      ext s; simp only [mem_ofPred_eq, SeqWalkVisitsWithin, Nat.le_zero, mem_empty_iff_false,
        iff_false, not_exists, not_and]
      rintro _ rfl _ hpos; simp only [seqWalkPos] at hpos; rw [hpos] at hu
      exact Nat.not_succ_le_zero _ hu
    rw [heq, measureReal_empty]; positivity
  | succ n ih =>
    intro u hu; have hu_ne : u ≠ .base := fun h ↦ by subst h; simp at hu
    have hpre : {s | SeqWalkVisitsWithin d s u .base (n + 1)} =
        (fun s : ℕ → StepOutcome d ↦ (s 0, fun m ↦ s (m + 1))) ⁻¹'
          ⋃ j : Fin (d + 1),
            ({true} ×ˢ {j}) ×ˢ {s' | SeqWalkVisitsWithin d s' (stepNeighbor d u j) .base n} := by
      ext s; simp only [mem_ofPred_eq, Set.mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff,
        SeqWalkVisitsWithin]
      have hshift : (fun m ↦ s (1 + m)) = (fun m ↦ s (m + 1)) := funext fun m ↦ by rw [Nat.add_comm]
      constructor
      · rintro ⟨k, hk, halive, hpos⟩
        cases k with
        | zero => exact (hu_ne hpos).elim
        | succ k =>
          refine ⟨(s 0).2, ⟨halive 0 (Nat.zero_lt_succ k), rfl⟩, k, Nat.le_of_succ_le_succ hk,
            fun m hm ↦ halive (m + 1) (Nat.succ_lt_succ hm), ?_⟩
          have h1 := (seqWalkPos_add d s u 1 k).symm.trans
            (by rwa [Nat.add_comm] : seqWalkPos d s u (1 + k) = .base)
          simpa [seqWalkPos, hshift] using h1
      · rintro ⟨j, ⟨h0, hj⟩, k, hk, halive, hpos⟩
        refine ⟨k + 1, Nat.succ_le_succ hk, fun m hm ↦ ?_, ?_⟩
        · cases m with
          | zero => exact h0
          | succ m => exact halive m (Nat.lt_of_succ_lt_succ hm)
        · rw [Nat.add_comm]
          exact (seqWalkPos_add d s u 1 k).trans (by simpa [seqWalkPos, hj, hshift] using hpos)
    rw [hpre, measureReal_seqSplit_first_step hp _ fun j ↦
      measurableSet_seqWalkVisitsWithin d (stepNeighbor d u j) .base n, Fin.sum_univ_succ]
    have h0_bound :
        (SeqMeasure d p).real {s' | SeqWalkVisitsWithin d s' (stepNeighbor d u 0) .base n} ≤
          (1 / (d : ℝ)) ^ (u.depth - 1) := by
      cases u with
      | base => exact (hu_ne rfl).elim
      | branch j l =>
        cases l with
        | nil =>
          simp only [stepNeighbor_branch_nil_zero, RegularTreeBranch.depth_branch, List.length_nil,
            tsub_self, pow_zero, measureReal_def]
          exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        | cons c₀ l => simpa using ih (.branch j l) (by simp)
    have hsucc_bound (c : Fin d) :
        (SeqMeasure d p).real
          {s' | SeqWalkVisitsWithin d s' (stepNeighbor d u c.succ) .base n} ≤
          (1 / (d : ℝ)) ^ (u.depth + 1) := by
      have hdep : (stepNeighbor d u c.succ).depth = u.depth + 1 := by
        cases u with
        | base => exact (hu_ne rfl).elim
        | branch j l => cases l <;> simp
      rw [← hdep]; exact ih (stepNeighbor d u c.succ) (by omega)
    have hsum_le :
        (SeqMeasure d p).real {s' | SeqWalkVisitsWithin d s' (stepNeighbor d u 0) .base n} +
          ∑ c : Fin d, (SeqMeasure d p).real
            {s' | SeqWalkVisitsWithin d s' (stepNeighbor d u c.succ) .base n} ≤
        (1 / (d : ℝ)) ^ (u.depth - 1) + (d : ℝ) * (1 / (d : ℝ)) ^ (u.depth + 1) := by
      have h2 := Finset.sum_le_sum (s := Finset.univ) fun c _ ↦ hsucc_bound c
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2; linarith
    have hm : u.depth = (u.depth - 1) + 1 := by omega
    calc p * (1 / ((d : ℝ) + 1)) *
          ((SeqMeasure d p).real {s' | SeqWalkVisitsWithin d s' (stepNeighbor d u 0) .base n} +
            ∑ c : Fin d, (SeqMeasure d p).real
              {s' | SeqWalkVisitsWithin d s' (stepNeighbor d u c.succ) .base n})
        ≤ (1 / ((d : ℝ) + 1)) *
            ((1 / (d : ℝ)) ^ (u.depth - 1) + (d : ℝ) * (1 / (d : ℝ)) ^ (u.depth + 1)) :=
          mul_le_mul (mul_le_of_le_one_left (by positivity) hp.2) hsum_le
            (add_nonneg measureReal_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg))
            (by positivity)
      _ = (1 / (d : ℝ)) ^ u.depth := by
          conv_lhs => rw [hm]; simp only [Nat.add_sub_cancel]
          conv_rhs => rw [hm]
          have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
          rw [pow_add, pow_succ, pow_one]; field_simp

private lemma measureReal_directVisits_branch_zero_base_eq {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (frogMeasure d p).real {ω | DirectVisits d ω (.branch 0 []) .base} = paramR d p := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set rHit : ℝ := (frogMeasure d p).real {ω | DirectVisits d ω (.branch 0 []) .base}
  have hrHit_le : rHit ≤ 1 / (d : ℝ) := by
    rw [show rHit = (SeqMeasure d p).real {s | SeqWalkVisits d s (.branch 0 []) .base} from
      measureReal_directVisits_eq_seqWalkVisits d p (.branch 0 []) .base]
    have hunion : {s : ℕ → StepOutcome d | SeqWalkVisits d s (.branch 0 []) .base} =
        ⋃ n : ℕ, {s | SeqWalkVisitsWithin d s (.branch 0 []) .base n} := by
      ext s; simp only [mem_ofPred_eq, SeqWalkVisits, mem_iUnion, SeqWalkVisitsWithin]
      exact ⟨fun ⟨k, ha, hp⟩ ↦ ⟨k, k, le_rfl, ha, hp⟩, fun ⟨_, k, _, ha, hp⟩ ↦ ⟨k, ha, hp⟩⟩
    rw [hunion, measureReal_def]
    have hmono_u : Monotone fun n ↦
        {s : ℕ → StepOutcome d | SeqWalkVisitsWithin d s (.branch 0 []) .base n} := by
      intro m n hmn s; rintro ⟨k, hk, ha, hp⟩; exact ⟨k, hk.trans hmn, ha, hp⟩
    have htend := (ENNReal.tendsto_toReal (measure_ne_top (SeqMeasure d p) _)).comp
      (tendsto_measure_iUnion_atTop (μ := SeqMeasure d p) hmono_u)
    refine le_of_tendsto' htend fun n ↦ ?_
    simpa [measureReal_def] using
      measureReal_seqWalkVisitsWithin_base_le hd hp n (.branch 0 []) (by simp)
  have hstep := measureReal_directVisits_first_step (d := d) hp
    (by simp : (RegularTreeBranch.branch (k := d) 0 [] : RegularTreeBranch d) ≠ .base)
  rw [Fin.sum_univ_succ] at hstep
  have h0 : (frogMeasure d p).real
      {ω | DirectVisits d ω (stepNeighbor d (.branch 0 []) 0) .base} = 1 := by
    have heq : {ω : FrogSample d | DirectVisits d ω (stepNeighbor d (.branch 0 []) 0) .base} =
        Set.univ := by ext ω; simp
    rw [heq, probReal_univ]
  have hsucc (c : Fin d) :
      (frogMeasure d p).real
        {ω | DirectVisits d ω (stepNeighbor d (.branch 0 []) c.succ) .base} = rHit ^ 2 := by
    have hcut := measureReal_directVisits_cut (d := d) p
      (u := stepNeighbor d (.branch 0 []) c.succ) (x := .branch 0 []) (v := .base)
      (by simp)
    have hadj_c : treeDist d (stepNeighbor d (.branch 0 []) c.succ) (.branch 0 []) =
        treeDist d (.branch 0 []) .base := by
      have h1 : (regularTreeBranchGraph d).Adj (stepNeighbor d (.branch 0 []) c.succ)
          (.branch 0 []) := (stepNeighbor_adj d (.branch 0 []) c.succ).symm
      have h2 : (regularTreeBranchGraph d).Adj (.branch 0 []) .base :=
        (regularTreeBranchGraph_adj.mpr (Or.inl rfl) :
          (regularTreeBranchGraph d).Adj .base (.branch 0 [])).symm
      rw [treeDist_def, treeDist_def, (regularTreeBranchGraph d).dist_eq_one_iff_adj.mpr h1,
        (regularTreeBranchGraph d).dist_eq_one_iff_adj.mpr h2]
    rw [hcut, measureReal_directVisits_eq_of_treeDist_eq hd1 p hadj_c]; ring
  simp_rw [h0, hsucc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hstep
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hquad : (d : ℝ) * p * rHit ^ 2 - ((d : ℝ) + 1) * rHit + p = 0 := by
    have hmul : ((d : ℝ) + 1) * rHit = p * (1 + (d : ℝ) * rHit ^ 2) := by
      calc ((d : ℝ) + 1) * rHit
          = ((d : ℝ) + 1) * (p * (1 / ((d : ℝ) + 1)) * (1 + (d : ℝ) * rHit ^ 2)) := by
              conv_lhs =>
                rw [show rHit = (frogMeasure d p).real {ω | DirectVisits d ω (.branch 0 []) .base}
                  from rfl, hstep]
        _ = p * (1 + (d : ℝ) * rHit ^ 2) := by field_simp
    linarith
  have hdiff : (rHit - paramR d p) * ((d : ℝ) * p * (rHit + paramR d p) - ((d : ℝ) + 1)) = 0 := by
    linear_combination hquad - paramR_quad_eq hd hp
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso; have hr1_mem := mapsTo_paramR hd hp
    have hsum_le : rHit + paramR d p ≤ 2 / (d : ℝ) := by
      have h2d : (1 / (d : ℝ)) + 1 / (d : ℝ) = 2 / (d : ℝ) := by ring
      linarith [hr1_mem.2]
    have hprod_le : (d : ℝ) * p * (rHit + paramR d p) ≤ 2 := by
      calc (d : ℝ) * p * (rHit + paramR d p) ≤ (d : ℝ) * 1 * (2 / (d : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp.2 hd_pos.le) hsum_le
              (add_nonneg measureReal_nonneg hr1_mem.1) (by positivity)
        _ = 2 := by field_simp
    have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith

/-- **Single-frog hitting probability on $\mathbb{T}_d$ (`\eqref{eq:geo_oriented}` and
`\eqref{eq:r_e_p}`)**: for $d \ge 2$, $p \in [0, 1]$, and any two vertices
$v, v' \in \mathrm{RegularTreeBranch}\,d$,
$\mathbb{P}_p(v \to v') = r(p, d)^{d(v, v')}$. -/
theorem measureReal_directVisits_eq_paramR_pow {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (v v' : RegularTreeBranch d) :
    (frogMeasure d p).real {ω | DirectVisits d ω v v'} = (paramR d p) ^ (treeDist d v v') := by
  have hd1 : 1 ≤ d := by omega
  have hray : ∀ n : ℕ,
      (frogMeasure d p).real {ω | DirectVisits d ω .base (rayVertex d n)} = (paramR d p) ^ n := by
    intro n; induction n with
    | zero =>
      have heq : {ω : FrogSample d | DirectVisits d ω .base (rayVertex d 0)} = Set.univ := by
        ext ω; simp
      rw [heq, probReal_univ, pow_zero]
    | succ n ih =>
      have hadj_step : treeDist d (rayVertex d n) (rayVertex d (n + 1)) =
          treeDist d (.branch 0 []) .base := by
        have h1 : (regularTreeBranchGraph d).Adj (.branch 0 []) .base :=
          (regularTreeBranchGraph_adj.mpr (Or.inl rfl) :
            (regularTreeBranchGraph d).Adj .base (.branch 0 [])).symm
        rw [treeDist_rayVertex_of_le hd1 (Nat.le_succ n), show n + 1 - n = 1 by omega,
          treeDist_def, (regularTreeBranchGraph d).dist_eq_one_iff_adj.mpr h1]
      cases n with
      | zero =>
        rw [rayVertex_zero] at hadj_step
        rw [measureReal_directVisits_eq_of_treeDist_eq hd1 p hadj_step,
          measureReal_directVisits_branch_zero_base_eq hd hp, pow_one]
      | succ m =>
        have hcut := measureReal_directVisits_cut (d := d) p
          (u := .base) (x := rayVertex d (m + 1)) (v := rayVertex d (m + 2))
          ⟨fun h ↦ by
             have hle := (isTreeAncestor_rayVertex_iff (d := d) hd1 (m := m + 1) (n := 0)).mp h
             omega,
           fun hnot ↦ False.elim (hnot
             ((isTreeAncestor_rayVertex_iff (d := d) hd1 (m := m + 1) (n := m + 2)).mpr
               (Nat.le_succ (m + 1))))⟩
        rw [hcut, ih, measureReal_directVisits_eq_of_treeDist_eq hd1 p hadj_step,
          measureReal_directVisits_branch_zero_base_eq hd hp, pow_succ]; ring
  have hdist_eq :
      treeDist d v v' = treeDist d (rayVertex d 0) (rayVertex d (treeDist d v v')) := by
    rw [treeDist_rayVertex_of_le hd1 (Nat.zero_le _), Nat.sub_zero]
  rw [measureReal_directVisits_eq_of_treeDist_eq hd1 p hdist_eq, rayVertex_zero, hray]

end SingleFrogHitting

end Papers.arxiv_2206_13695
