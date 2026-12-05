module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Flores-Velazco, "Improved Search
   of Relevant Points for Nearest-Neighbor Classification", arXiv:2203.03567,
   https://arxiv.org/abs/2203.03567. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2203_03567.Defs
public import Papers.arxiv_2203_03567.Inversion

import Mathlib.Data.Sym.Sym2

/-!
# Algorithms 1 & 2, Lemma 1 (Seed Soundness), MST Initialization, and Boundary Preservation

Formalizes both border-point search algorithms from `arXiv:2203.03567` together with Lemma 1
(`lemma:seed`), the Euclidean MST initialization property for Algorithm 1
(`alg:all-border-eppstein`), and boundary preservation of the border-point subset `K` (Section 1):

* `Papers.arxiv_2203_03567.borderSearch`, `borderSearchVisited`: Algorithm 2
  (`alg:all-border-mine`), iterative worklist exploration starting from any seed point `s ∈ P`
  with exact tracking of the processed (visited) set.
* `Papers.arxiv_2203_03567.eppsteinBorderSearch`, `IsEuclideanMST`, `mstBichromaticEndpoints`:
  Algorithm 1 (`alg:all-border-eppstein`) and Euclidean MST bichromatic edge initialization.
* `Papers.arxiv_2203_03567.lemma_seed`: **Lemma 1** (`lemma:seed`, `main.tex:298-308`):
  every point selected by the inversion method on any `p ∈ P` (not necessarily a border point)
  is a border point of `P`.
* `Papers.arxiv_2203_03567.borderSearch_subset_borderPoints`: soundness of Algorithm 2.
* `Papers.arxiv_2203_03567.isBichromaticWallPair_of_mst_edge`: every bichromatic edge of a
  Euclidean MST of `P` defines a bichromatic Voronoi wall (and hence both endpoints are border
  points).
* `Papers.arxiv_2203_03567.openClassRegion_borderPoints_eq`,
  `Papers.arxiv_2203_03567.borderPoints_preserves_classification`: reducing `P` to its border
  points `K` preserves every open class region and every unambiguous query classification.
-/

public section

namespace Papers.arxiv_2203_03567

section ReachabilityAndAlgorithms

variable {d : ℕ} {C : Type*}

/-- Single step in the directed inversion graph: `q` is returned by the inversion method on `p`. -/
def InversionStep (P : Finset (Point d)) (l : Point d → C) (p q : Point d) : Prop :=
  q ∈ inversionNeighbors P l p 1

/-- Reflexive-transitive reachability in the inversion graph (`≥ 0` calls). -/
def InversionReachable (P : Finset (Point d)) (l : Point d → C) (p q : Point d) : Prop :=
  Relation.ReflTransGen (InversionStep P l) p q

/-- Positive-length reachability in the inversion graph (`≥ 1` calls). -/
def InversionReachablePos (P : Finset (Point d)) (l : Point d → C) (p q : Point d) : Prop :=
  Relation.TransGen (InversionStep P l) p q

/-- A set `R` of points is closed under the inversion method if `E_p ⊆ R` for all `p ∈ R`. -/
def IsInversionClosed (P : Finset (Point d)) (l : Point d → C) (R : Finset (Point d)) : Prop :=
  ∀ p ∈ R, inversionNeighbors P l p 1 ⊆ R

/-- Characterization of `InversionStep`. -/
theorem inversionStep_iff {P : Finset (Point d)} {l : Point d → C} {p q : Point d} :
    InversionStep P l p q ↔ q ∈ inversionNeighbors P l p 1 :=
  Iff.rfl

/-- Characterization of `InversionReachable`. -/
theorem inversionReachable_iff {P : Finset (Point d)} {l : Point d → C} {p q : Point d} :
    InversionReachable P l p q ↔ Relation.ReflTransGen (InversionStep P l) p q :=
  Iff.rfl

/-- Characterization of `InversionReachablePos`. -/
theorem inversionReachablePos_iff {P : Finset (Point d)} {l : Point d → C} {p q : Point d} :
    InversionReachablePos P l p q ↔ Relation.TransGen (InversionStep P l) p q :=
  Iff.rfl

/-- Characterization of `IsInversionClosed`. -/
theorem isInversionClosed_iff {P : Finset (Point d)} {l : Point d → C} {R : Finset (Point d)} :
    IsInversionClosed P l R ↔ ∀ p ∈ R, inversionNeighbors P l p 1 ⊆ R :=
  Iff.rfl

/-- Worklist exploration loop shared by Algorithm 1 and Algorithm 2: given ambient training set
`(P, l)`, initial seed set `seedSet`, current discovered set `R`, and already processed set
`visited`, repeatedly selects an unprocessed point `p ∈ ((seedSet ∪ R) ∩ (seedSet ∪ P)) \ visited`,
runs the inversion method on `p` to obtain `E_p`, adds `E_p` to `R`, and marks `p` visited.
Returns `(R_final, visited_final)`. -/
noncomputable def borderSearchLoop (P : Finset (Point d)) (l : Point d → C)
    (seedSet : Finset (Point d)) (R visited : Finset (Point d)) :
    Finset (Point d) × Finset (Point d) :=
  by
    classical
    let U : Finset (Point d) := seedSet ∪ P
    let frontier : Finset (Point d) := ((seedSet ∪ R) ∩ U) \ visited
    exact if hne : frontier.Nonempty then
      let p : Point d := hne.choose
      borderSearchLoop P l seedSet (R ∪ inversionNeighbors P l p 1) (insert p visited)
    else
      (R, visited)
termination_by
  by
    classical
    exact ((seedSet ∪ P) \ visited).card
decreasing_by
  classical
  have hp_mem : hne.choose ∈ ((seedSet ∪ R) ∩ (seedSet ∪ P)) \ visited := hne.choose_spec
  have hpU : hne.choose ∈ seedSet ∪ P := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp_mem).1).2
  have hpV : hne.choose ∉ visited := (Finset.mem_sdiff.mp hp_mem).2
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    exact ⟨hx.1, fun h ↦ hx.2 (Finset.mem_insert_of_mem h)⟩
  · intro heq
    have h1 : hne.choose ∈ (seedSet ∪ P) \ visited := Finset.mem_sdiff.mpr ⟨hpU, hpV⟩
    rw [← heq] at h1
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_self _ _)

/-- Final `(R, visited)` state of **Algorithm 2** (`alg:all-border-mine`) starting from seed `s`. -/
noncomputable def borderSearchState (P : Finset (Point d)) (l : Point d → C) (s : Point d) :
    Finset (Point d) × Finset (Point d) :=
  borderSearchLoop P l {s} ∅ ∅

/-- Output set `R` of **Algorithm 2** (`alg:all-border-mine`, `main.tex:241-258`) on `(P, l)`
starting from seed point `s`. -/
noncomputable def borderSearch (P : Finset (Point d)) (l : Point d → C) (s : Point d) :
    Finset (Point d) :=
  (borderSearchState P l s).1

/-- Exact set of points on which Algorithm 2 invokes the inversion method. -/
noncomputable def borderSearchVisited (P : Finset (Point d)) (l : Point d → C) (s : Point d) :
    Finset (Point d) :=
  (borderSearchState P l s).2

/-- Final `(R, visited)` state of **Algorithm 1** (`alg:all-border-eppstein`) starting from an
initial border-point set `R₀`. -/
noncomputable def eppsteinSearchState (P : Finset (Point d)) (l : Point d → C)
    (R₀ : Finset (Point d)) : Finset (Point d) × Finset (Point d) :=
  borderSearchLoop P l R₀ R₀ ∅

/-- Output set `R` of **Algorithm 1** (`alg:all-border-eppstein`, `main.tex:197-214`) starting
from an initial set `R₀`. -/
noncomputable def eppsteinBorderSearch (P : Finset (Point d)) (l : Point d → C)
    (R₀ : Finset (Point d)) : Finset (Point d) :=
  (eppsteinSearchState P l R₀).1

private theorem inversionNeighbors_subset_P (P : Finset (Point d)) (l : Point d → C)
    (p : Point d) (R : ℝ) : inversionNeighbors P l p R ⊆ P := by
  intro q hq
  exact (mem_otherClassSubset_iff.mp (inversionNeighbors_subset_otherClassSubset P l p R hq)).1

/-- Complete invariant characterization of `borderSearchLoop`: starting from any valid state
`(R, visited)` with `R ⊆ P`, `visited ⊆ seedSet ∪ R`, `visited` already expanded into `R`, and
every point of `R` either in `R_init` or positively reachable from `seedSet ∪ R_init`, the loop
terminates at `(R_out, vis_out)` where `R_out` is the exact set of points in `R_init` or positively
reachable from `seedSet ∪ R_init`, and `vis_out = seedSet ∪ R_out`. -/
private theorem borderSearchLoop_spec (P : Finset (Point d)) (l : Point d → C)
    (seedSet R_init : Finset (Point d)) :
    ∀ n : ℕ, ∀ R visited : Finset (Point d),
      (by classical exact ((seedSet ∪ P) \ visited).card) = n →
      R ⊆ P →
      R_init ⊆ R →
      visited ⊆ seedSet ∪ R →
      (∀ p ∈ visited, inversionNeighbors P l p 1 ⊆ R) →
      (∀ q ∈ R, q ∈ R_init ∨ ∃ a ∈ seedSet ∪ R_init, InversionReachablePos P l a q) →
      let res := borderSearchLoop P l seedSet R visited
      res.1 ⊆ P ∧
      res.2 = seedSet ∪ res.1 ∧
      (∀ p ∈ res.2, inversionNeighbors P l p 1 ⊆ res.1) ∧
      (∀ q, q ∈ res.1 ↔ q ∈ R_init ∨ ∃ a ∈ seedSet ∪ R_init, InversionReachablePos P l a q) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R visited hcard hRP hRinit hvis_sub hvis_closed hreach
    unfold borderSearchLoop
    let U : Finset (Point d) := seedSet ∪ P
    let frontier : Finset (Point d) := ((seedSet ∪ R) ∩ U) \ visited
    have hsubU : seedSet ∪ R ⊆ U := Finset.union_subset_union_right hRP
    have hinter : (seedSet ∪ R) ∩ U = seedSet ∪ R := Finset.inter_eq_left.mpr hsubU
    by_cases hne : frontier.Nonempty
    · simp only [frontier, U] at hne
      simp only [hne, ↓reduceDIte]
      let p : Point d := hne.choose
      have hp_mem : p ∈ ((seedSet ∪ R) ∩ (seedSet ∪ P)) \ visited := hne.choose_spec
      have hp_sr : p ∈ seedSet ∪ R := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp_mem).1).1
      have hpU : p ∈ seedSet ∪ P := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp_mem).1).2
      have hpV : p ∉ visited := (Finset.mem_sdiff.mp hp_mem).2
      let R' : Finset (Point d) := R ∪ inversionNeighbors P l p 1
      let vis' : Finset (Point d) := insert p visited
      have hcard_lt : ((seedSet ∪ P) \ vis').card < n := by
        rw [← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
        · rw [Finset.mem_sdiff] at hx ⊢
          exact ⟨hx.1, fun h ↦ hx.2 (Finset.mem_insert_of_mem h)⟩
        · have h1 : p ∈ (seedSet ∪ P) \ visited := Finset.mem_sdiff.mpr ⟨hpU, hpV⟩
          rw [← heq] at h1
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_insert_self _ _)
      have hR'P : R' ⊆ P := Finset.union_subset hRP (inversionNeighbors_subset_P P l p 1)
      have hRinit' : R_init ⊆ R' := hRinit.trans Finset.subset_union_left
      have hvis_sub' : vis' ⊆ seedSet ∪ R' := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxV
        · exact Finset.union_subset_union_right Finset.subset_union_left hp_sr
        · exact Finset.union_subset_union_right Finset.subset_union_left (hvis_sub hxV)
      have hvis_closed' : ∀ x ∈ vis', inversionNeighbors P l x 1 ⊆ R' := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxV
        · exact Finset.subset_union_right
        · exact (hvis_closed x hxV).trans Finset.subset_union_left
      have hreach' : ∀ q ∈ R',
          q ∈ R_init ∨ ∃ a ∈ seedSet ∪ R_init, InversionReachablePos P l a q := by
        intro q hq
        rcases Finset.mem_union.mp hq with hqR | hqE
        · exact hreach q hqR
        · right
          have hstep : InversionStep P l p q := hqE
          rcases Finset.mem_union.mp hp_sr with hpS | hpR
          · exact ⟨p, Finset.mem_union_left _ hpS, Relation.TransGen.single hstep⟩
          · rcases hreach p hpR with hpI | ⟨a, ha, hap⟩
            · exact ⟨p, Finset.mem_union_right _ hpI, Relation.TransGen.single hstep⟩
            · exact ⟨a, ha, Relation.TransGen.tail hap hstep⟩
      exact ih ((seedSet ∪ P) \ vis').card hcard_lt R' vis' rfl
        hR'P hRinit' hvis_sub' hvis_closed' hreach'
    · simp only [frontier, U] at hne
      simp only [hne, ↓reduceDIte]
      have hsr_sub_vis : seedSet ∪ R ⊆ visited := by
        intro x hx
        by_contra hxV
        apply hne
        exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hx, hsubU hx⟩, hxV⟩⟩
      have hvis_eq : visited = seedSet ∪ R := Finset.Subset.antisymm hvis_sub hsr_sub_vis
      refine ⟨hRP, hvis_eq, hvis_closed, fun q ↦ ⟨hreach q, ?_⟩⟩
      rintro (hqI | ⟨a, ha, haq⟩)
      · exact hRinit hqI
      · have hstep_closed : ∀ x y, x ∈ seedSet ∪ R → InversionStep P l x y → y ∈ R :=
          fun x y hx hxy ↦ hvis_closed x (hvis_eq ▸ hx) hxy
        have hha_mem : a ∈ seedSet ∪ R := by
          rcases Finset.mem_union.mp ha with haS | haI
          · exact Finset.mem_union_left _ haS
          · exact Finset.mem_union_right _ (hRinit haI)
        induction haq with
        | single hstep => exact hstep_closed a _ hha_mem hstep
        | tail _ hstep ihq => exact hstep_closed _ _ (Finset.mem_union_right _ ihq) hstep

/-- Exact characterization of Algorithm 2's output `borderSearch P l s`: a point `q` is returned
if and only if it is reachable from the seed `s` in `≥ 1` steps of the inversion method. -/
theorem mem_borderSearch_iff {P : Finset (Point d)} {l : Point d → C} {s q : Point d} :
    q ∈ borderSearch P l s ↔ InversionReachablePos P l s q := by
  classical
  have hspec := borderSearchLoop_spec P l {s} ∅ (({s} ∪ P) \ ∅).card ∅ ∅ rfl
    (Finset.empty_subset _) (Finset.empty_subset _) (Finset.empty_subset _)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
  have hiff := hspec.2.2.2 q
  simpa only [borderSearch, borderSearchState, Finset.notMem_empty, false_or, Finset.union_empty,
    Finset.mem_singleton, exists_eq_left] using hiff

/-- Exact characterization of Algorithm 2's visited set: Algorithm 2 calls the inversion method
precisely on `insert s (borderSearch P l s)`. -/
theorem borderSearchVisited_eq (P : Finset (Point d)) (l : Point d → C) (s : Point d) :
    borderSearchVisited P l s = insert s (borderSearch P l s) := by
  classical
  have hspec := borderSearchLoop_spec P l {s} ∅ (({s} ∪ P) \ ∅).card ∅ ∅ rfl
    (Finset.empty_subset _) (Finset.empty_subset _) (Finset.empty_subset _)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
  simpa only [borderSearchVisited, borderSearch, borderSearchState, Finset.singleton_union]
    using hspec.2.1

/-- Algorithm 2's output is closed under the inversion method. -/
theorem isInversionClosed_borderSearch (P : Finset (Point d)) (l : Point d → C) (s : Point d) :
    IsInversionClosed P l (borderSearch P l s) := by
  intro p hp q hq
  rw [mem_borderSearch_iff] at hp ⊢
  exact Relation.TransGen.tail hp hq

/-- Algorithm 2 selects every point in `inversionNeighbors P l s 1`. -/
theorem inversionNeighbors_seed_subset_borderSearch (P : Finset (Point d)) (l : Point d → C)
    (s : Point d) : inversionNeighbors P l s 1 ⊆ borderSearch P l s := by
  intro q hq
  rw [mem_borderSearch_iff]
  exact Relation.TransGen.single hq

/-- Exact characterization of Algorithm 1's output `eppsteinBorderSearch P l R₀` for `R₀ ⊆ P`:
a point `q` is returned iff it is reachable in `≥ 0` inversion steps from some `a ∈ R₀`. -/
theorem mem_eppsteinBorderSearch_iff {P : Finset (Point d)} {l : Point d → C}
    {R₀ : Finset (Point d)} (hR₀P : R₀ ⊆ P) {q : Point d} :
    q ∈ eppsteinBorderSearch P l R₀ ↔ ∃ a ∈ R₀, InversionReachable P l a q := by
  classical
  have hspec := borderSearchLoop_spec P l R₀ R₀ ((R₀ ∪ P) \ ∅).card R₀ ∅ rfl
    hR₀P Finset.Subset.rfl (Finset.empty_subset _)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) (fun _ hq ↦ Or.inl hq)
  have hiff := hspec.2.2.2 q
  simp only [Finset.union_idempotent] at hiff
  change q ∈ (borderSearchLoop P l R₀ R₀ ∅).1 ↔ ∃ a ∈ R₀, InversionReachable P l a q
  rw [hiff]
  constructor
  · rintro (hq | ⟨a, ha, haq⟩)
    · exact ⟨q, hq, Relation.ReflTransGen.refl⟩
    · exact ⟨a, ha, Relation.TransGen.to_reflTransGen haq⟩
  · rintro ⟨a, ha, haq⟩
    rcases Relation.ReflTransGen.cases_head haq with rfl | ⟨b, hab, hbq⟩
    · exact Or.inl ha
    · exact Or.inr ⟨a, ha, Relation.TransGen.head' hab hbq⟩

/-- Algorithm 1's output is closed under the inversion method (for `R₀ ⊆ P`). -/
theorem isInversionClosed_eppsteinBorderSearch {P : Finset (Point d)} {l : Point d → C}
    {R₀ : Finset (Point d)} (hR₀P : R₀ ⊆ P) :
    IsInversionClosed P l (eppsteinBorderSearch P l R₀) := by
  intro p hp q hq
  rw [mem_eppsteinBorderSearch_iff hR₀P] at hp ⊢
  obtain ⟨a, ha, hap⟩ := hp
  exact ⟨a, ha, Relation.ReflTransGen.tail hap hq⟩

end ReachabilityAndAlgorithms

section Lemma1AndSoundness

variable {d : ℕ} {C : Type*}

/-- **Lemma 1** (`lemma:seed`, `arXiv:2203.03567` `main.tex:298-308`):
Let `p ∈ P` be any point of the training set (not necessarily a border point). Then every point
`q` selected using the inversion method on `p` (with any nonzero inversion radius `R ≠ 0`) is a
border point of `P`. -/
theorem lemma_seed {P : Finset (Point d)} {l : Point d → C} {p q : Point d} {R : ℝ}
    (hpP : p ∈ P) (hR : R ≠ 0) (hq : q ∈ inversionNeighbors P l p R) :
    IsBorderPoint P l q := by
  obtain ⟨hqO, r, hrq, hrstr⟩ := (mem_inversionNeighbors_iff hR).mp hq
  obtain ⟨hqP, hqne⟩ := mem_otherClassSubset_iff.mp hqO
  -- Shrink the ball `B(r, dist r q)` toward `q` until it hits `classSubset P l (l p)`.
  obtain ⟨x_star, hx_starA, hwall, _, _⟩ :=
    exists_wall_of_ball_shrink (P := P) (A := classSubset P l (l p)) (q := q) (r := r)
      (by intro x hx; exact (mem_classSubset_iff.mp hx).1)
      hqP
      (fun h ↦ hqne (mem_classSubset_iff.mp h).2)
      (fun x hxP hxA hxq ↦ by
        have hxO : x ∈ otherClassSubset P l p :=
          mem_otherClassSubset_iff.mpr ⟨hxP, fun hc ↦ hxA (mem_classSubset_iff.mpr ⟨hxP, hc⟩)⟩
        exact (hrq ▸ hrstr x hxO hxq).le)
      ⟨p, mem_classSubset_iff.mpr ⟨hpP, rfl⟩, hrq.symm.le⟩
      (Or.inr fun x hxP hxA hxq ↦ by
        have hxO : x ∈ otherClassSubset P l p :=
          mem_otherClassSubset_iff.mpr ⟨hxP, fun hc ↦ hxA (mem_classSubset_iff.mpr ⟨hxP, hc⟩)⟩
        exact hrq ▸ hrstr x hxO hxq)
  have hx_col : l x_star = l p := (mem_classSubset_iff.mp hx_starA).2
  exact isBorderPoint_iff.mpr ⟨x_star, isBichromaticWallPair_iff.mpr ⟨hwall, hx_col ▸ hqne⟩⟩

/-- **Soundness of Algorithm 2**: starting from any seed point `s ∈ P`, every point returned by
Algorithm 2 is a border point of `P`. -/
theorem borderSearch_subset_borderPoints {P : Finset (Point d)} {l : Point d → C}
    {s : Point d} (hsP : s ∈ P) :
    borderSearch P l s ⊆ borderPoints P l := by
  intro q hq
  rw [mem_borderPoints_iff]
  rw [mem_borderSearch_iff] at hq
  induction hq with
  | single hstep => exact lemma_seed hsP one_ne_zero hstep
  | tail hprev hstep ih =>
    have hmidP : _ ∈ P := borderPoints_subset (mem_borderPoints_iff.mpr ih)
    exact lemma_seed hmidP one_ne_zero hstep

private theorem dist_sq_add_dist_sq_midpoint (x a b : Point d) :
    dist x a ^ 2 + dist x b ^ 2 =
      2 * dist ((1 / 2 : ℝ) • (a + b)) x ^ 2 + (1 / 2 : ℝ) * dist a b ^ 2 := by
  let m : Point d := (1 / 2 : ℝ) • (a + b)
  have h1 : x - a = (x - m) + (1 / 2 : ℝ) • (b - a) := by
    simp only [m, smul_add, smul_sub]; module
  have h2 : x - b = (x - m) - (1 / 2 : ℝ) • (b - a) := by
    simp only [m, smul_add, smul_sub]; module
  change dist x a ^ 2 + dist x b ^ 2 = 2 * dist m x ^ 2 + (1 / 2 : ℝ) * dist a b ^ 2
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2,
    norm_add_sq_real (x - m), norm_sub_sq_real (x - m), norm_smul,
    Real.norm_of_nonneg (by norm_num), norm_sub_rev m x, norm_sub_rev b a]
  ring

/-- **Boundary preservation of border points** (Section 1, `main.tex:174, 180`):
for any non-monochromatic training set `(P, l)`, reducing `P` to its set of border points
`K = borderPoints P l` preserves every open class region identically. -/
theorem openClassRegion_borderPoints_eq {P : Finset (Point d)} {l : Point d → C}
    (hnm : NonMonochromatic P l) (c : C) :
    openClassRegion (borderPoints P l) l c = openClassRegion P l c := by
  classical
  ext q
  rw [mem_openClassRegion_iff, mem_openClassRegion_iff]
  constructor
  · rintro ⟨p, hpK, hpc, hlt⟩
    -- Prove by contradiction: if `q` is not in `openClassRegion P l c`, then some `y ∈ P \ P_c`
    -- is at distance `≤ dist q x` for all `x ∈ P_c`. Let `y` be a nearest neighbor of `q` in `P`
    -- of class `≠ c` (or even simpler: take `y ∈ nearestEnemies P l c q`).
    by_contra hnot
    push Not at hnot
    obtain ⟨y_star, hy_star⟩ := nearestEnemies_nonempty hnm c q
    obtain ⟨hyP, hyne, hymin⟩ := mem_nearestEnemies_iff.mp hy_star
    have hpP : p ∈ P := borderPoints_subset hpK
    have hp_le : ∃ y ∈ P, l y ≠ c ∧ dist q y ≤ dist q p := hnot p hpP hpc
    obtain ⟨y0, hy0P, hy0ne, hy0le⟩ := hp_le
    have hy_le_p : dist q y_star ≤ dist q p := (hymin y0 hy0P hy0ne).trans hy0le
    -- Every `x ∈ P_c` has `dist q y_star ≤ dist q x`.
    have hy_le_Pc : ∀ x ∈ P, l x = c → dist q y_star ≤ dist q x := fun x hxP hxc ↦ by
      obtain ⟨y', hy'P, hy'ne, hy'le⟩ := hnot x hxP hxc
      exact (hymin y' hy'P hy'ne).trans hy'le
    have hy_min_P : ∀ x ∈ P, dist q y_star ≤ dist q x := fun x hxP ↦ by
      by_cases hxc : l x = c
      · exact hy_le_Pc x hxP hxc
      · exact hymin x hxP hxc
    obtain ⟨p_min, hp_minC, hp_min_le⟩ :=
      (classSubset P l c).exists_min_image (fun x ↦ dist q x)
        ⟨p, mem_classSubset_iff.mpr ⟨hpP, hpc⟩⟩
    have hp_minP : p_min ∈ P := (mem_classSubset_iff.mp hp_minC).1
    have hp_min_col : l p_min = c := (mem_classSubset_iff.mp hp_minC).2
    have hy_le_pmin : dist q y_star ≤ dist q p_min := hy_le_Pc p_min hp_minP hp_min_col
    rcases lt_or_eq_of_le hy_le_pmin with hlt_y | heq_y
    · -- `y_star` is strictly inside `B(q, dist q p_min)` and all of `P_c` is outside/on it!
      obtain ⟨z_star, hzA, hwall, _, hz_lt⟩ :=
        exists_wall_of_ball_shrink (P := P) (A := P.filter fun x ↦ l x ≠ c)
          (q := p_min) (r := q)
          (Finset.filter_subset _ _) hp_minP
          (fun h ↦ (Finset.mem_filter.mp h).2 hp_min_col)
          (fun x hxP hxA _ ↦ by
            have hxc : l x = c := by
              by_contra hne
              exact hxA (Finset.mem_filter.mpr ⟨hxP, hne⟩)
            exact hp_min_le x (mem_classSubset_iff.mpr ⟨hxP, hxc⟩))
          ⟨y_star, Finset.mem_filter.mpr ⟨hyP, hyne⟩, hlt_y.le⟩
          (Or.inl ⟨y_star, Finset.mem_filter.mpr ⟨hyP, hyne⟩, hlt_y⟩)
      have hzne : l z_star ≠ c := (Finset.mem_filter.mp hzA).2
      have hzK : z_star ∈ borderPoints P l :=
        mem_borderPoints_iff.mpr (isBorderPoint_iff.mpr
          ⟨p_min, isBichromaticWallPair_iff.mpr ⟨hwall.symm, hp_min_col ▸ hzne⟩⟩)
      have hz_lt_pmin : dist q z_star < dist q p_min :=
        hz_lt ⟨y_star, Finset.mem_filter.mpr ⟨hyP, hyne⟩, hlt_y⟩
      have hpmin_le_p : dist q p_min ≤ dist q p := hp_min_le p (mem_classSubset_iff.mpr ⟨hpP, hpc⟩)
      exact (hlt z_star hzK hzne).not_ge (hz_lt_pmin.le.trans hpmin_le_p)
    · -- `dist q y_star = dist q p_min`: choose `(a, b) ∈ S_c ×ˢ S_e` on the empty sphere
      -- minimizing `dist a b`, then perturb `q` slightly toward `(a + b) / 2`.
      classical
      let S_c : Finset (Point d) := P.filter fun x ↦ l x = c ∧ dist q x = dist q y_star
      let S_e : Finset (Point d) := P.filter fun x ↦ l x ≠ c ∧ dist q x = dist q y_star
      have hSc_ne : S_c.Nonempty := ⟨p_min, Finset.mem_filter.mpr ⟨hp_minP, hp_min_col, heq_y.symm⟩⟩
      have hSe_ne : S_e.Nonempty := ⟨y_star, Finset.mem_filter.mpr ⟨hyP, hyne, rfl⟩⟩
      obtain ⟨ab, hab_mem, hab_min⟩ :=
        (S_c ×ˢ S_e).exists_min_image (fun pair ↦ dist pair.1 pair.2) (hSc_ne.product hSe_ne)
      have ha_mem := Finset.mem_filter.mp (Finset.mem_product.mp hab_mem).1
      have hb_mem := Finset.mem_filter.mp (Finset.mem_product.mp hab_mem).2
      have haP : ab.1 ∈ P := ha_mem.1
      have hac : l ab.1 = c := ha_mem.2.1
      have hadist : dist q ab.1 = dist q y_star := ha_mem.2.2
      have hbP : ab.2 ∈ P := hb_mem.1
      have hbne : l ab.2 ≠ c := hb_mem.2.1
      have hbdist : dist q ab.2 = dist q y_star := hb_mem.2.2
      have hab_ne : ab.1 ≠ ab.2 := fun h ↦ hbne (h ▸ hac)
      -- By the parallelogram law and minimality of `dist ab.1 ab.2`, the closed diametral ball
      -- of `(ab.1, ab.2)` avoids all other sphere points.
      let m : Point d := (1 / 2 : ℝ) • (ab.1 + ab.2)
      have hm_eq : dist m ab.1 = dist m ab.2 := by
        rw [dist_eq_norm, dist_eq_norm]
        have h1 : m - ab.1 = (1 / 2 : ℝ) • (ab.2 - ab.1) := by
          simp only [m, smul_add, smul_sub]; module
        have h2 : m - ab.2 = -((1 / 2 : ℝ) • (ab.2 - ab.1)) := by
          simp only [m, smul_add, smul_sub]; module
        rw [h1, h2, norm_neg]
      have hm_sphere_strict : ∀ x ∈ P, dist q x = dist q y_star → x ≠ ab.1 → x ≠ ab.2 →
          dist m ab.1 ^ 2 < dist m x ^ 2 := by
        intro x hxP hxd hxa hxb
        by_contra hle
        push Not at hle
        have hpara : dist x ab.1 ^ 2 + dist x ab.2 ^ 2 =
            2 * dist m x ^ 2 + (1 / 2 : ℝ) * dist ab.1 ab.2 ^ 2 :=
          dist_sq_add_dist_sq_midpoint x ab.1 ab.2
        have hdm : dist m ab.1 ^ 2 = (1 / 4 : ℝ) * dist ab.1 ab.2 ^ 2 := by
          rw [dist_eq_norm, dist_eq_norm]
          have h1 : m - ab.1 = (1 / 2 : ℝ) • (ab.2 - ab.1) := by
            simp only [m, smul_add, smul_sub]; module
          rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev ab.2 ab.1]
          ring
        have hsum_le : dist x ab.1 ^ 2 + dist x ab.2 ^ 2 ≤ dist ab.1 ab.2 ^ 2 := by linarith
        have hpos1 : 0 < dist x ab.1 ^ 2 := sq_pos_of_pos (dist_pos.mpr hxa)
        have hpos2 : 0 < dist x ab.2 ^ 2 := sq_pos_of_pos (dist_pos.mpr hxb)
        by_cases hxc : l x = c
        · have hx_lt : dist x ab.2 < dist ab.1 ab.2 := by
            nlinarith [dist_nonneg (x := x) (y := ab.2), dist_nonneg (x := ab.1) (y := ab.2)]
          have hmem : (x, ab.2) ∈ S_c ×ˢ S_e :=
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hxP, hxc, hxd⟩,
              (Finset.mem_product.mp hab_mem).2⟩
          exact hx_lt.not_ge (hab_min (x, ab.2) hmem)
        · have hx_lt : dist ab.1 x < dist ab.1 ab.2 := by
            rw [dist_comm ab.1 x]
            nlinarith [dist_nonneg (x := x) (y := ab.1), dist_nonneg (x := ab.1) (y := ab.2)]
          have hmem : (ab.1, x) ∈ S_c ×ˢ S_e :=
            Finset.mem_product.mpr ⟨(Finset.mem_product.mp hab_mem).1,
              Finset.mem_filter.mpr ⟨hxP, hxc, hxd⟩⟩
          exact hx_lt.not_ge (hab_min (ab.1, x) hmem)
      -- Perturb `q` slightly toward `m` to get a strict bichromatic wall `(ab.1, ab.2)`!
      let T : Finset (Point d) := P.filter fun x ↦ dist q y_star < dist q x
      have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
          ∀ x ∈ T, 0 < (1 - ε) * (dist q x ^ 2 - dist q ab.1 ^ 2) +
            ε * (dist m x ^ 2 - dist m ab.1 ^ 2) := by
        by_cases hT : T.Nonempty
        · let g : Point d → ℝ := fun x ↦
            (dist q x ^ 2 - dist q ab.1 ^ 2) /
              (|dist q x ^ 2 - dist q ab.1 ^ 2| + |dist m x ^ 2 - dist m ab.1 ^ 2| + 1)
          obtain ⟨y, hyT, hymin_g⟩ := T.exists_min_image g hT
          have hg_pos : ∀ x ∈ T, 0 < g x := fun x hxT ↦ by
            have hlt : dist q ab.1 < dist q x := hadist.symm ▸ (Finset.mem_filter.mp hxT).2
            have hnum : 0 < dist q x ^ 2 - dist q ab.1 ^ 2 := by
              linarith [(dist_lt_dist_iff_sq q x ab.1).mp hlt]
            exact div_pos hnum (by positivity)
          have hg_lt1 : g y < 1 := by
            have hlt : dist q ab.1 < dist q y := hadist.symm ▸ (Finset.mem_filter.mp hyT).2
            have hnum : 0 < dist q y ^ 2 - dist q ab.1 ^ 2 := by
              linarith [(dist_lt_dist_iff_sq q y ab.1).mp hlt]
            rw [div_lt_one (by positivity)]
            linarith [le_abs_self (dist q y ^ 2 - dist q ab.1 ^ 2),
              abs_nonneg (dist m y ^ 2 - dist m ab.1 ^ 2)]
          refine ⟨g y / 2, by linarith [hg_pos y hyT], by linarith, fun x hxT ↦ ?_⟩
          have hε_lt : g y / 2 < g x := by linarith [hymin_g x hxT, hg_pos y hyT]
          have hden : 0 < |dist q x ^ 2 - dist q ab.1 ^ 2| +
              |dist m x ^ 2 - dist m ab.1 ^ 2| + 1 := by positivity
          have hmul := (lt_div_iff₀ hden).mp hε_lt
          have hεpos : 0 < g y / 2 := by linarith [hg_pos y hyT]
          have h1 : (g y / 2) * (dist q x ^ 2 - dist q ab.1 ^ 2) ≤
              (g y / 2) * |dist q x ^ 2 - dist q ab.1 ^ 2| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hεpos.le
          have h2 : -(g y / 2) * (dist m x ^ 2 - dist m ab.1 ^ 2) ≤
              (g y / 2) * |dist m x ^ 2 - dist m ab.1 ^ 2| := by
            have := neg_le_abs (dist m x ^ 2 - dist m ab.1 ^ 2)
            nlinarith
          nlinarith
        · exact ⟨1 / 2, by norm_num, by norm_num, fun x hxT ↦ absurd ⟨x, hxT⟩ hT⟩
      obtain ⟨ε, hε0, hε1, hεT⟩ := hε_exists
      let q' : Point d := (1 - ε) • q + ε • m
      have hwall_ab : IsVoronoiWallPair P ab.1 ab.2 := by
        refine isVoronoiWallPair_iff.mpr ⟨haP, hbP, hab_ne, q', ?_, ?_⟩
        · rw [dist_eq_dist_iff_sq]
          have h0 := dist_sq_sub_dist_sq_combo q m ab.2 ab.1 ε
          rw [hadist, hbdist, ← hm_eq] at h0
          linarith
        · intro x hxP hxa hxb
          rw [dist_lt_dist_iff_sq]
          have h0 := dist_sq_sub_dist_sq_combo q m x ab.1 ε
          rcases lt_or_eq_of_le (hy_min_P x hxP) with hlt_x | heq_x
          · linarith [hεT x (Finset.mem_filter.mpr ⟨hxP, hlt_x⟩)]
          · have hm_lt := hm_sphere_strict x hxP heq_x.symm hxa hxb
            rw [hadist, ← heq_x] at h0
            nlinarith
      have hbK : ab.2 ∈ borderPoints P l :=
        mem_borderPoints_iff.mpr (isBorderPoint_iff.mpr
          ⟨ab.1, isBichromaticWallPair_iff.mpr ⟨hwall_ab.symm, hac ▸ hbne⟩⟩)
      have hbp : dist q ab.2 ≤ dist q p := hbdist.le.trans hy_le_p
      exact (hlt ab.2 hbK hbne).not_ge hbp
  · rintro ⟨p, hpP, hpc, hlt⟩
    obtain ⟨y_star, hy_star⟩ := nearestEnemies_nonempty hnm c q
    obtain ⟨hyP, hyne, hymin⟩ := mem_nearestEnemies_iff.mp hy_star
    have hp_lt_y : dist q p < dist q y_star := hlt y_star hyP hyne
    -- Shrink `B(q, dist q y_star)` toward `y_star` to hit a border point `x_star` of class `c`
    -- strictly inside `B(q, dist q y_star)`.
    obtain ⟨x_star, hxA, hwall, _, hx_lt⟩ :=
      exists_wall_of_ball_shrink (P := P) (A := classSubset P l c) (q := y_star) (r := q)
        (fun x hx ↦ (mem_classSubset_iff.mp hx).1) hyP
        (fun h ↦ hyne (mem_classSubset_iff.mp h).2)
        (fun x hxP hxA _ ↦ by
          have hxne : l x ≠ c := fun hc ↦ hxA (mem_classSubset_iff.mpr ⟨hxP, hc⟩)
          exact hymin x hxP hxne)
        ⟨p, mem_classSubset_iff.mpr ⟨hpP, hpc⟩, hp_lt_y.le⟩
        (Or.inl ⟨p, mem_classSubset_iff.mpr ⟨hpP, hpc⟩, hp_lt_y⟩)
    have hxc : l x_star = c := (mem_classSubset_iff.mp hxA).2
    have hxK : x_star ∈ borderPoints P l :=
      mem_borderPoints_iff.mpr (isBorderPoint_iff.mpr
        ⟨y_star, isBichromaticWallPair_iff.mpr ⟨hwall.symm, hxc ▸ hyne.symm⟩⟩)
    have hx_lt_y : dist q x_star < dist q y_star :=
      hx_lt ⟨p, mem_classSubset_iff.mpr ⟨hpP, hpc⟩, hp_lt_y⟩
    refine ⟨x_star, hxK, hxc, fun y hyK hyne' ↦ ?_⟩
    exact hx_lt_y.trans_le (hymin y (borderPoints_subset hyK) hyne')

/-- For a non-monochromatic training set `(P, l)`, `borderPoints P l` is nonempty. -/
theorem borderPoints_nonempty {P : Finset (Point d)} {l : Point d → C}
    (hnm : NonMonochromatic P l) : (borderPoints P l).Nonempty := by
  obtain ⟨x, hxP, _⟩ := nonMonochromatic_iff.mp hnm
  obtain ⟨q, hq⟩ := inversionNeighbors_nonempty hnm x one_ne_zero
  exact ⟨q, mem_borderPoints_iff.mpr (lemma_seed hxP one_ne_zero hq)⟩

/-- Classification preservation theorem (Section 1): for any non-monochromatic training set
`(P, l)`, if every nearest neighbor of a query point `q` in `P` has class `c`, then every
nearest neighbor of `q` in `borderPoints P l` also has class `c`. -/
theorem borderPoints_preserves_classification {P : Finset (Point d)} {l : Point d → C}
    (hnm : NonMonochromatic P l) {c : C} {q : Point d}
    (hq : ∀ x ∈ nearestNeighbors P q, l x = c) :
    ∀ x ∈ nearestNeighbors (borderPoints P l) q, l x = c := by
  have hPne : P.Nonempty := by
    obtain ⟨x, hxP, _⟩ := nonMonochromatic_iff.mp hnm
    exact ⟨x, hxP⟩
  have hqreg : q ∈ openClassRegion P l c :=
    (mem_openClassRegion_iff_forall_nearestNeighbors hPne).mpr hq
  rw [← openClassRegion_borderPoints_eq hnm c] at hqreg
  exact (mem_openClassRegion_iff_forall_nearestNeighbors (borderPoints_nonempty hnm)).mp hqreg

end Lemma1AndSoundness

section EuclideanMST

variable {d : ℕ} {C : Type*}

/-- Euclidean length of an undirected edge `e ∈ Sym2 P`. -/
noncomputable def mstEdgeDist {P : Finset (Point d)} (e : Sym2 P) : ℝ :=
  Sym2.lift ⟨fun x y ↦ dist x.1 y.1, fun x y ↦ dist_comm x.1 y.1⟩ e

/-- Total Euclidean weight of a spanning graph on `P`. -/
noncomputable def mstWeight {P : Finset (Point d)} (G : SimpleGraph P) : ℝ :=
  by
    classical
    exact ∑ e ∈ G.edgeFinset, mstEdgeDist e

/-- `T` is a Euclidean Minimum Spanning Tree (MST) of `P` if `T` is a spanning tree on `P`
minimizing total Euclidean edge length among all spanning trees on `P`. -/
def IsEuclideanMST (P : Finset (Point d)) (T : SimpleGraph P) : Prop :=
  T.IsTree ∧ ∀ T' : SimpleGraph P, T'.IsTree → mstWeight T ≤ mstWeight T'

/-- Semantic characterization of `IsEuclideanMST`. -/
theorem isEuclideanMST_iff {P : Finset (Point d)} {T : SimpleGraph P} :
    IsEuclideanMST P T ↔
      T.IsTree ∧ ∀ T' : SimpleGraph P, T'.IsTree → mstWeight T ≤ mstWeight T' :=
  Iff.rfl

/-- Every nonempty finite point set `P ⊂ ℝ^d` admits a Euclidean Minimum Spanning Tree. -/
theorem exists_isEuclideanMST {P : Finset (Point d)} (hP : P.Nonempty) :
    ∃ T : SimpleGraph P, IsEuclideanMST P T := by
  classical
  obtain ⟨r0, hr0⟩ := hP
  let r : P := ⟨r0, hr0⟩
  -- Construct a spanning star tree rooted at `r`.
  let S : SimpleGraph P :=
    { Adj := fun x y ↦ (x = r ∧ y ≠ r) ∨ (y = r ∧ x ≠ r)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩ }
  have hS_conn : S.Connected := by
    let _ : Nonempty P := ⟨r⟩
    refine SimpleGraph.Connected.mk fun a b ↦ ?_
    have hto_r : ∀ x : P, S.Reachable x r := fun x ↦ by
      by_cases hxr : x = r
      · subst hxr; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hxr⟩)
    exact (hto_r a).trans (hto_r b).symm
  have hS_acyc : S.IsAcyclic := by
    intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hnd : c.support.tail.Nodup := hc.support_nodup
    cases c with
    | nil => simp at hlen
    | @cons _ b _ h1 p1 =>
      cases p1 with
      | nil => simp at hlen
      | @cons _ c' _ h2 p2 =>
        cases p2 with
        | nil => simp at hlen
        | @cons _ e _ h3 p3 =>
          by_cases hvr : v = r
          · subst hvr
            have hbr : b ≠ r := by
              rcases h1 with ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · exact (h rfl).elim
            have hcr : c' = r := by
              rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
              · exact (hbr h).elim
              · exact h
            subst hcr
            have hmem : r ∈ p3.support := SimpleGraph.Walk.end_mem_support p3
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd
            exact hnd.2.1 hmem
          · have hbr : b = r := by
              rcases h1 with ⟨h, _⟩ | ⟨h, _⟩
              · exact (hvr h).elim
              · exact h
            subst hbr
            have hcr : c' ≠ r := by
              rcases h2 with ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · exact (h rfl).elim
            have her : e = r := by
              rcases h3 with ⟨h, _⟩ | ⟨h, _⟩
              · exact (hcr h).elim
              · exact h
            subst her
            have hmem : r ∈ p3.support := SimpleGraph.Walk.start_mem_support p3
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd
            exact hnd.1 (List.mem_cons_of_mem c' hmem)
  have hS_tree : S.IsTree := ⟨hS_conn, hS_acyc⟩
  let trees : Finset (SimpleGraph P) := Finset.univ.filter fun G : SimpleGraph P ↦ G.IsTree
  have htrees_ne : trees.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_tree⟩⟩
  obtain ⟨T, hTmem, hTmin⟩ := trees.exists_min_image mstWeight htrees_ne
  exact ⟨T, (Finset.mem_filter.mp hTmem).2,
    fun T' hT' ↦ hTmin T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'⟩)⟩

/-- The set of endpoints of all bichromatic edges of a spanning graph `T` on `P`
(Algorithm 1, line 2, `main.tex:203`). -/
noncomputable def mstBichromaticEndpoints (P : Finset (Point d)) (l : Point d → C)
    (T : SimpleGraph P) : Finset (Point d) :=
  by
    classical
    exact P.filter fun p ↦ ∃ hp : p ∈ P, ∃ q : P, T.Adj ⟨p, hp⟩ q ∧ l p ≠ l q.1

/-- Membership characterization for `mstBichromaticEndpoints`. -/
theorem mem_mstBichromaticEndpoints_iff {P : Finset (Point d)} {l : Point d → C}
    {T : SimpleGraph P} {p : Point d} :
    p ∈ mstBichromaticEndpoints P l T ↔
      ∃ hp : p ∈ P, ∃ q : P, T.Adj ⟨p, hp⟩ q ∧ l p ≠ l q.1 := by
  classical
  simp only [mstBichromaticEndpoints, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun ⟨hp, h⟩ ↦ ⟨hp, hp, h⟩⟩

/-- Every edge of a Euclidean MST of `P` has a strictly empty closed diametral ball and hence
forms a strict Voronoi wall pair (and therefore every bichromatic MST edge defines a bichromatic
Voronoi wall, so both endpoints are border points of `P`, justifying Algorithm 1 lines 1–2). -/
theorem isVoronoiWallPair_of_mst_edge {P : Finset (Point d)} {T : SimpleGraph P}
    (hMST : IsEuclideanMST P T) {u v : P} (huv : T.Adj u v) :
    IsVoronoiWallPair P u.1 v.1 := by
  classical
  have hne : u ≠ v := huv.ne
  have hne_val : u.1 ≠ v.1 := fun h ↦ hne (Subtype.ext h)
  let m : Point d := (1 / 2 : ℝ) • (u.1 + v.1)
  have hm_eq : dist m u.1 = dist m v.1 := by
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : m - u.1 = (1 / 2 : ℝ) • (v.1 - u.1) := by simp only [m, smul_add, smul_sub]; module
    have h2 : m - v.1 = -((1 / 2 : ℝ) • (v.1 - u.1)) := by simp only [m, smul_add, smul_sub]; module
    rw [h1, h2, norm_neg]
  refine isVoronoiWallPair_iff.mpr ⟨u.2, v.2, hne_val, m, hm_eq, fun x hxP hxu hxv ↦ ?_⟩
  by_contra hle
  push Not at hle
  let w : P := ⟨x, hxP⟩
  have hwu : w ≠ u := fun h ↦ hxu (congrArg Subtype.val h)
  have hwv : w ≠ v := fun h ↦ hxv (congrArg Subtype.val h)
  have hpara : dist x u.1 ^ 2 + dist x v.1 ^ 2 =
      2 * dist m x ^ 2 + (1 / 2 : ℝ) * dist u.1 v.1 ^ 2 :=
    dist_sq_add_dist_sq_midpoint x u.1 v.1
  have hdm : dist m u.1 ^ 2 = (1 / 4 : ℝ) * dist u.1 v.1 ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : m - u.1 = (1 / 2 : ℝ) • (v.1 - u.1) := by simp only [m, smul_add, smul_sub]; module
    rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev v.1 u.1]
    ring
  have hle_sq : dist m x ^ 2 ≤ dist m u.1 ^ 2 := (dist_le_dist_iff_sq m u.1 x).mp hle
  have hpos_wu : 0 < dist x u.1 ^ 2 := sq_pos_of_pos (dist_pos.mpr hxu)
  have hpos_wv : 0 < dist x v.1 ^ 2 := sq_pos_of_pos (dist_pos.mpr hxv)
  have hlt_wu : dist x u.1 < dist u.1 v.1 := by
    nlinarith [dist_nonneg (x := x) (y := u.1), dist_nonneg (x := u.1) (y := v.1)]
  have hlt_wv : dist x v.1 < dist u.1 v.1 := by
    nlinarith [dist_nonneg (x := x) (y := v.1), dist_nonneg (x := u.1) (y := v.1)]
  -- Delete edge `s(u, v)` from `T` and reconnect across the resulting cut using `w`.
  let T₀ : SimpleGraph P := T.deleteEdges {s(u, v)}
  have hbridge : T.IsBridge s(u, v) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hMST.1.isAcyclic huv
  have hnot_uv : ¬ T₀.Reachable u v := SimpleGraph.isBridge_iff.mp hbridge
  have hT₀_acyc : T₀.IsAcyclic := hMST.1.isAcyclic.anti (SimpleGraph.deleteEdges_le _)
  -- Every vertex `z` in `P` is reachable in `T₀` from either `u` or `v`.
  have hsplit_walk : ∀ {a b : P}, T.Walk a b → b = u → T₀.Reachable a u ∨ T₀.Reachable a v := by
    intro a b walk
    induction walk with
    | nil =>
      intro rfl
      exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b c hab _ ih =>
      intro hcu
      by_cases he : s(a, b) = s(u, v)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (SimpleGraph.Reachable.refl _)
        · exact Or.inr (SimpleGraph.Reachable.refl _)
      · have hab₀ : T₀.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨hab, he⟩
        rcases ih hcu with hbu | hbv
        · exact Or.inl (SimpleGraph.Adj.reachable hab₀ |>.trans hbu)
        · exact Or.inr (SimpleGraph.Adj.reachable hab₀ |>.trans hbv)
  have hsplit : ∀ z : P, T₀.Reachable z u ∨ T₀.Reachable z v := fun z ↦ by
    obtain ⟨walk⟩ := hMST.1.connected z u
    exact hsplit_walk walk rfl
  -- Helper: swap `s(u, v)` with a lighter bridge `s(w, t)` crossing the cut of `T₀`.
  have hswap : ∀ t : P, (t = u ∨ t = v) → ¬ T₀.Reachable w t → dist w.1 t.1 < dist u.1 v.1 →
      False := by
    intro t ht hnot_wt hdist_lt
    have hwt_ne : w ≠ t := fun h ↦ hnot_wt (h ▸ SimpleGraph.Reachable.refl w)
    let T' : SimpleGraph P := T₀ ⊔ SimpleGraph.edge w t
    have hT'_acyc : T'.IsAcyclic := hT₀_acyc.sup_edge_of_not_reachable hnot_wt
    let _ : Nonempty P := ⟨u⟩
    have hT'_conn : T'.Connected := by
      refine SimpleGraph.Connected.mk fun a b ↦ ?_
      have h_uv_reach : T'.Reachable u v := by
        have hwt_adj : T'.Adj w t := by simp [T', SimpleGraph.edge, hwt_ne]
        rcases ht with rfl | rfl
        · have hwv' : T₀.Reachable w v := (hsplit w).resolve_left hnot_wt
          exact (SimpleGraph.Adj.reachable hwt_adj).symm.trans (hwv'.mono le_sup_left)
        · have hwu' : T₀.Reachable w u := (hsplit w).resolve_right hnot_wt
          exact (hwu'.mono le_sup_left).symm.trans (SimpleGraph.Adj.reachable hwt_adj)
      have h_to_u : ∀ z : P, T'.Reachable z u := fun z ↦ by
        rcases hsplit z with hzu | hzv
        · exact hzu.mono le_sup_left
        · exact (hzv.mono le_sup_left).trans h_uv_reach.symm
      exact (h_to_u a).trans (h_to_u b).symm
    have hT'_tree : T'.IsTree := ⟨hT'_conn, hT'_acyc⟩
    have hwt_not_T₀ : s(w, t) ∉ T₀.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset]
      intro hadj
      exact hnot_wt hadj.reachable
    have huv_mem_T : s(u, v) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
    have hT₀_edges : T₀.edgeFinset = T.edgeFinset.erase s(u, v) := by
      ext e
      simp [T₀, SimpleGraph.mem_edgeFinset, Finset.mem_erase, and_comm]
    have hT'_edges : T'.edgeFinset = insert s(w, t) T₀.edgeFinset := by
      ext e
      simp only [T', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_sup, Set.mem_union,
        Finset.mem_insert, SimpleGraph.edgeSet_edge]
      by_cases hwt_eq : e = s(w, t)
      · subst hwt_eq
        simp [hwt_ne]
      · simp [hwt_eq]
    have hW : ∀ (G : SimpleGraph P) [Fintype G.edgeSet],
        mstWeight G = ∑ e ∈ G.edgeFinset, mstEdgeDist e := fun G _ ↦ by
      unfold mstWeight
      congr 1
      ext e
      simp [SimpleGraph.mem_edgeFinset]
    have hw_T' : mstWeight T' = mstWeight T - dist u.1 v.1 + dist w.1 t.1 := by
      rw [hW T', hW T, hT'_edges, Finset.sum_insert hwt_not_T₀, hT₀_edges]
      have hsum_erase := Finset.add_sum_erase T.edgeFinset mstEdgeDist huv_mem_T
      have hd1 : mstEdgeDist s(u, v) = dist u.1 v.1 := rfl
      have hd2 : mstEdgeDist s(w, t) = dist w.1 t.1 := rfl
      rw [hd1] at hsum_erase
      rw [hd2]
      linarith
    have hmin_le := hMST.2 T' hT'_tree
    linarith
  rcases hsplit w with hwu_r | hwv_r
  · exact hswap v (Or.inr rfl) (fun hwv_r ↦ hnot_uv (hwu_r.symm.trans hwv_r)) hlt_wv
  · exact hswap u (Or.inl rfl) (fun hwu_r ↦ hnot_uv (hwu_r.symm.trans hwv_r)) hlt_wu

/-- Every bichromatic edge of a Euclidean MST defines a bichromatic Voronoi wall. -/
theorem isBichromaticWallPair_of_mst_edge {P : Finset (Point d)} {l : Point d → C}
    {T : SimpleGraph P} (hMST : IsEuclideanMST P T) {u v : P}
    (huv : T.Adj u v) (hcol : l u.1 ≠ l v.1) :
    IsBichromaticWallPair P l u.1 v.1 :=
  isBichromaticWallPair_iff.mpr ⟨isVoronoiWallPair_of_mst_edge hMST huv, hcol⟩

/-- Every endpoint of a bichromatic edge of a Euclidean MST is a border point of `P`. -/
theorem mstBichromaticEndpoints_subset_borderPoints {P : Finset (Point d)} {l : Point d → C}
    {T : SimpleGraph P} (hMST : IsEuclideanMST P T) :
    mstBichromaticEndpoints P l T ⊆ borderPoints P l := by
  classical
  intro p hp
  obtain ⟨_, hpP, q, hadj, hcol⟩ := Finset.mem_filter.mp hp
  exact mem_borderPoints_iff.mpr
    (isBorderPoint_iff.mpr ⟨q.1, isBichromaticWallPair_of_mst_edge hMST hadj hcol⟩)

/-- If `(P, l)` is non-monochromatic, every Euclidean MST of `P` has at least one bichromatic
edge, so Algorithm 1's initialization produces a nonempty subset of border points. -/
theorem mstBichromaticEndpoints_nonempty {P : Finset (Point d)} {l : Point d → C}
    {T : SimpleGraph P} (hMST : IsEuclideanMST P T) (hnm : NonMonochromatic P l) :
    (mstBichromaticEndpoints P l T).Nonempty := by
  classical
  obtain ⟨x, hxP, y, hyP, hxy⟩ := nonMonochromatic_iff.mp hnm
  obtain ⟨walk⟩ := hMST.1.connected ⟨x, hxP⟩ ⟨y, hyP⟩
  suffices ∀ {a b : P} (p : T.Walk a b), l a.1 ≠ l b.1 →
      ∃ u v : P, T.Adj u v ∧ l u.1 ≠ l v.1 by
    obtain ⟨u, v, huv, hcol⟩ := this walk hxy
    exact ⟨u.1, Finset.mem_filter.mpr ⟨u.2, u.2, v, huv, hcol⟩⟩
  intro a b p
  induction p with
  | nil => intro h; exact (h rfl).elim
  | @cons a b c hab _ ih =>
    intro hac
    by_cases hlab : l a.1 = l b.1
    · exact ih (hlab ▸ hac)
    · exact ⟨a, b, hab, hlab⟩

end EuclideanMST

end Papers.arxiv_2203_03567
