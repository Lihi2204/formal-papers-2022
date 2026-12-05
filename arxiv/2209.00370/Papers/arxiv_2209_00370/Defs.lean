module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Adriaens, Aristides Gionis,
   "Diameter Minimization by Shortcutting with Degree Constraints", arXiv:2209.00370,
   https://arxiv.org/abs/2209.00370, DOI: https://doi.org/10.1109/ICDM54844.2022.00095. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Degree-Constrained Diameter Minimization (`arXiv:2209.00370`)

This module formalizes the foundational definitions for Florian Adriaens and Aristides Gionis,
*"Diameter Minimization by Shortcutting with Degree Constraints"* (`arXiv:2209.00370`,
DOI `10.1109/ICDM54844.2022.00095`):

* **Problem 1 (`defi:prob`, `main.tex:195–200`)**: Bounded Cardinality Minimum Diameter with
  degree constraints (`BCMD-δ`) and its matching specialization `BCMD-M` (`δ = 1`), formalized via
  `IsValidShortcut`, `IsValidMatchingShortcut`, `optEdiam`, `optEdiamDeg`, `optDiamDeg`, and
  `pathMatchingOpt` ($M(n, k)$).
* **Definition 1 (`defi:mooretree`, `main.tex:394–397`)**: Full (Moore) $d$-trees (`IsFullDTree`),
  paired with an explicit canonical construction `mooreTree d r` on `Fin r` with exact parent,
  child-slot, degree, and height bounds (`mooreTree_isFullDTree`).
* **Definition 2 (`main.tex:505–507`)**: $\beta$-segments (`IsBetaSegment`) and maximal families
  of pairwise vertex-disjoint $\beta$-segments (`IsMaximalSegmentFamily`), together with extended
  graph distances from vertices and sets (`edistToSet`, `edistBetweenSets`).
-/

public section

namespace Papers.arxiv_2209_00370

open SimpleGraph

/-! ## Problem 1: Degree-constrained shortcutting (`BCMD-δ` and `BCMD-M`) -/

section ProblemDefs

variable {V : Type*}

/-- A graph `M` is a valid `(k, δ)`-shortcut augmentation for `G` (`Problem 1`, `defi:prob`) if:
1. every edge of `M` is a non-edge of `G` (`Disjoint G M`),
2. `M` contains at most `k` edges (`M.edgeSet.ncard ≤ k`), and
3. every vertex is incident to at most `δ` edges of `M` (`(M.neighborSet v).ncard ≤ δ`),
which for `Disjoint G M` is equivalent to `deg_{G ⊔ M}(v) ≤ deg_G(v) + δ`. -/
structure IsValidShortcut (G : SimpleGraph V) (k δ : ℕ) (M : SimpleGraph V) : Prop where
  /-- Every shortcut edge is a non-edge of `G`. -/
  disjoint : Disjoint G M
  /-- At most `k` shortcut edges are added. -/
  card_le : M.edgeSet.ncard ≤ k
  /-- Every vertex is incident to at most `δ` shortcut edges. -/
  degree_le : ∀ v : V, (M.neighborSet v).ncard ≤ δ

/-- A valid matching shortcut augmentation (`BCMD-M`, the `δ = 1` specialization of Problem 1). -/
abbrev IsValidMatchingShortcut (G : SimpleGraph V) (k : ℕ) (M : SimpleGraph V) : Prop :=
  IsValidShortcut G k 1 M

/-- A shortcut augmentation with at most `k` non-edges and no degree constraint (`BCMD`). -/
structure IsValidUnconstrainedShortcut (G : SimpleGraph V) (k : ℕ) (M : SimpleGraph V) : Prop where
  /-- Every shortcut edge is a non-edge of `G`. -/
  disjoint : Disjoint G M
  /-- At most `k` shortcut edges are added. -/
  card_le : M.edgeSet.ncard ≤ k

/-- The empty augmentation `⊥` is always a valid `(k, δ)`-shortcut. -/
theorem isValidShortcut_bot (G : SimpleGraph V) (k δ : ℕ) : IsValidShortcut G k δ ⊥ := by
  refine ⟨disjoint_bot_right, ?_, fun v => ?_⟩
  · simp
  · simp

/-- The empty augmentation `⊥` is always a valid unconstrained shortcut. -/
theorem isValidUnconstrainedShortcut_bot (G : SimpleGraph V) (k : ℕ) :
    IsValidUnconstrainedShortcut G k ⊥ :=
  ⟨disjoint_bot_right, by simp⟩

/-- Every degree-constrained shortcut is also an unconstrained shortcut. -/
theorem IsValidShortcut.toUnconstrained {G M : SimpleGraph V} {k δ : ℕ}
    (h : IsValidShortcut G k δ M) : IsValidUnconstrainedShortcut G k M :=
  ⟨h.disjoint, h.card_le⟩

/-- Monotonicity of shortcut validity in `k` and `δ`. -/
theorem IsValidShortcut.mono {G M : SimpleGraph V} {k₁ k₂ δ₁ δ₂ : ℕ}
    (h : IsValidShortcut G k₁ δ₁ M) (hk : k₁ ≤ k₂) (hδ : δ₁ ≤ δ₂) :
    IsValidShortcut G k₂ δ₂ M :=
  ⟨h.disjoint, h.card_le.trans hk, fun v => (h.degree_le v).trans hδ⟩

/-- For disjoint finite graphs, the degree in `G ⊔ M` equals the sum of degrees, so the
degree-increase bound `deg_{G ⊔ M}(v) ≤ deg_G(v) + δ` is equivalent to `deg_M(v) ≤ δ`. -/
theorem neighborSet_ncard_sup_eq_add [Finite V] {G M : SimpleGraph V} (hd : Disjoint G M) (v : V) :
    ((G ⊔ M).neighborSet v).ncard = (G.neighborSet v).ncard + (M.neighborSet v).ncard := by
  have hunion : (G ⊔ M).neighborSet v = G.neighborSet v ∪ M.neighborSet v := by
    ext w; simp [SimpleGraph.neighborSet]
  have hdisj : Disjoint (G.neighborSet v) (M.neighborSet v) := by
    rw [Set.disjoint_left]
    intro w hGw hMw
    have hinf : (G ⊓ M).Adj v w := ⟨hGw, hMw⟩
    rw [hd.eq_bot] at hinf
    exact hinf
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

/-- Extended optimal diameter `D*_{k, δ}` of `BCMD-δ` in `ℕ∞` (equals `⊤` iff no valid shortcut
connects `G`). -/
noncomputable def optEdiamDeg (G : SimpleGraph V) (k δ : ℕ) : ℕ∞ :=
  ⨅ (M : SimpleGraph V) (_ : IsValidShortcut G k δ M), (G ⊔ M).ediam

/-- Natural-number optimal diameter `D*_{k, δ}` of `BCMD-δ` (equals `0` if `optEdiamDeg = ⊤`
or `|V| ≤ 1`). -/
noncomputable def optDiamDeg (G : SimpleGraph V) (k δ : ℕ) : ℕ :=
  (optEdiamDeg G k δ).toNat

/-- Characterization of `optDiamDeg` as `(optEdiamDeg G k δ).toNat`. -/
theorem optDiamDeg_eq_toNat (G : SimpleGraph V) (k δ : ℕ) :
    optDiamDeg G k δ = (optEdiamDeg G k δ).toNat := by rfl

/-- Extended optimal diameter `D*_k` of unconstrained `BCMD` in `ℕ∞`. -/
noncomputable def optEdiam (G : SimpleGraph V) (k : ℕ) : ℕ∞ :=
  ⨅ (M : SimpleGraph V) (_ : IsValidUnconstrainedShortcut G k M), (G ⊔ M).ediam

/-- Natural-number optimal diameter `D*_k` of unconstrained `BCMD`. -/
noncomputable def optDiam (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (optEdiam G k).toNat

/-- Smallest achievable diameter `M(n, k)` after adding at most `k` matching non-edges to the
`n`-vertex path `P_n` (Section 3, `main.tex:299`). -/
noncomputable def pathMatchingOpt (n k : ℕ) : ℕ :=
  optDiamDeg (pathGraph n) k 1

/-- Characterization of `pathMatchingOpt` as `optDiamDeg (pathGraph n) k 1`. -/
theorem pathMatchingOpt_eq (n k : ℕ) : pathMatchingOpt n k = optDiamDeg (pathGraph n) k 1 := by rfl

/-- Lower bound: `optEdiamDeg G k δ ≤ (G ⊔ M).ediam` for every valid shortcut `M`. -/
theorem optEdiamDeg_le {G M : SimpleGraph V} {k δ : ℕ} (hM : IsValidShortcut G k δ M) :
    optEdiamDeg G k δ ≤ (G ⊔ M).ediam :=
  iInf₂_le M hM

/-- Lower bound: `optEdiam G k ≤ (G ⊔ M).ediam` for every valid unconstrained shortcut `M`. -/
theorem optEdiam_le {G M : SimpleGraph V} {k : ℕ} (hM : IsValidUnconstrainedShortcut G k M) :
    optEdiam G k ≤ (G ⊔ M).ediam :=
  iInf₂_le M hM

/-- Adding a degree constraint can only increase the optimal diameter: `D*_k ≤ D*_{k, δ}`. -/
theorem optEdiam_le_optEdiamDeg (G : SimpleGraph V) (k δ : ℕ) :
    optEdiam G k ≤ optEdiamDeg G k δ :=
  le_iInf₂ fun _ hM => optEdiam_le hM.toUnconstrained

/-- Monotonicity of `optEdiamDeg` in `k` and `δ`: larger budgets can only reduce the optimum. -/
theorem optEdiamDeg_anti (G : SimpleGraph V) {k₁ k₂ δ₁ δ₂ : ℕ} (hk : k₁ ≤ k₂) (hδ : δ₁ ≤ δ₂) :
    optEdiamDeg G k₂ δ₂ ≤ optEdiamDeg G k₁ δ₁ :=
  le_iInf₂ fun _ hM => optEdiamDeg_le (hM.mono hk hδ)

/-- On any graph, `optEdiamDeg G k δ ≤ G.ediam`. -/
theorem optEdiamDeg_le_ediam (G : SimpleGraph V) (k δ : ℕ) :
    optEdiamDeg G k δ ≤ G.ediam := by
  simpa using optEdiamDeg_le (isValidShortcut_bot G k δ)

/-- On a connected finite graph, `optEdiamDeg G k δ ≠ ⊤`. -/
theorem optEdiamDeg_ne_top_of_connected [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (k δ : ℕ) : optEdiamDeg G k δ ≠ ⊤ := by
  have : Nonempty V := hconn.nonempty
  exact ne_top_of_le_ne_top (connected_iff_ediam_ne_top.mp hconn) (optEdiamDeg_le_ediam G k δ)

/-- On a connected finite graph, casting `optDiamDeg` to `ℕ∞` recovers `optEdiamDeg`. -/
theorem natCast_optDiamDeg_eq_optEdiamDeg [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (k δ : ℕ) : (optDiamDeg G k δ : ℕ∞) = optEdiamDeg G k δ :=
  ENat.natCast_toNat (optEdiamDeg_ne_top_of_connected hconn k δ)

/-- On a connected finite graph, `optDiamDeg G k δ ≤ (G ⊔ M).diam` for every valid shortcut `M`. -/
theorem optDiamDeg_le_of_connected [Finite V] {G M : SimpleGraph V} (hconn : G.Connected)
    {k δ : ℕ} (hM : IsValidShortcut G k δ M) : optDiamDeg G k δ ≤ (G ⊔ M).diam := by
  have : Nonempty V := hconn.nonempty
  have hne : (G ⊔ M).ediam ≠ ⊤ :=
    connected_iff_ediam_ne_top.mp (hconn.mono le_sup_left)
  exact ENat.toNat_le_toNat (optEdiamDeg_le hM) hne

/-- On a finite graph, the infimum `optEdiamDeg G k δ` is attained by some valid shortcut `M`. -/
theorem exists_isValidShortcut_ediam_eq [Finite V] (G : SimpleGraph V) (k δ : ℕ) :
    ∃ M : SimpleGraph V, IsValidShortcut G k δ M ∧ (G ⊔ M).ediam = optEdiamDeg G k δ := by
  classical
  let S : Set ℕ∞ := {d | ∃ M : SimpleGraph V, IsValidShortcut G k δ M ∧ (G ⊔ M).ediam = d}
  have hne : S.Nonempty := ⟨G.ediam, ⊥, isValidShortcut_bot G k δ, by simp⟩
  have hfin : S.Finite := by
    have : Fintype V := Fintype.ofFinite V
    refine (Set.finite_range (fun M : SimpleGraph V => (G ⊔ M).ediam)).subset ?_
    rintro d ⟨M, -, rfl⟩
    exact ⟨M, rfl⟩
  obtain ⟨d, hdS, hdmin⟩ := hfin.exists_minimalFor id S hne
  obtain ⟨M, hM, rfl⟩ := hdS
  refine ⟨M, hM, le_antisymm ?_ (optEdiamDeg_le hM)⟩
  refine le_iInf₂ fun M' hM' => ?_
  by_contra hlt
  push Not at hlt
  exact absurd (hdmin ⟨M', hM', rfl⟩ (le_of_lt hlt)) (not_le_of_gt hlt)

/-- On a finite graph, the unconstrained infimum `optEdiam G k` is attained by some valid shortcut.
-/
theorem exists_isValidUnconstrainedShortcut_ediam_eq [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ M : SimpleGraph V, IsValidUnconstrainedShortcut G k M ∧ (G ⊔ M).ediam = optEdiam G k := by
  classical
  let S : Set ℕ∞ :=
    {d | ∃ M : SimpleGraph V, IsValidUnconstrainedShortcut G k M ∧ (G ⊔ M).ediam = d}
  have hne : S.Nonempty := ⟨G.ediam, ⊥, isValidUnconstrainedShortcut_bot G k, by simp⟩
  have hfin : S.Finite := by
    have : Fintype V := Fintype.ofFinite V
    refine (Set.finite_range (fun M : SimpleGraph V => (G ⊔ M).ediam)).subset ?_
    rintro d ⟨M, -, rfl⟩
    exact ⟨M, rfl⟩
  obtain ⟨d, hdS, hdmin⟩ := hfin.exists_minimalFor id S hne
  obtain ⟨M, hM, rfl⟩ := hdS
  refine ⟨M, hM, le_antisymm ?_ (optEdiam_le hM)⟩
  refine le_iInf₂ fun M' hM' => ?_
  by_contra hlt
  push Not at hlt
  exact absurd (hdmin ⟨M', hM', rfl⟩ (le_of_lt hlt)) (not_le_of_gt hlt)

/-- For any finite graph, `optDiamDeg` is attained by a valid shortcut. -/
theorem exists_isValidShortcut_diam_eq [Finite V] (G : SimpleGraph V) (k δ : ℕ) :
    ∃ M : SimpleGraph V, IsValidShortcut G k δ M ∧ (G ⊔ M).diam = optDiamDeg G k δ := by
  obtain ⟨M, hM, heq⟩ := exists_isValidShortcut_ediam_eq G k δ
  exact ⟨M, hM, by simp [SimpleGraph.diam, optDiamDeg, heq]⟩

/-- On any graph with `2 ≤ |V|`, every connected augmentation has diameter at least `1`, hence
`1 ≤ optEdiamDeg G k δ`. -/
theorem one_le_optEdiamDeg [Nontrivial V] (G : SimpleGraph V) (k δ : ℕ) :
    1 ≤ optEdiamDeg G k δ := by
  refine le_iInf₂ fun M _ => ?_
  exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (SimpleGraph.ediam_ne_zero))

/-- When `|V| ≥ 2` and `optEdiamDeg G k δ ≠ ⊤`, we have `1 ≤ optDiamDeg G k δ`. -/
theorem one_le_optDiamDeg [Nontrivial V] {G : SimpleGraph V} {k δ : ℕ}
    (hne : optEdiamDeg G k δ ≠ ⊤) : 1 ≤ optDiamDeg G k δ := by
  have h1 := one_le_optEdiamDeg G k δ
  have hcast : (optDiamDeg G k δ : ℕ∞) = optEdiamDeg G k δ := ENat.natCast_toNat hne
  rw [← hcast] at h1
  exact_mod_cast h1

end ProblemDefs

/-! ## Set distances and $\beta$-segments (Section 4.1) -/

section SetDistances

variable {V : Type*}

/-- Extended distance `d_G(v, S)` from a vertex `v` to a set of vertices `S` in `ℕ∞`. -/
noncomputable def edistToSet (G : SimpleGraph V) (v : V) (S : Set V) : ℕ∞ :=
  ⨅ u ∈ S, G.edist v u

/-- Extended distance `d_G(A, B)` between two sets of vertices `A` and `B` in `ℕ∞`. -/
noncomputable def edistBetweenSets (G : SimpleGraph V) (A B : Set V) : ℕ∞ :=
  ⨅ u ∈ A, ⨅ v ∈ B, G.edist u v

/-- Lower bound: `edistToSet G v S ≤ G.edist v u` for any `u ∈ S`. -/
theorem edistToSet_le {G : SimpleGraph V} {v u : V} {S : Set V} (hu : u ∈ S) :
    edistToSet G v S ≤ G.edist v u :=
  iInf₂_le u hu

/-- `edistToSet G v S = 0` when `v ∈ S`. -/
theorem edistToSet_eq_zero_of_mem {G : SimpleGraph V} {v : V} {S : Set V} (hv : v ∈ S) :
    edistToSet G v S = 0 := by
  have h : edistToSet G v S ≤ G.edist v v := edistToSet_le hv
  simpa using h

/-- Antitonicity of `edistToSet` in the target set. -/
theorem edistToSet_anti_set {G : SimpleGraph V} {v : V} {S T : Set V} (h : S ⊆ T) :
    edistToSet G v T ≤ edistToSet G v S :=
  le_iInf₂ fun _ hu => edistToSet_le (h hu)

/-- Lower bound: `edistBetweenSets G A B ≤ G.edist u v` for `u ∈ A`, `v ∈ B`. -/
theorem edistBetweenSets_le {G : SimpleGraph V} {A B : Set V} {u v : V}
    (hu : u ∈ A) (hv : v ∈ B) : edistBetweenSets G A B ≤ G.edist u v :=
  (iInf₂_le u hu).trans (iInf₂_le v hv)

/-- Symmetry of `edistBetweenSets`. -/
theorem edistBetweenSets_comm (G : SimpleGraph V) (A B : Set V) :
    edistBetweenSets G A B = edistBetweenSets G B A := by
  apply le_antisymm
  · refine le_iInf₂ fun v hv => le_iInf₂ fun u hu => ?_
    rw [SimpleGraph.edist_comm]
    exact edistBetweenSets_le hu hv
  · refine le_iInf₂ fun u hu => le_iInf₂ fun v hv => ?_
    rw [SimpleGraph.edist_comm]
    exact edistBetweenSets_le hv hu

/-- Antitonicity of `edistBetweenSets` in the right set. -/
theorem edistBetweenSets_anti_right {G : SimpleGraph V} {A B₁ B₂ : Set V} (h : B₁ ⊆ B₂) :
    edistBetweenSets G A B₂ ≤ edistBetweenSets G A B₁ :=
  le_iInf₂ fun _ hu => le_iInf₂ fun _ hv => edistBetweenSets_le hu (h hv)

/-- On a finite nonempty set `S`, `edistToSet G v S` is attained at some vertex `u ∈ S`. -/
theorem exists_mem_edist_eq_edistToSet {G : SimpleGraph V} {v : V} {S : Finset V}
    (hS : S.Nonempty) : ∃ u ∈ S, G.edist v u = edistToSet G v (S : Set V) := by
  obtain ⟨u, huS, hmin⟩ := Finset.exists_min_image S (fun u => G.edist v u) hS
  refine ⟨u, huS, le_antisymm ?_ (edistToSet_le huS)⟩
  exact le_iInf₂ fun w hw => hmin w hw

/-- On finite nonempty sets `A, B`, `edistBetweenSets G A B` is attained at some `u ∈ A, v ∈ B`. -/
theorem exists_mem_edist_eq_edistBetweenSets {G : SimpleGraph V} {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ u ∈ A, ∃ v ∈ B, G.edist u v = edistBetweenSets G (A : Set V) (B : Set V) := by
  obtain ⟨p, hp, hmin⟩ :=
    Finset.exists_min_image (A ×ˢ B) (fun p => G.edist p.1 p.2) (hA.product hB)
  rcases Finset.mem_product.mp hp with ⟨huA, hvB⟩
  refine ⟨p.1, huA, p.2, hvB, le_antisymm ?_ (edistBetweenSets_le huA hvB)⟩
  exact le_iInf₂ fun u hu => le_iInf₂ fun v hv =>
    hmin (u, v) (Finset.mem_product.mpr ⟨hu, hv⟩)

/-- A `β`-segment in `G` (`Definition 2`, `main.tex:505–507`): a vertex subset `C` of size `β`
whose induced subgraph `G[C]` is connected. -/
structure IsBetaSegment (G : SimpleGraph V) (β : ℕ) (C : Finset V) : Prop where
  /-- The segment has cardinality `β`. -/
  card_eq : C.card = β
  /-- The induced subgraph on `C` is connected. -/
  connected : (G.induce (C : Set V)).Connected

/-- A family `𝒞` of `β`-segments is pairwise vertex-disjoint if distinct segments are disjoint. -/
structure IsDisjointSegmentFamily (G : SimpleGraph V) (β : ℕ) (𝒞 : Finset (Finset V)) : Prop where
  /-- Every member of `𝒞` is a `β`-segment. -/
  mem_segment : ∀ C ∈ 𝒞, IsBetaSegment G β C
  /-- Distinct segments in `𝒞` are vertex-disjoint. -/
  pairwise_disjoint : (𝒞 : Set (Finset V)).Pairwise Disjoint

/-- A maximal family of pairwise vertex-disjoint `β`-segments (`Proposition 1`, `main.tex:511–514`).
-/
structure IsMaximalSegmentFamily (G : SimpleGraph V) (β : ℕ) (𝒞 : Finset (Finset V)) : Prop where
  /-- `𝒞` is a disjoint family of `β`-segments. -/
  isDisjoint : IsDisjointSegmentFamily G β 𝒞
  /-- No `β`-segment is disjoint from all segments in `𝒞`. -/
  maximal : ∀ C : Finset V, IsBetaSegment G β C → (∀ C' ∈ 𝒞, Disjoint C C') → False

/-- The union of all vertex sets in a finite family `ℱ` of vertex subsets. -/
def familyUnion [DecidableEq V] (ℱ : Finset (Finset V)) : Finset V :=
  ℱ.biUnion id

/-- Membership in `familyUnion`. -/
theorem mem_familyUnion [DecidableEq V] {ℱ : Finset (Finset V)} {v : V} :
    v ∈ familyUnion ℱ ↔ ∃ C ∈ ℱ, v ∈ C := by
  simp [familyUnion]

/-- Monotonicity of `familyUnion`. -/
theorem familyUnion_subset_familyUnion [DecidableEq V] {ℱ₁ ℱ₂ : Finset (Finset V)}
    (h : ℱ₁ ⊆ ℱ₂) : familyUnion ℱ₁ ⊆ familyUnion ℱ₂ := by
  intro v hv
  rw [mem_familyUnion] at hv ⊢
  obtain ⟨C, hC, hvC⟩ := hv
  exact ⟨C, h hC, hvC⟩

end SetDistances

/-! ## Definition 1: Full (Moore) `d`-trees (`defi:mooretree`, `main.tex:394–397`) -/

section MooreTree

/-- A rooted graph `(T, r)` is a **full (or Moore) `d`-tree** (`Definition 1`, `defi:mooretree`,
`main.tex:394–397`) if `T` is a tree, every vertex has degree at most `d`, and every level strictly
below the maximum depth is filled to maximum capacity (`d * (d - 1)^(ℓ - 1)` at level `ℓ ≥ 1`). -/
structure IsFullDTree {V : Type*} [Finite V] (T : SimpleGraph V) (r : V) (d : ℕ) : Prop where
  /-- `T` is an undirected tree. -/
  isTree : T.IsTree
  /-- Every vertex has degree at most `d`. -/
  degree_le : ∀ v : V, (T.neighborSet v).ncard ≤ d
  /-- Every non-leaf internal level `ℓ < eccent(r)` is filled to maximum capacity:
  `d * (d - 1)^(ℓ - 1)` vertices at level `ℓ ≥ 1`. -/
  level_full : ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℕ∞) < T.eccent r →
    {v : V | T.edist r v = ℓ}.ncard = d * (d - 1) ^ (ℓ - 1)

/-- Maximum index present at levels `≤ h` in the canonical Moore `d`-tree on `ℕ`:
`mooreCap d 0 = 0`, `mooreCap d (h + 1) = d + (d - 1) * mooreCap d h`. -/
def mooreCap (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => d + (d - 1) * mooreCap d h

/-- Closed-form identity `(d - 2) * mooreCap d h = d * ((d - 1)^h - 1)` for `d ≥ 2`. -/
theorem mul_mooreCap_eq (d : ℕ) (hd : 2 ≤ d) :
    ∀ h : ℕ, (d - 2) * mooreCap d h = d * ((d - 1) ^ h - 1)
  | 0 => by simp [mooreCap]
  | h + 1 => by
    have ih := mul_mooreCap_eq d hd h
    have hpow : 1 ≤ (d - 1) ^ h := Nat.one_le_pow h (d - 1) (by omega)
    have hpow1 : 1 ≤ (d - 1) ^ (h + 1) := Nat.one_le_pow (h + 1) (d - 1) (by omega)
    have hsub : (d - 1) ^ (h + 1) - 1 = (d - 1) * ((d - 1) ^ h - 1) + (d - 2) := by
      zify [hpow, hpow1, show 1 ≤ d by omega, show 2 ≤ d by omega]
      ring
    calc (d - 2) * mooreCap d (h + 1)
        = (d - 2) * d + (d - 1) * ((d - 2) * mooreCap d h) := by
          simp only [mooreCap]; ring
      _ = (d - 2) * d + (d - 1) * (d * ((d - 1) ^ h - 1)) := by rw [ih]
      _ = d * ((d - 1) * ((d - 1) ^ h - 1) + (d - 2)) := by ring
      _ = d * ((d - 1) ^ (h + 1) - 1) := by rw [hsub]

/-- Special closed form for `d = 3`: `mooreCap 3 h = 3 * 2^h - 3`. -/
theorem mooreCap_three (h : ℕ) : mooreCap 3 h = 3 * 2 ^ h - 3 := by
  have h1 := mul_mooreCap_eq 3 (by omega) h
  simpa [Nat.mul_sub_left_distrib] using h1

/-- Exact level size identity: `mooreCap d ℓ - mooreCap d (ℓ - 1) = d * (d - 1)^(ℓ - 1)` for
`ℓ ≥ 1`. -/
theorem mooreCap_sub_pred {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    mooreCap d ℓ - mooreCap d (ℓ - 1) = d * (d - 1) ^ (ℓ - 1) := by
  induction ℓ with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [mooreCap]
    · have ih' := ih hm
      simp only [Nat.add_sub_cancel]
      have hcap : mooreCap d (m + 1) = d + (d - 1) * mooreCap d m := rfl
      have hcap' : mooreCap d m = d + (d - 1) * mooreCap d (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm]
        rfl
      have h1 : mooreCap d (m + 1) - mooreCap d m =
          (d - 1) * (mooreCap d m - mooreCap d (m - 1)) := by
        rw [hcap, hcap', Nat.add_sub_add_left, Nat.mul_sub_left_distrib]
      rw [h1, ih']
      have hpow : (d - 1) ^ m = (d - 1) * (d - 1) ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
      rw [hpow]; ring

/-- Strict monotonicity of `mooreCap d` for `d ≥ 2`. -/
theorem mooreCap_strictMono {d : ℕ} (hd : 2 ≤ d) : StrictMono (mooreCap d) := by
  refine strictMono_nat_of_lt_succ fun h => ?_
  simp only [mooreCap]
  have h1 : 1 ≤ d - 1 := by omega
  have h2 : mooreCap d h ≤ (d - 1) * mooreCap d h := Nat.le_mul_of_pos_left _ h1
  omega

/-- Parent of vertex `i ≥ 1` in the canonical Moore `d`-tree (with `0` mapped to `0`). -/
def mooreParent (d i : ℕ) : ℕ :=
  if i ≤ d ∨ d < 2 then 0 else (i - 1 - d) / (d - 1) + 1

/-- Child slot index of vertex `i ≥ 1` under its parent `mooreParent d i`:
for `p = 0`, in `{0, …, d - 1}`; for `p ≥ 1`, in `{0, …, d - 2}`. -/
def mooreSlot (d i : ℕ) : ℕ :=
  if i ≤ d ∨ d < 2 then i - 1 else (i - 1 - d) % (d - 1)

/-- For any `d` and `i > 0`, `mooreParent d i < i`. -/
theorem mooreParent_lt {d i : ℕ} (hi : 0 < i) : mooreParent d i < i := by
  unfold mooreParent
  split
  · exact hi
  · have hdiv : (i - 1 - d) / (d - 1) ≤ i - 1 - d := Nat.div_le_self _ _
    omega

/-- Range of `mooreSlot` at the root (`mooreParent d i = 0`, i.e., `1 ≤ i ≤ d`). -/
theorem mooreSlot_lt_of_parent_zero {d i : ℕ} (hd : 2 ≤ d) (hi : 0 < i) (hp : mooreParent d i = 0) :
    mooreSlot d i < d := by
  unfold mooreParent at hp
  unfold mooreSlot
  split at hp
  · rename_i h
    rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    have : i ≤ d := h.resolve_right (by omega)
    omega
  · exact absurd hp (Nat.succ_ne_zero _)

/-- Range of `mooreSlot` at a non-root parent (`mooreParent d i > 0`, i.e., `d < i`). -/
theorem mooreSlot_lt_sub_one_of_parent_pos {d i : ℕ} (hd : 2 ≤ d) (hp : 0 < mooreParent d i) :
    mooreSlot d i < d - 1 := by
  unfold mooreParent at hp
  unfold mooreSlot
  split at hp
  · omega
  · rename_i h
    rw [ite_eq_right_iff.mpr (fun hp' => absurd hp' h)]
    exact Nat.mod_lt _ (by omega)

/-- Characterization of when `mooreParent d i = 0` for `d ≥ 2`. -/
theorem mooreParent_eq_zero_iff {d i : ℕ} (hd : 2 ≤ d) : mooreParent d i = 0 ↔ i ≤ d := by
  unfold mooreParent
  split
  · rename_i h
    have : i ≤ d := h.resolve_right (by omega)
    exact ⟨fun _ => this, fun _ => rfl⟩
  · rename_i h
    exact ⟨fun h0 => absurd h0 (Nat.succ_ne_zero _), fun hle => absurd (Or.inl hle) h⟩

/-- Recovering `i` from `(mooreParent d i, mooreSlot d i)` for `i > 0` and `d ≥ 2`. -/
theorem eq_of_mooreParent_eq_of_mooreSlot_eq {d i j : ℕ} (hd : 2 ≤ d) (hi : 0 < i) (hj : 0 < j)
    (hp : mooreParent d i = mooreParent d j) (hs : mooreSlot d i = mooreSlot d j) : i = j := by
  unfold mooreParent at hp
  unfold mooreSlot at hs
  split at hp <;> split at hp
  · rename_i hi' hj'
    rw [ite_eq_left_iff.mpr (fun hn => absurd hi' hn),
        ite_eq_left_iff.mpr (fun hn => absurd hj' hn)] at hs
    omega
  · exact absurd hp.symm (Nat.succ_ne_zero _)
  · exact absurd hp (Nat.succ_ne_zero _)
  · rename_i hi' hj'
    rw [ite_eq_right_iff.mpr (fun h => absurd h hi'),
        ite_eq_right_iff.mpr (fun h => absurd h hj')] at hs
    have hq : (i - 1 - d) / (d - 1) = (j - 1 - d) / (d - 1) := by omega
    have hre_i : (d - 1) * ((i - 1 - d) / (d - 1)) + (i - 1 - d) % (d - 1) = i - 1 - d :=
      Nat.div_add_mod (i - 1 - d) (d - 1)
    have hre_j : (d - 1) * ((j - 1 - d) / (d - 1)) + (j - 1 - d) % (d - 1) = j - 1 - d :=
      Nat.div_add_mod (j - 1 - d) (d - 1)
    have heq : i - 1 - d = j - 1 - d := by rw [← hre_i, ← hre_j, hq, hs]
    omega

/-- Parent characterization relative to `mooreCap`: `mooreParent d i ≤ mooreCap d h` iff
`i ≤ mooreCap d (h + 1)`. -/
theorem mooreParent_le_mooreCap_iff {d i h : ℕ} (hd : 2 ≤ d) :
    mooreParent d i ≤ mooreCap d h ↔ i ≤ mooreCap d (h + 1) := by
  unfold mooreParent
  simp only [mooreCap]
  split
  · rename_i hi
    have : i ≤ d := hi.resolve_right (by omega)
    exact ⟨fun _ => by omega, fun _ => Nat.zero_le _⟩
  · rename_i hi
    constructor
    · intro hle
      have hq : (i - 1 - d) / (d - 1) + 1 ≤ mooreCap d h := hle
      have hmul : ((i - 1 - d) / (d - 1) + 1) * (d - 1) ≤ mooreCap d h * (d - 1) :=
        Nat.mul_le_mul_right (d - 1) hq
      have hdiv := Nat.div_add_mod (i - 1 - d) (d - 1)
      have hmod := Nat.mod_lt (i - 1 - d) (show 0 < d - 1 by omega)
      have hlt : i - 1 - d < (d - 1) * mooreCap d h := by nlinarith
      omega
    · intro hle
      have hlt : i - 1 - d < (d - 1) * mooreCap d h := by omega
      have hlt' : i - 1 - d < mooreCap d h * (d - 1) := by rwa [mul_comm]
      have hq : (i - 1 - d) / (d - 1) < mooreCap d h :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt'
      omega

/-- Exact level (depth from root `0`) of vertex `i` in the canonical Moore `d`-tree. -/
def mooreLevel (d : ℕ) (i : ℕ) : ℕ :=
  if h : i = 0 ∨ d < 2 then 0
  else mooreLevel d (mooreParent d i) + 1
termination_by i
decreasing_by
  exact mooreParent_lt (by omega)

/-- `mooreLevel d 0 = 0`. -/
@[simp]
theorem mooreLevel_zero (d : ℕ) : mooreLevel d 0 = 0 := by
  rw [mooreLevel]; simp

/-- Recursive equation for `mooreLevel d i` when `i > 0` and `d ≥ 2`. -/
theorem mooreLevel_of_pos {d i : ℕ} (hd : 2 ≤ d) (hi : 0 < i) :
    mooreLevel d i = mooreLevel d (mooreParent d i) + 1 := by
  rw [mooreLevel]
  split
  · omega
  · rfl

/-- Level-capacity equivalence: `mooreLevel d i ≤ h ↔ i ≤ mooreCap d h` for `d ≥ 2`. -/
theorem mooreLevel_le_iff_le_mooreCap {d : ℕ} (hd : 2 ≤ d) :
    ∀ h i : ℕ, mooreLevel d i ≤ h ↔ i ≤ mooreCap d h
  | 0, i => by
    simp only [mooreCap, Nat.le_zero]
    constructor
    · intro hle
      by_contra hne
      rw [mooreLevel_of_pos hd (Nat.pos_of_ne_zero hne)] at hle
      omega
    · rintro rfl; simp
  | h + 1, i => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [mooreLevel_of_pos hd hi, Nat.add_le_add_iff_right,
        mooreLevel_le_iff_le_mooreCap hd h (mooreParent d i),
        mooreParent_le_mooreCap_iff hd]

/-- Lower bound on index in terms of `mooreLevel`: if `mooreLevel d i = h ≥ 1`, then
`mooreCap d (h - 1) < i`. -/
theorem mooreCap_lt_of_mooreLevel {d i h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h)
    (hl : mooreLevel d i = h) : mooreCap d (h - 1) < i := by
  by_contra hle
  push Not at hle
  have := (mooreLevel_le_iff_le_mooreCap hd (h - 1) i).mpr hle
  omega

/-- Exact level interval characterization for `ℓ ≥ 1`:
`mooreLevel d i = ℓ ↔ mooreCap d (ℓ - 1) < i ∧ i ≤ mooreCap d ℓ`. -/
theorem mooreLevel_eq_iff {d i ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ) :
    mooreLevel d i = ℓ ↔ mooreCap d (ℓ - 1) < i ∧ i ≤ mooreCap d ℓ := by
  constructor
  · intro hl
    exact ⟨mooreCap_lt_of_mooreLevel hd hℓ hl,
      (mooreLevel_le_iff_le_mooreCap hd ℓ i).mp (le_of_eq hl)⟩
  · rintro ⟨hgt, hle⟩
    have h1 : mooreLevel d i ≤ ℓ := (mooreLevel_le_iff_le_mooreCap hd ℓ i).mpr hle
    have h2 : ¬ mooreLevel d i ≤ ℓ - 1 := by
      rw [mooreLevel_le_iff_le_mooreCap hd (ℓ - 1) i]
      omega
    omega

/-- Exact binary-log height bound for the full `3`-tree (`d = 3`): for `r ≥ 2` and `i < r`,
`2 ^ (mooreLevel 3 i) ≤ r`. -/
theorem two_pow_mooreLevel_three_le {r i : ℕ} (hr : 2 ≤ r) (hi : i < r) :
    2 ^ mooreLevel 3 i ≤ r := by
  set h := mooreLevel 3 i
  rcases Nat.eq_zero_or_pos h with hh | hh
  · rw [hh]; omega
  · have hlt := mooreCap_lt_of_mooreLevel (d := 3) (by omega) hh rfl
    rw [mooreCap_three] at hlt
    have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hh, pow_succ']
    have h1 : 1 ≤ 2 ^ (h - 1) := Nat.one_le_pow _ 2 (by omega)
    omega

/-- Real-logarithm height bound for the full `3`-tree: for `r ≥ 2` and `i < r`,
`(mooreLevel 3 i : ℝ) ≤ Real.logb 2 r`. -/
theorem mooreLevel_three_le_logb {r i : ℕ} (hr : 2 ≤ r) (hi : i < r) :
    (mooreLevel 3 i : ℝ) ≤ Real.logb 2 r := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  rw [Real.rpow_natCast]
  exact_mod_cast two_pow_mooreLevel_three_le hr hi

/-- Power height bound for a general full `d`-tree (`d ≥ 3`): for `i < r` and `h = mooreLevel d i`,
`(d - 1) ^ (h - 1) ≤ r`. -/
theorem sub_one_pow_mooreLevel_sub_one_le {d r i : ℕ} (hd : 3 ≤ d) (hr : 1 ≤ r) (hi : i < r) :
    (d - 1) ^ (mooreLevel d i - 1) ≤ r := by
  set h := mooreLevel d i
  rcases Nat.eq_zero_or_pos h with hh | hh
  · simp [hh, hr]
  · have hlt := mooreCap_lt_of_mooreLevel (d := d) (by omega) hh rfl
    have hcap := mul_mooreCap_eq d (by omega) (h - 1)
    have hpow : 1 ≤ (d - 1) ^ (h - 1) := Nat.one_le_pow _ _ (by omega)
    have h1 : (d - 2) * (d - 1) ^ (h - 1) ≤ (d - 2) * (mooreCap d (h - 1) + 2) := by
      have : (d - 2) * (mooreCap d (h - 1) + 2) =
          d * ((d - 1) ^ (h - 1) - 1) + 2 * (d - 2) := by
        rw [mul_add, hcap, mul_comm (d - 2) 2]
      rw [this]
      zify [hpow, show 2 ≤ d by omega]
      nlinarith
    have h2 : (d - 1) ^ (h - 1) ≤ mooreCap d (h - 1) + 2 :=
      Nat.le_of_mul_le_mul_left h1 (by omega)
    omega

/-- Real-logarithm height bound for a general full `d`-tree (`d ≥ 3`): for `r ≥ 1` and `i < r`,
`(mooreLevel d i : ℝ) ≤ Real.logb (d - 1) r + 1`. -/
theorem mooreLevel_le_logb_add_one {d r i : ℕ} (hd : 3 ≤ d) (hr : 1 ≤ r) (hi : i < r) :
    (mooreLevel d i : ℝ) ≤ Real.logb ((d : ℝ) - 1) r + 1 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hbase : (1 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rcases Nat.eq_zero_or_pos (mooreLevel d i) with hh | hh
  · rw [hh, Nat.cast_zero]
    have hlog : 0 ≤ Real.logb ((d : ℝ) - 1) r :=
      Real.logb_nonneg hbase (by exact_mod_cast hr)
    linarith
  · have hsub : ((mooreLevel d i - 1 : ℕ) : ℝ) ≤ Real.logb ((d : ℝ) - 1) r := by
      rw [Real.le_logb_iff_rpow_le hbase hrpos, Real.rpow_natCast]
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast sub_one_pow_mooreLevel_sub_one_le hd hr hi
    have hnat : ((mooreLevel d i - 1 : ℕ) : ℝ) = (mooreLevel d i : ℝ) - 1 := by
      rw [Nat.cast_sub hh, Nat.cast_one]
    linarith

/-- The canonical undirected Moore `d`-tree on `Fin r`, joining each `i > 0` to `mooreParent d i`.
-/
def mooreTree (d r : ℕ) : SimpleGraph (Fin r) where
  Adj u v := (0 < u.val ∧ mooreParent d u.val = v.val) ∨ (0 < v.val ∧ mooreParent d v.val = u.val)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨hu, hp⟩ | ⟨hu, hp⟩
    · exact ne_of_lt (mooreParent_lt hu) hp
    · exact ne_of_lt (mooreParent_lt hu) hp⟩

/-- For `d ≥ 2` and `r ≥ 1`, every vertex `u : Fin r` is at distance at most `mooreLevel d u.val`
from the root `⟨0, hr⟩` in `mooreTree d r`. -/
theorem mooreTree_edist_root_le {d r : ℕ} (hd : 2 ≤ d) (hr : 0 < r) (u : Fin r) :
    (mooreTree d r).edist ⟨0, hr⟩ u ≤ mooreLevel d u.val := by
  induction hn : u.val using Nat.strong_induction_on generalizing u with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hu0 : u = ⟨0, hr⟩ := Fin.ext hn
      subst hu0; simp
    · have hplt : mooreParent d m < m := mooreParent_lt hm
      let p : Fin r := ⟨mooreParent d m, lt_trans hplt (hn ▸ u.isLt)⟩
      have hadj : (mooreTree d r).Adj p u := Or.inr ⟨hn ▸ hm, hn ▸ rfl⟩
      have hih := ih (mooreParent d m) hplt p rfl
      have hlev : mooreLevel d m = mooreLevel d (mooreParent d m) + 1 :=
        mooreLevel_of_pos hd hm
      have hstep : (mooreTree d r).edist p u ≤ 1 := by
        simpa using (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).edist_le
      calc (mooreTree d r).edist ⟨0, hr⟩ u
          ≤ (mooreTree d r).edist ⟨0, hr⟩ p + (mooreTree d r).edist p u :=
            SimpleGraph.edist_triangle
        _ ≤ (mooreLevel d p.val : ℕ∞) + 1 := add_le_add hih hstep
        _ = (mooreLevel d m : ℕ∞) := by
            simp only [p, hlev, Nat.cast_add, Nat.cast_one]

/-- Along any walk in `mooreTree d r` (`d ≥ 2`), `mooreLevel` changes by at most `1` per step. -/
private theorem mooreLevel_le_add_walk_length {d r : ℕ} (hd : 2 ≤ d) {u v : Fin r}
    (w : (mooreTree d r).Walk u v) : mooreLevel d v.val ≤ mooreLevel d u.val + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab _ ih =>
    have hstep : mooreLevel d b.val ≤ mooreLevel d a.val + 1 := by
      rcases hab with ⟨ha, hp⟩ | ⟨hb, hp⟩
      · have h1 := mooreLevel_of_pos hd ha
        rw [hp] at h1; omega
      · have h1 := mooreLevel_of_pos hd hb
        rw [hp] at h1; omega
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Exact distance from the root in `mooreTree d r`: `edist 0 u = mooreLevel d u.val`. -/
theorem mooreTree_edist_root_eq {d r : ℕ} (hd : 2 ≤ d) (hr : 0 < r) (u : Fin r) :
    (mooreTree d r).edist ⟨0, hr⟩ u = mooreLevel d u.val := by
  apply le_antisymm (mooreTree_edist_root_le hd hr u)
  rw [SimpleGraph.edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨w, rfl⟩
  have hle := mooreLevel_le_add_walk_length hd w
  simp only [mooreLevel_zero, zero_add] at hle
  exact ENat.natCast_le_natCast.mpr hle

/-- `mooreTree d r` is connected for `d ≥ 2` and `r > 0`. -/
theorem mooreTree_connected {d r : ℕ} (hd : 2 ≤ d) (hr : 0 < r) : (mooreTree d r).Connected := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  refine ⟨fun u v => ?_⟩
  have hu : (mooreTree d r).Reachable ⟨0, hr⟩ u :=
    SimpleGraph.edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (by simp) (mooreTree_edist_root_le hd hr u))
  have hv : (mooreTree d r).Reachable ⟨0, hr⟩ v :=
    SimpleGraph.edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (by simp) (mooreTree_edist_root_le hd hr v))
  exact hu.symm.trans hv

/-- Every vertex of `mooreTree d r` (`d ≥ 2`) has degree at most `d`. -/
theorem mooreTree_degree_le {d r : ℕ} (hd : 2 ≤ d) (v : Fin r) :
    ((mooreTree d r).neighborSet v).ncard ≤ d := by
  classical
  let children : Set (Fin r) := {u : Fin r | 0 < u.val ∧ mooreParent d u.val = v.val}
  rcases Nat.eq_zero_or_pos v.val with hv0 | hvpos
  · have hsub : (mooreTree d r).neighborSet v ⊆ children := by
      intro u hu
      rcases hu with ⟨hv, _⟩ | ⟨hu, hp⟩
      · omega
      · exact ⟨hu, hp⟩
    have hcard : children.ncard ≤ d := by
      have hinj : Set.InjOn (fun u : Fin r => mooreSlot d u.val) children := by
        intro u₁ hu₁ u₂ hu₂ hs
        exact Fin.ext (eq_of_mooreParent_eq_of_mooreSlot_eq hd hu₁.1 hu₂.1
          (hu₁.2.trans hu₂.2.symm) hs)
      have himg : (fun u : Fin r => mooreSlot d u.val) '' children ⊆ (Finset.range d : Set ℕ) := by
        rintro _ ⟨u, ⟨hu, hp⟩, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          (mooreSlot_lt_of_parent_zero hd hu (hp.trans hv0)))
      calc children.ncard
          = ((fun u : Fin r => mooreSlot d u.val) '' children).ncard := hinj.ncard_image.symm
        _ ≤ (Finset.range d : Set ℕ).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
        _ = d := by rw [Set.ncard_coe_finset, Finset.card_range]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hcard
  · let p : Fin r := ⟨mooreParent d v.val, lt_trans (mooreParent_lt hvpos) v.isLt⟩
    have hsub : (mooreTree d r).neighborSet v ⊆ insert p children := by
      intro u hu
      rcases hu with ⟨_, hp⟩ | ⟨hu, hp⟩
      · exact Or.inl (Fin.ext hp.symm)
      · exact Or.inr ⟨hu, hp⟩
    have hcard : children.ncard ≤ d - 1 := by
      have hinj : Set.InjOn (fun u : Fin r => mooreSlot d u.val) children := by
        intro u₁ hu₁ u₂ hu₂ hs
        exact Fin.ext (eq_of_mooreParent_eq_of_mooreSlot_eq hd hu₁.1 hu₂.1
          (hu₁.2.trans hu₂.2.symm) hs)
      have himg : (fun u : Fin r => mooreSlot d u.val) '' children ⊆
          (Finset.range (d - 1) : Set ℕ) := by
        rintro _ ⟨u, ⟨_, hp⟩, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          (mooreSlot_lt_sub_one_of_parent_pos hd (hp ▸ hvpos)))
      calc children.ncard
          = ((fun u : Fin r => mooreSlot d u.val) '' children).ncard := hinj.ncard_image.symm
        _ ≤ (Finset.range (d - 1) : Set ℕ).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
        _ = d - 1 := by rw [Set.ncard_coe_finset, Finset.card_range]
    have hins : (insert p children).ncard ≤ children.ncard + 1 := Set.ncard_insert_le p children
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hins
    omega

/-- Edge-set cardinality of `mooreTree d r` is at most `r - 1`. -/
private theorem mooreTree_ncard_edgeSet_le (d r : ℕ) :
    (mooreTree d r).edgeSet.ncard ≤ r - 1 := by
  let f : Fin (r - 1) → Sym2 (Fin r) := fun j =>
    let u : Fin r := ⟨j.val + 1, by omega⟩
    let p : Fin r := ⟨mooreParent d (j.val + 1),
      lt_trans (mooreParent_lt (Nat.succ_pos j.val)) (by omega)⟩
    s(u, p)
  have hsurj : (mooreTree d r).edgeSet ⊆ Set.range f := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (mooreTree d r).Adj u v := he
      rcases hadj with ⟨hu, hp⟩ | ⟨hv, hp⟩
      · refine ⟨⟨u.val - 1, by omega⟩, ?_⟩
        have hu' : u.val - 1 + 1 = u.val := Nat.sub_add_cancel hu
        have h1 : (⟨u.val - 1 + 1, by omega⟩ : Fin r) = u := Fin.ext hu'
        have h2 : (⟨mooreParent d (u.val - 1 + 1),
            lt_trans (mooreParent_lt (Nat.succ_pos _)) (by omega)⟩ : Fin r) = v :=
          Fin.ext (by simp only [hu']; exact hp)
        exact congrArg₂ (fun a b => s(a, b)) h1 h2
      · refine ⟨⟨v.val - 1, by omega⟩, ?_⟩
        have hv' : v.val - 1 + 1 = v.val := Nat.sub_add_cancel hv
        have h1 : (⟨v.val - 1 + 1, by omega⟩ : Fin r) = v := Fin.ext hv'
        have h2 : (⟨mooreParent d (v.val - 1 + 1),
            lt_trans (mooreParent_lt (Nat.succ_pos _)) (by omega)⟩ : Fin r) = u :=
          Fin.ext (by simp only [hv']; exact hp)
        rw [Sym2.eq_swap]
        exact congrArg₂ (fun a b => s(a, b)) h1 h2
  have hrange : (Set.range f).ncard ≤ r - 1 := by
    rw [← Set.image_univ]
    calc (f '' Set.univ).ncard
        ≤ (Set.univ : Set (Fin (r - 1))).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = r - 1 := by simp [Set.ncard_univ]
  exact (Set.ncard_le_ncard hsurj (Set.toFinite _)).trans hrange

/-- The canonical Moore `d`-tree on `Fin r` (`d ≥ 2`, `r ≥ 1`) satisfies `IsFullDTree`
(`Definition 1`, `defi:mooretree`). -/
theorem mooreTree_isFullDTree {d r : ℕ} (hd : 2 ≤ d) (hr : 0 < r) :
    IsFullDTree (mooreTree d r) ⟨0, hr⟩ d where
  isTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    have hconn := mooreTree_connected hd hr
    refine ⟨hconn, ?_⟩
    have hcard_le : (mooreTree d r).edgeSet.ncard ≤ r - 1 := mooreTree_ncard_edgeSet_le d r
    obtain ⟨T, hTle, hTtree⟩ := hconn.exists_isTree_le
    have hTcard : T.edgeSet.ncard + 1 = r := by
      simpa [Nat.card_fin] using hTtree.ncard_edgeSet_add_one
    have hle_T : T.edgeSet.ncard ≤ (mooreTree d r).edgeSet.ncard :=
      Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hTle) (Set.toFinite _)
    have hnat : Nat.card (mooreTree d r).edgeSet = (mooreTree d r).edgeSet.ncard :=
      (Set.ncard_def _).symm
    rw [hnat, Nat.card_fin]
    omega
  degree_le := mooreTree_degree_le hd
  level_full := by
    intro ℓ hℓ hlt
    have hex : ∃ w : Fin r, (ℓ : ℕ∞) < (mooreTree d r).edist ⟨0, hr⟩ w := by
      by_contra hall
      push Not at hall
      have : (mooreTree d r).eccent ⟨0, hr⟩ ≤ ℓ := (SimpleGraph.eccent_le_iff _ _).mpr hall
      exact not_lt_of_ge this hlt
    obtain ⟨w, hw⟩ := hex
    rw [mooreTree_edist_root_eq hd hr w] at hw
    have hw_gt : ℓ < mooreLevel d w.val := by exact_mod_cast hw
    have hcap_lt : mooreCap d ℓ < r := by
      have hnot : ¬ w.val ≤ mooreCap d ℓ := by
        rw [← mooreLevel_le_iff_le_mooreCap hd ℓ w.val]; omega
      omega
    have hcap_mono : mooreCap d (ℓ - 1) < mooreCap d ℓ :=
      mooreCap_strictMono hd (by omega)
    have hset : {v : Fin r | (mooreTree d r).edist ⟨0, hr⟩ v = ℓ} =
        {v : Fin r | mooreCap d (ℓ - 1) < v.val ∧ v.val ≤ mooreCap d ℓ} := by
      ext v
      simp only [Set.mem_ofPred_eq, mooreTree_edist_root_eq hd hr v, Nat.cast_inj,
        mooreLevel_eq_iff hd hℓ]
    rw [hset]
    let g : Fin (mooreCap d ℓ - mooreCap d (ℓ - 1)) → Fin r :=
      fun j => ⟨mooreCap d (ℓ - 1) + 1 + j.val, by omega⟩
    have hrange : Set.range g =
        {v : Fin r | mooreCap d (ℓ - 1) < v.val ∧ v.val ≤ mooreCap d ℓ} := by
      ext v
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, rfl⟩
        simp only [g]
        exact ⟨by omega, by omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨v.val - mooreCap d (ℓ - 1) - 1, by omega⟩, Fin.ext (by simp [g]; omega)⟩
    have hinj : Function.Injective g := fun j₁ j₂ h => by
      have := congrArg Fin.val h
      simp only [g] at this
      exact Fin.ext (by omega)
    rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin, mooreCap_sub_pred hℓ]

end MooreTree

end Papers.arxiv_2209_00370
