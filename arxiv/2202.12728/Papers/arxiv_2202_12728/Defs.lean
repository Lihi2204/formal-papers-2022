module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Combinatorics.Digraph.Boundary

/-!
# Directed Graph Walk-Length Sets and Asymptotically $G$-Nonexpansive Maps

This module formalizes the directed-graph carriers, walk-length vertex sets, and graph-structured
nonexpansive mapping classes from Sections 3 and 4 of Asrifa Sultana, *Weak convergence of the
iterations for asymptotically $G$-nonexpansive maps on Banach spaces with a graph*
(`arXiv:2202.12728v1`):

- **Order- and metric-induced digraphs**: the symmetric comparability digraph
  `Digraph.comparabilityDigraph` ($x \le y \lor y \le x$), the directed order digraph
  `Digraph.leDigraph` ($x \le y$), and the metric $\varepsilon$-threshold digraph
  `Digraph.ltDistDigraph` ($\mathrm{dist}(x, y) < \varepsilon$).
- **Prescribed-length directed walk sets**: `Digraph.walkLengthSet` representing $[x]_G^L$ via
  `TauCeti.ArrowWalk`, its vertex-tuple equivalence `Digraph.mem_walkLengthSet_iff_exists_fin`,
  and the subset-restricted walk-length set `Digraph.walkLengthSetOn` representing $[x]_{G|_K}^L$
  along with its equivalence to `(G.induce K).walkLengthSet`.
- **Asymptotically $G$-nonexpansive, monotone asymptotically nonexpansive, and uniformly locally
  nonexpansive maps**: `IsAsymptoticallyGNonexpansiveOn`, `IsMonotoneAsymptoticallyNonexpansiveOn`,
  and `IsUniformlyLocallyNonexpansiveOn`, together with edge-iteration invariance, nonnegative
  modulus normalization, comparability-graph and threshold-graph embeddings, local continuity, and
  convex-segment $\varepsilon$-walk subdivision.

## Main declarations

- `Digraph.comparabilityDigraph`, `Digraph.comparabilityDigraph_def`,
  `Digraph.comparabilityDigraph_adj`, `Digraph.isReflexive_comparabilityDigraph`,
  `Digraph.isSymmetric_comparabilityDigraph`
- `Digraph.leDigraph`, `Digraph.leDigraph_def`, `Digraph.leDigraph_adj`,
  `Digraph.isReflexive_leDigraph`, `Digraph.leDigraph_le_comparabilityDigraph`
- `Digraph.ltDistDigraph`, `Digraph.ltDistDigraph_def`, `Digraph.ltDistDigraph_adj`,
  `Digraph.ltDistDigraph_adj_iff_norm_sub_lt`, `Digraph.isReflexive_ltDistDigraph`,
  `Digraph.isSymmetric_ltDistDigraph`
- `Digraph.walkLengthSet`, `Digraph.walkLengthSet_def`, `Digraph.mem_walkLengthSet_iff`,
  `Digraph.mem_walkLengthSet_iff_exists_fin`, `Digraph.mem_walkLengthSet_zero_iff`,
  `Digraph.mem_walkLengthSet_one_iff`
- `Digraph.walkLengthSetOn`, `Digraph.walkLengthSetOn_def`, `Digraph.mem_walkLengthSetOn_iff`,
  `Digraph.walkLengthSetOn_subset_walkLengthSet`, `Digraph.walkLengthSetOn_subset`,
  `Digraph.left_mem_of_mem_walkLengthSetOn`, `Digraph.walkLengthSetOn_univ`,
  `Digraph.mem_walkLengthSetOn_zero_iff`, `Digraph.mem_walkLengthSetOn_one_iff`,
  `Digraph.coe_mem_walkLengthSetOn_iff`
- `IsAsymptoticallyGNonexpansiveOn`, `isAsymptoticallyGNonexpansiveOn_def`,
  `isAsymptoticallyGNonexpansiveOn_iff`, `isAsymptoticallyGNonexpansiveOn_iff_forall_nat`,
  `IsAsymptoticallyGNonexpansiveOn.adj_apply`, `IsAsymptoticallyGNonexpansiveOn.adj_iterate`,
  `IsAsymptoticallyGNonexpansiveOn.adj_orbit_succ`,
  `IsAsymptoticallyGNonexpansiveOn.exists_nonneg_modulus`,
  `IsAsymptoticallyGNonexpansiveOn.mem_walkLengthSetOn_iterate`,
  `IsNonexpansiveOn.isAsymptoticallyGNonexpansiveOn`
- `IsMonotoneAsymptoticallyNonexpansiveOn`, `isMonotoneAsymptoticallyNonexpansiveOn_def`,
  `isMonotoneAsymptoticallyNonexpansiveOn_iff`, `isMonotoneAsymptoticallyNonexpansiveOn_iff_le`,
  `IsMonotoneAsymptoticallyNonexpansiveOn.asymptoticallyGNonexpansive_comparability`,
  `IsMonotoneAsymptoticallyNonexpansiveOn.isAsymptoticallyGNonexpansiveOn_leDigraph`,
  `IsMonotoneAsymptoticallyNonexpansiveOn.iterate_le_succ`
- `IsUniformlyLocallyNonexpansiveOn`, `isUniformlyLocallyNonexpansiveOn_def`,
  `isUniformlyLocallyNonexpansiveOn_iff`, `IsUniformlyLocallyNonexpansiveOn.continuousOn`,
  `IsUniformlyLocallyNonexpansiveOn.norm_iterate_sub_le`,
  `IsUniformlyLocallyNonexpansiveOn.isAsymptoticallyGNonexpansiveOn_ltDistDigraph`,
  `exists_mem_walkLengthSetOn_ltDistDigraph_of_convex`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2202.12728v1`).
- Section 3 (Main results):
  - Reflexive graph setup and Jachymski walk-length sets $[x]_G^L$: `Digraph.walkLengthSet`,
    `Digraph.mem_walkLengthSet_iff_exists_fin`, `Digraph.walkLengthSetOn`,
    `Digraph.coe_mem_walkLengthSetOn_iff`.
  - Definition 3.1 (asymptotically $G$-nonexpansive map): `IsAsymptoticallyGNonexpansiveOn`,
    `isAsymptoticallyGNonexpansiveOn_def`, `isAsymptoticallyGNonexpansiveOn_iff`,
    `isAsymptoticallyGNonexpansiveOn_iff_forall_nat`,
    `IsAsymptoticallyGNonexpansiveOn.adj_apply`, `IsAsymptoticallyGNonexpansiveOn.adj_iterate`,
    `IsAsymptoticallyGNonexpansiveOn.adj_orbit_succ`,
    `IsAsymptoticallyGNonexpansiveOn.exists_nonneg_modulus`,
    `IsAsymptoticallyGNonexpansiveOn.mem_walkLengthSetOn_iterate`,
    `IsNonexpansiveOn.isAsymptoticallyGNonexpansiveOn`.
  - Remark 3.1 and Corollary 3.1 (monotone asymptotically nonexpansive maps and comparability
    digraphs): `Digraph.comparabilityDigraph`, `Digraph.leDigraph`,
    `IsMonotoneAsymptoticallyNonexpansiveOn`, `isMonotoneAsymptoticallyNonexpansiveOn_iff_le`,
    `IsMonotoneAsymptoticallyNonexpansiveOn.asymptoticallyGNonexpansive_comparability`,
    `IsMonotoneAsymptoticallyNonexpansiveOn.isAsymptoticallyGNonexpansiveOn_leDigraph`,
    `IsMonotoneAsymptoticallyNonexpansiveOn.iterate_le_succ`.
- Section 4 (Applications to locally nonexpansive maps):
  - Uniformly locally nonexpansive condition (Eq. (1)), metric threshold digraph
    $E(G) = \{(x, y) : \|x - y\| < \varepsilon\}$, and convex segment subdivision:
    `Digraph.ltDistDigraph`, `IsUniformlyLocallyNonexpansiveOn`,
    `IsUniformlyLocallyNonexpansiveOn.continuousOn`,
    `IsUniformlyLocallyNonexpansiveOn.norm_iterate_sub_le`,
    `IsUniformlyLocallyNonexpansiveOn.isAsymptoticallyGNonexpansiveOn_ltDistDigraph`,
    `exists_mem_walkLengthSetOn_ltDistDigraph_of_convex`.
-/

@[expose] public section

namespace Papers.arxiv_2202_12728

namespace Digraph

section OrderDigraphs

/-- The comparability digraph on a type `V` equipped with `≤`, where `(x, y)` is a directed edge
precisely when `x ≤ y` or `y ≤ x`. -/
def comparabilityDigraph (V : Type*) [LE V] : Digraph V where
  Adj x y := x ≤ y ∨ y ≤ x

/-- Definitional equality for `Digraph.comparabilityDigraph`. -/
theorem comparabilityDigraph_def (V : Type*) [LE V] :
    comparabilityDigraph V = ⟨fun x y ↦ x ≤ y ∨ y ≤ x⟩ := rfl

/-- The directed order digraph on a type `V` equipped with `≤`, where `(x, y)` is a directed edge
precisely when `x ≤ y`. -/
def leDigraph (V : Type*) [LE V] : Digraph V where
  Adj x y := x ≤ y

/-- Definitional equality for `Digraph.leDigraph`. -/
theorem leDigraph_def (V : Type*) [LE V] : leDigraph V = ⟨(· ≤ ·)⟩ := rfl

variable {V : Type*} [LE V]

/-- Adjacency in `comparabilityDigraph V` is comparability `x ≤ y ∨ y ≤ x`. -/
@[simp, grind =]
theorem comparabilityDigraph_adj {x y : V} :
    (comparabilityDigraph V).Adj x y ↔ x ≤ y ∨ y ≤ x := .rfl

/-- The comparability digraph `comparabilityDigraph V` is symmetric. -/
@[simp]
theorem isSymmetric_comparabilityDigraph : (comparabilityDigraph V).IsSymmetric :=
  fun _ _ h ↦ h.symm

/-- Adjacency in `leDigraph V` coincides with `x ≤ y`. -/
@[simp, grind =]
theorem leDigraph_adj {x y : V} : (leDigraph V).Adj x y ↔ x ≤ y := .rfl

/-- The directed order digraph `leDigraph V` is a spanning subdigraph of
`comparabilityDigraph V`. -/
theorem leDigraph_le_comparabilityDigraph : leDigraph V ≤ comparabilityDigraph V :=
  fun _ _ h ↦ .inl h

end OrderDigraphs

section PreorderDigraphs

variable {V : Type*} [Preorder V]

/-- On a preordered type `V`, the comparability digraph `comparabilityDigraph V` is reflexive. -/
@[simp]
theorem isReflexive_comparabilityDigraph : (comparabilityDigraph V).IsReflexive :=
  fun x ↦ .inl (le_refl x)

/-- On a preordered type `V`, the directed order digraph `leDigraph V` is reflexive. -/
@[simp]
theorem isReflexive_leDigraph : (leDigraph V).IsReflexive := le_refl

end PreorderDigraphs

section PseudoMetricDigraph

/-- The metric threshold digraph on a pseudometric space `V` at radius `ε`, with an arc `(x, y)`
precisely when `dist x y < ε`. -/
def ltDistDigraph (V : Type*) [PseudoMetricSpace V] (ε : ℝ) : Digraph V where
  Adj x y := dist x y < ε

/-- Definitional equality for `Digraph.ltDistDigraph`. -/
theorem ltDistDigraph_def (V : Type*) [PseudoMetricSpace V] (ε : ℝ) :
    ltDistDigraph V ε = ⟨fun x y ↦ dist x y < ε⟩ := rfl

variable {V : Type*} [PseudoMetricSpace V]

/-- Adjacency in `ltDistDigraph V ε` is strict proximity `dist x y < ε`. -/
@[simp, grind =]
theorem ltDistDigraph_adj {ε : ℝ} {x y : V} :
    (ltDistDigraph V ε).Adj x y ↔ dist x y < ε := .rfl

/-- Whenever `0 < ε`, the metric threshold digraph `ltDistDigraph V ε` is reflexive. -/
theorem isReflexive_ltDistDigraph {ε : ℝ} (hε : 0 < ε) : (ltDistDigraph V ε).IsReflexive :=
  fun x ↦ by simpa only [ltDistDigraph_adj, dist_self] using hε

/-- The metric threshold digraph `ltDistDigraph V ε` is symmetric for every `ε : ℝ`. -/
@[simp]
theorem isSymmetric_ltDistDigraph (ε : ℝ) : (ltDistDigraph V ε).IsSymmetric :=
  fun _ _ h ↦ by simpa only [ltDistDigraph_adj, dist_comm] using h

end PseudoMetricDigraph

section SeminormedDistDigraph

variable {E : Type*} [SeminormedAddCommGroup E]

/-- In a seminormed additive commutative group, `(ltDistDigraph E ε).Adj x y` holds if and only if
`‖x - y‖ < ε`. -/
theorem ltDistDigraph_adj_iff_norm_sub_lt {ε : ℝ} {x y : E} :
    (ltDistDigraph E ε).Adj x y ↔ ‖x - y‖ < ε := by
  rw [ltDistDigraph_adj, dist_eq_norm]

end SeminormedDistDigraph

section WalkLengthSet

variable {V : Type*}

/-- The set $[x]_G^L$ of vertices reachable from `x` in `G` by a directed walk of length `L`. -/
def walkLengthSet (G : Digraph V) (L : ℕ) (x : V) : Set V :=
  {y : V | ∃ w : TauCeti.ArrowWalk G.AdjHom x y, w.length = L}

/-- Definitional equality for `Digraph.walkLengthSet`. -/
theorem walkLengthSet_def (G : Digraph V) (L : ℕ) (x : V) :
    walkLengthSet G L x = {y : V | ∃ w : TauCeti.ArrowWalk G.AdjHom x y, w.length = L} := rfl

/-- Membership characterization for `Digraph.walkLengthSet`. -/
@[simp, grind =]
theorem mem_walkLengthSet_iff {G : Digraph V} {L : ℕ} {x y : V} :
    y ∈ walkLengthSet G L x ↔ ∃ w : TauCeti.ArrowWalk G.AdjHom x y, w.length = L := .rfl

/-- A vertex `y` belongs to `walkLengthSet G L x` if and only if there is a vertex sequence
`p : Fin (L + 1) → V` from `x` to `y` whose consecutive steps are directed arcs of `G`. -/
theorem mem_walkLengthSet_iff_exists_fin {G : Digraph V} {L : ℕ} {x y : V} :
    y ∈ walkLengthSet G L x ↔
      ∃ p : Fin (L + 1) → V,
        p 0 = x ∧ p (Fin.last L) = y ∧ ∀ i : Fin L, G.Adj (p i.castSucc) (p i.succ) := by
  rw [mem_walkLengthSet_iff]
  induction L generalizing y with
  | zero =>
    constructor
    · rintro ⟨w, hw⟩
      have hxy : x = y := @Quiver.Path.eq_of_length_zero V ⟨G.AdjHom⟩ x y w hw
      exact ⟨fun _ ↦ x, rfl, hxy, Fin.elim0⟩
    · rintro ⟨p, hp0, hpl, _⟩
      obtain rfl : y = x := hpl.symm.trans hp0
      exact ⟨TauCeti.ArrowWalk.nil y, rfl⟩
  | succ L ih =>
    constructor
    · rintro ⟨w, hw⟩
      cases w with
      | nil => cases hw
      | @cons z _ w' e =>
        have hw' : TauCeti.ArrowWalk.length (Q := G.AdjHom) w' = L := Nat.succ.inj hw
        obtain ⟨q, hq0, hql, hq⟩ := ih.mp ⟨w', hw'⟩
        refine ⟨Fin.snoc q y, ?_, by simp, ?_⟩
        · simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using hq0
        · refine Fin.lastCases ?_ (fun j ↦ ?_)
          · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hql] using e.down
          · simpa only [Fin.snoc_castSucc, Fin.succ_castSucc] using hq j
    · rintro ⟨p, hp0, hpl, hp⟩
      let q : Fin (L + 1) → V := fun i ↦ p i.castSucc
      have hq_adj : ∀ j : Fin L, G.Adj (q j.castSucc) (q j.succ) := fun j ↦ by
        dsimp only [q]
        rw [← Fin.succ_castSucc]
        exact hp j.castSucc
      obtain ⟨w', hw'⟩ := ih.mpr ⟨q, by simpa only [q, Fin.castSucc_zero] using hp0, rfl, hq_adj⟩
      have hadj : G.Adj (q (Fin.last L)) y := by
        simpa only [q, Fin.succ_last, hpl] using hp (Fin.last L)
      exact ⟨w'.cons ⟨hadj⟩, congrArg Nat.succ hw'⟩

/-- A vertex belongs to `walkLengthSet G 0 x` if and only if it equals `x`. -/
@[simp high]
theorem mem_walkLengthSet_zero_iff {G : Digraph V} {x y : V} :
    y ∈ walkLengthSet G 0 x ↔ y = x := by
  rw [mem_walkLengthSet_iff_exists_fin]
  exact ⟨fun ⟨_, hp0, hpl, _⟩ ↦ hpl.symm.trans hp0,
    fun hy ↦ ⟨fun _ ↦ x, rfl, hy.symm, Fin.elim0⟩⟩

/-- A vertex belongs to `walkLengthSet G 1 x` if and only if `G.Adj x y`. -/
@[simp high]
theorem mem_walkLengthSet_one_iff {G : Digraph V} {x y : V} :
    y ∈ walkLengthSet G 1 x ↔ G.Adj x y := by
  rw [mem_walkLengthSet_iff_exists_fin]
  refine ⟨fun ⟨p, hp0, hpl, hp⟩ ↦ ?_, fun hxy ↦ ?_⟩
  · have h0 := hp 0
    rwa [Fin.castSucc_zero, hp0, show (0 : Fin 1).succ = Fin.last 1 from rfl, hpl] at h0
  · refine ⟨Fin.snoc (fun _ : Fin 1 ↦ x) y, rfl, rfl, fun i ↦ ?_⟩
    rw [Fin.eq_zero i]
    exact hxy

/-- The set $[x]_{G|_K}^L$ of vertices reachable from `x` by a directed walk of length `L` in `G`
whose vertices all belong to `K`. -/
def walkLengthSetOn (G : Digraph V) (K : Set V) (L : ℕ) (x : V) : Set V :=
  {y : V | ∃ p : Fin (L + 1) → V,
    p 0 = x ∧ p (Fin.last L) = y ∧ (∀ i, p i ∈ K) ∧
      ∀ i : Fin L, G.Adj (p i.castSucc) (p i.succ)}

/-- Definitional equality for `Digraph.walkLengthSetOn`. -/
theorem walkLengthSetOn_def (G : Digraph V) (K : Set V) (L : ℕ) (x : V) :
    walkLengthSetOn G K L x =
      {y : V | ∃ p : Fin (L + 1) → V,
        p 0 = x ∧ p (Fin.last L) = y ∧ (∀ i, p i ∈ K) ∧
          ∀ i : Fin L, G.Adj (p i.castSucc) (p i.succ)} := rfl

/-- Membership characterization for `Digraph.walkLengthSetOn`. -/
@[simp, grind =]
theorem mem_walkLengthSetOn_iff {G : Digraph V} {K : Set V} {L : ℕ} {x y : V} :
    y ∈ walkLengthSetOn G K L x ↔
      ∃ p : Fin (L + 1) → V,
        p 0 = x ∧ p (Fin.last L) = y ∧ (∀ i, p i ∈ K) ∧
          ∀ i : Fin L, G.Adj (p i.castSucc) (p i.succ) := .rfl

/-- Every walk of length `L` restricted to `K` is in particular a walk of length `L` in `G`. -/
theorem walkLengthSetOn_subset_walkLengthSet (G : Digraph V) (K : Set V) (L : ℕ) (x : V) :
    walkLengthSetOn G K L x ⊆ walkLengthSet G L x := by
  intro y hy
  rw [mem_walkLengthSet_iff_exists_fin]
  rcases hy with ⟨p, hp0, hpl, _, hp⟩
  exact ⟨p, hp0, hpl, hp⟩

/-- Every endpoint in `walkLengthSetOn G K L x` belongs to `K`. -/
theorem walkLengthSetOn_subset (G : Digraph V) (K : Set V) (L : ℕ) (x : V) :
    walkLengthSetOn G K L x ⊆ K := by
  rintro _ ⟨p, _, rfl, hpK, _⟩
  exact hpK (Fin.last L)

/-- Whenever `walkLengthSetOn G K L x` contains a vertex `y`, the source vertex `x` lies in `K`. -/
theorem left_mem_of_mem_walkLengthSetOn {G : Digraph V} {K : Set V} {L : ℕ} {x y : V}
    (hy : y ∈ walkLengthSetOn G K L x) : x ∈ K := by
  rcases hy with ⟨p, rfl, _, hpK, _⟩
  exact hpK 0

/-- On `Set.univ`, `walkLengthSetOn G` coincides with `walkLengthSet G`. -/
@[simp]
theorem walkLengthSetOn_univ (G : Digraph V) (L : ℕ) (x : V) :
    walkLengthSetOn G Set.univ L x = walkLengthSet G L x := by
  ext y
  rw [mem_walkLengthSetOn_iff, mem_walkLengthSet_iff_exists_fin]
  simp

/-- Membership in `walkLengthSetOn G K 0 x` holds if and only if `x ∈ K` and `y = x`. -/
@[simp high]
theorem mem_walkLengthSetOn_zero_iff {G : Digraph V} {K : Set V} {x y : V} :
    y ∈ walkLengthSetOn G K 0 x ↔ x ∈ K ∧ y = x := by
  rw [mem_walkLengthSetOn_iff]
  refine ⟨fun ⟨p, hp0, hpl, hpK, _⟩ ↦ ⟨hp0 ▸ hpK 0, hpl.symm.trans hp0⟩, ?_⟩
  rintro ⟨hx, rfl⟩
  exact ⟨fun _ ↦ y, rfl, rfl, fun _ ↦ hx, Fin.elim0⟩

/-- Membership in `walkLengthSetOn G K 1 x` holds if and only if `x ∈ K`, `y ∈ K`, and
`G.Adj x y`. -/
@[simp high]
theorem mem_walkLengthSetOn_one_iff {G : Digraph V} {K : Set V} {x y : V} :
    y ∈ walkLengthSetOn G K 1 x ↔ x ∈ K ∧ y ∈ K ∧ G.Adj x y := by
  rw [mem_walkLengthSetOn_iff]
  refine ⟨fun ⟨p, hp0, hpl, hpK, hp⟩ ↦ ⟨hp0 ▸ hpK 0, hpl ▸ hpK (Fin.last 1), ?_⟩, ?_⟩
  · have h0 := hp 0
    rwa [Fin.castSucc_zero, hp0, show (0 : Fin 1).succ = Fin.last 1 from rfl, hpl] at h0
  · rintro ⟨hx, hy, hxy⟩
    refine ⟨fun i : Fin 2 ↦ if i = 0 then x else y, rfl, rfl, fun i ↦ ?_, fun i ↦ ?_⟩
    · dsimp only
      split_ifs
      exacts [hx, hy]
    · rw [Fin.eq_zero i]
      exact hxy

/-- For `x, y : K`, `(y : V) ∈ walkLengthSetOn G K L (x : V)` if and only if `y` belongs to
`walkLengthSet (G.induce K) L x`. -/
theorem coe_mem_walkLengthSetOn_iff {G : Digraph V} {K : Set V} {L : ℕ} {x y : K} :
    (y : V) ∈ walkLengthSetOn G K L (x : V) ↔ y ∈ walkLengthSet (G.induce K) L x := by
  rw [mem_walkLengthSetOn_iff, mem_walkLengthSet_iff_exists_fin]
  constructor
  · rintro ⟨p, hp0, hpl, hpK, hp⟩
    exact ⟨fun i ↦ ⟨p i, hpK i⟩, Subtype.ext hp0, Subtype.ext hpl,
      fun i ↦ _root_.Digraph.induce_adj.mpr (hp i)⟩
  · rintro ⟨p, hp0, hpl, hp⟩
    exact ⟨fun i ↦ (p i : V), congrArg Subtype.val hp0, congrArg Subtype.val hpl,
      fun i ↦ (p i).2, fun i ↦ _root_.Digraph.induce_adj.mp (hp i)⟩

end WalkLengthSet

end Digraph

section AsymptoticallyGNonexpansive

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A map `T : E → E` is asymptotically `G`-nonexpansive on `K ⊆ E` if `T` preserves directed
edges of `G` between points of `K` and admits a modulus sequence `α : ℕ → ℝ` converging to `1` such
that `‖T^[n] x - T^[n] y‖ ≤ α n * ‖x - y‖` for all `n ≥ 1` and all `x, y ∈ K` with `G.Adj x y`. -/
def IsAsymptoticallyGNonexpansiveOn (G : Digraph E) (K : Set E) (T : E → E) : Prop :=
  (∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → G.Adj x y → G.Adj (T x) (T y)) ∧
    ∃ α : ℕ → ℝ, Filter.Tendsto α Filter.atTop (nhds 1) ∧
      ∀ n ≥ 1, ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → G.Adj x y →
        ‖T^[n] x - T^[n] y‖ ≤ α n * ‖x - y‖

/-- Definitional equality for `IsAsymptoticallyGNonexpansiveOn`. -/
theorem isAsymptoticallyGNonexpansiveOn_def (G : Digraph E) (K : Set E) (T : E → E) :
    IsAsymptoticallyGNonexpansiveOn G K T =
      ((∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → G.Adj x y → G.Adj (T x) (T y)) ∧
        ∃ α : ℕ → ℝ, Filter.Tendsto α Filter.atTop (nhds 1) ∧
          ∀ n ≥ 1, ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → G.Adj x y →
            ‖T^[n] x - T^[n] y‖ ≤ α n * ‖x - y‖) := rfl

/-- Unfolding equivalence for `IsAsymptoticallyGNonexpansiveOn`. -/
@[simp, grind =]
theorem isAsymptoticallyGNonexpansiveOn_iff {G : Digraph E} {K : Set E} {T : E → E} :
    IsAsymptoticallyGNonexpansiveOn G K T ↔
      (∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → G.Adj x y → G.Adj (T x) (T y)) ∧
        ∃ α : ℕ → ℝ, Filter.Tendsto α Filter.atTop (nhds 1) ∧
          ∀ n ≥ 1, ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → G.Adj x y →
            ‖T^[n] x - T^[n] y‖ ≤ α n * ‖x - y‖ := .rfl

/-- Characterization of `IsAsymptoticallyGNonexpansiveOn` quantifying over all `n : ℕ` (including
`n = 0` by setting `α 0 = 1`). -/
theorem isAsymptoticallyGNonexpansiveOn_iff_forall_nat {G : Digraph E} {K : Set E} {T : E → E} :
    IsAsymptoticallyGNonexpansiveOn G K T ↔
      (∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → G.Adj x y → G.Adj (T x) (T y)) ∧
        ∃ α : ℕ → ℝ, Filter.Tendsto α Filter.atTop (nhds 1) ∧
          ∀ (n : ℕ) ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → G.Adj x y →
            ‖T^[n] x - T^[n] y‖ ≤ α n * ‖x - y‖ := by
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨α, hα, h⟩ ↦ ⟨α, hα, fun n _ ↦ h n⟩⟩
  rintro ⟨α, hα, h⟩
  refine ⟨fun n ↦ if n = 0 then 1 else α n, ?_, fun n x hx y hy hxy ↦ ?_⟩
  · refine hα.congr' ?_
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    simp [hn]
  · cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      exact h (m + 1) (Nat.succ_pos m) hx hy hxy

/-- An asymptotically `G`-nonexpansive map on `K` preserves `G`-adjacency between points of `K`. -/
theorem IsAsymptoticallyGNonexpansiveOn.adj_apply {G : Digraph E} {K : Set E} {T : E → E}
    (hT : IsAsymptoticallyGNonexpansiveOn G K T) {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    (hxy : G.Adj x y) : G.Adj (T x) (T y) :=
  hT.1 hx hy hxy

/-- Every iterate `T^[n]` of a `K`-invariant asymptotically `G`-nonexpansive map preserves
`G`-adjacency on `K`. -/
theorem IsAsymptoticallyGNonexpansiveOn.adj_iterate {G : Digraph E} {K : Set E} {T : E → E}
    (hT : IsAsymptoticallyGNonexpansiveOn G K T) (hMaps : Set.MapsTo T K K) {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) (hxy : G.Adj x y) (n : ℕ) : G.Adj (T^[n] x) (T^[n] y) := by
  induction n with
  | zero => exact hxy
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hT.adj_apply (hMaps.iterate n hx) (hMaps.iterate n hy) ih

/-- If `T` maps `K` into `K`, is asymptotically `G`-nonexpansive on `K`, and satisfies
`G.Adj z (T z)` on `K`, then consecutive iterates along any `K`-orbit are `G`-adjacent. -/
theorem IsAsymptoticallyGNonexpansiveOn.adj_orbit_succ {G : Digraph E} {K : Set E} {T : E → E}
    (hT : IsAsymptoticallyGNonexpansiveOn G K T) (hMaps : Set.MapsTo T K K)
    (hGraph : ∀ z ∈ K, G.Adj z (T z)) {x : E} (hx : x ∈ K) (n : ℕ) :
    G.Adj (T^[n] x) (T^[n + 1] x) := by
  rw [Function.iterate_succ_apply]
  exact hT.adj_iterate hMaps hx (hMaps hx) (hGraph x hx) n

/-- Every asymptotically `G`-nonexpansive map on `K` admits a nonnegative modulus sequence
`α : ℕ → ℝ` converging to `1`. -/
theorem IsAsymptoticallyGNonexpansiveOn.exists_nonneg_modulus {G : Digraph E} {K : Set E}
    {T : E → E} (hT : IsAsymptoticallyGNonexpansiveOn G K T) :
    ∃ α : ℕ → ℝ, (∀ n, 0 ≤ α n) ∧ Filter.Tendsto α Filter.atTop (nhds 1) ∧
      ∀ n ≥ 1, ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → G.Adj x y →
        ‖T^[n] x - T^[n] y‖ ≤ α n * ‖x - y‖ := by
  obtain ⟨α, hα, hbound⟩ := hT.2
  refine ⟨fun n ↦ max (α n) 0, fun _ ↦ le_max_right _ _, ?_, fun n hn x hx y hy hxy ↦ ?_⟩
  · simpa using hα.max (tendsto_const_nhds (x := (0 : ℝ)))
  · exact (hbound n hn hx hy hxy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- Iterates of a `K`-invariant asymptotically `G`-nonexpansive map push length-`L` walks in `K`
to length-`L` walks in `K`. -/
theorem IsAsymptoticallyGNonexpansiveOn.mem_walkLengthSetOn_iterate {G : Digraph E} {K : Set E}
    {T : E → E} (hT : IsAsymptoticallyGNonexpansiveOn G K T) (hMaps : Set.MapsTo T K K) {L : ℕ}
    {x y : E} (hy : y ∈ Digraph.walkLengthSetOn G K L x) (n : ℕ) :
    T^[n] y ∈ Digraph.walkLengthSetOn G K L (T^[n] x) := by
  rcases hy with ⟨p, hp0, hpl, hpK, hp⟩
  exact ⟨fun i ↦ T^[n] (p i), congrArg (T^[n]) hp0, congrArg (T^[n]) hpl,
    fun i ↦ hMaps.iterate n (hpK i),
    fun i ↦ hT.adj_iterate hMaps (hpK i.castSucc) (hpK i.succ) (hp i) n⟩

end AsymptoticallyGNonexpansive

section NonexpansiveBridge

variable {E : Type*} [NormedAddCommGroup E]

/-- Every `K`-invariant map that is nonexpansive on `K` and preserves `G`-edges on `K` is
asymptotically `G`-nonexpansive on `K` (with constant modulus `1`). -/
theorem IsNonexpansiveOn.isAsymptoticallyGNonexpansiveOn {G : Digraph E} {K : Set E} {T : E → E}
    (hT : IsNonexpansiveOn K T) (hMaps : Set.MapsTo T K K)
    (hAdj : ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → G.Adj x y → G.Adj (T x) (T y)) :
    IsAsymptoticallyGNonexpansiveOn G K T := by
  refine ⟨hAdj, ⟨fun _ ↦ 1, tendsto_const_nhds, fun n _ x hx y hy _ ↦ ?_⟩⟩
  rw [one_mul]
  have hiter : ∀ m : ℕ, ‖T^[m] x - T^[m] y‖ ≤ ‖x - y‖ := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hT (hMaps.iterate k hx) (hMaps.iterate k hy)).trans ih
  exact hiter n

end NonexpansiveBridge

section MonotoneAsymptoticallyNonexpansive

variable {E : Type*} [SeminormedAddCommGroup E] [LE E]

/-- A map `T : E → E` is monotone asymptotically nonexpansive on `K ⊆ E` if `T` is order-preserving
on `K` and admits a modulus sequence `α : ℕ → ℝ` converging to `1` such that
`‖T^[n] x - T^[n] y‖ ≤ α n * ‖x - y‖` for all `n ≥ 1` and all comparable `x, y ∈ K`. -/
def IsMonotoneAsymptoticallyNonexpansiveOn (K : Set E) (T : E → E) : Prop :=
  (∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → x ≤ y → T x ≤ T y) ∧
    ∃ α : ℕ → ℝ, Filter.Tendsto α Filter.atTop (nhds 1) ∧
      ∀ n ≥ 1, ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → (x ≤ y ∨ y ≤ x) →
        ‖T^[n] x - T^[n] y‖ ≤ α n * ‖x - y‖

/-- Definitional equality for `IsMonotoneAsymptoticallyNonexpansiveOn`. -/
theorem isMonotoneAsymptoticallyNonexpansiveOn_def (K : Set E) (T : E → E) :
    IsMonotoneAsymptoticallyNonexpansiveOn K T =
      ((∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → x ≤ y → T x ≤ T y) ∧
        ∃ α : ℕ → ℝ, Filter.Tendsto α Filter.atTop (nhds 1) ∧
          ∀ n ≥ 1, ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → (x ≤ y ∨ y ≤ x) →
            ‖T^[n] x - T^[n] y‖ ≤ α n * ‖x - y‖) := rfl

/-- Unfolding equivalence for `IsMonotoneAsymptoticallyNonexpansiveOn`. -/
@[simp, grind =]
theorem isMonotoneAsymptoticallyNonexpansiveOn_iff {K : Set E} {T : E → E} :
    IsMonotoneAsymptoticallyNonexpansiveOn K T ↔
      (∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → x ≤ y → T x ≤ T y) ∧
        ∃ α : ℕ → ℝ, Filter.Tendsto α Filter.atTop (nhds 1) ∧
          ∀ n ≥ 1, ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → (x ≤ y ∨ y ≤ x) →
            ‖T^[n] x - T^[n] y‖ ≤ α n * ‖x - y‖ := .rfl

/-- By symmetry of `‖· - ·‖`, `IsMonotoneAsymptoticallyNonexpansiveOn K T` is equivalent to
imposing the asymptotic norm bound only on ordered pairs `x ≤ y` in `K`. -/
theorem isMonotoneAsymptoticallyNonexpansiveOn_iff_le {K : Set E} {T : E → E} :
    IsMonotoneAsymptoticallyNonexpansiveOn K T ↔
      (∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → x ≤ y → T x ≤ T y) ∧
        ∃ α : ℕ → ℝ, Filter.Tendsto α Filter.atTop (nhds 1) ∧
          ∀ n ≥ 1, ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → x ≤ y →
            ‖T^[n] x - T^[n] y‖ ≤ α n * ‖x - y‖ := by
  refine and_congr_right fun _ ↦ exists_congr fun α ↦ and_congr_right fun _ ↦ ?_
  constructor
  · exact fun h n hn x hx y hy hxy ↦ h n hn hx hy (.inl hxy)
  · intro h n hn x hx y hy hcmp
    rcases hcmp with hxy | hyx
    · exact h n hn hx hy hxy
    · rw [norm_sub_rev (T^[n] x) (T^[n] y), norm_sub_rev x y]
      exact h n hn hy hx hyx

/-- Every monotone asymptotically nonexpansive map on `K` is asymptotically `G`-nonexpansive on `K`
for the comparability digraph `Digraph.comparabilityDigraph E`. -/
theorem IsMonotoneAsymptoticallyNonexpansiveOn.asymptoticallyGNonexpansive_comparability
    {K : Set E} {T : E → E} (hT : IsMonotoneAsymptoticallyNonexpansiveOn K T) :
    IsAsymptoticallyGNonexpansiveOn (Digraph.comparabilityDigraph E) K T :=
  ⟨fun _ hx _ hy hcmp ↦ hcmp.elim (fun h ↦ .inl (hT.1 hx hy h)) (fun h ↦ .inr (hT.1 hy hx h)),
    hT.2⟩

/-- Every monotone asymptotically nonexpansive map on `K` is asymptotically `G`-nonexpansive on `K`
for the directed order digraph `Digraph.leDigraph E`. -/
theorem IsMonotoneAsymptoticallyNonexpansiveOn.isAsymptoticallyGNonexpansiveOn_leDigraph
    {K : Set E} {T : E → E} (hT : IsMonotoneAsymptoticallyNonexpansiveOn K T) :
    IsAsymptoticallyGNonexpansiveOn (Digraph.leDigraph E) K T := by
  obtain ⟨α, hα, hbound⟩ := hT.2
  exact ⟨hT.1, ⟨α, hα, fun n hn x hx y hy hxy ↦ hbound n hn hx hy (.inl hxy)⟩⟩

/-- Along any `K`-invariant Picard orbit starting from `x₀ ∈ K` with `x₀ ≤ T x₀`, consecutive
iterates of a monotone asymptotically nonexpansive map satisfy `T^[n] x₀ ≤ T^[n + 1] x₀`. -/
theorem IsMonotoneAsymptoticallyNonexpansiveOn.iterate_le_succ {K : Set E} {T : E → E}
    (hT : IsMonotoneAsymptoticallyNonexpansiveOn K T) (hMaps : Set.MapsTo T K K) {x₀ : E}
    (hx₀ : x₀ ∈ K) (hle : x₀ ≤ T x₀) (n : ℕ) : T^[n] x₀ ≤ T^[n + 1] x₀ := by
  rw [Function.iterate_succ_apply]
  exact hT.isAsymptoticallyGNonexpansiveOn_leDigraph.adj_iterate hMaps hx₀ (hMaps hx₀) hle n

end MonotoneAsymptoticallyNonexpansive

section UniformlyLocallyNonexpansive

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A map `T : E → E` is uniformly locally nonexpansive on `K ⊆ E` at threshold `ε` if
`‖T x - T y‖ ≤ ‖x - y‖` whenever `x, y ∈ K` satisfy `‖x - y‖ < ε`. -/
def IsUniformlyLocallyNonexpansiveOn (K : Set E) (ε : ℝ) (T : E → E) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ‖x - y‖ < ε → ‖T x - T y‖ ≤ ‖x - y‖

/-- Definitional equality for `IsUniformlyLocallyNonexpansiveOn`. -/
theorem isUniformlyLocallyNonexpansiveOn_def (K : Set E) (ε : ℝ) (T : E → E) :
    IsUniformlyLocallyNonexpansiveOn K ε T =
      (∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ‖x - y‖ < ε → ‖T x - T y‖ ≤ ‖x - y‖) := rfl

/-- Unfolding equivalence for `IsUniformlyLocallyNonexpansiveOn`. -/
@[simp, grind =]
theorem isUniformlyLocallyNonexpansiveOn_iff {K : Set E} {ε : ℝ} {T : E → E} :
    IsUniformlyLocallyNonexpansiveOn K ε T ↔
      ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ‖x - y‖ < ε → ‖T x - T y‖ ≤ ‖x - y‖ := .rfl

/-- Every uniformly locally nonexpansive map on `K` with positive threshold `0 < ε` is continuous
on `K`. -/
theorem IsUniformlyLocallyNonexpansiveOn.continuousOn {K : Set E} {ε : ℝ} {T : E → E}
    (hT : IsUniformlyLocallyNonexpansiveOn K ε T) (hε : 0 < ε) : ContinuousOn T K := by
  rw [Metric.continuousOn_iff]
  intro x hx δ hδ
  refine ⟨min ε δ, lt_min hε hδ, fun y hy hyx ↦ ?_⟩
  rw [dist_eq_norm] at hyx ⊢
  exact (hT hy hx (lt_min_iff.mp hyx).1).trans_lt (lt_min_iff.mp hyx).2

/-- Every iterate `T^[n]` of a `K`-invariant uniformly locally nonexpansive map satisfies
`‖T^[n] x - T^[n] y‖ ≤ ‖x - y‖` for `x, y ∈ K` with `‖x - y‖ < ε`. -/
theorem IsUniformlyLocallyNonexpansiveOn.norm_iterate_sub_le {K : Set E} {ε : ℝ} {T : E → E}
    (hT : IsUniformlyLocallyNonexpansiveOn K ε T) (hMaps : Set.MapsTo T K K) {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) (hxy : ‖x - y‖ < ε) (n : ℕ) :
    ‖T^[n] x - T^[n] y‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hT (hMaps.iterate n hx) (hMaps.iterate n hy) (ih.trans_lt hxy)).trans ih

/-- Every `K`-invariant uniformly locally nonexpansive map at threshold `ε` is asymptotically
`G`-nonexpansive on `K` for the metric threshold digraph `Digraph.ltDistDigraph E ε`. -/
theorem IsUniformlyLocallyNonexpansiveOn.isAsymptoticallyGNonexpansiveOn_ltDistDigraph
    {K : Set E} {ε : ℝ} {T : E → E} (hT : IsUniformlyLocallyNonexpansiveOn K ε T)
    (hMaps : Set.MapsTo T K K) :
    IsAsymptoticallyGNonexpansiveOn (Digraph.ltDistDigraph E ε) K T := by
  refine ⟨fun x hx y hy hxy ↦ ?_, ⟨fun _ ↦ 1, tendsto_const_nhds, fun n _ x hx y hy hxy ↦ ?_⟩⟩
  · rw [Digraph.ltDistDigraph_adj_iff_norm_sub_lt] at hxy ⊢
    exact (hT hx hy hxy).trans_lt hxy
  · rw [Digraph.ltDistDigraph_adj_iff_norm_sub_lt] at hxy
    simpa only [one_mul] using hT.norm_iterate_sub_le hMaps hx hy hxy n

end UniformlyLocallyNonexpansive

section ConvexWalkSubdivision

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any two points `x, y` in a convex subset `K` of a real seminormed space are joined in `K` by a
directed walk of positive length in `Digraph.ltDistDigraph E ε` for every `0 < ε`. -/
theorem exists_mem_walkLengthSetOn_ltDistDigraph_of_convex {K : Set E} (hK : Convex ℝ K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ L ≥ 1, y ∈ Digraph.walkLengthSetOn (Digraph.ltDistDigraph E ε) K L x := by
  let L : ℕ := ⌊‖y - x‖ / ε⌋₊ + 1
  have hL1 : L ≥ 1 := Nat.succ_pos _
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hstep_lt : ‖y - x‖ / (L : ℝ) < ε := by
    have hfl : ‖y - x‖ / ε < (L : ℝ) := by
      dsimp only [L]
      push_cast
      exact Nat.lt_floor_add_one (‖y - x‖ / ε)
    have hmul : ‖y - x‖ < (L : ℝ) * ε := (div_lt_iff₀ hε).mp hfl
    exact (div_lt_iff₀ hLpos).mpr (by linarith)
  refine ⟨L, hL1, ?_⟩
  rw [Digraph.mem_walkLengthSetOn_iff]
  refine ⟨fun i : Fin (L + 1) ↦ (1 - (i : ℝ) / (L : ℝ)) • x + ((i : ℝ) / (L : ℝ)) • y,
    by simp, by simp [hLpos.ne'], fun i ↦ ?_, fun i ↦ ?_⟩
  · have ht0 : 0 ≤ (i : ℝ) / (L : ℝ) := div_nonneg (Nat.cast_nonneg _) hLpos.le
    have ht1 : (i : ℝ) / (L : ℝ) ≤ 1 :=
      (div_le_one hLpos).mpr (by exact_mod_cast Fin.is_le i)
    exact hK hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 _)
  · rw [Digraph.ltDistDigraph_adj_iff_norm_sub_lt]
    have hdiff : ((1 - (i.castSucc : ℝ) / (L : ℝ)) • x + ((i.castSucc : ℝ) / (L : ℝ)) • y) -
        ((1 - (i.succ : ℝ) / (L : ℝ)) • x + ((i.succ : ℝ) / (L : ℝ)) • y) =
        (-((1 : ℝ) / (L : ℝ))) • (y - x) := by
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos one_pos hLpos),
      one_div_mul_eq_div]
    exact hstep_lt

end ConvexWalkSubdivision

end Papers.arxiv_2202_12728
