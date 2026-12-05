module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Lehner, "A note on classes of
   subgraphs of locally finite graphs", arXiv:2205.12824 (v1), https://arxiv.org/abs/2205.12824.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Combinatorics.LocalGraphTopology.LocalMetric
public import Papers.arxiv_2205_12824.Defs

/-!
# Closure, Compactness, and $\sigma$-Compactness Criteria in the Local Topology

Foundational topological lemmas for Lehner's characterization of closed graph classes admitting
locally finite universal graphs (`arXiv:2205.12824v1`), together with a
formalized erratum and unconditional direct-limit repair for `\label{lem:inclosure}`.

## Main declarations

- Closedness: `IsClosedRootedClass`, `isClosedRootedClass_iff_closure`,
  `Papers.arxiv_2205_12824.isClosedBallClass_iff_isClosedRootedClass`.
- Closure via level rays: `Papers.arxiv_2205_12824.mem_closure_iff_exists_ballTreeRay_localDist`,
  `Papers.arxiv_2205_12824.mem_closure_iff_exists_ballTreeRay`,
  `Papers.arxiv_2205_12824.mem_closure_locallyFiniteRootedClass_iff_exists_pathLimit`,
  `gluedRayLimitGraph`, `gluedRayLimit`, `gluedRayLimit_def`,
  `gluedRayLimit_ballClass`, `mem_closure_iff_exists_gluedRayLimit`.
- Non-locally-finite counterexamples: `bouquetGraph`, `bouquetRayGraph`,
  `Papers.arxiv_2205_12824.exists_ne_localDist_eq_zero`,
  `Papers.arxiv_2205_12824.exists_countable_rooted_class_not_single_ray_closure`,
  `Papers.arxiv_2205_12824.not_forall_mem_closure_iff_exists_pathLimit`.
- Compactness & $\sigma$-compactness: `Papers.arxiv_2205_12824.isCompact_iff_isCompact_subtype`,
  `Papers.arxiv_2205_12824.isCompact_iff_isLocallyFinite_ballTree`,
  `Papers.arxiv_2205_12824.IsClosedRootedClass.isCompact_iff`,
  `Papers.arxiv_2205_12824.isSigmaCompact_iff_isSigmaCompact_subtype`,
  `Papers.arxiv_2205_12824.isSigmaCompact_iff_not_hasSubdivInfRegTree`,
  `Papers.arxiv_2205_12824.IsClosedRootedClass.isSigmaCompact_iff`.

## Source correspondence

Corresponds to `arXiv:2205.12824v1`:
- Closedness (lines 71, 142): `IsClosedRootedClass`, `isClosedRootedClass_iff_closure`,
  `isClosedBallClass_iff_isClosedRootedClass`.
- Lemma 2.1 (`\label{lem:inclosure}`, lines 150–160):
  `mem_closure_iff_exists_ballTreeRay_localDist`, `mem_closure_iff_exists_ballTreeRay`,
  `mem_closure_locallyFiniteRootedClass_iff_exists_pathLimit`, `gluedRayLimit`,
  `mem_closure_iff_exists_gluedRayLimit`.
- Lemma 2.2 (`\label{lem:compactnesscriterion}`, lines 168–169):
  `isCompact_iff_isCompact_subtype`, `isCompact_iff_isLocallyFinite_ballTree`,
  `IsClosedRootedClass.isCompact_iff`, `isSigmaCompact_iff_isSigmaCompact_subtype`,
  `isSigmaCompact_iff_not_hasSubdivInfRegTree`, `IsClosedRootedClass.isSigmaCompact_iff`.
-/

public section

namespace Papers.arxiv_2205_12824

open SimpleGraph
open RootedCountableClass (ballClass_ballClass ballClass_zero ballClass_zero_eq rootBallClass)

/-! ### Closedness in `LocallyFiniteRootedClass` and Ball-Topology Closedness -/

section Closedness

/-- A set `ℋ` of rooted countable isomorphism classes is closed if every member is locally finite
and `ℋ` pulls back to a closed subset of `LocallyFiniteRootedClass`. -/
@[expose] def IsClosedRootedClass (ℋ : Set RootedCountableClass) : Prop :=
  (∀ c ∈ ℋ, c.IsLocallyFinite) ∧
    IsClosed (Subtype.val ⁻¹' ℋ : Set LocallyFiniteRootedClass)

theorem isClosedRootedClass_def (ℋ : Set RootedCountableClass) :
    IsClosedRootedClass ℋ = ((∀ c ∈ ℋ, c.IsLocallyFinite) ∧
      IsClosed (Subtype.val ⁻¹' ℋ : Set LocallyFiniteRootedClass)) := rfl

@[simp, grind =] theorem isClosedRootedClass_iff {ℋ : Set RootedCountableClass} :
    IsClosedRootedClass ℋ ↔
      (∀ c ∈ ℋ, c.IsLocallyFinite) ∧
        IsClosed (Subtype.val ⁻¹' ℋ : Set LocallyFiniteRootedClass) := Iff.rfl

/-- For a set `ℋ` of locally finite rooted classes, `IsClosedRootedClass ℋ` holds if and only if
every locally finite class in `closure ℋ` belongs to `ℋ`. -/
theorem isClosedRootedClass_iff_closure {ℋ : Set RootedCountableClass}
    (hℋ : ∀ c ∈ ℋ, c.IsLocallyFinite) :
    IsClosedRootedClass ℋ ↔
      ∀ c : RootedCountableClass, c.IsLocallyFinite → c ∈ closure ℋ → c ∈ ℋ := by
  rw [isClosedRootedClass_iff, and_iff_right hℋ, ← closure_subset_iff_isClosed]
  refine ⟨fun hsub c hc hmem ↦ @hsub ⟨c, hc⟩ (Metric.mem_closure_iff.mpr fun ε hε ↦
      let ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp hmem ε hε
      ⟨⟨g, hℋ g hg⟩, hg, hd⟩),
    fun hclose x hx ↦ hclose x.1 x.2 (Metric.mem_closure_iff.mpr fun ε hε ↦
      let ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε; ⟨y.1, hy, hdist⟩)⟩

private lemma ballClass_eq_iff_isPointedIso (x y : RootedCountableGraph) (r : ℕ) :
    (RootedCountableClass.mk x).ballClass r = (RootedCountableClass.mk y).ballClass r ↔
      IsPointedIso (x.graph.closedBallGraph x.root r) (x.graph.closedBallRoot x.root r)
        (y.graph.closedBallGraph y.root r) (y.graph.closedBallRoot y.root r) := by
  rw [RootedCountableClass.ballClass_mk, RootedCountableClass.ballClass_mk,
    RootedCountableClass.mk_eq_iff, RootedCountableGraph.isIso_iff]
  exact ⟨fun ⟨e⟩ ↦
      ⟨(x.closedBallPointedIso r).symm.trans (e.trans (y.closedBallPointedIso r))⟩,
    fun ⟨e⟩ ↦
      ⟨(x.closedBallPointedIso r).trans (e.trans (y.closedBallPointedIso r).symm)⟩⟩

/-- Equivalence of the two closedness definitions for isomorphism-closed classes of locally finite
countable graphs: `𝒢` is ball-topology closed (`IsClosedBallClass 𝒢`) if and only if
`toRootedClass 𝒢` is a closed rooted class (`IsClosedRootedClass (toRootedClass 𝒢)`). -/
theorem isClosedBallClass_iff_isClosedRootedClass {𝒢 : Set CountableGraph}
    (hiso : IsIsoClosed 𝒢) (hlf : ∀ G ∈ 𝒢, G.IsLocallyFinite) :
    IsClosedBallClass 𝒢 ↔ IsClosedRootedClass (toRootedClass 𝒢) := by
  rw [isClosedRootedClass_iff_closure (toRootedClass_subset_locallyFinite hlf)]
  refine ⟨fun hcl c hc hmem ↦ ?_, fun hclose ↦ ⟨hlf, fun G hGlf hGnot ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := RootedCountableClass.exists_rep c; by_contra hnot
    obtain ⟨r, hr⟩ := hcl.forall_not_mem_of_not_mem
      ((mk_mem_toRootedClass_iff_of_isIsoClosed hiso x).not.mp hnot) x.root
    obtain ⟨_, ⟨H, hH, w, rfl⟩, hball⟩ := mem_closure_iff_forall_ballClass.mp hmem r
    exact hr ⟨H, hH, w, (ballClass_eq_iff_isPointedIso x ⟨H, w⟩ r).mp hball.symm⟩
  · obtain ⟨v⟩ := G.connected.nonempty
    obtain ⟨r, hr⟩ := not_forall.mp (mem_closure_iff_forall_ballClass.not.mp fun hmem ↦
      hGnot ((mk_mem_toRootedClass_iff_of_isIsoClosed hiso ⟨G, v⟩).mp (hclose _ hGlf hmem)))
    exact ⟨v, r, fun ⟨H, hH, w, hisoBall⟩ ↦ hr ⟨RootedCountableClass.mk ⟨H, w⟩,
      mk_mem_toRootedClass_of_mem hH w,
      ((ballClass_eq_iff_isPointedIso ⟨G, v⟩ ⟨H, w⟩ r).mpr hisoBall).symm⟩⟩

end Closedness

/-! ### Closure Characterization via Level Rays in `T(𝒢)` -/

section ClosureViaRays

/-- Pseudometric closure characterization: for an arbitrary class `𝒢` of countable rooted graphs,
`c ∈ closure 𝒢` if and only if `localDist c (pathLimit p hp) = 0` for some level ray `p` in
`ballTree 𝒢`. -/
theorem mem_closure_iff_exists_ballTreeRay_localDist
    (𝒢 : Set RootedCountableClass) (c : RootedCountableClass) :
    c ∈ closure 𝒢 ↔
      ∃ (p : ℕ → ballTreeVerts 𝒢) (hp : IsBallTreeRay p),
        localDist c (pathLimit p hp) = 0 := by
  rw [mem_closure_iff_exists_levelRay]
  exact ⟨fun ⟨p, hp, hb⟩ ↦ ⟨p, hp, localDist_eq_zero_iff.mpr fun r ↦
      (hb r).trans (pathLimit_ballClass p hp r).symm⟩,
    fun ⟨p, hp, hz⟩ ↦ ⟨p, hp, fun r ↦
      (localDist_eq_zero_iff.mp hz r).trans (pathLimit_ballClass p hp r)⟩⟩

/-- Closure characterization for locally finite classes: if `𝒢` consists of locally finite rooted
classes and `c` is locally finite, then `c ∈ closure 𝒢` if and only if `c = pathLimit p hp` for
some level ray `p` in `ballTree 𝒢`. -/
theorem mem_closure_iff_exists_ballTreeRay
    {𝒢 : Set RootedCountableClass} (h𝒢 : ∀ g ∈ 𝒢, g.IsLocallyFinite)
    {c : RootedCountableClass} (hc : c.IsLocallyFinite) :
    c ∈ closure 𝒢 ↔
      ∃ (p : ℕ → ballTreeVerts 𝒢) (hp : IsBallTreeRay p), c = pathLimit p hp :=
  mem_closure_iff_exists_pathLimit h𝒢 hc

/-- Closure characterization in the metric space `LocallyFiniteRootedClass`:
`x ∈ closure 𝒢` if and only if `x.1 = pathLimit p hp` for some level ray `p` in
`ballTree (Subtype.val '' 𝒢)`. -/
theorem mem_closure_locallyFiniteRootedClass_iff_exists_pathLimit
    (𝒢 : Set LocallyFiniteRootedClass) (x : LocallyFiniteRootedClass) :
    x ∈ closure 𝒢 ↔
      ∃ (p : ℕ → ballTreeVerts (Subtype.val '' 𝒢)) (hp : IsBallTreeRay p),
        x.1 = pathLimit p hp := by
  refine (?_ : x ∈ closure 𝒢 ↔ x.1 ∈ closure (Subtype.val '' 𝒢)).trans
    (mem_closure_iff_exists_pathLimit (𝒢 := Subtype.val '' 𝒢)
      (fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2) x.2)
  simp only [Metric.mem_closure_iff, Set.mem_image]
  exact ⟨fun h ε hε ↦ let ⟨y, hy, hxy⟩ := h ε hε; ⟨y.1, ⟨y, hy, rfl⟩, hxy⟩,
    fun h ε hε ↦ let ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := h ε hε; ⟨y, hy, hxy⟩⟩

section GluedDirLim

variable (B : ℕ → RootedCountableGraph)
  (φ : ∀ r : ℕ,
    PointedIso (B r).graph (B r).root ((B (r + 1)).ballGraph r) ((B (r + 1)).ballRoot r))

private lemma edist_map_pointedIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v : V} {w : W} (e : PointedIso G v H w) (x y : V) : H.edist (e x) (e y) = G.edist x y :=
  le_antisymm (e.toIso.toHom.edist_le x y) (by simpa using e.symm.toIso.toHom.edist_le (e x) (e y))
private lemma pe_edist_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {w : W}
    (e : PointedEmbedding G v H w) (x y : V) : H.edist (e x) (e y) ≤ G.edist x y :=
  e.toPointedCopy.toCopy.toHom.edist_le x y
private lemma glued_edist_le {𝒢 : Set RootedCountableClass} {p : ℕ → ballTreeVerts 𝒢}
    (hp : IsBallTreeRay p) (hB : ∀ r : ℕ, RootedCountableClass.mk (B r) = (p r).1.1)
    (r : ℕ) (u : (B r).verts) : (B r).graph.edist (B r).root u ≤ r := by
  have hself : RootedCountableClass.mk ((B r).closedBall r) = RootedCountableClass.mk (B r) := by
    rw [← RootedCountableClass.ballClass_mk, hB r]
    simpa [hp.1 r] using ballTreeVerts_ballClass_self (p r)
  let ψ := ((B r).closedBallPointedIso r).symm.trans (RootedCountableClass.mk_eq_iff.mp hself).some
  have h2 := edist_map_pointedIso ψ.symm (B r).root u
  rw [ψ.symm.map_root] at h2; rw [← h2]
  change ((B r).graph.closedBallGraph (B r).root r).edist
    ((B r).graph.closedBallRoot (B r).root r) (ψ.symm u) ≤ r
  rw [edist_closedBallGraph_root]; exact (ψ.symm u).2
private noncomputable def gluedStep (r : ℕ) :
    PointedEmbedding (B r).graph (B r).root (B (r + 1)).graph (B (r + 1)).root :=
  ⟨(Embedding.induce _).comp (φ r).toIso.toEmbedding, congrArg Subtype.val (φ r).map_root'⟩
private lemma gluedStep_edist (r : ℕ) (u : (B r).verts) :
    (B (r + 1)).graph.edist (B (r + 1)).root (gluedStep B φ r u) =
      (B r).graph.edist (B r).root u := by
  change (B (r + 1)).graph.edist (B (r + 1)).root (φ r u).1 = _
  rw [← edist_closedBallGraph_root (B (r + 1)).graph (B (r + 1)).root r (φ r u)]
  have h2 := edist_map_pointedIso (φ r) (B r).root u; rw [(φ r).map_root] at h2; exact h2
private lemma range_gluedStep (r : ℕ) :
    Set.range (gluedStep B φ r) = (B (r + 1)).graph.closedBallSet (B (r + 1)).root r := by
  ext w
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ (φ r u).2, fun hw ↦ ⟨(φ r).symm ⟨w, hw⟩, ?_⟩⟩
  change (φ r ((φ r).symm ⟨w, hw⟩)).1 = w; rw [(φ r).apply_symm_apply]
private noncomputable def gluedTrans (m : ℕ) :
    ∀ n : ℕ, m ≤ n → PointedEmbedding (B m).graph (B m).root (B n).graph (B n).root
  | 0, h => (Nat.eq_zero_of_le_zero h) ▸ PointedEmbedding.refl _ _
  | n + 1, h => if heq : m = n + 1 then heq ▸ PointedEmbedding.refl _ _
    else (gluedStep B φ n).comp (gluedTrans m n (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)))
private lemma gluedTrans_self (m : ℕ) :
    gluedTrans B φ m m le_rfl = PointedEmbedding.refl (B m).graph (B m).root := by
  cases m <;> simp [gluedTrans]
private lemma gluedTrans_succ {m n : ℕ} (h : m ≤ n) :
    gluedTrans B φ m (n + 1) (Nat.le_succ_of_le h) =
      (gluedStep B φ n).comp (gluedTrans B φ m n h) := by
  simp [gluedTrans, show m ≠ n + 1 by omega]
private lemma gluedTrans_comp {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (gluedTrans B φ m n hmn).comp (gluedTrans B φ k m hkm) =
      gluedTrans B φ k n (hkm.trans hmn) := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn; obtain rfl := Nat.eq_zero_of_le_zero hkm
    ext u; simp [gluedTrans_self]
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · ext u; simp [gluedTrans_self]
    · have hmn' := Nat.le_of_lt_succ hlt
      rw [gluedTrans_succ B φ hmn', gluedTrans_succ B φ (hkm.trans hmn'), ← ih hmn']; rfl
private lemma gluedTrans_push {a b : Σ r : ℕ, (B r).verts} {N₁ N : ℕ}
    (ha : a.1 ≤ N₁) (hb : b.1 ≤ N₁) (hN : N₁ ≤ N)
    (heq : gluedTrans B φ a.1 N₁ ha a.2 = gluedTrans B φ b.1 N₁ hb b.2) :
    gluedTrans B φ a.1 N (ha.trans hN) a.2 = gluedTrans B φ b.1 N (hb.trans hN) b.2 := by
  rw [← gluedTrans_comp B φ ha hN, ← gluedTrans_comp B φ hb hN]
  exact congrArg (gluedTrans B φ N₁ N hN) heq
private lemma gluedTrans_edist {m n : ℕ} (h : m ≤ n) (u : (B m).verts) :
    (B n).graph.edist (B n).root (gluedTrans B φ m n h u) = (B m).graph.edist (B m).root u := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; simp [gluedTrans_self]
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp [gluedTrans_self]
    · have hmn := Nat.le_of_lt_succ hlt
      rw [gluedTrans_succ B φ hmn, PointedEmbedding.comp_apply, gluedStep_edist, ih hmn]
private lemma range_gluedTrans {𝒢 : Set RootedCountableClass} {p : ℕ → ballTreeVerts 𝒢}
    (hp : IsBallTreeRay p) (hB : ∀ r : ℕ, RootedCountableClass.mk (B r) = (p r).1.1)
    {m n : ℕ} (h : m ≤ n) :
    Set.range (gluedTrans B φ m n h) = (B n).graph.closedBallSet (B n).root m := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h; ext w
    simp only [gluedTrans_self, PointedEmbedding.refl_apply, Set.mem_range, exists_eq,
      mem_closedBallSet, true_iff]; exact glued_edist_le B hp hB 0 w
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · ext w; simpa [gluedTrans_self] using glued_edist_le B hp hB (n + 1) w
    · have hmn := Nat.le_of_lt_succ hlt; ext w
      refine ⟨fun ⟨u, hu⟩ ↦ by
        rw [← hu, mem_closedBallSet, gluedTrans_edist B φ h u]; exact glued_edist_le B hp hB m u,
        fun hw ↦ ?_⟩
      obtain ⟨y, rfl⟩ := (range_gluedStep B φ n).symm ▸ closedBallSet_mono _ _ hmn hw
      obtain ⟨u, rfl⟩ := (ih hmn).symm ▸
        (by rwa [mem_closedBallSet, ← gluedStep_edist B φ n y] :
          y ∈ (B n).graph.closedBallSet (B n).root m)
      exact ⟨u, by rw [gluedTrans_succ B φ hmn, PointedEmbedding.comp_apply]⟩
private def gluedSetoid : Setoid (Σ r : ℕ, (B r).verts) where
  r a b := ∃ (N : ℕ) (ha : a.1 ≤ N) (hb : b.1 ≤ N),
    gluedTrans B φ a.1 N ha a.2 = gluedTrans B φ b.1 N hb b.2
  iseqv :=
    { refl := fun a ↦ ⟨a.1, le_rfl, le_rfl, rfl⟩
      symm := fun ⟨N, ha, hb, hN⟩ ↦ ⟨N, hb, ha, hN.symm⟩
      trans := fun ⟨N₁, ha₁, hb₁, hN₁⟩ ⟨N₂, hb₂, hc₂, hN₂⟩ ↦
        ⟨max N₁ N₂, ha₁.trans (le_max_left _ _), hc₂.trans (le_max_right _ _),
          (gluedTrans_push B φ ha₁ hb₁ (le_max_left N₁ N₂) hN₁).trans
            (gluedTrans_push B φ hb₂ hc₂ (le_max_right N₁ N₂) hN₂)⟩ }
private abbrev GluedVerts : Type := Quotient (gluedSetoid B φ)
private lemma gluedAdjAux_iff (a b : Σ r : ℕ, (B r).verts) {N : ℕ}
    (ha : a.1 ≤ N) (hb : b.1 ≤ N) :
    (B (max a.1 b.1)).graph.Adj (gluedTrans B φ a.1 (max a.1 b.1) (le_max_left _ _) a.2)
        (gluedTrans B φ b.1 (max a.1 b.1) (le_max_right _ _) b.2) ↔
      (B N).graph.Adj (gluedTrans B φ a.1 N ha a.2) (gluedTrans B φ b.1 N hb b.2) := by
  rw [← (gluedTrans B φ (max a.1 b.1) N (max_le ha hb)).map_adj_iff]
  change (B N).graph.Adj
      (((gluedTrans B φ _ N (max_le ha hb)).comp (gluedTrans B φ _ _ (le_max_left _ _))) a.2)
      (((gluedTrans B φ _ N (max_le ha hb)).comp
        (gluedTrans B φ _ _ (le_max_right _ _))) b.2) ↔ _
  rw [gluedTrans_comp, gluedTrans_comp]
private noncomputable def gluedGraph : SimpleGraph (GluedVerts B φ) where
  Adj := Quotient.lift₂
    (fun a b ↦ (B (max a.1 b.1)).graph.Adj
      (gluedTrans B φ a.1 (max a.1 b.1) (le_max_left _ _) a.2)
      (gluedTrans B φ b.1 (max a.1 b.1) (le_max_right _ _) b.2))
    (fun a₁ b₁ a₂ b₂ ⟨Na, ha₁, ha₂, hNa⟩ ⟨Nb, hb₁, hb₂, hNb⟩ ↦ by
      have h1 := gluedAdjAux_iff B φ a₁ b₁ (ha₁.trans (le_max_left _ _))
        (hb₁.trans (le_max_right _ _))
      have h2 := gluedAdjAux_iff B φ a₂ b₂ (ha₂.trans (le_max_left _ _))
        (hb₂.trans (le_max_right _ _))
      rw [gluedTrans_push B φ ha₁ ha₂ (le_max_left Na Nb) hNa,
        gluedTrans_push B φ hb₁ hb₂ (le_max_right Na Nb) hNb] at h1
      exact propext (h1.trans h2.symm))
  symm := ⟨fun x y h ↦ by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x; obtain ⟨b, rfl⟩ := Quotient.exists_rep y
    exact (gluedAdjAux_iff B φ b a (le_max_right _ _) (le_max_left _ _)).mpr
      ((gluedAdjAux_iff B φ a b (le_max_left _ _) (le_max_right _ _)).mp h).symm⟩
  loopless := ⟨fun x h ↦ by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x; exact (B _).graph.loopless.irrefl _ h⟩
private noncomputable def gluedRoot : GluedVerts B φ :=
  Quotient.mk (gluedSetoid B φ) ⟨0, (B 0).root⟩
private noncomputable def gluedIncl (r : ℕ) :
    PointedEmbedding (B r).graph (B r).root (gluedGraph B φ) (gluedRoot B φ) where
  toEmbedding :=
    { toFun := fun u ↦ Quotient.mk (gluedSetoid B φ) ⟨r, u⟩
      inj' := fun _ _ h ↦ by
        obtain ⟨N, hrN, _, hN⟩ := Quotient.exact h; exact (gluedTrans B φ r N hrN).injective hN
      map_rel_iff' := fun {u v} ↦ by
        change (B (max r r)).graph.Adj _ _ ↔ _
        rw [gluedAdjAux_iff B φ ⟨r, u⟩ ⟨r, v⟩ le_rfl le_rfl]; simp [gluedTrans_self] }
  map_root' := Quotient.sound ⟨r, le_rfl, Nat.zero_le r, by simp [gluedTrans_self]⟩
private lemma gluedIncl_comp_gluedTrans {m n : ℕ} (h : m ≤ n) (u : (B m).verts) :
    gluedIncl B φ n (gluedTrans B φ m n h u) = gluedIncl B φ m u :=
  Quotient.sound ⟨n, le_rfl, h, by simp [gluedTrans_self]⟩
private lemma gluedIncl_edist_le (r : ℕ) (u : (B r).verts) :
    (gluedGraph B φ).edist (gluedRoot B φ) (gluedIncl B φ r u) ≤
      (B r).graph.edist (B r).root u := by
  simpa [(gluedIncl B φ r).map_root] using pe_edist_le (gluedIncl B φ r) (B r).root u
private lemma gluedGraph_connected {𝒢 : Set RootedCountableClass}
    {p : ℕ → ballTreeVerts 𝒢} (hp : IsBallTreeRay p)
    (hB : ∀ r : ℕ, RootedCountableClass.mk (B r) = (p r).1.1) :
    (gluedGraph B φ).Connected :=
  have hreach : ∀ x : GluedVerts B φ,
      (gluedGraph B φ).Reachable (gluedRoot B φ) x := fun x ↦ by
    obtain ⟨⟨r, u⟩, rfl⟩ := Quotient.exists_rep x
    exact reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top r)
      ((gluedIncl_edist_le B φ r u).trans (glued_edist_le B hp hB r u)))
  { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨gluedRoot B φ⟩ }
private lemma glued_walk_edist_bound {a b : GluedVerts B φ} (w : (gluedGraph B φ).Walk a b) :
    ∃ (N : ℕ) (a' b' : (B N).verts), gluedIncl B φ N a' = a ∧
      gluedIncl B φ N b' = b ∧ (B N).graph.edist a' b' ≤ w.length := by
  induction w with
  | @nil a =>
    obtain ⟨⟨k, u⟩, rfl⟩ := Quotient.exists_rep a; exact ⟨k, u, u, rfl, rfl, by simp⟩
  | @cons a b c hadj q ih =>
    obtain ⟨N₁, b₁, c₁, hb₁, hc₁, hq⟩ := ih
    obtain ⟨⟨k, a₀⟩, rfl⟩ := Quotient.exists_rep a
    let N := max k N₁; let a' := gluedTrans B φ k N (le_max_left _ _) a₀
    let b' := gluedTrans B φ N₁ N (le_max_right _ _) b₁
    let c' := gluedTrans B φ N₁ N (le_max_right _ _) c₁
    have ha' := gluedIncl_comp_gluedTrans B φ (le_max_left k N₁) a₀
    have hb' := (gluedIncl_comp_gluedTrans B φ (le_max_right k N₁) b₁).trans hb₁
    have hc' := (gluedIncl_comp_gluedTrans B φ (le_max_right k N₁) c₁).trans hc₁
    have hadjN : (B N).graph.Adj a' b' := by
      rw [← (gluedIncl B φ N).map_adj_iff, ha', hb']; exact hadj
    refine ⟨N, a', c', ha', hc', (B N).graph.edist_triangle.trans <| (add_le_add
      (edist_eq_one_iff_adj.mpr hadjN).le
      ((pe_edist_le (gluedTrans B φ N₁ N (le_max_right _ _)) b₁ c₁).trans hq)).trans ?_⟩
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
private lemma gluedGraph_edist_root {𝒢 : Set RootedCountableClass}
    {p : ℕ → ballTreeVerts 𝒢} (hp : IsBallTreeRay p)
    (hB : ∀ r : ℕ, RootedCountableClass.mk (B r) = (p r).1.1) (r : ℕ) (u : (B r).verts) :
    (gluedGraph B φ).edist (gluedRoot B φ) (gluedIncl B φ r u) =
      (B r).graph.edist (B r).root u := by
  refine le_antisymm (gluedIncl_edist_le B φ r u) ?_
  have hne : (gluedGraph B φ).edist (gluedRoot B φ) (gluedIncl B φ r u) ≠ ⊤ := by
    rw [← ((gluedGraph_connected B φ hp hB) (gluedRoot B φ) _).coe_dist_eq_edist]
    exact ENat.natCast_ne_top _
  obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top hne
  obtain ⟨N, a', b', ha', hb', hbound⟩ := glued_walk_edist_bound B φ w
  have ha_eq : a' = (B N).root :=
    (gluedIncl B φ N).injective (ha'.trans (gluedIncl B φ N).map_root.symm)
  let M := max r N
  have hb_eq : gluedTrans B φ N M (le_max_right _ _) b' =
      gluedTrans B φ r M (le_max_left _ _) u :=
    (gluedIncl B φ M).injective (by rw [gluedIncl_comp_gluedTrans, gluedIncl_comp_gluedTrans, hb'])
  have hpe := (pe_edist_le (gluedTrans B φ N M (le_max_right _ _)) a' b').trans hbound
  rw [ha_eq, (gluedTrans B φ N M (le_max_right _ _)).map_root, hb_eq,
    gluedTrans_edist B φ (le_max_left r N) u, hw] at hpe
  exact hpe
private lemma range_gluedIncl {𝒢 : Set RootedCountableClass} {p : ℕ → ballTreeVerts 𝒢}
    (hp : IsBallTreeRay p) (hB : ∀ r : ℕ, RootedCountableClass.mk (B r) = (p r).1.1) (r : ℕ) :
    Set.range (gluedIncl B φ r) = (gluedGraph B φ).closedBallSet (gluedRoot B φ) r := by
  ext z; refine ⟨fun ⟨u, hu⟩ ↦ by
    rw [← hu, mem_closedBallSet, gluedGraph_edist_root B φ hp hB r u]
    exact glued_edist_le B hp hB r u, fun hz ↦ ?_⟩
  obtain ⟨⟨k, v⟩, rfl⟩ := Quotient.exists_rep z
  let v' := gluedTrans B φ k (max r k) (le_max_right _ _) v
  have hv' := gluedIncl_comp_gluedTrans B φ (le_max_right r k) v
  obtain ⟨u, hu⟩ := (range_gluedTrans B φ hp hB (le_max_left r k)).symm ▸ (by
    rw [mem_closedBallSet, ← gluedGraph_edist_root B φ hp hB (max r k) v', hv']; exact hz :
    v' ∈ (B (max r k)).graph.closedBallSet (B (max r k)).root r)
  exact ⟨u, by rw [← gluedIncl_comp_gluedTrans B φ (le_max_left r k) u, hu, hv']; rfl⟩
private noncomputable def gluedClosedBallIso {𝒢 : Set RootedCountableClass}
    {p : ℕ → ballTreeVerts 𝒢} (hp : IsBallTreeRay p)
    (hB : ∀ r : ℕ, RootedCountableClass.mk (B r) = (p r).1.1) (r : ℕ) :
    PointedIso (B r).graph (B r).root
      ((gluedGraph B φ).closedBallGraph (gluedRoot B φ) r)
      ((gluedGraph B φ).closedBallRoot (gluedRoot B φ) r) :=
  let f : (B r).verts → (gluedGraph B φ).closedBallSet (gluedRoot B φ) r :=
    fun u ↦ ⟨gluedIncl B φ r u, (range_gluedIncl B φ hp hB r) ▸ ⟨u, rfl⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h ↦ (gluedIncl B φ r).injective (congrArg Subtype.val h), fun y ↦ by
      have hy : y.1 ∈ Set.range (gluedIncl B φ r) := (range_gluedIncl B φ hp hB r).symm ▸ y.2
      obtain ⟨u, hu⟩ := hy; exact ⟨u, Subtype.ext hu⟩⟩
  ⟨{ toEquiv := Equiv.ofBijective f hbij
     map_rel_iff' := fun {_ _} ↦ (gluedIncl B φ r).map_adj_iff },
   Subtype.ext (gluedIncl B φ r).map_root⟩

end GluedDirLim

/-- The direct-limit rooted countable graph obtained by gluing chosen representatives `B r` of a
level ray `p` along arbitrary pointed isomorphisms `φ r`. -/
noncomputable def gluedRayLimitGraph {𝒢 : Set RootedCountableClass}
    (p : ℕ → ballTreeVerts 𝒢) (hp : IsBallTreeRay p)
    (B : ℕ → RootedCountableGraph) (hB : ∀ r : ℕ, RootedCountableClass.mk (B r) = (p r).1.1)
    (φ : ∀ r : ℕ,
      PointedIso (B r).graph (B r).root ((B (r + 1)).ballGraph r) ((B (r + 1)).ballRoot r)) :
    RootedCountableGraph :=
  have _ : Countable (GluedVerts B φ) := Quotient.countable
  RootedCountableGraph.ofCountable
    (gluedGraph B φ) (gluedGraph_connected B φ hp hB) (gluedRoot B φ)

/-- The rooted isomorphism class of the direct-limit graph `gluedRayLimitGraph`. -/
@[expose] noncomputable def gluedRayLimit {𝒢 : Set RootedCountableClass}
    (p : ℕ → ballTreeVerts 𝒢) (hp : IsBallTreeRay p)
    (B : ℕ → RootedCountableGraph) (hB : ∀ r : ℕ, RootedCountableClass.mk (B r) = (p r).1.1)
    (φ : ∀ r : ℕ,
      PointedIso (B r).graph (B r).root ((B (r + 1)).ballGraph r) ((B (r + 1)).ballRoot r)) :
    RootedCountableClass := RootedCountableClass.mk (gluedRayLimitGraph p hp B hB φ)

theorem gluedRayLimit_def {𝒢 : Set RootedCountableClass}
    (p : ℕ → ballTreeVerts 𝒢) (hp : IsBallTreeRay p)
    (B : ℕ → RootedCountableGraph) (hB : ∀ r : ℕ, RootedCountableClass.mk (B r) = (p r).1.1)
    (φ : ∀ r : ℕ,
      PointedIso (B r).graph (B r).root ((B (r + 1)).ballGraph r) ((B (r + 1)).ballRoot r)) :
    gluedRayLimit p hp B hB φ = RootedCountableClass.mk (gluedRayLimitGraph p hp B hB φ) := rfl

/-- The closed `r`-ball class of `gluedRayLimit p hp B hB φ` equals `(p r).1.1`. -/
theorem gluedRayLimit_ballClass {𝒢 : Set RootedCountableClass}
    (p : ℕ → ballTreeVerts 𝒢) (hp : IsBallTreeRay p)
    (B : ℕ → RootedCountableGraph) (hB : ∀ r : ℕ, RootedCountableClass.mk (B r) = (p r).1.1)
    (φ : ∀ r : ℕ,
      PointedIso (B r).graph (B r).root ((B (r + 1)).ballGraph r) ((B (r + 1)).ballRoot r))
    (r : ℕ) : (gluedRayLimit p hp B hB φ).ballClass r = (p r).1.1 := by
  rw [gluedRayLimit_def, RootedCountableClass.ballClass_mk, ← hB r,
    RootedCountableClass.mk_eq_iff]
  have _ : Countable (GluedVerts B φ) := Quotient.countable
  let e0 := RootedCountableGraph.ofCountablePointedIso (gluedGraph B φ)
    (gluedGraph_connected B φ hp hB) (gluedRoot B φ)
  exact ⟨((gluedRayLimitGraph p hp B hB φ).closedBallPointedIso r).trans
    ((e0.symm.restrictClosedBall r).trans (gluedClosedBallIso B φ hp hB r).symm)⟩

/-- Unconditional closure characterization for arbitrary classes of countable rooted graphs
(without local finiteness): `c ∈ closure 𝒢` iff `c` equals `gluedRayLimit p hp B hB φ`
for some level ray `p` in `ballTree 𝒢`, representatives `B r`, and gluing isomorphisms `φ r`. -/
theorem mem_closure_iff_exists_gluedRayLimit (𝒢 : Set RootedCountableClass)
    (c : RootedCountableClass) :
    c ∈ closure 𝒢 ↔
      ∃ (p : ℕ → ballTreeVerts 𝒢) (hp : IsBallTreeRay p) (B : ℕ → RootedCountableGraph)
        (hB : ∀ r : ℕ, RootedCountableClass.mk (B r) = (p r).1.1)
        (φ : ∀ r : ℕ, PointedIso (B r).graph (B r).root
          ((B (r + 1)).ballGraph r) ((B (r + 1)).ballRoot r)),
        c = gluedRayLimit p hp B hB φ := by
  refine ⟨fun hc ↦ ?_, fun ⟨p, hp, B, hB, φ, hEq⟩ ↦
    mem_closure_iff_exists_levelRay.mpr
      ⟨p, hp, fun r ↦ hEq ▸ gluedRayLimit_ballClass p hp B hB φ r⟩⟩
  obtain ⟨x, rfl⟩ := RootedCountableClass.exists_rep c
  let p : ℕ → ballTreeVerts 𝒢 := fun r ↦
    ⟨((RootedCountableClass.mk x).ballClass r, r), mem_closure_iff_forall_ballClass.mp hc r⟩
  have hp : IsBallTreeRay p := ⟨fun _ ↦ rfl, fun r ↦ ballTree_adj.mpr
    (Or.inl ⟨rfl, ballClass_ballClass (RootedCountableClass.mk x) (Nat.le_succ r)⟩)⟩
  let B : ℕ → RootedCountableGraph := fun r ↦ x.closedBall r
  let φ : ∀ r : ℕ,
      PointedIso (B r).graph (B r).root ((B (r + 1)).ballGraph r) ((B (r + 1)).ballRoot r) :=
    fun r ↦ ((x.closedBallPointedIso r).trans
      (nestedClosedBallPointedIso x.graph x.root (Nat.le_succ r)).symm).trans
      ((x.closedBallPointedIso (r + 1)).symm.restrictClosedBall r)
  let g : ∀ r : ℕ, (B r).verts → x.verts := fun r u ↦ (x.closedBallPointedIso r u).1
  have hg_step : ∀ r (u : (B r).verts), g (r + 1) (gluedStep B φ r u) = g r u := fun r u ↦ by
    change ((x.closedBallPointedIso (r + 1))
      (((x.closedBallPointedIso (r + 1)).symm.restrictClosedBall r
        ((nestedClosedBallPointedIso x.graph x.root (Nat.le_succ r)).symm
          (x.closedBallPointedIso r u))).1)).1 = (x.closedBallPointedIso r u).1
    erw [PointedIso.restrictClosedBall_apply_val, (x.closedBallPointedIso (r + 1)).apply_symm_apply]
    rfl
  have hg_trans : ∀ {m n : ℕ} (h : m ≤ n) (u : (B m).verts),
      g n (gluedTrans B φ m n h u) = g m u := fun {m n} h u ↦ by
    induction n with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero h; simp [gluedTrans_self]
    | succ n ih =>
      rcases eq_or_lt_of_le h with rfl | hlt
      · simp [gluedTrans_self]
      · rw [gluedTrans_succ B φ (Nat.le_of_lt_succ hlt), PointedEmbedding.comp_apply,
          hg_step, ih _]
  let G : GluedVerts B φ → x.verts := Quotient.lift (fun a ↦ g a.1 a.2)
    fun a b ⟨N, ha, hb, hN⟩ ↦
      (hg_trans ha a.2).symm.trans ((congrArg (g N) hN).trans (hg_trans hb b.2))
  have hG_rep : ∀ y₁ y₂ : GluedVerts B φ, ∃ N a' b',
      gluedIncl B φ N a' = y₁ ∧ gluedIncl B φ N b' = y₂ := fun y₁ y₂ ↦ by
    obtain ⟨⟨k₁, u₁⟩, rfl⟩ := Quotient.exists_rep y₁
    obtain ⟨⟨k₂, u₂⟩, rfl⟩ := Quotient.exists_rep y₂
    exact ⟨max k₁ k₂, gluedTrans B φ k₁ _ (le_max_left _ _) u₁,
      gluedTrans B φ k₂ _ (le_max_right _ _) u₂,
      gluedIncl_comp_gluedTrans B φ _ u₁, gluedIncl_comp_gluedTrans B φ _ u₂⟩
  have hG_bij : Function.Bijective G :=
    ⟨fun y₁ y₂ heq ↦ by
      obtain ⟨N, a', b', rfl, rfl⟩ := hG_rep y₁ y₂; change g N a' = g N b' at heq
      exact congrArg (gluedIncl B φ N)
        ((x.closedBallPointedIso N).toIso.injective (Subtype.ext heq)),
     fun v ↦ let r := x.graph.dist x.root v
      ⟨gluedIncl B φ r ((x.closedBallPointedIso r).symm ⟨v,
        by rw [mem_closedBallSet, (x.connected x.root v).coe_dist_eq_edist]⟩),
        by change g r _ = v; simp [g]⟩⟩
  have hG_iso : PointedIso (gluedGraph B φ) (gluedRoot B φ) x.graph x.root :=
    ⟨{ toEquiv := Equiv.ofBijective G hG_bij, map_rel_iff' := fun {y₁ y₂} ↦ by
         obtain ⟨N, a', b', rfl, rfl⟩ := hG_rep y₁ y₂
         change x.graph.Adj (g N a') (g N b') ↔ (gluedGraph B φ).Adj _ _
         rw [(gluedIncl B φ N).map_adj_iff]; exact ((x.closedBallPointedIso N).map_adj_iff).symm },
     by change (x.closedBallPointedIso 0 (x.closedBall 0).root).1 = x.root; simp⟩
  have _ : Countable (GluedVerts B φ) := Quotient.countable
  exact ⟨p, hp, B, fun _ ↦ rfl, φ, RootedCountableClass.mk_eq_iff.mpr
    ⟨hG_iso.symm.trans (RootedCountableGraph.ofCountablePointedIso (gluedGraph B φ)
      (gluedGraph_connected B φ hp fun _ ↦ rfl) (gluedRoot B φ))⟩⟩

/-- Bouquet of finite paths of all lengths `1, 2, …` attached at a common root `none`. -/
def bouquetGraph : SimpleGraph (Option (Σ k : ℕ, Fin (k + 1))) where
  Adj a b := match a, b with
    | none, some ⟨_, i⟩ => i.1 = 0
    | some ⟨_, i⟩, none => i.1 = 0
    | some ⟨k₁, i⟩, some ⟨k₂, j⟩ => k₁ = k₂ ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    | none, none => False
  symm := ⟨by
    rintro (⟨⟩ | ⟨k₁, i⟩) (⟨⟩ | ⟨k₂, j⟩) h
    exacts [h, h, h, ⟨h.1.symm, h.2.symm⟩]⟩
  loopless := ⟨by rintro (⟨⟩ | ⟨k, i⟩) h; exacts [h, by dsimp at h; omega]⟩

/-- Bouquet of all finite paths attached at `none` together with an infinite ray `ℕ`. -/
def bouquetRayGraph : SimpleGraph (Option ((Σ k : ℕ, Fin (k + 1)) ⊕ ℕ)) where
  Adj a b := match a, b with
    | none, some (.inl ⟨_, i⟩) => i.1 = 0
    | some (.inl ⟨_, i⟩), none => i.1 = 0
    | none, some (.inr n) => n = 0
    | some (.inr n), none => n = 0
    | some (.inl ⟨k₁, i⟩), some (.inl ⟨k₂, j⟩) =>
      k₁ = k₂ ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    | some (.inr m), some (.inr n) => m + 1 = n ∨ n + 1 = m
    | _, _ => False
  symm := ⟨by
    rintro (⟨⟩ | ⟨⟨k₁, i⟩ | m⟩) (⟨⟩ | ⟨⟨k₂, j⟩ | n⟩) h
    exacts [h, h, h, h, ⟨h.1.symm, h.2.symm⟩, h, h, h, h.symm]⟩
  loopless := ⟨by
    rintro (⟨⟩ | ⟨⟨k, i⟩ | m⟩) h
    exacts [h, by dsimp at h; omega, by dsimp at h; omega]⟩

private def bDepth : Option (Σ k : ℕ, Fin (k + 1)) → ℕ
  | none => 0 | some ⟨_, i⟩ => i.1 + 1
private def brDepth : Option ((Σ k : ℕ, Fin (k + 1)) ⊕ ℕ) → ℕ
  | none => 0 | some (.inl ⟨_, i⟩) => i.1 + 1 | some (.inr n) => n + 1
private lemma depth_le_of_closedBall {V : Type*} {G : SimpleGraph V} {r : V} (d : V → ℕ)
    (hr : d r = 0) (hstep : ∀ u v, G.Adj u v → d v ≤ d u + 1) {r₀ : ℕ} {u : V}
    (hu : u ∈ G.closedBallSet r r₀) : d u ≤ r₀ := by
  obtain ⟨w, hw⟩ :=
    exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top r₀) hu)
  have hd : ∀ {a b : V} (q : G.Walk a b), d b ≤ d a + q.length := fun q ↦ by
    induction q with | nil => simp | @cons x y _ hxy _ ih => have := hstep x y hxy; simp; omega
  have hlen : w.length ≤ r₀ := Nat.cast_le.mp (hw.trans_le hu)
  have := hd w; omega
private lemma edist_chain_le {V : Type*} (G : SimpleGraph V) (r : V) (P : ℕ → Prop)
    (f : ∀ m, P m → V) (hp : ∀ m, P (m + 1) → P m) (h0 : ∀ h : P 0, G.Adj r (f 0 h))
    (hs : ∀ m h, G.Adj (f m (hp m h)) (f (m + 1) h)) : ∀ m h, G.edist r (f m h) ≤ m + 1
  | 0, h => (edist_eq_one_iff_adj.mpr (h0 h)).le
  | m + 1, h => (G.edist_triangle.trans (add_le_add (edist_chain_le G r P f hp h0 hs m (hp m h))
      (edist_eq_one_iff_adj.mpr (hs m h)).le)).trans (by push_cast; rfl)
private lemma bouquet_edist_le (u : Option (Σ k : ℕ, Fin (k + 1))) :
    bouquetGraph.edist none u ≤ bDepth u := by
  rcases u with _ | ⟨k, ⟨n, hn⟩⟩
  · simp
  · exact edist_chain_le bouquetGraph none (· < k + 1) (fun m hm ↦ some ⟨k, ⟨m, hm⟩⟩)
      (fun _ h ↦ by omega) (fun _ ↦ rfl) (fun _ _ ↦ ⟨rfl, Or.inl rfl⟩) n hn
private lemma bouquetRay_edist_le (u : Option ((Σ k : ℕ, Fin (k + 1)) ⊕ ℕ)) :
    bouquetRayGraph.edist none u ≤ brDepth u := by
  rcases u with _ | ⟨⟨k, ⟨n, hn⟩⟩ | n⟩
  · simp
  · exact edist_chain_le bouquetRayGraph none (· < k + 1)
      (fun m hm ↦ some (.inl ⟨k, ⟨m, hm⟩⟩))
      (fun _ h ↦ by omega) (fun _ ↦ rfl) (fun _ _ ↦ ⟨rfl, Or.inl rfl⟩) n hn
  · exact edist_chain_le bouquetRayGraph none (fun _ ↦ True) (fun m _ ↦ some (.inr m))
      (fun _ _ ↦ trivial) (fun _ ↦ rfl) (fun _ _ ↦ Or.inl rfl) n trivial
private lemma bouquetGraph_connected : bouquetGraph.Connected :=
  have h0 : ∀ u, bouquetGraph.Reachable none u := fun u ↦ reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top (bDepth u)) (bouquet_edist_le u))
  { preconnected := fun u v ↦ (h0 u).symm.trans (h0 v), nonempty := ⟨none⟩ }
private lemma bouquetRayGraph_connected : bouquetRayGraph.Connected :=
  have h0 : ∀ u, bouquetRayGraph.Reachable none u := fun u ↦ reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top (brDepth u)) (bouquetRay_edist_le u))
  { preconnected := fun u v ↦ (h0 u).symm.trans (h0 v), nonempty := ⟨none⟩ }
private lemma mem_bouquet_closedBallSet_iff (r : ℕ) (u : Option (Σ k : ℕ, Fin (k + 1))) :
    u ∈ bouquetGraph.closedBallSet none r ↔ bDepth u ≤ r :=
  ⟨depth_le_of_closedBall bDepth rfl fun x y h ↦ by
    rcases x with _ | ⟨k₁, i⟩ <;> rcases y with _ | ⟨k₂, j⟩ <;>
      dsimp [bDepth] <;> simp only [bouquetGraph] at h <;> omega,
   fun hle ↦ (bouquet_edist_le u).trans (by exact_mod_cast hle)⟩
private lemma mem_bouquetRay_closedBallSet_iff (r : ℕ)
    (u : Option ((Σ k : ℕ, Fin (k + 1)) ⊕ ℕ)) :
    u ∈ bouquetRayGraph.closedBallSet none r ↔ brDepth u ≤ r :=
  ⟨depth_le_of_closedBall brDepth rfl fun x y h ↦ by
    rcases x with _ | ⟨⟨k₁, i⟩ | m⟩ <;> rcases y with _ | ⟨⟨k₂, j⟩ | n⟩ <;>
      dsimp [brDepth] <;> simp only [bouquetRayGraph] at h <;> omega,
   fun hle ↦ (bouquetRay_edist_le u).trans (by exact_mod_cast hle)⟩
private def toBouquetRayVert (r : ℕ) :
    Option (Σ k : ℕ, Fin (k + 1)) → Option ((Σ k : ℕ, Fin (k + 1)) ⊕ ℕ)
  | none => none
  | some ⟨k, i⟩ =>
    if k < r - 1 then some (.inl ⟨k, i⟩)
    else if k = r - 1 then some (.inr i.1)
    else some (.inl ⟨k - 1, ⟨min i.1 (k - 1), Nat.lt_succ_of_le (min_le_right _ _)⟩⟩)
private def toBouquetVert (r : ℕ) :
    Option ((Σ k : ℕ, Fin (k + 1)) ⊕ ℕ) → Option (Σ k : ℕ, Fin (k + 1))
  | none => none
  | some (.inr n) => some ⟨r - 1, ⟨min n (r - 1), Nat.lt_succ_of_le (min_le_right _ _)⟩⟩
  | some (.inl ⟨k, i⟩) =>
    if k < r - 1 then some ⟨k, i⟩ else some ⟨k + 1, ⟨i.1, Nat.lt_succ_of_lt i.2⟩⟩
private lemma brDepth_toBouquetRayVert {r : ℕ} {u} (hu : bDepth u ≤ r) :
    brDepth (toBouquetRayVert r u) ≤ r := by
  rcases u with _ | ⟨k, i⟩
  · exact Nat.zero_le _
  · dsimp [toBouquetRayVert, bDepth] at *; split_ifs <;> dsimp [brDepth] <;> omega
private lemma bDepth_toBouquetVert {r : ℕ} {v} (hv : brDepth v ≤ r) :
    bDepth (toBouquetVert r v) ≤ r := by
  rcases v with _ | ⟨⟨k, i⟩ | n⟩
  · exact Nat.zero_le _
  · dsimp [toBouquetVert, brDepth] at *; split_ifs <;> dsimp [bDepth] <;> omega
  · dsimp [toBouquetVert, brDepth, bDepth] at *; omega
private lemma toBouquetVert_toBouquetRayVert {r : ℕ} {u} (hu : bDepth u ≤ r) :
    toBouquetVert r (toBouquetRayVert r u) = u := by
  rcases u with _ | ⟨k, i⟩
  · rfl
  · dsimp [bDepth] at hu; dsimp [toBouquetRayVert]
    split_ifs with h1 h2 <;> dsimp [toBouquetVert]
    · simp [h1]
    · subst h2; exact congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext (by simp; omega))))
    · have hk : k - 1 + 1 = k := by omega
      simp only [show ¬ k - 1 < r - 1 by omega, ↓reduceIte]
      exact congrArg some (Sigma.ext hk ((Fin.heq_ext_iff (congrArg (· + 1) hk)).mpr
        (by simp; omega)))
private lemma toBouquetRayVert_toBouquetVert {r : ℕ} {v} (hv : brDepth v ≤ r) :
    toBouquetRayVert r (toBouquetVert r v) = v := by
  rcases v with _ | ⟨⟨k, i⟩ | n⟩
  · rfl
  · dsimp [brDepth] at hv; dsimp [toBouquetVert]; split_ifs with h1 <;> dsimp [toBouquetRayVert]
    · simp [h1]
    · simp only [show ¬ k + 1 < r - 1 by omega, ↓reduceIte, show k + 1 ≠ r - 1 by omega]
      congr 2; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp; omega)))
  · dsimp [brDepth] at hv; dsimp [toBouquetVert]
    simp [toBouquetRayVert, show min n (r - 1) = n by omega]
private lemma bouquetBallIso_adj_to {r : ℕ} {a b} (ha : bDepth a ≤ r) (hb : bDepth b ≤ r)
    (hab : bouquetGraph.Adj a b) :
    bouquetRayGraph.Adj (toBouquetRayVert r a) (toBouquetRayVert r b) := by
  rcases a with _ | ⟨k₁, i⟩ <;> rcases b with _ | ⟨k₂, j⟩
  · exact hab
  · obtain rfl : j = 0 := Fin.ext hab
    dsimp [toBouquetRayVert]; split_ifs <;> simp [bouquetRayGraph]
  · obtain rfl : i = 0 := Fin.ext hab
    dsimp [toBouquetRayVert]; split_ifs <;> simp [bouquetRayGraph]
  · rcases hab with ⟨rfl, hij⟩; dsimp [bDepth] at ha hb; dsimp [toBouquetRayVert]
    split_ifs with h1 h2
    · exact ⟨rfl, hij⟩
    · exact hij
    · refine ⟨rfl, ?_⟩
      change min i.1 (k₁ - 1) + 1 = min j.1 (k₁ - 1) ∨
        min j.1 (k₁ - 1) + 1 = min i.1 (k₁ - 1); omega
private lemma bouquetBallIso_adj_inv {r : ℕ} {c d} (hc : brDepth c ≤ r) (hd : brDepth d ≤ r)
    (hcd : bouquetRayGraph.Adj c d) :
    bouquetGraph.Adj (toBouquetVert r c) (toBouquetVert r d) := by
  rcases c with _ | ⟨⟨k₁, i⟩ | m⟩ <;> rcases d with _ | ⟨⟨k₂, j⟩ | n⟩
  · exact hcd
  · dsimp [brDepth] at hd; dsimp [toBouquetVert]; split_ifs <;> exact hcd
  · change n = 0 at hcd; simp [toBouquetVert, bouquetGraph, hcd]
  · dsimp [brDepth] at hc; dsimp [toBouquetVert]; split_ifs <;> exact hcd
  · rcases hcd with ⟨rfl, hij⟩; dsimp [toBouquetVert]; split_ifs <;> exact ⟨rfl, hij⟩
  · exact False.elim hcd
  · change m = 0 at hcd; simp [toBouquetVert, bouquetGraph, hcd]
  · exact False.elim hcd
  · dsimp [brDepth] at hc hd; dsimp [toBouquetVert]
    simpa [bouquetGraph, bouquetRayGraph, show min m (r - 1) = m by omega,
      show min n (r - 1) = n by omega] using hcd
private def bouquetBallIso (r : ℕ) :
    PointedIso (bouquetGraph.closedBallGraph none r) (bouquetGraph.closedBallRoot none r)
      (bouquetRayGraph.closedBallGraph none r) (bouquetRayGraph.closedBallRoot none r) :=
  let toF u := ⟨toBouquetRayVert r u.1, (mem_bouquetRay_closedBallSet_iff r _).mpr
    (brDepth_toBouquetRayVert ((mem_bouquet_closedBallSet_iff r _).mp u.2))⟩
  let invF v := ⟨toBouquetVert r v.1, (mem_bouquet_closedBallSet_iff r _).mpr
    (bDepth_toBouquetVert ((mem_bouquetRay_closedBallSet_iff r _).mp v.2))⟩
  have hli : Function.LeftInverse invF toF := fun u ↦ Subtype.ext
    (toBouquetVert_toBouquetRayVert ((mem_bouquet_closedBallSet_iff r _).mp u.2))
  ⟨{ toEquiv := ⟨toF, invF, hli, fun v ↦ Subtype.ext
       (toBouquetRayVert_toBouquetVert ((mem_bouquetRay_closedBallSet_iff r _).mp v.2))⟩
     map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ by
         have h' := bouquetBallIso_adj_inv
           (brDepth_toBouquetRayVert ((mem_bouquet_closedBallSet_iff r _).mp a.2))
           (brDepth_toBouquetRayVert ((mem_bouquet_closedBallSet_iff r _).mp b.2)) h
         change bouquetGraph.Adj (invF (toF a)).1 (invF (toF b)).1 at h'
         rwa [hli a, hli b] at h',
       fun h ↦ by
         change bouquetRayGraph.Adj (toF a).1 (toF b).1
         exact bouquetBallIso_adj_to ((mem_bouquet_closedBallSet_iff r _).mp a.2)
           ((mem_bouquet_closedBallSet_iff r _).mp b.2) h⟩ },
   Subtype.ext rfl⟩
private lemma not_isPointedIso_bouquet_bouquetRay :
    ¬ IsPointedIso bouquetGraph none bouquetRayGraph none := by
  rintro ⟨e⟩
  have hne : ∀ n : ℕ, e.symm (some (.inr n)) ≠ none :=
    fun n h ↦ by cases e.symm.toIso.injective (h.trans e.symm.map_root.symm)
  obtain ⟨k, i₀, hk0⟩ :
      ∃ k : ℕ, ∃ i : Fin (k + 1), e.symm (some (.inr 0)) = some ⟨k, i⟩ :=
    match h : e.symm (some (.inr 0)) with
    | none => absurd h (hne 0)
    | some p => ⟨p.1, p.2, rfl⟩
  have hbr : ∀ n : ℕ, ∃ i : Fin (k + 1), e.symm (some (.inr n)) = some ⟨k, i⟩ := by
    intro n; induction n with
    | zero => exact ⟨i₀, hk0⟩
    | succ n ih =>
      obtain ⟨i, hi⟩ := ih
      have hadj : bouquetGraph.Adj (e.symm (some (.inr n))) (e.symm (some (.inr (n + 1)))) :=
        e.symm.map_adj_iff.mpr (Or.inl rfl)
      rw [hi] at hadj
      cases hnext : e.symm (some (.inr (n + 1))) with
      | none => exact absurd hnext (hne (n + 1))
      | some p => rw [hnext] at hadj; obtain rfl : k = p.1 := hadj.1; exact ⟨p.2, rfl⟩
  exact absurd (Finite.of_injective (fun n ↦ (hbr n).choose) fun m n hmn ↦ by
    have heq : e.symm (some (.inr m)) = e.symm (some (.inr n)) := by
      dsimp only at hmn; rw [(hbr m).choose_spec, (hbr n).choose_spec, hmn]
    have := e.symm.toIso.injective heq; injection this with h; exact Sum.inr.inj h)
    Infinite.not_finite

/-- Counterexample without local finiteness: there exist distinct rooted countable classes `c₁`
and `c₂` having identical closed `r`-balls for all `r : ℕ` (so `localDist c₁ c₂ = 0`). -/
theorem exists_ne_localDist_eq_zero :
    ∃ c₁ c₂ : RootedCountableClass, c₁ ≠ c₂ ∧ localDist c₁ c₂ = 0 := by
  let x₁ := RootedCountableGraph.ofCountable bouquetGraph bouquetGraph_connected none
  let x₂ := RootedCountableGraph.ofCountable bouquetRayGraph bouquetRayGraph_connected none
  let e₁ := RootedCountableGraph.ofCountablePointedIso bouquetGraph bouquetGraph_connected none
  let e₂ :=
    RootedCountableGraph.ofCountablePointedIso bouquetRayGraph bouquetRayGraph_connected none
  refine ⟨RootedCountableClass.mk x₁, RootedCountableClass.mk x₂,
    fun h ↦ not_isPointedIso_bouquet_bouquetRay
      ⟨(e₁.trans (RootedCountableClass.mk_eq_iff.mp h).some).trans e₂.symm⟩,
    localDist_eq_zero_iff.mpr fun r ↦ ?_⟩
  rw [RootedCountableClass.ballClass_mk, RootedCountableClass.ballClass_mk,
    RootedCountableClass.mk_eq_iff]
  exact ⟨(x₁.closedBallPointedIso r).trans (((e₁.symm.restrictClosedBall r).trans
    (bouquetBallIso r)).trans
      ((e₂.restrictClosedBall r).trans (x₂.closedBallPointedIso r).symm))⟩

/-- Erratum 1 disproof (`\label{lem:inclosure}`, `arXiv:2205.12824v1` lines
150–160): without local finiteness, no single-valued assignment `L p hp` of one rooted graph per
level ray `p` in `ballTree 𝒢` can cover `closure 𝒢`, even for a singleton class `𝒢`. -/
theorem exists_countable_rooted_class_not_single_ray_closure :
    ∃ 𝒢 : Set RootedCountableClass, ¬ ∃ L : ∀ (p : ℕ → ballTreeVerts 𝒢),
      IsBallTreeRay p → RootedCountableClass,
      ∀ c : RootedCountableClass, c ∈ closure 𝒢 ↔
        ∃ (p : ℕ → ballTreeVerts 𝒢) (hp : IsBallTreeRay p), c = L p hp := by
  obtain ⟨c₁, c₂, hne, hdist⟩ := exists_ne_localDist_eq_zero
  refine ⟨{c₁}, fun ⟨L, hL⟩ ↦ ?_⟩
  obtain ⟨p₁, hp₁, hc₁⟩ := (hL c₁).mp (subset_closure rfl)
  obtain ⟨p₂, hp₂, hc₂⟩ := (hL c₂).mp (mem_closure_iff_forall_ballClass.mpr
    fun r ↦ ⟨c₁, rfl, localDist_eq_zero_iff.mp hdist r⟩)
  have hp_eq : p₁ = p₂ := funext fun r ↦ by
    obtain ⟨_, hg₁, hball₁⟩ := (p₁ r).2; obtain ⟨_, hg₂, hball₂⟩ := (p₂ r).2
    rw [Set.mem_singleton_iff] at hg₁ hg₂; subst hg₁; subst hg₂
    rw [hp₁.1 r] at hball₁; rw [hp₂.1 r] at hball₂
    exact Subtype.ext (Prod.ext (hball₁.symm.trans hball₂) ((hp₁.1 r).trans (hp₂.1 r).symm))
  exact hne (hc₁.trans (hp_eq ▸ hc₂.symm))

/-- In particular, the naive `pathLimit` closure equivalence fails without local finiteness. -/
theorem not_forall_mem_closure_iff_exists_pathLimit :
    ¬ ∀ (𝒢 : Set RootedCountableClass) (c : RootedCountableClass),
      (c ∈ closure 𝒢 ↔
        ∃ (p : ℕ → ballTreeVerts 𝒢) (hp : IsBallTreeRay p), c = pathLimit p hp) :=
  fun h ↦ exists_countable_rooted_class_not_single_ray_closure.elim
    fun 𝒢 h𝒢 ↦ h𝒢 ⟨fun p hp ↦ pathLimit p hp, h 𝒢⟩

end ClosureViaRays

/-! ### Compactness Criterion -/

section CompactnessCriterion

private lemma subtype_val_image_preimage {ℋ : Set RootedCountableClass}
    (hℋ : ∀ c ∈ ℋ, c.IsLocallyFinite) :
    Subtype.val '' (Subtype.val ⁻¹' ℋ : Set LocallyFiniteRootedClass) = ℋ :=
  Set.image_preimage_eq_iff.mpr fun c hc ↦ ⟨⟨c, hℋ c hc⟩, rfl⟩
private lemma ballTree_neighborSet_subset_children {ℋ : Set RootedCountableClass}
    (p : ballTreeVerts ℋ) :
    (ballTree ℋ).neighborSet p ⊆
      insert (ballTreeParent p) {q | (ballTree ℋ).Adj p q ∧ q.1.2 = p.1.2 + 1} :=
  fun _ hq ↦ (ballTree_adj.mp hq).elim (fun h ↦ Or.inr ⟨hq, h.1.symm⟩)
    fun _ ↦ Or.inl (eq_ballTreeParent_of_adj_of_lt hq (by omega))

/-- For a set `ℋ` of locally finite rooted classes, compactness in `RootedCountableClass` is
equivalent to compactness of its preimage in `LocallyFiniteRootedClass`. -/
theorem isCompact_iff_isCompact_subtype {ℋ : Set RootedCountableClass}
    (hℋ : ∀ c ∈ ℋ, c.IsLocallyFinite) :
    IsCompact ℋ ↔ IsCompact (Subtype.val ⁻¹' ℋ : Set LocallyFiniteRootedClass) := by
  simpa [subtype_val_image_preimage hℋ] using (Topology.IsEmbedding.subtypeVal.isCompact_iff
    (s := (Subtype.val ⁻¹' ℋ : Set LocallyFiniteRootedClass))).symm

private lemma ballTree_finite_children_of_isLocallyFinite {ℋ : Set RootedCountableClass}
    (hlf : (ballTree ℋ).IsLocallyFinite) (r : ℕ) :
    {b : RootedCountableClass | ∃ c ∈ ℋ, c.ballClass r = b}.Finite := by
  induction r with
  | zero =>
    exact (Set.finite_singleton rootBallClass).subset fun _ ⟨c, _, h⟩ ↦ h ▸ ballClass_zero c
  | succ r ih =>
    let P : Set (ballTreeVerts ℋ) := {p | p.1.2 = r}
    have himgFin : ((fun p : ballTreeVerts ℋ ↦ p.1.1) '' P).Finite := ih.subset
      fun _ ⟨p, hp, heq⟩ ↦ let ⟨c, hc, hcb⟩ := p.2; ⟨c, hc, heq ▸ hp ▸ hcb⟩
    have hPfin : P.Finite := himgFin.of_finite_image fun _ hp _ hq heq ↦
      Subtype.ext (Prod.ext heq (hp.trans hq.symm))
    refine (hPfin.biUnion fun p _ ↦ (hlf p).image (fun q : ballTreeVerts ℋ ↦ q.1.1)).subset ?_
    rintro _ ⟨c, hcℋ, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨⟨(c.ballClass r, r), ⟨c, hcℋ, rfl⟩⟩, rfl,
      ⟨(c.ballClass (r + 1), r + 1), ⟨c, hcℋ, rfl⟩⟩,
      ballTree_adj.mpr (Or.inl ⟨rfl, ballClass_ballClass c (Nat.le_succ r)⟩), rfl⟩
private lemma exists_subseq_ballClass_compat {ℋ : Set RootedCountableClass}
    (hlf : (ballTree ℋ).IsLocallyFinite) (seq : ℕ → LocallyFiniteRootedClass)
    (hseq : ∀ n, (seq n).1 ∈ ℋ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ k r : ℕ, k ≤ r → (seq (f r)).1.ballClass k = (seq (f k)).1.ballClass k := by
  classical
  let step (r : ℕ) (S : {S : Set ℕ // S.Infinite}) :
      {T : Set ℕ // T.Infinite ∧ T ⊆ S.1 ∧
        ∀ n ∈ T, ∀ m ∈ T, (seq n).1.ballClass (r + 1) = (seq m).1.ballClass (r + 1)} := by
    let B := {b : RootedCountableClass | ∃ c ∈ ℋ, c.ballClass (r + 1) = b}
    have _ : Finite B := (ballTree_finite_children_of_isLocallyFinite hlf (r + 1)).to_subtype
    have _ : Infinite S.1 := S.2.to_subtype
    let g : S.1 → B :=
      fun n ↦ ⟨(seq n.1).1.ballClass (r + 1), ⟨(seq n.1).1, hseq n.1, rfl⟩⟩
    let hex := Finite.exists_infinite_fiber g
    refine ⟨Subtype.val '' (g ⁻¹' {hex.choose}),
      (Set.infinite_coe_iff.mp hex.choose_spec).image Subtype.val_injective.injOn,
      fun _ ⟨m, _, h⟩ ↦ h ▸ m.2, fun _ hn _ hm ↦ ?_⟩
    rw [← hn.choose_spec.2, ← hm.choose_spec.2]
    exact congrArg (fun x : B ↦ x.1) (hn.choose_spec.1.trans hm.choose_spec.1.symm)
  let I : ℕ → {S : Set ℕ // S.Infinite} := Nat.rec ⟨Set.univ, Set.infinite_univ⟩
    fun r prev ↦ ⟨(step r prev).1, (step r prev).2.1⟩
  have hI_anti : ∀ {k r : ℕ}, k ≤ r → (I r).1 ⊆ (I k).1 := fun {k r} hkr ↦ by
    induction r with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero hkr; exact Set.Subset.rfl
    | succ r ih => rcases eq_or_lt_of_le hkr with rfl | hlt
                   exacts [Set.Subset.rfl, (step r (I r)).2.2.1.trans (ih (Nat.le_of_lt_succ hlt))]
  have hI_eq : ∀ k n, n ∈ (I k).1 → ∀ m ∈ (I k).1,
      (seq n).1.ballClass k = (seq m).1.ballClass k
    | 0 => fun _ _ _ _ ↦ ballClass_zero_eq _ _
    | k + 1 => (step k (I k)).2.2.2
  let f : ℕ → ℕ := Nat.rec 0 fun r prev ↦ ((I (r + 1)).2.exists_gt prev).choose
  have hf_mem : ∀ r : ℕ, f r ∈ (I r).1 := fun r ↦ by
    cases r with | zero => trivial | succ r => exact ((I (r + 1)).2.exists_gt (f r)).choose_spec.1
  exact ⟨f, strictMono_nat_of_lt_succ fun r ↦ ((I (r + 1)).2.exists_gt (f r)).choose_spec.2,
    fun k r hkr ↦ hI_eq k (f r) (hI_anti hkr (hf_mem r)) (f k) (hf_mem k)⟩

/-- Compactness criterion: for a closed class `ℋ` of locally finite rooted graphs,
`Subtype.val ⁻¹' ℋ` is compact in `LocallyFiniteRootedClass` if and only if `ballTree ℋ` is
locally finite. -/
theorem isCompact_iff_isLocallyFinite_ballTree {ℋ : Set RootedCountableClass}
    (hℋ : IsClosedRootedClass ℋ) :
    IsCompact (Subtype.val ⁻¹' ℋ : Set LocallyFiniteRootedClass) ↔
      (ballTree ℋ).IsLocallyFinite := by
  refine ⟨fun hcomp ↦ ?_, fun hlf ↦ isCompact_iff_isSeqCompact.mpr fun seq hseq ↦ ?_⟩
  · by_contra hnot
    obtain ⟨p, hp⟩ := not_forall.mp (by simpa only [isLocallyFinite_iff] using hnot)
    let r : ℕ := p.1.2 + 1
    let C : Set (ballTreeVerts ℋ) := {q | (ballTree ℋ).Adj p q ∧ q.1.2 = r}
    have hCinf : C.Infinite := fun hfin ↦
      hp ((hfin.insert (ballTreeParent p)).subset (ballTree_neighborSet_subset_children p))
    obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
      (fun b ↦ Subtype.val ⁻¹' {c | c.ballClass r = b})
      (fun b ↦ (isOpen_eq_ballClass b r).preimage continuous_subtype_val)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x.1.ballClass r, rfl⟩)
    have himgSub : (fun q : ballTreeVerts ℋ ↦ q.1.1) '' C ⊆ ↑t := by
      rintro _ ⟨q, hq, rfl⟩; obtain ⟨c, hcℋ, hcball⟩ := q.2
      have hmem := ht (a := ⟨c, hℋ.1 c hcℋ⟩) hcℋ
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, exists_prop] at hmem
      obtain ⟨b, hbt, hb⟩ := hmem; dsimp only; rw [← hcball, hq.2, hb]; exact hbt
    exact hCinf ((t.finite_toSet.subset himgSub).of_finite_image
      fun _ h1 _ h2 heq ↦ Subtype.ext (Prod.ext heq (h1.2.trans h2.2.symm)))
  · obtain ⟨f, hf_strict, hcompat⟩ := exists_subseq_ballClass_compat hlf seq hseq
    let p : ℕ → ballTreeVerts ℋ := fun r ↦
      ⟨((seq (f r)).1.ballClass r, r), ⟨(seq (f r)).1, hseq (f r), rfl⟩⟩
    have hp : IsBallTreeRay p := ⟨fun _ ↦ rfl, fun r ↦ ballTree_adj.mpr (Or.inl ⟨rfl, by
      dsimp only [p]; rw [ballClass_ballClass _ (Nat.le_succ r)]
      exact hcompat r (r + 1) (Nat.le_succ r)⟩)⟩
    let lim := pathLimit p hp; have hlim_lf := pathLimit_isLocallyFinite hℋ.1 p hp
    refine ⟨⟨lim, hlim_lf⟩, (isClosedRootedClass_iff_closure hℋ.1).mp hℋ lim hlim_lf
      (pathLimit_mem_closure p hp), f, hf_strict, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun k hk ↦ (localDist_le_exp_neg_iff (r := N).mpr ?_).trans_lt ?_⟩
    · dsimp only [Function.comp_apply]; rw [hcompat N k hk, pathLimit_ballClass p hp N]
    · rw [Real.exp_neg]; simpa [inv_inv] using (inv_lt_inv₀ (Real.exp_pos (N : ℝ))
        (inv_pos.mpr hε)).mpr (hN.trans (by linarith [Real.add_one_le_exp (N : ℝ)]))

/-- Compactness criterion in `RootedCountableClass`: for a closed class `ℋ` of locally finite
rooted graphs, `ℋ` is compact in `RootedCountableClass` if and only if `ballTree ℋ` is locally
finite. -/
theorem IsClosedRootedClass.isCompact_iff {ℋ : Set RootedCountableClass}
    (hℋ : IsClosedRootedClass ℋ) :
    IsCompact ℋ ↔ (ballTree ℋ).IsLocallyFinite :=
  (isCompact_iff_isCompact_subtype hℋ.1).trans (isCompact_iff_isLocallyFinite_ballTree hℋ)

end CompactnessCriterion

/-! ### $\sigma$-Compactness Criterion -/

section SigmaCompactnessCriterion

/-- For a set `ℋ` of locally finite rooted classes, $\sigma$-compactness in
`RootedCountableClass` is equivalent to $\sigma$-compactness of its preimage in
`LocallyFiniteRootedClass`. -/
theorem isSigmaCompact_iff_isSigmaCompact_subtype {ℋ : Set RootedCountableClass}
    (hℋ : ∀ c ∈ ℋ, c.IsLocallyFinite) :
    IsSigmaCompact ℋ ↔
      IsSigmaCompact (Subtype.val ⁻¹' ℋ : Set LocallyFiniteRootedClass) := by
  simpa [subtype_val_image_preimage hℋ] using (Subtype.isSigmaCompact_iff
    (s := (Subtype.val ⁻¹' ℋ : Set LocallyFiniteRootedClass))).symm

private lemma ballTree_walk_descendant_of_not_mem {ℋ : Set RootedCountableClass}
    {a a₁ b : ballTreeVerts ℋ} (hadj : (ballTree ℋ).Adj a a₁) (hlt : a.1.2 + 1 = a₁.1.2)
    (Q : (ballTree ℋ).Walk a₁ b) (ha : a ∉ Q.support) :
    a₁.1.2 ≤ b.1.2 ∧ b.1.1.ballClass a₁.1.2 = a₁.1.1 := by
  have ha₁_ball : a₁.1.1.ballClass a.1.2 = a.1.1 :=
    (ballTree_adj.mp hadj).elim (·.2) fun h ↦ by omega
  suffices h : ∀ {u b : ballTreeVerts ℋ} (W : (ballTree ℋ).Walk u b),
      a ∉ W.support → a₁.1.2 ≤ u.1.2 → u.1.1.ballClass a₁.1.2 = a₁.1.1 →
      a₁.1.2 ≤ b.1.2 ∧ b.1.1.ballClass a₁.1.2 = a₁.1.1 from
    h Q ha le_rfl (by simpa using ballTreeVerts_ballClass_self a₁)
  intro u b W; induction W with
  | nil => exact fun _ hle hball ↦ ⟨hle, hball⟩
  | @cons u w b huw W' ih =>
    intro hnot hle hball
    have hw_ne : w ≠ a := fun hwa ↦ hnot (hwa ▸ List.mem_cons_of_mem _ W'.start_mem_support)
    have hnot' : a ∉ W'.support := fun hmem ↦ hnot (List.mem_cons_of_mem _ hmem)
    rcases ballTree_adj.mp huw with ⟨_, hwb⟩ | ⟨_, hub⟩
    · exact ih hnot' (by omega) (by rw [← hball, ← hwb, ballClass_ballClass _ (by omega)])
    · have hgt : a₁.1.2 < u.1.2 := by
        by_contra hle'; have hwd : w.1.2 = a.1.2 := by omega
        exact hw_ne (Subtype.ext (Prod.ext (by
          rw [← hub, ← ballClass_ballClass u.1.1 (by omega : w.1.2 ≤ a₁.1.2),
            hball, hwd, ha₁_ball]) hwd))
      exact ih hnot' (by omega) (by rw [← hball, ← hub, ballClass_ballClass _ (by omega)])
private lemma ballTree_walk_descendant_of_not_nil {ℋ : Set RootedCountableClass}
    {a b : ballTreeVerts ℋ} (Q : (ballTree ℋ).Walk a b) (hQ : Q.IsPath) (hne : a ≠ b)
    (hlt : a.1.2 + 1 = Q.snd.1.2) :
    Q.snd.1.2 ≤ b.1.2 ∧ b.1.1.ballClass Q.snd.1.2 = Q.snd.1.1 := by
  cases Q with
  | nil => exact absurd rfl hne
  | @cons _ _ _ hadjQ Q' =>
    rw [Walk.cons_isPath_iff] at hQ; simp only [Walk.snd_cons] at hlt ⊢
    exact ballTree_walk_descendant_of_not_mem hadjQ hlt Q' hQ.2
private lemma exists_branch_escape_of_isLocallyFinite {ℋ ℋᵢ : Set RootedCountableClass}
    {f : List ℕ → ballTreeVerts ℋ} (hf : infRegTree.IsTopologicalMinorModel (ballTree ℋ) f)
    (hlf : (ballTree ℋᵢ).IsLocallyFinite) (u : List ℕ) :
    ∃ w : List ℕ, (f u).1.2 < (f w).1.2 ∧
      (f w).1.1.ballClass (f u).1.2 = (f u).1.1 ∧ (f w).1 ∉ ballTreeVerts ℋᵢ := by
  let emb := hf.neighborSetEmbedding u
  let ch : ℕ → ballTreeVerts ℋ := fun n ↦ (emb ⟨n :: u, Or.inr ⟨n, rfl⟩⟩).1
  have hch_inj : Function.Injective ch := fun _ _ heq ↦
    (List.cons.inj (congrArg Subtype.val (emb.injective (Subtype.ext heq)))).1
  have hdesc : ∀ n : ℕ, ch n ≠ ballTreeParent (f u) →
      (f u).1.2 + 1 = (ch n).1.2 ∧ (ch n).1.1.ballClass (f u).1.2 = (f u).1.1 ∧
      (ch n).1.2 ≤ (f (n :: u)).1.2 ∧ (f (n :: u)).1.1.ballClass (ch n).1.2 = (ch n).1.1 := by
    intro n hnp
    have hadj : (ballTree ℋ).Adj (f u) (ch n) := (emb ⟨n :: u, Or.inr ⟨n, rfl⟩⟩).2
    have hlt : (f u).1.2 + 1 = (ch n).1.2 := (ballTree_adj.mp hadj).elim (·.1)
      fun h ↦ absurd (eq_ballTreeParent_of_adj_of_lt hadj (by omega)) hnp
    have hd := ballTree_walk_descendant_of_not_nil
      (hf.2.choose (u := u) (v := n :: u) (Or.inr ⟨n, rfl⟩))
      (hf.2.choose_spec.2.1 (u := u) (v := n :: u) (Or.inr ⟨n, rfl⟩))
      (fun h ↦ absurd (hf.injective h) (by simp)) hlt
    exact ⟨hlt, (ballTree_adj.mp hadj).elim (·.2) fun h ↦ by omega, hd.1, hd.2⟩
  have hnot_p : {n : ℕ | ch n = ballTreeParent (f u)}.Finite :=
    (Set.finite_singleton _).preimage hch_inj.injOn
  have hnot_in : {n : ℕ | (f (n :: u)).1 ∈ ballTreeVerts ℋᵢ ∧
      ch n ≠ ballTreeParent (f u)}.Finite := by
    by_cases hu : (f u).1 ∈ ballTreeVerts ℋᵢ
    · refine (((hlf ⟨(f u).1, hu⟩).image Subtype.val).preimage (f := fun n ↦ (ch n).1)
        (fun _ _ _ _ heq ↦ hch_inj (Subtype.ext heq))).subset ?_
      rintro n ⟨⟨c, hcHi, hcball⟩, hnp⟩; obtain ⟨hlt, hbal, hd1, hd2⟩ := hdesc n hnp
      exact ⟨⟨(ch n).1,
        ⟨c, hcHi, by rw [← hd2, ← hcball, ballClass_ballClass c hd1]⟩⟩,
        ballTree_adj.mpr (Or.inl ⟨hlt, hbal⟩), rfl⟩
    · refine Set.finite_empty.subset ?_
      rintro n ⟨⟨c, hcHi, hcball⟩, hnp⟩; obtain ⟨_, hbal, hd1, hd2⟩ := hdesc n hnp
      exact hu ⟨c, hcHi, by rw [← hbal, ← hd2, ← hcball, ballClass_ballClass c hd1,
        ballClass_ballClass c (by omega)]⟩
  obtain ⟨n, hn⟩ := (hnot_p.union hnot_in).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hn
  obtain ⟨_, hbal, _, hd2⟩ := hdesc n hn.1
  exact ⟨n :: u, by omega, by rw [← hbal, ← hd2, ballClass_ballClass _ (by omega)],
    fun hmem ↦ hn.1 (hn.2 hmem)⟩
private lemma ballTree_not_isSigmaCompact_of_hasSubdiv {ℋ : Set RootedCountableClass}
    (hℋ : IsClosedRootedClass ℋ) (htm : HasSubdivInfRegTree (ballTree ℋ)) :
    ¬ IsSigmaCompact (Subtype.val ⁻¹' ℋ : Set LocallyFiniteRootedClass) := by
  rintro ⟨K, hKcomp, hKcov⟩; obtain ⟨f, hf⟩ := htm
  have hℋᵢ_lf : ∀ i, (ballTree (Subtype.val '' K i)).IsLocallyFinite := fun i ↦
    (isCompact_iff_isLocallyFinite_ballTree (ℋ := Subtype.val '' K i)
      ⟨fun _ ⟨x, _, h⟩ ↦ h ▸ x.2,
        (Subtype.val_injective.preimage_image (K i)).symm ▸ (hKcomp i).isClosed⟩).mp
      ((Subtype.val_injective.preimage_image (K i)).symm ▸ hKcomp i)
  let hstep (i : ℕ) (u : List ℕ) := exists_branch_escape_of_isLocallyFinite hf (hℋᵢ_lf i) u
  let v : ℕ → List ℕ := Nat.rec [] fun i prev ↦ (hstep i prev).choose
  have hv_lt : ∀ i : ℕ, (f (v i)).1.2 < (f (v (i + 1))).1.2 :=
    fun i ↦ (hstep i (v i)).choose_spec.1
  have hv_anc : ∀ {i j : ℕ}, i ≤ j → (f (v i)).1.2 ≤ (f (v j)).1.2 ∧
      (f (v j)).1.1.ballClass (f (v i)).1.2 = (f (v i)).1.1 := fun {i j} hij ↦ by
    induction j with
    | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero hij; exact ⟨le_rfl, ballTreeVerts_ballClass_self _⟩
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact ⟨le_rfl, ballTreeVerts_ballClass_self _⟩
      · obtain ⟨hle, hanc⟩ := ih (Nat.le_of_lt_succ hlt)
        exact ⟨hle.trans (hv_lt j).le, by
          rw [← hanc, ← (hstep j (v j)).choose_spec.2.1, ballClass_ballClass _ hle]⟩
  have hv_ge : ∀ r : ℕ, r ≤ (f (v r)).1.2 := fun r ↦ by
    induction r with | zero => exact Nat.zero_le _ | succ r ih => have := hv_lt r; omega
  let p : ℕ → ballTreeVerts ℋ := fun r ↦
    ⟨((f (v r)).1.1.ballClass r, r), ballTreeVerts_ancestor_mem (f (v r)) (hv_ge r)⟩
  have hp : IsBallTreeRay p := ⟨fun _ ↦ rfl, fun r ↦ ballTree_adj.mpr (Or.inl ⟨rfl, by
    dsimp only [p]; rw [ballClass_ballClass _ (Nat.le_succ r),
      ← (hv_anc (Nat.le_succ r)).2, ballClass_ballClass _ (hv_ge r)]⟩)⟩
  let lim := pathLimit p hp; have hlim_lf := pathLimit_isLocallyFinite hℋ.1 p hp
  have hlim_mem : (⟨lim, hlim_lf⟩ : LocallyFiniteRootedClass) ∈ Subtype.val ⁻¹' ℋ :=
    (isClosedRootedClass_iff_closure hℋ.1).mp hℋ lim hlim_lf (pathLimit_mem_closure p hp)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hKcov.symm ▸ hlim_mem)
  exact (hstep i (v i)).choose_spec.2.2 ⟨lim, ⟨⟨lim, hlim_lf⟩, hi, rfl⟩, by
    rw [pathLimit_ballClass p hp]; exact (hv_anc (hv_ge (i + 1))).2⟩
private lemma list_same_length_diverge :
    ∀ {L : ℕ} {a b : List ℕ}, a.length = L → b.length = L → a ≠ b →
      ∃ zs : List ℕ, ∃ k l : ℕ, k ≠ l ∧ (k :: zs) <:+ a ∧ (l :: zs) <:+ b
  | 0, [], [], _, _, hne => absurd rfl hne
  | _ + 1, u :: a', v :: b', ha, hb, hne => by
    by_cases htail : a' = b'
    · subst htail; exact ⟨a', u, v, fun h ↦ hne (congrArg (· :: a') h), by simp, by simp⟩
    · obtain ⟨zs, k, l, hkl, hka, hlb⟩ :=
        list_same_length_diverge (Nat.succ.inj ha) (Nat.succ.inj hb) htail
      exact ⟨zs, k, l, hkl, hka.trans (List.suffix_cons _ _), hlb.trans (List.suffix_cons _ _)⟩
private lemma list_suffix_trichotomy (xs ys : List ℕ) :
    xs = ys ∨ (xs <:+ ys ∧ xs ≠ ys) ∨ (ys <:+ xs ∧ ys ≠ xs) ∨
      ∃ zs : List ℕ, ∃ k l : ℕ, k ≠ l ∧ (k :: zs) <:+ xs ∧ (l :: zs) <:+ ys := by
  have hhalf (a b : List ℕ) (hle : a.length ≤ b.length) : a = b ∨ (a <:+ b ∧ a ≠ b) ∨
      ∃ zs : List ℕ, ∃ k l : ℕ, k ≠ l ∧ (k :: zs) <:+ a ∧ (l :: zs) <:+ b := by
    let b' := b.drop (b.length - a.length)
    have hlen : b'.length = a.length := by simp only [b', List.length_drop]; omega
    by_cases heq : a = b'
    · exact if hlen_eq : a.length = b.length then Or.inl (by rw [heq]; simp [b', hlen_eq])
      else Or.inr (Or.inl ⟨heq ▸ List.drop_suffix _ _,
        fun h ↦ hlen_eq (congrArg List.length h)⟩)
    · obtain ⟨zs, k, l, hkl, hk, hl⟩ := list_same_length_diverge rfl hlen heq
      exact Or.inr (Or.inr ⟨zs, k, l, hkl, hk, hl.trans (List.drop_suffix _ _)⟩)
  rcases le_total xs.length ys.length with hle | hle
  · exact (hhalf xs ys hle).elim Or.inl
      fun h ↦ h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)
  · rcases hhalf ys xs hle with rfl | h | ⟨zs, k, l, hkl, hk, hl⟩
    exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl h)),
      Or.inr (Or.inr (Or.inr ⟨zs, l, k, hkl.symm, hl, hk⟩))]
private lemma exists_cons_suffix_of_suffix_ne :
    ∀ {xs ys : List ℕ}, xs <:+ ys → xs ≠ ys → ∃ k : ℕ, (k :: xs) <:+ ys
  | _, [], hsuf, hne => absurd (List.suffix_nil.mp hsuf) hne
  | xs, a :: ys, hsuf, hne => (List.suffix_cons_iff.mp hsuf).elim (fun h ↦ absurd h hne) fun h ↦
    if heq : xs = ys then ⟨a, heq ▸ List.suffix_refl _⟩
    else let ⟨k, hk⟩ := exists_cons_suffix_of_suffix_ne h heq
      ⟨k, hk.trans (List.suffix_cons a ys)⟩
private noncomputable def downWalkStep {ℋ : Set RootedCountableClass} (b : ballTreeVerts ℋ) :
    ∀ (d : ℕ), d ≤ b.1.2 → (ballTree ℋ).Walk
      ⟨(b.1.1.ballClass (b.1.2 - d), b.1.2 - d),
        ballTreeVerts_ancestor_mem b (Nat.sub_le _ _)⟩ b
  | 0, _ => (Walk.nil (G := ballTree ℋ) (u := b)).copy
      (Subtype.ext (Prod.ext (by simp [ballTreeVerts_ballClass_self]) (Nat.sub_zero _))) rfl
  | d + 1, hd => Walk.cons (ballTree_adj.mpr (Or.inl ⟨by dsimp only; omega,
      ballClass_ballClass b.1.1 (by dsimp only; omega)⟩))
      (downWalkStep b d (Nat.le_of_succ_le hd))
private lemma mem_support_downWalkStep {ℋ : Set RootedCountableClass} (b : ballTreeVerts ℋ) :
    ∀ (d : ℕ) (hd : d ≤ b.1.2) {z : ballTreeVerts ℋ},
      z ∈ (downWalkStep b d hd).support →
      b.1.2 - d ≤ z.1.2 ∧ z.1.2 ≤ b.1.2 ∧ b.1.1.ballClass z.1.2 = z.1.1
  | 0, _, z, hz => by
    have hz' : z = b := (by simpa [downWalkStep] using hz); subst hz'
    exact ⟨by omega, le_rfl, ballTreeVerts_ballClass_self z⟩
  | d + 1, hd, z, hz => by
    rw [downWalkStep, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    exacts [⟨le_rfl, Nat.sub_le _ _, rfl⟩,
      let ih := mem_support_downWalkStep b d (Nat.le_of_succ_le hd) hz'; ⟨by omega, ih.2⟩]
private lemma isPath_downWalkStep {ℋ : Set RootedCountableClass} (b : ballTreeVerts ℋ) :
    ∀ (d : ℕ) (hd : d ≤ b.1.2), (downWalkStep b d hd).IsPath
  | 0, _ => (Walk.isPath_copy _ _ _).mpr Walk.IsPath.nil
  | d + 1, hd => (Walk.cons_isPath_iff _ _).mpr ⟨isPath_downWalkStep b d (Nat.le_of_succ_le hd),
    fun hmem ↦ by
      have := (mem_support_downWalkStep b d (Nat.le_of_succ_le hd) hmem).1
      dsimp only at this; omega⟩
private lemma kernel_nonempty_of_not_isSigmaCompact {ℋ : Set RootedCountableClass}
    (hℋ : IsClosedRootedClass ℋ)
    (hnot : ¬ IsSigmaCompact (Subtype.val ⁻¹' ℋ : Set LocallyFiniteRootedClass)) :
    ∃ ℋ' : Set RootedCountableClass,
      ℋ' ⊆ ℋ ∧ ℋ'.Nonempty ∧ IsClosedRootedClass ℋ' ∧
      ∀ v : ballTreeVerts ℋ', ∃ w : ballTreeVerts ℋ',
        v.1.2 ≤ w.1.2 ∧ w.1.1.ballClass v.1.2 = v.1.1 ∧
        {c : ballTreeVerts ℋ' | (ballTree ℋ').Adj w c ∧ c.1.2 = w.1.2 + 1}.Infinite := by
  let Bv (v : ballTreeVerts ℋ) : Set LocallyFiniteRootedClass :=
    Subtype.val ⁻¹' {c | c.ballClass v.1.2 = v.1.1}
  let S (v : ballTreeVerts ℋ) : Set LocallyFiniteRootedClass := (Subtype.val ⁻¹' ℋ) ∩ Bv v
  let Good : Set (ballTreeVerts ℋ) := {v | IsSigmaCompact (S v)}
  let U : Set LocallyFiniteRootedClass := ⋃ v ∈ Good, S v
  let Vopen : Set LocallyFiniteRootedClass := ⋃ v ∈ Good, Bv v
  have _ : Countable (ballTreeVerts ℋ) := ballTree_countable_of_locallyFinite hℋ.1
  have hU_sigma : IsSigmaCompact U := isSigmaCompact_biUnion (Set.to_countable Good) fun _ hv ↦ hv
  have hVopen : IsOpen Vopen :=
    isOpen_biUnion fun v _ ↦ (isOpen_eq_ballClass v.1.1 v.1.2).preimage continuous_subtype_val
  have hU_eq : U = (Subtype.val ⁻¹' ℋ : Set LocallyFiniteRootedClass) ∩ Vopen := by
    ext x; simp only [U, Vopen, S, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]; tauto
  let ℋ' : Set RootedCountableClass := ℋ \ Subtype.val '' U
  have hℋ'_cl : IsClosedRootedClass ℋ' := ⟨fun c hc ↦ hℋ.1 c hc.1, by
    rw [Set.preimage_sdiff, Subtype.val_injective.preimage_image, hU_eq, Set.inter_comm,
      Set.sdiff_inter_self_eq_sdiff]; exact hℋ.2.sdiff hVopen⟩
  have hℋ'_ne : ℋ'.Nonempty := by_contra fun hemp ↦ hnot <|
    (Set.Subset.antisymm (fun x hx ↦ by_contra fun hxU ↦
      hemp ⟨x.1, hx, fun ⟨_, hyU, hyx⟩ ↦ hxU ((Subtype.ext hyx) ▸ hyU)⟩)
      (hU_eq ▸ Set.inter_subset_left)) ▸ hU_sigma
  refine ⟨ℋ', Set.sdiff_subset, hℋ'_ne, hℋ'_cl, fun v ↦ ?_⟩
  let ℋ'v : Set RootedCountableClass := ℋ' ∩ {c | c.ballClass v.1.2 = v.1.1}
  have hℋ'v_cl : IsClosedRootedClass ℋ'v := ⟨fun c hc ↦ hℋ'_cl.1 c hc.1, by
    rw [Set.preimage_inter]
    exact hℋ'_cl.2.inter ((isClosed_eq_ballClass _ _).preimage continuous_subtype_val)⟩
  have hnot_comp : ¬ IsCompact (Subtype.val ⁻¹' ℋ'v : Set LocallyFiniteRootedClass) := by
    intro hcomp
    let vℋ : ballTreeVerts ℋ := ⟨v.1, let ⟨c, hc, hcb⟩ := v.2; ⟨c, hc.1, hcb⟩⟩
    have hv_good : vℋ ∈ Good := by
      obtain ⟨K, hKcomp, hKcov⟩ := hU_sigma
      refine ⟨Nat.rec (Subtype.val ⁻¹' ℋ'v) fun n _ ↦ K n ∩ Bv vℋ,
        Nat.rec hcomp fun n _ ↦ (hKcomp n).inter_right
          ((isClosed_eq_ballClass _ _).preimage continuous_subtype_val),
        Set.Subset.antisymm (Set.iUnion_subset (Nat.rec (fun _ hx ↦ ⟨hx.1.1, hx.2⟩)
          fun n _ _ hx ↦
            ⟨(hU_eq ▸ hKcov ▸ Set.mem_iUnion.mpr ⟨n, hx.1⟩).1, hx.2⟩)) ?_⟩
      rintro x ⟨hxℋ, hxball⟩; by_cases hxU : x ∈ U
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hKcov ▸ hxU)
        exact Set.mem_iUnion.mpr ⟨n + 1, hn, hxball⟩
      · exact Set.mem_iUnion.mpr
          ⟨0, ⟨hxℋ, fun ⟨_, hyU, hyx⟩ ↦ hxU ((Subtype.ext hyx) ▸ hyU)⟩, hxball⟩
    obtain ⟨c₀, hc₀, hc₀_ball⟩ := v.2
    exact hc₀.2 ⟨⟨c₀, hℋ'_cl.1 c₀ hc₀⟩,
      Set.mem_iUnion₂.mpr ⟨vℋ, hv_good, hc₀.1, hc₀_ball⟩, rfl⟩
  have hnot_lf : ¬ (ballTree ℋ'v).IsLocallyFinite :=
    (isCompact_iff_isLocallyFinite_ballTree hℋ'v_cl).not.mp hnot_comp
  obtain ⟨w₀, hw₀_inf⟩ := not_forall.mp (by simpa only [isLocallyFinite_iff] using hnot_lf)
  have hw₀_ge : v.1.2 ≤ w₀.1.2 := by
    by_contra hlt
    have hsub : {q : ballTreeVerts ℋ'v |
        q.1.2 = w₀.1.2 + 1 ∧ q.1.1 = v.1.1.ballClass (w₀.1.2 + 1)}.Subsingleton :=
      fun _ h₁ _ h₂ ↦
        Subtype.ext (Prod.ext (h₁.2.trans h₂.2.symm) (h₁.1.trans h₂.1.symm))
    refine hw₀_inf ((hsub.finite.insert (ballTreeParent w₀)).subset fun q hq ↦ ?_)
    rcases ballTree_adj.mp hq with ⟨h1, _⟩ | _
    · obtain ⟨c, ⟨_, hc_v⟩, hc_q⟩ := q.2
      exact Or.inr
        ⟨h1.symm, by rw [← hc_q, ← h1, ← hc_v, ballClass_ballClass c (by omega)]⟩
    · exact Or.inl (eq_ballTreeParent_of_adj_of_lt hq (by omega))
  obtain ⟨c₀, ⟨hc₀_ℋ', hc₀_v⟩, hc₀_w⟩ := w₀.2
  refine ⟨⟨w₀.1, ⟨c₀, hc₀_ℋ', hc₀_w⟩⟩, hw₀_ge,
    by rw [← hc₀_w, ← hc₀_v, ballClass_ballClass c₀ hw₀_ge], ?_⟩
  have hC₀_inf :
      {q : ballTreeVerts ℋ'v | (ballTree ℋ'v).Adj w₀ q ∧ q.1.2 = w₀.1.2 + 1}.Infinite :=
    fun hfin ↦ hw₀_inf
      ((hfin.insert (ballTreeParent w₀)).subset (ballTree_neighborSet_subset_children w₀))
  refine (hC₀_inf.image (f := fun q : ballTreeVerts ℋ'v ↦
      (⟨q.1, let ⟨c, hc, hcq⟩ := q.2; ⟨c, hc.1, hcq⟩⟩ : ballTreeVerts ℋ'))
    fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun p : ballTreeVerts ℋ' ↦ p.1) h)).mono ?_
  rintro _ ⟨q, hq, rfl⟩; exact ⟨ballTree_adj.mpr (ballTree_adj.mp hq.1), hq.2⟩

end SigmaCompactnessCriterion
end Papers.arxiv_2205_12824
end

namespace Papers.arxiv_2205_12824

open SimpleGraph
open RootedCountableClass (ballClass_ballClass ballClass_zero ballClass_zero_eq rootBallClass)

section BranchSubdivision

private abbrev childSet {ℋ' : Set RootedCountableClass} (w : ballTreeVerts ℋ') :
    Set (ballTreeVerts ℋ') := {c | (ballTree ℋ').Adj w c ∧ c.1.2 = w.1.2 + 1}
private abbrev InfChildren {ℋ' : Set RootedCountableClass} (w : ballTreeVerts ℋ') : Prop :=
  (childSet w).Infinite
private abbrev HasInfDesc (ℋ' : Set RootedCountableClass) : Prop :=
  ∀ v : ballTreeVerts ℋ', ∃ w : ballTreeVerts ℋ',
    v.1.2 ≤ w.1.2 ∧ w.1.1.ballClass v.1.2 = v.1.1 ∧ InfChildren w
private noncomputable def infChild {ℋ' : Set RootedCountableClass} (w : ballTreeVerts ℋ')
    (hw : InfChildren w) (n : ℕ) : ballTreeVerts ℋ' :=
  let _ := hw.to_subtype; (Infinite.natEmbedding (childSet w) n).1
private noncomputable def branchSeq {ℋ' : Set RootedCountableClass} (hne : ℋ'.Nonempty)
    (hdesc : HasInfDesc ℋ') : List ℕ → {w : ballTreeVerts ℋ' // InfChildren w}
  | [] => ⟨(hdesc (ballTreeRoot hne)).choose, (hdesc (ballTreeRoot hne)).choose_spec.2.2⟩
  | n :: xs => let c := infChild (branchSeq hne hdesc xs).1 (branchSeq hne hdesc xs).2 n
    ⟨(hdesc c).choose, (hdesc c).choose_spec.2.2⟩

section BranchSeq
variable {ℋ' : Set RootedCountableClass} (hne : ℋ'.Nonempty) (hdesc : HasInfDesc ℋ')

private noncomputable def branchChild (xs : List ℕ) (n : ℕ) : ballTreeVerts ℋ' :=
  infChild (branchSeq hne hdesc xs).1 (branchSeq hne hdesc xs).2 n
private lemma branchChild_spec (xs : List ℕ) (n : ℕ) :
    (ballTree ℋ').Adj (branchSeq hne hdesc xs).1 (branchChild hne hdesc xs n) ∧
      (branchChild hne hdesc xs n).1.2 = (branchSeq hne hdesc xs).1.1.2 + 1 ∧
      (branchChild hne hdesc xs n).1.1.ballClass (branchSeq hne hdesc xs).1.1.2 =
        (branchSeq hne hdesc xs).1.1.1 := by
  let _ := (branchSeq hne hdesc xs).2.to_subtype
  have h := (Infinite.natEmbedding (childSet (branchSeq hne hdesc xs).1) n).2
  exact ⟨h.1, h.2,
    (ballTree_adj.mp h.1).elim (·.2) fun h' ↦ absurd h'.1 (by have := h.2; omega)⟩
private lemma branchCons_spec (xs : List ℕ) (n : ℕ) :
    (branchChild hne hdesc xs n).1.2 ≤ (branchSeq hne hdesc (n :: xs)).1.1.2 ∧
      (branchSeq hne hdesc (n :: xs)).1.1.1.ballClass (branchChild hne hdesc xs n).1.2 =
        (branchChild hne hdesc xs n).1.1 :=
  ⟨(hdesc _).choose_spec.1, (hdesc _).choose_spec.2.1⟩
private lemma branchChild_inj (xs : List ℕ) {n₁ n₂ : ℕ}
    (heq : (branchChild hne hdesc xs n₁).1.1 = (branchChild hne hdesc xs n₂).1.1) :
    n₁ = n₂ :=
  let _ := (branchSeq hne hdesc xs).2.to_subtype
  (Infinite.natEmbedding (childSet (branchSeq hne hdesc xs).1)).injective (Subtype.ext (Subtype.ext
    (Prod.ext heq ((branchChild_spec hne hdesc xs n₁).2.1.trans
      (branchChild_spec hne hdesc xs n₂).2.1.symm))))
private lemma branchSeq_lt (xs : List ℕ) (n : ℕ) :
    (branchSeq hne hdesc xs).1.1.2 < (branchSeq hne hdesc (n :: xs)).1.1.2 := by
  have := (branchChild_spec hne hdesc xs n).2.1
  have := (branchCons_spec hne hdesc xs n).1; omega
private lemma branchSeq_suffix {xs ys : List ℕ} (hsuf : xs <:+ ys) :
    (branchSeq hne hdesc xs).1.1.2 ≤ (branchSeq hne hdesc ys).1.1.2 ∧
      (branchSeq hne hdesc ys).1.1.1.ballClass (branchSeq hne hdesc xs).1.1.2 =
        (branchSeq hne hdesc xs).1.1.1 := by
  induction ys with
  | nil => obtain rfl := List.suffix_nil.mp hsuf; exact ⟨le_rfl, ballTreeVerts_ballClass_self _⟩
  | cons a ys ih =>
    rcases List.suffix_cons_iff.mp hsuf with rfl | h
    · exact ⟨le_rfl, ballTreeVerts_ballClass_self _⟩
    · obtain ⟨hle, hanc⟩ := ih h
      have := (branchChild_spec hne hdesc ys a).2.1; have := (branchCons_spec hne hdesc ys a).1
      refine ⟨hle.trans (branchSeq_lt hne hdesc ys a).le, ?_⟩
      rw [← hanc, ← (branchChild_spec hne hdesc ys a).2.2, ballClass_ballClass _ hle,
        ← (branchCons_spec hne hdesc ys a).2, ballClass_ballClass _ (by omega)]
private lemma branchSeq_suffix_ball {xs ys : List ℕ} {n : ℕ} (hsuf : (n :: xs) <:+ ys) :
    (branchSeq hne hdesc ys).1.1.1.ballClass ((branchSeq hne hdesc xs).1.1.2 + 1) =
      (branchChild hne hdesc xs n).1.1 := by
  rw [← (branchChild_spec hne hdesc xs n).2.1, ← (branchCons_spec hne hdesc xs n).2,
    ← (branchSeq_suffix hne hdesc hsuf).2,
    ballClass_ballClass _ (branchCons_spec hne hdesc xs n).1]
private lemma branchSeq_injective : Function.Injective (fun xs ↦ (branchSeq hne hdesc xs).1) := by
  intro xs ys heq; dsimp only at heq
  rcases list_suffix_trichotomy xs ys with rfl | ⟨hsuf, hne'⟩ | ⟨hsuf, hne'⟩ |
      ⟨zs, k, l, hkl, hkx, hly⟩
  · rfl
  · obtain ⟨k, hk⟩ := exists_cons_suffix_of_suffix_ne hsuf hne'
    have h1 := branchSeq_lt hne hdesc xs k; have := (branchSeq_suffix hne hdesc hk).1
    rw [heq] at h1; omega
  · obtain ⟨k, hk⟩ := exists_cons_suffix_of_suffix_ne hsuf hne'
    have h1 := branchSeq_lt hne hdesc ys k; have := (branchSeq_suffix hne hdesc hk).1
    rw [← heq] at h1; omega
  · have h1 := branchSeq_suffix_ball hne hdesc hkx; have h2 := branchSeq_suffix_ball hne hdesc hly
    rw [heq] at h1; exact absurd (branchChild_inj hne hdesc zs (h1.symm.trans h2)) hkl
private noncomputable def branchWalk (xs : List ℕ) (n : ℕ) :
    (ballTree ℋ').Walk (branchSeq hne hdesc xs).1 (branchSeq hne hdesc (n :: xs)).1 :=
  let c := branchChild hne hdesc xs n; let b := (branchSeq hne hdesc (n :: xs)).1
  have hsub : b.1.2 - (b.1.2 - c.1.2) = c.1.2 := by
    have := (branchCons_spec hne hdesc xs n).1; dsimp [b, c]; omega
  Walk.cons (branchChild_spec hne hdesc xs n).1 ((downWalkStep b (b.1.2 - c.1.2)
    (Nat.sub_le _ _)).copy (Subtype.ext (Prod.ext ((congrArg (b.1.1.ballClass ·) hsub).trans
      (branchCons_spec hne hdesc xs n).2) hsub)) rfl)
private lemma branchWalk_isPath (xs : List ℕ) (n : ℕ) : (branchWalk hne hdesc xs n).IsPath := by
  dsimp [branchWalk]; rw [Walk.cons_isPath_iff]
  refine ⟨(Walk.isPath_copy _ _ _).mpr (isPath_downWalkStep _ _ _), fun hmem ↦ ?_⟩
  erw [Walk.support_copy] at hmem; have := (mem_support_downWalkStep _ _ _ hmem).1
  have := (branchChild_spec hne hdesc xs n).2.1; have := (branchCons_spec hne hdesc xs n).1; omega
private lemma branchWalk_prop (xs : List ℕ) (n : ℕ) {z : ballTreeVerts ℋ'}
    (hz : z ∈ (branchWalk hne hdesc xs n).support) :
    z = (branchSeq hne hdesc xs).1 ∨ ((branchSeq hne hdesc xs).1.1.2 < z.1.2 ∧
      z.1.2 ≤ (branchSeq hne hdesc (n :: xs)).1.1.2 ∧
      (branchSeq hne hdesc (n :: xs)).1.1.1.ballClass z.1.2 = z.1.1 ∧
      z.1.1.ballClass ((branchSeq hne hdesc xs).1.1.2 + 1) = (branchChild hne hdesc xs n).1.1) := by
  dsimp [branchWalk] at hz; rw [List.mem_cons] at hz
  rcases hz with rfl | hz'
  · exact Or.inl rfl
  · erw [Walk.support_copy] at hz'; obtain ⟨_, h2, h3⟩ := mem_support_downWalkStep _ _ _ hz'
    have := (branchChild_spec hne hdesc xs n).2.1; have := (branchCons_spec hne hdesc xs n).1
    have hlt : (branchSeq hne hdesc xs).1.1.2 < z.1.2 := by omega
    exact Or.inr ⟨hlt, h2, h3, by
      rw [← h3, ballClass_ballClass _ hlt]
      exact branchSeq_suffix_ball hne hdesc (List.suffix_refl _)⟩
private lemma branchWalk_avoid (xs : List ℕ) (n : ℕ) (w : List ℕ)
    (hw : (branchSeq hne hdesc w).1 ∈ (branchWalk hne hdesc xs n).support) :
    w = xs ∨ w = n :: xs := by
  rcases branchWalk_prop hne hdesc xs n hw with heq | ⟨_, _, hanc, hball⟩
  · exact Or.inl (branchSeq_injective hne hdesc heq)
  · rcases list_suffix_trichotomy w (n :: xs) with rfl | ⟨hsuf, hne'⟩ | ⟨hsuf, hne'⟩ |
        ⟨zs, k, l, hkl, hkw, hlx⟩
    · exact Or.inr rfl
    · have := (branchSeq_suffix hne hdesc ((List.suffix_cons_iff.mp hsuf).resolve_left hne')).1
      omega
    · obtain ⟨k, hk⟩ := exists_cons_suffix_of_suffix_ne hsuf hne'
      have := branchSeq_lt hne hdesc (n :: xs) k
      have := (branchSeq_suffix hne hdesc hk).1; omega
    · have h1 := branchSeq_suffix_ball hne hdesc hkw
      have h2 := branchSeq_suffix_ball hne hdesc hlx
      apply absurd (branchChild_inj hne hdesc zs _) hkl
      rcases List.suffix_cons_iff.mp hlx with hcons | hl_xs
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hcons; rw [← h1, hball]
      · have := branchSeq_lt hne hdesc zs l; have := (branchSeq_suffix hne hdesc hl_xs).1
        rw [← h1, ← h2, ← hanc, ballClass_ballClass _ (by omega)]
private lemma branchWalk_disj {xs₁ n₁ xs₂ n₂ z}
    (hz₁ : z ∈ (branchWalk hne hdesc xs₁ n₁).support)
    (hz₂ : z ∈ (branchWalk hne hdesc xs₂ n₂).support)
    (hne₁ : z ≠ (branchSeq hne hdesc xs₁).1) (hne₂ : z ≠ (branchSeq hne hdesc xs₂).1) :
    xs₁ = xs₂ ∧ n₁ = n₂ := by
  obtain ⟨hlt₁, hle₁, hanc₁, hball₁⟩ :=
    (branchWalk_prop hne hdesc xs₁ n₁ hz₁).resolve_left hne₁
  obtain ⟨hlt₂, hle₂, hanc₂, hball₂⟩ :=
    (branchWalk_prop hne hdesc xs₂ n₂ hz₂).resolve_left hne₂
  have hsymm : ∀ {a₁ a₂ : List ℕ} {m₁ m₂ : ℕ}, a₁ <:+ a₂ → a₁ ≠ a₂ →
      (branchSeq hne hdesc (m₂ :: a₂)).1.1.1.ballClass ((branchSeq hne hdesc a₁).1.1.2 + 1) =
        (branchChild hne hdesc a₁ m₁).1.1 →
      z.1.2 ≤ (branchSeq hne hdesc (m₁ :: a₁)).1.1.2 →
      (branchSeq hne hdesc a₂).1.1.2 < z.1.2 → False := by
    intro a₁ a₂ m₁ m₂ hs hne' hb hle hlt
    obtain ⟨k, hk⟩ := exists_cons_suffix_of_suffix_ne hs hne'
    have hkn : k = m₁ := branchChild_inj hne hdesc a₁
      (by rw [← branchSeq_suffix_ball hne hdesc (hk.trans (List.suffix_cons m₂ a₂)), hb])
    subst hkn; have := (branchSeq_suffix hne hdesc hk).1; omega
  rcases list_suffix_trichotomy xs₁ xs₂ with rfl | ⟨hsuf, hne'⟩ | ⟨hsuf, hne'⟩ |
      ⟨zs, k₁, k₂, hkl, hk₁, hk₂⟩
  · exact ⟨rfl, branchChild_inj hne hdesc xs₁ (hball₁.symm.trans hball₂)⟩
  · exact absurd (by rw [← hball₁, ← hanc₂, ballClass_ballClass _ (by omega)])
      (fun hb ↦ hsymm hsuf hne' hb hle₁ hlt₂)
  · exact absurd (by rw [← hball₂, ← hanc₁, ballClass_ballClass _ (by omega)])
      (fun hb ↦ hsymm hsuf hne' hb hle₂ hlt₁)
  · have hlt_z : (branchSeq hne hdesc zs).1.1.2 + 1 ≤ z.1.2 := by
      have := branchSeq_lt hne hdesc zs k₁; have := (branchSeq_suffix hne hdesc hk₁).1; omega
    apply absurd (branchChild_inj hne hdesc zs _) hkl
    rw [← branchSeq_suffix_ball hne hdesc (hk₁.trans (List.suffix_cons n₁ xs₁)),
      ← branchSeq_suffix_ball hne hdesc (hk₂.trans (List.suffix_cons n₂ xs₂)),
      ← ballClass_ballClass (branchSeq hne hdesc (n₁ :: xs₁)).1.1.1 hlt_z, hanc₁,
      ← ballClass_ballClass (branchSeq hne hdesc (n₂ :: xs₂)).1.1.1 hlt_z, hanc₂]

end BranchSeq

private lemma hasSubdivInfRegTree_of_descendant_branch {ℋ' : Set RootedCountableClass}
    (hne : ℋ'.Nonempty) (hdesc : HasInfDesc ℋ') : HasSubdivInfRegTree (ballTree ℋ') := by
  classical
  let f : List ℕ → ballTreeVerts ℋ' := fun xs ↦ (branchSeq hne hdesc xs).1
  let P : ∀ ⦃u v : List ℕ⦄, infRegTree.Adj u v → (ballTree ℋ').Walk (f u) (f v) :=
    fun u v h ↦ if hvu : ∃ n : ℕ, v = n :: u then
      (branchWalk hne hdesc u hvu.choose).copy rfl (congrArg f hvu.choose_spec.symm)
    else let huv := (infRegTree_adj u v |>.mp h).resolve_right hvu
      ((branchWalk hne hdesc v huv.choose).copy rfl (congrArg f huv.choose_spec.symm)).reverse
  have hP_spec : ∀ ⦃u v : List ℕ⦄ (h : infRegTree.Adj u v),
      (∃ (n : ℕ) (hvn : v = n :: u),
        P h = (branchWalk hne hdesc u n).copy rfl (congrArg f hvn.symm)) ∨
      (∃ (n : ℕ) (hun : u = n :: v),
        P h = ((branchWalk hne hdesc v n).copy rfl (congrArg f hun.symm)).reverse) :=
    fun u v h ↦ by
      dsimp only [P]; split_ifs with hvu
      exacts [Or.inl ⟨_, hvu.choose_spec, rfl⟩,
        Or.inr ⟨_, ((infRegTree_adj u v |>.mp h).resolve_right hvu).choose_spec, rfl⟩]
  refine ⟨f,
    IsTopologicalMinorModel.of_unsymmetrized (branchSeq_injective hne hdesc) P ?_ ?_ ?_⟩
  · intro u v h; rcases hP_spec h with ⟨n, hvn, hPeq⟩ | ⟨n, hun, hPeq⟩
    · subst hvn; rw [hPeq, Walk.isPath_copy]; exact branchWalk_isPath hne hdesc u n
    · subst hun; rw [hPeq]
      exact ((Walk.isPath_copy _ _ _).mpr (branchWalk_isPath hne hdesc v n)).reverse
  · intro u v h w hw; rcases hP_spec h with ⟨n, hvn, hPeq⟩ | ⟨n, hun, hPeq⟩
    · subst hvn; rw [hPeq, Walk.support_copy] at hw; exact branchWalk_avoid hne hdesc u n w hw
    · subst hun; rw [hPeq, Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hw
      exact (branchWalk_avoid hne hdesc v n w hw).symm
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hedge z hz₁ hz₂
    have hstep : ∀ ⦃u v : List ℕ⦄ (h : infRegTree.Adj u v), z ∈ (P h).support →
        ∃ xs n, s(u, v) = s(xs, n :: xs) ∧ z ∈ (branchWalk hne hdesc xs n).support ∧
          (z = f xs ∨ z = f (n :: xs) → z = f u ∨ z = f v) := by
      intro u v h hz; rcases hP_spec h with ⟨n, hv, hPeq⟩ | ⟨n, hu, hPeq⟩
      · subst hv; rw [hPeq, Walk.support_copy] at hz; exact ⟨u, n, rfl, hz, id⟩
      · subst hu; rw [hPeq, Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
        exact ⟨v, n, Sym2.eq_swap, hz, Or.symm⟩
    obtain ⟨xs₁, n₁, hs₁, hzs₁, hf₁⟩ := hstep h₁ hz₁
    obtain ⟨xs₂, n₂, hs₂, hzs₂, hf₂⟩ := hstep h₂ hz₂
    have htrans {xs n x' n'} (h : z = f xs ∨ z = f (n :: xs))
        (h' : z ∈ (branchWalk hne hdesc x' n').support) : z = f x' ∨ z = f (n' :: x') := by
      rcases h with rfl | rfl <;>
        exact (branchWalk_avoid hne hdesc x' n' _ h').imp (congrArg f) (congrArg f)
    by_cases h1 : z = f xs₁ ∨ z = f (n₁ :: xs₁)
    · exact ⟨hf₁ h1, hf₂ (htrans h1 hzs₂)⟩
    · by_cases h2 : z = f xs₂ ∨ z = f (n₂ :: xs₂)
      · exact ⟨hf₁ (htrans h2 hzs₁), hf₂ h2⟩
      · obtain ⟨rfl, rfl⟩ := branchWalk_disj hne hdesc hzs₁ hzs₂
          (fun h ↦ h1 (.inl h)) (fun h ↦ h2 (.inl h))
        exact absurd (hs₁.trans hs₂.symm) hedge

end BranchSubdivision

public section

private lemma hasSubdivInfRegTree_of_not_isSigmaCompact {ℋ : Set RootedCountableClass}
    (hℋ : IsClosedRootedClass ℋ)
    (hnot : ¬ IsSigmaCompact (Subtype.val ⁻¹' ℋ : Set LocallyFiniteRootedClass)) :
    HasSubdivInfRegTree (ballTree ℋ) := by
  obtain ⟨ℋ', hℋ'_sub, hℋ'_ne, _, hdesc⟩ :=
    kernel_nonempty_of_not_isSigmaCompact hℋ hnot
  exact (hasSubdivInfRegTree_of_descendant_branch hℋ'_ne hdesc).trans
    (SimpleGraph.Copy.isTopologicalMinor ⟨⟨fun v ↦ ⟨v.1, let ⟨c, hc, hcb⟩ := v.2;
      ⟨c, hℋ'_sub hc, hcb⟩⟩, fun h ↦ h⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun p : ballTreeVerts ℋ ↦ p.1) h)⟩)

/-- $\sigma$-compactness criterion: for a closed class `ℋ` of locally finite rooted graphs,
`Subtype.val ⁻¹' ℋ` is $\sigma$-compact in `LocallyFiniteRootedClass` if and only if
`ballTree ℋ` does not contain a subdivision of $T_\infty$. -/
theorem isSigmaCompact_iff_not_hasSubdivInfRegTree {ℋ : Set RootedCountableClass}
    (hℋ : IsClosedRootedClass ℋ) :
    IsSigmaCompact (Subtype.val ⁻¹' ℋ : Set LocallyFiniteRootedClass) ↔
      ¬ HasSubdivInfRegTree (ballTree ℋ) :=
  ⟨fun hσ htm ↦ ballTree_not_isSigmaCompact_of_hasSubdiv hℋ htm hσ,
    fun hnot ↦ by_contra fun hns ↦ hnot (hasSubdivInfRegTree_of_not_isSigmaCompact hℋ hns)⟩

/-- $\sigma$-compactness criterion in `RootedCountableClass`: for a closed class `ℋ` of locally
finite rooted graphs, `ℋ` is $\sigma$-compact in `RootedCountableClass` if and only if
`ballTree ℋ` does not contain a subdivision of $T_\infty$. -/
theorem IsClosedRootedClass.isSigmaCompact_iff {ℋ : Set RootedCountableClass}
    (hℋ : IsClosedRootedClass ℋ) :
    IsSigmaCompact ℋ ↔ ¬ HasSubdivInfRegTree (ballTree ℋ) :=
  (isSigmaCompact_iff_isSigmaCompact_subtype hℋ.1).trans
    (isSigmaCompact_iff_not_hasSubdivInfRegTree hℋ)

end

end Papers.arxiv_2205_12824
